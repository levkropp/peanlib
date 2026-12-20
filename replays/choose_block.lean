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
  peanis_table% "v n4
z
= 0 1
bot
imp 2 3
v n6
v n5
* 5 6
s 7
v n0
+ 8 9
= 10 6
imp 11 3
all 12
imp 13 3
v n3
= 15 1
imp 14 16
+ 6 9
= 18 7
imp 19 3
all 20
imp 21 3
v n8
+ 23 15
v n9
* 25 23
= 24 26
s 1
s 28
+ 29 9
v n1
* 28 31
s 32
= 30 33
imp 34 3
all 35
imp 36 3
v n2
* 9 33
+ 39 28
= 38 40
imp 41 3
all 42
imp 43 3
imp 44 3
imp 37 45
imp 46 3
s 38
+ 48 9
v n14
v n13
* 50 51
= 49 52
imp 53 3
all 54
imp 55 3
s 31
+ 57 9
* 48 15
s 59
= 58 60
imp 61 3
all 62
imp 63 3
* 9 60
+ 65 31
= 0 66
imp 67 3
all 68
imp 69 3
imp 70 3
imp 64 71
imp 72 3
* 48 31
s 74
+ 75 9
s 48
* 77 15
s 78
= 76 79
imp 80 3
all 81
imp 82 3
* 9 79
+ 84 74
= 0 85
imp 86 3
all 87
imp 88 3
imp 89 3
imp 83 90
imp 91 3
imp 73 92
imp 56 93
all 94
all 95
s 6
+ 97 9
v n12
v n11
* 99 100
s 101
* 102 31
s 103
= 98 104
imp 105 3
all 106
imp 107 3
* 9 104
+ 109 6
= 38 110
imp 111 3
all 112
imp 113 3
imp 114 3
imp 108 115
imp 116 3
imp 117 3
imp 96 118
imp 119 3
imp 120 3
imp 47 121
imp 122 3
imp 123 3
all 124
imp 125 3
imp 126 3
all 127
imp 128 3
= 49 51
imp 130 3
all 131
imp 132 3
imp 133 93
all 134
all 135
s 0
+ 137 9
s 100
* 139 31
s 140
= 138 141
imp 142 3
all 143
imp 144 3
* 9 141
+ 146 0
= 38 147
imp 148 3
all 149
imp 150 3
imp 151 3
imp 145 152
imp 153 3
imp 154 3
imp 136 155
imp 156 3
imp 157 3
imp 47 158
imp 159 3
imp 160 3
all 161
imp 162 3
imp 163 3
all 164
imp 165 3
= 49 23
imp 167 3
all 168
imp 169 3
imp 170 93
all 171
all 172
s 15
+ 174 9
s 5
* 176 31
s 177
= 175 178
imp 179 3
all 180
imp 181 3
* 9 178
+ 183 15
= 38 184
imp 185 3
all 186
imp 187 3
imp 188 3
imp 182 189
imp 190 3
imp 191 3
imp 173 192
imp 193 3
imp 194 3
imp 47 195
imp 196 3
imp 197 3
all 198
imp 199 3
imp 200 3
all 201
imp 202 3
* 31 9
v n7
* 204 205
= 206 38
imp 207 3
imp 203 208
imp 209 3
imp 210 3
imp 166 211
imp 212 3
imp 213 3
imp 129 214
imp 215 3
imp 216 3
imp 27 217
imp 218 3
imp 219 3
all 220
imp 221 3
imp 222 3
all 223
imp 224 3
imp 225 3
all 226
imp 227 3
imp 228 3
all 229
imp 230 3
imp 22 231
imp 232 3
imp 17 233
imp 234 3
+ 28 9
= 236 7
imp 237 3
all 238
imp 239 3
+ 28 38
* 6 0
= 241 242
imp 240 243
+ 7 9
= 245 28
imp 246 3
all 247
imp 248 3
= 38 1
imp 249 250
imp 251 3
imp 244 252
imp 253 3
= 236 6
imp 255 3
all 256
imp 257 3
+ 28 31
= 259 0
imp 258 260
= 18 28
imp 262 3
all 263
imp 264 3
= 31 1
imp 265 266
imp 267 3
imp 261 268
imp 269 3
= 175 38
imp 271 3
all 272
imp 273 3
= 9 1
imp 274 275
+ 38 9
= 277 15
imp 278 3
all 279
imp 280 3
+ 6 15
= 282 5
= 49 100
imp 284 3
all 285
imp 286 3
imp 287 93
all 288
all 289
s 25
* 291 31
s 292
= 98 293
imp 294 3
all 295
imp 296 3
* 9 293
+ 298 6
= 38 299
imp 300 3
all 301
imp 302 3
imp 303 3
imp 297 304
imp 305 3
imp 306 3
imp 290 307
imp 308 3
imp 309 3
imp 47 310
imp 311 3
imp 312 3
all 313
imp 314 3
imp 315 3
all 316
imp 317 3
v n10
= 49 319
imp 320 3
all 321
imp 322 3
imp 323 93
all 324
all 325
s 23
* 327 31
s 328
= 138 329
imp 330 3
all 331
imp 332 3
* 9 329
+ 334 0
= 38 335
imp 336 3
all 337
imp 338 3
imp 339 3
imp 333 340
imp 341 3
imp 342 3
imp 326 343
imp 344 3
imp 345 3
imp 47 346
imp 347 3
imp 348 3
all 349
imp 350 3
imp 351 3
all 352
imp 353 3
* 204 0
= 355 38
imp 356 3
imp 203 357
imp 358 3
imp 359 3
imp 354 360
imp 361 3
imp 362 3
imp 318 363
imp 364 3
imp 365 3
imp 283 366
imp 367 3
imp 368 3
all 369
imp 370 3
imp 371 3
all 372
imp 373 3
imp 374 3
all 375
imp 376 3
imp 377 3
all 378
imp 379 3
imp 281 380
imp 381 3
imp 276 382
imp 383 3
* 6 9
= 15 385
imp 384 386
imp 270 387
imp 254 388
imp 235 389
imp 4 390
all 391
all 392
all 393
all 394
all 395
all 396"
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
+ 859 1
= 1403 380
imp 1404 89
all 1405
imp 1406 89
imp 1407 191
= 740 636
imp 1409 89
all 1410
imp 1411 89
+ 848 112
= 1413 1022
= 169 1085
imp 1415 89
all 1416
imp 1417 89
imp 1418 297
all 1419
all 1420
s 1321
* 1422 5
s 1423
= 1046 1424
imp 1425 89
all 1426
imp 1427 89
* 1 1424
+ 1429 446
= 17 1430
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 1428 1435
imp 1436 89
imp 1437 89
imp 1421 1438
imp 1439 89
imp 1440 89
imp 258 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
s 1179
= 169 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 297
all 1455
all 1456
s 1187
* 1458 5
s 1459
= 637 1460
imp 1461 89
all 1462
imp 1463 89
* 1 1460
+ 1465 127
= 17 1466
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
imp 1464 1471
imp 1472 89
imp 1473 89
imp 1457 1474
imp 1475 89
imp 1476 89
imp 258 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1485 1272
imp 1486 89
imp 1487 89
imp 1449 1488
imp 1489 89
imp 1490 89
imp 1414 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1412 1505
imp 1506 89
imp 1408 1507
imp 1508 89
* 380 5
* 1 168
= 1510 1511
imp 1509 1512
imp 1402 1513
all 1514
all 1515
all 1516
all 1517
= 446 0
imp 1519 89
* 446 1
= 112 1521
hyp
= 446 193
imp 1524 89
all 1525
imp 1028 89
spec 198 127 1523
mp 1527 1528 1523
* 590 5
= 127 1530
* 127 193
* 1530 193
= 1532 1533
* 446 193
* 597 17
* 1536 193
= 1535 1537
= 446 1536
imp 1538 1539
* 590 193
= 1541 221
= 590 5
imp 1542 1543
all 1544
spec 229 127 1523
spec 1545 1530 1546
spec 1540 1 1547
* 1536 1
= 1521 1549
* 446 590
= 1551 1
* 127 168
* 1530 446
* 446 380
= 1555 1
* 1 17
* 1536 590
= 1557 1558
* 590 446
= 1 636
= 636 1
+ 51 112
* 597 590
= 313 1564
imp 1565 89
all 1566
imp 1567 89
= 1563 1560
imp 1568 1569
+ 1564 1
= 1571 51
imp 1572 89
all 1573
imp 1574 89
= 112 0
imp 1575 1576
imp 1577 89
imp 1570 1578
mp 1570 1523 1523
intro 1580
intro 1581
mp 1579 1523 1582
intro 1583
dne 1584
= 313 590
imp 1586 89
all 1587
imp 1588 89
= 313 597
imp 1590 89
all 1591
imp 1592 89
= 313 765
imp 1594 89
all 1595
imp 1596 89
* 765 5
= 313 1598
imp 1599 89
all 1600
imp 1601 89
imp 326 1602
imp 1597 1603
spec 333 590 1523
spec 1604 446 1605
= 0 590
imp 1607 89
= 2 597
imp 1609 89
all 1610
imp 1611 89
= 0 1
imp 1613 89
imp 1614 326
imp 97 1615
spec 210 0 1523
spec 1616 590 1617
spec 97 590 1523
mp 1612 1618 1619
= 590 0
refl 0
law 1622
subst 191 0 590 1523 1623
mp 1621 1523 1624
intro 1625
mp 1608 1620 1626
mp 1593 1606 1627
= 0 446
imp 1629 89
= 2 590
imp 1631 89
all 1632
imp 1633 89
spec 1616 446 1617
spec 97 446 1523
mp 1634 1635 1636
subst 191 0 446 1523 1623
mp 1519 1523 1638
intro 1639
mp 1630 1637 1640
mp 1589 1628 1641
mp 1568 1585 1642
+ 112 51
+ 1 127
= 128 1645
spec 15 112 1523
spec 1646 51 1647
+ 127 51
= 1 1649
= 1649 1
+ 112 0
s 1652
+ 127 0
s 1654
= 1655 193
add0 112
law 1657
refl 1653
law 1659
subst 1656 1652 112 1658 1660
addS 112 0
law 1662
subst 1651 1653 380 1661 1663
refl 1644
law 1665
subst 1650 1644 380 1664 1666
subst 1562 1644 1563 1648 1667
subst 1562 1563 1560 1643 1668
refl 380
law 1670
subst 1561 380 1560 1669 1671
* 1564 17
= 1673 1
* 5 1551
= 1 1558
= 1558 1
* 5 590
* 1678 446
* 17 597
* 1680 590
= 1681 1
* 5 1560
* 17 1564
= 1684 70
* 597 1
* 1 597
= 1686 1687
spec 66 590 1523
spec 1688 446 1689
refl 1683
law 1691
subst 1685 1560 1551 1690 1692
* 1680 1
* 17 1686
= 1694 1695
* 148 1
* 112 59
= 1697 1698
all 1699
spec 86 5 1523
spec 1700 590 1701
spec 1696 446 1702
subst 1682 1683 1675 1693 1703
* 1 590
= 1558 1705
spec 1688 5 1689
refl 1554
law 1708
subst 1706 1530 1678 1707 1709
subst 1677 1679 1675 1704 1710
subst 1676 1554 1675 1711 1709
* 1551 5
* 590 597
* 1714 17
= 1715 1
* 446 1678
* 590 1680
= 1718 1
* 5 446
* 1720 590
* 17 590
* 1722 1
* 590 1
* 17 1724
= 1723 1725
spec 1700 446 1701
spec 1726 590 1727
* 446 5
* 1729 590
* 590 17
* 1731 597
= 1732 1687
= 1724 1705
spec 66 446 1523
spec 1734 5 1735
refl 1730
law 1737
subst 1733 1729 1720 1736 1738
= 1 1732
* 1731 1
* 590 70
= 1741 1742
* 597 5
* 1744 1
* 597 59
= 1745 1746
all 1747
spec 86 446 1523
spec 1748 5 1749
spec 1743 590 1750
subst 1740 1730 1717 1751 1738
subst 1719 1730 1721 1739 1752
subst 1719 1721 1675 1728 1753
* 446 1530
* 590 1536
= 1756 1724
refl 1755
law 1758
subst 1757 1530 1678 1707 1759
* 1714 1
* 590 1686
= 1761 1762
spec 1748 590 1749
spec 1763 5 1764
subst 1716 1755 1717 1760 1765
subst 1716 1717 1675 1754 1766
= 1673 1557
* 1560 5
refl 1769
law 1770
subst 1768 1560 1551 1690 1771
subst 1674 1713 1675 1767 1772
subst 1674 1675 1554 1712 1773
subst 1559 1560 380 1672 1774
* 636 17
= 1 1776
imp 1407 1028
imp 1485 1152
imp 1779 89
imp 1780 89
imp 1449 1781
imp 1782 89
imp 1783 89
imp 1414 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 1412 1798
imp 1799 89
imp 1778 1800
imp 1801 89
= 1046 127
imp 1803 89
all 1804
imp 1805 89
= 17 0
imp 1806 1807
= 128 446
imp 1809 89
all 1810
imp 1811 89
+ 597 112
= 1813 765
= 169 1047
imp 1815 89
all 1816
imp 1817 89
imp 1818 297
all 1819
all 1820
* 1450 5
s 1822
= 1046 1823
imp 1824 89
all 1825
imp 1826 89
* 1 1823
+ 1828 446
= 17 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1827 1834
imp 1835 89
imp 1836 89
imp 1821 1837
imp 1838 89
imp 1839 89
imp 258 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
= 637 1323
imp 1849 89
all 1850
imp 1851 89
+ 1328 127
= 17 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1852 1858
imp 1859 89
imp 1860 89
imp 1320 1861
imp 1862 89
imp 1863 89
imp 258 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
* 59 590
= 1873 17
imp 1874 89
imp 1146 1875
imp 1876 89
imp 1877 89
imp 1872 1878
imp 1879 89
imp 1880 89
imp 1848 1881
imp 1882 89
imp 1883 89
imp 1814 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1812 1898
imp 1899 89
imp 1808 1900
imp 1901 89
s 638
+ 1903 1
= 1904 636
imp 1905 89
all 1906
imp 1907 89
imp 1908 191
+ 1022 112
= 1910 1222
= 169 1048
imp 1912 89
all 1913
imp 1914 89
imp 1915 297
all 1916
all 1917
s 1450
* 1919 5
s 1920
= 1046 1921
imp 1922 89
all 1923
imp 1924 89
* 1 1921
+ 1926 446
= 17 1927
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
imp 1925 1932
imp 1933 89
imp 1934 89
imp 1918 1935
imp 1936 89
imp 1937 89
imp 258 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
= 637 1424
imp 1947 89
all 1948
imp 1949 89
+ 1429 127
= 17 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1950 1956
imp 1957 89
imp 1958 89
imp 1421 1959
imp 1960 89
imp 1961 89
imp 258 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 1272
imp 1971 89
imp 1972 89
imp 1946 1973
imp 1974 89
imp 1975 89
imp 1911 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 642 1990
imp 1991 89
imp 1909 1992
imp 1993 89
* 1 380
= 1776 1995
imp 1994 1996
imp 1902 1997
+ 848 1
= 1999 446
imp 2000 89
all 2001
imp 2002 89
imp 2003 1306
+ 446 1
= 2005 590
imp 2006 89
all 2007
imp 2008 89
+ 765 112
= 2010 798
= 1046 1087
imp 2012 89
all 2013
imp 2014 89
+ 1092 446
= 17 2016
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
imp 2015 2021
imp 2022 89
imp 2023 89
imp 1083 2024
imp 2025 89
imp 2026 89
imp 258 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
= 637 1823
imp 2036 89
all 2037
imp 2038 89
+ 1828 127
= 17 2040
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
imp 2039 2045
imp 2046 89
imp 2047 89
imp 1821 2048
imp 2049 89
imp 2050 89
imp 258 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 1378
imp 2060 89
imp 2061 89
imp 2035 2062
imp 2063 89
imp 2064 89
imp 2011 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2009 2079
imp 2080 89
imp 2004 2081
imp 2082 89
s 848
+ 2084 1
= 2085 638
imp 2086 89
all 2087
imp 2088 89
imp 2089 191
= 1046 848
imp 2091 89
all 2092
imp 2093 89
+ 1222 112
= 2095 1187
s 1076
= 169 2097
imp 2098 89
all 2099
imp 2100 89
imp 2101 297
all 2102
all 2103
s 1085
* 2105 5
s 2106
= 1046 2107
imp 2108 89
all 2109
imp 2110 89
* 1 2107
+ 2112 446
= 17 2113
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
imp 2111 2118
imp 2119 89
imp 2120 89
imp 2104 2121
imp 2122 89
imp 2123 89
imp 258 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
= 637 1921
imp 2133 89
all 2134
imp 2135 89
+ 1926 127
= 17 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 2136 2142
imp 2143 89
imp 2144 89
imp 1918 2145
imp 2146 89
imp 2147 89
imp 258 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 2156 1272
imp 2157 89
imp 2158 89
imp 2132 2159
imp 2160 89
imp 2161 89
imp 2096 2162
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
imp 2094 2176
imp 2177 89
imp 2090 2178
imp 2179 89
* 1 636
= 952 2181
imp 2180 2182
imp 2083 2183
all 2184
= 1023 112
imp 2186 89
all 2187
imp 2188 89
imp 2189 1306
= 113 597
imp 2191 89
all 2192
imp 2193 89
= 1312 1036
imp 1075 1381
imp 2196 89
imp 2197 89
imp 2195 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2194 2212
imp 2213 89
imp 2190 2214
imp 2215 89
s 1022
+ 2217 1
= 2218 380
imp 2219 89
all 2220
imp 2221 89
imp 2222 191
= 740 1022
imp 2224 89
all 2225
imp 2226 89
= 1413 1321
s 1038
= 169 2229
imp 2230 89
all 2231
imp 2232 89
imp 2233 297
all 2234
all 2235
s 1048
* 2237 5
s 2238
= 1046 2239
imp 2240 89
all 2241
imp 2242 89
* 1 2239
+ 2244 446
= 17 2245
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
imp 2243 2250
imp 2251 89
imp 2252 89
imp 2236 2253
imp 2254 89
imp 2255 89
imp 258 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 1488
imp 2265 89
imp 2266 89
imp 2228 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2227 2281
imp 2282 89
imp 2223 2283
imp 2284 89
= 1120 1511
imp 2285 2286
imp 2216 2287
all 2288
all 2289
spec 1517 112 1523
spec 2290 17 2291
spec 2185 5 2292
spec 1998 127 2293
mp 1402 2294 1523
= 1904 5
imp 2296 89
all 2297
imp 2298 89
imp 2299 1519
= 8 638
imp 2301 89
all 2302
imp 2303 89
+ 127 112
= 2305 1222
= 169 798
imp 2307 89
all 2308
imp 2309 89
imp 2310 297
all 2311
all 2312
* 1022 5
s 2314
= 637 2315
imp 2316 89
all 2317
imp 2318 89
* 1 2315
+ 2320 127
= 17 2321
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
imp 2319 2326
imp 2327 89
imp 2328 89
imp 2313 2329
imp 2330 89
imp 2331 89
imp 258 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
* 59 798
= 2341 17
imp 2342 89
imp 1146 2343
imp 2344 89
imp 2345 89
imp 2340 2346
imp 2347 89
imp 2348 89
imp 1946 2349
imp 2350 89
imp 2351 89
imp 2306 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2304 2366
imp 2367 89
imp 2300 2368
imp 2369 89
= 1 380
= 380 1
+ 51 17
= 2373 446
imp 1589 2374
= 1030 51
imp 2376 89
all 2377
imp 2378 89
imp 2379 1807
imp 2380 89
imp 2375 2381
mp 2375 1523 1523
intro 2383
intro 2384
mp 2382 1523 2385
intro 2386
dne 2387
mp 1589 2388 1641
+ 17 51
+ 1 112
= 113 2391
spec 15 17 1523
spec 2392 51 2393
= 1 1644
= 1644 1
+ 17 0
s 2397
= 1653 193
add0 17
law 2400
refl 2398
law 2402
subst 2399 2397 17 2401 2403
addS 17 0
law 2405
subst 2396 2398 168 2404 2406
refl 2390
law 2408
subst 2395 2390 168 2407 2409
subst 2372 2390 2373 2394 2410
subst 2372 2373 446 2389 2411
refl 168
law 2413
subst 2371 168 446 2412 2414
= 7 597
imp 2416 89
all 2417
imp 2418 89
imp 2419 1519
+ 597 1
= 2421 5
imp 2422 89
all 2423
imp 2424 89
+ 1036 112
= 2426 127
= 1046 2315
imp 2428 89
all 2429
imp 2430 89
+ 2320 446
= 17 2432
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
imp 2431 2437
imp 2438 89
imp 2439 89
imp 2313 2440
imp 2441 89
imp 2442 89
imp 258 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
= 637 1050
imp 2452 89
all 2453
imp 2454 89
+ 1055 127
= 17 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2455 2461
imp 2462 89
imp 2463 89
imp 1045 2464
imp 2465 89
imp 2466 89
imp 258 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 2346
imp 2476 89
imp 2477 89
imp 2451 2478
imp 2479 89
imp 2480 89
imp 2427 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2425 2495
imp 2496 89
imp 2420 2497
imp 2498 89
subst 2499 1560 380 1672 1523
subst 2370 446 168 2415 2500
mp 1802 2295 2501
refl 1510
law 2503
subst 1777 1510 1553 2502 2504
subst 1556 1510 1554 1775 2505
= 1551 1521
* 127 446
refl 2508
law 2509
subst 2507 446 168 2415 2510
subst 1552 1553 1554 2506 2511
subst 1550 446 193 1523 2512
mp 1534 1548 2513
mp 1531 1523 2514
intro 2515
gen 2516
mp 1526 1529 2517
intro 2518
dne 2519
mp 1522 1523 2520
intro 2521
= 127 1
= 0 64
= 1 590
refl 446
law 2526
subst 2525 446 0 1523 2527
* 0 5
= 1 2529
spec 49 1 1523
refl 48
law 2532
subst 2530 48 0 2531 2533
subst 2524 0 446 2528 2534
s 1560
+ 2536 1
= 2537 446
imp 2538 89
all 2539
imp 2540 89
imp 2541 1576
= 2005 1560
imp 2543 89
all 2544
imp 2545 89
* 798 765
= 2010 2547
* 1076 1047
= 169 2549
imp 2550 89
all 2551
imp 2552 89
imp 2553 297
all 2554
all 2555
* 1084 1179
s 2557
* 2558 5
s 2559
= 1046 2560
imp 2561 89
all 2562
imp 2563 89
* 1 2560
+ 2565 446
= 17 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2564 2571
imp 2572 89
imp 2573 89
imp 2556 2574
imp 2575 89
imp 2576 89
imp 258 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
* 59 597
= 2586 17
imp 2587 89
imp 1146 2588
imp 2589 89
imp 2590 89
imp 2059 2591
imp 2592 89
imp 2593 89
imp 2585 2594
imp 2595 89
imp 2596 89
imp 2548 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2546 2611
imp 2612 89
imp 2542 2613
imp 2614 89
s 1564
+ 2616 1
= 2617 590
imp 2618 89
all 2619
imp 2620 89
imp 2621 191
= 1030 1564
imp 2623 89
all 2624
imp 2625 89
* 1036 798
= 1035 2627
* 1038 1076
= 169 2629
imp 2630 89
all 2631
imp 2632 89
imp 2633 297
all 2634
all 2635
* 1047 1084
s 2637
* 2638 5
s 2639
= 1046 2640
imp 2641 89
all 2642
imp 2643 89
* 1 2640
+ 2645 446
= 17 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2644 2651
imp 2652 89
imp 2653 89
imp 2636 2654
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
imp 1112 1272
imp 2666 89
imp 2667 89
imp 2665 2668
imp 2669 89
imp 2670 89
imp 2628 2671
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
imp 2626 2685
imp 2686 89
imp 2622 2687
imp 2688 89
imp 2689 191
imp 2621 2690
* 765 597
s 2692
+ 2693 1
= 2694 17
imp 2695 89
all 2696
imp 2697 89
imp 2698 191
= 25 2692
imp 2700 89
all 2701
imp 2702 89
* 1179 1036
= 1177 2704
v n16
* 2706 1038
= 169 2707
imp 2708 89
all 2709
imp 2710 89
imp 2711 297
all 2712
all 2713
s 2549
* 2715 5
s 2716
= 1046 2717
imp 2718 89
all 2719
imp 2720 89
* 1 2717
+ 2722 446
= 17 2723
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
imp 2721 2728
imp 2729 89
imp 2730 89
imp 2714 2731
imp 2732 89
imp 2733 89
imp 258 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 1275
imp 2743 89
imp 2744 89
imp 2705 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2703 2759
imp 2760 89
imp 2699 2761
imp 2762 89
imp 2763 191
imp 2698 2764
all 2765
* 446 127
spec 1300 2767 1523
spec 2766 127 2768
spec 2691 112 2769
= 7 590
imp 2771 89
all 2772
imp 2773 89
= 1 1560
* 1 446
= 2776 0
spec 49 127 1523
subst 2777 0 446 2528 2778
refl 2767
law 2780
subst 2775 2767 0 2779 2781
= 0 127
imp 2783 89
= 2 446
imp 2785 89
all 2786
imp 2787 89
spec 1616 127 1617
spec 97 127 1523
mp 2788 2789 2790
subst 191 0 127 1523 1623
mp 1028 1523 2792
intro 2793
mp 2784 2791 2794
subst 2774 0 2767 2782 2795
mp 2541 2770 2796
mp 2615 2797 1523
subst 2523 0 1521 2535 2798
mp 1522 1523 2799
intro 2800
mp 1520 2522 2801
intro 2802
dne 2803
intro 2804
intro 2805
intro 2806
intro 2807
intro 2808
gen 2809
gen 2810
gen 2811
gen 2812
gen 2813
gen 2814
intro 2815
imp 1305 89
= 1046 5
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
= 8 446
imp 2823 89
all 2824
imp 2825 89
imp 2822 2826
spec 240 112 1523
spec 2827 17 2828
mp 2817 2829 1523
* 5 380
= 1776 2831
= 740 1224
imp 2833 89
all 2834
imp 2835 89
+ 1229 112
= 17 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
imp 2836 2842
imp 2843 89
imp 2844 89
imp 1221 2845
imp 2846 89
imp 2847 89
imp 258 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
all 2857
spec 892 127 1523
* 638 112
* 17 636
= 2860 2861
* 848 127
* 112 638
= 2863 2864
imp 1146 89
all 2866
spec 892 17 1523
* 1022 446
* 127 848
= 2869 2870
= 69 193
imp 2872 89
all 2873
= 59 0
imp 2875 89
spec 198 59 1523
= 0 59
imp 326 1614
spec 189 0 1523
spec 2879 59 2880
= 313 148
imp 2882 89
all 2883
imp 2884 89
imp 326 2885
imp 571 2886
spec 333 5 1523
spec 2887 1 2888
= 740 1323
imp 2890 89
all 2891
imp 2892 89
+ 1328 112
= 17 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2893 2899
imp 2900 89
imp 2901 89
imp 1320 2902
imp 2903 89
imp 2904 89
imp 258 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 326
spec 991 590 1523
spec 2914 5 2915
mp 1372 2916 1523
mp 322 2889 2917
= 740 2315
imp 2919 89
all 2920
imp 2921 89
+ 2320 112
= 17 2923
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
imp 2922 2928
imp 2929 89
imp 2930 89
imp 2313 2931
imp 2932 89
imp 2933 89
imp 258 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 326
spec 991 112 1523
spec 2943 1 2944
mp 1146 2945 1523
mp 326 2918 2946
mp 330 2881 2947
= 1 69
refl 59
law 2950
subst 2949 59 0 1523 2951
mp 2878 2948 2952
intro 2953
mp 2876 2877 2954
* 1222 590
* 446 1022
= 2956 2957
* 2956 193
* 2957 193
= 2959 2960
* 1187 597
* 2962 193
* 590 1222
* 2964 193
= 2963 2965
= 2962 2964
imp 2966 2967
* 1321 765
* 2969 193
= 2970 221
= 2969 5
imp 2971 2972
all 2973
spec 229 2956 1523
spec 2974 2957 2975
spec 2968 1 2976
* 2962 1
* 2964 1
= 2978 2979
* 2962 430
= 2981 1
* 69 590
* 1222 2983
* 2957 69
* 430 597
* 1187 2986
= 2987 1
* 1222 112
* 1187 127
= 2990 1
* 1022 17
* 2992 5
* 2993 446
* 2989 17
* 2995 590
= 2996 1
* 17 446
* 5 2998
* 446 597
* 17 3000
* 5 3001
+ 2999 3002
* 2964 430
= 1 3004
= 3004 1
+ 446 3000
* 5 17
* 3007 3008
* 590 765
+ 590 3010
* 17 112
* 3011 3012
= 3013 1
* 446 3008
* 3000 3008
+ 3015 3016
* 590 3012
* 3010 3012
+ 3018 3019
= 3020 1
+ 2999 3016
* 112 590
* 17 3023
+ 3024 3019
+ 3024 1
= 3025 3026
= 3019 1
* 5 1680
* 446 3029
* 112 765
* 17 3031
* 590 3032
= 3033 1
* 446 1680
* 5 3035
* 590 3031
* 17 3037
= 3038 70
= 3037 1
* 2998 597
* 3023 1
* 112 1724
= 3042 3043
* 127 5
* 3045 1
* 127 59
= 3046 3047
all 3048
spec 86 17 1523
spec 3049 446 3050
spec 3044 597 3051
* 446 17
* 3053 597
* 590 112
* 3055 765
* 1 765
= 3056 3057
spec 1734 17 1735
refl 3054
law 3060
subst 3058 3053 2998 3059 3061
= 1 3056
* 3055 1
* 590 335
= 3064 3065
spec 1748 17 1749
spec 3066 597 3067
subst 3063 3054 3035 3068 3061
subst 3040 3054 3041 3062 3069
subst 3040 3041 3001 3052 3070
refl 3036
law 3072
subst 3039 3035 3001 3071 3073
* 1720 1680
spec 1726 1680 1727
* 1729 1680
* 1731 3031
* 1 3031
= 3078 3079
refl 3077
law 3081
subst 3080 1729 1720 1736 3082
= 1 3078
spec 1743 1680 1750
subst 3084 3077 3030 3085 3082
subst 3034 3077 3075 3083 3086
subst 3034 3075 3036 3076 3087
subst 3034 3036 3002 3074 3088
* 597 3008
* 446 3090
* 765 3012
* 590 3092
= 3093 1724
= 3092 1
* 5 1536
* 765 112
* 17 3097
= 3098 70
* 765 1
= 3100 3057
spec 66 597 1523
spec 3101 17 3102
refl 3096
law 3104
subst 3099 1536 1680 3103 3105
* 5 597
* 3107 17
* 17 765
* 3109 1
* 17 3100
= 3110 3111
spec 1700 597 1701
spec 3112 17 3113
* 1744 17
* 765 17
* 3116 112
* 1 112
= 3117 3118
spec 3101 5 3102
refl 3115
law 3121
subst 3119 1744 3107 3120 3122
= 1 3117
* 3116 1
* 765 70
= 3125 3126
* 798 5
* 3128 1
* 798 59
= 3129 3130
all 3131
spec 86 597 1523
spec 3132 5 3133
spec 3127 17 3134
subst 3124 3115 3090 3135 3122
subst 3095 3115 3108 3123 3136
subst 3095 3108 3096 3114 3137
subst 3095 3096 3029 3106 3138
refl 3091
law 3140
subst 3094 3090 3029 3139 3141
* 3010 1
* 590 3100
= 3143 3144
spec 1748 597 1749
spec 3145 3008 3146
subst 3028 3091 3030 3142 3147
subst 3028 3030 3002 3089 3148
refl 3022
law 3150
subst 3027 3016 3002 3149 3151
+ 1 3019
= 3020 3153
= 3018 1
* 5 3053
* 17 3055
= 3157 70
refl 3156
law 3159
subst 3158 3053 2998 3059 3160
* 1720 17
spec 1726 17 1727
* 1729 17
* 1731 112
= 3165 3118
refl 3164
law 3167
subst 3166 1729 1720 1736 3168
= 1 3165
spec 1743 17 1750
subst 3170 3164 3015 3171 3168
subst 3155 3164 3162 3169 3172
subst 3155 3162 3156 3163 3173
subst 3155 3156 2999 3161 3174
refl 3017
law 3176
subst 3154 3015 2999 3175 3177
subst 3021 3022 3003 3152 3178
* 3011 1
+ 1724 3143
= 3180 3181
+ 597 5
* 3183 1
+ 1686 59
= 3184 3185
all 3186
spec 80 446 1523
spec 3187 3000 3188
spec 3182 3008 3189
subst 3014 3017 3003 3179 3190
* 3007 69
* 3011 430
= 3193 3180
= 335 3118
spec 66 17 1523
spec 3195 5 3196
refl 3192
law 3198
subst 3194 69 3008 3197 3199
* 1 430
= 3004 3201
= 2964 1
+ 51 597
* 446 3204
+ 51 765
* 590 3206
= 3207 1
* 446 51
+ 3209 3000
* 590 51
+ 3211 3010
+ 1 3010
= 3212 3213
spec 53 446 1523
refl 3210
law 3216
subst 3214 3209 446 3215 3217
* 590 313
+ 3211 1724
= 3219 3220
* 597 8
+ 1744 1686
= 3222 3223
all 3224
spec 74 446 1523
spec 3225 51 3226
spec 3221 597 3227
subst 3208 3210 3007 3218 3228
= 2964 1724
= 1222 1
+ 597 51
+ 765 1
+ 1 765
= 3233 3234
spec 15 597 1523
spec 3235 51 3236
+ 765 51
= 1 3238
= 3238 1
+ 597 0
s 3241
+ 765 0
s 3243
= 3244 193
add0 597
law 3246
refl 3242
law 3248
subst 3245 3241 597 3247 3249
addS 597 0
law 3251
subst 3240 3242 1022 3250 3252
refl 3232
law 3254
subst 3239 3232 1022 3253 3255
subst 3231 3232 3204 3237 3256
refl 2957
law 3258
subst 3230 1022 3204 3257 3259
subst 3203 3205 3007 3229 3260
refl 2985
law 3262
subst 3202 2957 3007 3261 3263
subst 3006 3192 3009 3200 3264
subst 3006 3009 3003 3191 3265
subst 3005 2985 3003 3266 3263
+ 3008 3029
* 3268 446
+ 3012 3032
* 3270 590
= 3271 1
* 3008 446
* 3029 446
+ 3273 3274
* 3012 590
* 3032 590
+ 3276 3277
= 3278 1
+ 2999 3274
+ 3024 3277
= 3281 3026
= 3277 1
* 1680 446
* 5 3284
* 3031 590
* 17 3286
= 3287 70
= 3286 1
* 597 446
* 17 3290
* 765 590
* 112 3292
= 3293 335
spec 3101 446 3102
refl 3291
law 3296
subst 3294 3290 3000 3295 3297
* 3031 1
* 112 3100
= 3299 3300
spec 3049 597 3050
spec 3301 446 3302
subst 3289 3291 3001 3298 3303
refl 3285
law 3305
subst 3288 3284 3001 3304 3306
* 3032 1
* 17 3299
= 3308 3309
spec 1700 1680 1701
spec 3310 446 3311
subst 3283 3285 3002 3307 3312
refl 3280
law 3314
subst 3282 3274 3002 3313 3315
+ 1 3277
= 3278 3317
* 3012 1
* 17 335
= 3319 3320
spec 1700 17 1701
spec 3321 446 3322
refl 3275
law 3324
subst 3318 3273 2999 3323 3325
subst 3279 3280 3003 3316 3326
* 3270 1
+ 3319 3308
= 3328 3329
* 112 127
+ 3331 5
* 3332 1
* 3331 1
+ 3334 59
= 3333 3335
all 3336
spec 80 3008 1523
spec 3337 3029 3338
spec 3330 446 3339
subst 3272 3275 3003 3327 3340
= 2996 1705
= 2995 1
+ 17 1680
* 3344 5
+ 112 3031
* 3346 17
= 3347 1
* 1680 5
+ 69 3349
* 3031 17
+ 430 3351
= 3352 1
+ 3008 3349
+ 3012 3351
+ 3012 1
= 3355 3356
= 3351 1
* 17 3107
* 112 3109
= 3360 1
* 3008 597
spec 3321 597 3322
* 69 597
* 430 765
= 3365 3057
refl 3364
law 3367
subst 3366 69 3008 3197 3368
= 1 3365
* 430 1
* 112 70
= 3371 3372
spec 3049 5 3050
spec 3373 597 3374
subst 3370 3364 3359 3375 3368
subst 3361 3364 3362 3369 3376
subst 3361 3362 3029 3363 3377
* 17 1744
* 112 3116
= 3380 335
refl 3379
law 3382
subst 3381 1744 3107 3120 3383
spec 3301 5 3302
subst 3358 3379 3359 3384 3385
subst 3358 3359 3029 3378 3386
refl 3354
law 3388
subst 3357 3349 3029 3387 3389
+ 1 3351
= 3352 3391
refl 3350
law 3393
subst 3392 69 3008 3197 3394
subst 3353 3354 3268 3390 3395
* 3346 1
+ 335 3299
= 3397 3398
+ 127 5
* 3400 1
* 127 1
+ 3402 59
= 3401 3403
all 3404
spec 80 17 1523
spec 3405 1680 3406
spec 3399 5 3407
subst 3348 3350 3268 3396 3408
= 2995 1557
= 2989 1
* 3204 17
* 3206 112
= 3413 1
* 51 17
+ 3415 1536
* 51 112
+ 3417 3097
= 3418 1
+ 17 1536
+ 112 3097
= 3421 113
refl 3420
law 3423
subst 3422 1536 1680 3103 3424
+ 1 3097
= 3418 3426
spec 56 17 1523
refl 3416
law 3429
subst 3427 3415 17 3428 3430
subst 3419 3420 3344 3425 3431
* 3206 1
+ 55 3100
= 3433 3434
+ 51 5
* 3436 1
+ 55 59
= 3437 3438
all 3439
spec 80 51 1523
spec 3440 597 3441
spec 3435 17 3442
subst 3414 3416 3344 3432 3443
= 2989 3118
refl 2992
law 3446
subst 3445 1022 3204 3257 3447
subst 3411 3412 3344 3444 3448
refl 2993
law 3450
subst 3410 2992 3344 3449 3451
subst 3343 3345 3268 3409 3452
refl 2994
law 3454
subst 3342 2993 3268 3453 3455
subst 2997 3269 3003 3341 3456
subst 2997 3003 2985 3267 3457
= 1 2996
* 1321 446
s 3460
+ 3461 1
= 3462 1424
imp 3463 89
all 3464
imp 3465 89
+ 1429 3460
= 17 3467
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
imp 3466 3472
imp 3473 89
imp 3474 89
imp 1421 3475
imp 3476 89
imp 3477 89
imp 258 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
* 1450 590
s 3487
+ 3488 1
= 3489 1921
imp 3490 89
all 3491
imp 3492 89
+ 1926 3487
= 17 3494
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 3493 3499
imp 3500 89
imp 3501 89
imp 1918 3502
imp 3503 89
imp 3504 89
imp 258 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
+ 1022 127
= 3514 1222
+ 1458 1
= 3516 1222
imp 3517 89
all 3518
imp 3519 89
imp 3520 1519
+ 1222 1
= 3522 1187
imp 3523 89
all 3524
imp 3525 89
+ 1450 112
= 3527 1085
v n17
s 3529
= 169 3530
imp 3531 89
all 3532
imp 3533 89
imp 3534 297
all 3535
all 3536
s 2229
* 3538 5
s 3539
= 1046 3540
imp 3541 89
all 3542
imp 3543 89
* 1 3540
+ 3545 446
= 17 3546
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
imp 3544 3551
imp 3552 89
imp 3553 89
imp 3537 3554
imp 3555 89
imp 3556 89
imp 258 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
s 2706
= 169 3566
imp 3567 89
all 3568
imp 3569 89
imp 3570 297
all 3571
all 3572
s 2097
* 3574 5
s 3575
= 637 3576
imp 3577 89
all 3578
imp 3579 89
* 1 3576
+ 3581 127
= 17 3582
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 3580 3587
imp 3588 89
imp 3589 89
imp 3573 3590
imp 3591 89
imp 3592 89
imp 258 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 2346
imp 3602 89
imp 3603 89
imp 3565 3604
imp 3605 89
imp 3606 89
imp 3528 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3526 3621
imp 3622 89
imp 3521 3623
imp 3624 89
+ 1422 1
= 3626 1187
imp 3627 89
all 3628
imp 3629 89
imp 3630 1621
+ 1187 1
= 3632 1321
imp 3633 89
all 3634
imp 3635 89
+ 1085 112
= 3637 1048
v n18
s 3639
= 169 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 297
all 3645
all 3646
s 3566
* 3648 5
s 3649
= 1046 3650
imp 3651 89
all 3652
imp 3653 89
* 1 3650
+ 3655 446
= 17 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 3654 3661
imp 3662 89
imp 3663 89
imp 3647 3664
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
= 637 3540
imp 3676 89
all 3677
imp 3678 89
+ 3545 127
= 17 3680
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 3679 3685
imp 3686 89
imp 3687 89
imp 3537 3688
imp 3689 89
imp 3690 89
imp 258 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
* 59 1036
= 3700 17
imp 3701 89
imp 1146 3702
imp 3703 89
imp 3704 89
imp 3699 3705
imp 3706 89
imp 3707 89
imp 3675 3708
imp 3709 89
imp 3710 89
imp 3638 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3636 3725
imp 3726 89
imp 3631 3727
imp 3728 89
+ 1222 446
= 3730 1187
* 1085 597
s 3732
+ 3733 1
= 3734 2107
imp 3735 89
all 3736
imp 3737 89
+ 2112 3732
= 17 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 3738 3744
imp 3745 89
imp 3746 89
imp 2104 3747
imp 3748 89
imp 3749 89
imp 258 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
* 2989 1
* 3759 590
= 3760 2990
imp 2856 3761
imp 3513 3762
imp 3758 3763
imp 3731 3764
imp 3729 3765
+ 1919 1
= 3767 1321
imp 3768 89
all 3769
imp 3770 89
= 597 0
imp 3771 3772
+ 1321 1
= 3774 1450
imp 3775 89
all 3776
imp 3777 89
+ 1048 112
= 3779 2097
v n19
s 3781
= 169 3782
imp 3783 89
all 3784
imp 3785 89
imp 3786 297
all 3787
all 3788
s 3530
* 3790 5
s 3791
= 1046 3792
imp 3793 89
all 3794
imp 3795 89
* 1 3792
+ 3797 446
= 17 3798
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
imp 3796 3803
imp 3804 89
imp 3805 89
imp 3789 3806
imp 3807 89
imp 3808 89
imp 258 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
= 637 3650
imp 3818 89
all 3819
imp 3820 89
+ 3655 127
= 17 3822
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
imp 3821 3827
imp 3828 89
imp 3829 89
imp 3647 3830
imp 3831 89
imp 3832 89
imp 258 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
* 59 1179
= 3842 17
imp 3843 89
imp 1146 3844
imp 3845 89
imp 3846 89
imp 3841 3847
imp 3848 89
imp 3849 89
imp 3817 3850
imp 3851 89
imp 3852 89
imp 3780 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3778 3867
imp 3868 89
imp 3773 3869
imp 3870 89
+ 1187 590
= 3872 1321
* 1048 765
s 3874
+ 3875 1
= 3876 2239
imp 3877 89
all 3878
imp 3879 89
+ 2244 3874
= 17 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 3880 3886
imp 3887 89
imp 3888 89
imp 2236 3889
imp 3890 89
imp 3891 89
imp 258 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
= 637 2107
imp 3901 89
all 3902
imp 3903 89
+ 2112 127
= 17 3905
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
imp 3904 3910
imp 3911 89
imp 3912 89
imp 2104 3913
imp 3914 89
imp 3915 89
imp 258 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
= 740 1189
imp 3925 89
all 3926
imp 3927 89
+ 1194 112
= 17 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 3928 3934
imp 3935 89
imp 3936 89
imp 1186 3937
imp 3938 89
imp 3939 89
imp 258 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
= 2586 3460
imp 3948 3949
imp 3924 3950
imp 3900 3951
imp 3873 3952
imp 3871 3953
all 3954
+ 2105 1
= 3956 1450
imp 3957 89
all 3958
imp 3959 89
= 765 0
imp 3960 3961
+ 1450 1
= 3963 1085
imp 3964 89
all 3965
imp 3966 89
+ 2097 112
= 3968 2229
v n20
s 3970
= 169 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 297
all 3976
all 3977
s 3640
* 3979 5
s 3980
= 1046 3981
imp 3982 89
all 3983
imp 3984 89
* 1 3981
+ 3986 446
= 17 3987
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
imp 3985 3992
imp 3993 89
imp 3994 89
imp 3978 3995
imp 3996 89
imp 3997 89
imp 258 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
= 637 3792
imp 4007 89
all 4008
imp 4009 89
+ 3797 127
= 17 4011
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
imp 4010 4016
imp 4017 89
imp 4018 89
imp 3789 4019
imp 4020 89
imp 4021 89
imp 258 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
* 59 1084
= 4031 17
imp 4032 89
imp 1146 4033
imp 4034 89
imp 4035 89
imp 4030 4036
imp 4037 89
imp 4038 89
imp 4006 4039
imp 4040 89
imp 4041 89
imp 3969 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 3967 4056
imp 4057 89
imp 3962 4058
imp 4059 89
+ 1321 597
= 4061 1450
= 1046 3576
imp 4063 89
all 4064
imp 4065 89
+ 3581 446
= 17 4067
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 4066 4072
imp 4073 89
imp 4074 89
imp 3573 4075
imp 4076 89
imp 4077 89
imp 258 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
= 637 2239
imp 4087 89
all 4088
imp 4089 89
+ 2244 127
= 17 4091
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
imp 4090 4096
imp 4097 89
imp 4098 89
imp 2236 4099
imp 4100 89
imp 4101 89
imp 258 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 2913 1148
imp 4110 4111
imp 4086 4112
imp 4062 4113
imp 4060 4114
all 4115
all 4116
+ 2237 1
= 4118 1085
imp 4119 89
all 4120
imp 4121 89
= 798 0
imp 4122 4123
+ 1085 1
= 4125 1048
imp 4126 89
all 4127
imp 4128 89
+ 2229 112
= 4130 3566
v n21
s 4132
= 169 4133
imp 4134 89
all 4135
imp 4136 89
imp 4137 297
all 4138
all 4139
s 3782
* 4141 5
s 4142
= 1046 4143
imp 4144 89
all 4145
imp 4146 89
* 1 4143
+ 4148 446
= 17 4149
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
imp 4147 4154
imp 4155 89
imp 4156 89
imp 4140 4157
imp 4158 89
imp 4159 89
imp 258 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
= 637 3981
imp 4169 89
all 4170
imp 4171 89
+ 3986 127
= 17 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 4172 4178
imp 4179 89
imp 4180 89
imp 3978 4181
imp 4182 89
imp 4183 89
imp 258 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
* 59 1047
= 4193 17
imp 4194 89
imp 1146 4195
imp 4196 89
imp 4197 89
imp 4192 4198
imp 4199 89
imp 4200 89
imp 4168 4201
imp 4202 89
imp 4203 89
imp 4131 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4129 4218
imp 4219 89
imp 4124 4220
imp 4221 89
imp 1146 2342
imp 3601 4223
imp 3565 4224
imp 3528 4225
imp 4222 4226
all 4227
all 4228
all 4229
+ 3574 1
= 4231 1048
imp 4232 89
all 4233
imp 4234 89
imp 4235 1028
+ 1048 1
= 4237 2097
imp 4238 89
all 4239
imp 4240 89
+ 3566 112
= 4242 3530
v n22
s 4244
= 169 4245
imp 4246 89
all 4247
imp 4248 89
imp 4249 297
all 4250
all 4251
s 3971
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
= 637 4143
imp 4281 89
all 4282
imp 4283 89
+ 4148 127
= 17 4285
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 4284 4290
imp 4291 89
imp 4292 89
imp 4140 4293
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
imp 4304 1152
imp 4305 89
imp 4306 89
imp 4280 4307
imp 4308 89
imp 4309 89
imp 4243 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4241 4324
imp 4325 89
imp 4236 4326
imp 4327 89
imp 3699 1252
imp 3675 4329
imp 3638 4330
imp 4328 4331
all 4332
all 4333
all 4334
all 4335
+ 3538 1
= 4337 590
imp 4338 89
all 4339
imp 4340 89
imp 4341 1028
= 1030 2229
imp 4343 89
all 4344
imp 4345 89
= 1035 3640
v n23
s 4348
= 169 4349
imp 4350 89
all 4351
imp 4352 89
imp 4353 297
all 4354
all 4355
s 4133
* 4357 5
s 4358
= 1046 4359
imp 4360 89
all 4361
imp 4362 89
* 1 4359
+ 4364 446
= 17 4365
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
imp 4363 4370
imp 4371 89
imp 4372 89
imp 4356 4373
imp 4374 89
imp 4375 89
imp 258 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4384 1155
imp 4385 89
imp 4386 89
imp 4347 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4346 4401
imp 4402 89
imp 4342 4403
imp 4404 89
= 1177 2097
imp 3817 1253
imp 4406 4407
imp 4405 4408
all 4409
all 4410
all 4411
all 4412
all 4413
spec 1262 1222 1523
spec 4414 1022 4415
spec 4336 446 4416
spec 4230 127 4417
spec 4117 2989 4418
spec 3955 2992 4419
spec 3766 5 4420
mp 3625 4421 1523
= 3730 1
+ 597 127
s 4424
+ 765 446
s 4426
= 4427 193
refl 4425
law 4429
subst 4428 4424 765 1523 4430
+ 127 597
+ 51 4432
= 1 4427
= 4427 1
+ 4432 51
+ 446 765
+ 4437 51
= 4438 1
+ 127 3204
+ 446 313
+ 51 2005
= 4441 4442
+ 590 8
+ 5 1030
= 4444 4445
all 4446
spec 34 127 1523
spec 4447 51 4448
spec 4443 597 4449
+ 127 3232
+ 446 3238
= 4452 2005
refl 4451
law 4454
subst 4453 3232 3204 3237 4455
+ 4437 1
+ 446 3233
= 4457 4458
+ 590 5
+ 4460 1
= 4461 4444
all 4462
spec 23 127 1523
spec 4463 597 4464
spec 4459 51 4465
subst 4439 4451 4440 4456 4466
subst 4439 4440 4433 4450 4467
s 4432
= 1 4438
+ 4432 0
s 4471
+ 4437 0
s 4473
= 4474 193
add0 4432
law 4476
refl 4472
law 4478
subst 4475 4471 4432 4477 4479
addS 4432 0
law 4481
subst 4439 4472 4469 4480 4482
refl 4436
law 4484
subst 4470 4436 4469 4483 4485
spec 3235 127 3236
subst 4428 4424 4432 4487 4430
subst 4435 4469 4436 4486 4488
subst 4435 4436 4433 4468 4489
subst 4434 4425 4433 4490 4430
+ 3204 127
+ 3206 446
= 4493 1
+ 51 4424
+ 51 4426
= 4496 313
refl 4495
law 4498
subst 4497 4424 4432 4487 4499
+ 3206 1
+ 51 3233
= 4501 4502
+ 3436 1
+ 51 8
= 4504 4505
all 4506
spec 23 51 1523
spec 4507 597 4508
spec 4503 127 4509
subst 4494 4495 4433 4500 4510
+ 1 446
= 3730 4512
refl 3514
law 4514
subst 4513 1022 3204 3257 4515
subst 4423 4492 4433 4511 4516
subst 4423 4433 4425 4491 4517
subst 4423 4425 1222 4431 4518
mp 3515 4422 4519
= 1999 1823
imp 4521 89
all 4522
imp 4523 89
+ 1828 590
= 17 4525
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 4524 4530
imp 4531 89
imp 4532 89
imp 1821 4533
imp 4534 89
imp 4535 89
imp 258 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
= 740 1087
imp 4545 89
all 4546
imp 4547 89
+ 1092 112
= 17 4549
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
imp 4548 4554
imp 4555 89
imp 4556 89
imp 1083 4557
imp 4558 89
imp 4559 89
imp 258 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
* 1085 112
s 4569
+ 4570 1
= 4571 2107
imp 4572 89
all 4573
imp 4574 89
+ 2112 4569
= 17 4576
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 4575 4581
imp 4582 89
imp 4583 89
imp 2104 4584
imp 4585 89
imp 4586 89
imp 258 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4568 4595
spec 888 765 1523
spec 4596 112 4597
mp 4544 4598 1523
mp 3513 4520 4599
= 740 1823
imp 4601 89
all 4602
imp 4603 89
+ 1828 112
= 17 4605
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
imp 4604 4610
imp 4611 89
imp 4612 89
imp 1821 4613
imp 4614 89
imp 4615 89
imp 258 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
* 1450 112
s 4625
+ 4626 1
= 4627 1921
imp 4628 89
all 4629
imp 4630 89
+ 1926 4625
= 17 4632
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
imp 4631 4637
imp 4638 89
imp 4639 89
imp 1918 4640
imp 4641 89
imp 4642 89
imp 258 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4624 4651
spec 888 597 1523
spec 4652 17 4653
mp 1348 4654 1523
mp 3486 4600 4655
mp 2340 4656 1523
subst 3459 2994 2989 4657 3455
subst 2991 2994 2985 3458 4658
* 1187 1
= 2987 4660
= 4424 765
= 3632 765
imp 4663 89
all 4664
imp 4665 89
imp 4666 1621
= 3233 798
imp 4668 89
all 4669
imp 4670 89
+ 1179 112
= 4672 1084
= 169 3529
imp 4674 89
all 4675
imp 4676 89
imp 4677 297
all 4678
all 4679
* 2229 5
s 4681
= 1046 4682
imp 4683 89
all 4684
imp 4685 89
* 1 4682
+ 4687 446
= 17 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 4686 4693
imp 4694 89
imp 4695 89
imp 4680 4696
imp 4697 89
imp 4698 89
imp 258 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
= 169 2706
imp 4708 89
all 4709
imp 4710 89
imp 4711 297
all 4712
all 4713
* 2097 5
s 4715
= 637 4716
imp 4717 89
all 4718
imp 4719 89
* 1 4716
+ 4721 127
= 17 4722
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
imp 4720 4727
imp 4728 89
imp 4729 89
imp 4714 4730
imp 4731 89
imp 4732 89
imp 258 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 3705
imp 4742 89
imp 4743 89
imp 4707 4744
imp 4745 89
imp 4746 89
imp 4673 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4671 4761
imp 4762 89
imp 4667 4763
imp 4764 89
= 3774 798
imp 4766 89
all 4767
imp 4768 89
imp 4769 3772
+ 798 1
= 4771 1036
imp 4772 89
all 4773
imp 4774 89
+ 1084 112
= 4776 1047
= 169 3639
imp 4778 89
all 4779
imp 4780 89
imp 4781 297
all 4782
all 4783
* 3566 5
s 4785
= 1046 4786
imp 4787 89
all 4788
imp 4789 89
* 1 4786
+ 4791 446
= 17 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 4790 4797
imp 4798 89
imp 4799 89
imp 4784 4800
imp 4801 89
imp 4802 89
imp 258 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
= 637 4682
imp 4812 89
all 4813
imp 4814 89
+ 4687 127
= 17 4816
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
imp 4815 4821
imp 4822 89
imp 4823 89
imp 4680 4824
imp 4825 89
imp 4826 89
imp 258 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 3847
imp 4836 89
imp 4837 89
imp 4811 4838
imp 4839 89
imp 4840 89
imp 4777 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4775 4855
imp 4856 89
imp 4770 4857
imp 4858 89
= 4426 798
= 1023 1087
imp 4861 89
all 4862
imp 4863 89
+ 1092 597
= 17 4865
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
imp 4864 4870
imp 4871 89
imp 4872 89
imp 1083 4873
imp 4874 89
imp 4875 89
imp 258 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
* 335 597
= 4885 127
imp 2856 4886
imp 4544 4887
imp 4884 4888
imp 4860 4889
imp 4859 4890
= 3963 1036
imp 4892 89
all 4893
imp 4894 89
imp 4895 3961
+ 1036 1
= 4897 1179
imp 4898 89
all 4899
imp 4900 89
+ 1047 112
= 4902 1076
= 169 3781
imp 4904 89
all 4905
imp 4906 89
imp 4907 297
all 4908
all 4909
* 3530 5
s 4911
= 1046 4912
imp 4913 89
all 4914
imp 4915 89
* 1 4912
+ 4917 446
= 17 4918
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
imp 4916 4923
imp 4924 89
imp 4925 89
imp 4910 4926
imp 4927 89
imp 4928 89
imp 258 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
= 637 4786
imp 4938 89
all 4939
imp 4940 89
+ 4791 127
= 17 4942
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
imp 4941 4947
imp 4948 89
imp 4949 89
imp 4784 4950
imp 4951 89
imp 4952 89
imp 258 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 4036
imp 4962 89
imp 4963 89
imp 4937 4964
imp 4965 89
imp 4966 89
imp 4903 4967
imp 4968 89
imp 4969 89
all 4970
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
imp 4901 4981
imp 4982 89
imp 4896 4983
imp 4984 89
+ 798 590
= 4986 1036
= 3522 1050
imp 4988 89
all 4989
imp 4990 89
+ 1055 765
= 17 4992
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
imp 4991 4997
imp 4998 89
imp 4999 89
imp 1045 5000
imp 5001 89
imp 5002 89
imp 258 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
= 1147 446
imp 3948 5012
imp 1112 5013
imp 5011 5014
imp 4987 5015
imp 4985 5016
all 5017
= 4125 1179
imp 5019 89
all 5020
imp 5021 89
imp 5022 4123
+ 1179 1
= 5024 1084
imp 5025 89
all 5026
imp 5027 89
+ 1076 112
= 5029 1038
= 169 3970
imp 5031 89
all 5032
imp 5033 89
imp 5034 297
all 5035
all 5036
* 3640 5
s 5038
= 1046 5039
imp 5040 89
all 5041
imp 5042 89
* 1 5039
+ 5044 446
= 17 5045
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 5043 5050
imp 5051 89
imp 5052 89
imp 5037 5053
imp 5054 89
imp 5055 89
imp 258 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
= 637 4912
imp 5065 89
all 5066
imp 5067 89
+ 4917 127
= 17 5069
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
imp 5068 5074
imp 5075 89
imp 5076 89
imp 4910 5077
imp 5078 89
imp 5079 89
imp 258 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 4198
imp 5089 89
imp 5090 89
imp 5064 5091
imp 5092 89
imp 5093 89
imp 5030 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 5028 5108
imp 5109 89
imp 5023 5110
imp 5111 89
+ 1036 597
= 5113 1179
= 1046 4716
imp 5115 89
all 5116
imp 5117 89
+ 4721 446
= 17 5119
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 5118 5124
imp 5125 89
imp 5126 89
imp 4714 5127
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
imp 2913 2342
imp 2475 5139
imp 5138 5140
imp 5114 5141
imp 5112 5142
all 5143
all 5144
= 4237 1084
imp 5146 89
all 5147
imp 5148 89
= 1036 0
imp 5149 5150
+ 1084 1
= 5152 1047
imp 5153 89
all 5154
imp 5155 89
+ 1038 112
= 5157 2706
= 169 4132
imp 5159 89
all 5160
imp 5161 89
imp 5162 297
all 5163
all 5164
* 3782 5
s 5166
= 1046 5167
imp 5168 89
all 5169
imp 5170 89
* 1 5167
+ 5172 446
= 17 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5171 5178
imp 5179 89
imp 5180 89
imp 5165 5181
imp 5182 89
imp 5183 89
imp 258 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
= 637 5039
imp 5193 89
all 5194
imp 5195 89
+ 5044 127
= 17 5197
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
imp 5196 5202
imp 5203 89
imp 5204 89
imp 5037 5205
imp 5206 89
imp 5207 89
imp 258 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
* 59 1076
= 5217 17
imp 5218 89
imp 1146 5219
imp 5220 89
imp 5221 89
imp 5216 5222
imp 5223 89
imp 5224 89
imp 5192 5225
imp 5226 89
imp 5227 89
imp 5158 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5156 5242
imp 5243 89
imp 5151 5244
imp 5245 89
imp 1146 3701
imp 4741 5247
imp 4707 5248
imp 4673 5249
imp 5246 5250
all 5251
all 5252
all 5253
+ 2097 1
= 5255 1047
imp 5256 89
all 5257
imp 5258 89
imp 5259 1028
+ 1047 1
= 5261 1076
imp 5262 89
all 5263
imp 5264 89
+ 2706 112
= 5266 3529
= 169 4244
imp 5268 89
all 5269
imp 5270 89
imp 5271 297
all 5272
all 5273
* 3971 5
s 5275
= 1046 5276
imp 5277 89
all 5278
imp 5279 89
* 1 5276
+ 5281 446
= 17 5282
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
imp 5280 5287
imp 5288 89
imp 5289 89
imp 5274 5290
imp 5291 89
imp 5292 89
imp 258 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
= 637 5167
imp 5302 89
all 5303
imp 5304 89
+ 5172 127
= 17 5306
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 5305 5311
imp 5312 89
imp 5313 89
imp 5165 5314
imp 5315 89
imp 5316 89
imp 258 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 1152
imp 5326 89
imp 5327 89
imp 5301 5328
imp 5329 89
imp 5330 89
imp 5267 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5265 5345
imp 5346 89
imp 5260 5347
imp 5348 89
imp 4835 1252
imp 4811 5350
imp 4777 5351
imp 5349 5352
all 5353
all 5354
all 5355
all 5356
+ 2229 1
= 5358 590
imp 5359 89
all 5360
imp 5361 89
imp 5362 1028
= 1030 1038
imp 5364 89
all 5365
imp 5366 89
= 1035 3639
= 169 4348
imp 5369 89
all 5370
imp 5371 89
imp 5372 297
all 5373
all 5374
* 4133 5
s 5376
= 1046 5377
imp 5378 89
all 5379
imp 5380 89
* 1 5377
+ 5382 446
= 17 5383
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 5381 5388
imp 5389 89
imp 5390 89
imp 5375 5391
imp 5392 89
imp 5393 89
imp 258 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 1155
imp 5403 89
imp 5404 89
imp 5368 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5367 5419
imp 5420 89
imp 5363 5421
imp 5422 89
= 1177 1076
imp 4937 1253
imp 5424 5425
imp 5423 5426
all 5427
all 5428
all 5429
all 5430
all 5431
spec 1262 765 1523
spec 5432 597 5433
spec 5357 590 5434
spec 5254 127 5435
spec 5145 112 5436
spec 5018 17 5437
spec 4891 5 5438
mp 4765 5439 1523
mp 4662 5440 1523
mp 4544 5441 1523
mp 1348 5442 1523
mp 2340 5443 1523
refl 2984
law 5445
subst 4661 2983 112 5444 5446
subst 2988 2989 2985 4659 5447
* 5 1722
* 17 3010
* 5 5450
+ 5449 5451
= 1 2987
* 3206 5449
+ 51 798
* 112 597
* 17 5456
* 5455 5457
= 5458 1
* 51 5449
* 765 5449
+ 5460 5461
* 51 5457
* 798 5457
+ 5463 5464
= 5465 1
+ 5449 5461
+ 5457 5464
+ 5457 1
= 5468 5469
= 5464 1
* 765 1722
* 5 5472
* 798 5456
* 17 5474
= 5475 70
= 5474 1
* 17 3292
* 798 597
* 112 5479
= 5480 335
* 798 1
* 1 798
= 5482 5483
spec 66 765 1523
spec 5484 590 5485
refl 5478
law 5487
subst 5481 3292 3010 5486 5488
* 3109 590
* 112 798
* 5491 1
* 112 5482
= 5492 5493
spec 3049 765 3050
spec 5494 590 5495
* 3116 590
* 798 112
* 5498 597
= 5499 1687
spec 5484 17 5485
refl 5497
law 5502
subst 5500 3116 3109 5501 5503
= 1 5499
* 5498 1
* 798 335
= 5506 5507
* 1036 5
* 5509 1
* 1036 59
= 5510 5511
all 5512
spec 86 765 1523
spec 5513 17 5514
spec 5508 590 5515
subst 5505 5497 5472 5516 5503
subst 5477 5497 5490 5504 5517
subst 5477 5490 5478 5496 5518
subst 5477 5478 5450 5489 5519
refl 5473
law 5521
subst 5476 5472 5450 5520 5522
* 5 765
* 5524 1722
* 17 798
* 5526 1
* 17 5482
= 5527 5528
spec 1700 765 1701
spec 5529 1722 5530
* 1598 1722
* 798 17
* 5533 5456
* 1 5456
= 5534 5535
spec 5484 5 5485
refl 5532
law 5538
subst 5536 1598 5524 5537 5539
= 1 5534
* 5533 1
* 798 70
= 5542 5543
spec 5513 5 5514
spec 5544 1722 5545
subst 5541 5532 5461 5546 5539
subst 5471 5532 5525 5540 5547
subst 5471 5525 5473 5531 5548
subst 5471 5473 5451 5523 5549
refl 5467
law 5551
subst 5470 5461 5451 5550 5552
+ 1 5464
= 5465 5554
spec 56 5449 1523
refl 5462
law 5557
subst 5555 5460 5449 5556 5558
subst 5466 5467 5452 5553 5559
* 5455 1
+ 55 5482
= 5561 5562
spec 3440 765 3441
spec 5563 5449 5564
subst 5459 5462 5452 5560 5565
* 3206 2983
* 5455 2986
= 5568 5561
= 2986 1
* 3008 590
spec 3321 590 3322
= 2986 1687
refl 2983
law 5574
subst 5573 69 3008 3197 5575
subst 5570 5571 5449 5572 5576
refl 5567
law 5578
subst 5569 2983 5449 5577 5579
* 1 2986
= 2987 5581
= 1187 1
+ 1 798
= 4771 5584
spec 15 765 1523
spec 5585 51 5586
+ 798 51
= 1 5588
= 5588 1
+ 798 0
s 5591
= 5592 193
add0 765
law 5594
refl 3244
law 5596
subst 5593 3243 765 5595 5597
addS 765 0
law 5599
subst 5590 3244 1222 5598 5600
refl 3238
law 5602
subst 5589 3238 1222 5601 5603
subst 5583 3238 3206 5587 5604
subst 5582 1222 3206 5605 5446
subst 2988 5567 5454 5580 5606
subst 2988 5454 5452 5566 5607
subst 5453 2984 5452 5608 5446
* 3011 3008
* 597 798
+ 597 5611
* 5612 3012
= 5613 1
* 590 3008
* 3010 3008
+ 5615 5616
* 597 3012
* 5611 3012
+ 5618 5619
= 5620 1
+ 5449 5616
+ 5457 5619
= 5623 5469
= 5619 1
* 5 3109
* 590 5626
* 17 5491
* 597 5628
= 5629 1
* 590 3109
* 5 5631
* 597 5491
* 17 5633
= 5634 70
= 5633 1
* 1722 765
* 5456 1
* 112 1686
= 5638 5639
spec 3049 590 3050
spec 5640 765 5641
* 1731 765
* 597 112
* 5644 798
= 5645 5483
spec 1688 17 1689
refl 5643
law 5648
subst 5646 1731 1722 5647 5649
= 1 5645
* 5644 1
* 597 335
= 5652 5653
* 1598 1
* 765 59
= 5655 5656
all 5657
spec 86 590 1523
spec 5658 17 5659
spec 5654 765 5660
subst 5651 5643 5631 5661 5649
subst 5636 5643 5637 5650 5662
subst 5636 5637 5450 5642 5663
refl 5632
law 5665
subst 5635 5631 5450 5664 5666
* 1678 3109
spec 1696 3109 1702
* 1530 3109
* 1536 5491
* 1 5491
= 5671 5672
refl 5670
law 5674
subst 5673 1530 1678 1707 5675
= 1 5671
* 597 70
= 1549 5678
spec 5658 5 5659
spec 5679 3109 5680
subst 5677 5670 5627 5681 5675
subst 5630 5670 5668 5676 5682
subst 5630 5668 5632 5669 5683
subst 5630 5632 5451 5667 5684
* 765 3008
* 590 5686
* 798 3012
* 597 5688
= 5689 1686
= 5688 1
* 5 3116
* 17 5498
= 5693 70
refl 5692
law 5695
subst 5694 3116 3109 5501 5696
* 5524 17
spec 5529 17 5530
* 1598 17
* 5533 112
= 5701 3118
refl 5700
law 5703
subst 5702 1598 5524 5537 5704
= 1 5701
spec 5544 17 5545
subst 5706 5700 5686 5707 5704
subst 5691 5700 5698 5705 5708
subst 5691 5698 5692 5699 5709
subst 5691 5692 5626 5697 5710
refl 5687
law 5712
subst 5690 5686 5626 5711 5713
* 5611 1
* 597 5482
= 5715 5716
spec 5658 765 5659
spec 5717 3008 5718
subst 5625 5687 5627 5714 5719
subst 5625 5627 5451 5685 5720
refl 5622
law 5722
subst 5624 5616 5451 5721 5723
+ 1 5619
= 5620 5725
= 5618 1
* 5 1731
* 17 5644
= 5729 70
refl 5728
law 5731
subst 5730 1731 1722 5647 5732
* 1678 17
spec 1696 17 1702
* 1530 17
* 1536 112
= 5737 3118
refl 5736
law 5739
subst 5738 1530 1678 1707 5740
= 1 5737
spec 5679 17 5680
subst 5742 5736 5615 5743 5740
subst 5727 5736 5734 5741 5744
subst 5727 5734 5728 5735 5745
subst 5727 5728 5449 5733 5746
refl 5617
law 5748
subst 5726 5615 5449 5747 5749
subst 5621 5622 5452 5724 5750
* 5612 1
+ 1686 5715
= 5752 5753
+ 765 5
* 5755 1
+ 3100 59
= 5756 5757
all 5758
spec 80 590 1523
spec 5759 3010 5760
spec 5754 3008 5761
subst 5614 5617 5452 5751 5762
* 3011 69
* 5612 430
= 5765 5752
refl 5764
law 5767
subst 5766 69 3008 3197 5768
= 2981 3201
= 2962 1
* 3206 590
* 5455 597
= 5773 1
* 51 590
+ 5775 3292
* 51 597
+ 5777 5479
= 5778 1
+ 590 3292
+ 597 5479
= 5781 2421
refl 5780
law 5783
subst 5782 3292 3010 5486 5784
+ 1 5479
= 5778 5786
spec 56 590 1523
refl 5776
law 5789
subst 5787 5775 590 5788 5790
subst 5779 5780 3011 5785 5791
spec 5563 590 5564
subst 5774 5776 3011 5792 5793
= 2962 1687
refl 2956
law 5796
subst 5795 1222 3206 5605 5797
subst 5771 5772 3011 5794 5798
* 2956 69
refl 5800
law 5801
subst 5770 2956 3011 5799 5802
subst 2982 5764 5610 5769 5803
subst 2982 5610 5452 5763 5804
subst 2982 5452 2984 5609 5805
subst 2982 2984 2985 5448 5806
subst 2980 69 193 1523 5807
mp 2961 2977 5808
mp 2958 1523 5809
intro 5810
gen 5811
mp 2874 2955 5812
intro 5813
dne 5814
mp 2871 1523 5815
intro 5816
gen 5817
mp 2867 2868 5818
intro 5819
dne 5820
mp 2865 1523 5821
intro 5822
gen 5823
mp 2858 2859 5824
intro 5825
dne 5826
mp 2862 1523 5827
intro 5828
gen 5829
mp 2858 2859 5830
intro 5831
dne 5832
mp 2832 1523 5833
intro 5834
gen 5835
mp 1310 2830 5836
intro 5837
dne 5838
mp 1512 1523 5839
intro 5840
= 646 2831
= 1 17
imp 1806 191
imp 1872 1272
imp 5845 89
imp 5846 89
imp 1848 5847
imp 5848 89
imp 5849 89
imp 1814 5850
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
imp 1812 5864
imp 5865 89
imp 5844 5866
imp 5867 89
imp 5868 191
imp 1806 5869
= 1999 17
imp 5871 89
all 5872
imp 5873 89
imp 5874 191
= 25 590
imp 5876 89
all 5877
imp 5878 89
= 1177 798
imp 2035 1275
imp 5881 89
imp 5882 89
imp 5880 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 5879 5897
imp 5898 89
imp 5875 5899
imp 5900 89
imp 5901 191
imp 5874 5902
all 5903
spec 1300 112 1523
spec 5904 17 5905
spec 5870 5 5906
mp 1305 5907 1523
mp 1402 5908 1523
refl 5
law 5910
subst 5843 5 0 5909 5911
* 636 0
= 5913 1995
= 1 5
imp 1994 191
imp 1908 5916
= 2085 17
imp 5918 89
all 5919
imp 5920 89
imp 5921 191
= 25 848
imp 5923 89
all 5924
imp 5925 89
= 1177 1187
imp 2132 1275
imp 5928 89
imp 5929 89
imp 5927 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5926 5944
imp 5945 89
imp 5922 5946
imp 5947 89
imp 5948 191
imp 5921 5949
all 5950
spec 1300 380 1523
spec 5951 168 5952
spec 5917 1 5953
= 1904 6
imp 5955 89
all 5956
imp 5957 89
imp 2821 5958
spec 175 380 1523
spec 5959 17 5960
mp 1305 5961 1523
mp 1407 5954 5962
mp 1509 5963 1523
refl 1
law 5965
subst 5915 1 0 5964 5966
= 5913 1
* 0 168
* 0 380
= 1 5970
= 5970 1
* 0 2373
spec 49 2373 1523
= 5970 48
refl 5969
law 5976
subst 5975 168 2373 2411 5977
subst 5972 5973 0 5974 5978
subst 5971 5969 0 5979 5977
* 1563 0
mul0 1563
law 5982
* 1 0
= 5913 5984
* 380 0
refl 5986
law 5987
subst 5985 380 1563 1668 5988
subst 5968 5981 0 5983 5989
subst 5968 0 5969 5980 5990
subst 5914 0 1 5967 5991
subst 5842 0 5 5912 5992
mp 1512 1523 5993
intro 5994
mp 2817 5841 5995
intro 5996
dne 5997
intro 5998
intro 5999
gen 6000
gen 6001
gen 6002
gen 6003
mp 1518 2816 6004
intro 6005
mp 1268 1523 1523
intro 6007
intro 6008
mp 1295 1523 6009
intro 6010
dne 6011
mp 1267 6012 1523
intro 6013
intro 6014
gen 6015
gen 6016
gen 6017
mp 1301 6006 6018
intro 6019
mp 1173 1523 1523
intro 6021
intro 6022
mp 1175 1523 6023
intro 6024
dne 6025
spec 1032 112 1523
mp 1178 6027 1523
intro 6028
mp 1034 6026 6029
* 69 446
= 6031 112
* 430 590
= 6033 127
* 127 112
* 6035 597
= 6036 446
* 2767 765
= 6038 590
* 1560 798
= 6040 1
= 1 597
= 3632 1050
imp 6043 89
all 6044
imp 6045 89
+ 1055 798
= 17 6047
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
imp 6046 6052
imp 6053 89
imp 6054 89
imp 1045 6055
imp 6056 89
imp 6057 89
imp 258 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
= 3774 4716
imp 6067 89
all 6068
imp 6069 89
+ 4721 1036
= 17 6071
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 6070 6076
imp 6077 89
imp 6078 89
imp 4714 6079
imp 6080 89
imp 6081 89
imp 258 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
= 740 4716
imp 6091 89
all 6092
imp 6093 89
+ 4721 112
= 17 6095
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
imp 6094 6100
imp 6101 89
imp 6102 89
imp 4714 6103
imp 6104 89
imp 6105 89
imp 258 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
= 597 1
imp 6114 6115
imp 6090 6116
= 740 4682
imp 6118 89
all 6119
imp 6120 89
+ 4687 112
= 17 6122
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
imp 6121 6127
imp 6128 89
imp 6129 89
imp 4680 6130
imp 6131 89
imp 6132 89
imp 258 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
imp 6141 104
imp 4835 6142
all 6143
spec 1020 1036 1523
spec 6144 590 6145
spec 6117 17 6146
mp 6066 6147 1523
mp 1075 6148 1523
refl 590
law 6150
subst 6042 590 17 6149 6151
* 2776 798
= 6153 112
= 3522 1087
imp 6155 89
all 6156
imp 6157 89
+ 1092 765
= 17 6159
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
imp 6158 6164
imp 6165 89
imp 6166 89
imp 1083 6167
imp 6168 89
imp 6169 89
imp 258 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
= 740 1050
imp 6179 89
all 6180
imp 6181 89
+ 1055 112
= 17 6183
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
imp 6182 6188
imp 6189 89
imp 6190 89
imp 1045 6191
imp 6192 89
imp 6193 89
imp 258 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
= 590 1
imp 6202 6203
imp 6066 6204
imp 6114 104
imp 4741 6206
all 6207
spec 1020 798 1523
spec 6208 446 6209
spec 6205 5 6210
mp 6178 6211 1523
mp 1112 6212 1523
subst 2525 446 5 6213 2527
* 70 798
= 6215 112
= 1 446
= 1023 1323
imp 6218 89
all 6219
imp 6220 89
+ 1328 597
= 17 6222
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
imp 6221 6227
imp 6228 89
imp 6229 89
imp 1320 6230
imp 6231 89
imp 6232 89
imp 258 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
= 3522 1823
imp 6242 89
all 6243
imp 6244 89
+ 1828 765
= 17 6246
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
imp 6245 6251
imp 6252 89
imp 6253 89
imp 1821 6254
imp 6255 89
imp 6256 89
imp 258 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
= 446 1
imp 4624 6266
imp 6265 6267
imp 4568 104
imp 1112 6269
all 6270
spec 1020 597 1523
spec 6271 127 6272
spec 6268 1 6273
mp 6241 6274 1523
imp 589 297
all 6276
all 6277
s 1510
= 637 6279
imp 6280 89
all 6281
imp 6282 89
* 1 6279
+ 6284 127
= 17 6285
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
imp 6283 6290
imp 6291 89
imp 6292 89
imp 6278 6293
imp 6294 89
imp 6295 89
imp 258 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
+ 798 597
= 1035 6305
= 1645 3234
= 127 765
imp 6307 6308
= 4512 13
= 446 5
imp 6310 6311
all 6312
spec 46 112 1523
spec 6313 597 6314
spec 6309 798 6315
+ 1036 127
= 6317 1
+ 1036 765
= 1 6319
refl 6305
law 6321
subst 6320 6305 1036 1523 6322
subst 6318 1036 6305 6323 1523
mp 6306 6316 6324
subst 6304 112 597 6325 1523
mp 2913 6275 6326
refl 127
law 6328
subst 6217 127 1 6327 6329
subst 6216 1 127 6330 1523
subst 6154 5 446 6214 6331
subst 6041 17 590 6152 6332
intro 6333
mp 1148 1523 1523
intro 6335
intro 6336
mp 1150 1523 6337
intro 6338
dne 6339
mp 1148 6334 6340
intro 6341
mp 1146 1523 1523
intro 6343
intro 6344
mp 1150 1523 6345
intro 6346
dne 6347
mp 1146 6342 6348
intro 6349
mp 1151 1523 1523
intro 6351
intro 6352
mp 1153 1523 6353
intro 6354
dne 6355
mp 1151 6350 6356
intro 6357
mp 1112 1523 1523
intro 6359
intro 6360
mp 1153 1523 6361
intro 6362
dne 6363
mp 1112 6358 6364
intro 6365
mp 1154 1523 1523
intro 6367
intro 6368
mp 1156 1523 6369
intro 6370
dne 6371
mp 1154 6366 6372
intro 6373
mp 1075 1523 1523
intro 6375
intro 6376
mp 1156 1523 6377
intro 6378
dne 6379
mp 1075 6374 6380
intro 6381
mp 1157 1523 1523
intro 6383
intro 6384
mp 1159 1523 6385
intro 6386
dne 6387
mp 1157 6382 6388
intro 6389
mp 1037 1523 1523
intro 6391
intro 6392
mp 1159 1523 6393
intro 6394
dne 6395
mp 1037 6390 6396
intro 6397
mp 1160 6398 1523
mp 6039 1523 6399
intro 6400
gen 6401
mp 1162 1523 6402
intro 6403
dne 6404
mp 6037 1523 6405
intro 6406
gen 6407
mp 1165 1523 6408
intro 6409
dne 6410
mp 6034 1523 6411
intro 6412
gen 6413
mp 1168 1523 6414
intro 6415
dne 6416
mp 6032 1523 6417
intro 6418
gen 6419
mp 1171 6030 6420
intro 6421
dne 6422
intro 6423
intro 6424
intro 6425
intro 6426
intro 6427
gen 6428
gen 6429
gen 6430
gen 6431
gen 6432
gen 6433
gen 6434
mp 1263 6020 6435
intro 6436
= 169 1022
imp 6438 89
all 6439
imp 6440 89
imp 6441 297
all 6442
all 6443
* 1903 5
s 6445
= 637 6446
imp 6447 89
all 6448
imp 6449 89
* 1 6446
+ 6451 127
= 17 6452
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
imp 6450 6457
imp 6458 89
imp 6459 89
imp 6444 6460
imp 6461 89
imp 6462 89
imp 258 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
= 740 6446
imp 6472 89
all 6473
imp 6474 89
+ 6451 112
= 17 6476
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
imp 6475 6481
imp 6482 89
imp 6483 89
imp 6444 6484
imp 6485 89
imp 6486 89
imp 258 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6495 104
imp 6471 6496
all 6497
all 6498
imp 1020 6499
all 6500
= 637 245
imp 6502 89
all 6503
imp 6504 89
+ 250 127
= 17 6506
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
imp 6505 6511
imp 6512 89
imp 6513 89
imp 300 6514
imp 6515 89
imp 6516 89
imp 258 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 917 104
imp 6525 6526
all 6527
all 6528
ind 1020
= 17 1
spec 919 1 1523
mp 917 6532 1523
subst 5915 1 51 6533 5966
spec 919 5 1523
mp 6525 6535 1523
subst 6531 51 1 6534 6536
intro 6537
intro 6538
gen 6539
gen 6540
mp 6529 6530 6541
= 17 385
imp 6543 89
imp 1146 6544
imp 6545 89
imp 6546 89
all 6547
= 169 1222
imp 6549 89
all 6550
imp 6551 89
imp 6552 297
all 6553
all 6554
* 2084 5
s 6556
= 740 6557
imp 6558 89
all 6559
imp 6560 89
* 1 6557
+ 6562 112
= 17 6563
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
imp 6561 6568
imp 6569 89
imp 6570 89
imp 6555 6571
imp 6572 89
imp 6573 89
imp 258 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
= 5 646
imp 6583 89
imp 2942 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 6582 6589
spec 988 17 1523
spec 6590 5 6591
mp 6471 6592 1523
= 17 646
imp 6594 89
imp 2942 6595
imp 6596 89
imp 6597 89
all 6598
= 637 6557
imp 6600 89
all 6601
imp 6602 89
+ 6562 127
= 17 6604
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
imp 6603 6609
imp 6610 89
imp 6611 89
imp 6555 6612
imp 6613 89
imp 6614 89
imp 258 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
= 169 1187
imp 6624 89
all 6625
imp 6626 89
imp 6627 297
all 6628
all 6629
* 2217 5
s 6631
= 740 6632
imp 6633 89
all 6634
imp 6635 89
* 1 6632
+ 6637 112
= 17 6638
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
imp 6636 6643
imp 6644 89
imp 6645 89
imp 6630 6646
imp 6647 89
imp 6648 89
imp 258 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
* 638 1
= 5 6658
imp 6659 89
imp 2856 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6657 6665
spec 988 112 1523
spec 6666 5 6667
mp 6623 6668 1523
= 112 17
* 638 17
= 6671 1
= 1 112
mp 6594 1523 1523
intro 6674
intro 6675
mp 6596 1523 6676
intro 6677
dne 6678
refl 17
law 6680
subst 6673 17 646 6679 6681
= 6671 6658
= 1046 1224
imp 6684 89
all 6685
imp 6686 89
+ 1229 446
= 17 6688
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 6687 6693
imp 6694 89
imp 6695 89
imp 1221 6696
imp 6697 89
imp 6698 89
imp 258 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 2856 6531
imp 6707 6708
imp 3948 104
imp 1372 6710
all 6711
spec 6712 5 1523
spec 6709 1 6713
= 112 643
imp 6715 89
imp 2340 6716
mp 2340 1523 1523
intro 6718
intro 6719
mp 6717 1523 6720
intro 6721
dne 6722
mp 2340 6714 6723
mp 2942 1523 1523
intro 6725
intro 6726
mp 6596 1523 6727
intro 6728
dne 6729
mp 2942 6724 6730
refl 643
law 6732
subst 6683 5 1 6731 6733
subst 6672 646 17 6682 6734
mp 6715 1523 1523
intro 6736
intro 6737
mp 6717 1523 6738
intro 6739
dne 6740
subst 2523 643 17 6735 6741
mp 6670 1523 6742
intro 6743
gen 6744
mp 6599 6669 6745
intro 6746
dne 6747
mp 37 1523 6748
intro 6749
gen 6750
mp 6548 6593 6751
intro 6752
dne 6753
intro 6754
intro 6755
gen 6756
gen 6757
intro 6758
gen 6759
mp 6501 6542 6760
mp 1021 6437 6761
intro 6762
imp 944 326
all 6764
imp 991 6765
all 6766
imp 917 326
all 6768
ind 991
spec 317 0 1523
subst 326 51 1 6534 6771
intro 6772
gen 6773
mp 6769 6770 6774
= 5 385
imp 6776 89
imp 1146 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6495 6782
spec 988 5 1523
spec 6783 1 6784
mp 944 6785 1523
subst 5843 5 979 1523 5911
= 313 380
imp 6788 89
all 6789
imp 6790 89
= 313 636
imp 6792 89
all 6793
imp 6794 89
= 313 643
imp 6796 89
all 6797
imp 6798 89
imp 326 6799
imp 6795 6800
spec 333 168 1523
spec 6801 1 6802
spec 317 17 1523
mp 6791 6803 6804
imp 1146 326
spec 6806 1 1523
mp 978 6807 1523
mp 326 6805 6808
subst 326 979 5 6787 6809
intro 6810
mp 980 1523 1523
intro 6812
intro 6813
mp 982 1523 6814
intro 6815
dne 6816
mp 980 6811 6817
intro 6818
mp 978 1523 1523
intro 6820
intro 6821
mp 982 1523 6822
intro 6823
dne 6824
mp 978 6819 6825
intro 6826
mp 983 6827 1523
mp 322 1523 6828
intro 6829
gen 6830
mp 985 6786 6831
intro 6832
dne 6833
intro 6834
gen 6835
intro 6836
gen 6837
mp 6767 6775 6838
mp 992 6763 6839
intro 6840
imp 6548 89
= 112 646
imp 6843 89
imp 2942 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
s 6671
= 7 6850
imp 6851 89
all 6852
imp 6853 89
* 1 6850
+ 6855 5
= 112 6856
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 6854 6861
imp 6862 89
imp 6863 89
all 6864
= 446 270
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
imp 268 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
all 6875
spec 417 5 1523
spec 6876 1 6877
spec 415 112 6878
= 127 6658
imp 6880 89
imp 2856 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
spec 6884 1 1523
= 127 251
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
imp 249 6892
imp 6893 89
= 590 270
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
imp 268 6899
imp 6900 89
= 590 289
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
imp 287 6906
imp 6907 89
imp 6901 6908
imp 1116 6909
all 6910
all 6911
= 169 1121
imp 6913 89
all 6914
imp 6915 89
+ 1126 17
= 127 6917
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 6916 6922
imp 6923 89
imp 6924 89
imp 6912 6925
imp 6926 89
imp 6927 89
imp 6894 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
spec 2940 17 1523
s 3415
= 243 6935
imp 6936 89
all 6937
imp 6938 89
* 1 6935
+ 6940 51
= 112 6941
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
imp 6939 6946
imp 6947 89
* 281 127
s 6949
= 280 6950
imp 6951 89
all 6952
imp 6953 89
* 1 6950
+ 6955 278
= 446 6956
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
imp 6954 6961
imp 6962 89
imp 822 6963
imp 948 6964
all 6965
all 6966
imp 6967 6864
imp 6968 89
imp 6969 89
imp 6948 6970
imp 6971 89
spec 6931 5 1523
mp 6948 1523 1523
= 740 1222
imp 6975 89
all 6976
imp 6977 89
= 7 462
imp 6979 89
all 6980
imp 6981 89
* 1 462
+ 6983 5
= 590 6984
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
imp 6982 6989
imp 6990 89
+ 6279 1
s 380
* 6993 446
s 6994
= 6992 6995
imp 6996 89
all 6997
imp 6998 89
* 1 6995
+ 7000 1510
= 590 7001
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 6999 7006
imp 7007 89
imp 6991 7008
imp 6978 7009
* 281 590
s 7011
= 280 7012
imp 7013 89
all 7014
imp 7015 89
* 1 7012
+ 7017 278
= 597 7018
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
imp 7016 7023
imp 7024 89
imp 606 7025
imp 6627 7026
all 7027
spec 7028 5 1523
spec 7010 1 7029
= 2421 1022
imp 7031 89
all 7032
imp 7033 89
= 740 765
imp 7035 89
all 7036
imp 7037 89
= 3233 5
imp 7039 89
all 7040
imp 7041 89
= 740 5
imp 7043 89
all 7044
imp 7045 89
imp 7042 7046
imp 7038 7047
= 637 17
imp 7049 89
all 7050
imp 7051 89
= 637 5
imp 7053 89
all 7054
imp 7055 89
imp 108 7056
imp 7052 7057
all 7058
spec 125 6 1523
spec 7059 590 7060
spec 7048 848 7061
mp 948 7062 1523
spec 102 590 1523
mp 7034 7063 7064
mp 6441 7030 7065
mp 822 7066 1523
intro 7067
intro 7068
gen 7069
gen 7070
mp 6967 1523 7071
mp 6863 7072 1523
intro 7073
mp 6969 6974 7074
intro 7075
mp 6972 6973 7076
intro 7077
mp 6933 6934 7078
intro 7079
mp 2942 1523 7080
+ 953 1
* 1903 17
s 7083
= 7082 7084
imp 7085 89
all 7086
imp 7087 89
* 1 7084
+ 7089 952
= 112 7090
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
imp 7088 7095
imp 7096 89
= 637 7084
imp 7098 89
all 7099
imp 7100 89
+ 7089 127
= 112 7102
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
imp 7101 7107
imp 7108 89
* 2084 112
s 7110
= 1046 7111
imp 7112 89
all 7113
imp 7114 89
* 1 7111
+ 7116 446
= 127 7117
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
imp 7115 7122
imp 7123 89
= 7 7111
imp 7125 89
all 7126
imp 7127 89
+ 7116 5
= 127 7129
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
imp 7128 7134
imp 7135 89
imp 7136 2523
imp 7124 7137
* 2217 127
s 7139
= 169 7140
imp 7141 89
all 7142
imp 7143 89
* 1 7140
+ 7145 17
= 446 7146
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
imp 7144 7151
imp 7152 89
= 7 7140
imp 7154 89
all 7155
imp 7156 89
+ 7145 5
= 446 7158
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
imp 7157 7163
imp 7164 89
imp 7165 104
imp 7153 7166
all 7167
= 169 462
imp 7169 89
all 7170
imp 7171 89
+ 6983 17
= 590 7173
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
imp 7172 7178
imp 7179 89
imp 6991 104
imp 7180 7181
all 7182
all 7183
= 597 540
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
imp 538 7189
imp 7190 89
= 597 692
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
imp 691 7196
imp 7197 89
imp 7198 104
imp 7191 7199
all 7200
all 7201
all 7202
spec 705 17 1523
spec 7203 5 7204
spec 7184 636 7205
spec 7168 112 7206
spec 7138 646 7207
mp 7109 7208 1523
= 1046 638
imp 7210 89
all 7211
imp 7212 89
= 1999 848
imp 7214 89
all 7215
imp 7216 89
* 848 112
s 7218
= 7 7219
imp 7220 89
all 7221
imp 7222 89
* 1 7219
+ 7224 5
= 127 7225
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
imp 7223 7230
imp 7231 89
+ 1121 1
= 7233 7111
imp 7234 89
all 7235
imp 7236 89
+ 7116 1120
= 127 7238
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
imp 7237 7243
imp 7244 89
imp 7232 7245
imp 7217 7246
imp 6441 6964
all 7248
spec 7249 127 1523
spec 7247 1 7250
spec 92 636 1523
mp 7213 7251 7252
mp 6863 7253 1523
mp 7097 7209 7254
mp 6843 7081 7255
intro 7256
mp 6846 6887 7257
intro 7258
mp 6886 1523 7259
intro 7260
gen 7261
mp 6865 6879 7262
intro 7263
dne 7264
intro 7265
mp 932 1523 1523
intro 7267
intro 7268
mp 934 1523 7269
intro 7270
dne 7271
mp 932 7266 7272
intro 7273
mp 855 1523 1523
intro 7275
intro 7276
mp 934 1523 7277
intro 7278
dne 7279
mp 855 7274 7280
intro 7281
mp 935 1523 1523
intro 7283
intro 7284
mp 937 1523 7285
intro 7286
dne 7287
mp 935 7282 7288
intro 7289
mp 258 1523 1523
intro 7291
intro 7292
mp 937 1523 7293
intro 7294
dne 7295
mp 258 7290 7296
intro 7297
mp 938 7298 1523
mp 6849 1523 7299
intro 7300
gen 7301
mp 940 1523 7302
intro 7303
dne 7304
mp 6842 1523 7305
intro 7306
gen 7307
mp 943 1523 7308
intro 7309
dne 7310
intro 7311
gen 7312
gen 7313
mp 989 6841 7314
intro 7315
= 5 51
= 17 51
= 637 6935
imp 7319 89
all 7320
imp 7321 89
+ 6940 127
= 112 7323
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
imp 7322 7328
imp 7329 89
= 7 6935
imp 7331 89
all 7332
imp 7333 89
+ 6940 5
= 112 7335
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
imp 7334 7340
imp 7341 89
= 112 1
imp 7342 7343
imp 7330 7344
s 3417
= 169 7346
imp 7347 89
all 7348
imp 7349 89
* 1 7346
+ 7351 17
= 127 7352
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 7350 7357
imp 7358 89
= 7 7346
imp 7360 89
all 7361
imp 7362 89
+ 7351 5
= 127 7364
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
imp 7363 7369
imp 7370 89
imp 7371 104
imp 7359 7372
all 7373
= 590 540
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
imp 538 7379
imp 7380 89
= 590 692
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 691 7386
imp 7387 89
imp 7388 104
imp 7381 7389
all 7390
all 7391
all 7392
spec 705 5 1523
spec 7393 1 7394
spec 703 0 7395
spec 7374 17 7396
spec 7345 51 7397
mp 905 7398 1523
mp 258 7399 1523
intro 7400
mp 905 1523 1523
intro 7402
intro 7403
mp 907 1523 7404
intro 7405
dne 7406
mp 905 7401 7407
intro 7408
mp 300 1523 1523
intro 7410
intro 7411
mp 907 1523 7412
intro 7413
dne 7414
mp 300 7409 7415
intro 7416
mp 908 1523 1523
intro 7418
intro 7419
mp 910 1523 7420
intro 7421
dne 7422
mp 908 7417 7423
intro 7424
mp 910 1523 7293
intro 7426
dne 7427
mp 258 7425 7428
intro 7429
mp 911 7430 1523
mp 7318 1523 7431
intro 7432
gen 7433
mp 913 1523 7434
intro 7435
dne 7436
mp 7317 1523 7437
intro 7438
gen 7439
mp 916 1523 7440
intro 7441
dne 7442
intro 7443
gen 7444
mp 920 7316 7445
intro 7446
imp 944 89
all 7448
imp 7449 89
imp 892 7450
all 7451
imp 917 89
all 7453
imp 7454 89
ind 892
spec 7453 51 1523
mp 312 7457 1523
intro 7458
mp 7455 7456 7459
imp 6495 89
all 7461
imp 7462 89
spec 7461 58 1523
s 2860
+ 7465 1
= 7466 6446
imp 7467 89
all 7468
imp 7469 89
+ 6451 2860
= 17 7471
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 7470 7476
imp 7477 89
imp 7478 89
imp 6444 7479
imp 7480 89
imp 7481 89
imp 258 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 978 7490
spec 888 5 1523
spec 7491 1 7492
mp 847 7493 1523
mp 886 7464 7494
intro 7495
mp 7463 1523 7496
intro 7497
gen 7498
mp 891 1523 7499
intro 7500
dne 7501
intro 7502
gen 7503
mp 7452 7460 7504
mp 893 7447 7505
intro 7506
* 638 127
s 7508
+ 7509 1
= 7510 6446
imp 7511 89
all 7512
imp 7513 89
+ 6451 7508
= 17 7515
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
imp 7514 7520
imp 7521 89
imp 7522 89
imp 6444 7523
imp 7524 89
imp 7525 89
imp 258 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
* 848 446
s 7535
+ 7536 1
= 7537 6557
imp 7538 89
all 7539
imp 7540 89
+ 6562 7535
= 17 7542
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 7541 7547
imp 7548 89
imp 7549 89
imp 6555 7550
imp 7551 89
imp 7552 89
imp 258 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
= 7 459
imp 7562 89
all 7563
imp 7564 89
* 1 459
+ 7566 5
= 590 7567
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
imp 7565 7572
imp 7573 89
imp 7574 277
imp 6552 7575
all 7576
all 7577
imp 7578 89
imp 7549 7579
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
all 7585
imp 606 277
imp 6627 7587
all 7588
all 7589
imp 7590 89
imp 6645 7591
imp 7592 89
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
* 380 17
= 798 767
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 764 7605
imp 7606 89
imp 7607 277
imp 758 7608
all 7609
all 7610
imp 7611 89
imp 754 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
all 7620
all 7621
spec 790 5 1523
spec 7622 1 7623
spec 788 380 7624
spec 7599 7600 7625
* 1022 590
s 7627
+ 7628 1
= 7629 6632
imp 7630 89
all 7631
imp 7632 89
+ 6637 7627
= 17 7634
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
imp 7633 7639
imp 7640 89
imp 7641 89
imp 6630 7642
imp 7643 89
imp 7644 89
imp 258 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
= 169 1321
imp 7654 89
all 7655
imp 7656 89
imp 7657 297
all 7658
all 7659
* 1222 597
s 7661
+ 7662 1
s 1222
* 7664 5
s 7665
= 7663 7666
imp 7667 89
all 7668
imp 7669 89
* 1 7666
+ 7671 7661
= 17 7672
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
imp 7670 7677
imp 7678 89
imp 7679 89
imp 7660 7680
imp 7681 89
imp 7682 89
imp 258 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
= 112 251
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
imp 249 7696
imp 7697 89
= 446 289
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
imp 287 7703
imp 7704 89
imp 6872 7705
imp 6627 7706
all 7707
all 7708
= 112 7634
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
imp 7633 7714
imp 7715 89
imp 7716 89
imp 7709 7717
imp 7718 89
imp 7719 89
imp 7698 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
spec 7689 5 1523
spec 7723 1 1523
= 243 7346
imp 7728 89
all 7729
imp 7730 89
+ 7351 51
= 127 7732
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
imp 7731 7737
imp 7738 89
= 313 848
imp 7740 89
all 7741
imp 7742 89
= 313 1022
imp 7744 89
all 7745
imp 7746 89
* 51 127
s 7748
= 7 7749
imp 7750 89
all 7751
imp 7752 89
* 1 7749
+ 7754 5
= 446 7755
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
imp 7753 7760
imp 7761 89
imp 7762 7342
imp 7747 7763
spec 7577 0 1523
spec 7764 51 7765
spec 317 446 1523
mp 7743 7766 7767
mp 7739 7768 1523
mp 258 1523 7769
= 5 597
imp 7771 89
* 281 446
s 7773
= 280 7774
imp 7775 89
all 7776
imp 7777 89
* 1 7774
+ 7779 278
= 590 7780
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
imp 7778 7785
imp 7786 89
+ 281 1
= 7788 1222
imp 7789 89
all 7790
imp 7791 89
+ 6993 1
= 7793 1187
imp 7794 89
all 7795
imp 7796 89
* 6993 590
s 7798
= 7 7799
imp 7800 89
all 7801
imp 7802 89
* 1 7799
+ 7804 5
= 597 7805
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
imp 7803 7810
imp 7811 89
* 6993 127
s 7813
= 7 7814
imp 7815 89
all 7816
imp 7817 89
* 1 7814
+ 7819 5
= 446 7820
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 7818 7825
imp 7826 89
imp 7812 7827
imp 7797 7828
imp 774 7574
imp 7657 7830
all 7831
spec 7832 6 1523
spec 7829 58 7833
= 7793 6
imp 7835 89
all 7836
imp 7837 89
imp 7046 7838
spec 175 6 1523
spec 7839 597 7840
mp 1116 7841 1523
mp 7792 7834 7842
= 740 798
imp 7844 89
all 7845
imp 7846 89
* 380 590
s 7848
= 7 7849
imp 7850 89
all 7851
imp 7852 89
* 1 7849
+ 7854 5
= 597 7855
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
imp 7853 7860
imp 7861 89
= 6992 7799
imp 7863 89
all 7864
imp 7865 89
+ 7804 1510
= 597 7867
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
imp 7866 7872
imp 7873 89
imp 7862 7874
imp 7847 7875
* 281 597
s 7877
= 280 7878
imp 7879 89
all 7880
imp 7881 89
* 1 7878
+ 7883 278
= 765 7884
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
imp 7882 7889
imp 7890 89
imp 774 7891
imp 1218 7892
all 7893
spec 7894 5 1523
spec 7876 1 7895
mp 1116 7896 1523
all 7832
imp 1454 808
all 7899
all 7900
= 740 1187
imp 7902 89
all 7903
imp 7904 89
imp 699 7862
imp 7905 7906
imp 7901 7907
* 168 798
s 7909
= 7 7910
imp 7911 89
all 7912
imp 7913 89
* 1 7910
+ 7915 5
= 1036 7916
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 7914 7921
imp 7922 89
imp 7923 774
imp 1418 7924
all 7925
all 7926
imp 7574 774
imp 7657 7928
imp 7927 7929
all 7930
* 168 1036
s 7932
= 7 7933
imp 7934 89
all 7935
imp 7936 89
* 1 7933
+ 7938 5
= 1179 7939
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
imp 7937 7944
imp 7945 89
imp 7946 807
imp 589 7947
all 7948
all 7949
imp 606 807
imp 815 7951
imp 7950 7952
all 7953
all 7954
* 168 1179
s 7956
= 7 7957
imp 7958 89
all 7959
imp 7960 89
* 1 7957
+ 7962 5
= 1084 7963
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
imp 7961 7968
imp 7969 89
= 1036 599
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
imp 596 7975
imp 7976 89
imp 7970 7977
imp 589 7978
all 7979
all 7980
= 765 718
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
imp 716 7986
imp 7987 89
imp 7988 7923
imp 815 7989
imp 7981 7990
all 7991
all 7992
all 7993
* 168 1084
s 7995
= 7 7996
imp 7997 89
all 7998
imp 7999 89
* 1 7996
+ 8001 5
= 1047 8002
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 8000 8007
imp 8008 89
imp 8009 606
imp 589 8010
all 8011
all 8012
imp 822 7946
imp 815 8014
imp 8013 8015
all 8016
all 8017
all 8018
all 8019
= 1076 800
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 797 8025
imp 8026 89
imp 8027 606
imp 589 8028
all 8029
all 8030
= 1084 599
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
imp 596 8036
imp 8037 89
imp 822 8038
imp 815 8039
imp 8031 8040
all 8041
all 8042
all 8043
all 8044
all 8045
spec 831 446 1523
spec 8046 127 8047
spec 8020 112 8048
spec 7994 17 8049
spec 7955 1022 8050
spec 7931 5 8051
spec 7908 1 8052
mp 7898 8053 1523
mp 6552 8054 1523
mp 277 8055 1523
mp 7574 7897 8056
mp 7787 7843 8057
intro 8058
= 25 765
imp 8060 89
all 8061
imp 8062 89
imp 6531 89
imp 8064 7046
imp 121 8065
spec 210 5 1523
spec 8066 597 8067
= 740 6
imp 8069 89
all 8070
imp 8071 89
imp 8072 121
spec 349 5 1523
spec 8073 597 8074
mp 6552 8075 1523
mp 8063 8068 8076
mp 7772 8077 1523
mp 1116 8059 8078
mp 296 1523 8079
intro 8080
* 6 17
s 8082
+ 8083 1
s 6
* 8085 127
s 8086
= 8084 8087
imp 8088 89
all 8089
imp 8090 89
* 1 8087
+ 8092 8082
= 446 8093
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
imp 8091 8098
imp 8099 89
subst 5843 5 597 1523 5911
+ 1189 1
* 1458 127
s 8103
= 8102 8104
imp 8105 89
all 8106
imp 8107 89
* 1 8104
+ 8109 1188
= 446 8110
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
imp 8108 8115
imp 8116 89
s 2989
= 7 8118
imp 8119 89
all 8120
imp 8121 89
* 1 8118
+ 8123 5
= 127 8124
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
imp 8122 8129
imp 8130 89
= 1023 8118
imp 8132 89
all 8133
imp 8134 89
+ 8123 597
= 127 8136
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
imp 8135 8141
imp 8142 89
s 2990
= 3522 8144
imp 8145 89
all 8146
imp 8147 89
* 1 8144
+ 8149 765
= 446 8150
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
imp 8148 8155
imp 8156 89
= 7 8144
imp 8158 89
all 8159
imp 8160 89
+ 8149 5
= 446 8162
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
imp 8161 8167
imp 8168 89
imp 8169 6115
imp 8157 8170
= 169 3461
imp 8172 89
all 8173
imp 8174 89
* 1 3461
+ 8176 17
= 590 8177
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
imp 8175 8182
imp 8183 89
= 7 3461
imp 8185 89
all 8186
imp 8187 89
+ 8176 5
= 590 8189
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
imp 8188 8194
imp 8195 89
imp 8196 104
imp 8184 8197
all 8198
= 169 7849
imp 8200 89
all 8201
imp 8202 89
+ 7854 17
= 597 8204
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
imp 8203 8209
imp 8210 89
imp 7862 104
imp 8211 8212
all 8213
all 8214
= 765 540
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
imp 538 8220
imp 8221 89
= 765 692
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 691 8227
imp 8228 89
imp 8229 104
imp 8222 8230
all 8231
all 8232
all 8233
spec 705 112 1523
spec 8234 17 8235
spec 8215 597 8236
spec 8199 590 8237
spec 8171 1 8238
* 1222 446
s 8240
= 1023 8241
imp 8242 89
all 8243
imp 8244 89
* 1 8241
+ 8246 597
= 590 8247
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
imp 8245 8252
imp 8253 89
= 3522 1222
imp 8255 89
all 8256
imp 8257 89
= 3632 1187
imp 8259 89
all 8260
imp 8261 89
* 1187 590
s 8263
= 7 8264
imp 8265 89
all 8266
imp 8267 89
* 1 8264
+ 8269 5
= 597 8270
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
imp 8268 8275
imp 8276 89
imp 8277 8169
imp 8262 8278
spec 7832 597 1523
spec 8279 590 8280
spec 92 1022 1523
mp 8258 8281 8282
mp 8254 8283 1523
mp 8143 8239 8284
= 169 503
imp 8286 89
all 8287
imp 8288 89
* 1 503
+ 8290 17
= 446 8291
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
imp 8289 8296
imp 8297 89
subst 8298 5 597 1523 1523
mp 8131 8285 8299
subst 8117 590 1 8300 1523
subst 8100 597 5 8101 8301
mp 296 1523 8302
intro 8303
mp 7772 8081 8304
intro 8305
dne 8306
intro 8307
intro 8308
gen 8309
gen 8310
mp 6555 1523 8311
mp 7549 8312 1523
intro 8313
mp 7552 7770 8314
intro 8315
mp 7555 7727 8316
intro 8317
mp 7725 7726 8318
intro 8319
intro 8320
mp 7578 1523 1523
intro 8322
intro 8323
mp 7580 1523 8324
intro 8325
dne 8326
mp 7578 8321 8327
intro 8328
mp 7549 1523 1523
intro 8330
intro 8331
mp 7580 1523 8332
intro 8333
dne 8334
mp 7549 8329 8335
intro 8336
mp 7581 8337 1523
mp 7691 1523 8338
intro 8339
gen 8340
mp 7583 1523 8341
intro 8342
dne 8343
mp 7653 1523 8344
intro 8345
gen 8346
mp 7586 7626 8347
intro 8348
dne 8349
intro 8350
mp 754 1523 1523
intro 8352
intro 8353
mp 837 1523 8354
intro 8355
dne 8356
mp 754 8351 8357
intro 8358
mp 835 1523 1523
intro 8360
intro 8361
mp 837 1523 8362
intro 8363
dne 8364
mp 835 8359 8365
intro 8366
mp 838 1523 1523
intro 8368
intro 8369
mp 840 1523 8370
intro 8371
dne 8372
mp 838 8367 8373
intro 8374
mp 840 1523 7293
intro 8376
dne 8377
mp 258 8375 8378
intro 8379
mp 841 8380 1523
mp 7561 1523 8381
intro 8382
gen 8383
mp 843 1523 8384
intro 8385
dne 8386
mp 7534 1523 8387
intro 8388
gen 8389
mp 846 1523 8390
intro 8391
dne 8392
intro 8393
gen 8394
gen 8395
mp 889 7507 8396
intro 8397
* 380 597
s 8399
= 7 8400
imp 8401 89
all 8402
imp 8403 89
* 1 8400
+ 8405 5
= 765 8406
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
imp 8404 8411
imp 8412 89
imp 8413 89
all 8414
imp 807 89
all 8416
imp 8417 89
= 1036 270
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
imp 268 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
all 8428
spec 417 590 1523
spec 8429 446 8430
spec 8418 5 8431
= 169 8400
imp 8433 89
all 8434
imp 8435 89
+ 8405 17
= 765 8437
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
imp 8436 8442
imp 8443 89
* 636 765
s 8445
= 7 8446
imp 8447 89
all 8448
imp 8449 89
* 1 8446
+ 8451 5
= 798 8452
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
imp 8450 8457
imp 8458 89
* 636 590
s 8460
= 169 8461
imp 8462 89
all 8463
imp 8464 89
* 1 8461
+ 8466 17
= 597 8467
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
imp 8465 8472
imp 8473 89
= 7 8461
imp 8475 89
all 8476
imp 8477 89
+ 8466 5
= 597 8479
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
imp 8478 8484
imp 8485 89
imp 8486 104
imp 8474 8487
* 638 597
s 8489
= 169 8490
imp 8491 89
all 8492
imp 8493 89
* 1 8490
+ 8495 17
= 765 8496
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
imp 8494 8501
imp 8502 89
= 7 8490
imp 8504 89
all 8505
imp 8506 89
+ 8495 5
= 765 8508
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
imp 8507 8513
imp 8514 89
imp 8515 104
imp 8503 8516
all 8517
* 380 765
s 8519
= 169 8520
imp 8521 89
all 8522
imp 8523 89
* 1 8520
+ 8525 17
= 798 8526
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
imp 8524 8531
imp 8532 89
= 7 8520
imp 8534 89
all 8535
imp 8536 89
+ 8525 5
= 798 8538
imp 8539 89
all 8540
imp 8541 89
imp 8542 89
imp 8537 8543
imp 8544 89
imp 8545 104
imp 8533 8546
all 8547
all 8548
= 1036 540
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
imp 538 8554
imp 8555 89
= 1036 692
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
imp 691 8561
imp 8562 89
imp 8563 104
imp 8556 8564
all 8565
all 8566
all 8567
spec 705 446 1523
spec 8568 127 8569
spec 8549 17 8570
spec 8518 1 8571
spec 8488 5 8572
= 740 127
imp 8574 89
all 8575
imp 8576 89
= 637 446
imp 8578 89
all 8579
imp 8580 89
imp 8459 8486
imp 8581 8582
imp 758 7924
all 8584
spec 8585 17 1523
spec 8583 1 8586
mp 8577 8587 1523
mp 8413 8588 1523
mp 6991 8573 8589
mp 7180 8590 1523
subst 8459 1 5 8591 1523
mp 8444 1523 8592
intro 8593
gen 8594
mp 8415 8432 8595
intro 8596
dne 8597
intro 8598
intro 8599
intro 8600
gen 8601
gen 8602
gen 8603
gen 8604
gen 8605
gen 8606
gen 8607
mp 832 8398 8608
intro 8609
imp 445 365
imp 326 8611
all 8612
+ 446 17
+ 8614 1
= 8615 5
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
imp 8613 8620
imp 8621 89
imp 8622 89
imp 326 8623
imp 8624 89
imp 8625 89
all 8626
+ 1312 1
= 8628 5
imp 8629 89
all 8630
imp 8631 89
imp 8632 89
imp 368 8633
imp 8634 89
imp 8635 89
imp 326 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
spec 378 113 1523
spec 8641 5 8642
imp 807 277
imp 948 8644
all 8645
all 8646
imp 8647 89
imp 1004 8648
imp 8649 89
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
imp 774 725
imp 758 8657
all 8658
all 8659
imp 8660 89
all 8661
= 2005 5
imp 8663 89
all 8664
imp 8665 89
imp 2826 365
imp 326 8667
all 8668
= 1030 5
imp 8670 89
all 8671
imp 8672 89
imp 807 725
imp 948 8674
all 8675
all 8676
imp 8677 89
all 8678
imp 8679 89
imp 8673 8680
imp 8669 8681
imp 326 8682
imp 7923 725
imp 589 8684
all 8685
all 8686
imp 8687 89
all 8688
imp 8689 89
imp 2425 8690
imp 368 8691
imp 326 8692
all 8693
= 1179 599
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
imp 596 8699
imp 8700 89
imp 8701 725
imp 589 8702
all 8703
all 8704
imp 8705 89
all 8706
imp 8707 89
imp 7042 8708
imp 368 8709
imp 326 8710
all 8711
all 8712
spec 738 127 1523
spec 8713 112 8714
spec 8694 17 8715
spec 8683 1 8716
mp 326 8717 1523
mp 8613 8718 1523
= 2005 8614
imp 8720 89
all 8721
imp 8722 89
= 1030 1312
imp 8724 89
all 8725
imp 8726 89
imp 8632 8673
imp 8727 8728
= 2421 17
imp 8730 89
all 8731
imp 8732 89
imp 108 2425
imp 8733 8734
all 8735
spec 125 127 1523
spec 8736 3400 8737
spec 8729 1 8738
= 3400 3400
spec 8721 5 1523
refl 3400
law 8742
mp 8740 8741 8743
intro 8744
mp 8723 8739 8745
mp 8619 8746 1523
mp 8666 8719 8747
= 1046 1121
imp 8749 89
all 8750
imp 8751 89
+ 1126 446
= 17 8753
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
imp 8752 8758
imp 8759 89
imp 7923 277
imp 1116 8761
all 8762
all 8763
imp 8764 89
imp 8760 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
all 8771
imp 8772 89
= 637 7465
imp 8774 89
all 8775
imp 8776 89
* 1 7465
+ 8778 127
= 5 8779
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
imp 8777 8784
imp 8785 89
= 127 7567
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
imp 7565 8791
imp 8792 89
= 112 7567
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
imp 7565 8798
imp 8799 89
imp 8793 8800
imp 948 8801
all 8802
all 8803
imp 8804 89
imp 8786 8805
imp 8806 89
imp 8807 89
all 8808
imp 2826 494
imp 326 8810
all 8811
= 8 590
imp 8813 89
all 8814
imp 8815 89
imp 8816 575
imp 326 8817
all 8818
s 2863
= 169 8820
imp 8821 89
all 8822
imp 8823 89
* 1 8820
+ 8825 17
= 5 8826
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
imp 8824 8831
imp 8832 89
= 446 599
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
imp 596 8838
imp 8839 89
imp 8840 613
imp 1116 8841
all 8842
all 8843
imp 8844 89
imp 8833 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
imp 361 8850
imp 8819 8851
imp 571 8852
imp 361 450
imp 326 8854
all 8855
= 5 7173
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
imp 7172 8861
imp 8862 89
= 590 767
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
imp 764 8868
imp 8869 89
= 112 767
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
imp 764 8875
imp 8876 89
imp 8870 8877
imp 589 8878
all 8879
all 8880
imp 8881 89
imp 8863 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 445 8887
imp 8856 8888
imp 441 8889
all 8890
spec 629 1 1523
spec 628 5 8892
spec 8891 112 8893
spec 8853 17 8894
mp 322 8895 1523
mp 8812 8896 1523
= 8628 17
imp 8898 89
all 8899
imp 8900 89
= 113 1312
imp 8902 89
all 8903
imp 8904 89
= 128 4424
imp 8906 89
all 8907
imp 8908 89
+ 4424 1
= 8910 5
imp 8911 89
all 8912
imp 8913 89
imp 8914 710
imp 8909 8915
= 2005 17
imp 8917 89
all 8918
imp 8919 89
imp 108 8666
imp 8920 8921
all 8922
spec 125 17 1523
spec 8923 8614 8924
spec 8916 5 8925
+ 17 446
= 8927 8614
spec 8903 446 1523
spec 2392 446 2393
mp 8928 8929 8930
intro 8931
mp 8905 8926 8932
mp 8901 8933 1523
mp 117 8897 8934
= 1999 2315
imp 8936 89
all 8937
imp 8938 89
+ 2320 590
= 17 8940
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
imp 8939 8945
imp 8946 89
imp 7946 277
imp 2310 8948
all 8949
all 8950
imp 8951 89
imp 8947 8952
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
spec 8958 1 1523
imp 807 8800
imp 948 8962
all 8963
all 8964
imp 8965 89
imp 8786 8966
imp 8967 89
spec 8768 17 1523
mp 8786 1523 1523
= 446 7855
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
imp 7853 8975
imp 8976 89
= 127 7855
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
imp 7853 8982
imp 8983 89
imp 8977 8984
imp 7038 8985
= 446 767
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
imp 764 8991
imp 8992 89
imp 8870 8993
imp 2310 8994
all 8995
spec 8996 5 1523
spec 8986 1 8997
mp 948 8998 1523
* 380 798
s 9000
= 7 9001
imp 9002 89
all 9003
imp 9004 89
* 1 9001
+ 9006 5
= 1036 9007
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
imp 9005 9012
imp 9013 89
imp 9014 8977
imp 7038 9015
imp 7946 8870
imp 2310 9017
all 9018
spec 9019 5 1523
spec 9016 1 9020
mp 948 9021 1523
mp 807 9022 1523
mp 8793 8999 9023
intro 9024
intro 9025
gen 9026
gen 9027
mp 8965 8970 9028
intro 9029
mp 8968 8969 9030
intro 9031
mp 8770 8961 9032
intro 9033
intro 9034
mp 8804 1523 1523
intro 9036
intro 9037
mp 8806 1523 9038
intro 9039
dne 9040
mp 8804 9035 9041
intro 9042
intro 8970
intro 9044
mp 8806 1523 9045
intro 9046
dne 9047
mp 8786 9043 9048
intro 9049
mp 8807 9050 1523
mp 8960 1523 9051
intro 9052
gen 9053
mp 8809 8935 9054
intro 9055
dne 9056
mp 8773 1523 9057
intro 9058
gen 9059
mp 8662 8748 9060
intro 9061
dne 9062
intro 9063
mp 8619 1523 1523
intro 9065
intro 9066
mp 8621 1523 9067
intro 9068
dne 9069
mp 8619 9064 9070
intro 9071
mp 8613 1523 1523
intro 9073
intro 9074
mp 8621 1523 9075
intro 9076
dne 9077
mp 8613 9072 9078
intro 9079
mp 8622 1523 1523
intro 9081
intro 9082
mp 8624 1523 9083
intro 9084
dne 9085
mp 8622 9080 9086
intro 9087
mp 326 1523 1523
intro 9089
intro 9090
mp 8624 1523 9091
intro 9092
dne 9093
mp 326 9088 9094
intro 9095
mp 8625 9096 1523
mp 8656 1523 9097
intro 9098
gen 9099
mp 8627 8643 9100
intro 9101
dne 9102
gen 9103
gen 9104
gen 9105
gen 9106
mp 791 8610 9107
intro 9108
= 169 127
imp 9110 89
all 9111
imp 9112 89
imp 774 8800
imp 9113 9114
all 9115
all 9116
imp 9117 89
all 9118
imp 9119 89
imp 361 9120
all 9121
= 25 17
imp 9123 89
all 9124
imp 9125 89
spec 9121 5 1523
spec 92 5 1523
mp 9126 9127 9128
intro 9129
= 169 636
imp 9131 89
all 9132
imp 9133 89
imp 9134 9114
all 9135
all 9136
imp 9137 89
all 9138
imp 9139 89
imp 501 9140
imp 9121 9141
all 9142
= 2 17
imp 9144 89
all 9145
imp 9146 89
imp 262 726
all 9148
all 9149
imp 9150 89
all 9151
imp 9152 89
imp 9147 9153
ind 9121
= 0 270
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
imp 268 9160
imp 9161 89
imp 7574 9162
imp 262 9163
all 9164
all 9165
spec 9151 0 1523
= 169 17
imp 9168 89
all 9169
imp 9170 89
spec 181 5 1523
= 740 0
imp 9173 89
all 9174
imp 9175 89
imp 97 7046
imp 9176 9177
spec 7059 0 7060
spec 9178 5 9179
mp 262 9180 1523
spec 97 5 1523
mp 9147 9181 9182
mp 9171 9172 9183
intro 9184
dne 9185
intro 9186
intro 9187
gen 9188
gen 9189
mp 9166 9167 9190
intro 9191
intro 9192
mp 9154 9155 9193
mp 361 1523 1523
= 169 638
imp 9196 89
all 9197
imp 9198 89
imp 807 613
imp 9199 9200
all 9201
all 9202
imp 9203 89
all 9204
imp 9205 89
imp 7862 89
all 9207
imp 774 89
all 9209
imp 9210 89
= 798 270
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
imp 268 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
all 9221
spec 417 446 1523
spec 9222 127 9223
spec 9211 5 9224
imp 7923 8877
imp 852 9226
all 9227
all 9228
imp 9229 89
all 9230
imp 9231 89
* 636 446
s 9233
= 169 9234
imp 9235 89
all 9236
imp 9237 89
* 1 9234
+ 9239 17
= 5 9240
imp 9241 89
all 9242
imp 9243 89
imp 9244 89
imp 9238 9245
imp 9246 89
imp 8993 8877
imp 758 9248
all 9249
all 9250
imp 9251 89
imp 9247 9252
imp 9253 89
imp 9254 89
all 9255
= 313 446
imp 9257 89
all 9258
imp 9259 89
= 59 590
imp 9261 89
all 9262
imp 9263 89
imp 2826 9264
imp 326 9265
all 9266
* 638 590
s 9268
= 169 9269
imp 9270 89
all 9271
imp 9272 89
* 1 9269
+ 9274 17
= 5 9275
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
imp 9273 9280
imp 9281 89
= 590 800
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
imp 797 9287
imp 9288 89
= 112 800
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
imp 797 9294
imp 9295 89
imp 9289 9296
imp 948 9297
all 9298
all 9299
imp 9300 89
imp 9282 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 2826 9306
imp 9267 9307
imp 9260 9308
= 59 597
imp 9310 89
all 9311
imp 9312 89
imp 361 9313
imp 326 9314
all 9315
= 5 8437
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
imp 8436 9321
imp 9322 89
= 597 7916
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
imp 7914 9328
imp 9329 89
= 112 7916
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
imp 7914 9335
imp 9336 89
imp 9330 9337
imp 589 9338
all 9339
all 9340
imp 9341 89
imp 9323 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 8816 9347
imp 9316 9348
imp 1589 9349
all 9350
= 765 599
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
imp 596 9356
imp 9357 89
imp 9358 613
imp 589 9359
all 9360
all 9361
imp 9362 89
imp 585 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 361 9368
imp 578 9369
imp 571 9370
all 9371
all 9372
spec 629 5 1523
spec 9373 112 9374
spec 9351 17 9375
spec 9309 1 9376
mp 441 9377 1523
= 8 597
imp 9379 89
all 9380
imp 9381 89
imp 9382 9264
imp 326 9383
spec 9384 1 1523
mp 326 9385 1523
= 128 590
imp 9387 89
all 9388
imp 9389 89
= 25 446
imp 9391 89
all 9392
imp 9393 89
imp 8666 108
imp 9394 9395
spec 125 1 1523
spec 124 112 9397
spec 9396 446 9398
mp 445 9399 1523
mp 9390 9400 1523
mp 8816 9386 9401
intro 9402
intro 9403
gen 9404
mp 453 9378 9405
= 2421 127
imp 9407 89
all 9408
imp 9409 89
imp 7042 108
imp 8063 9411
spec 124 590 9397
spec 9412 112 9413
* 636 597
s 9415
= 7 9416
imp 9417 89
all 9418
imp 9419 89
* 1 9416
+ 9421 5
= 765 9422
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
imp 9420 9427
imp 9428 89
= 8 765
imp 9430 89
all 9431
imp 9432 89
imp 9429 9433
= 8 798
imp 9435 89
all 9436
imp 9437 89
imp 807 9438
all 9439
= 8 1036
imp 9441 89
all 9442
imp 9443 89
imp 8425 9444
all 9445
all 9446
spec 634 590 1523
spec 9447 446 9448
spec 9440 17 9449
spec 9434 1 9450
mp 7862 9451 1523
mp 9382 9414 9452
mp 9410 9453 1523
mp 445 9406 9454
imp 7946 9296
imp 6441 9456
all 9457
all 9458
imp 9459 89
all 9460
imp 9461 89
spec 9460 1 1523
= 5 446
imp 9464 89
= 740 597
imp 9466 89
all 9467
imp 9468 89
= 590 8538
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
imp 8537 9474
imp 9475 89
= 127 8538
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
imp 8537 9481
imp 9482 89
imp 9476 9483
imp 9469 9484
= 446 7916
imp 9486 89
all 9487
imp 9488 89
imp 9489 89
imp 7914 9490
imp 9491 89
imp 9330 9492
imp 1116 9493
all 9494
spec 9495 5 1523
spec 9485 1 9496
mp 758 9497 1523
* 380 1036
s 9499
= 7 9500
imp 9501 89
all 9502
imp 9503 89
* 1 9500
+ 9505 5
= 1179 9506
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
imp 9504 9511
imp 9512 89
imp 9513 9476
imp 9469 9514
imp 7970 9330
imp 1116 9516
all 9517
spec 9518 5 1523
spec 9515 1 9519
mp 758 9520 1523
mp 7923 9521 1523
mp 8993 9498 9522
intro 9523
spec 8066 446 8067
spec 8073 446 8074
mp 852 9526 1523
mp 5879 9525 9527
mp 9465 9528 1523
mp 758 9524 9529
mp 8877 1523 9530
intro 9531
* 6 765
s 9533
= 169 9534
imp 9535 89
all 9536
imp 9537 89
* 1 9534
+ 9539 17
= 127 9540
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
imp 9538 9545
imp 9546 89
subst 5843 5 446 1523 5911
* 848 798
s 9549
= 7 9550
imp 9551 89
all 9552
imp 9553 89
* 1 9550
+ 9555 5
= 1036 9556
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
imp 9554 9561
imp 9562 89
* 1022 765
s 9564
= 7 9565
imp 9566 89
all 9567
imp 9568 89
* 1 9565
+ 9570 5
= 127 9571
imp 9572 89
all 9573
imp 9574 89
imp 9575 89
imp 9569 9576
imp 9577 89
= 637 9550
imp 9579 89
all 9580
imp 9581 89
+ 9555 127
= 1036 9583
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
imp 9582 9588
imp 9589 89
* 1022 1036
s 9591
= 1046 9592
imp 9593 89
all 9594
imp 9595 89
* 1 9592
+ 9597 446
= 1179 9598
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
imp 9596 9603
imp 9604 89
= 7 9592
imp 9606 89
all 9607
imp 9608 89
+ 9597 5
= 1179 9610
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
imp 9609 9615
imp 9616 89
imp 9617 2523
imp 9605 9618
* 1222 1179
s 9620
= 169 9621
imp 9622 89
all 9623
imp 9624 89
* 1 9621
+ 9626 17
= 1084 9627
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
imp 9625 9632
imp 9633 89
= 7 9621
imp 9635 89
all 9636
imp 9637 89
+ 9626 5
= 1084 9639
imp 9640 89
all 9641
imp 9642 89
imp 9643 89
imp 9638 9644
imp 9645 89
imp 9646 104
imp 9634 9647
all 9648
* 380 1084
s 9650
= 169 9651
imp 9652 89
all 9653
imp 9654 89
* 1 9651
+ 9656 17
= 1047 9657
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
imp 9655 9662
imp 9663 89
= 7 9651
imp 9665 89
all 9666
imp 9667 89
+ 9656 5
= 1047 9669
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
imp 9668 9674
imp 9675 89
imp 9676 104
imp 9664 9677
all 9678
all 9679
= 1076 540
imp 9681 89
all 9682
imp 9683 89
imp 9684 89
imp 538 9685
imp 9686 89
= 1076 692
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
imp 691 9692
imp 9693 89
imp 9694 104
imp 9687 9695
all 9696
all 9697
all 9698
spec 705 798 1523
spec 9699 765 9700
spec 9680 446 9701
spec 9649 112 9702
spec 9619 1 9703
mp 9590 9704 1523
mp 9563 9705 1523
subst 9578 112 1 9706 1523
intro 9707
* 6 1036
s 9709
= 169 9710
imp 9711 89
all 9712
imp 9713 89
* 1 9710
+ 9715 17
= 1179 9716
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
imp 9714 9721
imp 9722 89
subst 2525 446 5 9548 2527
subst 9723 5 446 9724 1523
mp 9563 9708 9725
subst 9547 446 5 9548 9726
mp 8877 1523 9727
intro 9728
mp 9465 9532 9729
intro 9730
dne 9731
intro 9732
intro 9733
gen 9734
gen 9735
mp 9229 9463 9736
intro 9737
intro 9738
mp 9251 1523 1523
intro 9740
intro 9741
mp 9253 1523 9742
intro 9743
dne 9744
mp 9251 9739 9745
intro 9746
mp 9247 1523 1523
intro 9748
intro 9749
mp 9253 1523 9750
intro 9751
dne 9752
mp 9247 9747 9753
intro 9754
mp 9254 9755 1523
mp 9462 1523 9756
intro 9757
gen 9758
mp 9256 9455 9759
intro 9760
dne 9761
mp 9232 1523 9762
intro 9763
gen 9764
mp 9208 9225 9765
intro 9766
dne 9767
mp 9206 1523 9768
intro 9769
gen 9770
mp 9119 9195 9771
intro 9772
dne 9773
intro 9774
= 25 168
imp 9776 89
all 9777
imp 9778 89
imp 186 108
imp 9779 9780
spec 124 193 9397
spec 9781 17 9782
spec 102 1 1523
mp 102 9783 9784
mp 501 9785 1523
mp 361 9775 9786
intro 9787
intro 9788
gen 9789
mp 9143 9194 9790
mp 9122 9130 9791
intro 9792
intro 9793
intro 9794
gen 9795
gen 9796
gen 9797
gen 9798
mp 739 9109 9799
intro 9800
+ 548 5
= 9802 446
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
imp 691 9807
imp 9808 89
+ 548 17
= 9810 446
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
imp 538 9815
imp 9816 89
= 740 9234
imp 9818 89
all 9819
imp 9820 89
* 9234 1
+ 9822 112
= 9823 590
imp 9824 89
all 9825
imp 9826 89
imp 9827 89
imp 9821 9828
imp 9829 89
= 7 9234
imp 9831 89
all 9832
imp 9833 89
+ 9822 5
= 9835 590
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
imp 9834 9840
imp 9841 89
imp 9842 6531
imp 9830 9843
* 9269 1
+ 9845 17
= 9846 597
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
imp 9273 9851
imp 9852 89
= 7 9269
imp 9854 89
all 9855
imp 9856 89
+ 9845 5
= 9858 597
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
imp 9857 9863
imp 9864 89
imp 9865 104
imp 9853 9866
all 9867
= 662 765
imp 9869 89
all 9870
imp 9871 89
imp 9872 89
imp 661 9873
imp 9874 89
= 386 765
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
imp 384 9880
imp 9881 89
imp 9882 104
imp 9875 9883
all 9884
all 9885
spec 681 127 1523
spec 9886 263 9887
spec 9868 5 9888
spec 9844 1 9889
+ 9239 5
= 590 9891
imp 9892 89
all 9893
imp 9894 89
imp 9895 89
imp 9834 9896
imp 9897 89
imp 9898 9842
* 592 1
+ 9900 5
= 9901 597
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
imp 596 9906
imp 9907 89
imp 606 9908
all 9909
= 765 270
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
imp 268 9915
imp 9916 89
= 400 765
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
imp 268 9922
imp 9923 89
imp 9917 9924
all 9925
all 9926
spec 686 127 1523
spec 9927 112 9928
spec 9910 17 9929
spec 9899 5 9930
mp 547 9931 1523
mp 9817 9890 9932
spec 9899 1 9930
mp 699 9934 1523
mp 9809 9933 9935
intro 9936
intro 9937
gen 9938
gen 9939
gen 9940
gen 9941
gen 9942
mp 706 9801 9943
intro 9944
mp 268 1523 1523
intro 9946
intro 9947
mp 276 1523 9948
intro 9949
dne 9950
mp 268 1523 9951
mp 274 1523 1523
intro 9953
intro 9954
mp 276 1523 9955
intro 9956
dne 9957
spec 9812 1 1523
* 506 5
+ 9960 17
= 9961 1
subst 6217 127 270 1523 6329
= 9961 42
= 548 539
spec 66 264 1523
spec 9965 1 9966
refl 400
law 9968
subst 9964 399 269 9967 9969
subst 9962 270 127 9963 9970
mp 401 9959 9971
intro 9972
mp 9814 1523 9973
intro 9974
gen 9975
mp 273 9958 9976
intro 9977
dne 9978
mp 404 9952 9979
intro 9980
intro 9981
gen 9982
gen 9983
gen 9984
gen 9985
mp 687 9945 9986
intro 9987
imp 648 89
all 9989
+ 643 17
= 644 9991
= 1645 2391
= 127 112
imp 9993 9994
spec 6313 17 6314
spec 9995 643 9996
+ 6671 127
= 9998 1
+ 6658 112
+ 6671 112
= 10000 10001
imp 361 6531
imp 121 10003
spec 214 5 1523
spec 10004 1 10005
= 740 638
imp 10007 89
all 10008
imp 10009 89
= 637 848
imp 10011 89
all 10012
imp 10013 89
+ 952 112
= 10015 590
+ 6658 127
= 10017 590
imp 10018 204
imp 10016 10019
imp 10014 10020
= 1046 1022
imp 10022 89
all 10023
imp 10024 89
+ 1120 127
= 10026 597
* 848 1
+ 10028 446
= 10029 597
imp 10030 204
imp 10027 10031
imp 10025 10032
all 10033
= 1999 1222
imp 10035 89
all 10036
imp 10037 89
+ 2314 446
= 10039 765
* 1022 1
+ 10041 17
= 10042 765
imp 10043 204
imp 10040 10044
imp 10038 10045
all 10046
all 10047
= 637 1187
imp 10049 89
all 10050
imp 10051 89
+ 1223 112
= 10053 798
* 1222 1
+ 10055 17
= 10056 798
imp 10057 204
imp 10054 10058
imp 10052 10059
all 10060
all 10061
all 10062
= 644 1036
= 647 1036
imp 10065 204
imp 10064 10066
imp 642 10067
all 10068
all 10069
all 10070
all 10071
spec 656 446 1523
spec 10072 127 10073
spec 10063 17 10074
spec 10048 112 10075
spec 10034 1 10076
spec 10021 5 10077
mp 10010 10078 1523
mp 648 10079 1523
mp 645 10080 1523
mp 108 10006 10081
= 9998 590
= 10000 590
imp 10084 361
imp 10083 10085
imp 2094 10086
= 1999 1022
imp 10088 89
all 10089
imp 10090 89
+ 1120 446
= 10092 597
+ 10028 127
= 10094 597
imp 10095 204
imp 10093 10096
imp 10091 10097
all 10098
= 1023 1222
imp 10100 89
all 10101
imp 10102 89
+ 2314 590
= 10104 765
imp 10105 10044
imp 10103 10106
all 10107
all 10108
spec 10063 112 10074
spec 10109 17 10110
spec 10099 5 10111
spec 10087 1 10112
mp 642 10113 1523
mp 645 10114 1523
mp 648 10115 1523
mp 204 10082 10116
subst 5843 5 1 10117 5911
subst 5915 1 5 10118 5966
refl 9991
law 10120
subst 10002 5 1 10119 10121
= 1 10015
refl 647
law 10124
subst 10123 647 446 1523 10125
subst 6203 647 9991 10122 10126
subst 9999 446 9991 10127 1523
mp 9992 9997 10128
mp 6670 1523 10129
intro 10130
gen 10131
mp 9990 1523 10132
intro 10133
dne 10134
mp 37 1523 10135
intro 10136
gen 10137
mp 665 1523 10138
intro 10139
dne 10140
intro 10141
mp 673 1523 1523
intro 10143
intro 10144
mp 675 1523 10145
intro 10146
dne 10147
mp 673 10142 10148
intro 10149
mp 384 1523 1523
intro 10151
intro 10152
mp 675 1523 10153
intro 10154
dne 10155
mp 384 10150 10156
intro 10157
mp 676 10158 1523
intro 10159
mp 666 1523 1523
intro 10161
intro 10162
mp 668 1523 10163
intro 10164
dne 10165
mp 666 10160 10166
intro 10167
mp 661 1523 1523
intro 10169
intro 10170
mp 668 1523 10171
intro 10172
dne 10173
mp 661 10168 10174
intro 10175
mp 669 10176 1523
intro 10177
intro 10178
gen 10179
gen 10180
gen 10181
gen 10182
mp 682 9988 10183
intro 10184
s 9998
+ 10186 1
= 10187 9998
imp 10188 89
all 10189
imp 10190 89
spec 181 644 1523
+ 10015 1
= 10193 9998
imp 10194 89
all 10195
imp 10196 89
= 10187 10015
imp 10198 89
all 10199
imp 10200 89
+ 7218 446
s 10202
+ 10203 1
* 848 17
+ 10205 127
= 10204 10206
imp 10207 89
all 10208
imp 10209 89
+ 10206 1
= 10211 5
imp 10212 89
all 10213
imp 10214 89
= 10204 5
imp 10216 89
all 10217
imp 10218 89
imp 10215 10219
imp 10210 10220
* 1022 127
+ 10222 590
s 10223
+ 10224 1
= 10225 17
imp 10226 89
all 10227
imp 10228 89
= 10225 5
imp 10230 89
all 10231
imp 10232 89
imp 108 10233
imp 10229 10234
all 10235
s 644
spec 125 10237 1523
spec 10236 647 10238
spec 10221 644 10239
+ 6671 638
+ 10241 1
= 10242 10015
imp 10243 89
all 10244
imp 10245 89
= 10187 10241
imp 10247 89
all 10248
imp 10249 89
+ 7218 848
= 10204 10251
imp 10252 89
all 10253
imp 10254 89
+ 10251 1
= 10256 5
imp 10257 89
all 10258
imp 10259 89
imp 10260 10219
imp 10255 10261
+ 643 636
spec 10236 10263 10238
spec 10262 647 10264
+ 6671 636
+ 10266 1
= 10267 10241
imp 10268 89
all 10269
imp 10270 89
= 10187 10266
imp 10272 89
all 10273
imp 10274 89
+ 7218 638
= 10204 10276
imp 10277 89
all 10278
imp 10279 89
+ 10276 1
= 10281 5
imp 10282 89
all 10283
imp 10284 89
imp 10285 10219
imp 10280 10286
+ 643 380
spec 10236 10288 10238
spec 10287 10263 10289
= 10237 10288
= 10186 1
imp 10292 10219
spec 110 10237 1523
spec 10293 10288 10294
= 1 10266
addS 643 112
law 10297
refl 10288
law 10299
subst 10296 10288 10237 10298 10300
mp 10291 10295 10301
mp 10275 10290 10302
+ 6671 1
= 10304 6671
imp 10305 89
all 10306
imp 10307 89
+ 7218 1
= 10309 7218
imp 10310 89
all 10311
imp 10312 89
+ 7218 5
= 10281 10314
imp 10315 89
all 10316
imp 10317 89
imp 2821 10318
imp 10313 10319
+ 10222 1
= 10321 10222
imp 10322 89
all 10323
imp 10324 89
+ 10222 17
+ 10326 1
+ 10222 5
= 10327 10328
imp 10329 89
all 10330
imp 10331 89
imp 108 10332
imp 10325 10333
all 10334
+ 8240 1
= 10336 112
imp 10337 89
all 10338
imp 10339 89
+ 8240 17
+ 10341 1
= 10342 135
imp 10343 89
all 10344
imp 10345 89
imp 108 10346
imp 10340 10347
all 10348
all 10349
spec 144 643 1523
spec 10350 643 10351
spec 10335 380 10352
spec 10320 636 10353
spec 92 643 1523
mp 10308 10354 10355
mp 642 10356 1523
mp 10271 10303 10357
mp 10250 10265 10358
+ 952 1
= 10360 10015
imp 10361 89
all 10362
imp 10363 89
= 10242 952
imp 10365 89
all 10366
imp 10367 89
= 10256 10205
imp 10369 89
all 10370
imp 10371 89
+ 10205 1
= 10373 5
imp 10374 89
all 10375
imp 10376 89
imp 10377 10260
imp 10372 10378
+ 10222 1022
+ 10380 1
= 10381 17
imp 10382 89
all 10383
imp 10384 89
= 10381 5
imp 10386 89
all 10387
imp 10388 89
imp 108 10389
imp 10385 10390
all 10391
spec 125 10263 1523
spec 10392 646 10393
spec 10379 647 10394
* 638 168
+ 10396 1
= 10397 952
imp 10398 89
all 10399
imp 10400 89
= 10242 10396
imp 10402 89
all 10403
imp 10404 89
* 848 380
= 10256 10406
imp 10407 89
all 10408
imp 10409 89
+ 10406 1
= 10411 5
imp 10412 89
all 10413
imp 10414 89
imp 10415 10260
imp 10410 10416
* 636 6
spec 10392 10418 10393
spec 10417 646 10419
= 10263 10418
= 10241 1
imp 10422 10260
spec 110 10263 1523
spec 10423 10418 10424
= 1 10396
mulS 636 5
law 10427
refl 10418
law 10429
subst 10426 10418 10263 10428 10430
mp 10421 10425 10431
mp 10405 10420 10432
= 10411 1120
imp 10434 89
all 10435
imp 10436 89
imp 7046 10437
imp 7217 10438
= 1023 1022
imp 10440 89
all 10441
imp 10442 89
+ 2992 1
= 10444 2314
imp 10445 89
all 10446
imp 10447 89
imp 108 10448
imp 10443 10449
all 10450
= 3522 112
imp 10452 89
all 10453
imp 10454 89
* 1222 17
+ 10456 1
= 10457 148
imp 10458 89
all 10459
imp 10460 89
imp 108 10461
imp 10455 10462
all 10463
all 10464
spec 157 636 1523
spec 10465 636 10466
spec 10451 6 10467
spec 10439 1 10468
mp 7213 10469 7252
mp 186 10470 1523
mp 10401 10433 10471
mp 10368 10395 10472
= 647 647
spec 10362 17 1523
mp 10474 10475 10125
intro 10476
mp 10364 10473 10477
mp 10246 10359 10478
mp 10201 10240 10479
= 647 644
= 10015 1
imp 10482 10215
spec 110 647 1523
spec 10483 644 10484
= 1 9998
refl 644
law 10487
subst 10486 644 446 1523 10488
subst 10482 446 644 10489 1523
mp 10481 10485 10490
mp 10197 10480 10491
mp 10191 10192 10492
intro 10493
imp 204 89
spec 236 1 1523
spec 235 5 10496
mp 10495 10497 1523
mp 186 10494 10498
intro 10499
dne 10500
intro 10501
intro 10502
intro 10503
gen 10504
gen 10505
gen 10506
gen 10507
gen 10508
gen 10509
mp 657 10185 10510
intro 10511
+ 5 269
= 10513 127
spec 9392 269 1523
* 5 506
+ 17 10516
= 10517 1
= 25 42
spec 15 5 1523
spec 10519 269 10520
subst 10518 270 127 9963 10521
mp 10514 10515 10522
intro 10523
mp 9394 1523 10524
intro 10525
gen 10526
mp 273 9958 10527
intro 10528
dne 10529
intro 10530
gen 10531
gen 10532
gen 10533
gen 10534
mp 635 10512 10535
intro 10536
= 7 127
imp 10538 89
all 10539
imp 10540 89
* 6 446
s 10542
* 10543 1
* 9234 17
s 10545
= 10544 10546
imp 10547 89
all 10548
imp 10549 89
imp 10541 10550
all 10551
imp 10552 89
all 10553
imp 204 450
imp 326 10555
all 10556
* 6 590
s 10558
* 10559 1
* 7849 17
s 10561
= 10560 10562
imp 10563 89
all 10564
imp 10565 89
imp 501 10566
all 10567
imp 10568 89
all 10569
imp 10570 89
imp 10557 10571
imp 441 10572
spec 520 17 1523
spec 10573 5 10574
mp 571 10575 1523
mp 578 10576 1523
+ 9239 112
= 5 10578
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
imp 9821 10583
imp 10584 89
imp 774 8877
imp 758 10586
all 10587
all 10588
imp 10589 89
imp 10585 10590
imp 10591 89
imp 10592 89
all 10593
imp 10594 89
s 9960
* 505 446
+ 10597 17
* 10596 10598
+ 446 10599
= 10600 540
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
imp 538 10605
imp 10606 89
* 9269 112
s 10608
* 9268 597
+ 10610 127
* 10609 10611
+ 597 10612
= 10613 599
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
imp 596 10618
imp 10619 89
imp 606 10620
imp 589 10621
all 10622
all 10623
imp 10624 89
imp 10607 10625
imp 10626 89
s 399
* 263 127
+ 10629 5
* 10628 10630
+ 127 10631
spec 10593 10632 1523
= 25 505
imp 10634 89
all 10635
imp 10636 89
imp 121 8072
spec 175 5 1523
spec 10638 263 10639
= 128 505
imp 10641 89
all 10642
imp 10643 89
= 25 127
imp 10645 89
all 10646
imp 10647 89
= 113 446
imp 10649 89
all 10650
imp 10651 89
imp 8666 121
imp 10652 10653
= 128 17
imp 10655 89
all 10656
imp 10657 89
imp 108 710
imp 10658 10659
all 10660
spec 125 5 1523
spec 10661 112 10662
spec 10654 263 10663
mp 10648 10664 1523
+ 7748 1
= 10666 505
imp 10667 89
all 10668
imp 10669 89
= 128 7748
imp 10671 89
all 10672
imp 10673 89
* 51 446
= 2005 10675
imp 10676 89
all 10677
imp 10678 89
+ 10675 1
= 10680 5
imp 10681 89
all 10682
imp 10683 89
imp 10684 8666
imp 10679 10685
= 1030 17
imp 10687 89
all 10688
imp 10689 89
imp 108 8673
imp 10690 10691
all 10692
spec 125 112 1523
spec 10693 3417 10694
spec 10686 263 10695
= 112 3417
imp 2523 8666
spec 110 112 1523
spec 10698 3417 10699
= 1 7748
spec 56 112 1523
refl 3417
law 10703
subst 10701 3417 112 10702 10704
mp 10697 10700 10705
mp 10674 10696 10706
= 128 127
imp 10708 89
all 10709
imp 10710 89
= 10680 643
imp 10712 89
all 10713
imp 10714 89
imp 8666 10715
imp 6795 10716
= 313 638
imp 10718 89
all 10719
imp 10720 89
+ 3415 1
= 10722 952
imp 10723 89
all 10724
imp 10725 89
imp 108 10726
imp 10721 10727
all 10728
= 10722 148
imp 10730 89
all 10731
imp 10732 89
imp 108 10733
imp 571 10734
all 10735
all 10736
spec 157 51 1523
spec 10737 168 10738
spec 10729 112 10739
spec 10717 112 10740
mp 6791 10741 6804
spec 92 112 1523
mp 10711 10742 10743
mp 10670 10707 10744
mp 10644 10665 10745
mp 10637 10640 10746
mp 538 1523 10747
* 1 10630
+ 10749 127
* 10750 264
+ 10751 5
= 10632 10752
spec 10602 10750 1523
s 548
* 10755 10598
+ 446 10756
* 1 10598
+ 10758 446
* 10759 506
+ 10760 17
= 10757 10761
s 9822
* 9233 590
+ 10764 5
* 10763 10765
+ 590 10766
* 1 10765
+ 10768 590
* 10769 9234
+ 10770 5
= 10767 10771
all 10772
s 9845
* 9268 17
+ 10775 5
* 10774 10776
+ 17 10777
* 1 10776
+ 10779 17
* 10780 9269
+ 10781 5
= 10778 10782
all 10783
all 10784
spec 533 263 1523
spec 10785 127 10786
spec 10773 5 10787
spec 10762 1 10788
mp 10753 10754 10789
intro 10790
mp 10604 10748 10791
intro 10792
mp 10607 1523 10793
= 9900 10612
imp 10795 89
all 10796
imp 10797 89
* 8400 1
= 10799 5
imp 10800 89
all 10801
imp 10802 89
= 5755 8437
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
imp 8436 10808
imp 10809 89
imp 10803 10810
imp 8444 10811
+ 10764 112
* 10546 10813
= 169 8446
imp 10815 89
all 10816
imp 10817 89
+ 8451 17
= 798 10819
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
imp 10818 10824
imp 10825 89
* 8446 1
= 10827 5
imp 10828 89
all 10829
imp 10830 89
+ 798 5
= 10832 10819
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
imp 10818 10837
imp 10838 89
imp 10831 10839
imp 10826 10840
all 10841
= 169 9001
imp 10843 89
all 10844
imp 10845 89
+ 9006 17
= 1036 10847
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
imp 10846 10852
imp 10853 89
* 9001 1
= 10855 5
imp 10856 89
all 10857
imp 10858 89
+ 1036 5
= 10860 10847
imp 10861 89
all 10862
imp 10863 89
imp 10864 89
imp 10846 10865
imp 10866 89
imp 10859 10867
imp 10854 10868
all 10869
all 10870
= 1179 540
imp 10872 89
all 10873
imp 10874 89
imp 10875 89
imp 538 10876
imp 10877 89
+ 1179 5
= 10879 540
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
imp 538 10884
imp 10885 89
imp 552 10886
imp 10878 10887
all 10888
all 10889
all 10890
spec 566 590 1523
spec 10891 446 10892
spec 10871 5 10893
spec 10842 1 10894
spec 10812 10814 10895
mp 606 10896 1523
= 9900 10609
imp 10898 89
all 10899
imp 10900 89
* 848 597
s 10902
* 10903 127
s 10904
= 10799 10905
imp 10906 89
all 10907
imp 10908 89
* 10905 5
= 10799 10910
imp 10911 89
all 10912
imp 10913 89
imp 10909 10914
= 10827 17
imp 10916 89
all 10917
imp 10918 89
= 10827 69
imp 10920 89
all 10921
imp 10922 89
imp 10919 10923
all 10924
spec 346 10543 1523
spec 10925 10546 10926
spec 10915 10813 10927
* 6 597
s 10929
* 10930 1
= 10931 10905
imp 10932 89
all 10933
imp 10934 89
imp 2774 10935
spec 10936 5 1523
mp 589 10937 1523
mp 10901 10928 10938
mp 10798 10897 10939
intro 10940
intro 10941
gen 10942
gen 10943
mp 10624 10794 10944
intro 10945
mp 10627 10633 10946
intro 10947
mp 10595 1523 10948
intro 10949
gen 10950
mp 10554 10577 10951
intro 10952
dne 10953
intro 10954
intro 10955
intro 10956
gen 10957
gen 10958
gen 10959
gen 10960
mp 630 10537 10961
intro 10962
mp 538 1523 1523
intro 10964
intro 10965
mp 546 1523 10966
intro 10967
dne 10968
mp 538 1523 10969
mp 544 1523 1523
intro 10971
intro 10972
mp 546 1523 10973
intro 10974
dne 10975
+ 590 17
= 10977 10578
imp 10978 89
all 10979
imp 10980 89
= 9822 17
imp 10982 89
all 10983
+ 9274 127
= 1813 10985
imp 10986 89
all 10987
imp 10988 89
* 8 9234
+ 10990 112
= 10977 10991
spec 10987 8 1523
* 18 9269
+ 10994 127
= 2391 10995
* 5 9234
+ 10997 112
subst 6042 590 10998 1523 6151
* 17 9269
+ 11000 127
+ 11001 1
= 11002 10995
* 9269 5
= 1 11004
refl 9822
law 11006
subst 11005 9822 17 1523 11007
subst 6673 17 9822 11008 6681
+ 11001 11004
= 11010 1
* 1 2508
* 5 2508
+ 1720 112
+ 11013 11014
+ 5 11015
+ 2776 11016
+ 11012 11017
+ 1 11018
= 1 10995
= 10995 1
+ 11013 1720
+ 5 11022
+ 2776 11023
+ 11012 11024
+ 1 11025
+ 11026 112
* 17 1551
+ 11028 1722
+ 17 11029
+ 1678 11030
+ 1675 11031
+ 5 11032
+ 11033 127
= 11034 1
+ 11025 112
+ 1 11036
+ 11032 127
+ 5 11038
= 11039 8
= 11038 1
+ 11024 112
+ 11012 11042
+ 11031 127
+ 1675 11044
+ 1675 1
= 11045 11046
= 11044 1
+ 11023 112
+ 2776 11049
+ 11030 127
+ 1678 11051
+ 1678 1
= 11052 11053
= 11051 1
+ 11022 112
+ 5 11056
+ 11029 127
+ 17 11058
= 11059 25
+ 11029 1
+ 1722 1
+ 11028 11062
= 11061 11063
* 112 1714
+ 11065 5
+ 11066 1
+ 11065 8
= 11067 11068
all 11069
spec 23 11013 1523
spec 11070 1720 11071
spec 11064 112 11072
refl 11057
law 11074
subst 11060 11056 11015 11073 11075
+ 11030 1
+ 17 11061
= 11077 11078
+ 112 8
= 159 11080
all 11081
spec 23 5 1523
spec 11082 11022 11083
spec 11079 112 11084
subst 11055 11057 11016 11076 11085
refl 11050
law 11087
subst 11054 11049 11016 11086 11088
+ 11031 1
+ 1678 11077
= 11090 11091
+ 1680 5
+ 11093 1
+ 1680 8
= 11094 11095
all 11096
spec 23 2776 1523
spec 11097 11023 11098
spec 11092 112 11099
subst 11048 11050 11017 11089 11100
refl 11043
law 11102
subst 11047 11042 11017 11101 11103
+ 11032 1
+ 1675 11090
= 11105 11106
* 17 1714
+ 11108 5
+ 11109 1
+ 11108 8
= 11110 11111
all 11112
spec 23 11012 1523
spec 11113 11024 11114
spec 11107 112 11115
subst 11041 11043 11018 11104 11116
refl 11037
law 11118
subst 11040 11036 11018 11117 11119
+ 11033 1
+ 5 11105
= 11121 11122
spec 23 1 1523
spec 22 11025 11124
spec 11123 112 11125
subst 11035 11037 11019 11120 11126
= 10995 1645
= 10994 1
+ 2508 446
+ 51 11130
* 13 11131
+ 5 17
+ 1551 590
+ 51 11134
* 11133 11135
= 11136 1
+ 11012 2776
+ 1 11138
+ 11139 11023
+ 1675 1678
+ 5 11141
+ 11142 11030
= 11143 1
+ 11138 11023
+ 1 11145
+ 11141 11030
+ 5 11147
= 11148 8
+ 11141 1
+ 1675 11053
= 11150 11151
spec 11113 2776 11114
spec 11152 11023 11153
refl 11146
law 11155
subst 11149 11145 11025 11154 11156
+ 11142 1
+ 5 11150
= 11158 11159
spec 22 11138 11124
spec 11160 11023 11161
subst 11144 11146 11026 11157 11162
* 1 11131
* 5 11131
+ 11164 11165
* 5 11135
* 17 11135
+ 11167 11168
= 11169 1
+ 11139 11165
+ 11142 11168
= 11172 11158
= 11168 1
* 5 51
* 5 11130
+ 11175 11176
* 17 51
* 17 11134
+ 11178 11179
= 11180 1
+ 5 11176
+ 17 11179
= 11183 25
+ 1551 1
* 17 11185
+ 11028 70
= 11186 11187
* 112 8
+ 148 335
= 11189 11190
all 11191
spec 74 5 1523
spec 11192 2508 11193
spec 11188 446 11194
refl 11182
law 11196
subst 11184 11176 11022 11195 11197
+ 1 11179
= 11180 11199
spec 53 5 1523
refl 11177
law 11202
subst 11200 11175 5 11201 11203
subst 11181 11182 11023 11198 11204
* 17 313
+ 11178 70
= 11206 11207
spec 11192 51 11193
spec 11208 11130 11209
subst 11174 11177 11023 11205 11210
refl 11171
law 11212
subst 11173 11165 11023 11211 11213
+ 1 11168
= 11169 11215
= 11167 1
* 1 11130
+ 52 11218
* 5 11134
+ 11175 11220
= 11221 1
+ 1 11218
+ 5 11220
= 11224 8
* 5 11185
+ 1675 59
= 11226 11227
spec 74 1 1523
spec 73 2508 11229
spec 11228 446 11230
refl 11223
law 11232
subst 11225 11218 11138 11231 11233
+ 1 11220
= 11221 11235
spec 53 1 1523
refl 11219
law 11238
subst 11236 52 1 11237 11239
subst 11222 11223 11139 11234 11240
* 5 313
+ 11175 59
= 11242 11243
spec 73 51 11229
spec 11244 11130 11245
subst 11217 11219 11139 11241 11246
refl 11166
law 11248
subst 11216 11164 11139 11247 11249
subst 11170 11171 11140 11214 11250
* 11133 1
+ 59 70
= 11252 11253
spec 80 1 1523
spec 79 5 11255
spec 11254 11131 11256
subst 11137 11166 11140 11251 11257
subst 11137 11140 11026 11163 11258
* 13 9234
* 11133 9269
= 11261 11252
= 9269 1
+ 11130 51
+ 11134 51
= 11265 1
+ 51 446
+ 2508 11267
+ 1551 313
+ 51 11185
= 11269 11270
+ 1714 8
+ 1714 1
+ 5 11273
= 11272 11274
all 11275
spec 34 2508 1523
spec 11276 51 11277
spec 11271 446 11278
+ 446 51
+ 2508 11280
+ 590 51
+ 1551 11282
= 11283 11185
+ 1 590
= 1030 11285
spec 15 446 1523
spec 11286 51 11287
refl 11281
law 11289
subst 11284 11280 11267 11288 11290
+ 11134 1
+ 1551 1030
= 11292 11293
+ 1714 5
+ 11295 1
= 11296 11272
all 11297
spec 23 2508 1523
spec 11298 446 11299
spec 11294 51 11300
subst 11266 11281 11268 11291 11301
subst 11266 11268 11131 11279 11302
s 11130
= 1 11265
+ 11130 0
s 11306
+ 11134 0
s 11308
= 11309 193
add0 11130
law 11311
refl 11307
law 11313
subst 11310 11306 11130 11312 11314
addS 11130 0
law 11316
subst 11266 11307 11304 11315 11317
refl 11264
law 11319
subst 11305 11264 11304 11318 11320
= 9269 193
= 9268 1
+ 51 127
* 11324 446
* 11267 590
= 11326 1
+ 446 2508
spec 11286 2508 11287
+ 10675 2508
+ 5775 1551
+ 1 1551
= 11331 11332
spec 56 446 1523
refl 11330
law 11335
subst 11333 10675 446 11334 11336
* 11267 1
+ 55 1521
= 11338 11339
spec 3440 127 3441
spec 11340 446 11341
subst 11327 11330 11328 11337 11342
subst 11327 11328 11130 11329 11343
= 9268 1705
= 638 1
= 2005 4512
spec 15 127 1523
spec 11347 51 11348
= 1 11280
= 11280 1
+ 446 0
s 11352
= 11353 193
add0 127
law 11355
refl 1655
law 11357
subst 11354 1654 127 11356 11358
addS 127 0
law 11360
subst 11351 1655 636 11359 11361
refl 1649
law 11363
subst 11350 1649 636 11362 11364
subst 11346 1649 11324 11349 11365
refl 9233
law 11367
subst 11345 636 11324 11366 11368
subst 11323 11325 11130 11344 11369
refl 9234
law 11371
subst 11322 9233 11130 11370 11372
subst 11263 11304 11264 11321 11373
subst 11263 11264 11131 11303 11374
refl 11260
law 11376
subst 11262 9234 11131 11375 11377
= 10994 9274
spec 10519 1 10520
refl 10990
law 11381
subst 11379 8 13 11380 11382
subst 11129 11260 11132 11378 11383
subst 11129 11132 11026 11259 11384
refl 10991
law 11386
subst 11128 10990 11026 11385 11387
subst 11021 11027 11019 11127 11388
subst 11020 10991 11019 11389 11387
+ 11016 11139
+ 1722 127
+ 11028 11392
+ 17 11393
+ 11394 11142
= 11395 1
+ 2776 11015
+ 11012 11397
+ 1 11398
+ 5 11399
+ 1678 11393
+ 1675 11401
+ 5 11402
+ 17 11403
= 11404 1
+ 5 11398
+ 1 11406
+ 17 11402
+ 5 11408
= 11409 8
= 11408 1
+ 5 11397
+ 11012 11412
+ 17 11401
+ 1675 11414
= 11415 11046
+ 17 11053
+ 1678 25
= 11417 11418
+ 5 113
= 11080 11420
all 11421
spec 34 5 1523
spec 11422 2776 11423
spec 11419 11015 11424
refl 11413
law 11426
subst 11416 11412 11017 11425 11427
+ 17 11046
+ 1675 25
= 11429 11430
spec 11422 11012 11423
spec 11431 11397 11432
subst 11411 11413 11018 11428 11433
refl 11407
law 11435
subst 11410 11406 11018 11434 11436
spec 11422 1 11423
spec 32 11398 11438
subst 11405 11407 11019 11437 11439
+ 11015 11139
+ 5 11441
+ 11393 11142
+ 17 11443
= 11444 25
= 11443 1
+ 2776 11014
+ 11012 11447
+ 1 11448
+ 11013 11449
+ 1678 11392
+ 1675 11451
+ 5 11452
+ 11028 11453
= 11454 1
+ 11013 11448
+ 1 11456
+ 11028 11452
+ 5 11458
= 11459 8
= 11458 1
+ 11013 11447
+ 11012 11462
+ 11028 11451
+ 1675 11464
= 11465 11046
+ 11028 11053
+ 11028 1
+ 1678 11468
= 11467 11469
+ 11065 1
+ 5 11471
= 11068 11472
all 11473
spec 34 11013 1523
spec 11474 2776 11475
spec 11470 11014 11476
refl 11463
law 11478
subst 11466 11462 11397 11477 11479
+ 11028 11046
+ 1675 11468
= 11481 11482
spec 11474 11012 11475
spec 11483 11447 11484
subst 11461 11463 11398 11480 11485
refl 11457
law 11487
subst 11460 11456 11398 11486 11488
+ 11028 8
+ 5 11468
= 11490 11491
spec 11474 1 11475
spec 11492 11448 11493
subst 11455 11457 11399 11489 11494
+ 11014 11139
+ 11013 11496
+ 11392 11142
+ 11028 11498
= 11499 11468
= 11498 1
+ 2776 112
+ 11012 11502
+ 1 11503
+ 1720 11504
+ 1678 127
+ 1675 11506
+ 5 11507
+ 1722 11508
= 11509 1
+ 1720 11503
+ 1 11511
+ 1722 11507
+ 5 11513
= 11514 8
= 11513 1
+ 1720 11502
+ 11012 11517
+ 1722 11506
+ 1675 11519
= 11520 11046
+ 1722 11053
+ 1678 11062
= 11522 11523
+ 5456 8
+ 5456 1
+ 5 11526
= 11525 11527
all 11528
spec 34 1720 1523
spec 11529 2776 11530
spec 11524 112 11531
refl 11518
law 11533
subst 11521 11517 11447 11532 11534
+ 1722 11046
+ 1675 11062
= 11536 11537
spec 11529 11012 11530
spec 11538 11502 11539
subst 11516 11518 11448 11535 11540
refl 11512
law 11542
subst 11515 11511 11448 11541 11543
+ 1722 8
+ 5 11062
= 11545 11546
spec 11529 1 11530
spec 11547 11503 11548
subst 11510 11512 11449 11544 11549
+ 112 11139
+ 1720 11551
+ 127 11142
+ 1722 11553
= 11554 11062
= 11553 1
+ 112 11138
+ 1 11557
+ 127 11141
+ 5 11559
= 11560 8
= 11559 1
+ 112 2776
+ 11012 11563
+ 127 1678
+ 1675 11565
= 11566 11046
spec 1646 2776 1647
refl 11564
law 11569
subst 11567 11563 11502 11568 11570
+ 127 11046
+ 1675 128
= 11572 11573
+ 446 8
+ 5 2005
= 11575 11576
all 11577
spec 34 112 1523
spec 11578 11012 11579
spec 11574 2776 11580
subst 11562 11564 11503 11571 11581
refl 11558
law 11583
subst 11561 11557 11503 11582 11584
+ 127 8
+ 5 128
= 11586 11587
spec 11578 1 11579
spec 11588 11138 11589
subst 11556 11558 11504 11585 11590
refl 11552
law 11592
subst 11555 11551 11504 11591 11593
+ 11392 1
+ 1722 128
= 11595 11596
+ 5456 5
+ 11598 1
= 11599 11525
all 11600
spec 23 1720 1523
spec 11601 112 11602
spec 11597 11139 11603
subst 11501 11552 11505 11594 11604
subst 11501 11505 11449 11550 11605
refl 11497
law 11607
subst 11500 11496 11449 11606 11608
+ 11393 1
+ 11028 11595
= 11610 11611
spec 11070 11014 11071
spec 11612 11139 11613
subst 11446 11497 11450 11609 11614
subst 11446 11450 11399 11495 11615
refl 11442
law 11617
subst 11445 11441 11399 11616 11618
+ 11394 1
+ 17 11610
= 11620 11621
spec 11082 11015 11083
spec 11622 11139 11623
subst 11396 11442 11400 11619 11624
subst 11396 11400 11019 11440 11625
+ 11016 9822
+ 11394 11004
= 11628 11620
= 11004 1
* 11131 1
* 11135 5
= 11632 1
* 11130 1
+ 55 11634
* 11134 5
+ 244 11636
= 11637 1
+ 1 11634
+ 5 11636
= 11640 8
= 11636 1
* 2508 1
+ 11643 1521
+ 1713 1530
= 11645 1
+ 11012 1521
+ 1675 1530
= 11648 11046
spec 1734 1 1735
refl 11647
law 11651
subst 11649 1521 2776 11650 11652
+ 1 1530
= 11645 11654
= 1713 1
* 127 2776
= 1717 1
* 1 127
* 11659 446
* 1720 1
* 5 1521
= 11661 11662
spec 86 1 1523
spec 85 127 11664
spec 11663 446 11665
* 3402 446
= 1730 1705
= 1521 2776
spec 66 127 1523
spec 11669 1 11670
refl 11667
law 11672
subst 11668 3402 11659 11671 11673
= 1 1730
* 1729 1
* 446 59
= 11676 11677
* 1530 1
* 590 59
= 11679 11680
all 11681
spec 86 127 1523
spec 11682 1 11683
spec 11678 446 11684
subst 11675 11667 11657 11685 11673
subst 11658 11667 11660 11674 11686
subst 11658 11660 11012 11666 11687
* 127 1521
= 1755 1521
refl 11689
law 11691
subst 11690 1521 2776 11650 11692
* 1551 1
* 446 1724
= 11694 11695
spec 11682 446 11683
spec 11696 1 11697
subst 11656 11689 11657 11693 11698
subst 11656 11657 11012 11688 11699
refl 11644
law 11701
subst 11655 11643 11012 11700 11702
subst 11646 11647 11138 11653 11703
* 11134 1
+ 11694 1724
= 11705 11706
* 11295 1
+ 1761 59
= 11708 11709
all 11710
spec 80 2508 1523
spec 11711 446 11712
spec 11707 1 11713
subst 11642 11644 11138 11704 11714
refl 11639
law 11716
subst 11641 11634 11138 11715 11717
+ 1 11636
= 11637 11719
spec 56 1 1523
refl 11635
law 11722
subst 11720 55 1 11721 11723
subst 11638 11639 11139 11718 11724
* 11135 1
+ 55 11705
= 11726 11727
spec 3440 11130 3441
spec 11728 1 11729
subst 11633 11635 11139 11725 11730
= 11004 64
subst 11732 9234 11131 11375 11007
subst 11630 11631 11139 11731 11733
refl 11627
law 11735
subst 11629 9822 11139 11734 11736
+ 1 11004
= 11010 11738
= 11001 1
= 11001 1645
= 11000 1
= 11000 70
refl 10997
law 11744
subst 11743 9234 11131 11375 11745
subst 11742 11165 11023 11211 11746
refl 10998
law 11748
subst 11741 10997 11023 11747 11749
subst 11740 11049 11016 11086 11750
+ 10998 9822
refl 11752
law 11753
subst 11739 10998 11016 11751 11754
subst 11011 11627 11391 11737 11755
subst 11011 11391 11019 11626 11756
subst 11011 11019 10991 11390 11757
subst 11003 9822 17 11009 11758
subst 10996 10998 590 10999 11759
mp 10992 10993 11760
intro 11761
mp 10989 1523 11762
intro 11763
gen 11764
mp 10984 1523 11765
intro 11766
dne 11767
mp 10981 1523 11768
intro 11769
gen 11770
mp 543 10976 11771
intro 11772
dne 11773
mp 557 10970 11774
intro 11775
intro 11776
intro 11777
gen 11778
gen 11779
gen 11780
gen 11781
gen 11782
mp 567 10963 11783
intro 11784
+ 6035 17
* 741 11786
+ 112 11787
= 11788 1
* 5 112
* 1 11790
* 1 3012
* 112 112
* 17 11793
* 1 11794
+ 17 3012
+ 5 11796
+ 11795 11797
+ 11792 11798
+ 11791 11799
+ 64 11800
* 5 11786
+ 11802 112
* 11803 636
+ 11804 17
= 1 11805
= 11805 1
+ 11795 11796
+ 11792 11808
+ 11791 11809
+ 64 11810
+ 11811 5
* 17 127
* 5 11813
* 5 3331
* 127 127
* 112 11816
* 5 11817
+ 112 3331
+ 11818 11819
+ 11815 11820
+ 11814 11821
+ 3008 11822
+ 11823 17
= 11824 1
+ 11810 5
+ 64 11826
+ 11822 17
+ 3008 11828
+ 3008 1
= 11829 11830
= 11828 1
+ 11809 5
+ 11791 11833
+ 11821 17
+ 11814 11835
+ 11814 1
= 11836 11837
= 11835 1
+ 11808 5
+ 11792 11840
+ 11820 17
+ 11815 11842
+ 11815 1
= 11843 11844
= 11842 1
+ 11796 5
+ 11795 11847
+ 11819 17
+ 11818 11849
+ 11818 1
= 11850 11851
= 11849 1
+ 5 3012
+ 17 11854
+ 112 25
+ 17 113
= 11856 11857
all 11588
spec 34 17 1523
spec 11859 5 11860
spec 11858 3012 11861
+ 3012 5
+ 17 11863
+ 3331 17
+ 112 11865
= 11866 113
+ 3331 1
+ 1 3331
= 11868 11869
spec 15 3012 1523
spec 11870 5 11871
refl 11864
law 11873
subst 11867 11863 11854 11872 11874
+ 11819 1
+ 112 11868
= 11876 11877
+ 3400 1
= 11879 11586
all 11880
spec 23 17 1523
spec 11881 3012 11882
spec 11878 5 11883
subst 11853 11864 11855 11875 11884
subst 11853 11855 11797 11862 11885
refl 11848
law 11887
subst 11852 11847 11797 11886 11888
+ 11820 1
+ 11818 11876
= 11890 11891
* 446 446
* 127 11893
* 17 11894
+ 11895 5
+ 11896 1
+ 11895 8
= 11897 11898
all 11899
spec 23 11795 1523
spec 11900 11796 11901
spec 11892 5 11902
subst 11846 11848 11798 11889 11903
refl 11841
law 11905
subst 11845 11840 11798 11904 11906
+ 11821 1
+ 11815 11890
= 11908 11909
* 17 2508
+ 11911 5
+ 11912 1
+ 11911 8
= 11913 11914
all 11915
spec 23 11792 1523
spec 11916 11808 11917
spec 11910 5 11918
subst 11839 11841 11799 11907 11919
refl 11834
law 11921
subst 11838 11833 11799 11920 11922
+ 11822 1
+ 11814 11908
= 11924 11925
* 112 446
* 17 11927
+ 11928 5
+ 11929 1
+ 11928 8
= 11930 11931
all 11932
spec 23 11791 1523
spec 11933 11809 11934
spec 11926 5 11935
subst 11832 11834 11800 11923 11936
refl 11827
law 11938
subst 11831 11826 11800 11937 11939
+ 11823 1
+ 3008 11924
= 11941 11942
+ 11863 1
+ 3012 8
= 11944 11945
all 11946
spec 23 64 1523
spec 11947 11810 11948
spec 11943 5 11949
subst 11825 11827 11801 11940 11950
= 11805 42
= 11804 1
+ 11792 17
+ 64 11954
* 11955 1563
+ 11815 112
+ 3008 11957
* 11958 11324
= 11959 1
+ 64 11791
+ 11961 11809
+ 3008 11814
+ 11963 1
+ 3008 11837
= 11964 11965
spec 11947 11791 11948
spec 11966 11809 11967
* 64 1563
* 11954 1563
+ 11969 11970
* 3008 11324
* 11957 11324
+ 11972 11973
= 11974 1
+ 11961 11970
+ 11963 11973
= 11977 11964
= 11973 1
+ 11792 11795
+ 11980 11796
+ 11815 11818
+ 11982 1
+ 11815 11851
= 11983 11984
spec 11916 11795 11917
spec 11985 11796 11986
* 11792 1563
* 17 1563
+ 11988 11989
* 11815 11324
* 112 11324
+ 11991 11992
= 11993 1
+ 11980 11989
+ 11982 11992
= 11996 11983
= 11992 1
+ 11178 3012
* 112 51
+ 12000 3331
= 12001 11869
spec 53 17 1523
refl 11999
law 12004
subst 12002 11178 17 12003 12005
* 112 313
+ 12000 335
= 12007 12008
* 127 8
+ 3045 3402
= 12010 12011
all 12012
spec 74 17 1523
spec 12013 51 12014
spec 12009 112 12015
subst 11998 11999 11796 12006 12016
refl 11995
law 12018
subst 11997 11989 11796 12017 12019
+ 1 11992
= 11993 12021
= 11991 1
* 11792 51
* 11792 112
+ 12024 12025
* 11815 51
* 11815 127
+ 12027 12028
= 12029 1
+ 11792 12025
+ 11815 12028
= 12032 11844
= 12028 1
* 3012 112
* 1 12035
* 3331 127
* 5 12037
= 12038 59
* 112 3402
= 3334 12040
spec 3049 112 3050
spec 12041 112 12042
refl 12036
law 12044
subst 12039 12035 11794 12043 12045
* 11815 1
* 5 3334
= 12047 12048
spec 85 3012 11664
spec 12049 112 12050
subst 12034 12036 11795 12046 12051
refl 12031
law 12053
subst 12033 12025 11795 12052 12054
+ 1 12028
= 12029 12056
spec 53 11792 1523
refl 12026
law 12059
subst 12057 12024 11792 12058 12060
subst 12030 12031 11980 12055 12061
* 11815 313
+ 12027 12047
= 12063 12064
* 11911 8
* 11911 5
* 11911 1
+ 12067 12068
= 12066 12069
all 12070
spec 74 11792 1523
spec 12071 51 12072
spec 12065 112 12073
subst 12023 12026 11980 12062 12074
refl 11990
law 12076
subst 12022 11988 11980 12075 12077
subst 11994 11995 11981 12020 12078
* 11957 1
+ 12047 335
= 12080 12081
* 11912 1
+ 12068 59
= 12083 12084
all 12085
spec 80 11792 1523
spec 12086 17 12087
spec 12082 1563 12088
subst 11979 11990 11981 12079 12089
subst 11979 11981 11809 11987 12090
refl 11976
law 12092
subst 11978 11970 11809 12091 12093
+ 1 11973
= 11974 12095
= 11972 1
* 64 51
* 64 112
+ 12098 12099
* 3008 51
* 3008 127
+ 12101 12102
= 12103 1
+ 64 12099
+ 3008 12102
= 12106 11830
* 3008 1
* 5 70
= 12108 12109
spec 85 5 11664
spec 12110 112 12111
refl 12105
law 12113
subst 12107 12099 11791 12112 12114
+ 1 12102
= 12103 12116
spec 53 64 1523
refl 12100
law 12119
subst 12117 12098 64 12118 12120
subst 12104 12105 11961 12115 12121
* 3008 313
+ 12101 12108
= 12123 12124
* 3012 8
* 3012 5
+ 12127 3319
= 12126 12128
all 12129
spec 74 64 1523
spec 12130 51 12131
spec 12125 112 12132
subst 12097 12100 11961 12122 12133
refl 11971
law 12135
subst 12096 11969 11961 12134 12136
subst 11975 11976 11962 12094 12137
* 11958 1
+ 12108 12080
= 12139 12140
* 11863 1
+ 3319 59
= 12142 12143
all 12144
spec 80 64 1523
spec 12145 11954 12146
spec 12141 1563 12147
subst 11960 11971 11962 12138 12148
subst 11960 11962 11811 11968 12149
* 11955 380
* 11958 636
= 12152 12139
refl 12151
law 12154
subst 12153 380 1563 1668 12155
= 11804 2181
= 11803 1
+ 64 11792
+ 12159 17
+ 3008 11815
+ 12161 1
+ 3008 11844
= 12162 12163
spec 11947 11792 11948
spec 12164 17 12165
= 11803 2391
= 11802 1
* 1 11854
* 5 25
+ 3008 59
= 12170 12171
spec 73 5 11229
spec 12172 3012 12173
= 11802 59
= 11786 1
= 11786 42
= 3402 11659
spec 66 112 1523
spec 12178 17 12179
refl 523
law 12181
subst 12177 430 3012 12180 12182
subst 12176 11863 11854 11872 12183
refl 526
law 12185
subst 12175 523 11854 12184 12186
subst 12168 12169 12159 12174 12187
refl 527
law 12189
subst 12167 526 12159 12188 12190
subst 12158 12160 11955 12166 12191
refl 528
law 12193
subst 12157 527 11955 12192 12194
subst 11953 12151 11956 12156 12195
subst 11953 11956 11811 12150 12196
refl 529
law 12198
subst 11952 528 11811 12197 12199
subst 11807 11812 11801 11951 12200
subst 11806 529 11801 12201 12199
+ 11795 11854
+ 11792 12203
+ 11791 12204
+ 64 12205
+ 17 12206
+ 17 3331
+ 11818 12208
+ 11815 12209
+ 11814 12210
+ 3008 12211
+ 112 12212
= 12213 1
+ 17 12205
+ 64 12215
+ 112 12211
+ 3008 12217
= 12218 11830
= 12217 1
+ 17 12204
+ 11791 12221
+ 112 12210
+ 11814 12223
= 12224 11837
= 12223 1
+ 17 12203
+ 11792 12227
+ 112 12209
+ 11815 12229
= 12230 11844
= 12229 1
+ 11795 11855
+ 112 12208
+ 11818 12234
= 12235 11851
refl 12233
law 12237
subst 12236 11855 11797 11862 12238
+ 112 11851
+ 11818 113
= 12240 12241
spec 11859 11795 11860
spec 12242 11854 12243
subst 12232 12233 11798 12239 12244
refl 12228
law 12246
subst 12231 12227 11798 12245 12247
+ 112 11844
+ 11815 113
= 12249 12250
spec 11859 11792 11860
spec 12251 12203 12252
subst 12226 12228 11799 12248 12253
refl 12222
law 12255
subst 12225 12221 11799 12254 12256
+ 112 11837
+ 11814 113
= 12258 12259
spec 11859 11791 11860
spec 12260 12204 12261
subst 12220 12222 11800 12257 12262
refl 12216
law 12264
subst 12219 12215 11800 12263 12265
+ 112 11830
+ 3008 113
= 12267 12268
spec 11859 64 11860
spec 12269 12205 12270
subst 12214 12216 11801 12266 12271
= 11788 113
= 11787 1
+ 1 3118
+ 51 12275
* 12276 11854
* 5 127
+ 5 12278
+ 51 12279
* 12280 12208
= 12281 1
+ 11791 11980
+ 64 12283
+ 11854 12284
+ 11814 11982
+ 3008 12286
+ 12208 12287
= 12288 1
+ 11795 3012
+ 11792 12290
+ 11791 12291
+ 64 12292
+ 5 12293
+ 11818 3331
+ 11815 12295
+ 11814 12296
+ 3008 12297
+ 17 12298
= 12299 1
+ 5 12292
+ 64 12301
+ 17 12297
+ 3008 12303
= 12304 11830
= 12303 1
+ 5 12291
+ 11791 12307
+ 17 12296
+ 11814 12309
= 12310 11837
= 12309 1
+ 5 12290
+ 11792 12313
+ 17 12295
+ 11815 12315
= 12316 11844
+ 17 11851
+ 11818 25
= 12318 12319
spec 11422 11795 11423
spec 12320 3012 12321
refl 12314
law 12323
subst 12317 12313 12203 12322 12324
+ 17 11844
+ 11815 25
= 12326 12327
spec 11422 11792 11423
spec 12328 12290 12329
subst 12312 12314 12204 12325 12330
refl 12308
law 12332
subst 12311 12307 12204 12331 12333
+ 17 11837
+ 11814 25
= 12335 12336
spec 11422 11791 11423
spec 12337 12291 12338
subst 12306 12308 12205 12334 12339
refl 12302
law 12341
subst 12305 12301 12205 12340 12342
+ 17 11830
+ 3008 25
= 12344 12345
spec 11422 64 11423
spec 12346 12292 12347
subst 12300 12302 12206 12343 12348
+ 3012 12284
+ 5 12350
+ 3331 12287
+ 17 12352
= 12353 25
= 12352 1
+ 3012 12283
+ 64 12356
+ 3331 12286
+ 3008 12358
= 12359 11830
= 12358 1
+ 3012 11980
+ 11791 12362
+ 3331 11982
+ 11814 12364
= 12365 11837
= 12364 1
+ 3012 11795
+ 11792 12368
+ 3331 11818
+ 11815 12370
= 12371 11844
spec 11870 11795 11871
refl 12369
law 12374
subst 12372 12368 12290 12373 12375
+ 3331 11844
+ 11815 11868
= 12377 12378
+ 2508 8
+ 2508 1
+ 5 12381
= 12380 12382
all 12383
spec 34 3012 1523
spec 12384 11792 12385
spec 12379 11795 12386
subst 12367 12369 12291 12376 12387
refl 12363
law 12389
subst 12366 12362 12291 12388 12390
+ 3331 11837
+ 11814 11868
= 12392 12393
spec 12384 11791 12385
spec 12394 11980 12395
subst 12361 12363 12292 12391 12396
refl 12357
law 12398
subst 12360 12356 12292 12397 12399
+ 3331 11830
+ 3008 11868
= 12401 12402
spec 12384 64 12385
spec 12403 12283 12404
subst 12355 12357 12293 12400 12405
refl 12351
law 12407
subst 12354 12350 12293 12406 12408
+ 12208 1
+ 17 11868
= 12410 12411
spec 11082 3012 11083
spec 12412 12284 12413
subst 12289 12351 12294 12409 12414
subst 12289 12294 12206 12349 12415
* 51 11854
* 12275 11854
+ 12417 12418
* 51 12208
* 12279 12208
+ 12420 12421
= 12422 1
+ 11854 12418
+ 12208 12421
= 12425 12410
= 12421 1
+ 11791 11795
+ 12159 12428
+ 11814 11818
+ 12161 12430
= 12431 1
+ 11792 12428
+ 64 12433
+ 11815 12430
+ 3008 12435
= 12436 11830
+ 11815 11837
+ 11814 11844
= 12438 12439
+ 11911 1
+ 5 12441
= 11914 12442
all 12443
spec 34 11792 1523
spec 12444 11791 12445
spec 12440 11795 12446
refl 12434
law 12448
subst 12437 12433 12283 12447 12449
spec 12164 12428 12165
subst 12432 12434 12284 12450 12451
* 3118 11854
+ 12169 12453
* 5 12208
* 12278 12208
+ 12455 12456
= 12457 1
+ 12159 12453
+ 12161 12456
= 12460 12162
= 12456 1
* 3118 5
* 3118 3012
+ 12463 12464
* 12278 17
* 12278 3331
+ 12466 12467
= 12468 1
+ 11791 12464
+ 11814 12467
= 12471 11837
= 12467 1
* 112 3012
* 1 12474
* 127 3331
* 5 12476
= 12477 59
= 12476 1
* 430 112
* 6035 127
= 12481 11659
refl 12480
law 12483
subst 12482 430 3012 12180 12484
= 1 12481
* 6035 1
* 127 335
= 12487 12488
all 11678
spec 86 112 1523
spec 12490 17 12491
spec 12489 112 12492
subst 12486 12480 12474 12493 12484
subst 12479 12480 12035 12485 12494
subst 12479 12035 11794 12043 12495
refl 12475
law 12497
subst 12478 12474 11794 12496 12498
* 12278 1
* 5 3402
= 12500 12501
spec 85 112 11664
spec 12502 3012 12503
subst 12473 12475 11795 12499 12504
refl 12470
law 12506
subst 12472 12464 11795 12505 12507
+ 1 12467
= 12468 12509
= 12466 1
* 1 148
* 5 146
= 12513 59
spec 12178 5 12179
refl 12512
law 12516
subst 12514 148 11790 12515 12517
spec 12502 5 12503
subst 12511 12512 11791 12518 12519
refl 12465
law 12521
subst 12510 12463 11791 12520 12522
subst 12469 12470 12428 12508 12523
* 12278 25
+ 12466 12500
= 12525 12526
* 2998 8
* 2998 5
* 2998 1
+ 12529 12530
= 12528 12531
all 12532
spec 74 3118 1523
spec 12533 5 12534
spec 12527 3012 12535
subst 12462 12465 12428 12524 12536
refl 12459
law 12538
subst 12461 12453 12428 12537 12539
+ 1 12456
= 12457 12541
refl 12454
law 12543
subst 12542 12169 12159 12174 12544
subst 12458 12459 12429 12540 12545
* 12279 1
+ 59 12500
= 12547 12548
spec 79 3118 11255
spec 12549 11854 12550
subst 12427 12454 12429 12546 12551
subst 12427 12429 12284 12452 12552
refl 12424
law 12554
subst 12426 12418 12284 12553 12555
+ 1 12421
= 12422 12557
= 12420 1
* 51 3012
+ 244 12560
* 51 3331
+ 3415 12562
= 12563 1
+ 5 12560
+ 17 12562
= 12566 25
spec 56 3012 1523
refl 12565
law 12569
subst 12567 12560 3012 12568 12570
+ 1 12562
= 12563 12572
spec 56 5 1523
refl 12561
law 12575
subst 12573 244 5 12574 12576
subst 12564 12565 11854 12571 12577
* 51 25
+ 3415 55
= 12579 12580
* 51 8
+ 244 55
= 12582 12583
all 12584
spec 74 51 1523
spec 12585 5 12586
spec 12581 3012 12587
subst 12559 12561 11854 12578 12588
refl 12419
law 12590
subst 12558 12417 11854 12589 12591
subst 12423 12424 12285 12556 12592
* 12280 1
+ 55 12547
= 12594 12595
spec 3440 12275 3441
spec 12596 11854 12597
subst 12282 12419 12285 12593 12598
subst 12282 12285 12206 12416 12599
* 12276 523
* 12280 11786
= 12602 12594
refl 12601
law 12604
subst 12603 523 11854 12184 12605
* 1 11786
= 11787 12607
= 741 1
+ 12275 51
+ 12279 51
= 12611 1
+ 51 3118
+ 1 12613
+ 5 313
= 12615 4505
spec 34 1 1523
spec 33 51 12617
spec 12616 3118 12618
+ 3118 51
+ 1 12620
+ 12278 51
+ 5 12622
= 12623 8
+ 12278 1
+ 1 12278
= 12625 12626
spec 15 3118 1523
spec 12627 51 12628
refl 12621
law 12630
subst 12624 12620 12613 12629 12631
+ 12279 1
+ 5 12625
= 12633 12634
spec 22 3118 11124
spec 12635 51 12636
subst 12612 12621 12614 12632 12637
subst 12612 12614 12276 12619 12638
s 12275
= 1 12611
+ 12275 0
s 12642
+ 12279 0
s 12644
= 12645 193
add0 12275
law 12647
refl 12643
law 12649
subst 12646 12642 12275 12648 12650
addS 12275 0
law 12652
subst 12612 12643 12640 12651 12653
refl 12610
law 12655
subst 12641 12610 12640 12654 12656
= 741 193
= 643 1
* 1563 1
* 11324 5
= 12661 1
+ 55 335
+ 244 3045
= 12664 1
+ 1 335
+ 5 3045
= 12667 8
spec 12178 1 12179
refl 12666
law 12670
subst 12668 335 3118 12669 12671
+ 1 3045
= 12664 12673
refl 12663
law 12675
subst 12674 55 1 11721 12676
subst 12665 12666 12275 12672 12677
* 11324 1
+ 55 3402
= 12679 12680
spec 3440 112 3441
spec 12681 1 12682
subst 12662 12663 12275 12678 12683
= 643 64
refl 385
law 12686
subst 12685 380 1563 1668 12687
subst 12659 12660 12275 12684 12688
refl 522
law 12690
subst 12658 385 12275 12689 12691
subst 12609 12640 12610 12657 12692
subst 12609 12610 12276 12639 12693
refl 524
law 12695
subst 12608 522 12276 12694 12696
subst 12274 12601 12277 12606 12697
subst 12274 12277 12206 12600 12698
refl 525
law 12700
subst 12273 524 12206 12699 12701
subst 11789 12207 11801 12272 12702
subst 11789 11801 529 12202 12703
gen 12704
gen 12705
gen 12706
gen 12707
mp 534 11785 12708
intro 12709
imp 501 10550
all 12711
imp 12712 89
all 12713
imp 12714 89
imp 204 12715
all 12716
spec 12716 1 1523
spec 92 1 1523
mp 92 12718 12719
intro 12720
imp 384 10550
all 12722
imp 12723 89
all 12724
imp 12725 89
imp 234 12726
imp 12716 12727
all 12728
= 7 0
imp 12730 89
all 12731
imp 12732 89
imp 12733 512
all 12734
imp 12735 89
all 12736
imp 12737 89
imp 97 12738
ind 12716
* 6 112
s 12741
* 12742 1
* 264 0
s 12744
= 12743 12745
imp 12746 89
all 12747
imp 12748 89
imp 12733 12749
all 12750
spec 12736 0 1523
spec 181 1 1523
imp 97 186
imp 262 12754
imp 108 7046
imp 1267 12756
all 12757
spec 125 193 1523
spec 12758 0 12759
spec 12755 1 12760
mp 12733 12761 1523
spec 97 1 1523
mp 97 12762 12763
mp 180 12753 12764
intro 12765
dne 12766
intro 12767
gen 12768
mp 12751 12752 12769
intro 12770
intro 12771
mp 12739 12740 12772
spec 9781 5 9782
mp 102 12774 9784
mp 234 12775 1523
mp 204 1523 12776
= 7 636
imp 12778 89
all 12779
imp 12780 89
* 9269 17
s 12782
= 10560 12783
imp 12784 89
all 12785
imp 12786 89
imp 12781 12787
all 12788
imp 12789 89
all 12790
imp 12791 89
* 462 5
= 12793 10763
imp 12794 89
all 12795
imp 12796 89
imp 12797 89
all 12798
= 113 112
imp 12800 89
all 12801
imp 12802 89
* 592 5
= 12804 10774
imp 12805 89
all 12806
imp 12807 89
imp 12808 89
all 12809
imp 12810 89
imp 10541 12811
imp 10711 12812
imp 9267 12813
imp 9260 12814
imp 8816 9313
imp 326 12816
all 12817
* 760 5
s 10799
= 12819 12820
imp 12821 89
all 12822
imp 12823 89
imp 12824 89
all 12825
imp 12826 89
imp 234 12827
imp 9394 12828
imp 12818 12829
imp 1589 12830
all 12831
= 59 765
imp 12833 89
all 12834
imp 12835 89
imp 445 12836
imp 326 12837
all 12838
* 793 5
* 8520 1
s 12841
= 12840 12842
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
all 12847
imp 12848 89
imp 234 12849
imp 457 12850
imp 12839 12851
imp 1593 12852
all 12853
all 12854
spec 478 112 1523
spec 12855 17 12856
spec 12832 17 12857
spec 12815 5 12858
mp 441 12859 1523
mp 453 12860 1523
spec 92 17 1523
mp 12803 12861 12862
mp 815 12863 1523
= 7 638
imp 12865 89
all 12866
imp 12867 89
* 10903 17
s 12869
= 10931 12870
imp 12871 89
all 12872
imp 12873 89
imp 12868 12874
all 12875
imp 12876 89
all 12877
imp 12878 89
= 7 848
imp 12880 89
all 12881
imp 12882 89
* 9534 1
* 9565 17
s 12885
= 12884 12886
imp 12887 89
all 12888
imp 12889 89
imp 12883 12890
all 12891
imp 12892 89
all 12893
imp 12894 89
* 127 12870
+ 12896 17
* 10903 12897
s 12898
= 10931 12899
imp 12900 89
all 12901
imp 12902 89
imp 12868 12903
all 12904
* 17 10763
+ 12906 1
spec 12893 12907 1523
* 793 1
= 12909 5
imp 12910 89
all 12911
imp 12912 89
s 11004
* 10609 12914
* 112 12914
+ 12916 5
* 9269 12917
s 12918
= 1 12899
* 10903 1
s 12921
* 127 12922
+ 12923 1
* 10903 12924
s 12925
* 10905 12922
= 12926 12927
* 9565 1
s 12929
* 5 12930
+ 12931 1
* 9565 12932
s 12933
* 9565 5
s 12935
* 12936 12930
= 12934 12937
all 12938
spec 489 9269 1523
spec 12939 112 12940
spec 12928 5 12941
refl 12919
law 12943
subst 12920 12919 12915 12942 12944
= 1 127
imp 12946 89
* 10905 12870
= 10931 12948
imp 12949 89
all 12950
imp 12951 89
* 9565 446
s 12953
= 12909 12954
imp 12955 89
all 12956
imp 12957 89
* 12954 5
= 12909 12959
imp 12960 89
all 12961
imp 12962 89
imp 12958 12963
= 10855 17
imp 12965 89
all 12966
imp 12967 89
= 10855 69
imp 12969 89
all 12970
imp 12971 89
imp 12968 12972
all 12973
* 193 590
s 12975
spec 346 12976 1523
spec 12974 10609 12977
spec 12964 12914 12978
= 7 446
imp 12980 89
all 12981
imp 12982 89
= 12884 12954
imp 12984 89
all 12985
imp 12986 89
imp 2774 12987
spec 12988 1 1523
spec 210 1 1523
spec 209 127 12990
spec 349 1 1523
spec 348 127 12992
mp 12868 12993 1523
mp 2826 12991 12994
mp 12947 12995 1523
mp 12983 12989 12996
mp 10935 12979 12997
mp 12952 1523 12998
intro 12999
* 9565 112
s 13001
* 12954 13002
= 12884 13003
imp 13004 89
all 13005
imp 13006 89
subst 5915 1 127 1523 5966
* 848 765
s 13009
* 13010 1
= 13011 5
imp 13012 89
all 13013
imp 13014 89
* 12914 10609
= 1 12948
* 10905 1
* 1 10905
= 13018 13019
spec 66 10609 1523
spec 13020 12914 13021
refl 12915
law 13023
subst 13017 12915 13016 13022 13024
* 8490 1
= 13026 12870
imp 13027 89
all 13028
imp 13029 89
= 13011 13002
imp 13031 89
all 13032
imp 13033 89
* 13002 5
= 13011 13035
imp 13036 89
all 13037
imp 13038 89
imp 13034 13039
* 1022 798
s 13041
* 13042 1
= 13043 17
imp 13044 89
all 13045
imp 13046 89
= 13043 69
imp 13048 89
all 13049
imp 13050 89
imp 13047 13051
all 13052
spec 346 8461 1523
spec 13053 12914 13054
spec 13040 10609 13055
* 8461 17
= 13057 12914
spec 13028 17 1523
mp 13058 13059 1523
intro 13060
mp 13030 13056 13061
subst 13015 13016 12915 13025 13062
subst 13007 127 1 13008 13063
mp 12952 1523 13064
intro 13065
mp 12947 13000 13066
intro 13067
dne 13068
subst 12913 12915 12919 12945 13069
intro 13070
gen 13071
mp 12905 12908 13072
intro 13073
mp 12895 1523 13074
intro 13075
gen 13076
mp 12796 1523 13077
intro 13078
dne 13079
mp 12879 1523 13080
intro 13081
gen 13082
mp 12799 12864 13083
intro 13084
dne 13085
mp 12792 1523 13086
intro 13087
gen 13088
mp 12714 12777 13089
intro 13090
dne 13091
intro 13092
intro 13093
gen 13094
mp 12729 12773 13095
mp 12717 12721 13096
intro 13097
intro 13098
gen 13099
gen 13100
mp 521 12710 13101
intro 13102
s 148
* 17 13104
+ 13105 5
* 112 13106
s 13107
= 13108 1
* 17 17
* 5 13110
* 1 13111
+ 1557 3008
+ 13112 13113
+ 51 13114
s 430
* 13116 13104
= 1 13117
= 13117 1
+ 51 3008
+ 51 1557
* 13120 13121
+ 51 3012
+ 51 11790
* 13123 13124
= 13125 1
+ 13112 3008
+ 13121 13127
* 5 11794
+ 13129 3012
+ 13124 13130
= 13131 1
+ 1557 13127
+ 51 13133
+ 11790 13130
+ 51 13135
= 13136 313
+ 13129 1
+ 11790 13138
+ 11790 1
+ 13129 13140
= 13139 13141
+ 11813 8
+ 11813 1
+ 5 13144
= 13143 13145
all 13146
spec 34 1557 1523
spec 13147 13112 13148
spec 13142 3008 13149
refl 13134
law 13151
subst 13137 13133 13114 13150 13152
+ 13124 1
+ 51 13140
= 13154 13155
spec 4507 1557 4508
spec 13156 13127 13157
subst 13132 13134 13115 13153 13158
* 51 13121
* 3008 13121
+ 13160 13161
* 51 13124
* 3012 13124
+ 13163 13164
= 13165 1
+ 13121 13161
+ 13124 13164
= 13168 13154
= 13164 1
+ 3008 13112
+ 1 3012
= 3356 13172
spec 15 3008 1523
spec 13173 13112 13174
* 3008 1557
+ 12101 13176
* 3012 51
* 3012 11790
+ 13178 13179
= 13180 1
+ 3008 13176
+ 3012 13179
= 13183 3356
= 13179 1
* 1 13110
* 5 13186
* 5 11793
* 17 13188
= 13189 1
* 64 13110
spec 12110 13110 12111
* 59 13110
* 69 11793
* 1 11793
= 13194 13195
= 70 1557
spec 66 5 1523
spec 13197 1 13198
refl 13193
law 13200
subst 13196 59 64 13199 13201
= 1 13194
spec 1700 1 1701
spec 84 13110 13204
subst 13203 13193 13187 13205 13201
subst 13190 13193 13191 13202 13206
subst 13190 13191 13112 13192 13207
* 17 1557
* 5 13209
* 112 11790
* 17 13211
= 13212 70
= 13211 1
* 1557 17
* 11790 1
* 5 335
= 13216 13217
spec 85 17 11664
spec 13218 17 13219
* 70 17
* 148 112
= 13222 3118
spec 3195 1 3196
refl 13221
law 13225
subst 13223 70 1557 13224 13226
= 1 13222
spec 3049 1 3050
spec 1699 17 13229
subst 13228 13221 13209 13230 13226
subst 13214 13221 13215 13227 13231
subst 13214 13215 13186 13220 13232
refl 13210
law 13234
subst 13213 13209 13186 13233 13235
spec 3321 1557 3322
subst 13185 13210 13187 13236 13237
subst 13185 13187 13112 13208 13238
refl 13182
law 13240
subst 13184 13176 13112 13239 13241
+ 1 13179
= 13180 13243
spec 53 3008 1523
refl 13177
law 13246
subst 13244 12101 3008 13245 13247
subst 13181 13182 13171 13242 13248
* 3012 313
+ 13178 3319
= 13250 13251
* 3331 8
* 3331 5
+ 13254 3334
= 13253 13255
all 13256
spec 74 3008 1523
spec 13257 51 13258
spec 13252 1557 13259
subst 13170 13177 13171 13249 13260
subst 13170 13171 13127 13175 13261
refl 13167
law 13263
subst 13169 13161 13127 13262 13264
+ 1 13164
= 13165 13266
= 13163 1
* 51 51
* 51 1557
+ 13269 13270
* 51 11790
+ 13269 13272
= 13273 1
+ 51 13270
+ 51 13272
= 13276 313
spec 56 1557 1523
refl 13275
law 13279
subst 13277 13270 1557 13278 13280
+ 1 13272
= 13273 13282
spec 56 51 1523
refl 13271
law 13285
subst 13283 13269 51 13284 13286
subst 13274 13275 13121 13281 13287
* 51 313
+ 13269 55
= 13289 13290
spec 12585 51 12586
spec 13291 1557 13292
subst 13268 13271 13121 13288 13293
refl 13162
law 13295
subst 13267 13160 13121 13294 13296
subst 13166 13167 13128 13265 13297
* 13123 1
+ 55 3319
= 13299 13300
spec 3440 3008 3441
spec 13301 13121 13302
subst 13126 13162 13128 13298 13303
subst 13126 13128 13115 13159 13304
* 13120 480
* 13123 13104
= 13307 13299
= 13104 1
+ 1557 51
+ 1 11790
= 13140 13311
spec 15 1557 1523
spec 13312 51 13313
s 1557
+ 11790 51
= 1 13316
= 13316 1
+ 1557 0
s 13319
+ 11790 0
s 13321
= 13322 193
add0 1557
law 13324
refl 13320
law 13326
subst 13323 13319 1557 13325 13327
addS 1557 0
law 13329
subst 13318 13320 13315 13328 13330
refl 13310
law 13332
subst 13317 13310 13315 13331 13333
= 13104 193
refl 480
law 13336
subst 13335 70 1557 13224 13337
subst 13309 13315 13310 13334 13338
subst 13309 13310 13121 13314 13339
refl 13306
law 13341
subst 13308 480 13121 13340 13342
* 1 13104
= 13117 13344
= 13116 1
+ 3008 51
spec 13173 51 13174
s 3008
+ 3012 51
= 1 13350
= 13350 1
+ 3008 0
s 13353
+ 3012 0
s 13355
= 13356 193
add0 3008
law 13358
refl 13354
law 13360
subst 13357 13353 3008 13359 13361
addS 3008 0
law 13363
subst 13352 13354 13349 13362 13364
refl 13347
law 13366
subst 13351 13347 13349 13365 13367
= 13116 193
refl 485
law 13370
subst 13369 69 3008 3197 13371
subst 13346 13349 13347 13368 13372
subst 13346 13347 13120 13348 13373
refl 486
law 13375
subst 13345 485 13120 13374 13376
subst 13119 13306 13122 13343 13377
subst 13119 13122 13115 13305 13378
subst 13118 486 13115 13379 13376
+ 13114 51
+ 11790 3012
+ 13129 13382
+ 13383 51
= 13384 1
+ 51 13113
+ 13112 13386
+ 13129 313
+ 51 13138
= 13388 13389
* 17 11817
+ 13391 8
+ 13391 1
+ 5 13393
= 13392 13394
all 13395
spec 34 13112 1523
spec 13396 51 13397
spec 13390 13113 13398
+ 13113 51
+ 13112 13400
+ 13382 51
+ 13129 13402
= 13403 13138
= 13402 1
+ 1557 13120
+ 11790 313
= 13407 13155
spec 13147 51 13148
spec 13408 3008 13409
+ 1557 13347
+ 11790 13350
= 13412 13140
refl 13411
law 13414
subst 13413 13347 13120 13348 13415
+ 13382 1
+ 11790 3356
= 13417 13418
+ 11813 5
+ 13420 1
= 13421 13143
all 13422
spec 23 1557 1523
spec 13423 3008 13424
spec 13419 51 13425
subst 13405 13411 13406 13416 13426
subst 13405 13406 13386 13410 13427
refl 13401
law 13429
subst 13404 13400 13386 13428 13430
+ 13383 1
+ 13129 13417
= 13432 13433
+ 13391 5
+ 13435 1
= 13436 13392
all 13437
spec 23 13112 1523
spec 13438 13113 13439
spec 13434 51 13440
subst 13385 13401 13387 13431 13441
subst 13385 13387 13115 13399 13442
s 13114
= 1 13384
+ 13114 0
s 13446
+ 13383 0
s 13448
= 13449 193
add0 13114
law 13451
refl 13447
law 13453
subst 13450 13446 13114 13452 13454
addS 13114 0
law 13456
subst 13385 13447 13444 13455 13457
refl 13381
law 13459
subst 13445 13381 13444 13458 13460
= 13108 193
= 13107 1
* 1 3008
+ 13464 5
+ 1 13465
* 17 13466
* 5 3012
+ 13468 17
+ 5 13469
* 112 13470
= 13471 1
* 17 13465
+ 70 13473
* 112 13469
+ 148 13475
= 13476 1
+ 1557 13473
+ 11790 13475
= 13479 13140
= 13475 1
* 17 13464
+ 13482 69
* 112 13468
+ 13484 430
= 13485 1
+ 13112 69
+ 13129 430
= 13488 13138
refl 13487
law 13490
subst 13489 69 3008 3197 13491
+ 1 430
= 13485 13493
= 13484 1
* 17 3008
* 1 13496
* 5 12474
= 13498 59
= 12474 1
* 3008 17
spec 3321 17 3322
* 69 17
= 12480 3118
refl 13503
law 13505
subst 13504 69 3008 3197 13506
= 1 12480
spec 3373 17 3374
subst 13508 13503 13496 13509 13506
subst 13500 13503 13501 13507 13510
subst 13500 13501 13111 13502 13511
refl 13497
law 13513
subst 13499 13496 13111 13512 13514
* 1557 3008
spec 13218 3008 13219
* 70 3008
* 148 3012
= 13519 11792
refl 13518
law 13521
subst 13520 70 1557 13224 13522
= 1 13519
spec 1699 3008 13229
subst 13524 13518 13482 13525 13522
subst 13495 13518 13516 13523 13526
subst 13495 13516 13497 13517 13527
subst 13495 13497 13112 13515 13528
refl 13483
law 13530
subst 13494 13482 13112 13529 13531
subst 13486 13487 13127 13492 13532
+ 13468 1
* 112 13534
+ 13484 335
= 13535 13536
spec 12013 13464 12014
spec 13537 5 13538
subst 13481 13483 13127 13533 13539
refl 13478
law 13541
subst 13480 13473 13127 13540 13542
+ 1 13475
= 13476 13544
refl 13474
law 13546
subst 13545 70 1557 13224 13547
subst 13477 13478 13133 13543 13548
spec 12013 1 12014
spec 11191 13465 13550
subst 13472 13474 13133 13549 13551
subst 13472 13133 13114 13150 13552
= 13107 335
= 13106 1
+ 13465 1
+ 13469 5
= 13557 1
+ 13464 13
+ 13468 8
+ 5 13534
= 13560 13561
* 17 3331
+ 13563 8
+ 13563 1
+ 5 13565
= 13564 13566
all 13567
spec 34 13464 1523
spec 13568 1 13569
spec 13562 5 13570
+ 13464 8
+ 13468 18
= 13573 13534
refl 13572
law 13575
subst 13574 8 13 11380 13576
+ 13469 1
+ 13468 25
= 13578 13579
+ 13563 5
+ 13581 1
= 13582 13564
all 13583
spec 23 13464 1523
spec 13584 5 13585
spec 13580 1 13586
subst 13558 13572 13559 13577 13587
subst 13558 13559 13466 13571 13588
= 13106 13
= 13105 1
* 5 13121
* 17 13124
= 13593 1
+ 5 13464
spec 10519 13464 10520
* 5 1557
+ 11175 13597
* 17 11790
+ 11178 13599
= 13600 1
+ 5 13597
+ 17 13599
= 13603 25
= 13599 1
* 64 17
spec 12110 17 12111
* 59 17
* 69 112
= 13609 3118
refl 13608
law 13611
subst 13610 59 64 13199 13612
= 1 13609
spec 84 17 13204
subst 13614 13608 13597 13615 13612
subst 13605 13608 13606 13613 13616
subst 13605 13606 13464 13607 13617
refl 13602
law 13619
subst 13604 13597 13464 13618 13620
+ 1 13599
= 13600 13622
refl 13598
law 13624
subst 13623 11175 5 11201 13625
subst 13601 13602 13595 13621 13626
spec 11208 1557 11209
subst 13594 13598 13595 13627 13628
subst 13594 13595 13465 13596 13629
= 13105 70
refl 481
law 13632
subst 13631 480 13121 13340 13633
subst 13591 13592 13465 13630 13634
refl 482
law 13636
subst 13590 481 13465 13635 13637
subst 13555 13556 13466 13589 13638
refl 483
law 13640
subst 13554 482 13466 13639 13641
subst 13463 13467 13114 13553 13642
refl 484
law 13644
subst 13462 483 13114 13643 13645
subst 13109 13444 13381 13461 13646
subst 13109 13381 13115 13443 13647
subst 13109 13115 486 13380 13648
gen 13649
gen 13650
gen 13651
mp 490 13103 13652
intro 13653
* 7849 5
* 8461 1
s 13656
= 13655 13657
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
= 58 446
imp 13665 89
all 13666
spec 9266 193 1523
spec 317 1 1523
mp 317 13668 13669
imp 710 186
imp 9113 13671
spec 12758 17 12759
spec 13672 112 13673
+ 193 5
= 13675 17
spec 499 5 1523
+ 6 17
= 13678 1
+ 51 13
+ 168 5
= 1 13681
= 13681 1
+ 2373 5
= 13684 1
+ 51 18
= 13686 313
refl 4505
law 13688
subst 13687 8 13 11380 13689
+ 2373 1
+ 51 25
= 13691 13692
spec 4507 5 4508
spec 13693 1 13694
subst 13685 4505 13680 13690 13695
= 13681 13
= 168 1
+ 5 51
spec 10519 51 10520
= 1 2390
= 2390 1
+ 5 0
s 13703
= 2398 193
add0 5
law 13706
refl 13704
law 13708
subst 13705 13703 5 13707 13709
addS 5 0
law 13711
subst 13702 13704 6 13710 13712
refl 13699
law 13714
subst 13701 13699 6 13713 13715
subst 13698 13699 3436 13700 13716
refl 7
law 13718
subst 13697 6 3436 13717 13719
subst 13683 4504 13680 13696 13720
subst 13682 7 13680 13721 13719
+ 313 5
spec 4507 1 4508
spec 4506 5 13724
= 13678 42
= 6 1
+ 1 51
spec 15 1 1523
spec 14 51 13729
= 1 13699
= 13699 1
+ 1 0
s 13733
= 13704 193
add0 1
law 13736
refl 13734
law 13738
subst 13735 13733 1 13737 13739
addS 1 0
law 13741
subst 13732 13734 193 13740 13742
refl 13728
law 13744
subst 13731 13728 193 13743 13745
subst 13727 13728 313 13730 13746
refl 13675
law 13748
subst 13726 193 313 13747 13749
subst 13679 13723 13680 13725 13750
subst 13679 13680 7 13722 13751
subst 13679 7 17 1523 13752
mp 13676 13677 13753
intro 13754
mp 501 13674 13755
mp 1311 13756 1523
mp 10541 13670 13757
* 9416 5
s 13026
= 13759 13760
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
all 13765
imp 13766 89
* 7849 1
* 7848 7848
* 7848 13769
s 13770
= 13768 13771
imp 13772 89
all 13773
= 313 7848
imp 13775 89
all 13776
imp 13777 89
spec 428 458 1523
spec 6801 446 6802
mp 6791 13780 6804
mp 1589 13781 1523
mp 13778 13779 13782
* 638 765
s 13784
* 13785 5
s 13011
= 13786 13787
imp 13788 89
all 13789
imp 13790 89
imp 13791 89
all 13792
imp 13793 89
* 636 9415
* 1776 13795
+ 13796 5
* 9416 13797
= 13798 13760
imp 13799 89
all 13800
imp 13801 89
* 380 7848
* 1510 13803
+ 13804 1
spec 13792 13805 1523
* 7849 13805
* 8461 13804
s 13808
= 13807 13809
spec 13800 13804 1523
= 13798 1
* 7849 13804
+ 13813 13768
* 9416 13796
+ 13815 13759
= 13816 1
+ 13813 13771
* 9415 9415
* 9415 13819
s 13820
+ 13815 13821
= 13822 1
* 591 13804
s 13824
+ 13813 13825
* 8399 13796
s 13827
+ 13815 13828
= 13829 1
+ 7849 591
* 13831 13804
s 13832
+ 9416 8399
* 13834 13796
s 13835
* 1 13796
s 13837
= 13836 13838
= 1 8490
= 8490 1
+ 380 168
* 13842 590
s 13843
+ 636 380
* 13845 597
s 13846
= 13847 1
+ 7848 591
s 13849
= 1 13834
+ 9416 1
+ 9415 1
s 13853
= 13852 13854
spec 11 7848 1523
spec 13855 591 13856
refl 13831
law 13858
subst 13851 13831 13850 13857 13859
= 13847 193
* 13845 1
+ 646 385
= 13862 13863
+ 638 5
* 13865 1
+ 6658 59
= 13866 13867
all 13868
spec 80 380 1523
spec 13869 168 13870
spec 13864 590 13871
refl 13844
law 13873
subst 13861 13843 13849 13872 13874
subst 13848 13850 13831 13860 13875
s 1687
= 8490 13877
+ 380 17
s 13879
= 1 13845
addS 380 17
law 13882
refl 13842
law 13884
subst 13881 13842 13880 13883 13885
= 638 193
+ 636 112
= 1 13888
refl 13879
law 13890
subst 13889 13879 127 1523 13891
refl 636
law 13893
subst 13887 127 13879 13892 13894
subst 11346 13880 13842 13886 13895
refl 8461
law 13897
subst 13878 636 13842 13896 13898
subst 13841 13844 13831 13876 13899
subst 13840 8461 13831 13900 13898
refl 13833
law 13902
subst 13839 13831 8461 13901 13903
+ 13813 13824
s 13905
+ 13815 13827
s 13907
= 13908 193
= 1 13835
* 13834 1
* 9416 1
* 8399 1
+ 13912 13913
= 13911 13914
+ 13785 5
* 13916 1
* 13785 1
+ 13918 59
= 13917 13919
all 13920
spec 80 7849 1523
spec 13921 591 13922
spec 13915 13804 13923
refl 13832
law 13925
subst 13910 13832 13905 13924 13926
refl 13906
law 13928
subst 13909 13905 13832 13927 13929
addS 13813 13824
law 13931
subst 13830 13906 13833 13930 13932
subst 13830 13833 13809 13904 13933
+ 13815 193
= 13822 13935
= 1 13827
= 13827 1
* 168 1510
* 590 13803
* 13939 13940
* 597 13795
* 1 13942
= 13943 13820
* 380 1776
= 1 13945
= 13945 1
* 380 278
* 636 7600
= 13949 646
refl 13948
law 13951
subst 13950 278 590 1523 13952
+ 13468 11790
+ 3008 13954
+ 5 13955
= 1 13949
= 13949 1
+ 5 3008
* 1563 13959
* 11324 11796
= 13961 1
+ 13959 13954
+ 11796 1
+ 17 3356
= 13964 13965
spec 11082 3008 11083
spec 13966 13954 13967
* 51 13959
* 112 13959
+ 13969 13970
* 51 11796
* 127 11796
+ 13972 13973
= 13974 1
+ 13959 13970
+ 11796 13973
= 13977 13964
= 13973 1
+ 11790 13468
+ 1 11813
= 13144 13981
spec 15 11790 1523
spec 13982 13468 13983
* 112 3008
+ 148 13985
* 127 3012
+ 146 13987
= 13988 1
+ 11790 13985
+ 11813 13987
= 13991 13144
= 13987 1
* 5 430
* 17 6035
= 13995 70
refl 13994
law 13997
subst 13996 430 3012 12180 13998
* 11790 17
* 11813 1
* 17 3402
= 14001 14002
spec 1700 112 1701
spec 14003 17 14004
* 148 17
* 146 112
= 14007 3118
refl 14006
law 14009
subst 14008 148 11790 12515 14010
= 1 14007
* 146 1
* 127 70
= 14013 14014
spec 12490 5 12491
spec 14015 17 14016
subst 14012 14006 13985 14017 14010
subst 13993 14006 14000 14011 14018
subst 13993 14000 13994 14005 14019
subst 13993 13994 13468 13999 14020
refl 13990
law 14022
subst 13992 13985 13468 14021 14023
+ 1 13987
= 13988 14025
refl 13986
law 14027
subst 14026 148 11790 12515 14028
subst 13989 13990 13980 14024 14029
* 127 25
+ 146 3402
= 14031 14032
* 446 8
+ 1729 1521
= 14034 14035
all 14036
spec 74 112 1523
spec 14037 5 14038
spec 14033 3008 14039
subst 13979 13986 13980 14030 14040
subst 13979 13980 13954 13984 14041
refl 13976
law 14043
subst 13978 13970 13954 14042 14044
+ 1 13973
= 13974 14046
= 13972 1
* 51 3008
+ 244 14049
+ 3415 12560
= 14051 1
+ 5 14049
+ 17 12560
= 14054 25
spec 56 3008 1523
refl 14053
law 14057
subst 14055 14049 3008 14056 14058
+ 1 12560
= 14051 14060
refl 14050
law 14062
subst 14061 244 5 12574 14063
subst 14052 14053 13959 14059 14064
spec 12581 3008 12587
subst 14048 14050 13959 14065 14066
refl 13971
law 14068
subst 14047 13969 13959 14067 14069
subst 13975 13976 13963 14045 14070
spec 12681 13959 12682
subst 13962 13971 13963 14071 14072
subst 13962 13963 13956 13968 14073
* 1563 278
* 11324 7600
= 14076 12679
= 7600 1
* 2373 5
* 1563 17
= 14080 1
+ 244 69
+ 3415 430
= 14083 1
+ 5 69
+ 17 430
= 14086 25
refl 14085
law 14088
subst 14087 69 3008 3197 14089
= 14083 13493
refl 14082
law 14092
subst 14091 244 5 12574 14093
subst 14084 14085 13959 14090 14094
= 12660 12663
spec 3440 17 3441
spec 14096 5 14097
subst 14081 14082 13959 14095 14098
= 7600 1557
refl 278
law 14101
subst 14100 168 2373 2411 14102
subst 14078 14079 13959 14099 14103
refl 14075
law 14105
subst 14077 278 13959 14104 14106
* 1 7600
= 13949 14108
subst 14109 380 1563 1668 13952
subst 13958 14075 13960 14107 14110
subst 13958 13960 13956 14074 14111
subst 13957 13948 13956 14112 13952
+ 5 11790
* 2373 14114
+ 17 11813
* 1563 14116
= 14117 1
+ 3008 13468
+ 14114 14119
+ 3012 13563
+ 14116 14121
= 14122 1
+ 11790 14119
+ 5 14124
+ 11813 14121
+ 17 14126
= 14127 25
= 14126 1
+ 3008 13980
+ 11813 13563
+ 3012 14131
= 14132 3356
refl 14130
law 14134
subst 14133 13980 13954 13984 14135
+ 11813 3356
+ 3012 13144
= 14137 14138
+ 11927 8
+ 11927 1
+ 5 14141
= 14140 14142
all 14143
spec 34 11790 1523
spec 14144 3008 14145
spec 14139 13468 14146
subst 14129 14130 13955 14136 14147
refl 14125
law 14149
subst 14128 14124 13955 14148 14150
+ 14116 1
+ 17 13144
= 14152 14153
spec 11082 11790 11083
spec 14154 14119 14155
subst 14123 14125 13956 14151 14156
* 51 14114
* 17 14114
+ 14158 14159
* 51 14116
* 112 14116
+ 14161 14162
= 14163 1
+ 14114 14159
+ 14116 14162
= 14166 14152
= 14162 1
+ 69 13599
* 112 11813
+ 430 14170
= 14171 1
+ 3008 13599
+ 3012 14170
= 14174 3356
= 14170 1
* 3008 112
spec 3321 112 3322
* 430 127
= 14179 11659
refl 13609
law 14181
subst 14180 69 3008 3197 14182
= 1 14179
spec 3373 112 3374
subst 14184 13609 13599 14185 14182
subst 14176 13609 14177 14183 14186
subst 14176 14177 13468 14178 14187
refl 14173
law 14189
subst 14175 13599 13468 14188 14190
+ 1 14170
= 14171 14192
refl 14169
law 14194
subst 14193 69 3008 3197 14195
subst 14172 14173 14119 14191 14196
* 112 25
+ 430 335
= 14198 14199
spec 12013 5 12014
spec 14200 11790 14201
subst 14168 14169 14119 14197 14202
refl 14165
law 14204
subst 14167 14159 14119 14203 14205
+ 1 14162
= 14163 14207
= 14161 1
+ 244 13272
* 51 11813
+ 3415 14211
= 14212 1
+ 5 13272
+ 17 14211
= 14215 25
spec 56 11790 1523
refl 14214
law 14218
subst 14216 13272 11790 14217 14219
+ 1 14211
= 14212 14221
refl 14210
law 14223
subst 14222 244 5 12574 14224
subst 14213 14214 14114 14220 14225
spec 12581 11790 12587
subst 14209 14210 14114 14226 14227
refl 14160
law 14229
subst 14208 14158 14114 14228 14230
subst 14164 14165 14120 14206 14231
spec 14096 14114 14097
subst 14118 14160 14120 14232 14233
subst 14118 14120 13956 14157 14234
* 2373 1510
* 1563 1776
= 14237 12660
= 1776 1
* 1563 5
* 11324 17
= 14241 1
+ 244 148
+ 3415 146
= 14244 1
+ 5 148
+ 17 146
= 14247 25
refl 14246
law 14249
subst 14248 148 11790 12515 14250
+ 1 146
= 14244 14252
refl 14243
law 14254
subst 14253 244 5 12574 14255
subst 14245 14246 14114 14251 14256
spec 12681 5 12682
subst 14242 14243 14114 14257 14258
= 1776 1557
subst 14260 380 1563 1668 2504
subst 14239 14240 14114 14259 14261
refl 14236
law 14263
subst 14238 1510 14114 14262 14264
* 1 1776
= 13945 14266
refl 13939
law 14268
subst 14267 168 2373 2411 14269
subst 13947 14236 14115 14265 14270
subst 13947 14115 13956 14235 14271
subst 13947 13956 13948 14113 14272
subst 13947 13948 7848 13953 14273
subst 13946 13939 7848 14274 14269
* 9415 1
= 14276 13820
= 1 13942
= 13942 1
* 590 380
* 14280 7848
* 597 636
* 14282 9415
* 1 9415
= 14283 14284
spec 1688 380 1689
refl 14281
law 14287
subst 14285 14280 7848 14286 14288
= 1 14283
* 14282 1
* 597 646
= 14291 14292
spec 5658 380 5659
spec 14293 7848 14294
subst 14290 14281 13940 14295 14288
subst 14279 14281 13769 14289 14296
refl 13940
law 14298
subst 14278 13940 13769 14297 14299
refl 13770
law 14301
subst 14277 13769 13940 14300 14302
subst 13944 7848 13939 14275 14303
* 1776 1
* 8399 14305
* 13945 1686
= 14306 14307
* 8445 59
* 643 3100
= 14309 14310
all 14311
* 6671 59
* 952 70
= 14313 14314
all 14315
all 14316
spec 436 168 1523
spec 14317 590 14318
spec 14312 1510 14319
spec 14308 13803 14320
subst 13938 13941 13770 14304 14321
refl 13824
law 14323
subst 13937 13824 13770 14322 14324
refl 13818
law 14326
subst 13936 13770 13824 14325 14327
subst 13823 13826 13809 13934 14328
+ 13815 1
= 13816 14330
refl 13814
law 14332
subst 14331 13768 13771 1523 14333
subst 13817 13818 13809 14329 14334
+ 13796 1
* 9416 14336
+ 13815 13912
= 14337 14338
* 13785 8
+ 13786 13918
= 14340 14341
all 14342
spec 74 7849 1523
spec 14343 13804 14344
spec 14339 1 14345
subst 13812 13814 13809 14335 14346
mp 13810 13811 14347
intro 14348
mp 13802 13806 14349
intro 14350
mp 13794 1523 14351
intro 14352
gen 14353
mp 13774 13783 14354
intro 14355
dne 14356
mp 13767 1523 14357
intro 14358
gen 14359
mp 13667 13758 14360
intro 14361
dne 14362
mp 13664 1523 14363
intro 14364
gen 14365
mp 233 1523 14366
intro 14367
dne 14368
intro 14369
intro 14370
intro 14371
intro 14372
gen 14373
gen 14374
gen 14375
gen 14376
mp 479 13654 14377
intro 14378
* 6035 69
= 14380 1
* 112 83
* 112 69
* 127 14383
= 14384 1
* 112 12109
* 146 148
= 1 14387
spec 14015 70 14016
refl 432
law 14390
subst 14388 432 14386 14389 14391
= 14384 3402
= 14383 1
* 17 148
= 1 14395
= 14395 1
= 14395 70
refl 12109
law 14399
subst 14398 70 1557 13224 14400
subst 14397 13597 13464 13618 14401
subst 14396 12109 13464 14402 14400
* 17 64
= 13985 1
* 1 69
= 13994 59
refl 14406
law 14408
subst 14407 69 3008 3197 14409
* 1557 5
spec 13218 5 13219
* 70 5
= 14006 1557
refl 14413
law 14415
subst 14414 70 1557 13224 14416
= 1 14006
spec 1699 5 13229
subst 14418 14413 14404 14419 14416
subst 14405 14413 14411 14417 14420
subst 14405 14411 14406 14412 14421
subst 14405 14406 13464 14410 14422
= 14383 335
refl 83
law 14425
subst 14424 59 64 13199 14426
subst 14394 14404 13464 14423 14427
subst 14394 13464 12109 14403 14428
refl 14382
law 14430
subst 14393 83 12109 14429 14431
subst 14385 14386 432 14392 14432
spec 12489 59 12492
subst 14381 14382 432 14433 14434
gen 14435
gen 14436
gen 14437
gen 14438
mp 437 14379 14439
intro 14440
spec 419 1 1523
mp 326 14442 1523
* 17 13110
s 14444
= 979 14445
imp 14446 89
all 14447
imp 14448 89
s 59
* 6 14450
= 14451 423
spec 14447 14450 1523
s 64
* 193 14454
* 1 1
* 1 14456
s 14457
= 14455 14458
subst 5843 5 193 1523 5911
* 6 5
s 14461
* 8085 14462
= 14463 1
+ 14456 14457
+ 14456 14465
+ 14456 14466
+ 1 14467
+ 1 14468
+ 1 14469
+ 51 14470
+ 51 14471
* 193 193
* 193 14473
s 14474
* 6 6
* 6 14476
s 14477
= 1 14478
= 14478 1
+ 14471 51
+ 421 422
+ 421 14482
+ 421 14483
+ 5 14484
+ 5 14485
+ 5 14486
+ 51 14487
+ 14488 51
= 14489 1
+ 14470 51
+ 51 14491
+ 14487 51
+ 51 14493
= 14494 313
= 14493 1
+ 51 14469
+ 1 14497
spec 12616 14469 12618
+ 14469 51
+ 1 14500
+ 14486 51
+ 5 14502
= 14503 8
= 14502 1
+ 51 14468
+ 1 14506
spec 12616 14468 12618
+ 14468 51
+ 1 14509
+ 14485 51
+ 5 14511
= 14512 8
= 14511 1
+ 51 14467
+ 1 14515
spec 12616 14467 12618
+ 14467 51
+ 1 14518
+ 14484 51
+ 5 14520
= 14521 8
= 14520 1
+ 51 14466
+ 14456 14524
+ 421 313
+ 421 1
+ 51 14527
= 14526 14528
+ 13110 8
+ 13110 1
+ 5 14531
= 14530 14532
all 14533
spec 34 14456 1523
spec 14534 51 14535
spec 14529 14466 14536
+ 14466 51
+ 14456 14538
+ 14483 51
+ 421 14540
= 14541 14527
= 14540 1
+ 51 14465
+ 14456 14544
spec 14529 14465 14536
+ 14465 51
+ 14456 14547
+ 14482 51
+ 421 14549
= 14550 14527
= 14549 1
+ 51 14457
+ 14456 14553
spec 14529 14457 14536
+ 14457 51
+ 14456 14556
+ 422 51
+ 421 14558
= 14559 14527
+ 422 1
+ 1 422
= 14561 14562
spec 15 14457 1523
spec 14563 51 14564
refl 14557
law 14566
subst 14560 14556 14553 14565 14567
+ 14482 1
+ 421 14561
= 14569 14570
+ 13110 5
+ 14572 1
= 14573 14530
all 14574
spec 23 14456 1523
spec 14575 14457 14576
spec 14571 51 14577
subst 14552 14557 14554 14568 14578
subst 14552 14554 14544 14555 14579
refl 14548
law 14581
subst 14551 14547 14544 14580 14582
+ 14483 1
+ 421 14569
= 14584 14585
spec 14575 14465 14576
spec 14586 51 14587
subst 14543 14548 14545 14583 14588
subst 14543 14545 14524 14546 14589
refl 14539
law 14591
subst 14542 14538 14524 14590 14592
+ 14484 1
+ 421 14584
= 14594 14595
spec 14575 14466 14576
spec 14596 51 14597
subst 14523 14539 14525 14593 14598
subst 14523 14525 14515 14537 14599
refl 14519
law 14601
subst 14522 14518 14515 14600 14602
+ 14485 1
+ 5 14594
= 14604 14605
spec 22 14467 11124
spec 14606 51 14607
subst 14514 14519 14516 14603 14608
subst 14514 14516 14506 14517 14609
refl 14510
law 14611
subst 14513 14509 14506 14610 14612
+ 14486 1
+ 5 14604
= 14614 14615
spec 22 14468 11124
spec 14616 51 14617
subst 14505 14510 14507 14613 14618
subst 14505 14507 14497 14508 14619
refl 14501
law 14621
subst 14504 14500 14497 14620 14622
+ 14487 1
+ 5 14614
= 14624 14625
spec 22 14469 11124
spec 14626 51 14627
subst 14496 14501 14498 14623 14628
subst 14496 14498 14471 14499 14629
refl 14492
law 14631
subst 14495 14491 14471 14630 14632
+ 14488 1
+ 51 14624
= 14634 14635
spec 4507 14470 4508
spec 14636 51 14637
subst 14490 14492 14472 14633 14638
s 14471
= 1 14489
+ 14471 0
s 14642
+ 14488 0
s 14644
= 14645 193
add0 14471
law 14647
refl 14643
law 14649
subst 14646 14642 14471 14648 14650
addS 14471 0
law 14652
subst 14490 14643 14640 14651 14653
refl 14481
law 14655
subst 14641 14481 14640 14654 14656
= 14478 193
= 14477 1
+ 1 14456
+ 1 14660
+ 51 14661
* 313 14662
+ 5 421
+ 5 14664
+ 51 14665
* 3436 14666
= 14667 1
+ 1 14466
+ 14662 14669
+ 5 14483
+ 14666 14671
= 14672 1
+ 14661 14669
+ 51 14674
+ 14665 14671
+ 51 14676
= 14677 313
= 14676 1
+ 14660 14669
+ 1 14680
+ 14664 14671
+ 5 14682
= 14683 8
= 14682 1
+ 14456 14669
+ 1 14686
+ 421 14671
+ 5 14688
= 14689 8
+ 421 8
+ 5 14527
= 14691 14692
spec 14534 1 14535
spec 14693 14466 14694
refl 14687
law 14696
subst 14690 14686 14468 14695 14697
+ 14664 1
= 14699 14692
spec 22 14456 11124
spec 14700 14669 14701
subst 14685 14687 14469 14698 14702
refl 14681
law 14704
subst 14684 14680 14469 14703 14705
+ 14665 1
+ 5 14699
= 14707 14708
spec 22 14660 11124
spec 14709 14669 14710
subst 14679 14681 14470 14706 14711
refl 14675
law 14713
subst 14678 14674 14470 14712 14714
+ 14666 1
+ 51 14707
= 14716 14717
spec 4507 14661 4508
spec 14718 14669 14719
subst 14673 14675 14471 14715 14720
* 51 14662
* 1 14662
+ 14722 14723
* 51 14666
* 5 14666
+ 14725 14726
= 14727 1
+ 14662 14723
+ 14666 14726
= 14730 14716
= 14726 1
* 1 14661
+ 52 14733
* 5 14665
+ 11175 14735
= 14736 1
+ 1 14733
+ 5 14735
= 14739 8
= 14735 1
* 1 14660
+ 14456 14742
* 5 14664
+ 421 14744
= 14745 14527
* 5 8
+ 421 59
= 14747 14748
spec 73 1 11229
spec 14749 14456 14750
refl 14743
law 14752
subst 14746 14742 14465 14751 14753
spec 14749 14660 14750
subst 14741 14743 14466 14754 14755
refl 14738
law 14757
subst 14740 14733 14466 14756 14758
+ 1 14735
= 14736 14760
refl 14734
law 14762
subst 14761 52 1 11237 14763
subst 14737 14738 14669 14759 14764
spec 11244 14661 11245
subst 14732 14734 14669 14765 14766
refl 14729
law 14768
subst 14731 14723 14669 14767 14769
+ 1 14726
= 14727 14771
= 14725 1
* 51 14661
+ 13269 14774
* 51 14665
+ 13269 14776
= 14777 1
+ 51 14774
+ 51 14776
= 14780 313
= 14776 1
* 51 14660
+ 55 14783
* 51 14664
+ 244 14785
= 14786 1
+ 1 14783
+ 5 14785
= 14789 8
= 14785 1
* 51 14456
+ 55 14792
* 51 421
+ 244 14794
= 14795 1
+ 1 14792
+ 5 14794
= 14798 8
spec 56 14456 1523
refl 14797
law 14801
subst 14799 14792 14456 14800 14802
+ 1 14794
= 14795 14804
refl 14793
law 14806
subst 14805 55 1 11721 14807
subst 14796 14797 14660 14803 14808
spec 12585 1 12586
spec 12584 14456 14810
subst 14791 14793 14660 14809 14811
refl 14788
law 14813
subst 14790 14783 14660 14812 14814
+ 1 14785
= 14786 14816
refl 14784
law 14818
subst 14817 55 1 11721 14819
subst 14787 14788 14661 14815 14820
spec 12584 14660 14810
subst 14782 14784 14661 14821 14822
refl 14779
law 14824
subst 14781 14774 14661 14823 14825
+ 1 14776
= 14777 14827
refl 14775
law 14829
subst 14828 13269 51 13284 14830
subst 14778 14779 14662 14826 14831
spec 13291 14661 13292
subst 14773 14775 14662 14832 14833
refl 14724
law 14835
subst 14772 14722 14662 14834 14836
subst 14728 14729 14670 14770 14837
spec 3440 1 3441
spec 3439 14662 14839
subst 14668 14724 14670 14838 14840
subst 14668 14670 14471 14721 14841
* 313 14473
* 3436 14476
= 14844 3437
= 14476 1
* 313 313
* 3436 3436
= 14848 1
+ 313 14660
spec 4506 14660 13724
* 1 313
+ 13289 14852
* 51 3436
* 5 3436
+ 14854 14855
= 14856 1
+ 313 14852
+ 3436 14855
= 14859 4504
= 14855 1
+ 52 14456
+ 11175 421
+ 1 421
= 14863 14864
refl 14862
law 14866
subst 14865 52 1 11237 14867
spec 11244 1 11245
subst 14861 14862 14660 14868 14869
refl 14858
law 14871
subst 14860 14852 14660 14870 14872
+ 1 14855
= 14856 14874
= 14854 1
+ 13269 244
= 14877 1
+ 51 55
+ 51 244
= 14880 313
refl 14879
law 14882
subst 14881 55 1 11721 14883
+ 1 244
= 14877 14885
refl 13290
law 14887
subst 14886 13269 51 13284 14888
subst 14878 14879 313 14884 14889
spec 13291 1 13292
subst 14876 13290 313 14890 14891
refl 14853
law 14893
subst 14875 13289 313 14892 14894
subst 14857 14858 14850 14873 14895
spec 3439 313 14839
subst 14849 14853 14850 14896 14897
subst 14849 14850 14662 14851 14898
* 313 193
* 3436 6
= 14901 3437
refl 14900
law 14903
subst 14902 193 313 13747 14904
* 1 6
= 14476 14906
refl 14473
law 14908
subst 14907 193 313 13747 14909
subst 14846 14900 14847 14905 14910
subst 14846 14847 14662 14899 14911
refl 14843
law 14913
subst 14845 14473 14662 14912 14914
* 1 14476
= 14477 14916
refl 14474
law 14918
subst 14917 193 313 13747 14919
subst 14659 14843 14663 14915 14920
subst 14659 14663 14471 14842 14921
refl 14475
law 14923
subst 14658 14474 14471 14922 14924
subst 14480 14640 14481 14657 14925
subst 14480 14481 14472 14639 14926
subst 14479 14475 14472 14927 14924
+ 51 313
+ 51 14660
* 14929 14930
+ 51 3436
+ 51 14664
* 14932 14933
= 14934 1
+ 1 14669
+ 51 14936
+ 14930 14937
+ 5 14671
+ 51 14939
+ 14933 14940
= 14941 1
+ 14660 14937
+ 51 14943
+ 14664 14940
+ 51 14945
= 14946 313
= 14945 1
+ 14456 14937
+ 1 14949
+ 421 14940
+ 5 14951
= 14952 8
= 14951 1
+ 14456 14936
+ 51 14955
+ 421 14939
+ 51 14957
= 14958 313
= 14957 1
spec 14693 14669 14694
subst 14960 14687 14469 14698 14961
refl 14956
law 14963
subst 14959 14955 14469 14962 14964
spec 14529 14936 14536
subst 14954 14956 14497 14965 14966
refl 14950
law 14968
subst 14953 14949 14497 14967 14969
spec 14700 14937 14701
subst 14948 14950 14498 14970 14971
subst 14948 14498 14471 14499 14972
refl 14944
law 14974
subst 14947 14943 14471 14973 14975
+ 14933 1
+ 51 14699
= 14977 14978
spec 4507 14660 4508
spec 14979 14937 14980
subst 14942 14944 14472 14976 14981
* 51 14930
* 313 14930
+ 14983 14984
* 51 14933
* 3436 14933
+ 14986 14987
= 14988 1
+ 14930 14984
+ 14933 14987
= 14991 14977
= 14987 1
+ 1 14465
+ 14930 14994
+ 5 14482
+ 14933 14996
= 14997 1
+ 14660 14994
+ 51 14999
+ 14664 14996
+ 51 15001
= 15002 313
= 15001 1
+ 14456 14994
+ 1 15005
+ 421 14996
+ 5 15007
= 15008 8
spec 14693 14465 14694
refl 15006
law 15011
subst 15009 15005 14669 15010 15012
spec 14700 14994 14701
subst 15004 15006 14936 15013 15014
refl 15000
law 15016
subst 15003 14999 14936 15015 15017
spec 14979 14994 14980
subst 14998 15000 14937 15018 15019
* 1 14930
+ 14983 15021
* 5 14933
+ 14986 15023
= 15024 1
+ 14930 15021
+ 14933 15023
= 15027 14977
= 15023 1
+ 52 14742
+ 11175 14744
= 15031 1
+ 1 14742
+ 5 14744
= 15034 8
refl 15033
law 15036
subst 15035 14742 14465 14751 15037
+ 1 14744
= 15031 15039
refl 15030
law 15041
subst 15040 52 1 11237 15042
subst 15032 15033 14994 15038 15043
spec 11244 14660 11245
subst 15029 15030 14994 15044 15045
refl 15026
law 15047
subst 15028 15021 14994 15046 15048
+ 1 15023
= 15024 15050
= 14986 1
+ 13269 14783
+ 13269 14785
= 15054 1
+ 51 14783
+ 51 14785
= 15057 313
refl 15056
law 15059
subst 15058 14783 14660 14812 15060
= 15054 14816
refl 15053
law 15063
subst 15062 13269 51 13284 15064
subst 15055 15056 14930 15061 15065
spec 13291 14660 13292
subst 15052 15053 14930 15066 15067
refl 15022
law 15069
subst 15051 14983 14930 15068 15070
subst 15025 15026 14995 15049 15071
spec 3439 14930 14839
subst 14993 15022 14995 15072 15073
subst 14993 14995 14937 15020 15074
refl 14990
law 15076
subst 14992 14984 14937 15075 15077
+ 1 14987
= 14988 15079
refl 14985
law 15081
subst 15080 14983 14930 15068 15082
subst 14989 14990 14938 15078 15083
* 14932 1
+ 55 3437
= 15085 15086
spec 3440 313 3441
spec 15087 14930 15088
subst 14935 14985 14938 15084 15089
subst 14935 14938 14472 14982 15090
* 193 1
s 15092
* 14929 15093
* 14932 14462
= 15095 15085
= 14462 1
+ 14660 51
+ 14664 51
= 15099 1
+ 51 14456
+ 1 15101
spec 12616 14456 12618
+ 14456 51
+ 1 15104
+ 421 51
+ 5 15106
= 15107 8
= 14527 14864
spec 15 14456 1523
spec 15109 51 15110
refl 15105
law 15112
subst 15108 15104 15101 15111 15113
spec 14700 51 14701
subst 15100 15105 15102 15114 15115
subst 15100 15102 14930 15103 15116
s 14660
= 1 15099
+ 14660 0
s 15120
+ 14664 0
s 15122
= 15123 193
add0 14660
law 15125
refl 15121
law 15127
subst 15124 15120 14660 15126 15128
addS 14660 0
law 15130
subst 15100 15121 15118 15129 15131
refl 15098
law 15133
subst 15119 15098 15118 15132 15134
= 14462 193
= 14461 1
* 313 1
* 3436 5
= 15139 1
+ 55 14456
+ 244 421
= 15142 14864
refl 15141
law 15144
subst 15143 55 1 11721 15145
spec 3439 1 14839
subst 15140 15141 14660 15146 15147
= 14461 64
refl 15092
law 15150
subst 15149 193 313 13747 15151
subst 15137 15138 14660 15148 15152
refl 15093
law 15154
subst 15136 15092 14660 15153 15155
subst 15097 15118 15098 15135 15156
subst 15097 15098 14930 15117 15157
refl 15094
law 15159
subst 15096 15093 14930 15158 15160
* 1 14462
= 14463 15162
s 193
= 8085 1
+ 313 51
+ 3436 51
= 15167 1
+ 51 13728
+ 51 13699
= 15170 313
refl 15169
law 15172
subst 15171 13728 313 13730 15173
spec 4506 51 13724
subst 15168 15169 14929 15174 15175
s 313
= 1 15167
+ 313 0
s 15179
+ 3436 0
s 15181
= 15182 193
add0 313
law 15184
refl 15180
law 15186
subst 15183 15179 313 15185 15187
addS 313 0
law 15189
subst 15168 15180 15177 15188 15190
refl 15166
law 15192
subst 15178 15166 15177 15191 15193
= 8085 193
refl 15164
law 15196
subst 15195 193 313 13747 15197
subst 15165 15177 15166 15194 15198
subst 15165 15166 14929 15176 15199
* 15164 15093
refl 15201
law 15202
subst 15163 15164 14929 15200 15203
subst 14464 15094 14931 15161 15204
subst 14464 14931 14472 15091 15205
subst 14464 14472 14475 14928 15206
subst 14459 193 5 14460 15207
mp 14452 14453 15208
intro 15209
mp 14449 1523 15210
intro 15211
gen 15212
mp 196 14443 15213
intro 15214
dne 15215
intro 15216
gen 15217
mp 429 14441 15218
intro 15219
spec 198 1 1523
spec 2879 1 2880
mp 326 15222 1523
subst 5915 1 0 1523 5966
mp 1613 15223 15224
intro 15225
mp 192 15221 15226
intro 15227
gen 15228
mp 420 15220 15229
intro 15230
imp 407 89
all 15232
= 9802 17
imp 15234 89
all 15235
imp 15236 89
imp 15237 89
imp 691 15238
imp 15239 89
imp 15240 89
all 15241
imp 15242 89
* 193 5
spec 397 15244 1523
spec 15243 17 15245
imp 699 89
all 15247
imp 15248 89
spec 15247 1 1523
imp 9809 699
* 459 1
+ 15252 5
= 15253 590
imp 15254 89
all 15255
imp 15256 89
imp 15257 89
imp 7565 15258
imp 15259 89
imp 15260 7574
all 15261
= 400 597
imp 15263 89
all 15264
imp 15265 89
imp 15266 89
imp 268 15267
imp 15268 89
= 597 270
imp 15270 89
all 15271
imp 15272 89
imp 15273 89
imp 268 15274
imp 15275 89
imp 15269 15276
all 15277
all 15278
spec 411 112 1523
spec 15279 17 15280
spec 15262 5 15281
spec 15251 1 15282
mp 407 15283 1523
mp 277 15250 15284
intro 15285
mp 15249 1523 15286
intro 15287
gen 15288
mp 15233 15246 15289
intro 15290
dne 15291
gen 15292
gen 15293
gen 15294
mp 418 15231 15295
intro 15296
mp 406 1523 9948
intro 15298
dne 15299
mp 268 1523 15300
mp 404 1523 1523
intro 15302
intro 15303
mp 406 1523 15304
intro 15305
dne 15306
spec 542 1 1523
= 1 9961
subst 15309 400 127 1523 9969
subst 6266 400 270 9970 15310
mp 271 15308 15311
intro 15312
mp 544 1523 15313
intro 15314
gen 15315
mp 403 15307 15316
intro 15317
dne 15318
mp 274 15301 15319
intro 15320
intro 15321
gen 15322
gen 15323
gen 15324
gen 15325
mp 412 15297 15326
intro 15327
= 386 168
imp 15329 89
all 15330
imp 15331 89
imp 15332 89
imp 384 15333
imp 15334 89
imp 15335 89
all 15336
imp 15337 89
imp 396 15338
all 15339
= 7 168
imp 15341 89
all 15342
imp 15343 89
+ 979 5
= 15345 0
imp 15346 89
all 15347
imp 15348 89
imp 15349 89
imp 15344 15350
imp 15351 89
imp 15352 89
all 15353
imp 15354 89
ind 396
+ 58 0
= 15357 0
imp 15358 89
all 15359
imp 15360 89
imp 15361 89
imp 317 15362
imp 15363 89
spec 15353 0 1523
mp 317 1523 13669
* 193 0
+ 15367 0
= 15368 0
spec 15359 0 1523
* 6 0
+ 15371 0
= 15372 1
mul0 193
law 15374
add0 15367
law 15376
subst 15373 15367 0 15375 15377
mp 15369 15370 15378
intro 15379
mp 15361 15366 15380
intro 15381
mp 15364 15365 15382
intro 15383
mp 15355 15356 15384
+ 646 5
= 15386 380
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
imp 12781 15391
imp 15392 89
imp 15393 89
all 15394
imp 15395 89
mp 390 1523 1523
intro 15397
intro 15398
mp 392 1523 15399
intro 15400
dne 15401
+ 6658 5
= 15403 636
imp 15404 89
all 15405
imp 15406 89
imp 15407 89
imp 12868 15408
imp 15409 89
imp 15410 89
all 15411
imp 15412 89
= 6 380
imp 15414 89
= 7788 636
imp 15416 89
all 15417
imp 15418 89
+ 646 168
= 15420 380
imp 15421 89
all 15422
imp 15423 89
imp 15424 89
imp 15419 15425
imp 15426 89
spec 15411 6 1523
imp 13698 89
= 7793 5
imp 15430 89
all 15431
imp 15432 89
imp 15429 15433
imp 7046 15434
spec 210 6 1523
spec 15435 380 15436
mp 9134 15437 1523
mp 15415 15438 1523
mp 15419 1523 15439
+ 385 6
= 15441 168
spec 15422 1 1523
+ 643 168
= 15444 1
s 386
s 9991
= 15447 193
refl 15446
law 15449
subst 15448 386 17 1523 15450
addS 385 5
law 15452
subst 15445 15446 168 15451 15453
mp 15442 15443 15454
intro 15455
mp 15424 15440 15456
intro 15457
mp 15427 15428 15458
intro 15459
mp 15413 1523 15460
intro 15461
+ 646 0
= 15463 380
imp 15464 89
all 15465
imp 15466 89
imp 15467 89
imp 6795 15468
imp 15469 89
spec 15411 0 1523
spec 317 112 1523
mp 6795 1523 15472
* 380 193
+ 15474 0
= 15475 168
spec 15465 193 1523
+ 10418 0
= 15478 1
+ 385 380
= 10263 1
+ 64 1
+ 64 168
= 15482 15483
= 1 168
refl 6
law 15486
subst 15485 6 380 1523 15487
subst 1561 380 6 15488 1671
+ 58 6
refl 15490
law 15491
subst 15484 6 380 15489 15492
subst 15481 15441 168 15454 15493
mulS 380 1
law 15495
add0 15474
law 15497
subst 15479 15474 15480 15496 15498
subst 15479 15480 168 15494 15499
mp 15476 15477 15500
intro 15501
mp 15467 15473 15502
intro 15503
mp 15470 15471 15504
intro 15505
mp 15413 1523 15506
intro 15507
mp 15415 15462 15508
intro 15509
dne 15510
mp 15413 1523 15511
intro 15512
gen 15513
mp 389 15402 15514
intro 15515
dne 15516
intro 15517
mp 392 1523 10153
intro 15519
dne 15520
mp 384 15518 15521
mp 15396 1523 15522
intro 15523
gen 15524
mp 395 1523 15525
intro 15526
dne 15527
intro 15528
gen 15529
mp 15340 15385 15530
gen 15531
mp 398 15328 15532
intro 15533
= 8 380
imp 15535 89
all 15536
imp 15537 89
imp 15538 365
imp 326 15539
all 15540
imp 15541 369
imp 15542 89
imp 15543 89
imp 326 15544
imp 15545 89
imp 15546 89
all 15547
imp 15548 89
imp 377 15549
all 15550
imp 216 89
all 15552
imp 15553 89
imp 15554 365
imp 326 15555
all 15556
imp 15557 200
imp 15558 89
imp 15559 89
imp 326 15560
imp 15561 89
imp 15562 89
all 15563
imp 15564 89
ind 377
= 59 168
imp 15567 89
all 15568
imp 15569 89
imp 15554 15570
imp 326 15571
all 15572
imp 102 89
imp 15573 15574
imp 15575 89
imp 15576 89
imp 317 15577
imp 15578 89
spec 15563 193 1523
= 313 0
imp 15581 89
all 15582
imp 15583 89
spec 181 0 1523
imp 108 326
imp 322 15586
all 15587
spec 125 51 1523
spec 15588 1 15589
spec 15587 0 15590
mp 326 15591 1523
mp 15554 15592 1523
mp 15584 15585 15593
intro 15594
dne 15595
intro 15596
intro 15597
gen 15598
mp 15573 1523 15599
mp 102 15600 9784
intro 15601
mp 15576 15366 15602
intro 15603
mp 15579 15580 15604
intro 15605
mp 15565 15566 15606
= 8 636
imp 15608 89
all 15609
imp 15610 89
imp 15611 365
imp 326 15612
all 15613
imp 710 89
imp 15614 15615
imp 15616 89
imp 15617 89
imp 326 15618
imp 15619 89
imp 15620 89
all 15621
imp 15622 89
* 5 168
= 313 15624
imp 15625 89
all 15626
imp 15627 89
* 17 380
= 59 15629
imp 15630 89
all 15631
imp 15632 89
imp 15538 15633
imp 326 15634
all 15635
= 113 15624
imp 15637 89
all 15638
imp 15639 89
imp 15640 89
imp 15636 15641
imp 15642 89
imp 15643 89
imp 15628 15644
imp 15645 89
spec 15621 14906 1523
= 313 168
imp 15648 89
all 15649
imp 15650 89
spec 333 1 1523
spec 332 6 15652
mp 326 15653 1523
spec 317 5 1523
mp 15651 15654 15655
mp 15628 1523 15656
imp 15485 89
= 70 112
imp 15659 89
all 15660
imp 15661 89
= 70 148
imp 15663 89
all 15664
imp 15665 89
imp 15662 15666
spec 346 1 1523
spec 345 5 15668
spec 15667 168 15669
imp 445 494
imp 326 15671
spec 15672 1 1523
mp 326 15673 1523
spec 348 17 12992
spec 209 168 12990
mp 15538 15676 1523
mp 15658 15677 1523
mp 384 15675 15678
mp 361 15674 15679
mp 365 15670 15680
mp 15633 1523 15681
intro 15682
= 64 15624
spec 15631 5 1523
= 1557 15629
subst 5915 1 168 1523 5966
= 385 1995
spec 66 168 1523
spec 15688 5 15689
subst 15686 168 1 15687 15690
mp 15684 15685 15691
intro 15692
mp 15633 1523 15693
intro 15694
mp 15658 15683 15695
intro 15696
dne 15697
intro 15698
intro 15699
gen 15700
mp 15636 1523 15701
= 8 15624
imp 15703 89
all 15704
imp 15705 89
spec 8923 1 8924
spec 10660 14906 15707
mp 121 15708 1523
spec 356 1 1523
spec 355 6 15710
mp 15651 15711 15655
mp 15706 15709 15712
mp 15640 15702 15713
intro 15714
mp 15643 15657 15715
intro 15716
mp 15646 15647 15717
intro 15718
intro 15719
mp 121 1523 1523
intro 15721
intro 15722
mp 370 1523 15723
intro 15724
dne 15725
mp 121 15720 15726
intro 15727
mp 368 1523 1523
intro 15729
intro 15730
mp 370 1523 15731
intro 15732
dne 15733
mp 368 15728 15734
intro 15735
mp 371 1523 1523
intro 15737
intro 15738
mp 373 1523 15739
intro 15740
dne 15741
mp 371 15736 15742
intro 15743
mp 373 1523 9091
intro 15745
dne 15746
mp 326 15744 15747
intro 15748
mp 374 15749 1523
mp 15623 1523 15750
intro 15751
gen 15752
mp 376 1523 15753
intro 15754
dne 15755
intro 15756
gen 15757
mp 15551 15607 15758
gen 15759
mp 379 15534 15760
intro 15761
+ 11178 1
= 15763 69
imp 15764 89
all 15765
imp 15766 89
= 25 11178
imp 15768 89
all 15769
imp 15770 89
= 113 12000
imp 15772 89
all 15773
imp 15774 89
+ 12000 1
= 15776 5
imp 15777 89
all 15778
imp 15779 89
imp 15780 121
imp 15775 15781
spec 10661 11175 10662
spec 15782 59 15783
= 5 11175
imp 6531 121
spec 110 5 1523
spec 15786 11175 15787
= 1 11178
refl 11175
law 15790
subst 15789 11175 5 11201 15791
mp 15785 15788 15792
mp 15771 15784 15793
= 15776 148
imp 15795 89
all 15796
imp 15797 89
imp 326 15798
imp 12803 15799
= 147 3045
imp 15801 89
all 15802
imp 15803 89
imp 108 15804
imp 10711 15805
all 15806
= 2005 112
imp 15808 89
all 15809
imp 15810 89
+ 3053 1
= 15812 148
imp 15813 89
all 15814
imp 15815 89
imp 108 15816
imp 15811 15817
all 15818
all 15819
spec 157 5 1523
spec 15820 5 15821
spec 15807 51 15822
spec 15800 1 15823
mp 9126 15824 9128
mp 326 15825 1523
mp 15767 15794 15826
intro 15827
gen 15828
gen 15829
mp 357 15762 15830
intro 15831
+ 2390 1
= 15833 13699
imp 15834 89
all 15835
imp 15836 89
= 11879 18
imp 15838 89
all 15839
imp 15840 89
imp 15841 10658
all 15842
spec 166 5 1523
spec 15843 1 15844
spec 164 51 15845
= 169 13699
imp 15847 89
all 15848
imp 15849 89
= 15833 168
imp 15851 89
all 15852
imp 15853 89
+ 1644 1
= 15855 380
imp 15856 89
all 15857
imp 15858 89
= 15855 5
imp 15860 89
all 15861
imp 15862 89
imp 7046 15863
imp 15859 15864
+ 1649 1
= 15866 17
imp 15867 89
all 15868
imp 15869 89
= 15866 5
imp 15871 89
all 15872
imp 15873 89
imp 108 15874
imp 15870 15875
all 15876
spec 125 13699 1523
spec 15877 6 15878
spec 15865 13728 15879
= 13699 6
imp 13702 15863
spec 110 13699 1523
spec 15882 6 15883
subst 15485 6 3436 13717 15487
subst 13702 3436 6 15885 13700
mp 15881 15884 15886
mp 15854 15880 15887
= 7 13699
imp 15889 89
all 15890
imp 15891 89
= 740 168
imp 15893 89
all 15894
imp 15895 89
imp 186 7046
imp 15896 15897
spec 7059 193 7060
spec 15898 13728 15899
mp 173 15900 1523
= 193 13728
imp 13727 186
spec 110 193 1523
spec 15903 13728 15904
subst 13731 13728 313 13730 13745
subst 13727 313 13728 15906 13747
mp 15902 15905 15907
mp 15892 15901 15908
mp 15850 15888 15909
mp 15837 15846 15910
intro 15911
gen 15912
gen 15913
mp 350 15832 15914
intro 15915
= 3402 430
imp 15917 89
all 15918
imp 15919 89
* 112 64
= 15921 69
spec 15918 64 1523
* 127 3008
= 15924 1
* 335 5
* 3045 17
= 15927 1557
refl 15926
law 15929
subst 15928 335 17 1523 15930
= 1 15927
spec 12490 1 12491
spec 3048 5 15933
subst 15932 15926 15921 15934 15930
subst 15925 15926 69 15931 15935
mp 15922 15923 15936
intro 15937
mp 15920 1523 15938
intro 15939
gen 15940
mp 338 1523 15941
intro 15942
dne 15943
intro 15944
gen 15945
gen 15946
gen 15947
mp 347 15916 15948
intro 15949
+ 13269 1
= 15951 69
imp 15952 89
all 15953
imp 15954 89
= 313 13269
imp 15956 89
all 15957
imp 15958 89
= 15951 5
imp 15960 89
all 15961
imp 15962 89
imp 15963 326
imp 15959 15964
spec 15588 13269 15589
spec 15965 59 15966
= 51 13269
= 51 1
imp 15969 326
spec 110 51 1523
spec 15970 13269 15971
= 1 13269
refl 13269
law 15974
subst 15973 13269 51 13284 15975
mp 15968 15972 15976
mp 15959 15967 15977
= 15951 148
imp 15979 89
all 15980
imp 15981 89
imp 326 15982
imp 571 15983
= 10722 3045
imp 15985 89
all 15986
imp 15987 89
imp 108 15988
imp 441 15989
all 15990
spec 10737 5 10738
spec 15991 51 15992
spec 15984 1 15993
mp 322 15994 1523
mp 326 15995 1523
mp 15955 15978 15996
intro 15997
intro 15998
gen 15999
gen 16000
mp 334 15950 16001
intro 16002
imp 97 317
spec 175 0 1523
spec 16004 1 16005
mp 97 16006 12763
gen 16007
mp 318 16003 16008
intro 16009
= 51 251
imp 16011 89
all 16012
imp 16013 89
imp 16014 89
imp 249 16015
imp 16016 89
= 51 270
imp 16018 89
all 16019
imp 16020 89
imp 16021 89
imp 268 16022
imp 16023 89
= 51 289
imp 16025 89
all 16026
imp 16027 89
imp 16028 89
imp 287 16029
imp 16030 89
imp 16024 16031
imp 262 16032
all 16033
all 16034
imp 16017 89
imp 16035 16036
imp 16037 89
imp 16038 89
imp 16017 16039
imp 16040 89
imp 16041 89
all 16042
imp 16043 89
spec 310 51 1523
s 13269
= 243 16046
imp 16047 89
all 16048
imp 16049 89
* 1 16046
+ 16051 51
= 51 16052
imp 16053 89
all 16054
imp 16055 89
imp 16056 89
imp 16050 16057
imp 16058 89
* 168 51
s 16060
= 7 16061
imp 16062 89
all 16063
imp 16064 89
* 1 16061
+ 16066 5
= 51 16067
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
imp 16065 16072
imp 16073 89
* 281 51
s 16075
= 280 16076
imp 16077 89
all 16078
imp 16079 89
* 1 16076
+ 16081 278
= 51 16082
imp 16083 89
all 16084
imp 16085 89
imp 16086 89
imp 16080 16087
imp 16088 89
imp 16074 16089
imp 262 16090
all 16091
all 16092
imp 16059 89
imp 16093 16094
imp 16095 89
imp 16096 89
imp 16059 16097
imp 16098 89
spec 16042 51 1523
+ 242 0
= 16101 16046
spec 16048 0 1523
= 16101 1
+ 51 51
= 1 16046
= 16046 1
= 1 16105
= 16105 1
+ 51 0
s 16110
= 16111 193
add0 51
law 16113
refl 16111
law 16115
subst 16112 16110 51 16114 16116
addS 51 0
law 16118
subst 16109 16111 242 16117 16119
refl 16105
law 16121
subst 16108 16105 242 16120 16122
= 16046 193
refl 16046
law 16125
subst 16124 13269 51 13284 16126
subst 16107 242 16105 16123 16127
subst 16106 16046 16105 16128 16126
+ 16105 0
add0 16105
law 16131
= 16101 13733
refl 16101
law 16134
subst 16133 242 16105 16123 16135
subst 16104 16130 16105 16132 16136
subst 16104 16105 16046 16129 16137
mp 16102 16103 16138
intro 16139
mp 16050 1523 16140
* 0 16046
+ 16142 51
= 51 16143
spec 16054 0 1523
= 1 16143
= 16143 1
+ 0 51
spec 3 51 1523
= 16143 13728
= 16142 1
* 0 16105
spec 49 16105 1523
= 16142 48
refl 16142
law 16155
subst 16154 16046 16105 16128 16156
subst 16151 16152 0 16153 16157
refl 16143
law 16159
subst 16150 16142 0 16158 16160
subst 16147 16148 51 16149 16161
subst 16146 16143 51 16162 16160
mp 16144 16145 16163
intro 16164
mp 16056 16141 16165
intro 16166
mp 16059 1523 16167
mp 16093 1523 9190
mp 16059 16169 16167
intro 16170
mp 16096 16168 16171
intro 16172
mp 16099 16100 16173
intro 16174
mp 16044 16045 16175
intro 16176
mp 312 16010 16177
intro 16178
mp 186 1523 10498
intro 16180
dne 16181
intro 16182
gen 16183
gen 16184
mp 241 16179 16185
intro 16186
imp 5915 89
spec 209 5 12990
imp 369 361
spec 206 5 1523
spec 16190 1 16191
mp 200 16192 1523
mp 204 16189 16193
spec 15786 1 15787
subst 5915 1 5 1523 5966
mp 104 16195 16196
mp 108 1523 16197
intro 16198
mp 16188 16194 16199
intro 16200
gen 16201
gen 16202
mp 237 16187 16203
intro 16204
imp 117 89
= 221 220
* 112 193
= 220 16208
= 17 112
imp 16209 16210
imp 1311 16211
= 16208 221
= 112 5
imp 16213 16214
imp 10658 16215
all 16216
spec 226 5 1523
spec 16217 17 16218
spec 16212 1 16219
imp 15615 445
spec 206 17 1523
spec 16221 5 16222
mp 16206 16223 1523
mp 457 16220 16224
* 112 6
= 1 16226
refl 220
law 16228
subst 16227 220 221 1523 16229
mp 16207 16225 16230
subst 5843 5 17 16231 5911
mp 37 1523 16232
intro 16233
= 16208 220
imp 16235 6670
imp 132 16236
= 1532 221
= 127 5
imp 16238 16239
imp 8920 16240
all 16241
spec 226 17 1523
spec 16242 5 16243
spec 16237 1 16244
mp 117 16245 1523
mp 222 16246 1523
mp 37 1523 16247
intro 16248
mp 16206 16234 16249
intro 16250
dne 16251
intro 16252
gen 16253
gen 16254
gen 16255
mp 230 16205 16256
intro 16257
= 14906 0
= 127 128
= 1 1654
refl 1652
law 16262
subst 16261 1652 112 1658 16263
subst 16260 0 1 15224 16264
subst 2523 113 17 1523 16265
intro 16266
= 15482 0
= 11830 0
imp 16269 191
spec 218 64 1523
spec 16270 1 16271
+ 3008 5
= 16273 1
= 1 15624
mulS 1 5
law 16276
refl 14906
law 16278
subst 16275 14906 15482 16277 16279
subst 16274 14906 0 1523 16280
mp 16268 16272 16281
mp 191 16267 16282
intro 16283
+ 16226 14906
+ 16226 0
= 16285 16286
+ 1 15624
= 16288 13733
= 15624 0
imp 16289 16290
+ 1 15629
= 16292 13
= 15629 5
imp 16293 16294
all 16295
spec 46 14906 1523
spec 16296 0 16297
spec 16291 16226 16298
+ 1553 15624
= 16300 1
* 113 6
* 3400 168
= 16303 1
* 17 6
* 112 168
= 16306 1
+ 1553 0
= 1 16308
add0 16226
law 16310
refl 16286
law 16312
subst 16309 16286 16226 16311 16313
= 1 1553
refl 16226
law 16316
subst 16315 16226 16305 1523 16317
subst 16307 16226 16286 16314 16318
= 16303 1511
refl 16302
law 16321
subst 16320 113 17 1523 16322
subst 16304 16305 16286 16319 16323
+ 11790 112
+ 64 16325
+ 1 16326
= 1 16303
* 2391 3436
+ 5 127
* 16330 2373
= 16331 1
+ 1 64
+ 16333 16325
+ 13959 1
+ 5 11830
= 16335 16336
spec 22 64 11124
spec 16337 16325 16338
* 1 3436
* 112 3436
+ 16340 16341
* 5 2373
* 127 2373
+ 16343 16344
= 16345 1
+ 16333 16341
+ 13959 16344
= 16348 16335
= 16344 1
+ 112 11790
spec 1646 11790 1647
+ 12000 148
* 127 51
+ 16354 146
= 16355 1
+ 112 148
+ 127 146
= 16358 128
refl 16357
law 16360
subst 16359 148 11790 12515 16361
= 16355 14252
spec 53 112 1523
refl 16353
law 16365
subst 16363 12000 112 16364 16366
subst 16356 16357 16351 16362 16367
* 127 313
+ 16354 3402
= 16369 16370
spec 14037 51 14038
spec 16371 5 16372
subst 16350 16353 16351 16368 16373
subst 16350 16351 16325 16352 16374
refl 16347
law 16376
subst 16349 16341 16325 16375 16377
+ 1 16344
= 16345 16379
= 16343 1
+ 52 64
+ 11175 3008
+ 1 3008
= 16383 16384
refl 16382
law 16386
subst 16385 52 1 11237 16387
spec 11244 5 11245
subst 16381 16382 16333 16388 16389
refl 16342
law 16391
subst 16380 16340 16333 16390 16392
subst 16346 16347 16334 16378 16393
* 16330 1
+ 59 3402
= 16395 16396
spec 79 112 11255
spec 16397 3436 16398
subst 16332 16342 16334 16394 16399
subst 16332 16334 16327 16339 16400
* 2391 6
* 16330 168
= 16403 16395
refl 16402
law 16405
subst 16404 6 3436 13717 16406
spec 1646 1 1647
subst 16320 113 2391 16408 16322
subst 16304 16402 16329 16407 16409
subst 16304 16329 16327 16401 16410
subst 16328 16302 16327 16411 16322
+ 16325 16333
+ 11813 127
+ 16414 13959
= 16415 1
+ 64 112
+ 1 16417
+ 11790 16418
+ 3008 127
+ 5 16420
+ 11813 16421
= 16422 1
+ 11790 16417
+ 1 16424
+ 11813 16420
+ 5 16426
= 16427 8
+ 11813 11830
+ 3008 13144
= 16429 16430
spec 14144 64 14145
spec 16431 112 16432
refl 16425
law 16434
subst 16428 16424 16326 16433 16435
spec 14144 1 14145
spec 13146 16417 16437
subst 16423 16425 16327 16436 16438
+ 112 16333
+ 11790 16440
+ 127 13959
+ 11813 16442
= 16443 13144
= 16442 1
+ 112 64
+ 1 16446
+ 127 3008
+ 5 16448
= 16449 8
spec 1646 64 1647
refl 16447
law 16452
subst 16450 16446 16417 16451 16453
spec 11588 64 11589
subst 16445 16447 16418 16454 16455
refl 16441
law 16457
subst 16444 16440 16418 16456 16458
+ 16414 1
+ 11813 128
= 16460 16461
+ 11927 5
+ 16463 1
= 16464 14140
all 16465
spec 23 11790 1523
spec 16466 112 16467
spec 16462 16333 16468
subst 16416 16441 16419 16459 16469
subst 16416 16419 16327 16439 16470
+ 16325 14906
+ 16414 15624
= 16473 16460
= 15624 1
= 15624 59
subst 16476 6 3436 13717 16279
subst 16475 16340 16333 16390 16477
refl 16472
law 16479
subst 16474 14906 16333 16478 16480
= 16300 16288
= 1553 1
= 1553 3402
subst 16484 6 3436 13717 16317
subst 16483 16341 16325 16375 16485
refl 16285
law 16487
subst 16482 16226 16325 16486 16488
subst 16301 16472 16413 16481 16489
subst 16301 16413 16327 16471 16490
subst 16301 16327 16302 16412 16491
subst 16301 16302 16286 16324 16492
mp 16287 16299 16493
mp 16259 16284 16494
mp 6670 1523 16495
intro 16496
gen 16497
mp 116 1523 16498
intro 16499
dne 16500
intro 16501
intro 16502
gen 16503
gen 16504
gen 16505
mp 227 16258 16506
intro 16507
+ 5 193
= 16509 0
= 193 0
imp 16510 16511
imp 217 16512
all 16513
= 13733 0
= 0 0
imp 16515 16516
ind 217
intro 1623
mp 16517 16518 16519
= 9 0
nz 8
law 16522
s 18
= 16524 1
+ 17 6
= 1 16526
addS 5 1
law 16528
refl 16509
law 16530
subst 16527 16509 9 16529 16531
subst 16525 16509 0 1523 16532
mp 16521 16523 16533
intro 16534
dne 16535
intro 16536
intro 16537
gen 16538
mp 16514 16520 16539
gen 16540
mp 219 16508 16541
intro 16542
spec 7059 1 7060
spec 12757 5 16544
spec 8066 1 8067
mp 108 16546 1523
mp 187 16547 1523
mp 186 16545 16548
mp 204 16549 1523
mp 9171 9172 16550
intro 16551
dne 16552
intro 16553
intro 16554
gen 16555
gen 16556
mp 215 16543 16557
intro 16558
mp 192 15221 1523
spec 1303 1 1523
+ 636 5
= 16562 1
= 1 133
refl 135
law 16565
subst 16564 135 17 1523 16566
subst 6673 17 135 16567 6681
= 16562 128
+ 51 2391
+ 112 193
+ 127 6
= 1 16572
= 16572 1
+ 112 313
+ 127 3436
= 16576 1
+ 51 113
+ 51 3400
= 16579 313
refl 16578
law 16581
subst 16580 113 2391 16408 16582
+ 127 313
+ 51 128
= 16584 16585
spec 11578 51 11579
spec 16586 1 16587
subst 16577 16578 16570 16583 16588
= 16572 128
refl 16571
law 16591
subst 16590 193 313 13747 16592
subst 16574 16575 16570 16589 16593
subst 16573 16571 16570 16594 16592
+ 1563 1
+ 11324 5
= 16597 1
+ 11324 1
= 16599 16585
spec 4507 112 4508
spec 16600 1 16601
subst 16598 16578 16570 16583 16602
= 16562 13
refl 740
law 16605
subst 16604 380 1563 1668 16606
subst 16563 16596 16570 16603 16607
subst 16563 16570 16571 16595 16608
subst 16569 193 5 14460 16609
subst 16563 135 17 16568 16610
mp 1264 16561 16611
intro 16612
mp 1305 1523 16613
intro 16614
gen 16615
mp 196 16560 16616
intro 16617
dne 16618
mp 1267 1523 16619
intro 16620
= 112 113
= 1 1652
refl 2397
law 16624
subst 16623 2397 17 2401 16625
subst 16622 0 1 15224 16626
subst 7343 25 5 1523 16627
mp 37 1523 16628
intro 16629
dne 16630
mp 1267 1523 16631
intro 16632
mp 192 16621 16633
intro 16634
dne 16635
mp 1267 1523 16636
intro 16637
gen 16638
mp 107 1523 16639
intro 16640
dne 16641
intro 16642
intro 16643
gen 16644
gen 16645
mp 211 16559 16646
intro 16647
= 8 168
imp 16649 89
all 16650
imp 16651 89
imp 238 16652
all 16653
imp 206 16654
all 16655
imp 97 89
imp 16657 15554
all 16658
ind 206
mp 97 1523 12763
intro 16661
dne 16662
intro 16663
gen 16664
mp 16659 16660 16665
= 25 380
imp 16667 89
all 16668
imp 16669 89
spec 175 1 1523
spec 174 17 16671
spec 16221 1 1523
= 637 6
imp 16674 89
all 16675
imp 16676 89
imp 710 16677
spec 175 17 1523
spec 16678 1 16679
mp 121 16680 1523
subst 7056 193 5 14460 16681
mp 1267 1523 16682
intro 16683
mp 369 16673 16684
mp 361 16672 16685
subst 15611 193 5 14460 16686
mp 16670 1523 16687
intro 16688
gen 16689
mp 196 16560 16690
intro 16691
dne 16692
mp 16652 1523 16693
intro 16694
spec 97 6 1523
subst 15538 0 1 15224 16696
mp 16652 1523 16697
intro 16698
mp 192 16695 16699
intro 16700
dne 16701
intro 16702
gen 16703
intro 16704
gen 16705
mp 16656 16666 16706
mp 207 16648 16707
intro 16708
imp 16511 89
= 6 193
imp 16711 89
all 16712
imp 16713 89
imp 16710 16714
imp 198 16715
all 16716
imp 16516 89
= 0 193
imp 16719 89
all 16720
imp 16721 89
imp 16718 16722
ind 198
mp 16516 1523 1623
intro 16725
dne 16726
intro 16727
mp 16723 16724 16728
= 193 193
spec 16712 1 1523
refl 193
law 16732
mp 16730 16731 16733
intro 16734
intro 16735
intro 16736
gen 16737
mp 16717 16729 16738
mp 199 16709 16739
intro 16740
mp 186 16545 1523
spec 110 1 1523
spec 109 5 16743
subst 5843 5 1 1523 5911
mp 5915 16744 16745
mp 204 16742 16746
mp 9171 9172 16747
intro 16748
intro 16749
gen 16750
gen 16751
mp 190 16741 16752
intro 16753
nz 1
law 16755
= 16509 13703
+ 1 6
= 16758 13733
= 6 0
imp 16759 16760
+ 1 168
= 16762 13
= 168 5
imp 16763 16764
all 16765
spec 46 193 1523
spec 16766 0 16767
spec 16761 5 16768
= 16526 1
= 1 2397
refl 13703
law 16772
subst 16771 13703 5 13707 16773
subst 13683 5 13703 16774 1523
+ 17 3436
= 16776 1
+ 17 313
= 16778 13692
spec 11422 51 11423
spec 16779 1 16780
subst 16777 4505 13680 13690 16781
= 16526 25
subst 16783 193 313 13747 16531
subst 16770 12615 13680 16782 16784
subst 16770 13680 7 13722 16785
subst 16770 7 13703 16775 16786
mp 16757 16769 16787
mp 16511 16756 16788
mp 89 1523 16789
intro 16790
gen 16791
mp 179 1523 16792
intro 16793
dne 16794
intro 16795
gen 16796
mp 182 16754 16797
intro 16798
spec 15894 1 1523
+ 380 5
= 16801 193
= 1 135
refl 25
law 16804
subst 16803 25 5 1523 16805
subst 5843 5 25 16806 5911
= 16801 1
+ 51 42
s 25
s 135
= 1 16811
= 16811 1
+ 42 51
+ 5 112
+ 16815 51
= 16816 1
+ 1 2373
spec 12616 17 12618
+ 1 2390
+ 5 1644
= 16821 8
refl 16820
law 16823
subst 16822 2390 2373 2394 16824
+ 16815 1
= 16826 11420
spec 22 17 11124
spec 16827 51 16828
subst 16817 16820 16818 16825 16829
subst 16817 16818 16809 16819 16830
s 42
= 1 16816
+ 42 0
s 16834
+ 16815 0
s 16836
= 16837 193
add0 42
law 16839
refl 16835
law 16841
subst 16838 16834 42 16840 16842
addS 42 0
law 16844
subst 16817 16835 16832 16843 16845
refl 16814
law 16847
subst 16833 16814 16832 16846 16848
= 16811 193
spec 2392 1 2393
refl 16810
law 16852
subst 16850 25 42 16851 16853
subst 16813 16832 16814 16849 16854
subst 16813 16814 16809 16831 16855
subst 16812 16810 16809 16856 16853
+ 1563 5
= 16858 1
+ 51 135
= 16860 313
refl 13692
law 16862
subst 16861 25 42 16851 16863
= 16596 16578
spec 4507 17 4508
spec 16865 1 16866
subst 16859 13692 16809 16864 16867
= 16801 13
refl 169
law 16870
subst 16869 168 2373 2411 16871
subst 16808 13691 16809 16868 16872
subst 16808 16809 16810 16857 16873
subst 16802 25 5 16807 16874
mp 170 16800 16875
intro 16876
mp 15896 1523 16877
intro 16878
gen 16879
mp 107 1523 16880
intro 16881
dne 16882
intro 16883
gen 16884
gen 16885
mp 176 16799 16886
intro 16887
spec 130 1 1523
+ 113 5
= 16890 18
= 11879 113
= 3400 112
imp 16892 16893
= 8615 8
= 8614 5
imp 16895 16896
all 16897
spec 40 113 1523
spec 16898 17 16899
spec 16894 5 16900
+ 3400 17
= 16902 1
+ 1 16815
+ 133 5
= 1 16905
= 16905 1
+ 17 127
+ 16908 5
= 16909 1
+ 5 2391
spec 32 112 11438
+ 17 3400
= 16913 25
refl 11420
law 16915
subst 16914 113 2391 16408 16916
+ 16908 1
+ 17 128
= 16918 16919
spec 11082 112 11083
spec 16920 1 16921
subst 16910 11420 16911 16917 16922
subst 16910 16911 16904 16912 16923
= 16905 13
spec 1646 5 1647
refl 159
law 16927
subst 16925 135 16815 16926 16928
subst 16907 16826 16904 16924 16929
subst 16906 159 16904 16930 16928
+ 2391 5
+ 16330 17
= 16933 1
+ 1 135
+ 5 133
= 16936 8
refl 16935
law 16938
subst 16937 135 16815 16926 16939
+ 16330 1
= 16941 11587
spec 22 112 11124
spec 16942 5 16943
subst 16934 16935 16904 16940 16944
= 16902 42
refl 16890
law 16947
subst 16946 113 2391 16408 16948
subst 16903 16932 16904 16945 16949
subst 16903 16904 159 16931 16950
subst 16903 159 18 1523 16951
mp 16891 16901 16952
mp 114 16889 16953
intro 16954
mp 132 1523 16955
intro 16956
gen 16957
mp 162 1523 16958
intro 16959
dne 16960
intro 16961
gen 16962
gen 16963
gen 16964
mp 167 16888 16965
intro 16966
* 446 112
+ 16968 1
= 16969 146
imp 16970 89
all 16971
imp 16972 89
* 590 127
+ 16974 1
= 16975 16968
imp 16976 89
all 16977
imp 16978 89
+ 11790 3402
+ 16968 16980
= 16981 146
spec 16977 16980 1523
+ 11813 64
+ 16974 16984
= 16985 3118
= 1 10977
refl 553
law 16988
subst 16987 553 127 1523 16989
subst 6217 127 553 16990 6329
* 10977 5
+ 11813 16992
+ 16974 16993
* 10977 1
= 16994 16995
= 1 3400
refl 113
law 16998
subst 16997 113 17 1523 16999
subst 6673 17 113 17000 6681
= 16994 1
+ 11790 11927
+ 2776 17003
+ 64 17004
* 553 113
* 10977 3400
= 1 17007
= 17007 1
+ 5 446
* 17010 2391
+ 17 590
* 17012 16330
= 17013 1
+ 64 11790
+ 2776 11927
+ 17015 17016
+ 3008 11813
* 127 590
+ 1678 17019
+ 17018 17020
= 17021 1
+ 11790 17016
+ 64 17023
+ 11813 17020
+ 3008 17025
= 17026 11830
+ 11813 11053
+ 1678 13144
= 17028 17029
spec 14144 2776 14145
spec 17030 11927 17031
refl 17024
law 17033
subst 17027 17023 17004 17032 17034
+ 17018 1
= 17036 16430
spec 11947 11790 11948
spec 17037 17016 17038
subst 17022 17024 17005 17035 17039
* 5 2391
* 446 2391
+ 17041 17042
* 17 16330
* 590 16330
+ 17044 17045
= 17046 1
+ 17015 17042
+ 17018 17045
= 17049 17036
= 17045 1
+ 1521 16968
+ 1530 16974
= 17053 1
+ 2776 16968
+ 1678 16974
= 17056 11053
spec 1734 112 1735
refl 17055
law 17059
subst 17057 16968 11927 17058 17060
+ 1 16974
= 17053 17062
refl 17052
law 17064
subst 17063 1521 2776 11650 17065
subst 17054 17055 17016 17061 17066
* 590 8
+ 1530 1724
= 17068 17069
spec 3225 1 3226
spec 17070 112 17071
subst 17051 17052 17016 17067 17072
refl 17048
law 17074
subst 17050 17042 17016 17073 17075
+ 1 17045
= 17046 17077
= 17044 1
+ 59 11790
+ 69 11813
= 17081 13981
refl 17080
law 17083
subst 17082 59 64 13199 17084
spec 11192 1 11193
spec 72 112 17086
subst 17079 17080 17015 17085 17087
refl 17043
law 17089
subst 17078 17041 17015 17088 17090
subst 17047 17048 17017 17076 17091
* 17012 1
+ 70 1724
= 17093 17094
* 135 1
+ 335 59
= 17096 17097
all 17098
spec 80 5 1523
spec 17099 446 17100
spec 17095 2391 17101
subst 17014 17043 17017 17092 17102
subst 17014 17017 17005 17040 17103
* 17010 113
* 17012 3400
= 17106 17093
refl 17105
law 17108
subst 17107 113 2391 16408 17109
* 1 3400
= 17007 17111
spec 11286 5 11287
refl 17006
law 17114
subst 17112 553 17010 17113 17115
subst 17009 17105 17011 17110 17116
subst 17009 17011 17005 17104 17117
subst 17008 17006 17005 17118 17115
+ 2776 11790
+ 64 17120
+ 11927 17121
+ 1678 11813
+ 3008 17123
+ 17019 17124
= 17125 1
+ 11927 17120
+ 64 17127
+ 17019 17123
+ 3008 17129
= 17130 11830
= 17129 1
+ 11927 11790
+ 2776 17133
+ 17019 11813
+ 1678 17135
= 17136 11053
+ 17019 1
+ 1 17019
= 17138 17139
spec 15 11927 1523
spec 17140 11790 17141
refl 17134
law 17143
subst 17137 17133 17003 17142 17144
+ 17019 11053
+ 1678 17138
= 17146 17147
+ 3000 8
+ 3000 1
+ 5 17150
= 17149 17151
all 17152
spec 34 11927 1523
spec 17153 2776 17154
spec 17148 11790 17155
subst 17132 17134 17004 17145 17156
refl 17128
law 17158
subst 17131 17127 17004 17157 17159
+ 17019 11830
+ 3008 17138
= 17161 17162
spec 17153 64 17154
spec 17163 17120 17164
subst 17126 17128 17005 17160 17165
* 553 1
+ 11790 17167
+ 11927 17168
+ 17019 16993
= 17170 17138
= 16993 1
+ 64 2776
+ 11790 17173
+ 3008 1678
+ 11813 17175
= 17176 1
+ 11790 2776
+ 64 17178
+ 11813 1678
+ 3008 17180
= 17181 11830
spec 13982 2776 13983
refl 17179
law 17184
subst 17182 17178 17120 17183 17185
spec 16431 2776 16432
subst 17177 17179 17121 17186 17187
= 16993 13144
= 16992 1
* 17010 1
* 17012 5
= 17192 1
+ 59 1521
+ 69 1530
= 17195 1
+ 64 1521
+ 3008 1530
= 17198 11830
refl 17197
law 17200
subst 17199 1521 2776 11650 17201
= 17195 11654
refl 17194
law 17204
subst 17203 59 64 13199 17205
subst 17196 17197 17173 17202 17206
spec 17095 1 17101
subst 17193 17194 17173 17207 17208
= 16992 64
refl 17167
law 17211
subst 17210 553 17010 17113 17212
subst 17190 17191 17173 17209 17213
refl 17168
law 17215
subst 17189 17167 17173 17214 17216
subst 17172 17174 17121 17188 17217
refl 17169
law 17219
subst 17171 17168 17121 17218 17220
+ 1 16993
= 16994 17222
+ 16968 17168
refl 17224
law 17225
subst 17223 16968 11927 17058 17226
subst 17002 17169 17122 17221 17227
subst 17002 17122 17005 17166 17228
subst 17002 17005 17006 17119 17229
subst 16996 113 17 17001 17230
subst 16986 553 127 16991 17231
mp 16982 16983 17232
intro 17233
mp 16979 1523 17234
intro 17235
gen 17236
mp 116 1523 17237
intro 17238
dne 17239
mp 16973 1523 17240
intro 17241
gen 17242
mp 131 1523 17243
intro 17244
dne 17245
intro 17246
intro 17247
gen 17248
gen 17249
gen 17250
gen 17251
mp 158 16967 17252
intro 17253
+ 1177 1
= 17255 133
imp 17256 89
all 17257
imp 17258 89
+ 590 127
+ 17260 1
= 17261 1177
imp 17262 89
all 17263
imp 17264 89
+ 1177 8
= 17266 133
spec 17263 8 1523
+ 17260 18
= 17269 2391
+ 10977 1
= 17269 17271
= 17269 1
+ 112 446
+ 5 17274
+ 1 17275
+ 553 113
+ 10977 3400
= 1 17278
= 17278 1
+ 17010 2391
+ 17012 16330
= 17282 1
+ 1 17274
+ 5 17284
spec 32 17274 11438
+ 446 2391
+ 5 17287
+ 590 16330
+ 17 17289
= 17290 25
= 17289 1
+ 1 1177
+ 5 17260
= 17294 8
spec 11286 112 11287
refl 17293
law 17297
subst 17295 1177 17274 17296 17298
+ 597 8
+ 5 2421
= 17300 17301
all 17302
spec 34 446 1523
spec 17303 1 17304
spec 4446 112 17305
subst 17292 17293 17284 17299 17306
refl 17288
law 17308
subst 17291 17287 17284 17307 17309
+ 17012 1
+ 17 1030
= 17311 17312
spec 11082 446 11083
spec 17313 2391 17314
subst 17283 17288 17285 17310 17315
subst 17283 17285 17276 17286 17316
+ 17010 113
+ 17012 3400
= 17319 17311
refl 17318
law 17321
subst 17320 113 2391 16408 17322
+ 1 3400
= 17278 17324
refl 17277
law 17326
subst 17325 553 17010 17113 17327
subst 17280 17318 17281 17323 17328
subst 17280 17281 17276 17317 17329
subst 17279 17277 17276 17330 17327
+ 17274 13
+ 127 590
+ 17333 11133
= 17334 1
+ 1 17010
+ 112 17336
+ 5 17012
+ 127 17338
= 17339 1
+ 112 17010
+ 1 17341
+ 127 17012
+ 5 17343
= 17344 8
+ 127 25
= 17346 16919
spec 11578 5 11579
spec 17347 446 17348
refl 17342
law 17350
subst 17345 17341 17275 17349 17351
spec 11588 17010 11589
subst 17340 17342 17276 17352 17353
+ 446 13
+ 112 17355
+ 590 11133
+ 127 17357
= 17358 128
= 17357 1
+ 1 553
+ 5 10977
= 17362 8
refl 17361
law 17364
subst 17363 553 17010 17113 17365
spec 4446 5 17305
subst 17360 17361 17336 17366 17367
refl 17356
law 17369
subst 17359 17355 17336 17368 17370
+ 17333 1
+ 127 1030
= 17372 17373
+ 553 1
= 17375 11575
all 17376
spec 23 112 1523
spec 17377 446 17378
spec 17374 13 17379
subst 17335 17356 17337 17371 17380
subst 17335 17337 17276 17354 17381
+ 17274 8
+ 17333 18
= 17384 17372
refl 17383
law 17386
subst 17385 8 13 11380 17387
+ 1 18
= 17269 17389
refl 17266
law 17391
subst 17390 1177 17274 17296 17392
subst 17273 17383 17332 17388 17393
subst 17273 17332 17276 17382 17394
subst 17273 17276 17277 17331 17395
subst 17272 113 17 17001 17396
subst 17270 553 127 16991 17397
mp 17267 17268 17398
intro 17399
mp 17265 1523 17400
intro 17401
gen 17402
mp 116 1523 17403
intro 17404
dne 17405
mp 17259 1523 17406
intro 17407
gen 17408
mp 131 1523 17409
intro 17410
dne 17411
intro 17412
intro 17413
gen 17414
gen 17415
gen 17416
gen 17417
mp 145 17254 17418
intro 17419
= 11586 17
spec 15809 8 1523
+ 446 18
= 17423 1
= 17423 13
= 1 8614
subst 17426 3400 112 1523 8743
refl 112
law 17428
subst 12946 112 3400 17427 17429
+ 1 16330
+ 8614 5
= 1 17432
= 17432 1
+ 8927 5
= 17435 1
+ 5 1645
spec 32 127 11438
+ 17 553
= 17439 25
spec 11347 1 11348
refl 11587
law 17442
subst 17440 128 1645 17441 17443
+ 8927 1
+ 17 2005
= 17445 17446
spec 11082 127 11083
spec 17447 1 17448
subst 17436 11587 17437 17444 17449
subst 17436 17437 17431 17438 17450
= 17432 13
spec 11347 5 11348
refl 11879
law 17454
subst 17452 3400 16330 17453 17455
subst 17434 16941 17431 17451 17456
subst 17433 11879 17431 17457 17455
+ 127 13
+ 446 11133
= 17460 1
+ 5 8614
= 17462 8
refl 17324
law 17464
subst 17463 3400 16330 17453 17465
spec 4447 1 4448
spec 11577 5 17467
subst 17461 17324 17431 17466 17468
= 17423 2005
refl 11586
law 17471
subst 17470 8 13 11380 17472
subst 17424 17459 17431 17469 17473
subst 17424 17431 11879 17458 17474
subst 17425 3400 112 17430 17475
subst 17424 113 17 17001 17476
mp 17421 17422 17477
intro 17478
mp 15811 1523 17479
intro 17480
gen 17481
mp 116 1523 17482
intro 17483
dne 17484
mp 10658 1523 17485
intro 17486
gen 17487
mp 116 1523 17488
intro 17489
dne 17490
intro 17491
intro 17492
gen 17493
gen 17494
gen 17495
mp 126 17420 17496
intro 17497
= 13703 1
spec 106 0 1523
= 2397 1
subst 17501 5 1 1523 13707
mp 17499 17500 17502
intro 17503
intro 17504
gen 17505
gen 17506
mp 111 17498 17507
intro 17508
= 13728 193
spec 100 51 1523
= 1 6
subst 17512 193 313 13747 16733
subst 13732 313 193 17513 13730
mp 17510 17511 17514
intro 17515
gen 17516
mp 103 17509 17517
intro 17518
spec 95 1 1523
spec 3 1 1523
mp 3 17520 17521
intro 17522
gen 17523
mp 98 17519 17524
intro 17525
= 13733 1
spec 90 0 1523
mp 17527 17528 13737
intro 17529
gen 17530
mp 93 17526 17531
intro 17532
* 69 193
* 17 221
= 17534 17535
imp 84 17536
all 17537
* 59 0
* 5 5984
= 17539 17540
ind 84
* 69 0
= 17543 1
* 5 0
* 17 0
= 17546 70
= 1 17545
mul0 1
law 17549
refl 5984
law 17551
subst 17548 5984 0 17550 17552
refl 17545
law 17554
subst 17547 0 5984 17553 17555
= 1 17546
mul0 5
law 17558
subst 17557 17545 0 17559 17555
subst 1613 17545 17540 17556 17560
mul0 59
law 17562
subst 17544 0 17540 17561 17563
mp 17541 17542 17564
* 430 6
= 17566 1
+ 82 69
* 430 5
+ 17569 430
= 17570 1
+ 83 69
+ 14383 430
= 17573 1
+ 59 5
* 17 17575
+ 69 17
* 112 17577
= 17578 335
= 1 16305
mulS 5 1
law 17581
refl 221
law 17583
subst 17580 221 17575 17582 17584
refl 17576
law 17586
subst 17579 17575 221 17585 17587
= 1 17578
+ 69 1
* 112 17590
+ 14383 335
= 17591 17592
spec 12013 59 12014
spec 17593 5 17594
subst 17589 17576 17572 17595 17587
subst 17574 17576 17535 17588 17596
= 17570 13493
refl 17568
law 17599
subst 17598 82 83 1523 17600
subst 17571 17572 17535 17597 17601
mulS 69 1
law 17603
subst 17567 17568 17535 17602 17604
intro 17605
gen 17606
mp 17538 17565 17607
gen 17608
gen 17609
mp 87 17533 17610
intro 17611
+ 112 17
* 17613 5
= 17614 1
* 1 18
* 5 17613
= 17617 1
+ 1557 64
+ 11790 3008
= 17620 1
+ 70 64
+ 148 3008
+ 148 1
= 17623 17624
spec 66 1 1523
spec 65 5 17626
refl 17622
law 17628
subst 17625 64 59 17627 17629
= 17620 16384
spec 65 17 17626
refl 17619
law 17633
subst 17631 1557 70 17632 17634
subst 17621 17622 77 17630 17635
* 5 113
+ 11790 59
= 17637 17638
spec 73 17 11229
spec 17639 5 17640
subst 17618 17619 77 17636 17641
* 17613 1
* 1 17613
= 17643 17644
spec 66 18 1523
spec 17645 1 17646
subst 17615 17616 77 17642 17647
gen 17648
gen 17649
gen 17650
mp 81 17612 17651
intro 17652
* 17 16509
+ 69 220
= 17654 17655
imp 72 17656
all 17657
* 5 13733
+ 59 17545
= 17659 17660
ind 72
* 17 13703
= 17663 1
= 69 1
+ 59 0
+ 69 0
= 17667 17590
refl 17666
law 17669
subst 17668 0 17545 17560 17670
= 1 17667
add0 59
law 17673
subst 17672 17666 59 17674 17670
subst 17665 17666 17660 17671 17675
= 17663 70
refl 17659
law 17678
subst 17677 13733 1 13737 17679
subst 17664 59 17660 17676 17680
mp 17661 17662 17681
* 112 16526
= 17683 1
* 17 9
* 112 16524
= 17686 1
+ 68 17
* 112 18
+ 17689 112
= 17690 1
+ 71 17
+ 430 148
+ 17693 112
= 17694 1
+ 70 17
+ 69 17696
+ 148 112
+ 430 17698
+ 430 1
= 17699 17700
mulS 17 1
law 17702
subst 16227 220 17696 17703 16229
refl 17697
law 17705
subst 17701 17696 220 17704 17706
+ 17693 1
+ 430 17624
= 17708 17709
+ 6035 5
+ 17711 1
+ 6035 8
= 17712 17713
all 17714
spec 23 69 1523
spec 17715 70 17716
spec 17710 17 17717
subst 17695 17697 17655 17707 17718
= 17690 2391
refl 17688
law 17721
subst 17720 68 71 1523 17722
subst 17691 17692 17655 17719 17723
mulS 17 8
law 17725
subst 17687 17688 17655 17724 17726
= 17683 335
refl 17654
law 17729
subst 17728 16509 9 16529 17730
subst 17684 17685 17655 17727 17731
intro 17732
gen 17733
mp 17658 17682 17734
gen 17735
gen 17736
mp 75 17653 17737
intro 17738
= 221 15244
imp 65 17740
all 17741
= 5984 48
ind 65
= 17545 1
subst 17745 0 48 2534 17550
mp 17743 17744 17746
= 16305 1
= 17577 1
+ 64 5
= 1 8082
spec 62 1 1523
spec 61 5 17752
refl 15244
law 17754
subst 17751 15244 17750 17753 17755
= 17577 42
refl 17575
law 17758
subst 17757 59 64 1523 17759
subst 17749 17750 15244 17756 17760
subst 17748 17575 15244 17761 17582
intro 17762
gen 17763
mp 17742 17747 17764
gen 17765
mp 67 17739 17766
intro 17767
* 6 193
+ 221 193
= 17769 17770
imp 61 17771
all 17772
+ 5984 0
= 15367 17774
ind 61
= 15371 1
+ 17545 0
= 1 17778
add0 5984
law 17780
refl 17774
law 17782
subst 17779 17774 5984 17781 17783
subst 1613 5984 17774 17784 17553
subst 17777 0 17774 17785 15375
mp 17775 17776 17786
* 168 6
= 17788 1
+ 278 168
= 17790 1
+ 60 6
+ 69 5
+ 17793 168
= 17794 1
+ 60 5
s 17796
+ 17793 17
s 17798
= 17799 1
+ 17575 1
s 17801
+ 17577 5
s 17803
= 17804 1
+ 17575 193
+ 17577 6
= 17807 16758
refl 17806
law 17809
subst 17808 17575 221 17585 17810
= 1 17807
addS 17575 1
law 17813
subst 17812 17806 17802 17814 17810
subst 17805 17806 17770 17811 17815
= 17799 193
+ 17793 1
+ 17590 5
= 17818 17819
+ 523 1
+ 17700 5
= 17821 17822
all 17823
spec 29 59 1523
spec 17824 1 17825
spec 17820 5 17826
refl 17797
law 17828
subst 17817 17796 17801 17827 17829
subst 17800 17802 17770 17816 17830
addS 60 5
law 17832
subst 17795 17797 17770 17831 17833
= 17790 16762
subst 17835 58 60 1523 15492
subst 17791 17792 17770 17834 17836
mulS 6 1
law 17838
subst 17789 15490 17770 17837 17839
intro 17840
gen 17841
mp 17773 17787 17842
gen 17843
mp 63 17768 17844
intro 17845
* 51 193
= 17847 193
imp 56 17848
all 17849
* 51 0
= 17851 0
ind 56
mul0 51
law 17854
mp 17852 17853 17855
* 51 6
= 17857 1
+ 55 51
+ 244 51
= 17860 1
+ 55 0
s 17862
+ 244 0
s 17864
= 17865 1
s 55
= 245 193
refl 17867
law 17869
subst 17868 55 1 1523 17870
= 17865 193
add0 55
law 17873
refl 17863
law 17875
subst 17872 17862 55 17874 17876
subst 17866 17867 193 17871 17877
addS 55 0
law 17879
subst 17861 17863 193 17878 17880
mulS 51 1
law 17882
subst 17858 17859 193 17881 17883
intro 17884
gen 17885
mp 17850 17856 17886
mp 57 17846 17887
intro 17888
= 11175 1
+ 5984 1
+ 17545 5
= 17892 1
= 17892 13
refl 17891
law 17895
subst 17894 5984 0 17550 17896
subst 17893 2 1 17521 17897
mulS 1 0
law 17899
subst 17890 17891 1 17898 17900
gen 17901
mp 54 17889 17902
intro 17903
* 0 193
= 17905 0
imp 49 17906
all 17907
* 0 0
= 17909 0
ind 49
mul0 0
law 17912
mp 17910 17911 17913
* 0 6
= 17915 1
+ 48 0
+ 2529 0
= 17918 1
add0 48
law 17920
subst 17919 48 0 1523 17921
mulS 0 1
law 17923
subst 17916 17917 0 17922 17924
intro 17925
gen 17926
mp 17908 17914 17927
mp 50 17904 17928
intro 17929
= 113 25
imp 17931 6670
= 128 8
imp 17933 16239
all 17934
spec 40 17 1523
spec 17935 5 17936
spec 17932 1 17937
= 135 1
= 16815 1
spec 14 5 13729
subst 17940 13 8 17941 1523
subst 17939 42 8 17942 16851
mp 36 17938 17943
intro 17944
gen 17945
gen 17946
gen 17947
mp 47 17930 17948
intro 17949
+ 17 193
= 17951 16509
imp 17952 37
imp 38 17953
all 17954
= 13703 13733
imp 17956 104
ind 38
subst 17501 13733 1 13737 1523
subst 6531 13703 1 17959 16774
intro 17960
mp 17957 17958 17961
= 16810 9
inj 25 8
law 17964
+ 112 6
= 17966 1
subst 17967 16509 9 16529 1523
= 1 17966
addS 17 1
law 17970
refl 17951
law 17972
subst 17969 17951 16810 17971 17973
subst 16813 17951 9 17968 17974
mp 17963 17965 17975
mp 36 1523 17976
intro 17977
intro 17978
gen 17979
mp 17955 17962 17980
gen 17981
gen 17982
mp 41 17950 17983
intro 17984
+ 112 18
= 17986 1
+ 17613 5
= 17988 1
+ 11133 1
+ 17 112
+ 17991 1
= 17992 11857
spec 11082 17 11083
spec 17993 1 17994
= 17988 13
spec 2392 5 2393
refl 19
law 17998
subst 17996 18 11133 17997 17999
subst 17989 17990 31 17995 18000
= 1 17988
+ 17613 1
= 18003 11856
spec 11881 5 11882
spec 18004 1 18005
subst 18002 19 20 18006 17999
subst 17987 19 31 18001 18007
gen 18008
gen 18009
gen 18010
mp 35 17985 18011
intro 18012
+ 17 13
+ 135 17
= 1 18015
spec 11881 1 11882
spec 11081 5 18017
refl 26
law 18019
subst 18016 26 18014 18018 18020
= 17986 113
refl 20
law 18023
subst 18022 8 13 11380 18024
subst 17987 18014 26 18021 18025
subst 17989 20 26 18026 18006
gen 18027
gen 18028
gen 18029
mp 30 18013 18030
intro 18031
+ 18 193
+ 17 16509
= 18033 18034
imp 21 18035
all 18036
+ 8 0
+ 5 13733
= 18038 18039
ind 21
+ 18 0
= 18042 1
= 18 25
= 1 13703
refl 13733
law 18046
subst 18045 13733 1 13737 18047
refl 8
law 18049
subst 18044 1 13733 18048 18050
add0 8
law 18052
subst 18043 8 18039 18051 18053
mp 18040 18041 18054
+ 17613 6
= 18056 1
s 19
s 17988
= 18059 1
s 20
s 17986
= 18062 1
+ 17 9
+ 112 16524
= 18065 113
refl 18064
law 18067
subst 18066 9 16509 16532 18068
= 1 18065
addS 17 8
law 18071
subst 18070 18064 18061 18072 18068
subst 18063 18064 18034 18069 18073
= 18059 193
refl 18058
law 18076
subst 18075 19 20 1523 18077
subst 18060 18061 18034 18074 18078
addS 18 1
law 18080
subst 18057 18058 18034 18079 18081
intro 18082
gen 18083
mp 18037 18055 18084
gen 18085
gen 18086
mp 24 18032 18087
intro 18088
= 16509 13675
imp 14 18090
all 18091
= 13733 2
ind 14
+ 0 5
= 1 18095
refl 2
law 18097
subst 18096 2 1 17521 18098
subst 17499 1 2 18099 13737
mp 18093 18094 18100
s 13
= 1 13678
spec 11 1 1523
spec 10 5 18104
subst 18103 13675 18102 18105 13749
= 16524 193
refl 9
law 18108
subst 18107 8 13 1523 18109
subst 16525 18102 13675 18106 18110
subst 16770 9 13675 18111 16529
intro 18112
gen 18113
mp 18092 18101 18114
gen 18115
mp 16 18089 18116
intro 18117
+ 6 193
s 16509
= 18119 18120
imp 10 18121
all 18122
+ 193 0
= 18124 13734
ind 10
+ 6 0
= 18127 1
subst 16711 1 13733 18048 16733
add0 193
law 18130
subst 18128 193 13734 18129 18131
mp 18125 18126 18132
+ 168 6
= 18134 1
s 7
s 13681
= 18137 1
s 9
s 16524
= 18140 193
refl 18139
law 18142
subst 18141 9 16509 16532 18143
= 18137 193
refl 18136
law 18146
subst 18145 7 9 1523 18147
subst 18138 18139 18120 18144 18148
addS 6 1
law 18150
subst 18135 18136 18120 18149 18151
intro 18152
gen 18153
mp 18123 18133 18154
gen 18155
mp 12 18118 18156
intro 18157
+ 0 193
= 18159 193
imp 3 18160
all 18161
+ 0 0
= 18163 0
ind 3
add0 0
law 18166
mp 18164 18165 18167
+ 0 6
= 18169 1
s 2
s 18095
= 18172 193
refl 18171
law 18174
subst 18173 2 1 1523 18175
addS 0 1
law 18177
subst 18170 18171 193 18176 18178
intro 18179
gen 18180
mp 18162 18168 18181
mp 4 18158 18182"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 2 result9
    (link Peanis.Theory.pa target part9.rest 1 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n1 = 0) → False) → ((((((∀ n6 : Nat, ((((Nat.succ (n0 * n1)) + n6) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = (n0 * n1)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = (n0 * n1)) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (n0 * n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 * n1)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (n0 * n1)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n2) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n0 * n1)) → False)) → False) → (((Nat.succ 0) + n3) = (n0 * n1))) → ((((∀ n6 : Nat, ((((n0 * n1) + n6) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → (((Nat.succ 0) + n4) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n4) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n4 + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n4 + n6) = n3) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n3) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n4) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (n0 * n5))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n1 = 0) → False) → ((((∃ n6 : Nat, (((Nat.succ (n0 * n1)) + n6) = n1)) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (n0 * n1))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = (n0 * n1)) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (n0 * n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 * n1)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (n0 * n1)) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n2) = n7))))))))))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n0 * n1))) → (((Nat.succ 0) + n3) = (n0 * n1))) ∧ ((∃ n6 : Nat, (((n0 * n1) + n6) = (Nat.succ 0))) → (n3 = 0))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → (((Nat.succ 0) + n4) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n4 = 0))) → ((((∃ n6 : Nat, (((Nat.succ n3) + n6) = n4)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n4 + n6) = n3)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n4 + n6) = n3) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n3)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n4) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) → (n2 = (n0 * n5))))))))))))) :=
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
