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
  peanis_table% "v n5
s 0
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
z
= 10 11
imp 9 12
+ 4 2
= 14 0
imp 15 6
all 16
imp 17 6
v n7
v n3
+ 19 20
v n8
= 21 22
s 11
s 24
+ 25 2
v n1
* 24 27
s 28
= 26 29
imp 30 6
all 31
imp 32 6
* 2 29
+ 34 24
= 10 35
imp 36 6
all 37
imp 38 6
imp 39 6
imp 33 40
imp 41 6
s 10
+ 43 2
v n13
= 44 45
imp 46 6
all 47
imp 48 6
s 27
+ 50 2
* 43 20
s 52
= 51 53
imp 54 6
all 55
imp 56 6
* 2 53
+ 58 27
= 4 59
imp 60 6
all 61
imp 62 6
imp 63 6
imp 57 64
imp 65 6
* 43 27
s 67
+ 68 2
s 43
* 70 20
s 71
= 69 72
imp 73 6
all 74
imp 75 6
* 2 72
+ 77 67
= 4 78
imp 79 6
all 80
imp 81 6
imp 82 6
imp 76 83
imp 84 6
imp 66 85
imp 49 86
all 87
all 88
v n11
s 90
* 91 27
s 92
= 3 93
imp 94 6
all 95
imp 96 6
* 2 93
+ 98 0
= 10 99
imp 100 6
all 101
imp 102 6
imp 103 6
imp 97 104
imp 105 6
imp 106 6
imp 89 107
imp 108 6
imp 109 6
imp 42 110
imp 111 6
imp 112 6
all 113
imp 114 6
imp 115 6
all 116
imp 117 6
v n12
= 44 119
imp 120 6
all 121
imp 122 6
imp 123 86
all 124
all 125
s 4
+ 127 2
v n10
s 129
* 130 27
s 131
= 128 132
imp 133 6
all 134
imp 135 6
* 2 132
+ 137 4
= 10 138
imp 139 6
all 140
imp 141 6
imp 142 6
imp 136 143
imp 144 6
imp 145 6
imp 126 146
imp 147 6
imp 148 6
imp 42 149
imp 150 6
imp 151 6
all 152
imp 153 6
imp 154 6
all 155
imp 156 6
= 44 22
imp 158 6
all 159
imp 160 6
imp 161 86
all 162
all 163
s 20
+ 165 2
v n6
s 167
* 168 27
s 169
= 166 170
imp 171 6
all 172
imp 173 6
* 2 170
+ 175 20
= 10 176
imp 177 6
all 178
imp 179 6
imp 180 6
imp 174 181
imp 182 6
imp 183 6
imp 164 184
imp 185 6
imp 186 6
imp 42 187
imp 188 6
imp 189 6
all 190
imp 191 6
imp 192 6
all 193
imp 194 6
* 27 2
* 196 167
= 197 10
imp 198 6
imp 195 199
imp 200 6
imp 201 6
imp 157 202
imp 203 6
imp 204 6
imp 118 205
imp 206 6
imp 207 6
imp 23 208
imp 209 6
imp 210 6
all 211
imp 212 6
imp 213 6
all 214
imp 215 6
imp 216 6
all 217
imp 218 6
imp 219 6
all 220
imp 221 6
imp 18 222
imp 223 6
imp 13 224
imp 225 6
= 3 127
imp 227 6
all 228
imp 229 6
= 27 11
imp 230 231
= 128 0
imp 233 6
all 234
imp 235 6
s 19
+ 237 20
= 238 22
s 119
= 44 240
imp 241 6
all 242
imp 243 6
imp 244 86
all 245
all 246
s 130
* 248 27
s 249
= 128 250
imp 251 6
all 252
imp 253 6
* 2 250
+ 255 4
= 10 256
imp 257 6
all 258
imp 259 6
imp 260 6
imp 254 261
imp 262 6
imp 263 6
imp 247 264
imp 265 6
imp 266 6
imp 42 267
imp 268 6
imp 269 6
all 270
imp 271 6
imp 272 6
all 273
imp 274 6
* 196 0
= 276 10
imp 277 6
imp 195 278
imp 279 6
imp 280 6
imp 275 281
imp 282 6
imp 283 6
imp 118 284
imp 285 6
imp 286 6
imp 239 287
imp 288 6
imp 289 6
all 290
imp 291 6
imp 292 6
all 293
imp 294 6
imp 295 6
all 296
imp 297 6
imp 298 6
all 299
imp 300 6
imp 236 301
imp 302 6
imp 232 303
imp 304 6
+ 20 2
= 306 4
imp 18 307
+ 0 2
= 309 4
imp 310 6
all 311
imp 312 6
= 2 11
imp 313 314
imp 315 6
imp 308 316
imp 317 6
* 27 165
* 10 2
= 319 320
imp 318 321
imp 305 322
imp 226 323
all 324
all 325
all 326
all 327
all 328"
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
imp 1251 1176
imp 1146 1519
imp 1249 1520
imp 1214 1521
imp 1178 1522
all 1523
all 1524
all 1525
all 1526
all 1527
all 1528
all 1529
+ 380 17
= 1531 127
= 1046 127
imp 1533 89
all 1534
imp 1535 89
imp 1536 1306
= 128 446
imp 1538 89
all 1539
imp 1540 89
+ 597 112
= 1542 765
= 169 1047
imp 1544 89
all 1545
imp 1546 89
imp 1547 297
all 1548
all 1549
* 1450 5
s 1551
= 1046 1552
imp 1553 89
all 1554
imp 1555 89
* 1 1552
+ 1557 446
= 17 1558
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
imp 1556 1563
imp 1564 89
imp 1565 89
imp 1550 1566
imp 1567 89
imp 1568 89
imp 258 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
= 637 1323
imp 1578 89
all 1579
imp 1580 89
+ 1328 127
= 17 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
imp 1581 1587
imp 1588 89
imp 1589 89
imp 1320 1590
imp 1591 89
imp 1592 89
imp 258 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1601 1378
imp 1602 89
imp 1603 89
imp 1577 1604
imp 1605 89
imp 1606 89
imp 1543 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1541 1621
imp 1622 89
imp 1537 1623
imp 1624 89
= 1046 636
imp 1626 89
all 1627
imp 1628 89
imp 1629 191
= 637 446
imp 1631 89
all 1632
imp 1633 89
+ 1022 112
= 1635 765
= 637 1424
imp 1637 89
all 1638
imp 1639 89
+ 1429 127
= 17 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1640 1646
imp 1647 89
imp 1648 89
imp 1421 1649
imp 1650 89
imp 1651 89
imp 258 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1660 1272
imp 1661 89
imp 1662 89
imp 1577 1663
imp 1664 89
imp 1665 89
imp 1636 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1634 1680
imp 1681 89
imp 1630 1682
imp 1683 89
s 638
+ 1685 1
= 1686 636
imp 1687 89
all 1688
imp 1689 89
imp 1690 216
= 1635 1222
= 169 1048
imp 1693 89
all 1694
imp 1695 89
imp 1696 297
all 1697
all 1698
s 1450
* 1700 5
s 1701
= 1046 1702
imp 1703 89
all 1704
imp 1705 89
* 1 1702
+ 1707 446
= 17 1708
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
imp 1706 1713
imp 1714 89
imp 1715 89
imp 1699 1716
imp 1717 89
imp 1718 89
imp 258 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
+ 446 127
* 59 1728
= 1729 17
imp 1730 89
imp 1146 1731
imp 1732 89
imp 1733 89
imp 1660 1734
imp 1735 89
imp 1736 89
imp 1727 1737
imp 1738 89
imp 1739 89
imp 1692 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 642 1754
imp 1755 89
imp 1691 1756
imp 1757 89
imp 1684 1758
imp 1625 1759
imp 1532 1760
all 1761
all 1762
all 1763
all 1764
all 1765
imp 1305 191
imp 1372 1272
imp 1768 89
imp 1769 89
imp 1348 1770
imp 1771 89
imp 1772 89
imp 1313 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1311 1787
imp 1788 89
imp 1767 1789
imp 1790 89
imp 1791 104
imp 1402 1792
all 1793
all 1794
all 1795
all 1796
= 51 0
imp 180 1798
+ 127 112
= 1800 127
= 169 798
imp 1802 89
all 1803
imp 1804 89
imp 1805 297
all 1806
all 1807
* 1022 5
s 1809
= 1046 1810
imp 1811 89
all 1812
imp 1813 89
* 1 1810
+ 1815 446
= 17 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 1814 1821
imp 1822 89
imp 1823 89
imp 1808 1824
imp 1825 89
imp 1826 89
imp 258 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
= 637 1810
imp 1836 89
all 1837
imp 1838 89
+ 1815 127
= 17 1840
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
imp 1839 1845
imp 1846 89
imp 1847 89
imp 1808 1848
imp 1849 89
imp 1850 89
imp 258 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
* 59 51
= 1860 17
imp 1861 89
imp 1146 1862
imp 1863 89
imp 1864 89
imp 1859 1865
imp 1866 89
imp 1867 89
imp 1835 1868
imp 1869 89
imp 1870 89
imp 1801 1871
imp 1872 89
imp 1873 89
all 1874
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
imp 92 1885
imp 1886 89
imp 1799 1887
imp 1888 89
all 1889
= 0 0
imp 186 1891
= 1800 446
= 1046 1224
imp 1894 89
all 1895
imp 1896 89
+ 1229 446
= 17 1898
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1897 1903
imp 1904 89
imp 1905 89
imp 1221 1906
imp 1907 89
imp 1908 89
imp 258 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
* 59 0
= 1918 17
imp 1919 89
imp 1146 1920
imp 1921 89
imp 1922 89
imp 1859 1923
imp 1924 89
imp 1925 89
imp 1917 1926
imp 1927 89
imp 1928 89
imp 1893 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 204 1943
imp 1944 89
imp 1892 1945
imp 1946 89
imp 186 1947
all 1948
all 1949
= 637 380
imp 1951 89
all 1952
imp 1953 89
imp 1954 191
= 740 127
imp 1956 89
all 1957
imp 1958 89
= 1413 597
imp 1348 1488
imp 1961 89
imp 1962 89
imp 1960 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1959 1977
imp 1978 89
imp 1955 1979
imp 1980 89
imp 1407 216
imp 1485 1734
imp 1983 89
imp 1984 89
imp 1449 1985
imp 1986 89
imp 1987 89
imp 1414 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 1412 2002
imp 2003 89
imp 1982 2004
imp 2005 89
imp 1981 2006
imp 1402 2007
all 2008
all 2009
all 2010
all 2011
imp 1536 89
* 5 380
= 2014 70
hyp
* 17 380
+ 2014 2017
+ 70 2017
= 2018 2019
* 17 636
+ 2021 1
+ 148 1
= 2022 2023
= 2021 148
imp 2024 2025
* 112 638
+ 2027 1
= 2028 8
= 2027 5
imp 2029 2030
all 2031
spec 40 2014 2016
spec 2032 70 2033
spec 2026 2017 2034
* 112 636
+ 2021 2036
= 2037 1
* 18 380
+ 112 17
* 2040 636
= 2041 1
* 636 17
* 193 112
+ 148 2036
= 2044 2045
= 1 446
+ 127 5
= 1 2048
imp 1541 1308
+ 446 1
= 2051 127
imp 2052 89
all 2053
imp 2054 89
imp 2055 191
imp 2056 89
imp 2050 2057
mp 2050 2016 2016
intro 2059
intro 2060
mp 2058 2016 2061
intro 2062
dne 2063
+ 848 1
= 2065 5
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
= 8 590
imp 2071 89
all 2072
imp 2073 89
imp 2070 2074
spec 240 127 2016
spec 2075 112 2076
mp 2013 2077 2016
mp 1541 2064 2078
refl 113
law 2080
subst 2049 113 127 2079 2081
refl 127
law 2083
subst 2047 127 113 2082 2084
s 2048
* 2086 112
= 2087 1
* 1 17
* 17 112
+ 17 2090
+ 2089 2091
= 1 2045
= 2045 1
+ 2089 2017
* 5 112
+ 2096 2036
+ 2096 1
= 2097 2098
= 2036 1
+ 51 112
* 17 2101
+ 51 127
* 112 2103
= 2104 1
* 17 51
+ 2106 2090
* 112 51
* 112 127
+ 2108 2109
+ 1 2109
= 2110 2111
spec 53 17 2016
refl 2107
law 2114
subst 2112 2106 17 2113 2115
* 112 313
+ 2108 335
= 2117 2118
* 127 8
* 127 5
* 127 1
+ 2121 2122
= 2120 2123
all 2124
spec 74 17 2016
spec 2125 51 2126
spec 2119 112 2127
subst 2105 2107 2091 2116 2128
= 2036 335
= 636 1
+ 112 51
+ 1 127
= 128 2133
spec 15 112 2016
spec 2134 51 2135
+ 127 51
= 1 2137
= 2137 1
+ 112 0
s 2140
+ 127 0
s 2142
= 2143 193
add0 112
law 2145
refl 2141
law 2147
subst 2144 2140 112 2146 2148
addS 112 0
law 2150
subst 2139 2141 380 2149 2151
refl 2132
law 2153
subst 2138 2132 380 2152 2154
subst 2131 2132 2101 2136 2155
refl 2017
law 2157
subst 2130 380 2101 2156 2158
subst 2100 2102 2091 2129 2159
refl 2095
law 2161
subst 2099 2017 2091 2160 2162
+ 1 2036
= 2045 2164
* 1 112
= 335 2166
spec 66 17 2016
spec 2167 1 2168
refl 2019
law 2170
subst 2165 70 2089 2169 2171
subst 2094 2095 2092 2163 2172
subst 2093 2019 2092 2173 2171
+ 1 112
+ 51 2175
* 2176 17
+ 5 127
+ 51 2178
* 2179 112
= 2180 1
+ 2089 2090
+ 17 2182
+ 112 2098
+ 2096 113
= 2184 2185
+ 127 8
+ 5 128
= 2187 2188
all 2189
spec 34 17 2016
spec 2190 2089 2191
spec 2186 2090 2192
* 51 17
* 2175 17
+ 2194 2195
* 51 112
* 2178 112
+ 2197 2198
= 2199 1
+ 17 2195
+ 112 2198
= 2202 113
= 2198 1
+ 2089 430
* 127 112
+ 2096 2206
= 2207 2098
* 1 127
= 2122 2209
spec 66 112 2016
spec 2210 17 2211
refl 2205
law 2213
subst 2208 430 2090 2212 2214
* 2178 1
+ 59 2122
= 2216 2217
spec 80 1 2016
spec 79 112 2219
spec 2218 17 2220
subst 2204 2205 2182 2215 2221
refl 2201
law 2223
subst 2203 2195 2182 2222 2224
+ 1 2198
= 2199 2226
spec 56 17 2016
refl 2196
law 2229
subst 2227 2194 17 2228 2230
subst 2200 2201 2183 2225 2231
* 2179 1
+ 55 2216
= 2233 2234
+ 51 5
* 2236 1
+ 55 59
= 2237 2238
all 2239
spec 80 51 2016
spec 2240 2175 2241
spec 2235 17 2242
subst 2181 2196 2183 2232 2243
subst 2181 2183 2092 2193 2244
= 2087 2166
s 113
= 2086 1
+ 2175 51
+ 2178 51
= 2250 1
+ 1 2101
+ 5 313
+ 51 8
= 2253 2254
spec 34 1 2016
spec 33 51 2256
spec 2255 112 2257
+ 1 2132
+ 5 2137
= 2260 8
refl 2259
law 2262
subst 2261 2132 2101 2136 2263
+ 2178 1
= 2265 2188
spec 23 1 2016
spec 22 112 2267
spec 2266 51 2268
subst 2251 2259 2252 2264 2269
subst 2251 2252 2176 2258 2270
s 2175
= 1 2250
+ 2175 0
s 2274
+ 2178 0
s 2276
= 2277 193
add0 2175
law 2279
refl 2275
law 2281
subst 2278 2274 2175 2280 2282
addS 2175 0
law 2284
subst 2251 2275 2272 2283 2285
refl 2249
law 2287
subst 2273 2249 2272 2286 2288
= 2086 193
spec 2134 1 2135
refl 2247
law 2292
subst 2290 113 2175 2291 2293
subst 2248 2272 2249 2289 2294
subst 2248 2249 2176 2271 2295
* 2247 17
refl 2297
law 2298
subst 2246 2247 2176 2296 2299
subst 2088 2177 2092 2245 2300
subst 2088 2092 2019 2174 2301
subst 2046 113 127 2085 2302
* 638 112
= 1 2304
= 18 0
imp 1690 2306
+ 590 446
* 59 2308
= 2309 17
imp 2310 89
imp 1146 2311
imp 2312 89
imp 2313 89
imp 1660 2314
imp 2315 89
imp 2316 89
imp 1727 2317
imp 2318 89
imp 2319 89
imp 1692 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 642 2334
imp 2335 89
imp 2307 2336
imp 2337 89
= 17 0
imp 1536 2339
* 59 590
= 2341 17
imp 2342 89
imp 1146 2343
imp 2344 89
imp 2345 89
imp 1601 2346
imp 2347 89
imp 2348 89
imp 1577 2349
imp 2350 89
imp 2351 89
imp 1543 2352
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
imp 1541 2366
imp 2367 89
imp 2340 2368
imp 2369 89
= 2065 446
imp 2371 89
all 2372
imp 2373 89
= 112 0
imp 2374 2375
= 2051 590
imp 2377 89
all 2378
imp 2379 89
+ 765 112
= 2381 798
= 1046 1087
imp 2383 89
all 2384
imp 2385 89
+ 1092 446
= 17 2387
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 2386 2392
imp 2393 89
imp 2394 89
imp 1083 2395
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
= 637 1552
imp 2407 89
all 2408
imp 2409 89
+ 1557 127
= 17 2411
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
imp 2410 2416
imp 2417 89
imp 2418 89
imp 1550 2419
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
* 59 597
= 2431 17
imp 2432 89
imp 1146 2433
imp 2434 89
imp 2435 89
imp 2430 2436
imp 2437 89
imp 2438 89
imp 2406 2439
imp 2440 89
imp 2441 89
imp 2382 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2380 2456
imp 2457 89
imp 2376 2458
imp 2459 89
s 848
+ 2461 1
= 2462 638
imp 2463 89
all 2464
imp 2465 89
imp 2466 191
= 1046 848
imp 2468 89
all 2469
imp 2470 89
+ 1222 112
= 2472 1187
s 1076
= 169 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 297
all 2479
all 2480
s 1085
* 2482 5
s 2483
= 1046 2484
imp 2485 89
all 2486
imp 2487 89
* 1 2484
+ 2489 446
= 17 2490
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
imp 2488 2495
imp 2496 89
imp 2497 89
imp 2481 2498
imp 2499 89
imp 2500 89
imp 258 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
= 637 1702
imp 2510 89
all 2511
imp 2512 89
+ 1707 127
= 17 2514
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
imp 2513 2519
imp 2520 89
imp 2521 89
imp 1699 2522
imp 2523 89
imp 2524 89
imp 258 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 1272
imp 2534 89
imp 2535 89
imp 2509 2536
imp 2537 89
imp 2538 89
imp 2473 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2471 2553
imp 2554 89
imp 2467 2555
imp 2556 89
* 1 636
= 2304 2558
imp 2557 2559
imp 2460 2560
imp 1027 1306
imp 1112 1378
imp 2563 89
imp 2564 89
imp 1075 2565
imp 2566 89
imp 2567 89
imp 1037 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
imp 1034 2582
imp 2583 89
imp 2562 2584
imp 2585 89
s 1022
+ 2587 1
= 2588 848
imp 2589 89
all 2590
imp 2591 89
imp 2592 191
= 2065 1022
imp 2594 89
all 2595
imp 2596 89
+ 1187 112
= 2598 1321
s 1038
= 169 2600
imp 2601 89
all 2602
imp 2603 89
imp 2604 297
all 2605
all 2606
s 1048
* 2608 5
s 2609
= 1046 2610
imp 2611 89
all 2612
imp 2613 89
* 1 2610
+ 2615 446
= 17 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 2614 2621
imp 2622 89
imp 2623 89
imp 2607 2624
imp 2625 89
imp 2626 89
imp 258 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
= 637 2484
imp 2636 89
all 2637
imp 2638 89
+ 2489 127
= 17 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 2639 2645
imp 2646 89
imp 2647 89
imp 2481 2648
imp 2649 89
imp 2650 89
imp 258 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 1272
imp 2660 89
imp 2661 89
imp 2635 2662
imp 2663 89
imp 2664 89
imp 2599 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2597 2679
imp 2680 89
imp 2593 2681
imp 2682 89
* 1 638
= 1120 2684
imp 2683 2685
imp 2586 2686
all 2687
+ 1222 1
= 2689 112
imp 2690 89
all 2691
imp 2692 89
imp 2693 1306
= 113 765
imp 2695 89
all 2696
imp 2697 89
= 1312 1179
v n16
= 169 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 297
all 2705
all 2706
* 2474 5
s 2708
= 1046 2709
imp 2710 89
all 2711
imp 2712 89
* 1 2709
+ 2714 446
= 17 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 2713 2720
imp 2721 89
imp 2722 89
imp 2707 2723
imp 2724 89
imp 2725 89
imp 258 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 1381
imp 2735 89
imp 2736 89
imp 2699 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2698 2751
imp 2752 89
imp 2694 2753
imp 2754 89
s 1222
+ 2756 1
= 2757 380
imp 2758 89
all 2759
imp 2760 89
imp 2761 191
= 740 1222
imp 2763 89
all 2764
imp 2765 89
= 1413 1450
s 2700
= 169 2768
imp 2769 89
all 2770
imp 2771 89
imp 2772 297
all 2773
all 2774
s 2474
* 2776 5
s 2777
= 1046 2778
imp 2779 89
all 2780
imp 2781 89
* 1 2778
+ 2783 446
= 17 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2782 2789
imp 2790 89
imp 2791 89
imp 2775 2792
imp 2793 89
imp 2794 89
imp 258 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 1488
imp 2804 89
imp 2805 89
imp 2767 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2766 2820
imp 2821 89
imp 2762 2822
imp 2823 89
= 1809 1511
imp 2824 2825
imp 2755 2826
all 2827
all 2828
spec 1517 127 2016
spec 2829 112 2830
spec 2688 17 2831
spec 2561 18 2832
mp 2370 2833 2016
imp 1629 1306
imp 1660 1378
imp 2836 89
imp 2837 89
imp 1577 2838
imp 2839 89
imp 2840 89
imp 1636 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 1634 2855
imp 2856 89
imp 2835 2857
imp 2858 89
= 2065 638
imp 2860 89
all 2861
imp 2862 89
imp 2863 191
= 1046 590
imp 2865 89
all 2866
imp 2867 89
= 2472 798
imp 2406 2536
imp 2870 89
imp 2871 89
imp 2869 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2868 2886
imp 2887 89
imp 2864 2888
imp 2889 89
= 113 0
imp 2466 2891
+ 597 127
* 59 2893
= 2894 17
imp 2895 89
imp 1146 2896
imp 2897 89
imp 2898 89
imp 2533 2899
imp 2900 89
imp 2901 89
imp 2509 2902
imp 2903 89
imp 2904 89
imp 2473 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2471 2919
imp 2920 89
imp 2892 2921
imp 2922 89
imp 2890 2923
imp 2460 2924
= 1023 848
imp 2926 89
all 2927
imp 2928 89
imp 2929 191
= 2065 597
imp 2931 89
all 2932
imp 2933 89
= 2598 1036
imp 1075 2662
imp 2936 89
imp 2937 89
imp 2935 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2934 2952
imp 2953 89
imp 2930 2954
imp 2955 89
imp 2592 216
imp 2659 1734
imp 2958 89
imp 2959 89
imp 2635 2960
imp 2961 89
imp 2962 89
imp 2599 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2597 2977
imp 2978 89
imp 2957 2979
imp 2980 89
imp 2956 2981
imp 2586 2982
all 2983
= 2689 380
imp 2985 89
all 2986
imp 2987 89
imp 2988 191
= 740 765
imp 2990 89
all 2991
imp 2992 89
= 1413 1179
imp 2734 1488
imp 2995 89
imp 2996 89
imp 2994 2997
imp 2998 89
imp 2999 89
all 3000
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
imp 2993 3011
imp 3012 89
imp 2989 3013
imp 3014 89
imp 2761 216
imp 2803 1985
imp 3017 89
imp 3018 89
imp 2767 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 2766 3033
imp 3034 89
imp 3016 3035
imp 3036 89
imp 3015 3037
imp 2755 3038
all 3039
all 3040
spec 2011 127 2016
spec 3041 112 3042
spec 2984 17 3043
spec 2925 5 3044
mp 2370 3045 2016
mp 2859 3046 2016
mp 2338 2834 3047
refl 2043
law 3049
subst 2305 2043 2039 3048 3050
subst 2042 2043 2019 2303 3051
+ 2096 2091
+ 5 3053
= 1 2041
+ 5 17
* 3056 2101
+ 17 112
* 3058 2103
= 3059 1
+ 5 2096
+ 3061 2091
* 17 127
+ 17 3063
+ 3064 1
+ 3063 1
+ 17 3066
= 3065 3067
+ 112 8
= 159 3069
all 3070
spec 23 5 2016
spec 3071 2096 3072
spec 3068 2091 3073
* 5 2101
+ 3075 2102
* 17 2103
+ 3077 2104
= 3078 1
+ 3061 2102
+ 3064 2104
= 3081 3065
refl 3080
law 3083
subst 3082 2102 2091 2129 3084
+ 1 2104
= 3078 3086
= 3077 1
* 5 51
+ 3089 2096
+ 2106 3063
+ 1 3063
= 3091 3092
spec 53 5 2016
refl 3090
law 3095
subst 3093 3089 5 3094 3096
* 17 313
+ 2106 70
= 3098 3099
* 112 8
+ 148 335
= 3101 3102
all 3103
spec 74 5 2016
spec 3104 51 3105
spec 3100 112 3106
subst 3088 3090 3061 3097 3107
refl 3076
law 3109
subst 3087 3075 3061 3108 3110
subst 3079 3080 3062 3085 3111
* 3058 1
+ 70 335
= 3113 3114
* 135 1
+ 335 59
= 3116 3117
all 3118
spec 80 5 2016
spec 3119 17 3120
spec 3115 2101 3121
subst 3060 3076 3062 3112 3122
subst 3060 3062 3054 3074 3123
* 3056 380
* 3058 636
= 3126 3113
refl 3125
law 3128
subst 3127 380 2101 2156 3129
= 2041 2558
= 113 2175
spec 15 17 2016
spec 3132 5 3133
refl 2039
law 3135
subst 3131 18 3056 3134 3136
subst 2042 3125 3057 3130 3137
subst 2042 3057 3054 3124 3138
subst 3055 2039 3054 3139 3136
+ 3061 2017
+ 3064 2036
= 3142 3065
refl 3141
law 3144
subst 3143 2017 2091 2160 3145
= 2037 2164
= 2021 1
= 2021 70
refl 2014
law 3150
subst 3149 380 2101 2156 3151
subst 3148 3075 3061 3108 3152
refl 2018
law 3154
subst 3147 2014 3061 3153 3155
subst 2038 3141 3062 3146 3156
subst 2038 3062 3054 3074 3157
subst 2038 3054 2039 3140 3158
subst 2038 2039 2019 3052 3159
mp 2020 2035 3160
mp 2015 2016 3161
intro 3162
= 2021 64
= 1 112
imp 2374 191
imp 2430 1272
imp 3167 89
imp 3168 89
imp 2406 3169
imp 3170 89
imp 3171 89
imp 2382 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 2380 3186
imp 3187 89
imp 3166 3188
imp 3189 89
imp 3190 191
imp 2374 3191
= 1023 17
imp 3193 89
all 3194
imp 3195 89
imp 3196 191
= 25 597
imp 3198 89
all 3199
imp 3200 89
= 1177 1036
imp 1075 1275
imp 3203 89
imp 3204 89
imp 3202 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3201 3219
imp 3220 89
imp 3197 3221
imp 3222 89
imp 3223 191
imp 3196 3224
all 3225
spec 1300 127 2016
spec 3226 112 3227
spec 3192 17 3228
mp 1536 3229 2016
mp 2370 3230 2016
refl 17
law 3232
subst 3165 17 0 3231 3233
* 0 5
= 2558 3235
= 1 17
imp 2890 191
imp 2863 3238
spec 3226 380 3227
spec 3239 5 3240
= 128 636
imp 3242 89
all 3243
imp 3244 89
= 2051 5
imp 3246 89
all 3247
imp 3248 89
imp 3249 2069
imp 2374 3250
= 1023 5
imp 3252 89
all 3253
imp 3254 89
imp 108 3255
imp 3196 3256
all 3257
spec 125 636 2016
spec 3258 112 3259
spec 3251 380 3260
mp 1536 3261 2016
spec 102 112 2016
mp 3245 3262 3263
mp 1629 3241 3264
mp 2859 3265 2016
refl 5
law 3267
subst 3237 5 0 3266 3268
* 0 636
= 3270 1
= 1 3235
spec 49 1 2016
refl 48
law 3274
subst 3272 48 0 3273 3275
* 0 2101
spec 49 2101 2016
= 3270 48
* 0 380
refl 3280
law 3281
subst 3279 380 2101 2156 3282
subst 3271 3277 0 3278 3283
subst 3271 0 48 3276 3284
subst 3236 0 5 3269 3285
subst 3164 0 17 3234 3286
mp 2015 2016 3287
intro 3288
mp 2013 3163 3289
intro 3290
dne 3291
intro 3292
intro 3293
intro 3294
gen 3295
gen 3296
gen 3297
gen 3298
gen 3299
intro 3300
imp 1305 89
= 112 17
imp 3303 89
= 17 112
imp 3305 89
= 112 1
imp 3307 89
= 637 5
imp 3309 89
all 3310
imp 3311 89
imp 3308 3312
imp 710 3313
spec 210 17 2016
spec 3314 112 3315
= 1046 5
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
= 8 446
imp 3322 89
all 3323
imp 3324 89
imp 3321 3325
spec 240 112 2016
spec 3326 17 3327
mp 3302 3328 2016
mp 1311 3316 3329
subst 3165 17 112 2016 3233
mp 3303 2016 3331
intro 3332
mp 3306 3330 3333
+ 636 5
= 3335 446
imp 3336 2925
+ 638 17
= 3338 590
imp 3339 2983
all 3340
+ 848 17
= 3342 597
= 2689 597
imp 3344 89
all 3345
imp 3346 89
imp 3347 1306
+ 597 1
= 3349 765
imp 3350 89
all 3351
imp 3352 89
+ 1036 112
= 3354 1179
= 637 1050
imp 3356 89
all 3357
imp 3358 89
+ 1055 127
= 17 3360
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
imp 3359 3365
imp 3366 89
imp 3367 89
imp 1045 3368
imp 3369 89
imp 3370 89
imp 258 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 3379 1378
imp 3380 89
imp 3381 89
imp 2734 3382
imp 3383 89
imp 3384 89
imp 3355 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3353 3399
imp 3400 89
imp 3348 3401
imp 3402 89
= 2689 1022
imp 3404 89
all 3405
imp 3406 89
imp 3407 191
= 1023 765
imp 3409 89
all 3410
imp 3411 89
+ 1321 112
= 3413 1179
= 637 2610
imp 3415 89
all 3416
imp 3417 89
+ 2615 127
= 17 3419
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
imp 3418 3424
imp 3425 89
imp 3426 89
imp 2607 3427
imp 3428 89
imp 3429 89
imp 258 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 1272
imp 3439 89
imp 3440 89
imp 2734 3441
imp 3442 89
imp 3443 89
imp 3414 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3412 3458
imp 3459 89
imp 3408 3460
imp 3461 89
= 2757 1022
imp 3463 89
all 3464
imp 3465 89
imp 3466 216
= 1023 1222
imp 3468 89
all 3469
imp 3470 89
= 3413 1450
imp 3438 1734
imp 3473 89
imp 3474 89
imp 2803 3475
imp 3476 89
imp 3477 89
imp 3472 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3471 3492
imp 3493 89
imp 3467 3494
imp 3495 89
imp 3462 3496
imp 3403 3497
imp 3343 3498
all 3499
all 3500
= 1531 765
+ 1187 1
= 3503 127
imp 3504 89
all 3505
imp 3506 89
imp 3507 1306
= 128 798
imp 3509 89
all 3510
imp 3511 89
= 1542 1084
v n17
= 169 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 297
all 3519
all 3520
* 2600 5
s 3522
= 1046 3523
imp 3524 89
all 3525
imp 3526 89
* 1 3523
+ 3528 446
= 17 3529
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 3527 3534
imp 3535 89
imp 3536 89
imp 3521 3537
imp 3538 89
imp 3539 89
imp 258 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 1604
imp 3549 89
imp 3550 89
imp 3513 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3512 3565
imp 3566 89
imp 3508 3567
imp 3568 89
= 3503 636
imp 3570 89
all 3571
imp 3572 89
imp 3573 191
= 637 798
imp 3575 89
all 3576
imp 3577 89
= 1635 1084
imp 3548 1663
imp 3580 89
imp 3581 89
imp 3579 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3578 3596
imp 3597 89
imp 3574 3598
imp 3599 89
+ 1458 1
= 3601 636
imp 3602 89
all 3603
imp 3604 89
imp 3605 216
= 637 1187
imp 3607 89
all 3608
imp 3609 89
= 1635 1085
s 3514
= 169 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 297
all 3617
all 3618
s 2600
* 3620 5
s 3621
= 1046 3622
imp 3623 89
all 3624
imp 3625 89
* 1 3622
+ 3627 446
= 17 3628
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
imp 3626 3633
imp 3634 89
imp 3635 89
imp 3619 3636
imp 3637 89
imp 3638 89
imp 258 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 1737
imp 3648 89
imp 3649 89
imp 3611 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3610 3664
imp 3665 89
imp 3606 3666
imp 3667 89
imp 3600 3668
imp 3569 3669
imp 3502 3670
all 3671
all 3672
all 3673
spec 1765 127 2016
spec 3674 112 3675
spec 3501 1 3676
spec 3341 17 3677
spec 3337 5 3678
mp 1956 3679 2016
mp 2370 3680 2016
mp 2859 3681 2016
mp 2338 2016 3682
intro 3683
gen 3684
mp 1958 3334 3685
intro 3686
dne 3687
mp 2006 2016 3688
intro 3689
imp 1690 191
imp 1727 1663
imp 3692 89
imp 3693 89
imp 1692 3694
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
imp 3705 89
all 3706
imp 3707 89
imp 642 3708
imp 3709 89
imp 3691 3710
imp 3711 89
= 1 18
= 13 51
= 740 112
imp 3715 89
all 3716
imp 3717 89
imp 3718 1798
= 113 112
imp 3720 89
all 3721
imp 3722 89
= 1312 590
imp 1372 1865
imp 3725 89
imp 3726 89
imp 1214 3727
imp 3728 89
imp 3729 89
imp 3724 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3723 3744
imp 3745 89
imp 3719 3746
imp 3747 89
imp 3718 1306
imp 1214 1381
imp 3750 89
imp 3751 89
imp 3724 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3723 3766
imp 3767 89
imp 3749 3768
imp 3769 89
= 637 127
imp 3771 89
all 3772
imp 3773 89
imp 3774 2339
= 128 127
imp 3776 89
all 3777
imp 3778 89
= 1542 597
imp 1348 2349
imp 3781 89
imp 3782 89
imp 3780 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3779 3797
imp 3798 89
imp 3775 3799
imp 3800 89
imp 3774 191
imp 1601 1272
imp 3803 89
imp 3804 89
imp 1348 3805
imp 3806 89
imp 3807 89
imp 3780 3808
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
imp 3779 3822
imp 3823 89
imp 3802 3824
imp 3825 89
= 17 1
imp 3826 3827
imp 3801 3828
= 1046 446
imp 3830 89
all 3831
imp 3832 89
imp 3833 1306
= 2051 446
imp 3835 89
all 3836
imp 3837 89
= 2381 765
imp 2430 1378
imp 3840 89
imp 3841 89
imp 1577 3842
imp 3843 89
imp 3844 89
imp 3839 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3838 3859
imp 3860 89
imp 3834 3861
imp 3862 89
imp 3833 191
imp 1577 3169
imp 3865 89
imp 3866 89
imp 3839 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3838 3881
imp 3882 89
imp 3864 3883
imp 3884 89
imp 3885 104
imp 3863 3886
all 3887
= 2065 112
imp 3889 89
all 3890
imp 3891 89
imp 3892 1306
= 113 590
imp 3894 89
all 3895
imp 3896 89
= 1312 798
imp 2406 1381
imp 3899 89
imp 3900 89
imp 3898 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3897 3915
imp 3916 89
imp 3893 3917
imp 3918 89
imp 3892 191
imp 2406 1770
imp 3921 89
imp 3922 89
imp 3898 3923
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
imp 3934 89
all 3935
imp 3936 89
imp 3897 3937
imp 3938 89
imp 3920 3939
imp 3940 89
imp 3941 104
imp 3919 3942
all 3943
all 3944
spec 1796 17 2016
spec 3945 17 3946
spec 3888 5 3947
spec 3829 51 3948
= 7 127
imp 3950 89
all 3951
imp 3952 89
imp 3953 2339
= 1542 127
imp 1835 2349
imp 3956 89
imp 3957 89
imp 3955 3958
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
imp 3969 89
all 3970
imp 3971 89
imp 710 3972
imp 3973 89
imp 3954 3974
imp 3975 89
subst 3976 112 17 2016 2016
mp 3770 3949 3977
spec 1889 17 2016
mp 3748 3978 3979
subst 3237 5 51 3980 3268
= 313 51
= 1 5
imp 1684 191
imp 1629 3984
= 2065 17
imp 3986 89
all 3987
imp 3988 89
imp 3989 191
= 25 590
imp 3991 89
all 3992
imp 3993 89
= 1177 798
imp 2406 1275
imp 3996 89
imp 3997 89
imp 3995 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 3994 4012
imp 4013 89
imp 3990 4014
imp 4015 89
imp 4016 191
imp 3989 4017
all 4018
spec 1300 112 2016
spec 4019 168 4020
spec 3985 1 4021
= 7 636
imp 4023 89
all 4024
imp 4025 89
= 1 127
refl 112
law 4028
subst 4027 112 17 2016 4029
spec 92 168 2016
subst 4026 17 112 4030 4031
mp 1954 4022 4032
mp 1981 4033 2016
refl 1
law 4035
subst 3983 1 0 4034 4036
add0 51
law 4038
subst 3982 0 1 4037 4039
subst 3714 51 5 3981 4040
refl 8
law 4042
subst 3713 8 51 4041 4043
imp 4026 1798
= 1635 127
imp 1660 1865
imp 4047 89
imp 4048 89
imp 1835 4049
imp 4050 89
imp 4051 89
imp 4046 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 3312 4066
imp 4067 89
imp 4045 4068
imp 4069 89
= 380 193
refl 168
law 4072
subst 4071 17 112 4030 4073
spec 1889 168 2016
subst 4070 168 380 4074 4075
subst 3712 51 8 4044 4076
mp 2006 2016 4077
intro 4078
mp 3304 3690 4079
intro 4080
dne 4081
mp 2006 2016 4082
intro 4083
= 13 0
imp 1536 191
imp 1577 3805
imp 4087 89
imp 4088 89
imp 1543 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 1541 4103
imp 4104 89
imp 4086 4105
imp 4106 89
imp 4107 191
imp 1536 4108
spec 4019 17 4020
spec 4109 5 4110
mp 1305 4111 2016
mp 1402 4112 2016
subst 3237 5 0 4113 3268
= 2 0
= 113 380
imp 4116 89
all 4117
imp 4118 89
imp 710 3320
imp 1536 4120
imp 108 2069
imp 3989 4122
all 4123
spec 125 380 2016
spec 4124 17 4125
spec 4121 168 4126
mp 1305 4127 2016
spec 102 17 2016
mp 4119 4128 4129
mp 1954 4022 4130
mp 1981 4131 2016
subst 3983 1 0 4132 4036
add0 0
law 4134
subst 4115 0 1 4133 4135
subst 4085 0 5 4114 4136
subst 3713 8 0 4137 4043
= 1686 5
imp 4139 89
all 4140
imp 4141 89
imp 4142 1891
= 8 638
imp 4144 89
all 4145
imp 4146 89
= 1800 1222
imp 1727 1926
imp 4149 89
imp 4150 89
imp 4148 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4147 4165
imp 4166 89
imp 4143 4167
imp 4168 89
imp 4142 4169
spec 1949 380 2016
spec 4170 168 4171
= 1686 6
imp 4173 89
all 4174
imp 4175 89
imp 3320 4176
spec 175 380 2016
spec 4177 17 4178
mp 1305 4179 2016
mp 1407 4172 4180
subst 3712 0 8 4138 4181
mp 2006 2016 4182
intro 4183
mp 3302 4084 4184
intro 4185
dne 4186
intro 4187
intro 4188
gen 4189
gen 4190
gen 4191
gen 4192
mp 2012 3301 4193
intro 4194
refl 0
law 4196
intro 4197
mp 1892 2016 4198
= 169 17
imp 4200 89
all 4201
imp 4202 89
spec 181 5 2016
= 740 5
imp 4205 89
all 4206
imp 4207 89
imp 108 4208
imp 1267 4209
= 637 17
imp 4211 89
all 4212
imp 4213 89
imp 108 3312
imp 4214 4215
all 4216
spec 125 6 2016
spec 4217 1 4218
spec 4210 5 4219
mp 186 4220 2016
mp 204 4221 2016
mp 4203 4204 4222
intro 4223
dne 4224
intro 4225
mp 1944 4199 4226
intro 4227
intro 4228
gen 4229
gen 4230
mp 1950 4195 4231
intro 4232
spec 892 1 2016
imp 4203 1798
= 25 17
imp 4236 89
all 4237
imp 4238 89
= 1177 446
imp 1249 1865
imp 4241 89
imp 4242 89
imp 1917 4243
imp 4244 89
imp 4245 89
imp 4240 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4239 4260
imp 4261 89
imp 4235 4262
imp 4263 89
* 52 51
= 4265 1
+ 5 0
= 4267 5
+ 17 0
= 4269 17
= 1860 5
imp 4271 3748
imp 917 4272
imp 1016 4273
imp 1016 4274
imp 4270 4275
= 2140 112
= 1046 1121
imp 4278 89
all 4279
imp 4280 89
+ 1126 446
= 17 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 4281 4287
imp 4288 89
imp 4289 89
imp 1119 4290
imp 4291 89
imp 4292 89
imp 258 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
= 637 1121
imp 4302 89
all 4303
imp 4304 89
+ 1126 127
= 17 4306
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
imp 4305 4311
imp 4312 89
imp 4313 89
imp 1119 4314
imp 4315 89
imp 4316 89
imp 258 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 3774 1798
imp 1601 1865
imp 4327 89
imp 4328 89
imp 1348 4329
imp 4330 89
imp 4331 89
imp 3780 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 3779 4346
imp 4347 89
imp 4326 4348
imp 4349 89
imp 1861 4350
imp 917 4351
imp 4325 4352
imp 4301 4353
imp 4277 4354
all 4355
= 2142 127
imp 3833 1798
imp 2430 1865
imp 4359 89
imp 4360 89
imp 1577 4361
imp 4362 89
imp 4363 89
imp 3839 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 3838 4378
imp 4379 89
imp 4358 4380
imp 4381 89
imp 1861 4382
imp 917 4383
imp 1859 4384
imp 1835 4385
imp 4357 4386
all 4387
all 4388
= 2065 590
imp 4390 89
all 4391
imp 4392 89
imp 4393 1798
= 1030 590
imp 4395 89
all 4396
imp 4397 89
= 1035 798
imp 1112 1865
imp 4400 89
imp 4401 89
imp 2406 4402
imp 4403 89
imp 4404 89
imp 4399 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4398 4419
imp 4420 89
imp 4394 4421
imp 4422 89
imp 1861 4423
imp 1146 4424
imp 1249 4425
imp 1917 4426
imp 4240 4427
all 4428
all 4429
all 4430
= 1023 597
imp 4432 89
all 4433
imp 4434 89
imp 4435 1028
= 3349 597
imp 4437 89
all 4438
imp 4439 89
= 3354 1036
imp 3379 1152
imp 4442 89
imp 4443 89
imp 1075 4444
imp 4445 89
imp 4446 89
imp 4441 4447
imp 4448 89
imp 4449 89
all 4450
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
imp 4440 4461
imp 4462 89
imp 4436 4463
imp 4464 89
imp 1251 4465
imp 1146 4466
imp 1372 4467
imp 1214 4468
imp 3724 4469
all 4470
all 4471
all 4472
all 4473
= 1177 597
= 2689 590
imp 4476 89
all 4477
imp 4478 89
imp 4479 1028
= 1030 765
imp 4481 89
all 4482
imp 4483 89
= 1035 1179
imp 2734 1155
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
imp 1251 4506
imp 1146 4507
imp 1249 4508
imp 1348 4509
imp 4475 4510
all 4511
all 4512
all 4513
all 4514
all 4515
spec 1529 5 2016
spec 4516 5 4517
spec 4474 51 4518
spec 4431 0 4519
spec 4389 1 4520
spec 4356 1 4521
spec 4276 51 4522
add0 5
law 4524
mp 4268 4523 4525
mp 847 4526 2016
mp 847 4527 2016
mp 312 4528 2016
* 3089 51
= 4530 1
spec 53 1 2016
= 4530 52
refl 4265
law 4534
subst 4533 52 1 4532 4535
subst 4531 52 1 4532 4536
mp 4266 4529 4537
mp 4264 2016 4538
intro 4539
gen 4540
mp 891 4234 4541
intro 4542
dne 4543
gen 4544
mp 1890 4233 4545
intro 4546
= 740 1224
imp 4548 89
all 4549
imp 4550 89
+ 1229 112
= 17 4552
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
imp 4551 4557
imp 4558 89
imp 4559 89
imp 1221 4560
imp 4561 89
imp 4562 89
imp 258 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
spec 892 127 2016
= 127 112
imp 1146 89
all 4576
spec 892 17 2016
= 446 127
= 69 193
imp 4580 89
all 4581
= 59 0
imp 4583 89
spec 198 59 2016
= 0 59
= 0 1
imp 4587 89
imp 326 4588
spec 189 0 2016
spec 4589 59 4590
= 313 148
imp 4592 89
all 4593
imp 4594 89
imp 326 4595
imp 571 4596
spec 333 5 2016
spec 4597 1 4598
= 740 1323
imp 4600 89
all 4601
imp 4602 89
+ 1328 112
= 17 4604
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 4603 4609
imp 4610 89
imp 4611 89
imp 1320 4612
imp 4613 89
imp 4614 89
imp 258 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4623 326
spec 991 590 2016
spec 4624 5 4625
mp 1372 4626 2016
mp 322 4599 4627
= 740 1810
imp 4629 89
all 4630
imp 4631 89
+ 1815 112
= 17 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4632 4638
imp 4639 89
imp 4640 89
imp 1808 4641
imp 4642 89
imp 4643 89
imp 258 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4652 326
spec 991 112 2016
spec 4653 1 4654
mp 1146 4655 2016
mp 326 4628 4656
mp 330 4591 4657
= 1 69
refl 59
law 4660
subst 4659 59 0 2016 4661
mp 4586 4658 4662
intro 4663
mp 4584 4585 4664
= 590 446
* 590 193
* 446 193
= 4667 4668
* 597 193
= 4670 4667
= 597 590
imp 4671 4672
* 765 193
= 4674 221
= 765 5
imp 4675 4676
all 4677
spec 229 590 2016
spec 4678 446 4679
spec 4673 1 4680
* 597 1
* 590 1
= 4682 4683
* 597 430
= 4685 1
* 69 590
* 446 69
* 430 597
= 4689 1
= 127 1
* 69 446
* 430 590
= 4693 1
* 17 446
* 5 4695
* 590 430
= 1 4697
= 4697 1
* 5 17
* 446 4700
* 590 2090
= 4702 1
* 446 17
* 5 4704
* 590 112
* 17 4706
= 4707 70
* 1 590
= 4683 4709
spec 66 446 2016
spec 4710 17 4711
refl 4705
law 4713
subst 4708 4704 4695 4712 4714
* 5 446
* 4716 17
* 17 590
* 4718 1
* 17 4683
= 4719 4720
* 148 1
* 112 59
= 4722 4723
all 4724
spec 86 5 2016
spec 4725 446 4726
spec 4721 17 4727
* 446 5
* 4729 17
* 590 17
* 4731 112
= 4732 2166
spec 4710 5 4711
refl 4730
law 4735
subst 4733 4729 4716 4734 4736
= 1 4732
* 4731 1
* 590 70
= 4739 4740
* 597 5
* 4742 1
* 597 59
= 4743 4744
all 4745
spec 86 446 2016
spec 4746 5 4747
spec 4741 17 4748
subst 4738 4730 4701 4749 4736
subst 4703 4730 4717 4737 4750
subst 4703 4717 4705 4728 4751
subst 4703 4705 4696 4715 4752
= 4697 4683
spec 2167 5 2168
refl 4688
law 4756
subst 4754 69 4700 4755 4757
subst 4699 4701 4696 4753 4758
subst 4698 4688 4696 4759 4757
* 4700 446
* 2090 1
* 17 335
= 4762 4763
spec 4725 17 4726
spec 4764 446 4765
= 4693 4709
refl 4692
law 4768
subst 4767 69 4700 4755 4769
subst 4694 4761 4696 4766 4770
subst 4694 4696 4688 4760 4771
= 1 4693
= 2065 1552
imp 4774 89
all 4775
imp 4776 89
+ 1557 590
= 17 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4777 4783
imp 4784 89
imp 4785 89
imp 1550 4786
imp 4787 89
imp 4788 89
imp 258 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
= 2893 765
= 3503 765
imp 4799 89
all 4800
imp 4801 89
= 446 0
imp 4802 4803
+ 765 1
= 4805 798
imp 4806 89
all 4807
imp 4808 89
+ 1179 112
= 4810 1084
= 637 2709
imp 4812 89
all 4813
imp 4814 89
+ 2714 127
= 17 4816
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
imp 4815 4821
imp 4822 89
imp 4823 89
imp 2707 4824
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
* 59 798
= 4836 17
imp 4837 89
imp 1146 4838
imp 4839 89
imp 4840 89
imp 4835 4841
imp 4842 89
imp 4843 89
imp 3548 4844
imp 4845 89
imp 4846 89
imp 4811 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4809 4861
imp 4862 89
imp 4804 4863
imp 4864 89
+ 1321 1
= 4866 798
imp 4867 89
all 4868
imp 4869 89
= 590 0
imp 4870 4871
+ 798 1
= 4873 1036
imp 4874 89
all 4875
imp 4876 89
+ 1084 112
= 4878 1047
v n18
= 169 4880
imp 4881 89
all 4882
imp 4883 89
imp 4884 297
all 4885
all 4886
* 2768 5
s 4888
= 1046 4889
imp 4890 89
all 4891
imp 4892 89
* 1 4889
+ 4894 446
= 17 4895
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
imp 4893 4900
imp 4901 89
imp 4902 89
imp 4887 4903
imp 4904 89
imp 4905 89
imp 258 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
= 637 3523
imp 4915 89
all 4916
imp 4917 89
+ 3528 127
= 17 4919
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
imp 4918 4924
imp 4925 89
imp 4926 89
imp 3521 4927
imp 4928 89
imp 4929 89
imp 258 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
* 59 1036
= 4939 17
imp 4940 89
imp 1146 4941
imp 4942 89
imp 4943 89
imp 4938 4944
imp 4945 89
imp 4946 89
imp 4914 4947
imp 4948 89
imp 4949 89
imp 4879 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4877 4964
imp 4965 89
imp 4872 4966
imp 4967 89
+ 765 446
= 4969 798
= 1023 1087
imp 4971 89
all 4972
imp 4973 89
+ 1092 597
= 17 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 4974 4980
imp 4981 89
imp 4982 89
imp 1083 4983
imp 4984 89
imp 4985 89
imp 258 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
* 335 590
= 4995 127
imp 4571 4996
imp 4797 4997
imp 4994 4998
imp 4970 4999
imp 4968 5000
+ 1450 1
= 5002 1036
imp 5003 89
all 5004
imp 5005 89
= 597 0
imp 5006 5007
+ 1036 1
= 5009 1179
imp 5010 89
all 5011
imp 5012 89
+ 1047 112
= 5014 1076
v n19
= 169 5016
imp 5017 89
all 5018
imp 5019 89
imp 5020 297
all 5021
all 5022
* 3612 5
s 5024
= 1046 5025
imp 5026 89
all 5027
imp 5028 89
* 1 5025
+ 5030 446
= 17 5031
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 5029 5036
imp 5037 89
imp 5038 89
imp 5023 5039
imp 5040 89
imp 5041 89
imp 258 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
= 637 4889
imp 5051 89
all 5052
imp 5053 89
+ 4894 127
= 17 5055
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
imp 5054 5060
imp 5061 89
imp 5062 89
imp 4887 5063
imp 5064 89
imp 5065 89
imp 258 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
* 59 1179
= 5075 17
imp 5076 89
imp 1146 5077
imp 5078 89
imp 5079 89
imp 5074 5080
imp 5081 89
imp 5082 89
imp 5050 5083
imp 5084 89
imp 5085 89
imp 5015 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5013 5100
imp 5101 89
imp 5008 5102
imp 5103 89
+ 798 590
= 5105 1036
= 2689 1050
imp 5107 89
all 5108
imp 5109 89
+ 1055 765
= 17 5111
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
imp 5110 5116
imp 5117 89
imp 5118 89
imp 1045 5119
imp 5120 89
imp 5121 89
imp 258 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
= 740 1189
imp 5131 89
all 5132
imp 5133 89
+ 1194 112
= 17 5135
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
imp 5134 5140
imp 5141 89
imp 5142 89
imp 1186 5143
imp 5144 89
imp 5145 89
imp 258 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
= 2431 446
imp 5154 5155
imp 1112 5156
imp 5130 5157
imp 5106 5158
imp 5104 5159
all 5160
+ 1085 1
= 5162 1179
imp 5163 89
all 5164
imp 5165 89
= 765 0
imp 5166 5167
+ 1179 1
= 5169 1084
imp 5170 89
all 5171
imp 5172 89
+ 1076 112
= 5174 1038
v n20
= 169 5176
imp 5177 89
all 5178
imp 5179 89
imp 5180 297
all 5181
all 5182
s 4880
* 5184 5
s 5185
= 1046 5186
imp 5187 89
all 5188
imp 5189 89
* 1 5186
+ 5191 446
= 17 5192
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
imp 5190 5197
imp 5198 89
imp 5199 89
imp 5183 5200
imp 5201 89
imp 5202 89
imp 258 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
= 637 5025
imp 5212 89
all 5213
imp 5214 89
+ 5030 127
= 17 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 5215 5221
imp 5222 89
imp 5223 89
imp 5023 5224
imp 5225 89
imp 5226 89
imp 258 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
* 59 1084
= 5236 17
imp 5237 89
imp 1146 5238
imp 5239 89
imp 5240 89
imp 5235 5241
imp 5242 89
imp 5243 89
imp 5211 5244
imp 5245 89
imp 5246 89
imp 5175 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5173 5261
imp 5262 89
imp 5168 5263
imp 5264 89
+ 1036 597
= 5266 1179
imp 4623 1148
imp 3379 5268
imp 2734 5269
imp 5267 5270
imp 5265 5271
all 5272
all 5273
+ 1048 1
= 5275 1084
imp 5276 89
all 5277
imp 5278 89
= 798 0
imp 5279 5280
+ 1084 1
= 5282 1047
imp 5283 89
all 5284
imp 5285 89
+ 1038 112
= 5287 2700
v n21
= 169 5289
imp 5290 89
all 5291
imp 5292 89
imp 5293 297
all 5294
all 5295
s 5016
* 5297 5
s 5298
= 1046 5299
imp 5300 89
all 5301
imp 5302 89
* 1 5299
+ 5304 446
= 17 5305
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 5303 5310
imp 5311 89
imp 5312 89
imp 5296 5313
imp 5314 89
imp 5315 89
imp 258 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
= 637 5186
imp 5325 89
all 5326
imp 5327 89
+ 5191 127
= 17 5329
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
imp 5328 5334
imp 5335 89
imp 5336 89
imp 5183 5337
imp 5338 89
imp 5339 89
imp 258 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
* 59 1047
= 5349 17
imp 5350 89
imp 1146 5351
imp 5352 89
imp 5353 89
imp 5348 5354
imp 5355 89
imp 5356 89
imp 5324 5357
imp 5358 89
imp 5359 89
imp 5288 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
imp 5286 5374
imp 5375 89
imp 5281 5376
imp 5377 89
imp 1146 4837
imp 4835 5379
imp 3548 5380
imp 4811 5381
imp 5378 5382
all 5383
all 5384
all 5385
+ 2474 1
= 5387 1047
imp 5388 89
all 5389
imp 5390 89
imp 5391 1028
+ 1047 1
= 5393 1076
imp 5394 89
all 5395
imp 5396 89
+ 2700 112
= 5398 3514
v n22
= 169 5400
imp 5401 89
all 5402
imp 5403 89
imp 5404 297
all 5405
all 5406
s 5176
* 5408 5
s 5409
= 1046 5410
imp 5411 89
all 5412
imp 5413 89
* 1 5410
+ 5415 446
= 17 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 5414 5421
imp 5422 89
imp 5423 89
imp 5407 5424
imp 5425 89
imp 5426 89
imp 258 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
= 637 5299
imp 5436 89
all 5437
imp 5438 89
+ 5304 127
= 17 5440
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 5439 5445
imp 5446 89
imp 5447 89
imp 5296 5448
imp 5449 89
imp 5450 89
imp 258 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 1152
imp 5460 89
imp 5461 89
imp 5435 5462
imp 5463 89
imp 5464 89
imp 5399 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5397 5479
imp 5480 89
imp 5392 5481
imp 5482 89
imp 4938 1252
imp 4914 5484
imp 4879 5485
imp 5483 5486
all 5487
all 5488
all 5489
all 5490
+ 2600 1
= 5492 590
imp 5493 89
all 5494
imp 5495 89
imp 5496 1028
= 1030 1038
imp 5498 89
all 5499
imp 5500 89
= 1035 4880
v n23
= 169 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 297
all 5508
all 5509
s 5289
* 5511 5
s 5512
= 1046 5513
imp 5514 89
all 5515
imp 5516 89
* 1 5513
+ 5518 446
= 17 5519
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 5517 5524
imp 5525 89
imp 5526 89
imp 5510 5527
imp 5528 89
imp 5529 89
imp 258 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 1155
imp 5539 89
imp 5540 89
imp 5502 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 5501 5555
imp 5556 89
imp 5497 5557
imp 5558 89
= 1177 1076
imp 5050 1253
imp 5560 5561
imp 5559 5562
all 5563
all 5564
all 5565
all 5566
all 5567
spec 1262 765 2016
spec 5568 597 5569
spec 5491 446 5570
spec 5386 127 5571
spec 5274 112 5572
spec 5161 17 5573
spec 5001 5 5574
mp 4865 5575 2016
mp 4798 5576 2016
mp 4797 5577 2016
mp 1348 5578 2016
mp 1859 5579 2016
subst 4773 4692 112 5580 4769
subst 4691 4692 4688 4772 5581
imp 4802 4871
imp 4835 4944
imp 5584 89
imp 5585 89
imp 3548 5586
imp 5587 89
imp 5588 89
imp 4811 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 4809 5603
imp 5604 89
imp 5583 5605
imp 5606 89
imp 4870 5007
imp 4938 5080
imp 5609 89
imp 5610 89
imp 4914 5611
imp 5612 89
imp 5613 89
imp 4879 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 4877 5628
imp 5629 89
imp 5608 5630
imp 5631 89
* 335 597
= 5633 127
imp 4571 5634
imp 4797 5635
imp 4994 5636
imp 4970 5637
imp 5632 5638
imp 5006 5167
imp 5074 5241
imp 5641 89
imp 5642 89
imp 5050 5643
imp 5644 89
imp 5645 89
imp 5015 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5013 5660
imp 5661 89
imp 5640 5662
imp 5663 89
= 1147 446
imp 5154 5665
imp 1112 5666
imp 5130 5667
imp 5106 5668
imp 5664 5669
all 5670
imp 5166 5280
imp 5235 5354
imp 5673 89
imp 5674 89
imp 5211 5675
imp 5676 89
imp 5677 89
imp 5175 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5173 5692
imp 5693 89
imp 5672 5694
imp 5695 89
imp 4623 4837
imp 3379 5697
imp 2734 5698
imp 5267 5699
imp 5696 5700
all 5701
all 5702
= 1036 0
imp 5279 5704
* 59 1076
= 5706 17
imp 5707 89
imp 1146 5708
imp 5709 89
imp 5710 89
imp 5348 5711
imp 5712 89
imp 5713 89
imp 5324 5714
imp 5715 89
imp 5716 89
imp 5288 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 5286 5731
imp 5732 89
imp 5705 5733
imp 5734 89
imp 1146 4940
imp 4835 5736
imp 3548 5737
imp 4811 5738
imp 5735 5739
all 5740
all 5741
all 5742
spec 5491 590 5570
spec 5743 127 5744
spec 5703 112 5745
spec 5671 17 5746
spec 5639 5 5747
mp 5607 5748 2016
mp 4798 5749 2016
mp 4797 5750 2016
mp 1348 5751 2016
mp 1859 5752 2016
subst 4690 112 4688 5582 5753
* 5 4718
= 1 4689
* 4700 590
spec 4764 590 4765
* 1 597
= 4689 5759
refl 4687
law 5761
subst 5760 69 4700 4755 5762
subst 4690 5757 5755 5758 5763
subst 5756 4687 5755 5764 5762
* 590 4700
* 597 2090
= 5767 1
* 5 4731
* 597 112
* 17 5770
= 5771 70
= 4682 5759
spec 66 590 2016
spec 5773 17 5774
refl 5769
law 5776
subst 5772 4731 4718 5775 5777
* 5 590
* 5779 17
* 17 597
* 5781 1
* 17 4682
= 5782 5783
spec 4725 590 4726
spec 5784 17 5785
* 590 5
* 5787 17
* 597 17
* 5789 112
= 5790 2166
spec 5773 5 5774
refl 5788
law 5793
subst 5791 5787 5779 5792 5794
= 1 5790
* 5789 1
* 597 70
= 5797 5798
* 765 5
* 5800 1
* 765 59
= 5801 5802
all 5803
spec 86 590 2016
spec 5804 5 5805
spec 5799 17 5806
subst 5796 5788 5766 5807 5794
subst 5768 5788 5780 5795 5808
subst 5768 5780 5769 5786 5809
subst 5768 5769 5755 5778 5810
= 4685 4682
* 590 69
refl 5813
law 5814
subst 5812 69 4700 4755 5815
subst 4686 5766 5755 5811 5816
subst 4686 5755 4687 5765 5817
subst 4686 4687 4688 5754 5818
subst 4684 69 193 2016 5819
mp 4669 4681 5820
mp 4666 2016 5821
intro 5822
gen 5823
mp 4582 4665 5824
intro 5825
dne 5826
mp 4579 2016 5827
intro 5828
gen 5829
mp 4577 4578 5830
intro 5831
dne 5832
mp 4575 2016 5833
intro 5834
gen 5835
mp 4573 4574 5836
intro 5837
dne 5838
mp 3303 2016 5839
intro 5840
gen 5841
mp 4573 4574 5842
intro 5843
dne 5844
mp 37 2016 5845
intro 5846
gen 5847
mp 1310 3329 5848
intro 5849
dne 5850
mp 104 2016 5851
intro 5852
spec 4109 1 4110
mp 1305 5854 2016
mp 1791 5855 2016
subst 3983 1 0 5856 4036
subst 3827 0 1 5857 4113
mp 104 2016 5858
intro 5859
mp 3302 5853 5860
intro 5861
dne 5862
intro 5863
intro 5864
gen 5865
gen 5866
gen 5867
gen 5868
mp 1797 4547 5869
intro 5870
imp 2466 2306
imp 2533 2314
imp 5873 89
imp 5874 89
imp 2509 5875
imp 5876 89
imp 5877 89
imp 2473 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 2471 5892
imp 5893 89
imp 5872 5894
imp 5895 89
= 2040 0
imp 2592 5897
+ 597 590
* 59 5899
= 5900 17
imp 5901 89
imp 1146 5902
imp 5903 89
imp 5904 89
imp 2659 5905
imp 5906 89
imp 5907 89
imp 2635 5908
imp 5909 89
imp 5910 89
imp 2599 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 2597 5925
imp 5926 89
imp 5898 5927
imp 5928 89
= 1800 0
imp 3466 5930
+ 765 597
* 59 5932
= 5933 17
imp 5934 89
imp 1146 5935
imp 5936 89
imp 5937 89
imp 3438 5938
imp 5939 89
imp 5940 89
imp 2803 5941
imp 5942 89
imp 5943 89
imp 3472 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 3471 5958
imp 5959 89
imp 5931 5960
imp 5961 89
* 638 1
* 1120 5963
* 5964 1800
* 1022 17
= 5965 5966
= 169 1321
imp 5968 89
all 5969
imp 5970 89
imp 5971 297
all 5972
all 5973
* 1222 112
s 5975
+ 5976 1
* 2756 5
s 5978
= 5977 5979
imp 5980 89
all 5981
imp 5982 89
* 1 5979
+ 5984 5975
= 17 5985
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
imp 5983 5990
imp 5991 89
imp 5992 89
imp 5974 5993
imp 5994 89
imp 5995 89
imp 258 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
* 1187 127
s 6005
+ 6006 1
= 6007 1460
imp 6008 89
all 6009
imp 6010 89
+ 1465 6005
= 17 6012
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
imp 6011 6017
imp 6018 89
imp 6019 89
imp 1457 6020
imp 6021 89
imp 6022 89
imp 258 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
* 1321 446
s 6032
+ 6033 1
= 6034 1424
imp 6035 89
all 6036
imp 6037 89
+ 1429 6032
= 17 6039
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 6038 6044
imp 6045 89
imp 6046 89
imp 1421 6047
imp 6048 89
imp 6049 89
imp 258 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
+ 848 638
= 6059 1022
+ 1022 848
= 6061 1222
* 1450 590
s 6063
+ 6064 1
= 6065 1702
imp 6066 89
all 6067
imp 6068 89
+ 1707 6063
= 17 6070
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
imp 6069 6075
imp 6076 89
imp 6077 89
imp 1699 6078
imp 6079 89
imp 6080 89
imp 258 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
= 740 1460
imp 6090 89
all 6091
imp 6092 89
+ 1465 112
= 17 6094
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 6093 6099
imp 6100 89
imp 6101 89
imp 1457 6102
imp 6103 89
imp 6104 89
imp 258 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
* 5966 1
* 6114 1728
= 6115 5975
= 3601 1222
imp 6117 89
all 6118
imp 6119 89
= 1728 0
imp 6120 6121
= 2689 1187
imp 6123 89
all 6124
imp 6125 89
+ 1450 112
= 6127 1085
= 637 2778
imp 6129 89
all 6130
imp 6131 89
+ 2783 127
= 17 6133
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 6132 6138
imp 6139 89
imp 6140 89
imp 2775 6141
imp 6142 89
imp 6143 89
imp 258 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
+ 798 765
* 59 6153
= 6154 17
imp 6155 89
imp 1146 6156
imp 6157 89
imp 6158 89
imp 6152 6159
imp 6160 89
imp 6161 89
imp 3647 6162
imp 6163 89
imp 6164 89
imp 6128 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 6126 6179
imp 6180 89
imp 6122 6181
imp 6182 89
imp 6116 6183
imp 6113 6184
imp 6058 6185
imp 6089 6186
imp 6062 6187
+ 1222 1022
= 6189 1187
* 1085 597
s 6191
+ 6192 1
= 6193 2484
imp 6194 89
all 6195
imp 6196 89
+ 2489 6191
= 17 6198
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
imp 6197 6203
imp 6204 89
imp 6205 89
imp 2481 6206
imp 6207 89
imp 6208 89
imp 258 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
= 740 1424
imp 6218 89
all 6219
imp 6220 89
+ 1429 112
= 17 6222
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
imp 6221 6227
imp 6228 89
imp 6229 89
imp 1421 6230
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
= 2309 6005
+ 1422 1
= 6243 1187
imp 6244 89
all 6245
imp 6246 89
= 2308 0
imp 6247 6248
= 3503 1321
imp 6250 89
all 6251
imp 6252 89
+ 1085 112
= 6254 1048
= 169 5184
imp 6256 89
all 6257
imp 6258 89
imp 6259 297
all 6260
all 6261
s 2768
* 6263 5
s 6264
= 1046 6265
imp 6266 89
all 6267
imp 6268 89
* 1 6265
+ 6270 446
= 17 6271
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
imp 6269 6276
imp 6277 89
imp 6278 89
imp 6262 6279
imp 6280 89
imp 6281 89
imp 258 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
= 637 3622
imp 6291 89
all 6292
imp 6293 89
+ 3627 127
= 17 6295
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 6294 6300
imp 6301 89
imp 6302 89
imp 3619 6303
imp 6304 89
imp 6305 89
imp 258 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
+ 1036 798
* 59 6315
= 6316 17
imp 6317 89
imp 1146 6318
imp 6319 89
imp 6320 89
imp 6314 6321
imp 6322 89
imp 6323 89
imp 6290 6324
imp 6325 89
imp 6326 89
imp 6255 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 6253 6341
imp 6342 89
imp 6249 6343
imp 6344 89
imp 6242 6345
imp 6241 6346
imp 2533 6347
imp 6217 6348
imp 6190 6349
all 6350
+ 1187 1222
= 6352 1321
= 740 1702
imp 6354 89
all 6355
imp 6356 89
+ 1707 112
= 17 6358
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 6357 6363
imp 6364 89
imp 6365 89
imp 1699 6366
imp 6367 89
imp 6368 89
imp 258 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
+ 1700 1
= 6378 1321
imp 6379 89
all 6380
imp 6381 89
= 5899 0
imp 6382 6383
= 4866 1450
imp 6385 89
all 6386
imp 6387 89
+ 1048 112
= 6389 2474
= 169 5297
imp 6391 89
all 6392
imp 6393 89
imp 6394 297
all 6395
all 6396
s 3612
* 6398 5
s 6399
= 1046 6400
imp 6401 89
all 6402
imp 6403 89
* 1 6400
+ 6405 446
= 17 6406
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
imp 6404 6411
imp 6412 89
imp 6413 89
imp 6397 6414
imp 6415 89
imp 6416 89
imp 258 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
= 637 6265
imp 6426 89
all 6427
imp 6428 89
+ 6270 127
= 17 6430
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
imp 6429 6435
imp 6436 89
imp 6437 89
imp 6262 6438
imp 6439 89
imp 6440 89
imp 258 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
+ 1179 1036
* 59 6450
= 6451 17
imp 6452 89
imp 1146 6453
imp 6454 89
imp 6455 89
imp 6449 6456
imp 6457 89
imp 6458 89
imp 6425 6459
imp 6460 89
imp 6461 89
imp 6390 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 6388 6476
imp 6477 89
imp 6384 6478
imp 6479 89
imp 5901 6480
imp 6377 6481
imp 2659 6482
imp 2635 6483
imp 6353 6484
all 6485
all 6486
+ 2482 1
= 6488 1450
imp 6489 89
all 6490
imp 6491 89
= 5932 0
imp 6492 6493
= 5002 1085
imp 6495 89
all 6496
imp 6497 89
+ 2474 112
= 6499 2600
= 169 5408
imp 6501 89
all 6502
imp 6503 89
imp 6504 297
all 6505
all 6506
s 5184
* 6508 5
s 6509
= 1046 6510
imp 6511 89
all 6512
imp 6513 89
* 1 6510
+ 6515 446
= 17 6516
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
imp 6514 6521
imp 6522 89
imp 6523 89
imp 6507 6524
imp 6525 89
imp 6526 89
imp 258 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
= 637 6400
imp 6536 89
all 6537
imp 6538 89
+ 6405 127
= 17 6540
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
imp 6539 6545
imp 6546 89
imp 6547 89
imp 6397 6548
imp 6549 89
imp 6550 89
imp 258 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
+ 1084 1179
* 59 6560
= 6561 17
imp 6562 89
imp 1146 6563
imp 6564 89
imp 6565 89
imp 6559 6566
imp 6567 89
imp 6568 89
imp 6535 6569
imp 6570 89
imp 6571 89
imp 6500 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6498 6586
imp 6587 89
imp 6494 6588
imp 6589 89
imp 5934 6590
imp 1146 6591
imp 3438 6592
imp 2803 6593
imp 3472 6594
all 6595
all 6596
all 6597
+ 2608 1
= 6599 1085
imp 6600 89
all 6601
imp 6602 89
imp 6603 1028
= 5162 1048
imp 6605 89
all 6606
imp 6607 89
+ 2600 112
= 6609 2768
= 169 5511
imp 6611 89
all 6612
imp 6613 89
imp 6614 297
all 6615
all 6616
s 5297
* 6618 5
s 6619
= 1046 6620
imp 6621 89
all 6622
imp 6623 89
* 1 6620
+ 6625 446
= 17 6626
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
imp 6624 6631
imp 6632 89
imp 6633 89
imp 6617 6634
imp 6635 89
imp 6636 89
imp 258 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
= 637 6510
imp 6646 89
all 6647
imp 6648 89
+ 6515 127
= 17 6650
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
imp 6649 6655
imp 6656 89
imp 6657 89
imp 6507 6658
imp 6659 89
imp 6660 89
imp 258 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
imp 6669 1152
imp 6670 89
imp 6671 89
imp 6645 6672
imp 6673 89
imp 6674 89
imp 6610 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6608 6689
imp 6690 89
imp 6604 6691
imp 6692 89
imp 1251 6693
imp 1146 6694
imp 6152 6695
imp 3647 6696
imp 6128 6697
all 6698
all 6699
all 6700
all 6701
= 1177 1048
+ 2776 1
= 6704 590
imp 6705 89
all 6706
imp 6707 89
imp 6708 1028
= 1030 2474
imp 6710 89
all 6711
imp 6712 89
= 1035 3612
s 5400
= 169 6715
imp 6716 89
all 6717
imp 6718 89
imp 6719 297
all 6720
all 6721
s 5408
* 6723 5
s 6724
= 1046 6725
imp 6726 89
all 6727
imp 6728 89
* 1 6725
+ 6730 446
= 17 6731
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 6729 6736
imp 6737 89
imp 6738 89
imp 6722 6739
imp 6740 89
imp 6741 89
imp 258 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6750 1155
imp 6751 89
imp 6752 89
imp 6714 6753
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
imp 6713 6767
imp 6768 89
imp 6709 6769
imp 6770 89
imp 1251 6771
imp 1146 6772
imp 1249 6773
imp 6290 6774
imp 6703 6775
all 6776
all 6777
all 6778
all 6779
all 6780
spec 1529 1022 2016
spec 6781 848 6782
spec 6702 1800 6783
spec 6598 638 6784
spec 6487 5966 6785
spec 6351 1120 6786
spec 6188 5963 6787
= 6061 1
+ 848 446
s 6790
+ 1022 590
s 6792
= 6793 193
refl 6791
law 6795
subst 6794 6790 597 2016 6796
+ 446 590
+ 51 6798
+ 51 6799
= 1 6793
= 6793 1
+ 6799 51
+ 590 597
+ 51 6804
+ 6805 51
= 6806 1
+ 6798 51
+ 51 6808
+ 6804 51
+ 51 6810
= 6811 313
= 6810 1
+ 51 590
+ 446 6814
+ 590 313
+ 51 1030
= 6816 6817
+ 597 8
+ 5 3349
= 6819 6820
all 6821
spec 34 446 2016
spec 6822 51 6823
spec 6818 590 6824
+ 590 51
+ 446 6826
+ 597 51
+ 590 6828
= 6829 1030
+ 1 597
= 3349 6831
spec 15 590 2016
spec 6832 51 6833
refl 6827
law 6835
subst 6830 6826 6814 6834 6836
+ 6804 1
+ 590 3349
= 6838 6839
+ 597 5
+ 6841 1
= 6842 6819
all 6843
spec 23 446 2016
spec 6844 590 6845
spec 6840 51 6846
subst 6813 6827 6815 6837 6847
subst 6813 6815 6799 6825 6848
refl 6809
law 6850
subst 6812 6808 6799 6849 6851
+ 6805 1
+ 51 6838
= 6853 6854
+ 2236 1
= 6856 2254
all 6857
spec 23 51 2016
spec 6858 6798 6859
spec 6855 51 6860
subst 6807 6809 6800 6852 6861
s 6799
= 1 6806
+ 6799 0
s 6865
+ 6805 0
s 6867
= 6868 193
add0 6799
law 6870
refl 6866
law 6872
subst 6869 6865 6799 6871 6873
addS 6799 0
law 6875
subst 6807 6866 6863 6874 6876
refl 6803
law 6878
subst 6864 6803 6863 6877 6879
= 6792 1
+ 6814 446
+ 51 597
+ 6883 590
= 6884 1
+ 51 2308
+ 51 5899
= 6887 313
spec 6832 446 6833
refl 6886
law 6890
subst 6888 2308 6798 6889 6891
+ 6883 1
+ 51 3349
= 6893 6894
spec 6858 590 6859
spec 6895 446 6896
subst 6885 6886 6799 6892 6897
+ 1 590
= 6792 6899
= 1022 1
= 1 6828
= 6828 1
+ 590 0
s 6904
+ 597 0
s 6906
= 6907 193
add0 590
law 6909
refl 6905
law 6911
subst 6908 6904 590 6910 6912
addS 590 0
law 6914
subst 6903 6905 848 6913 6915
refl 6826
law 6917
subst 6902 6826 848 6916 6918
subst 6901 6826 6814 6834 6919
refl 6790
law 6921
subst 6900 848 6814 6920 6922
subst 6881 6882 6799 6898 6923
subst 6794 6790 6799 6924 6796
subst 6802 6863 6803 6880 6925
subst 6802 6803 6800 6862 6926
subst 6801 6791 6800 6927 6796
+ 51 446
+ 6814 6929
+ 6883 6814
= 6931 1
+ 590 6929
+ 51 6933
+ 597 6814
+ 51 6935
= 6936 313
= 6935 1
+ 597 313
= 6939 6894
+ 765 8
+ 5 4805
= 6941 6942
all 6943
spec 34 590 2016
spec 6944 51 6945
spec 6940 446 6946
subst 6938 6886 6799 6892 6947
refl 6934
law 6949
subst 6937 6933 6799 6948 6950
spec 6895 6929 6896
subst 6932 6934 6800 6951 6952
+ 6814 638
+ 6883 848
= 6955 6893
= 848 1
+ 446 51
= 1030 6899
spec 15 446 2016
spec 6959 51 6960
= 1 6826
= 6826 1
+ 446 0
s 6964
= 6905 193
add0 446
law 6967
refl 6965
law 6969
subst 6966 6964 446 6968 6970
addS 446 0
law 6972
subst 6963 6965 638 6971 6973
refl 6958
law 6975
subst 6962 6958 638 6974 6976
subst 6957 6958 6929 6961 6977
refl 6954
law 6979
subst 6956 638 6929 6978 6980
+ 1 848
= 6061 6982
refl 6059
law 6984
subst 6983 848 6814 6920 6985
subst 6789 6954 6930 6981 6986
subst 6789 6930 6800 6953 6987
subst 6789 6800 6791 6928 6988
subst 6789 6791 1022 6797 6989
mp 6060 6788 6990
= 740 1552
imp 6992 89
all 6993
imp 6994 89
+ 1557 112
= 17 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 6995 7001
imp 7002 89
imp 7003 89
imp 1550 7004
imp 7005 89
imp 7006 89
imp 258 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
* 1450 112
s 7016
+ 7017 1
= 7018 1702
imp 7019 89
all 7020
imp 7021 89
+ 1707 7016
= 17 7023
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
imp 7022 7028
imp 7029 89
imp 7030 89
imp 1699 7031
imp 7032 89
imp 7033 89
imp 258 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 7015 7042
spec 888 597 2016
spec 7043 17 7044
mp 1348 7045 2016
mp 6058 6991 7046
* 1321 112
s 7048
+ 7049 1
= 7050 1424
imp 7051 89
all 7052
imp 7053 89
+ 1429 7048
= 17 7055
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
imp 7054 7060
imp 7061 89
imp 7062 89
imp 1421 7063
imp 7064 89
imp 7065 89
imp 258 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 4623 7074
spec 888 590 2016
spec 7075 5 7076
mp 1372 7077 2016
mp 6031 7047 7078
* 1187 112
s 7080
+ 7081 1
= 7082 1460
imp 7083 89
all 7084
imp 7085 89
+ 1465 7080
= 17 7087
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
imp 7086 7092
imp 7093 89
imp 7094 89
imp 1457 7095
imp 7096 89
imp 7097 89
imp 258 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
imp 5154 7106
spec 888 446 2016
spec 7107 1 7108
mp 4571 7109 2016
mp 6004 7079 7110
* 5966 1120
* 7112 1728
= 7113 1
* 5 5963
* 7115 127
* 848 7116
* 1120 1
* 7118 112
* 638 7119
+ 7117 7120
* 17 1120
* 7122 446
* 1022 7123
* 5966 5
* 7125 127
* 848 7126
+ 7124 7127
= 7128 1
* 848 17
* 638 17
+ 7130 7131
* 1022 112
* 848 112
+ 7133 7134
= 7135 2044
= 1 765
= 1 6792
subst 7138 6790 597 2016 6922
refl 597
law 7140
subst 7137 597 6790 7139 7141
= 7135 1
+ 4695 4718
+ 17 7144
+ 17 7145
* 6791 17
* 6793 112
= 1 7148
= 7148 1
* 6800 17
+ 51 6805
* 7152 112
= 7153 1
* 6799 17
+ 2194 7155
* 6805 112
+ 2197 7157
= 7158 1
+ 17 7155
+ 112 7157
= 7161 113
= 7157 1
* 6798 17
+ 2194 7164
* 6804 112
+ 2197 7166
= 7167 1
+ 17 7164
+ 112 7166
= 7170 113
= 7166 1
+ 4704 4731
+ 4706 5770
= 7174 1
+ 4695 4731
* 112 590
+ 7177 5770
+ 7177 1
= 7178 7179
refl 7176
law 7181
subst 7180 4731 4718 5775 7182
+ 1 5770
= 7174 7184
refl 7173
law 7186
subst 7185 4704 4695 4712 7187
subst 7175 7176 7144 7183 7188
* 6804 1
+ 4683 4682
= 7190 7191
* 6841 1
+ 4682 59
= 7193 7194
all 7195
spec 80 446 2016
spec 7196 590 7197
spec 7192 17 7198
subst 7172 7173 7144 7189 7199
refl 7169
law 7201
subst 7171 7164 7144 7200 7202
+ 1 7166
= 7167 7204
refl 7165
law 7206
subst 7205 2194 17 2228 7207
subst 7168 7169 7145 7203 7208
* 6805 1
+ 55 7190
= 7210 7211
spec 2240 6798 2241
spec 7212 17 7213
subst 7163 7165 7145 7209 7214
refl 7160
law 7216
subst 7162 7155 7145 7215 7217
+ 1 7157
= 7158 7219
refl 7156
law 7221
subst 7220 2194 17 2228 7222
subst 7159 7160 7146 7218 7223
* 7152 1
+ 55 7210
= 7225 7226
spec 2240 6799 2241
spec 7227 17 7228
subst 7154 7156 7146 7224 7229
= 7148 2166
refl 7147
law 7232
subst 7231 6791 6800 6927 7233
subst 7150 7151 7146 7230 7234
subst 7149 7147 7146 7235 7233
+ 17 4718
+ 17 4695
+ 7237 7238
* 112 597
+ 112 7240
+ 112 7177
+ 7241 7242
= 7243 1
+ 4718 7238
+ 17 7245
+ 7240 7242
+ 112 7247
= 7248 113
= 7247 1
+ 4718 4695
+ 17 7251
+ 7240 7177
+ 112 7253
= 7254 113
+ 7240 1
+ 1 7240
= 7256 7257
spec 15 4718 2016
spec 7258 4695 7259
refl 7252
law 7261
subst 7255 7251 7144 7260 7262
+ 7240 113
+ 112 7256
= 7264 7265
* 127 765
+ 7267 8
+ 7267 1
+ 5 7269
= 7268 7270
all 7271
spec 34 4718 2016
spec 7272 17 7273
spec 7266 4695 7274
subst 7250 7252 7145 7263 7275
refl 7246
law 7277
subst 7249 7245 7145 7276 7278
+ 7241 1
= 7280 7265
+ 2048 1
= 7282 2187
all 7283
spec 23 17 2016
spec 7284 4718 7285
spec 7281 7238 7286
subst 7244 7246 7146 7279 7287
+ 7237 7131
+ 7241 7134
= 7290 7280
= 7134 1
* 6929 17
* 6814 112
= 7294 1
+ 2194 4704
+ 2197 4706
= 7297 1
+ 17 4704
+ 112 4706
= 7300 113
refl 7299
law 7302
subst 7301 4704 4695 4712 7303
+ 1 4706
= 7297 7305
refl 7296
law 7307
subst 7306 2194 17 2228 7308
subst 7298 7299 7238 7304 7309
* 6814 1
+ 55 4683
= 7311 7312
spec 2240 446 2241
spec 7313 17 7314
subst 7295 7296 7238 7310 7315
= 7134 2166
refl 7131
law 7318
subst 7317 638 6929 6978 7319
subst 7292 7293 7238 7316 7320
refl 7289
law 7322
subst 7291 7131 7238 7321 7323
+ 1 7134
= 7135 7325
= 7133 1
* 6814 17
* 6883 112
= 7329 1
+ 2194 4731
+ 2197 5770
= 7332 1
+ 17 4731
+ 112 5770
= 7335 113
refl 7334
law 7337
subst 7336 4731 4718 5775 7338
= 7332 7184
refl 7331
law 7341
subst 7340 2194 17 2228 7342
subst 7333 7334 7237 7339 7343
* 6883 1
+ 55 4682
= 7345 7346
spec 2240 590 2241
spec 7347 17 7348
subst 7330 7331 7237 7344 7349
= 7133 2166
refl 7130
law 7352
subst 7351 848 6814 6920 7353
subst 7327 7328 7237 7350 7354
refl 7132
law 7356
subst 7326 7130 7237 7355 7357
subst 7143 7289 7239 7324 7358
subst 7143 7239 7146 7288 7359
subst 7143 7146 7147 7236 7360
subst 7136 6790 597 7142 7361
* 1022 1
+ 7363 7127
= 7364 7135
= 1 7123
+ 590 638
= 7367 597
imp 3347 1028
imp 2734 4444
imp 7370 89
imp 7371 89
imp 3355 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 3353 7386
imp 7387 89
imp 7369 7388
imp 7389 89
+ 597 848
= 7391 765
* 70 446
= 7393 112
imp 6113 7394
imp 1348 7395
imp 4797 7396
imp 7392 7397
imp 4865 7398
+ 765 1022
= 7400 798
= 2341 127
imp 6241 7402
imp 2430 7403
imp 4994 7404
imp 7401 7405
imp 4968 7406
all 7407
+ 798 1222
= 7409 1036
imp 6377 2432
imp 1112 7411
imp 1075 7412
imp 7410 7413
imp 5104 7414
all 7415
all 7416
imp 1146 1148
imp 3379 7418
imp 2734 7419
imp 3355 7420
imp 5265 7421
all 7422
all 7423
all 7424
imp 5279 1028
imp 5348 1152
imp 7427 89
imp 7428 89
imp 5324 7429
imp 7430 89
imp 7431 89
imp 5288 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 5286 7446
imp 7447 89
imp 7426 7448
imp 7449 89
imp 4835 1252
imp 3548 7451
imp 4811 7452
imp 7450 7453
all 7454
all 7455
all 7456
all 7457
= 5387 590
imp 7459 89
all 7460
imp 7461 89
imp 7462 1028
= 1030 1076
imp 7464 89
all 7465
imp 7466 89
= 1035 3514
imp 5435 1155
imp 7469 89
imp 7470 89
imp 7468 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
imp 7482 89
all 7483
imp 7484 89
imp 7467 7485
imp 7486 89
imp 7463 7487
imp 7488 89
= 1177 1047
imp 4914 1253
imp 7490 7491
imp 7489 7492
all 7493
all 7494
all 7495
all 7496
all 7497
spec 1262 597 2016
spec 7498 590 7499
spec 7458 127 7500
spec 7425 638 7501
spec 7417 17 7502
spec 7408 5 7503
spec 7399 5963 7504
mp 7390 7505 2016
= 7391 1
subst 7138 6790 6799 6924 6922
= 7391 3349
refl 7367
law 7510
subst 7509 638 6929 6978 7511
subst 7507 6933 6799 6948 7512
subst 7507 6799 6790 7508 7513
subst 7507 6790 597 2016 7514
mp 7368 7506 7515
mp 1348 7516 2016
mp 1372 7517 2016
mp 6004 7518 7110
refl 7116
law 7520
subst 7366 7116 17 7519 7521
* 848 1
+ 7133 7523
= 7524 7135
= 1 7126
= 6790 597
imp 3407 2375
imp 3438 2436
imp 7529 89
imp 7530 89
imp 2734 7531
imp 7532 89
imp 7533 89
imp 3414 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
imp 3412 7548
imp 7549 89
imp 7528 7550
imp 7551 89
= 3503 1222
imp 7553 89
all 7554
imp 7555 89
imp 7556 1028
= 2689 798
imp 7558 89
all 7559
imp 7560 89
= 6127 1084
imp 6152 1152
imp 7563 89
imp 7564 89
imp 3548 7565
imp 7566 89
imp 7567 89
imp 7562 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 7561 7582
imp 7583 89
imp 7557 7584
imp 7585 89
= 6792 765
* 6114 127
= 7588 112
imp 5154 7589
imp 6058 7590
imp 4797 7591
imp 7587 7592
imp 7586 7593
= 4866 1187
imp 7595 89
all 7596
imp 7597 89
imp 7598 4803
= 3503 1036
imp 7600 89
all 7601
imp 7602 89
= 6254 1047
imp 6314 4841
imp 7605 89
imp 7606 89
imp 4914 7607
imp 7608 89
imp 7609 89
imp 7604 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
imp 7603 7624
imp 7625 89
imp 7599 7626
imp 7627 89
+ 1222 597
= 7629 798
= 1373 127
imp 4623 7631
imp 2533 7632
imp 4994 7633
imp 7630 7634
imp 7628 7635
all 7636
= 5002 1321
imp 7638 89
all 7639
imp 7640 89
imp 7641 4871
= 4866 1179
imp 7643 89
all 7644
imp 7645 89
= 6389 1076
imp 6449 4944
imp 7648 89
imp 7649 89
imp 5050 7650
imp 7651 89
imp 7652 89
imp 7647 7653
imp 7654 89
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
imp 7646 7667
imp 7668 89
imp 7642 7669
imp 7670 89
+ 1187 765
= 7672 1036
imp 7015 2342
imp 2659 7674
imp 1075 7675
imp 7673 7676
imp 7671 7677
all 7678
all 7679
= 5162 1450
imp 7681 89
all 7682
imp 7683 89
imp 7684 5007
= 5002 1084
imp 7686 89
all 7687
imp 7688 89
= 6499 1038
imp 6559 5080
imp 7691 89
imp 7692 89
imp 5211 7693
imp 7694 89
imp 7695 89
imp 7690 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
imp 7689 7710
imp 7711 89
imp 7685 7712
imp 7713 89
imp 1146 2432
imp 3438 7715
imp 2734 7716
imp 3414 7717
imp 7714 7718
all 7719
all 7720
all 7721
= 5275 1085
imp 7723 89
all 7724
imp 7725 89
imp 7726 1028
= 5162 1047
imp 7728 89
all 7729
imp 7730 89
= 6609 2700
imp 5324 6672
imp 7733 89
imp 7734 89
imp 7732 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
imp 7731 7749
imp 7750 89
imp 7727 7751
imp 7752 89
imp 6152 1252
imp 3548 7754
imp 7562 7755
imp 7753 7756
all 7757
all 7758
all 7759
all 7760
spec 7498 848 7499
spec 7761 112 7762
spec 7722 446 7763
spec 7680 17 7764
spec 7637 1120 7765
spec 7594 1 7766
mp 7552 7767 2016
mp 7527 7768 2016
mp 1348 7769 2016
mp 6031 7770 7078
mp 4571 7771 2016
refl 7119
law 7773
subst 7526 7119 17 7772 7774
subst 7525 17 7119 7775 7357
subst 7365 17 7116 7522 7776
subst 7129 7132 5966 7362 7777
* 1 2096
* 112 446
* 5 7780
* 1 7781
* 446 590
* 112 7783
* 5 7784
* 1 7785
* 5 7177
* 1 7787
* 5 127
* 1 7789
* 127 446
* 5 7791
* 1 7792
* 127 7783
* 5 7794
* 1 7795
* 127 590
* 5 7797
* 1 7798
+ 7796 7799
+ 7793 7800
+ 7790 7801
+ 7788 7802
+ 7786 7803
+ 7782 7804
+ 7779 7805
= 1 7128
+ 7786 7788
+ 7782 7808
+ 7779 7809
+ 7802 7810
* 17 7783
* 5 7812
* 590 597
* 446 7814
* 17 7815
* 5 7816
* 446 597
* 17 7818
* 5 7819
+ 7817 7820
+ 7813 7821
+ 4696 7822
* 5 3063
* 17 7797
* 5 7825
* 127 7814
* 17 7827
* 5 7828
* 127 597
* 17 7830
* 5 7831
+ 7829 7832
+ 7826 7833
+ 7824 7834
+ 7823 7835
= 7836 1
+ 7788 7801
+ 7786 7838
+ 7782 7839
+ 7779 7840
+ 7790 7841
+ 7832 7822
+ 7829 7843
+ 7826 7844
+ 7824 7845
+ 4696 7846
= 7847 1
+ 7790 7840
+ 7779 7849
+ 4696 7845
+ 7824 7851
+ 7824 1
= 7852 7853
= 7851 1
+ 7790 7839
+ 7782 7856
+ 4696 7844
+ 7826 7858
+ 7826 1
= 7859 7860
= 7858 1
+ 7790 7838
+ 7786 7863
+ 4696 7843
+ 7829 7865
+ 7829 1
= 7866 7867
+ 7832 1
+ 4696 7869
+ 4696 1
+ 7832 7871
= 7870 7872
* 17 7177
+ 7874 8
+ 7874 1
+ 5 7876
= 7875 7877
all 7878
spec 34 7790 2016
spec 7879 7788 7880
spec 7873 7801 7881
refl 7864
law 7883
subst 7868 7863 7803 7882 7884
+ 4696 7867
+ 7829 7871
= 7886 7887
spec 7879 7786 7880
spec 7888 7838 7889
subst 7862 7864 7804 7885 7890
refl 7857
law 7892
subst 7861 7856 7804 7891 7893
+ 4696 7860
+ 7826 7871
= 7895 7896
spec 7879 7782 7880
spec 7897 7839 7898
subst 7855 7857 7805 7894 7899
refl 7850
law 7901
subst 7854 7849 7805 7900 7902
+ 4696 7853
+ 7824 7871
= 7904 7905
spec 7879 7779 7880
spec 7906 7840 7907
subst 7848 7850 7806 7903 7908
+ 7801 7810
+ 7790 7910
+ 7822 7835
+ 4696 7912
= 7913 7871
= 7912 1
+ 7788 7800
+ 7786 7916
+ 7782 7917
+ 7779 7918
+ 7793 7919
+ 7832 7821
+ 7829 7921
+ 7826 7922
+ 7824 7923
+ 7813 7924
= 7925 1
+ 7793 7918
+ 7779 7927
+ 7813 7923
+ 7824 7929
= 7930 7853
= 7929 1
+ 7793 7917
+ 7782 7933
+ 7813 7922
+ 7826 7935
= 7936 7860
= 7935 1
+ 7793 7916
+ 7786 7939
+ 7813 7921
+ 7829 7941
= 7942 7867
+ 7813 7869
+ 7813 1
+ 7832 7945
= 7944 7946
* 112 7814
* 17 7948
+ 7949 8
+ 7949 1
+ 5 7951
= 7950 7952
all 7953
spec 34 7793 2016
spec 7954 7788 7955
spec 7947 7800 7956
refl 7940
law 7958
subst 7943 7939 7838 7957 7959
+ 7813 7867
+ 7829 7945
= 7961 7962
spec 7954 7786 7955
spec 7963 7916 7964
subst 7938 7940 7839 7960 7965
refl 7934
law 7967
subst 7937 7933 7839 7966 7968
+ 7813 7860
+ 7826 7945
= 7970 7971
spec 7954 7782 7955
spec 7972 7917 7973
subst 7932 7934 7840 7969 7974
refl 7928
law 7976
subst 7931 7927 7840 7975 7977
+ 7813 7853
+ 7824 7945
= 7979 7980
spec 7954 7779 7955
spec 7981 7918 7982
subst 7926 7928 7841 7978 7983
+ 7800 7810
+ 7793 7985
+ 7821 7835
+ 7813 7987
= 7988 7945
= 7987 1
+ 7788 7799
+ 7786 7991
+ 7782 7992
+ 7779 7993
+ 7796 7994
+ 7832 7820
+ 7829 7996
+ 7826 7997
+ 7824 7998
+ 7817 7999
= 8000 1
+ 7796 7993
+ 7779 8002
+ 7817 7998
+ 7824 8004
= 8005 7853
= 8004 1
+ 7796 7992
+ 7782 8008
+ 7817 7997
+ 7826 8010
= 8011 7860
= 8010 1
+ 7796 7991
+ 7786 8014
+ 7817 7996
+ 7829 8016
= 8017 7867
+ 7817 7869
+ 7817 1
+ 7832 8020
= 8019 8021
* 597 765
* 590 8023
* 112 8024
* 17 8025
+ 8026 8
+ 8026 1
+ 5 8028
= 8027 8029
all 8030
spec 34 7796 2016
spec 8031 7788 8032
spec 8022 7799 8033
refl 8015
law 8035
subst 8018 8014 7916 8034 8036
+ 7817 7867
+ 7829 8020
= 8038 8039
spec 8031 7786 8032
spec 8040 7991 8041
subst 8013 8015 7917 8037 8042
refl 8009
law 8044
subst 8012 8008 7917 8043 8045
+ 7817 7860
+ 7826 8020
= 8047 8048
spec 8031 7782 8032
spec 8049 7992 8050
subst 8007 8009 7918 8046 8051
refl 8003
law 8053
subst 8006 8002 7918 8052 8054
+ 7817 7853
+ 7824 8020
= 8056 8057
spec 8031 7779 8032
spec 8058 7993 8059
subst 8001 8003 7919 8055 8060
+ 7799 7810
+ 7796 8062
+ 7820 7835
+ 7817 8064
= 8065 8020
= 8064 1
+ 7799 7809
+ 7779 8068
+ 7820 7834
+ 7824 8070
= 8071 7853
= 8070 1
+ 7799 7808
+ 7782 8074
+ 7820 7833
+ 7826 8076
= 8077 7860
= 8076 1
+ 7799 7788
+ 7786 8080
+ 7820 7832
+ 7829 8082
= 8083 7867
+ 7820 1
+ 1 7820
= 8085 8086
spec 15 7799 2016
spec 8087 7788 8088
refl 8081
law 8090
subst 8084 8080 7991 8089 8091
+ 7820 7867
+ 7829 8085
= 8093 8094
* 590 765
* 112 8096
* 17 8097
+ 8098 8
+ 8098 1
+ 5 8100
= 8099 8101
all 8102
spec 34 7799 2016
spec 8103 7786 8104
spec 8095 7788 8105
subst 8079 8081 7992 8092 8106
refl 8075
law 8108
subst 8078 8074 7992 8107 8109
+ 7820 7860
+ 7826 8085
= 8111 8112
spec 8103 7782 8104
spec 8113 7808 8114
subst 8073 8075 7993 8110 8115
refl 8069
law 8117
subst 8072 8068 7993 8116 8118
+ 7820 7853
+ 7824 8085
= 8120 8121
spec 8103 7779 8104
spec 8122 7809 8123
subst 8067 8069 7994 8119 8124
refl 8063
law 8126
subst 8066 8062 7994 8125 8127
+ 7821 1
+ 7817 8085
= 8129 8130
+ 8026 5
+ 8132 1
= 8133 8027
all 8134
spec 23 7796 2016
spec 8135 7799 8136
spec 8131 7810 8137
subst 7990 8063 7995 8128 8138
subst 7990 7995 7919 8061 8139
refl 7986
law 8141
subst 7989 7985 7919 8140 8142
+ 7822 1
+ 7813 8129
= 8144 8145
+ 7949 5
+ 8147 1
= 8148 7950
all 8149
spec 23 7793 2016
spec 8150 7800 8151
spec 8146 7810 8152
subst 7915 7986 7920 8143 8153
subst 7915 7920 7841 7984 8154
refl 7911
law 8156
subst 7914 7910 7841 8155 8157
+ 7823 1
+ 4696 8144
= 8159 8160
+ 7874 5
+ 8162 1
= 8163 7875
all 8164
spec 23 7790 2016
spec 8165 7801 8166
spec 8161 7810 8167
subst 7837 7911 7842 8158 8168
subst 7837 7842 7806 7909 8169
+ 7802 7120
+ 7823 7127
= 8172 8159
= 7127 1
+ 7779 7788
* 6929 8175
+ 7824 7832
* 6814 8177
= 8178 1
+ 7782 7786
+ 8175 8180
+ 7826 7829
+ 8177 8182
= 8183 1
+ 7788 8180
+ 7779 8185
+ 7832 8182
+ 7824 8187
= 8188 7853
= 8187 1
+ 7788 7786
+ 7782 8191
+ 7832 7829
+ 7826 8193
= 8194 7860
+ 1 7832
= 7869 8196
spec 15 7788 2016
spec 8197 7786 8198
refl 8192
law 8200
subst 8195 8191 7808 8199 8201
+ 7832 7860
+ 7826 7869
= 8203 8204
* 446 765
* 112 8206
* 17 8207
+ 8208 8
+ 8208 1
+ 5 8210
= 8209 8211
all 8212
spec 34 7788 2016
spec 8213 7782 8214
spec 8205 7786 8215
subst 8190 8192 7809 8202 8216
refl 8186
law 8218
subst 8189 8185 7809 8217 8219
+ 8177 1
+ 7824 7869
= 8221 8222
* 17 7780
+ 8224 5
+ 8225 1
+ 8224 8
= 8226 8227
all 8228
spec 23 7779 2016
spec 8229 7788 8230
spec 8223 8180 8231
subst 8184 8186 7810 8220 8232
* 51 8175
* 446 8175
+ 8234 8235
* 51 8177
* 590 8177
+ 8237 8238
= 8239 1
+ 8175 8235
+ 8177 8238
= 8242 8221
= 8238 1
* 446 7779
* 446 7788
+ 8245 8246
* 590 7824
* 590 7832
+ 8248 8249
= 8250 1
+ 7782 8246
+ 7826 8249
= 8253 7860
= 8249 1
* 446 7787
* 1 8256
* 590 7831
* 5 8258
= 8259 59
= 8258 1
* 446 7177
* 5 8262
* 590 7830
* 17 8264
= 8265 70
= 8264 1
* 7780 590
* 7797 1
* 127 4683
= 8269 8270
* 4729 1
* 446 59
= 8272 8273
all 8274
spec 86 112 2016
spec 8275 446 8276
spec 8271 590 8277
* 446 112
* 8279 590
* 590 127
* 8281 597
= 8282 5759
spec 4710 112 4711
refl 8280
law 8285
subst 8283 8279 7780 8284 8286
= 1 8282
* 8281 1
* 590 2122
= 8289 8290
spec 4746 112 4747
spec 8291 590 8292
subst 8288 8280 8262 8293 8286
subst 8267 8280 8268 8287 8294
subst 8267 8268 7784 8278 8295
refl 8263
law 8297
subst 8266 8262 7784 8296 8298
* 4716 7177
spec 4721 7177 4727
* 4729 7177
* 4731 7830
* 1 7830
= 8303 8304
refl 8302
law 8306
subst 8305 4729 4716 4734 8307
= 1 8303
spec 4741 7177 4748
subst 8309 8302 8256 8310 8307
subst 8261 8302 8300 8308 8311
subst 8261 8300 8263 8301 8312
subst 8261 8263 7785 8299 8313
refl 8257
law 8315
subst 8260 8256 7785 8314 8316
* 1 446
* 8318 7787
* 5779 1
* 5 4683
= 8320 8321
spec 86 1 2016
spec 85 446 8323
spec 8322 7787 8324
* 446 1
* 8326 7787
* 5787 7831
* 1 7831
= 8328 8329
spec 4710 1 4711
refl 8327
law 8332
subst 8330 8326 8318 8331 8333
= 1 8328
* 5787 1
* 590 59
= 8336 8337
spec 4746 1 4747
spec 8338 7787 8339
subst 8335 8327 8246 8340 8333
subst 8255 8327 8319 8334 8341
subst 8255 8319 8257 8325 8342
subst 8255 8257 7786 8317 8343
refl 8252
law 8345
subst 8254 8246 7786 8344 8346
+ 1 8249
= 8250 8348
= 8248 1
* 446 2096
* 1 8351
* 590 3063
* 5 8353
= 8354 59
= 8353 1
* 5 8279
* 17 8281
= 8358 70
refl 8357
law 8360
subst 8359 8279 7780 8284 8361
* 4716 112
spec 4721 112 4727
* 4729 112
* 4731 127
= 8366 2209
refl 8365
law 8368
subst 8367 4729 4716 4734 8369
= 1 8366
spec 4741 112 4748
subst 8371 8365 8351 8372 8369
subst 8356 8365 8363 8370 8373
subst 8356 8363 8357 8364 8374
subst 8356 8357 7781 8362 8375
refl 8352
law 8377
subst 8355 8351 7781 8376 8378
* 8318 2096
spec 8322 2096 8324
* 8326 2096
* 5787 3063
* 1 3063
= 8383 8384
refl 8382
law 8386
subst 8385 8326 8318 8331 8387
= 1 8383
spec 8338 2096 8339
subst 8389 8382 8245 8390 8387
subst 8350 8382 8380 8388 8391
subst 8350 8380 8352 8381 8392
subst 8350 8352 7782 8379 8393
refl 8247
law 8395
subst 8349 8245 7782 8394 8396
subst 8251 8252 8180 8347 8397
* 590 7853
+ 8248 4683
= 8399 8400
* 597 8
+ 4742 4682
= 8402 8403
all 8404
spec 74 446 2016
spec 8405 7779 8406
spec 8401 7788 8407
subst 8244 8247 8180 8398 8408
refl 8241
law 8410
subst 8243 8235 8180 8409 8411
+ 1 8238
= 8239 8413
= 8237 1
* 51 7779
* 51 7788
+ 8416 8417
* 51 7824
* 51 7832
+ 8419 8420
= 8421 1
+ 7779 8417
+ 7824 8420
= 8424 7853
spec 56 7788 2016
refl 8423
law 8427
subst 8425 8417 7788 8426 8428
+ 1 8420
= 8421 8430
spec 56 7779 2016
refl 8418
law 8433
subst 8431 8416 7779 8432 8434
subst 8422 8423 8175 8429 8435
* 51 7853
+ 8419 55
= 8437 8438
* 51 8
+ 244 55
= 8440 8441
all 8442
spec 74 51 2016
spec 8443 7779 8444
spec 8439 7788 8445
subst 8415 8418 8175 8436 8446
refl 8236
law 8448
subst 8414 8234 8175 8447 8449
subst 8240 8241 8181 8412 8450
spec 7313 8175 7314
subst 8179 8236 8181 8451 8452
subst 8179 8181 7810 8233 8453
* 6929 7119
* 6814 7126
= 8456 7311
= 7126 1
* 1 5779
+ 64 8459
* 8460 112
* 5 5781
+ 4700 8462
* 8463 127
= 8464 1
* 64 112
* 8459 112
+ 8466 8467
* 4700 127
* 8462 127
+ 8469 8470
= 8471 1
+ 7779 8467
+ 7824 8470
= 8474 7853
= 8470 1
* 5779 112
* 1 8477
* 5781 127
* 5 8479
= 8480 59
= 8479 1
* 5 4706
* 597 127
* 17 8484
= 8485 70
spec 5773 112 5774
refl 8483
law 8488
subst 8486 4706 7177 8487 8489
spec 5784 112 5785
subst 8482 8483 7787 8490 8491
refl 8478
law 8493
subst 8481 8477 7787 8492 8494
* 8462 1
* 5 5782
= 8496 8497
spec 85 5779 8323
spec 8498 112 8499
subst 8476 8478 7788 8495 8500
refl 8473
law 8502
subst 8475 8467 7788 8501 8503
+ 1 8470
= 8471 8505
* 4700 1
* 5 70
= 8507 8508
spec 85 5 8323
spec 8509 112 8510
refl 8468
law 8512
subst 8506 8466 7779 8511 8513
subst 8472 8473 8175 8504 8514
* 8463 1
+ 8507 8496
= 8516 8517
+ 2090 5
* 8519 1
+ 4762 59
= 8520 8521
all 8522
spec 80 64 2016
spec 8523 8459 8524
spec 8518 112 8525
subst 8465 8468 8175 8515 8526
= 7126 2209
= 7125 1
+ 5 5779
* 8530 1
+ 17 5781
* 8532 5
= 8533 1
+ 59 8320
* 5781 5
+ 69 8536
= 8537 1
+ 64 8320
+ 4700 8536
+ 4700 1
= 8540 8541
= 8536 1
* 5 4709
* 5 597
* 17 8545
= 8546 1
* 64 590
spec 8509 590 8510
* 69 597
= 8550 5759
= 70 2089
spec 66 5 2016
spec 8552 1 8553
refl 2341
law 8555
subst 8551 59 64 8554 8556
= 1 8550
spec 4725 1 4726
spec 84 590 8559
subst 8558 2341 8544 8560 8556
subst 8547 2341 8548 8557 8561
subst 8547 8548 8459 8549 8562
* 17 4742
= 8564 70
spec 5773 1 5774
refl 8321
law 8567
subst 8565 4683 4709 8566 8568
spec 5784 1 5785
subst 8543 8321 8544 8569 8570
subst 8543 8544 8459 8563 8571
refl 8539
law 8573
subst 8542 8320 8459 8572 8574
+ 1 8536
= 8537 8576
refl 8535
law 8578
subst 8577 59 64 8554 8579
subst 8538 8539 8460 8575 8580
* 8532 1
+ 70 5782
= 8582 8583
spec 3119 5779 3120
spec 8584 1 8585
subst 8534 8535 8460 8581 8586
= 7125 64
= 5966 1
* 6814 5
* 6883 17
= 8591 1
+ 244 5787
+ 2194 5789
= 8594 1
+ 5 5787
+ 17 5789
= 8597 25
refl 8596
law 8599
subst 8598 5787 5779 5792 8600
+ 1 5789
= 8594 8602
spec 56 5 2016
refl 8593
law 8605
subst 8603 244 5 8604 8606
subst 8595 8596 8530 8601 8607
spec 7347 5 7348
subst 8592 8593 8530 8608 8609
= 5966 2089
refl 1120
law 8612
subst 8611 848 6814 6920 8613
subst 8589 8590 8530 8610 8614
refl 7118
law 8616
subst 8588 1120 8530 8615 8617
subst 8529 8531 8460 8587 8618
subst 8528 7118 8460 8619 7774
subst 8458 8461 8175 8527 8620
refl 8455
law 8622
subst 8457 7119 8175 8621 8623
* 1 7126
= 7127 8625
refl 7120
law 8627
subst 8626 638 6929 6978 8628
subst 8174 8455 8176 8624 8629
subst 8174 8176 7810 8454 8630
refl 8171
law 8632
subst 8173 7120 7810 8631 8633
+ 1 7127
= 7128 8635
= 7124 1
+ 7790 7793
* 6814 8638
+ 4696 7813
* 6883 8640
= 8641 1
+ 8638 7800
+ 8640 1
+ 4696 7945
= 8644 8645
spec 8165 7793 8166
spec 8646 7800 8647
* 51 8638
* 590 8638
+ 8649 8650
* 51 8640
* 597 8640
+ 8652 8653
= 8654 1
+ 8638 8650
+ 8640 8653
= 8657 8644
= 8653 1
+ 7799 7796
spec 8087 7796 8088
* 590 7790
* 590 7793
+ 8662 8663
* 597 4696
* 597 7813
+ 8665 8666
= 8667 1
+ 7799 8663
+ 7820 8666
= 8670 8085
= 8666 1
* 590 7792
* 1 8673
* 597 7812
* 5 8675
= 8676 59
= 8675 1
* 590 7791
* 5 8679
* 597 7783
* 17 8681
= 8682 70
= 8681 1
* 590 446
* 127 8685
* 597 590
* 446 8687
= 8688 8326
spec 5773 446 5774
refl 8686
law 8691
subst 8689 8685 7783 8690 8692
* 7797 446
* 7818 1
* 446 4682
= 8695 8696
all 8338
spec 86 127 2016
spec 8698 590 8699
spec 8697 446 8700
* 8281 446
* 597 446
* 8703 590
= 8704 4709
spec 5773 127 5774
refl 8702
law 8707
subst 8705 8281 7797 8706 8708
= 1 8704
* 8703 1
* 597 8326
= 8711 8712
spec 5804 127 5805
spec 8713 446 8714
subst 8710 8702 8679 8715 8708
subst 8684 8702 8694 8709 8716
subst 8684 8694 8686 8701 8717
subst 8684 8686 7794 8693 8718
refl 8680
law 8720
subst 8683 8679 7794 8719 8721
* 5779 7791
spec 5784 7791 5785
* 5787 7791
* 5789 7783
* 1 7783
= 8726 8727
refl 8725
law 8729
subst 8728 5787 5779 5792 8730
= 1 8726
spec 5799 7791 5806
subst 8732 8725 8673 8733 8730
subst 8678 8725 8723 8731 8734
subst 8678 8723 8680 8724 8735
subst 8678 8680 7795 8722 8736
refl 8674
law 8738
subst 8677 8673 7795 8737 8739
* 4709 7792
* 8545 1
* 5 4682
= 8742 8743
spec 85 590 8323
spec 8744 7792 8745
* 4683 7792
* 4742 7812
* 1 7812
= 8748 8749
refl 8747
law 8751
subst 8750 4683 4709 8566 8752
= 1 8748
spec 5804 1 5805
spec 4745 7792 8755
subst 8754 8747 8663 8756 8752
subst 8672 8747 8741 8753 8757
subst 8672 8741 8674 8746 8758
subst 8672 8674 7796 8740 8759
refl 8669
law 8761
subst 8671 8663 7796 8760 8762
+ 1 8666
= 8667 8764
= 8665 1
* 590 7789
* 1 8767
* 597 4695
* 5 8769
= 8770 59
= 8769 1
* 5 8281
* 17 8703
= 8774 70
refl 8773
law 8776
subst 8775 8281 7797 8706 8777
* 5779 127
spec 5784 127 5785
* 5787 127
* 5789 446
= 8782 8318
refl 8781
law 8784
subst 8783 5787 5779 5792 8785
= 1 8782
spec 5799 127 5806
subst 8787 8781 8767 8788 8785
subst 8772 8781 8779 8786 8789
subst 8772 8779 8773 8780 8790
subst 8772 8773 7798 8778 8791
refl 8768
law 8793
subst 8771 8767 7798 8792 8794
* 4709 7789
spec 8744 7789 8745
* 4683 7789
* 4742 4695
* 1 4695
= 8799 8800
refl 8798
law 8802
subst 8801 4683 4709 8566 8803
= 1 8799
spec 4745 7789 8755
subst 8805 8798 8662 8806 8803
subst 8766 8798 8796 8804 8807
subst 8766 8796 8768 8797 8808
subst 8766 8768 7799 8795 8809
refl 8664
law 8811
subst 8765 8662 7799 8810 8812
subst 8668 8669 8660 8763 8813
* 597 7871
+ 8665 4682
= 8815 8816
* 765 8
* 765 1
+ 5800 8819
= 8818 8820
all 8821
spec 74 590 2016
spec 8822 7790 8823
spec 8817 7793 8824
subst 8659 8664 8660 8814 8825
subst 8659 8660 7800 8661 8826
refl 8656
law 8828
subst 8658 8650 7800 8827 8829
+ 1 8653
= 8654 8831
= 8652 1
* 51 7790
* 51 7793
+ 8834 8835
* 51 4696
* 51 7813
+ 8837 8838
= 8839 1
+ 7790 8835
+ 4696 8838
= 8842 7871
spec 56 7793 2016
refl 8841
law 8845
subst 8843 8835 7793 8844 8846
+ 1 8838
= 8839 8848
spec 56 7790 2016
refl 8836
law 8851
subst 8849 8834 7790 8850 8852
subst 8840 8841 8638 8847 8853
* 51 7871
+ 8837 55
= 8855 8856
spec 8443 7790 8444
spec 8857 7793 8858
subst 8833 8836 8638 8854 8859
refl 8651
law 8861
subst 8832 8649 8638 8860 8862
subst 8655 8656 8643 8830 8863
spec 7347 8638 7348
subst 8642 8651 8643 8864 8865
subst 8642 8643 7802 8648 8866
* 6814 7116
* 6883 7123
= 8869 7345
= 7123 1
* 1 4716
+ 64 8872
* 8873 127
+ 4700 5755
* 8875 446
= 8876 1
* 64 127
* 8872 127
+ 8878 8879
* 5755 446
+ 4761 8881
= 8882 1
+ 7790 8879
+ 4696 8881
= 8885 7871
= 8881 1
* 4716 127
* 1 8888
* 4718 446
* 5 8890
= 8891 59
= 8890 1
* 446 127
* 5 8894
* 17 8685
= 8896 70
spec 4710 127 4711
refl 8895
law 8899
subst 8897 8894 7791 8898 8900
spec 4721 127 4727
subst 8893 8895 7792 8901 8902
refl 8889
law 8904
subst 8892 8888 7792 8903 8905
* 5755 1
* 5 4719
= 8907 8908
spec 85 4716 8323
spec 8909 127 8910
subst 8887 8889 7793 8906 8911
refl 8884
law 8913
subst 8886 8879 7793 8912 8914
+ 1 8881
= 8882 8916
spec 8509 127 8510
refl 8880
law 8919
subst 8917 8878 7790 8918 8920
subst 8883 8884 8638 8915 8921
* 8875 1
+ 8507 8907
= 8923 8924
spec 8523 8872 8524
spec 8925 127 8926
subst 8877 8880 8638 8922 8927
= 7123 8318
= 7122 1
+ 1 8318
* 5 8931
* 17 8530
= 8933 1
* 5 8318
+ 59 8935
* 17 5779
+ 69 8937
= 8938 1
+ 64 8935
+ 4700 8937
= 8941 8541
= 8937 1
* 64 446
spec 8509 446 8510
= 4687 4709
refl 1373
law 8947
subst 8946 59 64 8554 8948
= 1 4687
spec 84 446 8559
subst 8950 1373 8935 8951 8948
subst 8943 1373 8944 8949 8952
subst 8943 8944 8872 8945 8953
refl 8940
law 8955
subst 8942 8935 8872 8954 8956
+ 1 8937
= 8938 8958
refl 8936
law 8960
subst 8959 59 64 8554 8961
subst 8939 8940 8873 8957 8962
spec 3104 1 3105
spec 72 8318 8964
subst 8934 8936 8873 8963 8965
= 7122 70
= 1120 1
* 6929 1
= 8590 1
+ 55 8326
= 8593 1
+ 1 8326
= 8596 8
refl 8973
law 8975
subst 8974 8326 8318 8331 8976
+ 1 5787
= 8593 8978
spec 56 1 2016
refl 8971
law 8981
subst 8979 55 1 8980 8982
subst 8972 8973 8931 8977 8983
spec 7313 1 7314
subst 8970 8971 8931 8984 8985
= 1120 64
refl 5963
law 8988
subst 8987 638 6929 6978 8989
subst 8968 8969 8931 8986 8990
refl 7115
law 8992
subst 8967 5963 8931 8991 8993
subst 8930 8932 8873 8966 8994
subst 8929 7115 8873 8995 7521
subst 8871 8874 8638 8928 8996
refl 8868
law 8998
subst 8870 7116 8638 8997 8999
* 1 7123
= 7124 9001
refl 7117
law 9003
subst 9002 848 6814 6920 9004
subst 8637 8868 8639 9000 9005
subst 8637 8639 7802 8867 9006
refl 7121
law 9008
subst 8636 7117 7802 9007 9009
subst 7129 8171 7811 8634 9010
subst 7129 7811 7806 8170 9011
subst 7807 7121 7806 9012 9009
* 5 7783
* 1 9014
+ 9015 8459
+ 8872 9016
+ 64 9017
+ 112 127
* 9018 9019
* 17 7814
* 5 9021
+ 9022 8462
+ 5755 9023
+ 4700 9024
+ 127 446
* 9025 9026
= 9027 1
+ 7779 7790
+ 9029 7840
+ 7824 4696
+ 9031 7845
= 9032 1
+ 9031 1
= 9034 7905
spec 8229 7790 8230
spec 9035 7840 9036
subst 9033 7850 7806 7903 9037
* 64 9019
* 9017 9019
+ 9039 9040
* 4700 9026
* 9024 9026
+ 9042 9043
= 9044 1
+ 9029 9040
+ 9031 9043
= 9047 9034
= 9043 1
+ 7782 7793
+ 9050 7917
+ 7826 7813
+ 9052 7922
= 9053 1
+ 9052 1
= 9055 7971
* 112 7818
* 17 9057
+ 9058 5
+ 9059 1
+ 9058 8
= 9060 9061
all 9062
spec 23 7782 2016
spec 9063 7793 9064
spec 9056 7917 9065
subst 9054 7934 7840 7969 9066
* 8872 9019
* 9016 9019
+ 9068 9069
* 5755 9026
* 9023 9026
+ 9071 9072
= 9073 1
+ 9050 9069
+ 9052 9072
= 9076 9055
= 9072 1
+ 7786 7796
+ 9079 7991
+ 7829 7817
+ 9081 7996
= 9082 1
+ 9081 1
= 9084 8039
* 446 8023
* 112 9086
* 17 9087
+ 9088 5
+ 9089 1
+ 9088 8
= 9090 9091
all 9092
spec 23 7786 2016
spec 9093 7796 9094
spec 9085 7991 9095
subst 9083 8015 7917 8037 9096
* 9015 9019
* 8459 9019
+ 9098 9099
* 9022 9026
* 8462 9026
+ 9101 9102
= 9103 1
+ 9079 9099
+ 9081 9102
= 9106 9084
= 9102 1
* 8459 127
+ 8467 9109
* 8462 446
+ 8470 9111
= 9112 1
+ 7788 9109
+ 7832 9111
= 9115 7869
= 9111 1
* 1 8779
* 5781 446
* 5 9119
= 9120 59
= 9119 1
subst 9122 8773 7798 8778 8780
refl 9118
law 9124
subst 9121 8779 7798 9123 9125
spec 8498 127 8499
subst 9117 9118 7799 9126 9127
refl 9114
law 9129
subst 9116 9109 7799 9128 9130
+ 1 9111
= 9112 9132
refl 9110
law 9134
subst 9133 8467 7788 8501 9135
subst 9113 9114 7991 9131 9136
* 8462 128
+ 8470 8496
= 9138 9139
* 112 765
* 17 9141
* 9142 8
* 9142 5
* 9142 1
+ 9144 9145
= 9143 9146
all 9147
spec 74 8459 2016
spec 9148 112 9149
spec 9140 127 9150
subst 9108 9110 7991 9137 9151
refl 9105
law 9153
subst 9107 9099 7991 9152 9154
+ 1 9102
= 9103 9156
= 9101 1
* 9015 112
* 9015 127
+ 9159 9160
* 9022 127
* 9022 446
+ 9162 9163
= 9164 1
+ 7786 9160
+ 7829 9163
= 9167 7867
= 9163 1
* 9014 127
* 1 9170
* 9021 446
* 5 9172
= 9173 59
= 9172 1
* 7783 127
* 5 9176
* 7814 446
* 17 9178
= 9179 70
= 9178 1
* 446 7797
* 590 7818
= 9183 1
* 7791 590
* 7783 1
* 446 4683
= 9186 9187
spec 8698 446 8699
spec 9188 590 9189
* 8894 590
* 8685 597
= 9192 5759
refl 9191
law 9194
subst 9193 8894 7791 8898 9195
= 1 9192
* 8685 1
* 590 8326
= 9198 9199
spec 4746 127 4747
spec 9200 590 9201
subst 9197 9191 9182 9202 9195
subst 9184 9191 9185 9196 9203
subst 9184 9185 7794 9190 9204
* 446 8281
* 590 8703
= 9207 4683
refl 9206
law 9209
subst 9208 8281 7797 8706 9210
* 7814 1
* 590 4682
= 9212 9213
spec 4746 590 4747
spec 9214 127 9215
subst 9181 9206 9182 9211 9216
subst 9181 9182 7794 9205 9217
refl 9177
law 9219
subst 9180 9176 7794 9218 9220
* 9021 1
* 17 9212
= 9222 9223
spec 4725 7783 4726
spec 9224 127 9225
subst 9175 9177 7795 9221 9226
refl 9171
law 9228
subst 9174 9170 7795 9227 9229
* 9022 1
* 5 9222
= 9231 9232
spec 85 9014 8323
spec 9233 127 9234
subst 9169 9171 7796 9230 9235
refl 9166
law 9237
subst 9168 9160 7796 9236 9238
+ 1 9163
= 9164 9240
= 9162 1
* 9014 112
* 1 9243
* 9021 127
* 5 9245
= 9246 59
= 9245 1
* 7783 112
* 5 9249
* 7814 127
* 17 9251
= 9252 70
= 9251 1
* 446 4706
* 590 8484
= 9256 4683
refl 9255
law 9258
subst 9257 4706 7177 8487 9259
spec 9214 112 9215
subst 9254 9255 8262 9260 9261
subst 9254 8262 7784 8296 9262
refl 9250
law 9264
subst 9253 9249 7784 9263 9265
spec 9224 112 9225
subst 9248 9250 7785 9266 9267
refl 9244
law 9269
subst 9247 9243 7785 9268 9270
spec 9233 112 9234
subst 9242 9244 7786 9271 9272
refl 9161
law 9274
subst 9241 9159 7786 9273 9275
subst 9165 9166 9079 9239 9276
* 9022 128
+ 9162 9231
= 9278 9279
* 112 8023
* 17 9281
* 9282 8
* 9282 5
* 9282 1
+ 9284 9285
= 9283 9286
all 9287
spec 74 9015 2016
spec 9288 112 9289
spec 9280 127 9290
subst 9158 9161 9079 9277 9291
refl 9100
law 9293
subst 9157 9098 9079 9292 9294
subst 9104 9105 9080 9155 9295
* 9023 1
+ 9231 8496
= 9297 9298
+ 9282 5
* 9300 1
+ 9285 59
= 9301 9302
all 9303
spec 80 9015 2016
spec 9304 8459 9305
spec 9299 9019 9306
subst 9078 9100 9080 9296 9307
subst 9078 9080 7917 9097 9308
refl 9075
law 9310
subst 9077 9069 7917 9309 9311
+ 1 9072
= 9073 9313
= 9071 1
* 8872 112
+ 9316 8879
* 5755 127
+ 9318 8881
= 9319 1
+ 7782 8879
+ 7826 8881
= 9322 7860
refl 9321
law 9324
subst 9323 8879 7793 8912 9325
= 9319 8916
= 9318 1
* 1 8363
* 4718 127
* 5 9330
= 9331 59
= 9330 1
subst 9333 8357 7781 8362 8364
refl 9329
law 9335
subst 9332 8363 7781 9334 9336
spec 8909 112 8910
subst 9328 9329 7782 9337 9338
refl 9317
law 9340
subst 9327 9316 7782 9339 9341
subst 9320 9321 9050 9326 9342
* 5755 128
+ 9318 8907
= 9344 9345
* 17 7240
* 9347 8
* 9347 5
* 9347 1
+ 9349 9350
= 9348 9351
all 9352
spec 74 8872 2016
spec 9353 112 9354
spec 9346 127 9355
subst 9315 9317 9050 9343 9356
refl 9070
law 9358
subst 9314 9068 9050 9357 9359
subst 9074 9075 9051 9312 9360
* 9024 1
+ 8907 9297
= 9362 9363
+ 9347 5
* 9365 1
+ 9350 59
= 9366 9367
all 9368
spec 80 8872 2016
spec 9369 9016 9370
spec 9364 9019 9371
subst 9049 9070 9051 9361 9372
subst 9049 9051 7840 9067 9373
refl 9046
law 9375
subst 9048 9040 7840 9374 9376
+ 1 9043
= 9044 9378
= 9042 1
+ 8466 8878
+ 8469 4761
= 9382 1
+ 7779 8878
+ 7824 4761
= 9385 7853
refl 9384
law 9387
subst 9386 8878 7790 8918 9388
+ 1 4761
= 9382 9390
refl 9381
law 9392
subst 9391 8466 7779 8511 9393
subst 9383 9384 9029 9389 9394
* 4700 128
+ 8469 8507
= 9396 9397
* 2090 8
* 2090 5
+ 9400 4762
= 9399 9401
all 9402
spec 74 64 2016
spec 9403 112 9404
spec 9398 127 9405
subst 9380 9381 9029 9395 9406
refl 9041
law 9408
subst 9379 9039 9029 9407 9409
subst 9045 9046 9030 9377 9410
* 9025 1
+ 8507 9362
= 9412 9413
spec 8523 9017 8524
spec 9414 9019 9415
subst 9028 9041 9030 9411 9416
subst 9028 9030 7806 9038 9417
* 9018 1800
* 9025 1728
= 9420 9412
+ 1 446
= 2051 9422
spec 15 127 2016
spec 9423 112 9424
refl 9419
law 9426
subst 9421 1800 9019 9425 9427
* 1 1728
= 7113 9429
= 7112 1
* 8530 8931
* 8532 8530
= 9433 1
+ 8873 9016
+ 8875 1
+ 5755 1
+ 4700 9437
= 9436 9438
+ 8519 1
+ 2090 8
= 9440 9441
all 9442
spec 23 64 2016
spec 9443 8872 9444
spec 9439 9016 9445
* 5779 8931
+ 8932 9447
* 5781 8530
+ 8933 9449
= 9450 1
+ 8873 9447
+ 8875 9449
= 9453 9436
= 9449 1
+ 8459 9015
+ 8462 1
+ 1 8462
= 9457 9458
spec 15 8459 2016
spec 9459 9015 9460
* 5779 8318
+ 8320 9462
* 5781 5779
+ 8536 9464
= 9465 1
+ 8459 9462
+ 8462 9464
= 9468 9457
= 9464 1
* 5 8727
* 5 7814
* 17 9472
= 9473 1
* 64 7783
spec 8509 7783 8510
* 59 7783
* 69 7814
* 1 7814
= 9478 9479
refl 9477
law 9481
subst 9480 59 64 8554 9482
= 1 9478
spec 84 7783 8559
subst 9484 9477 9471 9485 9482
subst 9474 9477 9475 9483 9486
subst 9474 9475 9015 9476 9487
* 590 8318
* 5 9489
* 597 5779
* 17 9491
= 9492 70
= 9491 1
* 1 8685
* 5 8687
= 9496 59
refl 9495
law 9498
subst 9497 8685 7783 8690 9499
* 4709 446
spec 8744 446 8745
* 4683 446
* 4742 590
= 9504 4709
refl 9503
law 9506
subst 9505 4683 4709 8566 9507
= 1 9504
spec 4745 446 8755
subst 9509 9503 9489 9510 9507
subst 9494 9503 9501 9508 9511
subst 9494 9501 9495 9502 9512
subst 9494 9495 8727 9500 9513
refl 9490
law 9515
subst 9493 9489 8727 9514 9516
spec 5784 8318 5785
subst 9470 9490 9471 9517 9518
subst 9470 9471 9015 9488 9519
refl 9467
law 9521
subst 9469 9462 9015 9520 9522
+ 1 9464
= 9465 9524
refl 9463
law 9526
subst 9525 8320 8459 8572 9527
subst 9466 9467 9456 9523 9528
* 5781 8
+ 8536 5782
= 9530 9531
* 9141 8
* 9141 5
* 9141 1
+ 9534 9535
= 9533 9536
all 9537
spec 74 5779 2016
spec 9538 1 9539
spec 9532 8318 9540
subst 9455 9463 9456 9529 9541
subst 9455 9456 9016 9461 9542
refl 9452
law 9544
subst 9454 9447 9016 9543 9545
+ 1 9449
= 9450 9547
refl 9448
law 9549
subst 9548 8932 8873 8966 9550
subst 9451 9452 9435 9546 9551
spec 8584 8931 8585
subst 9434 9448 9435 9552 9553
subst 9434 9435 9018 9446 9554
* 8530 5963
* 8532 1120
= 9557 8582
refl 9556
law 9559
subst 9558 5963 8931 8991 9560
* 1 1120
= 7112 9562
refl 5964
law 9564
subst 9563 1120 8530 8615 9565
subst 9431 9556 9432 9561 9566
subst 9431 9432 9018 9555 9567
refl 5965
law 9569
subst 9430 5964 9018 9568 9570
subst 7114 9419 9020 9428 9571
subst 7114 9020 7806 9418 9572
subst 7114 7806 7121 9013 9573
subst 7114 7121 5966 7778 9574
mp 5967 7111 9575
mp 5962 2016 9576
intro 9577
gen 9578
mp 4573 4574 9579
intro 9580
dne 9581
mp 5929 2016 9582
intro 9583
gen 9584
mp 4573 4574 9585
intro 9586
dne 9587
mp 5896 2016 9588
intro 9589
gen 9590
mp 4573 4574 9591
intro 9592
dne 9593
intro 9594
intro 9595
intro 9596
gen 9597
gen 9598
gen 9599
gen 9600
gen 9601
mp 1766 5871 9602
intro 9603
spec 181 590 2016
= 3349 5
imp 9606 89
all 9607
imp 9608 89
= 2689 5
imp 9610 89
all 9611
imp 9612 89
imp 9609 9613
imp 3347 9614
= 3503 17
imp 9616 89
all 9617
imp 9618 89
= 3503 5
imp 9620 89
all 9621
imp 9622 89
imp 108 9623
imp 9619 9624
all 9625
spec 125 848 2016
spec 9626 446 9627
spec 9615 590 9628
mp 1027 9629 2016
spec 1032 112 2016
mp 1178 9631 2016
intro 9632
mp 1034 9630 9633
mp 4435 9605 9634
intro 9635
dne 9636
intro 9637
mp 1029 2016 9638
+ 765 590
= 9640 798
imp 5154 2433
imp 9642 89
imp 9643 89
imp 2430 9644
imp 9645 89
imp 9646 89
imp 2406 9647
imp 9648 89
imp 9649 89
imp 9641 9650
imp 9651 89
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
spec 1170 112 2016
+ 597 446
= 9663 765
= 1023 1552
imp 9665 89
all 9666
imp 9667 89
+ 1557 597
= 17 9669
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
imp 9668 9674
imp 9675 89
imp 9676 89
imp 1550 9677
imp 9678 89
imp 9679 89
imp 258 9680
imp 9681 89
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
imp 7402 89
imp 4571 9689
imp 9690 89
imp 9691 89
imp 1601 9692
imp 9693 89
imp 9694 89
imp 9688 9695
imp 9696 89
imp 9697 89
imp 9664 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
all 9704
imp 9705 89
spec 9659 17 2016
+ 590 127
= 9708 597
= 2065 1323
imp 9710 89
all 9711
imp 9712 89
+ 1328 590
= 17 9714
imp 9715 89
all 9716
imp 9717 89
imp 9718 89
imp 9713 9719
imp 9720 89
imp 9721 89
imp 1320 9722
imp 9723 89
imp 9724 89
imp 258 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
imp 7394 89
imp 4652 9734
imp 9735 89
imp 9736 89
imp 1214 9737
imp 9738 89
imp 9739 89
imp 9733 9740
imp 9741 89
imp 9742 89
imp 9709 9743
imp 9744 89
imp 9745 89
all 9746
imp 9747 89
spec 9704 5 2016
spec 9746 1 2016
mp 1178 2016 2016
mp 1214 2016 2016
mp 1249 2016 2016
mp 1146 2016 2016
mp 1251 9754 2016
intro 9755
mp 1271 9753 9756
intro 9757
mp 1274 9752 9758
intro 9759
mp 1277 9751 9760
intro 9761
mp 1280 9750 9762
intro 9763
mp 9748 9749 9764
intro 9765
mp 9706 9707 9766
intro 9767
mp 9661 9662 9768
intro 9769
intro 9770
mp 1173 9639 9771
intro 9772
intro 9773
intro 9774
intro 9775
intro 9776
intro 9777
gen 9778
gen 9779
gen 9780
gen 9781
gen 9782
gen 9783
gen 9784
mp 1530 9604 9785
intro 9786
= 2043 2014
= 2304 2021
* 848 127
= 9790 2027
* 1022 446
* 127 848
= 9792 9793
* 1222 590
* 446 1022
= 9795 9796
* 9795 193
* 9796 193
= 9798 9799
* 1187 597
* 9801 193
* 590 1222
* 9803 193
= 9802 9804
= 9801 9803
imp 9805 9806
* 1321 765
* 9808 193
= 9809 221
= 9808 5
imp 9810 9811
all 9812
spec 229 9795 2016
spec 9813 9796 9814
spec 9807 1 9815
* 9801 1
* 9803 1
= 9817 9818
* 9801 430
= 9820 1
* 1222 4687
* 9796 69
* 1187 4689
= 9824 1
= 6005 1
* 7125 446
* 5975 17
* 9828 590
= 9829 1
+ 4696 7820
* 9803 430
= 1 9832
= 9832 1
+ 446 7818
* 9835 4700
+ 590 8096
* 9837 2090
= 9838 1
* 7818 4700
+ 4701 9840
* 8096 2090
+ 4702 9842
= 9843 1
+ 4696 9840
+ 7874 9842
= 9846 7876
= 9842 1
* 446 8462
* 590 9142
= 9850 1
* 446 5781
* 5 9852
* 590 9141
* 17 9854
= 9855 70
= 9854 1
* 4695 597
* 7177 1
* 112 4683
= 9859 9860
* 2121 1
* 127 59
= 9862 9863
all 9864
spec 86 17 2016
spec 9865 446 9866
spec 9861 597 9867
* 4704 597
* 4706 765
* 1 765
= 9870 9871
refl 9869
law 9873
subst 9872 4704 4695 4712 9874
= 1 9870
* 4706 1
* 590 335
= 9877 9878
spec 4746 17 4747
spec 9879 597 9880
subst 9876 9869 9852 9881 9874
subst 9857 9869 9858 9875 9882
subst 9857 9858 7819 9868 9883
refl 9853
law 9885
subst 9856 9852 7819 9884 9886
* 4716 5781
spec 4721 5781 4727
* 4729 5781
* 4731 9141
* 1 9141
= 9891 9892
refl 9890
law 9894
subst 9893 4729 4716 4734 9895
= 1 9891
spec 4741 5781 4748
subst 9897 9890 9849 9898 9895
subst 9851 9890 9888 9896 9899
subst 9851 9888 9853 9889 9900
subst 9851 9853 7820 9887 9901
* 597 4700
* 446 9903
* 765 2090
* 590 9905
= 9906 4683
= 9905 1
* 5 5789
* 765 112
* 17 9910
= 9911 70
= 8819 9871
spec 66 597 2016
spec 9913 17 9914
refl 9909
law 9916
subst 9912 5789 5781 9915 9917
* 8545 17
* 17 765
* 9920 1
* 17 8819
= 9921 9922
spec 4725 597 4726
spec 9923 17 9924
* 4742 17
* 765 17
* 9927 112
= 9928 2166
spec 9913 5 9914
refl 9926
law 9931
subst 9929 4742 8545 9930 9932
= 1 9928
* 9927 1
* 765 70
= 9935 9936
* 798 5
* 9938 1
* 798 59
= 9939 9940
all 9941
spec 86 597 2016
spec 9942 5 9943
spec 9937 17 9944
subst 9934 9926 9903 9945 9932
subst 9908 9926 9919 9933 9946
subst 9908 9919 9909 9925 9947
subst 9908 9909 8462 9918 9948
refl 9904
law 9950
subst 9907 9903 8462 9949 9951
* 8096 1
* 590 8819
= 9953 9954
spec 4746 597 4747
spec 9955 4700 9956
subst 9848 9904 9849 9952 9957
subst 9848 9849 7820 9902 9958
refl 9845
law 9960
subst 9847 9840 7820 9959 9961
+ 1 9842
= 9843 9963
refl 9841
law 9965
subst 9964 4701 4696 4753 9966
subst 9844 9845 9831 9962 9967
* 9837 1
+ 4683 9953
= 9969 9970
spec 7196 7818 7197
spec 9971 4700 9972
subst 9839 9841 9831 9968 9973
* 9835 69
* 9837 430
= 9976 9969
refl 9975
law 9978
subst 9977 69 4700 4755 9979
* 1 430
= 9832 9981
= 9803 1
* 446 6883
+ 51 765
* 590 9985
= 9986 1
* 446 51
+ 9988 7818
* 590 51
+ 9990 8096
+ 1 8096
= 9991 9992
spec 53 446 2016
refl 9989
law 9995
subst 9993 9988 446 9994 9996
* 590 313
+ 9990 4683
= 9998 9999
spec 8405 51 8406
spec 10000 597 10001
subst 9987 9989 9835 9997 10002
= 9803 4683
= 1222 1
+ 1 765
= 4805 10006
spec 15 597 2016
spec 10007 51 10008
+ 765 51
= 1 10010
= 10010 1
+ 765 0
s 10013
= 10014 193
add0 597
law 10016
refl 6907
law 10018
subst 10015 6906 597 10017 10019
addS 597 0
law 10021
subst 10012 6907 1022 10020 10022
refl 6828
law 10024
subst 10011 6828 1022 10023 10025
subst 10005 6828 6883 10009 10026
refl 9796
law 10028
subst 10004 1022 6883 10027 10029
subst 9983 9984 9835 10003 10030
refl 9823
law 10032
subst 9982 9796 9835 10031 10033
subst 9834 9975 9836 9980 10034
subst 9834 9836 9831 9974 10035
subst 9833 9823 9831 10036 10033
* 8463 446
+ 2090 9142
* 10039 590
= 10040 1
+ 4761 9111
* 2090 590
* 9142 590
+ 10043 10044
= 10045 1
+ 4696 9111
+ 7874 10044
= 10048 7876
= 10044 1
* 9141 590
* 17 10051
= 10052 70
= 10051 1
* 765 590
* 112 10055
= 10056 335
spec 9913 446 9914
refl 8774
law 10059
subst 10057 8703 7818 10058 10060
* 112 8819
= 9535 10062
spec 9865 597 9866
spec 10063 446 10064
subst 10054 8774 7819 10061 10065
refl 9120
law 10067
subst 10053 9119 7819 10066 10068
* 17 9535
= 9145 10070
spec 4725 5781 4726
spec 10071 446 10072
subst 10050 9120 7820 10069 10073
refl 10047
law 10075
subst 10049 9111 7820 10074 10076
+ 1 10044
= 10045 10078
refl 10042
law 10080
subst 10079 4761 4696 4766 10081
subst 10046 10047 9831 10077 10082
* 10039 1
+ 4762 9145
= 10084 10085
+ 2109 5
* 10087 1
* 2109 1
+ 10089 59
= 10088 10090
all 10091
spec 80 4700 2016
spec 10092 8462 10093
spec 10086 446 10094
subst 10041 10042 9831 10083 10095
= 9829 4709
= 9828 1
+ 112 9141
* 10099 17
= 10100 1
* 9141 17
+ 430 10102
= 10103 1
+ 2090 10102
+ 2090 1
= 10105 10106
= 10102 1
* 112 9920
= 10109 1
* 4700 597
spec 4764 597 4765
* 430 765
= 10113 9871
refl 8550
law 10115
subst 10114 69 4700 4755 10116
= 1 10113
* 430 1
* 112 70
= 10119 10120
spec 9865 5 9866
spec 10121 597 10122
subst 10118 8550 8546 10123 10116
subst 10110 8550 10111 10117 10124
subst 10110 10111 8462 10112 10125
* 112 9927
= 10127 335
refl 8564
law 10129
subst 10128 4742 8545 9930 10130
spec 10063 5 10064
subst 10108 8564 8546 10131 10132
subst 10108 8546 8462 10126 10133
refl 8540
law 10135
subst 10107 8536 8462 10134 10136
+ 1 10102
= 10103 10138
refl 8537
law 10140
subst 10139 69 4700 4755 10141
subst 10104 8540 8463 10137 10142
* 10099 1
+ 335 9535
= 10144 10145
* 2048 1
+ 2122 59
= 10147 10148
all 10149
spec 80 17 2016
spec 10150 5781 10151
spec 10146 5 10152
subst 10101 8537 8463 10143 10153
= 9828 2089
= 5975 1
* 9985 112
= 10157 1
+ 2197 9910
= 10159 1
+ 112 9910
= 10161 113
refl 8597
law 10163
subst 10162 5789 5781 9915 10164
+ 1 9910
= 10159 10166
refl 8594
law 10168
subst 10167 2194 17 2228 10169
subst 10160 8597 8532 10165 10170
* 9985 1
+ 55 8819
= 10172 10173
spec 2240 597 2241
spec 10174 17 10175
subst 10158 8594 8532 10171 10176
= 5975 2166
refl 5966
law 10179
subst 10178 1022 6883 10027 10180
subst 10156 8591 8532 10177 10181
refl 7125
law 10183
subst 10155 5966 8532 10182 10184
subst 10098 8533 8463 10154 10185
refl 9827
law 10187
subst 10097 7125 8463 10186 10188
subst 9830 10038 9831 10096 10189
subst 9830 9831 9823 10037 10190
= 1 9829
+ 1022 127
= 10193 1222
imp 6120 4803
imp 6152 4841
imp 10196 89
imp 10197 89
imp 3647 10198
imp 10199 89
imp 10200 89
imp 6128 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
all 10213
imp 10214 89
imp 6126 10215
imp 10216 89
imp 10195 10217
imp 10218 89
imp 6247 4871
imp 6314 4944
imp 10221 89
imp 10222 89
imp 6290 10223
imp 10224 89
imp 10225 89
imp 6255 10226
imp 10227 89
imp 10228 89
all 10229
imp 10230 89
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
all 10238
imp 10239 89
imp 6253 10240
imp 10241 89
imp 10220 10242
imp 10243 89
+ 1222 446
= 10245 1187
* 5975 1
* 10247 590
= 10248 6005
imp 4571 10249
imp 6089 10250
imp 6217 10251
imp 10246 10252
imp 10244 10253
imp 6382 5007
imp 6449 5080
imp 10256 89
imp 10257 89
imp 6425 10258
imp 10259 89
imp 10260 89
imp 6390 10261
imp 10262 89
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
all 10270
imp 10271 89
imp 10272 89
all 10273
imp 10274 89
imp 6388 10275
imp 10276 89
imp 10255 10277
imp 10278 89
+ 1187 590
= 10280 1321
* 1048 765
s 10282
+ 10283 1
= 10284 2610
imp 10285 89
all 10286
imp 10287 89
+ 2615 10282
= 17 10289
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
imp 10288 10294
imp 10295 89
imp 10296 89
imp 2607 10297
imp 10298 89
imp 10299 89
imp 258 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
= 2431 6032
imp 5154 10309
imp 2659 10310
imp 10308 10311
imp 10281 10312
imp 10279 10313
all 10314
imp 6492 5167
imp 6559 5241
imp 10317 89
imp 10318 89
imp 6535 10319
imp 10320 89
imp 10321 89
imp 6500 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
all 10331
imp 10332 89
imp 10333 89
all 10334
imp 10335 89
imp 6498 10336
imp 10337 89
imp 10316 10338
imp 10339 89
+ 1321 597
= 10341 1450
imp 3438 5268
imp 2803 10343
imp 10342 10344
imp 10340 10345
all 10346
all 10347
imp 6603 5280
imp 6669 5354
imp 10350 89
imp 10351 89
imp 6645 10352
imp 10353 89
imp 10354 89
imp 6610 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
imp 6608 10369
imp 10370 89
imp 10349 10371
imp 10372 89
imp 6152 5379
imp 3647 10374
imp 6128 10375
imp 10373 10376
all 10377
all 10378
all 10379
= 6704 1048
imp 10381 89
all 10382
imp 10383 89
imp 10384 1028
= 5275 2474
imp 10386 89
all 10387
imp 10388 89
+ 2768 112
= 10390 3612
= 637 6620
imp 10392 89
all 10393
imp 10394 89
+ 6625 127
= 17 10396
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
imp 10395 10401
imp 10402 89
imp 10403 89
imp 6617 10404
imp 10405 89
imp 10406 89
imp 258 10407
imp 10408 89
imp 10409 89
all 10410
imp 10411 89
imp 10412 89
all 10413
imp 10414 89
imp 10415 1152
imp 10416 89
imp 10417 89
imp 6750 10418
imp 10419 89
imp 10420 89
imp 10391 10421
imp 10422 89
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
all 10430
imp 10431 89
imp 10432 89
all 10433
imp 10434 89
imp 10389 10435
imp 10436 89
imp 10385 10437
imp 10438 89
imp 6314 1252
imp 6290 10440
imp 6255 10441
imp 10439 10442
all 10443
all 10444
all 10445
all 10446
+ 3620 1
= 10448 590
imp 10449 89
all 10450
imp 10451 89
imp 10452 1028
= 1030 2600
imp 10454 89
all 10455
imp 10456 89
= 1035 5184
s 5503
= 169 10459
imp 10460 89
all 10461
imp 10462 89
imp 10463 297
all 10464
all 10465
s 5511
* 10467 5
s 10468
= 1046 10469
imp 10470 89
all 10471
imp 10472 89
* 1 10469
+ 10474 446
= 17 10475
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
imp 10473 10480
imp 10481 89
imp 10482 89
imp 10466 10483
imp 10484 89
imp 10485 89
imp 258 10486
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
all 10492
imp 10493 89
imp 10494 1155
imp 10495 89
imp 10496 89
imp 10458 10497
imp 10498 89
imp 10499 89
all 10500
imp 10501 89
imp 10502 89
all 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
all 10509
imp 10510 89
imp 10457 10511
imp 10512 89
imp 10453 10513
imp 10514 89
= 1177 2474
imp 6425 1253
imp 10516 10517
imp 10515 10518
all 10519
all 10520
all 10521
all 10522
all 10523
spec 1262 1222 2016
spec 10524 1022 10525
spec 10447 446 10526
spec 10380 127 10527
spec 10348 5975 10528
spec 10315 5966 10529
spec 10254 5 10530
mp 10219 10531 2016
= 10245 1
s 2893
s 4969
= 10535 193
refl 10534
law 10537
subst 10536 2893 765 2016 10538
+ 127 597
+ 51 10540
= 1 10535
= 10535 1
+ 10540 51
+ 446 765
+ 10545 51
= 10546 1
+ 127 6883
+ 446 313
+ 51 2051
= 10549 10550
+ 590 8
+ 5 1030
= 10552 10553
all 10554
spec 34 127 2016
spec 10555 51 10556
spec 10551 597 10557
+ 127 6828
+ 446 10010
= 10560 2051
refl 10559
law 10562
subst 10561 6828 6883 10009 10563
+ 10545 1
+ 446 4805
= 10565 10566
+ 590 5
+ 10568 1
= 10569 10552
all 10570
spec 23 127 2016
spec 10571 597 10572
spec 10567 51 10573
subst 10547 10559 10548 10564 10574
subst 10547 10548 10541 10558 10575
s 10540
= 1 10546
+ 10540 0
s 10579
+ 10545 0
s 10581
= 10582 193
add0 10540
law 10584
refl 10580
law 10586
subst 10583 10579 10540 10585 10587
addS 10540 0
law 10589
subst 10547 10580 10577 10588 10590
refl 10544
law 10592
subst 10578 10544 10577 10591 10593
spec 10007 127 10008
subst 10536 2893 10540 10595 10538
subst 10543 10577 10544 10594 10596
subst 10543 10544 10541 10576 10597
subst 10542 10534 10541 10598 10538
+ 6883 127
+ 9985 446
= 10601 1
+ 51 2893
+ 51 4969
= 10604 313
refl 10603
law 10606
subst 10605 2893 10540 10595 10607
+ 9985 1
+ 51 4805
= 10609 10610
spec 6858 597 6859
spec 10611 127 10612
subst 10602 10603 10541 10608 10613
= 10245 9422
refl 10193
law 10616
subst 10615 1022 6883 10027 10617
subst 10533 10600 10541 10614 10618
subst 10533 10541 10534 10599 10619
subst 10533 10534 1222 10539 10620
mp 10194 10532 10621
= 740 1087
imp 10623 89
all 10624
imp 10625 89
+ 1092 112
= 17 10627
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
imp 10626 10632
imp 10633 89
imp 10634 89
imp 1083 10635
imp 10636 89
imp 10637 89
imp 258 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
* 1085 112
s 10647
+ 10648 1
= 10649 2484
imp 10650 89
all 10651
imp 10652 89
+ 2489 10647
= 17 10654
imp 10655 89
all 10656
imp 10657 89
imp 10658 89
imp 10653 10659
imp 10660 89
imp 10661 89
imp 2481 10662
imp 10663 89
imp 10664 89
imp 258 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
imp 10646 10673
spec 888 765 2016
spec 10674 112 10675
mp 4797 10676 2016
mp 6089 10622 10677
mp 6058 10678 7046
mp 1859 10679 2016
subst 10192 9827 5975 10680 10188
subst 9826 9827 9823 10191 10681
* 1187 1
= 9824 10683
refl 9822
law 10685
subst 10684 4687 112 5753 10686
subst 9825 5975 9823 10682 10687
* 17 8096
* 5 10689
+ 5755 10690
= 1 9824
* 9985 5755
+ 51 798
* 10694 9347
= 10695 1
* 51 5755
* 765 5755
+ 10697 10698
* 51 9347
* 798 9347
+ 10700 10701
= 10702 1
+ 5755 10698
+ 9347 10701
+ 9347 1
= 10705 10706
= 10701 1
* 765 4718
* 5 10709
* 798 7240
* 17 10711
= 10712 70
= 10711 1
* 17 10055
* 798 597
* 112 10716
= 10717 335
* 798 1
* 1 798
= 10719 10720
spec 66 765 2016
spec 10721 590 10722
refl 10715
law 10724
subst 10718 10055 8096 10723 10725
* 9920 590
* 112 798
* 10728 1
* 112 10719
= 10729 10730
spec 9865 765 9866
spec 10731 590 10732
* 9927 590
* 798 112
* 10735 597
= 10736 5759
spec 10721 17 10722
refl 10734
law 10739
subst 10737 9927 9920 10738 10740
= 1 10736
* 10735 1
* 798 335
= 10743 10744
* 1036 5
* 10746 1
* 1036 59
= 10747 10748
all 10749
spec 86 765 2016
spec 10750 17 10751
spec 10745 590 10752
subst 10742 10734 10709 10753 10740
subst 10714 10734 10727 10741 10754
subst 10714 10727 10715 10733 10755
subst 10714 10715 10689 10726 10756
refl 10710
law 10758
subst 10713 10709 10689 10757 10759
* 5 765
* 10761 4718
* 17 798
* 10763 1
* 17 10719
= 10764 10765
spec 4725 765 4726
spec 10766 4718 10767
* 5800 4718
* 798 17
* 10770 7240
* 1 7240
= 10771 10772
spec 10721 5 10722
refl 10769
law 10775
subst 10773 5800 10761 10774 10776
= 1 10771
* 10770 1
* 798 70
= 10779 10780
spec 10750 5 10751
spec 10781 4718 10782
subst 10778 10769 10698 10783 10776
subst 10708 10769 10762 10777 10784
subst 10708 10762 10710 10768 10785
subst 10708 10710 10690 10760 10786
refl 10704
law 10788
subst 10707 10698 10690 10787 10789
+ 1 10701
= 10702 10791
spec 56 5755 2016
refl 10699
law 10794
subst 10792 10697 5755 10793 10795
subst 10703 10704 10691 10790 10796
* 10694 1
+ 55 10719
= 10798 10799
spec 2240 765 2241
spec 10800 5755 10801
subst 10696 10699 10691 10797 10802
* 9985 4687
* 10694 4689
= 10805 10798
refl 10804
law 10807
subst 10806 4687 5755 5764 10808
* 1 4689
= 9824 10810
= 1187 1
+ 1 798
= 4873 10813
spec 15 765 2016
spec 10814 51 10815
+ 798 51
= 1 10817
= 10817 1
+ 798 0
s 10820
= 10821 193
add0 765
law 10823
refl 10014
law 10825
subst 10822 10013 765 10824 10826
addS 765 0
law 10828
subst 10819 10014 1222 10827 10829
refl 10010
law 10831
subst 10818 10010 1222 10830 10832
subst 10812 10010 9985 10816 10833
subst 10811 1222 9985 10834 10686
subst 9825 10804 10693 10809 10835
subst 9825 10693 10691 10803 10836
subst 10692 9822 10691 10837 10686
* 9837 4700
* 597 798
+ 597 10840
* 10841 2090
= 10842 1
* 8096 4700
+ 5766 10844
* 10840 2090
+ 5767 10846
= 10847 1
+ 5755 10844
+ 9347 10846
= 10850 10706
= 10846 1
* 5 9920
* 590 10853
* 17 10728
* 597 10855
= 10856 1
* 590 9920
* 5 10858
* 597 10728
* 17 10860
= 10861 70
= 10860 1
* 4718 765
* 7240 1
* 112 4682
= 10865 10866
spec 9865 590 9866
spec 10867 765 10868
* 4731 765
* 5770 798
= 10871 10720
refl 10870
law 10873
subst 10872 4731 4718 5775 10874
= 1 10871
* 5770 1
* 597 335
= 10877 10878
spec 5804 17 5805
spec 10879 765 10880
subst 10876 10870 10858 10881 10874
subst 10863 10870 10864 10875 10882
subst 10863 10864 10689 10869 10883
refl 10859
law 10885
subst 10862 10858 10689 10884 10886
* 5779 9920
spec 5784 9920 5785
* 5787 9920
* 5789 10728
* 1 10728
= 10891 10892
refl 10890
law 10894
subst 10893 5787 5779 5792 10895
= 1 10891
spec 5799 9920 5806
subst 10897 10890 10854 10898 10895
subst 10857 10890 10888 10896 10899
subst 10857 10888 10859 10889 10900
subst 10857 10859 10690 10887 10901
* 765 4700
* 590 10903
* 798 2090
* 597 10905
= 10906 4682
= 10905 1
* 5 9927
* 17 10735
= 10910 70
refl 10909
law 10912
subst 10911 9927 9920 10738 10913
* 10761 17
spec 10766 17 10767
* 5800 17
* 10770 112
= 10918 2166
refl 10917
law 10920
subst 10919 5800 10761 10774 10921
= 1 10918
spec 10781 17 10782
subst 10923 10917 10903 10924 10921
subst 10908 10917 10915 10922 10925
subst 10908 10915 10909 10916 10926
subst 10908 10909 10853 10914 10927
refl 10904
law 10929
subst 10907 10903 10853 10928 10930
* 10840 1
* 597 10719
= 10932 10933
spec 5804 765 5805
spec 10934 4700 10935
subst 10852 10904 10854 10931 10936
subst 10852 10854 10690 10902 10937
refl 10849
law 10939
subst 10851 10844 10690 10938 10940
+ 1 10846
= 10847 10942
refl 10845
law 10944
subst 10943 5766 5755 5811 10945
subst 10848 10849 10691 10941 10946
* 10841 1
+ 4682 10932
= 10948 10949
+ 765 5
* 10951 1
+ 8819 59
= 10952 10953
all 10954
spec 80 590 2016
spec 10955 8096 10956
spec 10950 4700 10957
subst 10843 10845 10691 10947 10958
* 9837 69
* 10841 430
= 10961 10948
refl 10960
law 10963
subst 10962 69 4700 4755 10964
= 9820 9981
= 9801 1
* 9985 590
* 10694 597
= 10969 1
* 51 590
+ 10971 10055
* 51 597
+ 10973 10716
= 10974 1
+ 590 10055
+ 597 10716
= 10977 3349
refl 10976
law 10979
subst 10978 10055 8096 10723 10980
+ 1 10716
= 10974 10982
spec 56 590 2016
refl 10972
law 10985
subst 10983 10971 590 10984 10986
subst 10975 10976 9837 10981 10987
spec 10800 590 10801
subst 10970 10972 9837 10988 10989
= 9801 5759
refl 9795
law 10992
subst 10991 1222 9985 10834 10993
subst 10967 10968 9837 10990 10994
* 9795 69
refl 10996
law 10997
subst 10966 9795 9837 10995 10998
subst 9821 10960 10839 10965 10999
subst 9821 10839 10691 10959 11000
subst 9821 10691 9822 10838 11001
subst 9821 9822 9823 10688 11002
subst 9819 69 193 2016 11003
mp 9800 9816 11004
mp 9797 2016 11005
intro 11006
gen 11007
mp 4582 4665 11008
intro 11009
dne 11010
mp 9794 2016 11011
intro 11012
gen 11013
mp 4577 4578 11014
intro 11015
dne 11016
mp 9791 2016 11017
intro 11018
gen 11019
mp 4573 4574 11020
intro 11021
dne 11022
mp 9789 2016 11023
intro 11024
gen 11025
mp 4573 4574 11026
intro 11027
dne 11028
mp 9788 2016 11029
intro 11030
gen 11031
mp 1310 3329 11032
intro 11033
dne 11034
mp 1512 2016 11035
intro 11036
= 646 2014
* 636 0
* 1 380
= 11039 11040
imp 3712 191
imp 1690 11042
= 2462 17
imp 11044 89
all 11045
imp 11046 89
imp 11047 191
= 25 848
imp 11049 89
all 11050
imp 11051 89
= 1177 1187
imp 2509 1275
imp 11054 89
imp 11055 89
imp 11053 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
all 11068
imp 11069 89
imp 11052 11070
imp 11071 89
imp 11048 11072
imp 11073 89
imp 11074 191
imp 11047 11075
all 11076
spec 1300 380 2016
spec 11077 168 11078
spec 11043 1 11079
mp 1407 11080 4180
mp 1509 11081 2016
subst 3983 1 0 11082 4036
= 11039 1
* 0 168
= 1 3280
= 3280 1
+ 51 17
* 0 11088
spec 49 11088 2016
= 3280 48
= 380 1
+ 17 51
spec 3132 51 3133
= 1 2132
= 2132 1
s 4269
= 2141 193
add0 17
law 11099
refl 11097
law 11101
subst 11098 4269 17 11100 11102
addS 17 0
law 11104
subst 11096 11097 168 11103 11105
refl 11093
law 11107
subst 11095 11093 168 11106 11108
subst 11092 11093 11088 11094 11109
refl 11085
law 11111
subst 11091 168 11088 11110 11112
subst 11087 11089 0 11090 11113
subst 11086 11085 0 11114 11112
* 2101 0
mul0 2101
law 11117
* 1 0
= 11039 11119
* 380 0
refl 11121
law 11122
subst 11120 380 2101 2156 11123
subst 11084 11116 0 11118 11124
subst 11084 0 11085 11115 11125
subst 11041 0 1 11083 11126
subst 11038 0 5 4114 11127
mp 1512 2016 11128
intro 11129
mp 3302 11037 11130
intro 11131
dne 11132
intro 11133
intro 11134
gen 11135
gen 11136
gen 11137
gen 11138
mp 1518 9787 11139
intro 11140
mp 1268 2016 2016
intro 11142
intro 11143
mp 1295 2016 11144
intro 11145
dne 11146
mp 1267 11147 2016
intro 11148
intro 11149
gen 11150
gen 11151
gen 11152
mp 1301 11141 11153
intro 11154
mp 1173 2016 2016
intro 11156
intro 11157
mp 1175 2016 11158
intro 11159
dne 11160
mp 1034 11161 9633
= 4692 112
= 4693 127
* 2206 597
= 11165 446
* 8894 765
= 11167 590
* 8685 798
= 11169 1
= 1 597
= 3503 1050
imp 11172 89
all 11173
imp 11174 89
+ 1055 798
= 17 11176
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
imp 11175 11181
imp 11182 89
imp 11183 89
imp 1045 11184
imp 11185 89
imp 11186 89
imp 258 11187
imp 11188 89
imp 11189 89
all 11190
imp 11191 89
imp 11192 89
all 11193
imp 11194 89
= 4866 2709
imp 11196 89
all 11197
imp 11198 89
+ 2714 1036
= 17 11200
imp 11201 89
all 11202
imp 11203 89
imp 11204 89
imp 11199 11205
imp 11206 89
imp 11207 89
imp 2707 11208
imp 11209 89
imp 11210 89
imp 258 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
= 740 2709
imp 11220 89
all 11221
imp 11222 89
+ 2714 112
= 17 11224
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
imp 11223 11229
imp 11230 89
imp 11231 89
imp 2707 11232
imp 11233 89
imp 11234 89
imp 258 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
= 597 1
imp 11243 11244
imp 11219 11245
= 740 3523
imp 11247 89
all 11248
imp 11249 89
+ 3528 112
= 17 11251
imp 11252 89
all 11253
imp 11254 89
imp 11255 89
imp 11250 11256
imp 11257 89
imp 11258 89
imp 3521 11259
imp 11260 89
imp 11261 89
imp 258 11262
imp 11263 89
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
all 11268
imp 11269 89
imp 11270 104
imp 4938 11271
all 11272
spec 1020 1036 2016
spec 11273 590 11274
spec 11246 17 11275
mp 11195 11276 2016
mp 1075 11277 2016
refl 590
law 11279
subst 11171 590 17 11278 11280
* 8318 798
= 11282 112
= 1 590
= 2689 1087
imp 11285 89
all 11286
imp 11287 89
+ 1092 765
= 17 11289
imp 11290 89
all 11291
imp 11292 89
imp 11293 89
imp 11288 11294
imp 11295 89
imp 11296 89
imp 1083 11297
imp 11298 89
imp 11299 89
imp 258 11300
imp 11301 89
imp 11302 89
all 11303
imp 11304 89
imp 11305 89
all 11306
imp 11307 89
= 740 1050
imp 11309 89
all 11310
imp 11311 89
+ 1055 112
= 17 11313
imp 11314 89
all 11315
imp 11316 89
imp 11317 89
imp 11312 11318
imp 11319 89
imp 11320 89
imp 1045 11321
imp 11322 89
imp 11323 89
imp 258 11324
imp 11325 89
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
= 590 1
imp 11332 11333
imp 11195 11334
imp 11243 104
imp 4835 11336
all 11337
spec 1020 798 2016
spec 11338 446 11339
spec 11335 5 11340
mp 11308 11341 2016
mp 1112 11342 2016
refl 446
law 11344
subst 11284 446 5 11343 11345
* 70 798
= 11347 112
= 1023 1323
imp 11349 89
all 11350
imp 11351 89
+ 1328 597
= 17 11353
imp 11354 89
all 11355
imp 11356 89
imp 11357 89
imp 11352 11358
imp 11359 89
imp 11360 89
imp 1320 11361
imp 11362 89
imp 11363 89
imp 258 11364
imp 11365 89
imp 11366 89
all 11367
imp 11368 89
imp 11369 89
all 11370
imp 11371 89
= 2689 1552
imp 11373 89
all 11374
imp 11375 89
+ 1557 765
= 17 11377
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
imp 11376 11382
imp 11383 89
imp 11384 89
imp 1550 11385
imp 11386 89
imp 11387 89
imp 258 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
= 446 1
imp 7015 11397
imp 11396 11398
imp 10646 104
imp 1112 11400
all 11401
spec 1020 597 2016
spec 11402 127 11403
spec 11399 1 11404
mp 11372 11405 2016
imp 589 297
all 11407
all 11408
s 1510
= 637 11410
imp 11411 89
all 11412
imp 11413 89
* 1 11410
+ 11415 127
= 17 11416
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
imp 11414 11421
imp 11422 89
imp 11423 89
imp 11409 11424
imp 11425 89
imp 11426 89
imp 258 11427
imp 11428 89
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
all 11433
imp 11434 89
+ 798 597
= 1035 11436
= 2133 10006
= 127 765
imp 11438 11439
= 9422 13
= 446 5
imp 11441 11442
all 11443
spec 46 112 2016
spec 11444 597 11445
spec 11440 798 11446
+ 1036 127
= 11448 1
+ 1036 765
= 1 11450
refl 11436
law 11452
subst 11451 11436 1036 2016 11453
subst 11449 1036 11436 11454 2016
mp 11437 11447 11455
subst 11435 112 597 11456 2016
mp 4623 11406 11457
subst 2047 127 1 11458 2084
subst 11348 1 127 11459 2016
subst 11283 5 446 11346 11460
subst 11170 17 590 11281 11461
intro 11462
mp 1148 2016 2016
intro 11464
intro 11465
mp 1150 2016 11466
intro 11467
dne 11468
mp 1148 11463 11469
intro 11470
intro 9754
intro 11472
mp 1150 2016 11473
intro 11474
dne 11475
mp 1146 11471 11476
intro 11477
mp 1151 2016 2016
intro 11479
intro 11480
mp 1153 2016 11481
intro 11482
dne 11483
mp 1151 11478 11484
intro 11485
mp 1112 2016 2016
intro 11487
intro 11488
mp 1153 2016 11489
intro 11490
dne 11491
mp 1112 11486 11492
intro 11493
mp 1154 2016 2016
intro 11495
intro 11496
mp 1156 2016 11497
intro 11498
dne 11499
mp 1154 11494 11500
intro 11501
mp 1075 2016 2016
intro 11503
intro 11504
mp 1156 2016 11505
intro 11506
dne 11507
mp 1075 11502 11508
intro 11509
mp 1157 2016 2016
intro 11511
intro 11512
mp 1159 2016 11513
intro 11514
dne 11515
mp 1157 11510 11516
intro 11517
mp 1037 2016 2016
intro 11519
intro 11520
mp 1159 2016 11521
intro 11522
dne 11523
mp 1037 11518 11524
intro 11525
mp 1160 11526 2016
mp 11168 2016 11527
intro 11528
gen 11529
mp 1162 2016 11530
intro 11531
dne 11532
mp 11166 2016 11533
intro 11534
gen 11535
mp 1165 2016 11536
intro 11537
dne 11538
mp 11164 2016 11539
intro 11540
gen 11541
mp 1168 2016 11542
intro 11543
dne 11544
mp 11163 2016 11545
intro 11546
gen 11547
mp 1171 11162 11548
intro 11549
dne 11550
intro 11551
intro 11552
intro 11553
intro 11554
intro 11555
gen 11556
gen 11557
gen 11558
gen 11559
gen 11560
gen 11561
gen 11562
mp 1263 11155 11563
intro 11564
= 169 1022
imp 11566 89
all 11567
imp 11568 89
imp 11569 297
all 11570
all 11571
* 1685 5
s 11573
= 637 11574
imp 11575 89
all 11576
imp 11577 89
* 1 11574
+ 11579 127
= 17 11580
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
imp 11578 11585
imp 11586 89
imp 11587 89
imp 11572 11588
imp 11589 89
imp 11590 89
imp 258 11591
imp 11592 89
imp 11593 89
all 11594
imp 11595 89
imp 11596 89
all 11597
imp 11598 89
= 740 11574
imp 11600 89
all 11601
imp 11602 89
+ 11579 112
= 17 11604
imp 11605 89
all 11606
imp 11607 89
imp 11608 89
imp 11603 11609
imp 11610 89
imp 11611 89
imp 11572 11612
imp 11613 89
imp 11614 89
imp 258 11615
imp 11616 89
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
all 11621
imp 11622 89
imp 11623 104
imp 11599 11624
all 11625
all 11626
imp 1020 11627
all 11628
= 637 245
imp 11630 89
all 11631
imp 11632 89
+ 250 127
= 17 11634
imp 11635 89
all 11636
imp 11637 89
imp 11638 89
imp 11633 11639
imp 11640 89
imp 11641 89
imp 300 11642
imp 11643 89
imp 11644 89
imp 258 11645
imp 11646 89
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
all 11651
imp 11652 89
imp 917 104
imp 11653 11654
all 11655
all 11656
ind 1020
spec 919 1 2016
mp 917 11659 2016
subst 3983 1 51 11660 4036
spec 919 5 2016
mp 11653 11662 2016
subst 3827 51 1 11661 11663
intro 11664
intro 11665
gen 11666
gen 11667
mp 11657 11658 11668
= 17 385
imp 11670 89
imp 1146 11671
imp 11672 89
imp 11673 89
all 11674
= 169 1222
imp 11676 89
all 11677
imp 11678 89
imp 11679 297
all 11680
all 11681
* 2461 5
s 11683
= 740 11684
imp 11685 89
all 11686
imp 11687 89
* 1 11684
+ 11689 112
= 17 11690
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
imp 11688 11695
imp 11696 89
imp 11697 89
imp 11682 11698
imp 11699 89
imp 11700 89
imp 258 11701
imp 11702 89
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
all 11707
imp 11708 89
= 5 646
imp 11710 89
imp 4652 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
imp 11709 11716
spec 988 17 2016
spec 11717 5 11718
mp 11599 11719 2016
= 17 646
imp 11721 89
imp 4652 11722
imp 11723 89
imp 11724 89
all 11725
= 637 11684
imp 11727 89
all 11728
imp 11729 89
+ 11689 127
= 17 11731
imp 11732 89
all 11733
imp 11734 89
imp 11735 89
imp 11730 11736
imp 11737 89
imp 11738 89
imp 11682 11739
imp 11740 89
imp 11741 89
imp 258 11742
imp 11743 89
imp 11744 89
all 11745
imp 11746 89
imp 11747 89
all 11748
imp 11749 89
= 169 1187
imp 11751 89
all 11752
imp 11753 89
imp 11754 297
all 11755
all 11756
* 2587 5
s 11758
= 740 11759
imp 11760 89
all 11761
imp 11762 89
* 1 11759
+ 11764 112
= 17 11765
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
imp 11763 11770
imp 11771 89
imp 11772 89
imp 11757 11773
imp 11774 89
imp 11775 89
imp 258 11776
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
all 11782
imp 11783 89
= 5 5963
imp 11785 89
imp 4571 11786
imp 11787 89
imp 11788 89
all 11789
imp 11790 89
imp 11784 11791
spec 988 112 2016
spec 11792 5 11793
mp 11750 11794 2016
= 7131 1
mp 11721 2016 2016
intro 11797
intro 11798
mp 11723 2016 11799
intro 11800
dne 11801
subst 3165 17 646 11802 3233
= 7131 5963
imp 4571 3827
imp 1917 11805
imp 5154 104
imp 1372 11807
all 11808
spec 11809 5 2016
spec 11806 1 11810
= 112 643
imp 11812 89
imp 1859 11813
mp 1859 2016 2016
intro 11815
intro 11816
mp 11814 2016 11817
intro 11818
dne 11819
mp 1859 11811 11820
mp 4652 2016 2016
intro 11822
intro 11823
mp 11723 2016 11824
intro 11825
dne 11826
mp 4652 11821 11827
refl 643
law 11829
subst 11804 5 1 11828 11830
subst 11796 646 17 11803 11831
mp 11812 2016 2016
intro 11833
intro 11834
mp 11814 2016 11835
intro 11836
dne 11837
subst 4691 643 17 11832 11838
mp 3303 2016 11839
intro 11840
gen 11841
mp 11726 11795 11842
intro 11843
dne 11844
mp 37 2016 11845
intro 11846
gen 11847
mp 11675 11720 11848
intro 11849
dne 11850
intro 11851
intro 11852
gen 11853
gen 11854
intro 11855
gen 11856
mp 11629 11669 11857
mp 1021 11565 11858
intro 11859
imp 944 326
all 11861
imp 991 11862
all 11863
imp 917 326
all 11865
ind 991
spec 317 0 2016
subst 326 51 1 11661 11868
intro 11869
gen 11870
mp 11866 11867 11871
= 5 385
imp 11873 89
imp 1146 11874
imp 11875 89
imp 11876 89
all 11877
imp 11878 89
imp 11623 11879
spec 988 5 2016
spec 11880 1 11881
mp 944 11882 2016
subst 3237 5 979 2016 3268
= 313 380
imp 11885 89
all 11886
imp 11887 89
= 313 636
imp 11889 89
all 11890
imp 11891 89
= 313 643
imp 11893 89
all 11894
imp 11895 89
imp 326 11896
imp 11892 11897
spec 333 168 2016
spec 11898 1 11899
spec 317 17 2016
mp 11888 11900 11901
imp 1146 326
spec 11903 1 2016
mp 978 11904 2016
mp 326 11902 11905
subst 326 979 5 11884 11906
intro 11907
mp 980 2016 2016
intro 11909
intro 11910
mp 982 2016 11911
intro 11912
dne 11913
mp 980 11908 11914
intro 11915
mp 978 2016 2016
intro 11917
intro 11918
mp 982 2016 11919
intro 11920
dne 11921
mp 978 11916 11922
intro 11923
mp 983 11924 2016
mp 322 2016 11925
intro 11926
gen 11927
mp 985 11883 11928
intro 11929
dne 11930
intro 11931
gen 11932
intro 11933
gen 11934
mp 11864 11872 11935
mp 992 11860 11936
intro 11937
imp 11675 89
= 112 646
imp 11940 89
imp 4652 11941
imp 11942 89
imp 11943 89
all 11944
imp 11945 89
s 7131
= 7 11947
imp 11948 89
all 11949
imp 11950 89
* 1 11947
+ 11952 5
= 112 11953
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
imp 11951 11958
imp 11959 89
imp 11960 89
all 11961
= 446 270
imp 11963 89
all 11964
imp 11965 89
imp 11966 89
imp 268 11967
imp 11968 89
imp 11969 89
all 11970
imp 11971 89
all 11972
spec 417 5 2016
spec 11973 1 11974
spec 415 112 11975
= 127 5963
imp 11977 89
imp 4571 11978
imp 11979 89
imp 11980 89
all 11981
imp 11982 89
spec 11981 1 2016
= 127 251
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
imp 249 11989
imp 11990 89
= 590 270
imp 11992 89
all 11993
imp 11994 89
imp 11995 89
imp 268 11996
imp 11997 89
= 590 289
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
imp 287 12003
imp 12004 89
imp 11998 12005
imp 1116 12006
all 12007
all 12008
= 169 1121
imp 12010 89
all 12011
imp 12012 89
+ 1126 17
= 127 12014
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
imp 12013 12019
imp 12020 89
imp 12021 89
imp 12009 12022
imp 12023 89
imp 12024 89
imp 11991 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
spec 4650 17 2016
s 2194
= 243 12032
imp 12033 89
all 12034
imp 12035 89
* 1 12032
+ 12037 51
= 112 12038
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
imp 12036 12043
imp 12044 89
* 281 127
s 12046
= 280 12047
imp 12048 89
all 12049
imp 12050 89
* 1 12047
+ 12052 278
= 446 12053
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
imp 12051 12058
imp 12059 89
imp 822 12060
imp 948 12061
all 12062
all 12063
imp 12064 11961
imp 12065 89
imp 12066 89
imp 12045 12067
imp 12068 89
spec 12028 5 2016
mp 12045 2016 2016
= 7 462
imp 12072 89
all 12073
imp 12074 89
* 1 462
+ 12076 5
= 590 12077
imp 12078 89
all 12079
imp 12080 89
imp 12081 89
imp 12075 12082
imp 12083 89
+ 11410 1
s 380
* 12086 446
s 12087
= 12085 12088
imp 12089 89
all 12090
imp 12091 89
* 1 12088
+ 12093 1510
= 590 12094
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
imp 12092 12099
imp 12100 89
imp 12084 12101
imp 2766 12102
* 281 590
s 12104
= 280 12105
imp 12106 89
all 12107
imp 12108 89
* 1 12105
+ 12110 278
= 597 12111
imp 12112 89
all 12113
imp 12114 89
imp 12115 89
imp 12109 12116
imp 12117 89
imp 606 12118
imp 11754 12119
all 12120
spec 12121 5 2016
spec 12103 1 12122
= 3349 1022
imp 12124 89
all 12125
imp 12126 89
= 4805 5
imp 12128 89
all 12129
imp 12130 89
imp 12131 4208
imp 2993 12132
spec 4217 590 4218
spec 12133 848 12134
mp 948 12135 2016
spec 102 590 2016
mp 12127 12136 12137
mp 11569 12123 12138
mp 822 12139 2016
intro 12140
intro 12141
gen 12142
gen 12143
mp 12064 2016 12144
mp 11960 12145 2016
intro 12146
mp 12066 12071 12147
intro 12148
mp 12069 12070 12149
intro 12150
mp 12030 12031 12151
intro 12152
mp 4652 2016 12153
+ 953 1
* 1685 17
s 12156
= 12155 12157
imp 12158 89
all 12159
imp 12160 89
* 1 12157
+ 12162 952
= 112 12163
imp 12164 89
all 12165
imp 12166 89
imp 12167 89
imp 12161 12168
imp 12169 89
= 637 12157
imp 12171 89
all 12172
imp 12173 89
+ 12162 127
= 112 12175
imp 12176 89
all 12177
imp 12178 89
imp 12179 89
imp 12174 12180
imp 12181 89
* 2461 112
s 12183
= 1046 12184
imp 12185 89
all 12186
imp 12187 89
* 1 12184
+ 12189 446
= 127 12190
imp 12191 89
all 12192
imp 12193 89
imp 12194 89
imp 12188 12195
imp 12196 89
= 7 12184
imp 12198 89
all 12199
imp 12200 89
+ 12189 5
= 127 12202
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
imp 12201 12207
imp 12208 89
imp 12209 4691
imp 12197 12210
* 2587 127
s 12212
= 169 12213
imp 12214 89
all 12215
imp 12216 89
* 1 12213
+ 12218 17
= 446 12219
imp 12220 89
all 12221
imp 12222 89
imp 12223 89
imp 12217 12224
imp 12225 89
= 7 12213
imp 12227 89
all 12228
imp 12229 89
+ 12218 5
= 446 12231
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
imp 12230 12236
imp 12237 89
imp 12238 104
imp 12226 12239
all 12240
= 169 462
imp 12242 89
all 12243
imp 12244 89
+ 12076 17
= 590 12246
imp 12247 89
all 12248
imp 12249 89
imp 12250 89
imp 12245 12251
imp 12252 89
imp 12084 104
imp 12253 12254
all 12255
all 12256
= 597 540
imp 12258 89
all 12259
imp 12260 89
imp 12261 89
imp 538 12262
imp 12263 89
= 597 692
imp 12265 89
all 12266
imp 12267 89
imp 12268 89
imp 691 12269
imp 12270 89
imp 12271 104
imp 12264 12272
all 12273
all 12274
all 12275
spec 705 17 2016
spec 12276 5 12277
spec 12257 636 12278
spec 12241 112 12279
spec 12211 646 12280
mp 12182 12281 2016
= 1046 638
imp 12283 89
all 12284
imp 12285 89
= 2065 848
imp 12287 89
all 12288
imp 12289 89
s 7134
= 7 12291
imp 12292 89
all 12293
imp 12294 89
* 1 12291
+ 12296 5
= 127 12297
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
imp 12295 12302
imp 12303 89
+ 1121 1
= 12305 12184
imp 12306 89
all 12307
imp 12308 89
+ 12189 1120
= 127 12310
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
imp 12309 12315
imp 12316 89
imp 12304 12317
imp 12290 12318
imp 11569 12061
all 12320
spec 12321 127 2016
spec 12319 1 12322
spec 92 636 2016
mp 12286 12323 12324
mp 11960 12325 2016
mp 12170 12282 12326
mp 11940 12154 12327
intro 12328
mp 11943 11984 12329
intro 12330
mp 11983 2016 12331
intro 12332
gen 12333
mp 11962 11976 12334
intro 12335
dne 12336
intro 12337
mp 932 2016 2016
intro 12339
intro 12340
mp 934 2016 12341
intro 12342
dne 12343
mp 932 12338 12344
intro 12345
mp 855 2016 2016
intro 12347
intro 12348
mp 934 2016 12349
intro 12350
dne 12351
mp 855 12346 12352
intro 12353
mp 935 2016 2016
intro 12355
intro 12356
mp 937 2016 12357
intro 12358
dne 12359
mp 935 12354 12360
intro 12361
mp 258 2016 2016
intro 12363
intro 12364
mp 937 2016 12365
intro 12366
dne 12367
mp 258 12362 12368
intro 12369
mp 938 12370 2016
mp 11946 2016 12371
intro 12372
gen 12373
mp 940 2016 12374
intro 12375
dne 12376
mp 11939 2016 12377
intro 12378
gen 12379
mp 943 2016 12380
intro 12381
dne 12382
intro 12383
gen 12384
gen 12385
mp 989 11938 12386
intro 12387
= 5 51
= 17 51
= 637 12032
imp 12391 89
all 12392
imp 12393 89
+ 12037 127
= 112 12395
imp 12396 89
all 12397
imp 12398 89
imp 12399 89
imp 12394 12400
imp 12401 89
= 7 12032
imp 12403 89
all 12404
imp 12405 89
+ 12037 5
= 112 12407
imp 12408 89
all 12409
imp 12410 89
imp 12411 89
imp 12406 12412
imp 12413 89
imp 12414 3307
imp 12402 12415
s 2197
= 169 12417
imp 12418 89
all 12419
imp 12420 89
* 1 12417
+ 12422 17
= 127 12423
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
imp 12421 12428
imp 12429 89
= 7 12417
imp 12431 89
all 12432
imp 12433 89
+ 12422 5
= 127 12435
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
imp 12434 12440
imp 12441 89
imp 12442 104
imp 12430 12443
all 12444
= 590 540
imp 12446 89
all 12447
imp 12448 89
imp 12449 89
imp 538 12450
imp 12451 89
= 590 692
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
imp 691 12457
imp 12458 89
imp 12459 104
imp 12452 12460
all 12461
all 12462
all 12463
spec 705 5 2016
spec 12464 1 12465
spec 703 0 12466
spec 12445 17 12467
spec 12416 51 12468
mp 905 12469 2016
mp 258 12470 2016
intro 12471
mp 905 2016 2016
intro 12473
intro 12474
mp 907 2016 12475
intro 12476
dne 12477
mp 905 12472 12478
intro 12479
mp 300 2016 2016
intro 12481
intro 12482
mp 907 2016 12483
intro 12484
dne 12485
mp 300 12480 12486
intro 12487
mp 908 2016 2016
intro 12489
intro 12490
mp 910 2016 12491
intro 12492
dne 12493
mp 908 12488 12494
intro 12495
mp 910 2016 12365
intro 12497
dne 12498
mp 258 12496 12499
intro 12500
mp 911 12501 2016
mp 12390 2016 12502
intro 12503
gen 12504
mp 913 2016 12505
intro 12506
dne 12507
mp 12389 2016 12508
intro 12509
gen 12510
mp 916 2016 12511
intro 12512
dne 12513
intro 12514
gen 12515
mp 920 12388 12516
intro 12517
imp 944 89
all 12519
imp 12520 89
imp 892 12521
all 12522
imp 917 89
all 12524
imp 12525 89
ind 892
spec 12524 51 2016
mp 312 12528 2016
intro 12529
mp 12526 12527 12530
imp 11623 89
all 12532
imp 12533 89
spec 12532 58 2016
s 2304
+ 12536 1
= 12537 11574
imp 12538 89
all 12539
imp 12540 89
+ 11579 2304
= 17 12542
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
imp 12541 12547
imp 12548 89
imp 12549 89
imp 11572 12550
imp 12551 89
imp 12552 89
imp 258 12553
imp 12554 89
imp 12555 89
all 12556
imp 12557 89
imp 12558 89
all 12559
imp 12560 89
imp 978 12561
spec 888 5 2016
spec 12562 1 12563
mp 847 12564 2016
mp 886 12535 12565
intro 12566
mp 12534 2016 12567
intro 12568
gen 12569
mp 891 2016 12570
intro 12571
dne 12572
intro 12573
gen 12574
mp 12523 12531 12575
mp 893 12518 12576
intro 12577
* 638 127
s 12579
+ 12580 1
= 12581 11574
imp 12582 89
all 12583
imp 12584 89
+ 11579 12579
= 17 12586
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
imp 12585 12591
imp 12592 89
imp 12593 89
imp 11572 12594
imp 12595 89
imp 12596 89
imp 258 12597
imp 12598 89
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
all 12603
imp 12604 89
* 848 446
s 12606
+ 12607 1
= 12608 11684
imp 12609 89
all 12610
imp 12611 89
+ 11689 12606
= 17 12613
imp 12614 89
all 12615
imp 12616 89
imp 12617 89
imp 12612 12618
imp 12619 89
imp 12620 89
imp 11682 12621
imp 12622 89
imp 12623 89
imp 258 12624
imp 12625 89
imp 12626 89
all 12627
imp 12628 89
imp 12629 89
all 12630
imp 12631 89
= 7 459
imp 12633 89
all 12634
imp 12635 89
* 1 459
+ 12637 5
= 590 12638
imp 12639 89
all 12640
imp 12641 89
imp 12642 89
imp 12636 12643
imp 12644 89
imp 12645 277
imp 11679 12646
all 12647
all 12648
imp 12649 89
imp 12620 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
all 12656
imp 606 277
imp 11754 12658
all 12659
all 12660
imp 12661 89
imp 11772 12662
imp 12663 89
imp 12664 89
all 12665
imp 12666 89
imp 12667 89
all 12668
imp 12669 89
* 380 17
= 798 767
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
imp 764 12676
imp 12677 89
imp 12678 277
imp 758 12679
all 12680
all 12681
imp 12682 89
imp 754 12683
imp 12684 89
imp 12685 89
all 12686
imp 12687 89
imp 12688 89
all 12689
imp 12690 89
all 12691
all 12692
spec 790 5 2016
spec 12693 1 12694
spec 788 380 12695
spec 12670 12671 12696
* 1022 590
s 12698
+ 12699 1
= 12700 11759
imp 12701 89
all 12702
imp 12703 89
+ 11764 12698
= 17 12705
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
imp 12704 12710
imp 12711 89
imp 12712 89
imp 11757 12713
imp 12714 89
imp 12715 89
imp 258 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
all 12722
imp 12723 89
* 1222 597
s 12725
+ 12726 1
= 12727 5979
imp 12728 89
all 12729
imp 12730 89
+ 5984 12725
= 17 12732
imp 12733 89
all 12734
imp 12735 89
imp 12736 89
imp 12731 12737
imp 12738 89
imp 12739 89
imp 5974 12740
imp 12741 89
imp 12742 89
imp 258 12743
imp 12744 89
imp 12745 89
all 12746
imp 12747 89
imp 12748 89
all 12749
imp 12750 89
= 112 251
imp 12752 89
all 12753
imp 12754 89
imp 12755 89
imp 249 12756
imp 12757 89
= 446 289
imp 12759 89
all 12760
imp 12761 89
imp 12762 89
imp 287 12763
imp 12764 89
imp 11969 12765
imp 11754 12766
all 12767
all 12768
= 112 12705
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
imp 12704 12774
imp 12775 89
imp 12776 89
imp 12769 12777
imp 12778 89
imp 12779 89
imp 12758 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
spec 12749 5 2016
spec 12783 1 2016
= 243 12417
imp 12788 89
all 12789
imp 12790 89
+ 12422 51
= 127 12792
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
imp 12791 12797
imp 12798 89
= 313 848
imp 12800 89
all 12801
imp 12802 89
= 313 1022
imp 12804 89
all 12805
imp 12806 89
* 51 127
s 12808
= 7 12809
imp 12810 89
all 12811
imp 12812 89
* 1 12809
+ 12814 5
= 446 12815
imp 12816 89
all 12817
imp 12818 89
imp 12819 89
imp 12813 12820
imp 12821 89
imp 12822 12414
imp 12807 12823
spec 12648 0 2016
spec 12824 51 12825
spec 317 446 2016
mp 12803 12826 12827
mp 12799 12828 2016
mp 258 2016 12829
= 5 597
imp 12831 89
* 281 446
s 12833
= 280 12834
imp 12835 89
all 12836
imp 12837 89
* 1 12834
+ 12839 278
= 590 12840
imp 12841 89
all 12842
imp 12843 89
imp 12844 89
imp 12838 12845
imp 12846 89
+ 281 1
= 12848 1222
imp 12849 89
all 12850
imp 12851 89
+ 12086 1
= 12853 1187
imp 12854 89
all 12855
imp 12856 89
* 12086 590
s 12858
= 7 12859
imp 12860 89
all 12861
imp 12862 89
* 1 12859
+ 12864 5
= 597 12865
imp 12866 89
all 12867
imp 12868 89
imp 12869 89
imp 12863 12870
imp 12871 89
* 12086 127
s 12873
= 7 12874
imp 12875 89
all 12876
imp 12877 89
* 1 12874
+ 12879 5
= 446 12880
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
imp 12878 12885
imp 12886 89
imp 12872 12887
imp 12857 12888
imp 774 12645
imp 5971 12890
all 12891
spec 12892 6 2016
spec 12889 58 12893
= 12853 6
imp 12895 89
all 12896
imp 12897 89
imp 4208 12898
spec 175 6 2016
spec 12899 597 12900
mp 1116 12901 2016
mp 12852 12894 12902
= 740 798
imp 12904 89
all 12905
imp 12906 89
* 380 590
s 12908
= 7 12909
imp 12910 89
all 12911
imp 12912 89
* 1 12909
+ 12914 5
= 597 12915
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
imp 12913 12920
imp 12921 89
= 12085 12859
imp 12923 89
all 12924
imp 12925 89
+ 12864 1510
= 597 12927
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
imp 12926 12932
imp 12933 89
imp 12922 12934
imp 12907 12935
* 281 597
s 12937
= 280 12938
imp 12939 89
all 12940
imp 12941 89
* 1 12938
+ 12943 278
= 765 12944
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
imp 12942 12949
imp 12950 89
imp 774 12951
imp 1218 12952
all 12953
spec 12954 5 2016
spec 12936 1 12955
mp 1116 12956 2016
all 12892
imp 1454 808
all 12959
all 12960
= 740 1187
imp 12962 89
all 12963
imp 12964 89
imp 699 12922
imp 12965 12966
imp 12961 12967
* 168 798
s 12969
= 7 12970
imp 12971 89
all 12972
imp 12973 89
* 1 12970
+ 12975 5
= 1036 12976
imp 12977 89
all 12978
imp 12979 89
imp 12980 89
imp 12974 12981
imp 12982 89
imp 12983 774
imp 1418 12984
all 12985
all 12986
imp 12645 774
imp 5971 12988
imp 12987 12989
all 12990
* 168 1036
s 12992
= 7 12993
imp 12994 89
all 12995
imp 12996 89
* 1 12993
+ 12998 5
= 1179 12999
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
imp 12997 13004
imp 13005 89
imp 13006 807
imp 589 13007
all 13008
all 13009
imp 606 807
imp 815 13011
imp 13010 13012
all 13013
all 13014
* 168 1179
s 13016
= 7 13017
imp 13018 89
all 13019
imp 13020 89
* 1 13017
+ 13022 5
= 1084 13023
imp 13024 89
all 13025
imp 13026 89
imp 13027 89
imp 13021 13028
imp 13029 89
= 1036 599
imp 13031 89
all 13032
imp 13033 89
imp 13034 89
imp 596 13035
imp 13036 89
imp 13030 13037
imp 589 13038
all 13039
all 13040
= 765 718
imp 13042 89
all 13043
imp 13044 89
imp 13045 89
imp 716 13046
imp 13047 89
imp 13048 12983
imp 815 13049
imp 13041 13050
all 13051
all 13052
all 13053
* 168 1084
s 13055
= 7 13056
imp 13057 89
all 13058
imp 13059 89
* 1 13056
+ 13061 5
= 1047 13062
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
imp 13060 13067
imp 13068 89
imp 13069 606
imp 589 13070
all 13071
all 13072
imp 822 13006
imp 815 13074
imp 13073 13075
all 13076
all 13077
all 13078
all 13079
= 1076 800
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
imp 797 13085
imp 13086 89
imp 13087 606
imp 589 13088
all 13089
all 13090
= 1084 599
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
imp 596 13096
imp 13097 89
imp 822 13098
imp 815 13099
imp 13091 13100
all 13101
all 13102
all 13103
all 13104
all 13105
spec 831 446 2016
spec 13106 127 13107
spec 13080 112 13108
spec 13054 17 13109
spec 13015 1022 13110
spec 12991 5 13111
spec 12968 1 13112
mp 12958 13113 2016
mp 11679 13114 2016
mp 277 13115 2016
mp 12645 12957 13116
mp 12847 12903 13117
intro 13118
= 25 765
imp 13120 89
all 13121
imp 13122 89
imp 3827 89
imp 13124 4208
imp 121 13125
spec 210 5 2016
spec 13126 597 13127
= 740 6
imp 13129 89
all 13130
imp 13131 89
imp 13132 121
spec 349 5 2016
spec 13133 597 13134
mp 11679 13135 2016
mp 13123 13128 13136
mp 12832 13137 2016
mp 1116 13119 13138
mp 296 2016 13139
intro 13140
* 6 17
s 13142
+ 13143 1
s 6
* 13145 127
s 13146
= 13144 13147
imp 13148 89
all 13149
imp 13150 89
* 1 13147
+ 13152 13142
= 446 13153
imp 13154 89
all 13155
imp 13156 89
imp 13157 89
imp 13151 13158
imp 13159 89
subst 3237 5 597 2016 3268
+ 1189 1
* 1458 127
s 13163
= 13162 13164
imp 13165 89
all 13166
imp 13167 89
* 1 13164
+ 13169 1188
= 446 13170
imp 13171 89
all 13172
imp 13173 89
imp 13174 89
imp 13168 13175
imp 13176 89
= 7 5976
imp 13178 89
all 13179
imp 13180 89
* 1 5976
+ 13182 5
= 127 13183
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
imp 13181 13188
imp 13189 89
= 1023 5976
imp 13191 89
all 13192
imp 13193 89
+ 13182 597
= 127 13195
imp 13196 89
all 13197
imp 13198 89
imp 13199 89
imp 13194 13200
imp 13201 89
= 2689 6006
imp 13203 89
all 13204
imp 13205 89
* 1 6006
+ 13207 765
= 446 13208
imp 13209 89
all 13210
imp 13211 89
imp 13212 89
imp 13206 13213
imp 13214 89
= 7 6006
imp 13216 89
all 13217
imp 13218 89
+ 13207 5
= 446 13220
imp 13221 89
all 13222
imp 13223 89
imp 13224 89
imp 13219 13225
imp 13226 89
imp 13227 11244
imp 13215 13228
= 169 6033
imp 13230 89
all 13231
imp 13232 89
* 1 6033
+ 13234 17
= 590 13235
imp 13236 89
all 13237
imp 13238 89
imp 13239 89
imp 13233 13240
imp 13241 89
= 7 6033
imp 13243 89
all 13244
imp 13245 89
+ 13234 5
= 590 13247
imp 13248 89
all 13249
imp 13250 89
imp 13251 89
imp 13246 13252
imp 13253 89
imp 13254 104
imp 13242 13255
all 13256
= 169 12909
imp 13258 89
all 13259
imp 13260 89
+ 12914 17
= 597 13262
imp 13263 89
all 13264
imp 13265 89
imp 13266 89
imp 13261 13267
imp 13268 89
imp 12922 104
imp 13269 13270
all 13271
all 13272
= 765 540
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
imp 538 13278
imp 13279 89
= 765 692
imp 13281 89
all 13282
imp 13283 89
imp 13284 89
imp 691 13285
imp 13286 89
imp 13287 104
imp 13280 13288
all 13289
all 13290
all 13291
spec 705 112 2016
spec 13292 17 13293
spec 13273 597 13294
spec 13257 590 13295
spec 13229 1 13296
* 1222 446
s 13298
= 1023 13299
imp 13300 89
all 13301
imp 13302 89
* 1 13299
+ 13304 597
= 590 13305
imp 13306 89
all 13307
imp 13308 89
imp 13309 89
imp 13303 13310
imp 13311 89
= 2689 1222
imp 13313 89
all 13314
imp 13315 89
= 3503 1187
imp 13317 89
all 13318
imp 13319 89
* 1187 590
s 13321
= 7 13322
imp 13323 89
all 13324
imp 13325 89
* 1 13322
+ 13327 5
= 597 13328
imp 13329 89
all 13330
imp 13331 89
imp 13332 89
imp 13326 13333
imp 13334 89
imp 13335 13227
imp 13320 13336
spec 12892 597 2016
spec 13337 590 13338
spec 92 1022 2016
mp 13316 13339 13340
mp 13312 13341 2016
mp 13202 13297 13342
= 169 503
imp 13344 89
all 13345
imp 13346 89
* 1 503
+ 13348 17
= 446 13349
imp 13350 89
all 13351
imp 13352 89
imp 13353 89
imp 13347 13354
imp 13355 89
subst 13356 5 597 2016 2016
mp 13190 13343 13357
subst 13177 590 1 13358 2016
subst 13160 597 5 13161 13359
mp 296 2016 13360
intro 13361
mp 12832 13141 13362
intro 13363
dne 13364
intro 13365
intro 13366
gen 13367
gen 13368
mp 11682 2016 13369
mp 12620 13370 2016
intro 13371
mp 12623 12830 13372
intro 13373
mp 12626 12787 13374
intro 13375
mp 12785 12786 13376
intro 13377
intro 13378
mp 12649 2016 2016
intro 13380
intro 13381
mp 12651 2016 13382
intro 13383
dne 13384
mp 12649 13379 13385
intro 13386
mp 12620 2016 2016
intro 13388
intro 13389
mp 12651 2016 13390
intro 13391
dne 13392
mp 12620 13387 13393
intro 13394
mp 12652 13395 2016
mp 12751 2016 13396
intro 13397
gen 13398
mp 12654 2016 13399
intro 13400
dne 13401
mp 12724 2016 13402
intro 13403
gen 13404
mp 12657 12697 13405
intro 13406
dne 13407
intro 13408
mp 754 2016 2016
intro 13410
intro 13411
mp 837 2016 13412
intro 13413
dne 13414
mp 754 13409 13415
intro 13416
mp 835 2016 2016
intro 13418
intro 13419
mp 837 2016 13420
intro 13421
dne 13422
mp 835 13417 13423
intro 13424
mp 838 2016 2016
intro 13426
intro 13427
mp 840 2016 13428
intro 13429
dne 13430
mp 838 13425 13431
intro 13432
mp 840 2016 12365
intro 13434
dne 13435
mp 258 13433 13436
intro 13437
mp 841 13438 2016
mp 12632 2016 13439
intro 13440
gen 13441
mp 843 2016 13442
intro 13443
dne 13444
mp 12605 2016 13445
intro 13446
gen 13447
mp 846 2016 13448
intro 13449
dne 13450
intro 13451
gen 13452
gen 13453
mp 889 12578 13454
intro 13455
* 380 597
s 13457
= 7 13458
imp 13459 89
all 13460
imp 13461 89
* 1 13458
+ 13463 5
= 765 13464
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
imp 13462 13469
imp 13470 89
imp 13471 89
all 13472
imp 807 89
all 13474
imp 13475 89
= 1036 270
imp 13477 89
all 13478
imp 13479 89
imp 13480 89
imp 268 13481
imp 13482 89
imp 13483 89
all 13484
imp 13485 89
all 13486
spec 417 590 2016
spec 13487 446 13488
spec 13476 5 13489
= 169 13458
imp 13491 89
all 13492
imp 13493 89
+ 13463 17
= 765 13495
imp 13496 89
all 13497
imp 13498 89
imp 13499 89
imp 13494 13500
imp 13501 89
* 636 765
s 13503
= 7 13504
imp 13505 89
all 13506
imp 13507 89
* 1 13504
+ 13509 5
= 798 13510
imp 13511 89
all 13512
imp 13513 89
imp 13514 89
imp 13508 13515
imp 13516 89
* 636 590
s 13518
= 169 13519
imp 13520 89
all 13521
imp 13522 89
* 1 13519
+ 13524 17
= 597 13525
imp 13526 89
all 13527
imp 13528 89
imp 13529 89
imp 13523 13530
imp 13531 89
= 7 13519
imp 13533 89
all 13534
imp 13535 89
+ 13524 5
= 597 13537
imp 13538 89
all 13539
imp 13540 89
imp 13541 89
imp 13536 13542
imp 13543 89
imp 13544 104
imp 13532 13545
* 638 597
s 13547
= 169 13548
imp 13549 89
all 13550
imp 13551 89
* 1 13548
+ 13553 17
= 765 13554
imp 13555 89
all 13556
imp 13557 89
imp 13558 89
imp 13552 13559
imp 13560 89
= 7 13548
imp 13562 89
all 13563
imp 13564 89
+ 13553 5
= 765 13566
imp 13567 89
all 13568
imp 13569 89
imp 13570 89
imp 13565 13571
imp 13572 89
imp 13573 104
imp 13561 13574
all 13575
* 380 765
s 13577
= 169 13578
imp 13579 89
all 13580
imp 13581 89
* 1 13578
+ 13583 17
= 798 13584
imp 13585 89
all 13586
imp 13587 89
imp 13588 89
imp 13582 13589
imp 13590 89
= 7 13578
imp 13592 89
all 13593
imp 13594 89
+ 13583 5
= 798 13596
imp 13597 89
all 13598
imp 13599 89
imp 13600 89
imp 13595 13601
imp 13602 89
imp 13603 104
imp 13591 13604
all 13605
all 13606
= 1036 540
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
imp 538 13612
imp 13613 89
= 1036 692
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
imp 691 13619
imp 13620 89
imp 13621 104
imp 13614 13622
all 13623
all 13624
all 13625
spec 705 446 2016
spec 13626 127 13627
spec 13607 17 13628
spec 13576 1 13629
spec 13546 5 13630
imp 13517 13544
imp 1634 13632
imp 758 12984
all 13634
spec 13635 17 2016
spec 13633 1 13636
mp 1959 13637 2016
mp 13471 13638 2016
mp 12084 13631 13639
mp 12253 13640 2016
subst 13517 1 5 13641 2016
mp 13502 2016 13642
intro 13643
gen 13644
mp 13473 13490 13645
intro 13646
dne 13647
intro 13648
intro 13649
intro 13650
gen 13651
gen 13652
gen 13653
gen 13654
gen 13655
gen 13656
gen 13657
mp 832 13456 13658
intro 13659
imp 445 365
imp 326 13661
all 13662
+ 446 17
+ 13664 1
= 13665 5
imp 13666 89
all 13667
imp 13668 89
imp 13669 89
imp 13663 13670
imp 13671 89
imp 13672 89
imp 326 13673
imp 13674 89
imp 13675 89
all 13676
+ 1312 1
= 13678 5
imp 13679 89
all 13680
imp 13681 89
imp 13682 89
imp 368 13683
imp 13684 89
imp 13685 89
imp 326 13686
imp 13687 89
imp 13688 89
all 13689
imp 13690 89
spec 378 113 2016
spec 13691 5 13692
imp 807 277
imp 948 13694
all 13695
all 13696
imp 13697 89
imp 1004 13698
imp 13699 89
imp 13700 89
all 13701
imp 13702 89
imp 13703 89
all 13704
imp 13705 89
imp 774 725
imp 758 13707
all 13708
all 13709
imp 13710 89
all 13711
imp 3325 365
imp 326 13713
all 13714
= 1030 5
imp 13716 89
all 13717
imp 13718 89
imp 807 725
imp 948 13720
all 13721
all 13722
imp 13723 89
all 13724
imp 13725 89
imp 13719 13726
imp 13715 13727
imp 326 13728
imp 12983 725
imp 589 13730
all 13731
all 13732
imp 13733 89
all 13734
imp 13735 89
imp 9609 13736
imp 368 13737
imp 326 13738
all 13739
= 1179 599
imp 13741 89
all 13742
imp 13743 89
imp 13744 89
imp 596 13745
imp 13746 89
imp 13747 725
imp 589 13748
all 13749
all 13750
imp 13751 89
all 13752
imp 13753 89
imp 12131 13754
imp 368 13755
imp 326 13756
all 13757
all 13758
spec 738 127 2016
spec 13759 112 13760
spec 13740 17 13761
spec 13729 1 13762
mp 326 13763 2016
mp 13663 13764 2016
= 2051 13664
imp 13766 89
all 13767
imp 13768 89
= 1030 1312
imp 13770 89
all 13771
imp 13772 89
imp 13682 13719
imp 13773 13774
= 3349 17
imp 13776 89
all 13777
imp 13778 89
imp 108 9609
imp 13779 13780
all 13781
spec 125 127 2016
spec 13782 2048 13783
spec 13775 1 13784
= 2048 2048
spec 13767 5 2016
refl 2048
law 13788
mp 13786 13787 13789
intro 13790
mp 13769 13785 13791
mp 13669 13792 2016
mp 3249 13765 13793
imp 12983 277
imp 1116 13795
all 13796
all 13797
imp 13798 89
imp 4289 13799
imp 13800 89
imp 13801 89
all 13802
imp 13803 89
imp 13804 89
all 13805
imp 13806 89
= 637 12536
imp 13808 89
all 13809
imp 13810 89
* 1 12536
+ 13812 127
= 5 13813
imp 13814 89
all 13815
imp 13816 89
imp 13817 89
imp 13811 13818
imp 13819 89
= 127 12638
imp 13821 89
all 13822
imp 13823 89
imp 13824 89
imp 12636 13825
imp 13826 89
= 112 12638
imp 13828 89
all 13829
imp 13830 89
imp 13831 89
imp 12636 13832
imp 13833 89
imp 13827 13834
imp 948 13835
all 13836
all 13837
imp 13838 89
imp 13820 13839
imp 13840 89
imp 13841 89
all 13842
imp 3325 494
imp 326 13844
all 13845
imp 2074 575
imp 326 13847
all 13848
s 9790
= 169 13850
imp 13851 89
all 13852
imp 13853 89
* 1 13850
+ 13855 17
= 5 13856
imp 13857 89
all 13858
imp 13859 89
imp 13860 89
imp 13854 13861
imp 13862 89
= 446 599
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
imp 596 13868
imp 13869 89
imp 13870 613
imp 1116 13871
all 13872
all 13873
imp 13874 89
imp 13863 13875
imp 13876 89
imp 13877 89
all 13878
imp 13879 89
imp 361 13880
imp 13849 13881
imp 571 13882
imp 361 450
imp 326 13884
all 13885
= 5 12246
imp 13887 89
all 13888
imp 13889 89
imp 13890 89
imp 12245 13891
imp 13892 89
= 590 767
imp 13894 89
all 13895
imp 13896 89
imp 13897 89
imp 764 13898
imp 13899 89
= 112 767
imp 13901 89
all 13902
imp 13903 89
imp 13904 89
imp 764 13905
imp 13906 89
imp 13900 13907
imp 589 13908
all 13909
all 13910
imp 13911 89
imp 13893 13912
imp 13913 89
imp 13914 89
all 13915
imp 13916 89
imp 445 13917
imp 13886 13918
imp 441 13919
all 13920
spec 629 1 2016
spec 628 5 13922
spec 13921 112 13923
spec 13883 17 13924
mp 322 13925 2016
mp 13846 13926 2016
= 13678 17
imp 13928 89
all 13929
imp 13930 89
= 113 1312
imp 13932 89
all 13933
imp 13934 89
= 128 2893
imp 13936 89
all 13937
imp 13938 89
+ 2893 1
= 13940 5
imp 13941 89
all 13942
imp 13943 89
imp 13944 710
imp 13939 13945
= 2051 17
imp 13947 89
all 13948
imp 13949 89
imp 108 3249
imp 13950 13951
all 13952
spec 125 17 2016
spec 13953 13664 13954
spec 13946 5 13955
+ 17 446
= 13957 13664
spec 13933 446 2016
spec 3132 446 3133
mp 13958 13959 13960
intro 13961
mp 13935 13956 13962
mp 13931 13963 2016
mp 117 13927 13964
= 2065 1810
imp 13966 89
all 13967
imp 13968 89
+ 1815 590
= 17 13970
imp 13971 89
all 13972
imp 13973 89
imp 13974 89
imp 13969 13975
imp 13976 89
imp 13006 277
imp 1805 13978
all 13979
all 13980
imp 13981 89
imp 13977 13982
imp 13983 89
imp 13984 89
all 13985
imp 13986 89
imp 13987 89
all 13988
imp 13989 89
spec 13988 1 2016
imp 807 13834
imp 948 13992
all 13993
all 13994
imp 13995 89
imp 13820 13996
imp 13997 89
spec 13802 17 2016
mp 13820 2016 2016
= 446 12915
imp 14001 89
all 14002
imp 14003 89
imp 14004 89
imp 12913 14005
imp 14006 89
= 127 12915
imp 14008 89
all 14009
imp 14010 89
imp 14011 89
imp 12913 14012
imp 14013 89
imp 14007 14014
imp 2993 14015
= 446 767
imp 14017 89
all 14018
imp 14019 89
imp 14020 89
imp 764 14021
imp 14022 89
imp 13900 14023
imp 1805 14024
all 14025
spec 14026 5 2016
spec 14016 1 14027
mp 948 14028 2016
* 380 798
s 14030
= 7 14031
imp 14032 89
all 14033
imp 14034 89
* 1 14031
+ 14036 5
= 1036 14037
imp 14038 89
all 14039
imp 14040 89
imp 14041 89
imp 14035 14042
imp 14043 89
imp 14044 14007
imp 2993 14045
imp 13006 13900
imp 1805 14047
all 14048
spec 14049 5 2016
spec 14046 1 14050
mp 948 14051 2016
mp 807 14052 2016
mp 13827 14029 14053
intro 14054
intro 14055
gen 14056
gen 14057
mp 13995 14000 14058
intro 14059
mp 13998 13999 14060
intro 14061
mp 13804 13991 14062
intro 14063
intro 14064
mp 13838 2016 2016
intro 14066
intro 14067
mp 13840 2016 14068
intro 14069
dne 14070
mp 13838 14065 14071
intro 14072
intro 14000
intro 14074
mp 13840 2016 14075
intro 14076
dne 14077
mp 13820 14073 14078
intro 14079
mp 13841 14080 2016
mp 13990 2016 14081
intro 14082
gen 14083
mp 13843 13965 14084
intro 14085
dne 14086
mp 13807 2016 14087
intro 14088
gen 14089
mp 13712 13794 14090
intro 14091
dne 14092
intro 14093
mp 13669 2016 2016
intro 14095
intro 14096
mp 13671 2016 14097
intro 14098
dne 14099
mp 13669 14094 14100
intro 14101
mp 13663 2016 2016
intro 14103
intro 14104
mp 13671 2016 14105
intro 14106
dne 14107
mp 13663 14102 14108
intro 14109
mp 13672 2016 2016
intro 14111
intro 14112
mp 13674 2016 14113
intro 14114
dne 14115
mp 13672 14110 14116
intro 14117
mp 326 2016 2016
intro 14119
intro 14120
mp 13674 2016 14121
intro 14122
dne 14123
mp 326 14118 14124
intro 14125
mp 13675 14126 2016
mp 13706 2016 14127
intro 14128
gen 14129
mp 13677 13693 14130
intro 14131
dne 14132
gen 14133
gen 14134
gen 14135
gen 14136
mp 791 13660 14137
intro 14138
= 169 127
imp 14140 89
all 14141
imp 14142 89
imp 774 13834
imp 14143 14144
all 14145
all 14146
imp 14147 89
all 14148
imp 14149 89
imp 361 14150
all 14151
spec 14151 5 2016
spec 92 5 2016
mp 4239 14153 14154
intro 14155
= 169 636
imp 14157 89
all 14158
imp 14159 89
imp 14160 14144
all 14161
all 14162
imp 14163 89
all 14164
imp 14165 89
imp 501 14166
imp 14151 14167
all 14168
= 2 17
imp 14170 89
all 14171
imp 14172 89
imp 262 726
all 14174
all 14175
imp 14176 89
all 14177
imp 14178 89
imp 14173 14179
ind 14151
= 0 270
imp 14182 89
all 14183
imp 14184 89
imp 14185 89
imp 268 14186
imp 14187 89
imp 12645 14188
imp 262 14189
all 14190
all 14191
spec 14177 0 2016
= 740 0
imp 14194 89
all 14195
imp 14196 89
imp 97 4208
imp 14197 14198
spec 4217 0 4218
spec 14199 5 14200
mp 262 14201 2016
spec 97 5 2016
mp 14173 14202 14203
mp 4203 4204 14204
intro 14205
dne 14206
intro 14207
intro 14208
gen 14209
gen 14210
mp 14192 14193 14211
intro 14212
intro 14213
mp 14180 14181 14214
mp 361 2016 2016
= 169 638
imp 14217 89
all 14218
imp 14219 89
imp 807 613
imp 14220 14221
all 14222
all 14223
imp 14224 89
all 14225
imp 14226 89
imp 12922 89
all 14228
imp 774 89
all 14230
imp 14231 89
= 798 270
imp 14233 89
all 14234
imp 14235 89
imp 14236 89
imp 268 14237
imp 14238 89
imp 14239 89
all 14240
imp 14241 89
all 14242
spec 417 446 2016
spec 14243 127 14244
spec 14232 5 14245
imp 12983 13907
imp 852 14247
all 14248
all 14249
imp 14250 89
all 14251
imp 14252 89
* 636 446
s 14254
= 169 14255
imp 14256 89
all 14257
imp 14258 89
* 1 14255
+ 14260 17
= 5 14261
imp 14262 89
all 14263
imp 14264 89
imp 14265 89
imp 14259 14266
imp 14267 89
imp 14023 13907
imp 758 14269
all 14270
all 14271
imp 14272 89
imp 14268 14273
imp 14274 89
imp 14275 89
all 14276
= 313 446
imp 14278 89
all 14279
imp 14280 89
= 59 590
imp 14282 89
all 14283
imp 14284 89
imp 3325 14285
imp 326 14286
all 14287
* 638 590
s 14289
= 169 14290
imp 14291 89
all 14292
imp 14293 89
* 1 14290
+ 14295 17
= 5 14296
imp 14297 89
all 14298
imp 14299 89
imp 14300 89
imp 14294 14301
imp 14302 89
= 590 800
imp 14304 89
all 14305
imp 14306 89
imp 14307 89
imp 797 14308
imp 14309 89
= 112 800
imp 14311 89
all 14312
imp 14313 89
imp 14314 89
imp 797 14315
imp 14316 89
imp 14310 14317
imp 948 14318
all 14319
all 14320
imp 14321 89
imp 14303 14322
imp 14323 89
imp 14324 89
all 14325
imp 14326 89
imp 3325 14327
imp 14288 14328
imp 14281 14329
= 313 590
imp 14331 89
all 14332
imp 14333 89
= 59 597
imp 14335 89
all 14336
imp 14337 89
imp 361 14338
imp 326 14339
all 14340
= 5 13495
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
imp 13494 14346
imp 14347 89
= 597 12976
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
imp 12974 14353
imp 14354 89
= 112 12976
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
imp 12974 14360
imp 14361 89
imp 14355 14362
imp 589 14363
all 14364
all 14365
imp 14366 89
imp 14348 14367
imp 14368 89
imp 14369 89
all 14370
imp 14371 89
imp 2074 14372
imp 14341 14373
imp 14334 14374
all 14375
= 765 599
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
imp 596 14381
imp 14382 89
imp 14383 613
imp 589 14384
all 14385
all 14386
imp 14387 89
imp 585 14388
imp 14389 89
imp 14390 89
all 14391
imp 14392 89
imp 361 14393
imp 578 14394
imp 571 14395
all 14396
all 14397
spec 629 5 2016
spec 14398 112 14399
spec 14376 17 14400
spec 14330 1 14401
mp 441 14402 2016
= 8 597
imp 14404 89
all 14405
imp 14406 89
imp 14407 14285
imp 326 14408
spec 14409 1 2016
mp 326 14410 2016
= 128 590
imp 14412 89
all 14413
imp 14414 89
= 25 446
imp 14416 89
all 14417
imp 14418 89
imp 3249 108
imp 14419 14420
spec 125 1 2016
spec 124 112 14422
spec 14421 446 14423
mp 445 14424 2016
mp 14415 14425 2016
mp 2074 14411 14426
intro 14427
intro 14428
gen 14429
mp 453 14403 14430
= 3349 127
imp 14432 89
all 14433
imp 14434 89
imp 12131 108
imp 13123 14436
spec 124 590 14422
spec 14437 112 14438
* 636 597
s 14440
= 7 14441
imp 14442 89
all 14443
imp 14444 89
* 1 14441
+ 14446 5
= 765 14447
imp 14448 89
all 14449
imp 14450 89
imp 14451 89
imp 14445 14452
imp 14453 89
= 8 765
imp 14455 89
all 14456
imp 14457 89
imp 14454 14458
= 8 798
imp 14460 89
all 14461
imp 14462 89
imp 807 14463
all 14464
= 8 1036
imp 14466 89
all 14467
imp 14468 89
imp 13483 14469
all 14470
all 14471
spec 634 590 2016
spec 14472 446 14473
spec 14465 17 14474
spec 14459 1 14475
mp 12922 14476 2016
mp 14407 14439 14477
mp 14435 14478 2016
mp 445 14431 14479
imp 13006 14317
imp 11569 14481
all 14482
all 14483
imp 14484 89
all 14485
imp 14486 89
spec 14485 1 2016
= 5 446
imp 14489 89
= 740 597
imp 14491 89
all 14492
imp 14493 89
= 590 13596
imp 14495 89
all 14496
imp 14497 89
imp 14498 89
imp 13595 14499
imp 14500 89
= 127 13596
imp 14502 89
all 14503
imp 14504 89
imp 14505 89
imp 13595 14506
imp 14507 89
imp 14501 14508
imp 14494 14509
= 446 12976
imp 14511 89
all 14512
imp 14513 89
imp 14514 89
imp 12974 14515
imp 14516 89
imp 14355 14517
imp 1116 14518
all 14519
spec 14520 5 2016
spec 14510 1 14521
mp 758 14522 2016
* 380 1036
s 14524
= 7 14525
imp 14526 89
all 14527
imp 14528 89
* 1 14525
+ 14530 5
= 1179 14531
imp 14532 89
all 14533
imp 14534 89
imp 14535 89
imp 14529 14536
imp 14537 89
imp 14538 14501
imp 14494 14539
imp 13030 14355
imp 1116 14541
all 14542
spec 14543 5 2016
spec 14540 1 14544
mp 758 14545 2016
mp 12983 14546 2016
mp 14023 14523 14547
intro 14548
spec 13126 446 13127
spec 13133 446 13134
mp 852 14551 2016
mp 3994 14550 14552
mp 14490 14553 2016
mp 758 14549 14554
mp 13907 2016 14555
intro 14556
* 6 765
s 14558
= 169 14559
imp 14560 89
all 14561
imp 14562 89
* 1 14559
+ 14564 17
= 127 14565
imp 14566 89
all 14567
imp 14568 89
imp 14569 89
imp 14563 14570
imp 14571 89
subst 3237 5 446 2016 3268
* 848 798
s 14574
= 7 14575
imp 14576 89
all 14577
imp 14578 89
* 1 14575
+ 14580 5
= 1036 14581
imp 14582 89
all 14583
imp 14584 89
imp 14585 89
imp 14579 14586
imp 14587 89
* 1022 765
s 14589
= 7 14590
imp 14591 89
all 14592
imp 14593 89
* 1 14590
+ 14595 5
= 127 14596
imp 14597 89
all 14598
imp 14599 89
imp 14600 89
imp 14594 14601
imp 14602 89
= 637 14575
imp 14604 89
all 14605
imp 14606 89
+ 14580 127
= 1036 14608
imp 14609 89
all 14610
imp 14611 89
imp 14612 89
imp 14607 14613
imp 14614 89
* 1022 1036
s 14616
= 1046 14617
imp 14618 89
all 14619
imp 14620 89
* 1 14617
+ 14622 446
= 1179 14623
imp 14624 89
all 14625
imp 14626 89
imp 14627 89
imp 14621 14628
imp 14629 89
= 7 14617
imp 14631 89
all 14632
imp 14633 89
+ 14622 5
= 1179 14635
imp 14636 89
all 14637
imp 14638 89
imp 14639 89
imp 14634 14640
imp 14641 89
imp 14642 4691
imp 14630 14643
* 1222 1179
s 14645
= 169 14646
imp 14647 89
all 14648
imp 14649 89
* 1 14646
+ 14651 17
= 1084 14652
imp 14653 89
all 14654
imp 14655 89
imp 14656 89
imp 14650 14657
imp 14658 89
= 7 14646
imp 14660 89
all 14661
imp 14662 89
+ 14651 5
= 1084 14664
imp 14665 89
all 14666
imp 14667 89
imp 14668 89
imp 14663 14669
imp 14670 89
imp 14671 104
imp 14659 14672
all 14673
* 380 1084
s 14675
= 169 14676
imp 14677 89
all 14678
imp 14679 89
* 1 14676
+ 14681 17
= 1047 14682
imp 14683 89
all 14684
imp 14685 89
imp 14686 89
imp 14680 14687
imp 14688 89
= 7 14676
imp 14690 89
all 14691
imp 14692 89
+ 14681 5
= 1047 14694
imp 14695 89
all 14696
imp 14697 89
imp 14698 89
imp 14693 14699
imp 14700 89
imp 14701 104
imp 14689 14702
all 14703
all 14704
= 1076 540
imp 14706 89
all 14707
imp 14708 89
imp 14709 89
imp 538 14710
imp 14711 89
= 1076 692
imp 14713 89
all 14714
imp 14715 89
imp 14716 89
imp 691 14717
imp 14718 89
imp 14719 104
imp 14712 14720
all 14721
all 14722
all 14723
spec 705 798 2016
spec 14724 765 14725
spec 14705 446 14726
spec 14674 112 14727
spec 14644 1 14728
mp 14615 14729 2016
mp 14588 14730 2016
subst 14603 112 1 14731 2016
intro 14732
* 6 1036
s 14734
= 169 14735
imp 14736 89
all 14737
imp 14738 89
* 1 14735
+ 14740 17
= 1179 14741
imp 14742 89
all 14743
imp 14744 89
imp 14745 89
imp 14739 14746
imp 14747 89
subst 11284 446 5 14573 11345
subst 14748 5 446 14749 2016
mp 14588 14733 14750
subst 14572 446 5 14573 14751
mp 13907 2016 14752
intro 14753
mp 14490 14557 14754
intro 14755
dne 14756
intro 14757
intro 14758
gen 14759
gen 14760
mp 14250 14488 14761
intro 14762
intro 14763
mp 14272 2016 2016
intro 14765
intro 14766
mp 14274 2016 14767
intro 14768
dne 14769
mp 14272 14764 14770
intro 14771
mp 14268 2016 2016
intro 14773
intro 14774
mp 14274 2016 14775
intro 14776
dne 14777
mp 14268 14772 14778
intro 14779
mp 14275 14780 2016
mp 14487 2016 14781
intro 14782
gen 14783
mp 14277 14480 14784
intro 14785
dne 14786
mp 14253 2016 14787
intro 14788
gen 14789
mp 14229 14246 14790
intro 14791
dne 14792
mp 14227 2016 14793
intro 14794
gen 14795
mp 14149 14216 14796
intro 14797
dne 14798
intro 14799
= 25 168
imp 14801 89
all 14802
imp 14803 89
imp 186 108
imp 14804 14805
spec 124 193 14422
spec 14806 17 14807
spec 102 1 2016
mp 102 14808 14809
mp 501 14810 2016
mp 361 14800 14811
intro 14812
intro 14813
gen 14814
mp 14169 14215 14815
mp 14152 14156 14816
intro 14817
intro 14818
intro 14819
gen 14820
gen 14821
gen 14822
gen 14823
mp 739 14139 14824
intro 14825
+ 548 5
= 14827 446
imp 14828 89
all 14829
imp 14830 89
imp 14831 89
imp 691 14832
imp 14833 89
+ 548 17
= 14835 446
imp 14836 89
all 14837
imp 14838 89
imp 14839 89
imp 538 14840
imp 14841 89
= 740 14255
imp 14843 89
all 14844
imp 14845 89
* 14255 1
+ 14847 112
= 14848 590
imp 14849 89
all 14850
imp 14851 89
imp 14852 89
imp 14846 14853
imp 14854 89
= 7 14255
imp 14856 89
all 14857
imp 14858 89
+ 14847 5
= 14860 590
imp 14861 89
all 14862
imp 14863 89
imp 14864 89
imp 14859 14865
imp 14866 89
imp 14867 3827
imp 14855 14868
* 14290 1
+ 14870 17
= 14871 597
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
imp 14294 14876
imp 14877 89
= 7 14290
imp 14879 89
all 14880
imp 14881 89
+ 14870 5
= 14883 597
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
imp 14882 14888
imp 14889 89
imp 14890 104
imp 14878 14891
all 14892
= 662 765
imp 14894 89
all 14895
imp 14896 89
imp 14897 89
imp 661 14898
imp 14899 89
= 386 765
imp 14901 89
all 14902
imp 14903 89
imp 14904 89
imp 384 14905
imp 14906 89
imp 14907 104
imp 14900 14908
all 14909
all 14910
spec 681 127 2016
spec 14911 263 14912
spec 14893 5 14913
spec 14869 1 14914
+ 14260 5
= 590 14916
imp 14917 89
all 14918
imp 14919 89
imp 14920 89
imp 14859 14921
imp 14922 89
imp 14923 14867
* 592 1
+ 14925 5
= 14926 597
imp 14927 89
all 14928
imp 14929 89
imp 14930 89
imp 596 14931
imp 14932 89
imp 606 14933
all 14934
= 765 270
imp 14936 89
all 14937
imp 14938 89
imp 14939 89
imp 268 14940
imp 14941 89
= 400 765
imp 14943 89
all 14944
imp 14945 89
imp 14946 89
imp 268 14947
imp 14948 89
imp 14942 14949
all 14950
all 14951
spec 686 127 2016
spec 14952 112 14953
spec 14935 17 14954
spec 14924 5 14955
mp 547 14956 2016
mp 14842 14915 14957
spec 14924 1 14955
mp 699 14959 2016
mp 14834 14958 14960
intro 14961
intro 14962
gen 14963
gen 14964
gen 14965
gen 14966
gen 14967
mp 706 14826 14968
intro 14969
mp 268 2016 2016
intro 14971
intro 14972
mp 276 2016 14973
intro 14974
dne 14975
mp 268 2016 14976
mp 274 2016 2016
intro 14978
intro 14979
mp 276 2016 14980
intro 14981
dne 14982
spec 14837 1 2016
* 506 5
+ 14985 17
= 14986 1
subst 2047 127 270 2016 2084
= 14986 42
= 548 539
spec 66 264 2016
spec 14990 1 14991
refl 400
law 14993
subst 14989 399 269 14992 14994
subst 14987 270 127 14988 14995
mp 401 14984 14996
intro 14997
mp 14839 2016 14998
intro 14999
gen 15000
mp 273 14983 15001
intro 15002
dne 15003
mp 404 14977 15004
intro 15005
intro 15006
gen 15007
gen 15008
gen 15009
gen 15010
mp 687 14970 15011
intro 15012
imp 648 89
all 15014
+ 643 17
= 644 15016
= 2133 2175
imp 15018 4575
spec 11444 17 11445
spec 15019 643 15020
+ 7131 127
= 15022 1
+ 5963 112
+ 7131 112
= 15024 15025
imp 361 3827
imp 121 15027
spec 214 5 2016
spec 15028 1 15029
= 740 638
imp 15031 89
all 15032
imp 15033 89
= 637 848
imp 15035 89
all 15036
imp 15037 89
+ 952 112
= 15039 590
+ 5963 127
= 15041 590
imp 15042 204
imp 15040 15043
imp 15038 15044
= 1046 1022
imp 15046 89
all 15047
imp 15048 89
+ 1120 127
= 15050 597
+ 7523 446
= 15052 597
imp 15053 204
imp 15051 15054
imp 15049 15055
all 15056
= 2065 1222
imp 15058 89
all 15059
imp 15060 89
+ 1809 446
= 15062 765
+ 7363 17
= 15064 765
imp 15065 204
imp 15063 15066
imp 15061 15067
all 15068
all 15069
+ 1223 112
= 15071 798
* 1222 1
+ 15073 17
= 15074 798
imp 15075 204
imp 15072 15076
imp 3610 15077
all 15078
all 15079
all 15080
= 644 1036
= 647 1036
imp 15083 204
imp 15082 15084
imp 642 15085
all 15086
all 15087
all 15088
all 15089
spec 656 446 2016
spec 15090 127 15091
spec 15081 17 15092
spec 15070 112 15093
spec 15057 1 15094
spec 15045 5 15095
mp 15034 15096 2016
mp 648 15097 2016
mp 645 15098 2016
mp 108 15030 15099
= 15022 590
= 15024 590
imp 15102 361
imp 15101 15103
imp 2471 15104
+ 1120 446
= 15106 597
+ 7523 127
= 15108 597
imp 15109 204
imp 15107 15110
imp 2597 15111
all 15112
+ 1809 590
= 15114 765
imp 15115 15066
imp 3471 15116
all 15117
all 15118
spec 15081 112 15092
spec 15119 17 15120
spec 15113 5 15121
spec 15105 1 15122
mp 642 15123 2016
mp 645 15124 2016
mp 648 15125 2016
mp 204 15100 15126
subst 3237 5 1 15127 3268
subst 3983 1 5 15128 4036
refl 15016
law 15130
subst 15026 5 1 15129 15131
= 1 15039
refl 647
law 15134
subst 15133 647 446 2016 15135
subst 11333 647 15016 15132 15136
subst 15023 446 15016 15137 2016
mp 15017 15021 15138
mp 3303 2016 15139
intro 15140
gen 15141
mp 15015 2016 15142
intro 15143
dne 15144
mp 37 2016 15145
intro 15146
gen 15147
mp 665 2016 15148
intro 15149
dne 15150
intro 15151
mp 673 2016 2016
intro 15153
intro 15154
mp 675 2016 15155
intro 15156
dne 15157
mp 673 15152 15158
intro 15159
mp 384 2016 2016
intro 15161
intro 15162
mp 675 2016 15163
intro 15164
dne 15165
mp 384 15160 15166
intro 15167
mp 676 15168 2016
intro 15169
mp 666 2016 2016
intro 15171
intro 15172
mp 668 2016 15173
intro 15174
dne 15175
mp 666 15170 15176
intro 15177
mp 661 2016 2016
intro 15179
intro 15180
mp 668 2016 15181
intro 15182
dne 15183
mp 661 15178 15184
intro 15185
mp 669 15186 2016
intro 15187
intro 15188
gen 15189
gen 15190
gen 15191
gen 15192
mp 682 15013 15193
intro 15194
s 15022
+ 15196 1
= 15197 15022
imp 15198 89
all 15199
imp 15200 89
spec 181 644 2016
+ 15039 1
= 15203 15022
imp 15204 89
all 15205
imp 15206 89
= 15197 15039
imp 15208 89
all 15209
imp 15210 89
+ 7134 446
s 15212
+ 15213 1
+ 7130 127
= 15214 15215
imp 15216 89
all 15217
imp 15218 89
+ 15215 1
= 15220 5
imp 15221 89
all 15222
imp 15223 89
= 15214 5
imp 15225 89
all 15226
imp 15227 89
imp 15224 15228
imp 15219 15229
* 1022 127
+ 15231 590
s 15232
+ 15233 1
= 15234 17
imp 15235 89
all 15236
imp 15237 89
= 15234 5
imp 15239 89
all 15240
imp 15241 89
imp 108 15242
imp 15238 15243
all 15244
s 644
spec 125 15246 2016
spec 15245 647 15247
spec 15230 644 15248
+ 7131 638
+ 15250 1
= 15251 15039
imp 15252 89
all 15253
imp 15254 89
= 15197 15250
imp 15256 89
all 15257
imp 15258 89
+ 7134 848
= 15214 15260
imp 15261 89
all 15262
imp 15263 89
+ 15260 1
= 15265 5
imp 15266 89
all 15267
imp 15268 89
imp 15269 15228
imp 15264 15270
+ 643 636
spec 15245 15272 15247
spec 15271 647 15273
+ 7131 636
+ 15275 1
= 15276 15250
imp 15277 89
all 15278
imp 15279 89
= 15197 15275
imp 15281 89
all 15282
imp 15283 89
+ 7134 638
= 15214 15285
imp 15286 89
all 15287
imp 15288 89
+ 15285 1
= 15290 5
imp 15291 89
all 15292
imp 15293 89
imp 15294 15228
imp 15289 15295
+ 643 380
spec 15245 15297 15247
spec 15296 15272 15298
= 15246 15297
= 15196 1
imp 15301 15228
spec 110 15246 2016
spec 15302 15297 15303
= 1 15275
addS 643 112
law 15306
refl 15297
law 15308
subst 15305 15297 15246 15307 15309
mp 15300 15304 15310
mp 15284 15299 15311
+ 7131 1
= 15313 7131
imp 15314 89
all 15315
imp 15316 89
+ 7134 1
= 15318 7134
imp 15319 89
all 15320
imp 15321 89
+ 7134 5
= 15290 15323
imp 15324 89
all 15325
imp 15326 89
imp 3320 15327
imp 15322 15328
+ 15231 1
= 15330 15231
imp 15331 89
all 15332
imp 15333 89
+ 15231 17
+ 15335 1
+ 15231 5
= 15336 15337
imp 15338 89
all 15339
imp 15340 89
imp 108 15341
imp 15334 15342
all 15343
+ 13298 1
= 15345 112
imp 15346 89
all 15347
imp 15348 89
+ 13298 17
+ 15350 1
= 15351 135
imp 15352 89
all 15353
imp 15354 89
imp 108 15355
imp 15349 15356
all 15357
all 15358
spec 144 643 2016
spec 15359 643 15360
spec 15344 380 15361
spec 15329 636 15362
spec 92 643 2016
mp 15317 15363 15364
mp 642 15365 2016
mp 15280 15312 15366
mp 15259 15274 15367
+ 952 1
= 15369 15039
imp 15370 89
all 15371
imp 15372 89
= 15251 952
imp 15374 89
all 15375
imp 15376 89
= 15265 7130
imp 15378 89
all 15379
imp 15380 89
+ 7130 1
= 15382 5
imp 15383 89
all 15384
imp 15385 89
imp 15386 15269
imp 15381 15387
+ 15231 1022
+ 15389 1
= 15390 17
imp 15391 89
all 15392
imp 15393 89
= 15390 5
imp 15395 89
all 15396
imp 15397 89
imp 108 15398
imp 15394 15399
all 15400
spec 125 15272 2016
spec 15401 646 15402
spec 15388 647 15403
* 638 168
+ 15405 1
= 15406 952
imp 15407 89
all 15408
imp 15409 89
= 15251 15405
imp 15411 89
all 15412
imp 15413 89
* 848 380
= 15265 15415
imp 15416 89
all 15417
imp 15418 89
+ 15415 1
= 15420 5
imp 15421 89
all 15422
imp 15423 89
imp 15424 15269
imp 15419 15425
* 636 6
spec 15401 15427 15402
spec 15426 646 15428
= 15272 15427
= 15250 1
imp 15431 15269
spec 110 15272 2016
spec 15432 15427 15433
= 1 15405
mulS 636 5
law 15436
refl 15427
law 15438
subst 15435 15427 15272 15437 15439
mp 15430 15434 15440
mp 15414 15429 15441
= 15420 1120
imp 15443 89
all 15444
imp 15445 89
imp 4208 15446
imp 12290 15447
= 1023 1022
imp 15449 89
all 15450
imp 15451 89
+ 5966 1
= 15453 1809
imp 15454 89
all 15455
imp 15456 89
imp 108 15457
imp 15452 15458
all 15459
* 1222 17
+ 15461 1
= 15462 148
imp 15463 89
all 15464
imp 15465 89
imp 108 15466
imp 2693 15467
all 15468
all 15469
spec 157 636 2016
spec 15470 636 15471
spec 15460 6 15472
spec 15448 1 15473
mp 12286 15474 12324
mp 186 15475 2016
mp 15410 15442 15476
mp 15377 15404 15477
= 647 647
spec 15371 17 2016
mp 15479 15480 15135
intro 15481
mp 15373 15478 15482
mp 15255 15368 15483
mp 15211 15249 15484
= 647 644
= 15039 1
imp 15487 15224
spec 110 647 2016
spec 15488 644 15489
= 1 15022
refl 644
law 15492
subst 15491 644 446 2016 15493
subst 15487 446 644 15494 2016
mp 15486 15490 15495
mp 15207 15485 15496
mp 15201 15202 15497
intro 15498
imp 204 89
spec 236 1 2016
spec 235 5 15501
mp 15500 15502 2016
mp 186 15499 15503
intro 15504
dne 15505
intro 15506
intro 15507
intro 15508
gen 15509
gen 15510
gen 15511
gen 15512
gen 15513
gen 15514
mp 657 15195 15515
intro 15516
+ 5 269
= 15518 127
spec 14417 269 2016
* 5 506
+ 17 15521
= 15522 1
= 25 42
spec 15 5 2016
spec 15524 269 15525
subst 15523 270 127 14988 15526
mp 15519 15520 15527
intro 15528
mp 14419 2016 15529
intro 15530
gen 15531
mp 273 14983 15532
intro 15533
dne 15534
intro 15535
gen 15536
gen 15537
gen 15538
gen 15539
mp 635 15517 15540
intro 15541
* 6 446
s 15543
* 15544 1
* 14255 17
s 15546
= 15545 15547
imp 15548 89
all 15549
imp 15550 89
imp 3953 15551
all 15552
imp 15553 89
all 15554
imp 204 450
imp 326 15556
all 15557
* 6 590
s 15559
* 15560 1
* 12909 17
s 15562
= 15561 15563
imp 15564 89
all 15565
imp 15566 89
imp 501 15567
all 15568
imp 15569 89
all 15570
imp 15571 89
imp 15558 15572
imp 441 15573
spec 520 17 2016
spec 15574 5 15575
mp 571 15576 2016
mp 578 15577 2016
+ 14260 112
= 5 15579
imp 15580 89
all 15581
imp 15582 89
imp 15583 89
imp 14846 15584
imp 15585 89
imp 774 13907
imp 758 15587
all 15588
all 15589
imp 15590 89
imp 15586 15591
imp 15592 89
imp 15593 89
all 15594
imp 15595 89
s 14985
* 505 446
+ 15598 17
* 15597 15599
+ 446 15600
= 15601 540
imp 15602 89
all 15603
imp 15604 89
imp 15605 89
imp 538 15606
imp 15607 89
* 14290 112
s 15609
* 14289 597
+ 15611 127
* 15610 15612
+ 597 15613
= 15614 599
imp 15615 89
all 15616
imp 15617 89
imp 15618 89
imp 596 15619
imp 15620 89
imp 606 15621
imp 589 15622
all 15623
all 15624
imp 15625 89
imp 15608 15626
imp 15627 89
s 399
* 263 127
+ 15630 5
* 15629 15631
+ 127 15632
spec 15594 15633 2016
= 25 505
imp 15635 89
all 15636
imp 15637 89
imp 121 13132
spec 175 5 2016
spec 15639 263 15640
= 128 505
imp 15642 89
all 15643
imp 15644 89
= 25 127
imp 15646 89
all 15647
imp 15648 89
= 113 446
imp 15650 89
all 15651
imp 15652 89
imp 3249 121
imp 15653 15654
= 128 17
imp 15656 89
all 15657
imp 15658 89
imp 108 710
imp 15659 15660
all 15661
spec 125 5 2016
spec 15662 112 15663
spec 15655 263 15664
mp 15649 15665 2016
+ 12808 1
= 15667 505
imp 15668 89
all 15669
imp 15670 89
= 128 12808
imp 15672 89
all 15673
imp 15674 89
* 51 446
= 2051 15676
imp 15677 89
all 15678
imp 15679 89
+ 15676 1
= 15681 5
imp 15682 89
all 15683
imp 15684 89
imp 15685 3249
imp 15680 15686
= 1030 17
imp 15688 89
all 15689
imp 15690 89
imp 108 13719
imp 15691 15692
all 15693
spec 125 112 2016
spec 15694 2197 15695
spec 15687 263 15696
= 112 2197
imp 4691 3249
spec 110 112 2016
spec 15699 2197 15700
= 1 12808
spec 56 112 2016
refl 2197
law 15704
subst 15702 2197 112 15703 15705
mp 15698 15701 15706
mp 15675 15697 15707
= 15681 643
imp 15709 89
all 15710
imp 15711 89
imp 3249 15712
imp 11892 15713
= 313 638
imp 15715 89
all 15716
imp 15717 89
+ 2194 1
= 15719 952
imp 15720 89
all 15721
imp 15722 89
imp 108 15723
imp 15718 15724
all 15725
= 15719 148
imp 15727 89
all 15728
imp 15729 89
imp 108 15730
imp 571 15731
all 15732
all 15733
spec 157 51 2016
spec 15734 168 15735
spec 15726 112 15736
spec 15714 112 15737
mp 11888 15738 11901
spec 92 112 2016
mp 3779 15739 15740
mp 15671 15708 15741
mp 15645 15666 15742
mp 15638 15641 15743
mp 538 2016 15744
* 1 15631
+ 15746 127
* 15747 264
+ 15748 5
= 15633 15749
spec 15603 15747 2016
s 548
* 15752 15599
+ 446 15753
* 1 15599
+ 15755 446
* 15756 506
+ 15757 17
= 15754 15758
s 14847
* 14254 590
+ 15761 5
* 15760 15762
+ 590 15763
* 1 15762
+ 15765 590
* 15766 14255
+ 15767 5
= 15764 15768
all 15769
s 14870
* 14289 17
+ 15772 5
* 15771 15773
+ 17 15774
* 1 15773
+ 15776 17
* 15777 14290
+ 15778 5
= 15775 15779
all 15780
all 15781
spec 533 263 2016
spec 15782 127 15783
spec 15770 5 15784
spec 15759 1 15785
mp 15750 15751 15786
intro 15787
mp 15605 15745 15788
intro 15789
mp 15608 2016 15790
= 14925 15613
imp 15792 89
all 15793
imp 15794 89
* 13458 1
= 15796 5
imp 15797 89
all 15798
imp 15799 89
= 10951 13495
imp 15801 89
all 15802
imp 15803 89
imp 15804 89
imp 13494 15805
imp 15806 89
imp 15800 15807
imp 13502 15808
+ 15761 112
* 15547 15810
= 169 13504
imp 15812 89
all 15813
imp 15814 89
+ 13509 17
= 798 15816
imp 15817 89
all 15818
imp 15819 89
imp 15820 89
imp 15815 15821
imp 15822 89
* 13504 1
= 15824 5
imp 15825 89
all 15826
imp 15827 89
+ 798 5
= 15829 15816
imp 15830 89
all 15831
imp 15832 89
imp 15833 89
imp 15815 15834
imp 15835 89
imp 15828 15836
imp 15823 15837
all 15838
= 169 14031
imp 15840 89
all 15841
imp 15842 89
+ 14036 17
= 1036 15844
imp 15845 89
all 15846
imp 15847 89
imp 15848 89
imp 15843 15849
imp 15850 89
* 14031 1
= 15852 5
imp 15853 89
all 15854
imp 15855 89
+ 1036 5
= 15857 15844
imp 15858 89
all 15859
imp 15860 89
imp 15861 89
imp 15843 15862
imp 15863 89
imp 15856 15864
imp 15851 15865
all 15866
all 15867
= 1179 540
imp 15869 89
all 15870
imp 15871 89
imp 15872 89
imp 538 15873
imp 15874 89
+ 1179 5
= 15876 540
imp 15877 89
all 15878
imp 15879 89
imp 15880 89
imp 538 15881
imp 15882 89
imp 552 15883
imp 15875 15884
all 15885
all 15886
all 15887
spec 566 590 2016
spec 15888 446 15889
spec 15868 5 15890
spec 15839 1 15891
spec 15809 15811 15892
mp 606 15893 2016
= 14925 15610
imp 15895 89
all 15896
imp 15897 89
* 848 597
s 15899
* 15900 127
s 15901
= 15796 15902
imp 15903 89
all 15904
imp 15905 89
* 15902 5
= 15796 15907
imp 15908 89
all 15909
imp 15910 89
imp 15906 15911
= 15824 17
imp 15913 89
all 15914
imp 15915 89
= 15824 69
imp 15917 89
all 15918
imp 15919 89
imp 15916 15920
all 15921
spec 346 15544 2016
spec 15922 15547 15923
spec 15912 15810 15924
= 7 590
imp 15926 89
all 15927
imp 15928 89
* 6 597
s 15930
* 15931 1
= 15932 15902
imp 15933 89
all 15934
imp 15935 89
imp 15929 15936
spec 15937 5 2016
mp 589 15938 2016
mp 15898 15925 15939
mp 15795 15894 15940
intro 15941
intro 15942
gen 15943
gen 15944
mp 15625 15791 15945
intro 15946
mp 15628 15634 15947
intro 15948
mp 15596 2016 15949
intro 15950
gen 15951
mp 15555 15578 15952
intro 15953
dne 15954
intro 15955
intro 15956
intro 15957
gen 15958
gen 15959
gen 15960
gen 15961
mp 630 15542 15962
intro 15963
mp 538 2016 2016
intro 15965
intro 15966
mp 546 2016 15967
intro 15968
dne 15969
mp 538 2016 15970
mp 544 2016 2016
intro 15972
intro 15973
mp 546 2016 15974
intro 15975
dne 15976
+ 590 17
= 15978 15579
imp 15979 89
all 15980
imp 15981 89
= 14847 17
imp 15983 89
all 15984
+ 14295 127
= 1542 15986
imp 15987 89
all 15988
imp 15989 89
* 8 14255
+ 15991 112
= 15978 15992
spec 15988 8 2016
* 18 14290
+ 15995 127
= 2175 15996
* 5 14255
+ 15998 112
subst 11171 590 15999 2016 11280
* 17 14290
+ 16001 127
+ 16002 1
= 16003 15996
* 14290 5
= 1 16005
refl 14847
law 16007
subst 16006 14847 17 2016 16008
subst 3165 17 14847 16009 3233
+ 16002 16005
= 16011 1
* 1 7791
+ 4716 112
+ 7792 16014
+ 5 16015
+ 8318 16016
+ 16013 16017
+ 1 16018
= 1 15996
= 15996 1
+ 7792 4716
+ 5 16022
+ 8318 16023
+ 16013 16024
+ 1 16025
+ 16026 112
+ 7812 4718
+ 17 16028
+ 5779 16029
+ 9014 16030
+ 5 16031
+ 16032 127
= 16033 1
+ 16025 112
+ 1 16035
+ 16031 127
+ 5 16037
= 16038 8
= 16037 1
+ 16024 112
+ 16013 16041
+ 16030 127
+ 9014 16043
+ 9014 1
= 16044 16045
= 16043 1
+ 16023 112
+ 8318 16048
+ 16029 127
+ 5779 16050
+ 5779 1
= 16051 16052
= 16050 1
+ 16022 112
+ 5 16055
+ 16028 127
+ 17 16057
= 16058 25
+ 16028 1
+ 4718 1
+ 7812 16061
= 16060 16062
+ 7948 5
+ 16064 1
+ 7948 8
= 16065 16066
all 16067
spec 23 7792 2016
spec 16068 4716 16069
spec 16063 112 16070
refl 16056
law 16072
subst 16059 16055 16015 16071 16073
+ 16029 1
+ 17 16060
= 16075 16076
spec 3071 16022 3072
spec 16077 112 16078
subst 16054 16056 16016 16074 16079
refl 16049
law 16081
subst 16053 16048 16016 16080 16082
+ 16030 1
+ 5779 16075
= 16084 16085
+ 5781 5
+ 16087 1
+ 5781 8
= 16088 16089
all 16090
spec 23 8318 2016
spec 16091 16023 16092
spec 16086 112 16093
subst 16047 16049 16017 16083 16094
refl 16042
law 16096
subst 16046 16041 16017 16095 16097
+ 16031 1
+ 9014 16084
= 16099 16100
+ 9021 5
+ 16102 1
+ 9021 8
= 16103 16104
all 16105
spec 23 16013 2016
spec 16106 16024 16107
spec 16101 112 16108
subst 16040 16042 16018 16098 16109
refl 16036
law 16111
subst 16039 16035 16018 16110 16112
+ 16032 1
+ 5 16099
= 16114 16115
spec 22 16025 2267
spec 16116 112 16117
subst 16034 16036 16019 16113 16118
= 15996 2133
= 15995 1
+ 7791 446
+ 51 16122
* 13 16123
+ 7783 590
+ 51 16125
* 3056 16126
= 16127 1
+ 16013 8318
+ 1 16129
+ 16130 16023
+ 9014 5779
+ 5 16132
+ 16133 16029
= 16134 1
+ 16129 16023
+ 1 16136
+ 16132 16029
+ 5 16138
= 16139 8
+ 16132 1
+ 9014 16052
= 16141 16142
spec 16106 8318 16107
spec 16143 16023 16144
refl 16137
law 16146
subst 16140 16136 16025 16145 16147
+ 16133 1
+ 5 16141
= 16149 16150
spec 22 16129 2267
spec 16151 16023 16152
subst 16135 16137 16026 16148 16153
* 1 16123
* 5 16123
+ 16155 16156
* 5 16126
* 17 16126
+ 16158 16159
= 16160 1
+ 16130 16156
+ 16133 16159
= 16163 16149
= 16159 1
* 5 16122
+ 3089 16166
* 17 16125
+ 2106 16168
= 16169 1
+ 5 16166
+ 17 16168
= 16172 25
+ 7783 1
* 17 16174
+ 7812 70
= 16175 16176
spec 3104 7791 3105
spec 16177 446 16178
refl 16171
law 16180
subst 16173 16166 16022 16179 16181
+ 1 16168
= 16169 16183
refl 16167
law 16185
subst 16184 3089 5 3094 16186
subst 16170 16171 16023 16182 16187
spec 3100 16122 3106
subst 16165 16167 16023 16188 16189
refl 16162
law 16191
subst 16164 16156 16023 16190 16192
+ 1 16159
= 16160 16194
= 16158 1
* 1 16122
+ 52 16197
* 5 16125
+ 3089 16199
= 16200 1
+ 1 16197
+ 5 16199
= 16203 8
* 5 16174
+ 9014 59
= 16205 16206
spec 74 1 2016
spec 73 7791 16208
spec 16207 446 16209
refl 16202
law 16211
subst 16204 16197 16129 16210 16212
+ 1 16199
= 16200 16214
refl 16198
law 16216
subst 16215 52 1 4532 16217
subst 16201 16202 16130 16213 16218
* 5 313
+ 3089 59
= 16220 16221
spec 73 51 16208
spec 16222 16122 16223
subst 16196 16198 16130 16219 16224
refl 16157
law 16226
subst 16195 16155 16130 16225 16227
subst 16161 16162 16131 16193 16228
* 3056 1
+ 59 70
= 16230 16231
spec 79 5 2219
spec 16232 16123 16233
subst 16128 16157 16131 16229 16234
subst 16128 16131 16026 16154 16235
* 13 14255
* 3056 14290
= 16238 16230
= 14290 1
+ 16122 51
+ 16125 51
= 16242 1
+ 7791 6929
+ 7783 313
+ 51 16174
= 16245 16246
+ 7814 8
+ 7814 1
+ 5 16249
= 16248 16250
all 16251
spec 34 7791 2016
spec 16252 51 16253
spec 16247 446 16254
+ 7791 6958
+ 7783 6826
= 16257 16174
refl 16256
law 16259
subst 16258 6958 6929 6961 16260
+ 16125 1
+ 7783 1030
= 16262 16263
+ 7814 5
+ 16265 1
= 16266 16248
all 16267
spec 23 7791 2016
spec 16268 446 16269
spec 16264 51 16270
subst 16243 16256 16244 16261 16271
subst 16243 16244 16123 16255 16272
s 16122
= 1 16242
+ 16122 0
s 16276
+ 16125 0
s 16278
= 16279 193
add0 16122
law 16281
refl 16277
law 16283
subst 16280 16276 16122 16282 16284
addS 16122 0
law 16286
subst 16243 16277 16274 16285 16287
refl 16241
law 16289
subst 16275 16241 16274 16288 16290
= 14290 193
= 14289 1
* 2103 446
* 6929 590
= 16295 1
+ 446 7791
spec 6959 7791 6960
+ 15676 7791
+ 10971 7783
+ 1 7783
= 16300 16301
spec 56 446 2016
refl 16299
law 16304
subst 16302 15676 446 16303 16305
= 8969 8971
spec 2240 127 2241
spec 16307 446 16308
subst 16296 16299 16297 16306 16309
subst 16296 16297 16122 16298 16310
= 14289 4709
= 638 1
spec 9423 51 9424
= 1 6958
= 6958 1
= 6965 193
add0 127
law 16318
refl 2143
law 16320
subst 16317 2142 127 16319 16321
addS 127 0
law 16323
subst 16316 2143 636 16322 16324
refl 2137
law 16326
subst 16315 2137 636 16325 16327
subst 16313 2137 2103 16314 16328
refl 14254
law 16330
subst 16312 636 2103 16329 16331
subst 16293 16294 16122 16311 16332
refl 14255
law 16334
subst 16292 14254 16122 16333 16335
subst 16240 16274 16241 16291 16336
subst 16240 16241 16123 16273 16337
refl 16237
law 16339
subst 16239 14255 16123 16338 16340
= 15995 14295
spec 15524 1 15525
refl 15991
law 16344
subst 16342 8 13 16343 16345
subst 16121 16237 16124 16341 16346
subst 16121 16124 16026 16236 16347
refl 15992
law 16349
subst 16120 15991 16026 16348 16350
subst 16021 16027 16019 16119 16351
subst 16020 15992 16019 16352 16350
+ 16016 16130
+ 4718 127
+ 7812 16355
+ 17 16356
+ 16357 16133
= 16358 1
+ 8318 16015
+ 16013 16360
+ 1 16361
+ 5 16362
+ 5779 16356
+ 9014 16364
+ 5 16365
+ 17 16366
= 16367 1
+ 5 16361
+ 1 16369
+ 17 16365
+ 5 16371
= 16372 8
= 16371 1
+ 5 16360
+ 16013 16375
+ 17 16364
+ 9014 16377
= 16378 16045
+ 17 16052
+ 5779 25
= 16380 16381
+ 5 113
= 3069 16383
all 16384
spec 34 5 2016
spec 16385 8318 16386
spec 16382 16015 16387
refl 16376
law 16389
subst 16379 16375 16017 16388 16390
+ 17 16045
+ 9014 25
= 16392 16393
spec 16385 16013 16386
spec 16394 16360 16395
subst 16374 16376 16018 16391 16396
refl 16370
law 16398
subst 16373 16369 16018 16397 16399
spec 16385 1 16386
spec 32 16361 16401
subst 16368 16370 16019 16400 16402
+ 16015 16130
+ 5 16404
+ 16356 16133
+ 17 16406
= 16407 25
= 16406 1
+ 8318 16014
+ 16013 16410
+ 1 16411
+ 7792 16412
+ 5779 16355
+ 9014 16414
+ 5 16415
+ 7812 16416
= 16417 1
+ 7792 16411
+ 1 16419
+ 7812 16415
+ 5 16421
= 16422 8
= 16421 1
+ 7792 16410
+ 16013 16425
+ 7812 16414
+ 9014 16427
= 16428 16045
+ 7812 16052
+ 7812 1
+ 5779 16431
= 16430 16432
+ 7948 1
+ 5 16434
= 16066 16435
all 16436
spec 34 7792 2016
spec 16437 8318 16438
spec 16433 16014 16439
refl 16426
law 16441
subst 16429 16425 16360 16440 16442
+ 7812 16045
+ 9014 16431
= 16444 16445
spec 16437 16013 16438
spec 16446 16410 16447
subst 16424 16426 16361 16443 16448
refl 16420
law 16450
subst 16423 16419 16361 16449 16451
+ 7812 8
+ 5 16431
= 16453 16454
spec 16437 1 16438
spec 16455 16411 16456
subst 16418 16420 16362 16452 16457
+ 16014 16130
+ 7792 16459
+ 16355 16133
+ 7812 16461
= 16462 16431
= 16461 1
+ 8318 112
+ 16013 16465
+ 1 16466
+ 4716 16467
+ 5779 127
+ 9014 16469
+ 5 16470
+ 4718 16471
= 16472 1
+ 4716 16466
+ 1 16474
+ 4718 16470
+ 5 16476
= 16477 8
= 16476 1
+ 4716 16465
+ 16013 16480
+ 4718 16469
+ 9014 16482
= 16483 16045
+ 4718 16052
+ 5779 16061
= 16485 16486
+ 7240 8
+ 5 7256
= 16488 16489
all 16490
spec 34 4716 2016
spec 16491 8318 16492
spec 16487 112 16493
refl 16481
law 16495
subst 16484 16480 16410 16494 16496
+ 4718 16045
+ 9014 16061
= 16498 16499
spec 16491 16013 16492
spec 16500 16465 16501
subst 16479 16481 16411 16497 16502
refl 16475
law 16504
subst 16478 16474 16411 16503 16505
+ 4718 8
+ 5 16061
= 16507 16508
spec 16491 1 16492
spec 16509 16466 16510
subst 16473 16475 16412 16506 16511
+ 112 16130
+ 4716 16513
+ 127 16133
+ 4718 16515
= 16516 16061
= 16515 1
+ 112 16129
+ 1 16519
+ 127 16132
+ 5 16521
= 16522 8
= 16521 1
+ 112 8318
+ 16013 16525
+ 127 5779
+ 9014 16527
= 16528 16045
spec 2134 8318 2135
refl 16526
law 16531
subst 16529 16525 16465 16530 16532
+ 127 16045
+ 9014 128
= 16534 16535
+ 446 8
+ 5 2051
= 16537 16538
all 16539
spec 34 112 2016
spec 16540 16013 16541
spec 16536 8318 16542
subst 16524 16526 16466 16533 16543
refl 16520
law 16545
subst 16523 16519 16466 16544 16546
spec 16540 1 16541
spec 2189 16129 16548
subst 16518 16520 16467 16547 16549
refl 16514
law 16551
subst 16517 16513 16467 16550 16552
+ 16355 1
+ 4718 128
= 16554 16555
+ 7240 5
+ 16557 1
= 16558 16488
all 16559
spec 23 4716 2016
spec 16560 112 16561
spec 16556 16130 16562
subst 16464 16514 16468 16553 16563
subst 16464 16468 16412 16512 16564
refl 16460
law 16566
subst 16463 16459 16412 16565 16567
+ 16356 1
+ 7812 16554
= 16569 16570
spec 16068 16014 16069
spec 16571 16130 16572
subst 16409 16460 16413 16568 16573
subst 16409 16413 16362 16458 16574
refl 16405
law 16576
subst 16408 16404 16362 16575 16577
+ 16357 1
+ 17 16569
= 16579 16580
spec 3071 16015 3072
spec 16581 16130 16582
subst 16359 16405 16363 16578 16583
subst 16359 16363 16019 16403 16584
+ 16016 14847
+ 16357 16005
= 16587 16579
= 16005 1
* 16123 1
* 16126 5
= 16591 1
* 16122 1
+ 55 16593
* 16125 5
+ 244 16595
= 16596 1
+ 1 16593
+ 5 16595
= 16599 8
= 16595 1
* 7791 1
+ 16602 8326
* 7783 5
+ 16604 5787
= 16605 1
+ 16013 8326
+ 9014 5787
= 16608 16045
refl 16607
law 16610
subst 16609 8326 8318 8331 16611
= 16605 8978
= 16604 1
* 127 8318
* 446 5779
= 16616 1
* 2209 446
* 4716 1
* 5 8326
= 16619 16620
spec 85 127 8323
spec 16621 446 16622
* 2122 446
* 4729 590
= 16625 4709
= 8326 8318
spec 66 127 2016
spec 16627 1 16628
refl 16624
law 16630
subst 16626 2122 2209 16629 16631
= 1 16625
spec 8698 1 8699
spec 8274 446 16634
subst 16633 16624 16615 16635 16631
subst 16617 16624 16618 16632 16636
subst 16617 16618 16013 16623 16637
* 127 8326
* 446 5787
= 16640 8326
refl 16639
law 16642
subst 16641 8326 8318 8331 16643
spec 9188 1 9189
subst 16614 16639 16615 16644 16645
subst 16614 16615 16013 16638 16646
refl 16603
law 16648
subst 16613 16602 16013 16647 16649
subst 16606 16607 16129 16612 16650
* 16125 1
+ 9186 4683
= 16652 16653
* 16265 1
+ 9212 59
= 16655 16656
all 16657
spec 80 7791 2016
spec 16658 446 16659
spec 16654 1 16660
subst 16601 16603 16129 16651 16661
refl 16598
law 16663
subst 16600 16593 16129 16662 16664
+ 1 16595
= 16596 16666
refl 16594
law 16668
subst 16667 55 1 8980 16669
subst 16597 16598 16130 16665 16670
* 16126 1
+ 55 16652
= 16672 16673
spec 2240 16122 2241
spec 16674 1 16675
subst 16592 16594 16130 16671 16676
= 16005 64
subst 16678 14255 16123 16338 16008
subst 16589 16590 16130 16677 16679
refl 16586
law 16681
subst 16588 14847 16130 16680 16682
+ 1 16005
= 16011 16684
= 16002 1
= 16002 2133
= 16001 1
= 16001 70
refl 15998
law 16690
subst 16689 14255 16123 16338 16691
subst 16688 16156 16023 16190 16692
refl 15999
law 16694
subst 16687 15998 16023 16693 16695
subst 16686 16048 16016 16080 16696
+ 15999 14847
refl 16698
law 16699
subst 16685 15999 16016 16697 16700
subst 16012 16586 16354 16683 16701
subst 16012 16354 16019 16585 16702
subst 16012 16019 15992 16353 16703
subst 16004 14847 17 16010 16704
subst 15997 15999 590 16000 16705
mp 15993 15994 16706
intro 16707
mp 15990 2016 16708
intro 16709
gen 16710
mp 15985 2016 16711
intro 16712
dne 16713
mp 15982 2016 16714
intro 16715
gen 16716
mp 543 15977 16717
intro 16718
dne 16719
mp 557 15971 16720
intro 16721
intro 16722
intro 16723
gen 16724
gen 16725
gen 16726
gen 16727
gen 16728
mp 567 15964 16729
intro 16730
+ 2206 17
* 741 16732
+ 112 16733
= 16734 1
* 1 2090
* 112 112
* 17 16737
* 1 16738
+ 5 2091
+ 16739 16740
+ 16736 16741
+ 7779 16742
+ 64 16743
* 5 16732
+ 16745 112
* 16746 636
+ 16747 17
= 1 16748
= 16748 1
+ 16739 2091
+ 16736 16751
+ 7779 16752
+ 64 16753
+ 16754 5
* 5 2109
* 127 127
* 112 16757
* 5 16758
+ 112 2109
+ 16759 16760
+ 16756 16761
+ 7824 16762
+ 4700 16763
+ 16764 17
= 16765 1
+ 16753 5
+ 64 16767
+ 16763 17
+ 4700 16769
= 16770 8541
= 16769 1
+ 16752 5
+ 7779 16773
+ 16762 17
+ 7824 16775
= 16776 7853
= 16775 1
+ 16751 5
+ 16736 16779
+ 16761 17
+ 16756 16781
+ 16756 1
= 16782 16783
= 16781 1
+ 2091 5
+ 16739 16786
+ 16760 17
+ 16759 16788
+ 16759 1
= 16789 16790
= 16788 1
+ 5 2090
+ 17 16793
+ 112 25
+ 17 113
= 16795 16796
spec 2190 5 2191
spec 16797 2090 16798
+ 17 8519
+ 2109 17
+ 112 16801
= 16802 113
+ 2109 1
= 16804 2111
spec 15 2090 2016
spec 16805 5 16806
refl 16800
law 16808
subst 16803 8519 16793 16807 16809
+ 16760 1
+ 112 16804
= 16811 16812
spec 7284 2090 7285
spec 16813 5 16814
subst 16792 16800 16794 16810 16815
subst 16792 16794 16740 16799 16816
refl 16787
law 16818
subst 16791 16786 16740 16817 16819
+ 16761 1
+ 16759 16811
= 16821 16822
* 446 446
* 127 16824
* 17 16825
+ 16826 5
+ 16827 1
+ 16826 8
= 16828 16829
all 16830
spec 23 16739 2016
spec 16831 2091 16832
spec 16823 5 16833
subst 16785 16787 16741 16820 16834
refl 16780
law 16836
subst 16784 16779 16741 16835 16837
+ 16762 1
+ 16756 16821
= 16839 16840
* 17 7791
+ 16842 5
+ 16843 1
+ 16842 8
= 16844 16845
all 16846
spec 23 16736 2016
spec 16847 16751 16848
spec 16841 5 16849
subst 16778 16780 16742 16838 16850
refl 16774
law 16852
subst 16777 16773 16742 16851 16853
+ 16763 1
+ 7824 16839
= 16855 16856
spec 8229 16752 8230
spec 16857 5 16858
subst 16772 16774 16743 16854 16859
refl 16768
law 16861
subst 16771 16767 16743 16860 16862
+ 16764 1
+ 4700 16855
= 16864 16865
spec 9443 16753 9444
spec 16866 5 16867
subst 16766 16768 16744 16863 16868
= 16748 42
= 16747 1
+ 16736 17
+ 64 16872
* 16873 2101
+ 16756 112
+ 4700 16875
* 16876 2103
= 16877 1
+ 64 7779
+ 16879 16752
+ 4700 7824
+ 16881 1
+ 4700 7853
= 16882 16883
spec 9443 7779 9444
spec 16884 16752 16885
* 64 2101
* 16872 2101
+ 16887 16888
* 4700 2103
* 16875 2103
+ 16890 16891
= 16892 1
+ 16879 16888
+ 16881 16891
= 16895 16882
= 16891 1
+ 16736 16739
+ 16898 2091
+ 16756 16759
+ 16900 1
+ 16756 16790
= 16901 16902
spec 16847 16739 16848
spec 16903 2091 16904
* 16736 2101
+ 16906 2102
* 16756 2103
+ 16908 2104
= 16909 1
+ 16898 2102
+ 16900 2104
= 16912 16901
refl 16911
law 16914
subst 16913 2102 2091 2129 16915
= 16909 3086
= 16908 1
* 16736 51
* 16736 112
+ 16919 16920
* 16756 51
* 16756 127
+ 16922 16923
= 16924 1
+ 16736 16920
+ 16756 16923
= 16927 16783
= 16923 1
* 2090 112
* 1 16930
* 2109 127
* 5 16932
= 16933 59
* 112 2122
= 10089 16935
spec 9865 112 9866
spec 16936 112 16937
refl 16931
law 16939
subst 16934 16930 16738 16938 16940
* 16756 1
* 5 10089
= 16942 16943
spec 85 2090 8323
spec 16944 112 16945
subst 16929 16931 16739 16941 16946
refl 16926
law 16948
subst 16928 16920 16739 16947 16949
+ 1 16923
= 16924 16951
spec 53 16736 2016
refl 16921
law 16954
subst 16952 16919 16736 16953 16955
subst 16925 16926 16898 16950 16956
* 16756 313
+ 16922 16942
= 16958 16959
* 16842 8
* 16842 5
* 16842 1
+ 16962 16963
= 16961 16964
all 16965
spec 74 16736 2016
spec 16966 51 16967
spec 16960 112 16968
subst 16918 16921 16898 16957 16969
refl 16907
law 16971
subst 16917 16906 16898 16970 16972
subst 16910 16911 16899 16916 16973
* 16875 1
+ 16942 335
= 16975 16976
* 16843 1
+ 16963 59
= 16978 16979
all 16980
spec 80 16736 2016
spec 16981 17 16982
spec 16977 2101 16983
subst 16897 16907 16899 16974 16984
subst 16897 16899 16752 16905 16985
refl 16894
law 16987
subst 16896 16888 16752 16986 16988
+ 1 16891
= 16892 16990
= 16890 1
* 64 51
+ 16993 8466
* 4700 51
+ 16995 8469
= 16996 1
+ 64 8466
+ 4700 8469
= 16999 8541
refl 16998
law 17001
subst 17000 8466 7779 8511 17002
+ 1 8469
= 16996 17004
spec 53 64 2016
refl 16994
law 17007
subst 17005 16993 64 17006 17008
subst 16997 16998 16879 17003 17009
* 4700 313
+ 16995 8507
= 17011 17012
spec 9403 51 9404
spec 17013 112 17014
subst 16992 16994 16879 17010 17015
refl 16889
law 17017
subst 16991 16887 16879 17016 17018
subst 16893 16894 16880 16989 17019
* 16876 1
+ 8507 16975
= 17021 17022
spec 8523 16872 8524
spec 17023 2101 17024
subst 16878 16889 16880 17020 17025
subst 16878 16880 16754 16886 17026
* 16873 380
* 16876 636
= 17029 17021
refl 17028
law 17031
subst 17030 380 2101 2156 17032
= 16747 2558
= 16746 1
+ 64 16736
+ 17036 17
+ 4700 16756
+ 17038 1
+ 4700 16783
= 17039 17040
spec 9443 16736 9444
spec 17041 17 17042
= 16746 2175
= 16745 1
* 1 16793
* 5 25
+ 4700 59
= 17047 17048
spec 73 5 16208
spec 17049 2090 17050
= 16745 59
= 16732 1
= 16732 42
refl 523
law 17055
subst 17054 430 2090 2212 17056
subst 17053 8519 16793 16807 17057
refl 526
law 17059
subst 17052 523 16793 17058 17060
subst 17045 17046 17036 17051 17061
refl 527
law 17063
subst 17044 526 17036 17062 17064
subst 17035 17037 16873 17043 17065
refl 528
law 17067
subst 17034 527 16873 17066 17068
subst 16871 17028 16874 17033 17069
subst 16871 16874 16754 17027 17070
refl 529
law 17072
subst 16870 528 16754 17071 17073
subst 16750 16755 16744 16869 17074
subst 16749 529 16744 17075 17073
+ 16739 16793
+ 16736 17077
+ 7779 17078
+ 64 17079
+ 17 17080
+ 17 2109
+ 16759 17082
+ 16756 17083
+ 7824 17084
+ 4700 17085
+ 112 17086
= 17087 1
+ 17 17079
+ 64 17089
+ 112 17085
+ 4700 17091
= 17092 8541
= 17091 1
+ 17 17078
+ 7779 17095
+ 112 17084
+ 7824 17097
= 17098 7853
= 17097 1
+ 17 17077
+ 16736 17101
+ 112 17083
+ 16756 17103
= 17104 16783
= 17103 1
+ 16739 16794
+ 112 17082
+ 16759 17108
= 17109 16790
refl 17107
law 17111
subst 17110 16794 16740 16799 17112
+ 112 16790
+ 16759 113
= 17114 17115
spec 2190 16739 2191
spec 17116 16793 17117
subst 17106 17107 16741 17113 17118
refl 17102
law 17120
subst 17105 17101 16741 17119 17121
+ 112 16783
+ 16756 113
= 17123 17124
spec 2190 16736 2191
spec 17125 17077 17126
subst 17100 17102 16742 17122 17127
refl 17096
law 17129
subst 17099 17095 16742 17128 17130
+ 112 7853
+ 7824 113
= 17132 17133
spec 2190 7779 2191
spec 17134 17078 17135
subst 17094 17096 16743 17131 17136
refl 17090
law 17138
subst 17093 17089 16743 17137 17139
+ 112 8541
+ 4700 113
= 17141 17142
spec 2190 64 2191
spec 17143 17079 17144
subst 17088 17090 16744 17140 17145
= 16734 113
= 16733 1
+ 1 2166
+ 51 17149
* 17150 16793
+ 5 7789
+ 51 17152
* 17153 17082
= 17154 1
+ 7779 16898
+ 64 17156
+ 16793 17157
+ 7824 16900
+ 4700 17159
+ 17082 17160
= 17161 1
+ 16739 2090
+ 16736 17163
+ 7779 17164
+ 64 17165
+ 5 17166
+ 16759 2109
+ 16756 17168
+ 7824 17169
+ 4700 17170
+ 17 17171
= 17172 1
+ 5 17165
+ 64 17174
+ 17 17170
+ 4700 17176
= 17177 8541
= 17176 1
+ 5 17164
+ 7779 17180
+ 17 17169
+ 7824 17182
= 17183 7853
= 17182 1
+ 5 17163
+ 16736 17186
+ 17 17168
+ 16756 17188
= 17189 16783
+ 17 16790
+ 16759 25
= 17191 17192
spec 16385 16739 16386
spec 17193 2090 17194
refl 17187
law 17196
subst 17190 17186 17077 17195 17197
+ 17 16783
+ 16756 25
= 17199 17200
spec 16385 16736 16386
spec 17201 17163 17202
subst 17185 17187 17078 17198 17203
refl 17181
law 17205
subst 17184 17180 17078 17204 17206
+ 17 7853
+ 7824 25
= 17208 17209
spec 16385 7779 16386
spec 17210 17164 17211
subst 17179 17181 17079 17207 17212
refl 17175
law 17214
subst 17178 17174 17079 17213 17215
+ 17 8541
+ 4700 25
= 17217 17218
spec 16385 64 16386
spec 17219 17165 17220
subst 17173 17175 17080 17216 17221
+ 2090 17157
+ 5 17223
+ 2109 17160
+ 17 17225
= 17226 25
= 17225 1
+ 2090 17156
+ 64 17229
+ 2109 17159
+ 4700 17231
= 17232 8541
= 17231 1
+ 2090 16898
+ 7779 17235
+ 2109 16900
+ 7824 17237
= 17238 7853
= 17237 1
+ 2090 16739
+ 16736 17241
+ 2109 16759
+ 16756 17243
= 17244 16783
spec 16805 16739 16806
refl 17242
law 17247
subst 17245 17241 17163 17246 17248
+ 2109 16783
+ 16756 16804
= 17250 17251
+ 7791 8
+ 7791 1
+ 5 17254
= 17253 17255
all 17256
spec 34 2090 2016
spec 17257 16736 17258
spec 17252 16739 17259
subst 17240 17242 17164 17249 17260
refl 17236
law 17262
subst 17239 17235 17164 17261 17263
+ 2109 7853
+ 7824 16804
= 17265 17266
spec 17257 7779 17258
spec 17267 16898 17268
subst 17234 17236 17165 17264 17269
refl 17230
law 17271
subst 17233 17229 17165 17270 17272
+ 2109 8541
+ 4700 16804
= 17274 17275
spec 17257 64 17258
spec 17276 17156 17277
subst 17228 17230 17166 17273 17278
refl 17224
law 17280
subst 17227 17223 17166 17279 17281
+ 17082 1
+ 17 16804
= 17283 17284
spec 3071 2090 3072
spec 17285 17157 17286
subst 17162 17224 17167 17282 17287
subst 17162 17167 17080 17222 17288
* 51 16793
* 17149 16793
+ 17290 17291
* 51 17082
* 17152 17082
+ 17293 17294
= 17295 1
+ 16793 17291
+ 17082 17294
= 17298 17283
= 17294 1
+ 7779 16739
+ 17036 17301
+ 7824 16759
+ 17038 17303
= 17304 1
+ 16736 17301
+ 64 17306
+ 16756 17303
+ 4700 17308
= 17309 8541
+ 16756 7853
+ 7824 16783
= 17311 17312
+ 16842 1
+ 5 17314
= 16845 17315
all 17316
spec 34 16736 2016
spec 17317 7779 17318
spec 17313 16739 17319
refl 17307
law 17321
subst 17310 17306 17156 17320 17322
spec 17041 17301 17042
subst 17305 17307 17157 17323 17324
* 2166 16793
+ 17046 17326
* 5 17082
* 7789 17082
+ 17328 17329
= 17330 1
+ 17036 17326
+ 17038 17329
= 17333 17039
= 17329 1
* 2166 5
* 2166 2090
+ 17336 17337
* 7789 17
* 7789 2109
+ 17339 17340
= 17341 1
+ 7779 17337
+ 7824 17340
= 17344 7853
= 17340 1
* 112 2090
* 1 17347
* 127 2109
* 5 17349
= 17350 59
= 17349 1
* 430 112
* 2206 127
= 17354 2209
refl 17353
law 17356
subst 17355 430 2090 2212 17357
= 1 17354
* 2206 1
* 127 335
= 17360 17361
spec 8275 17 8276
spec 17362 112 17363
subst 17359 17353 17347 17364 17357
subst 17352 17353 16930 17358 17365
subst 17352 16930 16738 16938 17366
refl 17348
law 17368
subst 17351 17347 16738 17367 17369
* 7789 1
* 5 2122
= 17371 17372
spec 85 112 8323
spec 17373 2090 17374
subst 17346 17348 16739 17370 17375
refl 17343
law 17377
subst 17345 17337 16739 17376 17378
+ 1 17340
= 17341 17380
= 17339 1
* 1 148
* 5 146
= 17384 59
spec 2210 5 2211
refl 17383
law 17387
subst 17385 148 2096 17386 17388
spec 17373 5 17374
subst 17382 17383 7779 17389 17390
refl 17338
law 17392
subst 17381 17336 7779 17391 17393
subst 17342 17343 17301 17379 17394
* 7789 25
+ 17339 17371
= 17396 17397
* 4695 8
* 4695 5
* 4695 1
+ 17400 17401
= 17399 17402
all 17403
spec 74 2166 2016
spec 17404 5 17405
spec 17398 2090 17406
subst 17335 17338 17301 17395 17407
refl 17332
law 17409
subst 17334 17326 17301 17408 17410
+ 1 17329
= 17330 17412
refl 17327
law 17414
subst 17413 17046 17036 17051 17415
subst 17331 17332 17302 17411 17416
* 17152 1
+ 59 17371
= 17418 17419
spec 79 2166 2219
spec 17420 16793 17421
subst 17300 17327 17302 17417 17422
subst 17300 17302 17157 17325 17423
refl 17297
law 17425
subst 17299 17291 17157 17424 17426
+ 1 17294
= 17295 17428
= 17293 1
* 51 2090
+ 244 17431
* 51 2109
+ 2194 17433
= 17434 1
+ 5 17431
+ 17 17433
= 17437 25
spec 56 2090 2016
refl 17436
law 17440
subst 17438 17431 2090 17439 17441
+ 1 17433
= 17434 17443
refl 17432
law 17445
subst 17444 244 5 8604 17446
subst 17435 17436 16793 17442 17447
* 51 25
+ 2194 55
= 17449 17450
spec 8443 5 8444
spec 17451 2090 17452
subst 17430 17432 16793 17448 17453
refl 17292
law 17455
subst 17429 17290 16793 17454 17456
subst 17296 17297 17158 17427 17457
* 17153 1
+ 55 17418
= 17459 17460
spec 2240 17149 2241
spec 17461 16793 17462
subst 17155 17292 17158 17458 17463
subst 17155 17158 17080 17289 17464
* 17150 523
* 17153 16732
= 17467 17459
refl 17466
law 17469
subst 17468 523 16793 17058 17470
* 1 16732
= 16733 17472
= 741 1
+ 17149 51
+ 17152 51
= 17476 1
+ 51 2166
+ 1 17478
spec 2255 2166 2257
+ 2166 51
+ 1 17481
+ 7789 51
+ 5 17483
= 17484 8
+ 7789 1
+ 1 7789
= 17486 17487
spec 15 2166 2016
spec 17488 51 17489
refl 17482
law 17491
subst 17485 17481 17478 17490 17492
+ 17152 1
+ 5 17486
= 17494 17495
spec 22 2166 2267
spec 17496 51 17497
subst 17477 17482 17479 17493 17498
subst 17477 17479 17150 17480 17499
s 17149
= 1 17476
+ 17149 0
s 17503
+ 17152 0
s 17505
= 17506 193
add0 17149
law 17508
refl 17504
law 17510
subst 17507 17503 17149 17509 17511
addS 17149 0
law 17513
subst 17477 17504 17501 17512 17514
refl 17475
law 17516
subst 17502 17475 17501 17515 17517
= 741 193
= 643 1
* 2101 1
* 2103 5
= 17522 1
+ 55 335
+ 244 2121
= 17525 1
+ 1 335
+ 5 2121
= 17528 8
spec 2210 1 2211
refl 17527
law 17531
subst 17529 335 2166 17530 17532
+ 1 2121
= 17525 17534
refl 17524
law 17536
subst 17535 55 1 8980 17537
subst 17526 17527 17149 17533 17538
* 2103 1
+ 55 2122
= 17540 17541
spec 2240 112 2241
spec 17542 1 17543
subst 17523 17524 17149 17539 17544
= 643 64
refl 385
law 17547
subst 17546 380 2101 2156 17548
subst 17520 17521 17149 17545 17549
refl 522
law 17551
subst 17519 385 17149 17550 17552
subst 17474 17501 17475 17518 17553
subst 17474 17475 17150 17500 17554
refl 524
law 17556
subst 17473 522 17150 17555 17557
subst 17148 17466 17151 17471 17558
subst 17148 17151 17080 17465 17559
refl 525
law 17561
subst 17147 524 17080 17560 17562
subst 16735 17081 16744 17146 17563
subst 16735 16744 529 17076 17564
gen 17565
gen 17566
gen 17567
gen 17568
mp 534 16731 17569
intro 17570
imp 501 15551
all 17572
imp 17573 89
all 17574
imp 17575 89
imp 204 17576
all 17577
spec 17577 1 2016
spec 92 1 2016
mp 92 17579 17580
intro 17581
imp 384 15551
all 17583
imp 17584 89
all 17585
imp 17586 89
imp 234 17587
imp 17577 17588
all 17589
= 7 0
imp 17591 89
all 17592
imp 17593 89
imp 17594 512
all 17595
imp 17596 89
all 17597
imp 17598 89
imp 97 17599
ind 17577
* 6 112
s 17602
* 17603 1
* 264 0
s 17605
= 17604 17606
imp 17607 89
all 17608
imp 17609 89
imp 17594 17610
all 17611
spec 17597 0 2016
spec 181 1 2016
imp 97 186
imp 262 17615
all 4210
spec 125 193 2016
spec 17617 0 17618
spec 17616 1 17619
mp 17594 17620 2016
spec 97 1 2016
mp 97 17621 17622
mp 180 17614 17623
intro 17624
dne 17625
intro 17626
gen 17627
mp 17612 17613 17628
intro 17629
intro 17630
mp 17600 17601 17631
spec 14806 5 14807
mp 102 17633 14809
mp 234 17634 2016
mp 204 2016 17635
* 14290 17
s 17637
= 15561 17638
imp 17639 89
all 17640
imp 17641 89
imp 4026 17642
all 17643
imp 17644 89
all 17645
imp 17646 89
* 462 5
= 17648 15760
imp 17649 89
all 17650
imp 17651 89
imp 17652 89
all 17653
* 592 5
= 17655 15771
imp 17656 89
all 17657
imp 17658 89
imp 17659 89
all 17660
imp 17661 89
imp 3953 17662
imp 3779 17663
imp 14288 17664
imp 14281 17665
imp 2074 14338
imp 326 17667
all 17668
* 760 5
s 15796
= 17670 17671
imp 17672 89
all 17673
imp 17674 89
imp 17675 89
all 17676
imp 17677 89
imp 234 17678
imp 14419 17679
imp 17669 17680
imp 14334 17681
all 17682
= 313 597
imp 17684 89
all 17685
imp 17686 89
= 59 765
imp 17688 89
all 17689
imp 17690 89
imp 445 17691
imp 326 17692
all 17693
* 793 5
* 13578 1
s 17696
= 17695 17697
imp 17698 89
all 17699
imp 17700 89
imp 17701 89
all 17702
imp 17703 89
imp 234 17704
imp 457 17705
imp 17694 17706
imp 17687 17707
all 17708
all 17709
spec 478 112 2016
spec 17710 17 17711
spec 17683 17 17712
spec 17666 5 17713
mp 441 17714 2016
mp 453 17715 2016
spec 92 17 2016
mp 3723 17716 17717
mp 815 17718 2016
= 7 638
imp 17720 89
all 17721
imp 17722 89
* 15900 17
s 17724
= 15932 17725
imp 17726 89
all 17727
imp 17728 89
imp 17723 17729
all 17730
imp 17731 89
all 17732
imp 17733 89
= 7 848
imp 17735 89
all 17736
imp 17737 89
* 14559 1
* 14590 17
s 17740
= 17739 17741
imp 17742 89
all 17743
imp 17744 89
imp 17738 17745
all 17746
imp 17747 89
all 17748
imp 17749 89
* 127 17725
+ 17751 17
* 15900 17752
s 17753
= 15932 17754
imp 17755 89
all 17756
imp 17757 89
imp 17723 17758
all 17759
* 17 15760
+ 17761 1
spec 17748 17762 2016
* 793 1
= 17764 5
imp 17765 89
all 17766
imp 17767 89
s 16005
* 15610 17769
* 112 17769
+ 17771 5
* 14290 17772
s 17773
= 1 17754
* 15900 1
s 17776
* 127 17777
+ 17778 1
* 15900 17779
s 17780
* 15902 17777
= 17781 17782
* 14590 1
s 17784
* 5 17785
+ 17786 1
* 14590 17787
s 17788
* 14590 5
s 17790
* 17791 17785
= 17789 17792
all 17793
spec 489 14290 2016
spec 17794 112 17795
spec 17783 5 17796
refl 17774
law 17798
subst 17775 17774 17770 17797 17799
imp 4027 89
* 15902 17725
= 15932 17802
imp 17803 89
all 17804
imp 17805 89
* 14590 446
s 17807
= 17764 17808
imp 17809 89
all 17810
imp 17811 89
* 17808 5
= 17764 17813
imp 17814 89
all 17815
imp 17816 89
imp 17812 17817
= 15852 17
imp 17819 89
all 17820
imp 17821 89
= 15852 69
imp 17823 89
all 17824
imp 17825 89
imp 17822 17826
all 17827
* 193 590
s 17829
spec 346 17830 2016
spec 17828 15610 17831
spec 17818 17769 17832
= 7 446
imp 17834 89
all 17835
imp 17836 89
= 17739 17808
imp 17838 89
all 17839
imp 17840 89
imp 15929 17841
spec 17842 1 2016
spec 210 1 2016
spec 209 127 17844
spec 349 1 2016
spec 348 127 17846
mp 17723 17847 2016
mp 3325 17845 17848
mp 17801 17849 2016
mp 17837 17843 17850
mp 15936 17833 17851
mp 17806 2016 17852
intro 17853
* 14590 112
s 17855
* 17808 17856
= 17739 17857
imp 17858 89
all 17859
imp 17860 89
subst 3983 1 127 2016 4036
* 848 765
s 17863
* 17864 1
= 17865 5
imp 17866 89
all 17867
imp 17868 89
* 17769 15610
= 1 17802
* 15902 1
* 1 15902
= 17872 17873
spec 66 15610 2016
spec 17874 17769 17875
refl 17770
law 17877
subst 17871 17770 17870 17876 17878
* 13548 1
= 17880 17725
imp 17881 89
all 17882
imp 17883 89
= 17865 17856
imp 17885 89
all 17886
imp 17887 89
* 17856 5
= 17865 17889
imp 17890 89
all 17891
imp 17892 89
imp 17888 17893
* 1022 798
s 17895
* 17896 1
= 17897 17
imp 17898 89
all 17899
imp 17900 89
= 17897 69
imp 17902 89
all 17903
imp 17904 89
imp 17901 17905
all 17906
spec 346 13519 2016
spec 17907 17769 17908
spec 17894 15610 17909
* 13519 17
= 17911 17769
spec 17882 17 2016
mp 17912 17913 2016
intro 17914
mp 17884 17910 17915
subst 17869 17870 17770 17879 17916
subst 17861 127 1 17862 17917
mp 17806 2016 17918
intro 17919
mp 17801 17854 17920
intro 17921
dne 17922
subst 17768 17770 17774 17800 17923
intro 17924
gen 17925
mp 17760 17763 17926
intro 17927
mp 17750 2016 17928
intro 17929
gen 17930
mp 17651 2016 17931
intro 17932
dne 17933
mp 17734 2016 17934
intro 17935
gen 17936
mp 17654 17719 17937
intro 17938
dne 17939
mp 17647 2016 17940
intro 17941
gen 17942
mp 17575 17636 17943
intro 17944
dne 17945
intro 17946
intro 17947
gen 17948
mp 17590 17632 17949
mp 17578 17582 17950
intro 17951
intro 17952
gen 17953
gen 17954
mp 521 17571 17955
intro 17956
s 148
* 17 17958
+ 17959 5
* 112 17960
s 17961
= 17962 1
* 17 17
* 5 17964
* 1 17965
+ 2089 4700
+ 17966 17967
+ 51 17968
s 430
* 17970 17958
= 1 17971
= 17971 1
+ 51 4700
+ 51 2089
* 17974 17975
+ 51 2090
+ 51 2096
* 17977 17978
= 17979 1
+ 17966 4700
+ 17975 17981
* 5 16738
+ 17983 2090
+ 17978 17984
= 17985 1
+ 2089 17981
+ 51 17987
+ 2096 17984
+ 51 17989
= 17990 313
+ 17983 1
+ 2096 17992
+ 17983 2098
= 17993 17994
+ 3063 8
+ 5 3066
= 17996 17997
all 17998
spec 34 2089 2016
spec 17999 17966 18000
spec 17995 4700 18001
refl 17988
law 18003
subst 17991 17987 17968 18002 18004
+ 17978 1
+ 51 2098
= 18006 18007
spec 6858 2089 6859
spec 18008 17981 18009
subst 17986 17988 17969 18005 18010
* 51 17975
* 4700 17975
+ 18012 18013
* 51 17978
* 2090 17978
+ 18015 18016
= 18017 1
+ 17975 18013
+ 17978 18016
= 18020 18006
= 18016 1
+ 4700 17966
+ 1 2090
= 10106 18024
spec 15 4700 2016
spec 18025 17966 18026
* 4700 2089
+ 16995 18028
* 2090 51
* 2090 2096
+ 18030 18031
= 18032 1
+ 4700 18028
+ 2090 18031
= 18035 10106
= 18031 1
* 1 17964
* 5 18038
* 5 16737
* 17 18040
= 18041 1
* 64 17964
spec 8509 17964 8510
* 59 17964
* 69 16737
* 1 16737
= 18046 18047
refl 18045
law 18049
subst 18048 59 64 8554 18050
= 1 18046
spec 84 17964 8559
subst 18052 18045 18039 18053 18050
subst 18042 18045 18043 18051 18054
subst 18042 18043 17966 18044 18055
* 17 2089
* 5 18057
* 112 2096
* 17 18059
= 18060 70
= 18059 1
* 2089 17
* 2096 1
* 5 335
= 18064 18065
spec 85 17 8323
spec 18066 17 18067
* 70 17
* 148 112
= 18070 2166
refl 18069
law 18072
subst 18071 70 2089 2169 18073
= 1 18070
spec 9865 1 9866
spec 4724 17 18076
subst 18075 18069 18057 18077 18073
subst 18062 18069 18063 18074 18078
subst 18062 18063 18038 18068 18079
refl 18058
law 18081
subst 18061 18057 18038 18080 18082
spec 4764 2089 4765
subst 18037 18058 18039 18083 18084
subst 18037 18039 17966 18056 18085
refl 18034
law 18087
subst 18036 18028 17966 18086 18088
+ 1 18031
= 18032 18090
spec 53 4700 2016
refl 18029
law 18093
subst 18091 16995 4700 18092 18094
subst 18033 18034 18023 18089 18095
* 2090 313
+ 18030 4762
= 18097 18098
* 2109 8
* 2109 5
+ 18101 10089
= 18100 18102
all 18103
spec 74 4700 2016
spec 18104 51 18105
spec 18099 2089 18106
subst 18022 18029 18023 18096 18107
subst 18022 18023 17981 18027 18108
refl 18019
law 18110
subst 18021 18013 17981 18109 18111
+ 1 18016
= 18017 18113
= 18015 1
* 51 51
* 51 2089
+ 18116 18117
* 51 2096
+ 18116 18119
= 18120 1
+ 51 18117
+ 51 18119
= 18123 313
spec 56 2089 2016
refl 18122
law 18126
subst 18124 18117 2089 18125 18127
+ 1 18119
= 18120 18129
spec 56 51 2016
refl 18118
law 18132
subst 18130 18116 51 18131 18133
subst 18121 18122 17975 18128 18134
* 51 313
+ 18116 55
= 18136 18137
spec 8443 51 8444
spec 18138 2089 18139
subst 18115 18118 17975 18135 18140
refl 18014
law 18142
subst 18114 18012 17975 18141 18143
subst 18018 18019 17982 18112 18144
* 17977 1
+ 55 4762
= 18146 18147
spec 2240 4700 2241
spec 18148 17975 18149
subst 17980 18014 17982 18145 18150
subst 17980 17982 17969 18011 18151
* 17974 480
* 17977 17958
= 18154 18146
= 17958 1
+ 2089 51
+ 1 2096
= 2098 18158
spec 15 2089 2016
spec 18159 51 18160
s 2089
+ 2096 51
= 1 18163
= 18163 1
+ 2089 0
s 18166
+ 2096 0
s 18168
= 18169 193
add0 2089
law 18171
refl 18167
law 18173
subst 18170 18166 2089 18172 18174
addS 2089 0
law 18176
subst 18165 18167 18162 18175 18177
refl 18157
law 18179
subst 18164 18157 18162 18178 18180
= 17958 193
refl 480
law 18183
subst 18182 70 2089 2169 18184
subst 18156 18162 18157 18181 18185
subst 18156 18157 17975 18161 18186
refl 18153
law 18188
subst 18155 480 17975 18187 18189
* 1 17958
= 17971 18191
= 17970 1
+ 4700 51
spec 18025 51 18026
s 4700
+ 2090 51
= 1 18197
= 18197 1
+ 4700 0
s 18200
+ 2090 0
s 18202
= 18203 193
add0 4700
law 18205
refl 18201
law 18207
subst 18204 18200 4700 18206 18208
addS 4700 0
law 18210
subst 18199 18201 18196 18209 18211
refl 18194
law 18213
subst 18198 18194 18196 18212 18214
= 17970 193
refl 485
law 18217
subst 18216 69 4700 4755 18218
subst 18193 18196 18194 18215 18219
subst 18193 18194 17974 18195 18220
refl 486
law 18222
subst 18192 485 17974 18221 18223
subst 17973 18153 17976 18190 18224
subst 17973 17976 17969 18152 18225
subst 17972 486 17969 18226 18223
+ 17968 51
+ 2096 2090
+ 17983 18229
+ 18230 51
= 18231 1
+ 51 17967
+ 17966 18233
+ 17983 313
+ 51 17992
= 18235 18236
* 17 16758
+ 18238 8
+ 18238 1
+ 5 18240
= 18239 18241
all 18242
spec 34 17966 2016
spec 18243 51 18244
spec 18237 17967 18245
+ 17967 51
+ 17966 18247
+ 18229 51
+ 17983 18249
= 18250 17992
= 18249 1
+ 2089 17974
+ 2096 313
= 18254 18007
spec 17999 51 18000
spec 18255 4700 18256
+ 2089 18194
+ 2096 18197
= 18259 2098
refl 18258
law 18261
subst 18260 18194 17974 18195 18262
+ 18229 1
+ 2096 10106
= 18264 18265
+ 3063 5
+ 18267 1
= 18268 17996
all 18269
spec 23 2089 2016
spec 18270 4700 18271
spec 18266 51 18272
subst 18252 18258 18253 18263 18273
subst 18252 18253 18233 18257 18274
refl 18248
law 18276
subst 18251 18247 18233 18275 18277
+ 18230 1
+ 17983 18264
= 18279 18280
+ 18238 5
+ 18282 1
= 18283 18239
all 18284
spec 23 17966 2016
spec 18285 17967 18286
spec 18281 51 18287
subst 18232 18248 18234 18278 18288
subst 18232 18234 17969 18246 18289
s 17968
= 1 18231
+ 17968 0
s 18293
+ 18230 0
s 18295
= 18296 193
add0 17968
law 18298
refl 18294
law 18300
subst 18297 18293 17968 18299 18301
addS 17968 0
law 18303
subst 18232 18294 18291 18302 18304
refl 18228
law 18306
subst 18292 18228 18291 18305 18307
= 17962 193
= 17961 1
* 1 4700
+ 18311 5
+ 1 18312
* 17 18313
* 5 2090
+ 18315 17
+ 5 18316
* 112 18317
= 18318 1
* 17 18312
+ 70 18320
* 112 18316
+ 148 18322
= 18323 1
+ 2089 18320
+ 2096 18322
= 18326 2098
= 18322 1
* 17 18311
+ 18329 69
* 112 18315
+ 18331 430
= 18332 1
+ 17966 69
+ 17983 430
= 18335 17992
refl 18334
law 18337
subst 18336 69 4700 4755 18338
+ 1 430
= 18332 18340
= 18331 1
* 17 4700
* 1 18343
* 5 17347
= 18345 59
= 17347 1
* 4700 17
spec 4764 17 4765
* 69 17
= 17353 2166
refl 18350
law 18352
subst 18351 69 4700 4755 18353
= 1 17353
spec 10121 17 10122
subst 18355 18350 18343 18356 18353
subst 18347 18350 18348 18354 18357
subst 18347 18348 17965 18349 18358
refl 18344
law 18360
subst 18346 18343 17965 18359 18361
* 2089 4700
spec 18066 4700 18067
* 70 4700
* 148 2090
= 18366 16736
refl 18365
law 18368
subst 18367 70 2089 2169 18369
= 1 18366
spec 4724 4700 18076
subst 18371 18365 18329 18372 18369
subst 18342 18365 18363 18370 18373
subst 18342 18363 18344 18364 18374
subst 18342 18344 17966 18362 18375
refl 18330
law 18377
subst 18341 18329 17966 18376 18378
subst 18333 18334 17981 18339 18379
+ 18315 1
* 112 18381
+ 18331 335
= 18382 18383
spec 2125 18311 2126
spec 18384 5 18385
subst 18328 18330 17981 18380 18386
refl 18325
law 18388
subst 18327 18320 17981 18387 18389
+ 1 18322
= 18323 18391
refl 18321
law 18393
subst 18392 70 2089 2169 18394
subst 18324 18325 17987 18390 18395
spec 2125 1 2126
spec 3103 18312 18397
subst 18319 18321 17987 18396 18398
subst 18319 17987 17968 18002 18399
= 17961 335
= 17960 1
+ 18312 1
+ 18316 5
= 18404 1
+ 18311 13
+ 18315 8
+ 5 18381
= 18407 18408
* 17 2109
+ 18410 8
+ 18410 1
+ 5 18412
= 18411 18413
all 18414
spec 34 18311 2016
spec 18415 1 18416
spec 18409 5 18417
+ 18311 8
+ 18315 18
= 18420 18381
refl 18419
law 18422
subst 18421 8 13 16343 18423
+ 18316 1
+ 18315 25
= 18425 18426
+ 18410 5
+ 18428 1
= 18429 18411
all 18430
spec 23 18311 2016
spec 18431 5 18432
spec 18427 1 18433
subst 18405 18419 18406 18424 18434
subst 18405 18406 18313 18418 18435
= 17960 13
= 17959 1
* 5 17975
* 17 17978
= 18440 1
+ 5 18311
spec 15524 18311 15525
* 5 2089
+ 3089 18444
* 17 2096
+ 2106 18446
= 18447 1
+ 5 18444
+ 17 18446
= 18450 25
= 18446 1
* 64 17
spec 8509 17 8510
* 59 17
* 69 112
= 18456 2166
refl 18455
law 18458
subst 18457 59 64 8554 18459
= 1 18456
spec 84 17 8559
subst 18461 18455 18444 18462 18459
subst 18452 18455 18453 18460 18463
subst 18452 18453 18311 18454 18464
refl 18449
law 18466
subst 18451 18444 18311 18465 18467
+ 1 18446
= 18447 18469
refl 18445
law 18471
subst 18470 3089 5 3094 18472
subst 18448 18449 18442 18468 18473
spec 3100 2089 3106
subst 18441 18445 18442 18474 18475
subst 18441 18442 18312 18443 18476
= 17959 70
refl 481
law 18479
subst 18478 480 17975 18187 18480
subst 18438 18439 18312 18477 18481
refl 482
law 18483
subst 18437 481 18312 18482 18484
subst 18402 18403 18313 18436 18485
refl 483
law 18487
subst 18401 482 18313 18486 18488
subst 18310 18314 17968 18400 18489
refl 484
law 18491
subst 18309 483 17968 18490 18492
subst 17963 18291 18228 18308 18493
subst 17963 18228 17969 18290 18494
subst 17963 17969 486 18227 18495
gen 18496
gen 18497
gen 18498
mp 490 17957 18499
intro 18500
* 12909 5
* 13519 1
s 18503
= 18502 18504
imp 18505 89
all 18506
imp 18507 89
imp 18508 89
all 18509
imp 18510 89
= 58 446
imp 18512 89
all 18513
spec 14287 193 2016
spec 317 1 2016
mp 317 18515 18516
imp 710 186
imp 14143 18518
spec 17617 17 17618
spec 18519 112 18520
+ 193 5
= 18522 17
spec 499 5 2016
+ 6 17
= 18525 1
+ 51 13
+ 168 5
= 1 18528
= 18528 1
+ 11088 5
= 18531 1
+ 51 18
= 18533 313
refl 2254
law 18535
subst 18534 8 13 16343 18536
+ 11088 1
+ 51 25
= 18538 18539
spec 6858 5 6859
spec 18540 1 18541
subst 18532 2254 18527 18537 18542
= 18528 13
= 168 1
+ 5 51
spec 15524 51 15525
= 1 11093
= 11093 1
s 4267
= 11097 193
refl 18550
law 18552
subst 18551 4267 5 4525 18553
addS 5 0
law 18555
subst 18549 18550 6 18554 18556
refl 18546
law 18558
subst 18548 18546 6 18557 18559
subst 18545 18546 2236 18547 18560
refl 7
law 18562
subst 18544 6 2236 18561 18563
subst 18530 6856 18527 18543 18564
subst 18529 7 18527 18565 18563
+ 313 5
spec 6858 1 6859
spec 6857 5 18568
= 18525 42
= 6 1
+ 1 51
spec 15 1 2016
spec 14 51 18573
= 1 18546
= 18546 1
+ 1 0
s 18577
= 18550 193
add0 1
law 18580
refl 18578
law 18582
subst 18579 18577 1 18581 18583
addS 1 0
law 18585
subst 18576 18578 193 18584 18586
refl 18572
law 18588
subst 18575 18572 193 18587 18589
subst 18571 18572 313 18574 18590
refl 18522
law 18592
subst 18570 193 313 18591 18593
subst 18526 18567 18527 18569 18594
subst 18526 18527 7 18566 18595
subst 18526 7 17 2016 18596
mp 18523 18524 18597
intro 18598
mp 501 18521 18599
mp 1311 18600 2016
mp 3953 18517 18601
* 14441 5
s 17880
= 18603 18604
imp 18605 89
all 18606
imp 18607 89
imp 18608 89
all 18609
imp 18610 89
* 12909 1
* 12908 12908
* 12908 18613
s 18614
= 18612 18615
imp 18616 89
all 18617
= 313 12908
imp 18619 89
all 18620
imp 18621 89
spec 428 458 2016
spec 11898 446 11899
mp 11888 18624 11901
mp 14334 18625 2016
mp 18622 18623 18626
* 638 765
s 18628
* 18629 5
s 17865
= 18630 18631
imp 18632 89
all 18633
imp 18634 89
imp 18635 89
all 18636
imp 18637 89
* 636 14440
* 2043 18639
+ 18640 5
* 14441 18641
= 18642 18604
imp 18643 89
all 18644
imp 18645 89
* 380 12908
* 1510 18647
+ 18648 1
spec 18636 18649 2016
* 12909 18649
* 13519 18648
s 18652
= 18651 18653
spec 18644 18648 2016
= 18642 1
* 12909 18648
+ 18657 18612
* 14441 18640
+ 18659 18603
= 18660 1
+ 18657 18615
* 14440 14440
* 14440 18663
s 18664
+ 18659 18665
= 18666 1
* 591 18648
s 18668
+ 18657 18669
* 13457 18640
s 18671
+ 18659 18672
= 18673 1
+ 12909 591
* 18675 18648
s 18676
+ 14441 13457
* 18678 18640
s 18679
* 1 18640
s 18681
= 18680 18682
= 1 13548
= 13548 1
+ 380 168
* 18686 590
s 18687
+ 636 380
* 18689 597
s 18690
= 18691 1
+ 12908 591
s 18693
= 1 18678
+ 14441 1
+ 14440 1
s 18697
= 18696 18698
spec 11 12908 2016
spec 18699 591 18700
refl 18675
law 18702
subst 18695 18675 18694 18701 18703
= 18691 193
* 18689 1
+ 646 385
= 18706 18707
+ 638 5
* 18709 1
+ 5963 59
= 18710 18711
all 18712
spec 80 380 2016
spec 18713 168 18714
spec 18708 590 18715
refl 18688
law 18717
subst 18705 18687 18693 18716 18718
subst 18692 18694 18675 18704 18719
s 5759
= 13548 18721
s 1531
= 1 18689
addS 380 17
law 18725
refl 18686
law 18727
subst 18724 18686 18723 18726 18728
= 638 193
+ 636 112
= 1 18731
refl 1531
law 18733
subst 18732 1531 127 2016 18734
refl 636
law 18736
subst 18730 127 1531 18735 18737
subst 16313 18723 18686 18729 18738
refl 13519
law 18740
subst 18722 636 18686 18739 18741
subst 18685 18688 18675 18720 18742
subst 18684 13519 18675 18743 18741
refl 18677
law 18745
subst 18683 18675 13519 18744 18746
+ 18657 18668
s 18748
+ 18659 18671
s 18750
= 18751 193
= 1 18679
* 18678 1
* 14441 1
* 13457 1
+ 18755 18756
= 18754 18757
+ 18629 5
* 18759 1
* 18629 1
+ 18761 59
= 18760 18762
all 18763
spec 80 12909 2016
spec 18764 591 18765
spec 18758 18648 18766
refl 18676
law 18768
subst 18753 18676 18748 18767 18769
refl 18749
law 18771
subst 18752 18748 18676 18770 18772
addS 18657 18668
law 18774
subst 18674 18749 18677 18773 18775
subst 18674 18677 18653 18747 18776
+ 18659 193
= 18666 18778
= 1 18671
= 18671 1
* 168 1510
* 590 18647
* 18782 18783
* 597 18639
* 1 18785
= 18786 18664
* 380 2043
= 1 18788
= 18788 1
* 380 278
* 636 12671
= 18792 646
refl 18791
law 18794
subst 18793 278 590 2016 18795
+ 18315 2096
+ 4700 18797
+ 5 18798
= 1 18792
= 18792 1
+ 5 4700
* 2101 18802
* 2103 2091
= 18804 1
+ 18802 18797
+ 2091 1
+ 17 10106
= 18807 18808
spec 3071 4700 3072
spec 18809 18797 18810
* 51 18802
* 112 18802
+ 18812 18813
* 51 2091
* 127 2091
+ 18815 18816
= 18817 1
+ 18802 18813
+ 2091 18816
= 18820 18807
= 18816 1
+ 2096 18315
= 3066 3092
spec 15 2096 2016
spec 18824 18315 18825
* 112 4700
+ 148 18827
* 127 2090
+ 146 18829
= 18830 1
+ 2096 18827
+ 3063 18829
= 18833 3066
= 18829 1
* 5 430
* 17 2206
= 18837 70
refl 18836
law 18839
subst 18838 430 2090 2212 18840
* 2096 17
* 3063 1
* 17 2122
= 18843 18844
spec 4725 112 4726
spec 18845 17 18846
* 148 17
* 146 112
= 18849 2166
refl 18848
law 18851
subst 18850 148 2096 17386 18852
= 1 18849
* 146 1
* 127 70
= 18855 18856
spec 8275 5 8276
spec 18857 17 18858
subst 18854 18848 18827 18859 18852
subst 18835 18848 18842 18853 18860
subst 18835 18842 18836 18847 18861
subst 18835 18836 18315 18841 18862
refl 18832
law 18864
subst 18834 18827 18315 18863 18865
+ 1 18829
= 18830 18867
refl 18828
law 18869
subst 18868 148 2096 17386 18870
subst 18831 18832 18823 18866 18871
* 127 25
+ 146 2122
= 18873 18874
* 446 8
+ 4729 8326
= 18876 18877
all 18878
spec 74 112 2016
spec 18879 5 18880
spec 18875 4700 18881
subst 18822 18828 18823 18872 18882
subst 18822 18823 18797 18826 18883
refl 18819
law 18885
subst 18821 18813 18797 18884 18886
+ 1 18816
= 18817 18888
= 18815 1
* 51 4700
+ 244 18891
+ 2194 17431
= 18893 1
+ 5 18891
+ 17 17431
= 18896 25
spec 56 4700 2016
refl 18895
law 18899
subst 18897 18891 4700 18898 18900
+ 1 17431
= 18893 18902
refl 18892
law 18904
subst 18903 244 5 8604 18905
subst 18894 18895 18802 18901 18906
spec 17451 4700 17452
subst 18890 18892 18802 18907 18908
refl 18814
law 18910
subst 18889 18812 18802 18909 18911
subst 18818 18819 18806 18887 18912
spec 17542 18802 17543
subst 18805 18814 18806 18913 18914
subst 18805 18806 18799 18811 18915
* 2101 278
* 2103 12671
= 18918 17540
= 12671 1
* 11088 5
* 2101 17
= 18922 1
+ 244 69
+ 2194 430
= 18925 1
+ 5 69
+ 17 430
= 18928 25
refl 18927
law 18930
subst 18929 69 4700 4755 18931
= 18925 18340
refl 18924
law 18934
subst 18933 244 5 8604 18935
subst 18926 18927 18802 18932 18936
= 17521 17524
spec 2240 17 2241
spec 18938 5 18939
subst 18923 18924 18802 18937 18940
= 12671 2089
refl 278
law 18943
subst 18942 168 11088 11110 18944
subst 18920 18921 18802 18941 18945
refl 18917
law 18947
subst 18919 278 18802 18946 18948
* 1 12671
= 18792 18950
subst 18951 380 2101 2156 18795
subst 18801 18917 18803 18949 18952
subst 18801 18803 18799 18916 18953
subst 18800 18791 18799 18954 18795
* 11088 3061
* 2101 3064
= 18957 1
+ 4700 18315
+ 3061 18959
+ 2090 18410
+ 3064 18961
= 18962 1
+ 2096 18959
+ 5 18964
+ 3063 18961
+ 17 18966
= 18967 25
= 18966 1
+ 4700 18823
+ 3063 18410
+ 2090 18971
= 18972 10106
refl 18970
law 18974
subst 18973 18823 18797 18826 18975
+ 3063 10106
+ 2090 3066
= 18977 18978
+ 7780 8
+ 7780 1
+ 5 18981
= 18980 18982
all 18983
spec 34 2096 2016
spec 18984 4700 18985
spec 18979 18315 18986
subst 18969 18970 18798 18976 18987
refl 18965
law 18989
subst 18968 18964 18798 18988 18990
spec 3068 18959 3073
subst 18963 18965 18799 18991 18992
* 51 3061
* 17 3061
+ 18994 18995
* 51 3064
* 112 3064
+ 18997 18998
= 18999 1
+ 3061 18995
+ 3064 18998
= 19002 3065
= 18998 1
+ 69 18446
* 112 3063
+ 430 19006
= 19007 1
+ 4700 18446
+ 2090 19006
= 19010 10106
= 19006 1
* 4700 112
spec 4764 112 4765
* 430 127
= 19015 2209
refl 18456
law 19017
subst 19016 69 4700 4755 19018
= 1 19015
spec 10121 112 10122
subst 19020 18456 18446 19021 19018
subst 19012 18456 19013 19019 19022
subst 19012 19013 18315 19014 19023
refl 19009
law 19025
subst 19011 18446 18315 19024 19026
+ 1 19006
= 19007 19028
refl 19005
law 19030
subst 19029 69 4700 4755 19031
subst 19008 19009 18959 19027 19032
* 112 25
+ 430 335
= 19034 19035
spec 2125 5 2126
spec 19036 2096 19037
subst 19004 19005 18959 19033 19038
refl 19001
law 19040
subst 19003 18995 18959 19039 19041
+ 1 18998
= 18999 19043
= 18997 1
+ 244 18119
* 51 3063
+ 2194 19047
= 19048 1
+ 5 18119
+ 17 19047
= 19051 25
spec 56 2096 2016
refl 19050
law 19054
subst 19052 18119 2096 19053 19055
+ 1 19047
= 19048 19057
refl 19046
law 19059
subst 19058 244 5 8604 19060
subst 19049 19050 3061 19056 19061
spec 17451 2096 17452
subst 19045 19046 3061 19062 19063
refl 18996
law 19065
subst 19044 18994 3061 19064 19066
subst 19000 19001 18960 19042 19067
spec 18938 3061 18939
subst 18958 18996 18960 19068 19069
subst 18958 18960 18799 18993 19070
* 11088 1510
* 2101 2043
= 19073 17521
= 2043 1
* 2101 5
* 2103 17
= 19077 1
+ 244 148
+ 2194 146
= 19080 1
+ 5 148
+ 17 146
= 19083 25
refl 19082
law 19085
subst 19084 148 2096 17386 19086
+ 1 146
= 19080 19088
refl 19079
law 19090
subst 19089 244 5 8604 19091
subst 19081 19082 3061 19087 19092
spec 17542 5 17543
subst 19078 19079 3061 19093 19094
= 2043 2089
refl 1510
law 19097
subst 19096 380 2101 2156 19098
subst 19075 19076 3061 19095 19099
refl 19072
law 19101
subst 19074 1510 3061 19100 19102
* 1 2043
= 18788 19104
refl 18782
law 19106
subst 19105 168 11088 11110 19107
subst 18790 19072 18956 19103 19108
subst 18790 18956 18799 19071 19109
subst 18790 18799 18791 18955 19110
subst 18790 18791 12908 18796 19111
subst 18789 18782 12908 19112 19107
* 14440 1
= 19114 18664
= 1 18785
= 18785 1
* 590 380
* 19118 12908
* 597 636
* 19120 14440
* 1 14440
= 19121 19122
spec 5773 380 5774
refl 19119
law 19125
subst 19123 19118 12908 19124 19126
= 1 19121
* 19120 1
* 597 646
= 19129 19130
spec 5804 380 5805
spec 19131 12908 19132
subst 19128 19119 18783 19133 19126
subst 19117 19119 18613 19127 19134
refl 18783
law 19136
subst 19116 18783 18613 19135 19137
refl 18614
law 19139
subst 19115 18613 18783 19138 19140
subst 18787 12908 18782 19113 19141
* 2043 1
* 13457 19143
* 18788 4682
= 19144 19145
* 13503 59
* 643 8819
= 19147 19148
all 19149
* 7131 59
* 952 70
= 19151 19152
all 19153
all 19154
spec 436 168 2016
spec 19155 590 19156
spec 19150 1510 19157
spec 19146 18647 19158
subst 18781 18784 18614 19142 19159
refl 18668
law 19161
subst 18780 18668 18614 19160 19162
refl 18662
law 19164
subst 18779 18614 18668 19163 19165
subst 18667 18670 18653 18777 19166
+ 18659 1
= 18660 19168
refl 18658
law 19170
subst 19169 18612 18615 2016 19171
subst 18661 18662 18653 19167 19172
+ 18640 1
* 14441 19174
+ 18659 18755
= 19175 19176
* 18629 8
+ 18630 18761
= 19178 19179
all 19180
spec 74 12909 2016
spec 19181 18648 19182
spec 19177 1 19183
subst 18656 18658 18653 19173 19184
mp 18654 18655 19185
intro 19186
mp 18646 18650 19187
intro 19188
mp 18638 2016 19189
intro 19190
gen 19191
mp 18618 18627 19192
intro 19193
dne 19194
mp 18611 2016 19195
intro 19196
gen 19197
mp 18514 18602 19198
intro 19199
dne 19200
mp 18511 2016 19201
intro 19202
gen 19203
mp 233 2016 19204
intro 19205
dne 19206
intro 19207
intro 19208
intro 19209
intro 19210
gen 19211
gen 19212
gen 19213
gen 19214
mp 479 18501 19215
intro 19216
* 2206 69
= 19218 1
* 112 83
* 112 69
* 127 19221
= 19222 1
* 112 8508
* 146 148
= 1 19225
spec 18857 70 18858
refl 432
law 19228
subst 19226 432 19224 19227 19229
= 19222 2122
= 19221 1
* 17 148
= 1 19233
= 19233 1
= 19233 70
refl 8508
law 19237
subst 19236 70 2089 2169 19238
subst 19235 18444 18311 18465 19239
subst 19234 8508 18311 19240 19238
* 17 64
= 18827 1
* 1 69
= 18836 59
refl 19244
law 19246
subst 19245 69 4700 4755 19247
* 2089 5
spec 18066 5 18067
* 70 5
= 18848 2089
refl 19251
law 19253
subst 19252 70 2089 2169 19254
= 1 18848
spec 4724 5 18076
subst 19256 19251 19242 19257 19254
subst 19243 19251 19249 19255 19258
subst 19243 19249 19244 19250 19259
subst 19243 19244 18311 19248 19260
= 19221 335
refl 83
law 19263
subst 19262 59 64 8554 19264
subst 19232 19242 18311 19261 19265
subst 19232 18311 8508 19241 19266
refl 19220
law 19268
subst 19231 83 8508 19267 19269
subst 19223 19224 432 19230 19270
spec 17362 59 17363
subst 19219 19220 432 19271 19272
gen 19273
gen 19274
gen 19275
gen 19276
mp 437 19217 19277
intro 19278
spec 419 1 2016
mp 326 19280 2016
* 17 17964
s 19282
= 979 19283
imp 19284 89
all 19285
imp 19286 89
s 59
* 6 19288
= 19289 423
spec 19285 19288 2016
s 64
* 193 19292
* 1 1
* 1 19294
s 19295
= 19293 19296
subst 3237 5 193 2016 3268
* 6 5
s 19299
* 13145 19300
= 19301 1
+ 19294 19295
+ 19294 19303
+ 19294 19304
+ 1 19305
+ 1 19306
+ 1 19307
+ 51 19308
+ 51 19309
* 193 193
* 193 19311
s 19312
* 6 6
* 6 19314
s 19315
= 1 19316
= 19316 1
+ 19309 51
+ 421 422
+ 421 19320
+ 421 19321
+ 5 19322
+ 5 19323
+ 5 19324
+ 51 19325
+ 19326 51
= 19327 1
+ 19308 51
+ 51 19329
+ 19325 51
+ 51 19331
= 19332 313
= 19331 1
+ 51 19307
+ 1 19335
spec 2255 19307 2257
+ 19307 51
+ 1 19338
+ 19324 51
+ 5 19340
= 19341 8
= 19340 1
+ 51 19306
+ 1 19344
spec 2255 19306 2257
+ 19306 51
+ 1 19347
+ 19323 51
+ 5 19349
= 19350 8
= 19349 1
+ 51 19305
+ 1 19353
spec 2255 19305 2257
+ 19305 51
+ 1 19356
+ 19322 51
+ 5 19358
= 19359 8
= 19358 1
+ 51 19304
+ 19294 19362
+ 421 313
+ 421 1
+ 51 19365
= 19364 19366
+ 17964 8
+ 17964 1
+ 5 19369
= 19368 19370
all 19371
spec 34 19294 2016
spec 19372 51 19373
spec 19367 19304 19374
+ 19304 51
+ 19294 19376
+ 19321 51
+ 421 19378
= 19379 19365
= 19378 1
+ 51 19303
+ 19294 19382
spec 19367 19303 19374
+ 19303 51
+ 19294 19385
+ 19320 51
+ 421 19387
= 19388 19365
= 19387 1
+ 51 19295
+ 19294 19391
spec 19367 19295 19374
+ 19295 51
+ 19294 19394
+ 422 51
+ 421 19396
= 19397 19365
+ 422 1
+ 1 422
= 19399 19400
spec 15 19295 2016
spec 19401 51 19402
refl 19395
law 19404
subst 19398 19394 19391 19403 19405
+ 19320 1
+ 421 19399
= 19407 19408
+ 17964 5
+ 19410 1
= 19411 19368
all 19412
spec 23 19294 2016
spec 19413 19295 19414
spec 19409 51 19415
subst 19390 19395 19392 19406 19416
subst 19390 19392 19382 19393 19417
refl 19386
law 19419
subst 19389 19385 19382 19418 19420
+ 19321 1
+ 421 19407
= 19422 19423
spec 19413 19303 19414
spec 19424 51 19425
subst 19381 19386 19383 19421 19426
subst 19381 19383 19362 19384 19427
refl 19377
law 19429
subst 19380 19376 19362 19428 19430
+ 19322 1
+ 421 19422
= 19432 19433
spec 19413 19304 19414
spec 19434 51 19435
subst 19361 19377 19363 19431 19436
subst 19361 19363 19353 19375 19437
refl 19357
law 19439
subst 19360 19356 19353 19438 19440
+ 19323 1
+ 5 19432
= 19442 19443
spec 22 19305 2267
spec 19444 51 19445
subst 19352 19357 19354 19441 19446
subst 19352 19354 19344 19355 19447
refl 19348
law 19449
subst 19351 19347 19344 19448 19450
+ 19324 1
+ 5 19442
= 19452 19453
spec 22 19306 2267
spec 19454 51 19455
subst 19343 19348 19345 19451 19456
subst 19343 19345 19335 19346 19457
refl 19339
law 19459
subst 19342 19338 19335 19458 19460
+ 19325 1
+ 5 19452
= 19462 19463
spec 22 19307 2267
spec 19464 51 19465
subst 19334 19339 19336 19461 19466
subst 19334 19336 19309 19337 19467
refl 19330
law 19469
subst 19333 19329 19309 19468 19470
+ 19326 1
+ 51 19462
= 19472 19473
spec 6858 19308 6859
spec 19474 51 19475
subst 19328 19330 19310 19471 19476
s 19309
= 1 19327
+ 19309 0
s 19480
+ 19326 0
s 19482
= 19483 193
add0 19309
law 19485
refl 19481
law 19487
subst 19484 19480 19309 19486 19488
addS 19309 0
law 19490
subst 19328 19481 19478 19489 19491
refl 19319
law 19493
subst 19479 19319 19478 19492 19494
= 19316 193
= 19315 1
+ 1 19294
+ 1 19498
+ 51 19499
* 313 19500
+ 5 421
+ 5 19502
+ 51 19503
* 2236 19504
= 19505 1
+ 1 19304
+ 19500 19507
+ 5 19321
+ 19504 19509
= 19510 1
+ 19499 19507
+ 51 19512
+ 19503 19509
+ 51 19514
= 19515 313
= 19514 1
+ 19498 19507
+ 1 19518
+ 19502 19509
+ 5 19520
= 19521 8
= 19520 1
+ 19294 19507
+ 1 19524
+ 421 19509
+ 5 19526
= 19527 8
+ 421 8
+ 5 19365
= 19529 19530
spec 19372 1 19373
spec 19531 19304 19532
refl 19525
law 19534
subst 19528 19524 19306 19533 19535
+ 19502 1
= 19537 19530
spec 22 19294 2267
spec 19538 19507 19539
subst 19523 19525 19307 19536 19540
refl 19519
law 19542
subst 19522 19518 19307 19541 19543
+ 19503 1
+ 5 19537
= 19545 19546
spec 22 19498 2267
spec 19547 19507 19548
subst 19517 19519 19308 19544 19549
refl 19513
law 19551
subst 19516 19512 19308 19550 19552
+ 19504 1
+ 51 19545
= 19554 19555
spec 6858 19499 6859
spec 19556 19507 19557
subst 19511 19513 19309 19553 19558
* 51 19500
* 1 19500
+ 19560 19561
* 51 19504
* 5 19504
+ 19563 19564
= 19565 1
+ 19500 19561
+ 19504 19564
= 19568 19554
= 19564 1
* 1 19499
+ 52 19571
* 5 19503
+ 3089 19573
= 19574 1
+ 1 19571
+ 5 19573
= 19577 8
= 19573 1
* 1 19498
+ 19294 19580
* 5 19502
+ 421 19582
= 19583 19365
* 5 8
+ 421 59
= 19585 19586
spec 73 1 16208
spec 19587 19294 19588
refl 19581
law 19590
subst 19584 19580 19303 19589 19591
spec 19587 19498 19588
subst 19579 19581 19304 19592 19593
refl 19576
law 19595
subst 19578 19571 19304 19594 19596
+ 1 19573
= 19574 19598
refl 19572
law 19600
subst 19599 52 1 4532 19601
subst 19575 19576 19507 19597 19602
spec 16222 19499 16223
subst 19570 19572 19507 19603 19604
refl 19567
law 19606
subst 19569 19561 19507 19605 19607
+ 1 19564
= 19565 19609
= 19563 1
* 51 19499
+ 18116 19612
* 51 19503
+ 18116 19614
= 19615 1
+ 51 19612
+ 51 19614
= 19618 313
= 19614 1
* 51 19498
+ 55 19621
* 51 19502
+ 244 19623
= 19624 1
+ 1 19621
+ 5 19623
= 19627 8
= 19623 1
* 51 19294
+ 55 19630
* 51 421
+ 244 19632
= 19633 1
+ 1 19630
+ 5 19632
= 19636 8
spec 56 19294 2016
refl 19635
law 19639
subst 19637 19630 19294 19638 19640
+ 1 19632
= 19633 19642
refl 19631
law 19644
subst 19643 55 1 8980 19645
subst 19634 19635 19498 19641 19646
spec 8443 1 8444
spec 8442 19294 19648
subst 19629 19631 19498 19647 19649
refl 19626
law 19651
subst 19628 19621 19498 19650 19652
+ 1 19623
= 19624 19654
refl 19622
law 19656
subst 19655 55 1 8980 19657
subst 19625 19626 19499 19653 19658
spec 8442 19498 19648
subst 19620 19622 19499 19659 19660
refl 19617
law 19662
subst 19619 19612 19499 19661 19663
+ 1 19614
= 19615 19665
refl 19613
law 19667
subst 19666 18116 51 18131 19668
subst 19616 19617 19500 19664 19669
spec 18138 19499 18139
subst 19611 19613 19500 19670 19671
refl 19562
law 19673
subst 19610 19560 19500 19672 19674
subst 19566 19567 19508 19608 19675
spec 2240 1 2241
spec 2239 19500 19677
subst 19506 19562 19508 19676 19678
subst 19506 19508 19309 19559 19679
* 313 19311
* 2236 19314
= 19682 2237
= 19314 1
* 313 313
* 2236 2236
= 19686 1
+ 313 19498
spec 6857 19498 18568
* 1 313
+ 18136 19690
* 51 2236
* 5 2236
+ 19692 19693
= 19694 1
+ 313 19690
+ 2236 19693
= 19697 6856
= 19693 1
+ 52 19294
+ 3089 421
+ 1 421
= 19701 19702
refl 19700
law 19704
subst 19703 52 1 4532 19705
spec 16222 1 16223
subst 19699 19700 19498 19706 19707
refl 19696
law 19709
subst 19698 19690 19498 19708 19710
+ 1 19693
= 19694 19712
= 19692 1
+ 18116 244
= 19715 1
+ 51 55
+ 51 244
= 19718 313
refl 19717
law 19720
subst 19719 55 1 8980 19721
+ 1 244
= 19715 19723
refl 18137
law 19725
subst 19724 18116 51 18131 19726
subst 19716 19717 313 19722 19727
spec 18138 1 18139
subst 19714 18137 313 19728 19729
refl 19691
law 19731
subst 19713 18136 313 19730 19732
subst 19695 19696 19688 19711 19733
spec 2239 313 19677
subst 19687 19691 19688 19734 19735
subst 19687 19688 19500 19689 19736
* 313 193
* 2236 6
= 19739 2237
refl 19738
law 19741
subst 19740 193 313 18591 19742
* 1 6
= 19314 19744
refl 19311
law 19746
subst 19745 193 313 18591 19747
subst 19684 19738 19685 19743 19748
subst 19684 19685 19500 19737 19749
refl 19681
law 19751
subst 19683 19311 19500 19750 19752
* 1 19314
= 19315 19754
refl 19312
law 19756
subst 19755 193 313 18591 19757
subst 19497 19681 19501 19753 19758
subst 19497 19501 19309 19680 19759
refl 19313
law 19761
subst 19496 19312 19309 19760 19762
subst 19318 19478 19319 19495 19763
subst 19318 19319 19310 19477 19764
subst 19317 19313 19310 19765 19762
+ 51 313
+ 51 19498
* 19767 19768
+ 51 2236
+ 51 19502
* 19770 19771
= 19772 1
+ 1 19507
+ 51 19774
+ 19768 19775
+ 5 19509
+ 51 19777
+ 19771 19778
= 19779 1
+ 19498 19775
+ 51 19781
+ 19502 19778
+ 51 19783
= 19784 313
= 19783 1
+ 19294 19775
+ 1 19787
+ 421 19778
+ 5 19789
= 19790 8
= 19789 1
+ 19294 19774
+ 51 19793
+ 421 19777
+ 51 19795
= 19796 313
= 19795 1
spec 19531 19507 19532
subst 19798 19525 19307 19536 19799
refl 19794
law 19801
subst 19797 19793 19307 19800 19802
spec 19367 19774 19374
subst 19792 19794 19335 19803 19804
refl 19788
law 19806
subst 19791 19787 19335 19805 19807
spec 19538 19775 19539
subst 19786 19788 19336 19808 19809
subst 19786 19336 19309 19337 19810
refl 19782
law 19812
subst 19785 19781 19309 19811 19813
+ 19771 1
+ 51 19537
= 19815 19816
spec 6858 19498 6859
spec 19817 19775 19818
subst 19780 19782 19310 19814 19819
* 51 19768
* 313 19768
+ 19821 19822
* 51 19771
* 2236 19771
+ 19824 19825
= 19826 1
+ 19768 19822
+ 19771 19825
= 19829 19815
= 19825 1
+ 1 19303
+ 19768 19832
+ 5 19320
+ 19771 19834
= 19835 1
+ 19498 19832
+ 51 19837
+ 19502 19834
+ 51 19839
= 19840 313
= 19839 1
+ 19294 19832
+ 1 19843
+ 421 19834
+ 5 19845
= 19846 8
spec 19531 19303 19532
refl 19844
law 19849
subst 19847 19843 19507 19848 19850
spec 19538 19832 19539
subst 19842 19844 19774 19851 19852
refl 19838
law 19854
subst 19841 19837 19774 19853 19855
spec 19817 19832 19818
subst 19836 19838 19775 19856 19857
* 1 19768
+ 19821 19859
* 5 19771
+ 19824 19861
= 19862 1
+ 19768 19859
+ 19771 19861
= 19865 19815
= 19861 1
+ 52 19580
+ 3089 19582
= 19869 1
+ 1 19580
+ 5 19582
= 19872 8
refl 19871
law 19874
subst 19873 19580 19303 19589 19875
+ 1 19582
= 19869 19877
refl 19868
law 19879
subst 19878 52 1 4532 19880
subst 19870 19871 19832 19876 19881
spec 16222 19498 16223
subst 19867 19868 19832 19882 19883
refl 19864
law 19885
subst 19866 19859 19832 19884 19886
+ 1 19861
= 19862 19888
= 19824 1
+ 18116 19621
+ 18116 19623
= 19892 1
+ 51 19621
+ 51 19623
= 19895 313
refl 19894
law 19897
subst 19896 19621 19498 19650 19898
= 19892 19654
refl 19891
law 19901
subst 19900 18116 51 18131 19902
subst 19893 19894 19768 19899 19903
spec 18138 19498 18139
subst 19890 19891 19768 19904 19905
refl 19860
law 19907
subst 19889 19821 19768 19906 19908
subst 19863 19864 19833 19887 19909
spec 2239 19768 19677
subst 19831 19860 19833 19910 19911
subst 19831 19833 19775 19858 19912
refl 19828
law 19914
subst 19830 19822 19775 19913 19915
+ 1 19825
= 19826 19917
refl 19823
law 19919
subst 19918 19821 19768 19906 19920
subst 19827 19828 19776 19916 19921
* 19770 1
+ 55 2237
= 19923 19924
spec 2240 313 2241
spec 19925 19768 19926
subst 19773 19823 19776 19922 19927
subst 19773 19776 19310 19820 19928
* 193 1
s 19930
* 19767 19931
* 19770 19300
= 19933 19923
= 19300 1
+ 19498 51
+ 19502 51
= 19937 1
+ 51 19294
+ 1 19939
spec 2255 19294 2257
+ 19294 51
+ 1 19942
+ 421 51
+ 5 19944
= 19945 8
= 19365 19702
spec 15 19294 2016
spec 19947 51 19948
refl 19943
law 19950
subst 19946 19942 19939 19949 19951
spec 19538 51 19539
subst 19938 19943 19940 19952 19953
subst 19938 19940 19768 19941 19954
s 19498
= 1 19937
+ 19498 0
s 19958
+ 19502 0
s 19960
= 19961 193
add0 19498
law 19963
refl 19959
law 19965
subst 19962 19958 19498 19964 19966
addS 19498 0
law 19968
subst 19938 19959 19956 19967 19969
refl 19936
law 19971
subst 19957 19936 19956 19970 19972
= 19300 193
= 19299 1
* 313 1
* 2236 5
= 19977 1
+ 55 19294
+ 244 421
= 19980 19702
refl 19979
law 19982
subst 19981 55 1 8980 19983
spec 2239 1 19677
subst 19978 19979 19498 19984 19985
= 19299 64
refl 19930
law 19988
subst 19987 193 313 18591 19989
subst 19975 19976 19498 19986 19990
refl 19931
law 19992
subst 19974 19930 19498 19991 19993
subst 19935 19956 19936 19973 19994
subst 19935 19936 19768 19955 19995
refl 19932
law 19997
subst 19934 19931 19768 19996 19998
* 1 19300
= 19301 20000
s 193
= 13145 1
+ 313 51
+ 2236 51
= 20005 1
+ 51 18572
+ 51 18546
= 20008 313
refl 20007
law 20010
subst 20009 18572 313 18574 20011
spec 6857 51 18568
subst 20006 20007 19767 20012 20013
s 313
= 1 20005
+ 313 0
s 20017
+ 2236 0
s 20019
= 20020 193
add0 313
law 20022
refl 20018
law 20024
subst 20021 20017 313 20023 20025
addS 313 0
law 20027
subst 20006 20018 20015 20026 20028
refl 20004
law 20030
subst 20016 20004 20015 20029 20031
= 13145 193
refl 20002
law 20034
subst 20033 193 313 18591 20035
subst 20003 20015 20004 20032 20036
subst 20003 20004 19767 20014 20037
* 20002 19931
refl 20039
law 20040
subst 20001 20002 19767 20038 20041
subst 19302 19932 19769 19999 20042
subst 19302 19769 19310 19929 20043
subst 19302 19310 19313 19766 20044
subst 19297 193 5 19298 20045
mp 19290 19291 20046
intro 20047
mp 19287 2016 20048
intro 20049
gen 20050
mp 196 19281 20051
intro 20052
dne 20053
intro 20054
gen 20055
mp 429 19279 20056
intro 20057
spec 198 1 2016
spec 4589 1 4590
mp 326 20060 2016
subst 3983 1 0 2016 4036
mp 4587 20061 20062
intro 20063
mp 192 20059 20064
intro 20065
gen 20066
mp 420 20058 20067
intro 20068
imp 407 89
all 20070
= 14827 17
imp 20072 89
all 20073
imp 20074 89
imp 20075 89
imp 691 20076
imp 20077 89
imp 20078 89
all 20079
imp 20080 89
* 193 5
spec 397 20082 2016
spec 20081 17 20083
imp 699 89
all 20085
imp 20086 89
spec 20085 1 2016
imp 14834 699
* 459 1
+ 20090 5
= 20091 590
imp 20092 89
all 20093
imp 20094 89
imp 20095 89
imp 12636 20096
imp 20097 89
imp 20098 12645
all 20099
= 400 597
imp 20101 89
all 20102
imp 20103 89
imp 20104 89
imp 268 20105
imp 20106 89
= 597 270
imp 20108 89
all 20109
imp 20110 89
imp 20111 89
imp 268 20112
imp 20113 89
imp 20107 20114
all 20115
all 20116
spec 411 112 2016
spec 20117 17 20118
spec 20100 5 20119
spec 20089 1 20120
mp 407 20121 2016
mp 277 20088 20122
intro 20123
mp 20087 2016 20124
intro 20125
gen 20126
mp 20071 20084 20127
intro 20128
dne 20129
gen 20130
gen 20131
gen 20132
mp 418 20069 20133
intro 20134
mp 406 2016 14973
intro 20136
dne 20137
mp 268 2016 20138
mp 404 2016 2016
intro 20140
intro 20141
mp 406 2016 20142
intro 20143
dne 20144
spec 542 1 2016
= 1 14986
subst 20147 400 127 2016 14994
subst 11397 400 270 14995 20148
mp 271 20146 20149
intro 20150
mp 544 2016 20151
intro 20152
gen 20153
mp 403 20145 20154
intro 20155
dne 20156
mp 274 20139 20157
intro 20158
intro 20159
gen 20160
gen 20161
gen 20162
gen 20163
mp 412 20135 20164
intro 20165
= 386 168
imp 20167 89
all 20168
imp 20169 89
imp 20170 89
imp 384 20171
imp 20172 89
imp 20173 89
all 20174
imp 20175 89
imp 396 20176
all 20177
= 7 168
imp 20179 89
all 20180
imp 20181 89
+ 979 5
= 20183 0
imp 20184 89
all 20185
imp 20186 89
imp 20187 89
imp 20182 20188
imp 20189 89
imp 20190 89
all 20191
imp 20192 89
ind 396
+ 58 0
= 20195 0
imp 20196 89
all 20197
imp 20198 89
imp 20199 89
imp 317 20200
imp 20201 89
spec 20191 0 2016
mp 317 2016 18516
* 193 0
+ 20205 0
= 20206 0
spec 20197 0 2016
* 6 0
+ 20209 0
= 20210 1
mul0 193
law 20212
add0 20205
law 20214
subst 20211 20205 0 20213 20215
mp 20207 20208 20216
intro 20217
mp 20199 20204 20218
intro 20219
mp 20202 20203 20220
intro 20221
mp 20193 20194 20222
+ 646 5
= 20224 380
imp 20225 89
all 20226
imp 20227 89
imp 20228 89
imp 4026 20229
imp 20230 89
imp 20231 89
all 20232
imp 20233 89
mp 390 2016 2016
intro 20235
intro 20236
mp 392 2016 20237
intro 20238
dne 20239
+ 5963 5
= 20241 636
imp 20242 89
all 20243
imp 20244 89
imp 20245 89
imp 17723 20246
imp 20247 89
imp 20248 89
all 20249
imp 20250 89
= 6 380
imp 20252 89
= 12848 636
imp 20254 89
all 20255
imp 20256 89
+ 646 168
= 20258 380
imp 20259 89
all 20260
imp 20261 89
imp 20262 89
imp 20257 20263
imp 20264 89
spec 20249 6 2016
imp 18545 89
= 12853 5
imp 20268 89
all 20269
imp 20270 89
imp 20267 20271
imp 4208 20272
spec 210 6 2016
spec 20273 380 20274
mp 14160 20275 2016
mp 20253 20276 2016
mp 20257 2016 20277
+ 385 6
= 20279 168
spec 20260 1 2016
+ 643 168
= 20282 1
s 386
s 15016
= 20285 193
refl 20284
law 20287
subst 20286 386 17 2016 20288
addS 385 5
law 20290
subst 20283 20284 168 20289 20291
mp 20280 20281 20292
intro 20293
mp 20262 20278 20294
intro 20295
mp 20265 20266 20296
intro 20297
mp 20251 2016 20298
intro 20299
+ 646 0
= 20301 380
imp 20302 89
all 20303
imp 20304 89
imp 20305 89
imp 11892 20306
imp 20307 89
spec 20249 0 2016
spec 317 112 2016
mp 11892 2016 20310
* 380 193
+ 20312 0
= 20313 168
spec 20303 193 2016
+ 15427 0
= 20316 1
+ 385 380
= 15272 1
+ 64 1
+ 64 168
= 20320 20321
= 1 636
= 1 168
refl 6
law 20325
subst 20324 6 380 2016 20326
refl 380
law 20328
subst 20323 380 6 20327 20329
+ 58 6
refl 20331
law 20332
subst 20322 6 380 20330 20333
subst 20319 20279 168 20292 20334
mulS 380 1
law 20336
add0 20312
law 20338
subst 20317 20312 20318 20337 20339
subst 20317 20318 168 20335 20340
mp 20314 20315 20341
intro 20342
mp 20305 20311 20343
intro 20344
mp 20308 20309 20345
intro 20346
mp 20251 2016 20347
intro 20348
mp 20253 20300 20349
intro 20350
dne 20351
mp 20251 2016 20352
intro 20353
gen 20354
mp 389 20240 20355
intro 20356
dne 20357
intro 20358
mp 392 2016 15163
intro 20360
dne 20361
mp 384 20359 20362
mp 20234 2016 20363
intro 20364
gen 20365
mp 395 2016 20366
intro 20367
dne 20368
intro 20369
gen 20370
mp 20178 20223 20371
gen 20372
mp 398 20166 20373
intro 20374
= 8 380
imp 20376 89
all 20377
imp 20378 89
imp 20379 365
imp 326 20380
all 20381
imp 20382 369
imp 20383 89
imp 20384 89
imp 326 20385
imp 20386 89
imp 20387 89
all 20388
imp 20389 89
imp 377 20390
all 20391
imp 216 89
all 20393
imp 20394 89
imp 20395 365
imp 326 20396
all 20397
imp 20398 200
imp 20399 89
imp 20400 89
imp 326 20401
imp 20402 89
imp 20403 89
all 20404
imp 20405 89
ind 377
= 59 168
imp 20408 89
all 20409
imp 20410 89
imp 20395 20411
imp 326 20412
all 20413
imp 102 89
imp 20414 20415
imp 20416 89
imp 20417 89
imp 317 20418
imp 20419 89
spec 20404 193 2016
= 313 0
imp 20422 89
all 20423
imp 20424 89
spec 181 0 2016
imp 108 326
imp 322 20427
all 20428
spec 125 51 2016
spec 20429 1 20430
spec 20428 0 20431
mp 326 20432 2016
mp 20395 20433 2016
mp 20425 20426 20434
intro 20435
dne 20436
intro 20437
intro 20438
gen 20439
mp 20414 2016 20440
mp 102 20441 14809
intro 20442
mp 20417 20204 20443
intro 20444
mp 20420 20421 20445
intro 20446
mp 20406 20407 20447
= 8 636
imp 20449 89
all 20450
imp 20451 89
imp 20452 365
imp 326 20453
all 20454
imp 710 89
imp 20455 20456
imp 20457 89
imp 20458 89
imp 326 20459
imp 20460 89
imp 20461 89
all 20462
imp 20463 89
* 5 168
= 313 20465
imp 20466 89
all 20467
imp 20468 89
= 59 2017
imp 20470 89
all 20471
imp 20472 89
imp 20379 20473
imp 326 20474
all 20475
= 113 20465
imp 20477 89
all 20478
imp 20479 89
imp 20480 89
imp 20476 20481
imp 20482 89
imp 20483 89
imp 20469 20484
imp 20485 89
spec 20462 19744 2016
= 313 168
imp 20488 89
all 20489
imp 20490 89
spec 333 1 2016
spec 332 6 20492
mp 326 20493 2016
spec 317 5 2016
mp 20491 20494 20495
mp 20469 2016 20496
imp 20324 89
= 70 112
imp 20499 89
all 20500
imp 20501 89
= 70 148
imp 20503 89
all 20504
imp 20505 89
imp 20502 20506
spec 346 1 2016
spec 345 5 20508
spec 20507 168 20509
imp 445 494
imp 326 20511
spec 20512 1 2016
mp 326 20513 2016
spec 348 17 17846
spec 209 168 17844
mp 20379 20516 2016
mp 20498 20517 2016
mp 384 20515 20518
mp 361 20514 20519
mp 365 20510 20520
mp 20473 2016 20521
intro 20522
= 64 20465
spec 20471 5 2016
= 2089 2017
subst 3983 1 168 2016 4036
= 385 11040
spec 66 168 2016
spec 20528 5 20529
subst 20526 168 1 20527 20530
mp 20524 20525 20531
intro 20532
mp 20473 2016 20533
intro 20534
mp 20498 20523 20535
intro 20536
dne 20537
intro 20538
intro 20539
gen 20540
mp 20476 2016 20541
= 8 20465
imp 20543 89
all 20544
imp 20545 89
spec 13953 1 13954
spec 15661 19744 20547
mp 121 20548 2016
spec 356 1 2016
spec 355 6 20550
mp 20491 20551 20495
mp 20546 20549 20552
mp 20480 20542 20553
intro 20554
mp 20483 20497 20555
intro 20556
mp 20486 20487 20557
intro 20558
intro 20559
mp 121 2016 2016
intro 20561
intro 20562
mp 370 2016 20563
intro 20564
dne 20565
mp 121 20560 20566
intro 20567
mp 368 2016 2016
intro 20569
intro 20570
mp 370 2016 20571
intro 20572
dne 20573
mp 368 20568 20574
intro 20575
mp 371 2016 2016
intro 20577
intro 20578
mp 373 2016 20579
intro 20580
dne 20581
mp 371 20576 20582
intro 20583
mp 373 2016 14121
intro 20585
dne 20586
mp 326 20584 20587
intro 20588
mp 374 20589 2016
mp 20464 2016 20590
intro 20591
gen 20592
mp 376 2016 20593
intro 20594
dne 20595
intro 20596
gen 20597
mp 20392 20448 20598
gen 20599
mp 379 20375 20600
intro 20601
+ 2106 1
= 20603 69
imp 20604 89
all 20605
imp 20606 89
= 25 2106
imp 20608 89
all 20609
imp 20610 89
= 113 2108
imp 20612 89
all 20613
imp 20614 89
+ 2108 1
= 20616 5
imp 20617 89
all 20618
imp 20619 89
imp 20620 121
imp 20615 20621
spec 15662 3089 15663
spec 20622 59 20623
= 5 3089
imp 3827 121
spec 110 5 2016
spec 20626 3089 20627
= 1 2106
refl 3089
law 20630
subst 20629 3089 5 3094 20631
mp 20625 20628 20632
mp 20611 20624 20633
= 20616 148
imp 20635 89
all 20636
imp 20637 89
imp 326 20638
imp 3723 20639
= 147 2121
imp 20641 89
all 20642
imp 20643 89
imp 108 20644
imp 3779 20645
all 20646
= 2051 112
imp 20648 89
all 20649
imp 20650 89
+ 4704 1
= 20652 148
imp 20653 89
all 20654
imp 20655 89
imp 108 20656
imp 20651 20657
all 20658
all 20659
spec 157 5 2016
spec 20660 5 20661
spec 20647 51 20662
spec 20640 1 20663
mp 4239 20664 14154
mp 326 20665 2016
mp 20607 20634 20666
intro 20667
gen 20668
gen 20669
mp 357 20602 20670
intro 20671
+ 11093 1
= 20673 18546
imp 20674 89
all 20675
imp 20676 89
= 7282 18
imp 20678 89
all 20679
imp 20680 89
imp 20681 15659
all 20682
spec 166 5 2016
spec 20683 1 20684
spec 164 51 20685
= 169 18546
imp 20687 89
all 20688
imp 20689 89
= 20673 168
imp 20691 89
all 20692
imp 20693 89
+ 2132 1
= 20695 380
imp 20696 89
all 20697
imp 20698 89
= 20695 5
imp 20700 89
all 20701
imp 20702 89
imp 4208 20703
imp 20699 20704
+ 2137 1
= 20706 17
imp 20707 89
all 20708
imp 20709 89
= 20706 5
imp 20711 89
all 20712
imp 20713 89
imp 108 20714
imp 20710 20715
all 20716
spec 125 18546 2016
spec 20717 6 20718
spec 20705 18572 20719
= 18546 6
imp 18549 20703
spec 110 18546 2016
spec 20722 6 20723
subst 20324 6 2236 18561 20326
subst 18549 2236 6 20725 18547
mp 20721 20724 20726
mp 20694 20720 20727
= 7 18546
imp 20729 89
all 20730
imp 20731 89
= 740 168
imp 20733 89
all 20734
imp 20735 89
imp 186 4208
imp 20736 20737
spec 4217 193 4218
spec 20738 18572 20739
mp 173 20740 2016
= 193 18572
imp 18571 186
spec 110 193 2016
spec 20743 18572 20744
subst 18575 18572 313 18574 18589
subst 18571 313 18572 20746 18591
mp 20742 20745 20747
mp 20732 20741 20748
mp 20690 20728 20749
mp 20677 20686 20750
intro 20751
gen 20752
gen 20753
mp 350 20672 20754
intro 20755
= 2122 430
imp 20757 89
all 20758
imp 20759 89
* 112 64
= 20761 69
spec 20758 64 2016
* 127 4700
= 20764 1
* 335 5
* 2121 17
= 20767 2089
refl 20766
law 20769
subst 20768 335 17 2016 20770
= 1 20767
spec 8275 1 8276
spec 9864 5 20773
subst 20772 20766 20761 20774 20770
subst 20765 20766 69 20771 20775
mp 20762 20763 20776
intro 20777
mp 20760 2016 20778
intro 20779
gen 20780
mp 338 2016 20781
intro 20782
dne 20783
intro 20784
gen 20785
gen 20786
gen 20787
mp 347 20756 20788
intro 20789
+ 18116 1
= 20791 69
imp 20792 89
all 20793
imp 20794 89
= 313 18116
imp 20796 89
all 20797
imp 20798 89
= 20791 5
imp 20800 89
all 20801
imp 20802 89
imp 20803 326
imp 20799 20804
spec 20429 18116 20430
spec 20805 59 20806
= 51 18116
= 51 1
imp 20809 326
spec 110 51 2016
spec 20810 18116 20811
= 1 18116
refl 18116
law 20814
subst 20813 18116 51 18131 20815
mp 20808 20812 20816
mp 20799 20807 20817
= 20791 148
imp 20819 89
all 20820
imp 20821 89
imp 326 20822
imp 571 20823
= 15719 2121
imp 20825 89
all 20826
imp 20827 89
imp 108 20828
imp 441 20829
all 20830
spec 15734 5 15735
spec 20831 51 20832
spec 20824 1 20833
mp 322 20834 2016
mp 326 20835 2016
mp 20795 20818 20836
intro 20837
intro 20838
gen 20839
gen 20840
mp 334 20790 20841
intro 20842
imp 97 317
spec 175 0 2016
spec 20844 1 20845
mp 97 20846 17622
gen 20847
mp 318 20843 20848
intro 20849
= 51 251
imp 20851 89
all 20852
imp 20853 89
imp 20854 89
imp 249 20855
imp 20856 89
= 51 270
imp 20858 89
all 20859
imp 20860 89
imp 20861 89
imp 268 20862
imp 20863 89
= 51 289
imp 20865 89
all 20866
imp 20867 89
imp 20868 89
imp 287 20869
imp 20870 89
imp 20864 20871
imp 262 20872
all 20873
all 20874
imp 20857 89
imp 20875 20876
imp 20877 89
imp 20878 89
imp 20857 20879
imp 20880 89
imp 20881 89
all 20882
imp 20883 89
spec 310 51 2016
s 18116
= 243 20886
imp 20887 89
all 20888
imp 20889 89
* 1 20886
+ 20891 51
= 51 20892
imp 20893 89
all 20894
imp 20895 89
imp 20896 89
imp 20890 20897
imp 20898 89
* 168 51
s 20900
= 7 20901
imp 20902 89
all 20903
imp 20904 89
* 1 20901
+ 20906 5
= 51 20907
imp 20908 89
all 20909
imp 20910 89
imp 20911 89
imp 20905 20912
imp 20913 89
* 281 51
s 20915
= 280 20916
imp 20917 89
all 20918
imp 20919 89
* 1 20916
+ 20921 278
= 51 20922
imp 20923 89
all 20924
imp 20925 89
imp 20926 89
imp 20920 20927
imp 20928 89
imp 20914 20929
imp 262 20930
all 20931
all 20932
imp 20899 89
imp 20933 20934
imp 20935 89
imp 20936 89
imp 20899 20937
imp 20938 89
spec 20882 51 2016
+ 242 0
= 20941 20886
spec 20888 0 2016
= 20941 1
+ 51 51
= 1 20886
= 20886 1
= 1 20945
= 20945 1
+ 51 0
s 20950
= 20951 193
refl 20951
law 20953
subst 20952 20950 51 4039 20954
addS 51 0
law 20956
subst 20949 20951 242 20955 20957
refl 20945
law 20959
subst 20948 20945 242 20958 20960
= 20886 193
refl 20886
law 20963
subst 20962 18116 51 18131 20964
subst 20947 242 20945 20961 20965
subst 20946 20886 20945 20966 20964
+ 20945 0
add0 20945
law 20969
= 20941 18577
refl 20941
law 20972
subst 20971 242 20945 20961 20973
subst 20944 20968 20945 20970 20974
subst 20944 20945 20886 20967 20975
mp 20942 20943 20976
intro 20977
mp 20890 2016 20978
* 0 20886
+ 20980 51
= 51 20981
spec 20894 0 2016
= 1 20981
= 20981 1
+ 0 51
spec 3 51 2016
= 20981 18572
= 20980 1
* 0 20945
spec 49 20945 2016
= 20980 48
refl 20980
law 20993
subst 20992 20886 20945 20966 20994
subst 20989 20990 0 20991 20995
refl 20981
law 20997
subst 20988 20980 0 20996 20998
subst 20985 20986 51 20987 20999
subst 20984 20981 51 21000 20998
mp 20982 20983 21001
intro 21002
mp 20896 20979 21003
intro 21004
mp 20899 2016 21005
mp 20933 2016 14211
mp 20899 21007 21005
intro 21008
mp 20936 21006 21009
intro 21010
mp 20939 20940 21011
intro 21012
mp 20884 20885 21013
intro 21014
mp 312 20850 21015
intro 21016
mp 186 2016 15503
intro 21018
dne 21019
intro 21020
gen 21021
gen 21022
mp 241 21017 21023
intro 21024
imp 3983 89
spec 209 5 17844
imp 369 361
spec 206 5 2016
spec 21028 1 21029
mp 200 21030 2016
mp 204 21027 21031
spec 20626 1 20627
subst 3983 1 5 2016 4036
mp 104 21033 21034
mp 108 2016 21035
intro 21036
mp 21026 21032 21037
intro 21038
gen 21039
gen 21040
mp 237 21025 21041
intro 21042
imp 117 89
= 221 220
* 112 193
= 220 21046
imp 21047 3305
imp 1311 21048
= 21046 221
= 112 5
imp 21050 21051
imp 15659 21052
all 21053
spec 226 5 2016
spec 21054 17 21055
spec 21049 1 21056
imp 20456 445
spec 206 17 2016
spec 21058 5 21059
mp 21044 21060 2016
mp 457 21057 21061
* 112 6
= 1 21063
refl 220
law 21065
subst 21064 220 221 2016 21066
mp 21045 21062 21067
subst 3237 5 17 21068 3268
mp 37 2016 21069
intro 21070
= 21046 220
imp 21072 3303
imp 132 21073
* 127 193
= 21075 221
= 127 5
imp 21076 21077
imp 13950 21078
all 21079
spec 226 17 2016
spec 21080 5 21081
spec 21074 1 21082
mp 117 21083 2016
mp 222 21084 2016
mp 37 2016 21085
intro 21086
mp 21044 21071 21087
intro 21088
dne 21089
intro 21090
gen 21091
gen 21092
gen 21093
mp 230 21043 21094
intro 21095
= 19744 0
= 127 128
= 1 2142
refl 2140
law 21100
subst 21099 2140 112 2146 21101
subst 21098 0 1 20062 21102
subst 4691 113 17 2016 21103
intro 21104
= 20320 0
= 8541 0
imp 21107 191
spec 218 64 2016
spec 21108 1 21109
+ 4700 5
= 21111 1
= 1 20465
mulS 1 5
law 21114
refl 19744
law 21116
subst 21113 19744 20320 21115 21117
subst 21112 19744 0 2016 21118
mp 21106 21110 21119
mp 191 21105 21120
intro 21121
+ 21063 19744
+ 21063 0
= 21123 21124
+ 1 20465
= 21126 18577
= 20465 0
imp 21127 21128
+ 1 2017
= 21130 13
= 2017 5
imp 21131 21132
all 21133
spec 46 19744 2016
spec 21134 0 21135
spec 21129 21063 21136
* 127 168
+ 21138 20465
= 21139 1
* 113 6
* 2048 168
= 21142 1
* 17 6
* 112 168
= 21145 1
+ 21138 0
= 1 21147
add0 21063
law 21149
refl 21124
law 21151
subst 21148 21124 21063 21150 21152
= 1 21138
refl 21063
law 21155
subst 21154 21063 21144 2016 21156
subst 21146 21063 21124 21153 21157
= 21142 1511
refl 21141
law 21160
subst 21159 113 17 2016 21161
subst 21143 21144 21124 21158 21162
+ 2096 112
+ 64 21164
+ 1 21165
= 1 21142
* 2175 2236
* 2178 11088
= 21169 1
+ 1 64
+ 21171 21164
+ 18802 1
+ 5 8541
= 21173 21174
spec 22 64 2267
spec 21175 21164 21176
* 1 2236
* 112 2236
+ 21178 21179
* 5 11088
* 127 11088
+ 21181 21182
= 21183 1
+ 21171 21179
+ 18802 21182
= 21186 21173
= 21182 1
+ 112 2096
spec 2134 2096 2135
+ 2108 148
* 127 51
+ 21192 146
= 21193 1
+ 112 148
+ 127 146
= 21196 128
refl 21195
law 21198
subst 21197 148 2096 17386 21199
= 21193 19088
spec 53 112 2016
refl 21191
law 21203
subst 21201 2108 112 21202 21204
subst 21194 21195 21189 21200 21205
* 127 313
+ 21192 2122
= 21207 21208
spec 18879 51 18880
spec 21209 5 21210
subst 21188 21191 21189 21206 21211
subst 21188 21189 21164 21190 21212
refl 21185
law 21214
subst 21187 21179 21164 21213 21215
+ 1 21182
= 21183 21217
= 21181 1
+ 52 64
+ 3089 4700
+ 1 4700
= 21221 21222
refl 21220
law 21224
subst 21223 52 1 4532 21225
spec 16222 5 16223
subst 21219 21220 21171 21226 21227
refl 21180
law 21229
subst 21218 21178 21171 21228 21230
subst 21184 21185 21172 21216 21231
spec 2218 2236 2220
subst 21170 21180 21172 21232 21233
subst 21170 21172 21166 21177 21234
* 2175 6
* 2178 168
= 21237 2216
refl 21236
law 21239
subst 21238 6 2236 18561 21240
subst 21159 113 2175 2291 21161
subst 21143 21236 21168 21241 21242
subst 21143 21168 21166 21235 21243
subst 21167 21141 21166 21244 21161
+ 21164 21171
+ 3063 127
+ 21247 18802
= 21248 1
+ 64 112
+ 1 21250
+ 2096 21251
+ 4700 127
+ 5 21253
+ 3063 21254
= 21255 1
+ 2096 21250
+ 1 21257
+ 3063 21253
+ 5 21259
= 21260 8
+ 3063 8541
+ 4700 3066
= 21262 21263
spec 18984 64 18985
spec 21264 112 21265
refl 21258
law 21267
subst 21261 21257 21165 21266 21268
spec 18984 1 18985
spec 17998 21250 21270
subst 21256 21258 21166 21269 21271
+ 112 21171
+ 2096 21273
+ 127 18802
+ 3063 21275
= 21276 3066
= 21275 1
+ 112 64
+ 1 21279
+ 127 4700
+ 5 21281
= 21282 8
spec 2134 64 2135
refl 21280
law 21285
subst 21283 21279 21250 21284 21286
spec 2189 64 16548
subst 21278 21280 21251 21287 21288
refl 21274
law 21290
subst 21277 21273 21251 21289 21291
+ 21247 1
+ 3063 128
= 21293 21294
+ 7780 5
+ 21296 1
= 21297 18980
all 21298
spec 23 2096 2016
spec 21299 112 21300
spec 21295 21171 21301
subst 21249 21274 21252 21292 21302
subst 21249 21252 21166 21272 21303
+ 21164 19744
+ 21247 20465
= 21306 21293
= 20465 1
= 20465 59
subst 21309 6 2236 18561 21117
subst 21308 21178 21171 21228 21310
refl 21305
law 21312
subst 21307 19744 21171 21311 21313
= 21139 21126
= 21138 1
= 21138 2122
subst 21317 6 2236 18561 21156
subst 21316 21179 21164 21213 21318
refl 21123
law 21320
subst 21315 21063 21164 21319 21321
subst 21140 21305 21246 21314 21322
subst 21140 21246 21166 21304 21323
subst 21140 21166 21141 21245 21324
subst 21140 21141 21124 21163 21325
mp 21125 21137 21326
mp 21097 21122 21327
mp 3303 2016 21328
intro 21329
gen 21330
mp 116 2016 21331
intro 21332
dne 21333
intro 21334
intro 21335
gen 21336
gen 21337
gen 21338
mp 227 21096 21339
intro 21340
+ 5 193
= 21342 0
= 193 0
imp 21343 21344
imp 217 21345
all 21346
= 18577 0
imp 21348 1891
ind 217
mp 21349 21350 4198
= 9 0
nz 8
law 21353
s 18
= 21355 1
+ 17 6
= 1 21357
addS 5 1
law 21359
refl 21342
law 21361
subst 21358 21342 9 21360 21362
subst 21356 21342 0 2016 21363
mp 21352 21354 21364
intro 21365
dne 21366
intro 21367
intro 21368
gen 21369
mp 21347 21351 21370
gen 21371
mp 219 21341 21372
intro 21373
spec 13126 1 13127
mp 108 21375 2016
mp 187 21376 2016
mp 186 4220 21377
mp 204 21378 2016
mp 4203 4204 21379
intro 21380
dne 21381
intro 21382
intro 21383
gen 21384
gen 21385
mp 215 21374 21386
intro 21387
mp 192 20059 2016
spec 1303 1 2016
= 3335 1
= 1 133
refl 135
law 21393
subst 21392 135 17 2016 21394
subst 3165 17 135 21395 3233
= 3335 128
+ 112 193
+ 127 6
= 1 21399
= 21399 1
+ 112 313
+ 127 2236
= 21403 1
+ 51 113
+ 51 2048
= 21406 313
refl 21405
law 21408
subst 21407 113 2175 2291 21409
+ 127 313
+ 51 128
= 21411 21412
spec 16540 51 16541
spec 21413 1 21414
subst 21404 21405 2176 21410 21415
= 21399 128
refl 21398
law 21418
subst 21417 193 313 18591 21419
subst 21401 21402 2176 21416 21420
subst 21400 21398 2176 21421 21419
+ 2101 1
+ 2103 5
= 21424 1
+ 2103 1
= 21426 21412
spec 6858 112 6859
spec 21427 1 21428
subst 21425 21405 2176 21410 21429
= 3335 13
refl 740
law 21432
subst 21431 380 2101 2156 21433
subst 21391 21423 2176 21430 21434
subst 21391 2176 21398 21422 21435
subst 21397 193 5 19298 21436
subst 21391 135 17 21396 21437
mp 1264 21390 21438
intro 21439
mp 1305 2016 21440
intro 21441
gen 21442
mp 196 21389 21443
intro 21444
dne 21445
mp 1267 2016 21446
intro 21447
= 112 113
= 1 2140
refl 4269
law 21451
subst 21450 4269 17 11100 21452
subst 21449 0 1 20062 21453
subst 3307 25 5 2016 21454
mp 37 2016 21455
intro 21456
dne 21457
mp 1267 2016 21458
intro 21459
mp 192 21448 21460
intro 21461
dne 21462
mp 1267 2016 21463
intro 21464
gen 21465
mp 107 2016 21466
intro 21467
dne 21468
intro 21469
intro 21470
gen 21471
gen 21472
mp 211 21388 21473
intro 21474
= 8 168
imp 21476 89
all 21477
imp 21478 89
imp 238 21479
all 21480
imp 206 21481
all 21482
imp 97 89
imp 21484 20395
all 21485
ind 206
mp 97 2016 17622
intro 21488
dne 21489
intro 21490
gen 21491
mp 21486 21487 21492
= 25 380
imp 21494 89
all 21495
imp 21496 89
spec 175 1 2016
spec 174 17 21498
spec 21058 1 2016
= 637 6
imp 21501 89
all 21502
imp 21503 89
imp 710 21504
spec 175 17 2016
spec 21505 1 21506
mp 121 21507 2016
subst 3312 193 5 19298 21508
mp 1267 2016 21509
intro 21510
mp 369 21500 21511
mp 361 21499 21512
subst 20452 193 5 19298 21513
mp 21497 2016 21514
intro 21515
gen 21516
mp 196 21389 21517
intro 21518
dne 21519
mp 21479 2016 21520
intro 21521
spec 97 6 2016
subst 20379 0 1 20062 21523
mp 21479 2016 21524
intro 21525
mp 192 21522 21526
intro 21527
dne 21528
intro 21529
gen 21530
intro 21531
gen 21532
mp 21483 21493 21533
mp 207 21475 21534
intro 21535
imp 21344 89
= 6 193
imp 21538 89
all 21539
imp 21540 89
imp 21537 21541
imp 198 21542
all 21543
imp 1891 89
= 0 193
imp 21546 89
all 21547
imp 21548 89
imp 21545 21549
ind 198
mp 1891 2016 4197
intro 21552
dne 21553
intro 21554
mp 21550 21551 21555
= 193 193
spec 21539 1 2016
refl 193
law 21559
mp 21557 21558 21560
intro 21561
intro 21562
intro 21563
gen 21564
mp 21544 21556 21565
mp 199 21536 21566
intro 21567
spec 110 1 2016
spec 109 5 21569
subst 3237 5 1 2016 3268
mp 3983 21570 21571
mp 204 4221 21572
mp 4203 4204 21573
intro 21574
intro 21575
gen 21576
gen 21577
mp 190 21568 21578
intro 21579
nz 1
law 21581
= 21342 4267
+ 1 6
= 21584 18577
= 6 0
imp 21585 21586
+ 1 168
= 21588 13
= 168 5
imp 21589 21590
all 21591
spec 46 193 2016
spec 21592 0 21593
spec 21587 5 21594
= 21357 1
= 1 4269
refl 4267
law 21598
subst 21597 4267 5 4525 21599
subst 18530 5 4267 21600 2016
+ 17 2236
= 21602 1
+ 17 313
= 21604 18539
spec 16385 51 16386
spec 21605 1 21606
subst 21603 2254 18527 18537 21607
= 21357 25
subst 21609 193 313 18591 21362
subst 21596 2253 18527 21608 21610
subst 21596 18527 7 18566 21611
subst 21596 7 4267 21601 21612
mp 21583 21595 21613
mp 21344 21582 21614
mp 89 2016 21615
intro 21616
gen 21617
mp 179 2016 21618
intro 21619
dne 21620
intro 21621
gen 21622
mp 182 21580 21623
intro 21624
spec 20734 1 2016
+ 380 5
= 21627 193
= 1 135
refl 25
law 21630
subst 21629 25 5 2016 21631
subst 3237 5 25 21632 3268
= 21627 1
+ 51 42
s 25
s 135
= 1 21637
= 21637 1
+ 42 51
+ 5 112
+ 21641 51
= 21642 1
+ 1 11088
spec 2255 17 2257
+ 1 11093
+ 5 2132
= 21647 8
refl 21646
law 21649
subst 21648 11093 11088 11094 21650
+ 21641 1
= 21652 16383
spec 22 17 2267
spec 21653 51 21654
subst 21643 21646 21644 21651 21655
subst 21643 21644 21635 21645 21656
s 42
= 1 21642
+ 42 0
s 21660
+ 21641 0
s 21662
= 21663 193
add0 42
law 21665
refl 21661
law 21667
subst 21664 21660 42 21666 21668
addS 42 0
law 21670
subst 21643 21661 21658 21669 21671
refl 21640
law 21673
subst 21659 21640 21658 21672 21674
= 21637 193
spec 3132 1 3133
refl 21636
law 21678
subst 21676 25 42 21677 21679
subst 21639 21658 21640 21675 21680
subst 21639 21640 21635 21657 21681
subst 21638 21636 21635 21682 21679
+ 2101 5
= 21684 1
+ 51 135
= 21686 313
refl 18539
law 21688
subst 21687 25 42 21677 21689
= 21423 21405
spec 6858 17 6859
spec 21691 1 21692
subst 21685 18539 21635 21690 21693
= 21627 13
refl 169
law 21696
subst 21695 168 11088 11110 21697
subst 21634 18538 21635 21694 21698
subst 21634 21635 21636 21683 21699
subst 21628 25 5 21633 21700
mp 170 21626 21701
intro 21702
mp 20736 2016 21703
intro 21704
gen 21705
mp 107 2016 21706
intro 21707
dne 21708
intro 21709
gen 21710
gen 21711
mp 176 21625 21712
intro 21713
spec 130 1 2016
+ 113 5
= 21716 18
= 7282 113
= 2048 112
imp 21718 21719
= 13665 8
= 13664 5
imp 21721 21722
all 21723
spec 40 113 2016
spec 21724 17 21725
spec 21720 5 21726
+ 2048 17
= 21728 1
+ 1 21641
+ 133 5
= 1 21731
= 21731 1
+ 17 127
+ 21734 5
= 21735 1
+ 5 2175
spec 32 112 16401
+ 17 2048
= 21739 25
refl 16383
law 21741
subst 21740 113 2175 2291 21742
+ 21734 1
+ 17 128
= 21744 21745
spec 3071 112 3072
spec 21746 1 21747
subst 21736 16383 21737 21743 21748
subst 21736 21737 21730 21738 21749
= 21731 13
spec 2134 5 2135
refl 159
law 21753
subst 21751 135 21641 21752 21754
subst 21733 21652 21730 21750 21755
subst 21732 159 21730 21756 21754
+ 2175 5
+ 2178 17
= 21759 1
+ 1 135
+ 5 133
= 21762 8
refl 21761
law 21764
subst 21763 135 21641 21752 21765
spec 2266 5 2268
subst 21760 21761 21730 21766 21767
= 21728 42
refl 21716
law 21770
subst 21769 113 2175 2291 21771
subst 21729 21758 21730 21768 21772
subst 21729 21730 159 21757 21773
subst 21729 159 18 2016 21774
mp 21717 21727 21775
mp 114 21715 21776
intro 21777
mp 132 2016 21778
intro 21779
gen 21780
mp 162 2016 21781
intro 21782
dne 21783
intro 21784
gen 21785
gen 21786
gen 21787
mp 167 21714 21788
intro 21789
+ 8279 1
= 21791 146
imp 21792 89
all 21793
imp 21794 89
+ 8281 1
= 21796 8279
imp 21797 89
all 21798
imp 21799 89
+ 2096 2122
+ 8279 21801
= 21802 146
spec 21798 21801 2016
+ 3063 64
+ 8281 21805
= 21806 2166
= 1 15978
refl 553
law 21809
subst 21808 553 127 2016 21810
subst 2047 127 553 21811 2084
* 15978 5
+ 3063 21813
+ 8281 21814
* 15978 1
= 21815 21816
subst 2049 113 17 2016 2081
subst 3165 17 113 21818 3233
= 21815 1
+ 2096 7780
+ 8318 21821
+ 64 21822
* 553 113
* 15978 2048
= 1 21825
= 21825 1
+ 5 446
* 21828 2175
+ 17 590
* 21830 2178
= 21831 1
+ 64 2096
+ 8318 7780
+ 21833 21834
+ 4700 3063
+ 5779 7797
+ 21836 21837
= 21838 1
+ 2096 21834
+ 64 21840
+ 3063 21837
+ 4700 21842
= 21843 8541
+ 3063 16052
+ 5779 3066
= 21845 21846
spec 18984 8318 18985
spec 21847 7780 21848
refl 21841
law 21850
subst 21844 21840 21822 21849 21851
+ 21836 1
= 21853 21263
spec 9443 2096 9444
spec 21854 21834 21855
subst 21839 21841 21823 21852 21856
* 5 2175
* 446 2175
+ 21858 21859
* 17 2178
* 590 2178
+ 21861 21862
= 21863 1
+ 21833 21859
+ 21836 21862
= 21866 21853
= 21862 1
+ 8326 8279
+ 5787 8281
= 21870 1
+ 8318 8279
+ 5779 8281
= 21873 16052
refl 21872
law 21875
subst 21874 8279 7780 8284 21876
+ 1 8281
= 21870 21878
refl 21869
law 21880
subst 21879 8326 8318 8331 21881
subst 21871 21872 21834 21877 21882
* 590 8
+ 5787 4683
= 21884 21885
spec 8405 1 8406
spec 21886 112 21887
subst 21868 21869 21834 21883 21888
refl 21865
law 21890
subst 21867 21859 21834 21889 21891
+ 1 21862
= 21863 21893
= 21861 1
+ 59 2096
+ 69 3063
= 21897 3092
refl 21896
law 21899
subst 21898 59 64 8554 21900
spec 72 112 8964
subst 21895 21896 21833 21901 21902
refl 21860
law 21904
subst 21894 21858 21833 21903 21905
subst 21864 21865 21835 21892 21906
* 21830 1
+ 70 4683
= 21908 21909
spec 3119 446 3120
spec 21910 2175 21911
subst 21832 21860 21835 21907 21912
subst 21832 21835 21823 21857 21913
* 21828 113
* 21830 2048
= 21916 21908
refl 21915
law 21918
subst 21917 113 2175 2291 21919
* 1 2048
= 21825 21921
spec 6959 5 6960
refl 21824
law 21924
subst 21922 553 21828 21923 21925
subst 21827 21915 21829 21920 21926
subst 21827 21829 21823 21914 21927
subst 21826 21824 21823 21928 21925
+ 8318 2096
+ 64 21930
+ 7780 21931
+ 5779 3063
+ 4700 21933
+ 7797 21934
= 21935 1
+ 7780 21930
+ 64 21937
+ 7797 21933
+ 4700 21939
= 21940 8541
= 21939 1
+ 7780 2096
+ 8318 21943
+ 7797 3063
+ 5779 21945
= 21946 16052
+ 7797 1
+ 1 7797
= 21948 21949
spec 15 7780 2016
spec 21950 2096 21951
refl 21944
law 21953
subst 21947 21943 21821 21952 21954
+ 7797 16052
+ 5779 21948
= 21956 21957
+ 7818 8
+ 7818 1
+ 5 21960
= 21959 21961
all 21962
spec 34 7780 2016
spec 21963 8318 21964
spec 21958 2096 21965
subst 21942 21944 21822 21955 21966
refl 21938
law 21968
subst 21941 21937 21822 21967 21969
+ 7797 8541
+ 4700 21948
= 21971 21972
spec 21963 64 21964
spec 21973 21930 21974
subst 21936 21938 21823 21970 21975
* 553 1
+ 2096 21977
+ 7780 21978
+ 7797 21814
= 21980 21948
= 21814 1
+ 64 8318
+ 2096 21983
+ 4700 5779
+ 3063 21985
= 21986 1
+ 2096 8318
+ 64 21988
+ 3063 5779
+ 4700 21990
= 21991 8541
spec 18824 8318 18825
refl 21989
law 21994
subst 21992 21988 21930 21993 21995
spec 21264 8318 21265
subst 21987 21989 21931 21996 21997
= 21814 3066
= 21813 1
* 21828 1
* 21830 5
= 22002 1
+ 59 8326
+ 69 5787
= 22005 1
+ 64 8326
+ 4700 5787
= 22008 8541
refl 22007
law 22010
subst 22009 8326 8318 8331 22011
= 22005 8978
refl 22004
law 22014
subst 22013 59 64 8554 22015
subst 22006 22007 21983 22012 22016
spec 21910 1 21911
subst 22003 22004 21983 22017 22018
= 21813 64
refl 21977
law 22021
subst 22020 553 21828 21923 22022
subst 22000 22001 21983 22019 22023
refl 21978
law 22025
subst 21999 21977 21983 22024 22026
subst 21982 21984 21931 21998 22027
refl 21979
law 22029
subst 21981 21978 21931 22028 22030
+ 1 21814
= 21815 22032
+ 8279 21978
refl 22034
law 22035
subst 22033 8279 7780 8284 22036
subst 21820 21979 21932 22031 22037
subst 21820 21932 21823 21976 22038
subst 21820 21823 21824 21929 22039
subst 21817 113 17 21819 22040
subst 21807 553 127 21812 22041
mp 21803 21804 22042
intro 22043
mp 21800 2016 22044
intro 22045
gen 22046
mp 116 2016 22047
intro 22048
dne 22049
mp 21795 2016 22050
intro 22051
gen 22052
mp 131 2016 22053
intro 22054
dne 22055
intro 22056
intro 22057
gen 22058
gen 22059
gen 22060
gen 22061
mp 158 21790 22062
intro 22063
+ 1177 1
= 22065 133
imp 22066 89
all 22067
imp 22068 89
+ 9708 1
= 22070 1177
imp 22071 89
all 22072
imp 22073 89
+ 1177 8
= 22075 133
spec 22072 8 2016
+ 9708 18
= 22078 2175
+ 15978 1
= 22078 22080
= 22078 1
+ 112 446
+ 5 22083
+ 1 22084
+ 553 113
+ 15978 2048
= 1 22087
= 22087 1
+ 21828 2175
+ 21830 2178
= 22091 1
+ 1 22083
+ 5 22093
spec 32 22083 16401
+ 446 2175
+ 5 22096
+ 590 2178
+ 17 22098
= 22099 25
= 22098 1
+ 1 1177
+ 5 9708
= 22103 8
spec 6959 112 6960
refl 22102
law 22106
subst 22104 1177 22083 22105 22107
spec 6822 1 6823
spec 10554 112 22109
subst 22101 22102 22093 22108 22110
refl 22097
law 22112
subst 22100 22096 22093 22111 22113
+ 21830 1
+ 17 1030
= 22115 22116
spec 3071 446 3072
spec 22117 2175 22118
subst 22092 22097 22094 22114 22119
subst 22092 22094 22085 22095 22120
+ 21828 113
+ 21830 2048
= 22123 22115
refl 22122
law 22125
subst 22124 113 2175 2291 22126
+ 1 2048
= 22087 22128
refl 22086
law 22130
subst 22129 553 21828 21923 22131
subst 22089 22122 22090 22127 22132
subst 22089 22090 22085 22121 22133
subst 22088 22086 22085 22134 22131
+ 22083 13
+ 127 590
+ 22137 3056
= 22138 1
+ 1 21828
+ 112 22140
+ 5 21830
+ 127 22142
= 22143 1
+ 112 21828
+ 1 22145
+ 127 21830
+ 5 22147
= 22148 8
+ 127 25
= 22150 21745
spec 16540 5 16541
spec 22151 446 22152
refl 22146
law 22154
subst 22149 22145 22084 22153 22155
spec 2189 21828 16548
subst 22144 22146 22085 22156 22157
+ 446 13
+ 112 22159
+ 590 3056
+ 127 22161
= 22162 128
= 22161 1
+ 1 553
+ 5 15978
= 22166 8
refl 22165
law 22168
subst 22167 553 21828 21923 22169
spec 10554 5 22109
subst 22164 22165 22140 22170 22171
refl 22160
law 22173
subst 22163 22159 22140 22172 22174
+ 22137 1
+ 127 1030
= 22176 22177
+ 553 1
= 22179 16537
all 22180
spec 23 112 2016
spec 22181 446 22182
spec 22178 13 22183
subst 22139 22160 22141 22175 22184
subst 22139 22141 22085 22158 22185
+ 22083 8
+ 22137 18
= 22188 22176
refl 22187
law 22190
subst 22189 8 13 16343 22191
+ 1 18
= 22078 22193
refl 22075
law 22195
subst 22194 1177 22083 22105 22196
subst 22082 22187 22136 22192 22197
subst 22082 22136 22085 22186 22198
subst 22082 22085 22086 22135 22199
subst 22081 113 17 21819 22200
subst 22079 553 127 21812 22201
mp 22076 22077 22202
intro 22203
mp 22074 2016 22204
intro 22205
gen 22206
mp 116 2016 22207
intro 22208
dne 22209
mp 22069 2016 22210
intro 22211
gen 22212
mp 131 2016 22213
intro 22214
dne 22215
intro 22216
intro 22217
gen 22218
gen 22219
gen 22220
gen 22221
mp 145 22064 22222
intro 22223
= 2187 17
spec 20649 8 2016
+ 446 18
= 22227 1
= 22227 13
= 1 13664
subst 22230 2048 112 2016 13789
subst 4027 112 2048 22231 4029
+ 1 2178
+ 13664 5
= 1 22234
= 22234 1
+ 13957 5
= 22237 1
+ 5 2133
spec 32 127 16401
+ 17 553
= 22241 25
spec 9423 1 9424
refl 2188
law 22244
subst 22242 128 2133 22243 22245
+ 13957 1
+ 17 2051
= 22247 22248
spec 3071 127 3072
spec 22249 1 22250
subst 22238 2188 22239 22246 22251
subst 22238 22239 22233 22240 22252
= 22234 13
spec 9423 5 9424
refl 7282
law 22256
subst 22254 2048 2178 22255 22257
subst 22236 2265 22233 22253 22258
subst 22235 7282 22233 22259 22257
+ 127 13
+ 446 3056
= 22262 1
+ 5 13664
= 22264 8
refl 22128
law 22266
subst 22265 2048 2178 22255 22267
spec 10555 1 10556
spec 16539 5 22269
subst 22263 22128 22233 22268 22270
= 22227 2051
refl 2187
law 22273
subst 22272 8 13 16343 22274
subst 22228 22261 22233 22271 22275
subst 22228 22233 7282 22260 22276
subst 22229 2048 112 22232 22277
subst 22228 113 17 21819 22278
mp 22225 22226 22279
intro 22280
mp 20651 2016 22281
intro 22282
gen 22283
mp 116 2016 22284
intro 22285
dne 22286
mp 15659 2016 22287
intro 22288
gen 22289
mp 116 2016 22290
intro 22291
dne 22292
intro 22293
intro 22294
gen 22295
gen 22296
gen 22297
mp 126 22224 22298
intro 22299
= 4267 1
spec 106 0 2016
= 4269 1
subst 22303 5 1 2016 4525
mp 22301 22302 22304
intro 22305
intro 22306
gen 22307
gen 22308
mp 111 22300 22309
intro 22310
= 18572 193
spec 100 51 2016
= 1 6
subst 22314 193 313 18591 21560
subst 18576 313 193 22315 18574
mp 22312 22313 22316
intro 22317
gen 22318
mp 103 22311 22319
intro 22320
spec 95 1 2016
spec 3 1 2016
mp 3 22322 22323
intro 22324
gen 22325
mp 98 22321 22326
intro 22327
= 18577 1
spec 90 0 2016
mp 22329 22330 18581
intro 22331
gen 22332
mp 93 22328 22333
intro 22334
* 69 193
* 17 221
= 22336 22337
imp 84 22338
all 22339
* 5 11119
= 1918 22341
ind 84
* 69 0
= 22344 1
* 5 0
* 17 0
= 22347 70
= 1 22346
mul0 1
law 22350
refl 11119
law 22352
subst 22349 11119 0 22351 22353
refl 22346
law 22355
subst 22348 0 11119 22354 22356
= 1 22347
mul0 5
law 22359
subst 22358 22346 0 22360 22356
subst 4587 22346 22341 22357 22361
mul0 59
law 22363
subst 22345 0 22341 22362 22364
mp 22342 22343 22365
* 430 6
= 22367 1
+ 82 69
* 430 5
+ 22370 430
= 22371 1
+ 83 69
+ 19221 430
= 22374 1
+ 59 5
* 17 22376
+ 69 17
* 112 22378
= 22379 335
= 1 21144
mulS 5 1
law 22382
refl 221
law 22384
subst 22381 221 22376 22383 22385
refl 22377
law 22387
subst 22380 22376 221 22386 22388
= 1 22379
+ 69 1
* 112 22391
+ 19221 335
= 22392 22393
spec 2125 59 2126
spec 22394 5 22395
subst 22390 22377 22373 22396 22388
subst 22375 22377 22337 22389 22397
= 22371 18340
refl 22369
law 22400
subst 22399 82 83 2016 22401
subst 22372 22373 22337 22398 22402
mulS 69 1
law 22404
subst 22368 22369 22337 22403 22405
intro 22406
gen 22407
mp 22340 22366 22408
gen 22409
gen 22410
mp 87 22335 22411
intro 22412
* 2040 5
= 22414 1
* 1 18
* 5 2040
= 22417 1
+ 2089 64
+ 2096 4700
= 22420 1
+ 70 64
+ 148 4700
= 22423 2023
spec 66 1 2016
spec 65 5 22425
refl 22422
law 22427
subst 22424 64 59 22426 22428
= 22420 21222
spec 65 17 22425
refl 22419
law 22432
subst 22430 2089 70 22431 22433
subst 22421 22422 77 22429 22434
* 5 113
+ 2096 59
= 22436 22437
spec 73 17 16208
spec 22438 5 22439
subst 22418 22419 77 22435 22440
* 2040 1
* 1 2040
= 22442 22443
spec 66 18 2016
spec 22444 1 22445
subst 22415 22416 77 22441 22446
gen 22447
gen 22448
gen 22449
mp 81 22413 22450
intro 22451
* 17 21342
+ 69 220
= 22453 22454
imp 72 22455
all 22456
* 5 18577
+ 59 22346
= 22458 22459
ind 72
* 17 4267
= 22462 1
= 69 1
+ 59 0
+ 69 0
= 22466 22391
refl 22465
law 22468
subst 22467 0 22346 22361 22469
= 1 22466
add0 59
law 22472
subst 22471 22465 59 22473 22469
subst 22464 22465 22459 22470 22474
= 22462 70
refl 22458
law 22477
subst 22476 18577 1 18581 22478
subst 22463 59 22459 22475 22479
mp 22460 22461 22480
* 112 21357
= 22482 1
* 17 9
* 112 21355
= 22485 1
+ 68 17
* 112 18
+ 22488 112
= 22489 1
+ 71 17
+ 430 148
+ 22492 112
= 22493 1
+ 70 17
+ 69 22495
+ 148 112
+ 430 22497
+ 430 1
= 22498 22499
mulS 17 1
law 22501
subst 21064 220 22495 22502 21066
refl 22496
law 22504
subst 22500 22495 220 22503 22505
+ 22492 1
+ 430 2023
= 22507 22508
+ 2206 5
+ 22510 1
+ 2206 8
= 22511 22512
all 22513
spec 23 69 2016
spec 22514 70 22515
spec 22509 17 22516
subst 22494 22496 22454 22506 22517
= 22489 2175
refl 22487
law 22520
subst 22519 68 71 2016 22521
subst 22490 22491 22454 22518 22522
mulS 17 8
law 22524
subst 22486 22487 22454 22523 22525
= 22482 335
refl 22453
law 22528
subst 22527 21342 9 21360 22529
subst 22483 22484 22454 22526 22530
intro 22531
gen 22532
mp 22457 22481 22533
gen 22534
gen 22535
mp 75 22452 22536
intro 22537
= 221 20082
imp 65 22539
all 22540
= 11119 48
ind 65
= 22346 1
subst 22544 0 48 3276 22351
mp 22542 22543 22545
= 21144 1
= 22378 1
+ 64 5
= 1 13142
spec 62 1 2016
spec 61 5 22551
refl 20082
law 22553
subst 22550 20082 22549 22552 22554
= 22378 42
refl 22376
law 22557
subst 22556 59 64 2016 22558
subst 22548 22549 20082 22555 22559
subst 22547 22376 20082 22560 22383
intro 22561
gen 22562
mp 22541 22546 22563
gen 22564
mp 67 22538 22565
intro 22566
* 6 193
+ 221 193
= 22568 22569
imp 61 22570
all 22571
+ 11119 0
= 20205 22573
ind 61
= 20209 1
+ 22346 0
= 1 22577
add0 11119
law 22579
refl 22573
law 22581
subst 22578 22573 11119 22580 22582
subst 4587 11119 22573 22583 22354
subst 22576 0 22573 22584 20213
mp 22574 22575 22585
* 168 6
= 22587 1
+ 278 168
= 22589 1
+ 60 6
+ 69 5
+ 22592 168
= 22593 1
+ 60 5
s 22595
+ 22592 17
s 22597
= 22598 1
+ 22376 1
s 22600
+ 22378 5
s 22602
= 22603 1
+ 22376 193
+ 22378 6
= 22606 21584
refl 22605
law 22608
subst 22607 22376 221 22386 22609
= 1 22606
addS 22376 1
law 22612
subst 22611 22605 22601 22613 22609
subst 22604 22605 22569 22610 22614
= 22598 193
+ 22592 1
+ 22391 5
= 22617 22618
+ 523 1
+ 22499 5
= 22620 22621
all 22622
spec 29 59 2016
spec 22623 1 22624
spec 22619 5 22625
refl 22596
law 22627
subst 22616 22595 22600 22626 22628
subst 22599 22601 22569 22615 22629
addS 60 5
law 22631
subst 22594 22596 22569 22630 22632
= 22589 21588
subst 22634 58 60 2016 20333
subst 22590 22591 22569 22633 22635
mulS 6 1
law 22637
subst 22588 20331 22569 22636 22638
intro 22639
gen 22640
mp 22572 22586 22641
gen 22642
mp 63 22567 22643
intro 22644
* 51 193
= 22646 193
imp 56 22647
all 22648
* 51 0
= 22650 0
ind 56
mul0 51
law 22653
mp 22651 22652 22654
* 51 6
= 22656 1
+ 55 51
+ 244 51
= 22659 1
+ 55 0
s 22661
+ 244 0
s 22663
= 22664 1
s 55
= 245 193
refl 22666
law 22668
subst 22667 55 1 2016 22669
= 22664 193
add0 55
law 22672
refl 22662
law 22674
subst 22671 22661 55 22673 22675
subst 22665 22666 193 22670 22676
addS 55 0
law 22678
subst 22660 22662 193 22677 22679
mulS 51 1
law 22681
subst 22657 22658 193 22680 22682
intro 22683
gen 22684
mp 22649 22655 22685
mp 57 22645 22686
intro 22687
= 3089 1
+ 11119 1
+ 22346 5
= 22691 1
= 22691 13
refl 22690
law 22694
subst 22693 11119 0 22351 22695
subst 22692 2 1 22323 22696
mulS 1 0
law 22698
subst 22689 22690 1 22697 22699
gen 22700
mp 54 22688 22701
intro 22702
* 0 193
= 22704 0
imp 49 22705
all 22706
* 0 0
= 22708 0
ind 49
mul0 0
law 22711
mp 22709 22710 22712
* 0 6
= 22714 1
+ 48 0
+ 3235 0
= 22717 1
add0 48
law 22719
subst 22718 48 0 2016 22720
mulS 0 1
law 22722
subst 22715 22716 0 22721 22723
intro 22724
gen 22725
mp 22707 22713 22726
mp 50 22703 22727
intro 22728
= 113 25
imp 22730 3303
= 128 8
imp 22732 21077
all 22733
spec 40 17 2016
spec 22734 5 22735
spec 22731 1 22736
= 135 1
= 21641 1
spec 14 5 18573
subst 22739 13 8 22740 2016
subst 22738 42 8 22741 21677
mp 36 22737 22742
intro 22743
gen 22744
gen 22745
gen 22746
mp 47 22729 22747
intro 22748
+ 17 193
= 22750 21342
imp 22751 37
imp 38 22752
all 22753
= 4267 18577
imp 22755 104
ind 38
subst 22303 18577 1 18581 2016
subst 3827 4267 1 22758 21600
intro 22759
mp 22756 22757 22760
= 21636 9
inj 25 8
law 22763
+ 112 6
= 22765 1
subst 22766 21342 9 21360 2016
= 1 22765
addS 17 1
law 22769
refl 22750
law 22771
subst 22768 22750 21636 22770 22772
subst 21639 22750 9 22767 22773
mp 22762 22764 22774
mp 36 2016 22775
intro 22776
intro 22777
gen 22778
mp 22754 22761 22779
gen 22780
gen 22781
mp 41 22749 22782
intro 22783
+ 112 18
= 22785 1
+ 2040 5
= 22787 1
+ 3056 1
+ 3058 1
= 22790 16796
spec 3071 17 3072
spec 22791 1 22792
= 22787 13
refl 19
law 22795
subst 22794 18 3056 3134 22796
subst 22788 22789 31 22793 22797
= 1 22787
+ 2040 1
= 22800 16795
spec 7284 5 7285
spec 22801 1 22802
subst 22799 19 20 22803 22796
subst 22786 19 31 22798 22804
gen 22805
gen 22806
gen 22807
mp 35 22784 22808
intro 22809
+ 17 13
+ 135 17
= 1 22812
spec 7284 1 7285
spec 3070 5 22814
refl 26
law 22816
subst 22813 26 22811 22815 22817
= 22785 113
refl 20
law 22820
subst 22819 8 13 16343 22821
subst 22786 22811 26 22818 22822
subst 22788 20 26 22823 22803
gen 22824
gen 22825
gen 22826
mp 30 22810 22827
intro 22828
+ 18 193
+ 17 21342
= 22830 22831
imp 21 22832
all 22833
+ 8 0
+ 5 18577
= 22835 22836
ind 21
+ 18 0
= 22839 1
= 18 25
= 1 4267
refl 18577
law 22843
subst 22842 18577 1 18581 22844
subst 22841 1 18577 22845 4043
add0 8
law 22847
subst 22840 8 22836 22846 22848
mp 22837 22838 22849
+ 2040 6
= 22851 1
s 19
s 22787
= 22854 1
s 20
s 22785
= 22857 1
+ 17 9
+ 112 21355
= 22860 113
refl 22859
law 22862
subst 22861 9 21342 21363 22863
= 1 22860
addS 17 8
law 22866
subst 22865 22859 22856 22867 22863
subst 22858 22859 22831 22864 22868
= 22854 193
refl 22853
law 22871
subst 22870 19 20 2016 22872
subst 22855 22856 22831 22869 22873
addS 18 1
law 22875
subst 22852 22853 22831 22874 22876
intro 22877
gen 22878
mp 22834 22850 22879
gen 22880
gen 22881
mp 24 22829 22882
intro 22883
= 21342 18522
imp 14 22885
all 22886
= 18577 2
ind 14
+ 0 5
= 1 22890
refl 2
law 22892
subst 22891 2 1 22323 22893
subst 22301 1 2 22894 18581
mp 22888 22889 22895
s 13
= 1 18525
spec 11 1 2016
spec 10 5 22899
subst 22898 18522 22897 22900 18593
= 21355 193
refl 9
law 22903
subst 22902 8 13 2016 22904
subst 21356 22897 18522 22901 22905
subst 21596 9 18522 22906 21360
intro 22907
gen 22908
mp 22887 22896 22909
gen 22910
mp 16 22884 22911
intro 22912
+ 6 193
s 21342
= 22914 22915
imp 10 22916
all 22917
+ 193 0
= 22919 18578
ind 10
+ 6 0
= 22922 1
subst 21538 1 18577 22845 21560
add0 193
law 22925
subst 22923 193 18578 22924 22926
mp 22920 22921 22927
+ 168 6
= 22929 1
s 7
s 18528
= 22932 1
s 9
s 21355
= 22935 193
refl 22934
law 22937
subst 22936 9 21342 21363 22938
= 22932 193
refl 22931
law 22941
subst 22940 7 9 2016 22942
subst 22933 22934 22915 22939 22943
addS 6 1
law 22945
subst 22930 22931 22915 22944 22946
intro 22947
gen 22948
mp 22918 22928 22949
gen 22950
mp 12 22913 22951
intro 22952
+ 0 193
= 22954 193
imp 3 22955
all 22956
+ 0 0
= 22958 0
ind 3
mp 22959 22960 4135
+ 0 6
= 22962 1
s 2
s 22890
= 22965 193
refl 22964
law 22967
subst 22966 2 1 2016 22968
addS 0 1
law 22970
subst 22963 22964 193 22969 22971
intro 22972
gen 22973
mp 22957 22961 22974
mp 4 22953 22975"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 4
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 4 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n2) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ n1)) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((((Nat.succ n1) + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ n1)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((n1 + n4) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (n4 = 0)) → False)) → False) → ((n3 * (Nat.succ n1)) = (n2 * n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n2 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n2) = n6))))))))))) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ n1))) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((Nat.succ n1) + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ n1))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))) → ((((∃ n5 : Nat, ((n1 + n5) = n0)) → ((n1 + n4) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n1)) → (n4 = 0))) → ((n3 * (Nat.succ n1)) = (n2 * n4)))))))))) :=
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
