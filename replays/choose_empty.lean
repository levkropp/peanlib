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
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
= 10 10
imp 9 11
+ 4 2
= 13 0
imp 14 6
all 15
imp 16 6
v n4
v n3
+ 18 19
v n5
= 20 21
s 10
s 23
+ 24 2
* 23 4
s 26
= 25 27
imp 28 6
all 29
imp 30 6
* 2 27
+ 32 23
= 0 33
imp 34 6
all 35
imp 36 6
imp 37 6
imp 31 38
imp 39 6
v n10
= 3 41
imp 42 6
all 43
imp 44 6
s 4
+ 46 2
* 1 19
s 48
= 47 49
imp 50 6
all 51
imp 52 6
* 2 49
+ 54 4
= 18 55
imp 56 6
all 57
imp 58 6
imp 59 6
imp 53 60
imp 61 6
* 1 4
s 63
+ 64 2
s 1
* 66 19
s 67
= 65 68
imp 69 6
all 70
imp 71 6
* 2 68
+ 73 63
= 18 74
imp 75 6
all 76
imp 77 6
imp 78 6
imp 72 79
imp 80 6
imp 62 81
imp 45 82
all 83
all 84
s 21
+ 86 2
v n8
s 88
* 89 4
s 90
= 87 91
imp 92 6
all 93
imp 94 6
* 2 91
+ 96 21
= 0 97
imp 98 6
all 99
imp 100 6
imp 101 6
imp 95 102
imp 103 6
imp 104 6
imp 85 105
imp 106 6
imp 107 6
imp 40 108
imp 109 6
imp 110 6
all 111
imp 112 6
imp 113 6
all 114
imp 115 6
v n9
= 3 117
imp 118 6
all 119
imp 120 6
imp 121 82
all 122
all 123
s 18
+ 125 2
v n7
s 127
* 128 4
s 129
= 126 130
imp 131 6
all 132
imp 133 6
* 2 130
+ 135 18
= 0 136
imp 137 6
all 138
imp 139 6
imp 140 6
imp 134 141
imp 142 6
imp 143 6
imp 124 144
imp 145 6
imp 146 6
imp 40 147
imp 148 6
imp 149 6
all 150
imp 151 6
imp 152 6
all 153
imp 154 6
= 3 88
imp 156 6
all 157
imp 158 6
imp 159 82
all 160
all 161
s 19
+ 163 2
v n6
s 165
* 166 4
s 167
= 164 168
imp 169 6
all 170
imp 171 6
* 2 168
+ 173 19
= 0 174
imp 175 6
all 176
imp 177 6
imp 178 6
imp 172 179
imp 180 6
imp 181 6
imp 162 182
imp 183 6
imp 184 6
imp 40 185
imp 186 6
imp 187 6
all 188
imp 189 6
imp 190 6
all 191
imp 192 6
* 4 2
* 194 10
= 195 0
imp 196 6
imp 193 197
imp 198 6
imp 199 6
imp 155 200
imp 201 6
imp 202 6
imp 116 203
imp 204 6
imp 205 6
imp 22 206
imp 207 6
imp 208 6
all 209
imp 210 6
imp 211 6
all 212
imp 213 6
imp 214 6
all 215
imp 216 6
imp 217 6
all 218
imp 219 6
imp 17 220
imp 221 6
imp 12 222
imp 223 6
imp 9 224
all 225
all 226"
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
v n3
+ 88 1
= 89 17
bot
imp 90 91
all 92
imp 93 91
= 25 5
imp 95 91
all 96
imp 97 91
= 89 5
imp 99 91
all 100
imp 101 91
imp 98 102
imp 94 103
all 104
all 105
all 106
= 7 5
imp 108 91
all 109
imp 110 91
imp 111 91
all 112
= 8 17
imp 114 91
all 115
imp 116 91
v n4
+ 118 88
v n5
= 119 120
s 51
+ 122 1
* 51 5
s 124
= 123 125
imp 126 91
all 127
imp 128 91
* 1 125
+ 130 51
= 17 131
imp 132 91
all 133
imp 134 91
imp 135 91
imp 129 136
imp 137 91
s 17
+ 139 1
v n10
= 140 141
imp 142 91
all 143
imp 144 91
* 139 88
s 146
= 7 147
imp 148 91
all 149
imp 150 91
* 1 147
+ 152 5
= 118 153
imp 154 91
all 155
imp 156 91
imp 157 91
imp 151 158
imp 159 91
* 139 5
s 161
+ 162 1
s 139
* 164 88
s 165
= 163 166
imp 167 91
all 168
imp 169 91
* 1 166
+ 171 161
= 118 172
imp 173 91
all 174
imp 175 91
imp 176 91
imp 170 177
imp 178 91
imp 160 179
imp 145 180
all 181
all 182
s 120
+ 184 1
v n8
s 186
* 187 5
s 188
= 185 189
imp 190 91
all 191
imp 192 91
* 1 189
+ 194 120
= 17 195
imp 196 91
all 197
imp 198 91
imp 199 91
imp 193 200
imp 201 91
imp 202 91
imp 183 203
imp 204 91
imp 205 91
imp 138 206
imp 207 91
imp 208 91
all 209
imp 210 91
imp 211 91
all 212
imp 213 91
v n9
= 140 215
imp 216 91
all 217
imp 218 91
imp 219 180
all 220
all 221
s 118
+ 223 1
v n7
s 225
* 226 5
s 227
= 224 228
imp 229 91
all 230
imp 231 91
* 1 228
+ 233 118
= 17 234
imp 235 91
all 236
imp 237 91
imp 238 91
imp 232 239
imp 240 91
imp 241 91
imp 222 242
imp 243 91
imp 244 91
imp 138 245
imp 246 91
imp 247 91
all 248
imp 249 91
imp 250 91
all 251
imp 252 91
= 140 186
imp 254 91
all 255
imp 256 91
imp 257 180
all 258
all 259
s 88
+ 261 1
v n6
s 263
* 264 5
s 265
= 262 266
imp 267 91
all 268
imp 269 91
* 1 266
+ 271 88
= 17 272
imp 273 91
all 274
imp 275 91
imp 276 91
imp 270 277
imp 278 91
imp 279 91
imp 260 280
imp 281 91
imp 282 91
imp 138 283
imp 284 91
imp 285 91
all 286
imp 287 91
imp 288 91
all 289
imp 290 91
* 59 0
= 292 17
imp 293 91
imp 291 294
imp 295 91
imp 296 91
imp 253 297
imp 298 91
imp 299 91
imp 214 300
imp 301 91
imp 302 91
imp 121 303
imp 304 91
imp 305 91
all 306
imp 307 91
imp 308 91
all 309
imp 310 91
imp 311 91
all 312
imp 313 91
imp 314 91
all 315
imp 316 91
imp 117 317
= 140 5
imp 319 91
all 320
imp 321 91
= 0 0
imp 322 323
hyp
refl 0
law 326
intro 327
mp 324 325 328
= 140 17
imp 330 91
all 331
imp 332 91
spec 112 5 325
= 262 17
imp 335 91
all 336
imp 337 91
= 262 5
imp 339 91
all 340
imp 341 91
imp 98 342
imp 338 343
= 224 17
imp 345 91
all 346
imp 347 91
= 224 5
imp 349 91
all 350
imp 351 91
imp 98 352
imp 348 353
all 354
spec 106 6 325
spec 355 1 356
spec 344 5 357
mp 322 358 325
mp 117 359 325
mp 333 334 360
intro 361
dne 362
intro 363
mp 318 329 364
intro 365
intro 366
gen 367
gen 368
intro 369
s 1
= 371 0
nz 1
law 373
+ 5 371
+ 5 0
= 375 376
+ 1 6
+ 1 0
= 378 379
= 6 0
imp 380 381
+ 1 139
= 383 13
= 139 5
imp 384 385
all 386
spec 46 371 325
spec 387 0 388
spec 382 5 389
+ 17 6
= 391 1
+ 139 5
= 393 1
+ 17 0
= 1 395
add0 5
law 397
refl 376
law 399
subst 396 376 5 398 400
subst 394 5 376 401 325
+ 51 13
= 1 393
+ 51 5
+ 405 1
+ 51 17
+ 407 5
= 408 1
+ 51 8
+ 51 18
+ 51 1
= 411 412
= 25 42
spec 15 5 325
spec 414 1 415
refl 410
law 417
subst 413 8 13 416 418
+ 407 1
+ 51 25
= 420 421
= 406 410
all 423
spec 23 51 325
spec 424 5 425
spec 422 1 426
subst 409 410 403 419 427
= 393 13
= 139 1
+ 5 51
spec 414 51 415
+ 17 51
= 1 433
= 433 1
s 376
s 395
= 437 371
refl 436
law 439
subst 438 376 5 398 440
addS 5 0
law 442
subst 435 436 6 441 443
refl 431
law 445
subst 434 431 6 444 446
subst 430 431 405 432 447
refl 7
law 449
subst 429 6 405 448 450
subst 394 406 403 428 451
subst 404 7 403 452 450
+ 5 412
+ 17 405
= 455 1
+ 17 412
= 457 421
+ 88 8
+ 5 89
= 459 460
all 461
spec 34 5 325
spec 462 51 463
spec 458 1 464
subst 456 410 403 419 465
= 391 25
= 6 1
+ 1 51
spec 15 1 325
spec 14 51 470
= 1 431
= 431 1
s 379
= 436 371
add0 1
law 476
refl 474
law 478
subst 475 379 1 477 479
addS 1 0
law 481
subst 473 474 371 480 482
refl 469
law 484
subst 472 469 371 483 485
subst 468 469 412 471 486
refl 375
law 488
subst 467 371 412 487 489
subst 392 454 403 466 490
subst 392 403 7 453 491
subst 392 7 376 402 492
mp 377 390 493
mp 372 374 494
mp 91 325 495
intro 496
gen 497
mp 110 325 498
intro 499
dne 500
intro 501
gen 502
mp 113 370 503
intro 504
+ 118 1
= 506 17
imp 507 91
all 508
imp 509 91
+ 120 1
= 511 88
imp 512 91
all 513
imp 514 91
+ 118 8
= 516 17
spec 513 8 325
+ 120 18
= 519 1
= 1 88
+ 118 5
= 1 522
refl 89
law 524
subst 523 89 17 325 525
refl 17
law 527
subst 521 17 89 526 528
= 519 13
= 1 118
+ 120 17
= 1 532
refl 522
law 534
subst 533 522 88 325 535
refl 88
law 537
subst 531 88 522 536 538
+ 5 118
+ 1 540
+ 522 1
+ 532 5
= 1 543
= 543 1
+ 540 1
+ 17 120
+ 547 5
= 548 1
+ 1 118
+ 5 550
spec 462 1 463
spec 32 118 552
+ 5 506
+ 120 5
+ 17 555
= 556 25
+ 1 120
= 511 558
spec 15 118 325
spec 559 1 560
refl 554
law 562
subst 557 506 550 561 563
+ 547 1
+ 17 511
= 565 566
+ 88 5
+ 568 1
= 569 459
all 570
spec 23 5 325
spec 571 118 572
spec 567 1 573
subst 549 554 551 564 574
subst 549 551 541 553 575
= 543 13
spec 559 5 560
refl 542
law 579
subst 577 522 540 578 580
subst 545 546 541 576 581
subst 544 542 541 582 580
+ 118 13
+ 5 17
+ 120 585
= 586 1
+ 1 522
+ 5 532
= 589 8
refl 588
law 591
subst 590 522 540 578 592
+ 120 8
+ 5 511
= 594 595
+ 263 8
+ 263 1
+ 5 598
= 597 599
all 600
spec 34 118 325
spec 601 1 602
spec 596 5 603
subst 587 588 541 593 604
= 519 511
refl 516
law 607
subst 606 8 13 416 608
subst 520 584 541 605 609
subst 520 541 542 583 610
subst 530 522 88 539 611
subst 520 89 17 529 612
mp 517 518 613
intro 614
mp 515 325 615
intro 616
gen 617
mp 93 325 618
intro 619
dne 620
mp 510 325 621
intro 622
gen 623
mp 93 325 624
intro 625
dne 626
intro 627
intro 628
gen 629
gen 630
gen 631
mp 107 505 632
intro 633
* 69 371
* 5 371
* 17 636
= 635 637
imp 84 638
all 639
* 1 0
* 5 641
= 292 642
ind 84
* 69 0
= 645 1
= 0 1
* 5 0
* 17 0
= 649 70
= 1 648
mul0 1
law 652
refl 641
law 654
subst 651 641 0 653 655
refl 648
law 657
subst 650 0 641 656 658
= 1 649
mul0 5
law 661
subst 660 648 0 662 658
subst 647 648 642 659 663
mul0 59
law 665
subst 646 0 642 664 666
mp 643 644 667
* 88 17
* 669 6
= 670 1
+ 82 69
* 669 5
+ 673 669
= 674 1
+ 83 69
* 88 69
+ 677 669
= 678 1
+ 59 5
* 17 680
+ 69 17
* 88 682
* 88 1
= 683 684
* 17 6
= 1 686
mulS 5 1
law 688
refl 636
law 690
subst 687 636 680 689 691
refl 681
law 693
subst 685 680 636 692 694
= 1 683
+ 69 1
* 88 697
+ 677 684
= 698 699
* 118 8
* 118 5
* 118 1
+ 702 703
= 701 704
all 705
spec 74 17 325
spec 706 59 707
spec 700 5 708
subst 696 681 676 709 694
subst 679 681 637 695 710
+ 1 669
= 674 712
refl 672
law 714
subst 713 82 83 325 715
subst 675 676 637 711 716
mulS 69 1
law 718
subst 671 672 637 717 719
intro 720
gen 721
mp 640 668 722
gen 723
gen 724
mp 87 634 725
intro 726
+ 88 17
* 728 5
= 729 1
* 1 18
* 5 728
= 732 1
* 1 17
+ 734 64
* 5 88
* 5 17
+ 736 737
= 738 1
+ 70 64
* 88 5
+ 741 737
+ 741 1
= 742 743
spec 66 1 325
spec 65 5 745
refl 740
law 747
subst 744 64 59 746 748
+ 1 737
= 738 750
spec 65 17 745
refl 735
law 753
subst 751 734 70 752 754
subst 739 740 77 749 755
* 5 89
+ 736 59
= 757 758
spec 74 1 325
spec 73 17 760
spec 759 5 761
subst 733 735 77 756 762
* 728 1
* 1 728
= 764 765
spec 66 18 325
spec 766 1 767
subst 730 731 77 763 768
gen 769
gen 770
gen 771
mp 81 727 772
intro 773
* 17 375
* 17 371
+ 69 776
= 775 777
imp 72 778
all 779
* 5 379
+ 59 648
= 781 782
ind 72
* 17 376
= 785 1
= 69 1
+ 59 0
+ 69 0
= 789 697
refl 788
law 791
subst 790 0 648 663 792
= 1 789
add0 59
law 795
subst 794 788 59 796 792
subst 787 788 782 793 797
= 785 70
refl 781
law 800
subst 799 379 1 477 801
subst 786 59 782 798 802
mp 783 784 803
* 88 391
= 805 1
* 17 9
s 18
* 88 808
= 809 1
+ 68 17
* 88 18
+ 812 88
= 813 1
+ 71 17
+ 669 741
+ 816 88
= 817 1
+ 70 17
+ 69 819
+ 741 88
+ 669 821
+ 669 1
= 822 823
* 88 6
= 1 825
mulS 17 1
law 827
refl 776
law 829
subst 826 776 819 828 830
refl 820
law 832
subst 824 819 776 831 833
+ 816 1
+ 669 743
= 835 836
* 118 88
+ 838 5
+ 839 1
+ 838 8
= 840 841
all 842
spec 23 69 325
spec 843 70 844
spec 837 17 845
subst 818 820 777 834 846
+ 1 88
= 813 848
refl 811
law 850
subst 849 68 71 325 851
subst 814 815 777 847 852
mulS 17 8
law 854
subst 810 811 777 853 855
= 805 684
addS 5 1
law 858
refl 775
law 860
subst 857 375 9 859 861
subst 806 807 777 856 862
intro 863
gen 864
mp 780 804 865
gen 866
gen 867
mp 75 774 868
intro 869
* 371 5
= 636 871
imp 65 872
all 873
= 641 48
ind 65
= 648 1
* 0 5
= 1 878
spec 49 1 325
refl 48
law 881
subst 879 48 0 880 882
subst 877 0 48 883 653
mp 875 876 884
= 686 1
= 682 1
+ 64 5
* 6 17
= 1 889
spec 62 1 325
spec 61 5 891
refl 871
law 893
subst 890 871 888 892 894
= 682 42
refl 680
law 897
subst 896 59 64 325 898
subst 887 888 871 895 899
subst 886 680 871 900 689
intro 901
gen 902
mp 874 885 903
gen 904
mp 67 870 905
intro 906
* 6 371
+ 636 371
= 908 909
imp 61 910
all 911
* 371 0
+ 641 0
= 913 914
ind 61
* 6 0
= 917 1
+ 648 0
= 1 919
add0 641
law 921
refl 914
law 923
subst 920 914 641 922 924
subst 647 641 914 925 656
mul0 371
law 927
subst 918 0 914 926 928
mp 915 916 929
* 139 6
= 931 1
+ 58 6
+ 161 139
= 934 1
+ 60 6
+ 69 5
+ 937 139
= 938 1
+ 60 5
s 940
+ 937 17
s 942
= 943 1
+ 680 1
s 945
+ 682 5
s 947
= 948 1
+ 680 371
+ 682 6
= 951 378
refl 950
law 953
subst 952 680 636 692 954
= 1 951
addS 680 1
law 957
subst 956 950 946 958 954
subst 949 950 909 955 959
= 943 371
+ 937 1
+ 697 5
= 962 963
+ 669 5
+ 965 1
+ 823 5
= 966 967
all 968
spec 29 59 325
spec 969 1 970
spec 964 5 971
refl 941
law 973
subst 961 940 945 972 974
subst 944 946 909 960 975
addS 60 5
law 977
subst 939 941 909 976 978
= 934 383
refl 933
law 981
subst 980 58 60 325 982
subst 935 936 909 979 983
mulS 6 1
law 985
subst 932 933 909 984 986
intro 987
gen 988
mp 912 930 989
gen 990
mp 63 907 991
intro 992
* 51 371
= 994 371
imp 56 995
all 996
* 51 0
= 998 0
ind 56
mul0 51
law 1001
mp 999 1000 1002
* 51 6
= 1004 1
+ 55 51
+ 124 51
= 1007 1
+ 55 0
s 1009
+ 124 0
s 1011
= 1012 1
s 55
= 125 371
refl 1014
law 1016
subst 1015 55 1 325 1017
= 1012 371
add0 55
law 1020
refl 1010
law 1022
subst 1019 1009 55 1021 1023
subst 1013 1014 371 1018 1024
addS 55 0
law 1026
subst 1008 1010 371 1025 1027
mulS 51 1
law 1029
subst 1005 1006 371 1028 1030
intro 1031
gen 1032
mp 997 1003 1033
mp 57 993 1034
intro 1035
* 5 51
= 1037 1
+ 641 1
+ 648 5
= 1040 1
spec 3 1 325
= 1040 13
refl 1039
law 1044
subst 1043 641 0 653 1045
subst 1041 2 1 1042 1046
mulS 1 0
law 1048
subst 1038 1039 1 1047 1049
gen 1050
mp 54 1036 1051
intro 1052
* 0 371
= 1054 0
imp 49 1055
all 1056
* 0 0
= 1058 0
ind 49
mul0 0
law 1061
mp 1059 1060 1062
* 0 6
= 1064 1
+ 48 0
+ 878 0
= 1067 1
add0 48
law 1069
subst 1068 48 0 325 1070
mulS 0 1
law 1072
subst 1065 1066 0 1071 1073
intro 1074
gen 1075
mp 1057 1063 1076
mp 50 1053 1077
intro 1078
= 89 25
= 88 17
imp 1080 1081
= 506 8
= 118 5
imp 1083 1084
all 1085
spec 40 17 325
spec 1086 5 1087
spec 1082 1 1088
= 568 1
+ 5 88
= 1091 1
spec 14 5 470
subst 1092 13 8 1093 325
= 89 848
spec 15 17 325
spec 1095 1 1096
subst 1090 42 8 1094 1097
mp 36 1089 1098
intro 1099
gen 1100
gen 1101
gen 1102
mp 47 1079 1103
intro 1104
+ 17 371
= 1106 375
imp 1107 37
imp 38 1108
all 1109
= 376 379
= 5 1
imp 1111 1112
ind 38
= 17 1
= 395 1
subst 1116 379 1 477 325
subst 1115 376 1 1117 401
intro 1118
mp 1113 1114 1119
s 25
= 1121 9
inj 25 8
law 1123
s 568
= 1125 1
+ 88 6
= 1127 1
subst 1128 375 9 859 325
= 1 1127
addS 17 1
law 1131
refl 1106
law 1133
subst 1130 1106 1121 1132 1134
subst 1126 1106 9 1129 1135
mp 1122 1124 1136
mp 36 325 1137
intro 1138
intro 1139
gen 1140
mp 1110 1120 1141
gen 1142
gen 1143
mp 41 1105 1144
intro 1145
+ 88 18
= 1147 1
+ 728 5
= 1149 1
+ 585 1
+ 17 88
+ 1152 1
+ 17 89
= 1153 1154
spec 571 17 572
spec 1155 1 1156
= 1149 13
spec 1095 5 1096
refl 19
law 1160
subst 1158 18 585 1159 1161
subst 1150 1151 31 1157 1162
= 1 1149
+ 728 1
+ 88 25
= 1165 1166
= 542 516
all 1168
spec 23 17 325
spec 1169 5 1170
spec 1167 1 1171
subst 1164 19 20 1172 1161
subst 1148 19 31 1163 1173
gen 1174
gen 1175
gen 1176
mp 35 1146 1177
intro 1178
+ 17 13
+ 568 17
= 1 1181
spec 1169 1 1170
spec 570 5 1183
refl 26
law 1185
subst 1182 26 1180 1184 1186
= 1147 89
refl 20
law 1189
subst 1188 8 13 416 1190
subst 1148 1180 26 1187 1191
subst 1150 20 26 1192 1172
gen 1193
gen 1194
gen 1195
mp 30 1179 1196
intro 1197
+ 18 371
+ 17 375
= 1199 1200
imp 21 1201
all 1202
+ 8 0
+ 5 379
= 1204 1205
ind 21
+ 18 0
= 1208 1
= 18 25
= 1 376
refl 379
law 1212
subst 1211 379 1 477 1213
refl 8
law 1215
subst 1210 1 379 1214 1216
add0 8
law 1218
subst 1209 8 1205 1217 1219
mp 1206 1207 1220
+ 728 6
= 1222 1
s 19
s 1149
= 1225 1
s 20
s 1147
= 1228 1
+ 17 9
+ 88 808
= 1231 89
= 1 391
subst 1233 375 9 859 489
refl 1230
law 1235
subst 1232 9 375 1234 1236
= 1 1231
addS 17 8
law 1239
subst 1238 1230 1227 1240 1236
subst 1229 1230 1200 1237 1241
= 1225 371
refl 1224
law 1244
subst 1243 19 20 325 1245
subst 1226 1227 1200 1242 1246
addS 18 1
law 1248
subst 1223 1224 1200 1247 1249
intro 1250
gen 1251
mp 1203 1221 1252
gen 1253
gen 1254
mp 24 1198 1255
intro 1256
+ 371 5
= 375 1258
imp 14 1259
all 1260
= 379 2
ind 14
= 376 1
+ 0 5
= 1 1265
refl 2
law 1267
subst 1266 2 1 1042 1268
subst 1264 1 2 1269 477
mp 1262 1263 1270
= 808 1
s 13
+ 6 17
= 1 1274
spec 11 1 325
spec 10 5 1276
refl 1258
law 1278
subst 1275 1258 1273 1277 1279
= 808 371
refl 9
law 1282
subst 1281 8 13 325 1283
subst 1272 1273 1258 1280 1284
subst 392 9 1258 1285 859
intro 1286
gen 1287
mp 1261 1271 1288
gen 1289
mp 16 1257 1290
intro 1291
+ 6 371
s 375
= 1293 1294
imp 10 1295
all 1296
+ 371 0
= 1298 474
ind 10
+ 6 0
= 1301 1
= 6 371
refl 371
law 1304
subst 1303 1 379 1214 1305
add0 371
law 1307
subst 1302 371 474 1306 1308
mp 1299 1300 1309
+ 139 6
= 1311 1
s 7
s 393
= 1314 1
s 9
s 808
= 1317 371
refl 1316
law 1319
subst 1318 9 375 1234 1320
= 1314 371
refl 1313
law 1323
subst 1322 7 9 325 1324
subst 1315 1316 1294 1321 1325
addS 6 1
law 1327
subst 1312 1313 1294 1326 1328
intro 1329
gen 1330
mp 1297 1310 1331
gen 1332
mp 12 1292 1333
intro 1334
+ 0 371
= 1336 371
imp 3 1337
all 1338
+ 0 0
= 1340 0
ind 3
add0 0
law 1343
mp 1341 1342 1344
+ 0 6
= 1346 1
s 2
s 1265
= 1349 371
refl 1348
law 1351
subst 1350 2 1 325 1352
addS 0 1
law 1354
subst 1347 1348 371 1353 1355
intro 1356
gen 1357
mp 1339 1345 1358
mp 4 1335 1359"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (0 = 0)) → ((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((n1 + n2) = n0) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n4 * n5) * 0) = n3) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (0 = 0)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((n1 + n2) = n0) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ (((n4 * n5) * 0) = n3)))))))))))))) :=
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
