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
s 0
v n0
+ 1 2
z
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 4
= 10 4
imp 9 11
+ 4 2
= 13 0
imp 14 6
all 15
imp 16 6
v n3
+ 4 18
v n4
= 19 20
s 10
+ 22 2
* 10 0
s 24
= 23 25
imp 26 6
all 27
imp 28 6
v n2
* 2 25
+ 31 10
= 30 32
imp 33 6
all 34
imp 35 6
imp 36 6
imp 29 37
imp 38 6
s 30
+ 40 2
v n9
= 41 42
imp 43 6
all 44
imp 45 6
* 40 18
s 47
= 3 48
imp 49 6
all 50
imp 51 6
* 2 48
+ 53 0
= 20 54
imp 55 6
all 56
imp 57 6
imp 58 6
imp 52 59
imp 60 6
* 40 0
s 62
+ 63 2
s 40
* 65 18
s 66
= 64 67
imp 68 6
all 69
imp 70 6
* 2 67
+ 72 62
= 20 73
imp 74 6
all 75
imp 76 6
imp 77 6
imp 71 78
imp 79 6
imp 61 80
imp 46 81
all 82
all 83
v n5
s 85
+ 86 2
v n7
s 88
* 89 0
s 90
= 87 91
imp 92 6
all 93
imp 94 6
* 2 91
+ 96 85
= 30 97
imp 98 6
all 99
imp 100 6
imp 101 6
imp 95 102
imp 103 6
imp 104 6
imp 84 105
imp 106 6
imp 107 6
imp 39 108
imp 109 6
imp 110 6
all 111
imp 112 6
imp 113 6
all 114
imp 115 6
= 41 4
imp 117 6
all 118
imp 119 6
imp 120 81
all 121
all 122
s 20
+ 124 2
= 125 25
imp 126 6
all 127
imp 128 6
+ 31 20
= 30 130
imp 131 6
all 132
imp 133 6
imp 134 6
imp 129 135
imp 136 6
imp 137 6
imp 123 138
imp 139 6
imp 140 6
imp 39 141
imp 142 6
imp 143 6
all 144
imp 145 6
imp 146 6
all 147
imp 148 6
v n8
= 41 150
imp 151 6
all 152
imp 153 6
imp 154 81
all 155
all 156
s 18
+ 158 2
v n6
s 160
* 161 0
s 162
= 159 163
imp 164 6
all 165
imp 166 6
* 2 163
+ 168 18
= 30 169
imp 170 6
all 171
imp 172 6
imp 173 6
imp 167 174
imp 175 6
imp 176 6
imp 157 177
imp 178 6
imp 179 6
imp 39 180
imp 181 6
imp 182 6
all 183
imp 184 6
imp 185 6
all 186
imp 187 6
* 0 2
* 189 10
= 190 30
imp 191 6
imp 188 192
imp 193 6
imp 194 6
imp 149 195
imp 196 6
imp 197 6
imp 116 198
imp 199 6
imp 200 6
imp 21 201
imp 202 6
imp 203 6
all 204
imp 205 6
imp 206 6
all 207
imp 208 6
imp 209 6
all 210
imp 211 6
imp 212 6
all 213
imp 214 6
imp 17 215
imp 216 6
imp 12 217
imp 218 6
all 219"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
* 168 5
s 252
+ 253 1
s 168
* 255 112
s 256
= 254 257
imp 258 89
all 259
imp 260 89
* 1 257
+ 262 252
= 127 263
imp 264 89
all 265
imp 266 89
imp 267 89
imp 261 268
imp 269 89
imp 251 270
imp 236 271
all 272
all 273
imp 232 89
imp 274 275
imp 276 89
imp 277 89
imp 232 278
imp 279 89
imp 280 89
all 281
imp 282 89
imp 283 89
all 284
imp 285 89
+ 51 1
= 287 6
imp 288 89
all 289
imp 290 89
all 291
= 287 17
imp 293 89
all 294
imp 295 89
= 287 5
imp 297 89
all 298
imp 299 89
= 287 69
imp 301 89
all 302
imp 303 89
imp 300 304
imp 296 305
all 306
all 307
* 112 1
= 309 17
imp 310 89
all 311
imp 312 89
= 309 69
imp 314 89
all 315
imp 316 89
imp 313 317
all 318
all 319
all 320
imp 173 108
all 322
all 323
= 25 69
imp 325 89
all 326
imp 327 89
imp 300 328
all 329
all 330
= 8 112
imp 332 89
all 333
imp 334 89
= 59 17
imp 336 89
all 337
imp 338 89
imp 335 339
imp 300 340
all 341
imp 121 89
imp 342 343
imp 344 89
imp 345 89
imp 300 346
imp 347 89
imp 348 89
all 349
imp 350 89
all 351
all 352
s 112
= 7 354
imp 355 89
all 356
imp 357 89
* 354 1
+ 359 5
= 360 17
imp 361 89
all 362
imp 363 89
imp 364 89
imp 358 365
imp 366 89
imp 367 89
all 368
imp 369 89
all 370
all 371
* 238 1
+ 373 5
= 374 127
imp 375 89
all 376
imp 377 89
imp 378 89
imp 242 379
imp 380 89
imp 381 251
all 382
all 383
all 384
all 385
imp 251 89
all 387
imp 388 89
all 389
all 390
all 391
imp 300 197
all 393
* 5 5
* 5 395
s 396
= 58 397
imp 398 89
all 399
imp 400 89
imp 300 401
all 402
* 112 17
* 404 59
* 148 70
= 405 406
all 407
all 408
all 409
all 410
= 287 127
imp 412 89
all 413
imp 414 89
= 8 127
imp 416 89
all 417
imp 418 89
v n5
= 59 420
imp 421 89
all 422
imp 423 89
imp 419 424
imp 300 425
all 426
= 25 112
imp 428 89
all 429
imp 430 89
= 7 17
imp 432 89
all 433
imp 434 89
* 168 420
s 436
* 437 5
* 354 420
s 439
* 440 1
s 441
= 438 442
imp 443 89
all 444
imp 445 89
imp 446 89
all 447
imp 448 89
imp 435 449
imp 431 450
imp 427 451
imp 415 452
all 453
all 454
all 455
all 456
s 70
* 5 458
+ 459 1
* 17 460
s 461
s 69
* 463 458
= 462 464
all 465
all 466
all 467
= 59 112
imp 469 89
all 470
imp 471 89
imp 204 472
imp 300 473
all 474
= 7 112
imp 476 89
all 477
imp 478 89
* 6 127
s 480
* 481 1
* 354 127
s 483
* 484 17
s 485
= 482 486
imp 487 89
all 488
imp 489 89
imp 479 490
all 491
imp 492 89
all 493
imp 494 89
imp 475 495
imp 296 496
all 497
all 498
s 359
+ 404 5
* 500 501
+ 17 502
* 1 501
+ 504 17
* 505 354
+ 506 5
= 503 507
all 508
all 509
all 510
all 511
= 169 484
imp 513 89
all 514
imp 515 89
* 1 484
+ 517 17
= 420 518
imp 519 89
all 520
imp 521 89
imp 522 89
imp 516 523
imp 524 89
* 484 1
= 526 5
imp 527 89
all 528
imp 529 89
+ 420 5
= 531 518
imp 532 89
all 533
imp 534 89
imp 535 89
imp 516 536
imp 537 89
imp 530 538
imp 525 539
all 540
all 541
all 542
all 543
all 544
= 287 112
imp 546 89
all 547
imp 548 89
= 59 127
imp 550 89
all 551
imp 552 89
imp 335 553
imp 300 554
all 555
= 5 518
imp 557 89
all 558
imp 559 89
imp 560 89
imp 516 561
imp 562 89
= 169 420
imp 564 89
all 565
imp 566 89
v n6
* 168 568
s 569
= 7 570
imp 571 89
all 572
imp 573 89
v n7
* 1 570
+ 576 5
= 575 577
imp 578 89
all 579
imp 580 89
imp 581 89
imp 574 582
imp 583 89
= 112 577
imp 585 89
all 586
imp 587 89
imp 588 89
imp 574 589
imp 590 89
imp 584 591
imp 567 592
all 593
all 594
imp 595 89
imp 563 596
imp 597 89
imp 598 89
all 599
imp 600 89
imp 335 601
imp 556 602
imp 549 603
all 604
all 605
all 606
all 607
imp 251 419
all 609
all 610
all 611
all 612
imp 200 435
all 614
all 615
s 127
+ 617 1
s 420
= 618 619
imp 620 89
all 621
imp 622 89
* 617 5
+ 624 112
= 625 420
* 617 1
+ 627 17
= 628 420
imp 629 204
imp 626 630
imp 623 631
all 632
all 633
all 634
all 635
all 636
all 637
= 169 354
imp 639 89
all 640
imp 641 89
+ 359 17
= 643 127
imp 644 89
all 645
imp 646 89
imp 647 89
imp 642 648
imp 649 89
= 360 127
imp 651 89
all 652
imp 653 89
imp 654 89
imp 358 655
imp 656 89
imp 657 104
imp 650 658
all 659
all 660
all 661
all 662
imp 251 381
all 664
all 665
all 666
all 667
= 7 484
imp 669 89
all 670
imp 671 89
+ 517 5
= 420 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 672 678
imp 679 89
imp 680 104
imp 525 681
all 682
all 683
all 684
all 685
all 686
= 128 5
imp 688 89
all 689
imp 690 89
* 168 127
s 692
= 7 693
imp 694 89
all 695
imp 696 89
* 1 693
+ 698 5
= 112 699
imp 700 89
all 701
imp 702 89
imp 703 89
imp 697 704
imp 705 89
imp 584 706
imp 567 707
all 708
all 709
imp 710 89
all 711
imp 712 89
imp 691 713
imp 342 714
imp 300 715
all 716
all 717
all 718
all 719
+ 354 1
s 624
= 721 722
imp 723 89
all 724
imp 725 89
* 1 722
+ 727 112
= 17 728
imp 729 89
all 730
imp 731 89
imp 732 89
imp 726 733
imp 734 89
= 169 568
imp 736 89
all 737
imp 738 89
* 168 575
s 740
= 7 741
imp 742 89
all 743
imp 744 89
v n8
* 1 741
+ 747 5
= 746 748
imp 749 89
all 750
imp 751 89
imp 752 89
imp 745 753
imp 754 89
imp 755 251
imp 739 756
all 757
all 758
imp 759 89
imp 735 760
imp 761 89
imp 762 89
all 763
imp 764 89
imp 765 89
all 766
imp 767 89
all 768
all 769
all 770
all 771
* 168 746
s 773
= 7 774
imp 775 89
all 776
imp 777 89
v n9
* 1 774
+ 780 5
= 779 781
imp 782 89
all 783
imp 784 89
imp 785 89
imp 778 786
imp 787 89
imp 788 584
imp 567 789
all 790
all 791
= 169 112
imp 793 89
all 794
imp 795 89
= 420 699
imp 797 89
all 798
imp 799 89
imp 800 89
imp 697 801
imp 802 89
imp 803 584
imp 796 804
imp 792 805
all 806
all 807
all 808
all 809
all 810
all 811
all 812
imp 739 271
all 814
all 815
imp 735 89
imp 816 817
imp 818 89
imp 819 89
imp 232 820
imp 821 89
imp 822 89
all 823
imp 824 89
imp 825 89
all 826
imp 827 89
s 568
= 169 829
imp 830 89
all 831
imp 832 89
imp 833 271
all 834
all 835
* 617 112
s 837
+ 838 1
s 617
* 840 5
s 841
= 839 842
imp 843 89
all 844
imp 845 89
* 1 842
+ 847 837
= 17 848
imp 849 89
all 850
imp 851 89
imp 852 89
imp 846 853
imp 854 89
imp 855 89
imp 836 856
imp 857 89
imp 858 89
imp 232 859
imp 860 89
imp 861 89
all 862
imp 863 89
imp 864 89
all 865
imp 866 89
imp 828 867
all 868
all 869
imp 828 89
all 871
imp 872 89
all 873
+ 420 112
= 875 568
v n11
= 169 877
imp 878 89
all 879
imp 880 89
imp 881 271
all 882
all 883
+ 619 1
s 779
* 886 5
s 887
= 885 888
imp 889 89
all 890
imp 891 89
* 1 888
+ 893 420
= 17 894
imp 895 89
all 896
imp 897 89
imp 898 89
imp 892 899
imp 900 89
imp 901 89
imp 884 902
imp 903 89
imp 904 89
imp 232 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
v n10
= 169 914
imp 915 89
all 916
imp 917 89
imp 918 271
all 919
all 920
s 746
* 922 5
s 923
= 618 924
imp 925 89
all 926
imp 927 89
* 1 924
+ 929 127
= 17 930
imp 931 89
all 932
imp 933 89
imp 934 89
imp 928 935
imp 936 89
imp 937 89
imp 921 938
imp 939 89
imp 940 89
imp 232 941
imp 942 89
imp 943 89
all 944
imp 945 89
imp 946 89
all 947
imp 948 89
= 169 746
imp 950 89
all 951
imp 952 89
imp 953 271
all 954
all 955
* 829 5
s 957
= 721 958
imp 959 89
all 960
imp 961 89
* 1 958
+ 963 112
= 17 964
imp 965 89
all 966
imp 967 89
imp 968 89
imp 962 969
imp 970 89
imp 971 89
imp 956 972
imp 973 89
imp 974 89
imp 232 975
imp 976 89
imp 977 89
all 978
imp 979 89
imp 980 89
all 981
imp 982 89
* 59 127
= 984 17
s 575
+ 986 1
= 987 568
imp 988 89
all 989
imp 990 89
= 127 0
imp 991 992
+ 568 1
= 994 575
imp 995 89
all 996
imp 997 89
+ 779 112
= 999 914
v n15
= 169 1001
imp 1002 89
all 1003
imp 1004 89
imp 1005 271
all 1006
all 1007
v n13
s 1009
* 1010 5
s 1011
= 885 1012
imp 1013 89
all 1014
imp 1015 89
* 1 1012
+ 1017 420
= 17 1018
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 1016 1023
imp 1024 89
imp 1025 89
imp 1008 1026
imp 1027 89
imp 1028 89
imp 232 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
v n14
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 271
all 1043
all 1044
v n12
s 1046
* 1047 5
s 1048
= 618 1049
imp 1050 89
all 1051
imp 1052 89
* 1 1049
+ 1054 127
= 17 1055
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
imp 1053 1060
imp 1061 89
imp 1062 89
imp 1045 1063
imp 1064 89
imp 1065 89
imp 232 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
* 59 746
= 1075 17
imp 1076 89
imp 983 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 1037 1083
imp 1084 89
imp 1085 89
imp 1000 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
imp 998 1100
imp 1101 89
imp 993 1102
imp 1103 89
imp 985 1104
imp 983 1105
imp 949 1106
imp 913 1107
imp 876 1108
all 1109
all 1110
all 1111
all 1112
all 1113
all 1114
all 1115
hyp
spec 873 1 1117
= 51 0
imp 236 1119
= 2 17
imp 1121 89
all 1122
imp 1123 89
+ 0 112
= 1125 420
= 885 924
imp 1127 89
all 1128
imp 1129 89
+ 929 420
= 17 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
imp 1130 1136
imp 1137 89
imp 1138 89
imp 921 1139
imp 1140 89
imp 1141 89
imp 232 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
= 618 219
imp 1151 89
all 1152
imp 1153 89
+ 224 127
= 17 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
imp 1154 1160
imp 1161 89
imp 1162 89
imp 274 1163
imp 1164 89
imp 1165 89
imp 232 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
* 59 51
= 1175 17
imp 1176 89
imp 983 1177
imp 1178 89
imp 1179 89
imp 1174 1180
imp 1181 89
imp 1182 89
imp 1150 1183
imp 1184 89
imp 1185 89
imp 1126 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1124 1200
imp 1201 89
imp 1120 1202
imp 1203 89
* 55 51
= 1205 1
+ 0 5
= 1207 5
+ 0 17
= 1209 17
= 169 575
imp 1211 89
all 1212
imp 1213 89
imp 1214 271
all 1215
all 1216
* 619 5
s 1218
= 618 1219
imp 1220 89
all 1221
imp 1222 89
* 1 1219
+ 1224 127
= 17 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
imp 1223 1230
imp 1231 89
imp 1232 89
imp 1217 1233
imp 1234 89
imp 1235 89
imp 232 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
= 721 1219
imp 1245 89
all 1246
imp 1247 89
+ 1224 112
= 17 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1248 1254
imp 1255 89
imp 1256 89
imp 1217 1257
imp 1258 89
imp 1259 89
imp 232 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
= 1205 5
= 721 0
imp 1270 89
all 1271
imp 1272 89
imp 1273 1119
= 2 112
imp 1275 89
all 1276
imp 1277 89
= 1125 568
imp 913 1183
imp 1280 89
imp 1281 89
imp 1279 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
imp 1278 1296
imp 1297 89
imp 1274 1298
imp 1299 89
imp 1269 1300
imp 1268 1301
imp 286 1302
imp 1244 1303
imp 1210 1304
= 1125 112
= 885 958
imp 1307 89
all 1308
imp 1309 89
+ 963 420
= 17 1311
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
imp 1310 1316
imp 1317 89
imp 1318 89
imp 956 1319
imp 1320 89
imp 1321 89
imp 232 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
= 618 0
imp 1331 89
all 1332
imp 1333 89
imp 1334 1119
= 2 127
imp 1336 89
all 1337
imp 1338 89
= 1125 575
= 169 1046
imp 1341 89
all 1342
imp 1343 89
imp 1344 271
all 1345
all 1346
s 914
* 1348 5
s 1349
= 885 1350
imp 1351 89
all 1352
imp 1353 89
* 1 1350
+ 1355 420
= 17 1356
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 1354 1361
imp 1362 89
imp 1363 89
imp 1347 1364
imp 1365 89
imp 1366 89
imp 232 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 1183
imp 1376 89
imp 1377 89
imp 1340 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1339 1392
imp 1393 89
imp 1335 1394
imp 1395 89
imp 1176 1396
imp 983 1397
imp 1174 1398
imp 1330 1399
imp 1306 1400
all 1401
+ 0 127
= 1403 127
= 169 779
imp 1405 89
all 1406
imp 1407 89
imp 1408 271
all 1409
all 1410
* 986 5
s 1412
= 885 1413
imp 1414 89
all 1415
imp 1416 89
* 1 1413
+ 1418 420
= 17 1419
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
imp 1417 1424
imp 1425 89
imp 1426 89
imp 1411 1427
imp 1428 89
imp 1429 89
imp 232 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
= 721 1413
imp 1439 89
all 1440
imp 1441 89
+ 1418 112
= 17 1443
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
imp 1442 1448
imp 1449 89
imp 1450 89
imp 1411 1451
imp 1452 89
imp 1453 89
imp 232 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
= 885 0
imp 1463 89
all 1464
imp 1465 89
imp 1466 1119
= 2 420
imp 1468 89
all 1469
imp 1470 89
= 1125 746
= 169 1009
imp 1473 89
all 1474
imp 1475 89
imp 1476 271
all 1477
all 1478
s 877
* 1480 5
s 1481
= 885 1482
imp 1483 89
all 1484
imp 1485 89
* 1 1482
+ 1487 420
= 17 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
imp 1486 1493
imp 1494 89
imp 1495 89
imp 1479 1496
imp 1497 89
imp 1498 89
imp 232 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 1507 1183
imp 1508 89
imp 1509 89
imp 1472 1510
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
imp 1521 89
all 1522
imp 1523 89
imp 1471 1524
imp 1525 89
imp 1467 1526
imp 1527 89
imp 1176 1528
imp 1462 1529
imp 1174 1530
imp 1438 1531
imp 1404 1532
all 1533
all 1534
+ 829 1
= 1536 0
imp 1537 89
all 1538
imp 1539 89
imp 1540 1119
= 2 568
imp 1542 89
all 1543
imp 1544 89
= 1125 779
= 885 1049
imp 1547 89
all 1548
imp 1549 89
+ 1054 420
= 17 1551
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1550 1556
imp 1557 89
imp 1558 89
imp 1045 1559
imp 1560 89
imp 1561 89
imp 232 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1570 1183
imp 1571 89
imp 1572 89
imp 1546 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1545 1587
imp 1588 89
imp 1541 1589
imp 1590 89
imp 1176 1591
imp 983 1592
imp 1174 1593
imp 1150 1594
imp 1126 1595
all 1596
all 1597
all 1598
= 987 0
imp 1600 89
all 1601
imp 1602 89
imp 1603 992
= 2 575
imp 1605 89
all 1606
imp 1607 89
= 1125 914
imp 1174 1080
imp 1610 89
imp 1611 89
imp 1037 1612
imp 1613 89
imp 1614 89
imp 1609 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1608 1629
imp 1630 89
imp 1604 1631
imp 1632 89
imp 985 1633
imp 983 1634
imp 1174 1635
imp 913 1636
imp 1279 1637
all 1638
all 1639
all 1640
all 1641
= 875 575
+ 922 1
= 1644 568
imp 1645 89
all 1646
imp 1647 89
imp 1648 992
= 994 746
imp 1650 89
all 1651
imp 1652 89
= 999 877
v n16
= 169 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 271
all 1660
all 1661
s 1038
* 1663 5
s 1664
= 885 1665
imp 1666 89
all 1667
imp 1668 89
* 1 1665
+ 1670 420
= 17 1671
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 1669 1676
imp 1677 89
imp 1678 89
imp 1662 1679
imp 1680 89
imp 1681 89
imp 232 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 1083
imp 1691 89
imp 1692 89
imp 1654 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1653 1707
imp 1708 89
imp 1649 1709
imp 1710 89
imp 985 1711
imp 983 1712
imp 949 1713
imp 1375 1714
imp 1643 1715
all 1716
all 1717
all 1718
all 1719
all 1720
spec 1115 5 1117
spec 1721 0 1722
spec 1642 51 1723
spec 1599 5 1724
spec 1535 1 1725
spec 1402 51 1726
spec 1305 1 1727
spec 3 5 1117
mp 1208 1728 1729
mp 828 1730 1117
mp 286 1731 1117
mp 828 1732 1117
* 218 51
= 1734 1
spec 53 1 1117
= 1734 52
spec 56 1 1117
refl 1205
law 1739
subst 1737 55 1 1738 1740
subst 1735 52 1 1736 1741
mp 1206 1733 1742
mp 1204 1117 1743
intro 1744
gen 1745
mp 872 1118 1746
intro 1747
dne 1748
gen 1749
intro 1750
= 987 575
imp 1752 89
all 1753
imp 1754 89
spec 181 568 1117
= 1644 575
imp 1757 89
all 1758
imp 1759 89
+ 575 1
= 1761 5
imp 1762 89
all 1763
imp 1764 89
= 1644 5
imp 1766 89
all 1767
imp 1768 89
imp 1765 1769
imp 1760 1770
+ 886 1
= 1772 17
imp 1773 89
all 1774
imp 1775 89
= 1772 5
imp 1777 89
all 1778
imp 1779 89
imp 108 1780
imp 1776 1781
all 1782
spec 125 829 1117
spec 1783 420 1784
spec 1771 568 1785
mp 991 1786 1117
spec 996 112 1117
mp 876 1788 1117
intro 1789
mp 998 1787 1790
mp 1755 1756 1791
intro 1792
dne 1793
intro 1794
mp 993 1117 1795
+ 746 568
= 1797 779
= 618 1482
imp 1799 89
all 1800
imp 1801 89
+ 1487 127
= 17 1803
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
imp 1802 1808
imp 1809 89
imp 1810 89
imp 1479 1811
imp 1812 89
imp 1813 89
imp 232 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
= 721 888
imp 1823 89
all 1824
imp 1825 89
+ 893 112
= 17 1827
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
imp 1826 1832
imp 1833 89
imp 1834 89
imp 884 1835
imp 1836 89
imp 1837 89
imp 232 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
* 59 575
= 1847 17
imp 1848 89
imp 1846 1849
imp 1850 89
imp 1851 89
imp 1822 1852
imp 1853 89
imp 1854 89
imp 1570 1855
imp 1856 89
imp 1857 89
imp 1798 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
spec 1098 112 1117
+ 575 420
= 1871 746
= 987 1482
imp 1873 89
all 1874
imp 1875 89
+ 1487 575
= 17 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1876 1882
imp 1883 89
imp 1884 89
imp 1479 1885
imp 1886 89
imp 1887 89
imp 232 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
= 618 1350
imp 1897 89
all 1898
imp 1899 89
+ 1355 127
= 17 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1900 1906
imp 1907 89
imp 1908 89
imp 1347 1909
imp 1910 89
imp 1911 89
imp 232 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
= 721 924
imp 1921 89
all 1922
imp 1923 89
+ 929 112
= 17 1925
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
imp 1924 1930
imp 1931 89
imp 1932 89
imp 921 1933
imp 1934 89
imp 1935 89
imp 232 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
* 59 568
= 1945 127
imp 1946 89
imp 1944 1947
imp 1948 89
imp 1949 89
imp 1920 1950
imp 1951 89
imp 1952 89
imp 1896 1953
imp 1954 89
imp 1955 89
imp 1872 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
spec 1867 17 1117
+ 568 127
= 1966 575
= 1536 1350
imp 1968 89
all 1969
imp 1970 89
+ 1355 568
= 17 1972
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
imp 1971 1977
imp 1978 89
imp 1979 89
imp 1347 1980
imp 1981 89
imp 1982 89
imp 232 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
* 70 420
= 1992 112
imp 1993 89
imp 1462 1994
imp 1995 89
imp 1996 89
imp 913 1997
imp 1998 89
imp 1999 89
imp 1991 2000
imp 2001 89
imp 2002 89
imp 1967 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
spec 1962 5 1117
imp 985 89
imp 983 2010
imp 2011 89
imp 2012 89
imp 949 2013
imp 2014 89
imp 2015 89
imp 913 2016
imp 2017 89
imp 2018 89
imp 876 2019
imp 2020 89
spec 2006 1 1117
mp 876 1117 1117
mp 913 1117 1117
mp 949 1117 1117
mp 983 1117 1117
mp 985 2026 1117
intro 2027
mp 2012 2025 2028
intro 2029
mp 2015 2024 2030
intro 2031
mp 2018 2023 2032
intro 2033
mp 2021 2022 2034
intro 2035
mp 2008 2009 2036
intro 2037
mp 1964 1965 2038
intro 2039
mp 1869 1870 2040
intro 2041
intro 2042
mp 1101 1796 2043
intro 2044
intro 2045
intro 2046
intro 2047
intro 2048
intro 2049
gen 2050
gen 2051
gen 2052
gen 2053
gen 2054
gen 2055
gen 2056
mp 1116 1751 2057
intro 2058
= 721 842
imp 2060 89
all 2061
imp 2062 89
+ 847 112
= 17 2064
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
imp 2063 2069
imp 2070 89
imp 2071 89
imp 836 2072
imp 2073 89
imp 2074 89
imp 232 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 873 2086
all 2087
= 721 219
imp 2089 89
all 2090
imp 2091 89
+ 224 112
= 17 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 2092 2098
imp 2099 89
imp 2100 89
imp 274 2101
imp 2102 89
imp 2103 89
imp 232 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
ind 873
spec 2113 51 1117
mp 286 2117 1117
intro 2118
mp 2115 2116 2119
= 169 986
imp 2121 89
all 2122
imp 2123 89
imp 2124 271
all 2125
all 2126
s 619
* 2128 5
s 2129
= 721 2130
imp 2131 89
all 2132
imp 2133 89
* 1 2130
+ 2135 112
= 17 2136
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 2134 2141
imp 2142 89
imp 2143 89
imp 2127 2144
imp 2145 89
imp 2146 89
imp 232 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
spec 2156 58 1117
* 619 112
s 2160
+ 2161 1
= 2162 2130
imp 2163 89
all 2164
imp 2165 89
+ 2135 2160
= 17 2167
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 2166 2172
imp 2173 89
imp 2174 89
imp 2127 2175
imp 2176 89
imp 2177 89
imp 232 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 1268 2186
spec 869 5 1117
spec 2187 1 2188
mp 828 2189 1117
mp 867 2159 2190
intro 2191
mp 2158 1117 2192
intro 2193
gen 2194
mp 872 1117 2195
intro 2196
dne 2197
intro 2198
gen 2199
mp 2088 2120 2200
mp 874 2059 2201
intro 2202
* 619 127
s 2204
+ 2205 1
= 2206 2130
imp 2207 89
all 2208
imp 2209 89
+ 2135 2204
= 17 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
imp 2210 2216
imp 2217 89
imp 2218 89
imp 2127 2219
imp 2220 89
imp 2221 89
imp 232 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
= 169 922
imp 2231 89
all 2232
imp 2233 89
imp 2234 271
all 2235
all 2236
* 829 420
s 2238
+ 2239 1
s 829
* 2241 5
s 2242
= 2240 2243
imp 2244 89
all 2245
imp 2246 89
* 1 2243
+ 2248 2238
= 17 2249
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
imp 2247 2254
imp 2255 89
imp 2256 89
imp 2237 2257
imp 2258 89
imp 2259 89
imp 232 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
= 7 437
imp 2269 89
all 2270
imp 2271 89
* 1 437
+ 2273 5
= 568 2274
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
imp 2272 2279
imp 2280 89
imp 2281 251
imp 2234 2282
all 2283
all 2284
imp 2285 89
imp 2256 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
s 986
* 2294 5
s 2295
= 721 2296
imp 2297 89
all 2298
imp 2299 89
* 1 2296
+ 2301 112
= 17 2302
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
imp 2300 2307
imp 2308 89
= 169 886
imp 2310 89
all 2311
imp 2312 89
imp 584 251
imp 2313 2314
all 2315
all 2316
imp 2317 89
imp 2309 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
* 354 17
= 779 748
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 745 2332
imp 2333 89
imp 2334 251
imp 739 2335
all 2336
all 2337
imp 2338 89
imp 735 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
all 2347
all 2348
spec 771 5 1117
spec 2349 1 2350
spec 769 354 2351
spec 2326 2327 2352
imp 2313 271
all 2354
all 2355
* 986 568
s 2357
+ 2358 1
= 2359 2296
imp 2360 89
all 2361
imp 2362 89
+ 2301 2357
= 17 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 2363 2369
imp 2370 89
imp 2371 89
imp 2356 2372
imp 2373 89
imp 2374 89
imp 232 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
= 169 1348
imp 2384 89
all 2385
imp 2386 89
imp 2387 271
all 2388
all 2389
* 922 575
s 2391
+ 2392 1
s 922
* 2394 5
s 2395
= 2393 2396
imp 2397 89
all 2398
imp 2399 89
* 1 2396
+ 2401 2391
= 17 2402
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
imp 2400 2407
imp 2408 89
imp 2409 89
imp 2390 2410
imp 2411 89
imp 2412 89
imp 232 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
= 112 225
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 223 2426
imp 2427 89
= 420 244
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 242 2433
imp 2434 89
= 420 263
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 261 2440
imp 2441 89
imp 2435 2442
imp 2313 2443
all 2444
all 2445
= 112 2364
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
imp 2363 2451
imp 2452 89
imp 2453 89
imp 2446 2454
imp 2455 89
imp 2456 89
imp 2428 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
spec 2419 5 1117
spec 2460 1 1117
* 51 112
s 2465
= 217 2466
imp 2467 89
all 2468
imp 2469 89
* 1 2466
+ 2471 51
= 127 2472
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
imp 2470 2477
imp 2478 89
= 287 829
imp 2480 89
all 2481
imp 2482 89
= 287 986
imp 2484 89
all 2485
imp 2486 89
* 51 127
s 2488
= 7 2489
imp 2490 89
all 2491
imp 2492 89
* 1 2489
+ 2494 5
= 420 2495
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 2493 2500
imp 2501 89
* 51 17
s 2503
= 7 2504
imp 2505 89
all 2506
imp 2507 89
* 1 2504
+ 2509 5
= 112 2510
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
imp 2508 2515
imp 2516 89
imp 2502 2517
imp 2487 2518
spec 2284 0 1117
spec 2519 51 2520
spec 291 420 1117
mp 2483 2521 2522
mp 2479 2523 1117
mp 232 1117 2524
= 5 575
imp 2526 89
* 255 420
s 2528
= 254 2529
imp 2530 89
all 2531
imp 2532 89
* 1 2529
+ 2534 252
= 568 2535
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 2533 2540
imp 2541 89
+ 255 1
= 2543 922
imp 2544 89
all 2545
imp 2546 89
s 354
+ 2548 1
= 2549 886
imp 2550 89
all 2551
imp 2552 89
* 2548 568
s 2554
= 7 2555
imp 2556 89
all 2557
imp 2558 89
* 1 2555
+ 2560 5
= 575 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 2559 2566
imp 2567 89
* 2548 127
s 2569
= 7 2570
imp 2571 89
all 2572
imp 2573 89
* 1 2570
+ 2575 5
= 420 2576
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
imp 2574 2581
imp 2582 89
imp 2568 2583
imp 2553 2584
imp 755 2281
imp 2387 2586
all 2587
spec 2588 6 1117
spec 2585 58 2589
= 721 5
imp 2591 89
all 2592
imp 2593 89
= 2549 6
imp 2595 89
all 2596
imp 2597 89
imp 2594 2598
spec 175 6 1117
spec 2599 575 2600
mp 953 2601 1117
mp 2547 2590 2602
= 721 779
imp 2604 89
all 2605
imp 2606 89
* 354 568
s 2608
= 7 2609
imp 2610 89
all 2611
imp 2612 89
* 1 2609
+ 2614 5
= 575 2615
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 2613 2620
imp 2621 89
* 354 5
s 2623
+ 2624 1
= 2625 2555
imp 2626 89
all 2627
imp 2628 89
+ 2560 2623
= 575 2630
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 2629 2635
imp 2636 89
imp 2622 2637
imp 2607 2638
* 255 575
s 2640
= 254 2641
imp 2642 89
all 2643
imp 2644 89
* 1 2641
+ 2646 252
= 746 2647
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
imp 2645 2652
imp 2653 89
imp 755 2654
imp 918 2655
all 2656
spec 2657 5 1117
spec 2639 1 2658
mp 953 2659 1117
all 2588
= 169 1480
imp 2662 89
all 2663
imp 2664 89
imp 2665 789
all 2666
all 2667
= 721 886
imp 2669 89
all 2670
imp 2671 89
imp 680 2622
imp 2672 2673
imp 2668 2674
= 169 1047
imp 2676 89
all 2677
imp 2678 89
* 168 779
s 2680
= 7 2681
imp 2682 89
all 2683
imp 2684 89
* 1 2681
+ 2686 5
= 914 2687
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
imp 2685 2692
imp 2693 89
imp 2694 755
imp 2679 2695
all 2696
all 2697
imp 2281 755
imp 2387 2699
imp 2698 2700
all 2701
* 168 914
s 2703
= 7 2704
imp 2705 89
all 2706
imp 2707 89
* 1 2704
+ 2709 5
= 877 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2708 2715
imp 2716 89
imp 2717 788
imp 567 2718
all 2719
all 2720
imp 584 788
imp 796 2722
imp 2721 2723
all 2724
all 2725
* 168 877
s 2727
= 7 2728
imp 2729 89
all 2730
imp 2731 89
* 1 2728
+ 2733 5
= 1046 2734
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
imp 2732 2739
imp 2740 89
= 914 577
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
imp 574 2746
imp 2747 89
imp 2741 2748
imp 567 2749
all 2750
all 2751
= 746 699
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
imp 697 2757
imp 2758 89
imp 2759 2694
imp 796 2760
imp 2752 2761
all 2762
all 2763
all 2764
* 168 1046
s 2766
= 7 2767
imp 2768 89
all 2769
imp 2770 89
* 1 2767
+ 2772 5
= 1009 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
imp 2771 2778
imp 2779 89
imp 2780 584
imp 567 2781
all 2782
all 2783
imp 803 2717
imp 796 2785
imp 2784 2786
all 2787
all 2788
all 2789
all 2790
= 1038 781
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
imp 778 2796
imp 2797 89
imp 2798 584
imp 567 2799
all 2800
all 2801
= 1046 577
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 574 2807
imp 2808 89
imp 803 2809
imp 796 2810
imp 2802 2811
all 2812
all 2813
all 2814
all 2815
all 2816
spec 812 420 1117
spec 2817 127 2818
spec 2791 112 2819
spec 2765 17 2820
spec 2726 986 2821
spec 2702 5 2822
spec 2675 1 2823
mp 2661 2824 1117
mp 2234 2825 1117
mp 251 2826 1117
mp 2281 2660 2827
mp 2542 2603 2828
intro 2829
= 25 746
imp 2831 89
all 2832
imp 2833 89
= 17 1
imp 2835 89
imp 2836 2594
imp 121 2837
spec 210 5 1117
spec 2838 575 2839
= 721 6
imp 2841 89
all 2842
imp 2843 89
imp 2844 121
spec 323 5 1117
spec 2845 575 2846
mp 2234 2847 1117
mp 2834 2840 2848
mp 2527 2849 1117
mp 953 2830 2850
mp 270 1117 2851
intro 2852
* 6 17
s 2854
+ 2855 1
s 6
* 2857 127
s 2858
= 2856 2859
imp 2860 89
all 2861
imp 2862 89
* 1 2859
+ 2864 2854
= 420 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 2863 2870
imp 2871 89
= 1 17
refl 5
law 2874
subst 2873 5 575 1117 2875
+ 888 1
s 886
* 2878 127
s 2879
= 2877 2880
imp 2881 89
all 2882
imp 2883 89
* 1 2880
+ 2885 887
= 420 2886
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
imp 2884 2891
imp 2892 89
* 922 112
s 2894
= 7 2895
imp 2896 89
all 2897
imp 2898 89
* 1 2895
+ 2900 5
= 127 2901
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
imp 2899 2906
imp 2907 89
= 987 2895
imp 2909 89
all 2910
imp 2911 89
+ 2900 575
= 127 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 2912 2918
imp 2919 89
* 886 127
s 2921
= 1644 2922
imp 2923 89
all 2924
imp 2925 89
* 1 2922
+ 2927 746
= 420 2928
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
imp 2926 2933
imp 2934 89
= 7 2922
imp 2936 89
all 2937
imp 2938 89
+ 2927 5
= 420 2940
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
imp 2939 2945
imp 2946 89
= 575 1
imp 2947 2948
imp 2935 2949
* 1348 420
s 2951
= 169 2952
imp 2953 89
all 2954
imp 2955 89
* 1 2952
+ 2957 17
= 568 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2956 2963
imp 2964 89
= 7 2952
imp 2966 89
all 2967
imp 2968 89
+ 2957 5
= 568 2970
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 2969 2975
imp 2976 89
imp 2977 104
imp 2965 2978
all 2979
= 169 2609
imp 2981 89
all 2982
imp 2983 89
+ 2614 17
= 575 2985
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
imp 2984 2990
imp 2991 89
imp 2622 104
imp 2992 2993
all 2994
all 2995
= 746 518
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
imp 516 3001
imp 3002 89
= 746 673
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 672 3008
imp 3009 89
imp 3010 104
imp 3003 3011
all 3012
all 3013
all 3014
spec 686 112 1117
spec 3015 17 3016
spec 2996 575 3017
spec 2980 568 3018
spec 2950 1 3019
* 922 420
s 3021
= 987 3022
imp 3023 89
all 3024
imp 3025 89
* 1 3022
+ 3027 575
= 568 3028
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
imp 3026 3033
imp 3034 89
= 1644 922
imp 3036 89
all 3037
imp 3038 89
= 1772 886
imp 3040 89
all 3041
imp 3042 89
* 886 568
s 3044
= 7 3045
imp 3046 89
all 3047
imp 3048 89
* 1 3045
+ 3050 5
= 575 3051
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 3049 3056
imp 3057 89
imp 3058 2947
imp 3043 3059
spec 2588 575 1117
spec 3060 568 3061
spec 92 986 1117
mp 3039 3062 3063
mp 3035 3064 1117
mp 2920 3020 3065
= 169 481
imp 3067 89
all 3068
imp 3069 89
* 1 481
+ 3071 17
= 420 3072
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 3070 3077
imp 3078 89
subst 3079 5 575 1117 1117
mp 2908 3066 3080
subst 2893 568 1 3081 1117
subst 2872 575 5 2876 3082
mp 270 1117 3083
intro 3084
mp 2527 2853 3085
intro 3086
dne 3087
intro 3088
intro 3089
gen 3090
gen 3091
mp 2237 1117 3092
mp 2256 3093 1117
intro 3094
mp 2259 2525 3095
intro 3096
mp 2262 2464 3097
intro 3098
mp 2462 2463 3099
intro 3100
intro 3101
mp 2285 1117 1117
intro 3103
intro 3104
mp 2287 1117 3105
intro 3106
dne 3107
mp 2285 3102 3108
intro 3109
mp 2256 1117 1117
intro 3111
intro 3112
mp 2287 1117 3113
intro 3114
dne 3115
mp 2256 3110 3116
intro 3117
mp 2288 3118 1117
mp 2421 1117 3119
intro 3120
gen 3121
mp 2290 1117 3122
intro 3123
dne 3124
mp 2383 1117 3125
intro 3126
gen 3127
mp 2293 2353 3128
intro 3129
dne 3130
intro 3131
mp 735 1117 1117
intro 3133
intro 3134
mp 818 1117 3135
intro 3136
dne 3137
mp 735 3132 3138
intro 3139
mp 816 1117 1117
intro 3141
intro 3142
mp 818 1117 3143
intro 3144
dne 3145
mp 816 3140 3146
intro 3147
mp 819 1117 1117
intro 3149
intro 3150
mp 821 1117 3151
intro 3152
dne 3153
mp 819 3148 3154
intro 3155
mp 232 1117 1117
intro 3157
intro 3158
mp 821 1117 3159
intro 3160
dne 3161
mp 232 3156 3162
intro 3163
mp 822 3164 1117
mp 2268 1117 3165
intro 3166
gen 3167
mp 824 1117 3168
intro 3169
dne 3170
mp 2230 1117 3171
intro 3172
gen 3173
mp 827 1117 3174
intro 3175
dne 3176
intro 3177
gen 3178
gen 3179
mp 870 2203 3180
intro 3181
* 354 575
s 3183
= 7 3184
imp 3185 89
all 3186
imp 3187 89
* 1 3184
+ 3189 5
= 746 3190
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 3188 3195
imp 3196 89
imp 3197 89
all 3198
imp 788 89
all 3200
imp 3201 89
= 914 244
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
imp 242 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
all 3212
spec 391 568 1117
spec 3213 420 3214
spec 3202 5 3215
= 169 3184
imp 3217 89
all 3218
imp 3219 89
+ 3189 17
= 746 3221
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
imp 3220 3226
imp 3227 89
* 617 746
s 3229
= 7 3230
imp 3231 89
all 3232
imp 3233 89
* 1 3230
+ 3235 5
= 779 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 3234 3241
imp 3242 89
= 169 440
imp 3244 89
all 3245
imp 3246 89
* 1 440
+ 3248 17
= 568 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 3247 3254
imp 3255 89
= 7 440
imp 3257 89
all 3258
imp 3259 89
+ 3248 5
= 568 3261
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
imp 3260 3266
imp 3267 89
* 617 568
s 3269
= 169 3270
imp 3271 89
all 3272
imp 3273 89
* 1 3270
+ 3275 17
= 575 3276
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
imp 3274 3281
imp 3282 89
= 7 3270
imp 3284 89
all 3285
imp 3286 89
+ 3275 5
= 575 3288
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
imp 3287 3293
imp 3294 89
imp 3295 104
imp 3283 3296
* 619 575
s 3298
= 169 3299
imp 3300 89
all 3301
imp 3302 89
* 1 3299
+ 3304 17
= 746 3305
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
imp 3303 3310
imp 3311 89
= 7 3299
imp 3313 89
all 3314
imp 3315 89
+ 3304 5
= 746 3317
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
imp 3316 3322
imp 3323 89
imp 3324 104
imp 3312 3325
all 3326
* 354 746
s 3328
= 169 3329
imp 3330 89
all 3331
imp 3332 89
* 1 3329
+ 3334 17
= 779 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3333 3340
imp 3341 89
= 7 3329
imp 3343 89
all 3344
imp 3345 89
+ 3334 5
= 779 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 3346 3352
imp 3353 89
imp 3354 104
imp 3342 3355
all 3356
all 3357
= 914 518
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
imp 516 3363
imp 3364 89
= 914 673
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
imp 672 3370
imp 3371 89
imp 3372 104
imp 3365 3373
all 3374
all 3375
all 3376
spec 686 420 1117
spec 3377 127 3378
spec 3358 17 3379
spec 3327 1 3380
spec 3297 5 3381
= 721 127
imp 3383 89
all 3384
imp 3385 89
= 618 420
imp 3387 89
all 3388
imp 3389 89
imp 3243 3295
imp 3390 3391
imp 739 2695
all 3393
spec 3394 17 1117
spec 3392 1 3395
mp 3386 3396 1117
mp 3197 3397 1117
mp 3268 3382 3398
mp 3256 3399 1117
subst 3243 1 5 3400 1117
mp 3228 1117 3401
intro 3402
gen 3403
mp 3199 3216 3404
intro 3405
dne 3406
intro 3407
intro 3408
intro 3409
gen 3410
gen 3411
gen 3412
gen 3413
gen 3414
gen 3415
gen 3416
mp 813 3182 3417
intro 3418
imp 419 339
imp 300 3420
all 3421
+ 420 17
+ 3423 1
= 3424 5
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 3422 3429
imp 3430 89
imp 3431 89
imp 300 3432
imp 3433 89
imp 3434 89
all 3435
+ 568 112
+ 3437 1
= 3438 5
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
imp 342 3443
imp 3444 89
imp 3445 89
imp 300 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
spec 352 113 1117
spec 3451 5 3452
imp 788 251
imp 1214 3454
all 3455
all 3456
imp 3457 89
imp 1232 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 755 706
imp 739 3467
all 3468
all 3469
imp 3470 89
all 3471
+ 420 1
= 3473 5
imp 3474 89
all 3475
imp 3476 89
= 8 420
imp 3478 89
all 3479
imp 3480 89
imp 3481 339
imp 300 3482
all 3483
= 994 5
imp 3485 89
all 3486
imp 3487 89
imp 788 706
imp 1214 3489
all 3490
all 3491
imp 3492 89
all 3493
imp 3494 89
imp 3488 3495
imp 3484 3496
imp 300 3497
imp 2694 706
imp 567 3499
all 3500
all 3501
imp 3502 89
all 3503
imp 3504 89
imp 1765 3505
imp 342 3506
imp 300 3507
all 3508
+ 746 1
= 3510 5
imp 3511 89
all 3512
imp 3513 89
= 877 577
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 574 3519
imp 3520 89
imp 3521 706
imp 567 3522
all 3523
all 3524
imp 3525 89
all 3526
imp 3527 89
imp 3514 3528
imp 342 3529
imp 300 3530
all 3531
all 3532
spec 719 127 1117
spec 3533 112 3534
spec 3509 17 3535
spec 3498 1 3536
mp 300 3537 1117
mp 3422 3538 1117
= 3473 3423
imp 3540 89
all 3541
imp 3542 89
= 994 3437
imp 3544 89
all 3545
imp 3546 89
imp 3442 3488
imp 3547 3548
= 1761 17
imp 3550 89
all 3551
imp 3552 89
imp 108 1765
imp 3553 3554
all 3555
+ 127 5
spec 125 127 1117
spec 3556 3557 3558
spec 3549 1 3559
= 3557 3557
spec 3541 5 1117
refl 3557
law 3563
mp 3561 3562 3564
intro 3565
mp 3543 3560 3566
mp 3428 3567 1117
mp 3477 3539 3568
imp 2694 251
imp 953 3570
all 3571
all 3572
imp 3573 89
imp 1318 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
= 618 2161
imp 3583 89
all 3584
imp 3585 89
* 1 2161
+ 3587 127
= 5 3588
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
imp 3586 3593
imp 3594 89
= 127 2274
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
imp 2272 3600
imp 3601 89
= 112 2274
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
imp 2272 3607
imp 3608 89
imp 3602 3609
imp 1214 3610
all 3611
all 3612
imp 3613 89
imp 3595 3614
imp 3615 89
imp 3616 89
all 3617
imp 3481 472
imp 300 3619
all 3620
= 8 568
imp 3622 89
all 3623
imp 3624 89
imp 3625 553
imp 300 3626
all 3627
* 829 127
s 3629
= 169 3630
imp 3631 89
all 3632
imp 3633 89
* 1 3630
+ 3635 17
= 5 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 3634 3641
imp 3642 89
= 420 577
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
imp 574 3648
imp 3649 89
imp 3650 591
imp 953 3651
all 3652
all 3653
imp 3654 89
imp 3643 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 335 3660
imp 3628 3661
imp 549 3662
imp 335 424
imp 300 3664
all 3665
= 5 3249
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3247 3671
imp 3672 89
= 568 748
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
imp 745 3678
imp 3679 89
= 112 748
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 745 3685
imp 3686 89
imp 3680 3687
imp 567 3688
all 3689
all 3690
imp 3691 89
imp 3673 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 419 3697
imp 3666 3698
imp 415 3699
all 3700
spec 607 1 1117
spec 606 5 3702
spec 3701 112 3703
spec 3663 17 3704
mp 296 3705 1117
mp 3621 3706 1117
= 3438 17
imp 3708 89
all 3709
imp 3710 89
= 113 3437
imp 3712 89
all 3713
imp 3714 89
+ 575 127
= 128 3716
imp 3717 89
all 3718
imp 3719 89
+ 3716 1
= 3721 5
imp 3722 89
all 3723
imp 3724 89
imp 3725 691
imp 3720 3726
= 3473 17
imp 3728 89
all 3729
imp 3730 89
imp 108 3477
imp 3731 3732
all 3733
spec 125 17 1117
spec 3734 3423 3735
spec 3727 5 3736
+ 17 420
= 3738 3423
spec 3713 420 1117
+ 1 112
= 113 3741
spec 15 17 1117
spec 3742 420 3743
mp 3739 3740 3744
intro 3745
mp 3715 3737 3746
mp 3711 3747 1117
mp 117 3707 3748
= 1536 1413
imp 3750 89
all 3751
imp 3752 89
+ 1418 568
= 17 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3753 3759
imp 3760 89
imp 2717 251
imp 1408 3762
all 3763
all 3764
imp 3765 89
imp 3761 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
spec 3772 1 1117
imp 788 3609
imp 1214 3776
all 3777
all 3778
imp 3779 89
imp 3595 3780
imp 3781 89
spec 3577 17 1117
mp 3595 1117 1117
= 721 746
imp 3785 89
all 3786
imp 3787 89
= 420 2615
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 2613 3793
imp 3794 89
= 127 2615
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
imp 2613 3800
imp 3801 89
imp 3795 3802
imp 3788 3803
= 420 748
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 745 3809
imp 3810 89
imp 3680 3811
imp 1408 3812
all 3813
spec 3814 5 1117
spec 3804 1 3815
mp 1214 3816 1117
* 354 779
s 3818
= 7 3819
imp 3820 89
all 3821
imp 3822 89
* 1 3819
+ 3824 5
= 914 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 3823 3830
imp 3831 89
imp 3832 3795
imp 3788 3833
imp 2717 3680
imp 1408 3835
all 3836
spec 3837 5 1117
spec 3834 1 3838
mp 1214 3839 1117
mp 788 3840 1117
mp 3602 3817 3841
intro 3842
intro 3843
gen 3844
gen 3845
mp 3779 3784 3846
intro 3847
mp 3782 3783 3848
intro 3849
mp 3579 3775 3850
intro 3851
intro 3852
mp 3613 1117 1117
intro 3854
intro 3855
mp 3615 1117 3856
intro 3857
dne 3858
mp 3613 3853 3859
intro 3860
intro 3784
intro 3862
mp 3615 1117 3863
intro 3864
dne 3865
mp 3595 3861 3866
intro 3867
mp 3616 3868 1117
mp 3774 1117 3869
intro 3870
gen 3871
mp 3618 3749 3872
intro 3873
dne 3874
mp 3582 1117 3875
intro 3876
gen 3877
mp 3472 3569 3878
intro 3879
dne 3880
intro 3881
mp 3428 1117 1117
intro 3883
intro 3884
mp 3430 1117 3885
intro 3886
dne 3887
mp 3428 3882 3888
intro 3889
mp 3422 1117 1117
intro 3891
intro 3892
mp 3430 1117 3893
intro 3894
dne 3895
mp 3422 3890 3896
intro 3897
mp 3431 1117 1117
intro 3899
intro 3900
mp 3433 1117 3901
intro 3902
dne 3903
mp 3431 3898 3904
intro 3905
mp 300 1117 1117
intro 3907
intro 3908
mp 3433 1117 3909
intro 3910
dne 3911
mp 300 3906 3912
intro 3913
mp 3434 3914 1117
mp 3466 1117 3915
intro 3916
gen 3917
mp 3436 3453 3918
intro 3919
dne 3920
gen 3921
gen 3922
gen 3923
gen 3924
mp 772 3419 3925
intro 3926
= 169 127
imp 3928 89
all 3929
imp 3930 89
imp 755 3609
imp 3931 3932
all 3933
all 3934
imp 3935 89
all 3936
imp 3937 89
imp 335 3938
all 3939
= 25 17
imp 3941 89
all 3942
imp 3943 89
spec 3939 5 1117
spec 92 5 1117
mp 3944 3945 3946
intro 3947
= 169 617
imp 3949 89
all 3950
imp 3951 89
imp 3952 3932
all 3953
all 3954
imp 3955 89
all 3956
imp 3957 89
imp 479 3958
imp 3939 3959
all 3960
imp 236 707
all 3962
all 3963
imp 3964 89
all 3965
imp 3966 89
imp 1124 3967
ind 3939
= 0 244
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
imp 242 3974
imp 3975 89
imp 2281 3976
imp 236 3977
all 3978
all 3979
spec 3965 0 1117
= 169 17
imp 3982 89
all 3983
imp 3984 89
spec 181 5 1117
imp 97 2594
imp 1273 3987
= 618 17
imp 3989 89
all 3990
imp 3991 89
= 618 5
imp 3993 89
all 3994
imp 3995 89
imp 108 3996
imp 3992 3997
all 3998
spec 125 6 1117
spec 3999 0 4000
spec 3988 5 4001
mp 236 4002 1117
spec 97 5 1117
mp 1124 4003 4004
mp 3985 3986 4005
intro 4006
dne 4007
intro 4008
intro 4009
gen 4010
gen 4011
mp 3980 3981 4012
intro 4013
intro 4014
mp 3968 3969 4015
mp 335 1117 1117
= 169 619
imp 4018 89
all 4019
imp 4020 89
imp 788 591
imp 4021 4022
all 4023
all 4024
imp 4025 89
all 4026
imp 4027 89
imp 2622 89
all 4029
imp 755 89
all 4031
imp 4032 89
= 779 244
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 242 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
all 4043
spec 391 420 1117
spec 4044 127 4045
spec 4033 5 4046
imp 2694 3687
imp 833 4048
all 4049
all 4050
imp 4051 89
all 4052
imp 4053 89
* 617 420
s 4055
= 169 4056
imp 4057 89
all 4058
imp 4059 89
* 1 4056
+ 4061 17
= 5 4062
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
imp 4060 4067
imp 4068 89
imp 3811 3687
imp 739 4070
all 4071
all 4072
imp 4073 89
imp 4069 4074
imp 4075 89
imp 4076 89
all 4077
= 287 420
imp 4079 89
all 4080
imp 4081 89
= 59 568
imp 4083 89
all 4084
imp 4085 89
imp 3481 4086
imp 300 4087
all 4088
* 619 568
s 4090
= 169 4091
imp 4092 89
all 4093
imp 4094 89
* 1 4091
+ 4096 17
= 5 4097
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
imp 4095 4102
imp 4103 89
= 568 781
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
imp 778 4109
imp 4110 89
= 112 781
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
imp 778 4116
imp 4117 89
imp 4111 4118
imp 1214 4119
all 4120
all 4121
imp 4122 89
imp 4104 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 3481 4128
imp 4089 4129
imp 4082 4130
= 287 568
imp 4132 89
all 4133
imp 4134 89
= 59 575
imp 4136 89
all 4137
imp 4138 89
imp 335 4139
imp 300 4140
all 4141
= 5 3221
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
imp 3220 4147
imp 4148 89
= 575 2687
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
imp 2685 4154
imp 4155 89
= 112 2687
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 2685 4161
imp 4162 89
imp 4156 4163
imp 567 4164
all 4165
all 4166
imp 4167 89
imp 4149 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 3625 4173
imp 4142 4174
imp 4135 4175
all 4176
= 746 577
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
imp 574 4182
imp 4183 89
imp 4184 591
imp 567 4185
all 4186
all 4187
imp 4188 89
imp 563 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 335 4194
imp 556 4195
imp 549 4196
all 4197
all 4198
spec 607 5 1117
spec 4199 112 4200
spec 4177 17 4201
spec 4131 1 4202
mp 415 4203 1117
= 8 575
imp 4205 89
all 4206
imp 4207 89
imp 4208 4086
imp 300 4209
spec 4210 1 1117
mp 300 4211 1117
= 128 568
imp 4213 89
all 4214
imp 4215 89
= 25 420
imp 4217 89
all 4218
imp 4219 89
imp 3477 108
imp 4220 4221
spec 125 1 1117
spec 124 112 4223
spec 4222 420 4224
mp 419 4225 1117
mp 4216 4226 1117
mp 3625 4212 4227
intro 4228
intro 4229
gen 4230
mp 427 4204 4231
= 1761 127
imp 4233 89
all 4234
imp 4235 89
imp 3514 108
imp 2834 4237
spec 124 568 4223
spec 4238 112 4239
* 617 575
s 4241
= 7 4242
imp 4243 89
all 4244
imp 4245 89
* 1 4242
+ 4247 5
= 746 4248
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
imp 4246 4253
imp 4254 89
= 8 746
imp 4256 89
all 4257
imp 4258 89
imp 4255 4259
= 8 779
imp 4261 89
all 4262
imp 4263 89
imp 788 4264
all 4265
= 8 914
imp 4267 89
all 4268
imp 4269 89
imp 3209 4270
all 4271
all 4272
spec 612 568 1117
spec 4273 420 4274
spec 4266 17 4275
spec 4260 1 4276
mp 2622 4277 1117
mp 4208 4240 4278
mp 4236 4279 1117
mp 419 4232 4280
imp 2717 4118
imp 2124 4282
all 4283
all 4284
imp 4285 89
all 4286
imp 4287 89
spec 4286 1 1117
= 5 420
imp 4290 89
= 721 575
imp 4292 89
all 4293
imp 4294 89
= 568 3347
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
imp 3346 4300
imp 4301 89
= 127 3347
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 3346 4307
imp 4308 89
imp 4302 4309
imp 4295 4310
= 420 2687
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
imp 2685 4316
imp 4317 89
imp 4156 4318
imp 953 4319
all 4320
spec 4321 5 1117
spec 4311 1 4322
mp 739 4323 1117
* 354 914
s 4325
= 7 4326
imp 4327 89
all 4328
imp 4329 89
* 1 4326
+ 4331 5
= 877 4332
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
imp 4330 4337
imp 4338 89
imp 4339 4302
imp 4295 4340
imp 2741 4156
imp 953 4342
all 4343
spec 4344 5 1117
spec 4341 1 4345
mp 739 4346 1117
mp 2694 4347 1117
mp 3811 4324 4348
intro 4349
= 25 568
imp 4351 89
all 4352
imp 4353 89
spec 2838 420 2839
spec 2845 420 2846
mp 833 4356 1117
mp 4354 4355 4357
mp 4291 4358 1117
mp 739 4350 4359
mp 3687 1117 4360
intro 4361
* 6 746
s 4363
= 169 4364
imp 4365 89
all 4366
imp 4367 89
* 1 4364
+ 4369 17
= 127 4370
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
imp 4368 4375
imp 4376 89
subst 2873 5 420 1117 2875
* 829 779
s 4379
= 7 4380
imp 4381 89
all 4382
imp 4383 89
* 1 4380
+ 4385 5
= 914 4386
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
imp 4384 4391
imp 4392 89
* 986 746
s 4394
= 7 4395
imp 4396 89
all 4397
imp 4398 89
* 1 4395
+ 4400 5
= 127 4401
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
imp 4399 4406
imp 4407 89
= 618 4380
imp 4409 89
all 4410
imp 4411 89
+ 4385 127
= 914 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4412 4418
imp 4419 89
* 986 914
s 4421
= 885 4422
imp 4423 89
all 4424
imp 4425 89
* 1 4422
+ 4427 420
= 877 4428
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
imp 4426 4433
imp 4434 89
= 7 4422
imp 4436 89
all 4437
imp 4438 89
+ 4427 5
= 877 4440
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 4439 4445
imp 4446 89
= 127 1
imp 4447 4448
imp 4435 4449
* 922 877
s 4451
= 169 4452
imp 4453 89
all 4454
imp 4455 89
* 1 4452
+ 4457 17
= 1046 4458
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
imp 4456 4463
imp 4464 89
= 7 4452
imp 4466 89
all 4467
imp 4468 89
+ 4457 5
= 1046 4470
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
imp 4469 4475
imp 4476 89
imp 4477 104
imp 4465 4478
all 4479
* 354 1046
s 4481
= 169 4482
imp 4483 89
all 4484
imp 4485 89
* 1 4482
+ 4487 17
= 1009 4488
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
imp 4486 4493
imp 4494 89
= 7 4482
imp 4496 89
all 4497
imp 4498 89
+ 4487 5
= 1009 4500
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
imp 4499 4505
imp 4506 89
imp 4507 104
imp 4495 4508
all 4509
all 4510
= 1038 518
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
imp 516 4516
imp 4517 89
= 1038 673
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 672 4523
imp 4524 89
imp 4525 104
imp 4518 4526
all 4527
all 4528
all 4529
spec 686 779 1117
spec 4530 746 4531
spec 4511 420 4532
spec 4480 112 4533
spec 4450 1 4534
mp 4420 4535 1117
mp 4393 4536 1117
subst 4408 112 1 4537 1117
intro 4538
* 6 914
s 4540
= 169 4541
imp 4542 89
all 4543
imp 4544 89
* 1 4541
+ 4546 17
= 877 4547
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
imp 4545 4552
imp 4553 89
= 1 568
refl 420
law 4556
subst 4555 420 5 4378 4557
subst 4554 5 420 4558 1117
mp 4393 4539 4559
subst 4377 420 5 4378 4560
mp 3687 1117 4561
intro 4562
mp 4291 4362 4563
intro 4564
dne 4565
intro 4566
intro 4567
gen 4568
gen 4569
mp 4051 4289 4570
intro 4571
intro 4572
mp 4073 1117 1117
intro 4574
intro 4575
mp 4075 1117 4576
intro 4577
dne 4578
mp 4073 4573 4579
intro 4580
mp 4069 1117 1117
intro 4582
intro 4583
mp 4075 1117 4584
intro 4585
dne 4586
mp 4069 4581 4587
intro 4588
mp 4076 4589 1117
mp 4288 1117 4590
intro 4591
gen 4592
mp 4078 4281 4593
intro 4594
dne 4595
mp 4054 1117 4596
intro 4597
gen 4598
mp 4030 4047 4599
intro 4600
dne 4601
mp 4028 1117 4602
intro 4603
gen 4604
mp 3937 4017 4605
intro 4606
dne 4607
intro 4608
= 25 168
imp 4610 89
all 4611
imp 4612 89
imp 186 108
imp 4613 4614
spec 124 193 4223
spec 4615 17 4616
spec 102 1 1117
mp 102 4617 4618
mp 479 4619 1117
mp 335 4609 4620
intro 4621
intro 4622
gen 4623
mp 3961 4016 4624
mp 3940 3948 4625
intro 4626
intro 4627
intro 4628
gen 4629
gen 4630
gen 4631
gen 4632
mp 720 3927 4633
intro 4634
+ 526 5
= 4636 420
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
imp 672 4641
imp 4642 89
+ 526 17
= 4644 420
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 516 4649
imp 4650 89
= 721 4056
imp 4652 89
all 4653
imp 4654 89
* 4056 1
+ 4656 112
= 4657 568
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 4655 4662
imp 4663 89
= 7 4056
imp 4665 89
all 4666
imp 4667 89
+ 4656 5
= 4669 568
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 4668 4674
imp 4675 89
imp 4676 2835
imp 4664 4677
* 4091 1
+ 4679 17
= 4680 575
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
imp 4095 4685
imp 4686 89
= 7 4091
imp 4688 89
all 4689
imp 4690 89
+ 4679 5
= 4692 575
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
imp 4691 4697
imp 4698 89
imp 4699 104
imp 4687 4700
all 4701
= 643 746
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
imp 642 4707
imp 4708 89
= 360 746
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
imp 358 4714
imp 4715 89
imp 4716 104
imp 4709 4717
all 4718
all 4719
spec 662 127 1117
spec 4720 237 4721
spec 4702 5 4722
spec 4678 1 4723
+ 4061 5
= 568 4725
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 4668 4730
imp 4731 89
imp 4732 4676
* 570 1
+ 4734 5
= 4735 575
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
imp 574 4740
imp 4741 89
imp 584 4742
all 4743
= 746 244
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 242 4749
imp 4750 89
= 374 746
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
imp 242 4756
imp 4757 89
imp 4751 4758
all 4759
all 4760
spec 667 127 1117
spec 4761 112 4762
spec 4744 17 4763
spec 4733 5 4764
mp 525 4765 1117
mp 4651 4724 4766
spec 4733 1 4764
mp 680 4768 1117
mp 4643 4767 4769
intro 4770
intro 4771
gen 4772
gen 4773
gen 4774
gen 4775
gen 4776
mp 687 4635 4777
intro 4778
mp 242 1117 1117
intro 4780
intro 4781
mp 250 1117 4782
intro 4783
dne 4784
mp 242 1117 4785
mp 248 1117 1117
intro 4787
intro 4788
mp 250 1117 4789
intro 4790
dne 4791
spec 4646 1 1117
* 484 5
+ 4794 17
= 4795 1
= 1 420
refl 127
law 4798
subst 4797 127 244 1117 4799
= 4795 42
= 526 517
spec 66 238 1117
spec 4802 1 4803
refl 374
law 4805
subst 4801 373 243 4804 4806
subst 4796 244 127 4800 4807
mp 375 4793 4808
intro 4809
mp 4648 1117 4810
intro 4811
gen 4812
mp 247 4792 4813
intro 4814
dne 4815
mp 378 4786 4816
intro 4817
intro 4818
gen 4819
gen 4820
gen 4821
gen 4822
mp 668 4779 4823
intro 4824
imp 629 89
all 4826
= 112 17
+ 624 17
= 625 4829
+ 1 127
= 4831 3741
= 127 112
imp 4832 4833
+ 1 420
= 4835 13
= 420 5
imp 4836 4837
all 4838
spec 46 112 1117
spec 4839 17 4840
spec 4834 624 4841
* 619 17
+ 4843 127
= 4844 1
= 568 1
* 619 1
+ 4847 112
+ 4843 112
= 4848 4849
= 1 5
imp 335 2835
imp 121 4852
spec 214 5 1117
spec 4853 1 4854
= 721 619
imp 4856 89
all 4857
imp 4858 89
= 618 829
imp 4860 89
all 4861
imp 4862 89
+ 1218 112
= 4864 568
+ 4847 127
= 4866 568
imp 4867 204
imp 4865 4868
imp 4863 4869
= 885 986
imp 4871 89
all 4872
imp 4873 89
+ 957 127
= 4875 575
* 829 1
+ 4877 420
= 4878 575
imp 4879 204
imp 4876 4880
imp 4874 4881
all 4882
= 1536 922
imp 4884 89
all 4885
imp 4886 89
+ 1412 420
= 4888 746
* 986 1
+ 4890 17
= 4891 746
imp 4892 204
imp 4889 4893
imp 4887 4894
all 4895
all 4896
= 618 886
imp 4898 89
all 4899
imp 4900 89
+ 923 112
= 4902 779
* 922 1
+ 4904 17
= 4905 779
imp 4906 204
imp 4903 4907
imp 4901 4908
all 4909
all 4910
all 4911
= 625 914
= 628 914
imp 4914 204
imp 4913 4915
imp 623 4916
all 4917
all 4918
all 4919
all 4920
spec 637 420 1117
spec 4921 127 4922
spec 4912 17 4923
spec 4897 112 4924
spec 4883 1 4925
spec 4870 5 4926
mp 4859 4927 1117
mp 629 4928 1117
mp 626 4929 1117
mp 108 4855 4930
= 885 829
imp 4932 89
all 4933
imp 4934 89
= 4844 568
= 4848 568
imp 4937 335
imp 4936 4938
imp 4935 4939
= 1536 986
imp 4941 89
all 4942
imp 4943 89
+ 957 420
= 4945 575
+ 4877 127
= 4947 575
imp 4948 204
imp 4946 4949
imp 4944 4950
all 4951
= 987 922
imp 4953 89
all 4954
imp 4955 89
+ 1412 568
= 4957 746
imp 4958 4893
imp 4956 4959
all 4960
all 4961
spec 4912 112 4923
spec 4962 17 4963
spec 4952 5 4964
spec 4940 1 4965
mp 623 4966 1117
mp 626 4967 1117
mp 629 4968 1117
mp 204 4931 4969
subst 2873 5 1 4970 2875
refl 1
law 4972
subst 4851 1 5 4971 4973
refl 4829
law 4975
subst 4850 5 1 4974 4976
= 1 4864
refl 628
law 4979
subst 4978 628 420 1117 4980
subst 4846 628 4829 4977 4981
subst 4845 420 4829 4982 1117
mp 4830 4842 4983
mp 4828 1117 4984
intro 4985
gen 4986
mp 4827 1117 4987
intro 4988
dne 4989
mp 37 1117 4990
intro 4991
gen 4992
mp 646 1117 4993
intro 4994
dne 4995
intro 4996
mp 654 1117 1117
intro 4998
intro 4999
mp 656 1117 5000
intro 5001
dne 5002
mp 654 4997 5003
intro 5004
mp 358 1117 1117
intro 5006
intro 5007
mp 656 1117 5008
intro 5009
dne 5010
mp 358 5005 5011
intro 5012
mp 657 5013 1117
intro 5014
mp 647 1117 1117
intro 5016
intro 5017
mp 649 1117 5018
intro 5019
dne 5020
mp 647 5015 5021
intro 5022
mp 642 1117 1117
intro 5024
intro 5025
mp 649 1117 5026
intro 5027
dne 5028
mp 642 5023 5029
intro 5030
mp 650 5031 1117
intro 5032
intro 5033
gen 5034
gen 5035
gen 5036
gen 5037
mp 663 4825 5038
intro 5039
s 4844
+ 5041 1
= 5042 4844
imp 5043 89
all 5044
imp 5045 89
spec 181 625 1117
+ 4864 1
= 5048 4844
imp 5049 89
all 5050
imp 5051 89
= 5042 4864
imp 5053 89
all 5054
imp 5055 89
* 829 112
+ 5057 420
s 5058
+ 5059 1
* 829 17
+ 5061 127
= 5060 5062
imp 5063 89
all 5064
imp 5065 89
+ 5062 1
= 5067 5
imp 5068 89
all 5069
imp 5070 89
= 5060 5
imp 5072 89
all 5073
imp 5074 89
imp 5071 5075
imp 5066 5076
* 986 127
+ 5078 568
s 5079
+ 5080 1
= 5081 17
imp 5082 89
all 5083
imp 5084 89
= 5081 5
imp 5086 89
all 5087
imp 5088 89
imp 108 5089
imp 5085 5090
all 5091
s 625
spec 125 5093 1117
spec 5092 628 5094
spec 5077 625 5095
+ 4843 619
+ 5097 1
= 5098 4864
imp 5099 89
all 5100
imp 5101 89
= 5042 5097
imp 5103 89
all 5104
imp 5105 89
+ 5057 829
= 5060 5107
imp 5108 89
all 5109
imp 5110 89
+ 5107 1
= 5112 5
imp 5113 89
all 5114
imp 5115 89
imp 5116 5075
imp 5111 5117
+ 624 617
spec 5092 5119 5094
spec 5118 628 5120
+ 4843 617
+ 5122 1
= 5123 5097
imp 5124 89
all 5125
imp 5126 89
= 5042 5122
imp 5128 89
all 5129
imp 5130 89
+ 5057 619
= 5060 5132
imp 5133 89
all 5134
imp 5135 89
+ 5132 1
= 5137 5
imp 5138 89
all 5139
imp 5140 89
imp 5141 5075
imp 5136 5142
+ 624 354
spec 5092 5144 5094
spec 5143 5119 5145
= 5093 5144
= 5041 1
imp 5148 5075
spec 110 5093 1117
spec 5149 5144 5150
= 1 5122
addS 624 112
law 5153
refl 5144
law 5155
subst 5152 5144 5093 5154 5156
mp 5147 5151 5157
mp 5131 5146 5158
+ 4843 1
= 5160 4843
imp 5161 89
all 5162
imp 5163 89
+ 5057 1
= 5165 5057
imp 5166 89
all 5167
imp 5168 89
= 885 5
imp 5170 89
all 5171
imp 5172 89
+ 5057 5
= 5137 5174
imp 5175 89
all 5176
imp 5177 89
imp 5173 5178
imp 5169 5179
+ 5078 1
= 5181 5078
imp 5182 89
all 5183
imp 5184 89
+ 5078 17
+ 5186 1
+ 5078 5
= 5187 5188
imp 5189 89
all 5190
imp 5191 89
imp 108 5192
imp 5185 5193
all 5194
+ 3021 1
= 5196 112
imp 5197 89
all 5198
imp 5199 89
+ 3021 17
+ 5201 1
= 5202 135
imp 5203 89
all 5204
imp 5205 89
imp 108 5206
imp 5200 5207
all 5208
all 5209
spec 144 624 1117
spec 5210 624 5211
spec 5195 354 5212
spec 5180 617 5213
spec 92 624 1117
mp 5164 5214 5215
mp 623 5216 1117
mp 5127 5159 5217
mp 5106 5121 5218
+ 1218 1
= 5220 4864
imp 5221 89
all 5222
imp 5223 89
= 5098 1218
imp 5225 89
all 5226
imp 5227 89
= 5112 5061
imp 5229 89
all 5230
imp 5231 89
+ 5061 1
= 5233 5
imp 5234 89
all 5235
imp 5236 89
imp 5237 5116
imp 5232 5238
+ 5078 986
+ 5240 1
= 5241 17
imp 5242 89
all 5243
imp 5244 89
= 5241 5
imp 5246 89
all 5247
imp 5248 89
imp 108 5249
imp 5245 5250
all 5251
spec 125 5119 1117
spec 5252 627 5253
spec 5239 628 5254
* 619 168
+ 5256 1
= 5257 1218
imp 5258 89
all 5259
imp 5260 89
= 5098 5256
imp 5262 89
all 5263
imp 5264 89
* 829 354
= 5112 5266
imp 5267 89
all 5268
imp 5269 89
+ 5266 1
= 5271 5
imp 5272 89
all 5273
imp 5274 89
imp 5275 5116
imp 5270 5276
* 617 6
spec 5252 5278 5253
spec 5277 627 5279
= 5119 5278
= 5097 1
imp 5282 5116
spec 110 5119 1117
spec 5283 5278 5284
= 1 5256
mulS 617 5
law 5287
refl 5278
law 5289
subst 5286 5278 5119 5288 5290
mp 5281 5285 5291
mp 5265 5280 5292
= 885 619
imp 5294 89
all 5295
imp 5296 89
= 1536 829
imp 5298 89
all 5299
imp 5300 89
= 5271 957
imp 5302 89
all 5303
imp 5304 89
imp 2594 5305
imp 5301 5306
= 987 986
imp 5308 89
all 5309
imp 5310 89
* 986 17
+ 5312 1
= 5313 1412
imp 5314 89
all 5315
imp 5316 89
imp 108 5317
imp 5311 5318
all 5319
= 1644 112
imp 5321 89
all 5322
imp 5323 89
* 922 17
+ 5325 1
= 5326 148
imp 5327 89
all 5328
imp 5329 89
imp 108 5330
imp 5324 5331
all 5332
all 5333
spec 157 617 1117
spec 5334 617 5335
spec 5320 6 5336
spec 5307 1 5337
spec 92 617 1117
mp 5297 5338 5339
mp 186 5340 1117
mp 5261 5293 5341
mp 5228 5255 5342
= 628 628
spec 5222 17 1117
mp 5344 5345 4980
intro 5346
mp 5224 5343 5347
mp 5102 5219 5348
mp 5056 5096 5349
= 628 625
= 4864 1
imp 5352 5071
spec 110 628 1117
spec 5353 625 5354
= 1 4844
refl 625
law 5357
subst 5356 625 420 1117 5358
subst 5352 420 625 5359 1117
mp 5351 5355 5360
mp 5052 5350 5361
mp 5046 5047 5362
intro 5363
imp 204 89
spec 615 1 1117
spec 614 5 5366
mp 5365 5367 1117
mp 186 5364 5368
intro 5369
dne 5370
intro 5371
intro 5372
intro 5373
gen 5374
gen 5375
gen 5376
gen 5377
gen 5378
gen 5379
mp 638 5040 5380
intro 5381
imp 4851 89
spec 210 1 1117
spec 209 5 5384
imp 343 335
spec 206 5 1117
spec 5386 1 5387
mp 200 5388 1117
mp 204 5385 5389
imp 2835 121
spec 110 5 1117
spec 5391 1 5392
subst 4851 1 5 1117 4973
mp 104 5393 5394
mp 108 1117 5395
intro 5396
mp 5383 5390 5397
intro 5398
gen 5399
gen 5400
mp 616 5382 5401
intro 5402
+ 5 243
= 5404 127
spec 4218 243 1117
* 5 484
+ 17 5407
= 5408 1
= 25 42
spec 15 5 1117
spec 5410 243 5411
subst 5409 244 127 4800 5412
mp 5405 5406 5413
intro 5414
mp 4220 1117 5415
intro 5416
gen 5417
mp 247 4792 5418
intro 5419
dne 5420
intro 5421
gen 5422
gen 5423
gen 5424
gen 5425
mp 613 5403 5426
intro 5427
= 7 127
imp 5429 89
all 5430
imp 5431 89
* 6 420
s 5433
* 5434 1
* 4056 17
s 5436
= 5435 5437
imp 5438 89
all 5439
imp 5440 89
imp 5432 5441
all 5442
imp 5443 89
all 5444
imp 204 424
imp 300 5446
all 5447
* 6 568
s 5449
* 5450 1
* 2609 17
s 5452
= 5451 5453
imp 5454 89
all 5455
imp 5456 89
imp 479 5457
all 5458
imp 5459 89
all 5460
imp 5461 89
imp 5448 5462
imp 415 5463
spec 498 17 1117
spec 5464 5 5465
mp 549 5466 1117
mp 556 5467 1117
+ 4061 112
= 5 5469
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
imp 4655 5474
imp 5475 89
imp 755 3687
imp 739 5477
all 5478
all 5479
imp 5480 89
imp 5476 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
s 4794
* 483 420
+ 5488 17
* 5487 5489
+ 420 5490
= 5491 518
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
imp 516 5496
imp 5497 89
* 4091 112
s 5499
* 4090 575
+ 5501 127
* 5500 5502
+ 575 5503
= 5504 577
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 574 5509
imp 5510 89
imp 584 5511
imp 567 5512
all 5513
all 5514
imp 5515 89
imp 5498 5516
imp 5517 89
s 373
* 237 127
+ 5520 5
* 5519 5521
+ 127 5522
spec 5484 5523 1117
= 25 483
imp 5525 89
all 5526
imp 5527 89
imp 121 2844
spec 175 5 1117
spec 5529 237 5530
= 128 483
imp 5532 89
all 5533
imp 5534 89
= 25 127
imp 5536 89
all 5537
imp 5538 89
= 113 420
imp 5540 89
all 5541
imp 5542 89
imp 3477 121
imp 5543 5544
= 128 17
imp 5546 89
all 5547
imp 5548 89
imp 108 691
imp 5549 5550
all 5551
spec 125 5 1117
spec 5552 112 5553
spec 5545 237 5554
mp 5539 5555 1117
+ 2488 1
= 5557 483
imp 5558 89
all 5559
imp 5560 89
= 128 2488
imp 5562 89
all 5563
imp 5564 89
* 51 420
= 3473 5566
imp 5567 89
all 5568
imp 5569 89
+ 5566 1
= 5571 5
imp 5572 89
all 5573
imp 5574 89
imp 5575 3477
imp 5570 5576
= 994 17
imp 5578 89
all 5579
imp 5580 89
imp 108 3488
imp 5581 5582
all 5583
spec 125 112 1117
spec 5584 2465 5585
spec 5577 237 5586
= 112 2465
imp 4448 3477
spec 110 112 1117
spec 5589 2465 5590
= 1 2488
spec 56 112 1117
refl 2465
law 5594
subst 5592 2465 112 5593 5595
mp 5588 5591 5596
mp 5565 5587 5597
= 128 127
imp 5599 89
all 5600
imp 5601 89
= 287 354
imp 5603 89
all 5604
imp 5605 89
= 287 617
imp 5607 89
all 5608
imp 5609 89
= 5571 624
imp 5611 89
all 5612
imp 5613 89
imp 3477 5614
imp 5610 5615
= 287 619
imp 5617 89
all 5618
imp 5619 89
+ 2503 1
= 5621 1218
imp 5622 89
all 5623
imp 5624 89
imp 108 5625
imp 5620 5626
all 5627
= 5621 148
imp 5629 89
all 5630
imp 5631 89
imp 108 5632
imp 549 5633
all 5634
all 5635
spec 157 51 1117
spec 5636 168 5637
spec 5628 112 5638
spec 5616 112 5639
spec 291 17 1117
mp 5606 5640 5641
spec 92 112 1117
mp 5602 5642 5643
mp 5561 5598 5644
mp 5535 5556 5645
mp 5528 5531 5646
mp 516 1117 5647
* 1 5521
+ 5649 127
* 5650 238
+ 5651 5
= 5523 5652
spec 5493 5650 1117
s 526
* 5655 5489
+ 420 5656
* 1 5489
+ 5658 420
* 5659 484
+ 5660 17
= 5657 5661
s 4656
* 4055 568
+ 5664 5
* 5663 5665
+ 568 5666
* 1 5665
+ 5668 568
* 5669 4056
+ 5670 5
= 5667 5671
all 5672
s 4679
* 4090 17
+ 5675 5
* 5674 5676
+ 17 5677
* 1 5676
+ 5679 17
* 5680 4091
+ 5681 5
= 5678 5682
all 5683
all 5684
spec 511 237 1117
spec 5685 127 5686
spec 5673 5 5687
spec 5662 1 5688
mp 5653 5654 5689
intro 5690
mp 5495 5648 5691
intro 5692
mp 5498 1117 5693
= 4734 5503
imp 5695 89
all 5696
imp 5697 89
* 3184 1
= 5699 5
imp 5700 89
all 5701
imp 5702 89
+ 746 5
= 5704 3221
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
imp 3220 5709
imp 5710 89
imp 5703 5711
imp 3228 5712
+ 5664 112
* 5437 5714
= 169 3230
imp 5716 89
all 5717
imp 5718 89
+ 3235 17
= 779 5720
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
imp 5719 5725
imp 5726 89
* 3230 1
= 5728 5
imp 5729 89
all 5730
imp 5731 89
+ 779 5
= 5733 5720
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
imp 5719 5738
imp 5739 89
imp 5732 5740
imp 5727 5741
all 5742
= 169 3819
imp 5744 89
all 5745
imp 5746 89
+ 3824 17
= 914 5748
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
imp 5747 5753
imp 5754 89
* 3819 1
= 5756 5
imp 5757 89
all 5758
imp 5759 89
+ 914 5
= 5761 5748
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
imp 5747 5766
imp 5767 89
imp 5760 5768
imp 5755 5769
all 5770
all 5771
= 877 518
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
imp 516 5777
imp 5778 89
+ 877 5
= 5780 518
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
imp 516 5785
imp 5786 89
imp 530 5787
imp 5779 5788
all 5789
all 5790
all 5791
spec 544 568 1117
spec 5792 420 5793
spec 5772 5 5794
spec 5743 1 5795
spec 5713 5715 5796
mp 584 5797 1117
= 4734 5500
imp 5799 89
all 5800
imp 5801 89
* 829 575
s 5803
* 5804 127
s 5805
= 5699 5806
imp 5807 89
all 5808
imp 5809 89
* 5806 5
= 5699 5811
imp 5812 89
all 5813
imp 5814 89
imp 5810 5815
= 5728 17
imp 5817 89
all 5818
imp 5819 89
= 5728 69
imp 5821 89
all 5822
imp 5823 89
imp 5820 5824
all 5825
spec 320 5434 1117
spec 5826 5437 5827
spec 5816 5714 5828
= 7 568
imp 5830 89
all 5831
imp 5832 89
* 6 575
s 5834
* 5835 1
= 5836 5806
imp 5837 89
all 5838
imp 5839 89
imp 5833 5840
spec 5841 5 1117
mp 567 5842 1117
mp 5802 5829 5843
mp 5698 5798 5844
intro 5845
intro 5846
gen 5847
gen 5848
mp 5515 5694 5849
intro 5850
mp 5518 5524 5851
intro 5852
mp 5486 1117 5853
intro 5854
gen 5855
mp 5445 5468 5856
intro 5857
dne 5858
intro 5859
intro 5860
intro 5861
gen 5862
gen 5863
gen 5864
gen 5865
mp 608 5428 5866
intro 5867
mp 516 1117 1117
intro 5869
intro 5870
mp 524 1117 5871
intro 5872
dne 5873
mp 516 1117 5874
mp 522 1117 1117
intro 5876
intro 5877
mp 524 1117 5878
intro 5879
dne 5880
+ 568 17
= 5882 5469
imp 5883 89
all 5884
imp 5885 89
= 4656 17
imp 5887 89
all 5888
+ 575 112
+ 4096 127
= 5890 5891
imp 5892 89
all 5893
imp 5894 89
* 8 4056
+ 5896 112
= 5882 5897
spec 5893 8 1117
* 18 4091
+ 5900 127
= 3741 5901
* 5 4056
+ 5903 112
= 1 575
refl 568
law 5906
subst 5905 568 5904 1117 5907
* 17 4091
+ 5909 127
+ 5910 1
= 5911 5901
= 1 112
* 4091 5
= 1 5914
refl 4656
law 5916
subst 5915 4656 17 1117 5917
refl 17
law 5919
subst 5913 17 4656 5918 5920
+ 5910 5914
= 5922 1
* 127 420
* 1 5924
* 1 420
* 5 5924
* 5 420
+ 5928 112
+ 5927 5929
+ 5 5930
+ 5926 5931
+ 5925 5932
+ 1 5933
= 1 5901
= 5901 1
+ 5927 5928
+ 5 5937
+ 5926 5938
+ 5925 5939
+ 1 5940
+ 5941 112
* 420 568
* 5 5943
* 5 568
* 17 5943
* 17 568
+ 5946 5947
+ 17 5948
+ 5945 5949
+ 5944 5950
+ 5 5951
+ 5952 127
= 5953 1
+ 5940 112
+ 1 5955
+ 5951 127
+ 5 5957
= 5958 8
= 5957 1
+ 5939 112
+ 5925 5961
+ 5950 127
+ 5944 5963
+ 5944 1
= 5964 5965
= 5963 1
+ 5938 112
+ 5926 5968
+ 5949 127
+ 5945 5970
+ 5945 1
= 5971 5972
= 5970 1
+ 5937 112
+ 5 5975
+ 5948 127
+ 17 5977
= 5978 25
+ 5948 1
+ 5947 1
+ 5946 5981
= 5980 5982
* 568 575
* 112 5984
+ 5985 5
+ 5986 1
+ 5985 8
= 5987 5988
all 5989
spec 23 5927 1117
spec 5990 5928 5991
spec 5983 112 5992
refl 5976
law 5994
subst 5979 5975 5930 5993 5995
+ 5949 1
+ 17 5980
= 5997 5998
+ 112 8
= 159 6000
all 6001
spec 23 5 1117
spec 6002 5937 6003
spec 5999 112 6004
subst 5974 5976 5931 5996 6005
refl 5969
law 6007
subst 5973 5968 5931 6006 6008
+ 5950 1
+ 5945 5997
= 6010 6011
* 17 575
+ 6013 5
+ 6014 1
+ 6013 8
= 6015 6016
all 6017
spec 23 5926 1117
spec 6018 5938 6019
spec 6012 112 6020
subst 5967 5969 5932 6009 6021
refl 5962
law 6023
subst 5966 5961 5932 6022 6024
+ 5951 1
+ 5944 6010
= 6026 6027
* 17 5984
+ 6029 5
+ 6030 1
+ 6029 8
= 6031 6032
all 6033
spec 23 5925 1117
spec 6034 5939 6035
spec 6028 112 6036
subst 5960 5962 5933 6025 6037
refl 5956
law 6039
subst 5959 5955 5933 6038 6040
+ 5952 1
+ 5 6026
= 6042 6043
spec 23 1 1117
spec 22 5940 6045
spec 6044 112 6046
subst 5954 5956 5934 6041 6047
= 5901 4831
= 5900 1
+ 5924 420
+ 51 6051
* 13 6052
+ 5 17
+ 5943 568
+ 51 6055
* 6054 6056
= 6057 1
+ 5925 5926
+ 1 6059
+ 6060 5938
+ 5944 5945
+ 5 6062
+ 6063 5949
= 6064 1
+ 6059 5938
+ 1 6066
+ 6062 5949
+ 5 6068
= 6069 8
+ 6062 1
+ 5944 5972
= 6071 6072
spec 6034 5926 6035
spec 6073 5938 6074
refl 6067
law 6076
subst 6070 6066 5940 6075 6077
+ 6063 1
+ 5 6071
= 6079 6080
spec 22 6059 6045
spec 6081 5938 6082
subst 6065 6067 5941 6078 6083
* 1 6052
* 5 6052
+ 6085 6086
* 5 6056
* 17 6056
+ 6088 6089
= 6090 1
+ 6060 6086
+ 6063 6089
= 6093 6079
= 6089 1
* 5 51
* 5 6051
+ 6096 6097
* 17 51
* 17 6055
+ 6099 6100
= 6101 1
+ 5 6097
+ 17 6100
= 6104 25
+ 5943 1
* 17 6106
+ 5946 70
= 6107 6108
* 112 8
+ 148 309
= 6110 6111
all 6112
spec 74 5 1117
spec 6113 5924 6114
spec 6109 420 6115
refl 6103
law 6117
subst 6105 6097 5937 6116 6118
+ 1 6100
= 6101 6120
spec 53 5 1117
refl 6098
law 6123
subst 6121 6096 5 6122 6124
subst 6102 6103 5938 6119 6125
* 17 287
+ 6099 70
= 6127 6128
spec 6113 51 6114
spec 6129 6051 6130
subst 6095 6098 5938 6126 6131
refl 6092
law 6133
subst 6094 6086 5938 6132 6134
+ 1 6089
= 6090 6136
= 6088 1
* 1 6051
+ 52 6139
* 5 6055
+ 6096 6141
= 6142 1
+ 1 6139
+ 5 6141
= 6145 8
* 5 6106
+ 5944 59
= 6147 6148
spec 74 1 1117
spec 73 5924 6150
spec 6149 420 6151
refl 6144
law 6153
subst 6146 6139 6059 6152 6154
+ 1 6141
= 6142 6156
refl 6140
law 6158
subst 6157 52 1 1736 6159
subst 6143 6144 6060 6155 6160
* 5 287
+ 6096 59
= 6162 6163
spec 73 51 6150
spec 6164 6051 6165
subst 6138 6140 6060 6161 6166
refl 6087
law 6168
subst 6137 6085 6060 6167 6169
subst 6091 6092 6061 6135 6170
* 6054 1
+ 59 70
= 6172 6173
spec 80 1 1117
spec 79 5 6175
spec 6174 6052 6176
subst 6058 6087 6061 6171 6177
subst 6058 6061 5941 6084 6178
* 13 4056
* 6054 4091
= 6181 6172
= 4091 1
+ 6051 51
+ 6055 51
= 6185 1
+ 51 420
+ 5924 6187
+ 5943 287
+ 51 6106
= 6189 6190
+ 5984 8
+ 5984 1
+ 5 6193
= 6192 6194
all 6195
spec 34 5924 1117
spec 6196 51 6197
spec 6191 420 6198
+ 420 51
+ 5924 6200
+ 568 51
+ 5943 6202
= 6203 6106
+ 1 568
= 994 6205
spec 15 420 1117
spec 6206 51 6207
refl 6201
law 6209
subst 6204 6200 6187 6208 6210
+ 6055 1
+ 5943 994
= 6212 6213
+ 5984 5
+ 6215 1
= 6216 6192
all 6217
spec 23 5924 1117
spec 6218 420 6219
spec 6214 51 6220
subst 6186 6201 6188 6211 6221
subst 6186 6188 6052 6199 6222
s 6051
= 1 6185
+ 6051 0
s 6226
+ 6055 0
s 6228
= 6229 193
add0 6051
law 6231
refl 6227
law 6233
subst 6230 6226 6051 6232 6234
addS 6051 0
law 6236
subst 6186 6227 6224 6235 6237
refl 6184
law 6239
subst 6225 6184 6224 6238 6240
= 4091 193
= 4090 1
+ 51 127
* 6244 420
* 6187 568
= 6246 1
+ 420 5924
spec 6206 5924 6207
+ 5566 5924
* 51 568
+ 6251 5943
+ 1 5943
= 6252 6253
spec 56 420 1117
refl 6250
law 6256
subst 6254 5566 420 6255 6257
* 6187 1
* 420 1
+ 55 6260
= 6259 6261
+ 51 5
* 6263 1
+ 55 59
= 6264 6265
all 6266
spec 80 51 1117
spec 6267 127 6268
spec 6262 420 6269
subst 6247 6250 6248 6258 6270
subst 6247 6248 6051 6249 6271
* 1 568
= 4090 6273
= 619 1
+ 127 51
= 3473 4835
spec 15 127 1117
spec 6277 51 6278
= 1 6200
= 6200 1
+ 127 0
s 6282
+ 420 0
s 6284
= 6285 193
add0 127
law 6287
refl 6283
law 6289
subst 6286 6282 127 6288 6290
addS 127 0
law 6292
subst 6281 6283 617 6291 6293
refl 6276
law 6295
subst 6280 6276 617 6294 6296
subst 6275 6276 6244 6279 6297
refl 4055
law 6299
subst 6274 617 6244 6298 6300
subst 6243 6245 6051 6272 6301
refl 4056
law 6303
subst 6242 4055 6051 6302 6304
subst 6183 6224 6184 6241 6305
subst 6183 6184 6052 6223 6306
refl 6180
law 6308
subst 6182 4056 6052 6307 6309
= 5900 4096
spec 5410 1 5411
refl 5896
law 6313
subst 6311 8 13 6312 6314
subst 6050 6180 6053 6310 6315
subst 6050 6053 5941 6179 6316
refl 5897
law 6318
subst 6049 5896 5941 6317 6319
subst 5936 5942 5934 6048 6320
subst 5935 5897 5934 6321 6319
+ 5931 6060
+ 5947 127
+ 5946 6324
+ 17 6325
+ 6326 6063
= 6327 1
+ 5926 5930
+ 5925 6329
+ 1 6330
+ 5 6331
+ 5945 6325
+ 5944 6333
+ 5 6334
+ 17 6335
= 6336 1
+ 5 6330
+ 1 6338
+ 17 6334
+ 5 6340
= 6341 8
= 6340 1
+ 5 6329
+ 5925 6344
+ 17 6333
+ 5944 6346
= 6347 5965
+ 17 5972
+ 5945 25
= 6349 6350
+ 5 113
= 6000 6352
all 6353
spec 34 5 1117
spec 6354 5926 6355
spec 6351 5930 6356
refl 6345
law 6358
subst 6348 6344 5932 6357 6359
+ 17 5965
+ 5944 25
= 6361 6362
spec 6354 5925 6355
spec 6363 6329 6364
subst 6343 6345 5933 6360 6365
refl 6339
law 6367
subst 6342 6338 5933 6366 6368
spec 6354 1 6355
spec 32 6330 6370
subst 6337 6339 5934 6369 6371
+ 5930 6060
+ 5 6373
+ 6325 6063
+ 17 6375
= 6376 25
= 6375 1
+ 5926 5929
+ 5925 6379
+ 1 6380
+ 5927 6381
+ 5945 6324
+ 5944 6383
+ 5 6384
+ 5946 6385
= 6386 1
+ 5927 6380
+ 1 6388
+ 5946 6384
+ 5 6390
= 6391 8
= 6390 1
+ 5927 6379
+ 5925 6394
+ 5946 6383
+ 5944 6396
= 6397 5965
+ 5946 5972
+ 5946 1
+ 5945 6400
= 6399 6401
+ 5985 1
+ 5 6403
= 5988 6404
all 6405
spec 34 5927 1117
spec 6406 5926 6407
spec 6402 5929 6408
refl 6395
law 6410
subst 6398 6394 6329 6409 6411
+ 5946 5965
+ 5944 6400
= 6413 6414
spec 6406 5925 6407
spec 6415 6379 6416
subst 6393 6395 6330 6412 6417
refl 6389
law 6419
subst 6392 6388 6330 6418 6420
+ 5946 8
+ 5 6400
= 6422 6423
spec 6406 1 6407
spec 6424 6380 6425
subst 6387 6389 6331 6421 6426
+ 5929 6060
+ 5927 6428
+ 6324 6063
+ 5946 6430
= 6431 6400
= 6430 1
+ 5926 112
+ 5925 6434
+ 1 6435
+ 5928 6436
+ 5945 127
+ 5944 6438
+ 5 6439
+ 5947 6440
= 6441 1
+ 5928 6435
+ 1 6443
+ 5947 6439
+ 5 6445
= 6446 8
= 6445 1
+ 5928 6434
+ 5925 6449
+ 5947 6438
+ 5944 6451
= 6452 5965
+ 5947 5972
+ 5945 5981
= 6454 6455
* 112 575
+ 6457 8
+ 6457 1
+ 5 6459
= 6458 6460
all 6461
spec 34 5928 1117
spec 6462 5926 6463
spec 6456 112 6464
refl 6450
law 6466
subst 6453 6449 6379 6465 6467
+ 5947 5965
+ 5944 5981
= 6469 6470
spec 6462 5925 6463
spec 6471 6434 6472
subst 6448 6450 6380 6468 6473
refl 6444
law 6475
subst 6447 6443 6380 6474 6476
+ 5947 8
+ 5 5981
= 6478 6479
spec 6462 1 6463
spec 6480 6435 6481
subst 6442 6444 6381 6477 6482
+ 112 6060
+ 5928 6484
+ 127 6063
+ 5947 6486
= 6487 5981
= 6486 1
+ 112 6059
+ 1 6490
+ 127 6062
+ 5 6492
= 6493 8
= 6492 1
+ 112 5926
+ 5925 6496
+ 127 5945
+ 5944 6498
= 6499 5965
= 128 4831
spec 15 112 1117
spec 6501 5926 6502
refl 6497
law 6504
subst 6500 6496 6434 6503 6505
+ 127 5965
+ 5944 128
= 6507 6508
+ 420 8
+ 5 3473
= 6510 6511
all 6512
spec 34 112 1117
spec 6513 5925 6514
spec 6509 5926 6515
subst 6495 6497 6435 6506 6516
refl 6491
law 6518
subst 6494 6490 6435 6517 6519
+ 127 8
+ 5 128
= 6521 6522
spec 6513 1 6514
spec 6523 6059 6524
subst 6489 6491 6436 6520 6525
refl 6485
law 6527
subst 6488 6484 6436 6526 6528
+ 6324 1
+ 5947 128
= 6530 6531
+ 6457 5
+ 6533 1
= 6534 6458
all 6535
spec 23 5928 1117
spec 6536 112 6537
spec 6532 6060 6538
subst 6433 6485 6437 6529 6539
subst 6433 6437 6381 6483 6540
refl 6429
law 6542
subst 6432 6428 6381 6541 6543
+ 6325 1
+ 5946 6530
= 6545 6546
spec 5990 5929 5991
spec 6547 6060 6548
subst 6378 6429 6382 6544 6549
subst 6378 6382 6331 6427 6550
refl 6374
law 6552
subst 6377 6373 6331 6551 6553
+ 6326 1
+ 17 6545
= 6555 6556
spec 6002 5930 6003
spec 6557 6060 6558
subst 6328 6374 6332 6554 6559
subst 6328 6332 5934 6372 6560
+ 5931 4656
+ 6326 5914
= 6563 6555
= 5914 1
* 6052 1
* 6056 5
= 6567 1
* 6051 1
+ 55 6569
* 6055 5
+ 218 6571
= 6572 1
+ 1 6569
+ 5 6571
= 6575 8
= 6571 1
* 5924 1
+ 6578 6260
* 5943 5
* 568 5
+ 6580 6581
= 6582 1
+ 5925 6260
+ 5944 6581
= 6585 5965
* 568 1
= 6587 6273
spec 66 420 1117
spec 6588 1 6589
refl 6584
law 6591
subst 6586 6260 5926 6590 6592
+ 1 6581
= 6582 6594
= 6580 1
* 127 5926
* 420 5945
= 6598 1
* 1 127
* 6600 420
* 5928 1
* 5 6260
= 6602 6603
spec 86 1 1117
spec 85 127 6605
spec 6604 420 6606
* 127 1
* 6608 420
* 420 5
* 6610 568
= 6611 6273
= 6260 5926
spec 66 127 1117
spec 6613 1 6614
refl 6609
law 6616
subst 6612 6608 6600 6615 6617
= 1 6611
* 6610 1
* 420 59
= 6620 6621
* 6581 1
* 568 59
= 6623 6624
all 6625
spec 86 127 1117
spec 6626 1 6627
spec 6622 420 6628
subst 6619 6609 6597 6629 6617
subst 6599 6609 6601 6618 6630
subst 6599 6601 5925 6607 6631
* 127 6260
* 420 6581
= 6634 6260
refl 6633
law 6636
subst 6635 6260 5926 6590 6637
* 5943 1
* 420 6587
= 6639 6640
spec 6626 420 6627
spec 6641 1 6642
subst 6596 6633 6597 6638 6643
subst 6596 6597 5925 6632 6644
refl 6579
law 6646
subst 6595 6578 5925 6645 6647
subst 6583 6584 6059 6593 6648
* 6055 1
+ 6639 6587
= 6650 6651
* 6215 1
* 5984 1
+ 6654 59
= 6653 6655
all 6656
spec 80 5924 1117
spec 6657 420 6658
spec 6652 1 6659
subst 6577 6579 6059 6649 6660
refl 6574
law 6662
subst 6576 6569 6059 6661 6663
+ 1 6571
= 6572 6665
refl 6570
law 6667
subst 6666 55 1 1738 6668
subst 6573 6574 6060 6664 6669
* 6056 1
+ 55 6650
= 6671 6672
spec 6267 6051 6268
spec 6673 1 6674
subst 6568 6570 6060 6670 6675
= 5914 64
subst 6677 4056 6052 6307 5917
subst 6565 6566 6060 6676 6678
refl 6562
law 6680
subst 6564 4656 6060 6679 6681
+ 1 5914
= 5922 6683
= 5910 1
= 5910 4831
= 5909 1
= 5909 70
refl 5903
law 6689
subst 6688 4056 6052 6307 6690
subst 6687 6086 5938 6132 6691
refl 5904
law 6693
subst 6686 5903 5938 6692 6694
subst 6685 5968 5931 6006 6695
+ 5904 4656
refl 6697
law 6698
subst 6684 5904 5931 6696 6699
subst 5923 6562 6323 6682 6700
subst 5923 6323 5934 6561 6701
subst 5923 5934 5897 6322 6702
subst 5912 4656 17 5921 6703
subst 5902 5904 568 5908 6704
mp 5898 5899 6705
intro 6706
mp 5895 1117 6707
intro 6708
gen 6709
mp 5889 1117 6710
intro 6711
dne 6712
mp 5886 1117 6713
intro 6714
gen 6715
mp 521 5881 6716
intro 6717
dne 6718
mp 535 5875 6719
intro 6720
intro 6721
intro 6722
gen 6723
gen 6724
gen 6725
gen 6726
gen 6727
mp 545 5868 6728
intro 6729
* 127 112
+ 6731 17
* 722 6732
+ 112 6733
= 6734 1
* 5 112
* 1 6736
* 17 112
* 1 6738
* 112 112
* 17 6740
* 1 6741
+ 17 6738
+ 5 6743
+ 6742 6744
+ 6739 6745
+ 6737 6746
+ 64 6747
* 5 6732
+ 6749 112
* 6750 617
+ 6751 17
= 1 6752
= 6752 1
+ 6742 6743
+ 6739 6755
+ 6737 6756
+ 64 6757
+ 6758 5
* 5 17
* 17 127
* 5 6761
* 112 127
* 5 6763
* 127 127
* 112 6765
* 5 6766
+ 112 6763
+ 6767 6768
+ 6764 6769
+ 6762 6770
+ 6760 6771
+ 6772 17
= 6773 1
+ 6757 5
+ 64 6775
+ 6771 17
+ 6760 6777
+ 6760 1
= 6778 6779
= 6777 1
+ 6756 5
+ 6737 6782
+ 6770 17
+ 6762 6784
+ 6762 1
= 6785 6786
= 6784 1
+ 6755 5
+ 6739 6789
+ 6769 17
+ 6764 6791
+ 6764 1
= 6792 6793
= 6791 1
+ 6743 5
+ 6742 6796
+ 6768 17
+ 6767 6798
+ 6767 1
= 6799 6800
= 6798 1
+ 5 6738
+ 17 6803
+ 112 25
+ 17 113
= 6805 6806
all 6523
spec 34 17 1117
spec 6808 5 6809
spec 6807 6738 6810
+ 6738 5
+ 17 6812
+ 6763 17
+ 112 6814
= 6815 113
+ 6763 1
+ 1 6763
= 6817 6818
spec 15 6738 1117
spec 6819 5 6820
refl 6813
law 6822
subst 6816 6812 6803 6821 6823
+ 6768 1
+ 112 6817
= 6825 6826
+ 3557 1
= 6828 6521
all 6829
spec 23 17 1117
spec 6830 6738 6831
spec 6827 5 6832
subst 6802 6813 6804 6824 6833
subst 6802 6804 6744 6811 6834
refl 6797
law 6836
subst 6801 6796 6744 6835 6837
+ 6769 1
+ 6767 6825
= 6839 6840
* 420 420
* 127 6842
* 17 6843
+ 6844 5
+ 6845 1
+ 6844 8
= 6846 6847
all 6848
spec 23 6742 1117
spec 6849 6743 6850
spec 6841 5 6851
subst 6795 6797 6745 6838 6852
refl 6790
law 6854
subst 6794 6789 6745 6853 6855
+ 6770 1
+ 6764 6839
= 6857 6858
* 17 5924
+ 6860 5
+ 6861 1
+ 6860 8
= 6862 6863
all 6864
spec 23 6739 1117
spec 6865 6755 6866
spec 6859 5 6867
subst 6788 6790 6746 6856 6868
refl 6783
law 6870
subst 6787 6782 6746 6869 6871
+ 6771 1
+ 6762 6857
= 6873 6874
* 112 420
* 17 6876
+ 6877 5
+ 6878 1
+ 6877 8
= 6879 6880
all 6881
spec 23 6737 1117
spec 6882 6756 6883
spec 6875 5 6884
subst 6781 6783 6747 6872 6885
refl 6776
law 6887
subst 6780 6775 6747 6886 6888
+ 6772 1
+ 6760 6873
= 6890 6891
+ 6812 1
+ 6738 8
= 6893 6894
all 6895
spec 23 64 1117
spec 6896 6757 6897
spec 6892 5 6898
subst 6774 6776 6748 6889 6899
= 6752 42
= 6751 1
+ 6739 17
+ 64 6903
+ 51 112
* 6904 6905
+ 6764 112
+ 6760 6907
* 6908 6244
= 6909 1
+ 64 6737
+ 6911 6756
+ 6760 6762
+ 6913 1
+ 6760 6786
= 6914 6915
spec 6896 6737 6897
spec 6916 6756 6917
* 64 6905
* 6903 6905
+ 6919 6920
* 6760 6244
* 6907 6244
+ 6922 6923
= 6924 1
+ 6911 6920
+ 6913 6923
= 6927 6914
= 6923 1
+ 6739 6742
+ 6930 6743
+ 6764 6767
+ 6932 1
+ 6764 6800
= 6933 6934
spec 6865 6742 6866
spec 6935 6743 6936
* 6739 6905
* 17 6905
+ 6938 6939
* 6764 6244
* 112 6244
+ 6941 6942
= 6943 1
+ 6930 6939
+ 6932 6942
= 6946 6933
= 6942 1
+ 6099 6738
* 112 51
+ 6950 6763
= 6951 6818
spec 53 17 1117
refl 6949
law 6954
subst 6952 6099 17 6953 6955
* 112 287
+ 6950 309
= 6957 6958
* 127 8
* 127 5
+ 6961 6608
= 6960 6962
all 6963
spec 74 17 1117
spec 6964 51 6965
spec 6959 112 6966
subst 6948 6949 6743 6956 6967
refl 6945
law 6969
subst 6947 6939 6743 6968 6970
+ 1 6942
= 6943 6972
= 6941 1
* 6739 51
* 6739 112
+ 6975 6976
* 6764 51
* 6764 127
+ 6978 6979
= 6980 1
+ 6739 6976
+ 6764 6979
= 6983 6793
= 6979 1
* 6738 112
* 1 6986
* 6763 127
* 5 6988
= 6989 59
* 6763 1
* 112 6608
= 6991 6992
* 6961 1
* 127 59
= 6994 6995
all 6996
spec 86 17 1117
spec 6997 112 6998
spec 6993 112 6999
refl 6987
law 7001
subst 6990 6986 6741 7000 7002
* 6764 1
* 5 6991
= 7004 7005
spec 85 6738 6605
spec 7006 112 7007
subst 6985 6987 6742 7003 7008
refl 6982
law 7010
subst 6984 6976 6742 7009 7011
+ 1 6979
= 6980 7013
spec 53 6739 1117
refl 6977
law 7016
subst 7014 6975 6739 7015 7017
subst 6981 6982 6930 7012 7018
* 6764 287
+ 6978 7004
= 7020 7021
* 6860 8
* 6860 5
* 6860 1
+ 7024 7025
= 7023 7026
all 7027
spec 74 6739 1117
spec 7028 51 7029
spec 7022 112 7030
subst 6974 6977 6930 7019 7031
refl 6940
law 7033
subst 6973 6938 6930 7032 7034
subst 6944 6945 6931 6971 7035
* 6907 1
+ 7004 309
= 7037 7038
* 6861 1
+ 7025 59
= 7040 7041
all 7042
spec 80 6739 1117
spec 7043 17 7044
spec 7039 6905 7045
subst 6929 6940 6931 7036 7046
subst 6929 6931 6756 6937 7047
refl 6926
law 7049
subst 6928 6920 6756 7048 7050
+ 1 6923
= 6924 7052
= 6922 1
* 64 51
* 64 112
+ 7055 7056
* 6760 51
* 6760 127
+ 7058 7059
= 7060 1
+ 64 7056
+ 6760 7059
= 7063 6779
* 6760 1
* 5 70
= 7065 7066
spec 85 5 6605
spec 7067 112 7068
refl 7062
law 7070
subst 7064 7056 6737 7069 7071
+ 1 7059
= 7060 7073
spec 53 64 1117
refl 7057
law 7076
subst 7074 7055 64 7075 7077
subst 7061 7062 6911 7072 7078
* 6760 287
+ 7058 7065
= 7080 7081
* 6738 8
* 6738 5
* 6738 1
+ 7084 7085
= 7083 7086
all 7087
spec 74 64 1117
spec 7088 51 7089
spec 7082 112 7090
subst 7054 7057 6911 7079 7091
refl 6921
law 7093
subst 7053 6919 6911 7092 7094
subst 6925 6926 6912 7051 7095
* 6908 1
+ 7065 7037
= 7097 7098
* 6812 1
+ 7085 59
= 7100 7101
all 7102
spec 80 64 1117
spec 7103 6903 7104
spec 7099 6905 7105
subst 6910 6921 6912 7096 7106
subst 6910 6912 6758 6918 7107
* 6904 354
* 6908 617
= 7110 7097
= 617 1
+ 112 51
spec 6501 51 6502
= 1 6276
= 6276 1
+ 112 0
s 7117
= 6283 193
add0 112
law 7120
refl 7118
law 7122
subst 7119 7117 112 7121 7123
addS 112 0
law 7125
subst 7116 7118 354 7124 7126
refl 7113
law 7128
subst 7115 7113 354 7127 7129
subst 7112 7113 6905 7114 7130
refl 7109
law 7132
subst 7111 354 6905 7131 7133
* 1 617
= 6751 7135
= 6750 1
+ 64 6739
+ 7138 17
+ 6760 6764
+ 7140 1
+ 6760 6793
= 7141 7142
spec 6896 6739 6897
spec 7143 17 7144
= 6750 3741
= 6749 1
* 1 6803
* 5 25
+ 6760 59
= 7149 7150
spec 73 5 6150
spec 7151 6738 7152
= 6749 59
= 6732 1
= 6732 42
= 6608 6600
spec 66 112 1117
spec 7157 17 7158
refl 501
law 7160
subst 7156 404 6738 7159 7161
subst 7155 6812 6803 6821 7162
refl 504
law 7164
subst 7154 501 6803 7163 7165
subst 7147 7148 7138 7153 7166
refl 505
law 7168
subst 7146 504 7138 7167 7169
subst 7137 7139 6904 7145 7170
refl 506
law 7172
subst 7136 505 6904 7171 7173
subst 6902 7109 6906 7134 7174
subst 6902 6906 6758 7108 7175
refl 507
law 7177
subst 6901 506 6758 7176 7178
subst 6754 6759 6748 6900 7179
subst 6753 507 6748 7180 7178
+ 6742 6803
+ 6739 7182
+ 6737 7183
+ 64 7184
+ 17 7185
+ 17 6763
+ 6767 7187
+ 6764 7188
+ 6762 7189
+ 6760 7190
+ 112 7191
= 7192 1
+ 17 7184
+ 64 7194
+ 112 7190
+ 6760 7196
= 7197 6779
= 7196 1
+ 17 7183
+ 6737 7200
+ 112 7189
+ 6762 7202
= 7203 6786
= 7202 1
+ 17 7182
+ 6739 7206
+ 112 7188
+ 6764 7208
= 7209 6793
= 7208 1
+ 6742 6804
+ 112 7187
+ 6767 7213
= 7214 6800
refl 7212
law 7216
subst 7215 6804 6744 6811 7217
+ 112 6800
+ 6767 113
= 7219 7220
spec 6808 6742 6809
spec 7221 6803 7222
subst 7211 7212 6745 7218 7223
refl 7207
law 7225
subst 7210 7206 6745 7224 7226
+ 112 6793
+ 6764 113
= 7228 7229
spec 6808 6739 6809
spec 7230 7182 7231
subst 7205 7207 6746 7227 7232
refl 7201
law 7234
subst 7204 7200 6746 7233 7235
+ 112 6786
+ 6762 113
= 7237 7238
spec 6808 6737 6809
spec 7239 7183 7240
subst 7199 7201 6747 7236 7241
refl 7195
law 7243
subst 7198 7194 6747 7242 7244
+ 112 6779
+ 6760 113
= 7246 7247
spec 6808 64 6809
spec 7248 7184 7249
subst 7193 7195 6748 7245 7250
= 6734 113
= 6733 1
* 1 112
+ 1 7254
+ 51 7255
* 7256 6803
* 5 127
+ 5 7258
+ 51 7259
* 7260 7187
= 7261 1
+ 6737 6930
+ 64 7263
+ 6803 7264
+ 6762 6932
+ 6760 7266
+ 7187 7267
= 7268 1
+ 6742 6738
+ 6739 7270
+ 6737 7271
+ 64 7272
+ 5 7273
+ 6767 6763
+ 6764 7275
+ 6762 7276
+ 6760 7277
+ 17 7278
= 7279 1
+ 5 7272
+ 64 7281
+ 17 7277
+ 6760 7283
= 7284 6779
= 7283 1
+ 5 7271
+ 6737 7287
+ 17 7276
+ 6762 7289
= 7290 6786
= 7289 1
+ 5 7270
+ 6739 7293
+ 17 7275
+ 6764 7295
= 7296 6793
+ 17 6800
+ 6767 25
= 7298 7299
spec 6354 6742 6355
spec 7300 6738 7301
refl 7294
law 7303
subst 7297 7293 7182 7302 7304
+ 17 6793
+ 6764 25
= 7306 7307
spec 6354 6739 6355
spec 7308 7270 7309
subst 7292 7294 7183 7305 7310
refl 7288
law 7312
subst 7291 7287 7183 7311 7313
+ 17 6786
+ 6762 25
= 7315 7316
spec 6354 6737 6355
spec 7317 7271 7318
subst 7286 7288 7184 7314 7319
refl 7282
law 7321
subst 7285 7281 7184 7320 7322
+ 17 6779
+ 6760 25
= 7324 7325
spec 6354 64 6355
spec 7326 7272 7327
subst 7280 7282 7185 7323 7328
+ 6738 7264
+ 5 7330
+ 6763 7267
+ 17 7332
= 7333 25
= 7332 1
+ 6738 7263
+ 64 7336
+ 6763 7266
+ 6760 7338
= 7339 6779
= 7338 1
+ 6738 6930
+ 6737 7342
+ 6763 6932
+ 6762 7344
= 7345 6786
= 7344 1
+ 6738 6742
+ 6739 7348
+ 6763 6767
+ 6764 7350
= 7351 6793
spec 6819 6742 6820
refl 7349
law 7354
subst 7352 7348 7270 7353 7355
+ 6763 6793
+ 6764 6817
= 7357 7358
+ 5924 8
+ 5924 1
+ 5 7361
= 7360 7362
all 7363
spec 34 6738 1117
spec 7364 6739 7365
spec 7359 6742 7366
subst 7347 7349 7271 7356 7367
refl 7343
law 7369
subst 7346 7342 7271 7368 7370
+ 6763 6786
+ 6762 6817
= 7372 7373
spec 7364 6737 7365
spec 7374 6930 7375
subst 7341 7343 7272 7371 7376
refl 7337
law 7378
subst 7340 7336 7272 7377 7379
+ 6763 6779
+ 6760 6817
= 7381 7382
spec 7364 64 7365
spec 7383 7263 7384
subst 7335 7337 7273 7380 7385
refl 7331
law 7387
subst 7334 7330 7273 7386 7388
+ 7187 1
+ 17 6817
= 7390 7391
spec 6002 6738 6003
spec 7392 7264 7393
subst 7269 7331 7274 7389 7394
subst 7269 7274 7185 7329 7395
* 51 6803
* 7255 6803
+ 7397 7398
* 51 7187
* 7259 7187
+ 7400 7401
= 7402 1
+ 6803 7398
+ 7187 7401
= 7405 7390
= 7401 1
+ 6737 6742
+ 7138 7408
+ 6762 6767
+ 7140 7410
= 7411 1
+ 6739 7408
+ 64 7413
+ 6764 7410
+ 6760 7415
= 7416 6779
+ 6764 6786
+ 6762 6793
= 7418 7419
+ 6860 1
+ 5 7421
= 6863 7422
all 7423
spec 34 6739 1117
spec 7424 6737 7425
spec 7420 6742 7426
refl 7414
law 7428
subst 7417 7413 7263 7427 7429
spec 7143 7408 7144
subst 7412 7414 7264 7430 7431
* 7254 6803
+ 7148 7433
* 5 7187
* 7258 7187
+ 7435 7436
= 7437 1
+ 7138 7433
+ 7140 7436
= 7440 7141
= 7436 1
* 7254 5
* 7254 6738
+ 7443 7444
* 7258 17
* 7258 6763
+ 7446 7447
= 7448 1
+ 6737 7444
+ 6762 7447
= 7451 6786
= 7447 1
* 112 6738
* 1 7454
* 127 6763
* 5 7456
= 7457 59
= 7456 1
* 404 112
* 6731 127
= 7461 6600
refl 7460
law 7463
subst 7462 404 6738 7159 7464
= 1 7461
* 6731 1
* 127 309
= 7467 7468
all 6622
spec 86 112 1117
spec 7470 17 7471
spec 7469 112 7472
subst 7466 7460 7454 7473 7464
subst 7459 7460 6986 7465 7474
subst 7459 6986 6741 7000 7475
refl 7455
law 7477
subst 7458 7454 6741 7476 7478
* 7258 1
* 5 6608
= 7480 7481
spec 85 112 6605
spec 7482 6738 7483
subst 7453 7455 6742 7479 7484
refl 7450
law 7486
subst 7452 7444 6742 7485 7487
+ 1 7447
= 7448 7489
= 7446 1
* 1 148
* 5 146
= 7493 59
spec 7157 5 7158
refl 7492
law 7496
subst 7494 148 6736 7495 7497
spec 7482 5 7483
subst 7491 7492 6737 7498 7499
refl 7445
law 7501
subst 7490 7443 6737 7500 7502
subst 7449 7450 7408 7488 7503
* 7258 25
+ 7446 7480
= 7505 7506
* 17 420
* 7508 8
* 7508 5
* 7508 1
+ 7510 7511
= 7509 7512
all 7513
spec 74 7254 1117
spec 7514 5 7515
spec 7507 6738 7516
subst 7442 7445 7408 7504 7517
refl 7439
law 7519
subst 7441 7433 7408 7518 7520
+ 1 7436
= 7437 7522
refl 7434
law 7524
subst 7523 7148 7138 7153 7525
subst 7438 7439 7409 7521 7526
* 7259 1
+ 59 7480
= 7528 7529
spec 79 7254 6175
spec 7530 6803 7531
subst 7407 7434 7409 7527 7532
subst 7407 7409 7264 7432 7533
refl 7404
law 7535
subst 7406 7398 7264 7534 7536
+ 1 7401
= 7402 7538
= 7400 1
* 51 6738
+ 218 7541
* 51 6763
+ 2503 7543
= 7544 1
+ 5 7541
+ 17 7543
= 7547 25
spec 56 6738 1117
refl 7546
law 7550
subst 7548 7541 6738 7549 7551
+ 1 7543
= 7544 7553
spec 56 5 1117
refl 7542
law 7556
subst 7554 218 5 7555 7557
subst 7545 7546 6803 7552 7558
* 51 25
+ 2503 55
= 7560 7561
* 51 8
+ 218 55
= 7563 7564
all 7565
spec 74 51 1117
spec 7566 5 7567
spec 7562 6738 7568
subst 7540 7542 6803 7559 7569
refl 7399
law 7571
subst 7539 7397 6803 7570 7572
subst 7403 7404 7265 7537 7573
* 7260 1
+ 55 7528
= 7575 7576
spec 6267 7255 6268
spec 7577 6803 7578
subst 7262 7399 7265 7574 7579
subst 7262 7265 7185 7396 7580
* 7256 501
* 7260 6732
= 7583 7575
refl 7582
law 7585
subst 7584 501 6803 7163 7586
* 1 6732
= 6733 7588
= 722 1
+ 7255 51
+ 7259 51
= 7592 1
+ 51 7254
+ 1 7594
+ 5 287
+ 51 8
= 7596 7597
spec 34 1 1117
spec 33 51 7599
spec 7598 7254 7600
+ 7254 51
+ 1 7602
+ 7258 51
+ 5 7604
= 7605 8
+ 7258 1
+ 1 7258
= 7607 7608
spec 15 7254 1117
spec 7609 51 7610
refl 7603
law 7612
subst 7606 7602 7594 7611 7613
+ 7259 1
+ 5 7607
= 7615 7616
spec 22 7254 6045
spec 7617 51 7618
subst 7593 7603 7595 7614 7619
subst 7593 7595 7256 7601 7620
s 7255
= 1 7592
+ 7255 0
s 7624
+ 7259 0
s 7626
= 7627 193
add0 7255
law 7629
refl 7625
law 7631
subst 7628 7624 7255 7630 7632
addS 7255 0
law 7634
subst 7593 7625 7622 7633 7635
refl 7591
law 7637
subst 7623 7591 7622 7636 7638
= 722 193
= 624 1
* 6905 1
* 6244 5
= 7643 1
+ 55 309
+ 218 6961
= 7646 1
+ 1 309
+ 5 6961
= 7649 8
spec 7157 1 7158
refl 7648
law 7652
subst 7650 309 7254 7651 7653
+ 1 6961
= 7646 7655
refl 7645
law 7657
subst 7656 55 1 1738 7658
subst 7647 7648 7255 7654 7659
* 6244 1
+ 55 6608
= 7661 7662
spec 6267 112 6268
spec 7663 1 7664
subst 7644 7645 7255 7660 7665
= 624 64
refl 359
law 7668
subst 7667 354 6905 7131 7669
subst 7641 7642 7255 7666 7670
refl 500
law 7672
subst 7640 359 7255 7671 7673
subst 7590 7622 7591 7639 7674
subst 7590 7591 7256 7621 7675
refl 502
law 7677
subst 7589 500 7256 7676 7678
subst 7253 7582 7257 7587 7679
subst 7253 7257 7185 7581 7680
refl 503
law 7682
subst 7252 502 7185 7681 7683
subst 6735 7186 6748 7251 7684
subst 6735 6748 507 7181 7685
gen 7686
gen 7687
gen 7688
gen 7689
mp 512 6730 7690
intro 7691
imp 479 5441
all 7693
imp 7694 89
all 7695
imp 7696 89
imp 204 7697
all 7698
spec 7698 1 1117
spec 92 1 1117
mp 92 7700 7701
intro 7702
imp 358 5441
all 7704
imp 7705 89
all 7706
imp 7707 89
imp 435 7708
imp 7698 7709
all 7710
= 7 0
imp 7712 89
all 7713
imp 7714 89
imp 7715 490
all 7716
imp 7717 89
all 7718
imp 7719 89
imp 97 7720
ind 7698
* 6 112
s 7723
* 7724 1
* 238 0
s 7726
= 7725 7727
imp 7728 89
all 7729
imp 7730 89
imp 7715 7731
all 7732
spec 7718 0 1117
spec 181 1 1117
imp 97 186
imp 236 7736
= 721 17
imp 7738 89
all 7739
imp 7740 89
imp 108 2594
imp 7741 7742
all 7743
spec 125 193 1117
spec 7744 0 7745
spec 7737 1 7746
mp 7715 7747 1117
spec 97 1 1117
mp 97 7748 7749
mp 180 7735 7750
intro 7751
dne 7752
intro 7753
gen 7754
mp 7733 7734 7755
intro 7756
intro 7757
mp 7721 7722 7758
spec 4615 5 4616
mp 102 7760 4618
mp 435 7761 1117
mp 204 1117 7762
= 7 617
imp 7764 89
all 7765
imp 7766 89
* 4091 17
s 7768
= 5451 7769
imp 7770 89
all 7771
imp 7772 89
imp 7767 7773
all 7774
imp 7775 89
all 7776
imp 7777 89
* 440 5
= 7779 5663
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
all 7784
= 113 112
imp 7786 89
all 7787
imp 7788 89
* 570 5
= 7790 5674
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
imp 5432 7797
imp 5602 7798
imp 4089 7799
imp 4082 7800
imp 3625 4139
imp 300 7802
all 7803
* 741 5
s 5699
= 7805 7806
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
all 7811
imp 7812 89
imp 435 7813
imp 4220 7814
imp 7804 7815
imp 4135 7816
all 7817
= 287 575
imp 7819 89
all 7820
imp 7821 89
= 59 746
imp 7823 89
all 7824
imp 7825 89
imp 419 7826
imp 300 7827
all 7828
* 774 5
* 3329 1
s 7831
= 7830 7832
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 435 7839
imp 431 7840
imp 7829 7841
imp 7822 7842
all 7843
all 7844
spec 456 112 1117
spec 7845 17 7846
spec 7818 17 7847
spec 7801 5 7848
mp 415 7849 1117
mp 427 7850 1117
spec 92 17 1117
mp 7789 7851 7852
mp 796 7853 1117
= 7 619
imp 7855 89
all 7856
imp 7857 89
* 5804 17
s 7859
= 5836 7860
imp 7861 89
all 7862
imp 7863 89
imp 7858 7864
all 7865
imp 7866 89
all 7867
imp 7868 89
= 7 829
imp 7870 89
all 7871
imp 7872 89
* 4364 1
* 4395 17
s 7875
= 7874 7876
imp 7877 89
all 7878
imp 7879 89
imp 7873 7880
all 7881
imp 7882 89
all 7883
imp 7884 89
* 127 7860
+ 7886 17
* 5804 7887
s 7888
= 5836 7889
imp 7890 89
all 7891
imp 7892 89
imp 7858 7893
all 7894
* 17 5663
+ 7896 1
spec 7883 7897 1117
* 774 1
= 7899 5
imp 7900 89
all 7901
imp 7902 89
s 5914
* 5500 7904
* 112 7904
+ 7906 5
* 4091 7907
s 7908
= 1 7889
* 5804 1
s 7911
* 127 7912
+ 7913 1
* 5804 7914
s 7915
* 5806 7912
= 7916 7917
* 4395 1
s 7919
* 5 7920
+ 7921 1
* 4395 7922
s 7923
* 4395 5
s 7925
* 7926 7920
= 7924 7927
all 7928
spec 467 4091 1117
spec 7929 112 7930
spec 7918 5 7931
refl 7909
law 7933
subst 7910 7909 7905 7932 7934
= 1 127
imp 7936 89
* 5806 7860
= 5836 7938
imp 7939 89
all 7940
imp 7941 89
* 4395 420
s 7943
= 7899 7944
imp 7945 89
all 7946
imp 7947 89
* 7944 5
= 7899 7949
imp 7950 89
all 7951
imp 7952 89
imp 7948 7953
= 5756 17
imp 7955 89
all 7956
imp 7957 89
= 5756 69
imp 7959 89
all 7960
imp 7961 89
imp 7958 7962
all 7963
* 193 568
s 7965
spec 320 7966 1117
spec 7964 5500 7967
spec 7954 7904 7968
= 7 420
imp 7970 89
all 7971
imp 7972 89
= 7874 7944
imp 7974 89
all 7975
imp 7976 89
imp 5833 7977
spec 7978 1 1117
spec 209 127 5384
spec 323 1 1117
spec 322 127 7981
mp 7858 7982 1117
mp 3481 7980 7983
mp 7937 7984 1117
mp 7973 7979 7985
mp 5840 7969 7986
mp 7942 1117 7987
intro 7988
* 4395 112
s 7990
* 7944 7991
= 7874 7992
imp 7993 89
all 7994
imp 7995 89
subst 4851 1 127 1117 4973
* 829 746
s 7998
* 7999 1
= 8000 5
imp 8001 89
all 8002
imp 8003 89
* 7904 5500
= 1 7938
* 5806 1
* 1 5806
= 8007 8008
spec 66 5500 1117
spec 8009 7904 8010
refl 7905
law 8012
subst 8006 7905 8005 8011 8013
* 3299 1
= 8015 7860
imp 8016 89
all 8017
imp 8018 89
= 8000 7991
imp 8020 89
all 8021
imp 8022 89
* 7991 5
= 8000 8024
imp 8025 89
all 8026
imp 8027 89
imp 8023 8028
* 986 779
s 8030
* 8031 1
= 8032 17
imp 8033 89
all 8034
imp 8035 89
= 8032 69
imp 8037 89
all 8038
imp 8039 89
imp 8036 8040
all 8041
spec 320 3270 1117
spec 8042 7904 8043
spec 8029 5500 8044
* 3270 17
= 8046 7904
spec 8017 17 1117
mp 8047 8048 1117
intro 8049
mp 8019 8045 8050
subst 8004 8005 7905 8014 8051
subst 7996 127 1 7997 8052
mp 7942 1117 8053
intro 8054
mp 7937 7989 8055
intro 8056
dne 8057
subst 7903 7905 7909 7935 8058
intro 8059
gen 8060
mp 7895 7898 8061
intro 8062
mp 7885 1117 8063
intro 8064
gen 8065
mp 7782 1117 8066
intro 8067
dne 8068
mp 7869 1117 8069
intro 8070
gen 8071
mp 7785 7854 8072
intro 8073
dne 8074
mp 7778 1117 8075
intro 8076
gen 8077
mp 7696 7763 8078
intro 8079
dne 8080
intro 8081
intro 8082
gen 8083
mp 7711 7759 8084
mp 7699 7703 8085
intro 8086
intro 8087
gen 8088
gen 8089
mp 499 7692 8090
intro 8091
s 148
* 17 8093
+ 8094 5
* 112 8095
s 8096
= 8097 1
* 17 17
* 5 8099
* 1 8100
* 1 17
+ 8102 6760
+ 8101 8103
+ 51 8104
s 404
* 8106 8093
= 1 8107
= 8107 1
+ 51 6760
+ 51 8102
* 8110 8111
+ 51 6738
+ 51 6736
* 8113 8114
= 8115 1
+ 8101 6760
+ 8111 8117
* 5 6741
+ 8119 6738
+ 8114 8120
= 8121 1
+ 8102 8117
+ 51 8123
+ 6736 8120
+ 51 8125
= 8126 287
+ 8119 1
+ 6736 8128
+ 6736 1
+ 8119 8130
= 8129 8131
+ 6761 8
+ 6761 1
+ 5 8134
= 8133 8135
all 8136
spec 34 8102 1117
spec 8137 8101 8138
spec 8132 6760 8139
refl 8124
law 8141
subst 8127 8123 8104 8140 8142
+ 8114 1
+ 51 8130
= 8144 8145
+ 6263 1
= 8147 7597
all 8148
spec 23 51 1117
spec 8149 8102 8150
spec 8146 8117 8151
subst 8122 8124 8105 8143 8152
* 51 8111
* 6760 8111
+ 8154 8155
* 51 8114
* 6738 8114
+ 8157 8158
= 8159 1
+ 8111 8155
+ 8114 8158
= 8162 8144
= 8158 1
+ 6760 8101
+ 6738 1
+ 1 6738
= 8166 8167
spec 15 6760 1117
spec 8168 8101 8169
* 6760 8102
+ 7058 8171
* 6738 51
* 6738 6736
+ 8173 8174
= 8175 1
+ 6760 8171
+ 6738 8174
= 8178 8166
= 8174 1
* 1 8099
* 5 8181
* 5 6740
* 17 8183
= 8184 1
* 64 8099
spec 7067 8099 7068
* 59 8099
* 69 6740
* 1 6740
= 8189 8190
= 70 8102
spec 66 5 1117
spec 8192 1 8193
refl 8188
law 8195
subst 8191 59 64 8194 8196
= 1 8189
* 148 1
* 112 59
= 8199 8200
all 8201
spec 86 5 1117
spec 8202 1 8203
spec 84 8099 8204
subst 8198 8188 8182 8205 8196
subst 8185 8188 8186 8197 8206
subst 8185 8186 8101 8187 8207
* 17 8102
* 5 8209
* 112 6736
* 17 8211
= 8212 70
= 8211 1
* 8102 17
* 6736 1
* 5 309
= 8216 8217
spec 85 17 6605
spec 8218 17 8219
* 70 17
* 148 112
= 8222 7254
= 309 7254
spec 66 17 1117
spec 8224 1 8225
refl 8221
law 8227
subst 8223 70 8102 8226 8228
= 1 8222
spec 6997 1 6998
spec 8201 17 8231
subst 8230 8221 8209 8232 8228
subst 8214 8221 8215 8229 8233
subst 8214 8215 8181 8220 8234
refl 8210
law 8236
subst 8213 8209 8181 8235 8237
* 17 309
= 7085 8239
spec 8202 17 8203
spec 8240 8102 8241
subst 8180 8210 8182 8238 8242
subst 8180 8182 8101 8208 8243
refl 8177
law 8245
subst 8179 8171 8101 8244 8246
+ 1 8174
= 8175 8248
spec 53 6760 1117
refl 8172
law 8251
subst 8249 7058 6760 8250 8252
subst 8176 8177 8165 8247 8253
* 6738 287
+ 8173 7085
= 8255 8256
* 6763 8
* 6763 5
+ 8259 6991
= 8258 8260
all 8261
spec 74 6760 1117
spec 8262 51 8263
spec 8257 8102 8264
subst 8164 8172 8165 8254 8265
subst 8164 8165 8117 8170 8266
refl 8161
law 8268
subst 8163 8155 8117 8267 8269
+ 1 8158
= 8159 8271
= 8157 1
* 51 51
* 51 8102
+ 8274 8275
* 51 6736
+ 8274 8277
= 8278 1
+ 51 8275
+ 51 8277
= 8281 287
spec 56 8102 1117
refl 8280
law 8284
subst 8282 8275 8102 8283 8285
+ 1 8277
= 8278 8287
spec 56 51 1117
refl 8276
law 8290
subst 8288 8274 51 8289 8291
subst 8279 8280 8111 8286 8292
* 51 287
+ 8274 55
= 8294 8295
spec 7566 51 7567
spec 8296 8102 8297
subst 8273 8276 8111 8293 8298
refl 8156
law 8300
subst 8272 8154 8111 8299 8301
subst 8160 8161 8118 8270 8302
* 8113 1
+ 55 7085
= 8304 8305
spec 6267 6760 6268
spec 8306 8111 8307
subst 8116 8156 8118 8303 8308
subst 8116 8118 8105 8153 8309
* 8110 458
* 8113 8093
= 8312 8304
= 8093 1
+ 8102 51
+ 1 6736
= 8130 8316
spec 15 8102 1117
spec 8317 51 8318
s 8102
+ 6736 51
= 1 8321
= 8321 1
+ 8102 0
s 8324
+ 6736 0
s 8326
= 8327 193
add0 8102
law 8329
refl 8325
law 8331
subst 8328 8324 8102 8330 8332
addS 8102 0
law 8334
subst 8323 8325 8320 8333 8335
refl 8315
law 8337
subst 8322 8315 8320 8336 8338
= 8093 193
refl 458
law 8341
subst 8340 70 8102 8226 8342
subst 8314 8320 8315 8339 8343
subst 8314 8315 8111 8319 8344
refl 8311
law 8346
subst 8313 458 8111 8345 8347
* 1 8093
= 8107 8349
= 8106 1
+ 6760 51
spec 8168 51 8169
s 6760
+ 6738 51
= 1 8355
= 8355 1
+ 6760 0
s 8358
+ 6738 0
s 8360
= 8361 193
add0 6760
law 8363
refl 8359
law 8365
subst 8362 8358 6760 8364 8366
addS 6760 0
law 8368
subst 8357 8359 8354 8367 8369
refl 8352
law 8371
subst 8356 8352 8354 8370 8372
= 8106 193
spec 8224 5 8225
refl 463
law 8376
subst 8374 69 6760 8375 8377
subst 8351 8354 8352 8373 8378
subst 8351 8352 8110 8353 8379
refl 464
law 8381
subst 8350 463 8110 8380 8382
subst 8109 8311 8112 8348 8383
subst 8109 8112 8105 8310 8384
subst 8108 464 8105 8385 8382
+ 8104 51
+ 6736 6738
+ 8119 8388
+ 8389 51
= 8390 1
+ 51 8103
+ 8101 8392
+ 8119 287
+ 51 8128
= 8394 8395
* 17 6766
+ 8397 8
+ 8397 1
+ 5 8399
= 8398 8400
all 8401
spec 34 8101 1117
spec 8402 51 8403
spec 8396 8103 8404
+ 8103 51
+ 8101 8406
+ 8388 51
+ 8119 8408
= 8409 8128
= 8408 1
+ 8102 8110
+ 6736 287
= 8413 8145
spec 8137 51 8138
spec 8414 6760 8415
+ 8102 8352
+ 6736 8355
= 8418 8130
refl 8417
law 8420
subst 8419 8352 8110 8353 8421
+ 8388 1
+ 6736 8166
= 8423 8424
+ 6761 5
+ 8426 1
= 8427 8133
all 8428
spec 23 8102 1117
spec 8429 6760 8430
spec 8425 51 8431
subst 8411 8417 8412 8422 8432
subst 8411 8412 8392 8416 8433
refl 8407
law 8435
subst 8410 8406 8392 8434 8436
+ 8389 1
+ 8119 8423
= 8438 8439
+ 8397 5
+ 8441 1
= 8442 8398
all 8443
spec 23 8101 1117
spec 8444 8103 8445
spec 8440 51 8446
subst 8391 8407 8393 8437 8447
subst 8391 8393 8105 8405 8448
s 8104
= 1 8390
+ 8104 0
s 8452
+ 8389 0
s 8454
= 8455 193
add0 8104
law 8457
refl 8453
law 8459
subst 8456 8452 8104 8458 8460
addS 8104 0
law 8462
subst 8391 8453 8450 8461 8463
refl 8387
law 8465
subst 8451 8387 8450 8464 8466
= 8097 193
= 8096 1
* 1 6760
+ 8470 5
+ 1 8471
* 17 8472
* 5 6738
+ 8474 17
+ 5 8475
* 112 8476
= 8477 1
* 17 8471
+ 70 8479
* 112 8475
+ 148 8481
= 8482 1
+ 8102 8479
+ 6736 8481
= 8485 8130
= 8481 1
* 17 8470
+ 8488 69
* 112 8474
+ 8490 404
= 8491 1
+ 8101 69
+ 8119 404
= 8494 8128
refl 8493
law 8496
subst 8495 69 6760 8375 8497
+ 1 404
= 8491 8499
= 8490 1
* 17 6760
* 1 8502
* 5 7454
= 8504 59
= 7454 1
* 6760 17
spec 8240 17 8241
* 69 17
= 7460 7254
refl 8509
law 8511
subst 8510 69 6760 8375 8512
= 1 7460
* 404 1
* 112 70
= 8515 8516
spec 6997 5 6998
spec 8517 17 8518
subst 8514 8509 8502 8519 8512
subst 8506 8509 8507 8513 8520
subst 8506 8507 8100 8508 8521
refl 8503
law 8523
subst 8505 8502 8100 8522 8524
* 8102 6760
spec 8218 6760 8219
* 70 6760
* 148 6738
= 8529 6739
refl 8528
law 8531
subst 8530 70 8102 8226 8532
= 1 8529
spec 8201 6760 8231
subst 8534 8528 8488 8535 8532
subst 8501 8528 8526 8533 8536
subst 8501 8526 8503 8527 8537
subst 8501 8503 8101 8525 8538
refl 8489
law 8540
subst 8500 8488 8101 8539 8541
subst 8492 8493 8117 8498 8542
+ 8474 1
* 112 8544
+ 8490 309
= 8545 8546
spec 6964 8470 6965
spec 8547 5 8548
subst 8487 8489 8117 8543 8549
refl 8484
law 8551
subst 8486 8479 8117 8550 8552
+ 1 8481
= 8482 8554
refl 8480
law 8556
subst 8555 70 8102 8226 8557
subst 8483 8484 8123 8553 8558
spec 6964 1 6965
spec 6112 8471 8560
subst 8478 8480 8123 8559 8561
subst 8478 8123 8104 8140 8562
= 8096 309
= 8095 1
+ 8471 1
+ 8475 5
= 8567 1
+ 8470 13
+ 8474 8
+ 5 8544
= 8570 8571
* 17 6763
+ 8573 8
+ 8573 1
+ 5 8575
= 8574 8576
all 8577
spec 34 8470 1117
spec 8578 1 8579
spec 8572 5 8580
+ 8470 8
+ 8474 18
= 8583 8544
refl 8582
law 8585
subst 8584 8 13 6312 8586
+ 8475 1
+ 8474 25
= 8588 8589
+ 8573 5
+ 8591 1
= 8592 8574
all 8593
spec 23 8470 1117
spec 8594 5 8595
spec 8590 1 8596
subst 8568 8582 8569 8587 8597
subst 8568 8569 8472 8581 8598
= 8095 13
= 8094 1
* 5 8111
* 17 8114
= 8603 1
+ 5 8470
spec 5410 8470 5411
* 5 8102
+ 6096 8607
* 17 6736
+ 6099 8609
= 8610 1
+ 5 8607
+ 17 8609
= 8613 25
= 8609 1
* 64 17
spec 7067 17 7068
* 59 17
* 69 112
= 8619 7254
refl 8618
law 8621
subst 8620 59 64 8194 8622
= 1 8619
spec 84 17 8204
subst 8624 8618 8607 8625 8622
subst 8615 8618 8616 8623 8626
subst 8615 8616 8470 8617 8627
refl 8612
law 8629
subst 8614 8607 8470 8628 8630
+ 1 8609
= 8610 8632
refl 8608
law 8634
subst 8633 6096 5 6122 8635
subst 8611 8612 8605 8631 8636
spec 6129 8102 6130
subst 8604 8608 8605 8637 8638
subst 8604 8605 8471 8606 8639
= 8094 70
refl 459
law 8642
subst 8641 458 8111 8345 8643
subst 8601 8602 8471 8640 8644
refl 460
law 8646
subst 8600 459 8471 8645 8647
subst 8565 8566 8472 8599 8648
refl 461
law 8650
subst 8564 460 8472 8649 8651
subst 8469 8473 8104 8563 8652
refl 462
law 8654
subst 8468 461 8104 8653 8655
subst 8098 8450 8387 8467 8656
subst 8098 8387 8105 8449 8657
subst 8098 8105 464 8386 8658
gen 8659
gen 8660
gen 8661
mp 468 8092 8662
intro 8663
* 2609 5
* 3270 1
s 8666
= 8665 8667
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
all 8672
imp 8673 89
= 58 420
imp 8675 89
all 8676
spec 4088 193 1117
spec 291 1 1117
mp 291 8678 8679
= 113 127
imp 8681 89
all 8682
imp 8683 89
imp 691 186
imp 3931 8685
spec 7744 17 7745
spec 8686 112 8687
+ 193 5
= 8689 17
spec 477 5 1117
+ 6 17
= 8692 1
+ 51 13
+ 168 5
= 1 8695
= 8695 1
+ 51 17
+ 8698 5
= 8699 1
+ 51 18
= 8701 287
refl 7597
law 8703
subst 8702 8 13 6312 8704
+ 8698 1
+ 51 25
= 8706 8707
spec 8149 5 8150
spec 8708 1 8709
subst 8700 7597 8694 8705 8710
= 8695 13
= 168 1
+ 5 51
spec 5410 51 5411
+ 17 51
= 1 8716
= 8716 1
+ 5 0
s 8719
+ 17 0
s 8721
= 8722 193
add0 5
law 8724
refl 8720
law 8726
subst 8723 8719 5 8725 8727
addS 5 0
law 8729
subst 8718 8720 6 8728 8730
refl 8714
law 8732
subst 8717 8714 6 8731 8733
subst 8713 8714 6263 8715 8734
refl 7
law 8736
subst 8712 6 6263 8735 8737
subst 8697 8147 8694 8711 8738
subst 8696 7 8694 8739 8737
+ 287 5
spec 8149 1 8150
spec 8148 5 8742
= 8692 42
= 6 1
+ 1 51
spec 15 1 1117
spec 14 51 8747
= 1 8714
= 8714 1
+ 1 0
s 8751
= 8720 193
add0 1
law 8754
refl 8752
law 8756
subst 8753 8751 1 8755 8757
addS 1 0
law 8759
subst 8750 8752 193 8758 8760
refl 8746
law 8762
subst 8749 8746 193 8761 8763
subst 8745 8746 287 8748 8764
refl 8689
law 8766
subst 8744 193 287 8765 8767
subst 8693 8741 8694 8743 8768
subst 8693 8694 7 8740 8769
subst 8693 7 17 1117 8770
mp 8690 8691 8771
intro 8772
mp 479 8688 8773
mp 8684 8774 1117
mp 5432 8680 8775
* 4242 5
s 8015
= 8777 8778
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
* 2609 1
* 2608 2608
* 2608 8787
s 8788
= 8786 8789
imp 8790 89
all 8791
= 287 2608
imp 8793 89
all 8794
imp 8795 89
spec 402 436 1117
= 287 624
imp 8798 89
all 8799
imp 8800 89
imp 300 8801
imp 5610 8802
spec 307 168 1117
spec 8803 420 8804
mp 5606 8805 5641
mp 4135 8806 1117
mp 8796 8797 8807
* 619 746
s 8809
* 8810 5
s 8000
= 8811 8812
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
* 617 17
* 617 4241
* 8820 8821
+ 8822 5
* 4242 8823
= 8824 8778
imp 8825 89
all 8826
imp 8827 89
* 354 2608
* 2623 8829
+ 8830 1
spec 8817 8831 1117
* 2609 8831
* 3270 8830
s 8834
= 8833 8835
spec 8826 8830 1117
= 8824 1
* 2609 8830
+ 8839 8786
* 4242 8822
+ 8841 8777
= 8842 1
+ 8839 8789
* 4241 4241
* 4241 8845
s 8846
+ 8841 8847
= 8848 1
* 569 8830
s 8850
+ 8839 8851
* 3183 8822
s 8853
+ 8841 8854
= 8855 1
+ 2609 569
* 8857 8830
s 8858
+ 4242 3183
* 8860 8822
s 8861
* 1 8822
s 8863
= 8862 8864
= 1 3299
= 3299 1
+ 354 168
* 8868 568
s 8869
+ 617 354
* 8871 575
s 8872
= 8873 1
+ 2608 569
s 8875
= 1 8860
+ 4242 1
+ 4241 1
s 8879
= 8878 8880
spec 11 2608 1117
spec 8881 569 8882
refl 8857
law 8884
subst 8877 8857 8876 8883 8885
= 8873 193
* 8871 1
+ 627 359
= 8888 8889
+ 619 5
* 8891 1
+ 4847 59
= 8892 8893
all 8894
spec 80 354 1117
spec 8895 168 8896
spec 8890 568 8897
refl 8870
law 8899
subst 8887 8869 8875 8898 8900
subst 8874 8876 8857 8886 8901
* 1 575
s 8903
= 3299 8904
+ 354 17
s 8906
= 1 8871
addS 354 17
law 8909
refl 8868
law 8911
subst 8908 8868 8907 8910 8912
= 619 193
+ 617 112
= 1 8915
refl 8906
law 8917
subst 8916 8906 127 1117 8918
refl 617
law 8920
subst 8914 127 8906 8919 8921
subst 6275 8907 8868 8913 8922
refl 3270
law 8924
subst 8905 617 8868 8923 8925
subst 8867 8870 8857 8902 8926
subst 8866 3270 8857 8927 8925
refl 8859
law 8929
subst 8865 8857 3270 8928 8930
+ 8839 8850
s 8932
+ 8841 8853
s 8934
= 8935 193
= 1 8861
* 8860 1
* 4242 1
* 3183 1
+ 8939 8940
= 8938 8941
+ 8810 5
* 8943 1
* 8810 1
+ 8945 59
= 8944 8946
all 8947
spec 80 2609 1117
spec 8948 569 8949
spec 8942 8830 8950
refl 8858
law 8952
subst 8937 8858 8932 8951 8953
refl 8933
law 8955
subst 8936 8932 8858 8954 8956
addS 8839 8850
law 8958
subst 8856 8933 8859 8957 8959
subst 8856 8859 8835 8931 8960
+ 8841 193
= 8848 8962
= 1 8853
= 8853 1
* 168 2623
* 568 8829
* 8966 8967
* 575 8821
* 1 8969
= 8970 8846
* 354 8820
= 1 8972
= 8972 1
* 354 252
* 617 2327
= 8976 627
refl 8975
law 8978
subst 8977 252 568 1117 8979
+ 8474 6736
+ 6760 8981
+ 5 8982
= 1 8976
= 8976 1
+ 5 6760
* 6905 8986
* 6244 6743
= 8988 1
+ 8986 8981
+ 6743 1
+ 17 8166
= 8991 8992
spec 6002 6760 6003
spec 8993 8981 8994
* 51 8986
* 112 8986
+ 8996 8997
* 51 6743
* 127 6743
+ 8999 9000
= 9001 1
+ 8986 8997
+ 6743 9000
= 9004 8991
= 9000 1
+ 6736 8474
+ 1 6761
= 8134 9008
spec 15 6736 1117
spec 9009 8474 9010
* 112 6760
+ 148 9012
* 127 6738
+ 146 9014
= 9015 1
+ 6736 9012
+ 6761 9014
= 9018 8134
= 9014 1
* 5 404
* 17 6731
= 9022 70
refl 9021
law 9024
subst 9023 404 6738 7159 9025
* 6736 17
* 6761 1
* 17 6608
= 9028 9029
spec 8202 112 8203
spec 9030 17 9031
* 148 17
* 146 112
= 9034 7254
refl 9033
law 9036
subst 9035 148 6736 7495 9037
= 1 9034
* 146 1
* 127 70
= 9040 9041
spec 7470 5 7471
spec 9042 17 9043
subst 9039 9033 9012 9044 9037
subst 9020 9033 9027 9038 9045
subst 9020 9027 9021 9032 9046
subst 9020 9021 8474 9026 9047
refl 9017
law 9049
subst 9019 9012 8474 9048 9050
+ 1 9014
= 9015 9052
refl 9013
law 9054
subst 9053 148 6736 7495 9055
subst 9016 9017 9007 9051 9056
* 127 25
+ 146 6608
= 9058 9059
* 420 8
+ 6610 6260
= 9061 9062
all 9063
spec 74 112 1117
spec 9064 5 9065
spec 9060 6760 9066
subst 9006 9013 9007 9057 9067
subst 9006 9007 8981 9011 9068
refl 9003
law 9070
subst 9005 8997 8981 9069 9071
+ 1 9000
= 9001 9073
= 8999 1
* 51 6760
+ 218 9076
+ 2503 7541
= 9078 1
+ 5 9076
+ 17 7541
= 9081 25
spec 56 6760 1117
refl 9080
law 9084
subst 9082 9076 6760 9083 9085
+ 1 7541
= 9078 9087
refl 9077
law 9089
subst 9088 218 5 7555 9090
subst 9079 9080 8986 9086 9091
spec 7562 6760 7568
subst 9075 9077 8986 9092 9093
refl 8998
law 9095
subst 9074 8996 8986 9094 9096
subst 9002 9003 8990 9072 9097
spec 7663 8986 7664
subst 8989 8998 8990 9098 9099
subst 8989 8990 8983 8995 9100
* 6905 252
* 6244 2327
= 9103 7661
= 2327 1
* 8698 5
* 6905 17
= 9107 1
+ 218 69
+ 2503 404
= 9110 1
+ 5 69
+ 17 404
= 9113 25
refl 9112
law 9115
subst 9114 69 6760 8375 9116
= 9110 8499
refl 9109
law 9119
subst 9118 218 5 7555 9120
subst 9111 9112 8986 9117 9121
= 7642 7645
spec 6267 17 6268
spec 9123 5 9124
subst 9108 9109 8986 9122 9125
= 2327 8102
= 354 1
spec 3742 51 3743
= 1 7113
= 7113 1
= 7118 193
add0 17
law 9133
refl 8722
law 9135
subst 9132 8721 17 9134 9136
addS 17 0
law 9138
subst 9131 8722 168 9137 9139
refl 8716
law 9141
subst 9130 8716 168 9140 9142
subst 9128 8716 8698 9129 9143
refl 252
law 9145
subst 9127 168 8698 9144 9146
subst 9105 9106 8986 9126 9147
refl 9102
law 9149
subst 9104 252 8986 9148 9150
* 1 2327
= 8976 9152
subst 9153 354 6905 7131 8979
subst 8985 9102 8987 9151 9154
subst 8985 8987 8983 9101 9155
subst 8984 8975 8983 9156 8979
+ 5 6736
* 8698 9158
+ 17 6761
* 6905 9160
= 9161 1
+ 6760 8474
+ 9158 9163
+ 6738 8573
+ 9160 9165
= 9166 1
+ 6736 9163
+ 5 9168
+ 6761 9165
+ 17 9170
= 9171 25
= 9170 1
+ 6760 9007
+ 6761 8573
+ 6738 9175
= 9176 8166
refl 9174
law 9178
subst 9177 9007 8981 9011 9179
+ 6761 8166
+ 6738 8134
= 9181 9182
+ 6876 8
+ 6876 1
+ 5 9185
= 9184 9186
all 9187
spec 34 6736 1117
spec 9188 6760 9189
spec 9183 8474 9190
subst 9173 9174 8982 9180 9191
refl 9169
law 9193
subst 9172 9168 8982 9192 9194
+ 9160 1
+ 17 8134
= 9196 9197
spec 6002 6736 6003
spec 9198 9163 9199
subst 9167 9169 8983 9195 9200
* 51 9158
* 17 9158
+ 9202 9203
* 51 9160
* 112 9160
+ 9205 9206
= 9207 1
+ 9158 9203
+ 9160 9206
= 9210 9196
= 9206 1
+ 69 8609
* 112 6761
+ 404 9214
= 9215 1
+ 6760 8609
+ 6738 9214
= 9218 8166
= 9214 1
* 6760 112
spec 8240 112 8241
* 404 127
= 9223 6600
refl 8619
law 9225
subst 9224 69 6760 8375 9226
= 1 9223
spec 8517 112 8518
subst 9228 8619 8609 9229 9226
subst 9220 8619 9221 9227 9230
subst 9220 9221 8474 9222 9231
refl 9217
law 9233
subst 9219 8609 8474 9232 9234
+ 1 9214
= 9215 9236
refl 9213
law 9238
subst 9237 69 6760 8375 9239
subst 9216 9217 9163 9235 9240
* 112 25
+ 404 309
= 9242 9243
spec 6964 5 6965
spec 9244 6736 9245
subst 9212 9213 9163 9241 9246
refl 9209
law 9248
subst 9211 9203 9163 9247 9249
+ 1 9206
= 9207 9251
= 9205 1
+ 218 8277
* 51 6761
+ 2503 9255
= 9256 1
+ 5 8277
+ 17 9255
= 9259 25
spec 56 6736 1117
refl 9258
law 9262
subst 9260 8277 6736 9261 9263
+ 1 9255
= 9256 9265
refl 9254
law 9267
subst 9266 218 5 7555 9268
subst 9257 9258 9158 9264 9269
spec 7562 6736 7568
subst 9253 9254 9158 9270 9271
refl 9204
law 9273
subst 9252 9202 9158 9272 9274
subst 9208 9209 9164 9250 9275
spec 9123 9158 9124
subst 9162 9204 9164 9276 9277
subst 9162 9164 8983 9201 9278
* 8698 2623
* 6905 8820
= 9281 7642
= 8820 1
* 6905 5
* 6244 17
= 9285 1
+ 218 148
+ 2503 146
= 9288 1
+ 5 148
+ 17 146
= 9291 25
refl 9290
law 9293
subst 9292 148 6736 7495 9294
+ 1 146
= 9288 9296
refl 9287
law 9298
subst 9297 218 5 7555 9299
subst 9289 9290 9158 9295 9300
spec 7663 5 7664
subst 9286 9287 9158 9301 9302
= 8820 8102
refl 2623
law 9305
subst 9304 354 6905 7131 9306
subst 9283 9284 9158 9303 9307
refl 9280
law 9309
subst 9282 2623 9158 9308 9310
* 1 8820
= 8972 9312
refl 8966
law 9314
subst 9313 168 8698 9144 9315
subst 8974 9280 9159 9311 9316
subst 8974 9159 8983 9279 9317
subst 8974 8983 8975 9157 9318
subst 8974 8975 2608 8980 9319
subst 8973 8966 2608 9320 9315
* 4241 1
= 9322 8846
= 1 8969
= 8969 1
* 568 354
* 9326 2608
* 575 617
* 9328 4241
* 1 4241
= 9329 9330
* 575 1
= 9332 8903
spec 66 568 1117
spec 9333 354 9334
refl 9327
law 9336
subst 9331 9326 2608 9335 9337
= 1 9329
* 9328 1
* 575 627
= 9340 9341
* 746 5
* 9343 1
* 746 59
= 9344 9345
all 9346
spec 86 568 1117
spec 9347 354 9348
spec 9342 2608 9349
subst 9339 9327 8967 9350 9337
subst 9325 9327 8787 9338 9351
refl 8967
law 9353
subst 9324 8967 8787 9352 9354
refl 8788
law 9356
subst 9323 8787 8967 9355 9357
subst 8971 2608 8966 9321 9358
* 8820 1
* 3183 9360
* 8972 9332
= 9361 9362
* 3229 59
* 746 1
* 624 9365
= 9364 9366
all 9367
* 4843 59
* 1218 70
= 9369 9370
all 9371
all 9372
spec 410 168 1117
spec 9373 568 9374
spec 9368 2623 9375
spec 9363 8829 9376
subst 8965 8968 8788 9359 9377
refl 8850
law 9379
subst 8964 8850 8788 9378 9380
refl 8844
law 9382
subst 8963 8788 8850 9381 9383
subst 8849 8852 8835 8961 9384
+ 8841 1
= 8842 9386
refl 8840
law 9388
subst 9387 8786 8789 1117 9389
subst 8843 8844 8835 9385 9390
+ 8822 1
* 4242 9392
+ 8841 8939
= 9393 9394
* 8810 8
+ 8811 8945
= 9396 9397
all 9398
spec 74 2609 1117
spec 9399 8830 9400
spec 9395 1 9401
subst 8838 8840 8835 9391 9402
mp 8836 8837 9403
intro 9404
mp 8828 8832 9405
intro 9406
mp 8819 1117 9407
intro 9408
gen 9409
mp 8792 8808 9410
intro 9411
dne 9412
mp 8785 1117 9413
intro 9414
gen 9415
mp 8677 8776 9416
intro 9417
dne 9418
mp 8674 1117 9419
intro 9420
gen 9421
mp 434 1117 9422
intro 9423
dne 9424
intro 9425
intro 9426
intro 9427
intro 9428
gen 9429
gen 9430
gen 9431
gen 9432
mp 457 8664 9433
intro 9434
* 6731 69
= 9436 1
* 112 83
* 112 69
* 127 9439
= 9440 1
* 112 7066
* 146 148
= 1 9443
spec 9042 70 9043
refl 406
law 9446
subst 9444 406 9442 9445 9447
= 9440 6608
= 9439 1
* 17 148
= 1 9451
= 9451 1
= 9451 70
refl 7066
law 9455
subst 9454 70 8102 8226 9456
subst 9453 8607 8470 8628 9457
subst 9452 7066 8470 9458 9456
* 17 64
= 9012 1
* 1 69
= 9021 59
refl 9462
law 9464
subst 9463 69 6760 8375 9465
* 8102 5
spec 8218 5 8219
* 70 5
= 9033 8102
refl 9469
law 9471
subst 9470 70 8102 8226 9472
= 1 9033
spec 8201 5 8231
subst 9474 9469 9460 9475 9472
subst 9461 9469 9467 9473 9476
subst 9461 9467 9462 9468 9477
subst 9461 9462 8470 9466 9478
= 9439 309
refl 83
law 9481
subst 9480 59 64 8194 9482
subst 9450 9460 8470 9479 9483
subst 9450 8470 7066 9459 9484
refl 9438
law 9486
subst 9449 83 7066 9485 9487
subst 9441 9442 406 9448 9488
spec 7469 59 7472
subst 9437 9438 406 9489 9490
gen 9491
gen 9492
gen 9493
gen 9494
mp 411 9435 9495
intro 9496
spec 393 1 1117
mp 300 9498 1117
* 168 1
* 17 8099
s 9501
= 9500 9502
imp 9503 89
all 9504
imp 9505 89
s 59
* 6 9507
= 9508 397
spec 9504 9507 1117
s 64
* 193 9511
* 1 1
* 1 9513
s 9514
= 9512 9515
subst 2873 5 193 1117 2875
* 6 5
s 9518
* 2857 9519
= 9520 1
+ 9513 9514
+ 9513 9522
+ 9513 9523
+ 1 9524
+ 1 9525
+ 1 9526
+ 51 9527
+ 51 9528
* 193 193
* 193 9530
s 9531
* 6 6
* 6 9533
s 9534
= 1 9535
= 9535 1
+ 9528 51
+ 395 396
+ 395 9539
+ 395 9540
+ 5 9541
+ 5 9542
+ 5 9543
+ 51 9544
+ 9545 51
= 9546 1
+ 9527 51
+ 51 9548
+ 9544 51
+ 51 9550
= 9551 287
= 9550 1
+ 51 9526
+ 1 9554
spec 7598 9526 7600
+ 9526 51
+ 1 9557
+ 9543 51
+ 5 9559
= 9560 8
= 9559 1
+ 51 9525
+ 1 9563
spec 7598 9525 7600
+ 9525 51
+ 1 9566
+ 9542 51
+ 5 9568
= 9569 8
= 9568 1
+ 51 9524
+ 1 9572
spec 7598 9524 7600
+ 9524 51
+ 1 9575
+ 9541 51
+ 5 9577
= 9578 8
= 9577 1
+ 51 9523
+ 9513 9581
+ 395 287
+ 395 1
+ 51 9584
= 9583 9585
+ 8099 8
+ 8099 1
+ 5 9588
= 9587 9589
all 9590
spec 34 9513 1117
spec 9591 51 9592
spec 9586 9523 9593
+ 9523 51
+ 9513 9595
+ 9540 51
+ 395 9597
= 9598 9584
= 9597 1
+ 51 9522
+ 9513 9601
spec 9586 9522 9593
+ 9522 51
+ 9513 9604
+ 9539 51
+ 395 9606
= 9607 9584
= 9606 1
+ 51 9514
+ 9513 9610
spec 9586 9514 9593
+ 9514 51
+ 9513 9613
+ 396 51
+ 395 9615
= 9616 9584
+ 396 1
+ 1 396
= 9618 9619
spec 15 9514 1117
spec 9620 51 9621
refl 9614
law 9623
subst 9617 9613 9610 9622 9624
+ 9539 1
+ 395 9618
= 9626 9627
+ 8099 5
+ 9629 1
= 9630 9587
all 9631
spec 23 9513 1117
spec 9632 9514 9633
spec 9628 51 9634
subst 9609 9614 9611 9625 9635
subst 9609 9611 9601 9612 9636
refl 9605
law 9638
subst 9608 9604 9601 9637 9639
+ 9540 1
+ 395 9626
= 9641 9642
spec 9632 9522 9633
spec 9643 51 9644
subst 9600 9605 9602 9640 9645
subst 9600 9602 9581 9603 9646
refl 9596
law 9648
subst 9599 9595 9581 9647 9649
+ 9541 1
+ 395 9641
= 9651 9652
spec 9632 9523 9633
spec 9653 51 9654
subst 9580 9596 9582 9650 9655
subst 9580 9582 9572 9594 9656
refl 9576
law 9658
subst 9579 9575 9572 9657 9659
+ 9542 1
+ 5 9651
= 9661 9662
spec 22 9524 6045
spec 9663 51 9664
subst 9571 9576 9573 9660 9665
subst 9571 9573 9563 9574 9666
refl 9567
law 9668
subst 9570 9566 9563 9667 9669
+ 9543 1
+ 5 9661
= 9671 9672
spec 22 9525 6045
spec 9673 51 9674
subst 9562 9567 9564 9670 9675
subst 9562 9564 9554 9565 9676
refl 9558
law 9678
subst 9561 9557 9554 9677 9679
+ 9544 1
+ 5 9671
= 9681 9682
spec 22 9526 6045
spec 9683 51 9684
subst 9553 9558 9555 9680 9685
subst 9553 9555 9528 9556 9686
refl 9549
law 9688
subst 9552 9548 9528 9687 9689
+ 9545 1
+ 51 9681
= 9691 9692
spec 8149 9527 8150
spec 9693 51 9694
subst 9547 9549 9529 9690 9695
s 9528
= 1 9546
+ 9528 0
s 9699
+ 9545 0
s 9701
= 9702 193
add0 9528
law 9704
refl 9700
law 9706
subst 9703 9699 9528 9705 9707
addS 9528 0
law 9709
subst 9547 9700 9697 9708 9710
refl 9538
law 9712
subst 9698 9538 9697 9711 9713
= 9535 193
= 9534 1
+ 1 9513
+ 1 9717
+ 51 9718
* 287 9719
+ 5 395
+ 5 9721
+ 51 9722
* 6263 9723
= 9724 1
+ 1 9523
+ 9719 9726
+ 5 9540
+ 9723 9728
= 9729 1
+ 9718 9726
+ 51 9731
+ 9722 9728
+ 51 9733
= 9734 287
= 9733 1
+ 9717 9726
+ 1 9737
+ 9721 9728
+ 5 9739
= 9740 8
= 9739 1
+ 9513 9726
+ 1 9743
+ 395 9728
+ 5 9745
= 9746 8
+ 395 8
+ 5 9584
= 9748 9749
spec 9591 1 9592
spec 9750 9523 9751
refl 9744
law 9753
subst 9747 9743 9525 9752 9754
+ 9721 1
= 9756 9749
spec 22 9513 6045
spec 9757 9726 9758
subst 9742 9744 9526 9755 9759
refl 9738
law 9761
subst 9741 9737 9526 9760 9762
+ 9722 1
+ 5 9756
= 9764 9765
spec 22 9717 6045
spec 9766 9726 9767
subst 9736 9738 9527 9763 9768
refl 9732
law 9770
subst 9735 9731 9527 9769 9771
+ 9723 1
+ 51 9764
= 9773 9774
spec 8149 9718 8150
spec 9775 9726 9776
subst 9730 9732 9528 9772 9777
* 51 9719
* 1 9719
+ 9779 9780
* 51 9723
* 5 9723
+ 9782 9783
= 9784 1
+ 9719 9780
+ 9723 9783
= 9787 9773
= 9783 1
* 1 9718
+ 52 9790
* 5 9722
+ 6096 9792
= 9793 1
+ 1 9790
+ 5 9792
= 9796 8
= 9792 1
* 1 9717
+ 9513 9799
* 5 9721
+ 395 9801
= 9802 9584
* 5 8
+ 395 59
= 9804 9805
spec 73 1 6150
spec 9806 9513 9807
refl 9800
law 9809
subst 9803 9799 9522 9808 9810
spec 9806 9717 9807
subst 9798 9800 9523 9811 9812
refl 9795
law 9814
subst 9797 9790 9523 9813 9815
+ 1 9792
= 9793 9817
refl 9791
law 9819
subst 9818 52 1 1736 9820
subst 9794 9795 9726 9816 9821
spec 6164 9718 6165
subst 9789 9791 9726 9822 9823
refl 9786
law 9825
subst 9788 9780 9726 9824 9826
+ 1 9783
= 9784 9828
= 9782 1
* 51 9718
+ 8274 9831
* 51 9722
+ 8274 9833
= 9834 1
+ 51 9831
+ 51 9833
= 9837 287
= 9833 1
* 51 9717
+ 55 9840
* 51 9721
+ 218 9842
= 9843 1
+ 1 9840
+ 5 9842
= 9846 8
= 9842 1
* 51 9513
+ 55 9849
* 51 395
+ 218 9851
= 9852 1
+ 1 9849
+ 5 9851
= 9855 8
spec 56 9513 1117
refl 9854
law 9858
subst 9856 9849 9513 9857 9859
+ 1 9851
= 9852 9861
refl 9850
law 9863
subst 9862 55 1 1738 9864
subst 9853 9854 9717 9860 9865
spec 7566 1 7567
spec 7565 9513 9867
subst 9848 9850 9717 9866 9868
refl 9845
law 9870
subst 9847 9840 9717 9869 9871
+ 1 9842
= 9843 9873
refl 9841
law 9875
subst 9874 55 1 1738 9876
subst 9844 9845 9718 9872 9877
spec 7565 9717 9867
subst 9839 9841 9718 9878 9879
refl 9836
law 9881
subst 9838 9831 9718 9880 9882
+ 1 9833
= 9834 9884
refl 9832
law 9886
subst 9885 8274 51 8289 9887
subst 9835 9836 9719 9883 9888
spec 8296 9718 8297
subst 9830 9832 9719 9889 9890
refl 9781
law 9892
subst 9829 9779 9719 9891 9893
subst 9785 9786 9727 9827 9894
spec 6267 1 6268
spec 6266 9719 9896
subst 9725 9781 9727 9895 9897
subst 9725 9727 9528 9778 9898
* 287 9530
* 6263 9533
= 9901 6264
= 9533 1
* 287 287
* 6263 6263
= 9905 1
+ 287 9717
spec 8148 9717 8742
* 1 287
+ 8294 9909
* 51 6263
* 5 6263
+ 9911 9912
= 9913 1
+ 287 9909
+ 6263 9912
= 9916 8147
= 9912 1
+ 52 9513
+ 6096 395
+ 1 395
= 9920 9921
refl 9919
law 9923
subst 9922 52 1 1736 9924
spec 6164 1 6165
subst 9918 9919 9717 9925 9926
refl 9915
law 9928
subst 9917 9909 9717 9927 9929
+ 1 9912
= 9913 9931
= 9911 1
+ 8274 218
= 9934 1
+ 51 55
+ 51 218
= 9937 287
refl 9936
law 9939
subst 9938 55 1 1738 9940
+ 1 218
= 9934 9942
refl 8295
law 9944
subst 9943 8274 51 8289 9945
subst 9935 9936 287 9941 9946
spec 8296 1 8297
subst 9933 8295 287 9947 9948
refl 9910
law 9950
subst 9932 8294 287 9949 9951
subst 9914 9915 9907 9930 9952
spec 6266 287 9896
subst 9906 9910 9907 9953 9954
subst 9906 9907 9719 9908 9955
* 287 193
* 6263 6
= 9958 6264
refl 9957
law 9960
subst 9959 193 287 8765 9961
* 1 6
= 9533 9963
refl 9530
law 9965
subst 9964 193 287 8765 9966
subst 9903 9957 9904 9962 9967
subst 9903 9904 9719 9956 9968
refl 9900
law 9970
subst 9902 9530 9719 9969 9971
* 1 9533
= 9534 9973
refl 9531
law 9975
subst 9974 193 287 8765 9976
subst 9716 9900 9720 9972 9977
subst 9716 9720 9528 9899 9978
refl 9532
law 9980
subst 9715 9531 9528 9979 9981
subst 9537 9697 9538 9714 9982
subst 9537 9538 9529 9696 9983
subst 9536 9532 9529 9984 9981
+ 51 287
+ 51 9717
* 9986 9987
+ 51 6263
+ 51 9721
* 9989 9990
= 9991 1
+ 1 9726
+ 51 9993
+ 9987 9994
+ 5 9728
+ 51 9996
+ 9990 9997
= 9998 1
+ 9717 9994
+ 51 10000
+ 9721 9997
+ 51 10002
= 10003 287
= 10002 1
+ 9513 9994
+ 1 10006
+ 395 9997
+ 5 10008
= 10009 8
= 10008 1
+ 9513 9993
+ 51 10012
+ 395 9996
+ 51 10014
= 10015 287
= 10014 1
spec 9750 9726 9751
subst 10017 9744 9526 9755 10018
refl 10013
law 10020
subst 10016 10012 9526 10019 10021
spec 9586 9993 9593
subst 10011 10013 9554 10022 10023
refl 10007
law 10025
subst 10010 10006 9554 10024 10026
spec 9757 9994 9758
subst 10005 10007 9555 10027 10028
subst 10005 9555 9528 9556 10029
refl 10001
law 10031
subst 10004 10000 9528 10030 10032
+ 9990 1
+ 51 9756
= 10034 10035
spec 8149 9717 8150
spec 10036 9994 10037
subst 9999 10001 9529 10033 10038
* 51 9987
* 287 9987
+ 10040 10041
* 51 9990
* 6263 9990
+ 10043 10044
= 10045 1
+ 9987 10041
+ 9990 10044
= 10048 10034
= 10044 1
+ 1 9522
+ 9987 10051
+ 5 9539
+ 9990 10053
= 10054 1
+ 9717 10051
+ 51 10056
+ 9721 10053
+ 51 10058
= 10059 287
= 10058 1
+ 9513 10051
+ 1 10062
+ 395 10053
+ 5 10064
= 10065 8
spec 9750 9522 9751
refl 10063
law 10068
subst 10066 10062 9726 10067 10069
spec 9757 10051 9758
subst 10061 10063 9993 10070 10071
refl 10057
law 10073
subst 10060 10056 9993 10072 10074
spec 10036 10051 10037
subst 10055 10057 9994 10075 10076
* 1 9987
+ 10040 10078
* 5 9990
+ 10043 10080
= 10081 1
+ 9987 10078
+ 9990 10080
= 10084 10034
= 10080 1
+ 52 9799
+ 6096 9801
= 10088 1
+ 1 9799
+ 5 9801
= 10091 8
refl 10090
law 10093
subst 10092 9799 9522 9808 10094
+ 1 9801
= 10088 10096
refl 10087
law 10098
subst 10097 52 1 1736 10099
subst 10089 10090 10051 10095 10100
spec 6164 9717 6165
subst 10086 10087 10051 10101 10102
refl 10083
law 10104
subst 10085 10078 10051 10103 10105
+ 1 10080
= 10081 10107
= 10043 1
+ 8274 9840
+ 8274 9842
= 10111 1
+ 51 9840
+ 51 9842
= 10114 287
refl 10113
law 10116
subst 10115 9840 9717 9869 10117
= 10111 9873
refl 10110
law 10120
subst 10119 8274 51 8289 10121
subst 10112 10113 9987 10118 10122
spec 8296 9717 8297
subst 10109 10110 9987 10123 10124
refl 10079
law 10126
subst 10108 10040 9987 10125 10127
subst 10082 10083 10052 10106 10128
spec 6266 9987 9896
subst 10050 10079 10052 10129 10130
subst 10050 10052 9994 10077 10131
refl 10047
law 10133
subst 10049 10041 9994 10132 10134
+ 1 10044
= 10045 10136
refl 10042
law 10138
subst 10137 10040 9987 10125 10139
subst 10046 10047 9995 10135 10140
* 9989 1
+ 55 6264
= 10142 10143
spec 6267 287 6268
spec 10144 9987 10145
subst 9992 10042 9995 10141 10146
subst 9992 9995 9529 10039 10147
* 193 1
s 10149
* 9986 10150
* 9989 9519
= 10152 10142
= 9519 1
+ 9717 51
+ 9721 51
= 10156 1
+ 51 9513
+ 1 10158
spec 7598 9513 7600
+ 9513 51
+ 1 10161
+ 395 51
+ 5 10163
= 10164 8
= 9584 9921
spec 15 9513 1117
spec 10166 51 10167
refl 10162
law 10169
subst 10165 10161 10158 10168 10170
spec 9757 51 9758
subst 10157 10162 10159 10171 10172
subst 10157 10159 9987 10160 10173
s 9717
= 1 10156
+ 9717 0
s 10177
+ 9721 0
s 10179
= 10180 193
add0 9717
law 10182
refl 10178
law 10184
subst 10181 10177 9717 10183 10185
addS 9717 0
law 10187
subst 10157 10178 10175 10186 10188
refl 10155
law 10190
subst 10176 10155 10175 10189 10191
= 9519 193
= 9518 1
* 287 1
* 6263 5
= 10196 1
+ 55 9513
+ 218 395
= 10199 9921
refl 10198
law 10201
subst 10200 55 1 1738 10202
spec 6266 1 9896
subst 10197 10198 9717 10203 10204
= 9518 64
refl 10149
law 10207
subst 10206 193 287 8765 10208
subst 10194 10195 9717 10205 10209
refl 10150
law 10211
subst 10193 10149 9717 10210 10212
subst 10154 10175 10155 10192 10213
subst 10154 10155 9987 10174 10214
refl 10151
law 10216
subst 10153 10150 9987 10215 10217
* 1 9519
= 9520 10219
s 193
= 2857 1
+ 287 51
+ 6263 51
= 10224 1
+ 51 8746
+ 51 8714
= 10227 287
refl 10226
law 10229
subst 10228 8746 287 8748 10230
spec 8148 51 8742
subst 10225 10226 9986 10231 10232
s 287
= 1 10224
+ 287 0
s 10236
+ 6263 0
s 10238
= 10239 193
add0 287
law 10241
refl 10237
law 10243
subst 10240 10236 287 10242 10244
addS 287 0
law 10246
subst 10225 10237 10234 10245 10247
refl 10223
law 10249
subst 10235 10223 10234 10248 10250
= 2857 193
refl 10221
law 10253
subst 10252 193 287 8765 10254
subst 10222 10234 10223 10251 10255
subst 10222 10223 9986 10233 10256
* 10221 10150
refl 10258
law 10259
subst 10220 10221 9986 10257 10260
subst 9521 10151 9988 10218 10261
subst 9521 9988 9529 10148 10262
subst 9521 9529 9532 9985 10263
subst 9516 193 5 9517 10264
mp 9509 9510 10265
intro 10266
mp 9506 1117 10267
intro 10268
gen 10269
mp 196 9499 10270
intro 10271
dne 10272
intro 10273
gen 10274
mp 403 9497 10275
intro 10276
spec 198 1 1117
= 0 1
imp 10279 89
imp 300 10280
spec 189 0 1117
spec 10281 1 10282
mp 300 10283 1117
subst 4851 1 0 1117 4973
mp 10279 10284 10285
intro 10286
mp 192 10278 10287
intro 10288
gen 10289
mp 394 10277 10290
intro 10291
imp 381 89
all 10293
= 4636 17
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
imp 672 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
* 193 5
spec 371 10305 1117
spec 10304 17 10306
imp 680 89
all 10308
imp 10309 89
spec 10308 1 1117
imp 4643 680
* 437 1
+ 10313 5
= 10314 568
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
imp 2272 10319
imp 10320 89
imp 10321 2281
all 10322
= 374 575
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
imp 242 10328
imp 10329 89
= 575 244
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
imp 242 10335
imp 10336 89
imp 10330 10337
all 10338
all 10339
spec 385 112 1117
spec 10340 17 10341
spec 10323 5 10342
spec 10312 1 10343
mp 381 10344 1117
mp 251 10311 10345
intro 10346
mp 10310 1117 10347
intro 10348
gen 10349
mp 10294 10307 10350
intro 10351
dne 10352
gen 10353
gen 10354
gen 10355
mp 392 10292 10356
intro 10357
mp 380 1117 4782
intro 10359
dne 10360
mp 242 1117 10361
mp 378 1117 1117
intro 10363
intro 10364
mp 380 1117 10365
intro 10366
dne 10367
spec 520 1 1117
= 420 1
= 1 4795
subst 10371 374 127 1117 4806
subst 10370 374 244 4807 10372
mp 245 10369 10373
intro 10374
mp 522 1117 10375
intro 10376
gen 10377
mp 377 10368 10378
intro 10379
dne 10380
mp 248 10362 10381
intro 10382
intro 10383
gen 10384
gen 10385
gen 10386
gen 10387
mp 386 10358 10388
intro 10389
= 360 168
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
imp 358 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
imp 370 10400
all 10401
= 7 168
imp 10403 89
all 10404
imp 10405 89
+ 9500 5
= 10407 0
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
imp 10406 10412
imp 10413 89
imp 10414 89
all 10415
imp 10416 89
ind 370
+ 58 0
= 10419 0
imp 10420 89
all 10421
imp 10422 89
imp 10423 89
imp 291 10424
imp 10425 89
spec 10415 0 1117
mp 291 1117 8679
* 193 0
+ 10429 0
= 10430 0
spec 10421 0 1117
* 6 0
+ 10433 0
= 10434 1
mul0 193
law 10436
add0 10429
law 10438
subst 10435 10429 0 10437 10439
mp 10431 10432 10440
intro 10441
mp 10423 10428 10442
intro 10443
mp 10426 10427 10444
intro 10445
mp 10417 10418 10446
+ 627 5
= 10448 354
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
imp 7767 10453
imp 10454 89
imp 10455 89
all 10456
imp 10457 89
mp 364 1117 1117
intro 10459
intro 10460
mp 366 1117 10461
intro 10462
dne 10463
+ 4847 5
= 10465 617
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
imp 7858 10470
imp 10471 89
imp 10472 89
all 10473
imp 10474 89
= 6 354
imp 10476 89
= 2543 617
imp 10478 89
all 10479
imp 10480 89
+ 627 168
= 10482 354
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
imp 10481 10487
imp 10488 89
spec 10473 6 1117
imp 8713 89
= 2549 5
imp 10492 89
all 10493
imp 10494 89
imp 10491 10495
imp 2594 10496
spec 210 6 1117
spec 10497 354 10498
mp 3952 10499 1117
mp 10477 10500 1117
mp 10481 1117 10501
+ 359 6
= 10503 168
spec 10484 1 1117
+ 624 168
= 10506 1
s 360
s 4829
= 10509 193
refl 10508
law 10511
subst 10510 360 17 1117 10512
addS 359 5
law 10514
subst 10507 10508 168 10513 10515
mp 10504 10505 10516
intro 10517
mp 10486 10502 10518
intro 10519
mp 10489 10490 10520
intro 10521
mp 10475 1117 10522
intro 10523
+ 627 0
= 10525 354
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
imp 5610 10530
imp 10531 89
spec 10473 0 1117
spec 291 112 1117
mp 5610 1117 10534
* 354 193
+ 10536 0
= 10537 168
spec 10527 193 1117
+ 5278 0
= 10540 1
+ 359 354
= 5119 1
+ 64 1
+ 64 168
= 10544 10545
= 1 617
= 1 168
refl 6
law 10549
subst 10548 6 354 1117 10550
refl 354
law 10552
subst 10547 354 6 10551 10553
+ 58 6
refl 10555
law 10556
subst 10546 6 354 10554 10557
subst 10543 10503 168 10516 10558
mulS 354 1
law 10560
add0 10536
law 10562
subst 10541 10536 10542 10561 10563
subst 10541 10542 168 10559 10564
mp 10538 10539 10565
intro 10566
mp 10529 10535 10567
intro 10568
mp 10532 10533 10569
intro 10570
mp 10475 1117 10571
intro 10572
mp 10477 10524 10573
intro 10574
dne 10575
mp 10475 1117 10576
intro 10577
gen 10578
mp 363 10464 10579
intro 10580
dne 10581
intro 10582
mp 366 1117 5008
intro 10584
dne 10585
mp 358 10583 10586
mp 10458 1117 10587
intro 10588
gen 10589
mp 369 1117 10590
intro 10591
dne 10592
intro 10593
gen 10594
mp 10402 10447 10595
gen 10596
mp 372 10390 10597
intro 10598
= 8 354
imp 10600 89
all 10601
imp 10602 89
imp 10603 339
imp 300 10604
all 10605
imp 10606 343
imp 10607 89
imp 10608 89
imp 300 10609
imp 10610 89
imp 10611 89
all 10612
imp 10613 89
imp 351 10614
all 10615
= 8 0
imp 10617 89
all 10618
imp 10619 89
imp 10620 339
imp 300 10621
all 10622
imp 10623 200
imp 10624 89
imp 10625 89
imp 300 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
ind 351
= 59 168
imp 10633 89
all 10634
imp 10635 89
imp 10620 10636
imp 300 10637
all 10638
imp 102 89
imp 10639 10640
imp 10641 89
imp 10642 89
imp 291 10643
imp 10644 89
spec 10629 193 1117
= 287 0
imp 10647 89
all 10648
imp 10649 89
spec 181 0 1117
imp 108 300
imp 296 10652
all 10653
spec 125 51 1117
spec 10654 1 10655
spec 10653 0 10656
mp 300 10657 1117
mp 10620 10658 1117
mp 10650 10651 10659
intro 10660
dne 10661
intro 10662
intro 10663
gen 10664
mp 10639 1117 10665
mp 102 10666 4618
intro 10667
mp 10642 10428 10668
intro 10669
mp 10645 10646 10670
intro 10671
mp 10631 10632 10672
= 8 617
imp 10674 89
all 10675
imp 10676 89
imp 10677 339
imp 300 10678
all 10679
imp 691 89
imp 10680 10681
imp 10682 89
imp 10683 89
imp 300 10684
imp 10685 89
imp 10686 89
all 10687
imp 10688 89
* 5 168
= 287 10690
imp 10691 89
all 10692
imp 10693 89
* 17 354
= 59 10695
imp 10696 89
all 10697
imp 10698 89
imp 10603 10699
imp 300 10700
all 10701
= 113 10690
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
imp 10702 10707
imp 10708 89
imp 10709 89
imp 10694 10710
imp 10711 89
spec 10687 9963 1117
= 287 168
imp 10714 89
all 10715
imp 10716 89
spec 307 1 1117
spec 306 6 10718
mp 300 10719 1117
spec 291 5 1117
mp 10717 10720 10721
mp 10694 1117 10722
imp 10548 89
= 70 112
imp 10725 89
all 10726
imp 10727 89
= 70 148
imp 10729 89
all 10730
imp 10731 89
imp 10728 10732
spec 320 1 1117
spec 319 5 10734
spec 10733 168 10735
imp 419 472
imp 300 10737
spec 10738 1 1117
mp 300 10739 1117
spec 322 17 7981
spec 209 168 5384
mp 10603 10742 1117
mp 10724 10743 1117
mp 358 10741 10744
mp 335 10740 10745
mp 339 10736 10746
mp 10699 1117 10747
intro 10748
= 64 10690
spec 10697 5 1117
= 8102 10695
subst 4851 1 168 1117 4973
* 1 354
= 359 10754
spec 66 168 1117
spec 10755 5 10756
subst 10752 168 1 10753 10757
mp 10750 10751 10758
intro 10759
mp 10699 1117 10760
intro 10761
mp 10724 10749 10762
intro 10763
dne 10764
intro 10765
intro 10766
gen 10767
mp 10702 1117 10768
= 8 10690
imp 10770 89
all 10771
imp 10772 89
spec 3734 1 3735
spec 5551 9963 10774
mp 121 10775 1117
spec 330 1 1117
spec 329 6 10777
mp 10717 10778 10721
mp 10773 10776 10779
mp 10706 10769 10780
intro 10781
mp 10709 10723 10782
intro 10783
mp 10712 10713 10784
intro 10785
intro 10786
mp 121 1117 1117
intro 10788
intro 10789
mp 344 1117 10790
intro 10791
dne 10792
mp 121 10787 10793
intro 10794
mp 342 1117 1117
intro 10796
intro 10797
mp 344 1117 10798
intro 10799
dne 10800
mp 342 10795 10801
intro 10802
mp 345 1117 1117
intro 10804
intro 10805
mp 347 1117 10806
intro 10807
dne 10808
mp 345 10803 10809
intro 10810
mp 347 1117 3909
intro 10812
dne 10813
mp 300 10811 10814
intro 10815
mp 348 10816 1117
mp 10689 1117 10817
intro 10818
gen 10819
mp 350 1117 10820
intro 10821
dne 10822
intro 10823
gen 10824
mp 10616 10673 10825
gen 10826
mp 353 10599 10827
intro 10828
+ 6099 1
= 10830 69
imp 10831 89
all 10832
imp 10833 89
= 25 6099
imp 10835 89
all 10836
imp 10837 89
= 113 6950
imp 10839 89
all 10840
imp 10841 89
+ 6950 1
= 10843 5
imp 10844 89
all 10845
imp 10846 89
imp 10847 121
imp 10842 10848
spec 5552 6096 5553
spec 10849 59 10850
= 5 6096
spec 5391 6096 5392
= 1 6099
refl 6096
law 10855
subst 10854 6096 5 6122 10856
mp 10852 10853 10857
mp 10838 10851 10858
= 10843 148
imp 10860 89
all 10861
imp 10862 89
imp 300 10863
imp 7789 10864
= 147 6961
imp 10866 89
all 10867
imp 10868 89
imp 108 10869
imp 5602 10870
all 10871
= 3473 112
imp 10873 89
all 10874
imp 10875 89
* 420 17
+ 10877 1
= 10878 148
imp 10879 89
all 10880
imp 10881 89
imp 108 10882
imp 10876 10883
all 10884
all 10885
spec 157 5 1117
spec 10886 5 10887
spec 10872 51 10888
spec 10865 1 10889
mp 3944 10890 3946
mp 300 10891 1117
mp 10834 10859 10892
intro 10893
gen 10894
gen 10895
mp 331 10829 10896
intro 10897
+ 8716 1
= 10899 8714
imp 10900 89
all 10901
imp 10902 89
= 6828 18
imp 10904 89
all 10905
imp 10906 89
imp 10907 5549
all 10908
spec 166 5 1117
spec 10909 1 10910
spec 164 51 10911
= 169 8714
imp 10913 89
all 10914
imp 10915 89
= 10899 168
imp 10917 89
all 10918
imp 10919 89
+ 7113 1
= 10921 354
imp 10922 89
all 10923
imp 10924 89
= 10921 5
imp 10926 89
all 10927
imp 10928 89
imp 2594 10929
imp 10925 10930
+ 6276 1
= 10932 17
imp 10933 89
all 10934
imp 10935 89
= 10932 5
imp 10937 89
all 10938
imp 10939 89
imp 108 10940
imp 10936 10941
all 10942
spec 125 8714 1117
spec 10943 6 10944
spec 10931 8746 10945
= 8714 6
imp 8718 10929
spec 110 8714 1117
spec 10948 6 10949
subst 10548 6 6263 8735 10550
subst 8718 6263 6 10951 8715
mp 10947 10950 10952
mp 10920 10946 10953
= 7 8714
imp 10955 89
all 10956
imp 10957 89
= 721 168
imp 10959 89
all 10960
imp 10961 89
imp 186 2594
imp 10962 10963
spec 3999 193 4000
spec 10964 8746 10965
mp 173 10966 1117
= 193 8746
imp 8745 186
spec 110 193 1117
spec 10969 8746 10970
subst 8749 8746 287 8748 8763
subst 8745 287 8746 10972 8765
mp 10968 10971 10973
mp 10958 10967 10974
mp 10916 10954 10975
mp 10903 10912 10976
intro 10977
gen 10978
gen 10979
mp 324 10898 10980
intro 10981
= 6608 404
imp 10983 89
all 10984
imp 10985 89
* 112 64
= 10987 69
spec 10984 64 1117
* 127 6760
= 10990 1
* 309 5
* 6961 17
= 10993 8102
refl 10992
law 10995
subst 10994 309 17 1117 10996
= 1 10993
spec 7470 1 7471
spec 6996 5 10999
subst 10998 10992 10987 11000 10996
subst 10991 10992 69 10997 11001
mp 10988 10989 11002
intro 11003
mp 10986 1117 11004
intro 11005
gen 11006
mp 312 1117 11007
intro 11008
dne 11009
intro 11010
gen 11011
gen 11012
gen 11013
mp 321 10982 11014
intro 11015
+ 8274 1
= 11017 69
imp 11018 89
all 11019
imp 11020 89
= 287 8274
imp 11022 89
all 11023
imp 11024 89
= 11017 5
imp 11026 89
all 11027
imp 11028 89
imp 11029 300
imp 11025 11030
spec 10654 8274 10655
spec 11031 59 11032
= 51 8274
= 51 1
imp 11035 300
spec 110 51 1117
spec 11036 8274 11037
= 1 8274
refl 8274
law 11040
subst 11039 8274 51 8289 11041
mp 11034 11038 11042
mp 11025 11033 11043
= 11017 148
imp 11045 89
all 11046
imp 11047 89
imp 300 11048
imp 549 11049
= 5621 6961
imp 11051 89
all 11052
imp 11053 89
imp 108 11054
imp 415 11055
all 11056
spec 5636 5 5637
spec 11057 51 11058
spec 11050 1 11059
mp 296 11060 1117
mp 300 11061 1117
mp 11021 11044 11062
intro 11063
intro 11064
gen 11065
gen 11066
mp 308 11016 11067
intro 11068
imp 97 291
spec 175 0 1117
spec 11070 1 11071
mp 97 11072 7749
gen 11073
mp 292 11069 11074
intro 11075
= 51 225
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
imp 223 11081
imp 11082 89
= 51 244
imp 11084 89
all 11085
imp 11086 89
imp 11087 89
imp 242 11088
imp 11089 89
= 51 263
imp 11091 89
all 11092
imp 11093 89
imp 11094 89
imp 261 11095
imp 11096 89
imp 11090 11097
imp 236 11098
all 11099
all 11100
imp 11083 89
imp 11101 11102
imp 11103 89
imp 11104 89
imp 11083 11105
imp 11106 89
imp 11107 89
all 11108
imp 11109 89
spec 284 51 1117
s 8274
= 217 11112
imp 11113 89
all 11114
imp 11115 89
* 1 11112
+ 11117 51
= 51 11118
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
imp 11116 11123
imp 11124 89
* 168 51
s 11126
= 7 11127
imp 11128 89
all 11129
imp 11130 89
* 1 11127
+ 11132 5
= 51 11133
imp 11134 89
all 11135
imp 11136 89
imp 11137 89
imp 11131 11138
imp 11139 89
* 255 51
s 11141
= 254 11142
imp 11143 89
all 11144
imp 11145 89
* 1 11142
+ 11147 252
= 51 11148
imp 11149 89
all 11150
imp 11151 89
imp 11152 89
imp 11146 11153
imp 11154 89
imp 11140 11155
imp 236 11156
all 11157
all 11158
imp 11125 89
imp 11159 11160
imp 11161 89
imp 11162 89
imp 11125 11163
imp 11164 89
spec 11108 51 1117
+ 216 0
= 11167 11112
spec 11114 0 1117
= 11167 1
+ 51 51
= 1 11112
= 11112 1
= 1 11171
= 11171 1
+ 51 0
s 11176
= 11177 193
add0 51
law 11179
refl 11177
law 11181
subst 11178 11176 51 11180 11182
addS 51 0
law 11184
subst 11175 11177 216 11183 11185
refl 11171
law 11187
subst 11174 11171 216 11186 11188
= 11112 193
refl 11112
law 11191
subst 11190 8274 51 8289 11192
subst 11173 216 11171 11189 11193
subst 11172 11112 11171 11194 11192
+ 11171 0
add0 11171
law 11197
= 11167 8751
refl 11167
law 11200
subst 11199 216 11171 11189 11201
subst 11170 11196 11171 11198 11202
subst 11170 11171 11112 11195 11203
mp 11168 11169 11204
intro 11205
mp 11116 1117 11206
* 0 11112
+ 11208 51
= 51 11209
spec 11120 0 1117
= 1 11209
= 11209 1
+ 0 51
spec 3 51 1117
= 11209 8746
= 11208 1
* 0 11171
spec 49 11171 1117
= 11208 48
refl 11208
law 11221
subst 11220 11112 11171 11194 11222
subst 11217 11218 0 11219 11223
refl 11209
law 11225
subst 11216 11208 0 11224 11226
subst 11213 11214 51 11215 11227
subst 11212 11209 51 11228 11226
mp 11210 11211 11229
intro 11230
mp 11122 11207 11231
intro 11232
mp 11125 1117 11233
mp 11159 1117 4012
mp 11125 11235 11233
intro 11236
mp 11162 11234 11237
intro 11238
mp 11165 11166 11239
intro 11240
mp 11110 11111 11241
intro 11242
mp 286 11076 11243
intro 11244
spec 3999 1 4000
spec 7743 5 11246
spec 2838 1 2839
mp 108 11248 1117
mp 187 11249 1117
mp 186 11247 11250
mp 204 11251 1117
mp 3985 3986 11252
intro 11253
dne 11254
intro 11255
intro 11256
gen 11257
gen 11258
mp 215 11245 11259
intro 11260
mp 192 10278 1117
= 618 112
imp 11263 89
all 11264
imp 11265 89
spec 11264 1 1117
+ 617 5
= 11268 1
= 1 133
refl 135
law 11271
subst 11270 135 17 1117 11272
subst 5913 17 135 11273 5920
= 11268 128
+ 51 3741
+ 112 193
+ 127 6
= 1 11278
= 11278 1
+ 112 287
+ 127 6263
= 11282 1
+ 51 113
+ 51 3557
= 11285 287
spec 6501 1 6502
refl 11284
law 11288
subst 11286 113 3741 11287 11289
+ 127 287
+ 51 128
= 11291 11292
spec 6513 51 6514
spec 11293 1 11294
subst 11283 11284 11276 11290 11295
= 11278 128
refl 11277
law 11298
subst 11297 193 287 8765 11299
subst 11280 11281 11276 11296 11300
subst 11279 11277 11276 11301 11299
+ 6905 1
+ 6244 5
= 11304 1
+ 6244 1
= 11306 11292
spec 8149 112 8150
spec 11307 1 11308
subst 11305 11284 11276 11290 11309
= 11268 13
refl 721
law 11312
subst 11311 354 6905 7131 11313
subst 11269 11303 11276 11310 11314
subst 11269 11276 11277 11302 11315
subst 11275 193 5 9517 11316
subst 11269 135 17 11274 11317
mp 7738 11267 11318
intro 11319
mp 11266 1117 11320
intro 11321
gen 11322
mp 196 11262 11323
intro 11324
dne 11325
mp 7741 1117 11326
intro 11327
= 112 1
= 112 113
= 1 7117
refl 8721
law 11332
subst 11331 8721 17 9134 11333
subst 11330 0 1 10285 11334
subst 11329 25 5 1117 11335
mp 37 1117 11336
intro 11337
dne 11338
mp 7741 1117 11339
intro 11340
mp 192 11328 11341
intro 11342
dne 11343
mp 7741 1117 11344
intro 11345
gen 11346
mp 107 1117 11347
intro 11348
dne 11349
intro 11350
intro 11351
gen 11352
gen 11353
mp 211 11261 11354
intro 11355
imp 186 89
= 8 168
imp 11358 89
all 11359
imp 11360 89
imp 11357 11361
all 11362
imp 206 11363
all 11364
imp 97 89
imp 11366 10620
all 11367
ind 206
mp 97 1117 7749
intro 11370
dne 11371
intro 11372
gen 11373
mp 11368 11369 11374
= 25 354
imp 11376 89
all 11377
imp 11378 89
spec 175 1 1117
spec 174 17 11380
imp 10681 419
spec 11382 1 1117
= 618 6
imp 11384 89
all 11385
imp 11386 89
imp 691 11387
spec 175 17 1117
spec 11388 1 11389
mp 121 11390 1117
subst 3996 193 5 9517 11391
mp 7741 1117 11392
intro 11393
mp 343 11383 11394
mp 335 11381 11395
subst 10677 193 5 9517 11396
mp 11379 1117 11397
intro 11398
gen 11399
mp 196 11262 11400
intro 11401
dne 11402
mp 11361 1117 11403
intro 11404
spec 97 6 1117
subst 10603 0 1 10285 11406
mp 11361 1117 11407
intro 11408
mp 192 11405 11409
intro 11410
dne 11411
intro 11412
gen 11413
intro 11414
gen 11415
mp 11365 11375 11416
mp 207 11356 11417
intro 11418
= 193 0
imp 11420 89
= 6 193
imp 11422 89
all 11423
imp 11424 89
imp 11421 11425
imp 198 11426
all 11427
= 0 0
imp 11429 89
= 0 193
imp 11431 89
all 11432
imp 11433 89
imp 11430 11434
ind 198
refl 0
law 11437
mp 11429 1117 11438
intro 11439
dne 11440
intro 11441
mp 11435 11436 11442
= 193 193
spec 11423 1 1117
refl 193
law 11446
mp 11444 11445 11447
intro 11448
intro 11449
intro 11450
gen 11451
mp 11428 11443 11452
mp 199 11419 11453
intro 11454
mp 186 11247 1117
spec 110 1 1117
spec 109 5 11457
subst 2873 5 1 1117 2875
mp 4851 11458 11459
mp 204 11456 11460
mp 3985 3986 11461
intro 11462
intro 11463
gen 11464
gen 11465
mp 190 11455 11466
intro 11467
nz 1
law 11469
+ 5 193
= 11471 8719
+ 1 6
= 11473 8751
= 6 0
imp 11474 11475
+ 1 168
= 11477 13
= 168 5
imp 11478 11479
all 11480
spec 46 193 1117
spec 11481 0 11482
spec 11476 5 11483
+ 17 6
= 11485 1
= 1 8721
refl 8719
law 11488
subst 11487 8719 5 8725 11489
subst 8697 5 8719 11490 1117
+ 17 6263
= 11492 1
+ 17 287
= 11494 8707
spec 6354 51 6355
spec 11495 1 11496
subst 11493 7597 8694 8705 11497
= 11485 25
refl 11471
law 11500
subst 11499 193 287 8765 11501
subst 11486 7596 8694 11498 11502
subst 11486 8694 7 8740 11503
subst 11486 7 8719 11491 11504
mp 11472 11484 11505
mp 11420 11470 11506
mp 89 1117 11507
intro 11508
gen 11509
mp 179 1117 11510
intro 11511
dne 11512
intro 11513
gen 11514
mp 182 11468 11515
intro 11516
spec 10960 1 1117
+ 354 5
= 11519 193
= 1 135
refl 25
law 11522
subst 11521 25 5 1117 11523
subst 2873 5 25 11524 2875
= 11519 1
+ 51 42
s 25
s 135
= 1 11529
= 11529 1
+ 42 51
+ 5 112
+ 11533 51
= 11534 1
+ 1 8698
spec 7598 17 7600
+ 1 8716
+ 5 7113
= 11539 8
refl 11538
law 11541
subst 11540 8716 8698 9129 11542
+ 11533 1
= 11544 6352
spec 22 17 6045
spec 11545 51 11546
subst 11535 11538 11536 11543 11547
subst 11535 11536 11527 11537 11548
s 42
= 1 11534
+ 42 0
s 11552
+ 11533 0
s 11554
= 11555 193
add0 42
law 11557
refl 11553
law 11559
subst 11556 11552 42 11558 11560
addS 42 0
law 11562
subst 11535 11553 11550 11561 11563
refl 11532
law 11565
subst 11551 11532 11550 11564 11566
= 11529 193
spec 3742 1 3743
refl 11528
law 11570
subst 11568 25 42 11569 11571
subst 11531 11550 11532 11567 11572
subst 11531 11532 11527 11549 11573
subst 11530 11528 11527 11574 11571
+ 6905 5
= 11576 1
+ 51 135
= 11578 287
refl 8707
law 11580
subst 11579 25 42 11569 11581
= 11303 11284
spec 8149 17 8150
spec 11583 1 11584
subst 11577 8707 11527 11582 11585
= 11519 13
refl 169
law 11588
subst 11587 168 8698 9144 11589
subst 11526 8706 11527 11586 11590
subst 11526 11527 11528 11575 11591
subst 11520 25 5 11525 11592
mp 170 11518 11593
intro 11594
mp 10962 1117 11595
intro 11596
gen 11597
mp 107 1117 11598
intro 11599
dne 11600
intro 11601
gen 11602
gen 11603
mp 176 11517 11604
intro 11605
spec 130 1 1117
+ 113 5
= 11608 18
= 6828 113
= 3557 112
imp 11610 11611
= 3424 8
= 3423 5
imp 11613 11614
all 11615
spec 40 113 1117
spec 11616 17 11617
spec 11612 5 11618
+ 3557 17
= 11620 1
+ 1 11533
+ 133 5
= 1 11623
= 11623 1
+ 17 127
+ 11626 5
= 11627 1
+ 5 3741
spec 32 112 6370
+ 17 3557
= 11631 25
refl 6352
law 11633
subst 11632 113 3741 11287 11634
+ 11626 1
+ 17 128
= 11636 11637
spec 6002 112 6003
spec 11638 1 11639
subst 11628 6352 11629 11635 11640
subst 11628 11629 11622 11630 11641
= 11623 13
spec 6501 5 6502
refl 159
law 11645
subst 11643 135 11533 11644 11646
subst 11625 11544 11622 11642 11647
subst 11624 159 11622 11648 11646
+ 3741 5
+ 5 127
+ 11651 17
= 11652 1
+ 1 135
+ 5 133
= 11655 8
refl 11654
law 11657
subst 11656 135 11533 11644 11658
+ 11651 1
= 11660 6522
spec 22 112 6045
spec 11661 5 11662
subst 11653 11654 11622 11659 11663
= 11620 42
refl 11608
law 11666
subst 11665 113 3741 11287 11667
subst 11621 11650 11622 11664 11668
subst 11621 11622 159 11649 11669
subst 11621 159 18 1117 11670
mp 11609 11619 11671
mp 114 11607 11672
intro 11673
mp 132 1117 11674
intro 11675
gen 11676
mp 162 1117 11677
intro 11678
dne 11679
intro 11680
gen 11681
gen 11682
gen 11683
mp 167 11606 11684
intro 11685
* 420 112
+ 11687 1
= 11688 146
imp 11689 89
all 11690
imp 11691 89
* 568 127
+ 11693 1
= 11694 11687
imp 11695 89
all 11696
imp 11697 89
+ 6736 6608
+ 11687 11699
= 11700 146
spec 11696 11699 1117
+ 6761 64
+ 11693 11703
= 11704 7254
= 1 5882
refl 531
law 11707
subst 11706 531 127 1117 11708
subst 4797 127 531 11709 4799
* 5882 5
+ 6761 11711
+ 11693 11712
* 5882 1
= 11713 11714
= 1 3557
refl 113
law 11717
subst 11716 113 17 1117 11718
subst 5913 17 113 11719 5920
= 11713 1
+ 6736 6876
+ 5926 11722
+ 64 11723
* 531 113
* 5882 3557
= 1 11726
= 11726 1
+ 5 420
* 11729 3741
+ 17 568
* 11731 11651
= 11732 1
+ 64 6736
+ 5926 6876
+ 11734 11735
+ 6760 6761
* 127 568
+ 5945 11738
+ 11737 11739
= 11740 1
+ 6736 11735
+ 64 11742
+ 6761 11739
+ 6760 11744
= 11745 6779
+ 6761 5972
+ 5945 8134
= 11747 11748
spec 9188 5926 9189
spec 11749 6876 11750
refl 11743
law 11752
subst 11746 11742 11723 11751 11753
+ 11737 1
+ 6760 8134
= 11755 11756
spec 6896 6736 6897
spec 11757 11735 11758
subst 11741 11743 11724 11754 11759
* 5 3741
* 420 3741
+ 11761 11762
* 17 11651
* 568 11651
+ 11764 11765
= 11766 1
+ 11734 11762
+ 11737 11765
= 11769 11755
= 11765 1
+ 6260 11687
+ 6581 11693
= 11773 1
+ 5926 11687
+ 5945 11693
= 11776 5972
spec 6588 112 6589
refl 11775
law 11779
subst 11777 11687 6876 11778 11780
+ 1 11693
= 11773 11782
refl 11772
law 11784
subst 11783 6260 5926 6590 11785
subst 11774 11775 11735 11781 11786
* 568 8
+ 6581 6587
= 11788 11789
* 575 8
* 575 5
+ 11792 9332
= 11791 11793
all 11794
spec 74 420 1117
spec 11795 1 11796
spec 11790 112 11797
subst 11771 11772 11735 11787 11798
refl 11768
law 11800
subst 11770 11762 11735 11799 11801
+ 1 11765
= 11766 11803
= 11764 1
+ 59 6736
+ 69 6761
= 11807 9008
refl 11806
law 11809
subst 11808 59 64 8194 11810
spec 6113 1 6114
spec 72 112 11812
subst 11805 11806 11734 11811 11813
refl 11763
law 11815
subst 11804 11761 11734 11814 11816
subst 11767 11768 11736 11802 11817
* 11731 1
+ 70 6587
= 11819 11820
* 135 1
+ 309 59
= 11822 11823
all 11824
spec 80 5 1117
spec 11825 420 11826
spec 11821 3741 11827
subst 11733 11763 11736 11818 11828
subst 11733 11736 11724 11760 11829
* 11729 113
* 11731 3557
= 11832 11819
refl 11831
law 11834
subst 11833 113 3741 11287 11835
* 1 3557
= 11726 11837
spec 6206 5 6207
refl 11725
law 11840
subst 11838 531 11729 11839 11841
subst 11728 11831 11730 11836 11842
subst 11728 11730 11724 11830 11843
subst 11727 11725 11724 11844 11841
+ 5926 6736
+ 64 11846
+ 6876 11847
+ 5945 6761
+ 6760 11849
+ 11738 11850
= 11851 1
+ 6876 11846
+ 64 11853
+ 11738 11849
+ 6760 11855
= 11856 6779
= 11855 1
+ 6876 6736
+ 5926 11859
+ 11738 6761
+ 5945 11861
= 11862 5972
+ 11738 1
+ 1 11738
= 11864 11865
spec 15 6876 1117
spec 11866 6736 11867
refl 11860
law 11869
subst 11863 11859 11722 11868 11870
+ 11738 5972
+ 5945 11864
= 11872 11873
* 420 575
+ 11875 8
+ 11875 1
+ 5 11877
= 11876 11878
all 11879
spec 34 6876 1117
spec 11880 5926 11881
spec 11874 6736 11882
subst 11858 11860 11723 11871 11883
refl 11854
law 11885
subst 11857 11853 11723 11884 11886
+ 11738 6779
+ 6760 11864
= 11888 11889
spec 11880 64 11881
spec 11890 11846 11891
subst 11852 11854 11724 11887 11892
* 531 1
+ 6736 11894
+ 6876 11895
+ 11738 11712
= 11897 11864
= 11712 1
+ 64 5926
+ 6736 11900
+ 6760 5945
+ 6761 11902
= 11903 1
+ 6736 5926
+ 64 11905
+ 6761 5945
+ 6760 11907
= 11908 6779
spec 9009 5926 9010
refl 11906
law 11911
subst 11909 11905 11846 11910 11912
+ 6761 6779
= 11914 11756
spec 9188 64 9189
spec 11915 5926 11916
subst 11904 11906 11847 11913 11917
= 11712 8134
= 11711 1
* 11729 1
* 11731 5
= 11922 1
+ 59 6260
+ 69 6581
= 11925 1
+ 64 6260
+ 6760 6581
= 11928 6779
refl 11927
law 11930
subst 11929 6260 5926 6590 11931
= 11925 6594
refl 11924
law 11934
subst 11933 59 64 8194 11935
subst 11926 11927 11900 11932 11936
spec 11821 1 11827
subst 11923 11924 11900 11937 11938
= 11711 64
refl 11894
law 11941
subst 11940 531 11729 11839 11942
subst 11920 11921 11900 11939 11943
refl 11895
law 11945
subst 11919 11894 11900 11944 11946
subst 11899 11901 11847 11918 11947
refl 11896
law 11949
subst 11898 11895 11847 11948 11950
+ 1 11712
= 11713 11952
+ 11687 11895
refl 11954
law 11955
subst 11953 11687 6876 11778 11956
subst 11721 11896 11848 11951 11957
subst 11721 11848 11724 11893 11958
subst 11721 11724 11725 11845 11959
subst 11715 113 17 11720 11960
subst 11705 531 127 11710 11961
mp 11701 11702 11962
intro 11963
mp 11698 1117 11964
intro 11965
gen 11966
mp 116 1117 11967
intro 11968
dne 11969
mp 11692 1117 11970
intro 11971
gen 11972
mp 131 1117 11973
intro 11974
dne 11975
intro 11976
intro 11977
gen 11978
gen 11979
gen 11980
gen 11981
mp 158 11686 11982
intro 11983
+ 875 1
= 11985 133
imp 11986 89
all 11987
imp 11988 89
+ 1966 1
= 11990 875
imp 11991 89
all 11992
imp 11993 89
+ 875 8
= 11995 133
spec 11992 8 1117
+ 1966 18
= 11998 3741
+ 5882 1
= 11998 12000
= 11998 1
+ 112 420
+ 5 12003
+ 1 12004
+ 531 113
+ 5882 3557
= 1 12007
= 12007 1
+ 11729 3741
+ 11731 11651
= 12011 1
+ 1 12003
+ 5 12013
spec 32 12003 6370
+ 420 3741
+ 5 12016
+ 568 11651
+ 17 12018
= 12019 25
= 12018 1
+ 1 875
+ 5 1966
= 12023 8
spec 6206 112 6207
refl 12022
law 12026
subst 12024 875 12003 12025 12027
+ 568 8
+ 5 994
= 12029 12030
+ 575 8
+ 5 1761
= 12032 12033
all 12034
spec 34 420 1117
spec 12035 1 12036
spec 12031 112 12037
subst 12021 12022 12013 12028 12038
refl 12017
law 12040
subst 12020 12016 12013 12039 12041
+ 11731 1
+ 17 994
= 12043 12044
spec 6002 420 6003
spec 12045 3741 12046
subst 12012 12017 12014 12042 12047
subst 12012 12014 12005 12015 12048
+ 11729 113
+ 11731 3557
= 12051 12043
refl 12050
law 12053
subst 12052 113 3741 11287 12054
+ 1 3557
= 12007 12056
refl 12006
law 12058
subst 12057 531 11729 11839 12059
subst 12009 12050 12010 12055 12060
subst 12009 12010 12005 12049 12061
subst 12008 12006 12005 12062 12059
+ 12003 13
+ 127 568
+ 12065 6054
= 12066 1
+ 1 11729
+ 112 12068
+ 5 11731
+ 127 12070
= 12071 1
+ 112 11729
+ 1 12073
+ 127 11731
+ 5 12075
= 12076 8
+ 127 25
= 12078 11637
spec 6513 5 6514
spec 12079 420 12080
refl 12074
law 12082
subst 12077 12073 12004 12081 12083
spec 6523 11729 6524
subst 12072 12074 12005 12084 12085
+ 420 13
+ 112 12087
+ 568 6054
+ 127 12089
= 12090 128
= 12089 1
+ 1 531
+ 5 5882
= 12094 8
refl 12093
law 12096
subst 12095 531 11729 11839 12097
spec 12031 5 12037
subst 12092 12093 12068 12098 12099
refl 12088
law 12101
subst 12091 12087 12068 12100 12102
+ 12065 1
+ 127 994
= 12104 12105
+ 531 1
= 12107 6510
all 12108
spec 23 112 1117
spec 12109 420 12110
spec 12106 13 12111
subst 12067 12088 12069 12103 12112
subst 12067 12069 12005 12086 12113
+ 12003 8
+ 12065 18
= 12116 12104
refl 12115
law 12118
subst 12117 8 13 6312 12119
+ 1 18
= 11998 12121
refl 11995
law 12123
subst 12122 875 12003 12025 12124
subst 12002 12115 12064 12120 12125
subst 12002 12064 12005 12114 12126
subst 12002 12005 12006 12063 12127
subst 12001 113 17 11720 12128
subst 11999 531 127 11710 12129
mp 11996 11997 12130
intro 12131
mp 11994 1117 12132
intro 12133
gen 12134
mp 116 1117 12135
intro 12136
dne 12137
mp 11989 1117 12138
intro 12139
gen 12140
mp 131 1117 12141
intro 12142
dne 12143
intro 12144
intro 12145
gen 12146
gen 12147
gen 12148
gen 12149
mp 145 11984 12150
intro 12151
= 6521 17
spec 10874 8 1117
+ 420 18
= 12155 1
= 12155 13
= 1 3423
subst 12158 3557 112 1117 3564
refl 112
law 12160
subst 7936 112 3557 12159 12161
+ 1 11651
+ 3423 5
= 1 12164
= 12164 1
+ 3738 5
= 12167 1
+ 5 4831
spec 32 127 6370
+ 17 531
= 12171 25
spec 6277 1 6278
refl 6522
law 12174
subst 12172 128 4831 12173 12175
+ 3738 1
+ 17 3473
= 12177 12178
spec 6002 127 6003
spec 12179 1 12180
subst 12168 6522 12169 12176 12181
subst 12168 12169 12163 12170 12182
= 12164 13
spec 6277 5 6278
refl 6828
law 12186
subst 12184 3557 11651 12185 12187
subst 12166 11660 12163 12183 12188
subst 12165 6828 12163 12189 12187
+ 127 13
+ 420 6054
= 12192 1
+ 5 3423
= 12194 8
refl 12056
law 12196
subst 12195 3557 11651 12185 12197
all 12031
spec 34 127 1117
spec 12199 1 12200
spec 6512 5 12201
subst 12193 12056 12163 12198 12202
= 12155 3473
refl 6521
law 12205
subst 12204 8 13 6312 12206
subst 12156 12191 12163 12203 12207
subst 12156 12163 6828 12190 12208
subst 12157 3557 112 12162 12209
subst 12156 113 17 11720 12210
mp 12153 12154 12211
intro 12212
mp 10876 1117 12213
intro 12214
gen 12215
mp 116 1117 12216
intro 12217
dne 12218
mp 5549 1117 12219
intro 12220
gen 12221
mp 116 1117 12222
intro 12223
dne 12224
intro 12225
intro 12226
gen 12227
gen 12228
gen 12229
mp 126 12152 12230
intro 12231
= 8719 1
spec 106 0 1117
= 8721 1
subst 12235 5 1 1117 8725
mp 12233 12234 12236
intro 12237
intro 12238
gen 12239
gen 12240
mp 111 12232 12241
intro 12242
= 8746 193
spec 100 51 1117
= 1 6
subst 12246 193 287 8765 11447
subst 8750 287 193 12247 8748
mp 12244 12245 12248
intro 12249
gen 12250
mp 103 12243 12251
intro 12252
spec 95 1 1117
spec 3 1 1117
mp 3 12254 12255
intro 12256
gen 12257
mp 98 12253 12258
intro 12259
= 8751 1
spec 90 0 1117
mp 12261 12262 8755
intro 12263
gen 12264
mp 93 12260 12265
intro 12266
* 69 193
* 5 193
* 17 12269
= 12268 12270
imp 84 12271
all 12272
* 59 0
* 1 0
* 5 12275
= 12274 12276
ind 84
* 69 0
= 12279 1
* 5 0
* 17 0
= 12282 70
= 1 12281
mul0 1
law 12285
refl 12275
law 12287
subst 12284 12275 0 12286 12288
refl 12281
law 12290
subst 12283 0 12275 12289 12291
= 1 12282
mul0 5
law 12294
subst 12293 12281 0 12295 12291
subst 10279 12281 12276 12292 12296
mul0 59
law 12298
subst 12280 0 12276 12297 12299
mp 12277 12278 12300
* 404 6
= 12302 1
+ 82 69
* 404 5
+ 12305 404
= 12306 1
+ 83 69
+ 9439 404
= 12309 1
+ 59 5
* 17 12311
+ 69 17
* 112 12313
= 12314 309
* 17 6
= 1 12316
mulS 5 1
law 12318
refl 12269
law 12320
subst 12317 12269 12311 12319 12321
refl 12312
law 12323
subst 12315 12311 12269 12322 12324
= 1 12314
+ 69 1
* 112 12327
+ 9439 309
= 12328 12329
spec 6964 59 6965
spec 12330 5 12331
subst 12326 12312 12308 12332 12324
subst 12310 12312 12270 12325 12333
= 12306 8499
refl 12304
law 12336
subst 12335 82 83 1117 12337
subst 12307 12308 12270 12334 12338
mulS 69 1
law 12340
subst 12303 12304 12270 12339 12341
intro 12342
gen 12343
mp 12273 12301 12344
gen 12345
gen 12346
mp 87 12267 12347
intro 12348
+ 112 17
* 12350 5
= 12351 1
* 1 18
* 5 12350
= 12354 1
+ 8102 64
+ 6736 6760
= 12357 1
+ 70 64
+ 148 6760
+ 148 1
= 12360 12361
spec 66 1 1117
spec 65 5 12363
refl 12359
law 12365
subst 12362 64 59 12364 12366
+ 1 6760
= 12357 12368
spec 65 17 12363
refl 12356
law 12371
subst 12369 8102 70 12370 12372
subst 12358 12359 77 12367 12373
* 5 113
+ 6736 59
= 12375 12376
spec 73 17 6150
spec 12377 5 12378
subst 12355 12356 77 12374 12379
* 12350 1
* 1 12350
= 12381 12382
spec 66 18 1117
spec 12383 1 12384
subst 12352 12353 77 12380 12385
gen 12386
gen 12387
gen 12388
mp 81 12349 12389
intro 12390
* 17 11471
* 17 193
+ 69 12393
= 12392 12394
imp 72 12395
all 12396
* 5 8751
+ 59 12281
= 12398 12399
ind 72
* 17 8719
= 12402 1
= 69 1
+ 59 0
+ 69 0
= 12406 12327
refl 12405
law 12408
subst 12407 0 12281 12296 12409
= 1 12406
add0 59
law 12412
subst 12411 12405 59 12413 12409
subst 12404 12405 12399 12410 12414
= 12402 70
refl 12398
law 12417
subst 12416 8751 1 8755 12418
subst 12403 59 12399 12415 12419
mp 12400 12401 12420
* 112 11485
= 12422 1
* 17 9
s 18
* 112 12425
= 12426 1
+ 68 17
* 112 18
+ 12429 112
= 12430 1
+ 71 17
+ 404 148
+ 12433 112
= 12434 1
+ 70 17
+ 69 12436
+ 148 112
+ 404 12438
+ 404 1
= 12439 12440
* 112 6
= 1 12442
mulS 17 1
law 12444
refl 12393
law 12446
subst 12443 12393 12436 12445 12447
refl 12437
law 12449
subst 12441 12436 12393 12448 12450
+ 12433 1
+ 404 12361
= 12452 12453
+ 6731 5
+ 12455 1
+ 6731 8
= 12456 12457
all 12458
spec 23 69 1117
spec 12459 70 12460
spec 12454 17 12461
subst 12435 12437 12394 12451 12462
= 12430 3741
refl 12428
law 12465
subst 12464 68 71 1117 12466
subst 12431 12432 12394 12463 12467
mulS 17 8
law 12469
subst 12427 12428 12394 12468 12470
= 12422 309
addS 5 1
law 12473
refl 12392
law 12475
subst 12472 11471 9 12474 12476
subst 12423 12424 12394 12471 12477
intro 12478
gen 12479
mp 12397 12421 12480
gen 12481
gen 12482
mp 75 12391 12483
intro 12484
= 12269 10305
imp 65 12486
all 12487
= 12275 48
ind 65
= 12281 1
* 0 5
= 1 12492
spec 49 1 1117
refl 48
law 12495
subst 12493 48 0 12494 12496
subst 12491 0 48 12497 12286
mp 12489 12490 12498
= 12316 1
= 12313 1
+ 64 5
= 1 2854
spec 62 1 1117
spec 61 5 12504
refl 10305
law 12506
subst 12503 10305 12502 12505 12507
= 12313 42
refl 12311
law 12510
subst 12509 59 64 1117 12511
subst 12501 12502 10305 12508 12512
subst 12500 12311 10305 12513 12319
intro 12514
gen 12515
mp 12488 12499 12516
gen 12517
mp 67 12485 12518
intro 12519
* 6 193
+ 12269 193
= 12521 12522
imp 61 12523
all 12524
+ 12275 0
= 10429 12526
ind 61
= 10433 1
+ 12281 0
= 1 12530
add0 12275
law 12532
refl 12526
law 12534
subst 12531 12526 12275 12533 12535
subst 10279 12275 12526 12536 12289
subst 12529 0 12526 12537 10437
mp 12527 12528 12538
* 168 6
= 12540 1
+ 252 168
= 12542 1
+ 60 6
+ 69 5
+ 12545 168
= 12546 1
+ 60 5
s 12548
+ 12545 17
s 12550
= 12551 1
+ 12311 1
s 12553
+ 12313 5
s 12555
= 12556 1
+ 12311 193
+ 12313 6
= 12559 11473
refl 12558
law 12561
subst 12560 12311 12269 12322 12562
= 1 12559
addS 12311 1
law 12565
subst 12564 12558 12554 12566 12562
subst 12557 12558 12522 12563 12567
= 12551 193
+ 12545 1
+ 12327 5
= 12570 12571
+ 501 1
+ 12440 5
= 12573 12574
all 12575
spec 29 59 1117
spec 12576 1 12577
spec 12572 5 12578
refl 12549
law 12580
subst 12569 12548 12553 12579 12581
subst 12552 12554 12522 12568 12582
addS 60 5
law 12584
subst 12547 12549 12522 12583 12585
= 12542 11477
subst 12587 58 60 1117 10557
subst 12543 12544 12522 12586 12588
mulS 6 1
law 12590
subst 12541 10555 12522 12589 12591
intro 12592
gen 12593
mp 12525 12539 12594
gen 12595
mp 63 12520 12596
intro 12597
* 51 193
= 12599 193
imp 56 12600
all 12601
* 51 0
= 12603 0
ind 56
mul0 51
law 12606
mp 12604 12605 12607
* 51 6
= 12609 1
+ 55 51
+ 218 51
= 12612 1
+ 55 0
s 12614
+ 218 0
s 12616
= 12617 1
s 55
= 219 193
refl 12619
law 12621
subst 12620 55 1 1117 12622
= 12617 193
add0 55
law 12625
refl 12615
law 12627
subst 12624 12614 55 12626 12628
subst 12618 12619 193 12623 12629
addS 55 0
law 12631
subst 12613 12615 193 12630 12632
mulS 51 1
law 12634
subst 12610 12611 193 12633 12635
intro 12636
gen 12637
mp 12602 12608 12638
mp 57 12598 12639
intro 12640
= 6096 1
+ 12275 1
+ 12281 5
= 12644 1
= 12644 13
refl 12643
law 12647
subst 12646 12275 0 12286 12648
subst 12645 2 1 12255 12649
mulS 1 0
law 12651
subst 12642 12643 1 12650 12652
gen 12653
mp 54 12641 12654
intro 12655
* 0 193
= 12657 0
imp 49 12658
all 12659
* 0 0
= 12661 0
ind 49
mul0 0
law 12664
mp 12662 12663 12665
* 0 6
= 12667 1
+ 48 0
+ 12492 0
= 12670 1
add0 48
law 12672
subst 12671 48 0 1117 12673
mulS 0 1
law 12675
subst 12668 12669 0 12674 12676
intro 12677
gen 12678
mp 12660 12666 12679
mp 50 12656 12680
intro 12681
= 113 25
imp 12683 4828
= 128 8
= 127 5
imp 12685 12686
all 12687
spec 40 17 1117
spec 12688 5 12689
spec 12684 1 12690
= 135 1
= 11533 1
spec 14 5 8747
subst 12693 13 8 12694 1117
subst 12692 42 8 12695 11569
mp 36 12691 12696
intro 12697
gen 12698
gen 12699
gen 12700
mp 47 12682 12701
intro 12702
+ 17 193
= 12704 11471
imp 12705 37
imp 38 12706
all 12707
= 8719 8751
imp 12709 104
ind 38
subst 12235 8751 1 8755 1117
subst 2835 8719 1 12712 11490
intro 12713
mp 12710 12711 12714
= 11528 9
inj 25 8
law 12717
+ 112 6
= 12719 1
subst 12720 11471 9 12474 1117
= 1 12719
addS 17 1
law 12723
refl 12704
law 12725
subst 12722 12704 11528 12724 12726
subst 11531 12704 9 12721 12727
mp 12716 12718 12728
mp 36 1117 12729
intro 12730
intro 12731
gen 12732
mp 12708 12715 12733
gen 12734
gen 12735
mp 41 12703 12736
intro 12737
+ 112 18
= 12739 1
+ 12350 5
= 12741 1
+ 6054 1
+ 17 112
+ 12744 1
= 12745 6806
spec 6002 17 6003
spec 12746 1 12747
= 12741 13
spec 3742 5 3743
refl 19
law 12751
subst 12749 18 6054 12750 12752
subst 12742 12743 31 12748 12753
= 1 12741
+ 12350 1
= 12756 6805
spec 6830 5 6831
spec 12757 1 12758
subst 12755 19 20 12759 12752
subst 12740 19 31 12754 12760
gen 12761
gen 12762
gen 12763
mp 35 12738 12764
intro 12765
+ 17 13
+ 135 17
= 1 12768
spec 6830 1 6831
spec 6001 5 12770
refl 26
law 12772
subst 12769 26 12767 12771 12773
= 12739 113
refl 20
law 12776
subst 12775 8 13 6312 12777
subst 12740 12767 26 12774 12778
subst 12742 20 26 12779 12759
gen 12780
gen 12781
gen 12782
mp 30 12766 12783
intro 12784
+ 18 193
+ 17 11471
= 12786 12787
imp 21 12788
all 12789
+ 8 0
+ 5 8751
= 12791 12792
ind 21
+ 18 0
= 12795 1
= 18 25
= 1 8719
refl 8751
law 12799
subst 12798 8751 1 8755 12800
refl 8
law 12802
subst 12797 1 8751 12801 12803
add0 8
law 12805
subst 12796 8 12792 12804 12806
mp 12793 12794 12807
+ 12350 6
= 12809 1
s 19
s 12741
= 12812 1
s 20
s 12739
= 12815 1
+ 17 9
+ 112 12425
= 12818 113
= 1 11485
subst 12820 11471 9 12474 11501
refl 12817
law 12822
subst 12819 9 11471 12821 12823
= 1 12818
addS 17 8
law 12826
subst 12825 12817 12814 12827 12823
subst 12816 12817 12787 12824 12828
= 12812 193
refl 12811
law 12831
subst 12830 19 20 1117 12832
subst 12813 12814 12787 12829 12833
addS 18 1
law 12835
subst 12810 12811 12787 12834 12836
intro 12837
gen 12838
mp 12790 12808 12839
gen 12840
gen 12841
mp 24 12785 12842
intro 12843
= 11471 8689
imp 14 12845
all 12846
= 8751 2
ind 14
= 1 1207
refl 2
law 12851
subst 12850 2 1 12255 12852
subst 12233 1 2 12853 8755
mp 12848 12849 12854
= 12425 1
s 13
= 1 8692
spec 11 1 1117
spec 10 5 12859
subst 12858 8689 12857 12860 8767
= 12425 193
refl 9
law 12863
subst 12862 8 13 1117 12864
subst 12856 12857 8689 12861 12865
subst 11486 9 8689 12866 12474
intro 12867
gen 12868
mp 12847 12855 12869
gen 12870
mp 16 12844 12871
intro 12872
+ 6 193
s 11471
= 12874 12875
imp 10 12876
all 12877
+ 193 0
= 12879 8752
ind 10
+ 6 0
= 12882 1
subst 11422 1 8751 12801 11447
add0 193
law 12885
subst 12883 193 8752 12884 12886
mp 12880 12881 12887
+ 168 6
= 12889 1
s 7
s 8695
= 12892 1
s 9
s 12425
= 12895 193
refl 12894
law 12897
subst 12896 9 11471 12821 12898
= 12892 193
refl 12891
law 12901
subst 12900 7 9 1117 12902
subst 12893 12894 12875 12899 12903
addS 6 1
law 12905
subst 12890 12891 12875 12904 12906
intro 12907
gen 12908
mp 12878 12888 12909
gen 12910
mp 12 12873 12911
intro 12912
+ 0 193
= 12914 193
imp 3 12915
all 12916
+ 0 0
= 12918 0
ind 3
add0 0
law 12921
mp 12919 12920 12922
+ 0 6
= 12924 1
s 2
s 1207
= 12927 193
refl 12926
law 12929
subst 12928 2 1 1117 12930
addS 0 1
law 12932
subst 12925 12926 193 12931 12933
intro 12934
gen 12935
mp 12917 12923 12936
mp 4 12913 12937"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 3 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ n0) + n1) = 0) → False)) → False) → ((Nat.succ 0) = 0)) → ((((∀ n1 : Nat, (((0 + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((0 + n1) = n0) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = 0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n3 * n4) * (Nat.succ 0)) = n2) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ n0) + n1) = 0)) → ((Nat.succ 0) = 0)) ∧ ((∃ n1 : Nat, ((0 + n1) = n0)) → (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((0 + n1) = n0) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = 0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + n3)))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) ∧ (((n3 * n4) * (Nat.succ 0)) = n2)))))))))))) :=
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
