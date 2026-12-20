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
  peanis_table% "v n5
v n3
+ 0 1
v n6
= 2 3
z
s 5
s 6
v n0
+ 7 8
v n1
* 6 10
s 11
= 9 12
bot
imp 13 14
all 15
imp 16 14
v n2
* 8 12
+ 19 6
= 18 20
imp 21 14
all 22
imp 23 14
imp 24 14
imp 17 25
imp 26 14
s 18
+ 28 8
v n11
= 29 30
imp 31 14
all 32
imp 33 14
s 10
+ 35 8
* 28 1
s 37
= 36 38
imp 39 14
all 40
imp 41 14
v n4
* 8 38
+ 44 10
= 43 45
imp 46 14
all 47
imp 48 14
imp 49 14
imp 42 50
imp 51 14
* 28 10
s 53
+ 54 8
s 28
* 56 1
s 57
= 55 58
imp 59 14
all 60
imp 61 14
* 8 58
+ 63 53
= 43 64
imp 65 14
all 66
imp 67 14
imp 68 14
imp 62 69
imp 70 14
imp 52 71
imp 34 72
all 73
all 74
s 0
+ 76 8
v n9
s 78
* 79 10
s 80
= 77 81
imp 82 14
all 83
imp 84 14
* 8 81
+ 86 0
= 18 87
imp 88 14
all 89
imp 90 14
imp 91 14
imp 85 92
imp 93 14
imp 94 14
imp 75 95
imp 96 14
imp 97 14
imp 27 98
imp 99 14
imp 100 14
all 101
imp 102 14
imp 103 14
all 104
imp 105 14
v n10
= 29 107
imp 108 14
all 109
imp 110 14
imp 111 72
all 112
all 113
s 43
+ 115 8
v n8
s 117
* 118 10
s 119
= 116 120
imp 121 14
all 122
imp 123 14
* 8 120
+ 125 43
= 18 126
imp 127 14
all 128
imp 129 14
imp 130 14
imp 124 131
imp 132 14
imp 133 14
imp 114 134
imp 135 14
imp 136 14
imp 27 137
imp 138 14
imp 139 14
all 140
imp 141 14
imp 142 14
all 143
imp 144 14
= 29 117
imp 146 14
all 147
imp 148 14
imp 149 72
all 150
all 151
s 1
+ 153 8
s 3
* 155 10
s 156
= 154 157
imp 158 14
all 159
imp 160 14
* 8 157
+ 162 1
= 18 163
imp 164 14
all 165
imp 166 14
imp 167 14
imp 161 168
imp 169 14
imp 170 14
imp 152 171
imp 172 14
imp 173 14
imp 27 174
imp 175 14
imp 176 14
all 177
imp 178 14
imp 179 14
all 180
imp 181 14
* 10 8
* 183 43
= 184 18
v n7
s 186
+ 187 8
= 188 3
imp 189 14
all 190
imp 191 14
= 43 5
imp 192 193
+ 3 8
= 195 186
imp 196 14
all 197
imp 198 14
+ 78 1
= 200 107
v n15
= 29 202
imp 203 14
all 204
imp 205 14
imp 206 72
all 207
all 208
v n13
s 210
* 211 10
s 212
= 77 213
imp 214 14
all 215
imp 216 14
* 8 213
+ 218 0
= 18 219
imp 220 14
all 221
imp 222 14
imp 223 14
imp 217 224
imp 225 14
imp 226 14
imp 209 227
imp 228 14
imp 229 14
imp 27 230
imp 231 14
imp 232 14
all 233
imp 234 14
imp 235 14
all 236
imp 237 14
v n14
= 29 239
imp 240 14
all 241
imp 242 14
imp 243 72
all 244
all 245
v n12
s 247
* 248 10
s 249
= 116 250
imp 251 14
all 252
imp 253 14
* 8 250
+ 255 43
= 18 256
imp 257 14
all 258
imp 259 14
imp 260 14
imp 254 261
imp 262 14
imp 263 14
imp 246 264
imp 265 14
imp 266 14
imp 27 267
imp 268 14
imp 269 14
all 270
imp 271 14
imp 272 14
all 273
imp 274 14
* 183 117
= 276 18
imp 277 14
imp 182 278
imp 279 14
imp 280 14
imp 275 281
imp 282 14
imp 283 14
imp 238 284
imp 285 14
imp 286 14
imp 201 287
imp 288 14
imp 289 14
all 290
imp 291 14
imp 292 14
all 293
imp 294 14
imp 295 14
all 296
imp 297 14
imp 298 14
all 299
imp 300 14
imp 199 301
imp 302 14
imp 194 303
imp 304 14
imp 185 305
imp 182 306
imp 145 307
imp 106 308
imp 4 309
all 310
all 311
all 312
all 313
all 314
all 315
all 316"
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
v n6
+ 114 1
v n7
= 115 116
imp 117 91
all 118
imp 119 91
v n9
+ 121 88
v n10
= 122 123
s 51
+ 125 1
* 51 5
s 127
= 126 128
imp 129 91
all 130
imp 131 91
* 1 128
+ 133 51
= 17 134
imp 135 91
all 136
imp 137 91
imp 138 91
imp 132 139
imp 140 91
s 17
+ 142 1
v n15
= 143 144
imp 145 91
all 146
imp 147 91
* 142 88
s 149
= 7 150
imp 151 91
all 152
imp 153 91
v n4
* 1 150
+ 156 5
= 155 157
imp 158 91
all 159
imp 160 91
imp 161 91
imp 154 162
imp 163 91
* 142 5
s 165
+ 166 1
s 142
* 168 88
s 169
= 167 170
imp 171 91
all 172
imp 173 91
* 1 170
+ 175 165
= 155 176
imp 177 91
all 178
imp 179 91
imp 180 91
imp 174 181
imp 182 91
imp 164 183
imp 148 184
all 185
all 186
v n5
s 188
+ 189 1
v n13
s 191
* 192 5
s 193
= 190 194
imp 195 91
all 196
imp 197 91
* 1 194
+ 199 188
= 17 200
imp 201 91
all 202
imp 203 91
imp 204 91
imp 198 205
imp 206 91
imp 207 91
imp 187 208
imp 209 91
imp 210 91
imp 141 211
imp 212 91
imp 213 91
all 214
imp 215 91
imp 216 91
all 217
imp 218 91
v n14
= 143 220
imp 221 91
all 222
imp 223 91
imp 224 184
all 225
all 226
s 155
+ 228 1
v n12
s 230
* 231 5
s 232
= 229 233
imp 234 91
all 235
imp 236 91
* 1 233
+ 238 155
= 17 239
imp 240 91
all 241
imp 242 91
imp 243 91
imp 237 244
imp 245 91
imp 246 91
imp 227 247
imp 248 91
imp 249 91
imp 141 250
imp 251 91
imp 252 91
all 253
imp 254 91
imp 255 91
all 256
imp 257 91
v n8
= 143 259
imp 260 91
all 261
imp 262 91
imp 263 184
all 264
all 265
s 88
+ 267 1
s 114
* 269 5
s 270
= 268 271
imp 272 91
all 273
imp 274 91
* 1 271
+ 276 88
= 17 277
imp 278 91
all 279
imp 280 91
imp 281 91
imp 275 282
imp 283 91
imp 284 91
imp 266 285
imp 286 91
imp 287 91
imp 141 288
imp 289 91
imp 290 91
all 291
imp 292 91
imp 293 91
all 294
imp 295 91
* 59 259
= 297 17
imp 298 91
imp 296 299
imp 300 91
imp 301 91
imp 258 302
imp 303 91
imp 304 91
imp 219 305
imp 306 91
imp 307 91
imp 124 308
imp 309 91
imp 310 91
all 311
imp 312 91
imp 313 91
all 314
imp 315 91
imp 316 91
all 317
imp 318 91
imp 319 91
all 320
imp 321 91
imp 120 322
s 116
+ 324 1
= 325 114
imp 326 91
all 327
imp 328 91
= 155 0
imp 329 330
hyp
= 325 116
imp 333 91
all 334
imp 335 91
spec 112 114 332
s 259
+ 338 1
= 339 116
imp 340 91
all 341
imp 342 91
+ 116 1
= 344 5
imp 345 91
all 346
imp 347 91
= 339 5
imp 349 91
all 350
imp 351 91
imp 348 352
imp 343 353
s 121
+ 355 1
= 356 17
imp 357 91
all 358
imp 359 91
= 356 5
imp 361 91
all 362
imp 363 91
imp 98 364
imp 360 365
all 366
spec 106 269 332
spec 367 188 368
spec 354 114 369
mp 329 370 332
+ 188 88
= 372 114
spec 118 88 332
mp 373 374 332
intro 375
mp 120 371 376
mp 336 337 377
intro 378
dne 379
intro 380
mp 331 332 381
+ 259 114
= 383 121
= 190 233
imp 385 91
all 386
imp 387 91
+ 238 188
= 17 389
imp 390 91
all 391
imp 392 91
imp 393 91
imp 388 394
imp 395 91
imp 396 91
imp 227 397
imp 398 91
imp 399 91
imp 141 400
imp 401 91
imp 402 91
all 403
imp 404 91
imp 405 91
all 406
imp 407 91
= 143 191
imp 409 91
all 410
imp 411 91
imp 412 184
all 413
all 414
v n11
s 416
* 417 5
s 418
= 229 419
imp 420 91
all 421
imp 422 91
* 1 419
+ 424 155
= 17 425
imp 426 91
all 427
imp 428 91
imp 429 91
imp 423 430
imp 431 91
imp 432 91
imp 415 433
imp 434 91
imp 435 91
imp 141 436
imp 437 91
imp 438 91
all 439
imp 440 91
imp 441 91
all 442
imp 443 91
= 143 416
imp 445 91
all 446
imp 447 91
imp 448 184
all 449
all 450
* 355 5
s 452
= 268 453
imp 454 91
all 455
imp 456 91
* 1 453
+ 458 88
= 17 459
imp 460 91
all 461
imp 462 91
imp 463 91
imp 457 464
imp 465 91
imp 466 91
imp 451 467
imp 468 91
imp 469 91
imp 141 470
imp 471 91
imp 472 91
all 473
imp 474 91
imp 475 91
all 476
imp 477 91
* 59 116
= 479 17
imp 480 91
imp 478 481
imp 482 91
imp 483 91
imp 444 484
imp 485 91
imp 486 91
imp 408 487
imp 488 91
imp 489 91
imp 384 490
imp 491 91
imp 492 91
all 493
imp 494 91
imp 495 91
all 496
imp 497 91
imp 498 91
all 499
imp 500 91
spec 320 88 332
+ 116 188
= 503 259
= 325 419
imp 505 91
all 506
imp 507 91
+ 424 116
= 17 509
imp 510 91
all 511
imp 512 91
imp 513 91
imp 508 514
imp 515 91
imp 516 91
imp 415 517
imp 518 91
imp 519 91
imp 141 520
imp 521 91
imp 522 91
all 523
imp 524 91
imp 525 91
all 526
imp 527 91
= 143 230
imp 529 91
all 530
imp 531 91
imp 532 184
all 533
all 534
s 123
* 536 5
s 537
= 229 538
imp 539 91
all 540
imp 541 91
* 1 538
+ 543 155
= 17 544
imp 545 91
all 546
imp 547 91
imp 548 91
imp 542 549
imp 550 91
imp 551 91
imp 535 552
imp 553 91
imp 554 91
imp 141 555
imp 556 91
imp 557 91
all 558
imp 559 91
imp 560 91
all 561
imp 562 91
= 143 123
imp 564 91
all 565
imp 566 91
imp 567 184
all 568
all 569
* 338 5
s 571
= 268 572
imp 573 91
all 574
imp 575 91
* 1 572
+ 577 88
= 17 578
imp 579 91
all 580
imp 581 91
imp 582 91
imp 576 583
imp 584 91
imp 585 91
imp 570 586
imp 587 91
imp 588 91
imp 141 589
imp 590 91
imp 591 91
all 592
imp 593 91
imp 594 91
all 595
imp 596 91
* 59 114
= 598 155
imp 599 91
imp 597 600
imp 601 91
imp 602 91
imp 563 603
imp 604 91
imp 605 91
imp 528 606
imp 607 91
imp 608 91
imp 504 609
imp 610 91
imp 611 91
all 612
imp 613 91
imp 614 91
all 615
imp 616 91
spec 499 17 332
+ 114 155
= 619 116
+ 269 1
= 621 538
imp 622 91
all 623
imp 624 91
+ 543 114
= 17 626
imp 627 91
all 628
imp 629 91
imp 630 91
imp 625 631
imp 632 91
imp 633 91
imp 535 634
imp 635 91
imp 636 91
imp 141 637
imp 638 91
imp 639 91
all 640
imp 641 91
imp 642 91
all 643
imp 644 91
= 190 453
imp 646 91
all 647
imp 648 91
+ 458 188
= 17 650
imp 651 91
all 652
imp 653 91
imp 654 91
imp 649 655
imp 656 91
imp 657 91
imp 451 658
imp 659 91
imp 660 91
imp 141 661
imp 662 91
imp 663 91
all 664
imp 665 91
imp 666 91
all 667
imp 668 91
= 143 121
imp 670 91
all 671
imp 672 91
imp 673 184
all 674
all 675
* 324 5
s 677
= 268 678
imp 679 91
all 680
imp 681 91
* 1 678
+ 683 88
= 17 684
imp 685 91
all 686
imp 687 91
imp 688 91
imp 682 689
imp 690 91
imp 691 91
imp 676 692
imp 693 91
imp 694 91
imp 141 695
imp 696 91
imp 697 91
all 698
imp 699 91
imp 700 91
all 701
imp 702 91
* 70 188
= 704 88
imp 705 91
imp 703 706
imp 707 91
imp 708 91
imp 669 709
imp 710 91
imp 711 91
imp 645 712
imp 713 91
imp 714 91
imp 620 715
imp 716 91
imp 717 91
all 718
imp 719 91
spec 615 5 332
= 229 572
imp 722 91
all 723
imp 724 91
+ 577 155
= 17 726
imp 727 91
all 728
imp 729 91
imp 730 91
imp 725 731
imp 732 91
imp 733 91
imp 570 734
imp 735 91
imp 736 91
imp 141 737
imp 738 91
imp 739 91
all 740
imp 741 91
imp 742 91
all 743
imp 744 91
* 59 155
= 746 17
imp 747 91
imp 296 748
imp 749 91
imp 750 91
imp 745 751
imp 752 91
imp 753 91
imp 669 754
imp 755 91
imp 756 91
imp 373 757
imp 758 91
spec 718 1 332
mp 373 332 332
mp 669 332 332
mp 745 332 332
mp 296 332 332
mp 747 764 332
intro 765
mp 750 763 766
intro 767
mp 753 762 768
intro 769
mp 756 761 770
intro 771
mp 759 760 772
intro 773
mp 720 721 774
intro 775
mp 617 618 776
intro 777
mp 501 502 778
intro 779
intro 780
mp 323 382 781
intro 782
intro 783
intro 784
intro 785
intro 786
intro 787
gen 788
gen 789
gen 790
gen 791
gen 792
gen 793
gen 794
intro 795
s 1
= 797 0
nz 1
law 799
+ 5 797
+ 5 0
= 801 802
+ 1 6
+ 1 0
= 804 805
= 6 0
imp 806 807
+ 1 142
= 809 13
= 142 5
imp 810 811
all 812
spec 46 797 332
spec 813 0 814
spec 808 5 815
+ 17 6
= 817 1
+ 142 5
= 819 1
+ 17 0
= 1 821
add0 5
law 823
refl 802
law 825
subst 822 802 5 824 826
subst 820 5 802 827 332
+ 51 13
= 1 819
+ 51 5
+ 831 1
+ 51 17
+ 833 5
= 834 1
+ 51 8
+ 51 18
+ 51 1
= 837 838
= 25 42
spec 15 5 332
spec 840 1 841
refl 836
law 843
subst 839 8 13 842 844
+ 833 1
+ 51 25
= 846 847
= 832 836
all 849
spec 23 51 332
spec 850 5 851
spec 848 1 852
subst 835 836 829 845 853
= 819 13
= 142 1
+ 5 51
spec 840 51 841
+ 17 51
= 1 859
= 859 1
s 802
s 821
= 863 797
refl 862
law 865
subst 864 802 5 824 866
addS 5 0
law 868
subst 861 862 6 867 869
refl 857
law 871
subst 860 857 6 870 872
subst 856 857 831 858 873
refl 7
law 875
subst 855 6 831 874 876
subst 820 832 829 854 877
subst 830 7 829 878 876
+ 5 838
+ 17 831
= 881 1
+ 17 838
= 883 847
+ 88 8
+ 5 89
= 885 886
all 887
spec 34 5 332
spec 888 51 889
spec 884 1 890
subst 882 836 829 845 891
= 817 25
= 6 1
+ 1 51
spec 15 1 332
spec 14 51 896
= 1 857
= 857 1
s 805
= 862 797
add0 1
law 902
refl 900
law 904
subst 901 805 1 903 905
addS 1 0
law 907
subst 899 900 797 906 908
refl 895
law 910
subst 898 895 797 909 911
subst 894 895 838 897 912
refl 801
law 914
subst 893 797 838 913 915
subst 818 880 829 892 916
subst 818 829 7 879 917
subst 818 7 802 828 918
mp 803 816 919
mp 798 800 920
mp 91 332 921
intro 922
gen 923
mp 110 332 924
intro 925
dne 926
intro 927
gen 928
mp 113 796 929
intro 930
+ 155 1
= 932 17
imp 933 91
all 934
imp 935 91
+ 188 1
= 937 88
imp 938 91
all 939
imp 940 91
+ 155 8
= 942 17
spec 939 8 332
+ 188 18
= 945 1
= 1 88
+ 155 5
= 1 948
refl 89
law 950
subst 949 89 17 332 951
refl 17
law 953
subst 947 17 89 952 954
= 945 13
= 1 155
+ 188 17
= 1 958
refl 948
law 960
subst 959 948 88 332 961
refl 88
law 963
subst 957 88 948 962 964
+ 5 155
+ 1 966
+ 948 1
+ 958 5
= 1 969
= 969 1
+ 966 1
+ 17 188
+ 973 5
= 974 1
+ 1 155
+ 5 976
spec 888 1 889
spec 32 155 978
+ 5 932
+ 188 5
+ 17 981
= 982 25
+ 1 188
= 937 984
spec 15 155 332
spec 985 1 986
refl 980
law 988
subst 983 932 976 987 989
+ 973 1
+ 17 937
= 991 992
+ 88 5
+ 994 1
= 995 885
all 996
spec 23 5 332
spec 997 155 998
spec 993 1 999
subst 975 980 977 990 1000
subst 975 977 967 979 1001
= 969 13
spec 985 5 986
refl 968
law 1005
subst 1003 948 966 1004 1006
subst 971 972 967 1002 1007
subst 970 968 967 1008 1006
+ 155 13
+ 5 17
+ 188 1011
= 1012 1
+ 1 948
+ 5 958
= 1015 8
refl 1014
law 1017
subst 1016 948 966 1004 1018
+ 188 8
+ 5 937
= 1020 1021
+ 114 8
+ 5 115
= 1023 1024
all 1025
spec 34 155 332
spec 1026 1 1027
spec 1022 5 1028
subst 1013 1014 967 1019 1029
= 945 937
refl 942
law 1032
subst 1031 8 13 842 1033
subst 946 1010 967 1030 1034
subst 946 967 968 1009 1035
subst 956 948 88 965 1036
subst 946 89 17 955 1037
mp 943 944 1038
intro 1039
mp 941 332 1040
intro 1041
gen 1042
mp 93 332 1043
intro 1044
dne 1045
mp 936 332 1046
intro 1047
gen 1048
mp 93 332 1049
intro 1050
dne 1051
intro 1052
intro 1053
gen 1054
gen 1055
gen 1056
mp 107 931 1057
intro 1058
* 69 797
* 5 797
* 17 1061
= 1060 1062
imp 84 1063
all 1064
* 59 0
* 1 0
* 5 1067
= 1066 1068
ind 84
* 69 0
= 1071 1
= 0 1
* 5 0
* 17 0
= 1075 70
= 1 1074
mul0 1
law 1078
refl 1067
law 1080
subst 1077 1067 0 1079 1081
refl 1074
law 1083
subst 1076 0 1067 1082 1084
= 1 1075
mul0 5
law 1087
subst 1086 1074 0 1088 1084
subst 1073 1074 1068 1085 1089
mul0 59
law 1091
subst 1072 0 1068 1090 1092
mp 1069 1070 1093
* 88 17
* 1095 6
= 1096 1
+ 82 69
* 1095 5
+ 1099 1095
= 1100 1
+ 83 69
* 88 69
+ 1103 1095
= 1104 1
+ 59 5
* 17 1106
+ 69 17
* 88 1108
* 88 1
= 1109 1110
* 17 6
= 1 1112
mulS 5 1
law 1114
refl 1061
law 1116
subst 1113 1061 1106 1115 1117
refl 1107
law 1119
subst 1111 1106 1061 1118 1120
= 1 1109
+ 69 1
* 88 1123
+ 1103 1110
= 1124 1125
* 155 8
* 155 5
* 155 1
+ 1128 1129
= 1127 1130
all 1131
spec 74 17 332
spec 1132 59 1133
spec 1126 5 1134
subst 1122 1107 1102 1135 1120
subst 1105 1107 1062 1121 1136
+ 1 1095
= 1100 1138
refl 1098
law 1140
subst 1139 82 83 332 1141
subst 1101 1102 1062 1137 1142
mulS 69 1
law 1144
subst 1097 1098 1062 1143 1145
intro 1146
gen 1147
mp 1065 1094 1148
gen 1149
gen 1150
mp 87 1059 1151
intro 1152
+ 88 17
* 1154 5
= 1155 1
* 1 18
* 5 1154
= 1158 1
* 1 17
+ 1160 64
* 5 88
* 5 17
+ 1162 1163
= 1164 1
+ 70 64
* 88 5
+ 1167 1163
+ 1167 1
= 1168 1169
spec 66 1 332
spec 65 5 1171
refl 1166
law 1173
subst 1170 64 59 1172 1174
+ 1 1163
= 1164 1176
spec 65 17 1171
refl 1161
law 1179
subst 1177 1160 70 1178 1180
subst 1165 1166 77 1175 1181
* 5 89
+ 1162 59
= 1183 1184
spec 74 1 332
spec 73 17 1186
spec 1185 5 1187
subst 1159 1161 77 1182 1188
* 1154 1
* 1 1154
= 1190 1191
spec 66 18 332
spec 1192 1 1193
subst 1156 1157 77 1189 1194
gen 1195
gen 1196
gen 1197
mp 81 1153 1198
intro 1199
* 17 801
* 17 797
+ 69 1202
= 1201 1203
imp 72 1204
all 1205
* 5 805
+ 59 1074
= 1207 1208
ind 72
* 17 802
= 1211 1
= 69 1
+ 59 0
+ 69 0
= 1215 1123
refl 1214
law 1217
subst 1216 0 1074 1089 1218
= 1 1215
add0 59
law 1221
subst 1220 1214 59 1222 1218
subst 1213 1214 1208 1219 1223
= 1211 70
refl 1207
law 1226
subst 1225 805 1 903 1227
subst 1212 59 1208 1224 1228
mp 1209 1210 1229
* 88 817
= 1231 1
* 17 9
s 18
* 88 1234
= 1235 1
+ 68 17
* 88 18
+ 1238 88
= 1239 1
+ 71 17
+ 1095 1167
+ 1242 88
= 1243 1
+ 70 17
+ 69 1245
+ 1167 88
+ 1095 1247
+ 1095 1
= 1248 1249
* 88 6
= 1 1251
mulS 17 1
law 1253
refl 1202
law 1255
subst 1252 1202 1245 1254 1256
refl 1246
law 1258
subst 1250 1245 1202 1257 1259
+ 1242 1
+ 1095 1169
= 1261 1262
* 155 88
+ 1264 5
+ 1265 1
+ 1264 8
= 1266 1267
all 1268
spec 23 69 332
spec 1269 70 1270
spec 1263 17 1271
subst 1244 1246 1203 1260 1272
+ 1 88
= 1239 1274
refl 1237
law 1276
subst 1275 68 71 332 1277
subst 1240 1241 1203 1273 1278
mulS 17 8
law 1280
subst 1236 1237 1203 1279 1281
= 1231 1110
addS 5 1
law 1284
refl 1201
law 1286
subst 1283 801 9 1285 1287
subst 1232 1233 1203 1282 1288
intro 1289
gen 1290
mp 1206 1230 1291
gen 1292
gen 1293
mp 75 1200 1294
intro 1295
* 797 5
= 1061 1297
imp 65 1298
all 1299
= 1067 48
ind 65
= 1074 1
* 0 5
= 1 1304
spec 49 1 332
refl 48
law 1307
subst 1305 48 0 1306 1308
subst 1303 0 48 1309 1079
mp 1301 1302 1310
= 1112 1
= 1108 1
+ 64 5
* 6 17
= 1 1315
spec 62 1 332
spec 61 5 1317
refl 1297
law 1319
subst 1316 1297 1314 1318 1320
= 1108 42
refl 1106
law 1323
subst 1322 59 64 332 1324
subst 1313 1314 1297 1321 1325
subst 1312 1106 1297 1326 1115
intro 1327
gen 1328
mp 1300 1311 1329
gen 1330
mp 67 1296 1331
intro 1332
* 6 797
+ 1061 797
= 1334 1335
imp 61 1336
all 1337
* 797 0
+ 1067 0
= 1339 1340
ind 61
* 6 0
= 1343 1
+ 1074 0
= 1 1345
add0 1067
law 1347
refl 1340
law 1349
subst 1346 1340 1067 1348 1350
subst 1073 1067 1340 1351 1082
mul0 797
law 1353
subst 1344 0 1340 1352 1354
mp 1341 1342 1355
* 142 6
= 1357 1
+ 58 6
+ 165 142
= 1360 1
+ 60 6
+ 69 5
+ 1363 142
= 1364 1
+ 60 5
s 1366
+ 1363 17
s 1368
= 1369 1
+ 1106 1
s 1371
+ 1108 5
s 1373
= 1374 1
+ 1106 797
+ 1108 6
= 1377 804
refl 1376
law 1379
subst 1378 1106 1061 1118 1380
= 1 1377
addS 1106 1
law 1383
subst 1382 1376 1372 1384 1380
subst 1375 1376 1335 1381 1385
= 1369 797
+ 1363 1
+ 1123 5
= 1388 1389
+ 1095 5
+ 1391 1
+ 1249 5
= 1392 1393
all 1394
spec 29 59 332
spec 1395 1 1396
spec 1390 5 1397
refl 1367
law 1399
subst 1387 1366 1371 1398 1400
subst 1370 1372 1335 1386 1401
addS 60 5
law 1403
subst 1365 1367 1335 1402 1404
= 1360 809
refl 1359
law 1407
subst 1406 58 60 332 1408
subst 1361 1362 1335 1405 1409
mulS 6 1
law 1411
subst 1358 1359 1335 1410 1412
intro 1413
gen 1414
mp 1338 1356 1415
gen 1416
mp 63 1333 1417
intro 1418
* 51 797
= 1420 797
imp 56 1421
all 1422
* 51 0
= 1424 0
ind 56
mul0 51
law 1427
mp 1425 1426 1428
* 51 6
= 1430 1
+ 55 51
+ 127 51
= 1433 1
+ 55 0
s 1435
+ 127 0
s 1437
= 1438 1
s 55
= 128 797
refl 1440
law 1442
subst 1441 55 1 332 1443
= 1438 797
add0 55
law 1446
refl 1436
law 1448
subst 1445 1435 55 1447 1449
subst 1439 1440 797 1444 1450
addS 55 0
law 1452
subst 1434 1436 797 1451 1453
mulS 51 1
law 1455
subst 1431 1432 797 1454 1456
intro 1457
gen 1458
mp 1423 1429 1459
mp 57 1419 1460
intro 1461
* 5 51
= 1463 1
+ 1067 1
+ 1074 5
= 1466 1
spec 3 1 332
= 1466 13
refl 1465
law 1470
subst 1469 1067 0 1079 1471
subst 1467 2 1 1468 1472
mulS 1 0
law 1474
subst 1464 1465 1 1473 1475
gen 1476
mp 54 1462 1477
intro 1478
* 0 797
= 1480 0
imp 49 1481
all 1482
* 0 0
= 1484 0
ind 49
mul0 0
law 1487
mp 1485 1486 1488
* 0 6
= 1490 1
+ 48 0
+ 1304 0
= 1493 1
add0 48
law 1495
subst 1494 48 0 332 1496
mulS 0 1
law 1498
subst 1491 1492 0 1497 1499
intro 1500
gen 1501
mp 1483 1489 1502
mp 50 1479 1503
intro 1504
= 89 25
= 88 17
imp 1506 1507
= 932 8
= 155 5
imp 1509 1510
all 1511
spec 40 17 332
spec 1512 5 1513
spec 1508 1 1514
= 994 1
+ 5 88
= 1517 1
spec 14 5 896
subst 1518 13 8 1519 332
= 89 1274
spec 15 17 332
spec 1521 1 1522
subst 1516 42 8 1520 1523
mp 36 1515 1524
intro 1525
gen 1526
gen 1527
gen 1528
mp 47 1505 1529
intro 1530
+ 17 797
= 1532 801
imp 1533 37
imp 38 1534
all 1535
= 802 805
= 5 1
imp 1537 1538
ind 38
= 17 1
= 821 1
subst 1542 805 1 903 332
subst 1541 802 1 1543 827
intro 1544
mp 1539 1540 1545
s 25
= 1547 9
inj 25 8
law 1549
s 994
= 1551 1
+ 88 6
= 1553 1
subst 1554 801 9 1285 332
= 1 1553
addS 17 1
law 1557
refl 1532
law 1559
subst 1556 1532 1547 1558 1560
subst 1552 1532 9 1555 1561
mp 1548 1550 1562
mp 36 332 1563
intro 1564
intro 1565
gen 1566
mp 1536 1546 1567
gen 1568
gen 1569
mp 41 1531 1570
intro 1571
+ 88 18
= 1573 1
+ 1154 5
= 1575 1
+ 1011 1
+ 17 88
+ 1578 1
+ 17 89
= 1579 1580
spec 997 17 998
spec 1581 1 1582
= 1575 13
spec 1521 5 1522
refl 19
law 1586
subst 1584 18 1011 1585 1587
subst 1576 1577 31 1583 1588
= 1 1575
+ 1154 1
+ 88 25
= 1591 1592
= 968 942
all 1594
spec 23 17 332
spec 1595 5 1596
spec 1593 1 1597
subst 1590 19 20 1598 1587
subst 1574 19 31 1589 1599
gen 1600
gen 1601
gen 1602
mp 35 1572 1603
intro 1604
+ 17 13
+ 994 17
= 1 1607
spec 1595 1 1596
spec 996 5 1609
refl 26
law 1611
subst 1608 26 1606 1610 1612
= 1573 89
refl 20
law 1615
subst 1614 8 13 842 1616
subst 1574 1606 26 1613 1617
subst 1576 20 26 1618 1598
gen 1619
gen 1620
gen 1621
mp 30 1605 1622
intro 1623
+ 18 797
+ 17 801
= 1625 1626
imp 21 1627
all 1628
+ 8 0
+ 5 805
= 1630 1631
ind 21
+ 18 0
= 1634 1
= 18 25
= 1 802
refl 805
law 1638
subst 1637 805 1 903 1639
refl 8
law 1641
subst 1636 1 805 1640 1642
add0 8
law 1644
subst 1635 8 1631 1643 1645
mp 1632 1633 1646
+ 1154 6
= 1648 1
s 19
s 1575
= 1651 1
s 20
s 1573
= 1654 1
+ 17 9
+ 88 1234
= 1657 89
= 1 817
subst 1659 801 9 1285 915
refl 1656
law 1661
subst 1658 9 801 1660 1662
= 1 1657
addS 17 8
law 1665
subst 1664 1656 1653 1666 1662
subst 1655 1656 1626 1663 1667
= 1651 797
refl 1650
law 1670
subst 1669 19 20 332 1671
subst 1652 1653 1626 1668 1672
addS 18 1
law 1674
subst 1649 1650 1626 1673 1675
intro 1676
gen 1677
mp 1629 1647 1678
gen 1679
gen 1680
mp 24 1624 1681
intro 1682
+ 797 5
= 801 1684
imp 14 1685
all 1686
= 805 2
ind 14
= 802 1
+ 0 5
= 1 1691
refl 2
law 1693
subst 1692 2 1 1468 1694
subst 1690 1 2 1695 903
mp 1688 1689 1696
= 1234 1
s 13
+ 6 17
= 1 1700
spec 11 1 332
spec 10 5 1702
refl 1684
law 1704
subst 1701 1684 1699 1703 1705
= 1234 797
refl 9
law 1708
subst 1707 8 13 332 1709
subst 1698 1699 1684 1706 1710
subst 818 9 1684 1711 1285
intro 1712
gen 1713
mp 1687 1697 1714
gen 1715
mp 16 1683 1716
intro 1717
+ 6 797
s 801
= 1719 1720
imp 10 1721
all 1722
+ 797 0
= 1724 900
ind 10
+ 6 0
= 1727 1
= 6 797
refl 797
law 1730
subst 1729 1 805 1640 1731
add0 797
law 1733
subst 1728 797 900 1732 1734
mp 1725 1726 1735
+ 142 6
= 1737 1
s 7
s 819
= 1740 1
s 9
s 1234
= 1743 797
refl 1742
law 1745
subst 1744 9 801 1660 1746
= 1740 797
refl 1739
law 1749
subst 1748 7 9 332 1750
subst 1741 1742 1720 1747 1751
addS 6 1
law 1753
subst 1738 1739 1720 1752 1754
intro 1755
gen 1756
mp 1723 1736 1757
gen 1758
mp 12 1718 1759
intro 1760
+ 0 797
= 1762 797
imp 3 1763
all 1764
+ 0 0
= 1766 0
ind 3
add0 0
law 1769
mp 1767 1768 1770
+ 0 6
= 1772 1
s 2
s 1691
= 1775 797
refl 1774
law 1777
subst 1776 2 1 332 1778
addS 0 1
law 1780
subst 1773 1774 797 1779 1781
intro 1782
gen 1783
mp 1765 1771 1784
mp 4 1761 1785"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 + n3) = n0) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → (((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n0) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n2) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n1 + n3) = n0) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) → ((((n5 * n6) * n2) = n4) → (((∃ n7 : Nat, (((Nat.succ n0) + n7) = n1)) → (n2 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n0)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n0) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n2) = n8))))))))))))))))))))))) :=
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
