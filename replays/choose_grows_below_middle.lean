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
s 36
+ 37 7
= 38 21
imp 39 10
all 40
imp 41 10
s 24
+ 43 7
= 44 36
imp 45 10
all 46
imp 47 10
= 14 0
imp 48 49
+ 36 7
= 51 24
imp 52 10
all 53
imp 54 10
v n7
+ 56 21
v n8
= 57 58
+ 2 7
* 1 14
s 61
= 60 62
imp 63 10
all 64
imp 65 10
* 7 62
+ 67 1
= 4 68
imp 69 10
all 70
imp 71 10
imp 72 10
imp 66 73
imp 74 10
s 4
+ 76 7
v n13
= 77 78
imp 79 10
all 80
imp 81 10
* 76 21
s 83
= 16 84
imp 85 10
all 86
imp 87 10
* 7 84
+ 89 14
= 36 90
imp 91 10
all 92
imp 93 10
imp 94 10
imp 88 95
imp 96 10
* 76 14
s 98
+ 99 7
s 76
* 101 21
s 102
= 100 103
imp 104 10
all 105
imp 106 10
* 7 103
+ 108 98
= 36 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 107 114
imp 115 10
imp 97 116
imp 82 117
all 118
all 119
v n11
s 121
* 122 14
s 123
= 44 124
imp 125 10
all 126
imp 127 10
* 7 124
+ 129 24
= 4 130
imp 131 10
all 132
imp 133 10
imp 134 10
imp 128 135
imp 136 10
imp 137 10
imp 120 138
imp 139 10
imp 140 10
imp 75 141
imp 142 10
imp 143 10
all 144
imp 145 10
imp 146 10
all 147
imp 148 10
v n12
= 77 150
imp 151 10
all 152
imp 153 10
imp 154 117
all 155
all 156
v n10
s 158
* 159 14
s 160
= 38 161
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
imp 157 175
imp 176 10
imp 177 10
imp 75 178
imp 179 10
imp 180 10
all 181
imp 182 10
imp 183 10
all 184
imp 185 10
= 77 58
imp 187 10
all 188
imp 189 10
imp 190 117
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
imp 75 216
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
imp 149 234
imp 235 10
imp 236 10
imp 59 237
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
imp 55 251
imp 252 10
imp 50 253
imp 254 10
= 44 37
imp 256 10
all 257
imp 258 10
= 7 0
imp 259 260
= 38 24
imp 262 10
all 263
imp 264 10
s 56
+ 266 21
= 267 58
s 150
= 77 269
imp 270 10
all 271
imp 272 10
imp 273 117
all 274
all 275
s 159
* 277 14
s 278
= 38 279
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
imp 276 293
imp 294 10
imp 295 10
imp 75 296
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
imp 149 313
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
imp 265 330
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
imp 42 341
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
= 25 112
imp 231 89
all 232
imp 233 89
imp 234 201
imp 117 191
imp 236 89
imp 235 237
imp 238 89
imp 239 89
all 240
imp 241 89
all 242
all 243
= 7 17
imp 245 89
all 246
imp 247 89
imp 200 248
all 249
all 250
imp 186 89
imp 252 204
all 253
all 254
s 127
+ 256 1
= 257 112
imp 258 89
all 259
imp 260 89
+ 51 1
= 262 17
imp 263 89
all 264
imp 265 89
s 146
+ 267 1
= 268 148
imp 269 89
all 270
imp 271 89
imp 108 272
imp 266 273
imp 261 274
all 275
all 276
all 277
all 278
= 262 6
imp 280 89
all 281
imp 282 89
all 283
s 51
+ 285 1
* 51 5
s 287
= 286 288
imp 289 89
all 290
imp 291 89
* 1 288
+ 293 51
= 17 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
= 169 0
imp 302 89
all 303
imp 304 89
* 168 112
s 306
= 7 307
imp 308 89
all 309
imp 310 89
* 1 307
+ 312 5
= 127 313
imp 314 89
all 315
imp 316 89
imp 317 89
imp 311 318
imp 319 89
* 168 5
s 321
+ 322 1
s 168
* 324 112
s 325
= 323 326
imp 327 89
all 328
imp 329 89
* 1 326
+ 331 321
= 127 332
imp 333 89
all 334
imp 335 89
imp 336 89
imp 330 337
imp 338 89
imp 320 339
imp 305 340
all 341
all 342
imp 301 89
imp 343 344
imp 345 89
imp 346 89
imp 301 347
imp 348 89
imp 349 89
all 350
imp 351 89
imp 352 89
all 353
imp 354 89
= 262 5
imp 356 89
all 357
imp 358 89
= 262 69
imp 360 89
all 361
imp 362 89
imp 359 363
imp 266 364
all 365
all 366
* 112 1
= 368 17
imp 369 89
all 370
imp 371 89
= 368 69
imp 373 89
all 374
imp 375 89
imp 372 376
all 377
all 378
all 379
imp 173 108
all 381
all 382
= 25 69
imp 384 89
all 385
imp 386 89
imp 359 387
all 388
all 389
= 8 112
imp 391 89
all 392
imp 393 89
= 59 17
imp 395 89
all 396
imp 397 89
imp 394 398
imp 359 399
all 400
imp 121 89
imp 401 402
imp 403 89
imp 404 89
imp 359 405
imp 406 89
imp 407 89
all 408
imp 409 89
all 410
all 411
s 112
= 7 413
imp 414 89
all 415
imp 416 89
* 413 1
+ 418 5
= 419 17
imp 420 89
all 421
imp 422 89
imp 423 89
imp 417 424
imp 425 89
imp 426 89
all 427
imp 428 89
all 429
all 430
* 307 1
+ 432 5
= 433 127
imp 434 89
all 435
imp 436 89
imp 437 89
imp 311 438
imp 439 89
imp 440 320
all 441
all 442
all 443
all 444
imp 320 89
all 446
imp 447 89
all 448
all 449
all 450
imp 359 197
all 452
* 5 5
* 5 454
s 455
= 58 456
imp 457 89
all 458
imp 459 89
imp 359 460
all 461
* 112 17
* 463 59
* 148 70
= 464 465
all 466
all 467
all 468
all 469
= 262 127
imp 471 89
all 472
imp 473 89
= 8 127
imp 475 89
all 476
imp 477 89
v n5
= 59 479
imp 480 89
all 481
imp 482 89
imp 478 483
imp 359 484
all 485
* 168 479
s 487
* 488 5
* 413 479
s 490
* 491 1
s 492
= 489 493
imp 494 89
all 495
imp 496 89
imp 497 89
all 498
imp 499 89
imp 248 500
imp 234 501
imp 486 502
imp 474 503
all 504
all 505
all 506
all 507
s 70
* 5 509
+ 510 1
* 17 511
s 512
s 69
* 514 509
= 513 515
all 516
all 517
all 518
= 59 112
imp 520 89
all 521
imp 522 89
imp 204 523
imp 359 524
all 525
= 7 112
imp 527 89
all 528
imp 529 89
* 6 127
s 531
* 532 1
* 413 127
s 534
* 535 17
s 536
= 533 537
imp 538 89
all 539
imp 540 89
imp 530 541
all 542
imp 543 89
all 544
imp 545 89
imp 526 546
imp 266 547
all 548
all 549
s 418
+ 463 5
* 551 552
+ 17 553
* 1 552
+ 555 17
* 556 413
+ 557 5
= 554 558
all 559
all 560
all 561
all 562
= 169 535
imp 564 89
all 565
imp 566 89
* 1 535
+ 568 17
= 479 569
imp 570 89
all 571
imp 572 89
imp 573 89
imp 567 574
imp 575 89
* 535 1
= 577 5
imp 578 89
all 579
imp 580 89
+ 479 5
= 582 569
imp 583 89
all 584
imp 585 89
imp 586 89
imp 567 587
imp 588 89
imp 581 589
imp 576 590
all 591
all 592
all 593
all 594
all 595
= 262 112
imp 597 89
all 598
imp 599 89
= 59 127
imp 601 89
all 602
imp 603 89
imp 394 604
imp 359 605
all 606
= 5 569
imp 608 89
all 609
imp 610 89
imp 611 89
imp 567 612
imp 613 89
= 169 479
imp 615 89
all 616
imp 617 89
v n6
* 168 619
s 620
= 7 621
imp 622 89
all 623
imp 624 89
v n7
* 1 621
+ 627 5
= 626 628
imp 629 89
all 630
imp 631 89
imp 632 89
imp 625 633
imp 634 89
= 112 628
imp 636 89
all 637
imp 638 89
imp 639 89
imp 625 640
imp 641 89
imp 635 642
imp 618 643
all 644
all 645
imp 646 89
imp 614 647
imp 648 89
imp 649 89
all 650
imp 651 89
imp 394 652
imp 607 653
imp 600 654
all 655
all 656
all 657
all 658
imp 320 478
all 660
all 661
all 662
all 663
s 479
= 257 665
imp 666 89
all 667
imp 668 89
* 256 5
+ 670 112
= 671 479
* 256 1
+ 673 17
= 674 479
imp 675 204
imp 672 676
imp 669 677
all 678
all 679
all 680
all 681
all 682
all 683
= 169 413
imp 685 89
all 686
imp 687 89
+ 418 17
= 689 127
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
= 419 127
imp 697 89
all 698
imp 699 89
imp 700 89
imp 417 701
imp 702 89
imp 703 104
imp 696 704
all 705
all 706
all 707
all 708
imp 320 440
all 710
all 711
all 712
all 713
= 7 535
imp 715 89
all 716
imp 717 89
+ 568 5
= 479 719
imp 720 89
all 721
imp 722 89
imp 723 89
imp 718 724
imp 725 89
imp 726 104
imp 576 727
all 728
all 729
all 730
all 731
all 732
= 128 5
imp 734 89
all 735
imp 736 89
* 168 127
s 738
= 7 739
imp 740 89
all 741
imp 742 89
* 1 739
+ 744 5
= 112 745
imp 746 89
all 747
imp 748 89
imp 749 89
imp 743 750
imp 751 89
imp 635 752
imp 618 753
all 754
all 755
imp 756 89
all 757
imp 758 89
imp 737 759
imp 401 760
imp 359 761
all 762
all 763
all 764
all 765
+ 413 1
s 670
= 767 768
imp 769 89
all 770
imp 771 89
* 1 768
+ 773 112
= 17 774
imp 775 89
all 776
imp 777 89
imp 778 89
imp 772 779
imp 780 89
= 169 619
imp 782 89
all 783
imp 784 89
* 168 626
s 786
= 7 787
imp 788 89
all 789
imp 790 89
v n8
* 1 787
+ 793 5
= 792 794
imp 795 89
all 796
imp 797 89
imp 798 89
imp 791 799
imp 800 89
imp 801 320
imp 785 802
all 803
all 804
imp 805 89
imp 781 806
imp 807 89
imp 808 89
all 809
imp 810 89
imp 811 89
all 812
imp 813 89
all 814
all 815
all 816
all 817
* 168 792
s 819
= 7 820
imp 821 89
all 822
imp 823 89
v n9
* 1 820
+ 826 5
= 825 827
imp 828 89
all 829
imp 830 89
imp 831 89
imp 824 832
imp 833 89
imp 834 635
imp 618 835
all 836
all 837
= 169 112
imp 839 89
all 840
imp 841 89
= 479 745
imp 843 89
all 844
imp 845 89
imp 846 89
imp 743 847
imp 848 89
imp 849 635
imp 842 850
imp 838 851
all 852
all 853
all 854
all 855
all 856
all 857
all 858
imp 785 340
all 860
all 861
imp 781 89
imp 862 863
imp 864 89
imp 865 89
imp 301 866
imp 867 89
imp 868 89
all 869
imp 870 89
imp 871 89
all 872
imp 873 89
s 619
= 169 875
imp 876 89
all 877
imp 878 89
imp 879 340
all 880
all 881
* 256 112
s 883
+ 884 1
s 256
* 886 5
s 887
= 885 888
imp 889 89
all 890
imp 891 89
* 1 888
+ 893 883
= 17 894
imp 895 89
all 896
imp 897 89
imp 898 89
imp 892 899
imp 900 89
imp 901 89
imp 882 902
imp 903 89
imp 904 89
imp 301 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 874 913
all 914
all 915
imp 874 89
all 917
imp 918 89
all 919
= 767 288
imp 921 89
all 922
imp 923 89
+ 293 112
= 17 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 932 89
imp 343 933
imp 934 89
imp 935 89
imp 301 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
= 1 51
imp 944 945
all 946
= 767 888
imp 948 89
all 949
imp 950 89
+ 893 112
= 17 952
imp 953 89
all 954
imp 955 89
imp 956 89
imp 951 957
imp 958 89
imp 959 89
imp 882 960
imp 961 89
imp 962 89
imp 301 963
imp 964 89
imp 965 89
all 966
imp 967 89
imp 968 89
all 969
imp 970 89
= 169 626
imp 972 89
all 973
imp 974 89
imp 975 340
all 976
all 977
* 665 5
s 979
= 767 980
imp 981 89
all 982
imp 983 89
* 1 980
+ 985 112
= 17 986
imp 987 89
all 988
imp 989 89
imp 990 89
imp 984 991
imp 992 89
imp 993 89
imp 978 994
imp 995 89
imp 996 89
imp 301 997
imp 998 89
imp 999 89
all 1000
imp 1001 89
imp 1002 89
all 1003
imp 1004 89
* 168 1
= 5 1006
imp 1007 89
imp 1005 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 971 1013
all 1014
all 1015
imp 874 359
all 1017
all 1018
= 257 980
imp 1020 89
all 1021
imp 1022 89
+ 985 127
= 17 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
imp 1023 1029
imp 1030 89
imp 1031 89
imp 978 1032
imp 1033 89
imp 1034 89
imp 301 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 1005 104
imp 1043 1044
all 1045
all 1046
all 1047
s 626
+ 1049 1
= 1050 619
imp 1051 89
all 1052
imp 1053 89
= 127 0
imp 1054 1055
+ 619 1
= 1057 626
imp 1058 89
all 1059
imp 1060 89
+ 825 112
v n10
= 1062 1063
v n15
= 169 1065
imp 1066 89
all 1067
imp 1068 89
imp 1069 340
all 1070
all 1071
+ 665 1
v n13
s 1074
* 1075 5
s 1076
= 1073 1077
imp 1078 89
all 1079
imp 1080 89
* 1 1077
+ 1082 479
= 17 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
imp 1081 1088
imp 1089 89
imp 1090 89
imp 1072 1091
imp 1092 89
imp 1093 89
imp 301 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
all 1100
imp 1101 89
v n14
= 169 1103
imp 1104 89
all 1105
imp 1106 89
imp 1107 340
all 1108
all 1109
v n12
s 1111
* 1112 5
s 1113
= 257 1114
imp 1115 89
all 1116
imp 1117 89
* 1 1114
+ 1119 127
= 17 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
imp 1118 1125
imp 1126 89
imp 1127 89
imp 1110 1128
imp 1129 89
imp 1130 89
imp 301 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
= 169 792
imp 1140 89
all 1141
imp 1142 89
imp 1143 340
all 1144
all 1145
* 875 5
s 1147
= 767 1148
imp 1149 89
all 1150
imp 1151 89
* 1 1148
+ 1153 112
= 17 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1152 1159
imp 1160 89
imp 1161 89
imp 1146 1162
imp 1163 89
imp 1164 89
imp 301 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
* 59 792
= 1174 17
imp 1175 89
imp 1173 1176
imp 1177 89
imp 1178 89
imp 1139 1179
imp 1180 89
imp 1181 89
imp 1102 1182
imp 1183 89
imp 1184 89
imp 1064 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
imp 1061 1199
imp 1200 89
imp 1056 1201
imp 1202 89
+ 479 112
= 1204 619
v n11
= 169 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 340
all 1211
all 1212
s 825
* 1214 5
s 1215
= 1073 1216
imp 1217 89
all 1218
imp 1219 89
* 1 1216
+ 1221 479
= 17 1222
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
imp 1220 1227
imp 1228 89
imp 1229 89
imp 1213 1230
imp 1231 89
imp 1232 89
imp 301 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
= 169 1063
imp 1242 89
all 1243
imp 1244 89
imp 1245 340
all 1246
all 1247
s 792
* 1249 5
s 1250
= 257 1251
imp 1252 89
all 1253
imp 1254 89
* 1 1251
+ 1256 127
= 17 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1255 1262
imp 1263 89
imp 1264 89
imp 1248 1265
imp 1266 89
imp 1267 89
imp 301 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
* 59 127
= 1277 17
imp 1173 1278
imp 1276 1279
imp 1241 1280
imp 1205 1281
imp 1203 1282
all 1283
all 1284
all 1285
all 1286
all 1287
all 1288
all 1289
= 767 17
imp 1291 89
all 1292
imp 1293 89
imp 1294 191
imp 1278 89
imp 1173 1296
imp 1297 89
imp 1298 89
imp 1276 1299
imp 1300 89
imp 1301 89
imp 1241 1302
imp 1303 89
imp 1304 89
imp 1205 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
imp 234 1319
imp 1320 89
imp 1295 1321
imp 1322 89
imp 1323 191
imp 1294 1324
all 1325
all 1326
all 1327
= 5 0
imp 261 1329
= 113 127
imp 1331 89
all 1332
imp 1333 89
+ 619 112
= 1335 626
= 169 1111
imp 1337 89
all 1338
imp 1339 89
imp 1340 340
all 1341
all 1342
s 1063
* 1344 5
s 1345
= 1073 1346
imp 1347 89
all 1348
imp 1349 89
* 1 1346
+ 1351 479
= 17 1352
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
imp 1350 1357
imp 1358 89
imp 1359 89
imp 1343 1360
imp 1361 89
imp 1362 89
imp 301 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
= 257 1216
imp 1372 89
all 1373
imp 1374 89
+ 1221 127
= 17 1376
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
imp 1375 1381
imp 1382 89
imp 1383 89
imp 1213 1384
imp 1385 89
imp 1386 89
imp 301 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
* 59 479
= 1396 17
imp 1397 89
imp 1173 1398
imp 1399 89
imp 1400 89
imp 1395 1401
imp 1402 89
imp 1403 89
imp 1371 1404
imp 1405 89
imp 1406 89
imp 1336 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1334 1421
imp 1422 89
imp 1330 1423
imp 1424 89
+ 886 1
= 1426 413
imp 1427 89
all 1428
imp 1429 89
imp 1430 191
= 767 256
imp 1432 89
all 1433
imp 1434 89
+ 875 112
= 1436 1049
= 169 1112
imp 1438 89
all 1439
imp 1440 89
imp 1441 340
all 1442
all 1443
s 1344
* 1445 5
s 1446
= 1073 1447
imp 1448 89
all 1449
imp 1450 89
* 1 1447
+ 1452 479
= 17 1453
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
imp 1451 1458
imp 1459 89
imp 1460 89
imp 1444 1461
imp 1462 89
imp 1463 89
imp 301 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
s 1206
= 169 1473
imp 1474 89
all 1475
imp 1476 89
imp 1477 340
all 1478
all 1479
s 1214
* 1481 5
s 1482
= 257 1483
imp 1484 89
all 1485
imp 1486 89
* 1 1483
+ 1488 127
= 17 1489
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 1487 1494
imp 1495 89
imp 1496 89
imp 1480 1497
imp 1498 89
imp 1499 89
imp 301 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 1299
imp 1509 89
imp 1510 89
imp 1472 1511
imp 1512 89
imp 1513 89
imp 1437 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1435 1528
imp 1529 89
imp 1431 1530
imp 1531 89
* 413 5
* 1 168
= 1533 1534
imp 1532 1535
imp 1425 1536
all 1537
all 1538
all 1539
all 1540
imp 1278 1203
imp 1173 1542
imp 1276 1543
imp 1241 1544
imp 1205 1545
all 1546
all 1547
all 1548
all 1549
all 1550
all 1551
all 1552
+ 413 17
= 1554 127
= 1073 127
imp 1556 89
all 1557
imp 1558 89
imp 1559 1329
= 128 479
imp 1561 89
all 1562
imp 1563 89
+ 626 112
= 1565 792
= 169 1074
imp 1567 89
all 1568
imp 1569 89
imp 1570 340
all 1571
all 1572
* 1473 5
s 1574
= 1073 1575
imp 1576 89
all 1577
imp 1578 89
* 1 1575
+ 1580 479
= 17 1581
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
imp 1579 1586
imp 1587 89
imp 1588 89
imp 1573 1589
imp 1590 89
imp 1591 89
imp 301 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
= 257 1346
imp 1601 89
all 1602
imp 1603 89
+ 1351 127
= 17 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1604 1610
imp 1611 89
imp 1612 89
imp 1343 1613
imp 1614 89
imp 1615 89
imp 301 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1624 1401
imp 1625 89
imp 1626 89
imp 1600 1627
imp 1628 89
imp 1629 89
imp 1566 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1564 1644
imp 1645 89
imp 1560 1646
imp 1647 89
= 1073 256
imp 1649 89
all 1650
imp 1651 89
imp 1652 191
= 257 479
imp 1654 89
all 1655
imp 1656 89
+ 1049 112
= 1658 792
= 257 1447
imp 1660 89
all 1661
imp 1662 89
+ 1452 127
= 17 1664
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
imp 1663 1669
imp 1670 89
imp 1671 89
imp 1444 1672
imp 1673 89
imp 1674 89
imp 301 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 1299
imp 1684 89
imp 1685 89
imp 1600 1686
imp 1687 89
imp 1688 89
imp 1659 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1657 1703
imp 1704 89
imp 1653 1705
imp 1706 89
s 665
+ 1708 1
= 1709 256
imp 1710 89
all 1711
imp 1712 89
imp 1713 216
= 1658 1249
= 169 1075
imp 1716 89
all 1717
imp 1718 89
imp 1719 340
all 1720
all 1721
s 1473
* 1723 5
s 1724
= 1073 1725
imp 1726 89
all 1727
imp 1728 89
* 1 1725
+ 1730 479
= 17 1731
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
imp 1729 1736
imp 1737 89
imp 1738 89
imp 1722 1739
imp 1740 89
imp 1741 89
imp 301 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
+ 479 127
* 59 1751
= 1752 17
imp 1753 89
imp 1173 1754
imp 1755 89
imp 1756 89
imp 1683 1757
imp 1758 89
imp 1759 89
imp 1750 1760
imp 1761 89
imp 1762 89
imp 1715 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
imp 669 1777
imp 1778 89
imp 1714 1779
imp 1780 89
imp 1707 1781
imp 1648 1782
imp 1555 1783
all 1784
all 1785
all 1786
all 1787
all 1788
imp 261 191
imp 1395 1299
imp 1791 89
imp 1792 89
imp 1371 1793
imp 1794 89
imp 1795 89
imp 1336 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1334 1810
imp 1811 89
imp 1790 1812
imp 1813 89
imp 1814 104
imp 1425 1815
all 1816
all 1817
all 1818
all 1819
= 51 0
imp 180 1821
+ 127 112
= 1823 127
= 169 825
imp 1825 89
all 1826
imp 1827 89
imp 1828 340
all 1829
all 1830
* 1049 5
s 1832
= 1073 1833
imp 1834 89
all 1835
imp 1836 89
* 1 1833
+ 1838 479
= 17 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 1837 1844
imp 1845 89
imp 1846 89
imp 1831 1847
imp 1848 89
imp 1849 89
imp 301 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
= 257 1833
imp 1859 89
all 1860
imp 1861 89
+ 1838 127
= 17 1863
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
imp 1862 1868
imp 1869 89
imp 1870 89
imp 1831 1871
imp 1872 89
imp 1873 89
imp 301 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
* 59 51
= 1883 17
imp 1884 89
imp 1173 1885
imp 1886 89
imp 1887 89
imp 1882 1888
imp 1889 89
imp 1890 89
imp 1858 1891
imp 1892 89
imp 1893 89
imp 1824 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 92 1908
imp 1909 89
imp 1822 1910
imp 1911 89
all 1912
= 0 0
imp 186 1914
= 1823 479
= 1073 1251
imp 1917 89
all 1918
imp 1919 89
+ 1256 479
= 17 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 1920 1926
imp 1927 89
imp 1928 89
imp 1248 1929
imp 1930 89
imp 1931 89
imp 301 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
* 59 0
= 1941 17
imp 1942 89
imp 1173 1943
imp 1944 89
imp 1945 89
imp 1882 1946
imp 1947 89
imp 1948 89
imp 1940 1949
imp 1950 89
imp 1951 89
imp 1916 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 204 1966
imp 1967 89
imp 1915 1968
imp 1969 89
imp 186 1970
all 1971
all 1972
= 257 413
imp 1974 89
all 1975
imp 1976 89
imp 1977 191
= 767 127
imp 1979 89
all 1980
imp 1981 89
= 1436 626
imp 1371 1511
imp 1984 89
imp 1985 89
imp 1983 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 1982 2000
imp 2001 89
imp 1978 2002
imp 2003 89
imp 1430 216
imp 1508 1757
imp 2006 89
imp 2007 89
imp 1472 2008
imp 2009 89
imp 2010 89
imp 1437 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 1435 2025
imp 2026 89
imp 2005 2027
imp 2028 89
imp 2004 2029
imp 1425 2030
all 2031
all 2032
all 2033
all 2034
= 17 0
imp 1559 2036
* 59 619
= 2038 17
imp 2039 89
imp 1173 2040
imp 2041 89
imp 2042 89
imp 1624 2043
imp 2044 89
imp 2045 89
imp 1600 2046
imp 2047 89
imp 2048 89
imp 1566 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 1564 2063
imp 2064 89
imp 2037 2065
imp 2066 89
imp 1652 1329
imp 1683 1401
imp 2069 89
imp 2070 89
imp 1600 2071
imp 2072 89
imp 2073 89
imp 1659 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 1657 2088
imp 2089 89
imp 2068 2090
imp 2091 89
imp 1564 1331
+ 479 1
= 2094 127
imp 2095 89
all 2096
imp 2097 89
imp 2098 191
imp 2099 89
imp 2093 2100
imp 2101 89
* 5 413
= 2103 70
imp 2102 2104
imp 2092 2105
imp 2067 2106
all 2107
all 2108
all 2109
all 2110
all 2111
+ 69 1
= 2113 112
imp 2114 89
imp 530 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 359 2123
all 2124
all 2125
= 1 112
imp 2036 2127
+ 368 5
= 2129 127
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 530 2134
imp 2135 89
imp 600 2136
imp 2137 89
imp 2128 2138
imp 2139 89
imp 2117 2140
all 2141
all 2142
all 2143
all 2144
= 1 17
imp 1329 2146
+ 70 5
= 2148 112
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 248 2153
imp 2154 89
imp 266 2155
imp 2156 89
imp 2147 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
all 2162
all 2163
= 767 479
imp 2165 89
all 2166
imp 2167 89
* 127 112
+ 2169 17
= 2170 479
imp 2171 89
imp 2168 2172
imp 2173 89
= 7 479
imp 2175 89
all 2176
imp 2177 89
* 127 5
+ 2179 1
= 2180 479
imp 2181 89
imp 2178 2182
imp 2183 89
= 112 5
= 17 1
imp 2186 89
imp 2185 2187
imp 2188 89
imp 2184 2189
imp 2174 2190
all 2191
all 2192
all 2193
all 2194
all 2195
all 2196
imp 2036 1329
= 7 127
imp 2199 89
all 2200
imp 2201 89
+ 463 1
= 2203 127
imp 2204 89
imp 2202 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 600 2210
imp 2211 89
imp 2198 2212
imp 2213 89
imp 2140 2117
imp 2214 2215
imp 600 2216
all 2217
all 2218
all 2219
all 2220
imp 2140 2114
imp 2214 2222
all 2223
all 2224
all 2225
all 2226
imp 1329 191
imp 266 2120
imp 2229 89
imp 2228 2230
imp 2231 89
all 2115
imp 2233 89
imp 2232 2234
all 2235
all 2236
all 2237
= 2094 619
imp 2239 89
all 2240
imp 2241 89
imp 2242 1561
= 1057 479
imp 2244 89
all 2245
imp 2246 89
imp 2247 191
imp 2248 89
imp 2243 2249
imp 2250 89
imp 2251 89
all 2252
= 25 626
imp 2254 89
all 2255
imp 2256 89
= 8 619
imp 2257 2258
+ 626 1
= 2260 17
imp 2261 89
all 2262
imp 2263 89
imp 2264 191
imp 2265 89
imp 2259 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
hyp
spec 243 127 2272
spec 2271 112 2273
imp 842 89
= 767 5
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 2280 394
spec 254 5 2272
spec 2281 17 2282
* 17 665
s 2284
+ 2285 1
= 2286 2284
imp 2287 89
all 2288
imp 2289 89
* 5 256
spec 181 2291 2272
* 112 665
+ 2293 1
= 2294 2284
imp 2295 89
all 2296
imp 2297 89
= 2286 2293
imp 2299 89
all 2300
imp 2301 89
* 112 875
s 2303
+ 2304 1
* 127 875
= 2305 2306
imp 2307 89
all 2308
imp 2309 89
+ 2306 1
= 2311 5
imp 2312 89
all 2313
imp 2314 89
= 2305 5
imp 2316 89
all 2317
imp 2318 89
imp 2315 2319
imp 2310 2320
* 127 1049
s 2322
+ 2323 1
= 2324 17
imp 2325 89
all 2326
imp 2327 89
= 2324 5
imp 2329 89
all 2330
imp 2331 89
imp 108 2332
imp 2328 2333
all 2334
* 17 256
s 2291
spec 125 2337 2272
spec 2335 2336 2338
spec 2321 2291 2339
= 1073 665
imp 2341 89
all 2342
imp 2343 89
= 262 665
imp 2345 89
all 2346
imp 2347 89
= 262 875
imp 2349 89
all 2350
imp 2351 89
+ 875 1
= 2353 5
imp 2354 89
all 2355
imp 2356 89
= 2305 2179
imp 2358 89
all 2359
imp 2360 89
imp 2357 2361
imp 2352 2362
imp 1982 2363
* 479 5
= 268 2365
imp 2366 89
all 2367
imp 2368 89
imp 108 2369
imp 266 2370
imp 1657 2371
all 2372
= 1073 112
imp 2374 89
all 2375
imp 2376 89
* 479 17
s 2378
+ 2379 1
= 2380 148
imp 2381 89
all 2382
imp 2383 89
imp 108 2384
imp 266 2385
imp 2377 2386
all 2387
all 2388
spec 278 5 2272
spec 2389 17 2390
spec 2373 256 2391
spec 2364 256 2392
mp 842 2393 2272
spec 283 127 2272
mp 2348 2394 2395
spec 92 256 2272
mp 2344 2396 2397
mp 2302 2340 2398
= 1 2284
= 2353 665
imp 2401 89
all 2402
imp 2403 89
imp 2404 1329
= 1073 619
imp 2406 89
all 2407
imp 2408 89
+ 1249 112
= 2410 825
= 1073 1114
imp 2412 89
all 2413
imp 2414 89
+ 1119 479
= 17 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2415 2421
imp 2422 89
imp 2423 89
imp 1110 2424
imp 2425 89
imp 2426 89
imp 301 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
= 257 1725
imp 2436 89
all 2437
imp 2438 89
+ 1730 127
= 17 2440
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
imp 2439 2445
imp 2446 89
imp 2447 89
imp 1722 2448
imp 2449 89
imp 2450 89
imp 301 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 1401
imp 2460 89
imp 2461 89
imp 2435 2462
imp 2463 89
imp 2464 89
imp 2411 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2409 2479
imp 2480 89
imp 2405 2481
imp 2482 89
= 2353 479
imp 2484 89
all 2485
imp 2486 89
imp 2487 2036
+ 792 112
= 2489 825
= 257 1575
imp 2491 89
all 2492
imp 2493 89
+ 1580 127
= 17 2495
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 2494 2500
imp 2501 89
imp 2502 89
imp 1573 2503
imp 2504 89
imp 2505 89
imp 301 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 2043
imp 2515 89
imp 2516 89
imp 2435 2517
imp 2518 89
imp 2519 89
imp 2490 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2242 2534
imp 2535 89
imp 2488 2536
imp 2537 89
= 112 0
imp 1054 2539
* 59 626
= 2541 17
imp 2542 89
imp 1173 2543
imp 2544 89
imp 2545 89
imp 1139 2546
imp 2547 89
imp 2548 89
imp 1102 2549
imp 2550 89
imp 2551 89
imp 1064 2552
imp 2553 89
imp 2554 89
all 2555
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
imp 1061 2566
imp 2567 89
imp 2540 2568
imp 2569 89
= 1050 875
imp 2571 89
all 2572
imp 2573 89
imp 2574 2036
= 2353 626
imp 2576 89
all 2577
imp 2578 89
+ 1214 112
= 2580 1063
s 1103
= 169 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 340
all 2587
all 2588
s 1112
* 2590 5
s 2591
= 257 2592
imp 2593 89
all 2594
imp 2595 89
* 1 2592
+ 2597 127
= 17 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 2596 2603
imp 2604 89
imp 2605 89
imp 2589 2606
imp 2607 89
imp 2608 89
imp 301 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 2043
imp 2618 89
imp 2619 89
imp 1102 2620
imp 2621 89
imp 2622 89
imp 2581 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2579 2637
imp 2638 89
imp 2575 2639
imp 2640 89
imp 1061 2239
= 2260 619
imp 2643 89
all 2644
imp 2645 89
imp 2646 191
imp 2647 89
imp 2642 2648
imp 2649 89
= 2284 368
imp 2650 2651
imp 2641 2652
imp 2570 2653
+ 1249 1
= 2655 626
imp 2656 89
all 2657
imp 2658 89
imp 2659 1055
= 2260 792
imp 2661 89
all 2662
imp 2663 89
+ 1063 112
= 2665 1206
v n16
= 169 2667
imp 2668 89
all 2669
imp 2670 89
imp 2671 340
all 2672
all 2673
* 2582 5
s 2675
= 1073 2676
imp 2677 89
all 2678
imp 2679 89
* 1 2676
+ 2681 479
= 17 2682
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
imp 2680 2687
imp 2688 89
imp 2689 89
imp 2674 2690
imp 2691 89
imp 2692 89
imp 301 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
= 257 1077
imp 2702 89
all 2703
imp 2704 89
+ 1082 127
= 17 2706
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 2705 2711
imp 2712 89
imp 2713 89
imp 1072 2714
imp 2715 89
imp 2716 89
imp 301 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 1179
imp 2726 89
imp 2727 89
imp 2701 2728
imp 2729 89
imp 2730 89
imp 2666 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2664 2745
imp 2746 89
imp 2660 2747
imp 2748 89
= 2655 1049
imp 2750 89
all 2751
imp 2752 89
imp 2753 1329
= 1050 792
imp 2755 89
all 2756
imp 2757 89
+ 1344 112
= 2759 1206
s 1065
= 169 2761
imp 2762 89
all 2763
imp 2764 89
imp 2765 340
all 2766
all 2767
s 1075
* 2769 5
s 2770
= 257 2771
imp 2772 89
all 2773
imp 2774 89
* 1 2771
+ 2776 127
= 17 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 2775 2782
imp 2783 89
imp 2784 89
imp 2768 2785
imp 2786 89
imp 2787 89
imp 301 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 1401
imp 2797 89
imp 2798 89
imp 2701 2799
imp 2800 89
imp 2801 89
imp 2760 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2758 2816
imp 2817 89
imp 2754 2818
imp 2819 89
imp 2664 1058
+ 792 1
= 2822 626
imp 2823 89
all 2824
imp 2825 89
imp 2826 191
imp 2827 89
imp 2821 2828
imp 2829 89
* 5 875
* 127 1
= 2831 2832
imp 2830 2833
imp 2820 2834
imp 2749 2835
all 2836
+ 1214 1
= 2838 792
imp 2839 89
all 2840
imp 2841 89
imp 2842 2036
= 2822 825
imp 2844 89
all 2845
imp 2846 89
+ 1206 112
= 2848 1111
v n17
= 169 2850
imp 2851 89
all 2852
imp 2853 89
imp 2854 340
all 2855
all 2856
* 2761 5
s 2858
= 1073 2859
imp 2860 89
all 2861
imp 2862 89
* 1 2859
+ 2864 479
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
imp 301 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
= 257 2676
imp 2885 89
all 2886
imp 2887 89
+ 2681 127
= 17 2889
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 2888 2894
imp 2895 89
imp 2896 89
imp 2674 2897
imp 2898 89
imp 2899 89
imp 301 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 2043
imp 2909 89
imp 2910 89
imp 2884 2911
imp 2912 89
imp 2913 89
imp 2849 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2847 2928
imp 2929 89
imp 2843 2930
imp 2931 89
= 2838 1249
imp 2933 89
all 2934
imp 2935 89
imp 2936 1329
= 2655 825
imp 2938 89
all 2939
imp 2940 89
+ 1473 112
= 2942 1111
s 2667
= 169 2944
imp 2945 89
all 2946
imp 2947 89
imp 2948 340
all 2949
all 2950
s 2582
* 2952 5
s 2953
= 257 2954
imp 2955 89
all 2956
imp 2957 89
* 1 2954
+ 2959 127
= 17 2960
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
imp 2958 2965
imp 2966 89
imp 2967 89
imp 2951 2968
imp 2969 89
imp 2970 89
imp 301 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 1401
imp 2980 89
imp 2981 89
imp 2884 2982
imp 2983 89
imp 2984 89
imp 2943 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2941 2999
imp 3000 89
imp 2937 3001
imp 3002 89
imp 2847 2661
+ 825 1
= 3005 792
imp 3006 89
all 3007
imp 3008 89
imp 3009 191
imp 3010 89
imp 3004 3011
imp 3012 89
* 5 1049
= 3014 70
imp 3013 3015
imp 3003 3016
imp 2932 3017
all 3018
all 3019
+ 1344 1
= 3021 127
imp 3022 89
all 3023
imp 3024 89
imp 3025 2036
= 128 1063
imp 3027 89
all 3028
imp 3029 89
= 1565 1074
v n18
= 169 3032
imp 3033 89
all 3034
imp 3035 89
imp 3036 340
all 3037
all 3038
* 2944 5
s 3040
= 1073 3041
imp 3042 89
all 3043
imp 3044 89
* 1 3041
+ 3046 479
= 17 3047
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
imp 3045 3052
imp 3053 89
imp 3054 89
imp 3039 3055
imp 3056 89
imp 3057 89
imp 301 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3066 2046
imp 3067 89
imp 3068 89
imp 3031 3069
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
imp 3080 89
all 3081
imp 3082 89
imp 3030 3083
imp 3084 89
imp 3026 3085
imp 3086 89
= 3021 256
imp 3088 89
all 3089
imp 3090 89
imp 3091 1329
= 257 1063
imp 3093 89
all 3094
imp 3095 89
= 1658 1074
imp 3066 2071
imp 3098 89
imp 3099 89
imp 3097 3100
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
imp 3111 89
all 3112
imp 3113 89
imp 3096 3114
imp 3115 89
imp 3092 3116
imp 3117 89
= 113 825
imp 3030 3119
+ 1063 1
= 3121 127
imp 3122 89
all 3123
imp 3124 89
imp 3125 191
imp 3126 89
imp 3120 3127
imp 3128 89
imp 3129 2104
imp 3118 3130
imp 3087 3131
all 3132
all 3133
all 3134
spec 2111 479 2272
spec 3135 127 3136
spec 3020 17 3137
spec 2837 5 3138
spec 2654 1 3139
mp 2538 3140 2272
mp 2483 3141 2272
mp 2251 3142 2272
refl 2291
law 3144
subst 2400 2291 70 3143 3145
= 1073 5
imp 3147 89
all 3148
imp 3149 89
= 113 112
imp 3151 89
all 3152
imp 3153 89
= 128 127
imp 3155 89
all 3156
imp 3157 89
= 2311 2179
imp 3159 89
all 3160
imp 3161 89
imp 2357 3162
imp 3158 3163
= 2094 479
imp 3165 89
all 3166
imp 3167 89
+ 2378 1
= 3169 2365
imp 3170 89
all 3171
imp 3172 89
imp 108 3173
imp 3168 3174
all 3175
= 1057 112
imp 3177 89
all 3178
imp 3179 89
* 619 17
+ 3181 1
= 3182 148
imp 3183 89
all 3184
imp 3185 89
imp 108 3186
imp 3180 3187
all 3188
all 3189
spec 157 17 2272
spec 3190 17 3191
spec 3176 256 3192
spec 3164 1 3193
spec 92 17 2272
mp 3154 3194 3195
+ 665 479
+ 3197 1
+ 5 479
= 3198 3199
imp 3200 89
all 3201
imp 3202 89
+ 875 5
+ 3204 1
= 3205 18
imp 3206 89
all 3207
imp 3208 89
= 2353 17
imp 3210 89
all 3211
imp 3212 89
imp 3209 3213
+ 1049 5
+ 3215 1
= 3216 18
imp 3217 89
all 3218
imp 3219 89
= 1050 17
imp 3221 89
all 3222
imp 3223 89
imp 3220 3224
all 3225
spec 166 256 2272
spec 3226 1 3227
spec 3214 127 3228
+ 875 619
+ 3230 1
= 3231 5
imp 3232 89
all 3233
imp 3234 89
+ 1 127
= 619 1
+ 1 479
= 2094 3238
spec 15 127 2272
spec 3239 1 3240
= 1 582
mp 2243 2272 2272
intro 3243
intro 3244
mp 2250 2272 3245
intro 3246
dne 3247
= 3198 619
imp 3249 89
all 3250
imp 3251 89
= 2094 3197
imp 3253 89
all 3254
imp 3255 89
= 1057 3230
imp 3257 89
all 3258
imp 3259 89
= 1057 5
imp 3261 89
all 3262
imp 3263 89
imp 3235 3264
imp 3260 3265
= 2260 5
imp 3267 89
all 3268
imp 3269 89
imp 108 3270
imp 2264 3271
all 3272
+ 256 127
spec 125 127 2272
spec 3273 3274 3275
spec 3266 479 3276
+ 127 256
= 3278 3274
spec 3254 256 2272
+ 479 665
= 3281 1
+ 127 127
+ 51 3283
= 1 3197
= 3197 1
+ 51 127
+ 3287 127
+ 51 479
+ 3289 1
+ 51 2094
= 3290 3291
+ 51 5
+ 3293 1
+ 51 8
= 3294 3295
all 3296
spec 23 51 2272
spec 3297 127 3298
spec 3292 127 3299
= 3197 3238
= 665 1
+ 127 51
spec 3239 51 3240
+ 479 51
= 1 3305
= 3305 1
+ 127 0
s 3308
+ 479 0
s 3310
= 3311 193
add0 127
law 3313
refl 3309
law 3315
subst 3312 3308 127 3314 3316
addS 127 0
law 3318
subst 3307 3309 256 3317 3319
refl 3303
law 3321
subst 3306 3303 256 3320 3322
subst 3302 3303 3287 3304 3323
refl 3274
law 3325
subst 3301 256 3287 3324 3326
subst 3286 3288 3284 3300 3327
subst 3285 3274 3284 3328 3326
+ 127 3287
+ 479 262
= 3331 3291
+ 619 8
+ 5 1057
= 3333 3334
all 3335
spec 34 127 2272
spec 3336 51 3337
spec 3332 127 3338
= 3281 2094
refl 3278
law 3341
subst 3340 256 3287 3324 3342
subst 3282 3330 3284 3339 3343
subst 3282 3284 3274 3329 3344
mp 3279 3280 3345
intro 3346
mp 3256 3277 3347
* 285 127
+ 3349 1
= 3350 619
imp 3351 89
all 3352
imp 3353 89
= 3198 3349
imp 3355 89
all 3356
imp 3357 89
* 285 479
= 3231 3359
imp 3360 89
all 3361
imp 3362 89
+ 3359 1
= 3364 5
imp 3365 89
all 3366
imp 3367 89
imp 3368 3235
imp 3363 3369
+ 1049 626
+ 3371 1
= 3372 17
imp 3373 89
all 3374
imp 3375 89
= 3372 5
imp 3377 89
all 3378
imp 3379 89
imp 108 3380
imp 3376 3381
all 3382
* 285 112
spec 125 3274 2272
spec 3383 3384 3385
spec 3370 479 3386
= 3198 3197
imp 3388 89
all 3389
imp 3390 89
= 3231 3230
imp 3392 89
all 3393
imp 3394 89
imp 3235 3235
imp 3395 3396
spec 3383 3274 3385
spec 3397 3384 3398
= 3274 3274
imp 3286 3235
spec 110 3274 2272
spec 3401 3274 3402
mp 3400 3403 3326
mp 3391 3399 3404
+ 3283 1
= 3406 3349
imp 3407 89
all 3408
imp 3409 89
= 3198 3283
imp 3411 89
all 3412
imp 3413 89
+ 479 479
= 3231 3415
imp 3416 89
all 3417
imp 3418 89
+ 3415 1
= 3420 5
imp 3421 89
all 3422
imp 3423 89
imp 3424 3235
imp 3419 3425
+ 112 112
spec 3383 3427 3385
spec 3426 3384 3428
= 3231 582
imp 3430 89
all 3431
imp 3432 89
imp 3264 3433
imp 2487 3434
+ 1049 17
+ 3436 1
+ 619 5
= 3437 3438
imp 3439 89
all 3440
imp 3441 89
imp 108 3442
imp 1054 3443
all 3444
= 2655 112
imp 3446 89
all 3447
imp 3448 89
+ 1249 17
+ 3450 1
= 3451 135
imp 3452 89
all 3453
imp 3454 89
imp 108 3455
imp 3449 3456
all 3457
all 3458
spec 144 256 2272
spec 3459 112 3460
spec 3445 127 3461
spec 3435 112 3462
mp 1559 3463 2272
= 2094 665
imp 3465 89
all 3466
imp 3467 89
= 1057 875
imp 3469 89
all 3470
imp 3471 89
imp 2357 3264
imp 3472 3473
spec 3273 256 3275
spec 3474 112 3475
spec 102 127 2272
mp 3468 3476 3477
mp 1559 3478 2272
mp 2098 3464 3479
mp 3414 3429 3480
= 3427 3384
= 3283 1
imp 3483 3424
spec 110 3427 2272
spec 3484 3384 3485
= 1 3349
= 3349 1
+ 51 51
* 3489 112
* 3489 127
= 3491 1
* 51 112
+ 3493 3493
* 51 127
+ 3495 3495
= 3496 1
+ 112 3493
+ 127 3495
= 3499 128
spec 56 112 2272
refl 3498
law 3502
subst 3500 3493 112 3501 3503
+ 1 3495
= 3496 3505
refl 3494
law 3507
subst 3506 3493 112 3501 3508
subst 3497 3498 3427 3504 3509
* 3489 1
+ 55 55
= 3511 3512
* 3293 1
+ 55 59
= 3514 3515
all 3516
spec 80 51 2272
spec 3517 51 3518
spec 3513 112 3519
subst 3492 3494 3427 3510 3520
* 1 127
= 3349 3522
= 1 3489
= 3489 1
+ 51 0
s 3526
= 3527 193
add0 51
law 3529
refl 3527
law 3531
subst 3528 3526 51 3530 3532
addS 51 0
law 3534
subst 3525 3527 285 3533 3535
refl 3489
law 3537
subst 3524 3489 285 3536 3538
refl 3384
law 3540
subst 3523 285 3489 3539 3541
subst 3488 3490 3427 3521 3542
subst 3487 3384 3427 3543 3541
mp 3482 3486 3544
mp 3410 3481 3545
mp 3358 3405 3546
mp 3358 3387 3547
= 285 0
imp 3549 2539
= 262 285
imp 3551 89
all 3552
imp 3553 89
= 7 285
imp 3555 89
all 3556
imp 3557 89
imp 3558 3352
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3554 3563
imp 3564 89
imp 3550 3565
imp 3566 89
imp 3549 191
* 285 5
+ 3569 1
= 3570 626
imp 3571 89
imp 3558 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3554 3577
imp 3578 89
imp 3568 3579
imp 3580 89
all 3572
imp 3582 89
imp 3581 3583
= 2113 792
imp 3585 89
imp 530 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
imp 266 3591
imp 3592 89
imp 2228 3593
imp 3594 89
all 3586
imp 3596 89
imp 3595 3597
all 3598
spec 2237 479 2272
spec 3599 285 3600
spec 3584 112 3601
mp 3567 3602 2272
mp 3354 3548 3603
mp 3252 3348 3604
mp 2242 3248 3605
refl 128
law 3607
subst 3242 128 479 3606 3608
subst 3237 128 3236 3241 3609
subst 3235 479 3236 3610 3604
mp 3203 3229 3611
mp 3150 3196 3612
subst 2315 70 2291 3146 3613
mp 2298 2399 3614
mp 2290 2292 3615
intro 3616
mp 2275 2283 3617
mp 117 2272 3618
intro 3619
gen 3620
mp 2253 2274 3621
intro 3622
dne 3623
intro 3624
intro 3625
intro 3626
intro 3627
gen 3628
gen 3629
gen 3630
gen 3631
gen 3632
intro 3633
imp 2140 89
all 3635
= 1 127
imp 1329 3637
= 2148 479
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 248 3643
imp 3644 89
imp 266 3645
imp 3646 89
imp 3638 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
spec 2163 17 2272
spec 3652 5 3653
all 2205
imp 3655 89
spec 2205 1 2272
imp 2539 2036
+ 2169 1
= 3659 479
imp 3660 89
imp 2178 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 474 3666
imp 3667 89
imp 3658 3668
imp 3669 89
imp 2539 3637
+ 2832 5
= 3672 479
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
imp 2202 3677
imp 3678 89
imp 474 3679
imp 3680 89
imp 3671 3681
imp 3682 89
imp 3683 2204
imp 3670 3684
imp 1055 1329
= 262 479
imp 3687 89
all 3688
imp 3689 89
= 7 619
imp 3691 89
all 3692
imp 3693 89
= 3169 619
imp 3695 89
imp 3694 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3690 3701
imp 3702 89
imp 3686 3703
imp 3704 89
= 1 479
imp 1055 3706
* 479 1
+ 3708 5
= 3709 619
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 2178 3714
imp 3715 89
imp 3690 3716
imp 3717 89
imp 3707 3718
imp 3719 89
imp 3720 2181
imp 3705 3721
all 3722
= 2203 626
imp 3724 89
imp 2202 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 600 3730
imp 3731 89
imp 2198 3732
imp 3733 89
= 1 619
imp 2036 3735
= 2129 626
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 530 3741
imp 3742 89
imp 600 3743
imp 3744 89
imp 3736 3745
imp 3746 89
= 2113 619
imp 3747 3748
imp 3734 3749
all 3750
all 3751
spec 2226 112 2272
spec 3752 17 3753
spec 3723 5 3754
spec 3685 1 3755
mp 2214 3756 2272
mp 2140 3757 2272
mp 2114 3657 3758
intro 3759
mp 3656 2272 3760
intro 3761
gen 3762
mp 3636 3654 3763
intro 3764
dne 3765
intro 3766
gen 3767
gen 3768
gen 3769
mp 2238 3634 3770
intro 3771
imp 2036 89
imp 3683 2207
imp 3670 3774
imp 474 3775
imp 3720 2184
imp 3705 3777
imp 3690 3778
all 3779
imp 3748 89
imp 530 3781
imp 3782 89
imp 3747 3783
imp 3734 3784
imp 600 3785
all 3786
all 3787
spec 2220 112 2272
spec 3788 17 3789
spec 3780 5 3790
spec 3776 1 3791
= 0 17
imp 3793 89
= 2 112
imp 3795 89
all 3796
imp 3797 89
= 0 1
imp 3799 89
imp 3800 359
imp 97 3801
spec 210 0 2272
spec 3802 17 3803
spec 97 17 2272
mp 3798 3804 3805
refl 0
law 3807
subst 191 0 17 2272 3808
mp 2036 2272 3809
intro 3810
mp 3794 3806 3811
mp 600 3792 3812
mp 2214 3813 2272
mp 2140 3814 2272
mp 2114 2272 2272
intro 3816
intro 3817
mp 2116 3815 3818
intro 3819
dne 3820
mp 2114 2272 3821
intro 3822
= 552 1
mp 2128 2272 2272
intro 3825
intro 3826
mp 2139 2272 3827
intro 3828
dne 3829
mp 2036 3830 2272
spec 3 1 2272
= 552 13
= 463 1
* 0 5
spec 49 5 2272
* 1 17
= 463 3837
refl 69
law 3839
subst 3838 17 0 2272 3840
subst 3834 3835 0 3836 3841
refl 2113
law 3843
subst 3833 69 0 3842 3844
subst 3824 2 1 3832 3845
subst 3824 1 112 3831 3846
mp 2114 2272 3847
intro 3848
mp 3773 3823 3849
intro 3850
dne 3851
intro 3852
intro 3853
gen 3854
gen 3855
gen 3856
gen 3857
mp 2227 3772 3858
intro 3859
mp 2211 2272 2272
intro 3861
intro 3862
mp 2213 2272 3863
intro 3864
dne 3865
mp 600 3866 2272
= 169 127
imp 3868 89
all 3869
imp 3870 89
= 552 127
imp 3872 89
imp 3871 3873
imp 3874 89
+ 2832 17
= 3876 479
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 3871 3881
imp 3882 89
imp 2168 3878
imp 3884 89
* 479 127
+ 3886 1
= 3887 619
imp 3888 89
imp 3694 3889
imp 3890 89
= 112 1
= 5 17
imp 3893 89
imp 3892 3894
+ 2169 5
= 3896 479
imp 3897 89
imp 618 3898
imp 3899 89
= 767 619
imp 3901 89
all 3902
imp 3903 89
+ 3886 17
= 3905 619
imp 3906 89
imp 3904 3907
imp 3908 89
+ 2365 1
= 3910 619
imp 3911 89
imp 3694 3912
imp 3913 89
= 127 5
imp 3915 2187
imp 3916 89
imp 3914 3917
imp 3909 3918
= 257 626
imp 3920 89
all 3921
imp 3922 89
* 619 479
+ 3924 112
= 3925 626
imp 3926 89
imp 3923 3927
imp 3928 89
= 7 626
imp 3930 89
all 3931
imp 3932 89
* 619 5
+ 3934 1
= 3935 626
imp 3936 89
imp 3933 3937
imp 3938 89
= 479 5
imp 3892 89
imp 3940 3941
imp 3942 89
imp 3939 3943
imp 3929 3944
all 3945
= 767 792
imp 3947 89
all 3948
imp 3949 89
* 626 619
+ 3951 17
= 3952 792
imp 3953 89
imp 3950 3954
imp 3955 89
= 7 792
imp 3957 89
all 3958
imp 3959 89
* 626 5
+ 3961 1
= 3962 792
imp 3963 89
imp 3960 3964
imp 3965 89
= 619 5
imp 3967 2187
imp 3968 89
imp 3966 3969
imp 3956 3970
all 3971
all 3972
= 767 825
imp 3974 89
all 3975
imp 3976 89
* 792 112
+ 3978 17
= 3979 825
imp 3980 89
imp 3977 3981
imp 3982 89
= 7 825
imp 3984 89
all 3985
imp 3986 89
* 792 5
+ 3988 1
= 3989 825
imp 3990 89
imp 3987 3991
imp 3992 89
imp 3993 2189
imp 3983 3994
all 3995
all 3996
all 3997
= 2170 1063
imp 3999 89
imp 2168 4000
imp 4001 89
= 2180 1063
imp 4003 89
imp 2178 4004
imp 4005 89
imp 4006 2189
imp 4002 4007
all 4008
all 4009
all 4010
all 4011
spec 2196 479 2272
spec 4012 127 4013
spec 3998 112 4014
spec 3973 5 4015
spec 3946 1 4016
spec 3919 17 4017
mp 3900 4018 2272
mp 3885 4019 2272
mp 3893 2272 2272
intro 4021
intro 4022
mp 3895 4020 4023
intro 4024
dne 4025
subst 3891 5 17 4026 2272
intro 4027
mp 2168 2272 2272
mp 3877 4029 2272
intro 4030
mp 3885 4028 4031
mp 2174 2272 4032
intro 4033
gen 4034
mp 3879 2272 4035
intro 4036
dne 4037
intro 4038
mp 3880 2272 2272
intro 4040
intro 4041
mp 3882 2272 4042
intro 4043
dne 4044
mp 3880 4039 4045
intro 4046
mp 3871 2272 2272
intro 4048
intro 4049
mp 3882 2272 4050
intro 4051
dne 4052
mp 3871 4047 4053
intro 4054
= 5 127
imp 2539 4056
imp 474 3883
imp 4058 89
imp 4057 4059
mp 4058 2272 2272
intro 4061
intro 4062
mp 4060 2272 4063
intro 4064
dne 4065
mp 474 4066 2272
mp 3883 4055 4067
intro 4068
mp 2204 2272 2272
intro 4070
intro 4071
mp 2206 2272 4072
intro 4073
dne 4074
mp 2204 4069 4075
intro 4076
mp 2202 2272 2272
intro 4078
intro 4079
mp 2206 2272 4080
intro 4081
dne 4082
mp 2202 4077 4083
intro 4084
mp 2207 4085 2272
mp 3875 2272 4086
intro 4087
gen 4088
mp 2209 3867 4089
intro 4090
dne 4091
intro 4092
intro 4093
intro 4094
gen 4095
gen 4096
gen 4097
gen 4098
mp 2221 3860 4099
intro 4100
= 479 193
imp 4102 89
all 4103
spec 452 127 2272
= 262 413
imp 4106 89
all 4107
imp 4108 89
= 262 256
imp 4110 89
all 4111
imp 4112 89
= 257 5
imp 4114 89
all 4115
imp 4116 89
imp 4117 359
imp 4113 4118
imp 108 359
imp 266 4120
all 4121
spec 125 51 2272
spec 4122 168 4123
spec 4119 127 4124
imp 97 283
spec 175 0 2272
spec 4126 17 4127
mp 3798 4128 3805
mp 4109 4125 4129
intro 4029
intro 4131
mp 2173 2272 4132
intro 4133
dne 4134
mp 2168 4130 4135
mp 3690 4105 4136
= 127 17
imp 2185 89
imp 4138 4139
imp 4140 89
= 257 6
imp 4142 89
all 4143
imp 4144 89
* 193 127
+ 4146 112
= 4147 619
imp 4148 89
imp 4145 4149
imp 4150 89
* 193 17
+ 4152 5
= 4153 619
imp 4154 89
imp 173 4155
imp 4156 89
= 113 479
imp 4158 89
all 4159
imp 4160 89
= 2094 112
imp 4162 89
all 4163
imp 4164 89
imp 2258 89
all 4166
imp 4167 89
= 479 1
imp 4168 4169
imp 3264 4170
spec 214 127 2272
spec 4171 17 4172
= 767 168
imp 4174 89
all 4175
imp 4176 89
* 6 112
+ 4178 17
= 4179 626
+ 58 127
= 4181 626
imp 4182 478
imp 4180 4183
imp 4177 4184
+ 321 112
= 4186 792
+ 1006 479
= 4188 792
imp 4189 204
imp 4187 4190
imp 1977 4191
all 4192
+ 1533 127
= 4194 825
= 689 825
imp 4196 204
imp 4195 4197
imp 1652 4198
all 4199
all 4200
= 671 1063
= 674 1063
imp 4203 204
imp 4202 4204
imp 669 4205
all 4206
all 4207
all 4208
= 671 1206
= 674 1206
imp 4211 204
imp 4210 4212
imp 669 4213
all 4214
all 4215
all 4216
all 4217
spec 683 619 2272
spec 4218 1 4219
spec 4209 5 4220
spec 4201 112 4221
spec 4193 17 4222
spec 4185 127 4223
mp 173 4224 2272
mp 4154 4225 2272
mp 4148 4226 2272
mp 4165 4173 4227
= 1073 168
imp 4229 89
all 4230
imp 4231 89
* 6 479
+ 4233 127
= 4234 626
+ 58 17
= 4236 626
imp 4237 4168
imp 4235 4238
imp 4232 4239
= 2353 413
imp 4241 89
all 4242
imp 4243 89
+ 321 479
= 4245 792
+ 1006 112
= 4247 792
imp 4248 204
imp 4246 4249
imp 4244 4250
all 4251
= 1050 256
imp 4253 89
all 4254
imp 4255 89
+ 1533 619
= 4257 825
imp 4258 4197
imp 4256 4259
all 4260
all 4261
spec 4209 112 4220
spec 4262 5 4263
spec 4252 127 4264
spec 4240 17 4265
mp 4145 4266 2272
mp 4148 4267 2272
mp 4154 4268 2272
mp 4161 4228 4269
mp 4138 2272 4270
+ 4146 5
= 4147 4272
= 3236 42
imp 4274 4138
= 3238 13
imp 4276 3940
all 4277
spec 46 112 2272
spec 4278 5 4279
spec 4275 4146 4280
= 4234 1
= 626 1
= 4179 4236
refl 127
law 4285
subst 3706 127 17 4270 4286
refl 4153
law 4288
subst 4284 17 127 4287 4289
= 1 4179
subst 4291 4153 619 2272 4289
subst 4283 4153 4272 4290 4292
subst 4282 619 4272 4293 2272
mp 4273 4281 4294
mp 2185 4271 4295
intro 4296
intro 4297
mp 4154 2272 2272
intro 4299
intro 4300
mp 4156 2272 4301
intro 4302
dne 4303
mp 4154 4298 4304
intro 4305
mp 173 2272 2272
intro 4307
intro 4308
mp 4156 2272 4309
intro 4310
dne 4311
mp 173 4306 4312
intro 4313
* 1 112
+ 4315 17
= 4316 626
imp 4317 89
imp 2279 4318
imp 4319 89
subst 4320 479 193 2272 2272
mp 4157 4314 4321
intro 4322
mp 4148 2272 2272
intro 4324
intro 4325
mp 4150 2272 4326
intro 4327
dne 4328
mp 4148 4323 4329
intro 4330
mp 4145 2272 2272
intro 4332
intro 4333
mp 4150 2272 4334
intro 4335
dne 4336
mp 4145 4331 4337
intro 4338
* 1 479
+ 4340 127
= 4341 626
imp 4342 89
imp 3150 4343
imp 4344 89
subst 4345 479 193 2272 2272
mp 4151 4339 4346
mp 4141 2272 4347
intro 4348
gen 4349
mp 4104 4137 4350
intro 4351
dne 4352
intro 4353
intro 4354
gen 4355
gen 4356
gen 4357
gen 4358
gen 4359
gen 4360
mp 2197 4101 4361
intro 4362
= 2113 127
imp 4364 89
imp 530 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 359 4373
spec 2125 5 2272
spec 4374 1 4375
spec 3802 1 3803
spec 97 1 2272
mp 97 4377 4378
subst 191 0 1 2272 3808
mp 191 2272 4380
intro 4381
mp 3800 4379 4382
mp 359 4376 4383
imp 3636 89
imp 3683 89
all 4386
imp 4387 89
spec 4386 1 2272
imp 2207 3683
imp 2184 3720
all 4391
imp 3783 3747
all 4393
all 4394
spec 2144 112 2272
spec 4395 17 4396
spec 4392 5 4397
spec 4390 1 4398
mp 2117 4399 2272
mp 2140 4389 4400
intro 4401
mp 4388 2272 4402
intro 4403
gen 4404
mp 2119 2272 4405
intro 4406
dne 4407
mp 4385 2272 4408
intro 4409
gen 4410
mp 2122 4384 4411
intro 4412
dne 4413
mp 2162 2272 4414
intro 4415
= 5 5
imp 191 4417
+ 59 17
= 4419 17
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 186 4424
imp 4425 89
imp 359 4426
imp 4427 89
imp 4418 4428
imp 4429 89
spec 2160 5 2272
refl 5
law 4432
intro 4433
mp 4418 2272 4434
imp 359 3800
spec 189 0 2272
spec 4436 1 4437
mp 359 4438 2272
= 1 5
refl 1
law 4441
subst 4440 1 0 2272 4442
mp 3799 4439 4443
intro 4444
dne 4445
intro 4446
mp 4427 4435 4447
intro 4448
mp 4430 4431 4449
intro 4450
mp 2162 2272 4451
intro 4452
mp 192 4416 4453
intro 4454
dne 4455
gen 4456
gen 4457
mp 2164 4363 4458
intro 4459
spec 4436 17 4437
= 262 168
imp 4462 89
all 4463
imp 4464 89
imp 186 359
imp 4465 4466
spec 4122 193 4123
spec 4467 17 4468
spec 4126 1 4127
mp 97 4470 4378
mp 283 4469 4471
mp 530 2272 2272
intro 4473
intro 4474
mp 2116 2272 4475
intro 4476
dne 4477
mp 530 4472 4478
mp 600 4461 4479
refl 17
law 4481
subst 2127 17 0 2272 4482
mp 3793 4480 4483
intro 4484
dne 4485
intro 4486
mp 2128 2272 4487
mp 530 2272 4478
spec 2131 5 2272
mp 2116 2272 3818
intro 4491
dne 4492
mp 2114 4490 4493
intro 4494
mp 2133 4489 4495
intro 4496
intro 4497
mp 2137 4488 4498
intro 4499
intro 4500
gen 4501
gen 4502
gen 4503
gen 4504
mp 2145 4460 4505
intro 4506
spec 452 1 2272
mp 359 4508 2272
+ 148 1
= 4510 127
imp 4511 89
imp 2202 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
= 2113 479
imp 4521 89
imp 530 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
subst 2146 5 193 2272 4433
= 7 168
imp 4532 89
all 4533
imp 4534 89
+ 1006 5
= 4536 127
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
imp 4535 4541
imp 4542 89
imp 4543 89
all 4544
spec 430 1 2272
spec 429 17 4546
= 7 256
imp 4548 89
all 4549
imp 4550 89
+ 1533 1
= 4552 479
imp 4553 89
imp 4551 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
= 7 665
imp 4563 89
all 4564
imp 4565 89
+ 670 1
= 4567 619
imp 4568 89
imp 4566 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
spec 4575 1 2272
imp 688 4538
imp 4579 89
spec 4557 5 2272
mp 688 2272 2272
mp 4537 4582 2272
intro 4583
mp 4580 4581 4584
intro 4585
mp 4559 4578 4586
intro 4587
mp 4577 2272 4588
intro 4589
gen 4590
mp 4539 2272 4591
intro 4592
dne 4593
intro 4594
mp 4540 2272 2272
intro 4596
intro 4597
mp 4542 2272 4598
intro 4599
dne 4600
mp 4540 4595 4601
intro 4602
mp 4535 2272 2272
intro 4604
intro 4605
mp 4542 2272 4606
intro 4607
dne 4608
mp 4535 4603 4609
intro 4610
mp 4543 4611 2272
mp 4562 2272 4612
intro 4613
gen 4614
mp 4545 4547 4615
intro 4616
dne 4617
subst 4530 193 5 4531 4618
mp 4520 2272 4619
intro 4620
gen 4621
mp 196 4509 4622
intro 4623
dne 4624
intro 4625
gen 4626
gen 4627
mp 2126 4507 4628
intro 4629
imp 1559 89
* 17 413
+ 2103 4632
+ 70 4632
= 4633 4634
+ 2336 1
= 4636 4510
= 2336 148
imp 4637 4638
= 2294 8
= 2293 5
imp 4640 4641
all 4642
spec 40 2103 2272
spec 4643 70 4644
spec 4639 4632 4645
* 112 256
+ 2336 4647
= 4648 1
* 18 413
+ 112 17
* 4651 256
= 4652 1
* 256 17
* 193 112
+ 148 4647
= 4655 4656
+ 127 5
= 1 4658
mp 2093 2272 2272
intro 4660
intro 4661
mp 2101 2272 4662
intro 4663
dne 4664
imp 2357 89
imp 4666 4168
spec 254 127 2272
spec 4667 112 4668
mp 4631 4669 2272
mp 1564 4665 4670
refl 113
law 4672
subst 4659 113 127 4671 4673
subst 3706 127 113 4674 4286
s 4658
* 4676 112
= 4677 1
* 17 112
+ 17 4679
+ 3837 4680
= 1 4656
= 4656 1
+ 3837 4632
* 5 112
+ 4685 4647
+ 4685 1
= 4686 4687
= 4647 1
+ 51 112
* 17 4690
* 112 3287
= 4692 1
* 17 51
+ 4694 4679
* 112 51
* 112 127
+ 4696 4697
+ 1 4697
= 4698 4699
spec 53 17 2272
refl 4695
law 4702
subst 4700 4694 17 4701 4703
* 112 262
+ 4696 368
= 4705 4706
* 127 8
+ 2179 2832
= 4708 4709
all 4710
spec 74 17 2272
spec 4711 51 4712
spec 4707 112 4713
subst 4693 4695 4680 4704 4714
= 4647 368
= 256 1
+ 112 51
= 128 3236
spec 15 112 2272
spec 4719 51 4720
= 1 3303
= 3303 1
+ 112 0
s 4724
= 3309 193
add0 112
law 4727
refl 4725
law 4729
subst 4726 4724 112 4728 4730
addS 112 0
law 4732
subst 4723 4725 413 4731 4733
refl 4718
law 4735
subst 4722 4718 413 4734 4736
subst 4717 4718 4690 4721 4737
refl 4632
law 4739
subst 4716 413 4690 4738 4740
subst 4689 4691 4680 4715 4741
refl 4684
law 4743
subst 4688 4632 4680 4742 4744
+ 1 4647
= 4656 4746
= 368 4315
spec 66 17 2272
spec 4748 1 4749
refl 4634
law 4751
subst 4747 70 3837 4750 4752
subst 4683 4684 4681 4745 4753
subst 4682 4634 4681 4754 4752
+ 1 112
+ 51 4756
* 4757 17
+ 5 127
+ 51 4759
* 4760 112
= 4761 1
+ 3837 4679
+ 17 4763
+ 112 4687
+ 4685 113
= 4765 4766
+ 127 8
+ 5 128
= 4768 4769
all 4770
spec 34 17 2272
spec 4771 3837 4772
spec 4767 4679 4773
* 51 17
* 4756 17
+ 4775 4776
* 4759 112
+ 3493 4778
= 4779 1
+ 17 4776
+ 112 4778
= 4782 113
= 4778 1
+ 3837 463
+ 4685 2169
= 4786 4687
= 2832 3522
spec 66 112 2272
spec 4788 17 4789
refl 4785
law 4791
subst 4787 463 4679 4790 4792
* 4759 1
+ 59 2832
= 4794 4795
spec 80 1 2272
spec 79 112 4797
spec 4796 17 4798
subst 4784 4785 4763 4793 4799
refl 4781
law 4801
subst 4783 4776 4763 4800 4802
+ 1 4778
= 4779 4804
spec 56 17 2272
refl 4777
law 4807
subst 4805 4775 17 4806 4808
subst 4780 4781 4764 4803 4809
* 4760 1
+ 55 4794
= 4811 4812
spec 3517 4756 3518
spec 4813 17 4814
subst 4762 4777 4764 4810 4815
subst 4762 4764 4681 4774 4816
= 4677 4315
s 113
= 4676 1
+ 4756 51
+ 4759 51
= 4822 1
+ 1 4690
+ 5 262
= 4825 3295
spec 34 1 2272
spec 33 51 4827
spec 4826 112 4828
+ 1 4718
+ 5 3303
= 4831 8
refl 4830
law 4833
subst 4832 4718 4690 4721 4834
+ 4759 1
= 4836 4769
spec 23 1 2272
spec 22 112 4838
spec 4837 51 4839
subst 4823 4830 4824 4835 4840
subst 4823 4824 4757 4829 4841
s 4756
= 1 4822
+ 4756 0
s 4845
+ 4759 0
s 4847
= 4848 193
add0 4756
law 4850
refl 4846
law 4852
subst 4849 4845 4756 4851 4853
addS 4756 0
law 4855
subst 4823 4846 4843 4854 4856
refl 4821
law 4858
subst 4844 4821 4843 4857 4859
= 4676 193
spec 4719 1 4720
refl 4819
law 4863
subst 4861 113 4756 4862 4864
subst 4820 4843 4821 4860 4865
subst 4820 4821 4757 4842 4866
* 4819 17
refl 4868
law 4869
subst 4818 4819 4757 4867 4870
subst 4678 4758 4681 4817 4871
subst 4678 4681 4634 4755 4872
subst 4657 113 127 4675 4873
* 665 112
= 1 4875
= 18 0
imp 1713 4877
+ 619 479
* 59 4879
= 4880 17
imp 4881 89
imp 1173 4882
imp 4883 89
imp 4884 89
imp 1683 4885
imp 4886 89
imp 4887 89
imp 1750 4888
imp 4889 89
imp 4890 89
imp 1715 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 669 4905
imp 4906 89
imp 4878 4907
imp 4908 89
imp 2487 2539
imp 2514 2546
imp 4911 89
imp 4912 89
imp 2435 4913
imp 4914 89
imp 4915 89
imp 2490 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 2242 4930
imp 4931 89
imp 4910 4932
imp 4933 89
s 875
+ 4935 1
= 4936 665
imp 4937 89
all 4938
imp 4939 89
imp 4940 191
= 1073 875
imp 4942 89
all 4943
imp 4944 89
= 2410 1214
= 1073 2592
imp 4947 89
all 4948
imp 4949 89
+ 2597 479
= 17 4951
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
imp 4950 4956
imp 4957 89
imp 4958 89
imp 2589 4959
imp 4960 89
imp 4961 89
imp 301 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 2459 1299
imp 4971 89
imp 4972 89
imp 4970 4973
imp 4974 89
imp 4975 89
imp 4946 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 4945 4990
imp 4991 89
imp 4941 4992
imp 4993 89
* 1 256
= 4875 4995
imp 4994 4996
imp 4934 4997
imp 1054 1329
imp 1139 1401
imp 5000 89
imp 5001 89
imp 1102 5002
imp 5003 89
imp 5004 89
imp 1064 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 1061 5019
imp 5020 89
imp 4999 5021
imp 5022 89
s 1049
+ 5024 1
= 5025 875
imp 5026 89
all 5027
imp 5028 89
imp 5029 191
= 2353 1049
imp 5031 89
all 5032
imp 5033 89
= 2580 1344
= 1073 2771
imp 5036 89
all 5037
imp 5038 89
+ 2776 479
= 17 5040
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
imp 5039 5045
imp 5046 89
imp 5047 89
imp 2768 5048
imp 5049 89
imp 5050 89
imp 301 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 2617 1299
imp 5060 89
imp 5061 89
imp 5059 5062
imp 5063 89
imp 5064 89
imp 5035 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5034 5079
imp 5080 89
imp 5030 5081
imp 5082 89
* 1 665
= 1147 5084
imp 5083 5085
imp 5023 5086
all 5087
imp 3449 1329
= 113 792
imp 5090 89
all 5091
imp 5092 89
= 1335 1206
imp 2701 1404
imp 5095 89
imp 5096 89
imp 5094 5097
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
imp 5108 89
all 5109
imp 5110 89
imp 5093 5111
imp 5112 89
imp 5089 5113
imp 5114 89
s 1249
+ 5116 1
= 5117 413
imp 5118 89
all 5119
imp 5120 89
imp 5121 191
= 767 1249
imp 5123 89
all 5124
imp 5125 89
= 1436 1473
= 1073 2954
imp 5128 89
all 5129
imp 5130 89
+ 2959 479
= 17 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5131 5137
imp 5138 89
imp 5139 89
imp 2951 5140
imp 5141 89
imp 5142 89
imp 301 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5151 1511
imp 5152 89
imp 5153 89
imp 5127 5154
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
imp 5126 5168
imp 5169 89
imp 5122 5170
imp 5171 89
= 1832 1534
imp 5172 5173
imp 5115 5174
all 5175
all 5176
spec 1540 127 2272
spec 5177 112 5178
spec 5088 17 5179
spec 4998 18 5180
mp 2067 5181 2272
imp 2404 191
imp 2435 4973
imp 5184 89
imp 5185 89
imp 2411 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 2409 5200
imp 5201 89
imp 5183 5202
imp 5203 89
= 113 0
imp 4940 5205
+ 626 127
* 59 5207
= 5208 17
imp 5209 89
imp 1173 5210
imp 5211 89
imp 5212 89
imp 2459 5213
imp 5214 89
imp 5215 89
imp 4970 5216
imp 5217 89
imp 5218 89
imp 4946 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 4945 5233
imp 5234 89
imp 5206 5235
imp 5236 89
imp 5204 5237
imp 4934 5238
imp 2574 191
imp 1102 5062
imp 5241 89
imp 5242 89
imp 2581 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 2579 5257
imp 5258 89
imp 5240 5259
imp 5260 89
imp 5029 216
imp 2617 1757
imp 5263 89
imp 5264 89
imp 5059 5265
imp 5266 89
imp 5267 89
imp 5035 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 5034 5282
imp 5283 89
imp 5262 5284
imp 5285 89
imp 5261 5286
imp 5023 5287
all 5288
= 2655 413
imp 5290 89
all 5291
imp 5292 89
imp 5293 191
= 1436 1206
imp 2701 1511
imp 5296 89
imp 5297 89
imp 5295 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 3950 5312
imp 5313 89
imp 5294 5314
imp 5315 89
imp 5121 216
imp 5151 2008
imp 5318 89
imp 5319 89
imp 5127 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5126 5334
imp 5335 89
imp 5317 5336
imp 5337 89
imp 5316 5338
imp 5115 5339
all 5340
all 5341
spec 2034 127 2272
spec 5342 112 5343
spec 5289 17 5344
spec 5239 5 5345
mp 2067 5346 2272
mp 2092 5347 2272
mp 4909 5182 5348
refl 4654
law 5350
subst 4876 4654 4650 5349 5351
subst 4653 4654 4634 4874 5352
+ 4685 4680
+ 5 5354
= 1 4652
+ 5 17
* 5357 4690
+ 17 112
* 5359 3287
= 5360 1
+ 5 4685
+ 5362 4680
* 17 127
+ 17 5364
+ 5365 1
+ 5364 1
+ 17 5367
= 5366 5368
+ 112 8
= 159 5370
all 5371
spec 23 5 2272
spec 5372 4685 5373
spec 5369 4680 5374
* 5 4690
+ 5376 4691
* 17 3287
+ 5378 4692
= 5379 1
+ 5362 4691
+ 5365 4692
= 5382 5366
refl 5381
law 5384
subst 5383 4691 4680 4715 5385
+ 1 4692
= 5379 5387
= 5378 1
* 5 51
+ 5390 4685
+ 4694 5364
+ 1 5364
= 5392 5393
spec 53 5 2272
refl 5391
law 5396
subst 5394 5390 5 5395 5397
* 17 262
+ 4694 70
= 5399 5400
* 112 8
+ 148 368
= 5402 5403
all 5404
spec 74 5 2272
spec 5405 51 5406
spec 5401 112 5407
subst 5389 5391 5362 5398 5408
refl 5377
law 5410
subst 5388 5376 5362 5409 5411
subst 5380 5381 5363 5386 5412
* 5359 1
+ 70 368
= 5414 5415
* 135 1
+ 368 59
= 5417 5418
all 5419
spec 80 5 2272
spec 5420 17 5421
spec 5416 4690 5422
subst 5361 5377 5363 5413 5423
subst 5361 5363 5355 5375 5424
* 5357 413
* 5359 256
= 5427 5414
refl 5426
law 5429
subst 5428 413 4690 4738 5430
= 4652 4995
= 113 4756
spec 15 17 2272
spec 5433 5 5434
refl 4650
law 5436
subst 5432 18 5357 5435 5437
subst 4653 5426 5358 5431 5438
subst 4653 5358 5355 5425 5439
subst 5356 4650 5355 5440 5437
+ 5362 4632
+ 5365 4647
= 5443 5366
refl 5442
law 5445
subst 5444 4632 4680 4742 5446
= 4648 4746
= 2336 1
= 2336 70
refl 2103
law 5451
subst 5450 413 4690 4738 5452
subst 5449 5376 5362 5409 5453
refl 4633
law 5455
subst 5448 2103 5362 5454 5456
subst 4649 5442 5363 5447 5457
subst 4649 5363 5355 5375 5458
subst 4649 5355 4650 5441 5459
subst 4649 4650 4634 5353 5460
mp 4635 4646 5461
mp 2104 2272 5462
intro 5463
= 2336 64
imp 2487 191
imp 2514 1299
imp 5467 89
imp 5468 89
imp 2435 5469
imp 5470 89
imp 5471 89
imp 2490 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 2242 5486
imp 5487 89
imp 5466 5488
imp 5489 89
imp 5490 191
imp 2487 5491
imp 3224 191
= 1204 1063
imp 1102 1302
imp 5495 89
imp 5496 89
imp 5494 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 2257 5511
imp 5512 89
imp 5493 5513
imp 5514 89
imp 5515 191
imp 3224 5516
all 5517
spec 1327 127 2272
spec 5518 112 5519
spec 5492 17 5520
mp 1559 5521 2272
mp 2067 5522 2272
subst 2127 17 0 5523 4482
= 4995 3835
imp 5204 191
imp 2404 5526
spec 5518 413 5519
spec 5527 5 5528
= 128 256
imp 5530 89
all 5531
imp 5532 89
= 2094 5
imp 5534 89
all 5535
imp 5536 89
imp 5537 2357
imp 2487 5538
= 1050 5
imp 5540 89
all 5541
imp 5542 89
imp 108 5543
imp 3224 5544
all 5545
spec 125 256 2272
spec 5546 112 5547
spec 5539 413 5548
mp 1559 5549 2272
spec 102 112 2272
mp 5533 5550 5551
mp 1652 5529 5552
mp 2092 5553 2272
subst 2146 5 0 5554 4433
* 0 256
= 5556 1
= 1 3835
spec 49 1 2272
refl 48
law 5560
subst 5558 48 0 5559 5561
* 0 4690
spec 49 4690 2272
= 5556 48
* 0 413
refl 5566
law 5567
subst 5565 413 4690 4738 5568
subst 5557 5563 0 5564 5569
subst 5557 0 48 5562 5570
subst 5525 0 5 5555 5571
subst 5465 0 17 5524 5572
mp 2104 2272 5573
intro 5574
mp 4631 5464 5575
intro 5576
dne 5577
intro 5578
intro 5579
intro 5580
gen 5581
gen 5582
gen 5583
gen 5584
gen 5585
mp 2112 4630 5586
intro 5587
imp 261 89
= 112 17
imp 5590 89
= 17 112
imp 5592 89
imp 3941 4117
imp 737 5594
spec 210 17 2272
spec 5595 112 5596
imp 3150 89
= 8 479
imp 5599 89
all 5600
imp 5601 89
imp 5598 5602
spec 254 112 2272
spec 5603 17 5604
mp 5589 5605 2272
mp 1334 5597 5606
subst 2127 17 112 2272 4482
mp 5590 2272 5608
intro 5609
mp 5593 5607 5610
+ 256 5
= 5612 479
imp 5613 5239
+ 665 17
= 5615 619
imp 5616 5288
all 5617
+ 875 17
= 5619 626
imp 2659 1329
imp 2725 1401
imp 5622 89
imp 5623 89
imp 2701 5624
imp 5625 89
imp 5626 89
imp 2666 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 2664 5641
imp 5642 89
imp 5621 5643
imp 5644 89
imp 2753 191
imp 2796 1299
imp 5647 89
imp 5648 89
imp 2701 5649
imp 5650 89
imp 5651 89
imp 2760 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 2758 5666
imp 5667 89
imp 5646 5668
imp 5669 89
= 5117 1049
imp 5671 89
all 5672
imp 5673 89
imp 5674 216
= 1050 1249
imp 5676 89
all 5677
imp 5678 89
= 2759 1473
imp 2796 1757
imp 5681 89
imp 5682 89
imp 5151 5683
imp 5684 89
imp 5685 89
imp 5680 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5679 5700
imp 5701 89
imp 5675 5702
imp 5703 89
imp 5670 5704
imp 5645 5705
imp 5620 5706
all 5707
all 5708
= 1554 792
= 2838 127
imp 5711 89
all 5712
imp 5713 89
imp 5714 1329
= 128 825
imp 5716 89
all 5717
imp 5718 89
= 1565 1111
imp 2884 1627
imp 5721 89
imp 5722 89
imp 5720 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5719 5737
imp 5738 89
imp 5715 5739
imp 5740 89
= 2838 256
imp 5742 89
all 5743
imp 5744 89
imp 5745 191
= 257 825
imp 5747 89
all 5748
imp 5749 89
= 1658 1111
imp 2884 1686
imp 5752 89
imp 5753 89
imp 5751 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5750 5768
imp 5769 89
imp 5746 5770
imp 5771 89
+ 1481 1
= 5773 256
imp 5774 89
all 5775
imp 5776 89
imp 5777 216
= 257 1214
imp 5779 89
all 5780
imp 5781 89
= 1658 1112
s 2850
= 169 5784
imp 5785 89
all 5786
imp 5787 89
imp 5788 340
all 5789
all 5790
s 2761
* 5792 5
s 5793
= 1073 5794
imp 5795 89
all 5796
imp 5797 89
* 1 5794
+ 5799 479
= 17 5800
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
imp 5798 5805
imp 5806 89
imp 5807 89
imp 5791 5808
imp 5809 89
imp 5810 89
imp 301 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 1760
imp 5820 89
imp 5821 89
imp 5783 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5782 5836
imp 5837 89
imp 5778 5838
imp 5839 89
imp 5772 5840
imp 5741 5841
imp 5710 5842
all 5843
all 5844
all 5845
spec 1788 127 2272
spec 5846 112 5847
spec 5709 1 5848
spec 5618 17 5849
spec 5614 5 5850
mp 1979 5851 2272
mp 2067 5852 2272
mp 2092 5853 2272
mp 4909 2272 5854
intro 5855
gen 5856
mp 1981 5611 5857
intro 5858
dne 5859
mp 2029 2272 5860
intro 5861
imp 1713 191
imp 1750 1686
imp 5864 89
imp 5865 89
imp 1715 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 669 5880
imp 5881 89
imp 5863 5882
imp 5883 89
= 1 18
= 13 51
= 767 112
imp 5887 89
all 5888
imp 5889 89
imp 5890 1821
= 1335 619
imp 1395 1888
imp 5893 89
imp 5894 89
imp 1241 5895
imp 5896 89
imp 5897 89
imp 5892 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 3154 5912
imp 5913 89
imp 5891 5914
imp 5915 89
imp 5890 1329
imp 1241 1404
imp 5918 89
imp 5919 89
imp 5892 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 3154 5934
imp 5935 89
imp 5917 5936
imp 5937 89
= 257 127
imp 5939 89
all 5940
imp 5941 89
imp 5942 2036
= 1565 626
imp 1371 2046
imp 5945 89
imp 5946 89
imp 5944 5947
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
imp 5958 89
all 5959
imp 5960 89
imp 3158 5961
imp 5962 89
imp 5943 5963
imp 5964 89
imp 5942 191
imp 1624 1299
imp 5967 89
imp 5968 89
imp 1371 5969
imp 5970 89
imp 5971 89
imp 5944 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 3158 5986
imp 5987 89
imp 5966 5988
imp 5989 89
imp 5990 2186
imp 5965 5991
= 1073 479
imp 5993 89
all 5994
imp 5995 89
imp 5996 1329
= 2489 792
imp 2514 1401
imp 5999 89
imp 6000 89
imp 1600 6001
imp 6002 89
imp 6003 89
imp 5998 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 3168 6018
imp 6019 89
imp 5997 6020
imp 6021 89
imp 5996 191
imp 1600 5469
imp 6024 89
imp 6025 89
imp 5998 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 3168 6040
imp 6041 89
imp 6023 6042
imp 6043 89
imp 6044 104
imp 6022 6045
all 6046
= 2353 112
imp 6048 89
all 6049
imp 6050 89
imp 6051 1329
= 113 619
imp 6053 89
all 6054
imp 6055 89
= 1335 825
imp 2435 1404
imp 6058 89
imp 6059 89
imp 6057 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 6056 6074
imp 6075 89
imp 6052 6076
imp 6077 89
imp 6051 191
imp 2435 1793
imp 6080 89
imp 6081 89
imp 6057 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6056 6096
imp 6097 89
imp 6079 6098
imp 6099 89
imp 6100 104
imp 6078 6101
all 6102
all 6103
spec 1819 17 2272
spec 6104 17 6105
spec 6047 5 6106
spec 5992 51 6107
imp 2202 2036
= 1565 127
imp 1858 2046
imp 6111 89
imp 6112 89
imp 6110 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 737 6127
imp 6128 89
imp 6109 6129
imp 6130 89
subst 6131 112 17 2272 2272
mp 5938 6108 6132
spec 1912 17 2272
mp 5916 6133 6134
subst 2146 5 51 6135 4433
= 262 51
imp 1707 191
imp 1652 6138
imp 3213 191
= 25 619
imp 6141 89
all 6142
imp 6143 89
= 1204 825
imp 2435 1302
imp 6146 89
imp 6147 89
imp 6145 6148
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
imp 6159 89
all 6160
imp 6161 89
imp 6144 6162
imp 6163 89
imp 6140 6164
imp 6165 89
imp 6166 191
imp 3213 6167
all 6168
spec 1327 112 2272
spec 6169 168 6170
spec 6139 1 6171
refl 112
law 6173
subst 3637 112 17 2272 6174
spec 92 168 2272
subst 4551 17 112 6175 6176
mp 1977 6172 6177
mp 2004 6178 2272
subst 4440 1 0 6179 4442
subst 6137 0 1 6180 3530
subst 5886 51 5 6136 6181
refl 8
law 6183
subst 5885 8 51 6182 6184
imp 4551 1821
= 1658 127
imp 1683 1888
imp 6188 89
imp 6189 89
imp 1858 6190
imp 6191 89
imp 6192 89
imp 6187 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 4117 6207
imp 6208 89
imp 6186 6209
imp 6210 89
= 413 193
refl 168
law 6213
subst 6212 17 112 6175 6214
spec 1912 168 2272
subst 6211 168 413 6215 6216
subst 5884 51 8 6185 6217
mp 2029 2272 6218
intro 6219
mp 5591 5862 6220
intro 6221
dne 6222
mp 2029 2272 6223
intro 6224
= 13 0
imp 1559 191
imp 1600 5969
imp 6228 89
imp 6229 89
imp 1566 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 1564 6244
imp 6245 89
imp 6227 6246
imp 6247 89
imp 6248 191
imp 1559 6249
spec 6169 17 6170
spec 6250 5 6251
mp 261 6252 2272
mp 1425 6253 2272
subst 2146 5 0 6254 4433
= 2 0
= 113 413
imp 6257 89
all 6258
imp 6259 89
imp 737 3150
imp 1559 6261
imp 108 2357
imp 3213 6263
all 6264
spec 125 413 2272
spec 6265 17 6266
spec 6262 168 6267
mp 261 6268 2272
spec 102 17 2272
mp 6260 6269 6270
mp 1977 6172 6271
mp 2004 6272 2272
subst 4440 1 0 6273 4442
add0 0
law 6275
subst 6256 0 1 6274 6276
subst 6226 0 5 6255 6277
subst 5885 8 0 6278 6184
= 1709 5
imp 6280 89
all 6281
imp 6282 89
imp 6283 1914
= 8 665
imp 6285 89
all 6286
imp 6287 89
= 1823 1249
imp 1750 1949
imp 6290 89
imp 6291 89
imp 6289 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6288 6306
imp 6307 89
imp 6284 6308
imp 6309 89
imp 6283 6310
spec 1972 413 2272
spec 6311 168 6312
= 1709 6
imp 6314 89
all 6315
imp 6316 89
imp 3150 6317
spec 175 413 2272
spec 6318 17 6319
mp 261 6320 2272
mp 1430 6313 6321
subst 5884 0 8 6279 6322
mp 2029 2272 6323
intro 6324
mp 5589 6225 6325
intro 6326
dne 6327
intro 6328
intro 6329
gen 6330
gen 6331
gen 6332
gen 6333
mp 2035 5588 6334
intro 6335
intro 3808
mp 1915 2272 6337
= 169 17
imp 6339 89
all 6340
imp 6341 89
spec 181 5 2272
imp 108 2279
imp 1294 6344
= 257 17
imp 6346 89
all 6347
imp 6348 89
imp 108 4117
imp 6349 6350
all 6351
spec 125 6 2272
spec 6352 1 6353
spec 6345 5 6354
mp 186 6355 2272
mp 204 6356 2272
mp 6342 6343 6357
intro 6358
dne 6359
intro 6360
mp 1967 6338 6361
intro 6362
intro 6363
gen 6364
gen 6365
mp 1973 6336 6366
intro 6367
spec 919 1 2272
imp 6342 1821
= 25 17
imp 6371 89
all 6372
imp 6373 89
= 1204 479
imp 1276 1888
imp 6376 89
imp 6377 89
imp 1940 6378
imp 6379 89
imp 6380 89
imp 6375 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6374 6395
imp 6396 89
imp 6370 6397
imp 6398 89
* 52 51
= 6400 1
+ 5 0
= 6402 5
+ 17 0
= 6404 17
= 1883 5
imp 6406 5916
imp 944 6407
imp 1043 6408
imp 1043 6409
imp 6405 6410
= 4724 112
= 1073 1148
imp 6413 89
all 6414
imp 6415 89
+ 1153 479
= 17 6417
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
imp 6416 6422
imp 6423 89
imp 6424 89
imp 1146 6425
imp 6426 89
imp 6427 89
imp 301 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
= 257 1148
imp 6437 89
all 6438
imp 6439 89
+ 1153 127
= 17 6441
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
imp 6440 6446
imp 6447 89
imp 6448 89
imp 1146 6449
imp 6450 89
imp 6451 89
imp 301 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
imp 5942 1821
imp 1624 1888
imp 6462 89
imp 6463 89
imp 1371 6464
imp 6465 89
imp 6466 89
imp 5944 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 3158 6481
imp 6482 89
imp 6461 6483
imp 6484 89
imp 1884 6485
imp 944 6486
imp 6460 6487
imp 6436 6488
imp 6412 6489
all 6490
= 3308 127
imp 5996 1821
imp 2514 1888
imp 6494 89
imp 6495 89
imp 1600 6496
imp 6497 89
imp 6498 89
imp 5998 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 3168 6513
imp 6514 89
imp 6493 6515
imp 6516 89
imp 1884 6517
imp 944 6518
imp 1882 6519
imp 1858 6520
imp 6492 6521
all 6522
all 6523
= 2353 619
imp 6525 89
all 6526
imp 6527 89
imp 6528 1821
= 1057 619
imp 6530 89
all 6531
imp 6532 89
= 1062 825
imp 1139 1888
imp 6535 89
imp 6536 89
imp 2435 6537
imp 6538 89
imp 6539 89
imp 6534 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 6533 6554
imp 6555 89
imp 6529 6556
imp 6557 89
imp 1884 6558
imp 1173 6559
imp 1276 6560
imp 1940 6561
imp 6375 6562
all 6563
all 6564
all 6565
= 1050 626
imp 6567 89
all 6568
imp 6569 89
imp 6570 1055
= 2260 626
imp 6572 89
all 6573
imp 6574 89
= 2665 1063
imp 1102 2728
imp 6577 89
imp 6578 89
imp 6576 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6575 6593
imp 6594 89
imp 6571 6595
imp 6596 89
imp 1278 6597
imp 1173 6598
imp 1395 6599
imp 1241 6600
imp 5892 6601
all 6602
all 6603
all 6604
all 6605
= 1204 626
= 2655 619
imp 6608 89
all 6609
imp 6610 89
imp 6611 1055
= 1057 792
imp 6613 89
all 6614
imp 6615 89
= 1062 1206
imp 2701 1182
imp 6618 89
imp 6619 89
imp 6617 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 6616 6634
imp 6635 89
imp 6612 6636
imp 6637 89
imp 1278 6638
imp 1173 6639
imp 1276 6640
imp 1371 6641
imp 6607 6642
all 6643
all 6644
all 6645
all 6646
all 6647
spec 1552 5 2272
spec 6648 5 6649
spec 6606 51 6650
spec 6566 0 6651
spec 6524 1 6652
spec 6491 1 6653
spec 6411 51 6654
add0 5
law 6656
mp 6403 6655 6657
mp 874 6658 2272
mp 874 6659 2272
mp 355 6660 2272
* 5390 51
= 6662 1
spec 53 1 2272
= 6662 52
refl 6400
law 6666
subst 6665 52 1 6664 6667
subst 6663 52 1 6664 6668
mp 6401 6661 6669
mp 6399 2272 6670
intro 6671
gen 6672
mp 918 6369 6673
intro 6674
dne 6675
gen 6676
mp 1913 6368 6677
intro 6678
= 767 1251
imp 6680 89
all 6681
imp 6682 89
+ 1256 112
= 17 6684
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
imp 6683 6689
imp 6690 89
imp 6691 89
imp 1248 6692
imp 6693 89
imp 6694 89
imp 301 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
all 6704
spec 919 127 2272
= 127 112
imp 1173 89
all 6708
spec 919 17 2272
= 479 127
= 69 193
imp 6712 89
all 6713
= 59 0
imp 6715 89
spec 198 59 2272
= 0 59
spec 4436 59 4437
= 262 148
imp 6720 89
all 6721
imp 6722 89
imp 359 6723
imp 600 6724
spec 366 5 2272
spec 6725 1 6726
= 767 1346
imp 6728 89
all 6729
imp 6730 89
+ 1351 112
= 17 6732
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
imp 6731 6737
imp 6738 89
imp 6739 89
imp 1343 6740
imp 6741 89
imp 6742 89
imp 301 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 359
spec 1018 619 2272
spec 6752 5 6753
mp 1395 6754 2272
mp 266 6727 6755
= 767 1833
imp 6757 89
all 6758
imp 6759 89
+ 1838 112
= 17 6761
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
imp 6760 6766
imp 6767 89
imp 6768 89
imp 1831 6769
imp 6770 89
imp 6771 89
imp 301 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6780 359
spec 1018 112 2272
spec 6781 1 6782
mp 1173 6783 2272
mp 359 6756 6784
mp 363 6719 6785
= 1 69
refl 59
law 6788
subst 6787 59 0 2272 6789
mp 6718 6786 6790
intro 6791
mp 6716 6717 6792
= 619 479
* 619 193
* 479 193
= 6795 6796
* 626 193
= 6798 6795
= 626 619
imp 6799 6800
* 792 193
= 6802 221
= 792 5
imp 6803 6804
all 6805
spec 229 619 2272
spec 6806 479 6807
spec 6801 1 6808
* 626 1
* 619 1
= 6810 6811
* 626 463
= 6813 1
* 69 619
* 479 69
* 463 626
= 6817 1
= 127 1
* 69 479
* 463 619
= 6821 1
* 17 479
* 5 6823
* 619 463
= 1 6825
= 6825 1
* 5 17
* 479 6828
* 619 4679
= 6830 1
* 5 2378
* 619 112
* 17 6833
= 6834 70
* 1 619
= 6811 6836
spec 66 479 2272
spec 6837 17 6838
refl 6832
law 6840
subst 6835 2378 6823 6839 6841
* 5 479
* 6843 17
* 17 619
* 6845 1
* 17 6811
= 6846 6847
* 148 1
* 112 59
= 6849 6850
all 6851
spec 86 5 2272
spec 6852 479 6853
spec 6848 17 6854
* 2365 17
* 3181 112
= 6857 4315
spec 6837 5 6838
refl 6856
law 6860
subst 6858 2365 6843 6859 6861
= 1 6857
* 3181 1
* 619 70
= 6864 6865
* 3961 1
* 626 59
= 6867 6868
all 6869
spec 86 479 2272
spec 6870 5 6871
spec 6866 17 6872
subst 6863 6856 6829 6873 6861
subst 6831 6856 6844 6862 6874
subst 6831 6844 6832 6855 6875
subst 6831 6832 6824 6842 6876
= 6825 6811
spec 4748 5 4749
refl 6816
law 6880
subst 6878 69 6828 6879 6881
subst 6827 6829 6824 6877 6882
subst 6826 6816 6824 6883 6881
* 6828 479
* 4679 1
* 17 368
= 6886 6887
spec 6852 17 6853
spec 6888 479 6889
= 6821 6836
refl 6820
law 6892
subst 6891 69 6828 6879 6893
subst 6822 6885 6824 6890 6894
subst 6822 6824 6816 6884 6895
= 1 6821
= 2353 1575
imp 6898 89
all 6899
imp 6900 89
+ 1580 619
= 17 6902
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 6901 6907
imp 6908 89
imp 6909 89
imp 1573 6910
imp 6911 89
imp 6912 89
imp 301 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
= 5207 792
= 479 0
imp 2842 6923
* 59 825
= 6925 17
imp 6926 89
imp 1173 6927
imp 6928 89
imp 6929 89
imp 2908 6930
imp 6931 89
imp 6932 89
imp 2884 6933
imp 6934 89
imp 6935 89
imp 2849 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
all 6948
imp 6949 89
imp 2847 6950
imp 6951 89
imp 6924 6952
imp 6953 89
= 3021 825
imp 6955 89
all 6956
imp 6957 89
= 619 0
imp 6958 6959
= 3005 1063
imp 6961 89
all 6962
imp 6963 89
+ 1111 112
= 6965 1074
= 257 2859
imp 6967 89
all 6968
imp 6969 89
+ 2864 127
= 17 6971
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
imp 6970 6976
imp 6977 89
imp 6978 89
imp 2857 6979
imp 6980 89
imp 6981 89
imp 301 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
* 59 1063
= 6991 17
imp 6992 89
imp 1173 6993
imp 6994 89
imp 6995 89
imp 6990 6996
imp 6997 89
imp 6998 89
imp 3066 6999
imp 7000 89
imp 7001 89
imp 6966 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 6964 7016
imp 7017 89
imp 6960 7018
imp 7019 89
+ 792 479
= 7021 825
= 1050 1114
imp 7023 89
all 7024
imp 7025 89
+ 1119 626
= 17 7027
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
imp 7026 7032
imp 7033 89
imp 7034 89
imp 1110 7035
imp 7036 89
imp 7037 89
imp 301 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
* 368 619
= 7047 127
imp 6703 7048
imp 6921 7049
imp 7046 7050
imp 7022 7051
imp 7020 7052
+ 1473 1
= 7054 1063
imp 7055 89
all 7056
imp 7057 89
= 626 0
imp 7058 7059
= 3121 1206
imp 7061 89
all 7062
imp 7063 89
+ 1074 112
= 7065 1103
v n19
= 169 7067
imp 7068 89
all 7069
imp 7070 89
imp 7071 340
all 7072
all 7073
* 5784 5
s 7075
= 1073 7076
imp 7077 89
all 7078
imp 7079 89
* 1 7076
+ 7081 479
= 17 7082
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
imp 7080 7087
imp 7088 89
imp 7089 89
imp 7074 7090
imp 7091 89
imp 7092 89
imp 301 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
= 257 3041
imp 7102 89
all 7103
imp 7104 89
+ 3046 127
= 17 7106
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
imp 7105 7111
imp 7112 89
imp 7113 89
imp 3039 7114
imp 7115 89
imp 7116 89
imp 301 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
* 59 1206
= 7126 17
imp 7127 89
imp 1173 7128
imp 7129 89
imp 7130 89
imp 7125 7131
imp 7132 89
imp 7133 89
imp 7101 7134
imp 7135 89
imp 7136 89
imp 7066 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 7064 7151
imp 7152 89
imp 7060 7153
imp 7154 89
+ 825 619
= 7156 1063
= 2655 1077
imp 7158 89
all 7159
imp 7160 89
+ 1082 792
= 17 7162
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
imp 7161 7167
imp 7168 89
imp 7169 89
imp 1072 7170
imp 7171 89
imp 7172 89
imp 301 7173
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
= 767 1216
imp 7182 89
all 7183
imp 7184 89
+ 1221 112
= 17 7186
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
imp 7185 7191
imp 7192 89
imp 7193 89
imp 1213 7194
imp 7195 89
imp 7196 89
imp 301 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
= 2541 479
imp 7205 7206
imp 1139 7207
imp 7181 7208
imp 7157 7209
imp 7155 7210
all 7211
+ 1112 1
= 7213 1206
imp 7214 89
all 7215
imp 7216 89
= 792 0
imp 7217 7218
+ 1206 1
= 7220 1111
imp 7221 89
all 7222
imp 7223 89
+ 1103 112
= 7225 1065
v n20
= 169 7227
imp 7228 89
all 7229
imp 7230 89
imp 7231 340
all 7232
all 7233
s 3032
* 7235 5
s 7236
= 1073 7237
imp 7238 89
all 7239
imp 7240 89
* 1 7237
+ 7242 479
= 17 7243
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
imp 7241 7248
imp 7249 89
imp 7250 89
imp 7234 7251
imp 7252 89
imp 7253 89
imp 301 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
= 257 7076
imp 7263 89
all 7264
imp 7265 89
+ 7081 127
= 17 7267
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 7266 7272
imp 7273 89
imp 7274 89
imp 7074 7275
imp 7276 89
imp 7277 89
imp 301 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
* 59 1111
= 7287 17
imp 7288 89
imp 1173 7289
imp 7290 89
imp 7291 89
imp 7286 7292
imp 7293 89
imp 7294 89
imp 7262 7295
imp 7296 89
imp 7297 89
imp 7226 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 7224 7312
imp 7313 89
imp 7219 7314
imp 7315 89
+ 1063 626
= 7317 1206
imp 6751 1175
imp 2725 7319
imp 2701 7320
imp 7318 7321
imp 7316 7322
all 7323
all 7324
+ 1075 1
= 7326 1111
imp 7327 89
all 7328
imp 7329 89
= 825 0
imp 7330 7331
+ 1111 1
= 7333 1074
imp 7334 89
all 7335
imp 7336 89
+ 1065 112
= 7338 2667
v n21
= 169 7340
imp 7341 89
all 7342
imp 7343 89
imp 7344 340
all 7345
all 7346
s 7067
* 7348 5
s 7349
= 1073 7350
imp 7351 89
all 7352
imp 7353 89
* 1 7350
+ 7355 479
= 17 7356
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
imp 7354 7361
imp 7362 89
imp 7363 89
imp 7347 7364
imp 7365 89
imp 7366 89
imp 301 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
= 257 7237
imp 7376 89
all 7377
imp 7378 89
+ 7242 127
= 17 7380
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
imp 7379 7385
imp 7386 89
imp 7387 89
imp 7234 7388
imp 7389 89
imp 7390 89
imp 301 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
* 59 1074
= 7400 17
imp 7401 89
imp 1173 7402
imp 7403 89
imp 7404 89
imp 7399 7405
imp 7406 89
imp 7407 89
imp 7375 7408
imp 7409 89
imp 7410 89
imp 7339 7411
imp 7412 89
imp 7413 89
all 7414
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
imp 7337 7425
imp 7426 89
imp 7332 7427
imp 7428 89
imp 1173 6926
imp 2908 7430
imp 2884 7431
imp 2849 7432
imp 7429 7433
all 7434
all 7435
all 7436
+ 2582 1
= 7438 1074
imp 7439 89
all 7440
imp 7441 89
imp 7442 1055
+ 1074 1
= 7444 1103
imp 7445 89
all 7446
imp 7447 89
+ 2667 112
= 7449 2850
v n22
= 169 7451
imp 7452 89
all 7453
imp 7454 89
imp 7455 340
all 7456
all 7457
s 7227
* 7459 5
s 7460
= 1073 7461
imp 7462 89
all 7463
imp 7464 89
* 1 7461
+ 7466 479
= 17 7467
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
imp 7465 7472
imp 7473 89
imp 7474 89
imp 7458 7475
imp 7476 89
imp 7477 89
imp 301 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
= 257 7350
imp 7487 89
all 7488
imp 7489 89
+ 7355 127
= 17 7491
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
imp 7490 7496
imp 7497 89
imp 7498 89
imp 7347 7499
imp 7500 89
imp 7501 89
imp 301 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 7510 1179
imp 7511 89
imp 7512 89
imp 7486 7513
imp 7514 89
imp 7515 89
imp 7450 7516
imp 7517 89
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 7448 7530
imp 7531 89
imp 7443 7532
imp 7533 89
imp 6990 1279
imp 3066 7535
imp 6966 7536
imp 7534 7537
all 7538
all 7539
all 7540
all 7541
+ 2761 1
= 7543 619
imp 7544 89
all 7545
imp 7546 89
imp 7547 1055
= 1057 1065
imp 7549 89
all 7550
imp 7551 89
= 1062 3032
v n23
= 169 7554
imp 7555 89
all 7556
imp 7557 89
imp 7558 340
all 7559
all 7560
s 7340
* 7562 5
s 7563
= 1073 7564
imp 7565 89
all 7566
imp 7567 89
* 1 7564
+ 7569 479
= 17 7570
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
imp 7568 7575
imp 7576 89
imp 7577 89
imp 7561 7578
imp 7579 89
imp 7580 89
imp 301 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
imp 7589 1182
imp 7590 89
imp 7591 89
imp 7553 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
all 7604
imp 7605 89
imp 7552 7606
imp 7607 89
imp 7548 7608
imp 7609 89
= 1204 1103
imp 7101 1280
imp 7611 7612
imp 7610 7613
all 7614
all 7615
all 7616
all 7617
all 7618
spec 1289 792 2272
spec 7619 626 7620
spec 7542 479 7621
spec 7437 127 7622
spec 7325 112 7623
spec 7212 17 7624
spec 7053 5 7625
mp 6954 7626 2272
mp 6922 7627 2272
mp 6921 7628 2272
mp 1371 7629 2272
mp 1882 7630 2272
subst 6897 6820 112 7631 6893
subst 6819 6820 6816 6896 7632
imp 2842 6959
imp 2908 6996
imp 7635 89
imp 7636 89
imp 2884 7637
imp 7638 89
imp 7639 89
imp 2849 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 2847 7654
imp 7655 89
imp 7634 7656
imp 7657 89
imp 6958 7059
imp 6990 7131
imp 7660 89
imp 7661 89
imp 3066 7662
imp 7663 89
imp 7664 89
imp 6966 7665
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
imp 6964 7679
imp 7680 89
imp 7659 7681
imp 7682 89
* 368 626
= 7684 127
imp 6703 7685
imp 6921 7686
imp 7046 7687
imp 7022 7688
imp 7683 7689
imp 7058 7218
imp 7125 7292
imp 7692 89
imp 7693 89
imp 7101 7694
imp 7695 89
imp 7696 89
imp 7066 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
imp 7064 7711
imp 7712 89
imp 7691 7713
imp 7714 89
= 1174 479
imp 7205 7716
imp 1139 7717
imp 7181 7718
imp 7157 7719
imp 7715 7720
all 7721
imp 7217 7331
imp 7286 7405
imp 7724 89
imp 7725 89
imp 7262 7726
imp 7727 89
imp 7728 89
imp 7226 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
imp 7224 7743
imp 7744 89
imp 7723 7745
imp 7746 89
imp 6751 6926
imp 2725 7748
imp 2701 7749
imp 7318 7750
imp 7747 7751
all 7752
all 7753
= 1063 0
imp 7330 7755
* 59 1103
= 7757 17
imp 7758 89
imp 1173 7759
imp 7760 89
imp 7761 89
imp 7399 7762
imp 7763 89
imp 7764 89
imp 7375 7765
imp 7766 89
imp 7767 89
imp 7339 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
all 7780
imp 7781 89
imp 7337 7782
imp 7783 89
imp 7756 7784
imp 7785 89
imp 1173 6992
imp 2908 7787
imp 2884 7788
imp 2849 7789
imp 7786 7790
all 7791
all 7792
all 7793
spec 7542 619 7621
spec 7794 127 7795
spec 7754 112 7796
spec 7722 17 7797
spec 7690 5 7798
mp 7658 7799 2272
mp 6922 7800 2272
mp 6921 7801 2272
mp 1371 7802 2272
mp 1882 7803 2272
subst 6818 112 6816 7633 7804
* 5 6845
= 1 6817
* 6828 619
spec 6888 619 6889
* 1 626
= 6817 7810
refl 6815
law 7812
subst 7811 69 6828 6879 7813
subst 6818 7808 7806 7809 7814
subst 7807 6815 7806 7815 7813
* 619 6828
* 626 4679
= 7818 1
* 5 3181
* 626 112
* 17 7821
= 7822 70
= 6810 7810
spec 66 619 2272
spec 7824 17 7825
refl 7820
law 7827
subst 7823 3181 6845 7826 7828
* 5 619
* 7830 17
* 17 626
* 7832 1
* 17 6810
= 7833 7834
spec 6852 619 6853
spec 7835 17 7836
* 3934 17
* 626 17
* 7839 112
= 7840 4315
spec 7824 5 7825
refl 7838
law 7843
subst 7841 3934 7830 7842 7844
= 1 7840
* 7839 1
* 626 70
= 7847 7848
* 3988 1
* 792 59
= 7850 7851
all 7852
spec 86 619 2272
spec 7853 5 7854
spec 7849 17 7855
subst 7846 7838 7817 7856 7844
subst 7819 7838 7831 7845 7857
subst 7819 7831 7820 7837 7858
subst 7819 7820 7806 7829 7859
= 6813 6810
* 619 69
refl 7862
law 7863
subst 7861 69 6828 6879 7864
subst 6814 7817 7806 7860 7865
subst 6814 7806 6815 7816 7866
subst 6814 6815 6816 7805 7867
subst 6812 69 193 2272 7868
mp 6797 6809 7869
mp 6794 2272 7870
intro 7871
gen 7872
mp 6714 6793 7873
intro 7874
dne 7875
mp 6711 2272 7876
intro 7877
gen 7878
mp 6709 6710 7879
intro 7880
dne 7881
mp 6707 2272 7882
intro 7883
gen 7884
mp 6705 6706 7885
intro 7886
dne 7887
mp 5590 2272 7888
intro 7889
gen 7890
mp 6705 6706 7891
intro 7892
dne 7893
mp 37 2272 7894
intro 7895
gen 7896
mp 1333 5606 7897
intro 7898
dne 7899
mp 104 2272 7900
intro 7901
spec 6250 1 6251
mp 261 7903 2272
mp 1814 7904 2272
subst 4440 1 0 7905 4442
subst 2186 0 1 7906 6254
mp 104 2272 7907
intro 7908
mp 5589 7902 7909
intro 7910
dne 7911
intro 7912
intro 7913
gen 7914
gen 7915
gen 7916
gen 7917
mp 1820 6679 7918
intro 7919
imp 4940 4877
imp 2459 4885
imp 7922 89
imp 7923 89
imp 4970 7924
imp 7925 89
imp 7926 89
imp 4946 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 4945 7941
imp 7942 89
imp 7921 7943
imp 7944 89
= 4651 0
imp 5029 7946
+ 626 619
* 59 7948
= 7949 17
imp 7950 89
imp 1173 7951
imp 7952 89
imp 7953 89
imp 2617 7954
imp 7955 89
imp 7956 89
imp 5059 7957
imp 7958 89
imp 7959 89
imp 5035 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
imp 5034 7974
imp 7975 89
imp 7947 7976
imp 7977 89
= 1823 0
imp 5674 7979
+ 792 626
* 59 7981
= 7982 17
imp 7983 89
imp 1173 7984
imp 7985 89
imp 7986 89
imp 2796 7987
imp 7988 89
imp 7989 89
imp 5151 7990
imp 7991 89
imp 7992 89
imp 5680 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
imp 5679 8007
imp 8008 89
imp 7980 8009
imp 8010 89
* 665 1
* 1147 8012
* 8013 1823
* 1049 17
= 8014 8015
= 169 1344
imp 8017 89
all 8018
imp 8019 89
imp 8020 340
all 8021
all 8022
* 1249 112
s 8024
+ 8025 1
* 5116 5
s 8027
= 8026 8028
imp 8029 89
all 8030
imp 8031 89
* 1 8028
+ 8033 8024
= 17 8034
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
imp 8032 8039
imp 8040 89
imp 8041 89
imp 8023 8042
imp 8043 89
imp 8044 89
imp 301 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
* 1214 127
s 8054
+ 8055 1
= 8056 1483
imp 8057 89
all 8058
imp 8059 89
+ 1488 8054
= 17 8061
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
imp 8060 8066
imp 8067 89
imp 8068 89
imp 1480 8069
imp 8070 89
imp 8071 89
imp 301 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
* 1344 479
s 8081
+ 8082 1
= 8083 1447
imp 8084 89
all 8085
imp 8086 89
+ 1452 8081
= 17 8088
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 8087 8093
imp 8094 89
imp 8095 89
imp 1444 8096
imp 8097 89
imp 8098 89
imp 301 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
+ 875 665
= 8108 1049
+ 1049 875
= 8110 1249
* 1473 619
s 8112
+ 8113 1
= 8114 1725
imp 8115 89
all 8116
imp 8117 89
+ 1730 8112
= 17 8119
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 8118 8124
imp 8125 89
imp 8126 89
imp 1722 8127
imp 8128 89
imp 8129 89
imp 301 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
= 767 1483
imp 8139 89
all 8140
imp 8141 89
+ 1488 112
= 17 8143
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
imp 8142 8148
imp 8149 89
imp 8150 89
imp 1480 8151
imp 8152 89
imp 8153 89
imp 301 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
* 8015 1
* 8163 1751
= 8164 8024
= 5773 1249
imp 8166 89
all 8167
imp 8168 89
= 1751 0
imp 8169 8170
= 2655 1214
imp 8172 89
all 8173
imp 8174 89
= 2942 1112
+ 825 792
* 59 8177
= 8178 17
imp 8179 89
imp 1173 8180
imp 8181 89
imp 8182 89
imp 2979 8183
imp 8184 89
imp 8185 89
imp 5819 8186
imp 8187 89
imp 8188 89
imp 8176 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 8175 8203
imp 8204 89
imp 8171 8205
imp 8206 89
imp 8165 8207
imp 8162 8208
imp 8107 8209
imp 8138 8210
imp 8111 8211
+ 1249 1049
= 8213 1214
* 1112 626
s 8215
+ 8216 1
= 8217 2592
imp 8218 89
all 8219
imp 8220 89
+ 2597 8215
= 17 8222
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 8221 8227
imp 8228 89
imp 8229 89
imp 2589 8230
imp 8231 89
imp 8232 89
imp 301 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
= 767 1447
imp 8242 89
all 8243
imp 8244 89
+ 1452 112
= 17 8246
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
imp 8245 8251
imp 8252 89
imp 8253 89
imp 1444 8254
imp 8255 89
imp 8256 89
imp 301 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
= 4880 8054
+ 1445 1
= 8267 1214
imp 8268 89
all 8269
imp 8270 89
= 4879 0
imp 8271 8272
= 2838 1344
imp 8274 89
all 8275
imp 8276 89
+ 1112 112
= 8278 1075
= 169 7235
imp 8280 89
all 8281
imp 8282 89
imp 8283 340
all 8284
all 8285
s 2944
* 8287 5
s 8288
= 1073 8289
imp 8290 89
all 8291
imp 8292 89
* 1 8289
+ 8294 479
= 17 8295
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
imp 8293 8300
imp 8301 89
imp 8302 89
imp 8286 8303
imp 8304 89
imp 8305 89
imp 301 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
imp 8311 89
all 8312
imp 8313 89
= 257 5794
imp 8315 89
all 8316
imp 8317 89
+ 5799 127
= 17 8319
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
imp 8318 8324
imp 8325 89
imp 8326 89
imp 5791 8327
imp 8328 89
imp 8329 89
imp 301 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
+ 1063 825
* 59 8339
= 8340 17
imp 8341 89
imp 1173 8342
imp 8343 89
imp 8344 89
imp 8338 8345
imp 8346 89
imp 8347 89
imp 8314 8348
imp 8349 89
imp 8350 89
imp 8279 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
all 8360
imp 8361 89
imp 8362 89
all 8363
imp 8364 89
imp 8277 8365
imp 8366 89
imp 8273 8367
imp 8368 89
imp 8266 8369
imp 8265 8370
imp 2459 8371
imp 8241 8372
imp 8214 8373
all 8374
+ 1214 1249
= 8376 1344
= 767 1725
imp 8378 89
all 8379
imp 8380 89
+ 1730 112
= 17 8382
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 8381 8387
imp 8388 89
imp 8389 89
imp 1722 8390
imp 8391 89
imp 8392 89
imp 301 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
+ 1723 1
= 8402 1344
imp 8403 89
all 8404
imp 8405 89
= 7948 0
imp 8406 8407
= 3021 1473
imp 8409 89
all 8410
imp 8411 89
+ 1075 112
= 8413 2582
= 169 7348
imp 8415 89
all 8416
imp 8417 89
imp 8418 340
all 8419
all 8420
s 5784
* 8422 5
s 8423
= 1073 8424
imp 8425 89
all 8426
imp 8427 89
* 1 8424
+ 8429 479
= 17 8430
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
imp 8428 8435
imp 8436 89
imp 8437 89
imp 8421 8438
imp 8439 89
imp 8440 89
imp 301 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
imp 8446 89
all 8447
imp 8448 89
= 257 8289
imp 8450 89
all 8451
imp 8452 89
+ 8294 127
= 17 8454
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
imp 8453 8459
imp 8460 89
imp 8461 89
imp 8286 8462
imp 8463 89
imp 8464 89
imp 301 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
+ 1206 1063
* 59 8474
= 8475 17
imp 8476 89
imp 1173 8477
imp 8478 89
imp 8479 89
imp 8473 8480
imp 8481 89
imp 8482 89
imp 8449 8483
imp 8484 89
imp 8485 89
imp 8414 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
all 8495
imp 8496 89
imp 8497 89
all 8498
imp 8499 89
imp 8412 8500
imp 8501 89
imp 8408 8502
imp 8503 89
imp 7950 8504
imp 8401 8505
imp 2617 8506
imp 5059 8507
imp 8377 8508
all 8509
all 8510
+ 2590 1
= 8512 1473
imp 8513 89
all 8514
imp 8515 89
= 7981 0
imp 8516 8517
= 7054 1112
imp 8519 89
all 8520
imp 8521 89
+ 2582 112
= 8523 2761
= 169 7459
imp 8525 89
all 8526
imp 8527 89
imp 8528 340
all 8529
all 8530
s 7235
* 8532 5
s 8533
= 1073 8534
imp 8535 89
all 8536
imp 8537 89
* 1 8534
+ 8539 479
= 17 8540
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
imp 8538 8545
imp 8546 89
imp 8547 89
imp 8531 8548
imp 8549 89
imp 8550 89
imp 301 8551
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
all 8557
imp 8558 89
= 257 8424
imp 8560 89
all 8561
imp 8562 89
+ 8429 127
= 17 8564
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
imp 8563 8569
imp 8570 89
imp 8571 89
imp 8421 8572
imp 8573 89
imp 8574 89
imp 301 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
+ 1111 1206
* 59 8584
= 8585 17
imp 8586 89
imp 1173 8587
imp 8588 89
imp 8589 89
imp 8583 8590
imp 8591 89
imp 8592 89
imp 8559 8593
imp 8594 89
imp 8595 89
imp 8524 8596
imp 8597 89
imp 8598 89
all 8599
imp 8600 89
imp 8601 89
all 8602
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 8522 8610
imp 8611 89
imp 8518 8612
imp 8613 89
imp 7983 8614
imp 1173 8615
imp 2796 8616
imp 5151 8617
imp 5680 8618
all 8619
all 8620
all 8621
+ 2769 1
= 8623 1112
imp 8624 89
all 8625
imp 8626 89
imp 8627 1055
= 7213 1075
imp 8629 89
all 8630
imp 8631 89
+ 2761 112
= 8633 2944
= 169 7562
imp 8635 89
all 8636
imp 8637 89
imp 8638 340
all 8639
all 8640
s 7348
* 8642 5
s 8643
= 1073 8644
imp 8645 89
all 8646
imp 8647 89
* 1 8644
+ 8649 479
= 17 8650
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
imp 8648 8655
imp 8656 89
imp 8657 89
imp 8641 8658
imp 8659 89
imp 8660 89
imp 301 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
= 257 8534
imp 8670 89
all 8671
imp 8672 89
+ 8539 127
= 17 8674
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
imp 8673 8679
imp 8680 89
imp 8681 89
imp 8531 8682
imp 8683 89
imp 8684 89
imp 301 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
imp 8693 1179
imp 8694 89
imp 8695 89
imp 8669 8696
imp 8697 89
imp 8698 89
imp 8634 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
imp 8632 8713
imp 8714 89
imp 8628 8715
imp 8716 89
imp 1278 8717
imp 1173 8718
imp 2979 8719
imp 5819 8720
imp 8176 8721
all 8722
all 8723
all 8724
all 8725
= 1204 1075
+ 2952 1
= 8728 619
imp 8729 89
all 8730
imp 8731 89
imp 8732 1055
= 1057 2582
imp 8734 89
all 8735
imp 8736 89
= 1062 5784
s 7451
= 169 8739
imp 8740 89
all 8741
imp 8742 89
imp 8743 340
all 8744
all 8745
s 7459
* 8747 5
s 8748
= 1073 8749
imp 8750 89
all 8751
imp 8752 89
* 1 8749
+ 8754 479
= 17 8755
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
imp 8753 8760
imp 8761 89
imp 8762 89
imp 8746 8763
imp 8764 89
imp 8765 89
imp 301 8766
imp 8767 89
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
imp 8774 1182
imp 8775 89
imp 8776 89
imp 8738 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
imp 8737 8791
imp 8792 89
imp 8733 8793
imp 8794 89
imp 1278 8795
imp 1173 8796
imp 1276 8797
imp 8314 8798
imp 8727 8799
all 8800
all 8801
all 8802
all 8803
all 8804
spec 1552 1049 2272
spec 8805 875 8806
spec 8726 1823 8807
spec 8622 665 8808
spec 8511 8015 8809
spec 8375 1147 8810
spec 8212 8012 8811
= 8110 1
+ 875 479
s 8814
+ 1049 619
s 8816
= 8817 193
refl 8815
law 8819
subst 8818 8814 626 2272 8820
+ 479 619
+ 51 8822
+ 51 8823
= 1 8817
= 8817 1
+ 8823 51
+ 619 626
+ 51 8828
+ 8829 51
= 8830 1
+ 8822 51
+ 51 8832
+ 8828 51
+ 51 8834
= 8835 262
= 8834 1
+ 51 619
+ 479 8838
+ 619 262
+ 51 1057
= 8840 8841
+ 626 8
+ 5 2260
= 8843 8844
all 8845
spec 34 479 2272
spec 8846 51 8847
spec 8842 619 8848
+ 619 51
+ 479 8850
+ 626 51
+ 619 8852
= 8853 1057
+ 1 626
= 2260 8855
spec 15 619 2272
spec 8856 51 8857
refl 8851
law 8859
subst 8854 8850 8838 8858 8860
+ 8828 1
+ 619 2260
= 8862 8863
+ 626 5
+ 8865 1
= 8866 8843
all 8867
spec 23 479 2272
spec 8868 619 8869
spec 8864 51 8870
subst 8837 8851 8839 8861 8871
subst 8837 8839 8823 8849 8872
refl 8833
law 8874
subst 8836 8832 8823 8873 8875
+ 8829 1
+ 51 8862
= 8877 8878
spec 3297 8822 3298
spec 8879 51 8880
subst 8831 8833 8824 8876 8881
s 8823
= 1 8830
+ 8823 0
s 8885
+ 8829 0
s 8887
= 8888 193
add0 8823
law 8890
refl 8886
law 8892
subst 8889 8885 8823 8891 8893
addS 8823 0
law 8895
subst 8831 8886 8883 8894 8896
refl 8827
law 8898
subst 8884 8827 8883 8897 8899
= 8816 1
+ 8838 479
+ 51 626
+ 8903 619
= 8904 1
+ 51 4879
+ 51 7948
= 8907 262
spec 8856 479 8857
refl 8906
law 8910
subst 8908 4879 8822 8909 8911
+ 8903 1
+ 51 2260
= 8913 8914
spec 3297 619 3298
spec 8915 479 8916
subst 8905 8906 8823 8912 8917
+ 1 619
= 8816 8919
= 1049 1
= 1 8852
= 8852 1
+ 619 0
s 8924
+ 626 0
s 8926
= 8927 193
add0 619
law 8929
refl 8925
law 8931
subst 8928 8924 619 8930 8932
addS 619 0
law 8934
subst 8923 8925 875 8933 8935
refl 8850
law 8937
subst 8922 8850 875 8936 8938
subst 8921 8850 8838 8858 8939
refl 8814
law 8941
subst 8920 875 8838 8940 8942
subst 8901 8902 8823 8918 8943
subst 8818 8814 8823 8944 8820
subst 8826 8883 8827 8900 8945
subst 8826 8827 8824 8882 8946
subst 8825 8815 8824 8947 8820
+ 8838 3289
+ 8903 8838
= 8950 1
+ 619 3289
+ 51 8952
+ 626 8838
+ 51 8954
= 8955 262
= 8954 1
+ 626 262
= 8958 8914
+ 792 8
+ 5 2822
= 8960 8961
all 8962
spec 34 619 2272
spec 8963 51 8964
spec 8959 479 8965
subst 8957 8906 8823 8912 8966
refl 8953
law 8968
subst 8956 8952 8823 8967 8969
spec 8915 3289 8916
subst 8951 8953 8824 8970 8971
+ 8838 665
+ 8903 875
= 8974 8913
= 875 1
= 1057 8919
spec 15 479 2272
spec 8977 51 8978
= 1 8850
= 8850 1
= 8925 193
add0 479
law 8983
refl 3311
law 8985
subst 8982 3310 479 8984 8986
addS 479 0
law 8988
subst 8981 3311 665 8987 8989
refl 3305
law 8991
subst 8980 3305 665 8990 8992
subst 8976 3305 3289 8979 8993
refl 8973
law 8995
subst 8975 665 3289 8994 8996
+ 1 875
= 8110 8998
refl 8108
law 9000
subst 8999 875 8838 8940 9001
subst 8813 8973 8949 8997 9002
subst 8813 8949 8824 8972 9003
subst 8813 8824 8815 8948 9004
subst 8813 8815 1049 8821 9005
mp 8109 8812 9006
= 767 1575
imp 9008 89
all 9009
imp 9010 89
+ 1580 112
= 17 9012
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
imp 9011 9017
imp 9018 89
imp 9019 89
imp 1573 9020
imp 9021 89
imp 9022 89
imp 301 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
* 1473 112
s 9032
+ 9033 1
= 9034 1725
imp 9035 89
all 9036
imp 9037 89
+ 1730 9032
= 17 9039
imp 9040 89
all 9041
imp 9042 89
imp 9043 89
imp 9038 9044
imp 9045 89
imp 9046 89
imp 1722 9047
imp 9048 89
imp 9049 89
imp 301 9050
imp 9051 89
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
imp 9031 9058
spec 915 626 2272
spec 9059 17 9060
mp 1371 9061 2272
mp 8107 9007 9062
* 1344 112
s 9064
+ 9065 1
= 9066 1447
imp 9067 89
all 9068
imp 9069 89
+ 1452 9064
= 17 9071
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
imp 9070 9076
imp 9077 89
imp 9078 89
imp 1444 9079
imp 9080 89
imp 9081 89
imp 301 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
imp 6751 9090
spec 915 619 2272
spec 9091 5 9092
mp 1395 9093 2272
mp 8080 9063 9094
* 1214 112
s 9096
+ 9097 1
= 9098 1483
imp 9099 89
all 9100
imp 9101 89
+ 1488 9096
= 17 9103
imp 9104 89
all 9105
imp 9106 89
imp 9107 89
imp 9102 9108
imp 9109 89
imp 9110 89
imp 1480 9111
imp 9112 89
imp 9113 89
imp 301 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
imp 7205 9122
spec 915 479 2272
spec 9123 1 9124
mp 6703 9125 2272
mp 8053 9095 9126
* 8015 1147
* 9128 1751
= 9129 1
* 5 8012
* 9131 127
* 875 9132
* 1147 1
* 9134 112
* 665 9135
+ 9133 9136
* 17 1147
* 9138 479
* 1049 9139
* 8015 5
* 9141 127
* 875 9142
+ 9140 9143
= 9144 1
* 875 17
* 665 17
+ 9146 9147
* 1049 112
* 875 112
+ 9149 9150
= 9151 4655
= 1 792
= 1 8816
subst 9154 8814 626 2272 8942
refl 626
law 9156
subst 9153 626 8814 9155 9157
= 9151 1
+ 6823 6845
+ 17 9160
+ 17 9161
* 8815 17
* 8817 112
= 1 9164
= 9164 1
* 8824 17
+ 51 8829
* 9168 112
= 9169 1
* 8823 17
+ 4775 9171
* 8829 112
+ 3493 9173
= 9174 1
+ 17 9171
+ 112 9173
= 9177 113
= 9173 1
* 8822 17
+ 4775 9180
* 8828 112
+ 3493 9182
= 9183 1
+ 17 9180
+ 112 9182
= 9186 113
= 9182 1
+ 2378 3181
+ 6833 7821
= 9190 1
+ 6823 3181
* 112 619
+ 9193 7821
+ 9193 1
= 9194 9195
refl 9192
law 9197
subst 9196 3181 6845 7826 9198
+ 1 7821
= 9190 9200
refl 9189
law 9202
subst 9201 2378 6823 6839 9203
subst 9191 9192 9160 9199 9204
* 8828 1
+ 6811 6810
= 9206 9207
* 8865 1
+ 6810 59
= 9209 9210
all 9211
spec 80 479 2272
spec 9212 619 9213
spec 9208 17 9214
subst 9188 9189 9160 9205 9215
refl 9185
law 9217
subst 9187 9180 9160 9216 9218
+ 1 9182
= 9183 9220
refl 9181
law 9222
subst 9221 4775 17 4806 9223
subst 9184 9185 9161 9219 9224
* 8829 1
+ 55 9206
= 9226 9227
spec 3517 8822 3518
spec 9228 17 9229
subst 9179 9181 9161 9225 9230
refl 9176
law 9232
subst 9178 9171 9161 9231 9233
+ 1 9173
= 9174 9235
refl 9172
law 9237
subst 9236 4775 17 4806 9238
subst 9175 9176 9162 9234 9239
* 9168 1
+ 55 9226
= 9241 9242
spec 3517 8823 3518
spec 9243 17 9244
subst 9170 9172 9162 9240 9245
= 9164 4315
refl 9163
law 9248
subst 9247 8815 8824 8947 9249
subst 9166 9167 9162 9246 9250
subst 9165 9163 9162 9251 9249
+ 17 6845
+ 17 6823
+ 9253 9254
* 112 626
+ 112 9256
+ 112 9193
+ 9257 9258
= 9259 1
+ 6845 9254
+ 17 9261
+ 9256 9258
+ 112 9263
= 9264 113
= 9263 1
+ 6845 6823
+ 17 9267
+ 9256 9193
+ 112 9269
= 9270 113
+ 9256 1
+ 1 9256
= 9272 9273
spec 15 6845 2272
spec 9274 6823 9275
refl 9268
law 9277
subst 9271 9267 9160 9276 9278
+ 9256 113
+ 112 9272
= 9280 9281
* 127 792
+ 9283 8
+ 9283 1
+ 5 9285
= 9284 9286
all 9287
spec 34 6845 2272
spec 9288 17 9289
spec 9282 6823 9290
subst 9266 9268 9161 9279 9291
refl 9262
law 9293
subst 9265 9261 9161 9292 9294
+ 9257 1
= 9296 9281
+ 4658 1
= 9298 4768
all 9299
spec 23 17 2272
spec 9300 6845 9301
spec 9297 9254 9302
subst 9260 9262 9162 9295 9303
+ 9253 9147
+ 9257 9150
= 9306 9296
= 9150 1
* 3289 17
* 8838 112
= 9310 1
+ 4775 2378
+ 3493 6833
= 9313 1
+ 17 2378
+ 112 6833
= 9316 113
refl 9315
law 9318
subst 9317 2378 6823 6839 9319
+ 1 6833
= 9313 9321
refl 9312
law 9323
subst 9322 4775 17 4806 9324
subst 9314 9315 9254 9320 9325
* 8838 1
+ 55 6811
= 9327 9328
spec 3517 479 3518
spec 9329 17 9330
subst 9311 9312 9254 9326 9331
= 9150 4315
refl 9147
law 9334
subst 9333 665 3289 8994 9335
subst 9308 9309 9254 9332 9336
refl 9305
law 9338
subst 9307 9147 9254 9337 9339
+ 1 9150
= 9151 9341
= 9149 1
* 8838 17
* 8903 112
= 9345 1
+ 4775 3181
+ 3493 7821
= 9348 1
+ 17 3181
+ 112 7821
= 9351 113
refl 9350
law 9353
subst 9352 3181 6845 7826 9354
= 9348 9200
refl 9347
law 9357
subst 9356 4775 17 4806 9358
subst 9349 9350 9253 9355 9359
* 8903 1
+ 55 6810
= 9361 9362
spec 3517 619 3518
spec 9363 17 9364
subst 9346 9347 9253 9360 9365
= 9149 4315
refl 9146
law 9368
subst 9367 875 8838 8940 9369
subst 9343 9344 9253 9366 9370
refl 9148
law 9372
subst 9342 9146 9253 9371 9373
subst 9159 9305 9255 9340 9374
subst 9159 9255 9162 9304 9375
subst 9159 9162 9163 9252 9376
subst 9152 8814 626 9158 9377
* 1049 1
+ 9379 9143
= 9380 9151
= 1 9139
+ 619 665
= 9383 626
+ 626 875
= 9385 792
* 70 479
= 9387 112
imp 8162 9388
imp 1371 9389
imp 6921 9390
imp 9386 9391
imp 6954 9392
+ 792 1049
= 9394 825
= 2038 127
imp 8265 9396
imp 2514 9397
imp 7046 9398
imp 9395 9399
imp 7020 9400
all 9401
+ 825 1249
= 9403 1063
imp 8401 2542
imp 1139 9405
imp 1102 9406
imp 9404 9407
imp 7155 9408
all 9409
all 9410
imp 1173 1175
imp 2725 9412
imp 2701 9413
imp 2666 9414
imp 7316 9415
all 9416
all 9417
all 9418
imp 7330 1055
imp 7399 1179
imp 9421 89
imp 9422 89
imp 7375 9423
imp 9424 89
imp 9425 89
imp 7339 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
imp 7337 9440
imp 9441 89
imp 9420 9442
imp 9443 89
imp 2908 1279
imp 2884 9445
imp 2849 9446
imp 9444 9447
all 9448
all 9449
all 9450
all 9451
= 7438 619
imp 9453 89
all 9454
imp 9455 89
imp 9456 1055
= 1057 1103
imp 9458 89
all 9459
imp 9460 89
= 1062 2850
imp 7486 1182
imp 9463 89
imp 9464 89
imp 9462 9465
imp 9466 89
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
all 9477
imp 9478 89
imp 9461 9479
imp 9480 89
imp 9457 9481
imp 9482 89
= 1204 1074
imp 3066 1280
imp 9484 9485
imp 9483 9486
all 9487
all 9488
all 9489
all 9490
all 9491
spec 1289 626 2272
spec 9492 619 9493
spec 9452 127 9494
spec 9419 665 9495
spec 9411 17 9496
spec 9402 5 9497
spec 9393 8012 9498
mp 2749 9499 2272
= 9385 1
subst 9154 8814 8823 8944 8942
= 9385 2260
refl 9383
law 9504
subst 9503 665 3289 8994 9505
subst 9501 8952 8823 8967 9506
subst 9501 8823 8814 9502 9507
subst 9501 8814 626 2272 9508
mp 9384 9500 9509
mp 1371 9510 2272
mp 1395 9511 2272
mp 8053 9512 9126
refl 9132
law 9514
subst 9382 9132 17 9513 9515
* 875 1
+ 9149 9517
= 9518 9151
= 1 9142
= 8814 626
imp 2753 2539
imp 2796 2546
imp 9523 89
imp 9524 89
imp 2701 9525
imp 9526 89
imp 9527 89
imp 2760 9528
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
imp 9539 89
all 9540
imp 9541 89
imp 2758 9542
imp 9543 89
imp 9522 9544
imp 9545 89
imp 2936 1055
imp 2979 1179
imp 9548 89
imp 9549 89
imp 2884 9550
imp 9551 89
imp 9552 89
imp 2943 9553
imp 9554 89
imp 9555 89
all 9556
imp 9557 89
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
all 9565
imp 9566 89
imp 2941 9567
imp 9568 89
imp 9547 9569
imp 9570 89
= 8816 792
* 8163 127
= 9573 112
imp 7205 9574
imp 8107 9575
imp 6921 9576
imp 9572 9577
imp 9571 9578
= 3021 1214
imp 9580 89
all 9581
imp 9582 89
imp 9583 6923
= 2838 1063
imp 9585 89
all 9586
imp 9587 89
= 8278 1074
imp 8338 6930
imp 9590 89
imp 9591 89
imp 3066 9592
imp 9593 89
imp 9594 89
imp 9589 9595
imp 9596 89
imp 9597 89
all 9598
imp 9599 89
imp 9600 89
all 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
imp 9588 9609
imp 9610 89
imp 9584 9611
imp 9612 89
+ 1249 626
= 9614 825
= 1396 127
imp 6751 9616
imp 2459 9617
imp 7046 9618
imp 9615 9619
imp 9613 9620
all 9621
= 7054 1344
imp 9623 89
all 9624
imp 9625 89
imp 9626 6959
= 3021 1206
imp 9628 89
all 9629
imp 9630 89
= 8413 1103
imp 8473 6996
imp 9633 89
imp 9634 89
imp 7101 9635
imp 9636 89
imp 9637 89
imp 9632 9638
imp 9639 89
imp 9640 89
all 9641
imp 9642 89
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
all 9650
imp 9651 89
imp 9631 9652
imp 9653 89
imp 9627 9654
imp 9655 89
+ 1214 792
= 9657 1063
imp 9031 2039
imp 2617 9659
imp 1102 9660
imp 9658 9661
imp 9656 9662
all 9663
all 9664
= 7213 1473
imp 9666 89
all 9667
imp 9668 89
imp 9669 7059
= 7054 1111
imp 9671 89
all 9672
imp 9673 89
= 8523 1065
imp 8583 7131
imp 9676 89
imp 9677 89
imp 7262 9678
imp 9679 89
imp 9680 89
imp 9675 9681
imp 9682 89
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
all 9693
imp 9694 89
imp 9674 9695
imp 9696 89
imp 9670 9697
imp 9698 89
imp 1173 2542
imp 2796 9700
imp 2701 9701
imp 2760 9702
imp 9699 9703
all 9704
all 9705
all 9706
= 7326 1112
imp 9708 89
all 9709
imp 9710 89
imp 9711 1055
= 7213 1074
imp 9713 89
all 9714
imp 9715 89
= 8633 2667
imp 7375 8696
imp 9718 89
imp 9719 89
imp 9717 9720
imp 9721 89
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
imp 9716 9734
imp 9735 89
imp 9712 9736
imp 9737 89
imp 2979 1279
imp 2884 9739
imp 2943 9740
imp 9738 9741
all 9742
all 9743
all 9744
all 9745
spec 9492 875 9493
spec 9746 112 9747
spec 9707 479 9748
spec 9665 17 9749
spec 9622 1147 9750
spec 9579 1 9751
mp 9546 9752 2272
mp 9521 9753 2272
mp 1371 9754 2272
mp 8080 9755 9094
mp 6703 9756 2272
refl 9135
law 9758
subst 9520 9135 17 9757 9759
subst 9519 17 9135 9760 9373
subst 9381 17 9132 9516 9761
subst 9145 9148 8015 9378 9762
* 1 4685
* 112 479
* 5 9765
* 1 9766
* 479 619
* 112 9768
* 5 9769
* 1 9770
* 5 9193
* 1 9772
* 5 127
* 1 9774
* 127 479
* 5 9776
* 1 9777
* 127 9768
* 5 9779
* 1 9780
* 127 619
* 5 9782
* 1 9783
+ 9781 9784
+ 9778 9785
+ 9775 9786
+ 9773 9787
+ 9771 9788
+ 9767 9789
+ 9764 9790
= 1 9144
+ 9771 9773
+ 9767 9793
+ 9764 9794
+ 9787 9795
* 17 9768
* 5 9797
* 619 626
* 479 9799
* 17 9800
* 5 9801
* 479 626
* 17 9803
* 5 9804
+ 9802 9805
+ 9798 9806
+ 6824 9807
* 5 5364
* 17 9782
* 5 9810
* 127 9799
* 17 9812
* 5 9813
* 127 626
* 17 9815
* 5 9816
+ 9814 9817
+ 9811 9818
+ 9809 9819
+ 9808 9820
= 9821 1
+ 9773 9786
+ 9771 9823
+ 9767 9824
+ 9764 9825
+ 9775 9826
+ 9817 9807
+ 9814 9828
+ 9811 9829
+ 9809 9830
+ 6824 9831
= 9832 1
+ 9775 9825
+ 9764 9834
+ 6824 9830
+ 9809 9836
+ 9809 1
= 9837 9838
= 9836 1
+ 9775 9824
+ 9767 9841
+ 6824 9829
+ 9811 9843
+ 9811 1
= 9844 9845
= 9843 1
+ 9775 9823
+ 9771 9848
+ 6824 9828
+ 9814 9850
+ 9814 1
= 9851 9852
+ 9817 1
+ 6824 9854
+ 6824 1
+ 9817 9856
= 9855 9857
* 17 9193
+ 9859 8
+ 9859 1
+ 5 9861
= 9860 9862
all 9863
spec 34 9775 2272
spec 9864 9773 9865
spec 9858 9786 9866
refl 9849
law 9868
subst 9853 9848 9788 9867 9869
+ 6824 9852
+ 9814 9856
= 9871 9872
spec 9864 9771 9865
spec 9873 9823 9874
subst 9847 9849 9789 9870 9875
refl 9842
law 9877
subst 9846 9841 9789 9876 9878
+ 6824 9845
+ 9811 9856
= 9880 9881
spec 9864 9767 9865
spec 9882 9824 9883
subst 9840 9842 9790 9879 9884
refl 9835
law 9886
subst 9839 9834 9790 9885 9887
+ 6824 9838
+ 9809 9856
= 9889 9890
spec 9864 9764 9865
spec 9891 9825 9892
subst 9833 9835 9791 9888 9893
+ 9786 9795
+ 9775 9895
+ 9807 9820
+ 6824 9897
= 9898 9856
= 9897 1
+ 9773 9785
+ 9771 9901
+ 9767 9902
+ 9764 9903
+ 9778 9904
+ 9817 9806
+ 9814 9906
+ 9811 9907
+ 9809 9908
+ 9798 9909
= 9910 1
+ 9778 9903
+ 9764 9912
+ 9798 9908
+ 9809 9914
= 9915 9838
= 9914 1
+ 9778 9902
+ 9767 9918
+ 9798 9907
+ 9811 9920
= 9921 9845
= 9920 1
+ 9778 9901
+ 9771 9924
+ 9798 9906
+ 9814 9926
= 9927 9852
+ 9798 9854
+ 9798 1
+ 9817 9930
= 9929 9931
* 112 9799
* 17 9933
+ 9934 8
+ 9934 1
+ 5 9936
= 9935 9937
all 9938
spec 34 9778 2272
spec 9939 9773 9940
spec 9932 9785 9941
refl 9925
law 9943
subst 9928 9924 9823 9942 9944
+ 9798 9852
+ 9814 9930
= 9946 9947
spec 9939 9771 9940
spec 9948 9901 9949
subst 9923 9925 9824 9945 9950
refl 9919
law 9952
subst 9922 9918 9824 9951 9953
+ 9798 9845
+ 9811 9930
= 9955 9956
spec 9939 9767 9940
spec 9957 9902 9958
subst 9917 9919 9825 9954 9959
refl 9913
law 9961
subst 9916 9912 9825 9960 9962
+ 9798 9838
+ 9809 9930
= 9964 9965
spec 9939 9764 9940
spec 9966 9903 9967
subst 9911 9913 9826 9963 9968
+ 9785 9795
+ 9778 9970
+ 9806 9820
+ 9798 9972
= 9973 9930
= 9972 1
+ 9773 9784
+ 9771 9976
+ 9767 9977
+ 9764 9978
+ 9781 9979
+ 9817 9805
+ 9814 9981
+ 9811 9982
+ 9809 9983
+ 9802 9984
= 9985 1
+ 9781 9978
+ 9764 9987
+ 9802 9983
+ 9809 9989
= 9990 9838
= 9989 1
+ 9781 9977
+ 9767 9993
+ 9802 9982
+ 9811 9995
= 9996 9845
= 9995 1
+ 9781 9976
+ 9771 9999
+ 9802 9981
+ 9814 10001
= 10002 9852
+ 9802 9854
+ 9802 1
+ 9817 10005
= 10004 10006
* 626 792
* 619 10008
* 112 10009
* 17 10010
+ 10011 8
+ 10011 1
+ 5 10013
= 10012 10014
all 10015
spec 34 9781 2272
spec 10016 9773 10017
spec 10007 9784 10018
refl 10000
law 10020
subst 10003 9999 9901 10019 10021
+ 9802 9852
+ 9814 10005
= 10023 10024
spec 10016 9771 10017
spec 10025 9976 10026
subst 9998 10000 9902 10022 10027
refl 9994
law 10029
subst 9997 9993 9902 10028 10030
+ 9802 9845
+ 9811 10005
= 10032 10033
spec 10016 9767 10017
spec 10034 9977 10035
subst 9992 9994 9903 10031 10036
refl 9988
law 10038
subst 9991 9987 9903 10037 10039
+ 9802 9838
+ 9809 10005
= 10041 10042
spec 10016 9764 10017
spec 10043 9978 10044
subst 9986 9988 9904 10040 10045
+ 9784 9795
+ 9781 10047
+ 9805 9820
+ 9802 10049
= 10050 10005
= 10049 1
+ 9784 9794
+ 9764 10053
+ 9805 9819
+ 9809 10055
= 10056 9838
= 10055 1
+ 9784 9793
+ 9767 10059
+ 9805 9818
+ 9811 10061
= 10062 9845
= 10061 1
+ 9784 9773
+ 9771 10065
+ 9805 9817
+ 9814 10067
= 10068 9852
+ 9805 1
+ 1 9805
= 10070 10071
spec 15 9784 2272
spec 10072 9773 10073
refl 10066
law 10075
subst 10069 10065 9976 10074 10076
+ 9805 9852
+ 9814 10070
= 10078 10079
* 619 792
* 112 10081
* 17 10082
+ 10083 8
+ 10083 1
+ 5 10085
= 10084 10086
all 10087
spec 34 9784 2272
spec 10088 9771 10089
spec 10080 9773 10090
subst 10064 10066 9977 10077 10091
refl 10060
law 10093
subst 10063 10059 9977 10092 10094
+ 9805 9845
+ 9811 10070
= 10096 10097
spec 10088 9767 10089
spec 10098 9793 10099
subst 10058 10060 9978 10095 10100
refl 10054
law 10102
subst 10057 10053 9978 10101 10103
+ 9805 9838
+ 9809 10070
= 10105 10106
spec 10088 9764 10089
spec 10107 9794 10108
subst 10052 10054 9979 10104 10109
refl 10048
law 10111
subst 10051 10047 9979 10110 10112
+ 9806 1
+ 9802 10070
= 10114 10115
+ 10011 5
+ 10117 1
= 10118 10012
all 10119
spec 23 9781 2272
spec 10120 9784 10121
spec 10116 9795 10122
subst 9975 10048 9980 10113 10123
subst 9975 9980 9904 10046 10124
refl 9971
law 10126
subst 9974 9970 9904 10125 10127
+ 9807 1
+ 9798 10114
= 10129 10130
+ 9934 5
+ 10132 1
= 10133 9935
all 10134
spec 23 9778 2272
spec 10135 9785 10136
spec 10131 9795 10137
subst 9900 9971 9905 10128 10138
subst 9900 9905 9826 9969 10139
refl 9896
law 10141
subst 9899 9895 9826 10140 10142
+ 9808 1
+ 6824 10129
= 10144 10145
+ 9859 5
+ 10147 1
= 10148 9860
all 10149
spec 23 9775 2272
spec 10150 9786 10151
spec 10146 9795 10152
subst 9822 9896 9827 10143 10153
subst 9822 9827 9791 9894 10154
+ 9787 9136
+ 9808 9143
= 10157 10144
= 9143 1
+ 9764 9773
* 3289 10160
+ 9809 9817
* 8838 10162
= 10163 1
+ 9767 9771
+ 10160 10165
+ 9811 9814
+ 10162 10167
= 10168 1
+ 9773 10165
+ 9764 10170
+ 9817 10167
+ 9809 10172
= 10173 9838
= 10172 1
+ 9773 9771
+ 9767 10176
+ 9817 9814
+ 9811 10178
= 10179 9845
+ 1 9817
= 9854 10181
spec 15 9773 2272
spec 10182 9771 10183
refl 10177
law 10185
subst 10180 10176 9793 10184 10186
+ 9817 9845
+ 9811 9854
= 10188 10189
* 479 792
* 112 10191
* 17 10192
+ 10193 8
+ 10193 1
+ 5 10195
= 10194 10196
all 10197
spec 34 9773 2272
spec 10198 9767 10199
spec 10190 9771 10200
subst 10175 10177 9794 10187 10201
refl 10171
law 10203
subst 10174 10170 9794 10202 10204
+ 10162 1
+ 9809 9854
= 10206 10207
* 17 9765
+ 10209 5
+ 10210 1
+ 10209 8
= 10211 10212
all 10213
spec 23 9764 2272
spec 10214 9773 10215
spec 10208 10165 10216
subst 10169 10171 9795 10205 10217
* 51 10160
* 479 10160
+ 10219 10220
* 51 10162
* 619 10162
+ 10222 10223
= 10224 1
+ 10160 10220
+ 10162 10223
= 10227 10206
= 10223 1
* 479 9764
* 479 9773
+ 10230 10231
* 619 9809
* 619 9817
+ 10233 10234
= 10235 1
+ 9767 10231
+ 9811 10234
= 10238 9845
= 10234 1
* 479 9772
* 1 10241
* 619 9816
* 5 10243
= 10244 59
= 10243 1
* 479 9193
* 5 10247
* 619 9815
* 17 10249
= 10250 70
= 10249 1
* 9765 619
* 9782 1
* 127 6811
= 10254 10255
* 2365 1
* 479 59
= 10257 10258
all 10259
spec 86 112 2272
spec 10260 479 10261
spec 10256 619 10262
* 479 112
* 10264 619
* 619 127
* 10266 626
= 10267 7810
spec 6837 112 6838
refl 10265
law 10270
subst 10268 10264 9765 10269 10271
= 1 10267
* 10266 1
* 619 2832
= 10274 10275
spec 6870 112 6871
spec 10276 619 10277
subst 10273 10265 10247 10278 10271
subst 10252 10265 10253 10272 10279
subst 10252 10253 9769 10263 10280
refl 10248
law 10282
subst 10251 10247 9769 10281 10283
* 6843 9193
spec 6848 9193 6854
* 2365 9193
* 3181 9815
* 1 9815
= 10288 10289
refl 10287
law 10291
subst 10290 2365 6843 6859 10292
= 1 10288
spec 6866 9193 6872
subst 10294 10287 10241 10295 10292
subst 10246 10287 10285 10293 10296
subst 10246 10285 10248 10286 10297
subst 10246 10248 9770 10284 10298
refl 10242
law 10300
subst 10245 10241 9770 10299 10301
* 4340 9772
* 7830 1
* 5 6811
= 10304 10305
spec 86 1 2272
spec 85 479 10307
spec 10306 9772 10308
* 3708 9772
* 3934 9816
* 1 9816
= 10311 10312
spec 6837 1 6838
refl 10310
law 10315
subst 10313 3708 4340 10314 10316
= 1 10311
* 3934 1
* 619 59
= 10319 10320
spec 6870 1 6871
spec 10321 9772 10322
subst 10318 10310 10231 10323 10316
subst 10240 10310 10303 10317 10324
subst 10240 10303 10242 10309 10325
subst 10240 10242 9771 10302 10326
refl 10237
law 10328
subst 10239 10231 9771 10327 10329
+ 1 10234
= 10235 10331
= 10233 1
* 479 4685
* 1 10334
* 619 5364
* 5 10336
= 10337 59
= 10336 1
* 5 10264
* 17 10266
= 10341 70
refl 10340
law 10343
subst 10342 10264 9765 10269 10344
* 6843 112
spec 6848 112 6854
* 2365 112
* 3181 127
= 10349 3522
refl 10348
law 10351
subst 10350 2365 6843 6859 10352
= 1 10349
spec 6866 112 6872
subst 10354 10348 10334 10355 10352
subst 10339 10348 10346 10353 10356
subst 10339 10346 10340 10347 10357
subst 10339 10340 9766 10345 10358
refl 10335
law 10360
subst 10338 10334 9766 10359 10361
* 4340 4685
spec 10306 4685 10308
* 3708 4685
* 3934 5364
* 1 5364
= 10366 10367
refl 10365
law 10369
subst 10368 3708 4340 10314 10370
= 1 10366
spec 10321 4685 10322
subst 10372 10365 10230 10373 10370
subst 10333 10365 10363 10371 10374
subst 10333 10363 10335 10364 10375
subst 10333 10335 9767 10362 10376
refl 10232
law 10378
subst 10332 10230 9767 10377 10379
subst 10236 10237 10165 10330 10380
* 619 9838
+ 10233 6811
= 10382 10383
* 626 8
+ 3961 6810
= 10385 10386
all 10387
spec 74 479 2272
spec 10388 9764 10389
spec 10384 9773 10390
subst 10229 10232 10165 10381 10391
refl 10226
law 10393
subst 10228 10220 10165 10392 10394
+ 1 10223
= 10224 10396
= 10222 1
* 51 9764
* 51 9773
+ 10399 10400
* 51 9809
* 51 9817
+ 10402 10403
= 10404 1
+ 9764 10400
+ 9809 10403
= 10407 9838
spec 56 9773 2272
refl 10406
law 10410
subst 10408 10400 9773 10409 10411
+ 1 10403
= 10404 10413
spec 56 9764 2272
refl 10401
law 10416
subst 10414 10399 9764 10415 10417
subst 10405 10406 10160 10412 10418
* 51 9838
+ 10402 55
= 10420 10421
* 51 8
+ 287 55
= 10423 10424
all 10425
spec 74 51 2272
spec 10426 9764 10427
spec 10422 9773 10428
subst 10398 10401 10160 10419 10429
refl 10221
law 10431
subst 10397 10219 10160 10430 10432
subst 10225 10226 10166 10395 10433
spec 9329 10160 9330
subst 10164 10221 10166 10434 10435
subst 10164 10166 9795 10218 10436
* 3289 9135
* 8838 9142
= 10439 9327
= 9142 1
* 1 7830
+ 64 10442
* 10443 112
* 5 7832
+ 6828 10445
* 10446 127
= 10447 1
* 64 112
* 10442 112
+ 10449 10450
* 6828 127
* 10445 127
+ 10452 10453
= 10454 1
+ 9764 10450
+ 9809 10453
= 10457 9838
= 10453 1
* 7830 112
* 1 10460
* 7832 127
* 5 10462
= 10463 59
= 10462 1
* 5 6833
* 626 127
* 17 10467
= 10468 70
spec 7824 112 7825
refl 10466
law 10471
subst 10469 6833 9193 10470 10472
spec 7835 112 7836
subst 10465 10466 9772 10473 10474
refl 10461
law 10476
subst 10464 10460 9772 10475 10477
* 10445 1
* 5 7833
= 10479 10480
spec 85 7830 10307
spec 10481 112 10482
subst 10459 10461 9773 10478 10483
refl 10456
law 10485
subst 10458 10450 9773 10484 10486
+ 1 10453
= 10454 10488
* 6828 1
* 5 70
= 10490 10491
spec 85 5 10307
spec 10492 112 10493
refl 10451
law 10495
subst 10489 10449 9764 10494 10496
subst 10455 10456 10160 10487 10497
* 10446 1
+ 10490 10479
= 10499 10500
+ 4679 5
* 10502 1
+ 6886 59
= 10503 10504
all 10505
spec 80 64 2272
spec 10506 10442 10507
spec 10501 112 10508
subst 10448 10451 10160 10498 10509
= 9142 3522
= 9141 1
+ 5 7830
* 10513 1
+ 17 7832
* 10515 5
= 10516 1
+ 59 10304
* 7832 5
+ 69 10519
= 10520 1
+ 64 10304
+ 6828 10519
+ 6828 1
= 10523 10524
= 10519 1
* 5 6836
* 5 626
* 17 10528
= 10529 1
* 64 619
spec 10492 619 10493
* 69 626
= 10533 7810
= 70 3837
spec 66 5 2272
spec 10535 1 10536
refl 2038
law 10538
subst 10534 59 64 10537 10539
= 1 10533
spec 6852 1 6853
spec 84 619 10542
subst 10541 2038 10527 10543 10539
subst 10530 2038 10531 10540 10544
subst 10530 10531 10442 10532 10545
* 17 3961
= 10547 70
spec 7824 1 7825
refl 10305
law 10550
subst 10548 6811 6836 10549 10551
spec 7835 1 7836
subst 10526 10305 10527 10552 10553
subst 10526 10527 10442 10546 10554
refl 10522
law 10556
subst 10525 10304 10442 10555 10557
+ 1 10519
= 10520 10559
refl 10518
law 10561
subst 10560 59 64 10537 10562
subst 10521 10522 10443 10558 10563
* 10515 1
+ 70 7833
= 10565 10566
spec 5420 7830 5421
spec 10567 1 10568
subst 10517 10518 10443 10564 10569
= 9141 64
= 8015 1
* 8838 5
* 8903 17
= 10574 1
+ 287 3934
+ 4775 7839
= 10577 1
+ 5 3934
+ 17 7839
= 10580 25
refl 10579
law 10582
subst 10581 3934 7830 7842 10583
+ 1 7839
= 10577 10585
spec 56 5 2272
refl 10576
law 10588
subst 10586 287 5 10587 10589
subst 10578 10579 10513 10584 10590
spec 9363 5 9364
subst 10575 10576 10513 10591 10592
= 8015 3837
refl 1147
law 10595
subst 10594 875 8838 8940 10596
subst 10572 10573 10513 10593 10597
refl 9134
law 10599
subst 10571 1147 10513 10598 10600
subst 10512 10514 10443 10570 10601
subst 10511 9134 10443 10602 9759
subst 10441 10444 10160 10510 10603
refl 10438
law 10605
subst 10440 9135 10160 10604 10606
* 1 9142
= 9143 10608
refl 9136
law 10610
subst 10609 665 3289 8994 10611
subst 10159 10438 10161 10607 10612
subst 10159 10161 9795 10437 10613
refl 10156
law 10615
subst 10158 9136 9795 10614 10616
+ 1 9143
= 9144 10618
= 9140 1
+ 9775 9778
* 8838 10621
+ 6824 9798
* 8903 10623
= 10624 1
+ 10621 9785
+ 10623 1
+ 6824 9930
= 10627 10628
spec 10150 9778 10151
spec 10629 9785 10630
* 51 10621
* 619 10621
+ 10632 10633
* 51 10623
* 626 10623
+ 10635 10636
= 10637 1
+ 10621 10633
+ 10623 10636
= 10640 10627
= 10636 1
+ 9784 9781
spec 10072 9781 10073
* 619 9775
* 619 9778
+ 10645 10646
* 626 6824
* 626 9798
+ 10648 10649
= 10650 1
+ 9784 10646
+ 9805 10649
= 10653 10070
= 10649 1
* 619 9777
* 1 10656
* 626 9797
* 5 10658
= 10659 59
= 10658 1
* 619 9776
* 5 10662
* 626 9768
* 17 10664
= 10665 70
= 10664 1
* 127 3924
* 479 3951
= 10669 3708
spec 7824 479 7825
refl 10668
law 10672
subst 10670 3924 9768 10671 10673
* 9782 479
* 9803 1
* 479 6810
= 10676 10677
all 10321
spec 86 127 2272
spec 10679 619 10680
spec 10678 479 10681
* 10266 479
* 626 479
* 10684 619
= 10685 6836
spec 7824 127 7825
refl 10683
law 10688
subst 10686 10266 9782 10687 10689
= 1 10685
* 10684 1
* 626 3708
= 10692 10693
spec 7853 127 7854
spec 10694 479 10695
subst 10691 10683 10662 10696 10689
subst 10667 10683 10675 10690 10697
subst 10667 10675 10668 10682 10698
subst 10667 10668 9779 10674 10699
refl 10663
law 10701
subst 10666 10662 9779 10700 10702
* 7830 9776
spec 7835 9776 7836
* 3934 9776
* 7839 9768
* 1 9768
= 10707 10708
refl 10706
law 10710
subst 10709 3934 7830 7842 10711
= 1 10707
spec 7849 9776 7855
subst 10713 10706 10656 10714 10711
subst 10661 10706 10704 10712 10715
subst 10661 10704 10663 10705 10716
subst 10661 10663 9780 10703 10717
refl 10657
law 10719
subst 10660 10656 9780 10718 10720
* 6836 9777
* 10528 1
* 5 6810
= 10723 10724
spec 85 619 10307
spec 10725 9777 10726
* 6811 9777
* 3961 9797
* 1 9797
= 10729 10730
refl 10728
law 10732
subst 10731 6811 6836 10549 10733
= 1 10729
spec 7853 1 7854
spec 6869 9777 10736
subst 10735 10728 10646 10737 10733
subst 10655 10728 10722 10734 10738
subst 10655 10722 10657 10727 10739
subst 10655 10657 9781 10721 10740
refl 10652
law 10742
subst 10654 10646 9781 10741 10743
+ 1 10649
= 10650 10745
= 10648 1
* 619 9774
* 1 10748
* 626 6823
* 5 10750
= 10751 59
= 10750 1
* 5 10266
* 17 10684
= 10755 70
refl 10754
law 10757
subst 10756 10266 9782 10687 10758
* 7830 127
spec 7835 127 7836
* 3934 127
* 7839 479
= 10763 4340
refl 10762
law 10765
subst 10764 3934 7830 7842 10766
= 1 10763
spec 7849 127 7855
subst 10768 10762 10748 10769 10766
subst 10753 10762 10760 10767 10770
subst 10753 10760 10754 10761 10771
subst 10753 10754 9783 10759 10772
refl 10749
law 10774
subst 10752 10748 9783 10773 10775
* 6836 9774
spec 10725 9774 10726
* 6811 9774
* 3961 6823
* 1 6823
= 10780 10781
refl 10779
law 10783
subst 10782 6811 6836 10549 10784
= 1 10780
spec 6869 9774 10736
subst 10786 10779 10645 10787 10784
subst 10747 10779 10777 10785 10788
subst 10747 10777 10749 10778 10789
subst 10747 10749 9784 10776 10790
refl 10647
law 10792
subst 10746 10645 9784 10791 10793
subst 10651 10652 10643 10744 10794
* 626 9856
+ 10648 6810
= 10796 10797
* 792 8
* 792 1
+ 3988 10800
= 10799 10801
all 10802
spec 74 619 2272
spec 10803 9775 10804
spec 10798 9778 10805
subst 10642 10647 10643 10795 10806
subst 10642 10643 9785 10644 10807
refl 10639
law 10809
subst 10641 10633 9785 10808 10810
+ 1 10636
= 10637 10812
= 10635 1
* 51 9775
* 51 9778
+ 10815 10816
* 51 6824
* 51 9798
+ 10818 10819
= 10820 1
+ 9775 10816
+ 6824 10819
= 10823 9856
spec 56 9778 2272
refl 10822
law 10826
subst 10824 10816 9778 10825 10827
+ 1 10819
= 10820 10829
spec 56 9775 2272
refl 10817
law 10832
subst 10830 10815 9775 10831 10833
subst 10821 10822 10621 10828 10834
* 51 9856
+ 10818 55
= 10836 10837
spec 10426 9775 10427
spec 10838 9778 10839
subst 10814 10817 10621 10835 10840
refl 10634
law 10842
subst 10813 10632 10621 10841 10843
subst 10638 10639 10626 10811 10844
spec 9363 10621 9364
subst 10625 10634 10626 10845 10846
subst 10625 10626 9787 10631 10847
* 8838 9132
* 8903 9139
= 10850 9361
= 9139 1
* 1 6843
+ 64 10853
* 10854 127
+ 6828 7806
* 10856 479
= 10857 1
* 64 127
* 10853 127
+ 10859 10860
* 7806 479
+ 6885 10862
= 10863 1
+ 9775 10860
+ 6824 10862
= 10866 9856
= 10862 1
* 6843 127
* 1 10869
* 6845 479
* 5 10871
= 10872 59
= 10871 1
* 5 3886
* 17 3924
= 10876 70
spec 6837 127 6838
refl 10875
law 10879
subst 10877 3886 9776 10878 10880
spec 6848 127 6854
subst 10874 10875 9777 10881 10882
refl 10870
law 10884
subst 10873 10869 9777 10883 10885
* 7806 1
* 5 6846
= 10887 10888
spec 85 6843 10307
spec 10889 127 10890
subst 10868 10870 9778 10886 10891
refl 10865
law 10893
subst 10867 10860 9778 10892 10894
+ 1 10862
= 10863 10896
spec 10492 127 10493
refl 10861
law 10899
subst 10897 10859 9775 10898 10900
subst 10864 10865 10621 10895 10901
* 10856 1
+ 10490 10887
= 10903 10904
spec 10506 10853 10507
spec 10905 127 10906
subst 10858 10861 10621 10902 10907
= 9139 4340
= 9138 1
+ 1 4340
* 5 10911
* 17 10513
= 10913 1
* 5 4340
+ 59 10915
* 17 7830
+ 69 10917
= 10918 1
+ 64 10915
+ 6828 10917
= 10921 10524
= 10917 1
* 64 479
spec 10492 479 10493
= 6815 6836
refl 1396
law 10927
subst 10926 59 64 10537 10928
= 1 6815
spec 84 479 10542
subst 10930 1396 10915 10931 10928
subst 10923 1396 10924 10929 10932
subst 10923 10924 10853 10925 10933
refl 10920
law 10935
subst 10922 10915 10853 10934 10936
+ 1 10917
= 10918 10938
refl 10916
law 10940
subst 10939 59 64 10537 10941
subst 10919 10920 10854 10937 10942
spec 5405 1 5406
spec 72 4340 10944
subst 10914 10916 10854 10943 10945
= 9138 70
= 1147 1
* 3289 1
= 10573 1
+ 55 3708
= 10576 1
+ 1 3708
= 10579 8
refl 10953
law 10955
subst 10954 3708 4340 10314 10956
+ 1 3934
= 10576 10958
spec 56 1 2272
refl 10951
law 10961
subst 10959 55 1 10960 10962
subst 10952 10953 10911 10957 10963
spec 9329 1 9330
subst 10950 10951 10911 10964 10965
= 1147 64
refl 8012
law 10968
subst 10967 665 3289 8994 10969
subst 10948 10949 10911 10966 10970
refl 9131
law 10972
subst 10947 8012 10911 10971 10973
subst 10910 10912 10854 10946 10974
subst 10909 9131 10854 10975 9515
subst 10852 10855 10621 10908 10976
refl 10849
law 10978
subst 10851 9132 10621 10977 10979
* 1 9139
= 9140 10981
refl 9133
law 10983
subst 10982 875 8838 8940 10984
subst 10620 10849 10622 10980 10985
subst 10620 10622 9787 10848 10986
refl 9137
law 10988
subst 10619 9133 9787 10987 10989
subst 9145 10156 9796 10617 10990
subst 9145 9796 9791 10155 10991
subst 9792 9137 9791 10992 10989
* 5 9768
* 1 10994
+ 10995 10442
+ 10853 10996
+ 64 10997
+ 112 127
* 10998 10999
* 17 9799
* 5 11001
+ 11002 10445
+ 7806 11003
+ 6828 11004
+ 127 479
* 11005 11006
= 11007 1
+ 9764 9775
+ 11009 9825
+ 9809 6824
+ 11011 9830
= 11012 1
+ 11011 1
= 11014 9890
spec 10214 9775 10215
spec 11015 9825 11016
subst 11013 9835 9791 9888 11017
* 64 10999
* 10997 10999
+ 11019 11020
* 6828 11006
* 11004 11006
+ 11022 11023
= 11024 1
+ 11009 11020
+ 11011 11023
= 11027 11014
= 11023 1
+ 9767 9778
+ 11030 9902
+ 9811 9798
+ 11032 9907
= 11033 1
+ 11032 1
= 11035 9956
* 112 9803
* 17 11037
+ 11038 5
+ 11039 1
+ 11038 8
= 11040 11041
all 11042
spec 23 9767 2272
spec 11043 9778 11044
spec 11036 9902 11045
subst 11034 9919 9825 9954 11046
* 10853 10999
* 10996 10999
+ 11048 11049
* 7806 11006
* 11003 11006
+ 11051 11052
= 11053 1
+ 11030 11049
+ 11032 11052
= 11056 11035
= 11052 1
+ 9771 9781
+ 11059 9976
+ 9814 9802
+ 11061 9981
= 11062 1
+ 11061 1
= 11064 10024
* 479 10008
* 112 11066
* 17 11067
+ 11068 5
+ 11069 1
+ 11068 8
= 11070 11071
all 11072
spec 23 9771 2272
spec 11073 9781 11074
spec 11065 9976 11075
subst 11063 10000 9902 10022 11076
* 10995 10999
* 10442 10999
+ 11078 11079
* 11002 11006
* 10445 11006
+ 11081 11082
= 11083 1
+ 11059 11079
+ 11061 11082
= 11086 11064
= 11082 1
* 10442 127
+ 10450 11089
* 10445 479
+ 10453 11091
= 11092 1
+ 9773 11089
+ 9817 11091
= 11095 9854
= 11091 1
* 1 10760
* 7832 479
* 5 11099
= 11100 59
= 11099 1
subst 11102 10754 9783 10759 10761
refl 11098
law 11104
subst 11101 10760 9783 11103 11105
spec 10481 127 10482
subst 11097 11098 9784 11106 11107
refl 11094
law 11109
subst 11096 11089 9784 11108 11110
+ 1 11091
= 11092 11112
refl 11090
law 11114
subst 11113 10450 9773 10484 11115
subst 11093 11094 9976 11111 11116
* 10445 128
+ 10453 10479
= 11118 11119
* 112 792
* 17 11121
* 11122 8
* 11122 5
* 11122 1
+ 11124 11125
= 11123 11126
all 11127
spec 74 10442 2272
spec 11128 112 11129
spec 11120 127 11130
subst 11088 11090 9976 11117 11131
refl 11085
law 11133
subst 11087 11079 9976 11132 11134
+ 1 11082
= 11083 11136
= 11081 1
* 10995 112
* 10995 127
+ 11139 11140
* 11002 127
* 11002 479
+ 11142 11143
= 11144 1
+ 9771 11140
+ 9814 11143
= 11147 9852
= 11143 1
* 10994 127
* 1 11150
* 11001 479
* 5 11152
= 11153 59
= 11152 1
* 9768 127
* 5 11156
* 9799 479
* 17 11158
= 11159 70
= 11158 1
* 479 9782
* 619 9803
= 11163 1
* 9776 619
* 9768 1
* 479 6811
= 11166 11167
spec 10679 479 10680
spec 11168 619 11169
* 3886 619
* 3924 626
= 11172 7810
refl 11171
law 11174
subst 11173 3886 9776 10878 11175
= 1 11172
* 3924 1
* 619 3708
= 11178 11179
spec 6870 127 6871
spec 11180 619 11181
subst 11177 11171 11162 11182 11175
subst 11164 11171 11165 11176 11183
subst 11164 11165 9779 11170 11184
* 479 10266
* 619 10684
= 11187 6811
refl 11186
law 11189
subst 11188 10266 9782 10687 11190
* 9799 1
* 619 6810
= 11192 11193
spec 6870 619 6871
spec 11194 127 11195
subst 11161 11186 11162 11191 11196
subst 11161 11162 9779 11185 11197
refl 11157
law 11199
subst 11160 11156 9779 11198 11200
* 11001 1
* 17 11192
= 11202 11203
spec 6852 9768 6853
spec 11204 127 11205
subst 11155 11157 9780 11201 11206
refl 11151
law 11208
subst 11154 11150 9780 11207 11209
* 11002 1
* 5 11202
= 11211 11212
spec 85 10994 10307
spec 11213 127 11214
subst 11149 11151 9781 11210 11215
refl 11146
law 11217
subst 11148 11140 9781 11216 11218
+ 1 11143
= 11144 11220
= 11142 1
* 10994 112
* 1 11223
* 11001 127
* 5 11225
= 11226 59
= 11225 1
* 9768 112
* 5 11229
* 9799 127
* 17 11231
= 11232 70
= 11231 1
* 479 6833
* 619 10467
= 11236 6811
refl 11235
law 11238
subst 11237 6833 9193 10470 11239
spec 11194 112 11195
subst 11234 11235 10247 11240 11241
subst 11234 10247 9769 10281 11242
refl 11230
law 11244
subst 11233 11229 9769 11243 11245
spec 11204 112 11205
subst 11228 11230 9770 11246 11247
refl 11224
law 11249
subst 11227 11223 9770 11248 11250
spec 11213 112 11214
subst 11222 11224 9771 11251 11252
refl 11141
law 11254
subst 11221 11139 9771 11253 11255
subst 11145 11146 11059 11219 11256
* 11002 128
+ 11142 11211
= 11258 11259
* 112 10008
* 17 11261
* 11262 8
* 11262 5
* 11262 1
+ 11264 11265
= 11263 11266
all 11267
spec 74 10995 2272
spec 11268 112 11269
spec 11260 127 11270
subst 11138 11141 11059 11257 11271
refl 11080
law 11273
subst 11137 11078 11059 11272 11274
subst 11084 11085 11060 11135 11275
* 11003 1
+ 11211 10479
= 11277 11278
+ 11262 5
* 11280 1
+ 11265 59
= 11281 11282
all 11283
spec 80 10995 2272
spec 11284 10442 11285
spec 11279 10999 11286
subst 11058 11080 11060 11276 11287
subst 11058 11060 9902 11077 11288
refl 11055
law 11290
subst 11057 11049 9902 11289 11291
+ 1 11052
= 11053 11293
= 11051 1
* 10853 112
+ 11296 10860
* 7806 127
+ 11298 10862
= 11299 1
+ 9767 10860
+ 9811 10862
= 11302 9845
refl 11301
law 11304
subst 11303 10860 9778 10892 11305
= 11299 10896
= 11298 1
* 1 10346
* 6845 127
* 5 11310
= 11311 59
= 11310 1
subst 11313 10340 9766 10345 10347
refl 11309
law 11315
subst 11312 10346 9766 11314 11316
spec 10889 112 10890
subst 11308 11309 9767 11317 11318
refl 11297
law 11320
subst 11307 11296 9767 11319 11321
subst 11300 11301 11030 11306 11322
* 7806 128
+ 11298 10887
= 11324 11325
* 17 9256
* 11327 8
* 11327 5
* 11327 1
+ 11329 11330
= 11328 11331
all 11332
spec 74 10853 2272
spec 11333 112 11334
spec 11326 127 11335
subst 11295 11297 11030 11323 11336
refl 11050
law 11338
subst 11294 11048 11030 11337 11339
subst 11054 11055 11031 11292 11340
* 11004 1
+ 10887 11277
= 11342 11343
+ 11327 5
* 11345 1
+ 11330 59
= 11346 11347
all 11348
spec 80 10853 2272
spec 11349 10996 11350
spec 11344 10999 11351
subst 11029 11050 11031 11341 11352
subst 11029 11031 9825 11047 11353
refl 11026
law 11355
subst 11028 11020 9825 11354 11356
+ 1 11023
= 11024 11358
= 11022 1
+ 10449 10859
+ 10452 6885
= 11362 1
+ 9764 10859
+ 9809 6885
= 11365 9838
refl 11364
law 11367
subst 11366 10859 9775 10898 11368
+ 1 6885
= 11362 11370
refl 11361
law 11372
subst 11371 10449 9764 10494 11373
subst 11363 11364 11009 11369 11374
* 6828 128
+ 10452 10490
= 11376 11377
* 4679 8
* 4679 5
+ 11380 6886
= 11379 11381
all 11382
spec 74 64 2272
spec 11383 112 11384
spec 11378 127 11385
subst 11360 11361 11009 11375 11386
refl 11021
law 11388
subst 11359 11019 11009 11387 11389
subst 11025 11026 11010 11357 11390
* 11005 1
+ 10490 11342
= 11392 11393
spec 10506 10997 10507
spec 11394 10999 11395
subst 11008 11021 11010 11391 11396
subst 11008 11010 9791 11018 11397
* 10998 1823
* 11005 1751
= 11400 11392
spec 3239 112 3240
refl 11399
law 11403
subst 11401 1823 10999 11402 11404
* 1 1751
= 9129 11406
= 9128 1
* 10513 10911
* 10515 10513
= 11410 1
+ 10854 10996
+ 10856 1
+ 7806 1
+ 6828 11414
= 11413 11415
+ 10502 1
+ 4679 8
= 11417 11418
all 11419
spec 23 64 2272
spec 11420 10853 11421
spec 11416 10996 11422
* 7830 10911
+ 10912 11424
* 7832 10513
+ 10913 11426
= 11427 1
+ 10854 11424
+ 10856 11426
= 11430 11413
= 11426 1
+ 10442 10995
+ 10445 1
+ 1 10445
= 11434 11435
spec 15 10442 2272
spec 11436 10995 11437
* 7830 4340
+ 10304 11439
* 7832 7830
+ 10519 11441
= 11442 1
+ 10442 11439
+ 10445 11441
= 11445 11434
= 11441 1
* 5 10708
* 5 9799
* 17 11449
= 11450 1
* 64 9768
spec 10492 9768 10493
* 59 9768
* 69 9799
* 1 9799
= 11455 11456
refl 11454
law 11458
subst 11457 59 64 10537 11459
= 1 11455
spec 84 9768 10542
subst 11461 11454 11448 11462 11459
subst 11451 11454 11452 11460 11463
subst 11451 11452 10995 11453 11464
* 619 4340
* 5 11466
* 626 7830
* 17 11468
= 11469 70
= 11468 1
* 1 3924
* 5 3951
= 11473 59
refl 11472
law 11475
subst 11474 3924 9768 10671 11476
* 6836 479
spec 10725 479 10726
* 6811 479
* 3961 619
= 11481 6836
refl 11480
law 11483
subst 11482 6811 6836 10549 11484
= 1 11481
spec 6869 479 10736
subst 11486 11480 11466 11487 11484
subst 11471 11480 11478 11485 11488
subst 11471 11478 11472 11479 11489
subst 11471 11472 10708 11477 11490
refl 11467
law 11492
subst 11470 11466 10708 11491 11493
spec 7835 4340 7836
subst 11447 11467 11448 11494 11495
subst 11447 11448 10995 11465 11496
refl 11444
law 11498
subst 11446 11439 10995 11497 11499
+ 1 11441
= 11442 11501
refl 11440
law 11503
subst 11502 10304 10442 10555 11504
subst 11443 11444 11433 11500 11505
* 7832 8
+ 10519 7833
= 11507 11508
* 11121 8
* 11121 5
* 11121 1
+ 11511 11512
= 11510 11513
all 11514
spec 74 7830 2272
spec 11515 1 11516
spec 11509 4340 11517
subst 11432 11440 11433 11506 11518
subst 11432 11433 10996 11438 11519
refl 11429
law 11521
subst 11431 11424 10996 11520 11522
+ 1 11426
= 11427 11524
refl 11425
law 11526
subst 11525 10912 10854 10946 11527
subst 11428 11429 11412 11523 11528
spec 10567 10911 10568
subst 11411 11425 11412 11529 11530
subst 11411 11412 10998 11423 11531
* 10513 8012
* 10515 1147
= 11534 10565
refl 11533
law 11536
subst 11535 8012 10911 10971 11537
* 1 1147
= 9128 11539
refl 8013
law 11541
subst 11540 1147 10513 10598 11542
subst 11408 11533 11409 11538 11543
subst 11408 11409 10998 11532 11544
refl 8014
law 11546
subst 11407 8013 10998 11545 11547
subst 9130 11399 11000 11405 11548
subst 9130 11000 9791 11398 11549
subst 9130 9791 9137 10993 11550
subst 9130 9137 8015 9763 11551
mp 8016 9127 11552
mp 8011 2272 11553
intro 11554
gen 11555
mp 6705 6706 11556
intro 11557
dne 11558
mp 7978 2272 11559
intro 11560
gen 11561
mp 6705 6706 11562
intro 11563
dne 11564
mp 7945 2272 11565
intro 11566
gen 11567
mp 6705 6706 11568
intro 11569
dne 11570
intro 11571
intro 11572
intro 11573
gen 11574
gen 11575
gen 11576
gen 11577
gen 11578
mp 1789 7920 11579
intro 11580
spec 181 619 2272
= 2655 5
imp 11583 89
all 11584
imp 11585 89
imp 3270 11586
imp 2659 11587
= 2838 17
imp 11589 89
all 11590
imp 11591 89
= 2838 5
imp 11593 89
all 11594
imp 11595 89
imp 108 11596
imp 11592 11597
all 11598
spec 125 875 2272
spec 11599 479 11600
spec 11588 619 11601
mp 1054 11602 2272
spec 1059 112 2272
mp 1205 11604 2272
intro 11605
mp 1061 11603 11606
mp 6570 11582 11607
intro 11608
dne 11609
intro 11610
mp 1056 2272 11611
+ 792 619
= 11613 825
imp 7205 2543
imp 11615 89
imp 11616 89
imp 2514 11617
imp 11618 89
imp 11619 89
imp 2435 11620
imp 11621 89
imp 11622 89
imp 11614 11623
imp 11624 89
imp 11625 89
all 11626
imp 11627 89
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
spec 1197 112 2272
+ 626 479
= 11636 792
= 1050 1575
imp 11638 89
all 11639
imp 11640 89
+ 1580 626
= 17 11642
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
imp 11641 11647
imp 11648 89
imp 11649 89
imp 1573 11650
imp 11651 89
imp 11652 89
imp 301 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
imp 9396 89
imp 6703 11662
imp 11663 89
imp 11664 89
imp 1624 11665
imp 11666 89
imp 11667 89
imp 11661 11668
imp 11669 89
imp 11670 89
imp 11637 11671
imp 11672 89
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
spec 11632 17 2272
+ 619 127
= 11681 626
= 2353 1346
imp 11683 89
all 11684
imp 11685 89
+ 1351 619
= 17 11687
imp 11688 89
all 11689
imp 11690 89
imp 11691 89
imp 11686 11692
imp 11693 89
imp 11694 89
imp 1343 11695
imp 11696 89
imp 11697 89
imp 301 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
imp 11703 89
all 11704
imp 11705 89
imp 9388 89
imp 6780 11707
imp 11708 89
imp 11709 89
imp 1241 11710
imp 11711 89
imp 11712 89
imp 11706 11713
imp 11714 89
imp 11715 89
imp 11682 11716
imp 11717 89
imp 11718 89
all 11719
imp 11720 89
spec 11677 5 2272
spec 11719 1 2272
mp 1205 2272 2272
mp 1241 2272 2272
mp 1276 2272 2272
mp 1173 2272 2272
mp 1278 11727 2272
intro 11728
mp 1298 11726 11729
intro 11730
mp 1301 11725 11731
intro 11732
mp 1304 11724 11733
intro 11734
mp 1307 11723 11735
intro 11736
mp 11721 11722 11737
intro 11738
mp 11679 11680 11739
intro 11740
mp 11634 11635 11741
intro 11742
intro 11743
mp 1200 11612 11744
intro 11745
intro 11746
intro 11747
intro 11748
intro 11749
intro 11750
gen 11751
gen 11752
gen 11753
gen 11754
gen 11755
gen 11756
gen 11757
mp 1553 11581 11758
intro 11759
= 4654 2103
= 4875 2336
* 875 127
= 11763 2293
* 1049 479
= 11765 2306
* 1249 619
* 479 1049
= 11767 11768
* 11767 193
* 11768 193
= 11770 11771
* 1214 626
* 11773 193
* 619 1249
* 11775 193
= 11774 11776
= 11773 11775
imp 11777 11778
* 1344 792
* 11780 193
= 11781 221
= 11780 5
imp 11782 11783
all 11784
spec 229 11767 2272
spec 11785 11768 11786
spec 11779 1 11787
* 11773 1
* 11775 1
= 11789 11790
* 11773 463
= 11792 1
* 1249 6815
* 11768 69
* 1214 6817
= 11796 1
= 8054 1
* 9141 479
* 8024 17
* 11800 619
= 11801 1
+ 6824 9805
* 11775 463
= 1 11804
= 11804 1
+ 479 9803
* 11807 6828
+ 619 10081
* 11809 4679
= 11810 1
* 9803 6828
+ 6829 11812
* 10081 4679
+ 6830 11814
= 11815 1
+ 6824 11812
+ 9859 11814
= 11818 9861
= 11814 1
* 479 10445
* 619 11122
= 11822 1
* 479 7832
* 5 11824
* 619 11121
* 17 11826
= 11827 70
= 11826 1
* 6823 626
* 9193 1
* 112 6811
= 11831 11832
* 2179 1
* 127 59
= 11834 11835
all 11836
spec 86 17 2272
spec 11837 479 11838
spec 11833 626 11839
* 2378 626
* 6833 792
* 1 792
= 11842 11843
refl 11841
law 11845
subst 11844 2378 6823 6839 11846
= 1 11842
* 6833 1
* 619 368
= 11849 11850
spec 6870 17 6871
spec 11851 626 11852
subst 11848 11841 11824 11853 11846
subst 11829 11841 11830 11847 11854
subst 11829 11830 9804 11840 11855
refl 11825
law 11857
subst 11828 11824 9804 11856 11858
* 6843 7832
spec 6848 7832 6854
* 2365 7832
* 3181 11121
* 1 11121
= 11863 11864
refl 11862
law 11866
subst 11865 2365 6843 6859 11867
= 1 11863
spec 6866 7832 6872
subst 11869 11862 11821 11870 11867
subst 11823 11862 11860 11868 11871
subst 11823 11860 11825 11861 11872
subst 11823 11825 9805 11859 11873
* 626 6828
* 479 11875
* 792 4679
* 619 11877
= 11878 6811
= 11877 1
* 5 7839
* 17 3978
= 11882 70
= 10800 11843
spec 66 626 2272
spec 11884 17 11885
refl 11881
law 11887
subst 11883 7839 7832 11886 11888
* 10528 17
* 17 792
* 11891 1
* 17 10800
= 11892 11893
spec 6852 626 6853
spec 11894 17 11895
* 3961 17
* 792 17
* 11898 112
= 11899 4315
spec 11884 5 11885
refl 11897
law 11902
subst 11900 3961 10528 11901 11903
= 1 11899
* 11898 1
* 792 70
= 11906 11907
* 825 5
* 11909 1
* 825 59
= 11910 11911
all 11912
spec 86 626 2272
spec 11913 5 11914
spec 11908 17 11915
subst 11905 11897 11875 11916 11903
subst 11880 11897 11890 11904 11917
subst 11880 11890 11881 11896 11918
subst 11880 11881 10445 11889 11919
refl 11876
law 11921
subst 11879 11875 10445 11920 11922
* 10081 1
* 619 10800
= 11924 11925
spec 6870 626 6871
spec 11926 6828 11927
subst 11820 11876 11821 11923 11928
subst 11820 11821 9805 11874 11929
refl 11817
law 11931
subst 11819 11812 9805 11930 11932
+ 1 11814
= 11815 11934
refl 11813
law 11936
subst 11935 6829 6824 6877 11937
subst 11816 11817 11803 11933 11938
* 11809 1
+ 6811 11924
= 11940 11941
spec 9212 9803 9213
spec 11942 6828 11943
subst 11811 11813 11803 11939 11944
* 11807 69
* 11809 463
= 11947 11940
refl 11946
law 11949
subst 11948 69 6828 6879 11950
* 1 463
= 11804 11952
= 11775 1
* 479 8903
+ 51 792
* 619 11956
= 11957 1
* 479 51
+ 11959 9803
* 619 51
+ 11961 10081
+ 1 10081
= 11962 11963
spec 53 479 2272
refl 11960
law 11966
subst 11964 11959 479 11965 11967
* 619 262
+ 11961 6811
= 11969 11970
spec 10388 51 10389
spec 11971 626 11972
subst 11958 11960 11807 11968 11973
= 11775 6811
= 1249 1
+ 1 792
= 2822 11977
spec 15 626 2272
spec 11978 51 11979
+ 792 51
= 1 11981
= 11981 1
+ 792 0
s 11984
= 11985 193
add0 626
law 11987
refl 8927
law 11989
subst 11986 8926 626 11988 11990
addS 626 0
law 11992
subst 11983 8927 1049 11991 11993
refl 8852
law 11995
subst 11982 8852 1049 11994 11996
subst 11976 8852 8903 11980 11997
refl 11768
law 11999
subst 11975 1049 8903 11998 12000
subst 11954 11955 11807 11974 12001
refl 11795
law 12003
subst 11953 11768 11807 12002 12004
subst 11806 11946 11808 11951 12005
subst 11806 11808 11803 11945 12006
subst 11805 11795 11803 12007 12004
* 10446 479
+ 4679 11122
* 12010 619
= 12011 1
+ 6885 11091
* 4679 619
* 11122 619
+ 12014 12015
= 12016 1
+ 6824 11091
+ 9859 12015
= 12019 9861
= 12015 1
* 11121 619
* 17 12022
= 12023 70
= 12022 1
* 792 619
* 112 12026
= 12027 368
spec 11884 479 11885
refl 10755
law 12030
subst 12028 10684 9803 12029 12031
* 112 10800
= 11512 12033
spec 11837 626 11838
spec 12034 479 12035
subst 12025 10755 9804 12032 12036
refl 11100
law 12038
subst 12024 11099 9804 12037 12039
* 17 11512
= 11125 12041
spec 6852 7832 6853
spec 12042 479 12043
subst 12021 11100 9805 12040 12044
refl 12018
law 12046
subst 12020 11091 9805 12045 12047
+ 1 12015
= 12016 12049
refl 12013
law 12051
subst 12050 6885 6824 6890 12052
subst 12017 12018 11803 12048 12053
* 12010 1
+ 6886 11125
= 12055 12056
+ 4697 5
* 12058 1
* 4697 1
+ 12060 59
= 12059 12061
all 12062
spec 80 6828 2272
spec 12063 10445 12064
spec 12057 479 12065
subst 12012 12013 11803 12054 12066
= 11801 6836
= 11800 1
+ 112 11121
* 12070 17
= 12071 1
* 11121 17
+ 463 12073
= 12074 1
+ 4679 12073
+ 4679 1
= 12076 12077
= 12073 1
* 112 11891
= 12080 1
* 6828 626
spec 6888 626 6889
* 463 792
= 12084 11843
refl 10533
law 12086
subst 12085 69 6828 6879 12087
= 1 12084
* 463 1
* 112 70
= 12090 12091
spec 11837 5 11838
spec 12092 626 12093
subst 12089 10533 10529 12094 12087
subst 12081 10533 12082 12088 12095
subst 12081 12082 10445 12083 12096
* 112 11898
= 12098 368
refl 10547
law 12100
subst 12099 3961 10528 11901 12101
spec 12034 5 12035
subst 12079 10547 10529 12102 12103
subst 12079 10529 10445 12097 12104
refl 10523
law 12106
subst 12078 10519 10445 12105 12107
+ 1 12073
= 12074 12109
refl 10520
law 12111
subst 12110 69 6828 6879 12112
subst 12075 10523 10446 12108 12113
* 12070 1
+ 368 11512
= 12115 12116
* 4658 1
+ 2832 59
= 12118 12119
all 12120
spec 80 17 2272
spec 12121 7832 12122
spec 12117 5 12123
subst 12072 10520 10446 12114 12124
= 11800 3837
= 8024 1
* 11956 112
= 12128 1
+ 3493 3978
= 12130 1
+ 112 3978
= 12132 113
refl 10580
law 12134
subst 12133 7839 7832 11886 12135
+ 1 3978
= 12130 12137
refl 10577
law 12139
subst 12138 4775 17 4806 12140
subst 12131 10580 10515 12136 12141
* 11956 1
+ 55 10800
= 12143 12144
spec 3517 626 3518
spec 12145 17 12146
subst 12129 10577 10515 12142 12147
= 8024 4315
refl 8015
law 12150
subst 12149 1049 8903 11998 12151
subst 12127 10574 10515 12148 12152
refl 9141
law 12154
subst 12126 8015 10515 12153 12155
subst 12069 10516 10446 12125 12156
refl 11799
law 12158
subst 12068 9141 10446 12157 12159
subst 11802 12009 11803 12067 12160
subst 11802 11803 11795 12008 12161
= 1 11801
+ 1049 127
= 12164 1249
imp 8169 6923
imp 2979 6930
imp 12167 89
imp 12168 89
imp 5819 12169
imp 12170 89
imp 12171 89
imp 8176 12172
imp 12173 89
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
all 12178
imp 12179 89
imp 12180 89
all 12181
imp 12182 89
imp 12183 89
all 12184
imp 12185 89
imp 8175 12186
imp 12187 89
imp 12166 12188
imp 12189 89
imp 8271 6959
imp 8338 6996
imp 12192 89
imp 12193 89
imp 8314 12194
imp 12195 89
imp 12196 89
imp 8279 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
imp 8277 12211
imp 12212 89
imp 12191 12213
imp 12214 89
+ 1249 479
= 12216 1214
* 8024 1
* 12218 619
= 12219 8054
imp 6703 12220
imp 8138 12221
imp 8241 12222
imp 12217 12223
imp 12215 12224
imp 8406 7059
imp 8473 7131
imp 12227 89
imp 12228 89
imp 8449 12229
imp 12230 89
imp 12231 89
imp 8414 12232
imp 12233 89
imp 12234 89
all 12235
imp 12236 89
imp 12237 89
all 12238
imp 12239 89
imp 12240 89
all 12241
imp 12242 89
imp 12243 89
all 12244
imp 12245 89
imp 8412 12246
imp 12247 89
imp 12226 12248
imp 12249 89
+ 1214 619
= 12251 1344
* 1075 792
s 12253
+ 12254 1
= 12255 2771
imp 12256 89
all 12257
imp 12258 89
+ 2776 12253
= 17 12260
imp 12261 89
all 12262
imp 12263 89
imp 12264 89
imp 12259 12265
imp 12266 89
imp 12267 89
imp 2768 12268
imp 12269 89
imp 12270 89
imp 301 12271
imp 12272 89
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
all 12277
imp 12278 89
= 2541 8081
imp 7205 12280
imp 2617 12281
imp 12279 12282
imp 12252 12283
imp 12250 12284
all 12285
imp 8516 7218
imp 8583 7292
imp 12288 89
imp 12289 89
imp 8559 12290
imp 12291 89
imp 12292 89
imp 8524 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
all 12302
imp 12303 89
imp 12304 89
all 12305
imp 12306 89
imp 8522 12307
imp 12308 89
imp 12287 12309
imp 12310 89
+ 1344 626
= 12312 1473
imp 2796 7319
imp 5151 12314
imp 12313 12315
imp 12311 12316
all 12317
all 12318
imp 8627 7331
imp 8693 7405
imp 12321 89
imp 12322 89
imp 8669 12323
imp 12324 89
imp 12325 89
imp 8634 12326
imp 12327 89
imp 12328 89
all 12329
imp 12330 89
imp 12331 89
all 12332
imp 12333 89
imp 12334 89
all 12335
imp 12336 89
imp 12337 89
all 12338
imp 12339 89
imp 8632 12340
imp 12341 89
imp 12320 12342
imp 12343 89
imp 2979 7430
imp 5819 12345
imp 8176 12346
imp 12344 12347
all 12348
all 12349
all 12350
= 8728 1075
imp 12352 89
all 12353
imp 12354 89
imp 12355 1055
= 7326 2582
imp 12357 89
all 12358
imp 12359 89
+ 2944 112
= 12361 5784
= 257 8644
imp 12363 89
all 12364
imp 12365 89
+ 8649 127
= 17 12367
imp 12368 89
all 12369
imp 12370 89
imp 12371 89
imp 12366 12372
imp 12373 89
imp 12374 89
imp 8641 12375
imp 12376 89
imp 12377 89
imp 301 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
all 12384
imp 12385 89
imp 12386 1179
imp 12387 89
imp 12388 89
imp 8774 12389
imp 12390 89
imp 12391 89
imp 12362 12392
imp 12393 89
imp 12394 89
all 12395
imp 12396 89
imp 12397 89
all 12398
imp 12399 89
imp 12400 89
all 12401
imp 12402 89
imp 12403 89
all 12404
imp 12405 89
imp 12360 12406
imp 12407 89
imp 12356 12408
imp 12409 89
imp 8338 1279
imp 8314 12411
imp 8279 12412
imp 12410 12413
all 12414
all 12415
all 12416
all 12417
+ 5792 1
= 12419 619
imp 12420 89
all 12421
imp 12422 89
imp 12423 1055
= 1057 2761
imp 12425 89
all 12426
imp 12427 89
= 1062 7235
s 7554
= 169 12430
imp 12431 89
all 12432
imp 12433 89
imp 12434 340
all 12435
all 12436
s 7562
* 12438 5
s 12439
= 1073 12440
imp 12441 89
all 12442
imp 12443 89
* 1 12440
+ 12445 479
= 17 12446
imp 12447 89
all 12448
imp 12449 89
imp 12450 89
imp 12444 12451
imp 12452 89
imp 12453 89
imp 12437 12454
imp 12455 89
imp 12456 89
imp 301 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
imp 12462 89
all 12463
imp 12464 89
imp 12465 1182
imp 12466 89
imp 12467 89
imp 12429 12468
imp 12469 89
imp 12470 89
all 12471
imp 12472 89
imp 12473 89
all 12474
imp 12475 89
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
all 12480
imp 12481 89
imp 12428 12482
imp 12483 89
imp 12424 12484
imp 12485 89
= 1204 2582
imp 8449 1280
imp 12487 12488
imp 12486 12489
all 12490
all 12491
all 12492
all 12493
all 12494
spec 1289 1249 2272
spec 12495 1049 12496
spec 12418 479 12497
spec 12351 127 12498
spec 12319 8024 12499
spec 12286 8015 12500
spec 12225 5 12501
mp 12190 12502 2272
= 12216 1
s 5207
s 7021
= 12506 193
refl 12505
law 12508
subst 12507 5207 792 2272 12509
+ 127 626
+ 51 12511
= 1 12506
= 12506 1
+ 12511 51
+ 479 792
+ 12516 51
= 12517 1
+ 127 8903
spec 3332 626 3338
+ 127 8852
+ 479 11981
= 12522 2094
refl 12521
law 12524
subst 12523 8852 8903 11980 12525
+ 12516 1
+ 479 2822
= 12527 12528
+ 3438 1
= 12530 3333
all 12531
spec 23 127 2272
spec 12532 626 12533
spec 12529 51 12534
subst 12518 12521 12519 12526 12535
subst 12518 12519 12512 12520 12536
s 12511
= 1 12517
+ 12511 0
s 12540
+ 12516 0
s 12542
= 12543 193
add0 12511
law 12545
refl 12541
law 12547
subst 12544 12540 12511 12546 12548
addS 12511 0
law 12550
subst 12518 12541 12538 12549 12551
refl 12515
law 12553
subst 12539 12515 12538 12552 12554
spec 11978 127 11979
subst 12507 5207 12511 12556 12509
subst 12514 12538 12515 12555 12557
subst 12514 12515 12512 12537 12558
subst 12513 12505 12512 12559 12509
+ 8903 127
+ 11956 479
= 12562 1
+ 51 5207
+ 51 7021
= 12565 262
refl 12564
law 12567
subst 12566 5207 12511 12556 12568
+ 11956 1
+ 51 2822
= 12570 12571
spec 3297 626 3298
spec 12572 127 12573
subst 12563 12564 12512 12569 12574
= 12216 3238
refl 12164
law 12577
subst 12576 1049 8903 11998 12578
subst 12504 12561 12512 12575 12579
subst 12504 12512 12505 12560 12580
subst 12504 12505 1249 12510 12581
mp 12165 12503 12582
= 767 1114
imp 12584 89
all 12585
imp 12586 89
+ 1119 112
= 17 12588
imp 12589 89
all 12590
imp 12591 89
imp 12592 89
imp 12587 12593
imp 12594 89
imp 12595 89
imp 1110 12596
imp 12597 89
imp 12598 89
imp 301 12599
imp 12600 89
imp 12601 89
all 12602
imp 12603 89
imp 12604 89
all 12605
imp 12606 89
* 1112 112
s 12608
+ 12609 1
= 12610 2592
imp 12611 89
all 12612
imp 12613 89
+ 2597 12608
= 17 12615
imp 12616 89
all 12617
imp 12618 89
imp 12619 89
imp 12614 12620
imp 12621 89
imp 12622 89
imp 2589 12623
imp 12624 89
imp 12625 89
imp 301 12626
imp 12627 89
imp 12628 89
all 12629
imp 12630 89
imp 12631 89
all 12632
imp 12633 89
imp 12607 12634
spec 915 792 2272
spec 12635 112 12636
mp 6921 12637 2272
mp 8138 12583 12638
mp 8107 12639 9062
mp 1882 12640 2272
subst 12163 11799 8024 12641 12159
subst 11798 11799 11795 12162 12642
* 1214 1
= 11796 12644
refl 11794
law 12646
subst 12645 6815 112 7804 12647
subst 11797 8024 11795 12643 12648
* 17 10081
* 5 12650
+ 7806 12651
= 1 11796
* 11956 7806
+ 51 825
* 12655 11327
= 12656 1
* 51 7806
* 792 7806
+ 12658 12659
* 51 11327
* 825 11327
+ 12661 12662
= 12663 1
+ 7806 12659
+ 11327 12662
+ 11327 1
= 12666 12667
= 12662 1
* 792 6845
* 5 12670
* 825 9256
* 17 12672
= 12673 70
= 12672 1
* 17 12026
* 825 626
* 112 12677
= 12678 368
* 825 1
* 1 825
= 12680 12681
spec 66 792 2272
spec 12682 619 12683
refl 12676
law 12685
subst 12679 12026 10081 12684 12686
* 11891 619
* 112 825
* 12689 1
* 112 12680
= 12690 12691
spec 11837 792 11838
spec 12692 619 12693
* 11898 619
* 825 112
* 12696 626
= 12697 7810
spec 12682 17 12683
refl 12695
law 12700
subst 12698 11898 11891 12699 12701
= 1 12697
* 12696 1
* 825 368
= 12704 12705
* 1063 5
* 12707 1
* 1063 59
= 12708 12709
all 12710
spec 86 792 2272
spec 12711 17 12712
spec 12706 619 12713
subst 12703 12695 12670 12714 12701
subst 12675 12695 12688 12702 12715
subst 12675 12688 12676 12694 12716
subst 12675 12676 12650 12687 12717
refl 12671
law 12719
subst 12674 12670 12650 12718 12720
* 5 792
* 12722 6845
* 17 825
* 12724 1
* 17 12680
= 12725 12726
spec 6852 792 6853
spec 12727 6845 12728
* 3988 6845
* 825 17
* 12731 9256
* 1 9256
= 12732 12733
spec 12682 5 12683
refl 12730
law 12736
subst 12734 3988 12722 12735 12737
= 1 12732
* 12731 1
* 825 70
= 12740 12741
spec 12711 5 12712
spec 12742 6845 12743
subst 12739 12730 12659 12744 12737
subst 12669 12730 12723 12738 12745
subst 12669 12723 12671 12729 12746
subst 12669 12671 12651 12721 12747
refl 12665
law 12749
subst 12668 12659 12651 12748 12750
+ 1 12662
= 12663 12752
spec 56 7806 2272
refl 12660
law 12755
subst 12753 12658 7806 12754 12756
subst 12664 12665 12652 12751 12757
* 12655 1
+ 55 12680
= 12759 12760
spec 3517 792 3518
spec 12761 7806 12762
subst 12657 12660 12652 12758 12763
* 11956 6815
* 12655 6817
= 12766 12759
refl 12765
law 12768
subst 12767 6815 7806 7815 12769
* 1 6817
= 11796 12771
= 1214 1
+ 1 825
= 3005 12774
spec 15 792 2272
spec 12775 51 12776
+ 825 51
= 1 12778
= 12778 1
+ 825 0
s 12781
= 12782 193
add0 792
law 12784
refl 11985
law 12786
subst 12783 11984 792 12785 12787
addS 792 0
law 12789
subst 12780 11985 1249 12788 12790
refl 11981
law 12792
subst 12779 11981 1249 12791 12793
subst 12773 11981 11956 12777 12794
subst 12772 1249 11956 12795 12647
subst 11797 12765 12654 12770 12796
subst 11797 12654 12652 12764 12797
subst 12653 11794 12652 12798 12647
* 11809 6828
* 626 825
+ 626 12801
* 12802 4679
= 12803 1
* 10081 6828
+ 7817 12805
* 12801 4679
+ 7818 12807
= 12808 1
+ 7806 12805
+ 11327 12807
= 12811 12667
= 12807 1
* 5 11891
* 619 12814
* 17 12689
* 626 12816
= 12817 1
* 619 11891
* 5 12819
* 626 12689
* 17 12821
= 12822 70
= 12821 1
* 6845 792
* 9256 1
* 112 6810
= 12826 12827
spec 11837 619 11838
spec 12828 792 12829
* 3181 792
* 7821 825
= 12832 12681
refl 12831
law 12834
subst 12833 3181 6845 7826 12835
= 1 12832
* 7821 1
* 626 368
= 12838 12839
spec 7853 17 7854
spec 12840 792 12841
subst 12837 12831 12819 12842 12835
subst 12824 12831 12825 12836 12843
subst 12824 12825 12650 12830 12844
refl 12820
law 12846
subst 12823 12819 12650 12845 12847
* 7830 11891
spec 7835 11891 7836
* 3934 11891
* 7839 12689
* 1 12689
= 12852 12853
refl 12851
law 12855
subst 12854 3934 7830 7842 12856
= 1 12852
spec 7849 11891 7855
subst 12858 12851 12815 12859 12856
subst 12818 12851 12849 12857 12860
subst 12818 12849 12820 12850 12861
subst 12818 12820 12651 12848 12862
* 792 6828
* 619 12864
* 825 4679
* 626 12866
= 12867 6810
= 12866 1
* 5 11898
* 17 12696
= 12871 70
refl 12870
law 12873
subst 12872 11898 11891 12699 12874
* 12722 17
spec 12727 17 12728
* 3988 17
* 12731 112
= 12879 4315
refl 12878
law 12881
subst 12880 3988 12722 12735 12882
= 1 12879
spec 12742 17 12743
subst 12884 12878 12864 12885 12882
subst 12869 12878 12876 12883 12886
subst 12869 12876 12870 12877 12887
subst 12869 12870 12814 12875 12888
refl 12865
law 12890
subst 12868 12864 12814 12889 12891
* 12801 1
* 626 12680
= 12893 12894
spec 7853 792 7854
spec 12895 6828 12896
subst 12813 12865 12815 12892 12897
subst 12813 12815 12651 12863 12898
refl 12810
law 12900
subst 12812 12805 12651 12899 12901
+ 1 12807
= 12808 12903
refl 12806
law 12905
subst 12904 7817 7806 7860 12906
subst 12809 12810 12652 12902 12907
* 12802 1
+ 6810 12893
= 12909 12910
+ 792 5
* 12912 1
+ 10800 59
= 12913 12914
all 12915
spec 80 619 2272
spec 12916 10081 12917
spec 12911 6828 12918
subst 12804 12806 12652 12908 12919
* 11809 69
* 12802 463
= 12922 12909
refl 12921
law 12924
subst 12923 69 6828 6879 12925
= 11792 11952
= 11773 1
* 11956 619
* 12655 626
= 12930 1
* 51 619
+ 12932 12026
* 51 626
+ 12934 12677
= 12935 1
+ 619 12026
+ 626 12677
= 12938 2260
refl 12937
law 12940
subst 12939 12026 10081 12684 12941
+ 1 12677
= 12935 12943
spec 56 619 2272
refl 12933
law 12946
subst 12944 12932 619 12945 12947
subst 12936 12937 11809 12942 12948
spec 12761 619 12762
subst 12931 12933 11809 12949 12950
= 11773 7810
refl 11767
law 12953
subst 12952 1249 11956 12795 12954
subst 12928 12929 11809 12951 12955
* 11767 69
refl 12957
law 12958
subst 12927 11767 11809 12956 12959
subst 11793 12921 12800 12926 12960
subst 11793 12800 12652 12920 12961
subst 11793 12652 11794 12799 12962
subst 11793 11794 11795 12649 12963
subst 11791 69 193 2272 12964
mp 11772 11788 12965
mp 11769 2272 12966
intro 12967
gen 12968
mp 6714 6793 12969
intro 12970
dne 12971
mp 11766 2272 12972
intro 12973
gen 12974
mp 6709 6710 12975
intro 12976
dne 12977
mp 11764 2272 12978
intro 12979
gen 12980
mp 6705 6706 12981
intro 12982
dne 12983
mp 11762 2272 12984
intro 12985
gen 12986
mp 6705 6706 12987
intro 12988
dne 12989
mp 11761 2272 12990
intro 12991
gen 12992
mp 1333 5606 12993
intro 12994
dne 12995
mp 1535 2272 12996
intro 12997
= 673 2103
* 256 0
* 1 413
= 13000 13001
imp 5884 191
imp 1713 13003
= 4936 17
imp 13005 89
all 13006
imp 13007 89
imp 13008 191
= 25 875
imp 13010 89
all 13011
imp 13012 89
= 1204 1214
imp 4970 1302
imp 13015 89
imp 13016 89
imp 13014 13017
imp 13018 89
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
imp 13013 13031
imp 13032 89
imp 13009 13033
imp 13034 89
imp 13035 191
imp 13008 13036
all 13037
spec 1327 413 2272
spec 13038 168 13039
spec 13004 1 13040
mp 1430 13041 6321
mp 1532 13042 2272
subst 4440 1 0 13043 4442
= 13000 1
* 0 168
= 1 5566
= 5566 1
+ 51 17
* 0 13049
spec 49 13049 2272
= 5566 48
= 413 1
+ 17 51
spec 5433 51 5434
= 1 4718
= 4718 1
s 6404
= 4725 193
add0 17
law 13060
refl 13058
law 13062
subst 13059 6404 17 13061 13063
addS 17 0
law 13065
subst 13057 13058 168 13064 13066
refl 13054
law 13068
subst 13056 13054 168 13067 13069
subst 13053 13054 13049 13055 13070
refl 13046
law 13072
subst 13052 168 13049 13071 13073
subst 13048 13050 0 13051 13074
subst 13047 13046 0 13075 13073
* 4690 0
mul0 4690
law 13078
* 1 0
= 13000 13080
* 413 0
refl 13082
law 13083
subst 13081 413 4690 4738 13084
subst 13045 13077 0 13079 13085
subst 13045 0 13046 13076 13086
subst 13002 0 1 13044 13087
subst 12999 0 5 6255 13088
mp 1535 2272 13089
intro 13090
mp 5589 12998 13091
intro 13092
dne 13093
intro 13094
intro 13095
gen 13096
gen 13097
gen 13098
gen 13099
mp 1541 11760 13100
intro 13101
mp 1295 2272 2272
intro 13103
intro 13104
mp 1322 2272 13105
intro 13106
dne 13107
mp 1294 13108 2272
intro 13109
intro 13110
gen 13111
gen 13112
gen 13113
mp 1328 13102 13114
intro 13115
mp 1200 2272 2272
intro 13117
intro 13118
mp 1202 2272 13119
intro 13120
dne 13121
mp 1061 13122 11606
= 6820 112
= 6821 127
* 2169 626
= 13126 479
* 3886 792
= 13128 619
* 3924 825
= 13130 1
= 1 626
= 2838 1077
imp 13133 89
all 13134
imp 13135 89
+ 1082 825
= 17 13137
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
imp 13136 13142
imp 13143 89
imp 13144 89
imp 1072 13145
imp 13146 89
imp 13147 89
imp 301 13148
imp 13149 89
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
all 13154
imp 13155 89
= 3021 2676
imp 13157 89
all 13158
imp 13159 89
+ 2681 1063
= 17 13161
imp 13162 89
all 13163
imp 13164 89
imp 13165 89
imp 13160 13166
imp 13167 89
imp 13168 89
imp 2674 13169
imp 13170 89
imp 13171 89
imp 301 13172
imp 13173 89
imp 13174 89
all 13175
imp 13176 89
imp 13177 89
all 13178
imp 13179 89
= 767 2676
imp 13181 89
all 13182
imp 13183 89
+ 2681 112
= 17 13185
imp 13186 89
all 13187
imp 13188 89
imp 13189 89
imp 13184 13190
imp 13191 89
imp 13192 89
imp 2674 13193
imp 13194 89
imp 13195 89
imp 301 13196
imp 13197 89
imp 13198 89
all 13199
imp 13200 89
imp 13201 89
all 13202
imp 13203 89
imp 13204 4283
imp 13180 13205
= 767 2859
imp 13207 89
all 13208
imp 13209 89
+ 2864 112
= 17 13211
imp 13212 89
all 13213
imp 13214 89
imp 13215 89
imp 13210 13216
imp 13217 89
imp 13218 89
imp 2857 13219
imp 13220 89
imp 13221 89
imp 301 13222
imp 13223 89
imp 13224 89
all 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
imp 13230 104
imp 6990 13231
all 13232
spec 1047 1063 2272
spec 13233 619 13234
spec 13206 17 13235
mp 13156 13236 2272
mp 1102 13237 2272
refl 619
law 13239
subst 13132 619 17 13238 13240
* 4340 825
= 13242 112
= 2655 1114
imp 13244 89
all 13245
imp 13246 89
+ 1119 792
= 17 13248
imp 13249 89
all 13250
imp 13251 89
imp 13252 89
imp 13247 13253
imp 13254 89
imp 13255 89
imp 1110 13256
imp 13257 89
imp 13258 89
imp 301 13259
imp 13260 89
imp 13261 89
all 13262
imp 13263 89
imp 13264 89
all 13265
imp 13266 89
= 767 1077
imp 13268 89
all 13269
imp 13270 89
+ 1082 112
= 17 13272
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
imp 13271 13277
imp 13278 89
imp 13279 89
imp 1072 13280
imp 13281 89
imp 13282 89
imp 301 13283
imp 13284 89
imp 13285 89
all 13286
imp 13287 89
imp 13288 89
all 13289
imp 13290 89
imp 13291 3237
imp 13156 13292
imp 13204 104
imp 2908 13294
all 13295
spec 1047 825 2272
spec 13296 479 13297
spec 13293 5 13298
mp 13267 13299 2272
mp 1139 13300 2272
refl 479
law 13302
subst 3735 479 5 13301 13303
* 70 825
= 13305 112
= 1050 1346
imp 13307 89
all 13308
imp 13309 89
+ 1351 626
= 17 13311
imp 13312 89
all 13313
imp 13314 89
imp 13315 89
imp 13310 13316
imp 13317 89
imp 13318 89
imp 1343 13319
imp 13320 89
imp 13321 89
imp 301 13322
imp 13323 89
imp 13324 89
all 13325
imp 13326 89
imp 13327 89
all 13328
imp 13329 89
= 2655 1575
imp 13331 89
all 13332
imp 13333 89
+ 1580 792
= 17 13335
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
imp 13334 13340
imp 13341 89
imp 13342 89
imp 1573 13343
imp 13344 89
imp 13345 89
imp 301 13346
imp 13347 89
imp 13348 89
all 13349
imp 13350 89
imp 13351 89
all 13352
imp 13353 89
imp 9031 4169
imp 13354 13355
imp 12607 104
imp 1139 13357
all 13358
spec 1047 626 2272
spec 13359 127 13360
spec 13356 1 13361
mp 13330 13362 2272
imp 618 340
all 13364
all 13365
s 1533
= 257 13367
imp 13368 89
all 13369
imp 13370 89
* 1 13367
+ 13372 127
= 17 13373
imp 13374 89
all 13375
imp 13376 89
imp 13377 89
imp 13371 13378
imp 13379 89
imp 13380 89
imp 13366 13381
imp 13382 89
imp 13383 89
imp 301 13384
imp 13385 89
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
all 13390
imp 13391 89
+ 825 626
= 1062 13393
= 3236 11977
= 127 792
imp 13395 13396
spec 4278 626 4279
spec 13397 825 13398
+ 1063 127
= 13400 1
+ 1063 792
= 1 13402
refl 13393
law 13404
subst 13403 13393 1063 2272 13405
subst 13401 1063 13393 13406 2272
mp 13394 13399 13407
subst 13392 112 626 13408 2272
mp 6751 13363 13409
subst 3706 127 1 13410 4286
subst 13306 1 127 13411 2272
subst 13243 5 479 13304 13412
subst 13131 17 619 13241 13413
intro 13414
mp 1175 2272 2272
intro 13416
intro 13417
mp 1177 2272 13418
intro 13419
dne 13420
mp 1175 13415 13421
intro 13422
intro 11727
intro 13424
mp 1177 2272 13425
intro 13426
dne 13427
mp 1173 13423 13428
intro 13429
mp 1178 2272 2272
intro 13431
intro 13432
mp 1180 2272 13433
intro 13434
dne 13435
mp 1178 13430 13436
intro 13437
mp 1139 2272 2272
intro 13439
intro 13440
mp 1180 2272 13441
intro 13442
dne 13443
mp 1139 13438 13444
intro 13445
mp 1181 2272 2272
intro 13447
intro 13448
mp 1183 2272 13449
intro 13450
dne 13451
mp 1181 13446 13452
intro 13453
mp 1102 2272 2272
intro 13455
intro 13456
mp 1183 2272 13457
intro 13458
dne 13459
mp 1102 13454 13460
intro 13461
mp 1184 2272 2272
intro 13463
intro 13464
mp 1186 2272 13465
intro 13466
dne 13467
mp 1184 13462 13468
intro 13469
mp 1064 2272 2272
intro 13471
intro 13472
mp 1186 2272 13473
intro 13474
dne 13475
mp 1064 13470 13476
intro 13477
mp 1187 13478 2272
mp 13129 2272 13479
intro 13480
gen 13481
mp 1189 2272 13482
intro 13483
dne 13484
mp 13127 2272 13485
intro 13486
gen 13487
mp 1192 2272 13488
intro 13489
dne 13490
mp 13125 2272 13491
intro 13492
gen 13493
mp 1195 2272 13494
intro 13495
dne 13496
mp 13124 2272 13497
intro 13498
gen 13499
mp 1198 13123 13500
intro 13501
dne 13502
intro 13503
intro 13504
intro 13505
intro 13506
intro 13507
gen 13508
gen 13509
gen 13510
gen 13511
gen 13512
gen 13513
gen 13514
mp 1290 13116 13515
intro 13516
= 169 1049
imp 13518 89
all 13519
imp 13520 89
imp 13521 340
all 13522
all 13523
* 1708 5
s 13525
= 257 13526
imp 13527 89
all 13528
imp 13529 89
* 1 13526
+ 13531 127
= 17 13532
imp 13533 89
all 13534
imp 13535 89
imp 13536 89
imp 13530 13537
imp 13538 89
imp 13539 89
imp 13524 13540
imp 13541 89
imp 13542 89
imp 301 13543
imp 13544 89
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
all 13549
imp 13550 89
= 767 13526
imp 13552 89
all 13553
imp 13554 89
+ 13531 112
= 17 13556
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
imp 13555 13561
imp 13562 89
imp 13563 89
imp 13524 13564
imp 13565 89
imp 13566 89
imp 301 13567
imp 13568 89
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
all 13573
imp 13574 89
imp 13575 104
imp 13551 13576
all 13577
all 13578
imp 1047 13579
all 13580
= 257 288
imp 13582 89
all 13583
imp 13584 89
+ 293 127
= 17 13586
imp 13587 89
all 13588
imp 13589 89
imp 13590 89
imp 13585 13591
imp 13592 89
imp 13593 89
imp 343 13594
imp 13595 89
imp 13596 89
imp 301 13597
imp 13598 89
imp 13599 89
all 13600
imp 13601 89
imp 13602 89
all 13603
imp 13604 89
imp 944 104
imp 13605 13606
all 13607
all 13608
ind 1047
spec 946 1 2272
mp 944 13611 2272
subst 4440 1 51 13612 4442
spec 946 5 2272
mp 13605 13614 2272
subst 2186 51 1 13613 13615
intro 13616
intro 13617
gen 13618
gen 13619
mp 13609 13610 13620
= 17 418
imp 13622 89
imp 1173 13623
imp 13624 89
imp 13625 89
all 13626
= 169 1249
imp 13628 89
all 13629
imp 13630 89
imp 13631 340
all 13632
all 13633
* 4935 5
s 13635
= 767 13636
imp 13637 89
all 13638
imp 13639 89
* 1 13636
+ 13641 112
= 17 13642
imp 13643 89
all 13644
imp 13645 89
imp 13646 89
imp 13640 13647
imp 13648 89
imp 13649 89
imp 13634 13650
imp 13651 89
imp 13652 89
imp 301 13653
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
all 13659
imp 13660 89
= 5 673
imp 13662 89
imp 6780 13663
imp 13664 89
imp 13665 89
all 13666
imp 13667 89
imp 13661 13668
spec 1015 17 2272
spec 13669 5 13670
mp 13551 13671 2272
= 17 673
imp 13673 89
imp 6780 13674
imp 13675 89
imp 13676 89
all 13677
= 257 13636
imp 13679 89
all 13680
imp 13681 89
+ 13641 127
= 17 13683
imp 13684 89
all 13685
imp 13686 89
imp 13687 89
imp 13682 13688
imp 13689 89
imp 13690 89
imp 13634 13691
imp 13692 89
imp 13693 89
imp 301 13694
imp 13695 89
imp 13696 89
all 13697
imp 13698 89
imp 13699 89
all 13700
imp 13701 89
= 169 1214
imp 13703 89
all 13704
imp 13705 89
imp 13706 340
all 13707
all 13708
* 5024 5
s 13710
= 767 13711
imp 13712 89
all 13713
imp 13714 89
* 1 13711
+ 13716 112
= 17 13717
imp 13718 89
all 13719
imp 13720 89
imp 13721 89
imp 13715 13722
imp 13723 89
imp 13724 89
imp 13709 13725
imp 13726 89
imp 13727 89
imp 301 13728
imp 13729 89
imp 13730 89
all 13731
imp 13732 89
imp 13733 89
all 13734
imp 13735 89
= 5 8012
imp 13737 89
imp 6703 13738
imp 13739 89
imp 13740 89
all 13741
imp 13742 89
imp 13736 13743
spec 1015 112 2272
spec 13744 5 13745
mp 13702 13746 2272
= 9147 1
mp 13673 2272 2272
intro 13749
intro 13750
mp 13675 2272 13751
intro 13752
dne 13753
subst 2127 17 673 13754 4482
= 9147 8012
imp 6703 2186
imp 1940 13757
imp 7205 104
imp 1395 13759
all 13760
spec 13761 5 2272
spec 13758 1 13762
= 112 670
imp 13764 89
imp 1882 13765
mp 1882 2272 2272
intro 13767
intro 13768
mp 13766 2272 13769
intro 13770
dne 13771
mp 1882 13763 13772
mp 6780 2272 2272
intro 13774
intro 13775
mp 13675 2272 13776
intro 13777
dne 13778
mp 6780 13773 13779
refl 670
law 13781
subst 13756 5 1 13780 13782
subst 13748 673 17 13755 13783
mp 13764 2272 2272
intro 13785
intro 13786
mp 13766 2272 13787
intro 13788
dne 13789
subst 6819 670 17 13784 13790
mp 5590 2272 13791
intro 13792
gen 13793
mp 13678 13747 13794
intro 13795
dne 13796
mp 37 2272 13797
intro 13798
gen 13799
mp 13627 13672 13800
intro 13801
dne 13802
intro 13803
intro 13804
gen 13805
gen 13806
intro 13807
gen 13808
mp 13581 13621 13809
mp 1048 13517 13810
intro 13811
imp 971 359
all 13813
imp 1018 13814
all 13815
imp 944 359
all 13817
ind 1018
spec 283 0 2272
subst 359 51 1 13613 13820
intro 13821
gen 13822
mp 13818 13819 13823
= 5 418
imp 13825 89
imp 1173 13826
imp 13827 89
imp 13828 89
all 13829
imp 13830 89
imp 13575 13831
spec 1015 5 2272
spec 13832 1 13833
mp 971 13834 2272
subst 2146 5 1006 2272 4433
= 262 670
imp 13837 89
all 13838
imp 13839 89
imp 359 13840
imp 4113 13841
spec 366 168 2272
spec 13842 1 13843
spec 283 17 2272
mp 4109 13844 13845
imp 1173 359
spec 13847 1 2272
mp 1005 13848 2272
mp 359 13846 13849
subst 359 1006 5 13836 13850
intro 13851
mp 1007 2272 2272
intro 13853
intro 13854
mp 1009 2272 13855
intro 13856
dne 13857
mp 1007 13852 13858
intro 13859
mp 1005 2272 2272
intro 13861
intro 13862
mp 1009 2272 13863
intro 13864
dne 13865
mp 1005 13860 13866
intro 13867
mp 1010 13868 2272
mp 266 2272 13869
intro 13870
gen 13871
mp 1012 13835 13872
intro 13873
dne 13874
intro 13875
gen 13876
intro 13877
gen 13878
mp 13816 13824 13879
mp 1019 13812 13880
intro 13881
imp 13627 89
= 112 673
imp 13884 89
imp 6780 13885
imp 13886 89
imp 13887 89
all 13888
imp 13889 89
s 9147
= 7 13891
imp 13892 89
all 13893
imp 13894 89
* 1 13891
+ 13896 5
= 112 13897
imp 13898 89
all 13899
imp 13900 89
imp 13901 89
imp 13895 13902
imp 13903 89
imp 13904 89
all 13905
= 479 313
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
imp 311 13911
imp 13912 89
imp 13913 89
all 13914
imp 13915 89
all 13916
spec 450 5 2272
spec 13917 1 13918
spec 448 112 13919
= 127 8012
imp 13921 89
imp 6703 13922
imp 13923 89
imp 13924 89
all 13925
imp 13926 89
spec 13925 1 2272
= 127 294
imp 13929 89
all 13930
imp 13931 89
imp 13932 89
imp 292 13933
imp 13934 89
= 619 313
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
imp 311 13940
imp 13941 89
= 619 332
imp 13943 89
all 13944
imp 13945 89
imp 13946 89
imp 330 13947
imp 13948 89
imp 13942 13949
imp 1143 13950
all 13951
all 13952
= 169 1148
imp 13954 89
all 13955
imp 13956 89
+ 1153 17
= 127 13958
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
imp 13957 13963
imp 13964 89
imp 13965 89
imp 13953 13966
imp 13967 89
imp 13968 89
imp 13935 13969
imp 13970 89
imp 13971 89
all 13972
imp 13973 89
spec 6778 17 2272
s 4775
= 286 13976
imp 13977 89
all 13978
imp 13979 89
* 1 13976
+ 13981 51
= 112 13982
imp 13983 89
all 13984
imp 13985 89
imp 13986 89
imp 13980 13987
imp 13988 89
* 324 127
s 13990
= 323 13991
imp 13992 89
all 13993
imp 13994 89
* 1 13991
+ 13996 321
= 479 13997
imp 13998 89
all 13999
imp 14000 89
imp 14001 89
imp 13995 14002
imp 14003 89
imp 849 14004
imp 975 14005
all 14006
all 14007
imp 14008 13905
imp 14009 89
imp 14010 89
imp 13989 14011
imp 14012 89
spec 13972 5 2272
mp 13989 2272 2272
= 7 491
imp 14016 89
all 14017
imp 14018 89
* 1 491
+ 14020 5
= 619 14021
imp 14022 89
all 14023
imp 14024 89
imp 14025 89
imp 14019 14026
imp 14027 89
+ 13367 1
s 413
* 14030 479
s 14031
= 14029 14032
imp 14033 89
all 14034
imp 14035 89
* 1 14032
+ 14037 1533
= 619 14038
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
imp 14036 14043
imp 14044 89
imp 14028 14045
imp 5126 14046
* 324 619
s 14048
= 323 14049
imp 14050 89
all 14051
imp 14052 89
* 1 14049
+ 14054 321
= 626 14055
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
imp 14053 14060
imp 14061 89
imp 635 14062
imp 13706 14063
all 14064
spec 14065 5 2272
spec 14047 1 14066
= 2260 1049
imp 14068 89
all 14069
imp 14070 89
= 2822 5
imp 14072 89
all 14073
imp 14074 89
imp 14075 2279
imp 3950 14076
spec 6352 619 6353
spec 14077 875 14078
mp 975 14079 2272
spec 102 619 2272
mp 14071 14080 14081
mp 13521 14067 14082
mp 849 14083 2272
intro 14084
intro 14085
gen 14086
gen 14087
mp 14008 2272 14088
mp 13904 14089 2272
intro 14090
mp 14010 14015 14091
intro 14092
mp 14013 14014 14093
intro 14094
mp 13974 13975 14095
intro 14096
mp 6780 2272 14097
+ 980 1
* 1708 17
s 14100
= 14099 14101
imp 14102 89
all 14103
imp 14104 89
* 1 14101
+ 14106 979
= 112 14107
imp 14108 89
all 14109
imp 14110 89
imp 14111 89
imp 14105 14112
imp 14113 89
= 257 14101
imp 14115 89
all 14116
imp 14117 89
+ 14106 127
= 112 14119
imp 14120 89
all 14121
imp 14122 89
imp 14123 89
imp 14118 14124
imp 14125 89
* 4935 112
s 14127
= 1073 14128
imp 14129 89
all 14130
imp 14131 89
* 1 14128
+ 14133 479
= 127 14134
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
imp 14132 14139
imp 14140 89
= 7 14128
imp 14142 89
all 14143
imp 14144 89
+ 14133 5
= 127 14146
imp 14147 89
all 14148
imp 14149 89
imp 14150 89
imp 14145 14151
imp 14152 89
imp 14153 6819
imp 14141 14154
* 5024 127
s 14156
= 169 14157
imp 14158 89
all 14159
imp 14160 89
* 1 14157
+ 14162 17
= 479 14163
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
imp 14161 14168
imp 14169 89
= 7 14157
imp 14171 89
all 14172
imp 14173 89
+ 14162 5
= 479 14175
imp 14176 89
all 14177
imp 14178 89
imp 14179 89
imp 14174 14180
imp 14181 89
imp 14182 104
imp 14170 14183
all 14184
= 169 491
imp 14186 89
all 14187
imp 14188 89
+ 14020 17
= 619 14190
imp 14191 89
all 14192
imp 14193 89
imp 14194 89
imp 14189 14195
imp 14196 89
imp 14028 104
imp 14197 14198
all 14199
all 14200
= 626 569
imp 14202 89
all 14203
imp 14204 89
imp 14205 89
imp 567 14206
imp 14207 89
= 626 719
imp 14209 89
all 14210
imp 14211 89
imp 14212 89
imp 718 14213
imp 14214 89
imp 14215 104
imp 14208 14216
all 14217
all 14218
all 14219
spec 732 17 2272
spec 14220 5 14221
spec 14201 256 14222
spec 14185 112 14223
spec 14155 673 14224
mp 14126 14225 2272
= 2353 875
imp 14227 89
all 14228
imp 14229 89
s 9150
= 7 14231
imp 14232 89
all 14233
imp 14234 89
* 1 14231
+ 14236 5
= 127 14237
imp 14238 89
all 14239
imp 14240 89
imp 14241 89
imp 14235 14242
imp 14243 89
+ 1148 1
= 14245 14128
imp 14246 89
all 14247
imp 14248 89
+ 14133 1147
= 127 14250
imp 14251 89
all 14252
imp 14253 89
imp 14254 89
imp 14249 14255
imp 14256 89
imp 14244 14257
imp 14230 14258
imp 13521 14005
all 14260
spec 14261 127 2272
spec 14259 1 14262
mp 2344 14263 2397
mp 13904 14264 2272
mp 14114 14226 14265
mp 13884 14098 14266
intro 14267
mp 13887 13928 14268
intro 14269
mp 13927 2272 14270
intro 14271
gen 14272
mp 13906 13920 14273
intro 14274
dne 14275
intro 14276
mp 959 2272 2272
intro 14278
intro 14279
mp 961 2272 14280
intro 14281
dne 14282
mp 959 14277 14283
intro 14284
mp 882 2272 2272
intro 14286
intro 14287
mp 961 2272 14288
intro 14289
dne 14290
mp 882 14285 14291
intro 14292
mp 962 2272 2272
intro 14294
intro 14295
mp 964 2272 14296
intro 14297
dne 14298
mp 962 14293 14299
intro 14300
mp 301 2272 2272
intro 14302
intro 14303
mp 964 2272 14304
intro 14305
dne 14306
mp 301 14301 14307
intro 14308
mp 965 14309 2272
mp 13890 2272 14310
intro 14311
gen 14312
mp 967 2272 14313
intro 14314
dne 14315
mp 13883 2272 14316
intro 14317
gen 14318
mp 970 2272 14319
intro 14320
dne 14321
intro 14322
gen 14323
gen 14324
mp 1016 13882 14325
intro 14326
= 5 51
= 17 51
= 257 13976
imp 14330 89
all 14331
imp 14332 89
+ 13981 127
= 112 14334
imp 14335 89
all 14336
imp 14337 89
imp 14338 89
imp 14333 14339
imp 14340 89
= 7 13976
imp 14342 89
all 14343
imp 14344 89
+ 13981 5
= 112 14346
imp 14347 89
all 14348
imp 14349 89
imp 14350 89
imp 14345 14351
imp 14352 89
imp 14353 3892
imp 14341 14354
s 3493
= 169 14356
imp 14357 89
all 14358
imp 14359 89
* 1 14356
+ 14361 17
= 127 14362
imp 14363 89
all 14364
imp 14365 89
imp 14366 89
imp 14360 14367
imp 14368 89
= 7 14356
imp 14370 89
all 14371
imp 14372 89
+ 14361 5
= 127 14374
imp 14375 89
all 14376
imp 14377 89
imp 14378 89
imp 14373 14379
imp 14380 89
imp 14381 104
imp 14369 14382
all 14383
= 619 569
imp 14385 89
all 14386
imp 14387 89
imp 14388 89
imp 567 14389
imp 14390 89
= 619 719
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
imp 718 14396
imp 14397 89
imp 14398 104
imp 14391 14399
all 14400
all 14401
all 14402
spec 732 5 2272
spec 14403 1 14404
spec 730 0 14405
spec 14384 17 14406
spec 14355 51 14407
mp 932 14408 2272
mp 301 14409 2272
intro 14410
mp 932 2272 2272
intro 14412
intro 14413
mp 934 2272 14414
intro 14415
dne 14416
mp 932 14411 14417
intro 14418
mp 343 2272 2272
intro 14420
intro 14421
mp 934 2272 14422
intro 14423
dne 14424
mp 343 14419 14425
intro 14426
mp 935 2272 2272
intro 14428
intro 14429
mp 937 2272 14430
intro 14431
dne 14432
mp 935 14427 14433
intro 14434
mp 937 2272 14304
intro 14436
dne 14437
mp 301 14435 14438
intro 14439
mp 938 14440 2272
mp 14329 2272 14441
intro 14442
gen 14443
mp 940 2272 14444
intro 14445
dne 14446
mp 14328 2272 14447
intro 14448
gen 14449
mp 943 2272 14450
intro 14451
dne 14452
intro 14453
gen 14454
mp 947 14327 14455
intro 14456
imp 971 89
all 14458
imp 14459 89
imp 919 14460
all 14461
imp 944 89
all 14463
imp 14464 89
ind 919
spec 14463 51 2272
mp 355 14467 2272
intro 14468
mp 14465 14466 14469
imp 13575 89
all 14471
imp 14472 89
spec 14471 58 2272
s 4875
+ 14475 1
= 14476 13526
imp 14477 89
all 14478
imp 14479 89
+ 13531 4875
= 17 14481
imp 14482 89
all 14483
imp 14484 89
imp 14485 89
imp 14480 14486
imp 14487 89
imp 14488 89
imp 13524 14489
imp 14490 89
imp 14491 89
imp 301 14492
imp 14493 89
imp 14494 89
all 14495
imp 14496 89
imp 14497 89
all 14498
imp 14499 89
imp 1005 14500
spec 915 5 2272
spec 14501 1 14502
mp 874 14503 2272
mp 913 14474 14504
intro 14505
mp 14473 2272 14506
intro 14507
gen 14508
mp 918 2272 14509
intro 14510
dne 14511
intro 14512
gen 14513
mp 14462 14470 14514
mp 920 14457 14515
intro 14516
* 665 127
s 14518
+ 14519 1
= 14520 13526
imp 14521 89
all 14522
imp 14523 89
+ 13531 14518
= 17 14525
imp 14526 89
all 14527
imp 14528 89
imp 14529 89
imp 14524 14530
imp 14531 89
imp 14532 89
imp 13524 14533
imp 14534 89
imp 14535 89
imp 301 14536
imp 14537 89
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
all 14542
imp 14543 89
* 875 479
s 14545
+ 14546 1
= 14547 13636
imp 14548 89
all 14549
imp 14550 89
+ 13641 14545
= 17 14552
imp 14553 89
all 14554
imp 14555 89
imp 14556 89
imp 14551 14557
imp 14558 89
imp 14559 89
imp 13634 14560
imp 14561 89
imp 14562 89
imp 301 14563
imp 14564 89
imp 14565 89
all 14566
imp 14567 89
imp 14568 89
all 14569
imp 14570 89
= 7 488
imp 14572 89
all 14573
imp 14574 89
* 1 488
+ 14576 5
= 619 14577
imp 14578 89
all 14579
imp 14580 89
imp 14581 89
imp 14575 14582
imp 14583 89
imp 14584 320
imp 13631 14585
all 14586
all 14587
imp 14588 89
imp 14559 14589
imp 14590 89
imp 14591 89
all 14592
imp 14593 89
imp 14594 89
all 14595
imp 635 320
imp 13706 14597
all 14598
all 14599
imp 14600 89
imp 13724 14601
imp 14602 89
imp 14603 89
all 14604
imp 14605 89
imp 14606 89
all 14607
imp 14608 89
* 413 17
= 825 794
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
imp 791 14615
imp 14616 89
imp 14617 320
imp 785 14618
all 14619
all 14620
imp 14621 89
imp 781 14622
imp 14623 89
imp 14624 89
all 14625
imp 14626 89
imp 14627 89
all 14628
imp 14629 89
all 14630
all 14631
spec 817 5 2272
spec 14632 1 14633
spec 815 413 14634
spec 14609 14610 14635
* 1049 619
s 14637
+ 14638 1
= 14639 13711
imp 14640 89
all 14641
imp 14642 89
+ 13716 14637
= 17 14644
imp 14645 89
all 14646
imp 14647 89
imp 14648 89
imp 14643 14649
imp 14650 89
imp 14651 89
imp 13709 14652
imp 14653 89
imp 14654 89
imp 301 14655
imp 14656 89
imp 14657 89
all 14658
imp 14659 89
imp 14660 89
all 14661
imp 14662 89
* 1249 626
s 14664
+ 14665 1
= 14666 8028
imp 14667 89
all 14668
imp 14669 89
+ 8033 14664
= 17 14671
imp 14672 89
all 14673
imp 14674 89
imp 14675 89
imp 14670 14676
imp 14677 89
imp 14678 89
imp 8023 14679
imp 14680 89
imp 14681 89
imp 301 14682
imp 14683 89
imp 14684 89
all 14685
imp 14686 89
imp 14687 89
all 14688
imp 14689 89
= 112 294
imp 14691 89
all 14692
imp 14693 89
imp 14694 89
imp 292 14695
imp 14696 89
= 479 332
imp 14698 89
all 14699
imp 14700 89
imp 14701 89
imp 330 14702
imp 14703 89
imp 13913 14704
imp 13706 14705
all 14706
all 14707
= 112 14644
imp 14709 89
all 14710
imp 14711 89
imp 14712 89
imp 14643 14713
imp 14714 89
imp 14715 89
imp 14708 14716
imp 14717 89
imp 14718 89
imp 14697 14719
imp 14720 89
imp 14721 89
all 14722
imp 14723 89
spec 14688 5 2272
spec 14722 1 2272
= 286 14356
imp 14727 89
all 14728
imp 14729 89
+ 14361 51
= 127 14731
imp 14732 89
all 14733
imp 14734 89
imp 14735 89
imp 14730 14736
imp 14737 89
= 262 1049
imp 14739 89
all 14740
imp 14741 89
s 3495
= 7 14743
imp 14744 89
all 14745
imp 14746 89
* 1 14743
+ 14748 5
= 479 14749
imp 14750 89
all 14751
imp 14752 89
imp 14753 89
imp 14747 14754
imp 14755 89
imp 14756 14353
imp 14742 14757
spec 14587 0 2272
spec 14758 51 14759
spec 283 479 2272
mp 2352 14760 14761
mp 14738 14762 2272
mp 301 2272 14763
= 5 626
imp 14765 89
* 324 479
s 14767
= 323 14768
imp 14769 89
all 14770
imp 14771 89
* 1 14768
+ 14773 321
= 619 14774
imp 14775 89
all 14776
imp 14777 89
imp 14778 89
imp 14772 14779
imp 14780 89
+ 324 1
= 14782 1249
imp 14783 89
all 14784
imp 14785 89
+ 14030 1
= 14787 1214
imp 14788 89
all 14789
imp 14790 89
* 14030 619
s 14792
= 7 14793
imp 14794 89
all 14795
imp 14796 89
* 1 14793
+ 14798 5
= 626 14799
imp 14800 89
all 14801
imp 14802 89
imp 14803 89
imp 14797 14804
imp 14805 89
* 14030 127
s 14807
= 7 14808
imp 14809 89
all 14810
imp 14811 89
* 1 14808
+ 14813 5
= 479 14814
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
imp 14812 14819
imp 14820 89
imp 14806 14821
imp 14791 14822
imp 801 14584
imp 8020 14824
all 14825
spec 14826 6 2272
spec 14823 58 14827
= 14787 6
imp 14829 89
all 14830
imp 14831 89
imp 2279 14832
spec 175 6 2272
spec 14833 626 14834
mp 1143 14835 2272
mp 14786 14828 14836
* 413 619
s 14838
= 7 14839
imp 14840 89
all 14841
imp 14842 89
* 1 14839
+ 14844 5
= 626 14845
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
imp 14843 14850
imp 14851 89
= 14029 14793
imp 14853 89
all 14854
imp 14855 89
+ 14798 1533
= 626 14857
imp 14858 89
all 14859
imp 14860 89
imp 14861 89
imp 14856 14862
imp 14863 89
imp 14852 14864
imp 3977 14865
* 324 626
s 14867
= 323 14868
imp 14869 89
all 14870
imp 14871 89
* 1 14868
+ 14873 321
= 792 14874
imp 14875 89
all 14876
imp 14877 89
imp 14878 89
imp 14872 14879
imp 14880 89
imp 801 14881
imp 1245 14882
all 14883
spec 14884 5 2272
spec 14866 1 14885
mp 1143 14886 2272
all 14826
imp 1477 835
all 14889
all 14890
= 767 1214
imp 14892 89
all 14893
imp 14894 89
imp 726 14852
imp 14895 14896
imp 14891 14897
* 168 825
s 14899
= 7 14900
imp 14901 89
all 14902
imp 14903 89
* 1 14900
+ 14905 5
= 1063 14906
imp 14907 89
all 14908
imp 14909 89
imp 14910 89
imp 14904 14911
imp 14912 89
imp 14913 801
imp 1441 14914
all 14915
all 14916
imp 14584 801
imp 8020 14918
imp 14917 14919
all 14920
* 168 1063
s 14922
= 7 14923
imp 14924 89
all 14925
imp 14926 89
* 1 14923
+ 14928 5
= 1206 14929
imp 14930 89
all 14931
imp 14932 89
imp 14933 89
imp 14927 14934
imp 14935 89
imp 14936 834
imp 618 14937
all 14938
all 14939
imp 635 834
imp 842 14941
imp 14940 14942
all 14943
all 14944
* 168 1206
s 14946
= 7 14947
imp 14948 89
all 14949
imp 14950 89
* 1 14947
+ 14952 5
= 1111 14953
imp 14954 89
all 14955
imp 14956 89
imp 14957 89
imp 14951 14958
imp 14959 89
= 1063 628
imp 14961 89
all 14962
imp 14963 89
imp 14964 89
imp 625 14965
imp 14966 89
imp 14960 14967
imp 618 14968
all 14969
all 14970
= 792 745
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
imp 743 14976
imp 14977 89
imp 14978 14913
imp 842 14979
imp 14971 14980
all 14981
all 14982
all 14983
* 168 1111
s 14985
= 7 14986
imp 14987 89
all 14988
imp 14989 89
* 1 14986
+ 14991 5
= 1074 14992
imp 14993 89
all 14994
imp 14995 89
imp 14996 89
imp 14990 14997
imp 14998 89
imp 14999 635
imp 618 15000
all 15001
all 15002
imp 849 14936
imp 842 15004
imp 15003 15005
all 15006
all 15007
all 15008
all 15009
= 1103 827
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
imp 824 15015
imp 15016 89
imp 15017 635
imp 618 15018
all 15019
all 15020
= 1111 628
imp 15022 89
all 15023
imp 15024 89
imp 15025 89
imp 625 15026
imp 15027 89
imp 849 15028
imp 842 15029
imp 15021 15030
all 15031
all 15032
all 15033
all 15034
all 15035
spec 858 479 2272
spec 15036 127 15037
spec 15010 112 15038
spec 14984 17 15039
spec 14945 1049 15040
spec 14921 5 15041
spec 14898 1 15042
mp 14888 15043 2272
mp 13631 15044 2272
mp 320 15045 2272
mp 14584 14887 15046
mp 14781 14837 15047
intro 15048
= 25 792
imp 15050 89
all 15051
imp 15052 89
imp 2187 2279
imp 121 15054
spec 210 5 2272
spec 15055 626 15056
= 767 6
imp 15058 89
all 15059
imp 15060 89
imp 15061 121
spec 382 5 2272
spec 15062 626 15063
mp 13631 15064 2272
mp 15053 15057 15065
mp 14766 15066 2272
mp 1143 15049 15067
mp 339 2272 15068
intro 15069
* 6 17
s 15071
+ 15072 1
s 6
* 15074 127
s 15075
= 15073 15076
imp 15077 89
all 15078
imp 15079 89
* 1 15076
+ 15081 15071
= 479 15082
imp 15083 89
all 15084
imp 15085 89
imp 15086 89
imp 15080 15087
imp 15088 89
subst 2146 5 626 2272 4433
+ 1216 1
* 1481 127
s 15092
= 15091 15093
imp 15094 89
all 15095
imp 15096 89
* 1 15093
+ 15098 1215
= 479 15099
imp 15100 89
all 15101
imp 15102 89
imp 15103 89
imp 15097 15104
imp 15105 89
= 7 8025
imp 15107 89
all 15108
imp 15109 89
* 1 8025
+ 15111 5
= 127 15112
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
imp 15110 15117
imp 15118 89
= 1050 8025
imp 15120 89
all 15121
imp 15122 89
+ 15111 626
= 127 15124
imp 15125 89
all 15126
imp 15127 89
imp 15128 89
imp 15123 15129
imp 15130 89
= 2655 8055
imp 15132 89
all 15133
imp 15134 89
* 1 8055
+ 15136 792
= 479 15137
imp 15138 89
all 15139
imp 15140 89
imp 15141 89
imp 15135 15142
imp 15143 89
= 7 8055
imp 15145 89
all 15146
imp 15147 89
+ 15136 5
= 479 15149
imp 15150 89
all 15151
imp 15152 89
imp 15153 89
imp 15148 15154
imp 15155 89
imp 15156 4283
imp 15144 15157
= 169 8082
imp 15159 89
all 15160
imp 15161 89
* 1 8082
+ 15163 17
= 619 15164
imp 15165 89
all 15166
imp 15167 89
imp 15168 89
imp 15162 15169
imp 15170 89
= 7 8082
imp 15172 89
all 15173
imp 15174 89
+ 15163 5
= 619 15176
imp 15177 89
all 15178
imp 15179 89
imp 15180 89
imp 15175 15181
imp 15182 89
imp 15183 104
imp 15171 15184
all 15185
= 169 14839
imp 15187 89
all 15188
imp 15189 89
+ 14844 17
= 626 15191
imp 15192 89
all 15193
imp 15194 89
imp 15195 89
imp 15190 15196
imp 15197 89
imp 14852 104
imp 15198 15199
all 15200
all 15201
= 792 569
imp 15203 89
all 15204
imp 15205 89
imp 15206 89
imp 567 15207
imp 15208 89
= 792 719
imp 15210 89
all 15211
imp 15212 89
imp 15213 89
imp 718 15214
imp 15215 89
imp 15216 104
imp 15209 15217
all 15218
all 15219
all 15220
spec 732 112 2272
spec 15221 17 15222
spec 15202 626 15223
spec 15186 619 15224
spec 15158 1 15225
* 1249 479
s 15227
= 1050 15228
imp 15229 89
all 15230
imp 15231 89
* 1 15228
+ 15233 626
= 619 15234
imp 15235 89
all 15236
imp 15237 89
imp 15238 89
imp 15232 15239
imp 15240 89
= 2655 1249
imp 15242 89
all 15243
imp 15244 89
= 2838 1214
imp 15246 89
all 15247
imp 15248 89
* 1214 619
s 15250
= 7 15251
imp 15252 89
all 15253
imp 15254 89
* 1 15251
+ 15256 5
= 626 15257
imp 15258 89
all 15259
imp 15260 89
imp 15261 89
imp 15255 15262
imp 15263 89
imp 15264 15156
imp 15249 15265
spec 14826 626 2272
spec 15266 619 15267
spec 92 1049 2272
mp 15245 15268 15269
mp 15241 15270 2272
mp 15131 15226 15271
= 169 532
imp 15273 89
all 15274
imp 15275 89
* 1 532
+ 15277 17
= 479 15278
imp 15279 89
all 15280
imp 15281 89
imp 15282 89
imp 15276 15283
imp 15284 89
subst 15285 5 626 2272 2272
mp 15119 15272 15286
subst 15106 619 1 15287 2272
subst 15089 626 5 15090 15288
mp 339 2272 15289
intro 15290
mp 14766 15070 15291
intro 15292
dne 15293
intro 15294
intro 15295
gen 15296
gen 15297
mp 13634 2272 15298
mp 14559 15299 2272
intro 15300
mp 14562 14764 15301
intro 15302
mp 14565 14726 15303
intro 15304
mp 14724 14725 15305
intro 15306
intro 15307
mp 14588 2272 2272
intro 15309
intro 15310
mp 14590 2272 15311
intro 15312
dne 15313
mp 14588 15308 15314
intro 15315
mp 14559 2272 2272
intro 15317
intro 15318
mp 14590 2272 15319
intro 15320
dne 15321
mp 14559 15316 15322
intro 15323
mp 14591 15324 2272
mp 14690 2272 15325
intro 15326
gen 15327
mp 14593 2272 15328
intro 15329
dne 15330
mp 14663 2272 15331
intro 15332
gen 15333
mp 14596 14636 15334
intro 15335
dne 15336
intro 15337
mp 781 2272 2272
intro 15339
intro 15340
mp 864 2272 15341
intro 15342
dne 15343
mp 781 15338 15344
intro 15345
mp 862 2272 2272
intro 15347
intro 15348
mp 864 2272 15349
intro 15350
dne 15351
mp 862 15346 15352
intro 15353
mp 865 2272 2272
intro 15355
intro 15356
mp 867 2272 15357
intro 15358
dne 15359
mp 865 15354 15360
intro 15361
mp 867 2272 14304
intro 15363
dne 15364
mp 301 15362 15365
intro 15366
mp 868 15367 2272
mp 14571 2272 15368
intro 15369
gen 15370
mp 870 2272 15371
intro 15372
dne 15373
mp 14544 2272 15374
intro 15375
gen 15376
mp 873 2272 15377
intro 15378
dne 15379
intro 15380
gen 15381
gen 15382
mp 916 14517 15383
intro 15384
* 413 626
s 15386
= 7 15387
imp 15388 89
all 15389
imp 15390 89
* 1 15387
+ 15392 5
= 792 15393
imp 15394 89
all 15395
imp 15396 89
imp 15397 89
imp 15391 15398
imp 15399 89
imp 15400 89
all 15401
imp 834 89
all 15403
imp 15404 89
= 1063 313
imp 15406 89
all 15407
imp 15408 89
imp 15409 89
imp 311 15410
imp 15411 89
imp 15412 89
all 15413
imp 15414 89
all 15415
spec 450 619 2272
spec 15416 479 15417
spec 15405 5 15418
= 169 15387
imp 15420 89
all 15421
imp 15422 89
+ 15392 17
= 792 15424
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
imp 15423 15429
imp 15430 89
* 256 792
s 15432
= 7 15433
imp 15434 89
all 15435
imp 15436 89
* 1 15433
+ 15438 5
= 825 15439
imp 15440 89
all 15441
imp 15442 89
imp 15443 89
imp 15437 15444
imp 15445 89
* 256 619
s 15447
= 169 15448
imp 15449 89
all 15450
imp 15451 89
* 1 15448
+ 15453 17
= 626 15454
imp 15455 89
all 15456
imp 15457 89
imp 15458 89
imp 15452 15459
imp 15460 89
= 7 15448
imp 15462 89
all 15463
imp 15464 89
+ 15453 5
= 626 15466
imp 15467 89
all 15468
imp 15469 89
imp 15470 89
imp 15465 15471
imp 15472 89
imp 15473 104
imp 15461 15474
* 665 626
s 15476
= 169 15477
imp 15478 89
all 15479
imp 15480 89
* 1 15477
+ 15482 17
= 792 15483
imp 15484 89
all 15485
imp 15486 89
imp 15487 89
imp 15481 15488
imp 15489 89
= 7 15477
imp 15491 89
all 15492
imp 15493 89
+ 15482 5
= 792 15495
imp 15496 89
all 15497
imp 15498 89
imp 15499 89
imp 15494 15500
imp 15501 89
imp 15502 104
imp 15490 15503
all 15504
* 413 792
s 15506
= 169 15507
imp 15508 89
all 15509
imp 15510 89
* 1 15507
+ 15512 17
= 825 15513
imp 15514 89
all 15515
imp 15516 89
imp 15517 89
imp 15511 15518
imp 15519 89
= 7 15507
imp 15521 89
all 15522
imp 15523 89
+ 15512 5
= 825 15525
imp 15526 89
all 15527
imp 15528 89
imp 15529 89
imp 15524 15530
imp 15531 89
imp 15532 104
imp 15520 15533
all 15534
all 15535
= 1063 569
imp 15537 89
all 15538
imp 15539 89
imp 15540 89
imp 567 15541
imp 15542 89
= 1063 719
imp 15544 89
all 15545
imp 15546 89
imp 15547 89
imp 718 15548
imp 15549 89
imp 15550 104
imp 15543 15551
all 15552
all 15553
all 15554
spec 732 479 2272
spec 15555 127 15556
spec 15536 17 15557
spec 15505 1 15558
spec 15475 5 15559
imp 15446 15473
imp 1657 15561
imp 785 14914
all 15563
spec 15564 17 2272
spec 15562 1 15565
mp 1982 15566 2272
mp 15400 15567 2272
mp 14028 15560 15568
mp 14197 15569 2272
subst 15446 1 5 15570 2272
mp 15431 2272 15571
intro 15572
gen 15573
mp 15402 15419 15574
intro 15575
dne 15576
intro 15577
intro 15578
intro 15579
gen 15580
gen 15581
gen 15582
gen 15583
gen 15584
gen 15585
gen 15586
mp 859 15385 15587
intro 15588
imp 478 398
imp 359 15590
all 15591
+ 479 17
+ 15593 1
= 15594 5
imp 15595 89
all 15596
imp 15597 89
imp 15598 89
imp 15592 15599
imp 15600 89
imp 15601 89
imp 359 15602
imp 15603 89
imp 15604 89
all 15605
+ 1335 1
= 15607 5
imp 15608 89
all 15609
imp 15610 89
imp 15611 89
imp 401 15612
imp 15613 89
imp 15614 89
imp 359 15615
imp 15616 89
imp 15617 89
all 15618
imp 15619 89
spec 411 113 2272
spec 15620 5 15621
imp 834 320
imp 975 15623
all 15624
all 15625
imp 15626 89
imp 1031 15627
imp 15628 89
imp 15629 89
all 15630
imp 15631 89
imp 15632 89
all 15633
imp 15634 89
imp 801 752
imp 785 15636
all 15637
all 15638
imp 15639 89
all 15640
imp 5602 398
imp 359 15642
all 15643
imp 834 752
imp 975 15645
all 15646
all 15647
imp 15648 89
all 15649
imp 15650 89
imp 3264 15651
imp 15644 15652
imp 359 15653
imp 14913 752
imp 618 15655
all 15656
all 15657
imp 15658 89
all 15659
imp 15660 89
imp 3270 15661
imp 401 15662
imp 359 15663
all 15664
= 1206 628
imp 15666 89
all 15667
imp 15668 89
imp 15669 89
imp 625 15670
imp 15671 89
imp 15672 752
imp 618 15673
all 15674
all 15675
imp 15676 89
all 15677
imp 15678 89
imp 14075 15679
imp 401 15680
imp 359 15681
all 15682
all 15683
spec 765 127 2272
spec 15684 112 15685
spec 15665 17 15686
spec 15654 1 15687
mp 359 15688 2272
mp 15592 15689 2272
= 2094 15593
imp 15691 89
all 15692
imp 15693 89
= 1057 1335
imp 15695 89
all 15696
imp 15697 89
imp 15611 3264
imp 15698 15699
spec 3273 4658 3275
spec 15700 1 15701
= 4658 4658
spec 15692 5 2272
refl 4658
law 15705
mp 15703 15704 15706
intro 15707
mp 15694 15702 15708
mp 15598 15709 2272
mp 5537 15690 15710
imp 14913 320
imp 1143 15712
all 15713
all 15714
imp 15715 89
imp 6424 15716
imp 15717 89
imp 15718 89
all 15719
imp 15720 89
imp 15721 89
all 15722
imp 15723 89
= 257 14475
imp 15725 89
all 15726
imp 15727 89
* 1 14475
+ 15729 127
= 5 15730
imp 15731 89
all 15732
imp 15733 89
imp 15734 89
imp 15728 15735
imp 15736 89
= 127 14577
imp 15738 89
all 15739
imp 15740 89
imp 15741 89
imp 14575 15742
imp 15743 89
= 112 14577
imp 15745 89
all 15746
imp 15747 89
imp 15748 89
imp 14575 15749
imp 15750 89
imp 15744 15751
imp 975 15752
all 15753
all 15754
imp 15755 89
imp 15737 15756
imp 15757 89
imp 15758 89
all 15759
imp 5602 523
imp 359 15761
all 15762
imp 4168 604
imp 359 15764
all 15765
s 11763
= 169 15767
imp 15768 89
all 15769
imp 15770 89
* 1 15767
+ 15772 17
= 5 15773
imp 15774 89
all 15775
imp 15776 89
imp 15777 89
imp 15771 15778
imp 15779 89
= 479 628
imp 15781 89
all 15782
imp 15783 89
imp 15784 89
imp 625 15785
imp 15786 89
imp 15787 642
imp 1143 15788
all 15789
all 15790
imp 15791 89
imp 15780 15792
imp 15793 89
imp 15794 89
all 15795
imp 15796 89
imp 394 15797
imp 15766 15798
imp 600 15799
imp 394 483
imp 359 15801
all 15802
= 5 14190
imp 15804 89
all 15805
imp 15806 89
imp 15807 89
imp 14189 15808
imp 15809 89
= 619 794
imp 15811 89
all 15812
imp 15813 89
imp 15814 89
imp 791 15815
imp 15816 89
= 112 794
imp 15818 89
all 15819
imp 15820 89
imp 15821 89
imp 791 15822
imp 15823 89
imp 15817 15824
imp 618 15825
all 15826
all 15827
imp 15828 89
imp 15810 15829
imp 15830 89
imp 15831 89
all 15832
imp 15833 89
imp 478 15834
imp 15803 15835
imp 474 15836
all 15837
spec 658 1 2272
spec 657 5 15839
spec 15838 112 15840
spec 15800 17 15841
mp 266 15842 2272
mp 15763 15843 2272
= 15607 17
imp 15845 89
all 15846
imp 15847 89
= 113 1335
imp 15849 89
all 15850
imp 15851 89
= 128 5207
imp 15853 89
all 15854
imp 15855 89
+ 5207 1
= 15857 5
imp 15858 89
all 15859
imp 15860 89
imp 15861 737
imp 15856 15862
= 2094 17
imp 15864 89
all 15865
imp 15866 89
imp 108 5537
imp 15867 15868
all 15869
spec 125 17 2272
spec 15870 15593 15871
spec 15863 5 15872
+ 17 479
= 15874 15593
spec 15850 479 2272
spec 5433 479 5434
mp 15875 15876 15877
intro 15878
mp 15852 15873 15879
mp 15848 15880 2272
mp 117 15844 15881
= 2353 1833
imp 15883 89
all 15884
imp 15885 89
+ 1838 619
= 17 15887
imp 15888 89
all 15889
imp 15890 89
imp 15891 89
imp 15886 15892
imp 15893 89
imp 14936 320
imp 1828 15895
all 15896
all 15897
imp 15898 89
imp 15894 15899
imp 15900 89
imp 15901 89
all 15902
imp 15903 89
imp 15904 89
all 15905
imp 15906 89
spec 15905 1 2272
imp 834 15751
imp 975 15909
all 15910
all 15911
imp 15912 89
imp 15737 15913
imp 15914 89
spec 15719 17 2272
mp 15737 2272 2272
= 479 14845
imp 15918 89
all 15919
imp 15920 89
imp 15921 89
imp 14843 15922
imp 15923 89
= 127 14845
imp 15925 89
all 15926
imp 15927 89
imp 15928 89
imp 14843 15929
imp 15930 89
imp 15924 15931
imp 3950 15932
= 479 794
imp 15934 89
all 15935
imp 15936 89
imp 15937 89
imp 791 15938
imp 15939 89
imp 15817 15940
imp 1828 15941
all 15942
spec 15943 5 2272
spec 15933 1 15944
mp 975 15945 2272
* 413 825
s 15947
= 7 15948
imp 15949 89
all 15950
imp 15951 89
* 1 15948
+ 15953 5
= 1063 15954
imp 15955 89
all 15956
imp 15957 89
imp 15958 89
imp 15952 15959
imp 15960 89
imp 15961 15924
imp 3950 15962
imp 14936 15817
imp 1828 15964
all 15965
spec 15966 5 2272
spec 15963 1 15967
mp 975 15968 2272
mp 834 15969 2272
mp 15744 15946 15970
intro 15971
intro 15972
gen 15973
gen 15974
mp 15912 15917 15975
intro 15976
mp 15915 15916 15977
intro 15978
mp 15721 15908 15979
intro 15980
intro 15981
mp 15755 2272 2272
intro 15983
intro 15984
mp 15757 2272 15985
intro 15986
dne 15987
mp 15755 15982 15988
intro 15989
intro 15917
intro 15991
mp 15757 2272 15992
intro 15993
dne 15994
mp 15737 15990 15995
intro 15996
mp 15758 15997 2272
mp 15907 2272 15998
intro 15999
gen 16000
mp 15760 15882 16001
intro 16002
dne 16003
mp 15724 2272 16004
intro 16005
gen 16006
mp 15641 15711 16007
intro 16008
dne 16009
intro 16010
mp 15598 2272 2272
intro 16012
intro 16013
mp 15600 2272 16014
intro 16015
dne 16016
mp 15598 16011 16017
intro 16018
mp 15592 2272 2272
intro 16020
intro 16021
mp 15600 2272 16022
intro 16023
dne 16024
mp 15592 16019 16025
intro 16026
mp 15601 2272 2272
intro 16028
intro 16029
mp 15603 2272 16030
intro 16031
dne 16032
mp 15601 16027 16033
intro 16034
mp 359 2272 2272
intro 16036
intro 16037
mp 15603 2272 16038
intro 16039
dne 16040
mp 359 16035 16041
intro 16042
mp 15604 16043 2272
mp 15635 2272 16044
intro 16045
gen 16046
mp 15606 15622 16047
intro 16048
dne 16049
gen 16050
gen 16051
gen 16052
gen 16053
mp 818 15589 16054
intro 16055
imp 801 15751
imp 3871 16057
all 16058
all 16059
imp 16060 89
all 16061
imp 16062 89
imp 394 16063
all 16064
spec 16064 5 2272
spec 92 5 2272
mp 6374 16066 16067
intro 16068
= 169 256
imp 16070 89
all 16071
imp 16072 89
imp 16073 16057
all 16074
all 16075
imp 16076 89
all 16077
imp 16078 89
imp 530 16079
imp 16064 16080
all 16081
= 2 17
imp 16083 89
all 16084
imp 16085 89
imp 305 753
all 16087
all 16088
imp 16089 89
all 16090
imp 16091 89
imp 16086 16092
ind 16064
= 0 313
imp 16095 89
all 16096
imp 16097 89
imp 16098 89
imp 311 16099
imp 16100 89
imp 14584 16101
imp 305 16102
all 16103
all 16104
spec 16090 0 2272
= 767 0
imp 16107 89
all 16108
imp 16109 89
imp 97 2279
imp 16110 16111
spec 6352 0 6353
spec 16112 5 16113
mp 305 16114 2272
spec 97 5 2272
mp 16086 16115 16116
mp 6342 6343 16117
intro 16118
dne 16119
intro 16120
intro 16121
gen 16122
gen 16123
mp 16105 16106 16124
intro 16125
intro 16126
mp 16093 16094 16127
mp 394 2272 2272
= 169 665
imp 16130 89
all 16131
imp 16132 89
imp 834 642
imp 16133 16134
all 16135
all 16136
imp 16137 89
all 16138
imp 16139 89
imp 14852 89
all 16141
imp 801 89
all 16143
imp 16144 89
= 825 313
imp 16146 89
all 16147
imp 16148 89
imp 16149 89
imp 311 16150
imp 16151 89
imp 16152 89
all 16153
imp 16154 89
all 16155
spec 450 479 2272
spec 16156 127 16157
spec 16145 5 16158
imp 14913 15824
imp 879 16160
all 16161
all 16162
imp 16163 89
all 16164
imp 16165 89
* 256 479
s 16167
= 169 16168
imp 16169 89
all 16170
imp 16171 89
* 1 16168
+ 16173 17
= 5 16174
imp 16175 89
all 16176
imp 16177 89
imp 16178 89
imp 16172 16179
imp 16180 89
imp 15940 15824
imp 785 16182
all 16183
all 16184
imp 16185 89
imp 16181 16186
imp 16187 89
imp 16188 89
all 16189
= 59 619
imp 16191 89
all 16192
imp 16193 89
imp 5602 16194
imp 359 16195
all 16196
* 665 619
s 16198
= 169 16199
imp 16200 89
all 16201
imp 16202 89
* 1 16199
+ 16204 17
= 5 16205
imp 16206 89
all 16207
imp 16208 89
imp 16209 89
imp 16203 16210
imp 16211 89
= 619 827
imp 16213 89
all 16214
imp 16215 89
imp 16216 89
imp 824 16217
imp 16218 89
= 112 827
imp 16220 89
all 16221
imp 16222 89
imp 16223 89
imp 824 16224
imp 16225 89
imp 16219 16226
imp 975 16227
all 16228
all 16229
imp 16230 89
imp 16212 16231
imp 16232 89
imp 16233 89
all 16234
imp 16235 89
imp 5602 16236
imp 16197 16237
imp 3690 16238
= 262 619
imp 16240 89
all 16241
imp 16242 89
= 59 626
imp 16244 89
all 16245
imp 16246 89
imp 394 16247
imp 359 16248
all 16249
= 5 15424
imp 16251 89
all 16252
imp 16253 89
imp 16254 89
imp 15423 16255
imp 16256 89
= 626 14906
imp 16258 89
all 16259
imp 16260 89
imp 16261 89
imp 14904 16262
imp 16263 89
= 112 14906
imp 16265 89
all 16266
imp 16267 89
imp 16268 89
imp 14904 16269
imp 16270 89
imp 16264 16271
imp 618 16272
all 16273
all 16274
imp 16275 89
imp 16257 16276
imp 16277 89
imp 16278 89
all 16279
imp 16280 89
imp 4168 16281
imp 16250 16282
imp 16243 16283
all 16284
= 792 628
imp 16286 89
all 16287
imp 16288 89
imp 16289 89
imp 625 16290
imp 16291 89
imp 16292 642
imp 618 16293
all 16294
all 16295
imp 16296 89
imp 614 16297
imp 16298 89
imp 16299 89
all 16300
imp 16301 89
imp 394 16302
imp 607 16303
imp 600 16304
all 16305
all 16306
spec 658 5 2272
spec 16307 112 16308
spec 16285 17 16309
spec 16239 1 16310
mp 474 16311 2272
= 8 626
imp 16313 89
all 16314
imp 16315 89
imp 16316 16194
imp 359 16317
spec 16318 1 2272
mp 359 16319 2272
= 128 619
imp 16321 89
all 16322
imp 16323 89
= 25 479
imp 16325 89
all 16326
imp 16327 89
imp 5537 108
imp 16328 16329
spec 125 1 2272
spec 124 112 16331
spec 16330 479 16332
mp 478 16333 2272
mp 16324 16334 2272
mp 4168 16320 16335
intro 16336
intro 16337
gen 16338
mp 486 16312 16339
= 2260 127
imp 16341 89
all 16342
imp 16343 89
imp 14075 108
imp 15053 16345
spec 124 619 16331
spec 16346 112 16347
* 256 626
s 16349
= 7 16350
imp 16351 89
all 16352
imp 16353 89
* 1 16350
+ 16355 5
= 792 16356
imp 16357 89
all 16358
imp 16359 89
imp 16360 89
imp 16354 16361
imp 16362 89
= 8 792
imp 16364 89
all 16365
imp 16366 89
imp 16363 16367
= 8 825
imp 16369 89
all 16370
imp 16371 89
imp 834 16372
all 16373
= 8 1063
imp 16375 89
all 16376
imp 16377 89
imp 15412 16378
all 16379
all 16380
spec 663 619 2272
spec 16381 479 16382
spec 16374 17 16383
spec 16368 1 16384
mp 14852 16385 2272
mp 16316 16348 16386
mp 16344 16387 2272
mp 478 16340 16388
imp 14936 16226
imp 13521 16390
all 16391
all 16392
imp 16393 89
all 16394
imp 16395 89
spec 16394 1 2272
= 5 479
imp 16398 89
= 767 626
imp 16400 89
all 16401
imp 16402 89
= 619 15525
imp 16404 89
all 16405
imp 16406 89
imp 16407 89
imp 15524 16408
imp 16409 89
= 127 15525
imp 16411 89
all 16412
imp 16413 89
imp 16414 89
imp 15524 16415
imp 16416 89
imp 16410 16417
imp 16403 16418
= 479 14906
imp 16420 89
all 16421
imp 16422 89
imp 16423 89
imp 14904 16424
imp 16425 89
imp 16264 16426
imp 1143 16427
all 16428
spec 16429 5 2272
spec 16419 1 16430
mp 785 16431 2272
* 413 1063
s 16433
= 7 16434
imp 16435 89
all 16436
imp 16437 89
* 1 16434
+ 16439 5
= 1206 16440
imp 16441 89
all 16442
imp 16443 89
imp 16444 89
imp 16438 16445
imp 16446 89
imp 16447 16410
imp 16403 16448
imp 14960 16264
imp 1143 16450
all 16451
spec 16452 5 2272
spec 16449 1 16453
mp 785 16454 2272
mp 14913 16455 2272
mp 15940 16432 16456
intro 16457
spec 15055 479 15056
spec 15062 479 15063
mp 879 16460 2272
mp 6144 16459 16461
mp 16399 16462 2272
mp 785 16458 16463
mp 15824 2272 16464
intro 16465
* 6 792
s 16467
= 169 16468
imp 16469 89
all 16470
imp 16471 89
* 1 16468
+ 16473 17
= 127 16474
imp 16475 89
all 16476
imp 16477 89
imp 16478 89
imp 16472 16479
imp 16480 89
subst 2146 5 479 2272 4433
* 875 825
s 16483
= 7 16484
imp 16485 89
all 16486
imp 16487 89
* 1 16484
+ 16489 5
= 1063 16490
imp 16491 89
all 16492
imp 16493 89
imp 16494 89
imp 16488 16495
imp 16496 89
* 1049 792
s 16498
= 7 16499
imp 16500 89
all 16501
imp 16502 89
* 1 16499
+ 16504 5
= 127 16505
imp 16506 89
all 16507
imp 16508 89
imp 16509 89
imp 16503 16510
imp 16511 89
= 257 16484
imp 16513 89
all 16514
imp 16515 89
+ 16489 127
= 1063 16517
imp 16518 89
all 16519
imp 16520 89
imp 16521 89
imp 16516 16522
imp 16523 89
* 1049 1063
s 16525
= 1073 16526
imp 16527 89
all 16528
imp 16529 89
* 1 16526
+ 16531 479
= 1206 16532
imp 16533 89
all 16534
imp 16535 89
imp 16536 89
imp 16530 16537
imp 16538 89
= 7 16526
imp 16540 89
all 16541
imp 16542 89
+ 16531 5
= 1206 16544
imp 16545 89
all 16546
imp 16547 89
imp 16548 89
imp 16543 16549
imp 16550 89
imp 16551 6819
imp 16539 16552
* 1249 1206
s 16554
= 169 16555
imp 16556 89
all 16557
imp 16558 89
* 1 16555
+ 16560 17
= 1111 16561
imp 16562 89
all 16563
imp 16564 89
imp 16565 89
imp 16559 16566
imp 16567 89
= 7 16555
imp 16569 89
all 16570
imp 16571 89
+ 16560 5
= 1111 16573
imp 16574 89
all 16575
imp 16576 89
imp 16577 89
imp 16572 16578
imp 16579 89
imp 16580 104
imp 16568 16581
all 16582
* 413 1111
s 16584
= 169 16585
imp 16586 89
all 16587
imp 16588 89
* 1 16585
+ 16590 17
= 1074 16591
imp 16592 89
all 16593
imp 16594 89
imp 16595 89
imp 16589 16596
imp 16597 89
= 7 16585
imp 16599 89
all 16600
imp 16601 89
+ 16590 5
= 1074 16603
imp 16604 89
all 16605
imp 16606 89
imp 16607 89
imp 16602 16608
imp 16609 89
imp 16610 104
imp 16598 16611
all 16612
all 16613
= 1103 569
imp 16615 89
all 16616
imp 16617 89
imp 16618 89
imp 567 16619
imp 16620 89
= 1103 719
imp 16622 89
all 16623
imp 16624 89
imp 16625 89
imp 718 16626
imp 16627 89
imp 16628 104
imp 16621 16629
all 16630
all 16631
all 16632
spec 732 825 2272
spec 16633 792 16634
spec 16614 479 16635
spec 16583 112 16636
spec 16553 1 16637
mp 16524 16638 2272
mp 16497 16639 2272
subst 16512 112 1 16640 2272
intro 16641
* 6 1063
s 16643
= 169 16644
imp 16645 89
all 16646
imp 16647 89
* 1 16644
+ 16649 17
= 1206 16650
imp 16651 89
all 16652
imp 16653 89
imp 16654 89
imp 16648 16655
imp 16656 89
subst 3735 479 5 16482 13303
subst 16657 5 479 16658 2272
mp 16497 16642 16659
subst 16481 479 5 16482 16660
mp 15824 2272 16661
intro 16662
mp 16399 16466 16663
intro 16664
dne 16665
intro 16666
intro 16667
gen 16668
gen 16669
mp 16163 16397 16670
intro 16671
intro 16672
mp 16185 2272 2272
intro 16674
intro 16675
mp 16187 2272 16676
intro 16677
dne 16678
mp 16185 16673 16679
intro 16680
mp 16181 2272 2272
intro 16682
intro 16683
mp 16187 2272 16684
intro 16685
dne 16686
mp 16181 16681 16687
intro 16688
mp 16188 16689 2272
mp 16396 2272 16690
intro 16691
gen 16692
mp 16190 16389 16693
intro 16694
dne 16695
mp 16166 2272 16696
intro 16697
gen 16698
mp 16142 16159 16699
intro 16700
dne 16701
mp 16140 2272 16702
intro 16703
gen 16704
mp 16062 16129 16705
intro 16706
dne 16707
intro 16708
= 25 168
imp 16710 89
all 16711
imp 16712 89
imp 186 108
imp 16713 16714
spec 124 193 16331
spec 16715 17 16716
spec 102 1 2272
mp 102 16717 16718
mp 530 16719 2272
mp 394 16709 16720
intro 16721
intro 16722
gen 16723
mp 16082 16128 16724
mp 16065 16069 16725
intro 16726
intro 16727
intro 16728
gen 16729
gen 16730
gen 16731
gen 16732
mp 766 16056 16733
intro 16734
+ 577 5
= 16736 479
imp 16737 89
all 16738
imp 16739 89
imp 16740 89
imp 718 16741
imp 16742 89
+ 577 17
= 16744 479
imp 16745 89
all 16746
imp 16747 89
imp 16748 89
imp 567 16749
imp 16750 89
= 767 16168
imp 16752 89
all 16753
imp 16754 89
* 16168 1
+ 16756 112
= 16757 619
imp 16758 89
all 16759
imp 16760 89
imp 16761 89
imp 16755 16762
imp 16763 89
= 7 16168
imp 16765 89
all 16766
imp 16767 89
+ 16756 5
= 16769 619
imp 16770 89
all 16771
imp 16772 89
imp 16773 89
imp 16768 16774
imp 16775 89
imp 16776 2186
imp 16764 16777
* 16199 1
+ 16779 17
= 16780 626
imp 16781 89
all 16782
imp 16783 89
imp 16784 89
imp 16203 16785
imp 16786 89
= 7 16199
imp 16788 89
all 16789
imp 16790 89
+ 16779 5
= 16792 626
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
imp 16791 16797
imp 16798 89
imp 16799 104
imp 16787 16800
all 16801
= 689 792
imp 16803 89
all 16804
imp 16805 89
imp 16806 89
imp 688 16807
imp 16808 89
= 419 792
imp 16810 89
all 16811
imp 16812 89
imp 16813 89
imp 417 16814
imp 16815 89
imp 16816 104
imp 16809 16817
all 16818
all 16819
spec 708 127 2272
spec 16820 306 16821
spec 16802 5 16822
spec 16778 1 16823
+ 16173 5
= 619 16825
imp 16826 89
all 16827
imp 16828 89
imp 16829 89
imp 16768 16830
imp 16831 89
imp 16832 16776
* 621 1
+ 16834 5
= 16835 626
imp 16836 89
all 16837
imp 16838 89
imp 16839 89
imp 625 16840
imp 16841 89
imp 635 16842
all 16843
= 792 313
imp 16845 89
all 16846
imp 16847 89
imp 16848 89
imp 311 16849
imp 16850 89
= 433 792
imp 16852 89
all 16853
imp 16854 89
imp 16855 89
imp 311 16856
imp 16857 89
imp 16851 16858
all 16859
all 16860
spec 713 127 2272
spec 16861 112 16862
spec 16844 17 16863
spec 16833 5 16864
mp 576 16865 2272
mp 16751 16824 16866
spec 16833 1 16864
mp 726 16868 2272
mp 16743 16867 16869
intro 16870
intro 16871
gen 16872
gen 16873
gen 16874
gen 16875
gen 16876
mp 733 16735 16877
intro 16878
mp 311 2272 2272
intro 16880
intro 16881
mp 319 2272 16882
intro 16883
dne 16884
mp 311 2272 16885
mp 317 2272 2272
intro 16887
intro 16888
mp 319 2272 16889
intro 16890
dne 16891
spec 16746 1 2272
* 535 5
+ 16894 17
= 16895 1
subst 3706 127 313 2272 4286
= 16895 42
= 577 568
spec 66 307 2272
spec 16899 1 16900
refl 433
law 16902
subst 16898 432 312 16901 16903
subst 16896 313 127 16897 16904
mp 434 16893 16905
intro 16906
mp 16748 2272 16907
intro 16908
gen 16909
mp 316 16892 16910
intro 16911
dne 16912
mp 437 16886 16913
intro 16914
intro 16915
gen 16916
gen 16917
gen 16918
gen 16919
mp 714 16879 16920
intro 16921
imp 675 89
all 16923
+ 670 17
= 671 16925
= 3236 4756
imp 16927 6707
spec 4278 17 4279
spec 16928 670 16929
+ 9147 127
= 16931 1
+ 8012 112
+ 9147 112
= 16933 16934
imp 394 2186
imp 121 16936
spec 214 5 2272
spec 16937 1 16938
= 767 665
imp 16940 89
all 16941
imp 16942 89
= 257 875
imp 16944 89
all 16945
imp 16946 89
+ 979 112
= 16948 619
+ 8012 127
= 16950 619
imp 16951 204
imp 16949 16952
imp 16947 16953
= 1073 1049
imp 16955 89
all 16956
imp 16957 89
+ 1147 127
= 16959 626
+ 9517 479
= 16961 626
imp 16962 204
imp 16960 16963
imp 16958 16964
all 16965
= 2353 1249
imp 16967 89
all 16968
imp 16969 89
+ 1832 479
= 16971 792
+ 9379 17
= 16973 792
imp 16974 204
imp 16972 16975
imp 16970 16976
all 16977
all 16978
+ 1250 112
= 16980 825
* 1249 1
+ 16982 17
= 16983 825
imp 16984 204
imp 16981 16985
imp 5782 16986
all 16987
all 16988
all 16989
all 4209
spec 683 479 2272
spec 16991 127 16992
spec 16990 17 16993
spec 16979 112 16994
spec 16966 1 16995
spec 16954 5 16996
mp 16943 16997 2272
mp 675 16998 2272
mp 672 16999 2272
mp 108 16939 17000
= 16931 619
= 16933 619
imp 17003 394
imp 17002 17004
imp 4945 17005
+ 1147 479
= 17007 626
+ 9517 127
= 17009 626
imp 17010 204
imp 17008 17011
imp 5034 17012
all 17013
+ 1832 619
= 17015 792
imp 17016 16975
imp 5679 17017
all 17018
all 17019
spec 16990 112 16993
spec 17020 17 17021
spec 17014 5 17022
spec 17006 1 17023
mp 669 17024 2272
mp 672 17025 2272
mp 675 17026 2272
mp 204 17001 17027
subst 2146 5 1 17028 4433
subst 4440 1 5 17029 4442
refl 16925
law 17031
subst 16935 5 1 17030 17032
= 1 16948
refl 674
law 17035
subst 17034 674 479 2272 17036
subst 3237 674 16925 17033 17037
subst 16932 479 16925 17038 2272
mp 16926 16930 17039
mp 5590 2272 17040
intro 17041
gen 17042
mp 16924 2272 17043
intro 17044
dne 17045
mp 37 2272 17046
intro 17047
gen 17048
mp 692 2272 17049
intro 17050
dne 17051
intro 17052
mp 700 2272 2272
intro 17054
intro 17055
mp 702 2272 17056
intro 17057
dne 17058
mp 700 17053 17059
intro 17060
mp 417 2272 2272
intro 17062
intro 17063
mp 702 2272 17064
intro 17065
dne 17066
mp 417 17061 17067
intro 17068
mp 703 17069 2272
intro 17070
mp 693 2272 2272
intro 17072
intro 17073
mp 695 2272 17074
intro 17075
dne 17076
mp 693 17071 17077
intro 17078
intro 4582
intro 17080
mp 695 2272 17081
intro 17082
dne 17083
mp 688 17079 17084
intro 17085
mp 696 17086 2272
intro 17087
intro 17088
gen 17089
gen 17090
gen 17091
gen 17092
mp 709 16922 17093
intro 17094
s 16931
+ 17096 1
= 17097 16931
imp 17098 89
all 17099
imp 17100 89
spec 181 671 2272
+ 16948 1
= 17103 16931
imp 17104 89
all 17105
imp 17106 89
= 17097 16948
imp 17108 89
all 17109
imp 17110 89
+ 9150 479
s 17112
+ 17113 1
+ 9146 127
= 17114 17115
imp 17116 89
all 17117
imp 17118 89
+ 17115 1
= 17120 5
imp 17121 89
all 17122
imp 17123 89
= 17114 5
imp 17125 89
all 17126
imp 17127 89
imp 17124 17128
imp 17119 17129
* 1049 127
+ 17131 619
s 17132
+ 17133 1
= 17134 17
imp 17135 89
all 17136
imp 17137 89
= 17134 5
imp 17139 89
all 17140
imp 17141 89
imp 108 17142
imp 17138 17143
all 17144
s 671
spec 125 17146 2272
spec 17145 674 17147
spec 17130 671 17148
+ 9147 665
+ 17150 1
= 17151 16948
imp 17152 89
all 17153
imp 17154 89
= 17097 17150
imp 17156 89
all 17157
imp 17158 89
+ 9150 875
= 17114 17160
imp 17161 89
all 17162
imp 17163 89
+ 17160 1
= 17165 5
imp 17166 89
all 17167
imp 17168 89
imp 17169 17128
imp 17164 17170
+ 670 256
spec 17145 17172 17147
spec 17171 674 17173
+ 9147 256
+ 17175 1
= 17176 17150
imp 17177 89
all 17178
imp 17179 89
= 17097 17175
imp 17181 89
all 17182
imp 17183 89
+ 9150 665
= 17114 17185
imp 17186 89
all 17187
imp 17188 89
+ 17185 1
= 17190 5
imp 17191 89
all 17192
imp 17193 89
imp 17194 17128
imp 17189 17195
+ 670 413
spec 17145 17197 17147
spec 17196 17172 17198
= 17146 17197
= 17096 1
imp 17201 17128
spec 110 17146 2272
spec 17202 17197 17203
= 1 17175
addS 670 112
law 17206
refl 17197
law 17208
subst 17205 17197 17146 17207 17209
mp 17200 17204 17210
mp 17184 17199 17211
+ 9147 1
= 17213 9147
imp 17214 89
all 17215
imp 17216 89
+ 9150 1
= 17218 9150
imp 17219 89
all 17220
imp 17221 89
+ 9150 5
= 17190 17223
imp 17224 89
all 17225
imp 17226 89
imp 3150 17227
imp 17222 17228
+ 17131 1
= 17230 17131
imp 17231 89
all 17232
imp 17233 89
+ 17131 17
+ 17235 1
+ 17131 5
= 17236 17237
imp 17238 89
all 17239
imp 17240 89
imp 108 17241
imp 17234 17242
all 17243
+ 15227 1
= 17245 112
imp 17246 89
all 17247
imp 17248 89
+ 15227 17
+ 17250 1
= 17251 135
imp 17252 89
all 17253
imp 17254 89
imp 108 17255
imp 17249 17256
all 17257
all 17258
spec 144 670 2272
spec 17259 670 17260
spec 17244 413 17261
spec 17229 256 17262
spec 92 670 2272
mp 17217 17263 17264
mp 669 17265 2272
mp 17180 17212 17266
mp 17159 17174 17267
+ 979 1
= 17269 16948
imp 17270 89
all 17271
imp 17272 89
= 17151 979
imp 17274 89
all 17275
imp 17276 89
= 17165 9146
imp 17278 89
all 17279
imp 17280 89
+ 9146 1
= 17282 5
imp 17283 89
all 17284
imp 17285 89
imp 17286 17169
imp 17281 17287
+ 17131 1049
+ 17289 1
= 17290 17
imp 17291 89
all 17292
imp 17293 89
= 17290 5
imp 17295 89
all 17296
imp 17297 89
imp 108 17298
imp 17294 17299
all 17300
spec 125 17172 2272
spec 17301 673 17302
spec 17288 674 17303
* 665 168
+ 17305 1
= 17306 979
imp 17307 89
all 17308
imp 17309 89
= 17151 17305
imp 17311 89
all 17312
imp 17313 89
* 875 413
= 17165 17315
imp 17316 89
all 17317
imp 17318 89
+ 17315 1
= 17320 5
imp 17321 89
all 17322
imp 17323 89
imp 17324 17169
imp 17319 17325
* 256 6
spec 17301 17327 17302
spec 17326 673 17328
= 17172 17327
= 17150 1
imp 17331 17169
spec 110 17172 2272
spec 17332 17327 17333
= 1 17305
mulS 256 5
law 17336
refl 17327
law 17338
subst 17335 17327 17172 17337 17339
mp 17330 17334 17340
mp 17314 17329 17341
= 17320 1147
imp 17343 89
all 17344
imp 17345 89
imp 2279 17346
imp 14230 17347
= 1050 1049
imp 17349 89
all 17350
imp 17351 89
+ 8015 1
= 17353 1832
imp 17354 89
all 17355
imp 17356 89
imp 108 17357
imp 17352 17358
all 17359
* 1249 17
+ 17361 1
= 17362 148
imp 17363 89
all 17364
imp 17365 89
imp 108 17366
imp 3449 17367
all 17368
all 17369
spec 157 256 2272
spec 17370 256 17371
spec 17360 6 17372
spec 17348 1 17373
mp 2344 17374 2397
mp 186 17375 2272
mp 17310 17342 17376
mp 17277 17304 17377
= 674 674
spec 17271 17 2272
mp 17379 17380 17036
intro 17381
mp 17273 17378 17382
mp 17155 17268 17383
mp 17111 17149 17384
= 674 671
= 16948 1
imp 17387 17124
spec 110 674 2272
spec 17388 671 17389
= 1 16931
refl 671
law 17392
subst 17391 671 479 2272 17393
subst 17387 479 671 17394 2272
mp 17386 17390 17395
mp 17107 17385 17396
mp 17101 17102 17397
intro 17398
imp 204 89
spec 250 1 2272
spec 249 5 17401
mp 17400 17402 2272
mp 186 17399 17403
intro 17404
dne 17405
intro 17406
intro 17407
intro 17408
gen 17409
gen 17410
gen 17411
gen 17412
gen 17413
gen 17414
mp 684 17095 17415
intro 17416
+ 5 312
= 17418 127
spec 16326 312 2272
* 5 535
+ 17 17421
= 17422 1
= 25 42
spec 15 5 2272
spec 17424 312 17425
subst 17423 313 127 16897 17426
mp 17419 17420 17427
intro 17428
mp 16328 2272 17429
intro 17430
gen 17431
mp 316 16892 17432
intro 17433
dne 17434
intro 17435
gen 17436
gen 17437
gen 17438
gen 17439
mp 664 17417 17440
intro 17441
s 4233
* 17443 1
* 16168 17
s 17445
= 17444 17446
imp 17447 89
all 17448
imp 17449 89
imp 2202 17450
all 17451
imp 17452 89
all 17453
imp 204 483
imp 359 17455
all 17456
* 6 619
s 17458
* 17459 1
* 14839 17
s 17461
= 17460 17462
imp 17463 89
all 17464
imp 17465 89
imp 530 17466
all 17467
imp 17468 89
all 17469
imp 17470 89
imp 17457 17471
imp 474 17472
spec 549 17 2272
spec 17473 5 17474
mp 600 17475 2272
mp 607 17476 2272
+ 16173 112
= 5 17478
imp 17479 89
all 17480
imp 17481 89
imp 17482 89
imp 16755 17483
imp 17484 89
imp 801 15824
imp 785 17486
all 17487
all 17488
imp 17489 89
imp 17485 17490
imp 17491 89
imp 17492 89
all 17493
imp 17494 89
s 16894
* 534 479
+ 17497 17
* 17496 17498
+ 479 17499
= 17500 569
imp 17501 89
all 17502
imp 17503 89
imp 17504 89
imp 567 17505
imp 17506 89
* 16199 112
s 17508
* 16198 626
+ 17510 127
* 17509 17511
+ 626 17512
= 17513 628
imp 17514 89
all 17515
imp 17516 89
imp 17517 89
imp 625 17518
imp 17519 89
imp 635 17520
imp 618 17521
all 17522
all 17523
imp 17524 89
imp 17507 17525
imp 17526 89
s 432
* 306 127
+ 17529 5
* 17528 17530
+ 127 17531
spec 17493 17532 2272
= 25 534
imp 17534 89
all 17535
imp 17536 89
imp 121 15061
spec 175 5 2272
spec 17538 306 17539
= 128 534
imp 17541 89
all 17542
imp 17543 89
= 25 127
imp 17545 89
all 17546
imp 17547 89
imp 5537 121
imp 4161 17549
= 128 17
imp 17551 89
all 17552
imp 17553 89
imp 108 737
imp 17554 17555
all 17556
spec 125 5 2272
spec 17557 112 17558
spec 17550 306 17559
mp 17548 17560 2272
+ 3495 1
= 17562 534
imp 17563 89
all 17564
imp 17565 89
= 128 3495
imp 17567 89
all 17568
imp 17569 89
* 51 479
= 2094 17571
imp 17572 89
all 17573
imp 17574 89
+ 17571 1
= 17576 5
imp 17577 89
all 17578
imp 17579 89
imp 17580 5537
imp 17575 17581
= 1057 17
imp 17583 89
all 17584
imp 17585 89
imp 108 3264
imp 17586 17587
all 17588
spec 125 112 2272
spec 17589 3493 17590
spec 17582 306 17591
= 112 3493
imp 6819 5537
spec 110 112 2272
spec 17594 3493 17595
= 1 3495
refl 3493
law 17598
subst 17597 3493 112 3501 17599
mp 17593 17596 17600
mp 17570 17592 17601
= 17576 670
imp 17603 89
all 17604
imp 17605 89
imp 5537 17606
imp 4113 17607
+ 4775 1
= 17609 979
imp 17610 89
all 17611
imp 17612 89
imp 108 17613
imp 2348 17614
all 17615
= 17609 148
imp 17617 89
all 17618
imp 17619 89
imp 108 17620
imp 600 17621
all 17622
all 17623
spec 157 51 2272
spec 17624 168 17625
spec 17616 112 17626
spec 17608 112 17627
mp 4109 17628 13845
spec 92 112 2272
mp 3158 17629 17630
mp 17566 17602 17631
mp 17544 17561 17632
mp 17537 17540 17633
mp 567 2272 17634
* 1 17530
+ 17636 127
* 17637 307
+ 17638 5
= 17532 17639
spec 17502 17637 2272
s 577
* 17642 17498
+ 479 17643
* 1 17498
+ 17645 479
* 17646 535
+ 17647 17
= 17644 17648
s 16756
* 16167 619
+ 17651 5
* 17650 17652
+ 619 17653
* 1 17652
+ 17655 619
* 17656 16168
+ 17657 5
= 17654 17658
all 17659
s 16779
* 16198 17
+ 17662 5
* 17661 17663
+ 17 17664
* 1 17663
+ 17666 17
* 17667 16199
+ 17668 5
= 17665 17669
all 17670
all 17671
spec 562 306 2272
spec 17672 127 17673
spec 17660 5 17674
spec 17649 1 17675
mp 17640 17641 17676
intro 17677
mp 17504 17635 17678
intro 17679
mp 17507 2272 17680
= 16834 17512
imp 17682 89
all 17683
imp 17684 89
* 15387 1
= 17686 5
imp 17687 89
all 17688
imp 17689 89
= 12912 15424
imp 17691 89
all 17692
imp 17693 89
imp 17694 89
imp 15423 17695
imp 17696 89
imp 17690 17697
imp 15431 17698
+ 17651 112
* 17446 17700
= 169 15433
imp 17702 89
all 17703
imp 17704 89
+ 15438 17
= 825 17706
imp 17707 89
all 17708
imp 17709 89
imp 17710 89
imp 17705 17711
imp 17712 89
* 15433 1
= 17714 5
imp 17715 89
all 17716
imp 17717 89
+ 825 5
= 17719 17706
imp 17720 89
all 17721
imp 17722 89
imp 17723 89
imp 17705 17724
imp 17725 89
imp 17718 17726
imp 17713 17727
all 17728
= 169 15948
imp 17730 89
all 17731
imp 17732 89
+ 15953 17
= 1063 17734
imp 17735 89
all 17736
imp 17737 89
imp 17738 89
imp 17733 17739
imp 17740 89
* 15948 1
= 17742 5
imp 17743 89
all 17744
imp 17745 89
+ 1063 5
= 17747 17734
imp 17748 89
all 17749
imp 17750 89
imp 17751 89
imp 17733 17752
imp 17753 89
imp 17746 17754
imp 17741 17755
all 17756
all 17757
= 1206 569
imp 17759 89
all 17760
imp 17761 89
imp 17762 89
imp 567 17763
imp 17764 89
+ 1206 5
= 17766 569
imp 17767 89
all 17768
imp 17769 89
imp 17770 89
imp 567 17771
imp 17772 89
imp 581 17773
imp 17765 17774
all 17775
all 17776
all 17777
spec 595 619 2272
spec 17778 479 17779
spec 17758 5 17780
spec 17729 1 17781
spec 17699 17701 17782
mp 635 17783 2272
= 16834 17509
imp 17785 89
all 17786
imp 17787 89
* 875 626
s 17789
* 17790 127
s 17791
= 17686 17792
imp 17793 89
all 17794
imp 17795 89
* 17792 5
= 17686 17797
imp 17798 89
all 17799
imp 17800 89
imp 17796 17801
= 17714 17
imp 17803 89
all 17804
imp 17805 89
= 17714 69
imp 17807 89
all 17808
imp 17809 89
imp 17806 17810
all 17811
spec 379 17443 2272
spec 17812 17446 17813
spec 17802 17700 17814
* 6 626
s 17816
* 17817 1
= 17818 17792
imp 17819 89
all 17820
imp 17821 89
imp 3694 17822
spec 17823 5 2272
mp 618 17824 2272
mp 17788 17815 17825
mp 17685 17784 17826
intro 17827
intro 17828
gen 17829
gen 17830
mp 17524 17681 17831
intro 17832
mp 17527 17533 17833
intro 17834
mp 17495 2272 17835
intro 17836
gen 17837
mp 17454 17477 17838
intro 17839
dne 17840
intro 17841
intro 17842
intro 17843
gen 17844
gen 17845
gen 17846
gen 17847
mp 659 17442 17848
intro 17849
mp 567 2272 2272
intro 17851
intro 17852
mp 575 2272 17853
intro 17854
dne 17855
mp 567 2272 17856
mp 573 2272 2272
intro 17858
intro 17859
mp 575 2272 17860
intro 17861
dne 17862
+ 619 17
= 17864 17478
imp 17865 89
all 17866
imp 17867 89
= 16756 17
imp 17869 89
all 17870
+ 16204 127
= 1565 17872
imp 17873 89
all 17874
imp 17875 89
* 8 16168
+ 17877 112
= 17864 17878
spec 17874 8 2272
* 18 16199
+ 17881 127
= 4756 17882
* 5 16168
+ 17884 112
subst 13132 619 17885 2272 13240
* 17 16199
+ 17887 127
+ 17888 1
= 17889 17882
* 16199 5
= 1 17891
refl 16756
law 17893
subst 17892 16756 17 2272 17894
subst 2127 17 16756 17895 4482
+ 17888 17891
= 17897 1
* 1 9776
+ 6843 112
+ 9777 17900
+ 5 17901
+ 4340 17902
+ 17899 17903
+ 1 17904
= 1 17882
= 17882 1
+ 9777 6843
+ 5 17908
+ 4340 17909
+ 17899 17910
+ 1 17911
+ 17912 112
+ 9797 6845
+ 17 17914
+ 7830 17915
+ 10994 17916
+ 5 17917
+ 17918 127
= 17919 1
+ 17911 112
+ 1 17921
+ 17917 127
+ 5 17923
= 17924 8
= 17923 1
+ 17910 112
+ 17899 17927
+ 17916 127
+ 10994 17929
+ 10994 1
= 17930 17931
= 17929 1
+ 17909 112
+ 4340 17934
+ 17915 127
+ 7830 17936
+ 7830 1
= 17937 17938
= 17936 1
+ 17908 112
+ 5 17941
+ 17914 127
+ 17 17943
= 17944 25
+ 17914 1
+ 6845 1
+ 9797 17947
= 17946 17948
+ 9933 5
+ 17950 1
+ 9933 8
= 17951 17952
all 17953
spec 23 9777 2272
spec 17954 6843 17955
spec 17949 112 17956
refl 17942
law 17958
subst 17945 17941 17901 17957 17959
+ 17915 1
+ 17 17946
= 17961 17962
spec 5372 17908 5373
spec 17963 112 17964
subst 17940 17942 17902 17960 17965
refl 17935
law 17967
subst 17939 17934 17902 17966 17968
+ 17916 1
+ 7830 17961
= 17970 17971
+ 7832 5
+ 17973 1
+ 7832 8
= 17974 17975
all 17976
spec 23 4340 2272
spec 17977 17909 17978
spec 17972 112 17979
subst 17933 17935 17903 17969 17980
refl 17928
law 17982
subst 17932 17927 17903 17981 17983
+ 17917 1
+ 10994 17970
= 17985 17986
+ 11001 5
+ 17988 1
+ 11001 8
= 17989 17990
all 17991
spec 23 17899 2272
spec 17992 17910 17993
spec 17987 112 17994
subst 17926 17928 17904 17984 17995
refl 17922
law 17997
subst 17925 17921 17904 17996 17998
+ 17918 1
+ 5 17985
= 18000 18001
spec 22 17911 4838
spec 18002 112 18003
subst 17920 17922 17905 17999 18004
= 17882 3236
= 17881 1
+ 9776 479
+ 51 18008
* 13 18009
+ 9768 619
+ 51 18011
* 5357 18012
= 18013 1
+ 17899 4340
+ 1 18015
+ 18016 17909
+ 10994 7830
+ 5 18018
+ 18019 17915
= 18020 1
+ 18015 17909
+ 1 18022
+ 18018 17915
+ 5 18024
= 18025 8
+ 18018 1
+ 10994 17938
= 18027 18028
spec 17992 4340 17993
spec 18029 17909 18030
refl 18023
law 18032
subst 18026 18022 17911 18031 18033
+ 18019 1
+ 5 18027
= 18035 18036
spec 22 18015 4838
spec 18037 17909 18038
subst 18021 18023 17912 18034 18039
* 1 18009
* 5 18009
+ 18041 18042
* 5 18012
* 17 18012
+ 18044 18045
= 18046 1
+ 18016 18042
+ 18019 18045
= 18049 18035
= 18045 1
* 5 18008
+ 5390 18052
* 17 18011
+ 4694 18054
= 18055 1
+ 5 18052
+ 17 18054
= 18058 25
+ 9768 1
* 17 18060
+ 9797 70
= 18061 18062
spec 5405 9776 5406
spec 18063 479 18064
refl 18057
law 18066
subst 18059 18052 17908 18065 18067
+ 1 18054
= 18055 18069
refl 18053
law 18071
subst 18070 5390 5 5395 18072
subst 18056 18057 17909 18068 18073
spec 5401 18008 5407
subst 18051 18053 17909 18074 18075
refl 18048
law 18077
subst 18050 18042 17909 18076 18078
+ 1 18045
= 18046 18080
= 18044 1
* 1 18008
+ 52 18083
* 5 18011
+ 5390 18085
= 18086 1
+ 1 18083
+ 5 18085
= 18089 8
* 5 18060
+ 10994 59
= 18091 18092
spec 74 1 2272
spec 73 9776 18094
spec 18093 479 18095
refl 18088
law 18097
subst 18090 18083 18015 18096 18098
+ 1 18085
= 18086 18100
refl 18084
law 18102
subst 18101 52 1 6664 18103
subst 18087 18088 18016 18099 18104
* 5 262
+ 5390 59
= 18106 18107
spec 73 51 18094
spec 18108 18008 18109
subst 18082 18084 18016 18105 18110
refl 18043
law 18112
subst 18081 18041 18016 18111 18113
subst 18047 18048 18017 18079 18114
* 5357 1
+ 59 70
= 18116 18117
spec 79 5 4797
spec 18118 18009 18119
subst 18014 18043 18017 18115 18120
subst 18014 18017 17912 18040 18121
* 13 16168
* 5357 16199
= 18124 18116
= 16199 1
+ 18008 51
+ 18011 51
= 18128 1
+ 9776 3289
+ 9768 262
+ 51 18060
= 18131 18132
+ 9799 8
+ 9799 1
+ 5 18135
= 18134 18136
all 18137
spec 34 9776 2272
spec 18138 51 18139
spec 18133 479 18140
+ 9776 3305
+ 9768 8850
= 18143 18060
refl 18142
law 18145
subst 18144 3305 3289 8979 18146
+ 18011 1
+ 9768 1057
= 18148 18149
+ 9799 5
+ 18151 1
= 18152 18134
all 18153
spec 23 9776 2272
spec 18154 479 18155
spec 18150 51 18156
subst 18129 18142 18130 18147 18157
subst 18129 18130 18009 18141 18158
s 18008
= 1 18128
+ 18008 0
s 18162
+ 18011 0
s 18164
= 18165 193
add0 18008
law 18167
refl 18163
law 18169
subst 18166 18162 18008 18168 18170
addS 18008 0
law 18172
subst 18129 18163 18160 18171 18173
refl 18127
law 18175
subst 18161 18127 18160 18174 18176
= 16199 193
= 16198 1
* 3287 479
* 3289 619
= 18181 1
+ 479 9776
spec 8977 9776 8978
+ 17571 9776
+ 12932 9768
+ 1 9768
= 18186 18187
spec 56 479 2272
refl 18185
law 18190
subst 18188 17571 479 18189 18191
= 10949 10951
spec 3517 127 3518
spec 18193 479 18194
subst 18182 18185 18183 18192 18195
subst 18182 18183 18008 18184 18196
= 16198 6836
refl 16167
law 18199
subst 18198 256 3287 3324 18200
subst 18179 18180 18008 18197 18201
refl 16168
law 18203
subst 18178 16167 18008 18202 18204
subst 18126 18160 18127 18177 18205
subst 18126 18127 18009 18159 18206
refl 18123
law 18208
subst 18125 16168 18009 18207 18209
= 17881 16204
spec 17424 1 17425
refl 17877
law 18213
subst 18211 8 13 18212 18214
subst 18007 18123 18010 18210 18215
subst 18007 18010 17912 18122 18216
refl 17878
law 18218
subst 18006 17877 17912 18217 18219
subst 17907 17913 17905 18005 18220
subst 17906 17878 17905 18221 18219
+ 17902 18016
+ 6845 127
+ 9797 18224
+ 17 18225
+ 18226 18019
= 18227 1
+ 4340 17901
+ 17899 18229
+ 1 18230
+ 5 18231
+ 7830 18225
+ 10994 18233
+ 5 18234
+ 17 18235
= 18236 1
+ 5 18230
+ 1 18238
+ 17 18234
+ 5 18240
= 18241 8
= 18240 1
+ 5 18229
+ 17899 18244
+ 17 18233
+ 10994 18246
= 18247 17931
+ 17 17938
+ 7830 25
= 18249 18250
+ 5 113
= 5370 18252
all 18253
spec 34 5 2272
spec 18254 4340 18255
spec 18251 17901 18256
refl 18245
law 18258
subst 18248 18244 17903 18257 18259
+ 17 17931
+ 10994 25
= 18261 18262
spec 18254 17899 18255
spec 18263 18229 18264
subst 18243 18245 17904 18260 18265
refl 18239
law 18267
subst 18242 18238 17904 18266 18268
spec 18254 1 18255
spec 32 18230 18270
subst 18237 18239 17905 18269 18271
+ 17901 18016
+ 5 18273
+ 18225 18019
+ 17 18275
= 18276 25
= 18275 1
+ 4340 17900
+ 17899 18279
+ 1 18280
+ 9777 18281
+ 7830 18224
+ 10994 18283
+ 5 18284
+ 9797 18285
= 18286 1
+ 9777 18280
+ 1 18288
+ 9797 18284
+ 5 18290
= 18291 8
= 18290 1
+ 9777 18279
+ 17899 18294
+ 9797 18283
+ 10994 18296
= 18297 17931
+ 9797 17938
+ 9797 1
+ 7830 18300
= 18299 18301
+ 9933 1
+ 5 18303
= 17952 18304
all 18305
spec 34 9777 2272
spec 18306 4340 18307
spec 18302 17900 18308
refl 18295
law 18310
subst 18298 18294 18229 18309 18311
+ 9797 17931
+ 10994 18300
= 18313 18314
spec 18306 17899 18307
spec 18315 18279 18316
subst 18293 18295 18230 18312 18317
refl 18289
law 18319
subst 18292 18288 18230 18318 18320
+ 9797 8
+ 5 18300
= 18322 18323
spec 18306 1 18307
spec 18324 18280 18325
subst 18287 18289 18231 18321 18326
+ 17900 18016
+ 9777 18328
+ 18224 18019
+ 9797 18330
= 18331 18300
= 18330 1
+ 4340 112
+ 17899 18334
+ 1 18335
+ 6843 18336
+ 7830 127
+ 10994 18338
+ 5 18339
+ 6845 18340
= 18341 1
+ 6843 18335
+ 1 18343
+ 6845 18339
+ 5 18345
= 18346 8
= 18345 1
+ 6843 18334
+ 17899 18349
+ 6845 18338
+ 10994 18351
= 18352 17931
+ 6845 17938
+ 7830 17947
= 18354 18355
+ 9256 8
+ 5 9272
= 18357 18358
all 18359
spec 34 6843 2272
spec 18360 4340 18361
spec 18356 112 18362
refl 18350
law 18364
subst 18353 18349 18279 18363 18365
+ 6845 17931
+ 10994 17947
= 18367 18368
spec 18360 17899 18361
spec 18369 18334 18370
subst 18348 18350 18280 18366 18371
refl 18344
law 18373
subst 18347 18343 18280 18372 18374
+ 6845 8
+ 5 17947
= 18376 18377
spec 18360 1 18361
spec 18378 18335 18379
subst 18342 18344 18281 18375 18380
+ 112 18016
+ 6843 18382
+ 127 18019
+ 6845 18384
= 18385 17947
= 18384 1
+ 112 18015
+ 1 18388
+ 127 18018
+ 5 18390
= 18391 8
= 18390 1
+ 112 4340
+ 17899 18394
+ 127 7830
+ 10994 18396
= 18397 17931
spec 4719 4340 4720
refl 18395
law 18400
subst 18398 18394 18334 18399 18401
+ 127 17931
+ 10994 128
= 18403 18404
+ 479 8
+ 5 2094
= 18406 18407
all 18408
spec 34 112 2272
spec 18409 17899 18410
spec 18405 4340 18411
subst 18393 18395 18335 18402 18412
refl 18389
law 18414
subst 18392 18388 18335 18413 18415
spec 18409 1 18410
spec 4770 18015 18417
subst 18387 18389 18336 18416 18418
refl 18383
law 18420
subst 18386 18382 18336 18419 18421
+ 18224 1
+ 6845 128
= 18423 18424
+ 9256 5
+ 18426 1
= 18427 18357
all 18428
spec 23 6843 2272
spec 18429 112 18430
spec 18425 18016 18431
subst 18333 18383 18337 18422 18432
subst 18333 18337 18281 18381 18433
refl 18329
law 18435
subst 18332 18328 18281 18434 18436
+ 18225 1
+ 9797 18423
= 18438 18439
spec 17954 17900 17955
spec 18440 18016 18441
subst 18278 18329 18282 18437 18442
subst 18278 18282 18231 18327 18443
refl 18274
law 18445
subst 18277 18273 18231 18444 18446
+ 18226 1
+ 17 18438
= 18448 18449
spec 5372 17901 5373
spec 18450 18016 18451
subst 18228 18274 18232 18447 18452
subst 18228 18232 17905 18272 18453
+ 17902 16756
+ 18226 17891
= 18456 18448
= 17891 1
* 18009 1
* 18012 5
= 18460 1
* 18008 1
+ 55 18462
* 18011 5
+ 287 18464
= 18465 1
+ 1 18462
+ 5 18464
= 18468 8
= 18464 1
* 9776 1
+ 18471 3708
* 9768 5
+ 18473 3934
= 18474 1
+ 17899 3708
+ 10994 3934
= 18477 17931
refl 18476
law 18479
subst 18478 3708 4340 10314 18480
= 18474 10958
= 18473 1
* 127 4340
* 479 7830
= 18485 1
* 3522 479
* 6843 1
* 5 3708
= 18488 18489
spec 85 127 10307
spec 18490 479 18491
* 2832 479
* 2365 619
= 18494 6836
= 3708 4340
spec 66 127 2272
spec 18496 1 18497
refl 18493
law 18499
subst 18495 2832 3522 18498 18500
= 1 18494
spec 10679 1 10680
spec 10259 479 18503
subst 18502 18493 18484 18504 18500
subst 18486 18493 18487 18501 18505
subst 18486 18487 17899 18492 18506
* 127 3708
* 479 3934
= 18509 3708
refl 18508
law 18511
subst 18510 3708 4340 10314 18512
spec 11168 1 11169
subst 18483 18508 18484 18513 18514
subst 18483 18484 17899 18507 18515
refl 18472
law 18517
subst 18482 18471 17899 18516 18518
subst 18475 18476 18015 18481 18519
* 18011 1
+ 11166 6811
= 18521 18522
* 18151 1
+ 11192 59
= 18524 18525
all 18526
spec 80 9776 2272
spec 18527 479 18528
spec 18523 1 18529
subst 18470 18472 18015 18520 18530
refl 18467
law 18532
subst 18469 18462 18015 18531 18533
+ 1 18464
= 18465 18535
refl 18463
law 18537
subst 18536 55 1 10960 18538
subst 18466 18467 18016 18534 18539
* 18012 1
+ 55 18521
= 18541 18542
spec 3517 18008 3518
spec 18543 1 18544
subst 18461 18463 18016 18540 18545
= 17891 64
subst 18547 16168 18009 18207 17894
subst 18458 18459 18016 18546 18548
refl 18455
law 18550
subst 18457 16756 18016 18549 18551
+ 1 17891
= 17897 18553
= 17888 1
= 17888 3236
= 17887 1
= 17887 70
refl 17884
law 18559
subst 18558 16168 18009 18207 18560
subst 18557 18042 17909 18076 18561
refl 17885
law 18563
subst 18556 17884 17909 18562 18564
subst 18555 17934 17902 17966 18565
+ 17885 16756
refl 18567
law 18568
subst 18554 17885 17902 18566 18569
subst 17898 18455 18223 18552 18570
subst 17898 18223 17905 18454 18571
subst 17898 17905 17878 18222 18572
subst 17890 16756 17 17896 18573
subst 17883 17885 619 17886 18574
mp 17879 17880 18575
intro 18576
mp 17876 2272 18577
intro 18578
gen 18579
mp 17871 2272 18580
intro 18581
dne 18582
mp 17868 2272 18583
intro 18584
gen 18585
mp 572 17863 18586
intro 18587
dne 18588
mp 586 17857 18589
intro 18590
intro 18591
intro 18592
gen 18593
gen 18594
gen 18595
gen 18596
gen 18597
mp 596 17850 18598
intro 18599
* 768 2170
+ 112 18601
= 18602 1
* 1 4679
* 112 112
* 17 18605
* 1 18606
+ 5 4680
+ 18607 18608
+ 18604 18609
+ 9764 18610
+ 64 18611
* 5 2170
+ 18613 112
* 18614 256
+ 18615 17
= 1 18616
= 18616 1
+ 18607 4680
+ 18604 18619
+ 9764 18620
+ 64 18621
+ 18622 5
* 5 4697
* 127 127
* 112 18625
* 5 18626
+ 112 4697
+ 18627 18628
+ 18624 18629
+ 9809 18630
+ 6828 18631
+ 18632 17
= 18633 1
+ 18621 5
+ 64 18635
+ 18631 17
+ 6828 18637
= 18638 10524
= 18637 1
+ 18620 5
+ 9764 18641
+ 18630 17
+ 9809 18643
= 18644 9838
= 18643 1
+ 18619 5
+ 18604 18647
+ 18629 17
+ 18624 18649
+ 18624 1
= 18650 18651
= 18649 1
+ 4680 5
+ 18607 18654
+ 18628 17
+ 18627 18656
+ 18627 1
= 18657 18658
= 18656 1
+ 5 4679
+ 17 18661
+ 112 25
+ 17 113
= 18663 18664
spec 4771 5 4772
spec 18665 4679 18666
+ 17 10502
+ 4697 17
+ 112 18669
= 18670 113
+ 4697 1
= 18672 4699
spec 15 4679 2272
spec 18673 5 18674
refl 18668
law 18676
subst 18671 10502 18661 18675 18677
+ 18628 1
+ 112 18672
= 18679 18680
spec 9300 4679 9301
spec 18681 5 18682
subst 18660 18668 18662 18678 18683
subst 18660 18662 18608 18667 18684
refl 18655
law 18686
subst 18659 18654 18608 18685 18687
+ 18629 1
+ 18627 18679
= 18689 18690
* 479 479
* 127 18692
* 17 18693
+ 18694 5
+ 18695 1
+ 18694 8
= 18696 18697
all 18698
spec 23 18607 2272
spec 18699 4680 18700
spec 18691 5 18701
subst 18653 18655 18609 18688 18702
refl 18648
law 18704
subst 18652 18647 18609 18703 18705
+ 18630 1
+ 18624 18689
= 18707 18708
* 17 9776
+ 18710 5
+ 18711 1
+ 18710 8
= 18712 18713
all 18714
spec 23 18604 2272
spec 18715 18619 18716
spec 18709 5 18717
subst 18646 18648 18610 18706 18718
refl 18642
law 18720
subst 18645 18641 18610 18719 18721
+ 18631 1
+ 9809 18707
= 18723 18724
spec 10214 18620 10215
spec 18725 5 18726
subst 18640 18642 18611 18722 18727
refl 18636
law 18729
subst 18639 18635 18611 18728 18730
+ 18632 1
+ 6828 18723
= 18732 18733
spec 11420 18621 11421
spec 18734 5 18735
subst 18634 18636 18612 18731 18736
= 18616 42
= 18615 1
+ 18604 17
+ 64 18740
* 18741 4690
+ 18624 112
+ 6828 18743
* 18744 3287
= 18745 1
+ 64 9764
+ 18747 18620
+ 6828 9809
+ 18749 1
+ 6828 9838
= 18750 18751
spec 11420 9764 11421
spec 18752 18620 18753
* 64 4690
* 18740 4690
+ 18755 18756
* 6828 3287
* 18743 3287
+ 18758 18759
= 18760 1
+ 18747 18756
+ 18749 18759
= 18763 18750
= 18759 1
+ 18604 18607
+ 18766 4680
+ 18624 18627
+ 18768 1
+ 18624 18658
= 18769 18770
spec 18715 18607 18716
spec 18771 4680 18772
* 18604 4690
+ 18774 4691
* 18624 3287
+ 18776 4692
= 18777 1
+ 18766 4691
+ 18768 4692
= 18780 18769
refl 18779
law 18782
subst 18781 4691 4680 4715 18783
= 18777 5387
= 18776 1
* 18604 51
* 18604 112
+ 18787 18788
* 18624 51
* 18624 127
+ 18790 18791
= 18792 1
+ 18604 18788
+ 18624 18791
= 18795 18651
= 18791 1
* 4679 112
* 1 18798
* 4697 127
* 5 18800
= 18801 59
* 112 2832
= 12060 18803
spec 11837 112 11838
spec 18804 112 18805
refl 18799
law 18807
subst 18802 18798 18606 18806 18808
* 18624 1
* 5 12060
= 18810 18811
spec 85 4679 10307
spec 18812 112 18813
subst 18797 18799 18607 18809 18814
refl 18794
law 18816
subst 18796 18788 18607 18815 18817
+ 1 18791
= 18792 18819
spec 53 18604 2272
refl 18789
law 18822
subst 18820 18787 18604 18821 18823
subst 18793 18794 18766 18818 18824
* 18624 262
+ 18790 18810
= 18826 18827
* 18710 8
* 18710 5
* 18710 1
+ 18830 18831
= 18829 18832
all 18833
spec 74 18604 2272
spec 18834 51 18835
spec 18828 112 18836
subst 18786 18789 18766 18825 18837
refl 18775
law 18839
subst 18785 18774 18766 18838 18840
subst 18778 18779 18767 18784 18841
* 18743 1
+ 18810 368
= 18843 18844
* 18711 1
+ 18831 59
= 18846 18847
all 18848
spec 80 18604 2272
spec 18849 17 18850
spec 18845 4690 18851
subst 18765 18775 18767 18842 18852
subst 18765 18767 18620 18773 18853
refl 18762
law 18855
subst 18764 18756 18620 18854 18856
+ 1 18759
= 18760 18858
= 18758 1
* 64 51
+ 18861 10449
* 6828 51
+ 18863 10452
= 18864 1
+ 64 10449
+ 6828 10452
= 18867 10524
refl 18866
law 18869
subst 18868 10449 9764 10494 18870
+ 1 10452
= 18864 18872
spec 53 64 2272
refl 18862
law 18875
subst 18873 18861 64 18874 18876
subst 18865 18866 18747 18871 18877
* 6828 262
+ 18863 10490
= 18879 18880
spec 11383 51 11384
spec 18881 112 18882
subst 18860 18862 18747 18878 18883
refl 18757
law 18885
subst 18859 18755 18747 18884 18886
subst 18761 18762 18748 18857 18887
* 18744 1
+ 10490 18843
= 18889 18890
spec 10506 18740 10507
spec 18891 4690 18892
subst 18746 18757 18748 18888 18893
subst 18746 18748 18622 18754 18894
* 18741 413
* 18744 256
= 18897 18889
refl 18896
law 18899
subst 18898 413 4690 4738 18900
= 18615 4995
= 18614 1
+ 64 18604
+ 18904 17
+ 6828 18624
+ 18906 1
+ 6828 18651
= 18907 18908
spec 11420 18604 11421
spec 18909 17 18910
= 18614 4756
= 18613 1
* 1 18661
* 5 25
+ 6828 59
= 18915 18916
spec 73 5 18094
spec 18917 4679 18918
= 18613 59
= 2170 1
= 2170 42
refl 552
law 18923
subst 18922 463 4679 4790 18924
subst 18921 10502 18661 18675 18925
refl 555
law 18927
subst 18920 552 18661 18926 18928
subst 18913 18914 18904 18919 18929
refl 556
law 18931
subst 18912 555 18904 18930 18932
subst 18903 18905 18741 18911 18933
refl 557
law 18935
subst 18902 556 18741 18934 18936
subst 18739 18896 18742 18901 18937
subst 18739 18742 18622 18895 18938
refl 558
law 18940
subst 18738 557 18622 18939 18941
subst 18618 18623 18612 18737 18942
subst 18617 558 18612 18943 18941
+ 18607 18661
+ 18604 18945
+ 9764 18946
+ 64 18947
+ 17 18948
+ 17 4697
+ 18627 18950
+ 18624 18951
+ 9809 18952
+ 6828 18953
+ 112 18954
= 18955 1
+ 17 18947
+ 64 18957
+ 112 18953
+ 6828 18959
= 18960 10524
= 18959 1
+ 17 18946
+ 9764 18963
+ 112 18952
+ 9809 18965
= 18966 9838
= 18965 1
+ 17 18945
+ 18604 18969
+ 112 18951
+ 18624 18971
= 18972 18651
= 18971 1
+ 18607 18662
+ 112 18950
+ 18627 18976
= 18977 18658
refl 18975
law 18979
subst 18978 18662 18608 18667 18980
+ 112 18658
+ 18627 113
= 18982 18983
spec 4771 18607 4772
spec 18984 18661 18985
subst 18974 18975 18609 18981 18986
refl 18970
law 18988
subst 18973 18969 18609 18987 18989
+ 112 18651
+ 18624 113
= 18991 18992
spec 4771 18604 4772
spec 18993 18945 18994
subst 18968 18970 18610 18990 18995
refl 18964
law 18997
subst 18967 18963 18610 18996 18998
+ 112 9838
+ 9809 113
= 19000 19001
spec 4771 9764 4772
spec 19002 18946 19003
subst 18962 18964 18611 18999 19004
refl 18958
law 19006
subst 18961 18957 18611 19005 19007
+ 112 10524
+ 6828 113
= 19009 19010
spec 4771 64 4772
spec 19011 18947 19012
subst 18956 18958 18612 19008 19013
= 18602 113
= 18601 1
+ 1 4315
+ 51 19017
* 19018 18661
+ 5 9774
+ 51 19020
* 19021 18950
= 19022 1
+ 9764 18766
+ 64 19024
+ 18661 19025
+ 9809 18768
+ 6828 19027
+ 18950 19028
= 19029 1
+ 18607 4679
+ 18604 19031
+ 9764 19032
+ 64 19033
+ 5 19034
+ 18627 4697
+ 18624 19036
+ 9809 19037
+ 6828 19038
+ 17 19039
= 19040 1
+ 5 19033
+ 64 19042
+ 17 19038
+ 6828 19044
= 19045 10524
= 19044 1
+ 5 19032
+ 9764 19048
+ 17 19037
+ 9809 19050
= 19051 9838
= 19050 1
+ 5 19031
+ 18604 19054
+ 17 19036
+ 18624 19056
= 19057 18651
+ 17 18658
+ 18627 25
= 19059 19060
spec 18254 18607 18255
spec 19061 4679 19062
refl 19055
law 19064
subst 19058 19054 18945 19063 19065
+ 17 18651
+ 18624 25
= 19067 19068
spec 18254 18604 18255
spec 19069 19031 19070
subst 19053 19055 18946 19066 19071
refl 19049
law 19073
subst 19052 19048 18946 19072 19074
+ 17 9838
+ 9809 25
= 19076 19077
spec 18254 9764 18255
spec 19078 19032 19079
subst 19047 19049 18947 19075 19080
refl 19043
law 19082
subst 19046 19042 18947 19081 19083
+ 17 10524
+ 6828 25
= 19085 19086
spec 18254 64 18255
spec 19087 19033 19088
subst 19041 19043 18948 19084 19089
+ 4679 19025
+ 5 19091
+ 4697 19028
+ 17 19093
= 19094 25
= 19093 1
+ 4679 19024
+ 64 19097
+ 4697 19027
+ 6828 19099
= 19100 10524
= 19099 1
+ 4679 18766
+ 9764 19103
+ 4697 18768
+ 9809 19105
= 19106 9838
= 19105 1
+ 4679 18607
+ 18604 19109
+ 4697 18627
+ 18624 19111
= 19112 18651
spec 18673 18607 18674
refl 19110
law 19115
subst 19113 19109 19031 19114 19116
+ 4697 18651
+ 18624 18672
= 19118 19119
+ 9776 8
+ 9776 1
+ 5 19122
= 19121 19123
all 19124
spec 34 4679 2272
spec 19125 18604 19126
spec 19120 18607 19127
subst 19108 19110 19032 19117 19128
refl 19104
law 19130
subst 19107 19103 19032 19129 19131
+ 4697 9838
+ 9809 18672
= 19133 19134
spec 19125 9764 19126
spec 19135 18766 19136
subst 19102 19104 19033 19132 19137
refl 19098
law 19139
subst 19101 19097 19033 19138 19140
+ 4697 10524
+ 6828 18672
= 19142 19143
spec 19125 64 19126
spec 19144 19024 19145
subst 19096 19098 19034 19141 19146
refl 19092
law 19148
subst 19095 19091 19034 19147 19149
+ 18950 1
+ 17 18672
= 19151 19152
spec 5372 4679 5373
spec 19153 19025 19154
subst 19030 19092 19035 19150 19155
subst 19030 19035 18948 19090 19156
* 51 18661
* 19017 18661
+ 19158 19159
* 51 18950
* 19020 18950
+ 19161 19162
= 19163 1
+ 18661 19159
+ 18950 19162
= 19166 19151
= 19162 1
+ 9764 18607
+ 18904 19169
+ 9809 18627
+ 18906 19171
= 19172 1
+ 18604 19169
+ 64 19174
+ 18624 19171
+ 6828 19176
= 19177 10524
+ 18624 9838
+ 9809 18651
= 19179 19180
+ 18710 1
+ 5 19182
= 18713 19183
all 19184
spec 34 18604 2272
spec 19185 9764 19186
spec 19181 18607 19187
refl 19175
law 19189
subst 19178 19174 19024 19188 19190
spec 18909 19169 18910
subst 19173 19175 19025 19191 19192
* 4315 18661
+ 18914 19194
* 5 18950
* 9774 18950
+ 19196 19197
= 19198 1
+ 18904 19194
+ 18906 19197
= 19201 18907
= 19197 1
* 4315 5
* 4315 4679
+ 19204 19205
* 9774 17
* 9774 4697
+ 19207 19208
= 19209 1
+ 9764 19205
+ 9809 19208
= 19212 9838
= 19208 1
* 112 4679
* 1 19215
* 127 4697
* 5 19217
= 19218 59
= 19217 1
* 463 112
* 2169 127
= 19222 3522
refl 19221
law 19224
subst 19223 463 4679 4790 19225
= 1 19222
* 2169 1
* 127 368
= 19228 19229
spec 10260 17 10261
spec 19230 112 19231
subst 19227 19221 19215 19232 19225
subst 19220 19221 18798 19226 19233
subst 19220 18798 18606 18806 19234
refl 19216
law 19236
subst 19219 19215 18606 19235 19237
* 9774 1
* 5 2832
= 19239 19240
spec 85 112 10307
spec 19241 4679 19242
subst 19214 19216 18607 19238 19243
refl 19211
law 19245
subst 19213 19205 18607 19244 19246
+ 1 19208
= 19209 19248
= 19207 1
* 1 148
* 5 146
= 19252 59
spec 4788 5 4789
refl 19251
law 19255
subst 19253 148 4685 19254 19256
spec 19241 5 19242
subst 19250 19251 9764 19257 19258
refl 19206
law 19260
subst 19249 19204 9764 19259 19261
subst 19210 19211 19169 19247 19262
* 9774 25
+ 19207 19239
= 19264 19265
* 6823 8
* 6823 5
* 6823 1
+ 19268 19269
= 19267 19270
all 19271
spec 74 4315 2272
spec 19272 5 19273
spec 19266 4679 19274
subst 19203 19206 19169 19263 19275
refl 19200
law 19277
subst 19202 19194 19169 19276 19278
+ 1 19197
= 19198 19280
refl 19195
law 19282
subst 19281 18914 18904 18919 19283
subst 19199 19200 19170 19279 19284
* 19020 1
+ 59 19239
= 19286 19287
spec 79 4315 4797
spec 19288 18661 19289
subst 19168 19195 19170 19285 19290
subst 19168 19170 19025 19193 19291
refl 19165
law 19293
subst 19167 19159 19025 19292 19294
+ 1 19162
= 19163 19296
= 19161 1
* 51 4679
+ 287 19299
* 51 4697
+ 4775 19301
= 19302 1
+ 5 19299
+ 17 19301
= 19305 25
spec 56 4679 2272
refl 19304
law 19308
subst 19306 19299 4679 19307 19309
+ 1 19301
= 19302 19311
refl 19300
law 19313
subst 19312 287 5 10587 19314
subst 19303 19304 18661 19310 19315
* 51 25
+ 4775 55
= 19317 19318
spec 10426 5 10427
spec 19319 4679 19320
subst 19298 19300 18661 19316 19321
refl 19160
law 19323
subst 19297 19158 18661 19322 19324
subst 19164 19165 19026 19295 19325
* 19021 1
+ 55 19286
= 19327 19328
spec 3517 19017 3518
spec 19329 18661 19330
subst 19023 19160 19026 19326 19331
subst 19023 19026 18948 19157 19332
* 19018 552
* 19021 2170
= 19335 19327
refl 19334
law 19337
subst 19336 552 18661 18926 19338
* 1 2170
= 18601 19340
= 768 1
+ 19017 51
+ 19020 51
= 19344 1
+ 51 4315
+ 1 19346
spec 4826 4315 4828
+ 4315 51
+ 1 19349
+ 9774 51
+ 5 19351
= 19352 8
+ 9774 1
+ 1 9774
= 19354 19355
spec 15 4315 2272
spec 19356 51 19357
refl 19350
law 19359
subst 19353 19349 19346 19358 19360
+ 19020 1
+ 5 19354
= 19362 19363
spec 22 4315 4838
spec 19364 51 19365
subst 19345 19350 19347 19361 19366
subst 19345 19347 19018 19348 19367
s 19017
= 1 19344
+ 19017 0
s 19371
+ 19020 0
s 19373
= 19374 193
add0 19017
law 19376
refl 19372
law 19378
subst 19375 19371 19017 19377 19379
addS 19017 0
law 19381
subst 19345 19372 19369 19380 19382
refl 19343
law 19384
subst 19370 19343 19369 19383 19385
= 768 193
= 670 1
* 4690 1
* 3287 5
= 19390 1
+ 55 368
+ 287 2179
= 19393 1
+ 1 368
+ 5 2179
= 19396 8
spec 4788 1 4789
refl 19395
law 19399
subst 19397 368 4315 19398 19400
+ 1 2179
= 19393 19402
refl 19392
law 19404
subst 19403 55 1 10960 19405
subst 19394 19395 19017 19401 19406
* 3287 1
+ 55 2832
= 19408 19409
spec 3517 112 3518
spec 19410 1 19411
subst 19391 19392 19017 19407 19412
= 670 64
refl 418
law 19415
subst 19414 413 4690 4738 19416
subst 19388 19389 19017 19413 19417
refl 551
law 19419
subst 19387 418 19017 19418 19420
subst 19342 19369 19343 19386 19421
subst 19342 19343 19018 19368 19422
refl 553
law 19424
subst 19341 551 19018 19423 19425
subst 19016 19334 19019 19339 19426
subst 19016 19019 18948 19333 19427
refl 554
law 19429
subst 19015 553 18948 19428 19430
subst 18603 18949 18612 19014 19431
subst 18603 18612 558 18944 19432
gen 19433
gen 19434
gen 19435
gen 19436
mp 563 18600 19437
intro 19438
imp 530 17450
all 19440
imp 19441 89
all 19442
imp 19443 89
imp 204 19444
all 19445
spec 19445 1 2272
spec 92 1 2272
mp 92 19447 19448
intro 19449
imp 417 17450
all 19451
imp 19452 89
all 19453
imp 19454 89
imp 248 19455
imp 19445 19456
all 19457
= 7 0
imp 19459 89
all 19460
imp 19461 89
imp 19462 541
all 19463
imp 19464 89
all 19465
imp 19466 89
imp 97 19467
ind 19445
s 4178
* 19470 1
* 307 0
s 19472
= 19471 19473
imp 19474 89
all 19475
imp 19476 89
imp 19462 19477
all 19478
spec 19465 0 2272
spec 181 1 2272
imp 97 186
imp 305 19482
all 6345
spec 125 193 2272
spec 19484 0 19485
spec 19483 1 19486
mp 19462 19487 2272
mp 97 19488 4378
mp 180 19481 19489
intro 19490
dne 19491
intro 19492
gen 19493
mp 19479 19480 19494
intro 19495
intro 19496
mp 19468 19469 19497
spec 16715 5 16716
mp 102 19499 16718
mp 248 19500 2272
mp 204 2272 19501
* 16199 17
s 19503
= 17460 19504
imp 19505 89
all 19506
imp 19507 89
imp 4551 19508
all 19509
imp 19510 89
all 19511
imp 19512 89
* 491 5
= 19514 17650
imp 19515 89
all 19516
imp 19517 89
imp 19518 89
all 19519
* 621 5
= 19521 17661
imp 19522 89
all 19523
imp 19524 89
imp 19525 89
all 19526
imp 19527 89
imp 2202 19528
imp 3158 19529
imp 16197 19530
imp 3690 19531
imp 4168 16247
imp 359 19533
all 19534
* 787 5
s 17686
= 19536 19537
imp 19538 89
all 19539
imp 19540 89
imp 19541 89
all 19542
imp 19543 89
imp 248 19544
imp 16328 19545
imp 19535 19546
imp 16243 19547
all 19548
= 262 626
imp 19550 89
all 19551
imp 19552 89
= 59 792
imp 19554 89
all 19555
imp 19556 89
imp 478 19557
imp 359 19558
all 19559
* 820 5
* 15507 1
s 19562
= 19561 19563
imp 19564 89
all 19565
imp 19566 89
imp 19567 89
all 19568
imp 19569 89
imp 248 19570
imp 234 19571
imp 19560 19572
imp 19553 19573
all 19574
all 19575
spec 507 112 2272
spec 19576 17 19577
spec 19549 17 19578
spec 19532 5 19579
mp 474 19580 2272
mp 486 19581 2272
mp 3154 19582 3195
mp 842 19583 2272
* 17790 17
s 19585
= 17818 19586
imp 19587 89
all 19588
imp 19589 89
imp 4566 19590
all 19591
imp 19592 89
all 19593
imp 19594 89
= 7 875
imp 19596 89
all 19597
imp 19598 89
* 16468 1
* 16499 17
s 19601
= 19600 19602
imp 19603 89
all 19604
imp 19605 89
imp 19599 19606
all 19607
imp 19608 89
all 19609
imp 19610 89
* 127 19586
+ 19612 17
* 17790 19613
s 19614
= 17818 19615
imp 19616 89
all 19617
imp 19618 89
imp 4566 19619
all 19620
* 17 17650
+ 19622 1
spec 19609 19623 2272
* 820 1
= 19625 5
imp 19626 89
all 19627
imp 19628 89
s 17891
* 17509 19630
* 112 19630
+ 19632 5
* 16199 19633
s 19634
= 1 19615
* 17790 1
s 19637
* 127 19638
+ 19639 1
* 17790 19640
s 19641
* 17792 19638
= 19642 19643
* 16499 1
s 19645
* 5 19646
+ 19647 1
* 16499 19648
s 19649
* 16499 5
s 19651
* 19652 19646
= 19650 19653
all 19654
spec 518 16199 2272
spec 19655 112 19656
spec 19644 5 19657
refl 19635
law 19659
subst 19636 19635 19631 19658 19660
imp 3637 89
* 17792 19586
= 17818 19663
imp 19664 89
all 19665
imp 19666 89
* 16499 479
s 19668
= 19625 19669
imp 19670 89
all 19671
imp 19672 89
* 19669 5
= 19625 19674
imp 19675 89
all 19676
imp 19677 89
imp 19673 19678
= 17742 17
imp 19680 89
all 19681
imp 19682 89
= 17742 69
imp 19684 89
all 19685
imp 19686 89
imp 19683 19687
all 19688
* 193 619
s 19690
spec 379 19691 2272
spec 19689 17509 19692
spec 19679 19630 19693
= 19600 19669
imp 19695 89
all 19696
imp 19697 89
imp 3694 19698
spec 19699 1 2272
spec 210 1 2272
spec 209 127 19701
spec 382 1 2272
spec 381 127 19703
mp 4566 19704 2272
mp 5602 19702 19705
mp 19662 19706 2272
mp 2178 19700 19707
mp 17822 19694 19708
mp 19667 2272 19709
intro 19710
* 16499 112
s 19712
* 19669 19713
= 19600 19714
imp 19715 89
all 19716
imp 19717 89
subst 4440 1 127 2272 4442
* 875 792
s 19720
* 19721 1
= 19722 5
imp 19723 89
all 19724
imp 19725 89
* 19630 17509
= 1 19663
* 17792 1
* 1 17792
= 19729 19730
spec 66 17509 2272
spec 19731 19630 19732
refl 19631
law 19734
subst 19728 19631 19727 19733 19735
* 15477 1
= 19737 19586
imp 19738 89
all 19739
imp 19740 89
= 19722 19713
imp 19742 89
all 19743
imp 19744 89
* 19713 5
= 19722 19746
imp 19747 89
all 19748
imp 19749 89
imp 19745 19750
* 1049 825
s 19752
* 19753 1
= 19754 17
imp 19755 89
all 19756
imp 19757 89
= 19754 69
imp 19759 89
all 19760
imp 19761 89
imp 19758 19762
all 19763
spec 379 15448 2272
spec 19764 19630 19765
spec 19751 17509 19766
* 15448 17
= 19768 19630
spec 19739 17 2272
mp 19769 19770 2272
intro 19771
mp 19741 19767 19772
subst 19726 19727 19631 19736 19773
subst 19718 127 1 19719 19774
mp 19667 2272 19775
intro 19776
mp 19662 19711 19777
intro 19778
dne 19779
subst 19629 19631 19635 19661 19780
intro 19781
gen 19782
mp 19621 19624 19783
intro 19784
mp 19611 2272 19785
intro 19786
gen 19787
mp 19517 2272 19788
intro 19789
dne 19790
mp 19595 2272 19791
intro 19792
gen 19793
mp 19520 19584 19794
intro 19795
dne 19796
mp 19513 2272 19797
intro 19798
gen 19799
mp 19443 19502 19800
intro 19801
dne 19802
intro 19803
intro 19804
gen 19805
mp 19458 19498 19806
mp 19446 19450 19807
intro 19808
intro 19809
gen 19810
gen 19811
mp 550 19439 19812
intro 19813
s 148
* 17 19815
+ 19816 5
* 112 19817
s 19818
= 19819 1
* 17 17
* 5 19821
* 1 19822
+ 3837 6828
+ 19823 19824
+ 51 19825
s 463
* 19827 19815
= 1 19828
= 19828 1
+ 51 6828
+ 51 3837
* 19831 19832
+ 51 4679
+ 51 4685
* 19834 19835
= 19836 1
+ 19823 6828
+ 19832 19838
* 5 18606
+ 19840 4679
+ 19835 19841
= 19842 1
+ 3837 19838
+ 51 19844
+ 4685 19841
+ 51 19846
= 19847 262
+ 19840 1
+ 4685 19849
+ 19840 4687
= 19850 19851
+ 5364 8
+ 5 5367
= 19853 19854
all 19855
spec 34 3837 2272
spec 19856 19823 19857
spec 19852 6828 19858
refl 19845
law 19860
subst 19848 19844 19825 19859 19861
+ 19835 1
+ 51 4687
= 19863 19864
spec 3297 3837 3298
spec 19865 19838 19866
subst 19843 19845 19826 19862 19867
* 51 19832
* 6828 19832
+ 19869 19870
* 51 19835
* 4679 19835
+ 19872 19873
= 19874 1
+ 19832 19870
+ 19835 19873
= 19877 19863
= 19873 1
+ 6828 19823
+ 1 4679
= 12077 19881
spec 15 6828 2272
spec 19882 19823 19883
* 6828 3837
+ 18863 19885
* 4679 51
* 4679 4685
+ 19887 19888
= 19889 1
+ 6828 19885
+ 4679 19888
= 19892 12077
= 19888 1
* 1 19821
* 5 19895
* 5 18605
* 17 19897
= 19898 1
* 64 19821
spec 10492 19821 10493
* 59 19821
* 69 18605
* 1 18605
= 19903 19904
refl 19902
law 19906
subst 19905 59 64 10537 19907
= 1 19903
spec 84 19821 10542
subst 19909 19902 19896 19910 19907
subst 19899 19902 19900 19908 19911
subst 19899 19900 19823 19901 19912
* 17 3837
* 5 19914
* 112 4685
* 17 19916
= 19917 70
= 19916 1
* 3837 17
* 4685 1
* 5 368
= 19921 19922
spec 85 17 10307
spec 19923 17 19924
* 70 17
* 148 112
= 19927 4315
refl 19926
law 19929
subst 19928 70 3837 4750 19930
= 1 19927
spec 11837 1 11838
spec 6851 17 19933
subst 19932 19926 19914 19934 19930
subst 19919 19926 19920 19931 19935
subst 19919 19920 19895 19925 19936
refl 19915
law 19938
subst 19918 19914 19895 19937 19939
spec 6888 3837 6889
subst 19894 19915 19896 19940 19941
subst 19894 19896 19823 19913 19942
refl 19891
law 19944
subst 19893 19885 19823 19943 19945
+ 1 19888
= 19889 19947
spec 53 6828 2272
refl 19886
law 19950
subst 19948 18863 6828 19949 19951
subst 19890 19891 19880 19946 19952
* 4679 262
+ 19887 6886
= 19954 19955
* 4697 8
* 4697 5
+ 19958 12060
= 19957 19959
all 19960
spec 74 6828 2272
spec 19961 51 19962
spec 19956 3837 19963
subst 19879 19886 19880 19953 19964
subst 19879 19880 19838 19884 19965
refl 19876
law 19967
subst 19878 19870 19838 19966 19968
+ 1 19873
= 19874 19970
= 19872 1
* 51 51
* 51 3837
+ 19973 19974
* 51 4685
+ 19973 19976
= 19977 1
+ 51 19974
+ 51 19976
= 19980 262
spec 56 3837 2272
refl 19979
law 19983
subst 19981 19974 3837 19982 19984
+ 1 19976
= 19977 19986
spec 56 51 2272
refl 19975
law 19989
subst 19987 19973 51 19988 19990
subst 19978 19979 19832 19985 19991
* 51 262
+ 19973 55
= 19993 19994
spec 10426 51 10427
spec 19995 3837 19996
subst 19972 19975 19832 19992 19997
refl 19871
law 19999
subst 19971 19869 19832 19998 20000
subst 19875 19876 19839 19969 20001
* 19834 1
+ 55 6886
= 20003 20004
spec 3517 6828 3518
spec 20005 19832 20006
subst 19837 19871 19839 20002 20007
subst 19837 19839 19826 19868 20008
* 19831 509
* 19834 19815
= 20011 20003
= 19815 1
+ 3837 51
+ 1 4685
= 4687 20015
spec 15 3837 2272
spec 20016 51 20017
s 3837
+ 4685 51
= 1 20020
= 20020 1
+ 3837 0
s 20023
+ 4685 0
s 20025
= 20026 193
add0 3837
law 20028
refl 20024
law 20030
subst 20027 20023 3837 20029 20031
addS 3837 0
law 20033
subst 20022 20024 20019 20032 20034
refl 20014
law 20036
subst 20021 20014 20019 20035 20037
= 19815 193
refl 509
law 20040
subst 20039 70 3837 4750 20041
subst 20013 20019 20014 20038 20042
subst 20013 20014 19832 20018 20043
refl 20010
law 20045
subst 20012 509 19832 20044 20046
* 1 19815
= 19828 20048
= 19827 1
+ 6828 51
spec 19882 51 19883
s 6828
+ 4679 51
= 1 20054
= 20054 1
+ 6828 0
s 20057
+ 4679 0
s 20059
= 20060 193
add0 6828
law 20062
refl 20058
law 20064
subst 20061 20057 6828 20063 20065
addS 6828 0
law 20067
subst 20056 20058 20053 20066 20068
refl 20051
law 20070
subst 20055 20051 20053 20069 20071
= 19827 193
refl 514
law 20074
subst 20073 69 6828 6879 20075
subst 20050 20053 20051 20072 20076
subst 20050 20051 19831 20052 20077
refl 515
law 20079
subst 20049 514 19831 20078 20080
subst 19830 20010 19833 20047 20081
subst 19830 19833 19826 20009 20082
subst 19829 515 19826 20083 20080
+ 19825 51
+ 4685 4679
+ 19840 20086
+ 20087 51
= 20088 1
+ 51 19824
+ 19823 20090
+ 19840 262
+ 51 19849
= 20092 20093
* 17 18626
+ 20095 8
+ 20095 1
+ 5 20097
= 20096 20098
all 20099
spec 34 19823 2272
spec 20100 51 20101
spec 20094 19824 20102
+ 19824 51
+ 19823 20104
+ 20086 51
+ 19840 20106
= 20107 19849
= 20106 1
+ 3837 19831
+ 4685 262
= 20111 19864
spec 19856 51 19857
spec 20112 6828 20113
+ 3837 20051
+ 4685 20054
= 20116 4687
refl 20115
law 20118
subst 20117 20051 19831 20052 20119
+ 20086 1
+ 4685 12077
= 20121 20122
+ 5364 5
+ 20124 1
= 20125 19853
all 20126
spec 23 3837 2272
spec 20127 6828 20128
spec 20123 51 20129
subst 20109 20115 20110 20120 20130
subst 20109 20110 20090 20114 20131
refl 20105
law 20133
subst 20108 20104 20090 20132 20134
+ 20087 1
+ 19840 20121
= 20136 20137
+ 20095 5
+ 20139 1
= 20140 20096
all 20141
spec 23 19823 2272
spec 20142 19824 20143
spec 20138 51 20144
subst 20089 20105 20091 20135 20145
subst 20089 20091 19826 20103 20146
s 19825
= 1 20088
+ 19825 0
s 20150
+ 20087 0
s 20152
= 20153 193
add0 19825
law 20155
refl 20151
law 20157
subst 20154 20150 19825 20156 20158
addS 19825 0
law 20160
subst 20089 20151 20148 20159 20161
refl 20085
law 20163
subst 20149 20085 20148 20162 20164
= 19819 193
= 19818 1
* 1 6828
+ 20168 5
+ 1 20169
* 17 20170
* 5 4679
+ 20172 17
+ 5 20173
* 112 20174
= 20175 1
* 17 20169
+ 70 20177
* 112 20173
+ 148 20179
= 20180 1
+ 3837 20177
+ 4685 20179
= 20183 4687
= 20179 1
* 17 20168
+ 20186 69
* 112 20172
+ 20188 463
= 20189 1
+ 19823 69
+ 19840 463
= 20192 19849
refl 20191
law 20194
subst 20193 69 6828 6879 20195
+ 1 463
= 20189 20197
= 20188 1
* 17 6828
* 1 20200
* 5 19215
= 20202 59
= 19215 1
* 6828 17
spec 6888 17 6889
* 69 17
= 19221 4315
refl 20207
law 20209
subst 20208 69 6828 6879 20210
= 1 19221
spec 12092 17 12093
subst 20212 20207 20200 20213 20210
subst 20204 20207 20205 20211 20214
subst 20204 20205 19822 20206 20215
refl 20201
law 20217
subst 20203 20200 19822 20216 20218
* 3837 6828
spec 19923 6828 19924
* 70 6828
* 148 4679
= 20223 18604
refl 20222
law 20225
subst 20224 70 3837 4750 20226
= 1 20223
spec 6851 6828 19933
subst 20228 20222 20186 20229 20226
subst 20199 20222 20220 20227 20230
subst 20199 20220 20201 20221 20231
subst 20199 20201 19823 20219 20232
refl 20187
law 20234
subst 20198 20186 19823 20233 20235
subst 20190 20191 19838 20196 20236
+ 20172 1
* 112 20238
+ 20188 368
= 20239 20240
spec 4711 20168 4712
spec 20241 5 20242
subst 20185 20187 19838 20237 20243
refl 20182
law 20245
subst 20184 20177 19838 20244 20246
+ 1 20179
= 20180 20248
refl 20178
law 20250
subst 20249 70 3837 4750 20251
subst 20181 20182 19844 20247 20252
spec 4711 1 4712
spec 5404 20169 20254
subst 20176 20178 19844 20253 20255
subst 20176 19844 19825 19859 20256
= 19818 368
= 19817 1
+ 20169 1
+ 20173 5
= 20261 1
+ 20168 13
+ 20172 8
+ 5 20238
= 20264 20265
* 17 4697
+ 20267 8
+ 20267 1
+ 5 20269
= 20268 20270
all 20271
spec 34 20168 2272
spec 20272 1 20273
spec 20266 5 20274
+ 20168 8
+ 20172 18
= 20277 20238
refl 20276
law 20279
subst 20278 8 13 18212 20280
+ 20173 1
+ 20172 25
= 20282 20283
+ 20267 5
+ 20285 1
= 20286 20268
all 20287
spec 23 20168 2272
spec 20288 5 20289
spec 20284 1 20290
subst 20262 20276 20263 20281 20291
subst 20262 20263 20170 20275 20292
= 19817 13
= 19816 1
* 5 19832
* 17 19835
= 20297 1
+ 5 20168
spec 17424 20168 17425
* 5 3837
+ 5390 20301
* 17 4685
+ 4694 20303
= 20304 1
+ 5 20301
+ 17 20303
= 20307 25
= 20303 1
* 64 17
spec 10492 17 10493
* 59 17
* 69 112
= 20313 4315
refl 20312
law 20315
subst 20314 59 64 10537 20316
= 1 20313
spec 84 17 10542
subst 20318 20312 20301 20319 20316
subst 20309 20312 20310 20317 20320
subst 20309 20310 20168 20311 20321
refl 20306
law 20323
subst 20308 20301 20168 20322 20324
+ 1 20303
= 20304 20326
refl 20302
law 20328
subst 20327 5390 5 5395 20329
subst 20305 20306 20299 20325 20330
spec 5401 3837 5407
subst 20298 20302 20299 20331 20332
subst 20298 20299 20169 20300 20333
= 19816 70
refl 510
law 20336
subst 20335 509 19832 20044 20337
subst 20295 20296 20169 20334 20338
refl 511
law 20340
subst 20294 510 20169 20339 20341
subst 20259 20260 20170 20293 20342
refl 512
law 20344
subst 20258 511 20170 20343 20345
subst 20167 20171 19825 20257 20346
refl 513
law 20348
subst 20166 512 19825 20347 20349
subst 19820 20148 20085 20165 20350
subst 19820 20085 19826 20147 20351
subst 19820 19826 515 20084 20352
gen 20353
gen 20354
gen 20355
mp 519 19814 20356
intro 20357
* 14839 5
* 15448 1
s 20360
= 20359 20361
imp 20362 89
all 20363
imp 20364 89
imp 20365 89
all 20366
imp 20367 89
= 58 479
imp 20369 89
all 20370
spec 16196 193 2272
spec 283 1 2272
mp 283 20372 20373
imp 737 186
imp 3871 20375
spec 19484 17 19485
spec 20376 112 20377
+ 193 5
= 20379 17
spec 528 5 2272
+ 6 17
= 20382 1
+ 51 13
+ 168 5
= 1 20385
= 20385 1
+ 13049 5
= 20388 1
+ 51 18
= 20390 262
refl 3295
law 20392
subst 20391 8 13 18212 20393
+ 13049 1
+ 51 25
= 20395 20396
spec 3297 5 3298
spec 20397 1 20398
subst 20389 3295 20384 20394 20399
= 20385 13
= 168 1
+ 5 51
spec 17424 51 17425
= 1 13054
= 13054 1
s 6402
= 13058 193
refl 20407
law 20409
subst 20408 6402 5 6657 20410
addS 5 0
law 20412
subst 20406 20407 6 20411 20413
refl 20403
law 20415
subst 20405 20403 6 20414 20416
subst 20402 20403 3293 20404 20417
refl 7
law 20419
subst 20401 6 3293 20418 20420
subst 20387 3294 20384 20400 20421
subst 20386 7 20384 20422 20420
+ 262 5
spec 3297 1 3298
spec 3296 5 20425
= 20382 42
= 6 1
+ 1 51
spec 15 1 2272
spec 14 51 20430
= 1 20403
= 20403 1
+ 1 0
s 20434
= 20407 193
add0 1
law 20437
refl 20435
law 20439
subst 20436 20434 1 20438 20440
addS 1 0
law 20442
subst 20433 20435 193 20441 20443
refl 20429
law 20445
subst 20432 20429 193 20444 20446
subst 20428 20429 262 20431 20447
refl 20379
law 20449
subst 20427 193 262 20448 20450
subst 20383 20424 20384 20426 20451
subst 20383 20384 7 20423 20452
subst 20383 7 17 2272 20453
mp 20380 20381 20454
intro 20455
mp 530 20378 20456
mp 1334 20457 2272
mp 2202 20374 20458
* 16350 5
s 19737
= 20460 20461
imp 20462 89
all 20463
imp 20464 89
imp 20465 89
all 20466
imp 20467 89
* 14839 1
* 14838 14838
* 14838 20470
s 20471
= 20469 20472
imp 20473 89
all 20474
= 262 14838
imp 20476 89
all 20477
imp 20478 89
spec 461 487 2272
spec 13842 479 13843
mp 4109 20481 13845
mp 16243 20482 2272
mp 20479 20480 20483
* 665 792
s 20485
* 20486 5
s 19722
= 20487 20488
imp 20489 89
all 20490
imp 20491 89
imp 20492 89
all 20493
imp 20494 89
* 256 16349
* 4654 20496
+ 20497 5
* 16350 20498
= 20499 20461
imp 20500 89
all 20501
imp 20502 89
* 413 14838
* 1533 20504
+ 20505 1
spec 20493 20506 2272
* 14839 20506
* 15448 20505
s 20509
= 20508 20510
spec 20501 20505 2272
= 20499 1
* 14839 20505
+ 20514 20469
* 16350 20497
+ 20516 20460
= 20517 1
+ 20514 20472
* 16349 16349
* 16349 20520
s 20521
+ 20516 20522
= 20523 1
* 620 20505
s 20525
+ 20514 20526
* 15386 20497
s 20528
+ 20516 20529
= 20530 1
+ 14839 620
* 20532 20505
s 20533
+ 16350 15386
* 20535 20497
s 20536
* 1 20497
s 20538
= 20537 20539
= 1 15477
= 15477 1
+ 413 168
* 20543 619
s 20544
+ 256 413
* 20546 626
s 20547
= 20548 1
+ 14838 620
s 20550
= 1 20535
+ 16350 1
+ 16349 1
s 20554
= 20553 20555
spec 11 14838 2272
spec 20556 620 20557
refl 20532
law 20559
subst 20552 20532 20551 20558 20560
= 20548 193
* 20546 1
+ 673 418
= 20563 20564
+ 665 5
* 20566 1
+ 8012 59
= 20567 20568
all 20569
spec 80 413 2272
spec 20570 168 20571
spec 20565 619 20572
refl 20545
law 20574
subst 20562 20544 20550 20573 20575
subst 20549 20551 20532 20561 20576
s 7810
= 15477 20578
s 1554
= 1 20546
addS 413 17
law 20582
refl 20543
law 20584
subst 20581 20543 20580 20583 20585
= 665 193
+ 256 112
= 1 20588
refl 1554
law 20590
subst 20589 1554 127 2272 20591
refl 256
law 20593
subst 20587 127 1554 20592 20594
subst 3302 20580 20543 20586 20595
refl 15448
law 20597
subst 20579 256 20543 20596 20598
subst 20542 20545 20532 20577 20599
subst 20541 15448 20532 20600 20598
refl 20534
law 20602
subst 20540 20532 15448 20601 20603
+ 20514 20525
s 20605
+ 20516 20528
s 20607
= 20608 193
= 1 20536
* 20535 1
* 16350 1
* 15386 1
+ 20612 20613
= 20611 20614
+ 20486 5
* 20616 1
* 20486 1
+ 20618 59
= 20617 20619
all 20620
spec 80 14839 2272
spec 20621 620 20622
spec 20615 20505 20623
refl 20533
law 20625
subst 20610 20533 20605 20624 20626
refl 20606
law 20628
subst 20609 20605 20533 20627 20629
addS 20514 20525
law 20631
subst 20531 20606 20534 20630 20632
subst 20531 20534 20510 20604 20633
+ 20516 193
= 20523 20635
= 1 20528
= 20528 1
* 168 1533
* 619 20504
* 20639 20640
* 626 20496
* 1 20642
= 20643 20521
* 413 4654
= 1 20645
= 20645 1
* 413 321
* 256 14610
= 20649 673
refl 20648
law 20651
subst 20650 321 619 2272 20652
+ 20172 4685
+ 6828 20654
+ 5 20655
= 1 20649
= 20649 1
+ 5 6828
* 4690 20659
* 3287 4680
= 20661 1
+ 20659 20654
+ 4680 1
+ 17 12077
= 20664 20665
spec 5372 6828 5373
spec 20666 20654 20667
* 51 20659
* 112 20659
+ 20669 20670
* 51 4680
* 127 4680
+ 20672 20673
= 20674 1
+ 20659 20670
+ 4680 20673
= 20677 20664
= 20673 1
+ 4685 20172
= 5367 5393
spec 15 4685 2272
spec 20681 20172 20682
* 112 6828
+ 148 20684
* 127 4679
+ 146 20686
= 20687 1
+ 4685 20684
+ 5364 20686
= 20690 5367
= 20686 1
* 5 463
* 17 2169
= 20694 70
refl 20693
law 20696
subst 20695 463 4679 4790 20697
* 4685 17
* 5364 1
* 17 2832
= 20700 20701
spec 6852 112 6853
spec 20702 17 20703
* 148 17
* 146 112
= 20706 4315
refl 20705
law 20708
subst 20707 148 4685 19254 20709
= 1 20706
* 146 1
* 127 70
= 20712 20713
spec 10260 5 10261
spec 20714 17 20715
subst 20711 20705 20684 20716 20709
subst 20692 20705 20699 20710 20717
subst 20692 20699 20693 20704 20718
subst 20692 20693 20172 20698 20719
refl 20689
law 20721
subst 20691 20684 20172 20720 20722
+ 1 20686
= 20687 20724
refl 20685
law 20726
subst 20725 148 4685 19254 20727
subst 20688 20689 20680 20723 20728
* 127 25
+ 146 2832
= 20730 20731
* 479 8
+ 2365 3708
= 20733 20734
all 20735
spec 74 112 2272
spec 20736 5 20737
spec 20732 6828 20738
subst 20679 20685 20680 20729 20739
subst 20679 20680 20654 20683 20740
refl 20676
law 20742
subst 20678 20670 20654 20741 20743
+ 1 20673
= 20674 20745
= 20672 1
* 51 6828
+ 287 20748
+ 4775 19299
= 20750 1
+ 5 20748
+ 17 19299
= 20753 25
spec 56 6828 2272
refl 20752
law 20756
subst 20754 20748 6828 20755 20757
+ 1 19299
= 20750 20759
refl 20749
law 20761
subst 20760 287 5 10587 20762
subst 20751 20752 20659 20758 20763
spec 19319 6828 19320
subst 20747 20749 20659 20764 20765
refl 20671
law 20767
subst 20746 20669 20659 20766 20768
subst 20675 20676 20663 20744 20769
spec 19410 20659 19411
subst 20662 20671 20663 20770 20771
subst 20662 20663 20656 20668 20772
* 4690 321
* 3287 14610
= 20775 19408
= 14610 1
* 13049 5
* 4690 17
= 20779 1
+ 287 69
+ 4775 463
= 20782 1
+ 5 69
+ 17 463
= 20785 25
refl 20784
law 20787
subst 20786 69 6828 6879 20788
= 20782 20197
refl 20781
law 20791
subst 20790 287 5 10587 20792
subst 20783 20784 20659 20789 20793
= 19389 19392
spec 3517 17 3518
spec 20795 5 20796
subst 20780 20781 20659 20794 20797
= 14610 3837
refl 321
law 20800
subst 20799 168 13049 13071 20801
subst 20777 20778 20659 20798 20802
refl 20774
law 20804
subst 20776 321 20659 20803 20805
* 1 14610
= 20649 20807
subst 20808 413 4690 4738 20652
subst 20658 20774 20660 20806 20809
subst 20658 20660 20656 20773 20810
subst 20657 20648 20656 20811 20652
* 13049 5362
* 4690 5365
= 20814 1
+ 6828 20172
+ 5362 20816
+ 4679 20267
+ 5365 20818
= 20819 1
+ 4685 20816
+ 5 20821
+ 5364 20818
+ 17 20823
= 20824 25
= 20823 1
+ 6828 20680
+ 5364 20267
+ 4679 20828
= 20829 12077
refl 20827
law 20831
subst 20830 20680 20654 20683 20832
+ 5364 12077
+ 4679 5367
= 20834 20835
+ 9765 8
+ 9765 1
+ 5 20838
= 20837 20839
all 20840
spec 34 4685 2272
spec 20841 6828 20842
spec 20836 20172 20843
subst 20826 20827 20655 20833 20844
refl 20822
law 20846
subst 20825 20821 20655 20845 20847
spec 5369 20816 5374
subst 20820 20822 20656 20848 20849
* 51 5362
* 17 5362
+ 20851 20852
* 51 5365
* 112 5365
+ 20854 20855
= 20856 1
+ 5362 20852
+ 5365 20855
= 20859 5366
= 20855 1
+ 69 20303
* 112 5364
+ 463 20863
= 20864 1
+ 6828 20303
+ 4679 20863
= 20867 12077
= 20863 1
* 6828 112
spec 6888 112 6889
* 463 127
= 20872 3522
refl 20313
law 20874
subst 20873 69 6828 6879 20875
= 1 20872
spec 12092 112 12093
subst 20877 20313 20303 20878 20875
subst 20869 20313 20870 20876 20879
subst 20869 20870 20172 20871 20880
refl 20866
law 20882
subst 20868 20303 20172 20881 20883
+ 1 20863
= 20864 20885
refl 20862
law 20887
subst 20886 69 6828 6879 20888
subst 20865 20866 20816 20884 20889
* 112 25
+ 463 368
= 20891 20892
spec 4711 5 4712
spec 20893 4685 20894
subst 20861 20862 20816 20890 20895
refl 20858
law 20897
subst 20860 20852 20816 20896 20898
+ 1 20855
= 20856 20900
= 20854 1
+ 287 19976
* 51 5364
+ 4775 20904
= 20905 1
+ 5 19976
+ 17 20904
= 20908 25
spec 56 4685 2272
refl 20907
law 20911
subst 20909 19976 4685 20910 20912
+ 1 20904
= 20905 20914
refl 20903
law 20916
subst 20915 287 5 10587 20917
subst 20906 20907 5362 20913 20918
spec 19319 4685 19320
subst 20902 20903 5362 20919 20920
refl 20853
law 20922
subst 20901 20851 5362 20921 20923
subst 20857 20858 20817 20899 20924
spec 20795 5362 20796
subst 20815 20853 20817 20925 20926
subst 20815 20817 20656 20850 20927
* 13049 1533
* 4690 4654
= 20930 19389
= 4654 1
* 4690 5
* 3287 17
= 20934 1
+ 287 148
+ 4775 146
= 20937 1
+ 5 148
+ 17 146
= 20940 25
refl 20939
law 20942
subst 20941 148 4685 19254 20943
+ 1 146
= 20937 20945
refl 20936
law 20947
subst 20946 287 5 10587 20948
subst 20938 20939 5362 20944 20949
spec 19410 5 19411
subst 20935 20936 5362 20950 20951
= 4654 3837
refl 1533
law 20954
subst 20953 413 4690 4738 20955
subst 20932 20933 5362 20952 20956
refl 20929
law 20958
subst 20931 1533 5362 20957 20959
* 1 4654
= 20645 20961
refl 20639
law 20963
subst 20962 168 13049 13071 20964
subst 20647 20929 20813 20960 20965
subst 20647 20813 20656 20928 20966
subst 20647 20656 20648 20812 20967
subst 20647 20648 14838 20653 20968
subst 20646 20639 14838 20969 20964
* 16349 1
= 20971 20521
= 1 20642
= 20642 1
* 619 413
* 20975 14838
* 626 256
* 20977 16349
* 1 16349
= 20978 20979
spec 7824 413 7825
refl 20976
law 20982
subst 20980 20975 14838 20981 20983
= 1 20978
* 20977 1
* 626 673
= 20986 20987
spec 7853 413 7854
spec 20988 14838 20989
subst 20985 20976 20640 20990 20983
subst 20974 20976 20470 20984 20991
refl 20640
law 20993
subst 20973 20640 20470 20992 20994
refl 20471
law 20996
subst 20972 20470 20640 20995 20997
subst 20644 14838 20639 20970 20998
* 4654 1
* 15386 21000
* 20645 6810
= 21001 21002
* 15432 59
* 670 10800
= 21004 21005
all 21006
* 9147 59
* 979 70
= 21008 21009
all 21010
all 21011
spec 469 168 2272
spec 21012 619 21013
spec 21007 1533 21014
spec 21003 20504 21015
subst 20638 20641 20471 20999 21016
refl 20525
law 21018
subst 20637 20525 20471 21017 21019
refl 20519
law 21021
subst 20636 20471 20525 21020 21022
subst 20524 20527 20510 20634 21023
+ 20516 1
= 20517 21025
refl 20515
law 21027
subst 21026 20469 20472 2272 21028
subst 20518 20519 20510 21024 21029
+ 20497 1
* 16350 21031
+ 20516 20612
= 21032 21033
* 20486 8
+ 20487 20618
= 21035 21036
all 21037
spec 74 14839 2272
spec 21038 20505 21039
spec 21034 1 21040
subst 20513 20515 20510 21030 21041
mp 20511 20512 21042
intro 21043
mp 20503 20507 21044
intro 21045
mp 20495 2272 21046
intro 21047
gen 21048
mp 20475 20484 21049
intro 21050
dne 21051
mp 20468 2272 21052
intro 21053
gen 21054
mp 20371 20459 21055
intro 21056
dne 21057
mp 20368 2272 21058
intro 21059
gen 21060
mp 247 2272 21061
intro 21062
dne 21063
intro 21064
intro 21065
intro 21066
intro 21067
gen 21068
gen 21069
gen 21070
gen 21071
mp 508 20358 21072
intro 21073
* 2169 69
= 21075 1
* 112 83
* 112 69
* 127 21078
= 21079 1
* 112 10491
* 146 148
= 1 21082
spec 20714 70 20715
refl 465
law 21085
subst 21083 465 21081 21084 21086
= 21079 2832
= 21078 1
* 17 148
= 1 21090
= 21090 1
= 21090 70
refl 10491
law 21094
subst 21093 70 3837 4750 21095
subst 21092 20301 20168 20322 21096
subst 21091 10491 20168 21097 21095
* 17 64
= 20684 1
* 1 69
= 20693 59
refl 21101
law 21103
subst 21102 69 6828 6879 21104
* 3837 5
spec 19923 5 19924
* 70 5
= 20705 3837
refl 21108
law 21110
subst 21109 70 3837 4750 21111
= 1 20705
spec 6851 5 19933
subst 21113 21108 21099 21114 21111
subst 21100 21108 21106 21112 21115
subst 21100 21106 21101 21107 21116
subst 21100 21101 20168 21105 21117
= 21078 368
refl 83
law 21120
subst 21119 59 64 10537 21121
subst 21089 21099 20168 21118 21122
subst 21089 20168 10491 21098 21123
refl 21077
law 21125
subst 21088 83 10491 21124 21126
subst 21080 21081 465 21087 21127
spec 19230 59 19231
subst 21076 21077 465 21128 21129
gen 21130
gen 21131
gen 21132
gen 21133
mp 470 21074 21134
intro 21135
* 17 19821
s 21137
= 1006 21138
imp 21139 89
all 21140
imp 21141 89
s 59
* 6 21143
= 21144 456
spec 21140 21143 2272
s 64
* 193 21147
* 1 1
* 1 21149
s 21150
= 21148 21151
* 6 5
s 21153
* 15074 21154
= 21155 1
+ 21149 21150
+ 21149 21157
+ 21149 21158
+ 1 21159
+ 1 21160
+ 1 21161
+ 51 21162
+ 51 21163
* 193 193
* 193 21165
s 21166
* 6 6
* 6 21168
s 21169
= 1 21170
= 21170 1
+ 21163 51
+ 454 455
+ 454 21174
+ 454 21175
+ 5 21176
+ 5 21177
+ 5 21178
+ 51 21179
+ 21180 51
= 21181 1
+ 21162 51
+ 51 21183
+ 21179 51
+ 51 21185
= 21186 262
= 21185 1
+ 51 21161
+ 1 21189
spec 4826 21161 4828
+ 21161 51
+ 1 21192
+ 21178 51
+ 5 21194
= 21195 8
= 21194 1
+ 51 21160
+ 1 21198
spec 4826 21160 4828
+ 21160 51
+ 1 21201
+ 21177 51
+ 5 21203
= 21204 8
= 21203 1
+ 51 21159
+ 1 21207
spec 4826 21159 4828
+ 21159 51
+ 1 21210
+ 21176 51
+ 5 21212
= 21213 8
= 21212 1
+ 51 21158
+ 21149 21216
+ 454 262
+ 454 1
+ 51 21219
= 21218 21220
+ 19821 8
+ 19821 1
+ 5 21223
= 21222 21224
all 21225
spec 34 21149 2272
spec 21226 51 21227
spec 21221 21158 21228
+ 21158 51
+ 21149 21230
+ 21175 51
+ 454 21232
= 21233 21219
= 21232 1
+ 51 21157
+ 21149 21236
spec 21221 21157 21228
+ 21157 51
+ 21149 21239
+ 21174 51
+ 454 21241
= 21242 21219
= 21241 1
+ 51 21150
+ 21149 21245
spec 21221 21150 21228
+ 21150 51
+ 21149 21248
+ 455 51
+ 454 21250
= 21251 21219
+ 455 1
+ 1 455
= 21253 21254
spec 15 21150 2272
spec 21255 51 21256
refl 21249
law 21258
subst 21252 21248 21245 21257 21259
+ 21174 1
+ 454 21253
= 21261 21262
+ 19821 5
+ 21264 1
= 21265 21222
all 21266
spec 23 21149 2272
spec 21267 21150 21268
spec 21263 51 21269
subst 21244 21249 21246 21260 21270
subst 21244 21246 21236 21247 21271
refl 21240
law 21273
subst 21243 21239 21236 21272 21274
+ 21175 1
+ 454 21261
= 21276 21277
spec 21267 21157 21268
spec 21278 51 21279
subst 21235 21240 21237 21275 21280
subst 21235 21237 21216 21238 21281
refl 21231
law 21283
subst 21234 21230 21216 21282 21284
+ 21176 1
+ 454 21276
= 21286 21287
spec 21267 21158 21268
spec 21288 51 21289
subst 21215 21231 21217 21285 21290
subst 21215 21217 21207 21229 21291
refl 21211
law 21293
subst 21214 21210 21207 21292 21294
+ 21177 1
+ 5 21286
= 21296 21297
spec 22 21159 4838
spec 21298 51 21299
subst 21206 21211 21208 21295 21300
subst 21206 21208 21198 21209 21301
refl 21202
law 21303
subst 21205 21201 21198 21302 21304
+ 21178 1
+ 5 21296
= 21306 21307
spec 22 21160 4838
spec 21308 51 21309
subst 21197 21202 21199 21305 21310
subst 21197 21199 21189 21200 21311
refl 21193
law 21313
subst 21196 21192 21189 21312 21314
+ 21179 1
+ 5 21306
= 21316 21317
spec 22 21161 4838
spec 21318 51 21319
subst 21188 21193 21190 21315 21320
subst 21188 21190 21163 21191 21321
refl 21184
law 21323
subst 21187 21183 21163 21322 21324
+ 21180 1
+ 51 21316
= 21326 21327
spec 3297 21162 3298
spec 21328 51 21329
subst 21182 21184 21164 21325 21330
s 21163
= 1 21181
+ 21163 0
s 21334
+ 21180 0
s 21336
= 21337 193
add0 21163
law 21339
refl 21335
law 21341
subst 21338 21334 21163 21340 21342
addS 21163 0
law 21344
subst 21182 21335 21332 21343 21345
refl 21173
law 21347
subst 21333 21173 21332 21346 21348
= 21170 193
= 21169 1
+ 1 21149
+ 1 21352
+ 51 21353
* 262 21354
+ 5 454
+ 5 21356
+ 51 21357
* 3293 21358
= 21359 1
+ 1 21158
+ 21354 21361
+ 5 21175
+ 21358 21363
= 21364 1
+ 21353 21361
+ 51 21366
+ 21357 21363
+ 51 21368
= 21369 262
= 21368 1
+ 21352 21361
+ 1 21372
+ 21356 21363
+ 5 21374
= 21375 8
= 21374 1
+ 21149 21361
+ 1 21378
+ 454 21363
+ 5 21380
= 21381 8
+ 454 8
+ 5 21219
= 21383 21384
spec 21226 1 21227
spec 21385 21158 21386
refl 21379
law 21388
subst 21382 21378 21160 21387 21389
+ 21356 1
= 21391 21384
spec 22 21149 4838
spec 21392 21361 21393
subst 21377 21379 21161 21390 21394
refl 21373
law 21396
subst 21376 21372 21161 21395 21397
+ 21357 1
+ 5 21391
= 21399 21400
spec 22 21352 4838
spec 21401 21361 21402
subst 21371 21373 21162 21398 21403
refl 21367
law 21405
subst 21370 21366 21162 21404 21406
+ 21358 1
+ 51 21399
= 21408 21409
spec 3297 21353 3298
spec 21410 21361 21411
subst 21365 21367 21163 21407 21412
* 51 21354
* 1 21354
+ 21414 21415
* 51 21358
* 5 21358
+ 21417 21418
= 21419 1
+ 21354 21415
+ 21358 21418
= 21422 21408
= 21418 1
* 1 21353
+ 52 21425
* 5 21357
+ 5390 21427
= 21428 1
+ 1 21425
+ 5 21427
= 21431 8
= 21427 1
* 1 21352
+ 21149 21434
* 5 21356
+ 454 21436
= 21437 21219
* 5 8
+ 454 59
= 21439 21440
spec 73 1 18094
spec 21441 21149 21442
refl 21435
law 21444
subst 21438 21434 21157 21443 21445
spec 21441 21352 21442
subst 21433 21435 21158 21446 21447
refl 21430
law 21449
subst 21432 21425 21158 21448 21450
+ 1 21427
= 21428 21452
refl 21426
law 21454
subst 21453 52 1 6664 21455
subst 21429 21430 21361 21451 21456
spec 18108 21353 18109
subst 21424 21426 21361 21457 21458
refl 21421
law 21460
subst 21423 21415 21361 21459 21461
+ 1 21418
= 21419 21463
= 21417 1
* 51 21353
+ 19973 21466
* 51 21357
+ 19973 21468
= 21469 1
+ 51 21466
+ 51 21468
= 21472 262
= 21468 1
* 51 21352
+ 55 21475
* 51 21356
+ 287 21477
= 21478 1
+ 1 21475
+ 5 21477
= 21481 8
= 21477 1
* 51 21149
+ 55 21484
* 51 454
+ 287 21486
= 21487 1
+ 1 21484
+ 5 21486
= 21490 8
spec 56 21149 2272
refl 21489
law 21493
subst 21491 21484 21149 21492 21494
+ 1 21486
= 21487 21496
refl 21485
law 21498
subst 21497 55 1 10960 21499
subst 21488 21489 21352 21495 21500
spec 10426 1 10427
spec 10425 21149 21502
subst 21483 21485 21352 21501 21503
refl 21480
law 21505
subst 21482 21475 21352 21504 21506
+ 1 21477
= 21478 21508
refl 21476
law 21510
subst 21509 55 1 10960 21511
subst 21479 21480 21353 21507 21512
spec 10425 21352 21502
subst 21474 21476 21353 21513 21514
refl 21471
law 21516
subst 21473 21466 21353 21515 21517
+ 1 21468
= 21469 21519
refl 21467
law 21521
subst 21520 19973 51 19988 21522
subst 21470 21471 21354 21518 21523
spec 19995 21353 19996
subst 21465 21467 21354 21524 21525
refl 21416
law 21527
subst 21464 21414 21354 21526 21528
subst 21420 21421 21362 21462 21529
spec 3517 1 3518
spec 3516 21354 21531
subst 21360 21416 21362 21530 21532
subst 21360 21362 21163 21413 21533
* 262 21165
* 3293 21168
= 21536 3514
= 21168 1
* 262 262
* 3293 3293
= 21540 1
+ 262 21352
spec 3296 21352 20425
* 1 262
+ 19993 21544
* 51 3293
* 5 3293
+ 21546 21547
= 21548 1
+ 262 21544
+ 3293 21547
= 21551 3294
= 21547 1
+ 52 21149
+ 5390 454
+ 1 454
= 21555 21556
refl 21554
law 21558
subst 21557 52 1 6664 21559
spec 18108 1 18109
subst 21553 21554 21352 21560 21561
refl 21550
law 21563
subst 21552 21544 21352 21562 21564
+ 1 21547
= 21548 21566
= 21546 1
+ 19973 287
= 21569 1
+ 51 55
+ 51 287
= 21572 262
refl 21571
law 21574
subst 21573 55 1 10960 21575
+ 1 287
= 21569 21577
refl 19994
law 21579
subst 21578 19973 51 19988 21580
subst 21570 21571 262 21576 21581
spec 19995 1 19996
subst 21568 19994 262 21582 21583
refl 21545
law 21585
subst 21567 19993 262 21584 21586
subst 21549 21550 21542 21565 21587
spec 3516 262 21531
subst 21541 21545 21542 21588 21589
subst 21541 21542 21354 21543 21590
* 262 193
* 3293 6
= 21593 3514
refl 21592
law 21595
subst 21594 193 262 20448 21596
* 1 6
= 21168 21598
refl 21165
law 21600
subst 21599 193 262 20448 21601
subst 21538 21592 21539 21597 21602
subst 21538 21539 21354 21591 21603
refl 21535
law 21605
subst 21537 21165 21354 21604 21606
* 1 21168
= 21169 21608
refl 21166
law 21610
subst 21609 193 262 20448 21611
subst 21351 21535 21355 21607 21612
subst 21351 21355 21163 21534 21613
refl 21167
law 21615
subst 21350 21166 21163 21614 21616
subst 21172 21332 21173 21349 21617
subst 21172 21173 21164 21331 21618
subst 21171 21167 21164 21619 21616
+ 51 262
+ 51 21352
* 21621 21622
+ 51 3293
+ 51 21356
* 21624 21625
= 21626 1
+ 1 21361
+ 51 21628
+ 21622 21629
+ 5 21363
+ 51 21631
+ 21625 21632
= 21633 1
+ 21352 21629
+ 51 21635
+ 21356 21632
+ 51 21637
= 21638 262
= 21637 1
+ 21149 21629
+ 1 21641
+ 454 21632
+ 5 21643
= 21644 8
= 21643 1
+ 21149 21628
+ 51 21647
+ 454 21631
+ 51 21649
= 21650 262
= 21649 1
spec 21385 21361 21386
subst 21652 21379 21161 21390 21653
refl 21648
law 21655
subst 21651 21647 21161 21654 21656
spec 21221 21628 21228
subst 21646 21648 21189 21657 21658
refl 21642
law 21660
subst 21645 21641 21189 21659 21661
spec 21392 21629 21393
subst 21640 21642 21190 21662 21663
subst 21640 21190 21163 21191 21664
refl 21636
law 21666
subst 21639 21635 21163 21665 21667
+ 21625 1
+ 51 21391
= 21669 21670
spec 3297 21352 3298
spec 21671 21629 21672
subst 21634 21636 21164 21668 21673
* 51 21622
* 262 21622
+ 21675 21676
* 51 21625
* 3293 21625
+ 21678 21679
= 21680 1
+ 21622 21676
+ 21625 21679
= 21683 21669
= 21679 1
+ 1 21157
+ 21622 21686
+ 5 21174
+ 21625 21688
= 21689 1
+ 21352 21686
+ 51 21691
+ 21356 21688
+ 51 21693
= 21694 262
= 21693 1
+ 21149 21686
+ 1 21697
+ 454 21688
+ 5 21699
= 21700 8
spec 21385 21157 21386
refl 21698
law 21703
subst 21701 21697 21361 21702 21704
spec 21392 21686 21393
subst 21696 21698 21628 21705 21706
refl 21692
law 21708
subst 21695 21691 21628 21707 21709
spec 21671 21686 21672
subst 21690 21692 21629 21710 21711
* 1 21622
+ 21675 21713
* 5 21625
+ 21678 21715
= 21716 1
+ 21622 21713
+ 21625 21715
= 21719 21669
= 21715 1
+ 52 21434
+ 5390 21436
= 21723 1
+ 1 21434
+ 5 21436
= 21726 8
refl 21725
law 21728
subst 21727 21434 21157 21443 21729
+ 1 21436
= 21723 21731
refl 21722
law 21733
subst 21732 52 1 6664 21734
subst 21724 21725 21686 21730 21735
spec 18108 21352 18109
subst 21721 21722 21686 21736 21737
refl 21718
law 21739
subst 21720 21713 21686 21738 21740
+ 1 21715
= 21716 21742
= 21678 1
+ 19973 21475
+ 19973 21477
= 21746 1
+ 51 21475
+ 51 21477
= 21749 262
refl 21748
law 21751
subst 21750 21475 21352 21504 21752
= 21746 21508
refl 21745
law 21755
subst 21754 19973 51 19988 21756
subst 21747 21748 21622 21753 21757
spec 19995 21352 19996
subst 21744 21745 21622 21758 21759
refl 21714
law 21761
subst 21743 21675 21622 21760 21762
subst 21717 21718 21687 21741 21763
spec 3516 21622 21531
subst 21685 21714 21687 21764 21765
subst 21685 21687 21629 21712 21766
refl 21682
law 21768
subst 21684 21676 21629 21767 21769
+ 1 21679
= 21680 21771
refl 21677
law 21773
subst 21772 21675 21622 21760 21774
subst 21681 21682 21630 21770 21775
* 21624 1
+ 55 3514
= 21777 21778
spec 3517 262 3518
spec 21779 21622 21780
subst 21627 21677 21630 21776 21781
subst 21627 21630 21164 21674 21782
* 193 1
s 21784
* 21621 21785
* 21624 21154
= 21787 21777
= 21154 1
+ 21352 51
+ 21356 51
= 21791 1
+ 51 21149
+ 1 21793
spec 4826 21149 4828
+ 21149 51
+ 1 21796
+ 454 51
+ 5 21798
= 21799 8
= 21219 21556
spec 15 21149 2272
spec 21801 51 21802
refl 21797
law 21804
subst 21800 21796 21793 21803 21805
spec 21392 51 21393
subst 21792 21797 21794 21806 21807
subst 21792 21794 21622 21795 21808
s 21352
= 1 21791
+ 21352 0
s 21812
+ 21356 0
s 21814
= 21815 193
add0 21352
law 21817
refl 21813
law 21819
subst 21816 21812 21352 21818 21820
addS 21352 0
law 21822
subst 21792 21813 21810 21821 21823
refl 21790
law 21825
subst 21811 21790 21810 21824 21826
= 21154 193
= 21153 1
* 262 1
* 3293 5
= 21831 1
+ 55 21149
+ 287 454
= 21834 21556
refl 21833
law 21836
subst 21835 55 1 10960 21837
spec 3516 1 21531
subst 21832 21833 21352 21838 21839
= 21153 64
refl 21784
law 21842
subst 21841 193 262 20448 21843
subst 21829 21830 21352 21840 21844
refl 21785
law 21846
subst 21828 21784 21352 21845 21847
subst 21789 21810 21790 21827 21848
subst 21789 21790 21622 21809 21849
refl 21786
law 21851
subst 21788 21785 21622 21850 21852
* 1 21154
= 21155 21854
s 193
= 15074 1
+ 262 51
+ 3293 51
= 21859 1
+ 51 20429
+ 51 20403
= 21862 262
refl 21861
law 21864
subst 21863 20429 262 20431 21865
spec 3296 51 20425
subst 21860 21861 21621 21866 21867
s 262
= 1 21859
+ 262 0
s 21871
+ 3293 0
s 21873
= 21874 193
add0 262
law 21876
refl 21872
law 21878
subst 21875 21871 262 21877 21879
addS 262 0
law 21881
subst 21860 21872 21869 21880 21882
refl 21858
law 21884
subst 21870 21858 21869 21883 21885
= 15074 193
refl 21856
law 21888
subst 21887 193 262 20448 21889
subst 21857 21869 21858 21886 21890
subst 21857 21858 21621 21868 21891
* 21856 21785
refl 21893
law 21894
subst 21855 21856 21621 21892 21895
subst 21156 21786 21623 21853 21896
subst 21156 21623 21164 21783 21897
subst 21156 21164 21167 21620 21898
subst 21152 193 5 4531 21899
mp 21145 21146 21900
intro 21901
mp 21142 2272 21902
intro 21903
gen 21904
mp 196 4509 21905
intro 21906
dne 21907
intro 21908
gen 21909
mp 462 21136 21910
intro 21911
spec 198 1 2272
mp 192 21913 4445
intro 21914
gen 21915
mp 453 21912 21916
intro 21917
imp 440 89
all 21919
= 16736 17
imp 21921 89
all 21922
imp 21923 89
imp 21924 89
imp 718 21925
imp 21926 89
imp 21927 89
all 21928
imp 21929 89
* 193 5
spec 430 21931 2272
spec 21930 17 21932
imp 726 89
all 21934
imp 21935 89
spec 21934 1 2272
imp 16743 726
* 488 1
+ 21939 5
= 21940 619
imp 21941 89
all 21942
imp 21943 89
imp 21944 89
imp 14575 21945
imp 21946 89
imp 21947 14584
all 21948
= 433 626
imp 21950 89
all 21951
imp 21952 89
imp 21953 89
imp 311 21954
imp 21955 89
= 626 313
imp 21957 89
all 21958
imp 21959 89
imp 21960 89
imp 311 21961
imp 21962 89
imp 21956 21963
all 21964
all 21965
spec 444 112 2272
spec 21966 17 21967
spec 21949 5 21968
spec 21938 1 21969
mp 440 21970 2272
mp 320 21937 21971
intro 21972
mp 21936 2272 21973
intro 21974
gen 21975
mp 21920 21933 21976
intro 21977
dne 21978
gen 21979
gen 21980
gen 21981
mp 451 21918 21982
intro 21983
mp 439 2272 16882
intro 21985
dne 21986
mp 311 2272 21987
mp 437 2272 2272
intro 21989
intro 21990
mp 439 2272 21991
intro 21992
dne 21993
spec 571 1 2272
= 1 16895
subst 21996 433 127 2272 16903
subst 4169 433 313 16904 21997
mp 314 21995 21998
intro 21999
mp 573 2272 22000
intro 22001
gen 22002
mp 436 21994 22003
intro 22004
dne 22005
mp 317 21988 22006
intro 22007
intro 22008
gen 22009
gen 22010
gen 22011
gen 22012
mp 445 21984 22013
intro 22014
= 419 168
imp 22016 89
all 22017
imp 22018 89
imp 22019 89
imp 417 22020
imp 22021 89
imp 22022 89
all 22023
imp 22024 89
imp 429 22025
all 22026
= 4536 0
imp 22028 89
all 22029
imp 22030 89
imp 22031 89
imp 4535 22032
imp 22033 89
imp 22034 89
all 22035
imp 22036 89
ind 429
+ 58 0
= 22039 0
imp 22040 89
all 22041
imp 22042 89
imp 22043 89
imp 283 22044
imp 22045 89
spec 22035 0 2272
mp 283 2272 20373
* 193 0
+ 22049 0
= 22050 0
spec 22041 0 2272
* 6 0
+ 22053 0
= 22054 1
mul0 193
law 22056
add0 22049
law 22058
subst 22055 22049 0 22057 22059
mp 22051 22052 22060
intro 22061
mp 22043 22048 22062
intro 22063
mp 22046 22047 22064
intro 22065
mp 22037 22038 22066
+ 673 5
= 22068 413
imp 22069 89
all 22070
imp 22071 89
imp 22072 89
imp 4551 22073
imp 22074 89
imp 22075 89
all 22076
imp 22077 89
mp 423 2272 2272
intro 22079
intro 22080
mp 425 2272 22081
intro 22082
dne 22083
+ 8012 5
= 22085 256
imp 22086 89
all 22087
imp 22088 89
imp 22089 89
imp 4566 22090
imp 22091 89
imp 22092 89
all 22093
imp 22094 89
= 6 413
imp 22096 89
= 14782 256
imp 22098 89
all 22099
imp 22100 89
+ 673 168
= 22102 413
imp 22103 89
all 22104
imp 22105 89
imp 22106 89
imp 22101 22107
imp 22108 89
spec 22093 6 2272
imp 20402 89
= 14787 5
imp 22112 89
all 22113
imp 22114 89
imp 22111 22115
imp 2279 22116
spec 210 6 2272
spec 22117 413 22118
mp 16073 22119 2272
mp 22097 22120 2272
mp 22101 2272 22121
+ 418 6
= 22123 168
spec 22104 1 2272
+ 670 168
= 22126 1
s 419
s 16925
= 22129 193
refl 22128
law 22131
subst 22130 419 17 2272 22132
addS 418 5
law 22134
subst 22127 22128 168 22133 22135
mp 22124 22125 22136
intro 22137
mp 22106 22122 22138
intro 22139
mp 22109 22110 22140
intro 22141
mp 22095 2272 22142
intro 22143
+ 673 0
= 22145 413
imp 22146 89
all 22147
imp 22148 89
imp 22149 89
imp 4113 22150
imp 22151 89
spec 22093 0 2272
spec 283 112 2272
mp 4113 2272 22154
* 413 193
+ 22156 0
= 22157 168
spec 22147 193 2272
+ 17327 0
= 22160 1
+ 418 413
= 17172 1
+ 64 1
+ 64 168
= 22164 22165
= 1 256
= 1 168
refl 6
law 22169
subst 22168 6 413 2272 22170
refl 413
law 22172
subst 22167 413 6 22171 22173
+ 58 6
refl 22175
law 22176
subst 22166 6 413 22174 22177
subst 22163 22123 168 22136 22178
mulS 413 1
law 22180
add0 22156
law 22182
subst 22161 22156 22162 22181 22183
subst 22161 22162 168 22179 22184
mp 22158 22159 22185
intro 22186
mp 22149 22155 22187
intro 22188
mp 22152 22153 22189
intro 22190
mp 22095 2272 22191
intro 22192
mp 22097 22144 22193
intro 22194
dne 22195
mp 22095 2272 22196
intro 22197
gen 22198
mp 422 22084 22199
intro 22200
dne 22201
intro 22202
mp 425 2272 17064
intro 22204
dne 22205
mp 417 22203 22206
mp 22078 2272 22207
intro 22208
gen 22209
mp 428 2272 22210
intro 22211
dne 22212
intro 22213
gen 22214
mp 22027 22067 22215
gen 22216
mp 431 22015 22217
intro 22218
= 8 413
imp 22220 89
all 22221
imp 22222 89
imp 22223 398
imp 359 22224
all 22225
imp 22226 402
imp 22227 89
imp 22228 89
imp 359 22229
imp 22230 89
imp 22231 89
all 22232
imp 22233 89
imp 410 22234
all 22235
imp 216 89
all 22237
imp 22238 89
imp 22239 398
imp 359 22240
all 22241
imp 22242 200
imp 22243 89
imp 22244 89
imp 359 22245
imp 22246 89
imp 22247 89
all 22248
imp 22249 89
ind 410
= 59 168
imp 22252 89
all 22253
imp 22254 89
imp 22239 22255
imp 359 22256
all 22257
imp 102 89
imp 22258 22259
imp 22260 89
imp 22261 89
imp 283 22262
imp 22263 89
spec 22248 193 2272
= 262 0
imp 22266 89
all 22267
imp 22268 89
spec 181 0 2272
spec 4122 1 4123
spec 4121 0 22271
mp 359 22272 2272
mp 22239 22273 2272
mp 22269 22270 22274
intro 22275
dne 22276
intro 22277
intro 22278
gen 22279
mp 22258 2272 22280
mp 102 22281 16718
intro 22282
mp 22261 22048 22283
intro 22284
mp 22264 22265 22285
intro 22286
mp 22250 22251 22287
= 8 256
imp 22289 89
all 22290
imp 22291 89
imp 22292 398
imp 359 22293
all 22294
imp 737 89
imp 22295 22296
imp 22297 89
imp 22298 89
imp 359 22299
imp 22300 89
imp 22301 89
all 22302
imp 22303 89
* 5 168
= 262 22305
imp 22306 89
all 22307
imp 22308 89
= 59 4632
imp 22310 89
all 22311
imp 22312 89
imp 22223 22313
imp 359 22314
all 22315
= 113 22305
imp 22317 89
all 22318
imp 22319 89
imp 22320 89
imp 22316 22321
imp 22322 89
imp 22323 89
imp 22309 22324
imp 22325 89
spec 22302 21598 2272
spec 366 1 2272
spec 365 6 22328
mp 359 22329 2272
spec 283 5 2272
mp 4465 22330 22331
mp 22309 2272 22332
imp 22168 89
= 70 112
imp 22335 89
all 22336
imp 22337 89
= 70 148
imp 22339 89
all 22340
imp 22341 89
imp 22338 22342
spec 379 1 2272
spec 378 5 22344
spec 22343 168 22345
imp 478 523
imp 359 22347
spec 22348 1 2272
mp 359 22349 2272
spec 381 17 19703
spec 209 168 19701
mp 22223 22352 2272
mp 22334 22353 2272
mp 417 22351 22354
mp 394 22350 22355
mp 398 22346 22356
mp 22313 2272 22357
intro 22358
= 64 22305
spec 22311 5 2272
= 3837 4632
subst 4440 1 168 2272 4442
= 418 13001
spec 66 168 2272
spec 22364 5 22365
subst 22362 168 1 22363 22366
mp 22360 22361 22367
intro 22368
mp 22313 2272 22369
intro 22370
mp 22334 22359 22371
intro 22372
dne 22373
intro 22374
intro 22375
gen 22376
mp 22316 2272 22377
= 8 22305
imp 22379 89
all 22380
imp 22381 89
spec 15870 1 15871
spec 17556 21598 22383
mp 121 22384 2272
spec 389 1 2272
spec 388 6 22386
mp 4465 22387 22331
mp 22382 22385 22388
mp 22320 22378 22389
intro 22390
mp 22323 22333 22391
intro 22392
mp 22326 22327 22393
intro 22394
intro 22395
mp 121 2272 2272
intro 22397
intro 22398
mp 403 2272 22399
intro 22400
dne 22401
mp 121 22396 22402
intro 22403
mp 401 2272 2272
intro 22405
intro 22406
mp 403 2272 22407
intro 22408
dne 22409
mp 401 22404 22410
intro 22411
mp 404 2272 2272
intro 22413
intro 22414
mp 406 2272 22415
intro 22416
dne 22417
mp 404 22412 22418
intro 22419
mp 406 2272 16038
intro 22421
dne 22422
mp 359 22420 22423
intro 22424
mp 407 22425 2272
mp 22304 2272 22426
intro 22427
gen 22428
mp 409 2272 22429
intro 22430
dne 22431
intro 22432
gen 22433
mp 22236 22288 22434
gen 22435
mp 412 22219 22436
intro 22437
+ 4694 1
= 22439 69
imp 22440 89
all 22441
imp 22442 89
= 25 4694
imp 22444 89
all 22445
imp 22446 89
= 113 4696
imp 22448 89
all 22449
imp 22450 89
+ 4696 1
= 22452 5
imp 22453 89
all 22454
imp 22455 89
imp 22456 121
imp 22451 22457
spec 17557 5390 17558
spec 22458 59 22459
= 5 5390
imp 2186 121
spec 110 5 2272
spec 22462 5390 22463
= 1 4694
refl 5390
law 22466
subst 22465 5390 5 5395 22467
mp 22461 22464 22468
mp 22447 22460 22469
= 22452 148
imp 22471 89
all 22472
imp 22473 89
imp 359 22474
imp 3154 22475
= 147 2179
imp 22477 89
all 22478
imp 22479 89
imp 108 22480
imp 3158 22481
all 22482
= 3169 148
imp 22484 89
all 22485
imp 22486 89
imp 108 22487
imp 4165 22488
all 22489
all 22490
spec 157 5 2272
spec 22491 5 22492
spec 22483 51 22493
spec 22476 1 22494
mp 6374 22495 16067
mp 359 22496 2272
mp 22443 22470 22497
intro 22498
gen 22499
gen 22500
mp 390 22438 22501
intro 22502
+ 13054 1
= 22504 20403
imp 22505 89
all 22506
imp 22507 89
= 9298 18
imp 22509 89
all 22510
imp 22511 89
imp 22512 17554
all 22513
spec 166 5 2272
spec 22514 1 22515
spec 164 51 22516
= 169 20403
imp 22518 89
all 22519
imp 22520 89
= 22504 168
imp 22522 89
all 22523
imp 22524 89
+ 4718 1
= 22526 413
imp 22527 89
all 22528
imp 22529 89
= 22526 5
imp 22531 89
all 22532
imp 22533 89
imp 2279 22534
imp 22530 22535
+ 3303 1
= 22537 17
imp 22538 89
all 22539
imp 22540 89
= 22537 5
imp 22542 89
all 22543
imp 22544 89
imp 108 22545
imp 22541 22546
all 22547
spec 125 20403 2272
spec 22548 6 22549
spec 22536 20429 22550
= 20403 6
imp 20406 22534
spec 110 20403 2272
spec 22553 6 22554
subst 22168 6 3293 20418 22170
subst 20406 3293 6 22556 20404
mp 22552 22555 22557
mp 22525 22551 22558
= 7 20403
imp 22560 89
all 22561
imp 22562 89
imp 186 2279
imp 4177 22564
spec 6352 193 6353
spec 22565 20429 22566
mp 173 22567 2272
= 193 20429
imp 20428 186
spec 110 193 2272
spec 22570 20429 22571
subst 20432 20429 262 20431 20446
subst 20428 262 20429 22573 20448
mp 22569 22572 22574
mp 22563 22568 22575
mp 22521 22559 22576
mp 22508 22517 22577
intro 22578
gen 22579
gen 22580
mp 383 22503 22581
intro 22582
= 2832 463
imp 22584 89
all 22585
imp 22586 89
* 112 64
= 22588 69
spec 22585 64 2272
* 127 6828
= 22591 1
* 368 5
* 2179 17
= 22594 3837
refl 22593
law 22596
subst 22595 368 17 2272 22597
= 1 22594
spec 10260 1 10261
spec 11836 5 22600
subst 22599 22593 22588 22601 22597
subst 22592 22593 69 22598 22602
mp 22589 22590 22603
intro 22604
mp 22587 2272 22605
intro 22606
gen 22607
mp 371 2272 22608
intro 22609
dne 22610
intro 22611
gen 22612
gen 22613
gen 22614
mp 380 22583 22615
intro 22616
+ 19973 1
= 22618 69
imp 22619 89
all 22620
imp 22621 89
= 262 19973
imp 22623 89
all 22624
imp 22625 89
= 22618 5
imp 22627 89
all 22628
imp 22629 89
imp 22630 359
imp 22626 22631
spec 4122 19973 4123
spec 22632 59 22633
= 51 19973
= 51 1
imp 22636 359
spec 110 51 2272
spec 22637 19973 22638
= 1 19973
refl 19973
law 22641
subst 22640 19973 51 19988 22642
mp 22635 22639 22643
mp 22626 22634 22644
= 22618 148
imp 22646 89
all 22647
imp 22648 89
imp 359 22649
imp 600 22650
= 17609 2179
imp 22652 89
all 22653
imp 22654 89
imp 108 22655
imp 474 22656
all 22657
spec 17624 5 17625
spec 22658 51 22659
spec 22651 1 22660
mp 266 22661 2272
mp 359 22662 2272
mp 22622 22645 22663
intro 22664
intro 22665
gen 22666
gen 22667
mp 367 22617 22668
intro 22669
= 51 294
imp 22671 89
all 22672
imp 22673 89
imp 22674 89
imp 292 22675
imp 22676 89
= 51 313
imp 22678 89
all 22679
imp 22680 89
imp 22681 89
imp 311 22682
imp 22683 89
= 51 332
imp 22685 89
all 22686
imp 22687 89
imp 22688 89
imp 330 22689
imp 22690 89
imp 22684 22691
imp 305 22692
all 22693
all 22694
imp 22677 89
imp 22695 22696
imp 22697 89
imp 22698 89
imp 22677 22699
imp 22700 89
imp 22701 89
all 22702
imp 22703 89
spec 353 51 2272
s 19973
= 286 22706
imp 22707 89
all 22708
imp 22709 89
* 1 22706
+ 22711 51
= 51 22712
imp 22713 89
all 22714
imp 22715 89
imp 22716 89
imp 22710 22717
imp 22718 89
* 168 51
s 22720
= 7 22721
imp 22722 89
all 22723
imp 22724 89
* 1 22721
+ 22726 5
= 51 22727
imp 22728 89
all 22729
imp 22730 89
imp 22731 89
imp 22725 22732
imp 22733 89
* 324 51
s 22735
= 323 22736
imp 22737 89
all 22738
imp 22739 89
* 1 22736
+ 22741 321
= 51 22742
imp 22743 89
all 22744
imp 22745 89
imp 22746 89
imp 22740 22747
imp 22748 89
imp 22734 22749
imp 305 22750
all 22751
all 22752
imp 22719 89
imp 22753 22754
imp 22755 89
imp 22756 89
imp 22719 22757
imp 22758 89
spec 22702 51 2272
+ 285 0
= 22761 22706
spec 22708 0 2272
= 22761 1
= 1 22706
= 22706 1
= 22706 193
refl 22706
law 22768
subst 22767 19973 51 19988 22769
subst 22766 285 3489 3539 22770
subst 22765 22706 3489 22771 22769
+ 3489 0
add0 3489
law 22774
= 22761 20434
refl 22761
law 22777
subst 22776 285 3489 3539 22778
subst 22764 22773 3489 22775 22779
subst 22764 3489 22706 22772 22780
mp 22762 22763 22781
intro 22782
mp 22710 2272 22783
* 0 22706
+ 22785 51
= 51 22786
spec 22714 0 2272
= 1 22786
= 22786 1
+ 0 51
spec 3 51 2272
= 22786 20429
= 22785 1
* 0 3489
spec 49 3489 2272
= 22785 48
refl 22785
law 22798
subst 22797 22706 3489 22771 22799
subst 22794 22795 0 22796 22800
refl 22786
law 22802
subst 22793 22785 0 22801 22803
subst 22790 22791 51 22792 22804
subst 22789 22786 51 22805 22803
mp 22787 22788 22806
intro 22807
mp 22716 22784 22808
intro 22809
mp 22719 2272 22810
mp 22753 2272 16124
mp 22719 22812 22810
intro 22813
mp 22756 22811 22814
intro 22815
mp 22759 22760 22816
intro 22817
mp 22704 22705 22818
intro 22819
mp 355 22670 22820
intro 22821
gen 4471
mp 284 22822 22823
intro 22824
+ 4654 1
= 22826 148
imp 22827 89
all 22828
imp 22829 89
= 268 4654
imp 22831 89
all 22832
imp 22833 89
s 10264
+ 22835 1
= 22836 4875
imp 22837 89
all 22838
imp 22839 89
+ 4875 1
= 22841 5
imp 22842 89
all 22843
imp 22844 89
= 22836 5
imp 22846 89
all 22847
imp 22848 89
imp 22845 22849
imp 22840 22850
s 10266
+ 22852 1
= 22853 17
imp 22854 89
all 22855
imp 22856 89
= 22853 5
imp 22858 89
all 22859
imp 22860 89
imp 108 22861
imp 22857 22862
all 22863
spec 125 19815 2272
spec 22864 1533 22865
spec 22851 70 22866
+ 146 51
+ 22868 1
= 22869 4654
imp 22870 89
all 22871
imp 22872 89
= 268 22868
imp 22874 89
all 22875
imp 22876 89
+ 10264 51
= 22836 22878
imp 22879 89
all 22880
imp 22881 89
+ 22878 1
= 22883 5
imp 22884 89
all 22885
imp 22886 89
imp 22887 22849
imp 22882 22888
+ 148 51
spec 22864 22890 22865
spec 22889 1533 22891
= 19815 22890
= 267 1
imp 22894 22849
spec 110 19815 2272
spec 22895 22890 22896
= 1 22868
= 22868 1
spec 20681 51 20682
= 22868 20429
refl 22890
law 22902
subst 22901 148 4685 19254 22903
subst 22899 20020 19835 22900 22904
subst 22898 22890 19835 22905 22903
s 4685
+ 5364 51
= 1 22908
= 22908 1
+ 5364 0
s 22911
= 22912 193
add0 4685
law 22914
refl 20026
law 22916
subst 22913 20025 4685 22915 22917
addS 4685 0
law 22919
subst 22910 20026 22907 22918 22920
refl 20020
law 22922
subst 22909 20020 22907 22921 22923
= 267 193
refl 19815
law 22926
subst 22925 148 4685 19254 22927
subst 22894 22907 20020 22924 22928
subst 22894 20020 19835 22900 22929
subst 22894 19835 22890 22906 22930
mp 22893 22897 22931
mp 22877 22892 22932
+ 146 17
+ 22934 1
= 22935 4654
imp 22936 89
all 22937
imp 22938 89
= 22869 22934
imp 22940 89
all 22941
imp 22942 89
+ 10264 112
= 22883 22944
imp 22945 89
all 22946
imp 22947 89
+ 22944 1
= 22949 5
imp 22950 89
all 22951
imp 22952 89
imp 22953 22887
imp 22948 22954
+ 10266 51
+ 22956 1
= 22957 17
imp 22958 89
all 22959
imp 22960 89
= 22957 5
imp 22962 89
all 22963
imp 22964 89
imp 108 22965
imp 22961 22966
all 22967
+ 148 5
spec 125 22890 2272
spec 22968 22969 22970
spec 22955 1533 22971
= 147 146
imp 22973 89
all 22974
imp 22975 89
+ 10264 1
= 22977 10264
imp 22978 89
all 22979
imp 22980 89
+ 10264 5
= 22883 22982
imp 22983 89
all 22984
imp 22985 89
imp 359 22986
imp 22981 22987
+ 10266 1
= 22989 10266
imp 22990 89
all 22991
imp 22992 89
+ 10266 17
+ 22994 1
+ 10266 5
= 22995 22996
imp 22997 89
all 22998
imp 22999 89
imp 108 23000
imp 22993 23001
all 23002
+ 10684 1
= 23004 112
imp 23005 89
all 23006
imp 23007 89
+ 10684 17
+ 23009 1
= 23010 135
imp 23011 89
all 23012
imp 23013 89
imp 108 23014
imp 23008 23015
all 23016
all 23017
spec 144 148 2272
spec 23018 148 23019
spec 23003 51 23020
spec 22988 5 23021
spec 92 148 2272
mp 22976 23022 23023
mp 266 23024 2272
mp 22943 22972 23025
= 22969 1533
= 22934 1
imp 23028 22953
spec 110 22969 2272
spec 23029 1533 23030
= 1 4654
subst 23032 1533 5362 20957 20955
+ 4685 5
spec 20681 5 20682
= 22934 42
refl 22969
law 23037
subst 23036 148 4685 19254 23038
subst 23028 23034 5362 23035 23039
subst 23028 5362 1533 23033 23040
mp 23027 23031 23041
mp 22939 23026 23042
mp 22873 22933 23043
mp 22834 22867 23044
= 22841 2179
imp 23046 89
all 23047
imp 23048 89
imp 121 23049
imp 1559 23050
= 17282 2365
imp 23052 89
all 23053
imp 23054 89
imp 108 23055
imp 2487 23056
all 23057
= 1050 112
imp 23059 89
all 23060
imp 23061 89
= 17353 148
imp 23063 89
all 23064
imp 23065 89
imp 108 23066
imp 23062 23067
all 23068
all 23069
spec 157 413 2272
spec 23070 17 23071
spec 23058 5 23072
spec 23051 1 23073
mp 261 23074 2272
mp 108 23075 2272
mp 22830 23045 23076
intro 23077
intro 23078
intro 23079
gen 23080
gen 23081
gen 23082
gen 23083
mp 279 22825 23084
intro 23085
mp 186 2272 17403
intro 23087
dne 23088
intro 23089
gen 23090
gen 23091
mp 255 23086 23092
intro 23093
imp 4440 89
spec 209 5 19701
imp 402 394
spec 206 5 2272
spec 23097 1 23098
mp 200 23099 2272
mp 204 23096 23100
spec 22462 1 22463
subst 4440 1 5 2272 4442
mp 104 23102 23103
mp 108 2272 23104
intro 23105
mp 23095 23101 23106
intro 23107
gen 23108
gen 23109
mp 251 23094 23110
intro 23111
imp 1334 231
imp 132 191
imp 23114 89
imp 23113 23115
imp 23116 89
imp 23117 89
all 23118
imp 23119 89
spec 23118 1 2272
intro 2272
mp 235 2272 23122
mp 117 2272 2272
intro 23124
dne 23125
intro 23126
mp 236 23123 23127
intro 23128
mp 239 23121 23129
intro 23130
mp 23120 2272 23131
intro 23132
gen 23133
mp 203 23100 23134
intro 23135
dne 23136
mp 242 2272 23137
intro 23138
= 20434 5
imp 204 23140
imp 108 1914
imp 23142 89
imp 23141 23143
imp 23144 89
spec 240 0 2272
= 6402 1
spec 214 1 2272
spec 213 5 23148
mp 204 23149 2272
mp 108 23150 2272
subst 23147 1 5 23151 20438
intro 23152
mp 23141 2272 23153
mp 23142 23154 6337
intro 23155
mp 23145 23146 23156
intro 23157
mp 242 2272 23158
intro 23159
mp 200 23139 23160
intro 23161
dne 23162
gen 23163
gen 23164
mp 244 23112 23165
intro 23166
imp 117 89
= 221 220
* 112 193
= 220 23170
imp 23171 5592
imp 1334 23172
= 23170 221
imp 23174 2185
imp 17554 23175
all 23176
spec 226 5 2272
spec 23177 17 23178
spec 23173 1 23179
imp 22296 478
spec 206 17 2272
spec 23181 5 23182
mp 23168 23183 2272
mp 234 23180 23184
* 112 6
= 1 23186
refl 220
law 23188
subst 23187 220 221 2272 23189
mp 23169 23185 23190
subst 2146 5 17 23191 4433
mp 37 2272 23192
intro 23193
= 23170 220
imp 23195 5590
imp 132 23196
* 127 193
= 23198 221
imp 23199 3915
imp 15867 23200
all 23201
spec 226 17 2272
spec 23202 5 23203
spec 23197 1 23204
mp 117 23205 2272
mp 222 23206 2272
mp 37 2272 23207
intro 23208
mp 23168 23194 23209
intro 23210
dne 23211
intro 23212
gen 23213
gen 23214
gen 23215
mp 230 23167 23216
intro 23217
= 21598 0
= 127 128
= 1 3308
refl 4724
law 23222
subst 23221 4724 112 4728 23223
subst 23220 0 1 4443 23224
subst 6819 113 17 2272 23225
intro 23226
= 22164 0
= 10524 0
imp 23229 191
spec 218 64 2272
spec 23230 1 23231
+ 6828 5
= 23233 1
= 1 22305
mulS 1 5
law 23236
refl 21598
law 23238
subst 23235 21598 22164 23237 23239
subst 23234 21598 0 2272 23240
mp 23228 23232 23241
mp 191 23227 23242
intro 23243
+ 23186 21598
+ 23186 0
= 23245 23246
+ 1 22305
= 23248 20434
= 22305 0
imp 23249 23250
+ 1 4632
= 23252 13
= 4632 5
imp 23253 23254
all 23255
spec 46 21598 2272
spec 23256 0 23257
spec 23251 23186 23258
* 127 168
+ 23260 22305
= 23261 1
* 113 6
* 4658 168
= 23264 1
* 17 6
* 112 168
= 23267 1
+ 23260 0
= 1 23269
add0 23186
law 23271
refl 23246
law 23273
subst 23270 23246 23186 23272 23274
= 1 23260
refl 23186
law 23277
subst 23276 23186 23266 2272 23278
subst 23268 23186 23246 23275 23279
= 23264 1534
refl 23263
law 23282
subst 23281 113 17 2272 23283
subst 23265 23266 23246 23280 23284
+ 4685 112
+ 64 23286
+ 1 23287
= 1 23264
* 4756 3293
* 4759 13049
= 23291 1
+ 1 64
+ 23293 23286
+ 20659 1
+ 5 10524
= 23295 23296
spec 22 64 4838
spec 23297 23286 23298
* 1 3293
* 112 3293
+ 23300 23301
* 5 13049
* 127 13049
+ 23303 23304
= 23305 1
+ 23293 23301
+ 20659 23304
= 23308 23295
= 23304 1
+ 112 4685
spec 4719 4685 4720
+ 4696 148
* 127 51
+ 23314 146
= 23315 1
+ 112 148
+ 127 146
= 23318 128
refl 23317
law 23320
subst 23319 148 4685 19254 23321
= 23315 20945
spec 53 112 2272
refl 23313
law 23325
subst 23323 4696 112 23324 23326
subst 23316 23317 23311 23322 23327
* 127 262
+ 23314 2832
= 23329 23330
spec 20736 51 20737
spec 23331 5 23332
subst 23310 23313 23311 23328 23333
subst 23310 23311 23286 23312 23334
refl 23307
law 23336
subst 23309 23301 23286 23335 23337
+ 1 23304
= 23305 23339
= 23303 1
+ 52 64
+ 5390 6828
+ 1 6828
= 23343 23344
refl 23342
law 23346
subst 23345 52 1 6664 23347
spec 18108 5 18109
subst 23341 23342 23293 23348 23349
refl 23302
law 23351
subst 23340 23300 23293 23350 23352
subst 23306 23307 23294 23338 23353
spec 4796 3293 4798
subst 23292 23302 23294 23354 23355
subst 23292 23294 23288 23299 23356
* 4756 6
* 4759 168
= 23359 4794
refl 23358
law 23361
subst 23360 6 3293 20418 23362
subst 23281 113 4756 4862 23283
subst 23265 23358 23290 23363 23364
subst 23265 23290 23288 23357 23365
subst 23289 23263 23288 23366 23283
+ 23286 23293
+ 5364 127
+ 23369 20659
= 23370 1
+ 64 112
+ 1 23372
+ 4685 23373
+ 6828 127
+ 5 23375
+ 5364 23376
= 23377 1
+ 4685 23372
+ 1 23379
+ 5364 23375
+ 5 23381
= 23382 8
+ 5364 10524
+ 6828 5367
= 23384 23385
spec 20841 64 20842
spec 23386 112 23387
refl 23380
law 23389
subst 23383 23379 23287 23388 23390
spec 20841 1 20842
spec 19855 23372 23392
subst 23378 23380 23288 23391 23393
+ 112 23293
+ 4685 23395
+ 127 20659
+ 5364 23397
= 23398 5367
= 23397 1
+ 112 64
+ 1 23401
+ 127 6828
+ 5 23403
= 23404 8
spec 4719 64 4720
refl 23402
law 23407
subst 23405 23401 23372 23406 23408
spec 4770 64 18417
subst 23400 23402 23373 23409 23410
refl 23396
law 23412
subst 23399 23395 23373 23411 23413
+ 23369 1
+ 5364 128
= 23415 23416
+ 9765 5
+ 23418 1
= 23419 20837
all 23420
spec 23 4685 2272
spec 23421 112 23422
spec 23417 23293 23423
subst 23371 23396 23374 23414 23424
subst 23371 23374 23288 23394 23425
+ 23286 21598
+ 23369 22305
= 23428 23415
= 22305 1
= 22305 59
subst 23431 6 3293 20418 23239
subst 23430 23300 23293 23350 23432
refl 23427
law 23434
subst 23429 21598 23293 23433 23435
= 23261 23248
= 23260 1
= 23260 2832
subst 23439 6 3293 20418 23278
subst 23438 23301 23286 23335 23440
refl 23245
law 23442
subst 23437 23186 23286 23441 23443
subst 23262 23427 23368 23436 23444
subst 23262 23368 23288 23426 23445
subst 23262 23288 23263 23367 23446
subst 23262 23263 23246 23285 23447
mp 23247 23259 23448
mp 23219 23244 23449
mp 5590 2272 23450
intro 23451
gen 23452
mp 116 2272 23453
intro 23454
dne 23455
intro 23456
intro 23457
gen 23458
gen 23459
gen 23460
mp 227 23218 23461
intro 23462
+ 5 193
= 23464 0
= 193 0
imp 23465 23466
imp 217 23467
all 23468
= 20434 0
imp 23470 1914
ind 217
mp 23471 23472 6337
= 9 0
nz 8
law 23475
s 18
= 23477 1
+ 17 6
= 1 23479
addS 5 1
law 23481
refl 23464
law 23483
subst 23480 23464 9 23482 23484
subst 23478 23464 0 2272 23485
mp 23474 23476 23486
intro 23487
dne 23488
intro 23489
intro 23490
gen 23491
mp 23469 23473 23492
gen 23493
mp 219 23463 23494
intro 23495
spec 15055 1 15056
mp 108 23497 2272
mp 187 23498 2272
mp 186 6355 23499
mp 204 23500 2272
mp 6342 6343 23501
intro 23502
dne 23503
intro 23504
intro 23505
gen 23506
gen 23507
mp 215 23496 23508
intro 23509
mp 192 21913 2272
spec 259 1 2272
= 5612 1
= 1 133
refl 135
law 23515
subst 23514 135 17 2272 23516
subst 2127 17 135 23517 4482
= 5612 128
+ 112 193
+ 127 6
= 1 23521
= 23521 1
+ 112 262
+ 127 3293
= 23525 1
+ 51 113
+ 51 4658
= 23528 262
refl 23527
law 23530
subst 23529 113 4756 4862 23531
+ 127 262
+ 51 128
= 23533 23534
spec 18409 51 18410
spec 23535 1 23536
subst 23526 23527 4757 23532 23537
= 23521 128
refl 23520
law 23540
subst 23539 193 262 20448 23541
subst 23523 23524 4757 23538 23542
subst 23522 23520 4757 23543 23541
+ 4690 1
+ 3287 5
= 23546 1
+ 3287 1
= 23548 23534
spec 3297 112 3298
spec 23549 1 23550
subst 23547 23527 4757 23532 23551
= 5612 13
refl 767
law 23554
subst 23553 413 4690 4738 23555
subst 23513 23545 4757 23552 23556
subst 23513 4757 23520 23544 23557
subst 23519 193 5 4531 23558
subst 23513 135 17 23518 23559
mp 1291 23512 23560
intro 23561
mp 261 2272 23562
intro 23563
gen 23564
mp 196 23511 23565
intro 23566
dne 23567
mp 1294 2272 23568
intro 23569
= 112 113
= 1 4724
refl 6404
law 23573
subst 23572 6404 17 13061 23574
subst 23571 0 1 4443 23575
subst 3892 25 5 2272 23576
mp 37 2272 23577
intro 23578
dne 23579
mp 1294 2272 23580
intro 23581
mp 192 23570 23582
intro 23583
dne 23584
mp 1294 2272 23585
intro 23586
gen 23587
mp 107 2272 23588
intro 23589
dne 23590
intro 23591
intro 23592
gen 23593
gen 23594
mp 211 23510 23595
intro 23596
= 8 168
imp 23598 89
all 23599
imp 23600 89
imp 252 23601
all 23602
imp 206 23603
all 23604
imp 97 89
imp 23606 22239
all 23607
ind 206
mp 97 2272 4378
intro 23610
dne 23611
intro 23612
gen 23613
mp 23608 23609 23614
= 25 413
imp 23616 89
all 23617
imp 23618 89
spec 175 1 2272
spec 174 17 23620
spec 23181 1 2272
imp 737 4145
spec 175 17 2272
spec 23623 1 23624
mp 121 23625 2272
subst 4117 193 5 4531 23626
mp 1294 2272 23627
intro 23628
mp 402 23622 23629
mp 394 23621 23630
subst 22292 193 5 4531 23631
mp 23619 2272 23632
intro 23633
gen 23634
mp 196 23511 23635
intro 23636
dne 23637
mp 23601 2272 23638
intro 23639
spec 97 6 2272
subst 22223 0 1 4443 23641
mp 23601 2272 23642
intro 23643
mp 192 23640 23644
intro 23645
dne 23646
intro 23647
gen 23648
intro 23649
gen 23650
mp 23605 23615 23651
mp 207 23597 23652
intro 23653
imp 23466 89
= 6 193
imp 23656 89
all 23657
imp 23658 89
imp 23655 23659
imp 198 23660
all 23661
imp 1914 89
= 0 193
imp 23664 89
all 23665
imp 23666 89
imp 23663 23667
ind 198
mp 1914 2272 3808
intro 23670
dne 23671
intro 23672
mp 23668 23669 23673
= 193 193
spec 23657 1 2272
refl 193
law 23677
mp 23675 23676 23678
intro 23679
intro 23680
intro 23681
gen 23682
mp 23662 23674 23683
mp 199 23654 23684
intro 23685
spec 110 1 2272
spec 109 5 23687
subst 2146 5 1 2272 4433
mp 4440 23688 23689
mp 204 6356 23690
mp 6342 6343 23691
intro 23692
intro 23693
gen 23694
gen 23695
mp 190 23686 23696
intro 23697
nz 1
law 23699
= 23464 6402
+ 1 6
= 23702 20434
= 6 0
imp 23703 23704
+ 1 168
= 23706 13
= 168 5
imp 23707 23708
all 23709
spec 46 193 2272
spec 23710 0 23711
spec 23705 5 23712
= 23479 1
= 1 6404
refl 6402
law 23716
subst 23715 6402 5 6657 23717
subst 20387 5 6402 23718 2272
+ 17 3293
= 23720 1
+ 17 262
= 23722 20396
spec 18254 51 18255
spec 23723 1 23724
subst 23721 3295 20384 20394 23725
= 23479 25
subst 23727 193 262 20448 23484
subst 23714 4825 20384 23726 23728
subst 23714 20384 7 20423 23729
subst 23714 7 6402 23719 23730
mp 23701 23713 23731
mp 23466 23700 23732
mp 89 2272 23733
intro 23734
gen 23735
mp 179 2272 23736
intro 23737
dne 23738
intro 23739
gen 23740
mp 182 23698 23741
intro 23742
spec 4175 1 2272
+ 413 5
= 23745 193
= 1 135
refl 25
law 23748
subst 23747 25 5 2272 23749
subst 2146 5 25 23750 4433
= 23745 1
+ 51 42
s 25
s 135
= 1 23755
= 23755 1
+ 42 51
+ 5 112
+ 23759 51
= 23760 1
+ 1 13049
spec 4826 17 4828
+ 1 13054
+ 5 4718
= 23765 8
refl 23764
law 23767
subst 23766 13054 13049 13055 23768
+ 23759 1
= 23770 18252
spec 22 17 4838
spec 23771 51 23772
subst 23761 23764 23762 23769 23773
subst 23761 23762 23753 23763 23774
s 42
= 1 23760
+ 42 0
s 23778
+ 23759 0
s 23780
= 23781 193
add0 42
law 23783
refl 23779
law 23785
subst 23782 23778 42 23784 23786
addS 42 0
law 23788
subst 23761 23779 23776 23787 23789
refl 23758
law 23791
subst 23777 23758 23776 23790 23792
= 23755 193
spec 5433 1 5434
refl 23754
law 23796
subst 23794 25 42 23795 23797
subst 23757 23776 23758 23793 23798
subst 23757 23758 23753 23775 23799
subst 23756 23754 23753 23800 23797
+ 4690 5
= 23802 1
+ 51 135
= 23804 262
refl 20396
law 23806
subst 23805 25 42 23795 23807
= 23545 23527
spec 3297 17 3298
spec 23809 1 23810
subst 23803 20396 23753 23808 23811
= 23745 13
refl 169
law 23814
subst 23813 168 13049 13071 23815
subst 23752 20395 23753 23812 23816
subst 23752 23753 23754 23801 23817
subst 23746 25 5 23751 23818
mp 170 23744 23819
intro 23820
mp 4177 2272 23821
intro 23822
gen 23823
mp 107 2272 23824
intro 23825
dne 23826
intro 23827
gen 23828
gen 23829
mp 176 23743 23830
intro 23831
spec 130 1 2272
+ 113 5
= 23834 18
= 9298 113
= 4658 112
imp 23836 23837
= 15594 8
= 15593 5
imp 23839 23840
all 23841
spec 40 113 2272
spec 23842 17 23843
spec 23838 5 23844
+ 4658 17
= 23846 1
+ 1 23759
+ 133 5
= 1 23849
= 23849 1
+ 17 127
+ 23852 5
= 23853 1
+ 5 4756
spec 32 112 18270
+ 17 4658
= 23857 25
refl 18252
law 23859
subst 23858 113 4756 4862 23860
+ 23852 1
+ 17 128
= 23862 23863
spec 5372 112 5373
spec 23864 1 23865
subst 23854 18252 23855 23861 23866
subst 23854 23855 23848 23856 23867
= 23849 13
spec 4719 5 4720
refl 159
law 23871
subst 23869 135 23759 23870 23872
subst 23851 23770 23848 23868 23873
subst 23850 159 23848 23874 23872
+ 4756 5
+ 4759 17
= 23877 1
+ 1 135
+ 5 133
= 23880 8
refl 23879
law 23882
subst 23881 135 23759 23870 23883
spec 4837 5 4839
subst 23878 23879 23848 23884 23885
= 23846 42
refl 23834
law 23888
subst 23887 113 4756 4862 23889
subst 23847 23876 23848 23886 23890
subst 23847 23848 159 23875 23891
subst 23847 159 18 2272 23892
mp 23835 23845 23893
mp 114 23833 23894
intro 23895
mp 132 2272 23896
intro 23897
gen 23898
mp 162 2272 23899
intro 23900
dne 23901
intro 23902
gen 23903
gen 23904
gen 23905
mp 167 23832 23906
intro 23907
= 22977 146
imp 23909 89
all 23910
imp 23911 89
= 22989 10264
imp 23913 89
all 23914
imp 23915 89
+ 4685 2832
+ 10264 23917
= 23918 146
spec 23914 23917 2272
+ 5364 64
+ 10266 23921
= 23922 4315
= 1 17864
refl 582
law 23925
subst 23924 582 127 2272 23926
subst 3706 127 582 23927 4286
* 17864 5
+ 5364 23929
+ 10266 23930
* 17864 1
= 23931 23932
subst 4659 113 17 2272 4673
subst 2127 17 113 23934 4482
= 23931 1
+ 4685 9765
+ 4340 23937
+ 64 23938
* 582 113
* 17864 4658
= 1 23941
= 23941 1
* 3199 4756
+ 17 619
* 23945 4759
= 23946 1
+ 64 4685
+ 4340 9765
+ 23948 23949
+ 6828 5364
+ 7830 9782
+ 23951 23952
= 23953 1
+ 4685 23949
+ 64 23955
+ 5364 23952
+ 6828 23957
= 23958 10524
+ 5364 17938
+ 7830 5367
= 23960 23961
spec 20841 4340 20842
spec 23962 9765 23963
refl 23956
law 23965
subst 23959 23955 23938 23964 23966
+ 23951 1
= 23968 23385
spec 11420 4685 11421
spec 23969 23949 23970
subst 23954 23956 23939 23967 23971
* 5 4756
* 479 4756
+ 23973 23974
* 17 4759
* 619 4759
+ 23976 23977
= 23978 1
+ 23948 23974
+ 23951 23977
= 23981 23968
= 23977 1
+ 3708 10264
+ 3934 10266
= 23985 1
+ 4340 10264
+ 7830 10266
= 23988 17938
refl 23987
law 23990
subst 23989 10264 9765 10269 23991
+ 1 10266
= 23985 23993
refl 23984
law 23995
subst 23994 3708 4340 10314 23996
subst 23986 23987 23949 23992 23997
* 619 8
+ 3934 6811
= 23999 24000
spec 10388 1 10389
spec 24001 112 24002
subst 23983 23984 23949 23998 24003
refl 23980
law 24005
subst 23982 23974 23949 24004 24006
+ 1 23977
= 23978 24008
= 23976 1
+ 59 4685
+ 69 5364
= 24012 5393
refl 24011
law 24014
subst 24013 59 64 10537 24015
spec 72 112 10944
subst 24010 24011 23948 24016 24017
refl 23975
law 24019
subst 24009 23973 23948 24018 24020
subst 23979 23980 23950 24007 24021
* 23945 1
+ 70 6811
= 24023 24024
spec 5420 479 5421
spec 24025 4756 24026
subst 23947 23975 23950 24022 24027
subst 23947 23950 23939 23972 24028
* 3199 113
* 23945 4658
= 24031 24023
refl 24030
law 24033
subst 24032 113 4756 4862 24034
* 1 4658
= 23941 24036
spec 8977 5 8978
refl 23940
law 24039
subst 24037 582 3199 24038 24040
subst 23943 24030 23944 24035 24041
subst 23943 23944 23939 24029 24042
subst 23942 23940 23939 24043 24040
+ 4340 4685
+ 64 24045
+ 9765 24046
+ 7830 5364
+ 6828 24048
+ 9782 24049
= 24050 1
+ 9765 24045
+ 64 24052
+ 9782 24048
+ 6828 24054
= 24055 10524
= 24054 1
+ 9765 4685
+ 4340 24058
+ 9782 5364
+ 7830 24060
= 24061 17938
+ 9782 1
+ 1 9782
= 24063 24064
spec 15 9765 2272
spec 24065 4685 24066
refl 24059
law 24068
subst 24062 24058 23937 24067 24069
+ 9782 17938
+ 7830 24063
= 24071 24072
+ 9803 8
+ 9803 1
+ 5 24075
= 24074 24076
all 24077
spec 34 9765 2272
spec 24078 4340 24079
spec 24073 4685 24080
subst 24057 24059 23938 24070 24081
refl 24053
law 24083
subst 24056 24052 23938 24082 24084
+ 9782 10524
+ 6828 24063
= 24086 24087
spec 24078 64 24079
spec 24088 24045 24089
subst 24051 24053 23939 24085 24090
* 582 1
+ 4685 24092
+ 9765 24093
+ 9782 23930
= 24095 24063
= 23930 1
+ 64 4340
+ 4685 24098
+ 6828 7830
+ 5364 24100
= 24101 1
+ 4685 4340
+ 64 24103
+ 5364 7830
+ 6828 24105
= 24106 10524
spec 20681 4340 20682
refl 24104
law 24109
subst 24107 24103 24045 24108 24110
spec 23386 4340 23387
subst 24102 24104 24046 24111 24112
= 23930 5367
= 23929 1
* 3199 1
* 23945 5
= 24117 1
+ 59 3708
+ 69 3934
= 24120 1
+ 64 3708
+ 6828 3934
= 24123 10524
refl 24122
law 24125
subst 24124 3708 4340 10314 24126
= 24120 10958
refl 24119
law 24129
subst 24128 59 64 10537 24130
subst 24121 24122 24098 24127 24131
spec 24025 1 24026
subst 24118 24119 24098 24132 24133
= 23929 64
refl 24092
law 24136
subst 24135 582 3199 24038 24137
subst 24115 24116 24098 24134 24138
refl 24093
law 24140
subst 24114 24092 24098 24139 24141
subst 24097 24099 24046 24113 24142
refl 24094
law 24144
subst 24096 24093 24046 24143 24145
+ 1 23930
= 23931 24147
+ 10264 24093
refl 24149
law 24150
subst 24148 10264 9765 10269 24151
subst 23936 24094 24047 24146 24152
subst 23936 24047 23939 24091 24153
subst 23936 23939 23940 24044 24154
subst 23933 113 17 23935 24155
subst 23923 582 127 23928 24156
mp 23919 23920 24157
intro 24158
mp 23916 2272 24159
intro 24160
gen 24161
mp 116 2272 24162
intro 24163
dne 24164
mp 23912 2272 24165
intro 24166
gen 24167
mp 131 2272 24168
intro 24169
dne 24170
intro 24171
intro 24172
gen 24173
gen 24174
gen 24175
gen 24176
mp 158 23908 24177
intro 24178
+ 1204 1
= 24180 133
imp 24181 89
all 24182
imp 24183 89
+ 11681 1
= 24185 1204
imp 24186 89
all 24187
imp 24188 89
+ 1204 8
= 24190 133
spec 24187 8 2272
+ 11681 18
= 24193 4756
+ 17864 1
= 24193 24195
= 24193 1
+ 112 479
+ 5 24198
+ 1 24199
+ 582 113
+ 17864 4658
= 1 24202
= 24202 1
+ 3199 4756
+ 23945 4759
= 24206 1
+ 1 24198
+ 5 24208
spec 32 24198 18270
+ 479 4756
+ 5 24211
+ 619 4759
+ 17 24213
= 24214 25
= 24213 1
+ 1 1204
+ 5 11681
= 24218 8
spec 8977 112 8978
refl 24217
law 24221
subst 24219 1204 24198 24220 24222
spec 8846 1 8847
spec 3335 112 24224
subst 24216 24217 24208 24223 24225
refl 24212
law 24227
subst 24215 24211 24208 24226 24228
+ 23945 1
+ 17 1057
= 24230 24231
spec 5372 479 5373
spec 24232 4756 24233
subst 24207 24212 24209 24229 24234
subst 24207 24209 24200 24210 24235
+ 3199 113
+ 23945 4658
= 24238 24230
refl 24237
law 24240
subst 24239 113 4756 4862 24241
+ 1 4658
= 24202 24243
refl 24201
law 24245
subst 24244 582 3199 24038 24246
subst 24204 24237 24205 24242 24247
subst 24204 24205 24200 24236 24248
subst 24203 24201 24200 24249 24246
+ 24198 13
+ 127 619
+ 24252 5357
= 24253 1
+ 1 3199
+ 112 24255
+ 5 23945
+ 127 24257
= 24258 1
+ 112 3199
+ 1 24260
+ 127 23945
+ 5 24262
= 24263 8
+ 127 25
= 24265 23863
spec 18409 5 18410
spec 24266 479 24267
refl 24261
law 24269
subst 24264 24260 24199 24268 24270
spec 4770 3199 18417
subst 24259 24261 24200 24271 24272
+ 479 13
+ 112 24274
+ 619 5357
+ 127 24276
= 24277 128
= 24276 1
+ 1 582
+ 5 17864
= 24281 8
refl 24280
law 24283
subst 24282 582 3199 24038 24284
spec 3335 5 24224
subst 24279 24280 24255 24285 24286
refl 24275
law 24288
subst 24278 24274 24255 24287 24289
+ 24252 1
+ 127 1057
= 24291 24292
+ 582 1
= 24294 18406
all 24295
spec 23 112 2272
spec 24296 479 24297
spec 24293 13 24298
subst 24254 24275 24256 24290 24299
subst 24254 24256 24200 24273 24300
+ 24198 8
+ 24252 18
= 24303 24291
refl 24302
law 24305
subst 24304 8 13 18212 24306
+ 1 18
= 24193 24308
refl 24190
law 24310
subst 24309 1204 24198 24220 24311
subst 24197 24302 24251 24307 24312
subst 24197 24251 24200 24301 24313
subst 24197 24200 24201 24250 24314
subst 24196 113 17 23935 24315
subst 24194 582 127 23928 24316
mp 24191 24192 24317
intro 24318
mp 24189 2272 24319
intro 24320
gen 24321
mp 116 2272 24322
intro 24323
dne 24324
mp 24184 2272 24325
intro 24326
gen 24327
mp 131 2272 24328
intro 24329
dne 24330
intro 24331
intro 24332
gen 24333
gen 24334
gen 24335
gen 24336
mp 145 24179 24337
intro 24338
= 4768 17
spec 4163 8 2272
+ 479 18
= 24342 1
= 24342 13
= 1 15593
subst 24345 4658 112 2272 15706
subst 3637 112 4658 24346 6174
+ 1 4759
+ 15593 5
= 1 24349
= 24349 1
+ 15874 5
= 24352 1
+ 5 3236
spec 32 127 18270
+ 17 582
= 24356 25
refl 4769
law 24358
subst 24357 128 3236 3241 24359
+ 15874 1
+ 17 2094
= 24361 24362
spec 5372 127 5373
spec 24363 1 24364
subst 24353 4769 24354 24360 24365
subst 24353 24354 24348 24355 24366
= 24349 13
spec 3239 5 3240
refl 9298
law 24370
subst 24368 4658 4759 24369 24371
subst 24351 4836 24348 24367 24372
subst 24350 9298 24348 24373 24371
+ 127 13
+ 479 5357
= 24376 1
+ 5 15593
= 24378 8
refl 24243
law 24380
subst 24379 4658 4759 24369 24381
spec 3336 1 3337
spec 18408 5 24383
subst 24377 24243 24348 24382 24384
= 24342 2094
refl 4768
law 24387
subst 24386 8 13 18212 24388
subst 24343 24375 24348 24385 24389
subst 24343 24348 9298 24374 24390
subst 24344 4658 112 24347 24391
subst 24343 113 17 23935 24392
mp 24340 24341 24393
intro 24394
mp 4165 2272 24395
intro 24396
gen 24397
mp 116 2272 24398
intro 24399
dne 24400
mp 17554 2272 24401
intro 24402
gen 24403
mp 116 2272 24404
intro 24405
dne 24406
intro 24407
intro 24408
gen 24409
gen 24410
gen 24411
mp 126 24339 24412
intro 24413
spec 106 0 2272
= 6404 1
subst 24416 5 1 2272 6657
mp 23147 24415 24417
intro 24418
intro 24419
gen 24420
gen 24421
mp 111 24414 24422
intro 24423
= 20429 193
spec 100 51 2272
= 1 6
subst 24427 193 262 20448 23678
subst 20433 262 193 24428 20431
mp 24425 24426 24429
intro 24430
gen 24431
mp 103 24424 24432
intro 24433
spec 95 1 2272
mp 3 24435 3832
intro 24436
gen 24437
mp 98 24434 24438
intro 24439
= 20434 1
spec 90 0 2272
mp 24441 24442 20438
intro 24443
gen 24444
mp 93 24440 24445
intro 24446
* 69 193
* 17 221
= 24448 24449
imp 84 24450
all 24451
* 5 13080
= 1941 24453
ind 84
* 69 0
= 24456 1
* 5 0
* 17 0
= 24459 70
= 1 24458
mul0 1
law 24462
refl 13080
law 24464
subst 24461 13080 0 24463 24465
refl 24458
law 24467
subst 24460 0 13080 24466 24468
= 1 24459
mul0 5
law 24471
subst 24470 24458 0 24472 24468
subst 3799 24458 24453 24469 24473
mul0 59
law 24475
subst 24457 0 24453 24474 24476
mp 24454 24455 24477
* 463 6
= 24479 1
+ 82 69
* 463 5
+ 24482 463
= 24483 1
+ 83 69
+ 21078 463
= 24486 1
+ 59 5
* 17 24488
+ 69 17
* 112 24490
= 24491 368
= 1 23266
mulS 5 1
law 24494
refl 221
law 24496
subst 24493 221 24488 24495 24497
refl 24489
law 24499
subst 24492 24488 221 24498 24500
= 1 24491
* 112 2113
+ 21078 368
= 24503 24504
spec 4711 59 4712
spec 24505 5 24506
subst 24502 24489 24485 24507 24500
subst 24487 24489 24449 24501 24508
= 24483 20197
refl 24481
law 24511
subst 24510 82 83 2272 24512
subst 24484 24485 24449 24509 24513
mulS 69 1
law 24515
subst 24480 24481 24449 24514 24516
intro 24517
gen 24518
mp 24452 24478 24519
gen 24520
gen 24521
mp 87 24447 24522
intro 24523
* 4651 5
= 24525 1
* 1 18
* 5 4651
= 24528 1
+ 3837 64
+ 4685 6828
= 24531 1
+ 70 64
+ 148 6828
= 24534 4510
spec 66 1 2272
spec 65 5 24536
refl 24533
law 24538
subst 24535 64 59 24537 24539
= 24531 23344
spec 65 17 24536
refl 24530
law 24543
subst 24541 3837 70 24542 24544
subst 24532 24533 77 24540 24545
* 5 113
+ 4685 59
= 24547 24548
spec 73 17 18094
spec 24549 5 24550
subst 24529 24530 77 24546 24551
* 4651 1
* 1 4651
= 24553 24554
spec 66 18 2272
spec 24555 1 24556
subst 24526 24527 77 24552 24557
gen 24558
gen 24559
gen 24560
mp 81 24524 24561
intro 24562
* 17 23464
+ 69 220
= 24564 24565
imp 72 24566
all 24567
* 5 20434
+ 59 24458
= 24569 24570
ind 72
* 17 6402
= 24573 1
= 69 1
+ 59 0
+ 69 0
= 24577 2113
refl 24576
law 24579
subst 24578 0 24458 24473 24580
= 1 24577
add0 59
law 24583
subst 24582 24576 59 24584 24580
subst 24575 24576 24570 24581 24585
= 24573 70
refl 24569
law 24588
subst 24587 20434 1 20438 24589
subst 24574 59 24570 24586 24590
mp 24571 24572 24591
* 112 23479
= 24593 1
* 17 9
* 112 23477
= 24596 1
+ 68 17
* 112 18
+ 24599 112
= 24600 1
+ 71 17
+ 463 148
+ 24603 112
= 24604 1
+ 70 17
+ 69 24606
+ 148 112
+ 463 24608
= 24609 2203
mulS 17 1
law 24611
subst 23187 220 24606 24612 23189
refl 24607
law 24614
subst 24610 24606 220 24613 24615
+ 24603 1
+ 463 4510
= 24617 24618
+ 3896 1
+ 2169 8
= 24620 24621
all 24622
spec 23 69 2272
spec 24623 70 24624
spec 24619 17 24625
subst 24605 24607 24565 24616 24626
= 24600 4756
refl 24598
law 24629
subst 24628 68 71 2272 24630
subst 24601 24602 24565 24627 24631
mulS 17 8
law 24633
subst 24597 24598 24565 24632 24634
= 24593 368
refl 24564
law 24637
subst 24636 23464 9 23482 24638
subst 24594 24595 24565 24635 24639
intro 24640
gen 24641
mp 24568 24592 24642
gen 24643
gen 24644
mp 75 24563 24645
intro 24646
= 221 21931
imp 65 24648
all 24649
= 13080 48
ind 65
= 24458 1
subst 24653 0 48 5562 24463
mp 24651 24652 24654
= 23266 1
= 24490 1
+ 64 5
= 1 15071
spec 62 1 2272
spec 61 5 24660
refl 21931
law 24662
subst 24659 21931 24658 24661 24663
= 24490 42
refl 24488
law 24666
subst 24665 59 64 2272 24667
subst 24657 24658 21931 24664 24668
subst 24656 24488 21931 24669 24495
intro 24670
gen 24671
mp 24650 24655 24672
gen 24673
mp 67 24647 24674
intro 24675
* 6 193
+ 221 193
= 24677 24678
imp 61 24679
all 24680
+ 13080 0
= 22049 24682
ind 61
= 22053 1
+ 24458 0
= 1 24686
add0 13080
law 24688
refl 24682
law 24690
subst 24687 24682 13080 24689 24691
subst 3799 13080 24682 24692 24466
subst 24685 0 24682 24693 22057
mp 24683 24684 24694
* 168 6
= 24696 1
+ 321 168
= 24698 1
+ 60 6
+ 69 5
+ 24701 168
= 24702 1
+ 60 5
s 24704
+ 24701 17
s 24706
= 24707 1
+ 24488 1
s 24709
+ 24490 5
s 24711
= 24712 1
+ 24488 193
+ 24490 6
= 24715 23702
refl 24714
law 24717
subst 24716 24488 221 24498 24718
= 1 24715
addS 24488 1
law 24721
subst 24720 24714 24710 24722 24718
subst 24713 24714 24678 24719 24723
= 24707 193
+ 24701 1
+ 2113 5
= 24726 24727
+ 552 1
+ 2203 5
= 24729 24730
all 24731
spec 29 59 2272
spec 24732 1 24733
spec 24728 5 24734
refl 24705
law 24736
subst 24725 24704 24709 24735 24737
subst 24708 24710 24678 24724 24738
addS 60 5
law 24740
subst 24703 24705 24678 24739 24741
= 24698 23706
subst 24743 58 60 2272 22177
subst 24699 24700 24678 24742 24744
mulS 6 1
law 24746
subst 24697 22175 24678 24745 24747
intro 24748
gen 24749
mp 24681 24695 24750
gen 24751
mp 63 24676 24752
intro 24753
* 51 193
= 24755 193
imp 56 24756
all 24757
* 51 0
= 24759 0
ind 56
mul0 51
law 24762
mp 24760 24761 24763
* 51 6
= 24765 1
+ 55 51
+ 287 51
= 24768 1
+ 55 0
s 24770
+ 287 0
s 24772
= 24773 1
s 55
= 288 193
refl 24775
law 24777
subst 24776 55 1 2272 24778
= 24773 193
add0 55
law 24781
refl 24771
law 24783
subst 24780 24770 55 24782 24784
subst 24774 24775 193 24779 24785
addS 55 0
law 24787
subst 24769 24771 193 24786 24788
mulS 51 1
law 24790
subst 24766 24767 193 24789 24791
intro 24792
gen 24793
mp 24758 24764 24794
mp 57 24754 24795
intro 24796
= 5390 1
+ 13080 1
+ 24458 5
= 24800 1
= 24800 13
refl 24799
law 24803
subst 24802 13080 0 24463 24804
subst 24801 2 1 3832 24805
mulS 1 0
law 24807
subst 24798 24799 1 24806 24808
gen 24809
mp 54 24797 24810
intro 24811
* 0 193
= 24813 0
imp 49 24814
all 24815
* 0 0
= 24817 0
ind 49
mul0 0
law 24820
mp 24818 24819 24821
* 0 6
= 24823 1
+ 48 0
+ 3835 0
= 24826 1
add0 48
law 24828
subst 24827 48 0 2272 24829
mulS 0 1
law 24831
subst 24824 24825 0 24830 24832
intro 24833
gen 24834
mp 24816 24822 24835
mp 50 24812 24836
intro 24837
= 113 25
imp 24839 5590
= 128 8
imp 24841 3915
all 24842
spec 40 17 2272
spec 24843 5 24844
spec 24840 1 24845
= 135 1
= 23759 1
spec 14 5 20430
subst 24848 13 8 24849 2272
subst 24847 42 8 24850 23795
mp 36 24846 24851
intro 24852
gen 24853
gen 24854
gen 24855
mp 47 24838 24856
intro 24857
+ 17 193
= 24859 23464
imp 24860 37
imp 38 24861
all 24862
= 6402 20434
imp 24864 104
ind 38
subst 24416 20434 1 20438 2272
subst 2186 6402 1 24867 23718
intro 24868
mp 24865 24866 24869
= 23754 9
inj 25 8
law 24872
+ 112 6
= 24874 1
subst 24875 23464 9 23482 2272
= 1 24874
addS 17 1
law 24878
refl 24859
law 24880
subst 24877 24859 23754 24879 24881
subst 23757 24859 9 24876 24882
mp 24871 24873 24883
mp 36 2272 24884
intro 24885
intro 24886
gen 24887
mp 24863 24870 24888
gen 24889
gen 24890
mp 41 24858 24891
intro 24892
+ 112 18
= 24894 1
+ 4651 5
= 24896 1
+ 5357 1
+ 5359 1
= 24899 18664
spec 5372 17 5373
spec 24900 1 24901
= 24896 13
refl 19
law 24904
subst 24903 18 5357 5435 24905
subst 24897 24898 31 24902 24906
= 1 24896
+ 4651 1
= 24909 18663
spec 9300 5 9301
spec 24910 1 24911
subst 24908 19 20 24912 24905
subst 24895 19 31 24907 24913
gen 24914
gen 24915
gen 24916
mp 35 24893 24917
intro 24918
+ 17 13
+ 135 17
= 1 24921
spec 9300 1 9301
spec 5371 5 24923
refl 26
law 24925
subst 24922 26 24920 24924 24926
= 24894 113
refl 20
law 24929
subst 24928 8 13 18212 24930
subst 24895 24920 26 24927 24931
subst 24897 20 26 24932 24912
gen 24933
gen 24934
gen 24935
mp 30 24919 24936
intro 24937
+ 18 193
+ 17 23464
= 24939 24940
imp 21 24941
all 24942
+ 8 0
+ 5 20434
= 24944 24945
ind 21
+ 18 0
= 24948 1
= 18 25
= 1 6402
refl 20434
law 24952
subst 24951 20434 1 20438 24953
subst 24950 1 20434 24954 6184
add0 8
law 24956
subst 24949 8 24945 24955 24957
mp 24946 24947 24958
+ 4651 6
= 24960 1
s 19
s 24896
= 24963 1
s 20
s 24894
= 24966 1
+ 17 9
+ 112 23477
= 24969 113
refl 24968
law 24971
subst 24970 9 23464 23485 24972
= 1 24969
addS 17 8
law 24975
subst 24974 24968 24965 24976 24972
subst 24967 24968 24940 24973 24977
= 24963 193
refl 24962
law 24980
subst 24979 19 20 2272 24981
subst 24964 24965 24940 24978 24982
addS 18 1
law 24984
subst 24961 24962 24940 24983 24985
intro 24986
gen 24987
mp 24943 24959 24988
gen 24989
gen 24990
mp 24 24938 24991
intro 24992
= 23464 20379
imp 14 24994
all 24995
= 20434 2
ind 14
+ 0 5
= 1 24999
refl 2
law 25001
subst 25000 2 1 3832 25002
subst 23147 1 2 25003 20438
mp 24997 24998 25004
s 13
= 1 20382
spec 11 1 2272
spec 10 5 25008
subst 25007 20379 25006 25009 20450
= 23477 193
refl 9
law 25012
subst 25011 8 13 2272 25013
subst 23478 25006 20379 25010 25014
subst 23714 9 20379 25015 23482
intro 25016
gen 25017
mp 24996 25005 25018
gen 25019
mp 16 24993 25020
intro 25021
+ 6 193
s 23464
= 25023 25024
imp 10 25025
all 25026
+ 193 0
= 25028 20435
ind 10
+ 6 0
= 25031 1
subst 23656 1 20434 24954 23678
add0 193
law 25034
subst 25032 193 20435 25033 25035
mp 25029 25030 25036
+ 168 6
= 25038 1
s 7
s 20385
= 25041 1
s 9
s 23477
= 25044 193
refl 25043
law 25046
subst 25045 9 23464 23485 25047
= 25041 193
refl 25040
law 25050
subst 25049 7 9 2272 25051
subst 25042 25043 25024 25048 25052
addS 6 1
law 25054
subst 25039 25040 25024 25053 25055
intro 25056
gen 25057
mp 25027 25037 25058
gen 25059
mp 12 25022 25060
intro 25061
+ 0 193
= 25063 193
imp 3 25064
all 25065
+ 0 0
= 25067 0
ind 3
mp 25068 25069 6276
+ 0 6
= 25071 1
s 2
s 24999
= 25074 193
refl 25073
law 25076
subst 25075 2 1 2272 25077
addS 0 1
law 25079
subst 25072 25073 193 25078 25080
intro 25081
gen 25082
mp 25066 25070 25083
mp 4 25062 25084"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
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
noncomputable def part13 := take Peanis.Theory.pa part12.rest 5
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 7
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 2 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 5 result13
    (link Peanis.Theory.pa target part13.rest 7 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ n1)) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((((Nat.succ n1) + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ n1)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n5) = n0))))) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ n1))) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((Nat.succ n1) + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ n1))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (∃ n5 : Nat, ((n3 + n5) = n4))))))))))) :=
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
