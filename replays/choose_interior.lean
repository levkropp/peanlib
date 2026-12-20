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
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 4
+ 10 2
v n3
= 11 12
imp 13 6
all 14
imp 15 6
s 12
+ 17 2
= 18 4
imp 19 6
all 20
imp 21 6
= 2 0
imp 22 23
+ 4 2
= 25 12
imp 26 6
all 27
imp 28 6
v n5
+ 30 12
v n6
= 31 32
s 1
+ 34 2
v n1
* 1 36
s 37
= 35 38
imp 39 6
all 40
imp 41 6
* 2 38
+ 43 1
= 4 44
imp 45 6
all 46
imp 47 6
imp 48 6
imp 42 49
imp 50 6
v n11
= 11 52
imp 53 6
all 54
imp 55 6
s 36
+ 57 2
* 10 12
s 59
= 58 60
imp 61 6
all 62
imp 63 6
v n4
* 2 60
+ 66 36
= 65 67
imp 68 6
all 69
imp 70 6
imp 71 6
imp 64 72
imp 73 6
* 10 36
s 75
+ 76 2
s 10
* 78 12
s 79
= 77 80
imp 81 6
all 82
imp 83 6
* 2 80
+ 85 75
= 65 86
imp 87 6
all 88
imp 89 6
imp 90 6
imp 84 91
imp 92 6
imp 74 93
imp 56 94
all 95
all 96
s 30
+ 98 2
v n9
s 100
* 101 36
s 102
= 99 103
imp 104 6
all 105
imp 106 6
* 2 103
+ 108 30
= 4 109
imp 110 6
all 111
imp 112 6
imp 113 6
imp 107 114
imp 115 6
imp 116 6
imp 97 117
imp 118 6
imp 119 6
imp 51 120
imp 121 6
imp 122 6
all 123
imp 124 6
imp 125 6
all 126
imp 127 6
v n10
= 11 129
imp 130 6
all 131
imp 132 6
imp 133 94
all 134
all 135
s 65
+ 137 2
v n8
s 139
* 140 36
s 141
= 138 142
imp 143 6
all 144
imp 145 6
* 2 142
+ 147 65
= 4 148
imp 149 6
all 150
imp 151 6
imp 152 6
imp 146 153
imp 154 6
imp 155 6
imp 136 156
imp 157 6
imp 158 6
imp 51 159
imp 160 6
imp 161 6
all 162
imp 163 6
imp 164 6
all 165
imp 166 6
= 11 139
imp 168 6
all 169
imp 170 6
imp 171 94
all 172
all 173
s 32
* 175 36
s 176
= 18 177
imp 178 6
all 179
imp 180 6
* 2 177
+ 182 12
= 4 183
imp 184 6
all 185
imp 186 6
imp 187 6
imp 181 188
imp 189 6
imp 190 6
imp 174 191
imp 192 6
imp 193 6
imp 51 194
imp 195 6
imp 196 6
all 197
imp 198 6
imp 199 6
all 200
imp 201 6
* 36 2
* 203 65
= 204 4
imp 205 6
imp 202 206
imp 207 6
imp 208 6
imp 167 209
imp 210 6
imp 211 6
imp 128 212
imp 213 6
imp 214 6
imp 33 215
imp 216 6
imp 217 6
all 218
imp 219 6
imp 220 6
all 221
imp 222 6
imp 223 6
all 224
imp 225 6
imp 226 6
all 227
imp 228 6
imp 29 229
imp 230 6
imp 24 231
imp 232 6
= 35 36
imp 234 6
all 235
imp 236 6
imp 233 237
imp 16 238
imp 9 239
all 240
all 241
all 242"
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
+ 51 1
= 231 5
imp 232 89
all 233
imp 234 89
imp 235 197
all 236
= 0 0
imp 186 238
+ 127 112
v n5
= 240 241
s 51
+ 243 1
* 51 5
s 245
= 244 246
imp 247 89
all 248
imp 249 89
* 1 246
+ 251 51
= 17 252
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
v n10
= 169 260
imp 261 89
all 262
imp 263 89
* 168 112
s 265
= 7 266
imp 267 89
all 268
imp 269 89
* 1 266
+ 271 5
= 127 272
imp 273 89
all 274
imp 275 89
imp 276 89
imp 270 277
imp 278 89
* 168 5
s 280
+ 281 1
s 168
* 283 112
s 284
= 282 285
imp 286 89
all 287
imp 288 89
* 1 285
+ 290 280
= 127 291
imp 292 89
all 293
imp 294 89
imp 295 89
imp 289 296
imp 297 89
imp 279 298
imp 264 299
all 300
all 301
s 241
+ 303 1
v n8
s 305
* 306 5
s 307
= 304 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 241
= 17 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
imp 321 89
imp 302 322
imp 323 89
imp 324 89
imp 259 325
imp 326 89
imp 327 89
all 328
imp 329 89
imp 330 89
all 331
imp 332 89
v n9
= 169 334
imp 335 89
all 336
imp 337 89
imp 338 299
all 339
all 340
s 127
+ 342 1
v n7
s 344
* 345 5
s 346
= 343 347
imp 348 89
all 349
imp 350 89
* 1 347
+ 352 127
= 17 353
imp 354 89
all 355
imp 356 89
imp 357 89
imp 351 358
imp 359 89
imp 360 89
imp 341 361
imp 362 89
imp 363 89
imp 259 364
imp 365 89
imp 366 89
all 367
imp 368 89
imp 369 89
all 370
imp 371 89
= 169 305
imp 373 89
all 374
imp 375 89
imp 376 299
all 377
all 378
s 112
+ 380 1
v n6
s 382
* 383 5
s 384
= 381 385
imp 386 89
all 387
imp 388 89
* 1 385
+ 390 112
= 17 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 389 396
imp 397 89
imp 398 89
imp 379 399
imp 400 89
imp 401 89
imp 259 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
* 59 0
= 411 17
imp 412 89
imp 410 413
imp 414 89
imp 415 89
imp 372 416
imp 417 89
imp 418 89
imp 333 419
imp 420 89
imp 421 89
imp 242 422
imp 423 89
imp 424 89
all 425
imp 426 89
imp 427 89
all 428
imp 429 89
imp 430 89
all 431
imp 432 89
imp 433 89
all 434
imp 435 89
imp 204 436
imp 437 89
imp 239 438
imp 439 89
imp 186 440
all 441
all 442
= 169 0
imp 444 89
all 445
imp 446 89
imp 447 299
all 448
all 449
imp 259 89
imp 450 451
imp 452 89
imp 453 89
imp 259 454
imp 455 89
imp 456 89
all 457
imp 458 89
imp 459 89
all 460
imp 461 89
= 231 6
imp 463 89
all 464
imp 465 89
all 466
= 231 17
imp 468 89
all 469
imp 470 89
= 231 69
imp 472 89
all 473
imp 474 89
imp 235 475
imp 471 476
all 477
all 478
* 112 1
= 480 17
imp 481 89
all 482
imp 483 89
= 480 69
imp 485 89
all 486
imp 487 89
imp 484 488
all 489
all 490
all 491
imp 173 108
all 493
all 494
= 25 69
imp 496 89
all 497
imp 498 89
imp 235 499
all 500
all 501
= 8 112
imp 503 89
all 504
imp 505 89
= 59 17
imp 507 89
all 508
imp 509 89
imp 506 510
imp 235 511
all 512
imp 121 89
imp 513 514
imp 515 89
imp 516 89
imp 235 517
imp 518 89
imp 519 89
all 520
imp 521 89
all 522
all 523
= 7 380
imp 525 89
all 526
imp 527 89
* 380 1
+ 529 5
= 530 17
imp 531 89
all 532
imp 533 89
imp 534 89
imp 528 535
imp 536 89
imp 537 89
all 538
imp 539 89
all 540
all 541
* 266 1
+ 543 5
= 544 127
imp 545 89
all 546
imp 547 89
imp 548 89
imp 270 549
imp 550 89
imp 551 279
all 552
all 553
all 554
all 555
imp 279 89
all 557
imp 558 89
all 559
all 560
all 561
* 5 5
* 5 563
s 564
= 58 565
imp 566 89
all 567
imp 568 89
imp 235 569
all 570
* 112 17
* 572 59
* 148 70
= 573 574
all 575
all 576
all 577
all 578
= 231 127
imp 580 89
all 581
imp 582 89
= 8 127
imp 584 89
all 585
imp 586 89
= 59 241
imp 588 89
all 589
imp 590 89
imp 587 591
imp 235 592
all 593
= 25 112
imp 595 89
all 596
imp 597 89
= 7 17
imp 599 89
all 600
imp 601 89
* 168 241
s 603
* 604 5
* 380 241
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
imp 235 640
all 641
= 7 112
imp 643 89
all 644
imp 645 89
* 6 127
s 647
* 648 1
* 380 127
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
imp 471 663
all 664
all 665
s 529
+ 572 5
* 667 668
+ 17 669
* 1 668
+ 671 17
* 672 380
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
= 241 685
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
+ 241 5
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
= 231 112
imp 713 89
all 714
imp 715 89
= 59 127
imp 717 89
all 718
imp 719 89
imp 506 720
imp 235 721
all 722
= 5 685
imp 724 89
all 725
imp 726 89
imp 727 89
imp 683 728
imp 729 89
= 169 241
imp 731 89
all 732
imp 733 89
* 168 382
s 735
= 7 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 5
= 344 742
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
imp 506 766
imp 723 767
imp 716 768
all 769
all 770
all 771
all 772
imp 279 587
all 774
all 775
all 776
all 777
imp 200 602
all 779
all 780
= 343 303
imp 782 89
all 783
imp 784 89
* 342 5
+ 786 112
= 787 241
* 342 1
+ 789 17
= 790 241
imp 791 204
imp 788 792
imp 785 793
all 794
all 795
all 796
all 797
all 798
all 799
= 169 380
imp 801 89
all 802
imp 803 89
+ 529 17
= 805 127
imp 806 89
all 807
imp 808 89
imp 809 89
imp 804 810
imp 811 89
= 530 127
imp 813 89
all 814
imp 815 89
imp 816 89
imp 528 817
imp 818 89
imp 819 104
imp 812 820
all 821
all 822
all 823
all 824
imp 279 551
all 826
all 827
all 828
all 829
= 7 651
imp 831 89
all 832
imp 833 89
+ 684 5
= 241 835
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
imp 513 876
imp 235 877
all 878
all 879
all 880
all 881
s 786
= 381 883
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
= 169 382
imp 897 89
all 898
imp 899 89
* 168 344
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 305 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 279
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
* 168 305
s 933
= 7 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 5
= 334 940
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
= 241 861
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
imp 900 299
all 973
all 974
imp 896 89
imp 975 976
imp 977 89
imp 978 89
imp 259 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
= 169 383
imp 988 89
all 989
imp 990 89
imp 991 299
all 992
all 993
* 342 112
s 995
+ 996 1
s 342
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
imp 259 1017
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
+ 241 112
= 1033 382
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 299
all 1040
all 1041
s 334
* 1043 5
s 1044
= 304 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 241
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
imp 259 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 343 308
imp 1071 89
all 1072
imp 1073 89
+ 313 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 302 1083
imp 1084 89
imp 1085 89
imp 259 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 345 1
= 1097 382
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 382 1
= 1104 344
imp 1105 89
all 1106
imp 1107 89
+ 334 112
= 1109 260
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 299
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 304 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 241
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
imp 259 1139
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
imp 1152 299
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 343 1159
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
imp 259 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 305
= 1185 17
imp 1186 89
imp 410 1187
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
imp 410 1215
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
= 304 347
imp 1235 89
all 1236
imp 1237 89
+ 352 241
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 341 1247
imp 1248 89
imp 1249 89
imp 259 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 343 246
imp 1259 89
all 1260
imp 1261 89
+ 251 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 450 1271
imp 1272 89
imp 1273 89
imp 259 1274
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
imp 410 1285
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
= 381 246
imp 1318 89
all 1319
imp 1320 89
+ 251 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 450 1330
imp 1331 89
imp 1332 89
imp 259 1333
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
= 381 1000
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
imp 259 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 344
imp 1369 89
all 1370
imp 1371 89
imp 1372 299
all 1373
all 1374
* 303 5
s 1376
= 381 1377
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
imp 259 1394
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
= 343 1377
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
imp 259 1429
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
imp 410 1096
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
+ 380 17
= 1455 127
= 304 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 241
imp 1463 89
all 1464
imp 1465 89
+ 344 112
= 1467 305
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 299
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 304 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 241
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
imp 259 1495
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
imp 1507 299
all 1508
all 1509
s 260
* 1511 5
s 1512
= 343 1513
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
imp 259 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 241
= 1539 17
imp 1540 89
imp 410 1541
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
= 304 342
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 343 241
imp 1574 89
all 1575
imp 1576 89
+ 345 112
= 1578 305
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 299
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 343 1589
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
imp 259 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 410 1615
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
s 303
+ 1643 1
= 1644 342
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 306
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 299
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 304 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 241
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
imp 259 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 241 127
* 59 1686
= 1687 17
imp 1688 89
imp 410 1689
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
imp 987 235
all 1725
all 1726
= 381 17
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
= 343 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 382 112
= 1771 344
= 304 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 241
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
imp 259 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 343 1045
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
imp 259 1812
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
= 240 127
imp 372 1288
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
= 343 380
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 381 127
imp 1908 89
all 1909
imp 1910 89
+ 383 112
= 1912 344
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 299
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 343 1923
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
imp 259 1940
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
= 1973 380
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 381 342
imp 1979 89
all 1980
imp 1981 89
= 1912 345
= 304 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 241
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
imp 259 1999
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
imp 1756 235
imp 598 2043
all 2044
all 2045
all 2046
s 133
+ 2048 1
= 2049 135
imp 2050 89
all 2051
imp 2052 89
imp 108 2053
imp 1765 2054
all 2055
all 2056
all 2057
all 2058
= 17 0
imp 1648 2060
* 59 382
= 2062 17
imp 2063 89
imp 410 2064
imp 2065 89
imp 2066 89
imp 1614 2067
imp 2068 89
imp 2069 89
imp 1685 2070
imp 2071 89
imp 2072 89
imp 1650 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 785 2087
imp 2088 89
imp 2061 2089
imp 2090 89
= 17 8
imp 1642 2092
imp 1568 2093
imp 2091 2094
all 2095
all 2096
all 2097
all 2098
all 2099
= 113 342
imp 2101 89
all 2102
imp 2103 89
= 1973 112
imp 2105 89
all 2106
imp 2107 89
imp 2108 191
= 1771 345
imp 2007 1848
imp 2111 89
imp 2112 89
imp 2110 2113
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
imp 2124 89
all 2125
imp 2126 89
imp 2104 2127
imp 2128 89
imp 2109 2129
imp 2130 89
imp 2131 186
imp 1844 2132
imp 2104 2133
imp 716 2134
all 2135
all 2136
all 2137
all 2138
= 112 193
imp 2140 89
all 2141
hyp
spec 236 17 2143
imp 121 235
imp 716 2145
imp 108 235
imp 471 2147
all 2148
spec 125 51 2143
spec 2149 5 2150
spec 2146 17 2151
mp 471 2152 2143
= 25 168
imp 2154 89
all 2155
imp 2156 89
= 113 380
imp 2158 89
all 2159
imp 2160 89
= 381 5
imp 2162 89
all 2163
imp 2164 89
imp 2165 121
imp 2161 2166
= 128 17
imp 2168 89
all 2169
imp 2170 89
imp 108 853
imp 2171 2172
all 2173
spec 125 5 2143
spec 2174 6 2175
spec 2167 17 2176
spec 102 5 2143
mp 2157 2177 2178
mp 955 2179 2143
mp 598 2153 2180
mp 716 2144 2181
= 244 17
imp 2183 89
all 2184
imp 2185 89
= 169 127
imp 2187 89
all 2188
imp 2189 89
imp 2190 191
= 1467 241
imp 1538 1618
imp 2193 89
imp 2194 89
imp 333 2195
imp 2196 89
imp 2197 89
imp 2192 2198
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
imp 2171 2212
imp 2213 89
imp 2191 2214
imp 2215 89
imp 2216 89
all 2217
spec 2041 1 2143
spec 2040 17 2219
= 244 112
imp 2221 89
all 2222
imp 2223 89
= 244 6
imp 2225 89
all 2226
imp 2227 89
= 244 168
imp 2229 89
all 2230
imp 2231 89
= 244 5
imp 2233 89
all 2234
imp 2235 89
imp 186 2236
imp 2232 2237
imp 108 2236
imp 2186 2239
all 2240
spec 125 243 2143
spec 2241 193 2242
spec 2238 17 2243
imp 235 2228
spec 175 51 2143
spec 2245 1 2246
+ 241 1
= 2248 112
imp 2249 89
all 2250
imp 2251 89
= 381 241
imp 2253 89
all 2254
imp 2255 89
imp 2256 191
+ 305 112
= 2258 382
= 343 1478
imp 2260 89
all 2261
imp 2262 89
+ 1483 127
= 17 2264
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
imp 2263 2269
imp 2270 89
imp 2271 89
imp 1475 2272
imp 2273 89
imp 2274 89
imp 259 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 1618
imp 2284 89
imp 2285 89
imp 1070 2286
imp 2287 89
imp 2288 89
imp 2259 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2252 2303
imp 2304 89
imp 2257 2305
imp 2306 89
imp 2307 235
imp 2252 2308
= 25 127
imp 2310 89
all 2311
imp 2312 89
= 343 17
imp 2314 89
all 2315
imp 2316 89
imp 2317 191
= 1033 344
imp 1796 1735
imp 2320 89
imp 2321 89
imp 2319 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2313 2336
imp 2337 89
imp 2318 2338
imp 2339 89
imp 2340 235
imp 2313 2341
all 2342
spec 2046 5 2143
spec 2343 112 2344
spec 2309 1 2345
= 343 168
imp 2347 89
all 2348
imp 2349 89
= 304 6
imp 2351 89
all 2352
imp 2353 89
= 2248 5
imp 2355 89
all 2356
imp 2357 89
imp 2354 2358
spec 494 112 2143
spec 2359 5 2360
= 304 5
imp 2362 89
all 2363
imp 2364 89
subst 2365 127 6 2143 2143
mp 2350 2361 2366
mp 2171 2346 2367
mp 2216 2368 2143
mp 235 2247 2369
mp 2228 2244 2370
+ 283 1
= 2372 127
imp 2373 89
all 2374
imp 2375 89
imp 2376 2060
= 128 168
imp 2378 89
all 2379
imp 2380 89
= 1467 303
= 169 1511
imp 2383 89
all 2384
imp 2385 89
imp 2386 299
all 2387
all 2388
s 306
* 2390 5
s 2391
= 304 2392
imp 2393 89
all 2394
imp 2395 89
* 1 2392
+ 2397 241
= 17 2398
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
imp 2396 2403
imp 2404 89
imp 2405 89
imp 2389 2406
imp 2407 89
imp 2408 89
imp 259 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 1538 2067
imp 2418 89
imp 2419 89
imp 2417 2420
imp 2421 89
imp 2422 89
imp 2382 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2381 2437
imp 2438 89
imp 2377 2439
imp 2440 89
= 231 241
imp 2442 89
all 2443
imp 2444 89
= 2248 380
imp 2446 89
all 2447
imp 2448 89
imp 2256 1461
imp 2283 1544
imp 2451 89
imp 2452 89
imp 1070 2453
imp 2454 89
imp 2455 89
imp 2259 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2252 2470
imp 2471 89
imp 2450 2472
imp 2473 89
s 380
+ 2475 1
= 2476 241
imp 2477 89
all 2478
imp 2479 89
imp 2480 191
= 2258 383
= 304 1923
imp 2483 89
all 2484
imp 2485 89
+ 1928 241
= 17 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 2486 2492
imp 2493 89
imp 2494 89
imp 1920 2495
imp 2496 89
imp 2497 89
imp 259 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 2286
imp 2507 89
imp 2508 89
imp 2482 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2449 2523
imp 2524 89
imp 2481 2525
imp 2526 89
imp 2527 186
imp 2474 2528
imp 2449 2529
imp 2445 2530
= 231 382
imp 2532 89
all 2533
imp 2534 89
= 1104 342
imp 2536 89
all 2537
imp 2538 89
= 343 382
imp 2540 89
all 2541
imp 2542 89
imp 2543 1461
= 1104 127
imp 2545 89
all 2546
imp 2547 89
= 1109 344
imp 1184 1544
imp 2550 89
imp 2551 89
imp 1796 2552
imp 2553 89
imp 2554 89
imp 2549 2555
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
imp 2548 2569
imp 2570 89
imp 2544 2571
imp 2572 89
= 1973 382
imp 2574 89
all 2575
imp 2576 89
imp 2577 191
= 1109 345
imp 1184 1618
imp 2580 89
imp 2581 89
imp 2007 2582
imp 2583 89
imp 2584 89
imp 2579 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2539 2599
imp 2600 89
imp 2578 2601
imp 2602 89
imp 2603 186
imp 2573 2604
imp 2539 2605
imp 2535 2606
all 2607
= 113 303
imp 2609 89
all 2610
imp 2611 89
= 304 112
imp 2613 89
all 2614
imp 2615 89
imp 2616 1461
= 113 241
imp 2618 89
all 2619
imp 2620 89
= 1771 305
imp 1503 1823
imp 2623 89
imp 2624 89
imp 2622 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2621 2639
imp 2640 89
imp 2617 2641
imp 2642 89
= 1644 112
imp 2644 89
all 2645
imp 2646 89
imp 2647 191
= 1771 306
imp 1685 1848
imp 2650 89
imp 2651 89
imp 2649 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2612 2666
imp 2667 89
imp 2648 2668
imp 2669 89
imp 2670 186
imp 2643 2671
imp 2612 2672
imp 716 2673
all 2674
all 2675
spec 2138 5 2143
spec 2676 112 2677
spec 2608 1 2678
spec 2531 17 2679
mp 583 2680 2143
= 128 342
imp 2682 89
all 2683
imp 2684 89
= 2248 303
imp 2686 89
all 2687
imp 2688 89
imp 2365 2358
imp 2689 2690
= 1104 17
imp 2692 89
all 2693
imp 2694 89
= 1104 5
imp 2696 89
all 2697
imp 2698 89
imp 108 2699
imp 2695 2700
all 2701
spec 125 112 2143
spec 2702 380 2703
spec 2691 6 2704
spec 102 112 2143
mp 2685 2705 2706
mp 2350 2707 2366
mp 2381 2681 2708
mp 2216 2709 2143
= 7 241
imp 2711 89
all 2712
imp 2713 89
= 112 0
imp 2714 2715
= 2258 127
* 59 344
= 2718 17
imp 2719 89
imp 410 2720
imp 2721 89
imp 2722 89
imp 2283 2723
imp 2724 89
imp 2725 89
imp 1258 2726
imp 2727 89
imp 2728 89
imp 2717 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2358 2743
imp 2744 89
imp 2716 2745
imp 2746 89
subst 2747 127 6 2143 2143
mp 2441 2710 2748
mp 646 2371 2749
mp 2224 2143 2750
intro 2751
gen 2752
mp 2218 2220 2753
intro 2754
dne 2755
mp 2186 2143 2756
intro 2757
gen 2758
mp 2142 2182 2759
intro 2760
dne 2761
intro 2762
intro 2763
intro 2764
gen 2765
gen 2766
gen 2767
intro 2768
mp 716 2144 2143
+ 383 1
= 2771 17
imp 2772 89
all 2773
imp 2774 89
imp 2775 191
= 25 382
imp 2777 89
all 2778
imp 2779 89
= 1033 334
= 304 1159
imp 2782 89
all 2783
imp 2784 89
+ 1164 241
= 17 2786
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
imp 2785 2791
imp 2792 89
imp 2793 89
imp 1155 2794
imp 2795 89
imp 2796 89
imp 259 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 1735
imp 2806 89
imp 2807 89
imp 2781 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
imp 2780 2822
imp 2823 89
imp 2776 2824
imp 2825 89
imp 2826 89
all 2827
= 1097 17
imp 2829 89
all 2830
imp 2831 89
imp 2832 191
= 25 344
imp 2834 89
all 2835
imp 2836 89
= 1033 260
imp 1147 1735
imp 2839 89
imp 2840 89
imp 2838 2841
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
imp 2837 2855
imp 2856 89
imp 2833 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
spec 2041 127 2143
spec 2862 1 2863
+ 0 127
s 2865
+ 2866 1
= 2867 112
imp 2868 89
all 2869
imp 2870 89
= 343 2866
imp 2872 89
all 2873
imp 2874 89
+ 0 241
s 2876
= 304 2877
imp 2878 89
all 2879
imp 2880 89
+ 2877 1
= 2882 5
imp 2883 89
all 2884
imp 2885 89
imp 2886 2365
imp 2881 2887
= 2771 5
imp 2889 89
all 2890
imp 2891 89
imp 108 2892
imp 2775 2893
all 2894
s 1233
spec 125 380 2143
spec 2895 2896 2897
spec 2888 17 2898
= 380 2896
= 342 1
imp 2901 2365
spec 110 380 2143
spec 2902 2896 2903
+ 51 112
= 1 2866
= 2866 1
+ 112 51
+ 1 127
= 128 2909
spec 15 112 2143
spec 2910 51 2911
+ 127 51
= 1 2913
= 2913 1
+ 112 0
s 2916
+ 127 0
s 2918
= 2919 193
add0 112
law 2921
refl 2917
law 2923
subst 2920 2916 112 2922 2924
addS 112 0
law 2926
subst 2915 2917 380 2925 2927
refl 2908
law 2929
subst 2914 2908 380 2928 2930
= 2866 193
spec 3 112 2143
refl 2896
law 2934
subst 2932 1233 112 2933 2935
subst 2907 380 2908 2931 2936
subst 2907 2908 2905 2912 2937
subst 2906 2896 2905 2938 2935
subst 2901 2908 2905 2912 2931
subst 2901 2905 2896 2939 2940
mp 2900 2904 2941
mp 2875 2899 2942
+ 5 127
+ 2944 1
= 2945 112
imp 2946 89
all 2947
imp 2948 89
= 2867 2944
imp 2950 89
all 2951
imp 2952 89
+ 17 241
= 2882 2954
imp 2955 89
all 2956
imp 2957 89
+ 2954 1
= 2959 5
imp 2960 89
all 2961
imp 2962 89
imp 2963 2886
imp 2958 2964
+ 0 382
s 2966
+ 2967 1
= 2968 17
imp 2969 89
all 2970
imp 2971 89
= 2968 5
imp 2973 89
all 2974
imp 2975 89
imp 108 2976
imp 2972 2977
all 2978
+ 1 112
spec 125 2896 2143
spec 2979 2980 2981
spec 2965 17 2982
= 128 127
imp 2984 89
all 2985
imp 2986 89
= 2882 18
imp 2988 89
all 2989
imp 2990 89
imp 2358 2991
imp 471 2992
+ 0 17
s 2994
+ 2995 1
= 2996 135
imp 2997 89
all 2998
imp 2999 89
imp 108 3000
imp 716 3001
all 3002
all 3003
spec 2058 0 2143
spec 3004 1 3005
spec 3003 112 3006
spec 2993 112 3007
= 113 344
imp 3009 89
all 3010
imp 3011 89
= 1097 112
imp 3013 89
all 3014
imp 3015 89
imp 3016 191
= 1771 260
imp 1147 1848
imp 3019 89
imp 3020 89
imp 3018 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3012 3035
imp 3036 89
imp 3017 3037
imp 3038 89
imp 3039 235
imp 3012 3040
= 25 305
imp 3042 89
all 3043
imp 3044 89
+ 306 1
= 3046 17
imp 3047 89
all 3048
imp 3049 89
imp 3050 191
= 1033 1035
v n16
= 169 3053
imp 3054 89
all 3055
imp 3056 89
imp 3057 299
all 3058
all 3059
s 1148
* 3061 5
s 3062
= 304 3063
imp 3064 89
all 3065
imp 3066 89
* 1 3063
+ 3068 241
= 17 3069
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 3067 3074
imp 3075 89
imp 3076 89
imp 3060 3077
imp 3078 89
imp 3079 89
imp 259 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 1735
imp 3089 89
imp 3090 89
imp 3052 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3045 3105
imp 3106 89
imp 3051 3107
imp 3108 89
imp 3109 235
imp 3045 3110
all 3111
spec 2046 241 2143
spec 3112 5 3113
spec 3041 1 3114
= 381 6
imp 3116 89
all 3117
imp 3118 89
imp 3119 121
spec 494 5 2143
spec 3120 241 3121
= 8 345
imp 3123 89
all 3124
imp 3125 89
subst 3126 127 6 2143 2143
mp 991 3122 3127
mp 2780 3115 3128
mp 2826 3129 2143
mp 235 3008 3130
spec 92 112 2143
mp 2987 3131 3132
mp 2953 2983 3133
= 2980 17
= 2944 1
imp 3136 2963
spec 110 2980 2143
spec 3137 17 3138
= 1 112
= 2771 168
imp 3141 89
all 3142
imp 3143 89
imp 3144 2715
+ 303 112
= 3146 334
= 343 2392
imp 3148 89
all 3149
imp 3150 89
+ 2397 127
= 17 3152
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
imp 3151 3157
imp 3158 89
imp 3159 89
imp 2389 3160
imp 3161 89
imp 3162 89
imp 259 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3171 2723
imp 3172 89
imp 3173 89
imp 2805 3174
imp 3175 89
imp 3176 89
imp 3147 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 900 3191
imp 3192 89
imp 3145 3193
imp 3194 89
s 383
+ 3196 1
= 3197 168
imp 3198 89
all 3199
imp 3200 89
imp 3201 2060
= 3146 1043
= 169 3061
imp 3204 89
all 3205
imp 3206 89
imp 3207 299
all 3208
all 3209
s 1157
* 3211 5
s 3212
= 304 3213
imp 3214 89
all 3215
imp 3216 89
* 1 3213
+ 3218 241
= 17 3219
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
imp 3217 3224
imp 3225 89
imp 3226 89
imp 3210 3227
imp 3228 89
imp 3229 89
imp 259 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3171 2067
imp 3239 89
imp 3240 89
imp 3238 3241
imp 3242 89
imp 3243 89
imp 3203 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 991 3258
imp 3259 89
imp 3202 3260
imp 3261 89
s 345
+ 3263 1
= 3264 380
imp 3265 89
all 3266
imp 3267 89
imp 3268 2715
= 381 345
imp 3270 89
all 3271
imp 3272 89
= 1912 1511
s 1111
= 169 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 299
all 3280
all 3281
s 1120
* 3283 5
s 3284
= 304 3285
imp 3286 89
all 3287
imp 3288 89
* 1 3285
+ 3290 241
= 17 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3289 3296
imp 3297 89
imp 3298 89
imp 3282 3299
imp 3300 89
imp 3301 89
imp 259 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 1948 2723
imp 3311 89
imp 3312 89
imp 3310 3313
imp 3314 89
imp 3315 89
imp 3274 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3273 3330
imp 3331 89
imp 3269 3332
imp 3333 89
imp 3016 1461
imp 1147 1823
imp 3336 89
imp 3337 89
imp 3018 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3012 3352
imp 3353 89
imp 3335 3354
imp 3355 89
= 1097 380
imp 3357 89
all 3358
imp 3359 89
imp 3360 191
= 381 344
imp 3362 89
all 3363
imp 3364 89
= 1912 260
imp 1147 1951
imp 3367 89
imp 3368 89
imp 3366 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3365 3383
imp 3384 89
imp 3361 3385
imp 3386 89
= 112 8
imp 3387 3388
imp 3356 3389
imp 3334 3390
+ 2390 1
= 3392 342
imp 3393 89
all 3394
imp 3395 89
imp 3396 1102
= 343 306
imp 3398 89
all 3399
imp 3400 89
= 1578 1476
s 3053
= 169 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 299
all 3408
all 3409
s 3061
* 3411 5
s 3412
= 304 3413
imp 3414 89
all 3415
imp 3416 89
* 1 3413
+ 3418 241
= 17 3419
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
imp 3417 3424
imp 3425 89
imp 3426 89
imp 3410 3427
imp 3428 89
imp 3429 89
imp 259 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 1614 1190
imp 3439 89
imp 3440 89
imp 3438 3441
imp 3442 89
imp 3443 89
imp 3402 3444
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
imp 3401 3458
imp 3459 89
imp 3397 3460
imp 3461 89
= 3046 127
imp 3463 89
all 3464
imp 3465 89
imp 3466 1461
= 128 305
imp 3468 89
all 3469
imp 3470 89
= 1467 1035
imp 3088 1547
imp 3473 89
imp 3474 89
imp 3472 3475
imp 3476 89
imp 3477 89
all 3478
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
imp 3471 3489
imp 3490 89
imp 3467 3491
imp 3492 89
= 3046 342
imp 3494 89
all 3495
imp 3496 89
imp 3497 191
= 343 305
imp 3499 89
all 3500
imp 3501 89
= 1578 1035
imp 3088 1621
imp 3504 89
imp 3505 89
imp 3503 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3502 3520
imp 3521 89
imp 3498 3522
imp 3523 89
= 127 8
imp 3524 3525
imp 3493 3526
imp 3462 3527
all 3528
+ 1921 1
= 3530 303
imp 3531 89
all 3532
imp 3533 89
imp 3534 2060
= 304 1043
imp 3536 89
all 3537
imp 3538 89
+ 306 112
= 3540 1157
v n17
s 3542
= 169 3543
imp 3544 89
all 3545
imp 3546 89
imp 3547 299
all 3548
all 3549
s 3275
* 3551 5
s 3552
= 304 3553
imp 3554 89
all 3555
imp 3556 89
* 1 3553
+ 3558 241
= 17 3559
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
imp 3557 3564
imp 3565 89
imp 3566 89
imp 3550 3567
imp 3568 89
imp 3569 89
imp 259 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
= 343 1660
imp 3579 89
all 3580
imp 3581 89
+ 1665 127
= 17 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3582 3588
imp 3589 89
imp 3590 89
imp 1657 3591
imp 3592 89
imp 3593 89
imp 259 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 2067
imp 3603 89
imp 3604 89
imp 3578 3605
imp 3606 89
imp 3607 89
imp 3541 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3539 3622
imp 3623 89
imp 3535 3624
imp 3625 89
+ 1043 1
= 3627 241
imp 3628 89
all 3629
imp 3630 89
imp 3631 1461
= 2248 334
imp 3633 89
all 3634
imp 3635 89
= 2258 1156
= 169 3542
imp 3638 89
all 3639
imp 3640 89
imp 3641 299
all 3642
all 3643
* 3275 5
s 3645
= 304 3646
imp 3647 89
all 3648
imp 3649 89
* 1 3646
+ 3651 241
= 17 3652
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
imp 3650 3657
imp 3658 89
imp 3659 89
imp 3644 3660
imp 3661 89
imp 3662 89
imp 259 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 2453
imp 3672 89
imp 3673 89
imp 3637 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3636 3688
imp 3689 89
imp 3632 3690
imp 3691 89
= 3627 303
imp 3693 89
all 3694
imp 3695 89
imp 3696 191
= 304 334
imp 3698 89
all 3699
imp 3700 89
= 3540 1156
imp 3602 1618
imp 3703 89
imp 3704 89
imp 3671 3705
imp 3706 89
imp 3707 89
imp 3702 3708
imp 3709 89
imp 3710 89
all 3711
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
imp 3701 3722
imp 3723 89
imp 3697 3724
imp 3725 89
imp 3726 2092
imp 3692 3727
imp 3626 3728
all 3729
all 3730
+ 1587 1
= 3732 342
imp 3733 89
all 3734
imp 3735 89
imp 3736 2060
= 343 1511
imp 3738 89
all 3739
imp 3740 89
= 1578 1120
v n18
s 3743
= 169 3744
imp 3745 89
all 3746
imp 3747 89
imp 3748 299
all 3749
all 3750
s 3403
* 3752 5
s 3753
= 304 3754
imp 3755 89
all 3756
imp 3757 89
* 1 3754
+ 3759 241
= 17 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
imp 3758 3765
imp 3766 89
imp 3767 89
imp 3751 3768
imp 3769 89
imp 3770 89
imp 259 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 2070
imp 3780 89
imp 3781 89
imp 3742 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3741 3796
imp 3797 89
imp 3737 3798
imp 3799 89
+ 1511 1
= 3801 127
imp 3802 89
all 3803
imp 3804 89
imp 3805 1461
= 128 260
imp 3807 89
all 3808
imp 3809 89
= 1467 1119
= 169 3743
imp 3812 89
all 3813
imp 3814 89
imp 3815 299
all 3816
all 3817
* 3403 5
s 3819
= 304 3820
imp 3821 89
all 3822
imp 3823 89
* 1 3820
+ 3825 241
= 17 3826
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
imp 3824 3831
imp 3832 89
imp 3833 89
imp 3818 3834
imp 3835 89
imp 3836 89
imp 259 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 1547
imp 3846 89
imp 3847 89
imp 3811 3848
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
imp 3859 89
all 3860
imp 3861 89
imp 3810 3862
imp 3863 89
imp 3806 3864
imp 3865 89
= 3801 342
imp 3867 89
all 3868
imp 3869 89
imp 3870 191
= 343 260
imp 3872 89
all 3873
imp 3874 89
= 1578 1119
imp 3845 1621
imp 3877 89
imp 3878 89
imp 3876 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3875 3893
imp 3894 89
imp 3871 3895
imp 3896 89
imp 3897 2092
imp 3866 3898
imp 3800 3899
all 3900
all 3901
all 3902
spec 2099 241 2143
spec 3903 5 3904
spec 3731 17 3905
spec 3529 1 3906
spec 3391 112 3907
= 3264 5
imp 3909 89
all 3910
imp 3911 89
imp 3912 2715
= 240 1511
imp 372 2723
imp 3915 89
imp 3916 89
imp 3310 3917
imp 3918 89
imp 3919 89
imp 3914 3920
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
imp 3126 3934
imp 3935 89
imp 3913 3936
imp 3937 89
subst 3938 127 6 2143 2143
mp 3262 3908 3939
mp 2826 3940 2143
= 1097 5
imp 3942 89
all 3943
imp 3944 89
imp 3945 1102
= 8 344
imp 3947 89
all 3948
imp 3949 89
= 240 260
imp 372 1190
imp 3952 89
imp 3953 89
imp 1147 3954
imp 3955 89
imp 3956 89
imp 3951 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3950 3971
imp 3972 89
imp 3946 3973
imp 3974 89
subst 3975 127 6 2143 2143
mp 3195 3941 3976
refl 17
law 3978
subst 3140 17 2980 3977 3979
mp 3135 3139 3980
mp 2949 3134 3981
mp 2871 2943 3982
mp 1765 2143 3983
intro 3984
gen 3985
mp 2828 2864 3986
intro 3987
dne 3988
mp 1731 2143 3989
intro 3990
gen 3991
mp 2142 2770 3992
intro 3993
dne 3994
intro 3995
intro 3996
intro 3997
intro 3998
gen 3999
gen 4000
gen 4001
gen 4002
mp 2139 2769 4003
intro 4004
= 3197 303
imp 4006 89
all 4007
imp 4008 89
imp 4009 2715
= 304 383
imp 4011 89
all 4012
imp 4013 89
= 3540 1043
imp 3602 2723
imp 4016 89
imp 4017 89
imp 3238 4018
imp 4019 89
imp 4020 89
imp 4015 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4014 4035
imp 4036 89
imp 4010 4037
imp 4038 89
imp 4009 191
imp 3238 3705
imp 4041 89
imp 4042 89
imp 4015 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4014 4057
imp 4058 89
imp 4040 4059
imp 4060 89
= 112 1
imp 4061 4062
imp 4039 4063
= 3264 383
imp 4065 89
all 4066
imp 4067 89
imp 4068 1461
= 2771 345
imp 4070 89
all 4071
imp 4072 89
+ 1043 112
= 4074 1511
= 343 3213
imp 4076 89
all 4077
imp 4078 89
+ 3218 127
= 17 4080
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
imp 4079 4085
imp 4086 89
imp 4087 89
imp 3210 4088
imp 4089 89
imp 4090 89
imp 259 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 1544
imp 4100 89
imp 4101 89
imp 3310 4102
imp 4103 89
imp 4104 89
imp 4075 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4073 4119
imp 4120 89
imp 4069 4121
imp 4122 89
imp 4068 191
imp 4099 1618
imp 4125 89
imp 4126 89
imp 3310 4127
imp 4128 89
imp 4129 89
imp 4075 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4073 4144
imp 4145 89
imp 4124 4146
imp 4147 89
imp 4148 104
imp 4123 4149
all 4150
= 3392 112
imp 4152 89
all 4153
imp 4154 89
imp 4155 1461
= 113 306
imp 4157 89
all 4158
imp 4159 89
= 1771 1476
imp 3438 1823
imp 4162 89
imp 4163 89
imp 4161 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4160 4178
imp 4179 89
imp 4156 4180
imp 4181 89
imp 4155 191
imp 3438 1848
imp 4184 89
imp 4185 89
imp 4161 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4160 4200
imp 4201 89
imp 4183 4202
imp 4203 89
imp 4204 104
imp 4182 4205
all 4206
all 4207
spec 1874 342 2143
spec 4208 380 4209
spec 4151 17 4210
spec 4064 8 4211
mp 2091 4212 2143
= 2771 241
imp 4214 89
all 4215
imp 4216 89
imp 4217 2060
= 2248 382
imp 4219 89
all 4220
imp 4221 89
= 2258 334
imp 2283 2067
imp 4224 89
imp 4225 89
imp 2805 4226
imp 4227 89
imp 4228 89
imp 4223 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4222 4243
imp 4244 89
imp 4218 4245
imp 4246 89
= 2771 303
imp 4248 89
all 4249
imp 4250 89
imp 4251 191
= 304 382
imp 4253 89
all 4254
imp 4255 89
= 3540 334
imp 2805 3705
imp 4258 89
imp 4259 89
imp 4257 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4256 4274
imp 4275 89
imp 4252 4276
imp 4277 89
= 25 0
imp 4009 4279
+ 382 127
* 59 4281
= 4282 17
imp 4283 89
imp 410 4284
imp 4285 89
imp 4286 89
imp 3602 4287
imp 4288 89
imp 4289 89
imp 3238 4290
imp 4291 89
imp 4292 89
imp 4015 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4014 4307
imp 4308 89
imp 4280 4309
imp 4310 89
imp 4278 4311
imp 4247 4312
imp 1101 1461
imp 1147 2552
imp 4315 89
imp 4316 89
imp 1110 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 1108 4331
imp 4332 89
imp 4314 4333
imp 4334 89
= 1097 383
imp 4336 89
all 4337
imp 4338 89
imp 4339 191
= 2771 344
imp 4341 89
all 4342
imp 4343 89
= 4074 260
imp 1147 4127
imp 4346 89
imp 4347 89
imp 4345 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4344 4362
imp 4363 89
imp 4340 4364
imp 4365 89
imp 4068 216
imp 4099 1692
imp 4368 89
imp 4369 89
imp 3310 4370
imp 4371 89
imp 4372 89
imp 4075 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4073 4387
imp 4388 89
imp 4367 4389
imp 4390 89
imp 4366 4391
imp 4335 4392
all 4393
= 3046 112
imp 4395 89
all 4396
imp 4397 89
imp 4398 1461
= 113 305
imp 4400 89
all 4401
imp 4402 89
= 1771 1035
imp 3088 1823
imp 4405 89
imp 4406 89
imp 4404 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4403 4421
imp 4422 89
imp 4399 4423
imp 4424 89
= 3046 380
imp 4426 89
all 4427
imp 4428 89
imp 4429 191
= 381 305
imp 4431 89
all 4432
imp 4433 89
= 1912 1035
imp 3088 1951
imp 4436 89
imp 4437 89
imp 4435 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4434 4452
imp 4453 89
imp 4430 4454
imp 4455 89
= 3392 380
imp 4457 89
all 4458
imp 4459 89
imp 4460 216
= 381 306
imp 4462 89
all 4463
imp 4464 89
= 1912 1476
imp 3438 2010
imp 4467 89
imp 4468 89
imp 4466 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4465 4483
imp 4484 89
imp 4461 4485
imp 4486 89
imp 4456 4487
imp 4425 4488
all 4489
all 4490
spec 2036 127 2143
spec 4491 112 4492
spec 4394 5 4493
spec 4313 1 4494
mp 1568 4495 2143
mp 1642 4496 2143
mp 1716 4213 4497
intro 4498
intro 4499
intro 4500
gen 4501
gen 4502
gen 4503
gen 4504
gen 4505
mp 2100 4005 4506
intro 4507
+ 342 17
+ 4509 1
= 4510 135
imp 4511 89
all 4512
imp 4513 89
= 2049 4509
imp 4515 89
all 4516
imp 4517 89
s 1033
+ 4519 1
= 4520 3146
imp 4521 89
all 4522
imp 4523 89
+ 3146 1
= 4525 5
imp 4526 89
all 4527
imp 4528 89
= 4520 5
imp 4530 89
all 4531
imp 4532 89
imp 4529 4533
imp 4524 4534
s 4281
+ 4536 1
= 4537 17
imp 4538 89
all 4539
imp 4540 89
= 4537 5
imp 4542 89
all 4543
imp 4544 89
imp 108 4545
imp 4541 4546
all 4547
+ 380 5
s 135
spec 125 4550 2143
spec 4548 4549 4551
spec 4535 25 4552
= 4550 4549
= 2048 1
imp 4555 4533
spec 110 4550 2143
spec 4556 4549 4557
= 1 4509
s 128
= 343 4560
spec 11 112 2143
spec 4561 5 4562
refl 4549
law 4564
subst 4559 4549 4550 4563 4565
mp 4554 4558 4566
mp 4518 4553 4567
+ 127 5
= 4525 4569
imp 4570 89
all 4571
imp 4572 89
imp 121 4573
imp 1460 4574
+ 383 17
+ 4576 1
= 4577 698
imp 4578 89
all 4579
imp 4580 89
imp 108 4581
imp 4217 4582
all 4583
+ 345 17
+ 4585 1
= 4586 135
imp 4587 89
all 4588
imp 4589 89
imp 108 4590
imp 3016 4591
all 4592
all 4593
spec 144 380 2143
spec 4594 17 4595
spec 4584 5 4596
spec 4575 1 4597
mp 1765 4598 2143
mp 108 4599 2143
mp 4514 4568 4600
intro 4601
intro 4602
gen 4603
gen 4604
gen 4605
gen 4606
mp 2059 4508 4607
intro 4608
= 381 347
imp 4610 89
all 4611
imp 4612 89
+ 352 112
= 17 4614
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
imp 4613 4619
imp 4620 89
imp 4621 89
imp 341 4622
imp 4623 89
imp 4624 89
imp 259 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
spec 1031 112 2143
imp 410 89
all 4637
spec 1031 17 2143
= 0 127
imp 4640 89
= 2 241
imp 4642 89
all 4643
imp 4644 89
= 0 1
imp 4646 89
imp 4647 235
imp 97 4648
spec 210 0 2143
spec 4649 127 4650
spec 97 127 2143
mp 4645 4651 4652
= 0 17
imp 235 4647
spec 189 0 2143
spec 4655 17 4656
= 381 1513
imp 4658 89
all 4659
imp 4660 89
+ 1518 112
= 17 4662
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
imp 4661 4667
imp 4668 89
imp 4669 89
imp 1510 4670
imp 4671 89
imp 4672 89
imp 259 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 4681 235
spec 1726 382 2143
spec 4682 17 4683
mp 1070 4684 2143
mp 716 4657 4685
subst 3140 17 0 2143 3979
mp 4654 4686 4687
intro 4688
= 82 0
= 1 241
refl 127
law 4692
subst 4691 127 0 2143 4693
* 69 0
= 4695 1
* 64 0
mul0 64
law 4698
* 1 0
= 4695 4700
* 1 17
= 70 4702
spec 66 5 2143
spec 4703 1 4704
refl 411
law 4706
subst 4701 59 64 4705 4707
subst 4696 4697 0 4699 4708
subst 4690 0 127 4694 4709
* 69 241
= 1 4711
= 3046 344
imp 4713 89
all 4714
imp 4715 89
= 241 0
imp 4716 4717
+ 344 1
= 4719 305
imp 4720 89
all 4721
imp 4722 89
+ 260 112
= 4724 1035
= 343 1122
imp 4726 89
all 4727
imp 4728 89
+ 1127 127
= 17 4730
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
imp 4729 4735
imp 4736 89
imp 4737 89
imp 1118 4738
imp 4739 89
imp 4740 89
imp 259 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
* 59 334
= 4750 17
imp 4751 89
imp 410 4752
imp 4753 89
imp 4754 89
imp 4749 4755
imp 4756 89
imp 4757 89
imp 3088 4758
imp 4759 89
imp 4760 89
imp 4725 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4723 4775
imp 4776 89
imp 4718 4777
imp 4778 89
= 4281 344
= 2771 1513
imp 4781 89
all 4782
imp 4783 89
+ 1518 382
= 17 4785
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 4784 4790
imp 4791 89
imp 4792 89
imp 1510 4793
imp 4794 89
imp 4795 89
imp 259 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
* 70 241
= 4805 112
imp 4633 4806
imp 1070 4807
imp 4804 4808
imp 4780 4809
imp 4779 4810
= 3627 305
imp 4812 89
all 4813
imp 4814 89
= 382 0
imp 4815 4816
+ 305 1
= 4818 334
imp 4819 89
all 4820
imp 4821 89
+ 1035 112
= 4823 1156
= 343 3063
imp 4825 89
all 4826
imp 4827 89
+ 3068 127
= 17 4829
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
imp 4828 4834
imp 4835 89
imp 4836 89
imp 3060 4837
imp 4838 89
imp 4839 89
imp 259 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
* 59 260
= 4849 17
imp 4850 89
imp 410 4851
imp 4852 89
imp 4853 89
imp 4848 4854
imp 4855 89
imp 4856 89
imp 3671 4857
imp 4858 89
imp 4859 89
imp 4824 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4822 4874
imp 4875 89
imp 4817 4876
imp 4877 89
+ 344 241
= 4879 305
= 1097 1478
imp 4881 89
all 4882
imp 4883 89
+ 1483 344
= 17 4885
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 4884 4890
imp 4891 89
imp 4892 89
imp 1475 4893
imp 4894 89
imp 4895 89
imp 259 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
= 381 308
imp 4905 89
all 4906
imp 4907 89
+ 313 112
= 17 4909
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 4908 4914
imp 4915 89
imp 4916 89
imp 302 4917
imp 4918 89
imp 4919 89
imp 259 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
= 2062 127
imp 4928 4929
imp 1538 4930
imp 4904 4931
imp 4880 4932
imp 4878 4933
all 4934
= 3801 334
imp 4936 89
all 4937
imp 4938 89
= 344 0
imp 4939 4940
+ 334 1
= 4942 260
imp 4943 89
all 4944
imp 4945 89
+ 1156 112
= 4947 1119
= 343 3646
imp 4949 89
all 4950
imp 4951 89
+ 3651 127
= 17 4953
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
imp 4952 4958
imp 4959 89
imp 4960 89
imp 3644 4961
imp 4962 89
imp 4963 89
imp 259 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
* 59 1035
= 4973 17
imp 4974 89
imp 410 4975
imp 4976 89
imp 4977 89
imp 4972 4978
imp 4979 89
imp 4980 89
imp 3845 4981
imp 4982 89
imp 4983 89
imp 4948 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4946 4998
imp 4999 89
imp 4941 5000
imp 5001 89
+ 305 382
= 5003 334
= 381 1045
imp 5005 89
all 5006
imp 5007 89
+ 1050 112
= 17 5009
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
imp 5008 5014
imp 5015 89
imp 5016 89
imp 1042 5017
imp 5018 89
imp 5019 89
imp 259 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5028 2719
imp 2283 5029
imp 2805 5030
imp 5004 5031
imp 5002 5032
all 5033
all 5034
+ 1476 1
= 5036 260
imp 5037 89
all 5038
imp 5039 89
= 305 0
imp 5040 5041
+ 260 1
= 5043 1035
imp 5044 89
all 5045
imp 5046 89
+ 1119 112
= 5048 1148
v n19
= 169 5050
imp 5051 89
all 5052
imp 5053 89
imp 5054 299
all 5055
all 5056
* 3543 5
s 5058
= 304 5059
imp 5060 89
all 5061
imp 5062 89
* 1 5059
+ 5064 241
= 17 5065
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
imp 5063 5070
imp 5071 89
imp 5072 89
imp 5057 5073
imp 5074 89
imp 5075 89
imp 259 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
= 343 3820
imp 5085 89
all 5086
imp 5087 89
+ 3825 127
= 17 5089
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
imp 5088 5094
imp 5095 89
imp 5096 89
imp 3818 5097
imp 5098 89
imp 5099 89
imp 259 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
* 59 1156
= 5109 17
imp 5110 89
imp 410 5111
imp 5112 89
imp 5113 89
imp 5108 5114
imp 5115 89
imp 5116 89
imp 5084 5117
imp 5118 89
imp 5119 89
imp 5049 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5047 5134
imp 5135 89
imp 5042 5136
imp 5137 89
imp 410 1186
imp 1184 5139
imp 1147 5140
imp 1110 5141
imp 5138 5142
all 5143
all 5144
all 5145
+ 1157 1
= 5147 1035
imp 5148 89
all 5149
imp 5150 89
imp 5151 1102
+ 1035 1
= 5153 1156
imp 5154 89
all 5155
imp 5156 89
+ 1148 112
= 5158 1111
v n20
= 169 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 299
all 5165
all 5166
* 3744 5
s 5168
= 304 5169
imp 5170 89
all 5171
imp 5172 89
* 1 5169
+ 5174 241
= 17 5175
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
imp 5173 5180
imp 5181 89
imp 5182 89
imp 5167 5183
imp 5184 89
imp 5185 89
imp 259 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
= 343 5059
imp 5195 89
all 5196
imp 5197 89
+ 5064 127
= 17 5199
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
imp 5198 5204
imp 5205 89
imp 5206 89
imp 5057 5207
imp 5208 89
imp 5209 89
imp 259 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 1190
imp 5219 89
imp 5220 89
imp 5194 5221
imp 5222 89
imp 5223 89
imp 5159 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5157 5238
imp 5239 89
imp 5152 5240
imp 5241 89
imp 4749 1443
imp 3088 5243
imp 4725 5244
imp 5242 5245
all 5246
all 5247
all 5248
all 5249
+ 1120 1
= 5251 382
imp 5252 89
all 5253
imp 5254 89
imp 5255 1102
= 1104 1119
imp 5257 89
all 5258
imp 5259 89
= 1109 3053
v n21
= 169 5262
imp 5263 89
all 5264
imp 5265 89
imp 5266 299
all 5267
all 5268
s 5050
* 5270 5
s 5271
= 304 5272
imp 5273 89
all 5274
imp 5275 89
* 1 5272
+ 5277 241
= 17 5278
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
imp 5276 5283
imp 5284 89
imp 5285 89
imp 5269 5286
imp 5287 89
imp 5288 89
imp 259 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 1193
imp 5298 89
imp 5299 89
imp 5261 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5260 5314
imp 5315 89
imp 5256 5316
imp 5317 89
= 1033 1156
imp 3671 1444
imp 5319 5320
imp 5318 5321
all 5322
all 5323
all 5324
all 5325
all 5326
spec 1453 382 2143
spec 5327 241 5328
spec 5250 127 5329
spec 5146 112 5330
spec 5035 17 5331
spec 4935 5 5332
spec 4811 1 5333
mp 1214 5334 2143
mp 1034 5335 2143
mp 1070 5336 2143
mp 1094 5337 2143
mp 410 5338 2143
refl 1095
law 5340
subst 4712 1095 17 5339 5341
subst 4062 1095 0 4710 5342
mp 2060 4689 5343
intro 5344
refl 0
law 5346
subst 191 0 127 2143 5347
mp 1102 5345 5348
intro 5349
mp 4641 4653 5350
mp 2445 2143 5351
intro 5352
gen 5353
mp 4638 4639 5354
intro 5355
dne 5356
mp 583 2143 5357
intro 5358
gen 5359
mp 4635 4636 5360
intro 5361
dne 5362
mp 716 2143 5363
intro 5364
gen 5365
mp 4635 4636 5366
intro 5367
dne 5368
mp 471 2143 5369
intro 5370
gen 5371
mp 597 2143 5372
intro 5373
dne 5374
intro 5375
intro 5376
gen 5377
gen 5378
gen 5379
mp 2047 4609 5380
intro 5381
= 2476 17
imp 5383 89
all 5384
imp 5385 89
imp 5386 191
= 25 380
imp 5388 89
all 5389
imp 5390 89
= 1033 383
imp 2506 1735
imp 5393 89
imp 5394 89
imp 5392 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
imp 5391 5409
imp 5410 89
imp 5387 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
all 5416
imp 2041 5417
all 5418
imp 471 191
imp 4279 89
all 5421
imp 5422 89
= 1033 0
= 304 246
imp 5425 89
all 5426
imp 5427 89
+ 251 241
= 17 5429
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
imp 5428 5434
imp 5435 89
imp 5436 89
imp 450 5437
imp 5438 89
imp 5439 89
imp 259 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 5448 1735
imp 5449 89
imp 5450 89
imp 5424 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5423 5465
imp 5466 89
imp 5420 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
all 5472
ind 2041
imp 235 238
imp 216 89
all 5476
imp 5477 89
= 240 0
imp 5448 419
imp 5480 89
imp 5481 89
imp 5479 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5478 5496
imp 5497 89
imp 5475 5498
imp 5499 89
spec 5470 0 2143
imp 235 5500
spec 442 0 2143
spec 5502 1 5503
spec 4649 1 4650
spec 97 1 2143
mp 97 5505 5506
subst 191 0 1 2143 5347
mp 191 2143 5508
intro 5509
mp 4647 5507 5510
mp 235 5504 5511
mp 5500 5501 5512
intro 5513
mp 5472 2143 5514
intro 5515
imp 235 1231
imp 5448 1880
imp 5518 89
imp 5519 89
imp 5479 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 5478 5534
imp 5535 89
imp 5517 5536
imp 5537 89
spec 5470 51 2143
= 1 5
refl 1
law 5541
subst 5540 1 0 2143 5542
spec 1312 0 2143
subst 5538 0 1 5543 5544
mp 5538 5539 5545
intro 5546
mp 5472 2143 5547
intro 5548
mp 192 5516 5549
intro 5550
dne 5551
gen 5552
mp 5473 5474 5553
spec 198 1 2143
mp 192 5555 2143
imp 2131 89
all 5557
imp 5558 89
imp 2340 89
all 5560
= 304 17
imp 5562 89
all 5563
imp 5564 89
imp 5565 191
= 25 241
imp 5567 89
all 5568
imp 5569 89
= 1033 305
imp 1503 1735
imp 5572 89
imp 5573 89
imp 5571 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 5570 5588
imp 5589 89
imp 5566 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
spec 5595 1 2143
= 1644 127
imp 5597 89
all 5598
imp 5599 89
imp 5600 191
= 128 303
imp 5602 89
all 5603
imp 5604 89
= 1467 306
imp 1685 2195
imp 5607 89
imp 5608 89
imp 5606 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5605 5623
imp 5624 89
imp 5601 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
= 304 380
imp 5631 89
all 5632
imp 5633 89
imp 5634 191
= 1912 305
imp 1503 1951
imp 5637 89
imp 5638 89
imp 5636 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 2256 5653
imp 5654 89
imp 5635 5655
imp 5656 89
imp 5657 89
all 5658
imp 2828 89
spec 5660 6 2143
= 3197 241
imp 5662 89
all 5663
imp 5664 89
imp 5665 191
= 2248 383
imp 5667 89
all 5668
imp 5669 89
= 2258 1043
imp 3238 2286
imp 5672 89
imp 5673 89
imp 5671 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
imp 5670 5688
imp 5689 89
imp 5666 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5600 216
imp 1538 1692
imp 5697 89
imp 5698 89
imp 1685 5699
imp 5700 89
imp 5701 89
imp 5606 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5605 5716
imp 5717 89
imp 5696 5718
imp 5719 89
spec 5693 8 2143
= 3197 5
imp 5722 89
all 5723
imp 5724 89
= 18 0
imp 5725 5726
= 8 383
imp 5728 89
all 5729
imp 5730 89
= 240 1043
+ 382 241
* 59 5733
= 5734 17
imp 5735 89
imp 410 5736
imp 5737 89
imp 5738 89
imp 372 5739
imp 5740 89
imp 5741 89
imp 3238 5742
imp 5743 89
imp 5744 89
imp 5732 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 5731 5759
imp 5760 89
imp 5727 5761
imp 5762 89
= 1 127
refl 112
law 5765
subst 5764 112 168 2143 5766
= 2771 127
imp 5768 89
all 5769
imp 5770 89
imp 5771 2060
= 128 382
imp 5773 89
all 5774
imp 5775 89
= 1467 334
imp 2805 2420
imp 5778 89
imp 5779 89
imp 5777 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5776 5794
imp 5795 89
imp 5772 5796
imp 5797 89
= 2771 342
imp 5799 89
all 5800
imp 5801 89
imp 5802 191
= 1578 334
imp 2805 1621
imp 5805 89
imp 5806 89
imp 5804 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 2543 5821
imp 5822 89
imp 5803 5823
imp 5824 89
= 3197 342
imp 5826 89
all 5827
imp 5828 89
imp 5829 4279
= 343 383
imp 5831 89
all 5832
imp 5833 89
= 1578 1043
imp 1614 4287
imp 5836 89
imp 5837 89
imp 3238 5838
imp 5839 89
imp 5840 89
imp 5835 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5834 5855
imp 5856 89
imp 5830 5857
imp 5858 89
imp 5825 5859
imp 5798 5860
= 1097 241
imp 5862 89
all 5863
imp 5864 89
imp 5865 1461
= 2248 344
imp 5867 89
all 5868
imp 5869 89
= 2258 260
imp 1147 2453
imp 5872 89
imp 5873 89
imp 5871 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5870 5888
imp 5889 89
imp 5866 5890
imp 5891 89
= 1097 303
imp 5893 89
all 5894
imp 5895 89
imp 5896 191
= 304 344
imp 5898 89
all 5899
imp 5900 89
= 3540 260
imp 1147 3705
imp 5903 89
imp 5904 89
imp 5902 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5901 5919
imp 5920 89
imp 5897 5921
imp 5922 89
= 3264 303
imp 5924 89
all 5925
imp 5926 89
imp 5927 216
= 304 345
imp 5929 89
all 5930
imp 5931 89
= 3540 1511
imp 3602 1692
imp 5934 89
imp 5935 89
imp 3310 5936
imp 5937 89
imp 5938 89
imp 5933 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 5932 5953
imp 5954 89
imp 5928 5955
imp 5956 89
imp 5923 5957
imp 5892 5958
all 5959
spec 4491 17 4492
spec 5960 5 5961
spec 5861 1 5962
mp 2643 5963 2143
mp 5657 5964 2143
subst 5763 168 112 5767 5965
mp 5720 5721 5966
intro 5967
mp 5695 2143 5968
intro 5969
gen 5970
mp 5659 5661 5971
intro 5972
dne 5973
mp 5630 2143 5974
intro 5975
gen 5976
mp 5561 5596 5977
intro 5978
dne 5979
mp 5559 2143 5980
intro 5981
gen 5982
mp 196 5556 5983
intro 5984
dne 5985
mp 5416 2143 5986
intro 5987
= 2372 5
imp 5989 89
all 5990
imp 5991 89
imp 5992 1231
= 8 168
imp 5994 89
all 5995
imp 5996 89
= 240 303
imp 2417 1880
imp 5999 89
imp 6000 89
imp 5998 6001
imp 6002 89
imp 6003 89
all 6004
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
imp 5997 6015
imp 6016 89
imp 5993 6017
imp 6018 89
spec 5414 51 2143
= 2476 5
imp 6021 89
all 6022
imp 6023 89
imp 6024 1231
= 8 380
imp 6026 89
all 6027
imp 6028 89
= 240 383
imp 2506 1880
imp 6031 89
imp 6032 89
imp 6030 6033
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
imp 6044 89
all 6045
imp 6046 89
imp 6029 6047
imp 6048 89
imp 6025 6049
imp 6050 89
spec 1312 6 2143
subst 6051 0 1 5543 6052
mp 6019 6020 6053
intro 6054
mp 5416 2143 6055
intro 6056
mp 192 5988 6057
intro 6058
dne 6059
gen 6060
intro 6061
gen 6062
mp 5419 5554 6063
mp 2042 5382 6064
intro 6065
imp 1765 89
= 112 17
imp 6068 89
= 17 112
imp 6070 89
imp 4062 89
= 343 5
imp 6073 89
all 6074
imp 6075 89
imp 6072 6076
imp 853 6077
spec 210 17 2143
spec 6078 112 6079
imp 2365 89
= 8 241
imp 6082 89
all 6083
imp 6084 89
imp 6081 6085
spec 1316 112 2143
spec 6086 17 6087
mp 6067 6088 2143
mp 1770 6080 6089
subst 3140 17 112 2143 3979
mp 6068 2143 6091
intro 6092
mp 6071 6090 6093
imp 1648 5726
imp 1614 5739
imp 6096 89
imp 6097 89
imp 1685 6098
imp 6099 89
imp 6100 89
imp 1650 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 785 6115
imp 6116 89
imp 6095 6117
imp 6118 89
imp 1572 1461
imp 1614 1544
imp 6121 89
imp 6122 89
imp 1503 6123
imp 6124 89
imp 6125 89
imp 1579 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 1577 6140
imp 6141 89
imp 6120 6142
imp 6143 89
imp 1460 2060
imp 1503 2420
imp 6146 89
imp 6147 89
imp 1468 6148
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
imp 1466 6162
imp 6163 89
imp 6145 6164
imp 6165 89
+ 342 5
= 6167 241
imp 4217 2715
imp 2805 2726
imp 6170 89
imp 6171 89
imp 4223 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 4222 6186
imp 6187 89
imp 6169 6188
imp 6189 89
= 113 0
imp 4009 6191
+ 344 127
* 59 6193
= 6194 17
imp 6195 89
imp 410 6196
imp 6197 89
imp 6198 89
imp 3602 6199
imp 6200 89
imp 6201 89
imp 3238 6202
imp 6203 89
imp 6204 89
imp 4015 6205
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
imp 6216 89
all 6217
imp 6218 89
imp 4014 6219
imp 6220 89
imp 6192 6221
imp 6222 89
imp 4278 6223
imp 6190 6224
imp 6168 6225
+ 303 17
= 6227 382
imp 6228 4393
all 6229
= 4576 344
imp 4716 1461
imp 4749 1544
imp 6233 89
imp 6234 89
imp 3088 6235
imp 6236 89
imp 6237 89
imp 4725 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 4723 6252
imp 6253 89
imp 6232 6254
imp 6255 89
= 3046 345
imp 6257 89
all 6258
imp 6259 89
imp 6260 191
= 1097 305
imp 6262 89
all 6263
imp 6264 89
+ 1511 112
= 6266 1035
= 343 3285
imp 6268 89
all 6269
imp 6270 89
+ 3290 127
= 17 6272
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
imp 6271 6277
imp 6278 89
imp 6279 89
imp 3282 6280
imp 6281 89
imp 6282 89
imp 259 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 6291 1618
imp 6292 89
imp 6293 89
imp 3088 6294
imp 6295 89
imp 6296 89
imp 6267 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 6265 6311
imp 6312 89
imp 6261 6313
imp 6314 89
= 3392 345
imp 6316 89
all 6317
imp 6318 89
imp 6319 216
= 1097 306
imp 6321 89
all 6322
imp 6323 89
= 6266 1476
imp 6291 1692
imp 6326 89
imp 6327 89
imp 3438 6328
imp 6329 89
imp 6330 89
imp 6325 6331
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
imp 6324 6345
imp 6346 89
imp 6320 6347
imp 6348 89
imp 6315 6349
imp 6256 6350
imp 6231 6351
all 6352
all 6353
= 1455 305
= 3627 127
imp 6356 89
all 6357
imp 6358 89
imp 6359 1461
= 128 334
imp 6361 89
all 6362
imp 6363 89
= 1467 1156
imp 3671 1547
imp 6366 89
imp 6367 89
imp 6365 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6364 6382
imp 6383 89
imp 6360 6384
imp 6385 89
= 3627 342
imp 6387 89
all 6388
imp 6389 89
imp 6390 191
= 343 334
imp 6392 89
all 6393
imp 6394 89
= 1578 1156
imp 3671 1621
imp 6397 89
imp 6398 89
imp 6396 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 6395 6413
imp 6414 89
imp 6391 6415
imp 6416 89
= 3530 342
imp 6418 89
all 6419
imp 6420 89
imp 6421 216
= 343 1043
imp 6423 89
all 6424
imp 6425 89
= 1578 1157
imp 3578 1695
imp 6428 89
imp 6429 89
imp 6427 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 6426 6444
imp 6445 89
imp 6422 6446
imp 6447 89
imp 6417 6448
imp 6386 6449
imp 6355 6450
all 6451
all 6452
all 6453
spec 1723 127 2143
spec 6454 112 6455
spec 6354 1 6456
spec 6230 17 6457
spec 6226 5 6458
mp 1908 6459 2143
mp 6166 6460 2143
mp 6144 6461 2143
mp 6119 2143 6462
intro 6463
gen 6464
mp 1910 6094 6465
intro 6466
dne 6467
mp 2031 2143 6468
intro 6469
imp 1648 191
imp 1685 1621
imp 6472 89
imp 6473 89
imp 1650 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 785 6488
imp 6489 89
imp 6471 6490
imp 6491 89
= 1 18
= 13 51
= 1 17
= 381 112
imp 6496 89
all 6497
imp 6498 89
imp 6499 1231
= 113 112
imp 6501 89
all 6502
imp 6503 89
= 1771 382
imp 1820 1288
imp 6506 89
imp 6507 89
imp 1070 6508
imp 6509 89
imp 6510 89
imp 6505 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6504 6525
imp 6526 89
imp 6500 6527
imp 6528 89
imp 6499 1461
imp 1070 1823
imp 6531 89
imp 6532 89
imp 6505 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6504 6547
imp 6548 89
imp 6530 6549
imp 6550 89
= 343 127
imp 6552 89
all 6553
imp 6554 89
imp 6555 2060
= 1467 344
imp 1796 2420
imp 6558 89
imp 6559 89
imp 6557 6560
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 2987 6574
imp 6575 89
imp 6556 6576
imp 6577 89
imp 6555 191
imp 1796 2195
imp 6580 89
imp 6581 89
imp 6557 6582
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
imp 6593 89
all 6594
imp 6595 89
imp 2987 6596
imp 6597 89
imp 6579 6598
imp 6599 89
= 17 1
imp 6600 6601
imp 6578 6602
= 304 241
imp 6604 89
all 6605
imp 6606 89
imp 6607 1461
= 2248 241
imp 6609 89
all 6610
imp 6611 89
= 2258 305
imp 1503 2453
imp 6614 89
imp 6615 89
imp 6613 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 6612 6630
imp 6631 89
imp 6608 6632
imp 6633 89
imp 6607 191
imp 1503 2286
imp 6636 89
imp 6637 89
imp 6613 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 6612 6652
imp 6653 89
imp 6635 6654
imp 6655 89
imp 6656 104
imp 6634 6657
all 6658
= 2771 112
imp 6660 89
all 6661
imp 6662 89
imp 6663 1461
= 113 382
imp 6665 89
all 6666
imp 6667 89
= 1771 334
imp 2805 1823
imp 6670 89
imp 6671 89
imp 6669 6672
imp 6673 89
imp 6674 89
all 6675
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
imp 6668 6686
imp 6687 89
imp 6664 6688
imp 6689 89
imp 6663 191
imp 2805 1848
imp 6692 89
imp 6693 89
imp 6669 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
imp 6668 6708
imp 6709 89
imp 6691 6710
imp 6711 89
imp 6712 104
imp 6690 6713
all 6714
all 6715
spec 1874 17 2143
spec 6716 17 6717
spec 6659 5 6718
spec 6603 51 6719
= 7 127
imp 6721 89
all 6722
imp 6723 89
imp 6724 2060
= 1467 127
imp 1258 2420
imp 6727 89
imp 6728 89
imp 6726 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 853 6743
imp 6744 89
imp 6725 6745
imp 6746 89
subst 6747 112 17 2143 2143
mp 6551 6720 6748
spec 1901 17 2143
mp 6529 6749 6750
refl 5
law 6752
subst 6495 5 51 6751 6753
= 231 51
imp 1642 191
imp 1572 6756
imp 2826 191
imp 2775 6758
all 6759
spec 1760 112 2143
spec 6760 168 6761
spec 6757 1 6762
= 7 342
imp 6764 89
all 6765
imp 6766 89
subst 5764 112 17 2143 5766
spec 92 168 2143
subst 6767 17 112 6768 6769
mp 1906 6763 6770
mp 1972 6771 2143
subst 5540 1 0 6772 5542
add0 51
law 6774
subst 6755 0 1 6773 6775
subst 6494 51 5 6754 6776
refl 8
law 6778
subst 6493 8 51 6777 6779
imp 6767 1231
= 1578 127
imp 1614 1288
imp 6783 89
imp 6784 89
imp 1258 6785
imp 6786 89
imp 6787 89
imp 6782 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 6076 6802
imp 6803 89
imp 6781 6804
imp 6805 89
= 380 193
refl 168
law 6808
subst 6807 17 112 6768 6809
spec 1901 168 2143
subst 6806 168 380 6810 6811
subst 6492 51 8 6780 6812
mp 2031 2143 6813
intro 6814
mp 6069 6470 6815
intro 6816
dne 6817
mp 2031 2143 6818
intro 6819
= 13 0
imp 1460 191
imp 1503 2195
imp 6823 89
imp 6824 89
imp 1468 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 1466 6839
imp 6840 89
imp 6822 6841
imp 6842 89
imp 6843 191
imp 1460 6844
spec 6760 17 6761
spec 6845 5 6846
mp 1765 6847 2143
mp 1844 6848 2143
subst 6495 5 0 6849 6753
= 2 0
imp 853 2365
imp 1460 6852
spec 2895 17 2897
spec 6853 168 6854
mp 1765 6855 2143
spec 102 17 2143
mp 2161 6856 6857
mp 1906 6763 6858
mp 1972 6859 2143
subst 5540 1 0 6860 5542
add0 0
law 6862
subst 6851 0 1 6861 6863
subst 6821 0 5 6850 6864
subst 6493 8 0 6865 6779
= 1644 5
imp 6867 89
all 6868
imp 6869 89
imp 6870 238
= 8 303
imp 6872 89
all 6873
imp 6874 89
= 240 306
imp 1685 419
imp 6877 89
imp 6878 89
imp 6876 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 6875 6893
imp 6894 89
imp 6871 6895
imp 6896 89
imp 6870 6897
spec 442 380 2143
spec 6898 168 6899
= 1644 6
imp 6901 89
all 6902
imp 6903 89
imp 2365 6904
spec 175 380 2143
spec 6905 17 6906
mp 1765 6907 2143
mp 1977 6900 6908
subst 6492 0 8 6866 6909
mp 2031 2143 6910
intro 6911
mp 6067 6820 6912
intro 6913
dne 6914
intro 6915
intro 6916
gen 6917
gen 6918
gen 6919
gen 6920
mp 2037 6066 6921
intro 6922
spec 1031 1 2143
= 169 17
imp 6925 89
all 6926
imp 6927 89
imp 6928 1231
= 25 17
imp 6930 89
all 6931
imp 6932 89
= 1033 241
imp 1094 1288
imp 6935 89
imp 6936 89
imp 333 6937
imp 6938 89
imp 6939 89
imp 6934 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 6933 6954
imp 6955 89
imp 6929 6956
imp 6957 89
* 52 51
= 6959 1
+ 5 0
= 6961 5
+ 17 0
= 6963 17
= 1283 5
imp 6965 6529
imp 1341 6966
imp 1437 6967
imp 1437 6968
imp 6964 6969
= 2916 112
= 304 385
imp 6972 89
all 6973
imp 6974 89
+ 390 241
= 17 6976
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
imp 6975 6981
imp 6982 89
imp 6983 89
imp 379 6984
imp 6985 89
imp 6986 89
imp 259 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
= 343 385
imp 6996 89
all 6997
imp 6998 89
+ 390 127
= 17 7000
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
imp 6999 7005
imp 7006 89
imp 7007 89
imp 379 7008
imp 7009 89
imp 7010 89
imp 259 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 6555 1231
imp 1538 1288
imp 7021 89
imp 7022 89
imp 1796 7023
imp 7024 89
imp 7025 89
imp 6557 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
imp 2987 7040
imp 7041 89
imp 7020 7042
imp 7043 89
imp 1284 7044
imp 1341 7045
imp 7019 7046
imp 6995 7047
imp 6971 7048
all 7049
= 2918 127
imp 6607 1231
imp 2283 1288
imp 7053 89
imp 7054 89
imp 1503 7055
imp 7056 89
imp 7057 89
imp 6613 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 6612 7072
imp 7073 89
imp 7052 7074
imp 7075 89
imp 1284 7076
imp 1341 7077
imp 372 7078
imp 1258 7079
imp 7051 7080
all 7081
all 7082
= 2771 382
imp 7084 89
all 7085
imp 7086 89
imp 7087 1231
= 1104 382
imp 7089 89
all 7090
imp 7091 89
= 1109 334
imp 1184 1288
imp 7094 89
imp 7095 89
imp 2805 7096
imp 7097 89
imp 7098 89
imp 7093 7099
imp 7100 89
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 7092 7113
imp 7114 89
imp 7088 7115
imp 7116 89
imp 1284 7117
imp 410 7118
imp 1094 7119
imp 333 7120
imp 6934 7121
all 7122
all 7123
all 7124
= 1097 344
imp 7126 89
all 7127
imp 7128 89
imp 7129 1102
= 4719 344
imp 7131 89
all 7132
imp 7133 89
= 4724 260
imp 4749 1190
imp 7136 89
imp 7137 89
imp 1147 7138
imp 7139 89
imp 7140 89
imp 7135 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
imp 7134 7155
imp 7156 89
imp 7130 7157
imp 7158 89
imp 1096 7159
imp 410 7160
imp 1820 7161
imp 1070 7162
imp 6505 7163
all 7164
all 7165
all 7166
all 7167
= 3046 382
imp 7169 89
all 7170
imp 7171 89
imp 7172 1102
= 1104 305
imp 7174 89
all 7175
imp 7176 89
= 1109 1035
imp 3088 1193
imp 7179 89
imp 7180 89
imp 7178 7181
imp 7182 89
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 7177 7195
imp 7196 89
imp 7173 7197
imp 7198 89
imp 1096 7199
imp 410 7200
imp 1094 7201
imp 1796 7202
imp 2319 7203
all 7204
all 7205
all 7206
all 7207
all 7208
spec 1225 5 2143
spec 7209 5 7210
spec 7168 51 7211
spec 7125 0 7212
spec 7083 1 7213
spec 7050 1 7214
spec 6970 51 7215
add0 5
law 7217
mp 6962 7216 7218
mp 987 7219 2143
mp 987 7220 2143
mp 462 7221 2143
* 5 51
* 7223 51
= 7224 1
spec 53 1 2143
= 7224 52
refl 6959
law 7228
subst 7227 52 1 7226 7229
subst 7225 52 1 7226 7230
mp 6960 7222 7231
mp 6958 2143 7232
intro 7233
gen 7234
mp 1030 6924 7235
intro 7236
dne 7237
gen 7238
mp 1902 6923 7239
intro 7240
imp 4928 89
all 7242
spec 1031 127 2143
= 127 112
= 241 127
= 69 193
imp 7247 89
all 7248
= 59 0
imp 7250 89
spec 198 59 2143
= 0 59
spec 4655 59 4656
= 231 148
imp 7255 89
all 7256
imp 7257 89
imp 235 7258
imp 716 7259
spec 478 5 2143
spec 7260 1 7261
spec 4682 5 4683
mp 1820 7263 2143
mp 471 7262 7264
imp 4633 235
spec 1726 112 2143
spec 7266 1 7267
mp 410 7268 2143
mp 235 7265 7269
mp 475 7254 7270
= 1 69
refl 59
law 7273
subst 7272 59 0 2143 7274
mp 7253 7271 7275
intro 7276
mp 7251 7252 7277
= 382 241
* 382 193
* 241 193
= 7280 7281
* 344 193
= 7283 7280
= 344 382
imp 7284 7285
* 305 193
= 7287 221
= 305 5
imp 7288 7289
all 7290
spec 229 382 2143
spec 7291 241 7292
spec 7286 1 7293
* 344 1
* 382 1
= 7295 7296
* 344 572
= 7298 1
* 69 382
* 241 69
* 572 344
= 7302 1
= 127 1
* 572 382
= 7305 1
* 17 241
* 5 7307
* 382 572
= 1 7309
= 7309 1
* 5 17
* 241 7312
* 17 112
* 382 7314
= 7315 1
* 241 17
* 5 7317
* 382 112
* 17 7319
= 7320 70
* 1 382
= 7296 7322
spec 66 241 2143
spec 7323 17 7324
refl 7318
law 7326
subst 7321 7317 7307 7325 7327
* 5 241
* 7329 17
* 17 382
* 7331 1
* 17 7296
= 7332 7333
* 148 1
* 112 59
= 7335 7336
all 7337
spec 86 5 2143
spec 7338 241 7339
spec 7334 17 7340
* 241 5
* 7342 17
* 382 17
* 7344 112
* 1 112
= 7345 7346
spec 7323 5 7324
refl 7343
law 7349
subst 7347 7342 7329 7348 7350
= 1 7345
* 7344 1
* 382 70
= 7353 7354
* 344 5
* 7356 1
* 344 59
= 7357 7358
all 7359
spec 86 241 2143
spec 7360 5 7361
spec 7355 17 7362
subst 7352 7343 7313 7363 7350
subst 7316 7343 7330 7351 7364
subst 7316 7330 7318 7341 7365
subst 7316 7318 7308 7328 7366
= 7309 7296
= 480 7346
spec 66 17 2143
spec 7369 5 7370
refl 7301
law 7372
subst 7368 69 7312 7371 7373
subst 7311 7313 7308 7367 7374
subst 7310 7301 7308 7375 7373
* 7312 241
* 7314 1
* 17 480
= 7378 7379
spec 7338 17 7339
spec 7380 241 7381
= 7305 7322
refl 4711
law 7384
subst 7383 69 7312 7371 7385
subst 7306 7377 7308 7382 7386
subst 7306 7308 7301 7376 7387
= 1 7305
= 2771 1478
imp 7390 89
all 7391
imp 7392 89
+ 1483 382
= 17 7394
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
imp 7393 7399
imp 7400 89
imp 7401 89
imp 1475 7402
imp 7403 89
imp 7404 89
imp 259 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
= 6193 305
imp 4815 4717
imp 4848 4755
imp 7416 89
imp 7417 89
imp 3671 7418
imp 7419 89
imp 7420 89
imp 4824 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
imp 4822 7435
imp 7436 89
imp 7415 7437
imp 7438 89
imp 4939 4816
imp 4972 4854
imp 7441 89
imp 7442 89
imp 3845 7443
imp 7444 89
imp 7445 89
imp 4948 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 4946 7460
imp 7461 89
imp 7440 7462
imp 7463 89
+ 305 241
= 7465 334
= 1097 1159
imp 7467 89
all 7468
imp 7469 89
+ 1164 344
= 17 7471
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 7470 7476
imp 7477 89
imp 7478 89
imp 1155 7479
imp 7480 89
imp 7481 89
imp 259 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
* 480 382
= 7491 127
imp 4928 7492
imp 7413 7493
imp 7490 7494
imp 7466 7495
imp 7464 7496
imp 5040 4940
imp 5108 4978
imp 7499 89
imp 7500 89
imp 5084 7501
imp 7502 89
imp 7503 89
imp 5049 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
imp 5047 7518
imp 7519 89
imp 7498 7520
imp 7521 89
+ 334 382
= 7523 260
= 3046 1122
imp 7525 89
all 7526
imp 7527 89
+ 1127 305
= 17 7529
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
imp 7528 7534
imp 7535 89
imp 7536 89
imp 1118 7537
imp 7538 89
imp 7539 89
imp 259 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
= 2718 241
imp 5028 7549
imp 1184 7550
imp 7548 7551
imp 7524 7552
imp 7522 7553
all 7554
imp 5151 5041
imp 5218 5114
imp 7557 89
imp 7558 89
imp 5194 7559
imp 7560 89
imp 7561 89
imp 5159 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 5157 7576
imp 7577 89
imp 7556 7578
imp 7579 89
+ 260 344
= 7581 1035
imp 4681 1186
imp 4749 7583
imp 3088 7584
imp 7582 7585
imp 7580 7586
all 7587
all 7588
= 5251 1156
imp 7590 89
all 7591
imp 7592 89
= 334 0
imp 7593 7594
+ 1156 1
= 7596 1119
imp 7597 89
all 7598
imp 7599 89
+ 1111 112
= 7601 3053
= 343 5169
imp 7603 89
all 7604
imp 7605 89
+ 5174 127
= 17 7607
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
imp 7606 7612
imp 7613 89
imp 7614 89
imp 5167 7615
imp 7616 89
imp 7617 89
imp 259 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
* 59 1119
= 7627 17
imp 7628 89
imp 410 7629
imp 7630 89
imp 7631 89
imp 7626 7632
imp 7633 89
imp 7634 89
imp 5297 7635
imp 7636 89
imp 7637 89
imp 7602 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
imp 7600 7652
imp 7653 89
imp 7595 7654
imp 7655 89
imp 410 4751
imp 4848 7657
imp 3671 7658
imp 4824 7659
imp 7656 7660
all 7661
all 7662
all 7663
+ 3061 1
= 7665 1119
imp 7666 89
all 7667
imp 7668 89
imp 7669 1102
+ 1119 1
= 7671 1148
imp 7672 89
all 7673
imp 7674 89
+ 3053 112
= 7676 3542
v n22
= 169 7678
imp 7679 89
all 7680
imp 7681 89
imp 7682 299
all 7683
all 7684
s 5160
* 7686 5
s 7687
= 304 7688
imp 7689 89
all 7690
imp 7691 89
* 1 7688
+ 7693 241
= 17 7694
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
imp 7692 7699
imp 7700 89
imp 7701 89
imp 7685 7702
imp 7703 89
imp 7704 89
imp 259 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
= 343 5272
imp 7714 89
all 7715
imp 7716 89
+ 5277 127
= 17 7718
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
imp 7717 7723
imp 7724 89
imp 7725 89
imp 5269 7726
imp 7727 89
imp 7728 89
imp 259 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7737 1190
imp 7738 89
imp 7739 89
imp 7713 7740
imp 7741 89
imp 7742 89
imp 7677 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 7675 7757
imp 7758 89
imp 7670 7759
imp 7760 89
imp 4972 1443
imp 3845 7762
imp 4948 7763
imp 7761 7764
all 7765
all 7766
all 7767
all 7768
+ 3275 1
= 7770 382
imp 7771 89
all 7772
imp 7773 89
imp 7774 1102
= 1104 1111
imp 7776 89
all 7777
imp 7778 89
= 1109 3743
v n23
= 169 7781
imp 7782 89
all 7783
imp 7784 89
imp 7785 299
all 7786
all 7787
s 5262
* 7789 5
s 7790
= 304 7791
imp 7792 89
all 7793
imp 7794 89
* 1 7791
+ 7796 241
= 17 7797
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
imp 7795 7802
imp 7803 89
imp 7804 89
imp 7788 7805
imp 7806 89
imp 7807 89
imp 259 7808
imp 7809 89
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
all 7814
imp 7815 89
imp 7816 1193
imp 7817 89
imp 7818 89
imp 7780 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
all 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
imp 7779 7833
imp 7834 89
imp 7775 7835
imp 7836 89
= 1033 1148
imp 5084 1444
imp 7838 7839
imp 7837 7840
all 7841
all 7842
all 7843
all 7844
all 7845
spec 1453 305 2143
spec 7846 344 7847
spec 7769 241 7848
spec 7664 127 7849
spec 7589 112 7850
spec 7555 17 7851
spec 7497 5 7852
mp 7439 7853 2143
mp 7414 7854 2143
mp 7413 7855 2143
mp 1796 7856 2143
mp 372 7857 2143
subst 7389 4711 112 7858 7385
subst 7304 4711 7301 7388 7859
* 480 344
= 7861 127
imp 4928 7862
imp 7413 7863
imp 7490 7864
imp 7466 7865
imp 5002 7866
= 1185 241
imp 5028 7868
imp 1184 7869
imp 7548 7870
imp 7524 7871
imp 5138 7872
all 7873
imp 5151 7594
imp 5218 7632
imp 7876 89
imp 7877 89
imp 5194 7878
imp 7879 89
imp 7880 89
imp 5159 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 5157 7895
imp 7896 89
imp 7875 7897
imp 7898 89
imp 4681 4751
imp 4749 7900
imp 3088 7901
imp 7582 7902
imp 7899 7903
all 7904
all 7905
= 260 0
imp 7593 7907
* 59 1148
= 7909 17
imp 7910 89
imp 410 7911
imp 7912 89
imp 7913 89
imp 7626 7914
imp 7915 89
imp 7916 89
imp 5297 7917
imp 7918 89
imp 7919 89
imp 7602 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 7600 7934
imp 7935 89
imp 7908 7936
imp 7937 89
imp 410 4850
imp 4848 7939
imp 3671 7940
imp 4824 7941
imp 7938 7942
all 7943
all 7944
all 7945
spec 7769 382 7848
spec 7946 127 7947
spec 7906 112 7948
spec 7874 17 7949
spec 7867 5 7950
mp 4878 7951 2143
mp 7414 7952 2143
mp 7413 7953 2143
mp 1796 7954 2143
mp 372 7955 2143
subst 7303 112 7301 7860 7956
* 5 7331
= 1 7302
* 7312 382
spec 7380 382 7381
* 1 344
= 7302 7962
refl 7300
law 7964
subst 7963 69 7312 7371 7965
subst 7303 7960 7958 7961 7966
subst 7959 7300 7958 7967 7965
* 382 7312
* 344 7314
= 7970 1
* 5 7344
* 344 112
* 17 7973
= 7974 70
= 7295 7962
spec 66 382 2143
spec 7976 17 7977
refl 7972
law 7979
subst 7975 7344 7331 7978 7980
* 5 382
* 7982 17
* 17 344
* 7984 1
* 17 7295
= 7985 7986
spec 7338 382 7339
spec 7987 17 7988
* 382 5
* 7990 17
* 344 17
* 7992 112
= 7993 7346
spec 7976 5 7977
refl 7991
law 7996
subst 7994 7990 7982 7995 7997
= 1 7993
* 7992 1
* 344 70
= 8000 8001
* 305 5
* 8003 1
* 305 59
= 8004 8005
all 8006
spec 86 382 2143
spec 8007 5 8008
spec 8002 17 8009
subst 7999 7991 7969 8010 7997
subst 7971 7991 7983 7998 8011
subst 7971 7983 7972 7989 8012
subst 7971 7972 7958 7981 8013
= 7298 7295
* 382 69
refl 8016
law 8017
subst 8015 69 7312 7371 8018
subst 7299 7969 7958 8014 8019
subst 7299 7958 7300 7968 8020
subst 7299 7300 7301 7957 8021
subst 7297 69 193 2143 8022
mp 7282 7294 8023
mp 7279 2143 8024
intro 8025
gen 8026
mp 7249 7278 8027
intro 8028
dne 8029
mp 7246 2143 8030
intro 8031
gen 8032
mp 4638 4639 8033
intro 8034
dne 8035
mp 7245 2143 8036
intro 8037
gen 8038
mp 7243 7244 8039
intro 8040
dne 8041
mp 6068 2143 8042
intro 8043
gen 8044
mp 7243 7244 8045
intro 8046
dne 8047
mp 37 2143 8048
intro 8049
gen 8050
mp 1769 6089 8051
intro 8052
dne 8053
mp 104 2143 8054
intro 8055
spec 6845 1 6846
mp 1765 8057 2143
mp 1869 8058 2143
subst 5540 1 0 8059 5542
subst 6601 0 1 8060 6849
mp 104 2143 8061
intro 8062
mp 6067 8056 8063
intro 8064
dne 8065
intro 8066
intro 8067
gen 8068
gen 8069
gen 8070
gen 8071
mp 1875 7241 8072
intro 8073
mp 1732 2143 2143
intro 8075
intro 8076
mp 1755 2143 8077
intro 8078
dne 8079
mp 1731 8080 2143
intro 8081
intro 8082
gen 8083
gen 8084
gen 8085
mp 1761 8074 8086
intro 8087
imp 1368 235
all 8089
imp 1726 8090
all 8091
imp 1341 235
all 8093
ind 1726
spec 1343 1 2143
mp 1341 8096 2143
subst 5540 1 51 8097 5542
spec 466 0 2143
subst 235 51 1 8098 8099
intro 8100
gen 8101
mp 8094 8095 8102
= 169 345
imp 8104 89
all 8105
imp 8106 89
imp 8107 299
all 8108
all 8109
* 1643 5
s 8111
= 381 8112
imp 8113 89
all 8114
imp 8115 89
* 1 8112
+ 8117 112
= 17 8118
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
imp 8116 8123
imp 8124 89
imp 8125 89
imp 8110 8126
imp 8127 89
imp 8128 89
imp 259 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
= 5 529
imp 8138 89
imp 410 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 8137 8144
spec 1412 5 2143
spec 8145 1 8146
mp 1368 8147 2143
subst 6495 5 1403 2143 6753
= 231 380
imp 8150 89
all 8151
imp 8152 89
= 231 342
imp 8154 89
all 8155
imp 8156 89
= 231 786
imp 8158 89
all 8159
imp 8160 89
imp 235 8161
imp 8157 8162
spec 478 168 2143
spec 8163 1 8164
spec 466 17 2143
mp 8153 8165 8166
imp 410 235
spec 8168 1 2143
mp 1402 8169 2143
mp 235 8167 8170
subst 235 1403 5 8149 8171
intro 8172
mp 1404 2143 2143
intro 8174
intro 8175
mp 1406 2143 8176
intro 8177
dne 8178
mp 1404 8173 8179
intro 8180
mp 1402 2143 2143
intro 8182
intro 8183
mp 1406 2143 8184
intro 8185
dne 8186
mp 1402 8181 8187
intro 8188
mp 1407 8189 2143
mp 471 2143 8190
intro 8191
gen 8192
mp 1409 8148 8193
intro 8194
dne 8195
intro 8196
gen 8197
intro 8198
gen 8199
mp 8092 8103 8200
mp 1727 8088 8201
intro 8202
imp 4009 5726
imp 3602 5739
imp 8205 89
imp 8206 89
imp 3238 8207
imp 8208 89
imp 8209 89
imp 4015 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 4014 8224
imp 8225 89
imp 8204 8226
imp 8227 89
+ 112 17
= 8229 0
imp 4068 8230
+ 344 382
* 59 8232
= 8233 17
imp 8234 89
imp 410 8235
imp 8236 89
imp 8237 89
imp 4099 8238
imp 8239 89
imp 8240 89
imp 3310 8241
imp 8242 89
imp 8243 89
imp 4075 8244
imp 8245 89
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 4073 8258
imp 8259 89
imp 8231 8260
imp 8261 89
imp 6319 5479
+ 305 344
* 59 8264
= 8265 17
imp 8266 89
imp 410 8267
imp 8268 89
imp 8269 89
imp 6291 8270
imp 8271 89
imp 8272 89
imp 3438 8273
imp 8274 89
imp 8275 89
imp 6325 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
all 8288
imp 8289 89
imp 6324 8290
imp 8291 89
imp 8263 8292
imp 8293 89
* 303 1
* 384 8295
* 8296 240
* 345 17
= 8297 8298
* 306 112
s 8300
+ 8301 1
= 8302 2392
imp 8303 89
all 8304
imp 8305 89
+ 2397 8300
= 17 8307
imp 8308 89
all 8309
imp 8310 89
imp 8311 89
imp 8306 8312
imp 8313 89
imp 8314 89
imp 2389 8315
imp 8316 89
imp 8317 89
imp 259 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
* 1043 127
s 8327
+ 8328 1
= 8329 1923
imp 8330 89
all 8331
imp 8332 89
+ 1928 8327
= 17 8334
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
imp 8333 8339
imp 8340 89
imp 8341 89
imp 1920 8342
imp 8343 89
imp 8344 89
imp 259 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
all 8351
imp 8352 89
* 1511 241
s 8354
+ 8355 1
= 8356 1589
imp 8357 89
all 8358
imp 8359 89
+ 1594 8354
= 17 8361
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
imp 8360 8366
imp 8367 89
imp 8368 89
imp 1586 8369
imp 8370 89
imp 8371 89
imp 259 8372
imp 8373 89
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
all 8378
imp 8379 89
+ 383 303
= 8381 345
+ 345 383
= 8383 306
* 1476 382
s 8385
+ 8386 1
= 8387 1660
imp 8388 89
all 8389
imp 8390 89
+ 1665 8385
= 17 8392
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
imp 8391 8397
imp 8398 89
imp 8399 89
imp 1657 8400
imp 8401 89
imp 8402 89
imp 259 8403
imp 8404 89
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
all 8409
imp 8410 89
= 381 1923
imp 8412 89
all 8413
imp 8414 89
+ 1928 112
= 17 8416
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
imp 8415 8421
imp 8422 89
imp 8423 89
imp 1920 8424
imp 8425 89
imp 8426 89
imp 259 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
all 8433
imp 8434 89
* 8298 1
* 8436 1686
= 8437 8300
= 3530 306
imp 8439 89
all 8440
imp 8441 89
= 1686 0
imp 8442 8443
= 3046 1043
imp 8445 89
all 8446
imp 8447 89
+ 1476 112
= 8449 1157
= 343 3413
imp 8451 89
all 8452
imp 8453 89
+ 3418 127
= 17 8455
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
imp 8454 8460
imp 8461 89
imp 8462 89
imp 3410 8463
imp 8464 89
imp 8465 89
imp 259 8466
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
+ 334 305
* 59 8475
= 8476 17
imp 8477 89
imp 410 8478
imp 8479 89
imp 8480 89
imp 8474 8481
imp 8482 89
imp 8483 89
imp 3578 8484
imp 8485 89
imp 8486 89
imp 8450 8487
imp 8488 89
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
all 8499
imp 8500 89
imp 8448 8501
imp 8502 89
imp 8444 8503
imp 8504 89
imp 8438 8505
imp 8435 8506
imp 8380 8507
imp 8411 8508
imp 8384 8509
+ 306 345
= 8511 1043
* 1157 344
s 8513
+ 8514 1
= 8515 3213
imp 8516 89
all 8517
imp 8518 89
+ 3218 8513
= 17 8520
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
imp 8519 8525
imp 8526 89
imp 8527 89
imp 3210 8528
imp 8529 89
imp 8530 89
imp 259 8531
imp 8532 89
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
all 8537
imp 8538 89
= 381 1589
imp 8540 89
all 8541
imp 8542 89
+ 1594 112
= 17 8544
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
imp 8543 8549
imp 8550 89
imp 8551 89
imp 1586 8552
imp 8553 89
imp 8554 89
imp 259 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
= 5734 8327
= 3732 1043
imp 8565 89
all 8566
imp 8567 89
= 5733 0
imp 8568 8569
= 3627 1511
imp 8571 89
all 8572
imp 8573 89
+ 1157 112
= 8575 1120
= 343 3553
imp 8577 89
all 8578
imp 8579 89
+ 3558 127
= 17 8581
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
imp 8580 8586
imp 8587 89
imp 8588 89
imp 3550 8589
imp 8590 89
imp 8591 89
imp 259 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
+ 260 334
* 59 8601
= 8602 17
imp 8603 89
imp 410 8604
imp 8605 89
imp 8606 89
imp 8600 8607
imp 8608 89
imp 8609 89
imp 3779 8610
imp 8611 89
imp 8612 89
imp 8576 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 8574 8627
imp 8628 89
imp 8570 8629
imp 8630 89
imp 8564 8631
imp 8563 8632
imp 3602 8633
imp 8539 8634
imp 8512 8635
all 8636
+ 1043 306
= 8638 1511
= 381 1660
imp 8640 89
all 8641
imp 8642 89
+ 1665 112
= 17 8644
imp 8645 89
all 8646
imp 8647 89
imp 8648 89
imp 8643 8649
imp 8650 89
imp 8651 89
imp 1657 8652
imp 8653 89
imp 8654 89
imp 259 8655
imp 8656 89
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
all 8661
imp 8662 89
+ 1658 1
= 8664 1511
imp 8665 89
all 8666
imp 8667 89
= 8232 0
imp 8668 8669
= 3801 1476
imp 8671 89
all 8672
imp 8673 89
+ 1120 112
= 8675 3061
= 169 5270
imp 8677 89
all 8678
imp 8679 89
imp 8680 299
all 8681
all 8682
s 3543
* 8684 5
s 8685
= 304 8686
imp 8687 89
all 8688
imp 8689 89
* 1 8686
+ 8691 241
= 17 8692
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
imp 8690 8697
imp 8698 89
imp 8699 89
imp 8683 8700
imp 8701 89
imp 8702 89
imp 259 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
imp 8708 89
all 8709
imp 8710 89
= 343 3754
imp 8712 89
all 8713
imp 8714 89
+ 3759 127
= 17 8716
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
imp 8715 8721
imp 8722 89
imp 8723 89
imp 3751 8724
imp 8725 89
imp 8726 89
imp 259 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
+ 1035 260
* 59 8736
= 8737 17
imp 8738 89
imp 410 8739
imp 8740 89
imp 8741 89
imp 8735 8742
imp 8743 89
imp 8744 89
imp 8711 8745
imp 8746 89
imp 8747 89
imp 8676 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
all 8754
imp 8755 89
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
all 8760
imp 8761 89
imp 8674 8762
imp 8763 89
imp 8670 8764
imp 8765 89
imp 8234 8766
imp 8663 8767
imp 4099 8768
imp 3310 8769
imp 8639 8770
all 8771
all 8772
+ 3211 1
= 8774 1476
imp 8775 89
all 8776
imp 8777 89
= 8264 0
imp 8778 8779
= 5036 1157
imp 8781 89
all 8782
imp 8783 89
+ 3061 112
= 8785 3275
= 169 7686
imp 8787 89
all 8788
imp 8789 89
imp 8790 299
all 8791
all 8792
s 3744
* 8794 5
s 8795
= 304 8796
imp 8797 89
all 8798
imp 8799 89
* 1 8796
+ 8801 241
= 17 8802
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
imp 8800 8807
imp 8808 89
imp 8809 89
imp 8793 8810
imp 8811 89
imp 8812 89
imp 259 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
imp 8818 89
all 8819
imp 8820 89
= 343 8686
imp 8822 89
all 8823
imp 8824 89
+ 8691 127
= 17 8826
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
imp 8825 8831
imp 8832 89
imp 8833 89
imp 8683 8834
imp 8835 89
imp 8836 89
imp 259 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
+ 1156 1035
* 59 8846
= 8847 17
imp 8848 89
imp 410 8849
imp 8850 89
imp 8851 89
imp 8845 8852
imp 8853 89
imp 8854 89
imp 8821 8855
imp 8856 89
imp 8857 89
imp 8786 8858
imp 8859 89
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
all 8864
imp 8865 89
imp 8866 89
all 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
imp 8784 8872
imp 8873 89
imp 8780 8874
imp 8875 89
imp 8266 8876
imp 410 8877
imp 6291 8878
imp 3438 8879
imp 6325 8880
all 8881
all 8882
all 8883
+ 3283 1
= 8885 1157
imp 8886 89
all 8887
imp 8888 89
imp 8889 1102
= 5147 1120
imp 8891 89
all 8892
imp 8893 89
+ 3275 112
= 8895 3403
= 169 7789
imp 8897 89
all 8898
imp 8899 89
imp 8900 299
all 8901
all 8902
s 5270
* 8904 5
s 8905
= 304 8906
imp 8907 89
all 8908
imp 8909 89
* 1 8906
+ 8911 241
= 17 8912
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
imp 8910 8917
imp 8918 89
imp 8919 89
imp 8903 8920
imp 8921 89
imp 8922 89
imp 259 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
= 343 8796
imp 8932 89
all 8933
imp 8934 89
+ 8801 127
= 17 8936
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
imp 8935 8941
imp 8942 89
imp 8943 89
imp 8793 8944
imp 8945 89
imp 8946 89
imp 259 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
all 8953
imp 8954 89
imp 8955 1190
imp 8956 89
imp 8957 89
imp 8931 8958
imp 8959 89
imp 8960 89
imp 8896 8961
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 8894 8975
imp 8976 89
imp 8890 8977
imp 8978 89
imp 1096 8979
imp 410 8980
imp 8474 8981
imp 3578 8982
imp 8450 8983
all 8984
all 8985
all 8986
all 8987
= 1033 1120
+ 3411 1
= 8990 382
imp 8991 89
all 8992
imp 8993 89
imp 8994 1102
= 1104 3061
imp 8996 89
all 8997
imp 8998 89
= 1109 3543
s 7678
= 169 9001
imp 9002 89
all 9003
imp 9004 89
imp 9005 299
all 9006
all 9007
s 7686
* 9009 5
s 9010
= 304 9011
imp 9012 89
all 9013
imp 9014 89
* 1 9011
+ 9016 241
= 17 9017
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
imp 9015 9022
imp 9023 89
imp 9024 89
imp 9008 9025
imp 9026 89
imp 9027 89
imp 259 9028
imp 9029 89
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
imp 9036 1193
imp 9037 89
imp 9038 89
imp 9000 9039
imp 9040 89
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
imp 8999 9053
imp 9054 89
imp 8995 9055
imp 9056 89
imp 1096 9057
imp 410 9058
imp 1094 9059
imp 3779 9060
imp 8989 9061
all 9062
all 9063
all 9064
all 9065
all 9066
spec 1225 345 2143
spec 9067 383 9068
spec 8988 240 9069
spec 8884 303 9070
spec 8773 8298 9071
spec 8637 384 9072
spec 8510 8295 9073
= 8383 1
+ 383 241
s 9076
+ 345 382
s 9078
= 9079 193
refl 9077
law 9081
subst 9080 9076 344 2143 9082
+ 241 382
+ 51 9084
+ 51 9085
= 1 9079
= 9079 1
+ 9085 51
+ 382 344
+ 51 9090
+ 9091 51
= 9092 1
+ 9084 51
+ 51 9094
+ 9090 51
+ 51 9096
= 9097 231
= 9096 1
+ 51 382
+ 241 9100
+ 382 231
+ 51 1104
= 9102 9103
+ 344 8
+ 5 4719
= 9105 9106
all 9107
spec 34 241 2143
spec 9108 51 9109
spec 9104 382 9110
+ 382 51
+ 241 9112
+ 344 51
+ 382 9114
= 9115 1104
+ 1 344
= 4719 9117
spec 15 382 2143
spec 9118 51 9119
refl 9113
law 9121
subst 9116 9112 9100 9120 9122
+ 9090 1
+ 382 4719
= 9124 9125
+ 344 5
+ 9127 1
= 9128 9105
all 9129
spec 23 241 2143
spec 9130 382 9131
spec 9126 51 9132
subst 9099 9113 9101 9123 9133
subst 9099 9101 9085 9111 9134
refl 9095
law 9136
subst 9098 9094 9085 9135 9137
+ 9091 1
+ 51 9124
= 9139 9140
+ 51 5
+ 9142 1
+ 51 8
= 9143 9144
all 9145
spec 23 51 2143
spec 9146 9084 9147
spec 9141 51 9148
subst 9093 9095 9086 9138 9149
s 9085
= 1 9092
+ 9085 0
s 9153
+ 9091 0
s 9155
= 9156 193
add0 9085
law 9158
refl 9154
law 9160
subst 9157 9153 9085 9159 9161
addS 9085 0
law 9163
subst 9093 9154 9151 9162 9164
refl 9089
law 9166
subst 9152 9089 9151 9165 9167
= 9078 1
+ 9100 241
+ 51 344
+ 9171 382
= 9172 1
+ 51 5733
+ 51 8232
= 9175 231
spec 9118 241 9119
refl 9174
law 9178
subst 9176 5733 9084 9177 9179
+ 9171 1
+ 51 4719
= 9181 9182
spec 9146 382 9147
spec 9183 241 9184
subst 9173 9174 9085 9180 9185
+ 1 382
= 9078 9187
= 345 1
= 1 9114
= 9114 1
+ 382 0
s 9192
+ 344 0
s 9194
= 9195 193
add0 382
law 9197
refl 9193
law 9199
subst 9196 9192 382 9198 9200
addS 382 0
law 9202
subst 9191 9193 383 9201 9203
refl 9112
law 9205
subst 9190 9112 383 9204 9206
subst 9189 9112 9100 9120 9207
refl 9076
law 9209
subst 9188 383 9100 9208 9210
subst 9169 9170 9085 9186 9211
subst 9080 9076 9085 9212 9082
subst 9088 9151 9089 9168 9213
subst 9088 9089 9086 9150 9214
subst 9087 9077 9086 9215 9082
+ 51 241
+ 9100 9217
+ 9171 9100
= 9219 1
+ 382 9217
+ 51 9221
+ 344 9100
+ 51 9223
= 9224 231
= 9223 1
+ 344 231
= 9227 9182
+ 305 8
+ 5 4818
= 9229 9230
all 9231
spec 34 382 2143
spec 9232 51 9233
spec 9228 241 9234
subst 9226 9174 9085 9180 9235
refl 9222
law 9237
subst 9225 9221 9085 9236 9238
spec 9183 9217 9184
subst 9220 9222 9086 9239 9240
+ 9100 303
+ 9171 383
= 9243 9181
= 383 1
+ 241 51
= 1104 9187
spec 15 241 2143
spec 9247 51 9248
= 1 9112
= 9112 1
+ 241 0
s 9252
= 9193 193
add0 241
law 9255
refl 9253
law 9257
subst 9254 9252 241 9256 9258
addS 241 0
law 9260
subst 9251 9253 303 9259 9261
refl 9246
law 9263
subst 9250 9246 303 9262 9264
subst 9245 9246 9217 9249 9265
refl 9242
law 9267
subst 9244 303 9217 9266 9268
+ 1 383
= 8383 9270
refl 8381
law 9272
subst 9271 383 9100 9208 9273
subst 9075 9242 9218 9269 9274
subst 9075 9218 9086 9241 9275
subst 9075 9086 9077 9216 9276
subst 9075 9077 345 9083 9277
mp 8382 9074 9278
= 381 1478
imp 9280 89
all 9281
imp 9282 89
+ 1483 112
= 17 9284
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
imp 9283 9289
imp 9290 89
imp 9291 89
imp 1475 9292
imp 9293 89
imp 9294 89
imp 259 9295
imp 9296 89
imp 9297 89
all 9298
imp 9299 89
imp 9300 89
all 9301
imp 9302 89
* 1476 112
s 9304
+ 9305 1
= 9306 1660
imp 9307 89
all 9308
imp 9309 89
+ 1665 9304
= 17 9311
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
imp 9310 9316
imp 9317 89
imp 9318 89
imp 1657 9319
imp 9320 89
imp 9321 89
imp 259 9322
imp 9323 89
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
all 9328
imp 9329 89
imp 9303 9330
spec 1027 344 2143
spec 9331 17 9332
mp 1796 9333 2143
mp 8380 9279 9334
* 1511 112
s 9336
+ 9337 1
= 9338 1589
imp 9339 89
all 9340
imp 9341 89
+ 1594 9336
= 17 9343
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
imp 9342 9348
imp 9349 89
imp 9350 89
imp 1586 9351
imp 9352 89
imp 9353 89
imp 259 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 4681 9362
spec 1027 382 2143
spec 9363 5 9364
mp 1820 9365 2143
mp 8353 9335 9366
* 1043 112
s 9368
+ 9369 1
= 9370 1923
imp 9371 89
all 9372
imp 9373 89
+ 1928 9368
= 17 9375
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
imp 9374 9380
imp 9381 89
imp 9382 89
imp 1920 9383
imp 9384 89
imp 9385 89
imp 259 9386
imp 9387 89
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
imp 5028 9394
spec 1027 241 2143
spec 9395 1 9396
mp 4928 9397 2143
mp 8326 9367 9398
* 8298 384
* 9400 1686
= 9401 1
* 5 8295
* 9403 127
* 383 9404
* 384 1
* 9406 112
* 303 9407
+ 9405 9408
* 17 384
* 9410 241
* 345 9411
* 8298 5
* 9413 127
* 383 9414
+ 9412 9415
= 9416 1
* 383 17
* 303 17
+ 9418 9419
* 345 112
* 383 112
+ 9421 9422
* 193 112
= 9423 9424
= 1 305
= 1 9078
subst 9427 9076 344 2143 9210
refl 344
law 9429
subst 9426 344 9076 9428 9430
= 9423 1
+ 7307 7331
+ 17 9433
+ 17 9434
* 9077 17
* 9079 112
= 1 9437
= 9437 1
* 9086 17
+ 51 9091
* 9441 112
= 9442 1
* 51 17
* 9085 17
+ 9444 9445
* 51 112
* 9091 112
+ 9447 9448
= 9449 1
+ 17 9445
+ 112 9448
= 9452 113
= 9448 1
* 9084 17
+ 9444 9455
* 9090 112
+ 9447 9457
= 9458 1
+ 17 9455
+ 112 9457
= 9461 113
= 9457 1
+ 7317 7344
+ 7319 7973
= 9465 1
+ 7307 7344
* 112 382
+ 9468 7973
+ 9468 1
= 9469 9470
refl 9467
law 9472
subst 9471 7344 7331 7978 9473
+ 1 7973
= 9465 9475
refl 9464
law 9477
subst 9476 7317 7307 7325 9478
subst 9466 9467 9433 9474 9479
* 9090 1
+ 7296 7295
= 9481 9482
* 9127 1
+ 7295 59
= 9484 9485
all 9486
spec 80 241 2143
spec 9487 382 9488
spec 9483 17 9489
subst 9463 9464 9433 9480 9490
refl 9460
law 9492
subst 9462 9455 9433 9491 9493
+ 1 9457
= 9458 9495
spec 56 17 2143
refl 9456
law 9498
subst 9496 9444 17 9497 9499
subst 9459 9460 9434 9494 9500
* 9091 1
+ 55 9481
= 9502 9503
* 9142 1
+ 55 59
= 9505 9506
all 9507
spec 80 51 2143
spec 9508 9084 9509
spec 9504 17 9510
subst 9454 9456 9434 9501 9511
refl 9451
law 9513
subst 9453 9445 9434 9512 9514
+ 1 9448
= 9449 9516
refl 9446
law 9518
subst 9517 9444 17 9497 9519
subst 9450 9451 9435 9515 9520
* 9441 1
+ 55 9502
= 9522 9523
spec 9508 9085 9509
spec 9524 17 9525
subst 9443 9446 9435 9521 9526
= 9437 7346
refl 9436
law 9529
subst 9528 9077 9086 9215 9530
subst 9439 9440 9435 9527 9531
subst 9438 9436 9435 9532 9530
+ 17 7331
+ 17 7307
+ 9534 9535
* 112 344
+ 112 9537
+ 112 9468
+ 9538 9539
= 9540 1
+ 7331 9535
+ 17 9542
+ 9537 9539
+ 112 9544
= 9545 113
= 9544 1
+ 7331 7307
+ 17 9548
+ 9537 9468
+ 112 9550
= 9551 113
+ 9537 1
+ 1 9537
= 9553 9554
spec 15 7331 2143
spec 9555 7307 9556
refl 9549
law 9558
subst 9552 9548 9433 9557 9559
+ 9537 113
+ 112 9553
= 9561 9562
* 127 305
+ 9564 8
+ 9564 1
+ 5 9566
= 9565 9567
all 9568
spec 34 7331 2143
spec 9569 17 9570
spec 9563 7307 9571
subst 9547 9549 9434 9560 9572
refl 9543
law 9574
subst 9546 9542 9434 9573 9575
+ 9538 1
= 9577 9562
+ 4569 1
+ 127 8
= 9579 9580
all 9581
spec 23 17 2143
spec 9582 7331 9583
spec 9578 9535 9584
subst 9541 9543 9435 9576 9585
+ 9534 9419
+ 9538 9422
= 9588 9577
= 9422 1
* 9217 17
* 9100 112
= 9592 1
+ 9444 7317
+ 9447 7319
= 9595 1
+ 17 7317
+ 112 7319
= 9598 113
refl 9597
law 9600
subst 9599 7317 7307 7325 9601
+ 1 7319
= 9595 9603
refl 9594
law 9605
subst 9604 9444 17 9497 9606
subst 9596 9597 9535 9602 9607
* 9100 1
+ 55 7296
= 9609 9610
spec 9508 241 9509
spec 9611 17 9612
subst 9593 9594 9535 9608 9613
= 9422 7346
refl 9419
law 9616
subst 9615 303 9217 9266 9617
subst 9590 9591 9535 9614 9618
refl 9587
law 9620
subst 9589 9419 9535 9619 9621
+ 1 9422
= 9423 9623
= 9421 1
* 9100 17
* 9171 112
= 9627 1
+ 9444 7344
+ 9447 7973
= 9630 1
+ 17 7344
+ 112 7973
= 9633 113
refl 9632
law 9635
subst 9634 7344 7331 7978 9636
= 9630 9475
refl 9629
law 9639
subst 9638 9444 17 9497 9640
subst 9631 9632 9534 9637 9641
* 9171 1
+ 55 7295
= 9643 9644
spec 9508 382 9509
spec 9645 17 9646
subst 9628 9629 9534 9642 9647
= 9421 7346
refl 9418
law 9650
subst 9649 383 9100 9208 9651
subst 9625 9626 9534 9648 9652
refl 9420
law 9654
subst 9624 9418 9534 9653 9655
subst 9432 9587 9536 9622 9656
subst 9432 9536 9435 9586 9657
subst 9432 9435 9436 9533 9658
subst 9425 9076 344 9431 9659
* 345 1
+ 9661 9415
= 9662 9423
= 1 9411
+ 382 303
= 9665 344
imp 4716 1102
imp 3088 7138
imp 9668 89
imp 9669 89
imp 4725 9670
imp 9671 89
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
imp 4723 9684
imp 9685 89
imp 9667 9686
imp 9687 89
+ 344 383
= 9689 305
imp 8435 4806
imp 1796 9691
imp 7413 9692
imp 9690 9693
imp 7439 9694
+ 305 345
= 9696 334
imp 8563 4929
imp 2283 9698
imp 7490 9699
imp 9697 9700
imp 7464 9701
all 9702
+ 334 306
= 9704 260
imp 8663 2719
imp 1184 9706
imp 1147 9707
imp 9705 9708
imp 7522 9709
all 9710
all 9711
imp 4749 5139
imp 3088 9713
imp 4725 9714
imp 7580 9715
all 9716
all 9717
all 9718
imp 7593 1102
imp 7626 1190
imp 9721 89
imp 9722 89
imp 5297 9723
imp 9724 89
imp 9725 89
imp 7602 9726
imp 9727 89
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
imp 7600 9740
imp 9741 89
imp 9720 9742
imp 9743 89
imp 4848 1443
imp 3671 9745
imp 4824 9746
imp 9744 9747
all 9748
all 9749
all 9750
all 9751
= 7665 382
imp 9753 89
all 9754
imp 9755 89
imp 9756 1102
= 1104 1148
imp 9758 89
all 9759
imp 9760 89
= 1109 3542
imp 7713 1193
imp 9763 89
imp 9764 89
imp 9762 9765
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
all 9777
imp 9778 89
imp 9761 9779
imp 9780 89
imp 9757 9781
imp 9782 89
= 1033 1119
imp 3845 1444
imp 9784 9785
imp 9783 9786
all 9787
all 9788
all 9789
all 9790
all 9791
spec 1453 344 2143
spec 9792 382 9793
spec 9752 127 9794
spec 9719 303 9795
spec 9712 17 9796
spec 9703 5 9797
spec 9695 8295 9798
mp 9688 9799 2143
= 9689 1
subst 9427 9076 9085 9212 9210
= 9689 4719
refl 9665
law 9804
subst 9803 303 9217 9266 9805
subst 9801 9221 9085 9236 9806
subst 9801 9085 9076 9802 9807
subst 9801 9076 344 2143 9808
mp 9666 9800 9809
mp 1796 9810 2143
mp 1820 9811 2143
mp 8326 9812 9398
refl 9404
law 9814
subst 9664 9404 17 9813 9815
* 383 1
+ 9421 9817
= 9818 9423
= 1 9414
= 9076 344
imp 6260 2715
imp 6291 2723
imp 9823 89
imp 9824 89
imp 3088 9825
imp 9826 89
imp 9827 89
imp 6267 9828
imp 9829 89
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
all 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 6265 9842
imp 9843 89
imp 9822 9844
imp 9845 89
= 3627 306
imp 9847 89
all 9848
imp 9849 89
imp 9850 1102
= 3046 334
imp 9852 89
all 9853
imp 9854 89
= 8449 1156
imp 8474 1190
imp 9857 89
imp 9858 89
imp 3671 9859
imp 9860 89
imp 9861 89
imp 9856 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
all 9871
imp 9872 89
imp 9873 89
all 9874
imp 9875 89
imp 9855 9876
imp 9877 89
imp 9851 9878
imp 9879 89
= 9078 305
* 8436 127
= 9882 112
imp 5028 9883
imp 8380 9884
imp 7413 9885
imp 9881 9886
imp 9880 9887
= 3801 1043
imp 9889 89
all 9890
imp 9891 89
imp 9892 4717
= 3627 260
imp 9894 89
all 9895
imp 9896 89
= 8575 1119
imp 8600 4755
imp 9899 89
imp 9900 89
imp 3845 9901
imp 9902 89
imp 9903 89
imp 9898 9904
imp 9905 89
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
all 9916
imp 9917 89
imp 9897 9918
imp 9919 89
imp 9893 9920
imp 9921 89
+ 306 344
= 9923 334
= 1539 127
imp 4681 9925
imp 3602 9926
imp 7490 9927
imp 9924 9928
imp 9922 9929
all 9930
= 5036 1511
imp 9932 89
all 9933
imp 9934 89
imp 9935 4816
= 3801 1035
imp 9937 89
all 9938
imp 9939 89
= 8675 1148
imp 8735 4854
imp 9942 89
imp 9943 89
imp 5084 9944
imp 9945 89
imp 9946 89
imp 9941 9947
imp 9948 89
imp 9949 89
all 9950
imp 9951 89
imp 9952 89
all 9953
imp 9954 89
imp 9955 89
all 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
imp 9940 9961
imp 9962 89
imp 9936 9963
imp 9964 89
+ 1043 305
= 9966 260
imp 9303 2063
imp 4099 9968
imp 1147 9969
imp 9967 9970
imp 9965 9971
all 9972
all 9973
= 5147 1476
imp 9975 89
all 9976
imp 9977 89
imp 9978 4940
= 5036 1156
imp 9980 89
all 9981
imp 9982 89
= 8785 1111
imp 8845 4978
imp 9985 89
imp 9986 89
imp 5194 9987
imp 9988 89
imp 9989 89
imp 9984 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
imp 10001 89
all 10002
imp 10003 89
imp 9983 10004
imp 10005 89
imp 9979 10006
imp 10007 89
imp 410 2719
imp 6291 10009
imp 3088 10010
imp 6267 10011
imp 10008 10012
all 10013
all 10014
all 10015
= 5251 1157
imp 10017 89
all 10018
imp 10019 89
imp 10020 1102
= 5147 1119
imp 10022 89
all 10023
imp 10024 89
= 8895 3053
imp 5297 8958
imp 10027 89
imp 10028 89
imp 10026 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
imp 10034 89
all 10035
imp 10036 89
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
all 10041
imp 10042 89
imp 10025 10043
imp 10044 89
imp 10021 10045
imp 10046 89
imp 8474 1443
imp 3671 10048
imp 9856 10049
imp 10047 10050
all 10051
all 10052
all 10053
all 10054
spec 9792 383 9793
spec 10055 112 10056
spec 10016 241 10057
spec 9974 17 10058
spec 9931 384 10059
spec 9888 1 10060
mp 9846 10061 2143
mp 9821 10062 2143
mp 1796 10063 2143
mp 8353 10064 9366
mp 4928 10065 2143
refl 9407
law 10067
subst 9820 9407 17 10066 10068
subst 9819 17 9407 10069 9655
subst 9663 17 9404 9816 10070
subst 9417 9420 8298 9660 10071
* 5 112
* 1 10073
* 112 241
* 5 10075
* 1 10076
* 241 382
* 112 10078
* 5 10079
* 1 10080
* 5 9468
* 1 10082
* 5 127
* 1 10084
* 127 241
* 5 10086
* 1 10087
* 127 10078
* 5 10089
* 1 10090
* 127 382
* 5 10092
* 1 10093
+ 10091 10094
+ 10088 10095
+ 10085 10096
+ 10083 10097
+ 10081 10098
+ 10077 10099
+ 10074 10100
= 1 9416
+ 10081 10083
+ 10077 10103
+ 10074 10104
+ 10097 10105
* 17 10078
* 5 10107
* 382 344
* 241 10109
* 17 10110
* 5 10111
* 241 344
* 17 10113
* 5 10114
+ 10112 10115
+ 10108 10116
+ 7308 10117
* 17 127
* 5 10119
* 17 10092
* 5 10121
* 127 10109
* 17 10123
* 5 10124
* 127 344
* 17 10126
* 5 10127
+ 10125 10128
+ 10122 10129
+ 10120 10130
+ 10118 10131
= 10132 1
+ 10083 10096
+ 10081 10134
+ 10077 10135
+ 10074 10136
+ 10085 10137
+ 10128 10117
+ 10125 10139
+ 10122 10140
+ 10120 10141
+ 7308 10142
= 10143 1
+ 10085 10136
+ 10074 10145
+ 7308 10141
+ 10120 10147
+ 10120 1
= 10148 10149
= 10147 1
+ 10085 10135
+ 10077 10152
+ 7308 10140
+ 10122 10154
+ 10122 1
= 10155 10156
= 10154 1
+ 10085 10134
+ 10081 10159
+ 7308 10139
+ 10125 10161
+ 10125 1
= 10162 10163
+ 10128 1
+ 7308 10165
+ 7308 1
+ 10128 10167
= 10166 10168
* 17 9468
+ 10170 8
+ 10170 1
+ 5 10172
= 10171 10173
all 10174
spec 34 10085 2143
spec 10175 10083 10176
spec 10169 10096 10177
refl 10160
law 10179
subst 10164 10159 10098 10178 10180
+ 7308 10163
+ 10125 10167
= 10182 10183
spec 10175 10081 10176
spec 10184 10134 10185
subst 10158 10160 10099 10181 10186
refl 10153
law 10188
subst 10157 10152 10099 10187 10189
+ 7308 10156
+ 10122 10167
= 10191 10192
spec 10175 10077 10176
spec 10193 10135 10194
subst 10151 10153 10100 10190 10195
refl 10146
law 10197
subst 10150 10145 10100 10196 10198
+ 7308 10149
+ 10120 10167
= 10200 10201
spec 10175 10074 10176
spec 10202 10136 10203
subst 10144 10146 10101 10199 10204
+ 10096 10105
+ 10085 10206
+ 10117 10131
+ 7308 10208
= 10209 10167
= 10208 1
+ 10083 10095
+ 10081 10212
+ 10077 10213
+ 10074 10214
+ 10088 10215
+ 10128 10116
+ 10125 10217
+ 10122 10218
+ 10120 10219
+ 10108 10220
= 10221 1
+ 10088 10214
+ 10074 10223
+ 10108 10219
+ 10120 10225
= 10226 10149
= 10225 1
+ 10088 10213
+ 10077 10229
+ 10108 10218
+ 10122 10231
= 10232 10156
= 10231 1
+ 10088 10212
+ 10081 10235
+ 10108 10217
+ 10125 10237
= 10238 10163
+ 10108 10165
+ 10108 1
+ 10128 10241
= 10240 10242
* 112 10109
* 17 10244
+ 10245 8
+ 10245 1
+ 5 10247
= 10246 10248
all 10249
spec 34 10088 2143
spec 10250 10083 10251
spec 10243 10095 10252
refl 10236
law 10254
subst 10239 10235 10134 10253 10255
+ 10108 10163
+ 10125 10241
= 10257 10258
spec 10250 10081 10251
spec 10259 10212 10260
subst 10234 10236 10135 10256 10261
refl 10230
law 10263
subst 10233 10229 10135 10262 10264
+ 10108 10156
+ 10122 10241
= 10266 10267
spec 10250 10077 10251
spec 10268 10213 10269
subst 10228 10230 10136 10265 10270
refl 10224
law 10272
subst 10227 10223 10136 10271 10273
+ 10108 10149
+ 10120 10241
= 10275 10276
spec 10250 10074 10251
spec 10277 10214 10278
subst 10222 10224 10137 10274 10279
+ 10095 10105
+ 10088 10281
+ 10116 10131
+ 10108 10283
= 10284 10241
= 10283 1
+ 10083 10094
+ 10081 10287
+ 10077 10288
+ 10074 10289
+ 10091 10290
+ 10128 10115
+ 10125 10292
+ 10122 10293
+ 10120 10294
+ 10112 10295
= 10296 1
+ 10091 10289
+ 10074 10298
+ 10112 10294
+ 10120 10300
= 10301 10149
= 10300 1
+ 10091 10288
+ 10077 10304
+ 10112 10293
+ 10122 10306
= 10307 10156
= 10306 1
+ 10091 10287
+ 10081 10310
+ 10112 10292
+ 10125 10312
= 10313 10163
+ 10112 10165
+ 10112 1
+ 10128 10316
= 10315 10317
* 344 305
* 382 10319
* 112 10320
* 17 10321
+ 10322 8
+ 10322 1
+ 5 10324
= 10323 10325
all 10326
spec 34 10091 2143
spec 10327 10083 10328
spec 10318 10094 10329
refl 10311
law 10331
subst 10314 10310 10212 10330 10332
+ 10112 10163
+ 10125 10316
= 10334 10335
spec 10327 10081 10328
spec 10336 10287 10337
subst 10309 10311 10213 10333 10338
refl 10305
law 10340
subst 10308 10304 10213 10339 10341
+ 10112 10156
+ 10122 10316
= 10343 10344
spec 10327 10077 10328
spec 10345 10288 10346
subst 10303 10305 10214 10342 10347
refl 10299
law 10349
subst 10302 10298 10214 10348 10350
+ 10112 10149
+ 10120 10316
= 10352 10353
spec 10327 10074 10328
spec 10354 10289 10355
subst 10297 10299 10215 10351 10356
+ 10094 10105
+ 10091 10358
+ 10115 10131
+ 10112 10360
= 10361 10316
= 10360 1
+ 10094 10104
+ 10074 10364
+ 10115 10130
+ 10120 10366
= 10367 10149
= 10366 1
+ 10094 10103
+ 10077 10370
+ 10115 10129
+ 10122 10372
= 10373 10156
= 10372 1
+ 10094 10083
+ 10081 10376
+ 10115 10128
+ 10125 10378
= 10379 10163
+ 10115 1
+ 1 10115
= 10381 10382
spec 15 10094 2143
spec 10383 10083 10384
refl 10377
law 10386
subst 10380 10376 10287 10385 10387
+ 10115 10163
+ 10125 10381
= 10389 10390
* 382 305
* 112 10392
* 17 10393
+ 10394 8
+ 10394 1
+ 5 10396
= 10395 10397
all 10398
spec 34 10094 2143
spec 10399 10081 10400
spec 10391 10083 10401
subst 10375 10377 10288 10388 10402
refl 10371
law 10404
subst 10374 10370 10288 10403 10405
+ 10115 10156
+ 10122 10381
= 10407 10408
spec 10399 10077 10400
spec 10409 10103 10410
subst 10369 10371 10289 10406 10411
refl 10365
law 10413
subst 10368 10364 10289 10412 10414
+ 10115 10149
+ 10120 10381
= 10416 10417
spec 10399 10074 10400
spec 10418 10104 10419
subst 10363 10365 10290 10415 10420
refl 10359
law 10422
subst 10362 10358 10290 10421 10423
+ 10116 1
+ 10112 10381
= 10425 10426
+ 10322 5
+ 10428 1
= 10429 10323
all 10430
spec 23 10091 2143
spec 10431 10094 10432
spec 10427 10105 10433
subst 10286 10359 10291 10424 10434
subst 10286 10291 10215 10357 10435
refl 10282
law 10437
subst 10285 10281 10215 10436 10438
+ 10117 1
+ 10108 10425
= 10440 10441
+ 10245 5
+ 10443 1
= 10444 10246
all 10445
spec 23 10088 2143
spec 10446 10095 10447
spec 10442 10105 10448
subst 10211 10282 10216 10439 10449
subst 10211 10216 10137 10280 10450
refl 10207
law 10452
subst 10210 10206 10137 10451 10453
+ 10118 1
+ 7308 10440
= 10455 10456
+ 10170 5
+ 10458 1
= 10459 10171
all 10460
spec 23 10085 2143
spec 10461 10096 10462
spec 10457 10105 10463
subst 10133 10207 10138 10454 10464
subst 10133 10138 10101 10205 10465
+ 10097 9408
+ 10118 9415
= 10468 10455
= 9415 1
+ 10074 10083
* 9217 10471
+ 10120 10128
* 9100 10473
= 10474 1
+ 10077 10081
+ 10471 10476
+ 10122 10125
+ 10473 10478
= 10479 1
+ 10083 10476
+ 10074 10481
+ 10128 10478
+ 10120 10483
= 10484 10149
= 10483 1
+ 10083 10081
+ 10077 10487
+ 10128 10125
+ 10122 10489
= 10490 10156
+ 1 10128
= 10165 10492
spec 15 10083 2143
spec 10493 10081 10494
refl 10488
law 10496
subst 10491 10487 10103 10495 10497
+ 10128 10156
+ 10122 10165
= 10499 10500
* 241 305
* 112 10502
* 17 10503
+ 10504 8
+ 10504 1
+ 5 10506
= 10505 10507
all 10508
spec 34 10083 2143
spec 10509 10077 10510
spec 10501 10081 10511
subst 10486 10488 10104 10498 10512
refl 10482
law 10514
subst 10485 10481 10104 10513 10515
+ 10473 1
+ 10120 10165
= 10517 10518
* 17 10075
+ 10520 5
+ 10521 1
+ 10520 8
= 10522 10523
all 10524
spec 23 10074 2143
spec 10525 10083 10526
spec 10519 10476 10527
subst 10480 10482 10105 10516 10528
* 51 10471
* 241 10471
+ 10530 10531
* 51 10473
* 382 10473
+ 10533 10534
= 10535 1
+ 10471 10531
+ 10473 10534
= 10538 10517
= 10534 1
* 241 10074
* 241 10083
+ 10541 10542
* 382 10120
* 382 10128
+ 10544 10545
= 10546 1
+ 10077 10542
+ 10122 10545
= 10549 10156
= 10545 1
* 241 10082
* 1 10552
* 382 10127
* 5 10554
= 10555 59
= 10554 1
* 241 9468
* 5 10558
* 382 10126
* 17 10560
= 10561 70
= 10560 1
* 10075 382
* 10092 1
* 127 7296
= 10565 10566
* 7342 1
* 241 59
= 10568 10569
all 10570
spec 86 112 2143
spec 10571 241 10572
spec 10567 382 10573
* 241 112
* 10575 382
* 382 127
* 10577 344
= 10578 7962
spec 7323 112 7324
refl 10576
law 10581
subst 10579 10575 10075 10580 10582
= 1 10578
* 10577 1
* 127 1
* 382 10586
= 10585 10587
spec 7360 112 7361
spec 10588 382 10589
subst 10584 10576 10558 10590 10582
subst 10563 10576 10564 10583 10591
subst 10563 10564 10079 10574 10592
refl 10559
law 10594
subst 10562 10558 10079 10593 10595
* 7329 9468
spec 7334 9468 7340
* 7342 9468
* 7344 10126
* 1 10126
= 10600 10601
refl 10599
law 10603
subst 10602 7342 7329 7348 10604
= 1 10600
spec 7355 9468 7362
subst 10606 10599 10552 10607 10604
subst 10557 10599 10597 10605 10608
subst 10557 10597 10559 10598 10609
subst 10557 10559 10080 10596 10610
refl 10553
law 10612
subst 10556 10552 10080 10611 10613
* 1 241
* 10615 10082
* 7982 1
* 5 7296
= 10617 10618
spec 86 1 2143
spec 85 241 10620
spec 10619 10082 10621
* 241 1
* 10623 10082
* 7990 10127
* 1 10127
= 10625 10626
spec 7323 1 7324
refl 10624
law 10629
subst 10627 10623 10615 10628 10630
= 1 10625
* 7990 1
* 382 59
= 10633 10634
spec 7360 1 7361
spec 10635 10082 10636
subst 10632 10624 10542 10637 10630
subst 10551 10624 10616 10631 10638
subst 10551 10616 10553 10622 10639
subst 10551 10553 10081 10614 10640
refl 10548
law 10642
subst 10550 10542 10081 10641 10643
+ 1 10545
= 10546 10645
= 10544 1
* 241 10073
* 1 10648
* 382 10119
* 5 10650
= 10651 59
= 10650 1
* 5 10575
* 17 10577
= 10655 70
refl 10654
law 10657
subst 10656 10575 10075 10580 10658
* 7329 112
spec 7334 112 7340
* 7342 112
* 7344 127
* 1 127
= 10663 10664
refl 10662
law 10666
subst 10665 7342 7329 7348 10667
= 1 10663
spec 7355 112 7362
subst 10669 10662 10648 10670 10667
subst 10653 10662 10660 10668 10671
subst 10653 10660 10654 10661 10672
subst 10653 10654 10076 10659 10673
refl 10649
law 10675
subst 10652 10648 10076 10674 10676
* 10615 10073
spec 10619 10073 10621
* 10623 10073
* 7990 10119
* 1 10119
= 10681 10682
refl 10680
law 10684
subst 10683 10623 10615 10628 10685
= 1 10681
spec 10635 10073 10636
subst 10687 10680 10541 10688 10685
subst 10647 10680 10678 10686 10689
subst 10647 10678 10649 10679 10690
subst 10647 10649 10077 10677 10691
refl 10543
law 10693
subst 10646 10541 10077 10692 10694
subst 10547 10548 10476 10644 10695
* 382 10149
+ 10544 7296
= 10697 10698
* 344 8
+ 7356 7295
= 10700 10701
all 10702
spec 74 241 2143
spec 10703 10074 10704
spec 10699 10083 10705
subst 10540 10543 10476 10696 10706
refl 10537
law 10708
subst 10539 10531 10476 10707 10709
+ 1 10534
= 10535 10711
= 10533 1
* 51 10074
* 51 10083
+ 10714 10715
* 51 10120
* 51 10128
+ 10717 10718
= 10719 1
+ 10074 10715
+ 10120 10718
= 10722 10149
spec 56 10083 2143
refl 10721
law 10725
subst 10723 10715 10083 10724 10726
+ 1 10718
= 10719 10728
spec 56 10074 2143
refl 10716
law 10731
subst 10729 10714 10074 10730 10732
subst 10720 10721 10471 10727 10733
* 51 10149
+ 10717 55
= 10735 10736
* 51 8
+ 245 55
= 10738 10739
all 10740
spec 74 51 2143
spec 10741 10074 10742
spec 10737 10083 10743
subst 10713 10716 10471 10734 10744
refl 10532
law 10746
subst 10712 10530 10471 10745 10747
subst 10536 10537 10477 10710 10748
spec 9611 10471 9612
subst 10475 10532 10477 10749 10750
subst 10475 10477 10105 10529 10751
* 9217 9407
* 9100 9414
= 10754 9609
= 9414 1
* 1 7982
+ 64 10757
* 10758 112
* 5 7984
+ 7312 10760
* 10761 127
= 10762 1
* 64 112
* 10757 112
+ 10764 10765
* 7312 127
* 10760 127
+ 10767 10768
= 10769 1
+ 10074 10765
+ 10120 10768
= 10772 10149
= 10768 1
* 7982 112
* 1 10775
* 7984 127
* 5 10777
= 10778 59
= 10777 1
* 5 7319
* 344 127
* 17 10782
= 10783 70
spec 7976 112 7977
refl 10781
law 10786
subst 10784 7319 9468 10785 10787
spec 7987 112 7988
subst 10780 10781 10082 10788 10789
refl 10776
law 10791
subst 10779 10775 10082 10790 10792
* 10760 1
* 5 7985
= 10794 10795
spec 85 7982 10620
spec 10796 112 10797
subst 10774 10776 10083 10793 10798
refl 10771
law 10800
subst 10773 10765 10083 10799 10801
+ 1 10768
= 10769 10803
* 7312 1
* 5 70
= 10805 10806
spec 85 5 10620
spec 10807 112 10808
refl 10766
law 10810
subst 10804 10764 10074 10809 10811
subst 10770 10771 10471 10802 10812
* 10761 1
+ 10805 10794
= 10814 10815
+ 7314 5
* 10817 1
+ 7378 59
= 10818 10819
all 10820
spec 80 64 2143
spec 10821 10757 10822
spec 10816 112 10823
subst 10763 10766 10471 10813 10824
= 9414 10664
= 9413 1
+ 5 7982
* 10828 1
+ 17 7984
* 10830 5
= 10831 1
+ 59 10617
* 7984 5
+ 69 10834
= 10835 1
+ 64 10617
+ 7312 10834
+ 7312 1
= 10838 10839
= 10834 1
* 5 7322
* 5 344
* 17 10843
= 10844 1
* 64 382
spec 10807 382 10808
* 69 344
= 10848 7962
refl 2062
law 10850
subst 10849 59 64 4705 10851
= 1 10848
spec 7338 1 7339
spec 84 382 10854
subst 10853 2062 10842 10855 10851
subst 10845 2062 10846 10852 10856
subst 10845 10846 10757 10847 10857
* 17 7356
= 10859 70
spec 7976 1 7977
refl 10618
law 10862
subst 10860 7296 7322 10861 10863
spec 7987 1 7988
subst 10841 10618 10842 10864 10865
subst 10841 10842 10757 10858 10866
refl 10837
law 10868
subst 10840 10617 10757 10867 10869
+ 1 10834
= 10835 10871
refl 10833
law 10873
subst 10872 59 64 4705 10874
subst 10836 10837 10758 10870 10875
* 10830 1
+ 70 7985
= 10877 10878
* 135 1
+ 480 59
= 10880 10881
all 10882
spec 80 5 2143
spec 10883 7982 10884
spec 10879 1 10885
subst 10832 10833 10758 10876 10886
= 9413 64
= 8298 1
* 9100 5
* 9171 17
= 10891 1
+ 245 7990
+ 9444 7992
= 10894 1
+ 5 7990
+ 17 7992
= 10897 25
refl 10896
law 10899
subst 10898 7990 7982 7995 10900
+ 1 7992
= 10894 10902
spec 56 5 2143
refl 10893
law 10905
subst 10903 245 5 10904 10906
subst 10895 10896 10828 10901 10907
spec 9645 5 9646
subst 10892 10893 10828 10908 10909
= 8298 4702
refl 384
law 10912
subst 10911 383 9100 9208 10913
subst 10889 10890 10828 10910 10914
refl 9406
law 10916
subst 10888 384 10828 10915 10917
subst 10827 10829 10758 10887 10918
subst 10826 9406 10758 10919 10068
subst 10756 10759 10471 10825 10920
refl 10753
law 10922
subst 10755 9407 10471 10921 10923
* 1 9414
= 9415 10925
refl 9408
law 10927
subst 10926 303 9217 9266 10928
subst 10470 10753 10472 10924 10929
subst 10470 10472 10105 10752 10930
refl 10467
law 10932
subst 10469 9408 10105 10931 10933
+ 1 9415
= 9416 10935
= 9412 1
+ 10085 10088
* 9100 10938
+ 7308 10108
* 9171 10940
= 10941 1
+ 10938 10095
+ 10940 1
+ 7308 10241
= 10944 10945
spec 10461 10088 10462
spec 10946 10095 10947
* 51 10938
* 382 10938
+ 10949 10950
* 51 10940
* 344 10940
+ 10952 10953
= 10954 1
+ 10938 10950
+ 10940 10953
= 10957 10944
= 10953 1
+ 10094 10091
spec 10383 10091 10384
* 382 10085
* 382 10088
+ 10962 10963
* 344 7308
* 344 10108
+ 10965 10966
= 10967 1
+ 10094 10963
+ 10115 10966
= 10970 10381
= 10966 1
* 382 10087
* 1 10973
* 344 10107
* 5 10975
= 10976 59
= 10975 1
* 382 10086
* 5 10979
* 344 10078
* 17 10981
= 10982 70
= 10981 1
* 382 241
* 127 10985
* 344 382
* 241 10987
= 10988 10623
spec 7976 241 7977
refl 10986
law 10991
subst 10989 10985 10078 10990 10992
* 10092 241
* 10113 1
* 241 7295
= 10995 10996
all 10635
spec 86 127 2143
spec 10998 382 10999
spec 10997 241 11000
* 10577 241
* 344 241
* 11003 382
= 11004 7322
spec 7976 127 7977
refl 11002
law 11007
subst 11005 10577 10092 11006 11008
= 1 11004
* 11003 1
* 344 10623
= 11011 11012
spec 8007 127 8008
spec 11013 241 11014
subst 11010 11002 10979 11015 11008
subst 10984 11002 10994 11009 11016
subst 10984 10994 10986 11001 11017
subst 10984 10986 10089 10993 11018
refl 10980
law 11020
subst 10983 10979 10089 11019 11021
* 7982 10086
spec 7987 10086 7988
* 7990 10086
* 7992 10078
* 1 10078
= 11026 11027
refl 11025
law 11029
subst 11028 7990 7982 7995 11030
= 1 11026
spec 8002 10086 8009
subst 11032 11025 10973 11033 11030
subst 10978 11025 11023 11031 11034
subst 10978 11023 10980 11024 11035
subst 10978 10980 10090 11022 11036
refl 10974
law 11038
subst 10977 10973 10090 11037 11039
* 7322 10087
* 10843 1
* 5 7295
= 11042 11043
spec 85 382 10620
spec 11044 10087 11045
* 7296 10087
* 7356 10107
* 1 10107
= 11048 11049
refl 11047
law 11051
subst 11050 7296 7322 10861 11052
= 1 11048
spec 8007 1 8008
spec 7359 10087 11055
subst 11054 11047 10963 11056 11052
subst 10972 11047 11041 11053 11057
subst 10972 11041 10974 11046 11058
subst 10972 10974 10091 11040 11059
refl 10969
law 11061
subst 10971 10963 10091 11060 11062
+ 1 10966
= 10967 11064
= 10965 1
* 382 10084
* 1 11067
* 344 7307
* 5 11069
= 11070 59
= 11069 1
* 5 10577
* 17 11003
= 11074 70
refl 11073
law 11076
subst 11075 10577 10092 11006 11077
* 7982 127
spec 7987 127 7988
* 7990 127
* 7992 241
= 11082 10615
refl 11081
law 11084
subst 11083 7990 7982 7995 11085
= 1 11082
spec 8002 127 8009
subst 11087 11081 11067 11088 11085
subst 11072 11081 11079 11086 11089
subst 11072 11079 11073 11080 11090
subst 11072 11073 10093 11078 11091
refl 11068
law 11093
subst 11071 11067 10093 11092 11094
* 7322 10084
spec 11044 10084 11045
* 7296 10084
* 7356 7307
* 1 7307
= 11099 11100
refl 11098
law 11102
subst 11101 7296 7322 10861 11103
= 1 11099
spec 7359 10084 11055
subst 11105 11098 10962 11106 11103
subst 11066 11098 11096 11104 11107
subst 11066 11096 11068 11097 11108
subst 11066 11068 10094 11095 11109
refl 10964
law 11111
subst 11065 10962 10094 11110 11112
subst 10968 10969 10960 11063 11113
* 344 10167
+ 10965 7295
= 11115 11116
* 305 8
* 305 1
+ 8003 11119
= 11118 11120
all 11121
spec 74 382 2143
spec 11122 10085 11123
spec 11117 10088 11124
subst 10959 10964 10960 11114 11125
subst 10959 10960 10095 10961 11126
refl 10956
law 11128
subst 10958 10950 10095 11127 11129
+ 1 10953
= 10954 11131
= 10952 1
* 51 10085
* 51 10088
+ 11134 11135
* 51 7308
* 51 10108
+ 11137 11138
= 11139 1
+ 10085 11135
+ 7308 11138
= 11142 10167
spec 56 10088 2143
refl 11141
law 11145
subst 11143 11135 10088 11144 11146
+ 1 11138
= 11139 11148
spec 56 10085 2143
refl 11136
law 11151
subst 11149 11134 10085 11150 11152
subst 11140 11141 10938 11147 11153
* 51 10167
+ 11137 55
= 11155 11156
spec 10741 10085 10742
spec 11157 10088 11158
subst 11133 11136 10938 11154 11159
refl 10951
law 11161
subst 11132 10949 10938 11160 11162
subst 10955 10956 10943 11130 11163
spec 9645 10938 9646
subst 10942 10951 10943 11164 11165
subst 10942 10943 10097 10948 11166
* 9100 9404
* 9171 9411
= 11169 9643
= 9411 1
* 1 7329
+ 64 11172
* 11173 127
+ 7312 7958
* 11175 241
= 11176 1
* 64 127
* 11172 127
+ 11178 11179
* 7958 241
+ 7377 11181
= 11182 1
+ 10085 11179
+ 7308 11181
= 11185 10167
= 11181 1
* 7329 127
* 1 11188
* 7331 241
* 5 11190
= 11191 59
= 11190 1
* 241 127
* 5 11194
* 17 10985
= 11196 70
spec 7323 127 7324
refl 11195
law 11199
subst 11197 11194 10086 11198 11200
spec 7334 127 7340
subst 11193 11195 10087 11201 11202
refl 11189
law 11204
subst 11192 11188 10087 11203 11205
* 7958 1
* 5 7332
= 11207 11208
spec 85 7329 10620
spec 11209 127 11210
subst 11187 11189 10088 11206 11211
refl 11184
law 11213
subst 11186 11179 10088 11212 11214
+ 1 11181
= 11182 11216
spec 10807 127 10808
refl 11180
law 11219
subst 11217 11178 10085 11218 11220
subst 11183 11184 10938 11215 11221
* 11175 1
+ 10805 11207
= 11223 11224
spec 10821 11172 10822
spec 11225 127 11226
subst 11177 11180 10938 11222 11227
= 9411 10615
= 9410 1
+ 1 10615
* 5 11231
* 17 10828
= 11233 1
* 5 10615
+ 59 11235
* 17 7982
+ 69 11237
= 11238 1
+ 64 11235
+ 7312 11237
= 11241 10839
= 11237 1
* 64 241
spec 10807 241 10808
= 7300 7322
refl 1539
law 11247
subst 11246 59 64 4705 11248
= 1 7300
spec 84 241 10854
subst 11250 1539 11235 11251 11248
subst 11243 1539 11244 11249 11252
subst 11243 11244 11172 11245 11253
refl 11240
law 11255
subst 11242 11235 11172 11254 11256
+ 1 11237
= 11238 11258
refl 11236
law 11260
subst 11259 59 64 4705 11261
subst 11239 11240 11173 11257 11262
* 112 8
+ 148 480
= 11264 11265
all 11266
spec 74 5 2143
spec 11267 1 11268
spec 72 10615 11269
subst 11234 11236 11173 11263 11270
= 9410 70
= 384 1
* 9217 1
= 10890 1
+ 55 10623
= 10893 1
+ 1 10623
= 10896 8
refl 11278
law 11280
subst 11279 10623 10615 10628 11281
+ 1 7990
= 10893 11283
spec 56 1 2143
refl 11276
law 11286
subst 11284 55 1 11285 11287
subst 11277 11278 11231 11282 11288
spec 9611 1 9612
subst 11275 11276 11231 11289 11290
= 384 64
refl 8295
law 11293
subst 11292 303 9217 9266 11294
subst 11273 11274 11231 11291 11295
refl 9403
law 11297
subst 11272 8295 11231 11296 11298
subst 11230 11232 11173 11271 11299
subst 11229 9403 11173 11300 9815
subst 11171 11174 10938 11228 11301
refl 11168
law 11303
subst 11170 9404 10938 11302 11304
* 1 9411
= 9412 11306
refl 9405
law 11308
subst 11307 383 9100 9208 11309
subst 10937 11168 10939 11305 11310
subst 10937 10939 10097 11167 11311
refl 9409
law 11313
subst 10936 9405 10097 11312 11314
subst 9417 10467 10106 10934 11315
subst 9417 10106 10101 10466 11316
subst 10102 9409 10101 11317 11314
* 5 10078
* 1 11319
+ 11320 10757
+ 11172 11321
+ 64 11322
+ 112 127
* 11323 11324
* 17 10109
* 5 11326
+ 11327 10760
+ 7958 11328
+ 7312 11329
+ 127 241
* 11330 11331
= 11332 1
+ 10074 10085
+ 11334 10136
+ 10120 7308
+ 11336 10141
= 11337 1
+ 11336 1
= 11339 10201
spec 10525 10085 10526
spec 11340 10136 11341
subst 11338 10146 10101 10199 11342
* 64 11324
* 11322 11324
+ 11344 11345
* 7312 11331
* 11329 11331
+ 11347 11348
= 11349 1
+ 11334 11345
+ 11336 11348
= 11352 11339
= 11348 1
+ 10077 10088
+ 11355 10213
+ 10122 10108
+ 11357 10218
= 11358 1
+ 11357 1
= 11360 10267
* 112 10113
* 17 11362
+ 11363 5
+ 11364 1
+ 11363 8
= 11365 11366
all 11367
spec 23 10077 2143
spec 11368 10088 11369
spec 11361 10213 11370
subst 11359 10230 10136 10265 11371
* 11172 11324
* 11321 11324
+ 11373 11374
* 7958 11331
* 11328 11331
+ 11376 11377
= 11378 1
+ 11355 11374
+ 11357 11377
= 11381 11360
= 11377 1
+ 10081 10091
+ 11384 10287
+ 10125 10112
+ 11386 10292
= 11387 1
+ 11386 1
= 11389 10335
* 241 10319
* 112 11391
* 17 11392
+ 11393 5
+ 11394 1
+ 11393 8
= 11395 11396
all 11397
spec 23 10081 2143
spec 11398 10091 11399
spec 11390 10287 11400
subst 11388 10311 10213 10333 11401
* 11320 11324
* 10757 11324
+ 11403 11404
* 11327 11331
* 10760 11331
+ 11406 11407
= 11408 1
+ 11384 11404
+ 11386 11407
= 11411 11389
= 11407 1
* 10757 127
+ 10765 11414
* 10760 241
+ 10768 11416
= 11417 1
+ 10083 11414
+ 10128 11416
= 11420 10165
= 11416 1
* 1 11079
* 7984 241
* 5 11424
= 11425 59
= 11424 1
subst 11427 11073 10093 11078 11080
refl 11423
law 11429
subst 11426 11079 10093 11428 11430
spec 10796 127 10797
subst 11422 11423 10094 11431 11432
refl 11419
law 11434
subst 11421 11414 10094 11433 11435
+ 1 11416
= 11417 11437
refl 11415
law 11439
subst 11438 10765 10083 10799 11440
subst 11418 11419 10287 11436 11441
* 10760 128
+ 10768 10794
= 11443 11444
* 112 305
* 17 11446
* 11447 8
* 11447 5
* 11447 1
+ 11449 11450
= 11448 11451
all 11452
spec 74 10757 2143
spec 11453 112 11454
spec 11445 127 11455
subst 11413 11415 10287 11442 11456
refl 11410
law 11458
subst 11412 11404 10287 11457 11459
+ 1 11407
= 11408 11461
= 11406 1
* 11320 112
* 11320 127
+ 11464 11465
* 11327 127
* 11327 241
+ 11467 11468
= 11469 1
+ 10081 11465
+ 10125 11468
= 11472 10163
= 11468 1
* 11319 127
* 1 11475
* 11326 241
* 5 11477
= 11478 59
= 11477 1
* 10078 127
* 5 11481
* 10109 241
* 17 11483
= 11484 70
= 11483 1
* 241 10092
* 382 10113
= 11488 1
* 10086 382
* 10078 1
* 241 7296
= 11491 11492
spec 10998 241 10999
spec 11493 382 11494
* 11194 382
* 10985 344
= 11497 7962
refl 11496
law 11499
subst 11498 11194 10086 11198 11500
= 1 11497
* 10985 1
* 382 10623
= 11503 11504
spec 7360 127 7361
spec 11505 382 11506
subst 11502 11496 11487 11507 11500
subst 11489 11496 11490 11501 11508
subst 11489 11490 10089 11495 11509
* 241 10577
* 382 11003
= 11512 7296
refl 11511
law 11514
subst 11513 10577 10092 11006 11515
* 10109 1
* 382 7295
= 11517 11518
spec 7360 382 7361
spec 11519 127 11520
subst 11486 11511 11487 11516 11521
subst 11486 11487 10089 11510 11522
refl 11482
law 11524
subst 11485 11481 10089 11523 11525
* 11326 1
* 17 11517
= 11527 11528
spec 7338 10078 7339
spec 11529 127 11530
subst 11480 11482 10090 11526 11531
refl 11476
law 11533
subst 11479 11475 10090 11532 11534
* 11327 1
* 5 11527
= 11536 11537
spec 85 11319 10620
spec 11538 127 11539
subst 11474 11476 10091 11535 11540
refl 11471
law 11542
subst 11473 11465 10091 11541 11543
+ 1 11468
= 11469 11545
= 11467 1
* 11319 112
* 1 11548
* 11326 127
* 5 11550
= 11551 59
= 11550 1
* 10078 112
* 5 11554
* 10109 127
* 17 11556
= 11557 70
= 11556 1
* 241 7319
* 382 10782
= 11561 7296
refl 11560
law 11563
subst 11562 7319 9468 10785 11564
spec 11519 112 11520
subst 11559 11560 10558 11565 11566
subst 11559 10558 10079 10593 11567
refl 11555
law 11569
subst 11558 11554 10079 11568 11570
spec 11529 112 11530
subst 11553 11555 10080 11571 11572
refl 11549
law 11574
subst 11552 11548 10080 11573 11575
spec 11538 112 11539
subst 11547 11549 10081 11576 11577
refl 11466
law 11579
subst 11546 11464 10081 11578 11580
subst 11470 11471 11384 11544 11581
* 11327 128
+ 11467 11536
= 11583 11584
* 112 10319
* 17 11586
* 11587 8
* 11587 5
* 11587 1
+ 11589 11590
= 11588 11591
all 11592
spec 74 11320 2143
spec 11593 112 11594
spec 11585 127 11595
subst 11463 11466 11384 11582 11596
refl 11405
law 11598
subst 11462 11403 11384 11597 11599
subst 11409 11410 11385 11460 11600
* 11328 1
+ 11536 10794
= 11602 11603
+ 11587 5
* 11605 1
+ 11590 59
= 11606 11607
all 11608
spec 80 11320 2143
spec 11609 10757 11610
spec 11604 11324 11611
subst 11383 11405 11385 11601 11612
subst 11383 11385 10213 11402 11613
refl 11380
law 11615
subst 11382 11374 10213 11614 11616
+ 1 11377
= 11378 11618
= 11376 1
* 11172 112
+ 11621 11179
* 7958 127
+ 11623 11181
= 11624 1
+ 10077 11179
+ 10122 11181
= 11627 10156
refl 11626
law 11629
subst 11628 11179 10088 11212 11630
= 11624 11216
= 11623 1
* 1 10660
* 7331 127
* 5 11635
= 11636 59
= 11635 1
subst 11638 10654 10076 10659 10661
refl 11634
law 11640
subst 11637 10660 10076 11639 11641
spec 11209 112 11210
subst 11633 11634 10077 11642 11643
refl 11622
law 11645
subst 11632 11621 10077 11644 11646
subst 11625 11626 11355 11631 11647
* 7958 128
+ 11623 11207
= 11649 11650
* 17 9537
* 11652 8
* 11652 5
* 11652 1
+ 11654 11655
= 11653 11656
all 11657
spec 74 11172 2143
spec 11658 112 11659
spec 11651 127 11660
subst 11620 11622 11355 11648 11661
refl 11375
law 11663
subst 11619 11373 11355 11662 11664
subst 11379 11380 11356 11617 11665
* 11329 1
+ 11207 11602
= 11667 11668
+ 11652 5
* 11670 1
+ 11655 59
= 11671 11672
all 11673
spec 80 11172 2143
spec 11674 11321 11675
spec 11669 11324 11676
subst 11354 11375 11356 11666 11677
subst 11354 11356 10136 11372 11678
refl 11351
law 11680
subst 11353 11345 10136 11679 11681
+ 1 11348
= 11349 11683
= 11347 1
+ 10764 11178
+ 10767 7377
= 11687 1
+ 10074 11178
+ 10120 7377
= 11690 10149
refl 11689
law 11692
subst 11691 11178 10085 11218 11693
+ 1 7377
= 11687 11695
refl 11686
law 11697
subst 11696 10764 10074 10809 11698
subst 11688 11689 11334 11694 11699
* 7312 128
+ 10767 10805
= 11701 11702
* 7314 8
* 7314 5
+ 11705 7378
= 11704 11706
all 11707
spec 74 64 2143
spec 11708 112 11709
spec 11703 127 11710
subst 11685 11686 11334 11700 11711
refl 11346
law 11713
subst 11684 11344 11334 11712 11714
subst 11350 11351 11335 11682 11715
* 11330 1
+ 10805 11667
= 11717 11718
spec 10821 11322 10822
spec 11719 11324 11720
subst 11333 11346 11335 11716 11721
subst 11333 11335 10101 11343 11722
* 11323 240
* 11330 1686
= 11725 11717
+ 1 241
= 2248 11727
spec 15 127 2143
spec 11728 112 11729
refl 11724
law 11731
subst 11726 240 11324 11730 11732
* 1 1686
= 9401 11734
= 9400 1
* 10828 11231
* 10830 10828
= 11738 1
+ 11173 11321
+ 11175 1
+ 7958 1
+ 7312 11742
= 11741 11743
+ 10817 1
+ 7314 8
= 11745 11746
all 11747
spec 23 64 2143
spec 11748 11172 11749
spec 11744 11321 11750
* 7982 11231
+ 11232 11752
* 7984 10828
+ 11233 11754
= 11755 1
+ 11173 11752
+ 11175 11754
= 11758 11741
= 11754 1
+ 10757 11320
+ 10760 1
+ 1 10760
= 11762 11763
spec 15 10757 2143
spec 11764 11320 11765
* 7982 10615
+ 10617 11767
* 7984 7982
+ 10834 11769
= 11770 1
+ 10757 11767
+ 10760 11769
= 11773 11762
= 11769 1
* 5 11027
* 5 10109
* 17 11777
= 11778 1
* 64 10078
spec 10807 10078 10808
* 59 10078
* 69 10109
* 1 10109
= 11783 11784
refl 11782
law 11786
subst 11785 59 64 4705 11787
= 1 11783
spec 84 10078 10854
subst 11789 11782 11776 11790 11787
subst 11779 11782 11780 11788 11791
subst 11779 11780 11320 11781 11792
* 382 10615
* 5 11794
* 344 7982
* 17 11796
= 11797 70
= 11796 1
* 1 10985
* 5 10987
= 11801 59
refl 11800
law 11803
subst 11802 10985 10078 10990 11804
* 7322 241
spec 11044 241 11045
* 7296 241
* 7356 382
= 11809 7322
refl 11808
law 11811
subst 11810 7296 7322 10861 11812
= 1 11809
spec 7359 241 11055
subst 11814 11808 11794 11815 11812
subst 11799 11808 11806 11813 11816
subst 11799 11806 11800 11807 11817
subst 11799 11800 11027 11805 11818
refl 11795
law 11820
subst 11798 11794 11027 11819 11821
spec 7987 10615 7988
subst 11775 11795 11776 11822 11823
subst 11775 11776 11320 11793 11824
refl 11772
law 11826
subst 11774 11767 11320 11825 11827
+ 1 11769
= 11770 11829
refl 11768
law 11831
subst 11830 10617 10757 10867 11832
subst 11771 11772 11761 11828 11833
* 7984 8
+ 10834 7985
= 11835 11836
* 11446 8
* 11446 5
* 11446 1
+ 11839 11840
= 11838 11841
all 11842
spec 74 7982 2143
spec 11843 1 11844
spec 11837 10615 11845
subst 11760 11768 11761 11834 11846
subst 11760 11761 11321 11766 11847
refl 11757
law 11849
subst 11759 11752 11321 11848 11850
+ 1 11754
= 11755 11852
refl 11753
law 11854
subst 11853 11232 11173 11271 11855
subst 11756 11757 11740 11851 11856
spec 10879 11231 10885
subst 11739 11753 11740 11857 11858
subst 11739 11740 11323 11751 11859
* 10828 8295
* 10830 384
= 11862 10877
refl 11861
law 11864
subst 11863 8295 11231 11296 11865
* 1 384
= 9400 11867
refl 8296
law 11869
subst 11868 384 10828 10915 11870
subst 11736 11861 11737 11866 11871
subst 11736 11737 11323 11860 11872
refl 8297
law 11874
subst 11735 8296 11323 11873 11875
subst 9402 11724 11325 11733 11876
subst 9402 11325 10101 11723 11877
subst 9402 10101 9409 11318 11878
subst 9402 9409 8298 10072 11879
mp 8299 9399 11880
mp 8294 2143 11881
intro 11882
gen 11883
mp 7243 7244 11884
intro 11885
dne 11886
mp 8262 2143 11887
intro 11888
gen 11889
mp 7243 7244 11890
intro 11891
dne 11892
mp 8228 2143 11893
intro 11894
gen 11895
mp 7243 7244 11896
intro 11897
dne 11898
intro 11899
intro 11900
intro 11901
gen 11902
gen 11903
gen 11904
gen 11905
gen 11906
mp 1724 8203 11907
intro 11908
mp 1211 2143 2143
intro 11910
intro 11911
mp 1213 2143 11912
intro 11913
dne 11914
spec 1106 112 2143
mp 1034 11916 2143
intro 11917
mp 1108 11915 11918
= 4711 112
= 7305 127
* 127 112
* 11922 344
= 11923 241
* 11194 305
= 11925 382
* 10985 334
= 11927 1
= 1 344
= 3627 1122
imp 11930 89
all 11931
imp 11932 89
+ 1127 334
= 17 11934
imp 11935 89
all 11936
imp 11937 89
imp 11938 89
imp 11933 11939
imp 11940 89
imp 11941 89
imp 1118 11942
imp 11943 89
imp 11944 89
imp 259 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
= 3801 3063
imp 11954 89
all 11955
imp 11956 89
+ 3068 260
= 17 11958
imp 11959 89
all 11960
imp 11961 89
imp 11962 89
imp 11957 11963
imp 11964 89
imp 11965 89
imp 3060 11966
imp 11967 89
imp 11968 89
imp 259 11969
imp 11970 89
imp 11971 89
all 11972
imp 11973 89
imp 11974 89
all 11975
imp 11976 89
= 381 3063
imp 11978 89
all 11979
imp 11980 89
+ 3068 112
= 17 11982
imp 11983 89
all 11984
imp 11985 89
imp 11986 89
imp 11981 11987
imp 11988 89
imp 11989 89
imp 3060 11990
imp 11991 89
imp 11992 89
imp 259 11993
imp 11994 89
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
all 11999
imp 12000 89
= 344 1
imp 12001 12002
imp 11977 12003
= 381 3646
imp 12005 89
all 12006
imp 12007 89
+ 3651 112
= 17 12009
imp 12010 89
all 12011
imp 12012 89
imp 12013 89
imp 12008 12014
imp 12015 89
imp 12016 89
imp 3644 12017
imp 12018 89
imp 12019 89
imp 259 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
imp 12028 104
imp 4972 12029
all 12030
spec 1441 260 2143
spec 12031 382 12032
spec 12004 17 12033
mp 11953 12034 2143
mp 1147 12035 2143
refl 382
law 12037
subst 11929 382 17 12036 12038
* 10615 334
= 12040 112
= 1 382
= 3046 1159
imp 12043 89
all 12044
imp 12045 89
+ 1164 305
= 17 12047
imp 12048 89
all 12049
imp 12050 89
imp 12051 89
imp 12046 12052
imp 12053 89
imp 12054 89
imp 1155 12055
imp 12056 89
imp 12057 89
imp 259 12058
imp 12059 89
imp 12060 89
all 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
= 381 1122
imp 12067 89
all 12068
imp 12069 89
+ 1127 112
= 17 12071
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
imp 12070 12076
imp 12077 89
imp 12078 89
imp 1118 12079
imp 12080 89
imp 12081 89
imp 259 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
imp 12087 89
all 12088
imp 12089 89
= 382 1
imp 12090 12091
imp 11953 12092
imp 12001 104
imp 4848 12094
all 12095
spec 1441 334 2143
spec 12096 241 12097
spec 12093 5 12098
mp 12066 12099 2143
mp 1184 12100 2143
refl 241
law 12102
subst 12042 241 5 12101 12103
* 70 334
= 12105 112
= 1097 1513
imp 12107 89
all 12108
imp 12109 89
+ 1518 344
= 17 12111
imp 12112 89
all 12113
imp 12114 89
imp 12115 89
imp 12110 12116
imp 12117 89
imp 12118 89
imp 1510 12119
imp 12120 89
imp 12121 89
imp 259 12122
imp 12123 89
imp 12124 89
all 12125
imp 12126 89
imp 12127 89
all 12128
imp 12129 89
= 3046 1478
imp 12131 89
all 12132
imp 12133 89
+ 1483 305
= 17 12135
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
imp 12134 12140
imp 12141 89
imp 12142 89
imp 1475 12143
imp 12144 89
imp 12145 89
imp 259 12146
imp 12147 89
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
all 12152
imp 12153 89
= 241 1
imp 9303 12155
imp 12154 12156
= 381 1159
imp 12158 89
all 12159
imp 12160 89
+ 1164 112
= 17 12162
imp 12163 89
all 12164
imp 12165 89
imp 12166 89
imp 12161 12167
imp 12168 89
imp 12169 89
imp 1155 12170
imp 12171 89
imp 12172 89
imp 259 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
imp 12178 89
all 12179
imp 12180 89
imp 12181 104
imp 1184 12182
all 12183
spec 1441 344 2143
spec 12184 127 12185
spec 12157 1 12186
mp 12130 12187 2143
imp 734 299
all 12189
all 12190
* 380 5
s 12192
= 343 12193
imp 12194 89
all 12195
imp 12196 89
* 1 12193
+ 12198 127
= 17 12199
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
imp 12197 12204
imp 12205 89
imp 12206 89
imp 12191 12207
imp 12208 89
imp 12209 89
imp 259 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
imp 12215 89
all 12216
imp 12217 89
+ 334 344
= 1109 12219
+ 1 305
= 2909 12221
= 127 305
imp 12222 12223
= 11727 13
= 241 5
imp 12225 12226
all 12227
spec 46 112 2143
spec 12228 344 12229
spec 12224 334 12230
+ 260 127
= 12232 1
+ 260 305
= 1 12234
refl 12219
law 12236
subst 12235 12219 260 2143 12237
subst 12233 260 12219 12238 2143
mp 12220 12231 12239
subst 12218 112 344 12240 2143
mp 4681 12188 12241
subst 4691 127 1 12242 4693
subst 12106 1 127 12243 2143
subst 12041 5 241 12104 12244
subst 11928 17 382 12039 12245
intro 12246
mp 1186 2143 2143
intro 12248
intro 12249
mp 1188 2143 12250
intro 12251
dne 12252
mp 1186 12247 12253
intro 12254
mp 410 2143 2143
intro 12256
intro 12257
mp 1188 2143 12258
intro 12259
dne 12260
mp 410 12255 12261
intro 12262
mp 1189 2143 2143
intro 12264
intro 12265
mp 1191 2143 12266
intro 12267
dne 12268
mp 1189 12263 12269
intro 12270
mp 1184 2143 2143
intro 12272
intro 12273
mp 1191 2143 12274
intro 12275
dne 12276
mp 1184 12271 12277
intro 12278
mp 1192 2143 2143
intro 12280
intro 12281
mp 1194 2143 12282
intro 12283
dne 12284
mp 1192 12279 12285
intro 12286
mp 1147 2143 2143
intro 12288
intro 12289
mp 1194 2143 12290
intro 12291
dne 12292
mp 1147 12287 12293
intro 12294
mp 1195 2143 2143
intro 12296
intro 12297
mp 1197 2143 12298
intro 12299
dne 12300
mp 1195 12295 12301
intro 12302
mp 1110 2143 2143
intro 12304
intro 12305
mp 1197 2143 12306
intro 12307
dne 12308
mp 1110 12303 12309
intro 12310
mp 1198 12311 2143
mp 11926 2143 12312
intro 12313
gen 12314
mp 1200 2143 12315
intro 12316
dne 12317
mp 11924 2143 12318
intro 12319
gen 12320
mp 1203 2143 12321
intro 12322
dne 12323
mp 11921 2143 12324
intro 12325
gen 12326
mp 1206 2143 12327
intro 12328
dne 12329
mp 11920 2143 12330
intro 12331
gen 12332
mp 1209 11919 12333
intro 12334
dne 12335
intro 12336
intro 12337
intro 12338
intro 12339
intro 12340
gen 12341
gen 12342
gen 12343
gen 12344
gen 12345
gen 12346
gen 12347
mp 1454 11909 12348
intro 12349
= 343 8112
imp 12351 89
all 12352
imp 12353 89
+ 8117 127
= 17 12355
imp 12356 89
all 12357
imp 12358 89
imp 12359 89
imp 12354 12360
imp 12361 89
imp 12362 89
imp 8110 12363
imp 12364 89
imp 12365 89
imp 259 12366
imp 12367 89
imp 12368 89
all 12369
imp 12370 89
imp 12371 89
all 12372
imp 12373 89
imp 8137 104
imp 12374 12375
all 12376
all 12377
imp 1441 12378
all 12379
imp 1341 104
imp 1282 12381
all 12382
all 12383
ind 1441
spec 1343 5 2143
mp 1282 12386 2143
subst 6601 51 1 8098 12387
intro 12388
intro 12389
gen 12390
gen 12391
mp 12384 12385 12392
= 17 529
imp 12394 89
imp 410 12395
imp 12396 89
imp 12397 89
all 12398
= 169 306
imp 12400 89
all 12401
imp 12402 89
imp 12403 299
all 12404
all 12405
* 3196 5
s 12407
= 381 12408
imp 12409 89
all 12410
imp 12411 89
* 1 12408
+ 12413 112
= 17 12414
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
imp 12412 12419
imp 12420 89
imp 12421 89
imp 12406 12422
imp 12423 89
imp 12424 89
imp 259 12425
imp 12426 89
imp 12427 89
all 12428
imp 12429 89
imp 12430 89
all 12431
imp 12432 89
= 5 789
imp 12434 89
imp 4633 12435
imp 12436 89
imp 12437 89
all 12438
imp 12439 89
imp 12433 12440
spec 1412 17 2143
spec 12441 5 12442
mp 12374 12443 2143
= 17 789
imp 12445 89
imp 4633 12446
imp 12447 89
imp 12448 89
all 12449
= 343 12408
imp 12451 89
all 12452
imp 12453 89
+ 12413 127
= 17 12455
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
imp 12454 12460
imp 12461 89
imp 12462 89
imp 12406 12463
imp 12464 89
imp 12465 89
imp 259 12466
imp 12467 89
imp 12468 89
all 12469
imp 12470 89
imp 12471 89
all 12472
imp 12473 89
= 169 1043
imp 12475 89
all 12476
imp 12477 89
imp 12478 299
all 12479
all 12480
* 3263 5
s 12482
= 381 12483
imp 12484 89
all 12485
imp 12486 89
* 1 12483
+ 12488 112
= 17 12489
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
imp 12487 12494
imp 12495 89
imp 12496 89
imp 12481 12497
imp 12498 89
imp 12499 89
imp 259 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
all 12506
imp 12507 89
= 5 8295
imp 12509 89
imp 4928 12510
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
imp 12508 12515
spec 1412 112 2143
spec 12516 5 12517
mp 12474 12518 2143
= 9419 1
mp 12445 2143 2143
intro 12521
intro 12522
mp 12447 2143 12523
intro 12524
dne 12525
subst 3140 17 789 12526 3979
= 9419 8295
imp 4928 6601
imp 333 12529
imp 5028 104
imp 1820 12531
all 12532
spec 12533 5 2143
spec 12530 1 12534
= 112 786
imp 12536 89
imp 372 12537
mp 372 2143 2143
intro 12539
intro 12540
mp 12538 2143 12541
intro 12542
dne 12543
mp 372 12535 12544
mp 4633 2143 2143
intro 12546
intro 12547
mp 12447 2143 12548
intro 12549
dne 12550
mp 4633 12545 12551
refl 786
law 12553
subst 12528 5 1 12552 12554
subst 12520 789 17 12527 12555
mp 12536 2143 2143
intro 12557
intro 12558
mp 12538 2143 12559
intro 12560
dne 12561
subst 7304 786 17 12556 12562
mp 6068 2143 12563
intro 12564
gen 12565
mp 12450 12519 12566
intro 12567
dne 12568
mp 37 2143 12569
intro 12570
gen 12571
mp 12399 12444 12572
intro 12573
dne 12574
intro 12575
intro 12576
gen 12577
gen 12578
intro 12579
gen 12580
mp 12380 12393 12581
mp 1442 12350 12582
intro 12583
imp 12399 89
= 112 789
imp 12586 89
imp 4633 12587
imp 12588 89
imp 12589 89
all 12590
imp 12591 89
s 9419
= 7 12593
imp 12594 89
all 12595
imp 12596 89
* 1 12593
+ 12598 5
= 112 12599
imp 12600 89
all 12601
imp 12602 89
imp 12603 89
imp 12597 12604
imp 12605 89
imp 12606 89
all 12607
= 241 272
imp 12609 89
all 12610
imp 12611 89
imp 12612 89
imp 270 12613
imp 12614 89
imp 12615 89
all 12616
imp 12617 89
all 12618
spec 561 5 2143
spec 12619 1 12620
spec 559 112 12621
= 127 8295
imp 12623 89
imp 4928 12624
imp 12625 89
imp 12626 89
all 12627
imp 12628 89
spec 12627 1 2143
= 127 252
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
imp 250 12635
imp 12636 89
= 382 272
imp 12638 89
all 12639
imp 12640 89
imp 12641 89
imp 270 12642
imp 12643 89
= 382 291
imp 12645 89
all 12646
imp 12647 89
imp 12648 89
imp 289 12649
imp 12650 89
imp 12644 12651
imp 376 12652
all 12653
all 12654
= 169 385
imp 12656 89
all 12657
imp 12658 89
+ 390 17
= 127 12660
imp 12661 89
all 12662
imp 12663 89
imp 12664 89
imp 12659 12665
imp 12666 89
imp 12667 89
imp 12655 12668
imp 12669 89
imp 12670 89
imp 12637 12671
imp 12672 89
imp 12673 89
all 12674
imp 12675 89
spec 4631 17 2143
s 9444
= 244 12678
imp 12679 89
all 12680
imp 12681 89
* 1 12678
+ 12683 51
= 112 12684
imp 12685 89
all 12686
imp 12687 89
imp 12688 89
imp 12682 12689
imp 12690 89
* 283 127
s 12692
= 282 12693
imp 12694 89
all 12695
imp 12696 89
* 1 12693
+ 12698 280
= 241 12699
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
imp 12697 12704
imp 12705 89
imp 962 12706
imp 1372 12707
all 12708
all 12709
imp 12710 12607
imp 12711 89
imp 12712 89
imp 12691 12713
imp 12714 89
spec 12674 5 2143
mp 12691 2143 2143
= 7 607
imp 12718 89
all 12719
imp 12720 89
* 1 607
+ 12722 5
= 382 12723
imp 12724 89
all 12725
imp 12726 89
imp 12727 89
imp 12721 12728
imp 12729 89
+ 12193 1
* 2475 241
s 12732
= 12731 12733
imp 12734 89
all 12735
imp 12736 89
* 1 12733
+ 12738 12192
= 382 12739
imp 12740 89
all 12741
imp 12742 89
imp 12743 89
imp 12737 12744
imp 12745 89
imp 12730 12746
imp 4465 12747
* 283 382
s 12749
= 282 12750
imp 12751 89
all 12752
imp 12753 89
* 1 12750
+ 12755 280
= 344 12756
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
imp 12754 12761
imp 12762 89
imp 749 12763
imp 12478 12764
all 12765
spec 12766 5 2143
spec 12748 1 12767
= 4719 345
imp 12769 89
all 12770
imp 12771 89
= 4818 5
imp 12773 89
all 12774
imp 12775 89
imp 12776 2165
imp 4434 12777
imp 108 6076
imp 2317 12779
all 12780
spec 125 6 2143
spec 12781 382 12782
spec 12778 383 12783
mp 1372 12784 2143
spec 102 382 2143
mp 12772 12785 12786
mp 8107 12768 12787
mp 962 12788 2143
intro 12789
intro 12790
gen 12791
gen 12792
mp 12710 2143 12793
mp 12606 12794 2143
intro 12795
mp 12712 12717 12796
intro 12797
mp 12715 12716 12798
intro 12799
mp 12676 12677 12800
intro 12801
mp 4633 2143 12802
+ 1377 1
* 1643 17
s 12805
= 12804 12806
imp 12807 89
all 12808
imp 12809 89
* 1 12806
+ 12811 1376
= 112 12812
imp 12813 89
all 12814
imp 12815 89
imp 12816 89
imp 12810 12817
imp 12818 89
= 343 12806
imp 12820 89
all 12821
imp 12822 89
+ 12811 127
= 112 12824
imp 12825 89
all 12826
imp 12827 89
imp 12828 89
imp 12823 12829
imp 12830 89
* 3196 112
s 12832
= 304 12833
imp 12834 89
all 12835
imp 12836 89
* 1 12833
+ 12838 241
= 127 12839
imp 12840 89
all 12841
imp 12842 89
imp 12843 89
imp 12837 12844
imp 12845 89
= 7 12833
imp 12847 89
all 12848
imp 12849 89
+ 12838 5
= 127 12851
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
imp 12850 12856
imp 12857 89
imp 12858 7304
imp 12846 12859
* 3263 127
s 12861
= 169 12862
imp 12863 89
all 12864
imp 12865 89
* 1 12862
+ 12867 17
= 241 12868
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
imp 12866 12873
imp 12874 89
= 7 12862
imp 12876 89
all 12877
imp 12878 89
+ 12867 5
= 241 12880
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
imp 12879 12885
imp 12886 89
imp 12887 104
imp 12875 12888
all 12889
= 169 607
imp 12891 89
all 12892
imp 12893 89
+ 12722 17
= 382 12895
imp 12896 89
all 12897
imp 12898 89
imp 12899 89
imp 12894 12900
imp 12901 89
imp 12730 104
imp 12902 12903
all 12904
all 12905
= 344 685
imp 12907 89
all 12908
imp 12909 89
imp 12910 89
imp 683 12911
imp 12912 89
= 344 835
imp 12914 89
all 12915
imp 12916 89
imp 12917 89
imp 834 12918
imp 12919 89
imp 12920 104
imp 12913 12921
all 12922
all 12923
all 12924
spec 848 17 2143
spec 12925 5 12926
spec 12906 342 12927
spec 12890 112 12928
spec 12860 789 12929
mp 12831 12930 2143
= 304 303
imp 12932 89
all 12933
imp 12934 89
= 2771 383
imp 12936 89
all 12937
imp 12938 89
s 9422
= 7 12940
imp 12941 89
all 12942
imp 12943 89
* 1 12940
+ 12945 5
= 127 12946
imp 12947 89
all 12948
imp 12949 89
imp 12950 89
imp 12944 12951
imp 12952 89
+ 385 1
= 12954 12833
imp 12955 89
all 12956
imp 12957 89
+ 12838 384
= 127 12959
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
imp 12958 12964
imp 12965 89
imp 12953 12966
imp 12939 12967
imp 8107 12707
all 12969
spec 12970 127 2143
spec 12968 1 12971
spec 92 342 2143
mp 12935 12972 12973
mp 12606 12974 2143
mp 12819 12931 12975
mp 12586 12803 12976
intro 12977
mp 12589 12630 12978
intro 12979
mp 12629 2143 12980
intro 12981
gen 12982
mp 12608 12622 12983
intro 12984
dne 12985
intro 12986
mp 1356 2143 2143
intro 12988
intro 12989
mp 1358 2143 12990
intro 12991
dne 12992
mp 1356 12987 12993
intro 12994
mp 994 2143 2143
intro 12996
intro 12997
mp 1358 2143 12998
intro 12999
dne 13000
mp 994 12995 13001
intro 13002
mp 1359 2143 2143
intro 13004
intro 13005
mp 1361 2143 13006
intro 13007
dne 13008
mp 1359 13003 13009
intro 13010
mp 259 2143 2143
intro 13012
intro 13013
mp 1361 2143 13014
intro 13015
dne 13016
mp 259 13011 13017
intro 13018
mp 1362 13019 2143
mp 12592 2143 13020
intro 13021
gen 13022
mp 1364 2143 13023
intro 13024
dne 13025
mp 12585 2143 13026
intro 13027
gen 13028
mp 1367 2143 13029
intro 13030
dne 13031
intro 13032
gen 13033
gen 13034
mp 1413 12584 13035
intro 13036
= 5 51
= 17 51
= 343 12678
imp 13040 89
all 13041
imp 13042 89
+ 12683 127
= 112 13044
imp 13045 89
all 13046
imp 13047 89
imp 13048 89
imp 13043 13049
imp 13050 89
= 7 12678
imp 13052 89
all 13053
imp 13054 89
+ 12683 5
= 112 13056
imp 13057 89
all 13058
imp 13059 89
imp 13060 89
imp 13055 13061
imp 13062 89
imp 13063 4062
imp 13051 13064
s 9447
= 169 13066
imp 13067 89
all 13068
imp 13069 89
* 1 13066
+ 13071 17
= 127 13072
imp 13073 89
all 13074
imp 13075 89
imp 13076 89
imp 13070 13077
imp 13078 89
= 7 13066
imp 13080 89
all 13081
imp 13082 89
+ 13071 5
= 127 13084
imp 13085 89
all 13086
imp 13087 89
imp 13088 89
imp 13083 13089
imp 13090 89
imp 13091 104
imp 13079 13092
all 13093
= 382 685
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
imp 683 13099
imp 13100 89
= 382 835
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
imp 834 13106
imp 13107 89
imp 13108 104
imp 13101 13109
all 13110
all 13111
all 13112
spec 848 5 2143
spec 13113 1 13114
spec 846 0 13115
spec 13094 17 13116
spec 13065 51 13117
mp 1329 13118 2143
mp 259 13119 2143
intro 13120
mp 1329 2143 2143
intro 13122
intro 13123
mp 1331 2143 13124
intro 13125
dne 13126
mp 1329 13121 13127
intro 13128
mp 450 2143 2143
intro 13130
intro 13131
mp 1331 2143 13132
intro 13133
dne 13134
mp 450 13129 13135
intro 13136
mp 1332 2143 2143
intro 13138
intro 13139
mp 1334 2143 13140
intro 13141
dne 13142
mp 1332 13137 13143
intro 13144
mp 1334 2143 13014
intro 13146
dne 13147
mp 259 13145 13148
intro 13149
mp 1335 13150 2143
mp 13039 2143 13151
intro 13152
gen 13153
mp 1337 2143 13154
intro 13155
dne 13156
mp 13038 2143 13157
intro 13158
gen 13159
mp 1340 2143 13160
intro 13161
dne 13162
intro 13163
gen 13164
mp 1344 13037 13165
intro 13166
imp 204 89
spec 780 1 2143
spec 779 5 13169
mp 13168 13170 2143
mp 186 2143 13171
intro 13172
dne 13173
intro 13174
gen 13175
gen 13176
mp 1317 13167 13177
intro 13178
imp 447 1231
= 2 17
imp 13181 89
all 13182
imp 13183 89
= 1233 241
imp 333 1291
imp 13186 89
imp 13187 89
imp 13185 13188
imp 13189 89
imp 13190 89
all 13191
imp 13192 89
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
imp 13184 13202
imp 13203 89
imp 13180 13204
imp 13205 89
* 55 51
= 13207 1
+ 0 5
= 13209 5
= 2994 17
= 13207 5
= 381 0
imp 13213 89
all 13214
imp 13215 89
imp 13216 1231
= 2 112
imp 13218 89
all 13219
imp 13220 89
= 1233 382
imp 1070 1291
imp 13223 89
imp 13224 89
imp 13222 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
all 13231
imp 13232 89
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
all 13237
imp 13238 89
imp 13221 13239
imp 13240 89
imp 13217 13241
imp 13242 89
imp 13212 13243
imp 1402 13244
imp 462 13245
imp 1437 13246
imp 13211 13247
= 1233 112
= 343 0
imp 13250 89
all 13251
imp 13252 89
imp 13253 1231
= 2 127
imp 13255 89
all 13256
imp 13257 89
= 1233 344
imp 1796 1291
imp 13260 89
imp 13261 89
imp 13259 13262
imp 13263 89
imp 13264 89
all 13265
imp 13266 89
imp 13267 89
all 13268
imp 13269 89
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
all 13274
imp 13275 89
imp 13258 13276
imp 13277 89
imp 13254 13278
imp 13279 89
imp 1284 13280
imp 410 13281
imp 1282 13282
imp 6995 13283
imp 13249 13284
all 13285
= 2865 127
= 304 0
imp 13288 89
all 13289
imp 13290 89
imp 13291 1231
= 1233 305
imp 1503 1291
imp 13294 89
imp 13295 89
imp 13293 13296
imp 13297 89
imp 13298 89
all 13299
imp 13300 89
imp 13301 89
all 13302
imp 13303 89
imp 13304 89
all 13305
imp 13306 89
imp 13307 89
all 13308
imp 13309 89
imp 4645 13310
imp 13311 89
imp 13292 13312
imp 13313 89
imp 1284 13314
imp 4633 13315
imp 1282 13316
imp 1258 13317
imp 13287 13318
all 13319
all 13320
= 2771 0
imp 13322 89
all 13323
imp 13324 89
imp 13325 1231
= 2 382
imp 13327 89
all 13328
imp 13329 89
= 1233 334
imp 2805 1291
imp 13332 89
imp 13333 89
imp 13331 13334
imp 13335 89
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
all 13340
imp 13341 89
imp 13342 89
all 13343
imp 13344 89
imp 13345 89
all 13346
imp 13347 89
imp 13330 13348
imp 13349 89
imp 13326 13350
imp 13351 89
imp 1284 13352
imp 410 13353
imp 1282 13354
imp 333 13355
imp 13185 13356
all 13357
all 13358
all 13359
= 1097 0
imp 13361 89
all 13362
imp 13363 89
imp 13364 1102
= 2 344
imp 13366 89
all 13367
imp 13368 89
= 1233 260
imp 1282 1190
imp 13371 89
imp 13372 89
imp 1147 13373
imp 13374 89
imp 13375 89
imp 13370 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
imp 13381 89
all 13382
imp 13383 89
imp 13384 89
all 13385
imp 13386 89
imp 13387 89
all 13388
imp 13389 89
imp 13369 13390
imp 13391 89
imp 13365 13392
imp 13393 89
imp 1096 13394
imp 410 13395
imp 1282 13396
imp 1070 13397
imp 13222 13398
all 13399
all 13400
all 13401
all 13402
spec 7209 0 7210
spec 13403 51 13404
spec 13360 5 13405
spec 13321 1 13406
spec 13286 51 13407
spec 13248 1 13408
spec 3 5 2143
mp 13210 13409 13410
mp 987 13411 2143
mp 462 13412 2143
mp 987 13413 2143
* 245 51
= 13415 1
= 13415 52
refl 13207
law 13418
subst 13417 55 1 11285 13419
subst 13416 52 1 7226 13420
mp 13208 13414 13421
mp 13206 2143 13422
intro 13423
gen 13424
mp 1030 6924 13425
intro 13426
dne 13427
gen 13428
mp 1313 13179 13429
intro 13430
spec 181 382 2143
= 4719 5
imp 13433 89
all 13434
imp 13435 89
= 3046 5
imp 13437 89
all 13438
imp 13439 89
imp 13436 13440
imp 4716 13441
= 3627 17
imp 13443 89
all 13444
imp 13445 89
= 3627 5
imp 13447 89
all 13448
imp 13449 89
imp 108 13450
imp 13446 13451
all 13452
spec 125 383 2143
spec 13453 241 13454
spec 13442 382 13455
mp 1101 13456 2143
mp 1108 13457 11918
mp 7129 13432 13458
intro 13459
dne 13460
intro 13461
mp 1103 2143 13462
imp 5028 2720
imp 13464 89
imp 13465 89
imp 2283 13466
imp 13467 89
imp 13468 89
imp 2805 13469
imp 13470 89
imp 13471 89
imp 5004 13472
imp 13473 89
imp 13474 89
all 13475
imp 13476 89
imp 13477 89
all 13478
imp 13479 89
imp 13480 89
all 13481
imp 13482 89
spec 1208 112 2143
imp 4929 89
imp 4928 13485
imp 13486 89
imp 13487 89
imp 1538 13488
imp 13489 89
imp 13490 89
imp 4904 13491
imp 13492 89
imp 13493 89
imp 4880 13494
imp 13495 89
imp 13496 89
all 13497
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
spec 13481 17 2143
imp 4806 89
imp 4633 13504
imp 13505 89
imp 13506 89
imp 1070 13507
imp 13508 89
imp 13509 89
imp 4804 13510
imp 13511 89
imp 13512 89
imp 4780 13513
imp 13514 89
imp 13515 89
all 13516
imp 13517 89
spec 13500 5 2143
spec 13516 1 2143
mp 1034 2143 2143
mp 1070 2143 2143
mp 1094 2143 2143
mp 1096 12256 2143
intro 13524
mp 1617 13523 13525
intro 13526
mp 1734 13522 13527
intro 13528
mp 1737 13521 13529
intro 13530
mp 1740 13520 13531
intro 13532
mp 13518 13519 13533
intro 13534
mp 13502 13503 13535
intro 13536
mp 13483 13484 13537
intro 13538
intro 13539
mp 1211 13463 13540
intro 13541
intro 13542
intro 13543
intro 13544
intro 13545
intro 13546
gen 13547
gen 13548
gen 13549
gen 13550
gen 13551
gen 13552
gen 13553
mp 1226 13431 13554
intro 13555
imp 1368 89
all 13557
imp 13558 89
imp 1031 13559
all 13560
imp 1341 89
all 13562
imp 13563 89
ind 1031
spec 13562 51 2143
mp 462 13566 2143
intro 13567
mp 13564 13565 13568
imp 8137 89
all 13570
imp 13571 89
spec 13570 58 2143
* 303 112
s 13574
+ 13575 1
= 13576 8112
imp 13577 89
all 13578
imp 13579 89
+ 8117 13574
= 17 13581
imp 13582 89
all 13583
imp 13584 89
imp 13585 89
imp 13580 13586
imp 13587 89
imp 13588 89
imp 8110 13589
imp 13590 89
imp 13591 89
imp 259 13592
imp 13593 89
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
all 13598
imp 13599 89
imp 1402 13600
spec 1027 5 2143
spec 13601 1 13602
mp 987 13603 2143
mp 1025 13573 13604
intro 13605
mp 13572 2143 13606
intro 13607
gen 13608
mp 1030 2143 13609
intro 13610
dne 13611
intro 13612
gen 13613
mp 13561 13569 13614
mp 1032 13556 13615
intro 13616
* 303 127
s 13618
+ 13619 1
= 13620 8112
imp 13621 89
all 13622
imp 13623 89
+ 8117 13618
= 17 13625
imp 13626 89
all 13627
imp 13628 89
imp 13629 89
imp 13624 13630
imp 13631 89
imp 13632 89
imp 8110 13633
imp 13634 89
imp 13635 89
imp 259 13636
imp 13637 89
imp 13638 89
all 13639
imp 13640 89
imp 13641 89
all 13642
imp 13643 89
* 383 241
s 13645
+ 13646 1
= 13647 12408
imp 13648 89
all 13649
imp 13650 89
+ 12413 13645
= 17 13652
imp 13653 89
all 13654
imp 13655 89
imp 13656 89
imp 13651 13657
imp 13658 89
imp 13659 89
imp 12406 13660
imp 13661 89
imp 13662 89
imp 259 13663
imp 13664 89
imp 13665 89
all 13666
imp 13667 89
imp 13668 89
all 13669
imp 13670 89
= 7 604
imp 13672 89
all 13673
imp 13674 89
* 1 604
+ 13676 5
= 382 13677
imp 13678 89
all 13679
imp 13680 89
imp 13681 89
imp 13675 13682
imp 13683 89
imp 13684 279
imp 12403 13685
all 13686
all 13687
imp 13688 89
imp 13659 13689
imp 13690 89
imp 13691 89
all 13692
imp 13693 89
imp 13694 89
all 13695
imp 749 279
imp 12478 13697
all 13698
all 13699
imp 13700 89
imp 12496 13701
imp 13702 89
imp 13703 89
all 13704
imp 13705 89
imp 13706 89
all 13707
imp 13708 89
* 380 17
= 334 908
imp 13711 89
all 13712
imp 13713 89
imp 13714 89
imp 906 13715
imp 13716 89
imp 13717 279
imp 900 13718
all 13719
all 13720
imp 13721 89
imp 896 13722
imp 13723 89
imp 13724 89
all 13725
imp 13726 89
imp 13727 89
all 13728
imp 13729 89
all 13730
all 13731
spec 931 5 2143
spec 13732 1 13733
spec 929 380 13734
spec 13709 13710 13735
* 345 382
s 13737
+ 13738 1
= 13739 12483
imp 13740 89
all 13741
imp 13742 89
+ 12488 13737
= 17 13744
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
imp 13743 13749
imp 13750 89
imp 13751 89
imp 12481 13752
imp 13753 89
imp 13754 89
imp 259 13755
imp 13756 89
imp 13757 89
all 13758
imp 13759 89
imp 13760 89
all 13761
imp 13762 89
* 306 344
s 13764
+ 13765 1
= 13766 2392
imp 13767 89
all 13768
imp 13769 89
+ 2397 13764
= 17 13771
imp 13772 89
all 13773
imp 13774 89
imp 13775 89
imp 13770 13776
imp 13777 89
imp 13778 89
imp 2389 13779
imp 13780 89
imp 13781 89
imp 259 13782
imp 13783 89
imp 13784 89
all 13785
imp 13786 89
imp 13787 89
all 13788
imp 13789 89
= 112 252
imp 13791 89
all 13792
imp 13793 89
imp 13794 89
imp 250 13795
imp 13796 89
= 241 291
imp 13798 89
all 13799
imp 13800 89
imp 13801 89
imp 289 13802
imp 13803 89
imp 12615 13804
imp 12478 13805
all 13806
all 13807
= 112 13744
imp 13809 89
all 13810
imp 13811 89
imp 13812 89
imp 13743 13813
imp 13814 89
imp 13815 89
imp 13808 13816
imp 13817 89
imp 13818 89
imp 13797 13819
imp 13820 89
imp 13821 89
all 13822
imp 13823 89
spec 13788 5 2143
spec 13822 1 2143
= 244 13066
imp 13827 89
all 13828
imp 13829 89
+ 13071 51
= 127 13831
imp 13832 89
all 13833
imp 13834 89
imp 13835 89
imp 13830 13836
imp 13837 89
= 231 383
imp 13839 89
all 13840
imp 13841 89
= 231 345
imp 13843 89
all 13844
imp 13845 89
* 51 127
s 13847
= 7 13848
imp 13849 89
all 13850
imp 13851 89
* 1 13848
+ 13853 5
= 241 13854
imp 13855 89
all 13856
imp 13857 89
imp 13858 89
imp 13852 13859
imp 13860 89
imp 13861 13063
imp 13846 13862
spec 13687 0 2143
spec 13863 51 13864
spec 466 241 2143
mp 13842 13865 13866
mp 13838 13867 2143
mp 259 2143 13868
= 5 344
imp 13870 89
* 283 241
s 13872
= 282 13873
imp 13874 89
all 13875
imp 13876 89
* 1 13873
+ 13878 280
= 382 13879
imp 13880 89
all 13881
imp 13882 89
imp 13883 89
imp 13877 13884
imp 13885 89
= 2372 306
imp 13887 89
all 13888
imp 13889 89
= 2476 1043
imp 13891 89
all 13892
imp 13893 89
* 2475 382
s 13895
= 7 13896
imp 13897 89
all 13898
imp 13899 89
* 1 13896
+ 13901 5
= 344 13902
imp 13903 89
all 13904
imp 13905 89
imp 13906 89
imp 13900 13907
imp 13908 89
* 2475 127
s 13910
= 7 13911
imp 13912 89
all 13913
imp 13914 89
* 1 13911
+ 13916 5
= 241 13917
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
imp 13915 13922
imp 13923 89
imp 13909 13924
imp 13894 13925
imp 915 13684
imp 2386 13927
all 13928
spec 13929 6 2143
spec 13926 58 13930
= 2476 6
imp 13932 89
all 13933
imp 13934 89
imp 2165 13935
spec 175 6 2143
spec 13936 344 13937
mp 376 13938 2143
mp 13890 13931 13939
= 381 334
imp 13941 89
all 13942
imp 13943 89
* 380 382
s 13945
= 7 13946
imp 13947 89
all 13948
imp 13949 89
* 1 13946
+ 13951 5
= 344 13952
imp 13953 89
all 13954
imp 13955 89
imp 13956 89
imp 13950 13957
imp 13958 89
= 12731 13896
imp 13960 89
all 13961
imp 13962 89
+ 13901 12192
= 344 13964
imp 13965 89
all 13966
imp 13967 89
imp 13968 89
imp 13963 13969
imp 13970 89
imp 13959 13971
imp 13944 13972
* 283 344
s 13974
= 282 13975
imp 13976 89
all 13977
imp 13978 89
* 1 13975
+ 13980 280
= 305 13981
imp 13982 89
all 13983
imp 13984 89
imp 13985 89
imp 13979 13986
imp 13987 89
imp 915 13988
imp 264 13989
all 13990
spec 13991 5 2143
spec 13973 1 13992
mp 376 13993 2143
all 13929
imp 1917 948
all 13996
all 13997
= 381 1043
imp 13999 89
all 14000
imp 14001 89
imp 842 13959
imp 14002 14003
imp 13998 14004
* 168 334
s 14006
= 7 14007
imp 14008 89
all 14009
imp 14010 89
* 1 14007
+ 14012 5
= 260 14013
imp 14014 89
all 14015
imp 14016 89
imp 14017 89
imp 14011 14018
imp 14019 89
imp 14020 915
imp 1583 14021
all 14022
all 14023
imp 13684 915
imp 2386 14025
imp 14024 14026
all 14027
* 168 260
s 14029
= 7 14030
imp 14031 89
all 14032
imp 14033 89
* 1 14030
+ 14035 5
= 1035 14036
imp 14037 89
all 14038
imp 14039 89
imp 14040 89
imp 14034 14041
imp 14042 89
imp 14043 947
imp 734 14044
all 14045
all 14046
imp 749 947
imp 955 14048
imp 14047 14049
all 14050
all 14051
* 168 1035
s 14053
= 7 14054
imp 14055 89
all 14056
imp 14057 89
* 1 14054
+ 14059 5
= 1156 14060
imp 14061 89
all 14062
imp 14063 89
imp 14064 89
imp 14058 14065
imp 14066 89
= 260 742
imp 14068 89
all 14069
imp 14070 89
imp 14071 89
imp 740 14072
imp 14073 89
imp 14067 14074
imp 734 14075
all 14076
all 14077
= 305 861
imp 14079 89
all 14080
imp 14081 89
imp 14082 89
imp 859 14083
imp 14084 89
imp 14085 14020
imp 955 14086
imp 14078 14087
all 14088
all 14089
all 14090
* 168 1156
s 14092
= 7 14093
imp 14094 89
all 14095
imp 14096 89
* 1 14093
+ 14098 5
= 1119 14099
imp 14100 89
all 14101
imp 14102 89
imp 14103 89
imp 14097 14104
imp 14105 89
imp 14106 749
imp 734 14107
all 14108
all 14109
imp 962 14043
imp 955 14111
imp 14110 14112
all 14113
all 14114
all 14115
all 14116
= 1148 940
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
imp 938 14122
imp 14123 89
imp 14124 749
imp 734 14125
all 14126
all 14127
= 1156 742
imp 14129 89
all 14130
imp 14131 89
imp 14132 89
imp 740 14133
imp 14134 89
imp 962 14135
imp 955 14136
imp 14128 14137
all 14138
all 14139
all 14140
all 14141
all 14142
spec 971 241 2143
spec 14143 127 14144
spec 14117 112 14145
spec 14091 17 14146
spec 14052 345 14147
spec 14028 5 14148
spec 14005 1 14149
mp 13995 14150 2143
mp 12403 14151 2143
mp 279 14152 2143
mp 13684 13994 14153
mp 13886 13940 14154
intro 14155
imp 6601 89
imp 14157 2165
imp 121 14158
spec 210 5 2143
spec 14159 344 14160
spec 3120 344 3121
mp 12403 14162 2143
mp 3045 14161 14163
mp 13871 14164 2143
mp 376 14156 14165
mp 298 2143 14166
intro 14167
* 6 17
s 14169
+ 14170 1
s 6
* 14172 127
s 14173
= 14171 14174
imp 14175 89
all 14176
imp 14177 89
* 1 14174
+ 14179 14169
= 241 14180
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
imp 14178 14185
imp 14186 89
subst 6495 5 344 2143 6753
+ 1045 1
* 1921 127
s 14190
= 14189 14191
imp 14192 89
all 14193
imp 14194 89
* 1 14191
+ 14196 1044
= 241 14197
imp 14198 89
all 14199
imp 14200 89
imp 14201 89
imp 14195 14202
imp 14203 89
= 7 8301
imp 14205 89
all 14206
imp 14207 89
* 1 8301
+ 14209 5
= 127 14210
imp 14211 89
all 14212
imp 14213 89
imp 14214 89
imp 14208 14215
imp 14216 89
= 1097 8301
imp 14218 89
all 14219
imp 14220 89
+ 14209 344
= 127 14222
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
imp 14221 14227
imp 14228 89
= 3046 8328
imp 14230 89
all 14231
imp 14232 89
* 1 8328
+ 14234 305
= 241 14235
imp 14236 89
all 14237
imp 14238 89
imp 14239 89
imp 14233 14240
imp 14241 89
= 7 8328
imp 14243 89
all 14244
imp 14245 89
+ 14234 5
= 241 14247
imp 14248 89
all 14249
imp 14250 89
imp 14251 89
imp 14246 14252
imp 14253 89
imp 14254 12002
imp 14242 14255
= 169 8355
imp 14257 89
all 14258
imp 14259 89
* 1 8355
+ 14261 17
= 382 14262
imp 14263 89
all 14264
imp 14265 89
imp 14266 89
imp 14260 14267
imp 14268 89
= 7 8355
imp 14270 89
all 14271
imp 14272 89
+ 14261 5
= 382 14274
imp 14275 89
all 14276
imp 14277 89
imp 14278 89
imp 14273 14279
imp 14280 89
imp 14281 104
imp 14269 14282
all 14283
= 169 13946
imp 14285 89
all 14286
imp 14287 89
+ 13951 17
= 344 14289
imp 14290 89
all 14291
imp 14292 89
imp 14293 89
imp 14288 14294
imp 14295 89
imp 13959 104
imp 14296 14297
all 14298
all 14299
= 305 685
imp 14301 89
all 14302
imp 14303 89
imp 14304 89
imp 683 14305
imp 14306 89
= 305 835
imp 14308 89
all 14309
imp 14310 89
imp 14311 89
imp 834 14312
imp 14313 89
imp 14314 104
imp 14307 14315
all 14316
all 14317
all 14318
spec 848 112 2143
spec 14319 17 14320
spec 14300 344 14321
spec 14284 382 14322
spec 14256 1 14323
* 306 241
s 14325
= 1097 14326
imp 14327 89
all 14328
imp 14329 89
* 1 14326
+ 14331 344
= 382 14332
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
imp 14330 14337
imp 14338 89
= 3046 306
imp 14340 89
all 14341
imp 14342 89
= 3627 1043
imp 14344 89
all 14345
imp 14346 89
* 1043 382
s 14348
= 7 14349
imp 14350 89
all 14351
imp 14352 89
* 1 14349
+ 14354 5
= 344 14355
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
imp 14353 14360
imp 14361 89
imp 14362 14254
imp 14347 14363
spec 13929 344 2143
spec 14364 382 14365
spec 92 345 2143
mp 14343 14366 14367
mp 14339 14368 2143
mp 14229 14324 14369
= 169 648
imp 14371 89
all 14372
imp 14373 89
* 1 648
+ 14375 17
= 241 14376
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
imp 14374 14381
imp 14382 89
subst 14383 5 344 2143 2143
mp 14217 14370 14384
subst 14204 382 1 14385 2143
subst 14187 344 5 14188 14386
mp 298 2143 14387
intro 14388
mp 13871 14168 14389
intro 14390
dne 14391
intro 14392
intro 14393
gen 14394
gen 14395
mp 12406 2143 14396
mp 13659 14397 2143
intro 14398
mp 13662 13869 14399
intro 14400
mp 13665 13826 14401
intro 14402
mp 13824 13825 14403
intro 14404
intro 14405
mp 13688 2143 2143
intro 14407
intro 14408
mp 13690 2143 14409
intro 14410
dne 14411
mp 13688 14406 14412
intro 14413
mp 13659 2143 2143
intro 14415
intro 14416
mp 13690 2143 14417
intro 14418
dne 14419
mp 13659 14414 14420
intro 14421
mp 13691 14422 2143
mp 13790 2143 14423
intro 14424
gen 14425
mp 13693 2143 14426
intro 14427
dne 14428
mp 13763 2143 14429
intro 14430
gen 14431
mp 13696 13736 14432
intro 14433
dne 14434
intro 14435
mp 896 2143 2143
intro 14437
intro 14438
mp 977 2143 14439
intro 14440
dne 14441
mp 896 14436 14442
intro 14443
mp 975 2143 2143
intro 14445
intro 14446
mp 977 2143 14447
intro 14448
dne 14449
mp 975 14444 14450
intro 14451
mp 978 2143 2143
intro 14453
intro 14454
mp 980 2143 14455
intro 14456
dne 14457
mp 978 14452 14458
intro 14459
mp 980 2143 13014
intro 14461
dne 14462
mp 259 14460 14463
intro 14464
mp 981 14465 2143
mp 13671 2143 14466
intro 14467
gen 14468
mp 983 2143 14469
intro 14470
dne 14471
mp 13644 2143 14472
intro 14473
gen 14474
mp 986 2143 14475
intro 14476
dne 14477
intro 14478
gen 14479
gen 14480
mp 1028 13617 14481
intro 14482
* 380 344
s 14484
= 7 14485
imp 14486 89
all 14487
imp 14488 89
* 1 14485
+ 14490 5
= 305 14491
imp 14492 89
all 14493
imp 14494 89
imp 14495 89
imp 14489 14496
imp 14497 89
imp 14498 89
all 14499
imp 947 89
all 14501
imp 14502 89
= 260 272
imp 14504 89
all 14505
imp 14506 89
imp 14507 89
imp 270 14508
imp 14509 89
imp 14510 89
all 14511
imp 14512 89
all 14513
spec 561 382 2143
spec 14514 241 14515
spec 14503 5 14516
= 169 14485
imp 14518 89
all 14519
imp 14520 89
+ 14490 17
= 305 14522
imp 14523 89
all 14524
imp 14525 89
imp 14526 89
imp 14521 14527
imp 14528 89
* 342 305
s 14530
= 7 14531
imp 14532 89
all 14533
imp 14534 89
* 1 14531
+ 14536 5
= 334 14537
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
imp 14535 14542
imp 14543 89
* 342 382
s 14545
= 169 14546
imp 14547 89
all 14548
imp 14549 89
* 1 14546
+ 14551 17
= 344 14552
imp 14553 89
all 14554
imp 14555 89
imp 14556 89
imp 14550 14557
imp 14558 89
= 7 14546
imp 14560 89
all 14561
imp 14562 89
+ 14551 5
= 344 14564
imp 14565 89
all 14566
imp 14567 89
imp 14568 89
imp 14563 14569
imp 14570 89
imp 14571 104
imp 14559 14572
* 303 344
s 14574
= 169 14575
imp 14576 89
all 14577
imp 14578 89
* 1 14575
+ 14580 17
= 305 14581
imp 14582 89
all 14583
imp 14584 89
imp 14585 89
imp 14579 14586
imp 14587 89
= 7 14575
imp 14589 89
all 14590
imp 14591 89
+ 14580 5
= 305 14593
imp 14594 89
all 14595
imp 14596 89
imp 14597 89
imp 14592 14598
imp 14599 89
imp 14600 104
imp 14588 14601
all 14602
* 380 305
s 14604
= 169 14605
imp 14606 89
all 14607
imp 14608 89
* 1 14605
+ 14610 17
= 334 14611
imp 14612 89
all 14613
imp 14614 89
imp 14615 89
imp 14609 14616
imp 14617 89
= 7 14605
imp 14619 89
all 14620
imp 14621 89
+ 14610 5
= 334 14623
imp 14624 89
all 14625
imp 14626 89
imp 14627 89
imp 14622 14628
imp 14629 89
imp 14630 104
imp 14618 14631
all 14632
all 14633
= 260 685
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
imp 683 14639
imp 14640 89
= 260 835
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
imp 834 14646
imp 14647 89
imp 14648 104
imp 14641 14649
all 14650
all 14651
all 14652
spec 848 241 2143
spec 14653 127 14654
spec 14634 17 14655
spec 14603 1 14656
spec 14573 5 14657
imp 14544 14571
imp 1577 14659
imp 900 14021
all 14661
spec 14662 17 2143
spec 14660 1 14663
mp 1911 14664 2143
mp 14498 14665 2143
mp 12730 14658 14666
mp 12902 14667 2143
subst 14544 1 5 14668 2143
mp 14529 2143 14669
intro 14670
gen 14671
mp 14500 14517 14672
intro 14673
dne 14674
intro 14675
intro 14676
intro 14677
gen 14678
gen 14679
gen 14680
gen 14681
gen 14682
gen 14683
gen 14684
mp 972 14483 14685
intro 14686
imp 587 510
imp 235 14688
all 14689
+ 241 17
+ 14691 1
= 14692 5
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
imp 14690 14697
imp 14698 89
imp 14699 89
imp 235 14700
imp 14701 89
imp 14702 89
all 14703
+ 1771 1
= 14705 5
imp 14706 89
all 14707
imp 14708 89
imp 14709 89
imp 513 14710
imp 14711 89
imp 14712 89
imp 235 14713
imp 14714 89
imp 14715 89
all 14716
imp 14717 89
spec 523 113 2143
spec 14718 5 14719
imp 947 279
imp 1372 14721
all 14722
all 14723
imp 14724 89
imp 1425 14725
imp 14726 89
imp 14727 89
all 14728
imp 14729 89
imp 14730 89
all 14731
imp 14732 89
imp 915 868
imp 900 14734
all 14735
all 14736
imp 14737 89
all 14738
imp 6085 510
imp 235 14740
all 14741
imp 947 868
imp 1372 14743
all 14744
all 14745
imp 14746 89
all 14747
imp 14748 89
imp 2699 14749
imp 14742 14750
imp 235 14751
imp 14020 868
imp 734 14753
all 14754
all 14755
imp 14756 89
all 14757
imp 14758 89
imp 13436 14759
imp 513 14760
imp 235 14761
all 14762
= 1035 742
imp 14764 89
all 14765
imp 14766 89
imp 14767 89
imp 740 14768
imp 14769 89
imp 14770 868
imp 734 14771
all 14772
all 14773
imp 14774 89
all 14775
imp 14776 89
imp 12776 14777
imp 513 14778
imp 235 14779
all 14780
all 14781
spec 881 127 2143
spec 14782 112 14783
spec 14763 17 14784
spec 14752 1 14785
mp 235 14786 2143
mp 14690 14787 2143
= 2248 14691
imp 14789 89
all 14790
imp 14791 89
= 1104 1771
imp 14793 89
all 14794
imp 14795 89
imp 14709 2699
imp 14796 14797
= 4719 17
imp 14799 89
all 14800
imp 14801 89
imp 108 13436
imp 14802 14803
all 14804
spec 125 127 2143
spec 14805 4569 14806
spec 14798 1 14807
= 4569 4569
spec 14790 5 2143
refl 4569
law 14811
mp 14809 14810 14812
intro 14813
mp 14792 14808 14814
mp 14696 14815 2143
mp 2358 14788 14816
imp 14020 279
imp 376 14818
all 14819
all 14820
imp 14821 89
imp 6983 14822
imp 14823 89
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
all 14828
imp 14829 89
= 343 13575
imp 14831 89
all 14832
imp 14833 89
* 1 13575
+ 14835 127
= 5 14836
imp 14837 89
all 14838
imp 14839 89
imp 14840 89
imp 14834 14841
imp 14842 89
= 127 13677
imp 14844 89
all 14845
imp 14846 89
imp 14847 89
imp 13675 14848
imp 14849 89
= 112 13677
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
imp 13675 14855
imp 14856 89
imp 14850 14857
imp 1372 14858
all 14859
all 14860
imp 14861 89
imp 14843 14862
imp 14863 89
imp 14864 89
all 14865
imp 6085 639
imp 235 14867
all 14868
= 8 382
imp 14870 89
all 14871
imp 14872 89
imp 14873 720
imp 235 14874
all 14875
* 383 127
s 14877
= 169 14878
imp 14879 89
all 14880
imp 14881 89
* 1 14878
+ 14883 17
= 5 14884
imp 14885 89
all 14886
imp 14887 89
imp 14888 89
imp 14882 14889
imp 14890 89
= 241 742
imp 14892 89
all 14893
imp 14894 89
imp 14895 89
imp 740 14896
imp 14897 89
imp 14898 756
imp 376 14899
all 14900
all 14901
imp 14902 89
imp 14891 14903
imp 14904 89
imp 14905 89
all 14906
imp 14907 89
imp 506 14908
imp 14876 14909
imp 716 14910
imp 506 591
imp 235 14912
all 14913
= 5 12895
imp 14915 89
all 14916
imp 14917 89
imp 14918 89
imp 12894 14919
imp 14920 89
= 382 908
imp 14922 89
all 14923
imp 14924 89
imp 14925 89
imp 906 14926
imp 14927 89
= 112 908
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
imp 906 14933
imp 14934 89
imp 14928 14935
imp 734 14936
all 14937
all 14938
imp 14939 89
imp 14921 14940
imp 14941 89
imp 14942 89
all 14943
imp 14944 89
imp 587 14945
imp 14914 14946
imp 583 14947
all 14948
spec 772 1 2143
spec 771 5 14950
spec 14949 112 14951
spec 14911 17 14952
mp 471 14953 2143
mp 14869 14954 2143
= 14705 17
imp 14956 89
all 14957
imp 14958 89
= 113 1771
imp 14960 89
all 14961
imp 14962 89
= 128 6193
imp 14964 89
all 14965
imp 14966 89
+ 6193 1
= 14968 5
imp 14969 89
all 14970
imp 14971 89
imp 14972 853
imp 14967 14973
= 2248 17
imp 14975 89
all 14976
imp 14977 89
imp 108 2358
imp 14978 14979
all 14980
spec 125 17 2143
spec 14981 14691 14982
spec 14974 5 14983
= 2954 14691
spec 14961 241 2143
= 113 2980
spec 15 17 2143
spec 14987 241 14988
mp 14985 14986 14989
intro 14990
mp 14963 14984 14991
mp 14959 14992 2143
mp 117 14955 14993
= 2771 347
imp 14995 89
all 14996
imp 14997 89
+ 352 382
= 17 14999
imp 15000 89
all 15001
imp 15002 89
imp 15003 89
imp 14998 15004
imp 15005 89
imp 14043 279
imp 338 15007
all 15008
all 15009
imp 15010 89
imp 15006 15011
imp 15012 89
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
all 15017
imp 15018 89
spec 15017 1 2143
imp 947 14857
imp 1372 15021
all 15022
all 15023
imp 15024 89
imp 14843 15025
imp 15026 89
spec 14825 17 2143
mp 14843 2143 2143
= 241 13952
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
imp 13950 15034
imp 15035 89
= 127 13952
imp 15037 89
all 15038
imp 15039 89
imp 15040 89
imp 13950 15041
imp 15042 89
imp 15036 15043
imp 4434 15044
= 241 908
imp 15046 89
all 15047
imp 15048 89
imp 15049 89
imp 906 15050
imp 15051 89
imp 14928 15052
imp 338 15053
all 15054
spec 15055 5 2143
spec 15045 1 15056
mp 1372 15057 2143
* 380 334
s 15059
= 7 15060
imp 15061 89
all 15062
imp 15063 89
* 1 15060
+ 15065 5
= 260 15066
imp 15067 89
all 15068
imp 15069 89
imp 15070 89
imp 15064 15071
imp 15072 89
imp 15073 15036
imp 4434 15074
imp 14043 14928
imp 338 15076
all 15077
spec 15078 5 2143
spec 15075 1 15079
mp 1372 15080 2143
mp 947 15081 2143
mp 14850 15058 15082
intro 15083
intro 15084
gen 15085
gen 15086
mp 15024 15029 15087
intro 15088
mp 15027 15028 15089
intro 15090
mp 14827 15020 15091
intro 15092
intro 15093
mp 14861 2143 2143
intro 15095
intro 15096
mp 14863 2143 15097
intro 15098
dne 15099
mp 14861 15094 15100
intro 15101
intro 15029
intro 15103
mp 14863 2143 15104
intro 15105
dne 15106
mp 14843 15102 15107
intro 15108
mp 14864 15109 2143
mp 15019 2143 15110
intro 15111
gen 15112
mp 14866 14994 15113
intro 15114
dne 15115
mp 14830 2143 15116
intro 15117
gen 15118
mp 14739 14817 15119
intro 15120
dne 15121
intro 15122
mp 14696 2143 2143
intro 15124
intro 15125
mp 14698 2143 15126
intro 15127
dne 15128
mp 14696 15123 15129
intro 15130
mp 14690 2143 2143
intro 15132
intro 15133
mp 14698 2143 15134
intro 15135
dne 15136
mp 14690 15131 15137
intro 15138
mp 14699 2143 2143
intro 15140
intro 15141
mp 14701 2143 15142
intro 15143
dne 15144
mp 14699 15139 15145
intro 15146
mp 235 2143 2143
intro 15148
intro 15149
mp 14701 2143 15150
intro 15151
dne 15152
mp 235 15147 15153
intro 15154
mp 14702 15155 2143
mp 14733 2143 15156
intro 15157
gen 15158
mp 14704 14720 15159
intro 15160
dne 15161
gen 15162
gen 15163
gen 15164
gen 15165
mp 932 14687 15166
intro 15167
imp 915 14857
imp 2190 15169
all 15170
all 15171
imp 15172 89
all 15173
imp 15174 89
imp 506 15175
all 15176
spec 15176 5 2143
spec 92 5 2143
mp 6933 15178 15179
intro 15180
= 169 342
imp 15182 89
all 15183
imp 15184 89
imp 15185 15169
all 15186
all 15187
imp 15188 89
all 15189
imp 15190 89
imp 646 15191
imp 15176 15192
all 15193
imp 447 869
all 15195
all 15196
imp 15197 89
all 15198
imp 15199 89
imp 13184 15200
ind 15176
= 0 272
imp 15203 89
all 15204
imp 15205 89
imp 15206 89
imp 270 15207
imp 15208 89
imp 13684 15209
imp 447 15210
all 15211
all 15212
spec 15198 0 2143
spec 181 5 2143
imp 97 2165
imp 13216 15216
spec 12781 0 12782
spec 15217 5 15218
mp 447 15219 2143
spec 97 5 2143
mp 13184 15220 15221
mp 6928 15215 15222
intro 15223
dne 15224
intro 15225
intro 15226
gen 15227
gen 15228
mp 15213 15214 15229
intro 15230
intro 15231
mp 15201 15202 15232
mp 506 2143 2143
= 169 303
imp 15235 89
all 15236
imp 15237 89
imp 947 756
imp 15238 15239
all 15240
all 15241
imp 15242 89
all 15243
imp 15244 89
imp 13959 89
all 15246
imp 915 89
all 15248
imp 15249 89
= 334 272
imp 15251 89
all 15252
imp 15253 89
imp 15254 89
imp 270 15255
imp 15256 89
imp 15257 89
all 15258
imp 15259 89
all 15260
spec 561 241 2143
spec 15261 127 15262
spec 15250 5 15263
imp 14020 14935
imp 991 15265
all 15266
all 15267
imp 15268 89
all 15269
imp 15270 89
* 342 241
s 15272
= 169 15273
imp 15274 89
all 15275
imp 15276 89
* 1 15273
+ 15278 17
= 5 15279
imp 15280 89
all 15281
imp 15282 89
imp 15283 89
imp 15277 15284
imp 15285 89
imp 15052 14935
imp 900 15287
all 15288
all 15289
imp 15290 89
imp 15286 15291
imp 15292 89
imp 15293 89
all 15294
= 59 382
imp 15296 89
all 15297
imp 15298 89
imp 6085 15299
imp 235 15300
all 15301
* 303 382
s 15303
= 169 15304
imp 15305 89
all 15306
imp 15307 89
* 1 15304
+ 15309 17
= 5 15310
imp 15311 89
all 15312
imp 15313 89
imp 15314 89
imp 15308 15315
imp 15316 89
= 382 940
imp 15318 89
all 15319
imp 15320 89
imp 15321 89
imp 938 15322
imp 15323 89
= 112 940
imp 15325 89
all 15326
imp 15327 89
imp 15328 89
imp 938 15329
imp 15330 89
imp 15324 15331
imp 1372 15332
all 15333
all 15334
imp 15335 89
imp 15317 15336
imp 15337 89
imp 15338 89
all 15339
imp 15340 89
imp 6085 15341
imp 15302 15342
imp 2445 15343
= 59 344
imp 15345 89
all 15346
imp 15347 89
imp 506 15348
imp 235 15349
all 15350
= 5 14522
imp 15352 89
all 15353
imp 15354 89
imp 15355 89
imp 14521 15356
imp 15357 89
= 344 14013
imp 15359 89
all 15360
imp 15361 89
imp 15362 89
imp 14011 15363
imp 15364 89
= 112 14013
imp 15366 89
all 15367
imp 15368 89
imp 15369 89
imp 14011 15370
imp 15371 89
imp 15365 15372
imp 734 15373
all 15374
all 15375
imp 15376 89
imp 15358 15377
imp 15378 89
imp 15379 89
all 15380
imp 15381 89
imp 14873 15382
imp 15351 15383
imp 2535 15384
all 15385
= 305 742
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
imp 740 15391
imp 15392 89
imp 15393 756
imp 734 15394
all 15395
all 15396
imp 15397 89
imp 730 15398
imp 15399 89
imp 15400 89
all 15401
imp 15402 89
imp 506 15403
imp 723 15404
imp 716 15405
all 15406
all 15407
spec 772 5 2143
spec 15408 112 15409
spec 15386 17 15410
spec 15344 1 15411
mp 583 15412 2143
imp 3950 15299
imp 235 15414
spec 15415 1 2143
mp 235 15416 2143
imp 2358 108
imp 5570 15418
spec 125 1 2143
spec 124 112 15420
spec 15419 241 15421
mp 587 15422 2143
mp 5776 15423 2143
mp 14873 15417 15424
intro 15425
intro 15426
gen 15427
mp 594 15413 15428
= 4719 127
imp 15430 89
all 15431
imp 15432 89
imp 12776 108
imp 3045 15434
spec 124 382 15420
spec 15435 112 15436
* 342 344
s 15438
= 7 15439
imp 15440 89
all 15441
imp 15442 89
* 1 15439
+ 15444 5
= 305 15445
imp 15446 89
all 15447
imp 15448 89
imp 15449 89
imp 15443 15450
imp 15451 89
= 8 305
imp 15453 89
all 15454
imp 15455 89
imp 15452 15456
= 8 334
imp 15458 89
all 15459
imp 15460 89
imp 947 15461
all 15462
= 8 260
imp 15464 89
all 15465
imp 15466 89
imp 14510 15467
all 15468
all 15469
spec 777 382 2143
spec 15470 241 15471
spec 15463 17 15472
spec 15457 1 15473
mp 13959 15474 2143
mp 3950 15437 15475
mp 15433 15476 2143
mp 587 15429 15477
imp 14043 15331
imp 8107 15479
all 15480
all 15481
imp 15482 89
all 15483
imp 15484 89
spec 15483 1 2143
= 5 241
imp 15487 89
= 382 14623
imp 15489 89
all 15490
imp 15491 89
imp 15492 89
imp 14622 15493
imp 15494 89
= 127 14623
imp 15496 89
all 15497
imp 15498 89
imp 15499 89
imp 14622 15500
imp 15501 89
imp 15495 15502
imp 3365 15503
= 241 14013
imp 15505 89
all 15506
imp 15507 89
imp 15508 89
imp 14011 15509
imp 15510 89
imp 15365 15511
imp 376 15512
all 15513
spec 15514 5 2143
spec 15504 1 15515
mp 900 15516 2143
* 380 260
s 15518
= 7 15519
imp 15520 89
all 15521
imp 15522 89
* 1 15519
+ 15524 5
= 1035 15525
imp 15526 89
all 15527
imp 15528 89
imp 15529 89
imp 15523 15530
imp 15531 89
imp 15532 15495
imp 3365 15533
imp 14067 15365
imp 376 15535
all 15536
spec 15537 5 2143
spec 15534 1 15538
mp 900 15539 2143
mp 14020 15540 2143
mp 15052 15517 15541
intro 15542
spec 14159 241 14160
mp 991 3122 2143
mp 2780 15544 15545
mp 15488 15546 2143
mp 900 15543 15547
mp 14935 2143 15548
intro 15549
* 6 305
s 15551
= 169 15552
imp 15553 89
all 15554
imp 15555 89
* 1 15552
+ 15557 17
= 127 15558
imp 15559 89
all 15560
imp 15561 89
imp 15562 89
imp 15556 15563
imp 15564 89
subst 6495 5 241 2143 6753
* 383 334
s 15567
= 7 15568
imp 15569 89
all 15570
imp 15571 89
* 1 15568
+ 15573 5
= 260 15574
imp 15575 89
all 15576
imp 15577 89
imp 15578 89
imp 15572 15579
imp 15580 89
* 345 305
s 15582
= 7 15583
imp 15584 89
all 15585
imp 15586 89
* 1 15583
+ 15588 5
= 127 15589
imp 15590 89
all 15591
imp 15592 89
imp 15593 89
imp 15587 15594
imp 15595 89
= 343 15568
imp 15597 89
all 15598
imp 15599 89
+ 15573 127
= 260 15601
imp 15602 89
all 15603
imp 15604 89
imp 15605 89
imp 15600 15606
imp 15607 89
* 345 260
s 15609
= 304 15610
imp 15611 89
all 15612
imp 15613 89
* 1 15610
+ 15615 241
= 1035 15616
imp 15617 89
all 15618
imp 15619 89
imp 15620 89
imp 15614 15621
imp 15622 89
= 7 15610
imp 15624 89
all 15625
imp 15626 89
+ 15615 5
= 1035 15628
imp 15629 89
all 15630
imp 15631 89
imp 15632 89
imp 15627 15633
imp 15634 89
imp 15635 7304
imp 15623 15636
* 306 1035
s 15638
= 169 15639
imp 15640 89
all 15641
imp 15642 89
* 1 15639
+ 15644 17
= 1156 15645
imp 15646 89
all 15647
imp 15648 89
imp 15649 89
imp 15643 15650
imp 15651 89
= 7 15639
imp 15653 89
all 15654
imp 15655 89
+ 15644 5
= 1156 15657
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
imp 15656 15662
imp 15663 89
imp 15664 104
imp 15652 15665
all 15666
* 380 1156
s 15668
= 169 15669
imp 15670 89
all 15671
imp 15672 89
* 1 15669
+ 15674 17
= 1119 15675
imp 15676 89
all 15677
imp 15678 89
imp 15679 89
imp 15673 15680
imp 15681 89
= 7 15669
imp 15683 89
all 15684
imp 15685 89
+ 15674 5
= 1119 15687
imp 15688 89
all 15689
imp 15690 89
imp 15691 89
imp 15686 15692
imp 15693 89
imp 15694 104
imp 15682 15695
all 15696
all 15697
= 1148 685
imp 15699 89
all 15700
imp 15701 89
imp 15702 89
imp 683 15703
imp 15704 89
= 1148 835
imp 15706 89
all 15707
imp 15708 89
imp 15709 89
imp 834 15710
imp 15711 89
imp 15712 104
imp 15705 15713
all 15714
all 15715
all 15716
spec 848 334 2143
spec 15717 305 15718
spec 15698 241 15719
spec 15667 112 15720
spec 15637 1 15721
mp 15608 15722 2143
mp 15581 15723 2143
subst 15596 112 1 15724 2143
intro 15725
* 6 260
s 15727
= 169 15728
imp 15729 89
all 15730
imp 15731 89
* 1 15728
+ 15733 17
= 1035 15734
imp 15735 89
all 15736
imp 15737 89
imp 15738 89
imp 15732 15739
imp 15740 89
subst 12042 241 5 15566 12103
subst 15741 5 241 15742 2143
mp 15581 15726 15743
subst 15565 241 5 15566 15744
mp 14935 2143 15745
intro 15746
mp 15488 15550 15747
intro 15748
dne 15749
intro 15750
intro 15751
gen 15752
gen 15753
mp 15268 15486 15754
intro 15755
intro 15756
mp 15290 2143 2143
intro 15758
intro 15759
mp 15292 2143 15760
intro 15761
dne 15762
mp 15290 15757 15763
intro 15764
mp 15286 2143 2143
intro 15766
intro 15767
mp 15292 2143 15768
intro 15769
dne 15770
mp 15286 15765 15771
intro 15772
mp 15293 15773 2143
mp 15485 2143 15774
intro 15775
gen 15776
mp 15295 15478 15777
intro 15778
dne 15779
mp 15271 2143 15780
intro 15781
gen 15782
mp 15247 15264 15783
intro 15784
dne 15785
mp 15245 2143 15786
intro 15787
gen 15788
mp 15174 15234 15789
intro 15790
dne 15791
intro 15792
imp 186 108
imp 2157 15794
spec 124 193 15420
spec 15795 17 15796
spec 102 1 2143
mp 102 15797 15798
mp 646 15799 2143
mp 506 15793 15800
intro 15801
intro 15802
gen 15803
mp 15194 15233 15804
mp 15177 15181 15805
intro 15806
intro 15807
intro 15808
gen 15809
gen 15810
gen 15811
gen 15812
mp 882 15168 15813
intro 15814
+ 693 5
= 15816 241
imp 15817 89
all 15818
imp 15819 89
imp 15820 89
imp 834 15821
imp 15822 89
+ 693 17
= 15824 241
imp 15825 89
all 15826
imp 15827 89
imp 15828 89
imp 683 15829
imp 15830 89
= 381 15273
imp 15832 89
all 15833
imp 15834 89
* 15273 1
+ 15836 112
= 15837 382
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
imp 15835 15842
imp 15843 89
= 7 15273
imp 15845 89
all 15846
imp 15847 89
+ 15836 5
= 15849 382
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
imp 15848 15854
imp 15855 89
imp 15856 6601
imp 15844 15857
* 15304 1
+ 15859 17
= 15860 344
imp 15861 89
all 15862
imp 15863 89
imp 15864 89
imp 15308 15865
imp 15866 89
= 7 15304
imp 15868 89
all 15869
imp 15870 89
+ 15859 5
= 15872 344
imp 15873 89
all 15874
imp 15875 89
imp 15876 89
imp 15871 15877
imp 15878 89
imp 15879 104
imp 15867 15880
all 15881
= 805 305
imp 15883 89
all 15884
imp 15885 89
imp 15886 89
imp 804 15887
imp 15888 89
= 530 305
imp 15890 89
all 15891
imp 15892 89
imp 15893 89
imp 528 15894
imp 15895 89
imp 15896 104
imp 15889 15897
all 15898
all 15899
spec 824 127 2143
spec 15900 265 15901
spec 15882 5 15902
spec 15858 1 15903
+ 15278 5
= 382 15905
imp 15906 89
all 15907
imp 15908 89
imp 15909 89
imp 15848 15910
imp 15911 89
imp 15912 15856
* 736 1
+ 15914 5
= 15915 344
imp 15916 89
all 15917
imp 15918 89
imp 15919 89
imp 740 15920
imp 15921 89
imp 749 15922
all 15923
= 305 272
imp 15925 89
all 15926
imp 15927 89
imp 15928 89
imp 270 15929
imp 15930 89
= 544 305
imp 15932 89
all 15933
imp 15934 89
imp 15935 89
imp 270 15936
imp 15937 89
imp 15931 15938
all 15939
all 15940
spec 829 127 2143
spec 15941 112 15942
spec 15924 17 15943
spec 15913 5 15944
mp 692 15945 2143
mp 15831 15904 15946
spec 15913 1 15944
mp 842 15948 2143
mp 15823 15947 15949
intro 15950
intro 15951
gen 15952
gen 15953
gen 15954
gen 15955
gen 15956
mp 849 15815 15957
intro 15958
mp 270 2143 2143
intro 15960
intro 15961
mp 278 2143 15962
intro 15963
dne 15964
mp 270 2143 15965
mp 276 2143 2143
intro 15967
intro 15968
mp 278 2143 15969
intro 15970
dne 15971
spec 15826 1 2143
* 651 5
+ 15974 17
= 15975 1
subst 4691 127 272 2143 4693
= 15975 42
= 693 684
spec 66 266 2143
spec 15979 1 15980
refl 544
law 15982
subst 15978 543 271 15981 15983
subst 15976 272 127 15977 15984
mp 545 15973 15985
intro 15986
mp 15828 2143 15987
intro 15988
gen 15989
mp 275 15972 15990
intro 15991
dne 15992
mp 548 15966 15993
intro 15994
intro 15995
gen 15996
gen 15997
gen 15998
gen 15999
mp 830 15959 16000
intro 16001
imp 791 89
all 16003
+ 786 17
= 787 16005
= 2909 2980
imp 16007 7245
spec 12228 17 12229
spec 16008 786 16009
+ 9419 127
= 16011 1
+ 8295 112
+ 9419 112
= 16013 16014
imp 506 6601
imp 121 16016
spec 214 5 2143
spec 16017 1 16018
= 381 303
imp 16020 89
all 16021
imp 16022 89
+ 1376 112
= 16024 382
+ 8295 127
= 16026 382
imp 16027 204
imp 16025 16028
imp 5834 16029
+ 384 127
= 16031 344
+ 9817 241
= 16033 344
imp 16034 204
imp 16032 16035
imp 5932 16036
all 16037
= 2771 306
imp 16039 89
all 16040
imp 16041 89
+ 346 241
= 16043 305
+ 9661 17
= 16045 305
imp 16046 204
imp 16044 16047
imp 16042 16048
all 16049
all 16050
+ 307 112
= 16052 334
* 306 1
+ 16054 17
= 16055 334
imp 16056 204
imp 16053 16057
imp 6426 16058
all 16059
all 16060
all 16061
= 787 260
= 790 260
imp 16064 204
imp 16063 16065
imp 785 16066
all 16067
all 16068
all 16069
all 16070
spec 799 241 2143
spec 16071 127 16072
spec 16062 17 16073
spec 16051 112 16074
spec 16038 1 16075
spec 16030 5 16076
mp 16023 16077 2143
mp 791 16078 2143
mp 788 16079 2143
mp 108 16019 16080
= 16011 382
= 16013 382
imp 16083 506
imp 16082 16084
imp 4014 16085
+ 384 241
= 16087 344
+ 9817 127
= 16089 344
imp 16090 204
imp 16088 16091
imp 4073 16092
all 16093
+ 346 382
= 16095 305
imp 16096 16047
imp 6324 16097
all 16098
all 16099
spec 16062 112 16073
spec 16100 17 16101
spec 16094 5 16102
spec 16086 1 16103
mp 785 16104 2143
mp 788 16105 2143
mp 791 16106 2143
mp 204 16081 16107
subst 6495 5 1 16108 6753
subst 5540 1 5 16109 5542
refl 16005
law 16111
subst 16015 5 1 16110 16112
= 1 16024
refl 790
law 16115
subst 16114 790 241 2143 16116
subst 12091 790 16005 16113 16117
subst 16012 241 16005 16118 2143
mp 16006 16010 16119
mp 6068 2143 16120
intro 16121
gen 16122
mp 16004 2143 16123
intro 16124
dne 16125
mp 37 2143 16126
intro 16127
gen 16128
mp 808 2143 16129
intro 16130
dne 16131
intro 16132
mp 816 2143 2143
intro 16134
intro 16135
mp 818 2143 16136
intro 16137
dne 16138
mp 816 16133 16139
intro 16140
mp 528 2143 2143
intro 16142
intro 16143
mp 818 2143 16144
intro 16145
dne 16146
mp 528 16141 16147
intro 16148
mp 819 16149 2143
intro 16150
mp 809 2143 2143
intro 16152
intro 16153
mp 811 2143 16154
intro 16155
dne 16156
mp 809 16151 16157
intro 16158
mp 804 2143 2143
intro 16160
intro 16161
mp 811 2143 16162
intro 16163
dne 16164
mp 804 16159 16165
intro 16166
mp 812 16167 2143
intro 16168
intro 16169
gen 16170
gen 16171
gen 16172
gen 16173
mp 825 16002 16174
intro 16175
s 16011
+ 16177 1
= 16178 16011
imp 16179 89
all 16180
imp 16181 89
spec 181 787 2143
+ 16024 1
= 16184 16011
imp 16185 89
all 16186
imp 16187 89
= 16178 16024
imp 16189 89
all 16190
imp 16191 89
+ 9422 241
s 16193
+ 16194 1
+ 9418 127
= 16195 16196
imp 16197 89
all 16198
imp 16199 89
+ 16196 1
= 16201 5
imp 16202 89
all 16203
imp 16204 89
= 16195 5
imp 16206 89
all 16207
imp 16208 89
imp 16205 16209
imp 16200 16210
* 345 127
+ 16212 382
s 16213
+ 16214 1
= 16215 17
imp 16216 89
all 16217
imp 16218 89
= 16215 5
imp 16220 89
all 16221
imp 16222 89
imp 108 16223
imp 16219 16224
all 16225
s 787
spec 125 16227 2143
spec 16226 790 16228
spec 16211 787 16229
+ 9419 303
+ 16231 1
= 16232 16024
imp 16233 89
all 16234
imp 16235 89
= 16178 16231
imp 16237 89
all 16238
imp 16239 89
+ 9422 383
= 16195 16241
imp 16242 89
all 16243
imp 16244 89
+ 16241 1
= 16246 5
imp 16247 89
all 16248
imp 16249 89
imp 16250 16209
imp 16245 16251
+ 786 342
spec 16226 16253 16228
spec 16252 790 16254
+ 9419 342
+ 16256 1
= 16257 16231
imp 16258 89
all 16259
imp 16260 89
= 16178 16256
imp 16262 89
all 16263
imp 16264 89
+ 9422 303
= 16195 16266
imp 16267 89
all 16268
imp 16269 89
+ 16266 1
= 16271 5
imp 16272 89
all 16273
imp 16274 89
imp 16275 16209
imp 16270 16276
+ 786 380
spec 16226 16278 16228
spec 16277 16253 16279
= 16227 16278
= 16177 1
imp 16282 16209
spec 110 16227 2143
spec 16283 16278 16284
= 1 16256
addS 786 112
law 16287
refl 16278
law 16289
subst 16286 16278 16227 16288 16290
mp 16281 16285 16291
mp 16265 16280 16292
+ 9419 1
= 16294 9419
imp 16295 89
all 16296
imp 16297 89
+ 9422 1
= 16299 9422
imp 16300 89
all 16301
imp 16302 89
+ 9422 5
= 16271 16304
imp 16305 89
all 16306
imp 16307 89
imp 2365 16308
imp 16303 16309
+ 16212 1
= 16311 16212
imp 16312 89
all 16313
imp 16314 89
+ 16212 17
+ 16316 1
+ 16212 5
= 16317 16318
imp 16319 89
all 16320
imp 16321 89
imp 108 16322
imp 16315 16323
all 16324
+ 14325 1
= 16326 112
imp 16327 89
all 16328
imp 16329 89
+ 14325 17
+ 16331 1
= 16332 135
imp 16333 89
all 16334
imp 16335 89
imp 108 16336
imp 16330 16337
all 16338
all 16339
spec 144 786 2143
spec 16340 786 16341
spec 16325 380 16342
spec 16310 342 16343
spec 92 786 2143
mp 16298 16344 16345
mp 785 16346 2143
mp 16261 16293 16347
mp 16240 16255 16348
+ 1376 1
= 16350 16024
imp 16351 89
all 16352
imp 16353 89
= 16232 1376
imp 16355 89
all 16356
imp 16357 89
= 16246 9418
imp 16359 89
all 16360
imp 16361 89
+ 9418 1
= 16363 5
imp 16364 89
all 16365
imp 16366 89
imp 16367 16250
imp 16362 16368
+ 16212 345
+ 16370 1
= 16371 17
imp 16372 89
all 16373
imp 16374 89
= 16371 5
imp 16376 89
all 16377
imp 16378 89
imp 108 16379
imp 16375 16380
all 16381
spec 125 16253 2143
spec 16382 789 16383
spec 16369 790 16384
* 303 168
+ 16386 1
= 16387 1376
imp 16388 89
all 16389
imp 16390 89
= 16232 16386
imp 16392 89
all 16393
imp 16394 89
* 383 380
= 16246 16396
imp 16397 89
all 16398
imp 16399 89
+ 16396 1
= 16401 5
imp 16402 89
all 16403
imp 16404 89
imp 16405 16250
imp 16400 16406
* 342 6
spec 16382 16408 16383
spec 16407 789 16409
= 16253 16408
= 16231 1
imp 16412 16250
spec 110 16253 2143
spec 16413 16408 16414
= 1 16386
mulS 342 5
law 16417
refl 16408
law 16419
subst 16416 16408 16253 16418 16420
mp 16411 16415 16421
mp 16395 16410 16422
= 16401 384
imp 16424 89
all 16425
imp 16426 89
imp 2165 16427
imp 12939 16428
= 1097 345
imp 16430 89
all 16431
imp 16432 89
+ 8298 1
= 16434 346
imp 16435 89
all 16436
imp 16437 89
imp 108 16438
imp 16433 16439
all 16440
* 306 17
+ 16442 1
= 16443 148
imp 16444 89
all 16445
imp 16446 89
imp 108 16447
imp 4398 16448
all 16449
all 16450
spec 157 342 2143
spec 16451 342 16452
spec 16441 6 16453
spec 16429 1 16454
mp 12935 16455 12973
mp 186 16456 2143
mp 16391 16423 16457
mp 16358 16385 16458
= 790 790
spec 16352 17 2143
mp 16460 16461 16116
intro 16462
mp 16354 16459 16463
mp 16236 16349 16464
mp 16192 16230 16465
= 790 787
= 16024 1
imp 16468 16205
spec 110 790 2143
spec 16469 787 16470
= 1 16011
refl 787
law 16473
subst 16472 787 241 2143 16474
subst 16468 241 787 16475 2143
mp 16467 16471 16476
mp 16188 16466 16477
mp 16182 16183 16478
intro 16479
mp 186 16480 13171
intro 16481
dne 16482
intro 16483
intro 16484
intro 16485
gen 16486
gen 16487
gen 16488
gen 16489
gen 16490
gen 16491
mp 800 16176 16492
intro 16493
imp 5540 89
spec 210 1 2143
spec 209 5 16496
imp 514 506
spec 206 5 2143
spec 16498 1 16499
mp 200 16500 2143
mp 204 16497 16501
imp 6601 121
spec 110 5 2143
spec 16503 1 16504
subst 5540 1 5 2143 5542
mp 104 16505 16506
mp 108 2143 16507
intro 16508
mp 16495 16502 16509
intro 16510
gen 16511
gen 16512
mp 781 16494 16513
intro 16514
+ 5 271
= 16516 127
spec 5568 271 2143
* 5 651
+ 17 16519
= 16520 1
= 25 42
spec 15 5 2143
spec 16522 271 16523
subst 16521 272 127 15977 16524
mp 16517 16518 16525
intro 16526
mp 5570 2143 16527
intro 16528
gen 16529
mp 275 15972 16530
intro 16531
dne 16532
intro 16533
gen 16534
gen 16535
gen 16536
gen 16537
mp 778 16515 16538
intro 16539
* 6 241
s 16541
* 16542 1
* 15273 17
s 16544
= 16543 16545
imp 16546 89
all 16547
imp 16548 89
imp 6724 16549
all 16550
imp 16551 89
all 16552
imp 204 591
imp 235 16554
all 16555
* 6 382
s 16557
* 16558 1
* 13946 17
s 16560
= 16559 16561
imp 16562 89
all 16563
imp 16564 89
imp 646 16565
all 16566
imp 16567 89
all 16568
imp 16569 89
imp 16556 16570
imp 583 16571
spec 665 17 2143
spec 16572 5 16573
mp 716 16574 2143
mp 723 16575 2143
+ 15278 112
= 5 16577
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
imp 15835 16582
imp 16583 89
imp 915 14935
imp 900 16585
all 16586
all 16587
imp 16588 89
imp 16584 16589
imp 16590 89
imp 16591 89
all 16592
imp 16593 89
s 15974
* 650 241
+ 16596 17
* 16595 16597
+ 241 16598
= 16599 685
imp 16600 89
all 16601
imp 16602 89
imp 16603 89
imp 683 16604
imp 16605 89
* 15304 112
s 16607
* 15303 344
+ 16609 127
* 16608 16610
+ 344 16611
= 16612 742
imp 16613 89
all 16614
imp 16615 89
imp 16616 89
imp 740 16617
imp 16618 89
imp 749 16619
imp 734 16620
all 16621
all 16622
imp 16623 89
imp 16606 16624
imp 16625 89
s 543
* 265 127
+ 16628 5
* 16627 16629
+ 127 16630
spec 16592 16631 2143
= 25 650
imp 16633 89
all 16634
imp 16635 89
imp 121 3119
spec 175 5 2143
spec 16637 265 16638
= 128 650
imp 16640 89
all 16641
imp 16642 89
imp 2358 121
imp 2621 16644
spec 2174 112 2175
spec 16645 265 16646
mp 2313 16647 2143
+ 13847 1
= 16649 650
imp 16650 89
all 16651
imp 16652 89
= 128 13847
imp 16654 89
all 16655
imp 16656 89
* 51 241
= 2248 16658
imp 16659 89
all 16660
imp 16661 89
+ 16658 1
= 16663 5
imp 16664 89
all 16665
imp 16666 89
imp 16667 2358
imp 16662 16668
spec 2702 9447 2703
spec 16669 265 16670
= 112 9447
imp 7304 2358
spec 110 112 2143
spec 16673 9447 16674
= 1 13847
spec 56 112 2143
refl 9447
law 16678
subst 16676 9447 112 16677 16679
mp 16672 16675 16680
mp 16657 16671 16681
= 16663 786
imp 16683 89
all 16684
imp 16685 89
imp 2358 16686
imp 8157 16687
= 231 303
imp 16689 89
all 16690
imp 16691 89
+ 9444 1
= 16693 1376
imp 16694 89
all 16695
imp 16696 89
imp 108 16697
imp 16692 16698
all 16699
= 16693 148
imp 16701 89
all 16702
imp 16703 89
imp 108 16704
imp 716 16705
all 16706
all 16707
spec 157 51 2143
spec 16708 168 16709
spec 16700 112 16710
spec 16688 112 16711
mp 8153 16712 8166
mp 2987 16713 3132
mp 16653 16682 16714
mp 16643 16648 16715
mp 16636 16639 16716
mp 683 2143 16717
* 1 16629
+ 16719 127
* 16720 266
+ 16721 5
= 16631 16722
spec 16601 16720 2143
s 693
* 16725 16597
+ 241 16726
* 1 16597
+ 16728 241
* 16729 651
+ 16730 17
= 16727 16731
s 15836
* 15272 382
+ 16734 5
* 16733 16735
+ 382 16736
* 1 16735
+ 16738 382
* 16739 15273
+ 16740 5
= 16737 16741
all 16742
s 15859
* 15303 17
+ 16745 5
* 16744 16746
+ 17 16747
* 1 16746
+ 16749 17
* 16750 15304
+ 16751 5
= 16748 16752
all 16753
all 16754
spec 678 265 2143
spec 16755 127 16756
spec 16743 5 16757
spec 16732 1 16758
mp 16723 16724 16759
intro 16760
mp 16603 16718 16761
intro 16762
mp 16606 2143 16763
= 15914 16611
imp 16765 89
all 16766
imp 16767 89
* 14485 1
= 16769 5
imp 16770 89
all 16771
imp 16772 89
+ 305 5
= 16774 14522
imp 16775 89
all 16776
imp 16777 89
imp 16778 89
imp 14521 16779
imp 16780 89
imp 16773 16781
imp 14529 16782
+ 16734 112
* 16545 16784
= 169 14531
imp 16786 89
all 16787
imp 16788 89
+ 14536 17
= 334 16790
imp 16791 89
all 16792
imp 16793 89
imp 16794 89
imp 16789 16795
imp 16796 89
* 14531 1
= 16798 5
imp 16799 89
all 16800
imp 16801 89
+ 334 5
= 16803 16790
imp 16804 89
all 16805
imp 16806 89
imp 16807 89
imp 16789 16808
imp 16809 89
imp 16802 16810
imp 16797 16811
all 16812
= 169 15060
imp 16814 89
all 16815
imp 16816 89
+ 15065 17
= 260 16818
imp 16819 89
all 16820
imp 16821 89
imp 16822 89
imp 16817 16823
imp 16824 89
* 15060 1
= 16826 5
imp 16827 89
all 16828
imp 16829 89
+ 260 5
= 16831 16818
imp 16832 89
all 16833
imp 16834 89
imp 16835 89
imp 16817 16836
imp 16837 89
imp 16830 16838
imp 16825 16839
all 16840
all 16841
= 1035 685
imp 16843 89
all 16844
imp 16845 89
imp 16846 89
imp 683 16847
imp 16848 89
+ 1035 5
= 16850 685
imp 16851 89
all 16852
imp 16853 89
imp 16854 89
imp 683 16855
imp 16856 89
imp 697 16857
imp 16849 16858
all 16859
all 16860
all 16861
spec 711 382 2143
spec 16862 241 16863
spec 16842 5 16864
spec 16813 1 16865
spec 16783 16785 16866
mp 749 16867 2143
= 15914 16608
imp 16869 89
all 16870
imp 16871 89
* 383 344
s 16873
* 16874 127
s 16875
= 16769 16876
imp 16877 89
all 16878
imp 16879 89
* 16876 5
= 16769 16881
imp 16882 89
all 16883
imp 16884 89
imp 16880 16885
= 16798 17
imp 16887 89
all 16888
imp 16889 89
= 16798 69
imp 16891 89
all 16892
imp 16893 89
imp 16890 16894
all 16895
spec 491 16542 2143
spec 16896 16545 16897
spec 16886 16784 16898
= 7 382
imp 16900 89
all 16901
imp 16902 89
* 6 344
s 16904
* 16905 1
= 16906 16876
imp 16907 89
all 16908
imp 16909 89
imp 16903 16910
spec 16911 5 2143
mp 734 16912 2143
mp 16872 16899 16913
mp 16768 16868 16914
intro 16915
intro 16916
gen 16917
gen 16918
mp 16623 16764 16919
intro 16920
mp 16626 16632 16921
intro 16922
mp 16594 2143 16923
intro 16924
gen 16925
mp 16553 16576 16926
intro 16927
dne 16928
intro 16929
intro 16930
intro 16931
gen 16932
gen 16933
gen 16934
gen 16935
mp 773 16540 16936
intro 16937
mp 683 2143 2143
intro 16939
intro 16940
mp 691 2143 16941
intro 16942
dne 16943
mp 683 2143 16944
mp 689 2143 2143
intro 16946
intro 16947
mp 691 2143 16948
intro 16949
dne 16950
+ 382 17
= 16952 16577
imp 16953 89
all 16954
imp 16955 89
= 15836 17
imp 16957 89
all 16958
+ 15309 127
= 1467 16960
imp 16961 89
all 16962
imp 16963 89
* 8 15273
+ 16965 112
= 16952 16966
spec 16962 8 2143
* 18 15304
+ 16969 127
= 2980 16970
* 5 15273
+ 16972 112
subst 11929 382 16973 2143 12038
* 17 15304
+ 16975 127
+ 16976 1
= 16977 16970
* 15304 5
= 1 16979
refl 15836
law 16981
subst 16980 15836 17 2143 16982
subst 3140 17 15836 16983 3979
+ 16976 16979
= 16985 1
* 1 10086
+ 7329 112
+ 10087 16988
+ 5 16989
+ 10615 16990
+ 16987 16991
+ 1 16992
= 1 16970
= 16970 1
+ 10087 7329
+ 5 16996
+ 10615 16997
+ 16987 16998
+ 1 16999
+ 17000 112
+ 10107 7331
+ 17 17002
+ 7982 17003
+ 11319 17004
+ 5 17005
+ 17006 127
= 17007 1
+ 16999 112
+ 1 17009
+ 17005 127
+ 5 17011
= 17012 8
= 17011 1
+ 16998 112
+ 16987 17015
+ 17004 127
+ 11319 17017
+ 11319 1
= 17018 17019
= 17017 1
+ 16997 112
+ 10615 17022
+ 17003 127
+ 7982 17024
+ 7982 1
= 17025 17026
= 17024 1
+ 16996 112
+ 5 17029
+ 17002 127
+ 17 17031
= 17032 25
+ 17002 1
+ 7331 1
+ 10107 17035
= 17034 17036
+ 10244 5
+ 17038 1
+ 10244 8
= 17039 17040
all 17041
spec 23 10087 2143
spec 17042 7329 17043
spec 17037 112 17044
refl 17030
law 17046
subst 17033 17029 16989 17045 17047
+ 17003 1
+ 17 17034
= 17049 17050
+ 112 8
= 159 17052
all 17053
spec 23 5 2143
spec 17054 16996 17055
spec 17051 112 17056
subst 17028 17030 16990 17048 17057
refl 17023
law 17059
subst 17027 17022 16990 17058 17060
+ 17004 1
+ 7982 17049
= 17062 17063
+ 7984 5
+ 17065 1
+ 7984 8
= 17066 17067
all 17068
spec 23 10615 2143
spec 17069 16997 17070
spec 17064 112 17071
subst 17021 17023 16991 17061 17072
refl 17016
law 17074
subst 17020 17015 16991 17073 17075
+ 17005 1
+ 11319 17062
= 17077 17078
+ 11326 5
+ 17080 1
+ 11326 8
= 17081 17082
all 17083
spec 23 16987 2143
spec 17084 16998 17085
spec 17079 112 17086
subst 17014 17016 16992 17076 17087
refl 17010
law 17089
subst 17013 17009 16992 17088 17090
+ 17006 1
+ 5 17077
= 17092 17093
spec 23 1 2143
spec 22 16999 17095
spec 17094 112 17096
subst 17008 17010 16993 17091 17097
= 16970 2909
= 16969 1
+ 10086 241
+ 51 17101
* 13 17102
+ 5 17
+ 10078 382
+ 51 17105
* 17104 17106
= 17107 1
+ 16987 10615
+ 1 17109
+ 17110 16997
+ 11319 7982
+ 5 17112
+ 17113 17003
= 17114 1
+ 17109 16997
+ 1 17116
+ 17112 17003
+ 5 17118
= 17119 8
+ 17112 1
+ 11319 17026
= 17121 17122
spec 17084 10615 17085
spec 17123 16997 17124
refl 17117
law 17126
subst 17120 17116 16999 17125 17127
+ 17113 1
+ 5 17121
= 17129 17130
spec 22 17109 17095
spec 17131 16997 17132
subst 17115 17117 17000 17128 17133
* 1 17102
* 5 17102
+ 17135 17136
* 5 17106
* 17 17106
+ 17138 17139
= 17140 1
+ 17110 17136
+ 17113 17139
= 17143 17129
= 17139 1
* 5 17101
+ 7223 17146
* 17 51
* 17 17105
+ 17148 17149
= 17150 1
+ 5 17146
+ 17 17149
= 17153 25
+ 10078 1
* 17 17155
+ 10107 70
= 17156 17157
spec 11267 10086 11268
spec 17158 241 17159
refl 17152
law 17161
subst 17154 17146 16996 17160 17162
+ 1 17149
= 17150 17164
spec 53 5 2143
refl 17147
law 17167
subst 17165 7223 5 17166 17168
subst 17151 17152 16997 17163 17169
* 17 231
+ 17148 70
= 17171 17172
spec 11267 51 11268
spec 17173 17101 17174
subst 17145 17147 16997 17170 17175
refl 17142
law 17177
subst 17144 17136 16997 17176 17178
+ 1 17139
= 17140 17180
= 17138 1
* 1 17101
+ 52 17183
* 5 17105
+ 7223 17185
= 17186 1
+ 1 17183
+ 5 17185
= 17189 8
* 5 17155
+ 11319 59
= 17191 17192
spec 74 1 2143
spec 73 10086 17194
spec 17193 241 17195
refl 17188
law 17197
subst 17190 17183 17109 17196 17198
+ 1 17185
= 17186 17200
refl 17184
law 17202
subst 17201 52 1 7226 17203
subst 17187 17188 17110 17199 17204
* 5 231
+ 7223 59
= 17206 17207
spec 73 51 17194
spec 17208 17101 17209
subst 17182 17184 17110 17205 17210
refl 17137
law 17212
subst 17181 17135 17110 17211 17213
subst 17141 17142 17111 17179 17214
* 17104 1
+ 59 70
= 17216 17217
spec 80 1 2143
spec 79 5 17219
spec 17218 17102 17220
subst 17108 17137 17111 17215 17221
subst 17108 17111 17000 17134 17222
* 13 15273
* 17104 15304
= 17225 17216
= 15304 1
+ 17101 51
+ 17105 51
= 17229 1
+ 10086 9217
+ 10078 231
+ 51 17155
= 17232 17233
+ 10109 8
+ 10109 1
+ 5 17236
= 17235 17237
all 17238
spec 34 10086 2143
spec 17239 51 17240
spec 17234 241 17241
+ 10086 9246
+ 10078 9112
= 17244 17155
refl 17243
law 17246
subst 17245 9246 9217 9249 17247
+ 17105 1
+ 10078 1104
= 17249 17250
+ 10109 5
+ 17252 1
= 17253 17235
all 17254
spec 23 10086 2143
spec 17255 241 17256
spec 17251 51 17257
subst 17230 17243 17231 17248 17258
subst 17230 17231 17102 17242 17259
s 17101
= 1 17229
+ 17101 0
s 17263
+ 17105 0
s 17265
= 17266 193
add0 17101
law 17268
refl 17264
law 17270
subst 17267 17263 17101 17269 17271
addS 17101 0
law 17273
subst 17230 17264 17261 17272 17274
refl 17228
law 17276
subst 17262 17228 17261 17275 17277
= 15304 193
= 15303 1
+ 51 127
* 17281 241
* 9217 382
= 17283 1
+ 241 10086
spec 9247 10086 9248
+ 16658 10086
* 51 382
+ 17288 10078
+ 1 10078
= 17289 17290
spec 56 241 2143
refl 17287
law 17293
subst 17291 16658 241 17292 17294
= 11274 11276
spec 9508 127 9509
spec 17296 241 17297
subst 17284 17287 17285 17295 17298
subst 17284 17285 17101 17286 17299
= 15303 7322
= 303 1
spec 11728 51 11729
= 1 9246
= 9246 1
= 9253 193
add0 127
law 17307
refl 2919
law 17309
subst 17306 2918 127 17308 17310
addS 127 0
law 17312
subst 17305 2919 342 17311 17313
refl 2913
law 17315
subst 17304 2913 342 17314 17316
subst 17302 2913 17281 17303 17317
refl 15272
law 17319
subst 17301 342 17281 17318 17320
subst 17280 17282 17101 17300 17321
refl 15273
law 17323
subst 17279 15272 17101 17322 17324
subst 17227 17261 17228 17278 17325
subst 17227 17228 17102 17260 17326
refl 17224
law 17328
subst 17226 15273 17102 17327 17329
= 16969 15309
spec 16522 1 16523
refl 16965
law 17333
subst 17331 8 13 17332 17334
subst 17100 17224 17103 17330 17335
subst 17100 17103 17000 17223 17336
refl 16966
law 17338
subst 17099 16965 17000 17337 17339
subst 16995 17001 16993 17098 17340
subst 16994 16966 16993 17341 17339
+ 16990 17110
+ 7331 127
+ 10107 17344
+ 17 17345
+ 17346 17113
= 17347 1
+ 10615 16989
+ 16987 17349
+ 1 17350
+ 5 17351
+ 7982 17345
+ 11319 17353
+ 5 17354
+ 17 17355
= 17356 1
+ 5 17350
+ 1 17358
+ 17 17354
+ 5 17360
= 17361 8
= 17360 1
+ 5 17349
+ 16987 17364
+ 17 17353
+ 11319 17366
= 17367 17019
+ 17 17026
+ 7982 25
= 17369 17370
+ 5 113
= 17052 17372
all 17373
spec 34 5 2143
spec 17374 10615 17375
spec 17371 16989 17376
refl 17365
law 17378
subst 17368 17364 16991 17377 17379
+ 17 17019
+ 11319 25
= 17381 17382
spec 17374 16987 17375
spec 17383 17349 17384
subst 17363 17365 16992 17380 17385
refl 17359
law 17387
subst 17362 17358 16992 17386 17388
spec 17374 1 17375
spec 32 17350 17390
subst 17357 17359 16993 17389 17391
+ 16989 17110
+ 5 17393
+ 17345 17113
+ 17 17395
= 17396 25
= 17395 1
+ 10615 16988
+ 16987 17399
+ 1 17400
+ 10087 17401
+ 7982 17344
+ 11319 17403
+ 5 17404
+ 10107 17405
= 17406 1
+ 10087 17400
+ 1 17408
+ 10107 17404
+ 5 17410
= 17411 8
= 17410 1
+ 10087 17399
+ 16987 17414
+ 10107 17403
+ 11319 17416
= 17417 17019
+ 10107 17026
+ 10107 1
+ 7982 17420
= 17419 17421
+ 10244 1
+ 5 17423
= 17040 17424
all 17425
spec 34 10087 2143
spec 17426 10615 17427
spec 17422 16988 17428
refl 17415
law 17430
subst 17418 17414 17349 17429 17431
+ 10107 17019
+ 11319 17420
= 17433 17434
spec 17426 16987 17427
spec 17435 17399 17436
subst 17413 17415 17350 17432 17437
refl 17409
law 17439
subst 17412 17408 17350 17438 17440
+ 10107 8
+ 5 17420
= 17442 17443
spec 17426 1 17427
spec 17444 17400 17445
subst 17407 17409 17351 17441 17446
+ 16988 17110
+ 10087 17448
+ 17344 17113
+ 10107 17450
= 17451 17420
= 17450 1
+ 10615 112
+ 16987 17454
+ 1 17455
+ 7329 17456
+ 7982 127
+ 11319 17458
+ 5 17459
+ 7331 17460
= 17461 1
+ 7329 17455
+ 1 17463
+ 7331 17459
+ 5 17465
= 17466 8
= 17465 1
+ 7329 17454
+ 16987 17469
+ 7331 17458
+ 11319 17471
= 17472 17019
+ 7331 17026
+ 7982 17035
= 17474 17475
+ 9537 8
+ 5 9553
= 17477 17478
all 17479
spec 34 7329 2143
spec 17480 10615 17481
spec 17476 112 17482
refl 17470
law 17484
subst 17473 17469 17399 17483 17485
+ 7331 17019
+ 11319 17035
= 17487 17488
spec 17480 16987 17481
spec 17489 17454 17490
subst 17468 17470 17400 17486 17491
refl 17464
law 17493
subst 17467 17463 17400 17492 17494
+ 7331 8
+ 5 17035
= 17496 17497
spec 17480 1 17481
spec 17498 17455 17499
subst 17462 17464 17401 17495 17500
+ 112 17110
+ 7329 17502
+ 127 17113
+ 7331 17504
= 17505 17035
= 17504 1
+ 112 17109
+ 1 17508
+ 127 17112
+ 5 17510
= 17511 8
= 17510 1
+ 112 10615
+ 16987 17514
+ 127 7982
+ 11319 17516
= 17517 17019
spec 2910 10615 2911
refl 17515
law 17520
subst 17518 17514 17454 17519 17521
+ 127 17019
+ 11319 128
= 17523 17524
+ 241 8
+ 5 2248
= 17526 17527
all 17528
spec 34 112 2143
spec 17529 16987 17530
spec 17525 10615 17531
subst 17513 17515 17455 17522 17532
refl 17509
law 17534
subst 17512 17508 17455 17533 17535
+ 5 128
= 9580 17537
spec 17529 1 17530
spec 17538 17109 17539
subst 17507 17509 17456 17536 17540
refl 17503
law 17542
subst 17506 17502 17456 17541 17543
+ 17344 1
+ 7331 128
= 17545 17546
+ 9537 5
+ 17548 1
= 17549 17477
all 17550
spec 23 7329 2143
spec 17551 112 17552
spec 17547 17110 17553
subst 17453 17503 17457 17544 17554
subst 17453 17457 17401 17501 17555
refl 17449
law 17557
subst 17452 17448 17401 17556 17558
+ 17345 1
+ 10107 17545
= 17560 17561
spec 17042 16988 17043
spec 17562 17110 17563
subst 17398 17449 17402 17559 17564
subst 17398 17402 17351 17447 17565
refl 17394
law 17567
subst 17397 17393 17351 17566 17568
+ 17346 1
+ 17 17560
= 17570 17571
spec 17054 16989 17055
spec 17572 17110 17573
subst 17348 17394 17352 17569 17574
subst 17348 17352 16993 17392 17575
+ 16990 15836
+ 17346 16979
= 17578 17570
= 16979 1
* 17102 1
* 17106 5
= 17582 1
* 17101 1
+ 55 17584
* 17105 5
+ 245 17586
= 17587 1
+ 1 17584
+ 5 17586
= 17590 8
= 17586 1
* 10086 1
+ 17593 10623
* 10078 5
+ 17595 7990
= 17596 1
+ 16987 10623
+ 11319 7990
= 17599 17019
refl 17598
law 17601
subst 17600 10623 10615 10628 17602
= 17596 11283
= 17595 1
* 127 10615
* 241 7982
= 17607 1
* 10664 241
* 7329 1
* 5 10623
= 17610 17611
spec 85 127 10620
spec 17612 241 17613
* 10586 241
* 7342 382
= 17616 7322
= 10623 10615
spec 66 127 2143
spec 17618 1 17619
refl 17615
law 17621
subst 17617 10586 10664 17620 17622
= 1 17616
spec 10998 1 10999
spec 10570 241 17625
subst 17624 17615 17606 17626 17622
subst 17608 17615 17609 17623 17627
subst 17608 17609 16987 17614 17628
* 127 10623
* 241 7990
= 17631 10623
refl 17630
law 17633
subst 17632 10623 10615 10628 17634
spec 11493 1 11494
subst 17605 17630 17606 17635 17636
subst 17605 17606 16987 17629 17637
refl 17594
law 17639
subst 17604 17593 16987 17638 17640
subst 17597 17598 17109 17603 17641
* 17105 1
+ 11491 7296
= 17643 17644
* 17252 1
+ 11517 59
= 17646 17647
all 17648
spec 80 10086 2143
spec 17649 241 17650
spec 17645 1 17651
subst 17592 17594 17109 17642 17652
refl 17589
law 17654
subst 17591 17584 17109 17653 17655
+ 1 17586
= 17587 17657
refl 17585
law 17659
subst 17658 55 1 11285 17660
subst 17588 17589 17110 17656 17661
* 17106 1
+ 55 17643
= 17663 17664
spec 9508 17101 9509
spec 17665 1 17666
subst 17583 17585 17110 17662 17667
= 16979 64
subst 17669 15273 17102 17327 16982
subst 17580 17581 17110 17668 17670
refl 17577
law 17672
subst 17579 15836 17110 17671 17673
+ 1 16979
= 16985 17675
= 16976 1
= 16976 2909
= 16975 1
= 16975 70
refl 16972
law 17681
subst 17680 15273 17102 17327 17682
subst 17679 17136 16997 17176 17683
refl 16973
law 17685
subst 17678 16972 16997 17684 17686
subst 17677 17022 16990 17058 17687
+ 16973 15836
refl 17689
law 17690
subst 17676 16973 16990 17688 17691
subst 16986 17577 17343 17674 17692
subst 16986 17343 16993 17576 17693
subst 16986 16993 16966 17342 17694
subst 16978 15836 17 16984 17695
subst 16971 16973 382 16974 17696
mp 16967 16968 17697
intro 17698
mp 16964 2143 17699
intro 17700
gen 17701
mp 16959 2143 17702
intro 17703
dne 17704
mp 16956 2143 17705
intro 17706
gen 17707
mp 688 16951 17708
intro 17709
dne 17710
mp 702 16945 17711
intro 17712
intro 17713
intro 17714
gen 17715
gen 17716
gen 17717
gen 17718
gen 17719
mp 712 16938 17720
intro 17721
+ 11922 17
* 883 17723
+ 112 17724
= 17725 1
* 1 7314
* 112 112
* 17 17728
* 1 17729
+ 17 7314
+ 5 17731
+ 17730 17732
+ 17727 17733
+ 10074 17734
+ 64 17735
* 5 17723
+ 17737 112
* 17738 342
+ 17739 17
= 1 17740
= 17740 1
+ 17730 17731
+ 17727 17743
+ 10074 17744
+ 64 17745
+ 17746 5
* 112 127
* 5 17748
* 127 127
* 112 17750
* 5 17751
+ 112 17748
+ 17752 17753
+ 17749 17754
+ 10120 17755
+ 7312 17756
+ 17757 17
= 17758 1
+ 17745 5
+ 64 17760
+ 17756 17
+ 7312 17762
= 17763 10839
= 17762 1
+ 17744 5
+ 10074 17766
+ 17755 17
+ 10120 17768
= 17769 10149
= 17768 1
+ 17743 5
+ 17727 17772
+ 17754 17
+ 17749 17774
+ 17749 1
= 17775 17776
= 17774 1
+ 17731 5
+ 17730 17779
+ 17753 17
+ 17752 17781
+ 17752 1
= 17782 17783
= 17781 1
+ 5 7314
+ 17 17786
+ 112 25
+ 17 113
= 17788 17789
all 17538
spec 34 17 2143
spec 17791 5 17792
spec 17790 7314 17793
+ 17 10817
+ 17748 17
+ 112 17796
= 17797 113
+ 17748 1
+ 1 17748
= 17799 17800
spec 15 7314 2143
spec 17801 5 17802
refl 17795
law 17804
subst 17798 10817 17786 17803 17805
+ 17753 1
+ 112 17799
= 17807 17808
spec 9582 7314 9583
spec 17809 5 17810
subst 17785 17795 17787 17806 17811
subst 17785 17787 17732 17794 17812
refl 17780
law 17814
subst 17784 17779 17732 17813 17815
+ 17754 1
+ 17752 17807
= 17817 17818
* 241 241
* 127 17820
* 17 17821
+ 17822 5
+ 17823 1
+ 17822 8
= 17824 17825
all 17826
spec 23 17730 2143
spec 17827 17731 17828
spec 17819 5 17829
subst 17778 17780 17733 17816 17830
refl 17773
law 17832
subst 17777 17772 17733 17831 17833
+ 17755 1
+ 17749 17817
= 17835 17836
* 17 10086
+ 17838 5
+ 17839 1
+ 17838 8
= 17840 17841
all 17842
spec 23 17727 2143
spec 17843 17743 17844
spec 17837 5 17845
subst 17771 17773 17734 17834 17846
refl 17767
law 17848
subst 17770 17766 17734 17847 17849
+ 17756 1
+ 10120 17835
= 17851 17852
spec 10525 17744 10526
spec 17853 5 17854
subst 17765 17767 17735 17850 17855
refl 17761
law 17857
subst 17764 17760 17735 17856 17858
+ 17757 1
+ 7312 17851
= 17860 17861
spec 11748 17745 11749
spec 17862 5 17863
subst 17759 17761 17736 17859 17864
= 17740 42
= 17739 1
+ 17727 17
+ 64 17868
* 17869 2905
+ 17749 112
+ 7312 17871
* 17872 17281
= 17873 1
+ 64 10074
+ 17875 17744
+ 7312 10120
+ 17877 1
+ 7312 10149
= 17878 17879
spec 11748 10074 11749
spec 17880 17744 17881
* 64 2905
* 17868 2905
+ 17883 17884
* 7312 17281
* 17871 17281
+ 17886 17887
= 17888 1
+ 17875 17884
+ 17877 17887
= 17891 17878
= 17887 1
+ 17727 17730
+ 17894 17731
+ 17749 17752
+ 17896 1
+ 17749 17783
= 17897 17898
spec 17843 17730 17844
spec 17899 17731 17900
* 17727 2905
* 17 2905
+ 17902 17903
* 17749 17281
* 112 17281
+ 17905 17906
= 17907 1
+ 17894 17903
+ 17896 17906
= 17910 17897
= 17906 1
+ 17148 7314
* 112 51
+ 17914 17748
= 17915 17800
spec 53 17 2143
refl 17913
law 17918
subst 17916 17148 17 17917 17919
* 112 231
+ 17914 480
= 17921 17922
* 127 8
* 127 5
+ 17925 10586
= 17924 17926
all 17927
spec 74 17 2143
spec 17928 51 17929
spec 17923 112 17930
subst 17912 17913 17731 17920 17931
refl 17909
law 17933
subst 17911 17903 17731 17932 17934
+ 1 17906
= 17907 17936
= 17905 1
* 17727 51
* 17727 112
+ 17939 17940
* 17749 51
* 17749 127
+ 17942 17943
= 17944 1
+ 17727 17940
+ 17749 17943
= 17947 17776
= 17943 1
* 7314 112
* 1 17950
* 17748 127
* 5 17952
= 17953 59
* 17748 1
* 112 10586
= 17955 17956
* 17925 1
* 127 59
= 17958 17959
all 17960
spec 86 17 2143
spec 17961 112 17962
spec 17957 112 17963
refl 17951
law 17965
subst 17954 17950 17729 17964 17966
* 17749 1
* 5 17955
= 17968 17969
spec 85 7314 10620
spec 17970 112 17971
subst 17949 17951 17730 17967 17972
refl 17946
law 17974
subst 17948 17940 17730 17973 17975
+ 1 17943
= 17944 17977
spec 53 17727 2143
refl 17941
law 17980
subst 17978 17939 17727 17979 17981
subst 17945 17946 17894 17976 17982
* 17749 231
+ 17942 17968
= 17984 17985
* 17838 8
* 17838 5
* 17838 1
+ 17988 17989
= 17987 17990
all 17991
spec 74 17727 2143
spec 17992 51 17993
spec 17986 112 17994
subst 17938 17941 17894 17983 17995
refl 17904
law 17997
subst 17937 17902 17894 17996 17998
subst 17908 17909 17895 17935 17999
* 17871 1
+ 17968 480
= 18001 18002
* 17839 1
+ 17989 59
= 18004 18005
all 18006
spec 80 17727 2143
spec 18007 17 18008
spec 18003 2905 18009
subst 17893 17904 17895 18000 18010
subst 17893 17895 17744 17901 18011
refl 17890
law 18013
subst 17892 17884 17744 18012 18014
+ 1 17887
= 17888 18016
= 17886 1
* 64 51
+ 18019 10764
* 7312 51
+ 18021 10767
= 18022 1
+ 64 10764
+ 7312 10767
= 18025 10839
refl 18024
law 18027
subst 18026 10764 10074 10809 18028
+ 1 10767
= 18022 18030
spec 53 64 2143
refl 18020
law 18033
subst 18031 18019 64 18032 18034
subst 18023 18024 17875 18029 18035
* 7312 231
+ 18021 10805
= 18037 18038
spec 11708 51 11709
spec 18039 112 18040
subst 18018 18020 17875 18036 18041
refl 17885
law 18043
subst 18017 17883 17875 18042 18044
subst 17889 17890 17876 18015 18045
* 17872 1
+ 10805 18001
= 18047 18048
spec 10821 17868 10822
spec 18049 2905 18050
subst 17874 17885 17876 18046 18051
subst 17874 17876 17746 17882 18052
* 17869 380
* 17872 342
= 18055 18047
refl 18054
law 18057
subst 18056 380 2905 2940 18058
* 1 342
= 17739 18060
= 17738 1
+ 64 17727
+ 18063 17
+ 7312 17749
+ 18065 1
+ 7312 17776
= 18066 18067
spec 11748 17727 11749
spec 18068 17 18069
= 17738 2980
= 17737 1
* 1 17786
* 5 25
+ 7312 59
= 18074 18075
spec 73 5 17194
spec 18076 7314 18077
= 17737 59
= 17723 1
= 17723 42
= 10586 10664
spec 66 112 2143
spec 18082 17 18083
refl 668
law 18085
subst 18081 572 7314 18084 18086
subst 18080 10817 17786 17803 18087
refl 671
law 18089
subst 18079 668 17786 18088 18090
subst 18072 18073 18063 18078 18091
refl 672
law 18093
subst 18071 671 18063 18092 18094
subst 18062 18064 17869 18070 18095
refl 673
law 18097
subst 18061 672 17869 18096 18098
subst 17867 18054 17870 18059 18099
subst 17867 17870 17746 18053 18100
refl 674
law 18102
subst 17866 673 17746 18101 18103
subst 17742 17747 17736 17865 18104
subst 17741 674 17736 18105 18103
+ 17730 17786
+ 17727 18107
+ 10074 18108
+ 64 18109
+ 17 18110
+ 17 17748
+ 17752 18112
+ 17749 18113
+ 10120 18114
+ 7312 18115
+ 112 18116
= 18117 1
+ 17 18109
+ 64 18119
+ 112 18115
+ 7312 18121
= 18122 10839
= 18121 1
+ 17 18108
+ 10074 18125
+ 112 18114
+ 10120 18127
= 18128 10149
= 18127 1
+ 17 18107
+ 17727 18131
+ 112 18113
+ 17749 18133
= 18134 17776
= 18133 1
+ 17730 17787
+ 112 18112
+ 17752 18138
= 18139 17783
refl 18137
law 18141
subst 18140 17787 17732 17794 18142
+ 112 17783
+ 17752 113
= 18144 18145
spec 17791 17730 17792
spec 18146 17786 18147
subst 18136 18137 17733 18143 18148
refl 18132
law 18150
subst 18135 18131 17733 18149 18151
+ 112 17776
+ 17749 113
= 18153 18154
spec 17791 17727 17792
spec 18155 18107 18156
subst 18130 18132 17734 18152 18157
refl 18126
law 18159
subst 18129 18125 17734 18158 18160
+ 112 10149
+ 10120 113
= 18162 18163
spec 17791 10074 17792
spec 18164 18108 18165
subst 18124 18126 17735 18161 18166
refl 18120
law 18168
subst 18123 18119 17735 18167 18169
+ 112 10839
+ 7312 113
= 18171 18172
spec 17791 64 17792
spec 18173 18109 18174
subst 18118 18120 17736 18170 18175
= 17725 113
= 17724 1
+ 1 7346
+ 51 18179
* 18180 17786
+ 5 10084
+ 51 18182
* 18183 18112
= 18184 1
+ 10074 17894
+ 64 18186
+ 17786 18187
+ 10120 17896
+ 7312 18189
+ 18112 18190
= 18191 1
+ 17730 7314
+ 17727 18193
+ 10074 18194
+ 64 18195
+ 5 18196
+ 17752 17748
+ 17749 18198
+ 10120 18199
+ 7312 18200
+ 17 18201
= 18202 1
+ 5 18195
+ 64 18204
+ 17 18200
+ 7312 18206
= 18207 10839
= 18206 1
+ 5 18194
+ 10074 18210
+ 17 18199
+ 10120 18212
= 18213 10149
= 18212 1
+ 5 18193
+ 17727 18216
+ 17 18198
+ 17749 18218
= 18219 17776
+ 17 17783
+ 17752 25
= 18221 18222
spec 17374 17730 17375
spec 18223 7314 18224
refl 18217
law 18226
subst 18220 18216 18107 18225 18227
+ 17 17776
+ 17749 25
= 18229 18230
spec 17374 17727 17375
spec 18231 18193 18232
subst 18215 18217 18108 18228 18233
refl 18211
law 18235
subst 18214 18210 18108 18234 18236
+ 17 10149
+ 10120 25
= 18238 18239
spec 17374 10074 17375
spec 18240 18194 18241
subst 18209 18211 18109 18237 18242
refl 18205
law 18244
subst 18208 18204 18109 18243 18245
+ 17 10839
+ 7312 25
= 18247 18248
spec 17374 64 17375
spec 18249 18195 18250
subst 18203 18205 18110 18246 18251
+ 7314 18187
+ 5 18253
+ 17748 18190
+ 17 18255
= 18256 25
= 18255 1
+ 7314 18186
+ 64 18259
+ 17748 18189
+ 7312 18261
= 18262 10839
= 18261 1
+ 7314 17894
+ 10074 18265
+ 17748 17896
+ 10120 18267
= 18268 10149
= 18267 1
+ 7314 17730
+ 17727 18271
+ 17748 17752
+ 17749 18273
= 18274 17776
spec 17801 17730 17802
refl 18272
law 18277
subst 18275 18271 18193 18276 18278
+ 17748 17776
+ 17749 17799
= 18280 18281
+ 10086 8
+ 10086 1
+ 5 18284
= 18283 18285
all 18286
spec 34 7314 2143
spec 18287 17727 18288
spec 18282 17730 18289
subst 18270 18272 18194 18279 18290
refl 18266
law 18292
subst 18269 18265 18194 18291 18293
+ 17748 10149
+ 10120 17799
= 18295 18296
spec 18287 10074 18288
spec 18297 17894 18298
subst 18264 18266 18195 18294 18299
refl 18260
law 18301
subst 18263 18259 18195 18300 18302
+ 17748 10839
+ 7312 17799
= 18304 18305
spec 18287 64 18288
spec 18306 18186 18307
subst 18258 18260 18196 18303 18308
refl 18254
law 18310
subst 18257 18253 18196 18309 18311
+ 18112 1
+ 17 17799
= 18313 18314
spec 17054 7314 17055
spec 18315 18187 18316
subst 18192 18254 18197 18312 18317
subst 18192 18197 18110 18252 18318
* 51 17786
* 18179 17786
+ 18320 18321
* 51 18112
* 18182 18112
+ 18323 18324
= 18325 1
+ 17786 18321
+ 18112 18324
= 18328 18313
= 18324 1
+ 10074 17730
+ 18063 18331
+ 10120 17752
+ 18065 18333
= 18334 1
+ 17727 18331
+ 64 18336
+ 17749 18333
+ 7312 18338
= 18339 10839
+ 17749 10149
+ 10120 17776
= 18341 18342
+ 17838 1
+ 5 18344
= 17841 18345
all 18346
spec 34 17727 2143
spec 18347 10074 18348
spec 18343 17730 18349
refl 18337
law 18351
subst 18340 18336 18186 18350 18352
spec 18068 18331 18069
subst 18335 18337 18187 18353 18354
* 7346 17786
+ 18073 18356
* 5 18112
* 10084 18112
+ 18358 18359
= 18360 1
+ 18063 18356
+ 18065 18359
= 18363 18066
= 18359 1
* 7346 5
* 7346 7314
+ 18366 18367
* 10084 17
* 10084 17748
+ 18369 18370
= 18371 1
+ 10074 18367
+ 10120 18370
= 18374 10149
= 18370 1
* 112 7314
* 1 18377
* 127 17748
* 5 18379
= 18380 59
= 18379 1
* 572 112
* 11922 127
= 18384 10664
refl 18383
law 18386
subst 18385 572 7314 18084 18387
= 1 18384
* 11922 1
* 127 480
= 18390 18391
spec 10571 17 10572
spec 18392 112 18393
subst 18389 18383 18377 18394 18387
subst 18382 18383 17950 18388 18395
subst 18382 17950 17729 17964 18396
refl 18378
law 18398
subst 18381 18377 17729 18397 18399
* 10084 1
* 5 10586
= 18401 18402
spec 85 112 10620
spec 18403 7314 18404
subst 18376 18378 17730 18400 18405
refl 18373
law 18407
subst 18375 18367 17730 18406 18408
+ 1 18370
= 18371 18410
= 18369 1
* 1 148
* 5 146
= 18414 59
spec 18082 5 18083
refl 18413
law 18417
subst 18415 148 10073 18416 18418
spec 18403 5 18404
subst 18412 18413 10074 18419 18420
refl 18368
law 18422
subst 18411 18366 10074 18421 18423
subst 18372 18373 18331 18409 18424
* 10084 25
+ 18369 18401
= 18426 18427
* 7307 8
* 7307 5
* 7307 1
+ 18430 18431
= 18429 18432
all 18433
spec 74 7346 2143
spec 18434 5 18435
spec 18428 7314 18436
subst 18365 18368 18331 18425 18437
refl 18362
law 18439
subst 18364 18356 18331 18438 18440
+ 1 18359
= 18360 18442
refl 18357
law 18444
subst 18443 18073 18063 18078 18445
subst 18361 18362 18332 18441 18446
* 18182 1
+ 59 18401
= 18448 18449
spec 79 7346 17219
spec 18450 17786 18451
subst 18330 18357 18332 18447 18452
subst 18330 18332 18187 18355 18453
refl 18327
law 18455
subst 18329 18321 18187 18454 18456
+ 1 18324
= 18325 18458
= 18323 1
* 51 7314
+ 245 18461
* 51 17748
+ 9444 18463
= 18464 1
+ 5 18461
+ 17 18463
= 18467 25
spec 56 7314 2143
refl 18466
law 18470
subst 18468 18461 7314 18469 18471
+ 1 18463
= 18464 18473
refl 18462
law 18475
subst 18474 245 5 10904 18476
subst 18465 18466 17786 18472 18477
* 51 25
+ 9444 55
= 18479 18480
spec 10741 5 10742
spec 18481 7314 18482
subst 18460 18462 17786 18478 18483
refl 18322
law 18485
subst 18459 18320 17786 18484 18486
subst 18326 18327 18188 18457 18487
* 18183 1
+ 55 18448
= 18489 18490
spec 9508 18179 9509
spec 18491 17786 18492
subst 18185 18322 18188 18488 18493
subst 18185 18188 18110 18319 18494
* 18180 668
* 18183 17723
= 18497 18489
refl 18496
law 18499
subst 18498 668 17786 18088 18500
* 1 17723
= 17724 18502
= 883 1
+ 18179 51
+ 18182 51
= 18506 1
+ 51 7346
+ 1 18508
+ 5 231
= 18510 9144
spec 34 1 2143
spec 33 51 18512
spec 18511 7346 18513
+ 7346 51
+ 1 18515
+ 10084 51
+ 5 18517
= 18518 8
+ 10084 1
+ 1 10084
= 18520 18521
spec 15 7346 2143
spec 18522 51 18523
refl 18516
law 18525
subst 18519 18515 18508 18524 18526
+ 18182 1
+ 5 18520
= 18528 18529
spec 22 7346 17095
spec 18530 51 18531
subst 18507 18516 18509 18527 18532
subst 18507 18509 18180 18514 18533
s 18179
= 1 18506
+ 18179 0
s 18537
+ 18182 0
s 18539
= 18540 193
add0 18179
law 18542
refl 18538
law 18544
subst 18541 18537 18179 18543 18545
addS 18179 0
law 18547
subst 18507 18538 18535 18546 18548
refl 18505
law 18550
subst 18536 18505 18535 18549 18551
= 883 193
= 786 1
* 2905 1
* 17281 5
= 18556 1
+ 55 480
+ 245 17925
= 18559 1
+ 1 480
+ 5 17925
= 18562 8
spec 18082 1 18083
refl 18561
law 18565
subst 18563 480 7346 18564 18566
+ 1 17925
= 18559 18568
refl 18558
law 18570
subst 18569 55 1 11285 18571
subst 18560 18561 18179 18567 18572
* 17281 1
+ 55 10586
= 18574 18575
spec 9508 112 9509
spec 18576 1 18577
subst 18557 18558 18179 18573 18578
= 786 64
refl 529
law 18581
subst 18580 380 2905 2940 18582
subst 18554 18555 18179 18579 18583
refl 667
law 18585
subst 18553 529 18179 18584 18586
subst 18504 18535 18505 18552 18587
subst 18504 18505 18180 18534 18588
refl 669
law 18590
subst 18503 667 18180 18589 18591
subst 18178 18496 18181 18501 18592
subst 18178 18181 18110 18495 18593
refl 670
law 18595
subst 18177 669 18110 18594 18596
subst 17726 18111 17736 18176 18597
subst 17726 17736 674 18106 18598
gen 18599
gen 18600
gen 18601
gen 18602
mp 679 17722 18603
intro 18604
imp 646 16549
all 18606
imp 18607 89
all 18608
imp 18609 89
imp 204 18610
all 18611
spec 18611 1 2143
spec 92 1 2143
mp 92 18613 18614
intro 18615
imp 528 16549
all 18617
imp 18618 89
all 18619
imp 18620 89
imp 602 18621
imp 18611 18622
all 18623
imp 1230 657
all 18625
imp 18626 89
all 18627
imp 18628 89
imp 97 18629
ind 18611
* 6 112
s 18632
* 18633 1
* 266 0
s 18635
= 18634 18636
imp 18637 89
all 18638
imp 18639 89
imp 1230 18640
all 18641
spec 18627 0 2143
spec 181 1 2143
imp 97 186
imp 447 18645
imp 108 2165
imp 1731 18647
all 18648
spec 125 193 2143
spec 18649 0 18650
spec 18646 1 18651
mp 1230 18652 2143
mp 97 18653 5506
mp 180 18644 18654
intro 18655
dne 18656
intro 18657
gen 18658
mp 18642 18643 18659
intro 18660
intro 18661
mp 18630 18631 18662
spec 15795 5 15796
mp 102 18664 15798
mp 602 18665 2143
mp 204 2143 18666
* 15304 17
s 18668
= 16559 18669
imp 18670 89
all 18671
imp 18672 89
imp 6767 18673
all 18674
imp 18675 89
all 18676
imp 18677 89
* 607 5
= 18679 16733
imp 18680 89
all 18681
imp 18682 89
imp 18683 89
all 18684
* 736 5
= 18686 16744
imp 18687 89
all 18688
imp 18689 89
imp 18690 89
all 18691
imp 18692 89
imp 6724 18693
imp 2987 18694
imp 15302 18695
imp 2445 18696
imp 14873 15348
imp 235 18698
all 18699
* 902 5
s 16769
= 18701 18702
imp 18703 89
all 18704
imp 18705 89
imp 18706 89
all 18707
imp 18708 89
imp 602 18709
imp 5570 18710
imp 18700 18711
imp 2535 18712
all 18713
= 231 344
imp 18715 89
all 18716
imp 18717 89
= 59 305
imp 18719 89
all 18720
imp 18721 89
imp 587 18722
imp 235 18723
all 18724
* 934 5
* 14605 1
s 18727
= 18726 18728
imp 18729 89
all 18730
imp 18731 89
imp 18732 89
all 18733
imp 18734 89
imp 602 18735
imp 598 18736
imp 18725 18737
imp 18718 18738
all 18739
all 18740
spec 623 112 2143
spec 18741 17 18742
spec 18714 17 18743
spec 18697 5 18744
mp 583 18745 2143
mp 594 18746 2143
spec 92 17 2143
mp 6504 18747 18748
mp 955 18749 2143
= 7 303
imp 18751 89
all 18752
imp 18753 89
* 16874 17
s 18755
= 16906 18756
imp 18757 89
all 18758
imp 18759 89
imp 18754 18760
all 18761
imp 18762 89
all 18763
imp 18764 89
= 7 383
imp 18766 89
all 18767
imp 18768 89
* 15552 1
* 15583 17
s 18771
= 18770 18772
imp 18773 89
all 18774
imp 18775 89
imp 18769 18776
all 18777
imp 18778 89
all 18779
imp 18780 89
* 127 18756
+ 18782 17
* 16874 18783
s 18784
= 16906 18785
imp 18786 89
all 18787
imp 18788 89
imp 18754 18789
all 18790
* 17 16733
+ 18792 1
spec 18779 18793 2143
* 934 1
= 18795 5
imp 18796 89
all 18797
imp 18798 89
s 16979
* 16608 18800
* 112 18800
+ 18802 5
* 15304 18803
s 18804
= 1 18785
* 16874 1
s 18807
* 127 18808
+ 18809 1
* 16874 18810
s 18811
* 16876 18808
= 18812 18813
* 15583 1
s 18815
* 5 18816
+ 18817 1
* 15583 18818
s 18819
* 15583 5
s 18821
* 18822 18816
= 18820 18823
all 18824
spec 634 15304 2143
spec 18825 112 18826
spec 18814 5 18827
refl 18805
law 18829
subst 18806 18805 18801 18828 18830
imp 5764 89
* 16876 18756
= 16906 18833
imp 18834 89
all 18835
imp 18836 89
* 15583 241
s 18838
= 18795 18839
imp 18840 89
all 18841
imp 18842 89
* 18839 5
= 18795 18844
imp 18845 89
all 18846
imp 18847 89
imp 18843 18848
= 16826 17
imp 18850 89
all 18851
imp 18852 89
= 16826 69
imp 18854 89
all 18855
imp 18856 89
imp 18853 18857
all 18858
* 193 382
s 18860
spec 491 18861 2143
spec 18859 16608 18862
spec 18849 18800 18863
= 18770 18839
imp 18865 89
all 18866
imp 18867 89
imp 16903 18868
spec 18869 1 2143
spec 209 127 16496
spec 494 1 2143
spec 493 127 18872
mp 18754 18873 2143
mp 6085 18871 18874
mp 18832 18875 2143
mp 2714 18870 18876
mp 16910 18864 18877
mp 18837 2143 18878
intro 18879
* 15583 112
s 18881
* 18839 18882
= 18770 18883
imp 18884 89
all 18885
imp 18886 89
subst 5540 1 127 2143 5542
* 383 305
s 18889
* 18890 1
= 18891 5
imp 18892 89
all 18893
imp 18894 89
* 18800 16608
= 1 18833
* 16876 1
* 1 16876
= 18898 18899
spec 66 16608 2143
spec 18900 18800 18901
refl 18801
law 18903
subst 18897 18801 18896 18902 18904
* 14575 1
= 18906 18756
imp 18907 89
all 18908
imp 18909 89
= 18891 18882
imp 18911 89
all 18912
imp 18913 89
* 18882 5
= 18891 18915
imp 18916 89
all 18917
imp 18918 89
imp 18914 18919
* 345 334
s 18921
* 18922 1
= 18923 17
imp 18924 89
all 18925
imp 18926 89
= 18923 69
imp 18928 89
all 18929
imp 18930 89
imp 18927 18931
all 18932
spec 491 14546 2143
spec 18933 18800 18934
spec 18920 16608 18935
* 14546 17
= 18937 18800
spec 18908 17 2143
mp 18938 18939 2143
intro 18940
mp 18910 18936 18941
subst 18895 18896 18801 18905 18942
subst 18887 127 1 18888 18943
mp 18837 2143 18944
intro 18945
mp 18832 18880 18946
intro 18947
dne 18948
subst 18799 18801 18805 18831 18949
intro 18950
gen 18951
mp 18791 18794 18952
intro 18953
mp 18781 2143 18954
intro 18955
gen 18956
mp 18682 2143 18957
intro 18958
dne 18959
mp 18765 2143 18960
intro 18961
gen 18962
mp 18685 18750 18963
intro 18964
dne 18965
mp 18678 2143 18966
intro 18967
gen 18968
mp 18609 18667 18969
intro 18970
dne 18971
intro 18972
intro 18973
gen 18974
mp 18624 18663 18975
mp 18612 18616 18976
intro 18977
intro 18978
gen 18979
gen 18980
mp 666 18605 18981
intro 18982
s 148
* 17 18984
+ 18985 5
* 112 18986
s 18987
= 18988 1
* 17 17
* 5 18990
* 1 18991
+ 4702 7312
+ 18992 18993
+ 51 18994
s 572
* 18996 18984
= 1 18997
= 18997 1
+ 51 7312
+ 51 4702
* 19000 19001
+ 51 7314
+ 51 10073
* 19003 19004
= 19005 1
+ 18992 7312
+ 19001 19007
* 5 17729
+ 19009 7314
+ 19004 19010
= 19011 1
+ 4702 19007
+ 51 19013
+ 10073 19010
+ 51 19015
= 19016 231
+ 19009 1
+ 10073 19018
+ 10073 1
+ 19009 19020
= 19019 19021
+ 10119 8
+ 10119 1
+ 5 19024
= 19023 19025
all 19026
spec 34 4702 2143
spec 19027 18992 19028
spec 19022 7312 19029
refl 19014
law 19031
subst 19017 19013 18994 19030 19032
+ 19004 1
+ 51 19020
= 19034 19035
spec 9146 4702 9147
spec 19036 19007 19037
subst 19012 19014 18995 19033 19038
* 51 19001
* 7312 19001
+ 19040 19041
* 51 19004
* 7314 19004
+ 19043 19044
= 19045 1
+ 19001 19041
+ 19004 19044
= 19048 19034
= 19044 1
+ 7312 18992
+ 7314 1
+ 1 7314
= 19052 19053
spec 15 7312 2143
spec 19054 18992 19055
* 7312 4702
+ 18021 19057
* 7314 51
* 7314 10073
+ 19059 19060
= 19061 1
+ 7312 19057
+ 7314 19060
= 19064 19052
= 19060 1
* 1 18990
* 5 19067
* 5 17728
* 17 19069
= 19070 1
* 64 18990
spec 10807 18990 10808
* 59 18990
* 69 17728
* 1 17728
= 19075 19076
refl 19074
law 19078
subst 19077 59 64 4705 19079
= 1 19075
spec 84 18990 10854
subst 19081 19074 19068 19082 19079
subst 19071 19074 19072 19080 19083
subst 19071 19072 18992 19073 19084
* 17 4702
* 5 19086
* 112 10073
* 17 19088
= 19089 70
= 19088 1
* 4702 17
* 10073 1
* 5 480
= 19093 19094
spec 85 17 10620
spec 19095 17 19096
* 70 17
* 148 112
= 19099 7346
spec 7369 1 7370
refl 19098
law 19102
subst 19100 70 4702 19101 19103
= 1 19099
spec 17961 1 17962
spec 7337 17 19106
subst 19105 19098 19086 19107 19103
subst 19091 19098 19092 19104 19108
subst 19091 19092 19067 19097 19109
refl 19087
law 19111
subst 19090 19086 19067 19110 19112
spec 7380 4702 7381
subst 19066 19087 19068 19113 19114
subst 19066 19068 18992 19085 19115
refl 19063
law 19117
subst 19065 19057 18992 19116 19118
+ 1 19060
= 19061 19120
spec 53 7312 2143
refl 19058
law 19123
subst 19121 18021 7312 19122 19124
subst 19062 19063 19051 19119 19125
* 7314 231
+ 19059 7378
= 19127 19128
* 17748 8
* 17748 5
+ 19131 17955
= 19130 19132
all 19133
spec 74 7312 2143
spec 19134 51 19135
spec 19129 4702 19136
subst 19050 19058 19051 19126 19137
subst 19050 19051 19007 19056 19138
refl 19047
law 19140
subst 19049 19041 19007 19139 19141
+ 1 19044
= 19045 19143
= 19043 1
* 51 51
* 51 4702
+ 19146 19147
* 51 10073
+ 19146 19149
= 19150 1
+ 51 19147
+ 51 19149
= 19153 231
spec 56 4702 2143
refl 19152
law 19156
subst 19154 19147 4702 19155 19157
+ 1 19149
= 19150 19159
spec 56 51 2143
refl 19148
law 19162
subst 19160 19146 51 19161 19163
subst 19151 19152 19001 19158 19164
* 51 231
+ 19146 55
= 19166 19167
spec 10741 51 10742
spec 19168 4702 19169
subst 19145 19148 19001 19165 19170
refl 19042
law 19172
subst 19144 19040 19001 19171 19173
subst 19046 19047 19008 19142 19174
* 19003 1
+ 55 7378
= 19176 19177
spec 9508 7312 9509
spec 19178 19001 19179
subst 19006 19042 19008 19175 19180
subst 19006 19008 18995 19039 19181
* 19000 625
* 19003 18984
= 19184 19176
= 18984 1
+ 4702 51
+ 1 10073
= 19020 19188
spec 15 4702 2143
spec 19189 51 19190
s 4702
+ 10073 51
= 1 19193
= 19193 1
+ 4702 0
s 19196
+ 10073 0
s 19198
= 19199 193
add0 4702
law 19201
refl 19197
law 19203
subst 19200 19196 4702 19202 19204
addS 4702 0
law 19206
subst 19195 19197 19192 19205 19207
refl 19187
law 19209
subst 19194 19187 19192 19208 19210
= 18984 193
refl 625
law 19213
subst 19212 70 4702 19101 19214
subst 19186 19192 19187 19211 19215
subst 19186 19187 19001 19191 19216
refl 19183
law 19218
subst 19185 625 19001 19217 19219
* 1 18984
= 18997 19221
= 18996 1
+ 7312 51
spec 19054 51 19055
s 7312
+ 7314 51
= 1 19227
= 19227 1
+ 7312 0
s 19230
+ 7314 0
s 19232
= 19233 193
add0 7312
law 19235
refl 19231
law 19237
subst 19234 19230 7312 19236 19238
addS 7312 0
law 19240
subst 19229 19231 19226 19239 19241
refl 19224
law 19243
subst 19228 19224 19226 19242 19244
= 18996 193
refl 630
law 19247
subst 19246 69 7312 7371 19248
subst 19223 19226 19224 19245 19249
subst 19223 19224 19000 19225 19250
refl 631
law 19252
subst 19222 630 19000 19251 19253
subst 18999 19183 19002 19220 19254
subst 18999 19002 18995 19182 19255
subst 18998 631 18995 19256 19253
+ 18994 51
+ 10073 7314
+ 19009 19259
+ 19260 51
= 19261 1
+ 51 18993
+ 18992 19263
+ 19009 231
+ 51 19018
= 19265 19266
* 17 17751
+ 19268 8
+ 19268 1
+ 5 19270
= 19269 19271
all 19272
spec 34 18992 2143
spec 19273 51 19274
spec 19267 18993 19275
+ 18993 51
+ 18992 19277
+ 19259 51
+ 19009 19279
= 19280 19018
= 19279 1
+ 4702 19000
+ 10073 231
= 19284 19035
spec 19027 51 19028
spec 19285 7312 19286
+ 4702 19224
+ 10073 19227
= 19289 19020
refl 19288
law 19291
subst 19290 19224 19000 19225 19292
+ 19259 1
+ 10073 19052
= 19294 19295
+ 10119 5
+ 19297 1
= 19298 19023
all 19299
spec 23 4702 2143
spec 19300 7312 19301
spec 19296 51 19302
subst 19282 19288 19283 19293 19303
subst 19282 19283 19263 19287 19304
refl 19278
law 19306
subst 19281 19277 19263 19305 19307
+ 19260 1
+ 19009 19294
= 19309 19310
+ 19268 5
+ 19312 1
= 19313 19269
all 19314
spec 23 18992 2143
spec 19315 18993 19316
spec 19311 51 19317
subst 19262 19278 19264 19308 19318
subst 19262 19264 18995 19276 19319
s 18994
= 1 19261
+ 18994 0
s 19323
+ 19260 0
s 19325
= 19326 193
add0 18994
law 19328
refl 19324
law 19330
subst 19327 19323 18994 19329 19331
addS 18994 0
law 19333
subst 19262 19324 19321 19332 19334
refl 19258
law 19336
subst 19322 19258 19321 19335 19337
= 18988 193
= 18987 1
* 1 7312
+ 19341 5
+ 1 19342
* 17 19343
* 5 7314
+ 19345 17
+ 5 19346
* 112 19347
= 19348 1
* 17 19342
+ 70 19350
* 112 19346
+ 148 19352
= 19353 1
+ 4702 19350
+ 10073 19352
= 19356 19020
= 19352 1
* 17 19341
+ 19359 69
* 112 19345
+ 19361 572
= 19362 1
+ 18992 69
+ 19009 572
= 19365 19018
refl 19364
law 19367
subst 19366 69 7312 7371 19368
+ 1 572
= 19362 19370
= 19361 1
* 17 7312
* 1 19373
* 5 18377
= 19375 59
= 18377 1
* 7312 17
spec 7380 17 7381
* 69 17
= 18383 7346
refl 19380
law 19382
subst 19381 69 7312 7371 19383
= 1 18383
* 572 1
* 112 70
= 19386 19387
spec 17961 5 17962
spec 19388 17 19389
subst 19385 19380 19373 19390 19383
subst 19377 19380 19378 19384 19391
subst 19377 19378 18991 19379 19392
refl 19374
law 19394
subst 19376 19373 18991 19393 19395
* 4702 7312
spec 19095 7312 19096
* 70 7312
* 148 7314
= 19400 17727
refl 19399
law 19402
subst 19401 70 4702 19101 19403
= 1 19400
spec 7337 7312 19106
subst 19405 19399 19359 19406 19403
subst 19372 19399 19397 19404 19407
subst 19372 19397 19374 19398 19408
subst 19372 19374 18992 19396 19409
refl 19360
law 19411
subst 19371 19359 18992 19410 19412
subst 19363 19364 19007 19369 19413
+ 19345 1
* 112 19415
+ 19361 480
= 19416 19417
spec 17928 19341 17929
spec 19418 5 19419
subst 19358 19360 19007 19414 19420
refl 19355
law 19422
subst 19357 19350 19007 19421 19423
+ 1 19352
= 19353 19425
refl 19351
law 19427
subst 19426 70 4702 19101 19428
subst 19354 19355 19013 19424 19429
spec 17928 1 17929
spec 11266 19342 19431
subst 19349 19351 19013 19430 19432
subst 19349 19013 18994 19030 19433
= 18987 480
= 18986 1
+ 19342 1
+ 19346 5
= 19438 1
+ 19341 13
+ 19345 8
+ 5 19415
= 19441 19442
* 17 17748
+ 19444 8
+ 19444 1
+ 5 19446
= 19445 19447
all 19448
spec 34 19341 2143
spec 19449 1 19450
spec 19443 5 19451
+ 19341 8
+ 19345 18
= 19454 19415
refl 19453
law 19456
subst 19455 8 13 17332 19457
+ 19346 1
+ 19345 25
= 19459 19460
+ 19444 5
+ 19462 1
= 19463 19445
all 19464
spec 23 19341 2143
spec 19465 5 19466
spec 19461 1 19467
subst 19439 19453 19440 19458 19468
subst 19439 19440 19343 19452 19469
= 18986 13
= 18985 1
* 5 19001
* 17 19004
= 19474 1
+ 5 19341
spec 16522 19341 16523
* 5 4702
+ 7223 19478
* 17 10073
+ 17148 19480
= 19481 1
+ 5 19478
+ 17 19480
= 19484 25
= 19480 1
* 64 17
spec 10807 17 10808
* 59 17
* 69 112
= 19490 7346
refl 19489
law 19492
subst 19491 59 64 4705 19493
= 1 19490
spec 84 17 10854
subst 19495 19489 19478 19496 19493
subst 19486 19489 19487 19494 19497
subst 19486 19487 19341 19488 19498
refl 19483
law 19500
subst 19485 19478 19341 19499 19501
+ 1 19480
= 19481 19503
refl 19479
law 19505
subst 19504 7223 5 17166 19506
subst 19482 19483 19476 19502 19507
spec 17173 4702 17174
subst 19475 19479 19476 19508 19509
subst 19475 19476 19342 19477 19510
= 18985 70
refl 626
law 19513
subst 19512 625 19001 19217 19514
subst 19472 19473 19342 19511 19515
refl 627
law 19517
subst 19471 626 19342 19516 19518
subst 19436 19437 19343 19470 19519
refl 628
law 19521
subst 19435 627 19343 19520 19522
subst 19340 19344 18994 19434 19523
refl 629
law 19525
subst 19339 628 18994 19524 19526
subst 18989 19321 19258 19338 19527
subst 18989 19258 18995 19320 19528
subst 18989 18995 631 19257 19529
gen 19530
gen 19531
gen 19532
mp 635 18983 19533
intro 19534
* 13946 5
* 14546 1
s 19537
= 19536 19538
imp 19539 89
all 19540
imp 19541 89
imp 19542 89
all 19543
imp 19544 89
= 58 241
imp 19546 89
all 19547
spec 15301 193 2143
spec 466 1 2143
mp 466 19549 19550
imp 853 186
imp 2190 19552
spec 18649 17 18650
spec 19553 112 19554
+ 193 5
= 19556 17
spec 644 5 2143
+ 6 17
= 19559 1
+ 51 13
+ 168 5
= 1 19562
= 19562 1
+ 51 17
+ 19565 5
= 19566 1
+ 51 18
= 19568 231
refl 9144
law 19570
subst 19569 8 13 17332 19571
+ 19565 1
+ 51 25
= 19573 19574
spec 9146 5 9147
spec 19575 1 19576
subst 19567 9144 19561 19572 19577
= 19562 13
= 168 1
+ 5 51
spec 16522 51 16523
+ 17 51
= 1 19583
= 19583 1
s 6961
s 6963
= 19587 193
refl 19586
law 19589
subst 19588 6961 5 7218 19590
addS 5 0
law 19592
subst 19585 19586 6 19591 19593
refl 19581
law 19595
subst 19584 19581 6 19594 19596
subst 19580 19581 9142 19582 19597
refl 7
law 19599
subst 19579 6 9142 19598 19600
subst 19564 9143 19561 19578 19601
subst 19563 7 19561 19602 19600
+ 231 5
spec 9146 1 9147
spec 9145 5 19605
= 19559 42
= 6 1
+ 1 51
spec 15 1 2143
spec 14 51 19610
= 1 19581
= 19581 1
+ 1 0
s 19614
= 19586 193
add0 1
law 19617
refl 19615
law 19619
subst 19616 19614 1 19618 19620
addS 1 0
law 19622
subst 19613 19615 193 19621 19623
refl 19609
law 19625
subst 19612 19609 193 19624 19626
subst 19608 19609 231 19611 19627
refl 19556
law 19629
subst 19607 193 231 19628 19630
subst 19560 19604 19561 19606 19631
subst 19560 19561 7 19603 19632
subst 19560 7 17 2143 19633
mp 19557 19558 19634
intro 19635
mp 646 19555 19636
mp 1770 19637 2143
mp 6724 19551 19638
* 15439 5
s 18906
= 19640 19641
imp 19642 89
all 19643
imp 19644 89
imp 19645 89
all 19646
imp 19647 89
* 13946 1
* 13945 13945
* 13945 19650
s 19651
= 19649 19652
imp 19653 89
all 19654
= 231 13945
imp 19656 89
all 19657
imp 19658 89
spec 570 603 2143
spec 8163 241 8164
mp 8153 19661 8166
mp 2535 19662 2143
mp 19659 19660 19663
* 303 305
s 19665
* 19666 5
s 18891
= 19667 19668
imp 19669 89
all 19670
imp 19671 89
imp 19672 89
all 19673
imp 19674 89
* 342 17
* 342 15438
* 19676 19677
+ 19678 5
* 15439 19679
= 19680 19641
imp 19681 89
all 19682
imp 19683 89
* 380 13945
* 12192 19685
+ 19686 1
spec 19673 19687 2143
* 13946 19687
* 14546 19686
s 19690
= 19689 19691
spec 19682 19686 2143
= 19680 1
* 13946 19686
+ 19695 19649
* 15439 19678
+ 19697 19640
= 19698 1
+ 19695 19652
* 15438 15438
* 15438 19701
s 19702
+ 19697 19703
= 19704 1
* 735 19686
s 19706
+ 19695 19707
* 14484 19678
s 19709
+ 19697 19710
= 19711 1
+ 13946 735
* 19713 19686
s 19714
+ 15439 14484
* 19716 19678
s 19717
* 1 19678
s 19719
= 19718 19720
= 1 14575
= 14575 1
+ 380 168
* 19724 382
s 19725
+ 342 380
* 19727 344
s 19728
= 19729 1
+ 13945 735
s 19731
= 1 19716
+ 15439 1
+ 15438 1
s 19735
= 19734 19736
spec 11 13945 2143
spec 19737 735 19738
refl 19713
law 19740
subst 19733 19713 19732 19739 19741
= 19729 193
* 19727 1
+ 789 529
= 19744 19745
+ 303 5
* 19747 1
+ 8295 59
= 19748 19749
all 19750
spec 80 380 2143
spec 19751 168 19752
spec 19746 382 19753
refl 19726
law 19755
subst 19743 19725 19731 19754 19756
subst 19730 19732 19713 19742 19757
s 7962
= 14575 19759
s 1455
= 1 19727
addS 380 17
law 19763
refl 19724
law 19765
subst 19762 19724 19761 19764 19766
= 303 193
+ 342 112
= 1 19769
refl 1455
law 19771
subst 19770 1455 127 2143 19772
refl 342
law 19774
subst 19768 127 1455 19773 19775
subst 17302 19761 19724 19767 19776
refl 14546
law 19778
subst 19760 342 19724 19777 19779
subst 19723 19726 19713 19758 19780
subst 19722 14546 19713 19781 19779
refl 19715
law 19783
subst 19721 19713 14546 19782 19784
+ 19695 19706
s 19786
+ 19697 19709
s 19788
= 19789 193
= 1 19717
* 19716 1
* 15439 1
* 14484 1
+ 19793 19794
= 19792 19795
+ 19666 5
* 19797 1
* 19666 1
+ 19799 59
= 19798 19800
all 19801
spec 80 13946 2143
spec 19802 735 19803
spec 19796 19686 19804
refl 19714
law 19806
subst 19791 19714 19786 19805 19807
refl 19787
law 19809
subst 19790 19786 19714 19808 19810
addS 19695 19706
law 19812
subst 19712 19787 19715 19811 19813
subst 19712 19715 19691 19785 19814
+ 19697 193
= 19704 19816
= 1 19709
= 19709 1
* 168 12192
* 382 19685
* 19820 19821
* 344 19677
* 1 19823
= 19824 19702
* 380 19676
= 1 19826
= 19826 1
* 380 280
* 342 13710
= 19830 789
refl 19829
law 19832
subst 19831 280 382 2143 19833
+ 19345 10073
+ 7312 19835
+ 5 19836
= 1 19830
= 19830 1
+ 5 7312
* 2905 19840
* 17281 17731
= 19842 1
+ 19840 19835
+ 17731 1
+ 17 19052
= 19845 19846
spec 17054 7312 17055
spec 19847 19835 19848
* 51 19840
* 112 19840
+ 19850 19851
* 51 17731
* 127 17731
+ 19853 19854
= 19855 1
+ 19840 19851
+ 17731 19854
= 19858 19845
= 19854 1
+ 10073 19345
+ 1 10119
= 19024 19862
spec 15 10073 2143
spec 19863 19345 19864
* 112 7312
+ 148 19866
* 127 7314
+ 146 19868
= 19869 1
+ 10073 19866
+ 10119 19868
= 19872 19024
= 19868 1
* 5 572
* 17 11922
= 19876 70
refl 19875
law 19878
subst 19877 572 7314 18084 19879
* 10073 17
* 10119 1
* 17 10586
= 19882 19883
spec 7338 112 7339
spec 19884 17 19885
* 148 17
* 146 112
= 19888 7346
refl 19887
law 19890
subst 19889 148 10073 18416 19891
= 1 19888
* 146 1
* 127 70
= 19894 19895
spec 10571 5 10572
spec 19896 17 19897
subst 19893 19887 19866 19898 19891
subst 19874 19887 19881 19892 19899
subst 19874 19881 19875 19886 19900
subst 19874 19875 19345 19880 19901
refl 19871
law 19903
subst 19873 19866 19345 19902 19904
+ 1 19868
= 19869 19906
refl 19867
law 19908
subst 19907 148 10073 18416 19909
subst 19870 19871 19861 19905 19910
* 127 25
+ 146 10586
= 19912 19913
* 241 8
+ 7342 10623
= 19915 19916
all 19917
spec 74 112 2143
spec 19918 5 19919
spec 19914 7312 19920
subst 19860 19867 19861 19911 19921
subst 19860 19861 19835 19865 19922
refl 19857
law 19924
subst 19859 19851 19835 19923 19925
+ 1 19854
= 19855 19927
= 19853 1
* 51 7312
+ 245 19930
+ 9444 18461
= 19932 1
+ 5 19930
+ 17 18461
= 19935 25
spec 56 7312 2143
refl 19934
law 19938
subst 19936 19930 7312 19937 19939
+ 1 18461
= 19932 19941
refl 19931
law 19943
subst 19942 245 5 10904 19944
subst 19933 19934 19840 19940 19945
spec 18481 7312 18482
subst 19929 19931 19840 19946 19947
refl 19852
law 19949
subst 19928 19850 19840 19948 19950
subst 19856 19857 19844 19926 19951
spec 18576 19840 18577
subst 19843 19852 19844 19952 19953
subst 19843 19844 19837 19849 19954
* 2905 280
* 17281 13710
= 19957 18574
= 13710 1
* 19565 5
* 2905 17
= 19961 1
+ 245 69
+ 9444 572
= 19964 1
+ 5 69
+ 17 572
= 19967 25
refl 19966
law 19969
subst 19968 69 7312 7371 19970
= 19964 19370
refl 19963
law 19973
subst 19972 245 5 10904 19974
subst 19965 19966 19840 19971 19975
= 18555 18558
spec 9508 17 9509
spec 19977 5 19978
subst 19962 19963 19840 19976 19979
= 13710 4702
= 380 1
spec 14987 51 14988
= 1 2908
= 2908 1
= 2917 193
add0 17
law 19987
refl 19587
law 19989
subst 19986 6963 17 19988 19990
addS 17 0
law 19992
subst 19985 19587 168 19991 19993
refl 19583
law 19995
subst 19984 19583 168 19994 19996
subst 19982 19583 19565 19983 19997
refl 280
law 19999
subst 19981 168 19565 19998 20000
subst 19959 19960 19840 19980 20001
refl 19956
law 20003
subst 19958 280 19840 20002 20004
* 1 13710
= 19830 20006
subst 20007 380 2905 2940 19833
subst 19839 19956 19841 20005 20008
subst 19839 19841 19837 19955 20009
subst 19838 19829 19837 20010 19833
+ 5 10073
* 19565 20012
+ 17 10119
* 2905 20014
= 20015 1
+ 7312 19345
+ 20012 20017
+ 7314 19444
+ 20014 20019
= 20020 1
+ 10073 20017
+ 5 20022
+ 10119 20019
+ 17 20024
= 20025 25
= 20024 1
+ 7312 19861
+ 10119 19444
+ 7314 20029
= 20030 19052
refl 20028
law 20032
subst 20031 19861 19835 19865 20033
+ 10119 19052
+ 7314 19024
= 20035 20036
+ 10075 8
+ 10075 1
+ 5 20039
= 20038 20040
all 20041
spec 34 10073 2143
spec 20042 7312 20043
spec 20037 19345 20044
subst 20027 20028 19836 20034 20045
refl 20023
law 20047
subst 20026 20022 19836 20046 20048
+ 20014 1
+ 17 19024
= 20050 20051
spec 17054 10073 17055
spec 20052 20017 20053
subst 20021 20023 19837 20049 20054
* 51 20012
* 17 20012
+ 20056 20057
* 51 20014
* 112 20014
+ 20059 20060
= 20061 1
+ 20012 20057
+ 20014 20060
= 20064 20050
= 20060 1
+ 69 19480
* 112 10119
+ 572 20068
= 20069 1
+ 7312 19480
+ 7314 20068
= 20072 19052
= 20068 1
* 7312 112
spec 7380 112 7381
* 572 127
= 20077 10664
refl 19490
law 20079
subst 20078 69 7312 7371 20080
= 1 20077
spec 19388 112 19389
subst 20082 19490 19480 20083 20080
subst 20074 19490 20075 20081 20084
subst 20074 20075 19345 20076 20085
refl 20071
law 20087
subst 20073 19480 19345 20086 20088
+ 1 20068
= 20069 20090
refl 20067
law 20092
subst 20091 69 7312 7371 20093
subst 20070 20071 20017 20089 20094
* 112 25
+ 572 480
= 20096 20097
spec 17928 5 17929
spec 20098 10073 20099
subst 20066 20067 20017 20095 20100
refl 20063
law 20102
subst 20065 20057 20017 20101 20103
+ 1 20060
= 20061 20105
= 20059 1
+ 245 19149
* 51 10119
+ 9444 20109
= 20110 1
+ 5 19149
+ 17 20109
= 20113 25
spec 56 10073 2143
refl 20112
law 20116
subst 20114 19149 10073 20115 20117
+ 1 20109
= 20110 20119
refl 20108
law 20121
subst 20120 245 5 10904 20122
subst 20111 20112 20012 20118 20123
spec 18481 10073 18482
subst 20107 20108 20012 20124 20125
refl 20058
law 20127
subst 20106 20056 20012 20126 20128
subst 20062 20063 20018 20104 20129
spec 19977 20012 19978
subst 20016 20058 20018 20130 20131
subst 20016 20018 19837 20055 20132
* 19565 12192
* 2905 19676
= 20135 18555
= 19676 1
* 2905 5
* 17281 17
= 20139 1
+ 245 148
+ 9444 146
= 20142 1
+ 5 148
+ 17 146
= 20145 25
refl 20144
law 20147
subst 20146 148 10073 18416 20148
+ 1 146
= 20142 20150
refl 20141
law 20152
subst 20151 245 5 10904 20153
subst 20143 20144 20012 20149 20154
spec 18576 5 18577
subst 20140 20141 20012 20155 20156
= 19676 4702
refl 12192
law 20159
subst 20158 380 2905 2940 20160
subst 20137 20138 20012 20157 20161
refl 20134
law 20163
subst 20136 12192 20012 20162 20164
* 1 19676
= 19826 20166
refl 19820
law 20168
subst 20167 168 19565 19998 20169
subst 19828 20134 20013 20165 20170
subst 19828 20013 19837 20133 20171
subst 19828 19837 19829 20011 20172
subst 19828 19829 13945 19834 20173
subst 19827 19820 13945 20174 20169
* 15438 1
= 20176 19702
= 1 19823
= 19823 1
* 382 380
* 20180 13945
* 344 342
* 20182 15438
* 1 15438
= 20183 20184
spec 7976 380 7977
refl 20181
law 20187
subst 20185 20180 13945 20186 20188
= 1 20183
* 20182 1
* 344 789
= 20191 20192
spec 8007 380 8008
spec 20193 13945 20194
subst 20190 20181 19821 20195 20188
subst 20179 20181 19650 20189 20196
refl 19821
law 20198
subst 20178 19821 19650 20197 20199
refl 19651
law 20201
subst 20177 19650 19821 20200 20202
subst 19825 13945 19820 20175 20203
* 19676 1
* 14484 20205
* 19826 7295
= 20206 20207
* 14530 59
* 786 11119
= 20209 20210
all 20211
* 9419 59
* 1376 70
= 20213 20214
all 20215
all 20216
spec 578 168 2143
spec 20217 382 20218
spec 20212 12192 20219
spec 20208 19685 20220
subst 19819 19822 19651 20204 20221
refl 19706
law 20223
subst 19818 19706 19651 20222 20224
refl 19700
law 20226
subst 19817 19651 19706 20225 20227
subst 19705 19708 19691 19815 20228
+ 19697 1
= 19698 20230
refl 19696
law 20232
subst 20231 19649 19652 2143 20233
subst 19699 19700 19691 20229 20234
+ 19678 1
* 15439 20236
+ 19697 19793
= 20237 20238
* 19666 8
+ 19667 19799
= 20240 20241
all 20242
spec 74 13946 2143
spec 20243 19686 20244
spec 20239 1 20245
subst 19694 19696 19691 20235 20246
mp 19692 19693 20247
intro 20248
mp 19684 19688 20249
intro 20250
mp 19675 2143 20251
intro 20252
gen 20253
mp 19655 19664 20254
intro 20255
dne 20256
mp 19648 2143 20257
intro 20258
gen 20259
mp 19548 19639 20260
intro 20261
dne 20262
mp 19545 2143 20263
intro 20264
gen 20265
mp 601 2143 20266
intro 20267
dne 20268
intro 20269
intro 20270
intro 20271
intro 20272
gen 20273
gen 20274
gen 20275
gen 20276
mp 624 19535 20277
intro 20278
* 11922 69
= 20280 1
* 112 83
* 112 69
* 127 20283
= 20284 1
* 112 10806
* 146 148
= 1 20287
spec 19896 70 19897
refl 574
law 20290
subst 20288 574 20286 20289 20291
= 20284 10586
= 20283 1
* 17 148
= 1 20295
= 20295 1
= 20295 70
refl 10806
law 20299
subst 20298 70 4702 19101 20300
subst 20297 19478 19341 19499 20301
subst 20296 10806 19341 20302 20300
* 17 64
= 19866 1
* 1 69
= 19875 59
refl 20306
law 20308
subst 20307 69 7312 7371 20309
* 4702 5
spec 19095 5 19096
* 70 5
= 19887 4702
refl 20313
law 20315
subst 20314 70 4702 19101 20316
= 1 19887
spec 7337 5 19106
subst 20318 20313 20304 20319 20316
subst 20305 20313 20311 20317 20320
subst 20305 20311 20306 20312 20321
subst 20305 20306 19341 20310 20322
= 20283 480
refl 83
law 20325
subst 20324 59 64 4705 20326
subst 20294 20304 19341 20323 20327
subst 20294 19341 10806 20303 20328
refl 20282
law 20330
subst 20293 83 10806 20329 20331
subst 20285 20286 574 20292 20332
spec 18392 59 18393
subst 20281 20282 574 20333 20334
gen 20335
gen 20336
gen 20337
gen 20338
mp 579 20279 20339
intro 20340
spec 236 1 2143
mp 235 20342 2143
* 17 18990
s 20344
= 1403 20345
imp 20346 89
all 20347
imp 20348 89
s 59
* 6 20350
= 20351 565
spec 20347 20350 2143
s 64
* 193 20354
* 1 1
* 1 20356
s 20357
= 20355 20358
subst 6495 5 193 2143 6753
* 6 5
s 20361
* 14172 20362
= 20363 1
+ 20356 20357
+ 20356 20365
+ 20356 20366
+ 1 20367
+ 1 20368
+ 1 20369
+ 51 20370
+ 51 20371
* 193 193
* 193 20373
s 20374
* 6 6
* 6 20376
s 20377
= 1 20378
= 20378 1
+ 20371 51
+ 563 564
+ 563 20382
+ 563 20383
+ 5 20384
+ 5 20385
+ 5 20386
+ 51 20387
+ 20388 51
= 20389 1
+ 20370 51
+ 51 20391
+ 20387 51
+ 51 20393
= 20394 231
= 20393 1
+ 51 20369
+ 1 20397
spec 18511 20369 18513
+ 20369 51
+ 1 20400
+ 20386 51
+ 5 20402
= 20403 8
= 20402 1
+ 51 20368
+ 1 20406
spec 18511 20368 18513
+ 20368 51
+ 1 20409
+ 20385 51
+ 5 20411
= 20412 8
= 20411 1
+ 51 20367
+ 1 20415
spec 18511 20367 18513
+ 20367 51
+ 1 20418
+ 20384 51
+ 5 20420
= 20421 8
= 20420 1
+ 51 20366
+ 20356 20424
+ 563 231
+ 563 1
+ 51 20427
= 20426 20428
+ 18990 8
+ 18990 1
+ 5 20431
= 20430 20432
all 20433
spec 34 20356 2143
spec 20434 51 20435
spec 20429 20366 20436
+ 20366 51
+ 20356 20438
+ 20383 51
+ 563 20440
= 20441 20427
= 20440 1
+ 51 20365
+ 20356 20444
spec 20429 20365 20436
+ 20365 51
+ 20356 20447
+ 20382 51
+ 563 20449
= 20450 20427
= 20449 1
+ 51 20357
+ 20356 20453
spec 20429 20357 20436
+ 20357 51
+ 20356 20456
+ 564 51
+ 563 20458
= 20459 20427
+ 564 1
+ 1 564
= 20461 20462
spec 15 20357 2143
spec 20463 51 20464
refl 20457
law 20466
subst 20460 20456 20453 20465 20467
+ 20382 1
+ 563 20461
= 20469 20470
+ 18990 5
+ 20472 1
= 20473 20430
all 20474
spec 23 20356 2143
spec 20475 20357 20476
spec 20471 51 20477
subst 20452 20457 20454 20468 20478
subst 20452 20454 20444 20455 20479
refl 20448
law 20481
subst 20451 20447 20444 20480 20482
+ 20383 1
+ 563 20469
= 20484 20485
spec 20475 20365 20476
spec 20486 51 20487
subst 20443 20448 20445 20483 20488
subst 20443 20445 20424 20446 20489
refl 20439
law 20491
subst 20442 20438 20424 20490 20492
+ 20384 1
+ 563 20484
= 20494 20495
spec 20475 20366 20476
spec 20496 51 20497
subst 20423 20439 20425 20493 20498
subst 20423 20425 20415 20437 20499
refl 20419
law 20501
subst 20422 20418 20415 20500 20502
+ 20385 1
+ 5 20494
= 20504 20505
spec 22 20367 17095
spec 20506 51 20507
subst 20414 20419 20416 20503 20508
subst 20414 20416 20406 20417 20509
refl 20410
law 20511
subst 20413 20409 20406 20510 20512
+ 20386 1
+ 5 20504
= 20514 20515
spec 22 20368 17095
spec 20516 51 20517
subst 20405 20410 20407 20513 20518
subst 20405 20407 20397 20408 20519
refl 20401
law 20521
subst 20404 20400 20397 20520 20522
+ 20387 1
+ 5 20514
= 20524 20525
spec 22 20369 17095
spec 20526 51 20527
subst 20396 20401 20398 20523 20528
subst 20396 20398 20371 20399 20529
refl 20392
law 20531
subst 20395 20391 20371 20530 20532
+ 20388 1
+ 51 20524
= 20534 20535
spec 9146 20370 9147
spec 20536 51 20537
subst 20390 20392 20372 20533 20538
s 20371
= 1 20389
+ 20371 0
s 20542
+ 20388 0
s 20544
= 20545 193
add0 20371
law 20547
refl 20543
law 20549
subst 20546 20542 20371 20548 20550
addS 20371 0
law 20552
subst 20390 20543 20540 20551 20553
refl 20381
law 20555
subst 20541 20381 20540 20554 20556
= 20378 193
= 20377 1
+ 1 20356
+ 1 20560
+ 51 20561
* 231 20562
+ 5 563
+ 5 20564
+ 51 20565
* 9142 20566
= 20567 1
+ 1 20366
+ 20562 20569
+ 5 20383
+ 20566 20571
= 20572 1
+ 20561 20569
+ 51 20574
+ 20565 20571
+ 51 20576
= 20577 231
= 20576 1
+ 20560 20569
+ 1 20580
+ 20564 20571
+ 5 20582
= 20583 8
= 20582 1
+ 20356 20569
+ 1 20586
+ 563 20571
+ 5 20588
= 20589 8
+ 563 8
+ 5 20427
= 20591 20592
spec 20434 1 20435
spec 20593 20366 20594
refl 20587
law 20596
subst 20590 20586 20368 20595 20597
+ 20564 1
= 20599 20592
spec 22 20356 17095
spec 20600 20569 20601
subst 20585 20587 20369 20598 20602
refl 20581
law 20604
subst 20584 20580 20369 20603 20605
+ 20565 1
+ 5 20599
= 20607 20608
spec 22 20560 17095
spec 20609 20569 20610
subst 20579 20581 20370 20606 20611
refl 20575
law 20613
subst 20578 20574 20370 20612 20614
+ 20566 1
+ 51 20607
= 20616 20617
spec 9146 20561 9147
spec 20618 20569 20619
subst 20573 20575 20371 20615 20620
* 51 20562
* 1 20562
+ 20622 20623
* 51 20566
* 5 20566
+ 20625 20626
= 20627 1
+ 20562 20623
+ 20566 20626
= 20630 20616
= 20626 1
* 1 20561
+ 52 20633
* 5 20565
+ 7223 20635
= 20636 1
+ 1 20633
+ 5 20635
= 20639 8
= 20635 1
* 1 20560
+ 20356 20642
* 5 20564
+ 563 20644
= 20645 20427
* 5 8
+ 563 59
= 20647 20648
spec 73 1 17194
spec 20649 20356 20650
refl 20643
law 20652
subst 20646 20642 20365 20651 20653
spec 20649 20560 20650
subst 20641 20643 20366 20654 20655
refl 20638
law 20657
subst 20640 20633 20366 20656 20658
+ 1 20635
= 20636 20660
refl 20634
law 20662
subst 20661 52 1 7226 20663
subst 20637 20638 20569 20659 20664
spec 17208 20561 17209
subst 20632 20634 20569 20665 20666
refl 20629
law 20668
subst 20631 20623 20569 20667 20669
+ 1 20626
= 20627 20671
= 20625 1
* 51 20561
+ 19146 20674
* 51 20565
+ 19146 20676
= 20677 1
+ 51 20674
+ 51 20676
= 20680 231
= 20676 1
* 51 20560
+ 55 20683
* 51 20564
+ 245 20685
= 20686 1
+ 1 20683
+ 5 20685
= 20689 8
= 20685 1
* 51 20356
+ 55 20692
* 51 563
+ 245 20694
= 20695 1
+ 1 20692
+ 5 20694
= 20698 8
spec 56 20356 2143
refl 20697
law 20701
subst 20699 20692 20356 20700 20702
+ 1 20694
= 20695 20704
refl 20693
law 20706
subst 20705 55 1 11285 20707
subst 20696 20697 20560 20703 20708
spec 10741 1 10742
spec 10740 20356 20710
subst 20691 20693 20560 20709 20711
refl 20688
law 20713
subst 20690 20683 20560 20712 20714
+ 1 20685
= 20686 20716
refl 20684
law 20718
subst 20717 55 1 11285 20719
subst 20687 20688 20561 20715 20720
spec 10740 20560 20710
subst 20682 20684 20561 20721 20722
refl 20679
law 20724
subst 20681 20674 20561 20723 20725
+ 1 20676
= 20677 20727
refl 20675
law 20729
subst 20728 19146 51 19161 20730
subst 20678 20679 20562 20726 20731
spec 19168 20561 19169
subst 20673 20675 20562 20732 20733
refl 20624
law 20735
subst 20672 20622 20562 20734 20736
subst 20628 20629 20570 20670 20737
spec 9508 1 9509
spec 9507 20562 20739
subst 20568 20624 20570 20738 20740
subst 20568 20570 20371 20621 20741
* 231 20373
* 9142 20376
= 20744 9505
= 20376 1
* 231 231
* 9142 9142
= 20748 1
+ 231 20560
spec 9145 20560 19605
* 1 231
+ 19166 20752
* 51 9142
* 5 9142
+ 20754 20755
= 20756 1
+ 231 20752
+ 9142 20755
= 20759 9143
= 20755 1
+ 52 20356
+ 7223 563
+ 1 563
= 20763 20764
refl 20762
law 20766
subst 20765 52 1 7226 20767
spec 17208 1 17209
subst 20761 20762 20560 20768 20769
refl 20758
law 20771
subst 20760 20752 20560 20770 20772
+ 1 20755
= 20756 20774
= 20754 1
+ 19146 245
= 20777 1
+ 51 55
+ 51 245
= 20780 231
refl 20779
law 20782
subst 20781 55 1 11285 20783
+ 1 245
= 20777 20785
refl 19167
law 20787
subst 20786 19146 51 19161 20788
subst 20778 20779 231 20784 20789
spec 19168 1 19169
subst 20776 19167 231 20790 20791
refl 20753
law 20793
subst 20775 19166 231 20792 20794
subst 20757 20758 20750 20773 20795
spec 9507 231 20739
subst 20749 20753 20750 20796 20797
subst 20749 20750 20562 20751 20798
* 231 193
* 9142 6
= 20801 9505
refl 20800
law 20803
subst 20802 193 231 19628 20804
* 1 6
= 20376 20806
refl 20373
law 20808
subst 20807 193 231 19628 20809
subst 20746 20800 20747 20805 20810
subst 20746 20747 20562 20799 20811
refl 20743
law 20813
subst 20745 20373 20562 20812 20814
* 1 20376
= 20377 20816
refl 20374
law 20818
subst 20817 193 231 19628 20819
subst 20559 20743 20563 20815 20820
subst 20559 20563 20371 20742 20821
refl 20375
law 20823
subst 20558 20374 20371 20822 20824
subst 20380 20540 20381 20557 20825
subst 20380 20381 20372 20539 20826
subst 20379 20375 20372 20827 20824
+ 51 231
+ 51 20560
* 20829 20830
+ 51 9142
+ 51 20564
* 20832 20833
= 20834 1
+ 1 20569
+ 51 20836
+ 20830 20837
+ 5 20571
+ 51 20839
+ 20833 20840
= 20841 1
+ 20560 20837
+ 51 20843
+ 20564 20840
+ 51 20845
= 20846 231
= 20845 1
+ 20356 20837
+ 1 20849
+ 563 20840
+ 5 20851
= 20852 8
= 20851 1
+ 20356 20836
+ 51 20855
+ 563 20839
+ 51 20857
= 20858 231
= 20857 1
spec 20593 20569 20594
subst 20860 20587 20369 20598 20861
refl 20856
law 20863
subst 20859 20855 20369 20862 20864
spec 20429 20836 20436
subst 20854 20856 20397 20865 20866
refl 20850
law 20868
subst 20853 20849 20397 20867 20869
spec 20600 20837 20601
subst 20848 20850 20398 20870 20871
subst 20848 20398 20371 20399 20872
refl 20844
law 20874
subst 20847 20843 20371 20873 20875
+ 20833 1
+ 51 20599
= 20877 20878
spec 9146 20560 9147
spec 20879 20837 20880
subst 20842 20844 20372 20876 20881
* 51 20830
* 231 20830
+ 20883 20884
* 51 20833
* 9142 20833
+ 20886 20887
= 20888 1
+ 20830 20884
+ 20833 20887
= 20891 20877
= 20887 1
+ 1 20365
+ 20830 20894
+ 5 20382
+ 20833 20896
= 20897 1
+ 20560 20894
+ 51 20899
+ 20564 20896
+ 51 20901
= 20902 231
= 20901 1
+ 20356 20894
+ 1 20905
+ 563 20896
+ 5 20907
= 20908 8
spec 20593 20365 20594
refl 20906
law 20911
subst 20909 20905 20569 20910 20912
spec 20600 20894 20601
subst 20904 20906 20836 20913 20914
refl 20900
law 20916
subst 20903 20899 20836 20915 20917
spec 20879 20894 20880
subst 20898 20900 20837 20918 20919
* 1 20830
+ 20883 20921
* 5 20833
+ 20886 20923
= 20924 1
+ 20830 20921
+ 20833 20923
= 20927 20877
= 20923 1
+ 52 20642
+ 7223 20644
= 20931 1
+ 1 20642
+ 5 20644
= 20934 8
refl 20933
law 20936
subst 20935 20642 20365 20651 20937
+ 1 20644
= 20931 20939
refl 20930
law 20941
subst 20940 52 1 7226 20942
subst 20932 20933 20894 20938 20943
spec 17208 20560 17209
subst 20929 20930 20894 20944 20945
refl 20926
law 20947
subst 20928 20921 20894 20946 20948
+ 1 20923
= 20924 20950
= 20886 1
+ 19146 20683
+ 19146 20685
= 20954 1
+ 51 20683
+ 51 20685
= 20957 231
refl 20956
law 20959
subst 20958 20683 20560 20712 20960
= 20954 20716
refl 20953
law 20963
subst 20962 19146 51 19161 20964
subst 20955 20956 20830 20961 20965
spec 19168 20560 19169
subst 20952 20953 20830 20966 20967
refl 20922
law 20969
subst 20951 20883 20830 20968 20970
subst 20925 20926 20895 20949 20971
spec 9507 20830 20739
subst 20893 20922 20895 20972 20973
subst 20893 20895 20837 20920 20974
refl 20890
law 20976
subst 20892 20884 20837 20975 20977
+ 1 20887
= 20888 20979
refl 20885
law 20981
subst 20980 20883 20830 20968 20982
subst 20889 20890 20838 20978 20983
* 20832 1
+ 55 9505
= 20985 20986
spec 9508 231 9509
spec 20987 20830 20988
subst 20835 20885 20838 20984 20989
subst 20835 20838 20372 20882 20990
* 193 1
s 20992
* 20829 20993
* 20832 20362
= 20995 20985
= 20362 1
+ 20560 51
+ 20564 51
= 20999 1
+ 51 20356
+ 1 21001
spec 18511 20356 18513
+ 20356 51
+ 1 21004
+ 563 51
+ 5 21006
= 21007 8
= 20427 20764
spec 15 20356 2143
spec 21009 51 21010
refl 21005
law 21012
subst 21008 21004 21001 21011 21013
spec 20600 51 20601
subst 21000 21005 21002 21014 21015
subst 21000 21002 20830 21003 21016
s 20560
= 1 20999
+ 20560 0
s 21020
+ 20564 0
s 21022
= 21023 193
add0 20560
law 21025
refl 21021
law 21027
subst 21024 21020 20560 21026 21028
addS 20560 0
law 21030
subst 21000 21021 21018 21029 21031
refl 20998
law 21033
subst 21019 20998 21018 21032 21034
= 20362 193
= 20361 1
* 231 1
* 9142 5
= 21039 1
+ 55 20356
+ 245 563
= 21042 20764
refl 21041
law 21044
subst 21043 55 1 11285 21045
spec 9507 1 20739
subst 21040 21041 20560 21046 21047
= 20361 64
refl 20992
law 21050
subst 21049 193 231 19628 21051
subst 21037 21038 20560 21048 21052
refl 20993
law 21054
subst 21036 20992 20560 21053 21055
subst 20997 21018 20998 21035 21056
subst 20997 20998 20830 21017 21057
refl 20994
law 21059
subst 20996 20993 20830 21058 21060
* 1 20362
= 20363 21062
s 193
= 14172 1
+ 231 51
+ 9142 51
= 21067 1
+ 51 19609
+ 51 19581
= 21070 231
refl 21069
law 21072
subst 21071 19609 231 19611 21073
spec 9145 51 19605
subst 21068 21069 20829 21074 21075
s 231
= 1 21067
+ 231 0
s 21079
+ 9142 0
s 21081
= 21082 193
add0 231
law 21084
refl 21080
law 21086
subst 21083 21079 231 21085 21087
addS 231 0
law 21089
subst 21068 21080 21077 21088 21090
refl 21066
law 21092
subst 21078 21066 21077 21091 21093
= 14172 193
refl 21064
law 21096
subst 21095 193 231 19628 21097
subst 21065 21077 21066 21094 21098
subst 21065 21066 20829 21076 21099
* 21064 20993
refl 21101
law 21102
subst 21063 21064 20829 21100 21103
subst 20364 20994 20831 21061 21104
subst 20364 20831 20372 20991 21105
subst 20364 20372 20375 20828 21106
subst 20359 193 5 20360 21107
mp 20352 20353 21108
intro 21109
mp 20349 2143 21110
intro 21111
gen 21112
mp 196 20343 21113
intro 21114
dne 21115
intro 21116
gen 21117
mp 571 20341 21118
intro 21119
imp 551 89
all 21121
= 15816 17
imp 21123 89
all 21124
imp 21125 89
imp 21126 89
imp 834 21127
imp 21128 89
imp 21129 89
all 21130
imp 21131 89
* 193 5
spec 541 21133 2143
spec 21132 17 21134
imp 842 89
all 21136
imp 21137 89
spec 21136 1 2143
imp 15823 842
* 604 1
+ 21141 5
= 21142 382
imp 21143 89
all 21144
imp 21145 89
imp 21146 89
imp 13675 21147
imp 21148 89
imp 21149 13684
all 21150
= 544 344
imp 21152 89
all 21153
imp 21154 89
imp 21155 89
imp 270 21156
imp 21157 89
= 344 272
imp 21159 89
all 21160
imp 21161 89
imp 21162 89
imp 270 21163
imp 21164 89
imp 21158 21165
all 21166
all 21167
spec 555 112 2143
spec 21168 17 21169
spec 21151 5 21170
spec 21140 1 21171
mp 551 21172 2143
mp 279 21139 21173
intro 21174
mp 21138 2143 21175
intro 21176
gen 21177
mp 21122 21135 21178
intro 21179
dne 21180
gen 21181
gen 21182
gen 21183
mp 562 21120 21184
intro 21185
mp 550 2143 15962
intro 21187
dne 21188
mp 270 2143 21189
mp 548 2143 2143
intro 21191
intro 21192
mp 550 2143 21193
intro 21194
dne 21195
spec 687 1 2143
= 1 15975
subst 21198 544 127 2143 15983
subst 12155 544 272 15984 21199
mp 273 21197 21200
intro 21201
mp 689 2143 21202
intro 21203
gen 21204
mp 547 21196 21205
intro 21206
dne 21207
mp 276 21190 21208
intro 21209
intro 21210
gen 21211
gen 21212
gen 21213
gen 21214
mp 556 21186 21215
intro 21216
= 530 168
imp 21218 89
all 21219
imp 21220 89
imp 21221 89
imp 528 21222
imp 21223 89
imp 21224 89
all 21225
imp 21226 89
imp 540 21227
all 21228
= 7 168
imp 21230 89
all 21231
imp 21232 89
+ 1403 5
= 21234 0
imp 21235 89
all 21236
imp 21237 89
imp 21238 89
imp 21233 21239
imp 21240 89
imp 21241 89
all 21242
imp 21243 89
ind 540
+ 58 0
= 21246 0
imp 21247 89
all 21248
imp 21249 89
imp 21250 89
imp 466 21251
imp 21252 89
spec 21242 0 2143
mp 466 2143 19550
* 193 0
+ 21256 0
= 21257 0
spec 21248 0 2143
* 6 0
+ 21260 0
= 21261 1
mul0 193
law 21263
add0 21256
law 21265
subst 21262 21256 0 21264 21266
mp 21258 21259 21267
intro 21268
mp 21250 21255 21269
intro 21270
mp 21253 21254 21271
intro 21272
mp 21244 21245 21273
+ 789 5
= 21275 380
imp 21276 89
all 21277
imp 21278 89
imp 21279 89
imp 6767 21280
imp 21281 89
imp 21282 89
all 21283
imp 21284 89
mp 534 2143 2143
intro 21286
intro 21287
mp 536 2143 21288
intro 21289
dne 21290
+ 8295 5
= 21292 342
imp 21293 89
all 21294
imp 21295 89
imp 21296 89
imp 18754 21297
imp 21298 89
imp 21299 89
all 21300
imp 21301 89
= 6 380
imp 21303 89
= 2372 342
imp 21305 89
all 21306
imp 21307 89
+ 789 168
= 21309 380
imp 21310 89
all 21311
imp 21312 89
imp 21313 89
imp 21308 21314
imp 21315 89
spec 21300 6 2143
imp 19580 89
imp 21318 6024
imp 2165 21319
spec 210 6 2143
spec 21320 380 21321
mp 15185 21322 2143
mp 21304 21323 2143
mp 21308 2143 21324
+ 529 6
= 21326 168
spec 21311 1 2143
+ 786 168
= 21329 1
s 530
s 16005
= 21332 193
refl 21331
law 21334
subst 21333 530 17 2143 21335
addS 529 5
law 21337
subst 21330 21331 168 21336 21338
mp 21327 21328 21339
intro 21340
mp 21313 21325 21341
intro 21342
mp 21316 21317 21343
intro 21344
mp 21302 2143 21345
intro 21346
+ 789 0
= 21348 380
imp 21349 89
all 21350
imp 21351 89
imp 21352 89
imp 8157 21353
imp 21354 89
spec 21300 0 2143
spec 466 112 2143
mp 8157 2143 21357
* 380 193
+ 21359 0
= 21360 168
spec 21350 193 2143
+ 16408 0
= 21363 1
+ 529 380
= 16253 1
+ 64 1
+ 64 168
= 21367 21368
= 1 342
= 1 168
refl 6
law 21372
subst 21371 6 380 2143 21373
refl 380
law 21375
subst 21370 380 6 21374 21376
+ 58 6
refl 21378
law 21379
subst 21369 6 380 21377 21380
subst 21366 21326 168 21339 21381
mulS 380 1
law 21383
add0 21359
law 21385
subst 21364 21359 21365 21384 21386
subst 21364 21365 168 21382 21387
mp 21361 21362 21388
intro 21389
mp 21352 21358 21390
intro 21391
mp 21355 21356 21392
intro 21393
mp 21302 2143 21394
intro 21395
mp 21304 21347 21396
intro 21397
dne 21398
mp 21302 2143 21399
intro 21400
gen 21401
mp 533 21291 21402
intro 21403
dne 21404
intro 21405
mp 536 2143 16144
intro 21407
dne 21408
mp 528 21406 21409
mp 21285 2143 21410
intro 21411
gen 21412
mp 539 2143 21413
intro 21414
dne 21415
intro 21416
gen 21417
mp 21229 21274 21418
gen 21419
mp 542 21217 21420
intro 21421
imp 6029 510
imp 235 21423
all 21424
imp 21425 514
imp 21426 89
imp 21427 89
imp 235 21428
imp 21429 89
imp 21430 89
all 21431
imp 21432 89
imp 522 21433
all 21434
imp 5478 510
imp 235 21436
all 21437
imp 21438 200
imp 21439 89
imp 21440 89
imp 235 21441
imp 21442 89
imp 21443 89
all 21444
imp 21445 89
ind 522
= 59 168
imp 21448 89
all 21449
imp 21450 89
imp 5478 21451
imp 235 21452
all 21453
imp 102 89
imp 21454 21455
imp 21456 89
imp 21457 89
imp 466 21458
imp 21459 89
spec 21444 193 2143
= 231 0
imp 21462 89
all 21463
imp 21464 89
spec 181 0 2143
spec 2149 1 2150
spec 2148 0 21467
mp 235 21468 2143
mp 5478 21469 2143
mp 21465 21466 21470
intro 21471
dne 21472
intro 21473
intro 21474
gen 21475
mp 21454 2143 21476
mp 102 21477 15798
intro 21478
mp 21457 21255 21479
intro 21480
mp 21460 21461 21481
intro 21482
mp 21446 21447 21483
= 8 342
imp 21485 89
all 21486
imp 21487 89
imp 21488 510
imp 235 21489
all 21490
imp 853 89
imp 21491 21492
imp 21493 89
imp 21494 89
imp 235 21495
imp 21496 89
imp 21497 89
all 21498
imp 21499 89
* 5 168
= 231 21501
imp 21502 89
all 21503
imp 21504 89
* 17 380
= 59 21506
imp 21507 89
all 21508
imp 21509 89
imp 6029 21510
imp 235 21511
all 21512
= 113 21501
imp 21514 89
all 21515
imp 21516 89
imp 21517 89
imp 21513 21518
imp 21519 89
imp 21520 89
imp 21505 21521
imp 21522 89
spec 21498 20806 2143
= 231 168
imp 21525 89
all 21526
imp 21527 89
spec 478 1 2143
spec 477 6 21529
mp 235 21530 2143
spec 466 5 2143
mp 21528 21531 21532
mp 21505 2143 21533
imp 21371 89
= 70 112
imp 21536 89
all 21537
imp 21538 89
= 70 148
imp 21540 89
all 21541
imp 21542 89
imp 21539 21543
spec 491 1 2143
spec 490 5 21545
spec 21544 168 21546
imp 587 639
imp 235 21548
spec 21549 1 2143
mp 235 21550 2143
spec 493 17 18872
spec 209 168 16496
mp 6029 21553 2143
mp 21535 21554 2143
mp 528 21552 21555
mp 506 21551 21556
mp 510 21547 21557
mp 21510 2143 21558
intro 21559
= 64 21501
spec 21508 5 2143
= 4702 21506
subst 5540 1 168 2143 5542
* 1 380
= 529 21565
spec 66 168 2143
spec 21566 5 21567
subst 21563 168 1 21564 21568
mp 21561 21562 21569
intro 21570
mp 21510 2143 21571
intro 21572
mp 21535 21560 21573
intro 21574
dne 21575
intro 21576
intro 21577
gen 21578
mp 21513 2143 21579
= 8 21501
imp 21581 89
all 21582
imp 21583 89
spec 14981 1 14982
spec 2173 20806 21585
mp 121 21586 2143
spec 501 1 2143
spec 500 6 21588
mp 21528 21589 21532
mp 21584 21587 21590
mp 21517 21580 21591
intro 21592
mp 21520 21534 21593
intro 21594
mp 21523 21524 21595
intro 21596
intro 21597
mp 121 2143 2143
intro 21599
intro 21600
mp 515 2143 21601
intro 21602
dne 21603
mp 121 21598 21604
intro 21605
mp 513 2143 2143
intro 21607
intro 21608
mp 515 2143 21609
intro 21610
dne 21611
mp 513 21606 21612
intro 21613
mp 516 2143 2143
intro 21615
intro 21616
mp 518 2143 21617
intro 21618
dne 21619
mp 516 21614 21620
intro 21621
mp 518 2143 15150
intro 21623
dne 21624
mp 235 21622 21625
intro 21626
mp 519 21627 2143
mp 21500 2143 21628
intro 21629
gen 21630
mp 521 2143 21631
intro 21632
dne 21633
intro 21634
gen 21635
mp 21435 21484 21636
gen 21637
mp 524 21422 21638
intro 21639
+ 17148 1
= 21641 69
imp 21642 89
all 21643
imp 21644 89
= 25 17148
imp 21646 89
all 21647
imp 21648 89
= 113 17914
imp 21650 89
all 21651
imp 21652 89
+ 17914 1
= 21654 5
imp 21655 89
all 21656
imp 21657 89
imp 21658 121
imp 21653 21659
spec 2174 7223 2175
spec 21660 59 21661
= 5 7223
spec 16503 7223 16504
= 1 17148
refl 7223
law 21666
subst 21665 7223 5 17166 21667
mp 21663 21664 21668
mp 21649 21662 21669
= 21654 148
imp 21671 89
all 21672
imp 21673 89
imp 235 21674
imp 6504 21675
= 147 17925
imp 21677 89
all 21678
imp 21679 89
imp 108 21680
imp 2987 21681
all 21682
+ 7317 1
= 21684 148
imp 21685 89
all 21686
imp 21687 89
imp 108 21688
imp 2252 21689
all 21690
all 21691
spec 157 5 2143
spec 21692 5 21693
spec 21683 51 21694
spec 21676 1 21695
mp 6933 21696 15179
mp 235 21697 2143
mp 21645 21670 21698
intro 21699
gen 21700
gen 21701
mp 502 21640 21702
intro 21703
+ 19583 1
= 21705 19581
imp 21706 89
all 21707
imp 21708 89
= 9579 18
imp 21710 89
all 21711
imp 21712 89
imp 21713 2171
all 21714
spec 166 5 2143
spec 21715 1 21716
spec 164 51 21717
= 169 19581
imp 21719 89
all 21720
imp 21721 89
= 21705 168
imp 21723 89
all 21724
imp 21725 89
+ 2908 1
= 21727 380
imp 21728 89
all 21729
imp 21730 89
= 21727 5
imp 21732 89
all 21733
imp 21734 89
imp 2165 21735
imp 21731 21736
+ 2913 1
= 21738 17
imp 21739 89
all 21740
imp 21741 89
= 21738 5
imp 21743 89
all 21744
imp 21745 89
imp 108 21746
imp 21742 21747
all 21748
spec 125 19581 2143
spec 21749 6 21750
spec 21737 19609 21751
= 19581 6
imp 19585 21735
spec 110 19581 2143
spec 21754 6 21755
subst 21371 6 9142 19598 21373
subst 19585 9142 6 21757 19582
mp 21753 21756 21758
mp 21726 21752 21759
= 7 19581
imp 21761 89
all 21762
imp 21763 89
= 381 168
imp 21765 89
all 21766
imp 21767 89
imp 186 2165
imp 21768 21769
spec 12781 193 12782
spec 21770 19609 21771
mp 173 21772 2143
= 193 19609
imp 19608 186
spec 110 193 2143
spec 21775 19609 21776
subst 19612 19609 231 19611 19626
subst 19608 231 19609 21778 19628
mp 21774 21777 21779
mp 21764 21773 21780
mp 21722 21760 21781
mp 21709 21718 21782
intro 21783
gen 21784
gen 21785
mp 495 21704 21786
intro 21787
= 10586 572
imp 21789 89
all 21790
imp 21791 89
* 112 64
= 21793 69
spec 21790 64 2143
* 127 7312
= 21796 1
* 480 5
* 17925 17
= 21799 4702
refl 21798
law 21801
subst 21800 480 17 2143 21802
= 1 21799
spec 10571 1 10572
spec 17960 5 21805
subst 21804 21798 21793 21806 21802
subst 21797 21798 69 21803 21807
mp 21794 21795 21808
intro 21809
mp 21792 2143 21810
intro 21811
gen 21812
mp 483 2143 21813
intro 21814
dne 21815
intro 21816
gen 21817
gen 21818
gen 21819
mp 492 21788 21820
intro 21821
+ 19146 1
= 21823 69
imp 21824 89
all 21825
imp 21826 89
= 231 19146
imp 21828 89
all 21829
imp 21830 89
= 21823 5
imp 21832 89
all 21833
imp 21834 89
imp 21835 235
imp 21831 21836
spec 2149 19146 2150
spec 21837 59 21838
= 51 19146
= 51 1
imp 21841 235
spec 110 51 2143
spec 21842 19146 21843
= 1 19146
refl 19146
law 21846
subst 21845 19146 51 19161 21847
mp 21840 21844 21848
mp 21831 21839 21849
= 21823 148
imp 21851 89
all 21852
imp 21853 89
imp 235 21854
imp 716 21855
= 16693 17925
imp 21857 89
all 21858
imp 21859 89
imp 108 21860
imp 583 21861
all 21862
spec 16708 5 16709
spec 21863 51 21864
spec 21856 1 21865
mp 471 21866 2143
mp 235 21867 2143
mp 21827 21850 21868
intro 21869
intro 21870
gen 21871
gen 21872
mp 479 21822 21873
intro 21874
imp 97 466
spec 175 0 2143
spec 21876 1 21877
mp 97 21878 5506
gen 21879
mp 467 21875 21880
intro 21881
= 51 252
imp 21883 89
all 21884
imp 21885 89
imp 21886 89
imp 250 21887
imp 21888 89
= 51 272
imp 21890 89
all 21891
imp 21892 89
imp 21893 89
imp 270 21894
imp 21895 89
= 51 291
imp 21897 89
all 21898
imp 21899 89
imp 21900 89
imp 289 21901
imp 21902 89
imp 21896 21903
imp 447 21904
all 21905
all 21906
imp 21889 89
imp 21907 21908
imp 21909 89
imp 21910 89
imp 21889 21911
imp 21912 89
imp 21913 89
all 21914
imp 21915 89
spec 460 51 2143
s 19146
= 244 21918
imp 21919 89
all 21920
imp 21921 89
* 1 21918
+ 21923 51
= 51 21924
imp 21925 89
all 21926
imp 21927 89
imp 21928 89
imp 21922 21929
imp 21930 89
* 168 51
s 21932
= 7 21933
imp 21934 89
all 21935
imp 21936 89
* 1 21933
+ 21938 5
= 51 21939
imp 21940 89
all 21941
imp 21942 89
imp 21943 89
imp 21937 21944
imp 21945 89
* 283 51
s 21947
= 282 21948
imp 21949 89
all 21950
imp 21951 89
* 1 21948
+ 21953 280
= 51 21954
imp 21955 89
all 21956
imp 21957 89
imp 21958 89
imp 21952 21959
imp 21960 89
imp 21946 21961
imp 447 21962
all 21963
all 21964
imp 21931 89
imp 21965 21966
imp 21967 89
imp 21968 89
imp 21931 21969
imp 21970 89
spec 21914 51 2143
+ 243 0
= 21973 21918
spec 21920 0 2143
= 21973 1
+ 51 51
= 1 21918
= 21918 1
= 1 21977
= 21977 1
+ 51 0
s 21982
= 21983 193
refl 21983
law 21985
subst 21984 21982 51 6775 21986
addS 51 0
law 21988
subst 21981 21983 243 21987 21989
refl 21977
law 21991
subst 21980 21977 243 21990 21992
= 21918 193
refl 21918
law 21995
subst 21994 19146 51 19161 21996
subst 21979 243 21977 21993 21997
subst 21978 21918 21977 21998 21996
+ 21977 0
add0 21977
law 22001
= 21973 19614
refl 21973
law 22004
subst 22003 243 21977 21993 22005
subst 21976 22000 21977 22002 22006
subst 21976 21977 21918 21999 22007
mp 21974 21975 22008
intro 22009
mp 21922 2143 22010
* 0 21918
+ 22012 51
= 51 22013
spec 21926 0 2143
= 1 22013
= 22013 1
+ 0 51
spec 3 51 2143
= 22013 19609
= 22012 1
* 0 21977
spec 49 21977 2143
= 22012 48
refl 22012
law 22025
subst 22024 21918 21977 21998 22026
subst 22021 22022 0 22023 22027
refl 22013
law 22029
subst 22020 22012 0 22028 22030
subst 22017 22018 51 22019 22031
subst 22016 22013 51 22032 22030
mp 22014 22015 22033
intro 22034
mp 21928 22011 22035
intro 22036
mp 21931 2143 22037
mp 21965 2143 15229
mp 21931 22039 22037
intro 22040
mp 21968 22038 22041
intro 22042
mp 21971 21972 22043
intro 22044
mp 21916 21917 22045
intro 22046
mp 462 21882 22047
intro 22048
intro 5347
mp 239 2143 22050
spec 12781 1 12782
spec 18648 5 22052
mp 186 22053 2143
mp 204 22054 2143
mp 6928 15215 22055
intro 22056
dne 22057
intro 22058
mp 437 22051 22059
intro 22060
intro 22061
gen 22062
gen 22063
mp 443 22049 22064
intro 22065
spec 4655 1 4656
mp 235 22067 2143
mp 4646 22068 5543
intro 22069
mp 192 5555 22070
intro 22071
gen 22072
mp 237 22066 22073
intro 22074
imp 117 89
= 221 220
* 112 193
= 220 22078
imp 22079 6070
imp 1770 22080
= 22078 221
= 112 5
imp 22082 22083
imp 2171 22084
all 22085
spec 226 5 2143
spec 22086 17 22087
spec 22081 1 22088
imp 21492 587
spec 206 17 2143
spec 22090 5 22091
mp 22076 22092 2143
mp 598 22089 22093
* 112 6
= 1 22095
refl 220
law 22097
subst 22096 220 221 2143 22098
mp 22077 22094 22099
subst 6495 5 17 22100 6753
mp 37 2143 22101
intro 22102
= 22078 220
imp 22104 6068
imp 132 22105
* 127 193
= 22107 221
= 127 5
imp 22108 22109
imp 14978 22110
all 22111
spec 226 17 2143
spec 22112 5 22113
spec 22106 1 22114
mp 117 22115 2143
mp 222 22116 2143
mp 37 2143 22117
intro 22118
mp 22076 22103 22119
intro 22120
dne 22121
intro 22122
gen 22123
gen 22124
gen 22125
mp 230 22075 22126
intro 22127
= 20806 0
= 127 128
= 1 2918
refl 2916
law 22132
subst 22131 2916 112 2922 22133
subst 22130 0 1 5543 22134
subst 7304 113 17 2143 22135
intro 22136
= 21367 0
= 10839 0
imp 22139 191
spec 218 64 2143
spec 22140 1 22141
+ 7312 5
= 22143 1
= 1 21501
mulS 1 5
law 22146
refl 20806
law 22148
subst 22145 20806 21367 22147 22149
subst 22144 20806 0 2143 22150
mp 22138 22142 22151
mp 191 22137 22152
intro 22153
+ 22095 20806
+ 22095 0
= 22155 22156
+ 1 21501
= 22158 19614
= 21501 0
imp 22159 22160
+ 1 21506
= 22162 13
= 21506 5
imp 22163 22164
all 22165
spec 46 20806 2143
spec 22166 0 22167
spec 22161 22095 22168
* 127 168
+ 22170 21501
= 22171 1
* 113 6
* 4569 168
= 22174 1
* 17 6
* 112 168
= 22177 1
+ 22170 0
= 1 22179
add0 22095
law 22181
refl 22156
law 22183
subst 22180 22156 22095 22182 22184
= 1 22170
refl 22095
law 22187
subst 22186 22095 22176 2143 22188
subst 22178 22095 22156 22185 22189
* 1 168
= 22174 22191
refl 22173
law 22193
subst 22192 113 17 2143 22194
subst 22175 22176 22156 22190 22195
+ 10073 112
+ 64 22197
+ 1 22198
= 1 22174
* 2980 9142
* 2944 19565
= 22202 1
+ 1 64
+ 22204 22197
+ 19840 1
+ 5 10839
= 22206 22207
spec 22 64 17095
spec 22208 22197 22209
* 1 9142
* 112 9142
+ 22211 22212
* 5 19565
* 127 19565
+ 22214 22215
= 22216 1
+ 22204 22212
+ 19840 22215
= 22219 22206
= 22215 1
+ 112 10073
spec 2910 10073 2911
+ 17914 148
* 127 51
+ 22225 146
= 22226 1
+ 112 148
+ 127 146
= 22229 128
refl 22228
law 22231
subst 22230 148 10073 18416 22232
= 22226 20150
spec 53 112 2143
refl 22224
law 22236
subst 22234 17914 112 22235 22237
subst 22227 22228 22222 22233 22238
* 127 231
+ 22225 10586
= 22240 22241
spec 19918 51 19919
spec 22242 5 22243
subst 22221 22224 22222 22239 22244
subst 22221 22222 22197 22223 22245
refl 22218
law 22247
subst 22220 22212 22197 22246 22248
+ 1 22215
= 22216 22250
= 22214 1
+ 52 64
+ 7223 7312
+ 1 7312
= 22254 22255
refl 22253
law 22257
subst 22256 52 1 7226 22258
spec 17208 5 17209
subst 22252 22253 22204 22259 22260
refl 22213
law 22262
subst 22251 22211 22204 22261 22263
subst 22217 22218 22205 22249 22264
* 2944 1
+ 59 10586
= 22266 22267
spec 79 112 17219
spec 22268 9142 22269
subst 22203 22213 22205 22265 22270
subst 22203 22205 22199 22210 22271
* 2980 6
* 2944 168
= 22274 22266
refl 22273
law 22276
subst 22275 6 9142 19598 22277
spec 2910 1 2911
subst 22192 113 2980 22279 22194
subst 22175 22273 22201 22278 22280
subst 22175 22201 22199 22272 22281
subst 22200 22173 22199 22282 22194
+ 22197 22204
+ 10119 127
+ 22285 19840
= 22286 1
+ 64 112
+ 1 22288
+ 10073 22289
+ 7312 127
+ 5 22291
+ 10119 22292
= 22293 1
+ 10073 22288
+ 1 22295
+ 10119 22291
+ 5 22297
= 22298 8
+ 10119 10839
+ 7312 19024
= 22300 22301
spec 20042 64 20043
spec 22302 112 22303
refl 22296
law 22305
subst 22299 22295 22198 22304 22306
spec 20042 1 20043
spec 19026 22288 22308
subst 22294 22296 22199 22307 22309
+ 112 22204
+ 10073 22311
+ 127 19840
+ 10119 22313
= 22314 19024
= 22313 1
+ 112 64
+ 1 22317
+ 127 7312
+ 5 22319
= 22320 8
spec 2910 64 2911
refl 22318
law 22323
subst 22321 22317 22288 22322 22324
spec 17538 64 17539
subst 22316 22318 22289 22325 22326
refl 22312
law 22328
subst 22315 22311 22289 22327 22329
+ 22285 1
+ 10119 128
= 22331 22332
+ 10075 5
+ 22334 1
= 22335 20038
all 22336
spec 23 10073 2143
spec 22337 112 22338
spec 22333 22204 22339
subst 22287 22312 22290 22330 22340
subst 22287 22290 22199 22310 22341
+ 22197 20806
+ 22285 21501
= 22344 22331
= 21501 1
= 21501 59
subst 22347 6 9142 19598 22149
subst 22346 22211 22204 22261 22348
refl 22343
law 22350
subst 22345 20806 22204 22349 22351
= 22171 22158
= 22170 1
= 22170 10586
subst 22355 6 9142 19598 22188
subst 22354 22212 22197 22246 22356
refl 22155
law 22358
subst 22353 22095 22197 22357 22359
subst 22172 22343 22284 22352 22360
subst 22172 22284 22199 22342 22361
subst 22172 22199 22173 22283 22362
subst 22172 22173 22156 22196 22363
mp 22157 22169 22364
mp 22129 22154 22365
mp 6068 2143 22366
intro 22367
gen 22368
mp 116 2143 22369
intro 22370
dne 22371
intro 22372
intro 22373
gen 22374
gen 22375
gen 22376
mp 227 22128 22377
intro 22378
+ 5 193
= 22380 0
= 193 0
imp 22381 22382
imp 217 22383
all 22384
= 19614 0
imp 22386 238
ind 217
mp 22387 22388 22050
= 9 0
nz 8
law 22391
s 18
= 22393 1
+ 17 6
= 1 22395
addS 5 1
law 22397
refl 22380
law 22399
subst 22396 22380 9 22398 22400
subst 22394 22380 0 2143 22401
mp 22390 22392 22402
intro 22403
dne 22404
intro 22405
intro 22406
gen 22407
mp 22385 22389 22408
gen 22409
mp 219 22379 22410
intro 22411
spec 14159 1 14160
mp 108 22413 2143
mp 187 22414 2143
mp 186 22053 22415
mp 204 22416 2143
mp 6928 15215 22417
intro 22418
dne 22419
intro 22420
intro 22421
gen 22422
gen 22423
mp 215 22412 22424
intro 22425
spec 1763 1 2143
= 6167 1
= 1 133
refl 135
law 22430
subst 22429 135 17 2143 22431
subst 3140 17 135 22432 3979
= 6167 128
+ 51 2980
+ 112 193
+ 127 6
= 1 22437
= 22437 1
+ 112 231
+ 127 9142
= 22441 1
+ 51 113
+ 51 4569
= 22444 231
refl 22443
law 22446
subst 22445 113 2980 22279 22447
+ 127 231
+ 51 128
= 22449 22450
spec 17529 51 17530
spec 22451 1 22452
subst 22442 22443 22435 22448 22453
= 22437 128
refl 22436
law 22456
subst 22455 193 231 19628 22457
subst 22439 22440 22435 22454 22458
subst 22438 22436 22435 22459 22457
+ 2905 1
+ 17281 5
= 22462 1
+ 17281 1
= 22464 22450
spec 9146 112 9147
spec 22465 1 22466
subst 22463 22443 22435 22448 22467
= 6167 13
refl 381
law 22470
subst 22469 380 2905 2940 22471
subst 22428 22461 22435 22468 22472
subst 22428 22435 22436 22460 22473
subst 22434 193 5 20360 22474
subst 22428 135 17 22433 22475
mp 1728 22427 22476
intro 22477
mp 1765 2143 22478
intro 22479
gen 22480
mp 196 5556 22481
intro 22482
dne 22483
mp 1731 2143 22484
intro 22485
= 112 113
= 1 2916
refl 6963
law 22489
subst 22488 6963 17 19988 22490
subst 22487 0 1 5543 22491
subst 4062 25 5 2143 22492
mp 37 2143 22493
intro 22494
dne 22495
mp 1731 2143 22496
intro 22497
mp 192 22486 22498
intro 22499
dne 22500
mp 1731 2143 22501
intro 22502
gen 22503
mp 107 2143 22504
intro 22505
dne 22506
intro 22507
intro 22508
gen 22509
gen 22510
mp 211 22426 22511
intro 22512
imp 1314 5997
all 22514
imp 206 22515
all 22516
imp 97 89
imp 22518 5478
all 22519
ind 206
mp 97 2143 5506
intro 22522
dne 22523
intro 22524
gen 22525
mp 22520 22521 22526
spec 175 1 2143
spec 174 17 22528
spec 22090 1 2143
= 343 6
imp 22531 89
all 22532
imp 22533 89
imp 853 22534
spec 175 17 2143
spec 22535 1 22536
mp 121 22537 2143
subst 6076 193 5 20360 22538
mp 1731 2143 22539
intro 22540
mp 514 22530 22541
mp 506 22529 22542
subst 21488 193 5 20360 22543
mp 5391 2143 22544
intro 22545
gen 22546
mp 196 5556 22547
intro 22548
dne 22549
mp 5997 2143 22550
intro 22551
spec 97 6 2143
subst 6029 0 1 5543 22553
mp 5997 2143 22554
intro 22555
mp 192 22552 22556
intro 22557
dne 22558
intro 22559
gen 22560
intro 22561
gen 22562
mp 22517 22527 22563
mp 207 22513 22564
intro 22565
imp 22382 89
= 6 193
imp 22568 89
all 22569
imp 22570 89
imp 22567 22571
imp 198 22572
all 22573
imp 238 89
= 0 193
imp 22576 89
all 22577
imp 22578 89
imp 22575 22579
ind 198
mp 238 2143 5347
intro 22582
dne 22583
intro 22584
mp 22580 22581 22585
= 193 193
spec 22569 1 2143
refl 193
law 22589
mp 22587 22588 22590
intro 22591
intro 22592
intro 22593
gen 22594
mp 22574 22586 22595
mp 199 22566 22596
intro 22597
spec 110 1 2143
spec 109 5 22599
subst 6495 5 1 2143 6753
mp 5540 22600 22601
mp 204 22054 22602
mp 6928 15215 22603
intro 22604
intro 22605
gen 22606
gen 22607
mp 190 22598 22608
intro 22609
nz 1
law 22611
= 22380 6961
+ 1 6
= 22614 19614
= 6 0
imp 22615 22616
+ 1 168
= 22618 13
= 168 5
imp 22619 22620
all 22621
spec 46 193 2143
spec 22622 0 22623
spec 22617 5 22624
= 22395 1
= 1 6963
refl 6961
law 22628
subst 22627 6961 5 7218 22629
subst 19564 5 6961 22630 2143
+ 17 9142
= 22632 1
+ 17 231
= 22634 19574
spec 17374 51 17375
spec 22635 1 22636
subst 22633 9144 19561 19572 22637
= 22395 25
subst 22639 193 231 19628 22400
subst 22626 18510 19561 22638 22640
subst 22626 19561 7 19603 22641
subst 22626 7 6961 22631 22642
mp 22613 22625 22643
mp 22382 22612 22644
mp 89 2143 22645
intro 22646
gen 22647
mp 179 2143 22648
intro 22649
dne 22650
intro 22651
gen 22652
mp 182 22610 22653
intro 22654
spec 21766 1 2143
= 4549 193
= 1 135
refl 25
law 22659
subst 22658 25 5 2143 22660
subst 6495 5 25 22661 6753
= 4549 1
+ 51 42
s 25
= 1 4550
= 4550 1
+ 42 51
+ 5 112
+ 22669 51
= 22670 1
+ 1 19565
spec 18511 17 18513
+ 1 19583
+ 5 2908
= 22675 8
refl 22674
law 22677
subst 22676 19583 19565 19983 22678
+ 22669 1
= 22680 17372
spec 22 17 17095
spec 22681 51 22682
subst 22671 22674 22672 22679 22683
subst 22671 22672 22664 22673 22684
s 42
= 1 22670
+ 42 0
s 22688
+ 22669 0
s 22690
= 22691 193
add0 42
law 22693
refl 22689
law 22695
subst 22692 22688 42 22694 22696
addS 42 0
law 22698
subst 22671 22689 22686 22697 22699
refl 22668
law 22701
subst 22687 22668 22686 22700 22702
= 4550 193
spec 14987 1 14988
refl 22665
law 22706
subst 22704 25 42 22705 22707
subst 22667 22686 22668 22703 22708
subst 22667 22668 22664 22685 22709
subst 22666 22665 22664 22710 22707
+ 2905 5
= 22712 1
+ 51 135
= 22714 231
refl 19574
law 22716
subst 22715 25 42 22705 22717
= 22461 22443
spec 9146 17 9147
spec 22719 1 22720
subst 22713 19574 22664 22718 22721
= 4549 13
refl 169
law 22724
subst 22723 168 19565 19998 22725
subst 22663 19573 22664 22722 22726
subst 22663 22664 22665 22711 22727
subst 22657 25 5 22662 22728
mp 170 22656 22729
intro 22730
mp 21768 2143 22731
intro 22732
gen 22733
mp 107 2143 22734
intro 22735
dne 22736
intro 22737
gen 22738
gen 22739
mp 176 22655 22740
intro 22741
spec 130 1 2143
+ 113 5
= 22744 18
= 9579 113
= 4569 112
imp 22746 22747
= 14692 8
= 14691 5
imp 22749 22750
all 22751
spec 40 113 2143
spec 22752 17 22753
spec 22748 5 22754
+ 4569 17
= 22756 1
+ 1 22669
+ 133 5
= 1 22759
= 22759 1
+ 17 127
+ 22762 5
= 22763 1
+ 5 2980
spec 32 112 17390
+ 17 4569
= 22767 25
refl 17372
law 22769
subst 22768 113 2980 22279 22770
+ 22762 1
+ 17 128
= 22772 22773
spec 17054 112 17055
spec 22774 1 22775
subst 22764 17372 22765 22771 22776
subst 22764 22765 22758 22766 22777
= 22759 13
spec 2910 5 2911
refl 159
law 22781
subst 22779 135 22669 22780 22782
subst 22761 22680 22758 22778 22783
subst 22760 159 22758 22784 22782
+ 2980 5
+ 2944 17
= 22787 1
+ 1 135
+ 5 133
= 22790 8
refl 22789
law 22792
subst 22791 135 22669 22780 22793
= 2945 17537
spec 22 112 17095
spec 22795 5 22796
subst 22788 22789 22758 22794 22797
= 22756 42
refl 22744
law 22800
subst 22799 113 2980 22279 22801
subst 22757 22786 22758 22798 22802
subst 22757 22758 159 22785 22803
subst 22757 159 18 2143 22804
mp 22745 22755 22805
mp 114 22743 22806
intro 22807
mp 132 2143 22808
intro 22809
gen 22810
mp 162 2143 22811
intro 22812
dne 22813
intro 22814
gen 22815
gen 22816
gen 22817
mp 167 22742 22818
intro 22819
+ 10575 1
= 22821 146
imp 22822 89
all 22823
imp 22824 89
+ 10577 1
= 22826 10575
imp 22827 89
all 22828
imp 22829 89
+ 10073 10586
+ 10575 22831
= 22832 146
spec 22828 22831 2143
+ 10119 64
+ 10577 22835
= 22836 7346
= 1 16952
refl 698
law 22839
subst 22838 698 127 2143 22840
subst 4691 127 698 22841 4693
* 16952 5
+ 10119 22843
+ 10577 22844
* 16952 1
= 22845 22846
= 1 4569
refl 113
law 22849
subst 22848 113 17 2143 22850
subst 3140 17 113 22851 3979
= 22845 1
+ 10073 10075
+ 10615 22854
+ 64 22855
* 698 113
* 16952 4569
= 1 22858
= 22858 1
+ 5 241
* 22861 2980
+ 17 382
* 22863 2944
= 22864 1
+ 64 10073
+ 10615 10075
+ 22866 22867
+ 7312 10119
+ 7982 10092
+ 22869 22870
= 22871 1
+ 10073 22867
+ 64 22873
+ 10119 22870
+ 7312 22875
= 22876 10839
+ 10119 17026
+ 7982 19024
= 22878 22879
spec 20042 10615 20043
spec 22880 10075 22881
refl 22874
law 22883
subst 22877 22873 22855 22882 22884
+ 22869 1
= 22886 22301
spec 11748 10073 11749
spec 22887 22867 22888
subst 22872 22874 22856 22885 22889
* 5 2980
* 241 2980
+ 22891 22892
* 17 2944
* 382 2944
+ 22894 22895
= 22896 1
+ 22866 22892
+ 22869 22895
= 22899 22886
= 22895 1
+ 10623 10575
+ 7990 10577
= 22903 1
+ 10615 10575
+ 7982 10577
= 22906 17026
refl 22905
law 22908
subst 22907 10575 10075 10580 22909
+ 1 10577
= 22903 22911
refl 22902
law 22913
subst 22912 10623 10615 10628 22914
subst 22904 22905 22867 22910 22915
* 382 8
+ 7990 7296
= 22917 22918
spec 10703 1 10704
spec 22919 112 22920
subst 22901 22902 22867 22916 22921
refl 22898
law 22923
subst 22900 22892 22867 22922 22924
+ 1 22895
= 22896 22926
= 22894 1
+ 59 10073
+ 69 10119
= 22930 19862
refl 22929
law 22932
subst 22931 59 64 4705 22933
spec 72 112 11269
subst 22928 22929 22866 22934 22935
refl 22893
law 22937
subst 22927 22891 22866 22936 22938
subst 22897 22898 22868 22925 22939
* 22863 1
+ 70 7296
= 22941 22942
spec 10883 241 10884
spec 22943 2980 22944
subst 22865 22893 22868 22940 22945
subst 22865 22868 22856 22890 22946
* 22861 113
* 22863 4569
= 22949 22941
refl 22948
law 22951
subst 22950 113 2980 22279 22952
* 1 4569
= 22858 22954
spec 9247 5 9248
refl 22857
law 22957
subst 22955 698 22861 22956 22958
subst 22860 22948 22862 22953 22959
subst 22860 22862 22856 22947 22960
subst 22859 22857 22856 22961 22958
+ 10615 10073
+ 64 22963
+ 10075 22964
+ 7982 10119
+ 7312 22966
+ 10092 22967
= 22968 1
+ 10075 22963
+ 64 22970
+ 10092 22966
+ 7312 22972
= 22973 10839
= 22972 1
+ 10075 10073
+ 10615 22976
+ 10092 10119
+ 7982 22978
= 22979 17026
+ 10092 1
+ 1 10092
= 22981 22982
spec 15 10075 2143
spec 22983 10073 22984
refl 22977
law 22986
subst 22980 22976 22854 22985 22987
+ 10092 17026
+ 7982 22981
= 22989 22990
+ 10113 8
+ 10113 1
+ 5 22993
= 22992 22994
all 22995
spec 34 10075 2143
spec 22996 10615 22997
spec 22991 10073 22998
subst 22975 22977 22855 22988 22999
refl 22971
law 23001
subst 22974 22970 22855 23000 23002
+ 10092 10839
+ 7312 22981
= 23004 23005
spec 22996 64 22997
spec 23006 22963 23007
subst 22969 22971 22856 23003 23008
* 698 1
+ 10073 23010
+ 10075 23011
+ 10092 22844
= 23013 22981
= 22844 1
+ 64 10615
+ 10073 23016
+ 7312 7982
+ 10119 23018
= 23019 1
+ 10073 10615
+ 64 23021
+ 10119 7982
+ 7312 23023
= 23024 10839
spec 19863 10615 19864
refl 23022
law 23027
subst 23025 23021 22963 23026 23028
spec 22302 10615 22303
subst 23020 23022 22964 23029 23030
= 22844 19024
= 22843 1
* 22861 1
* 22863 5
= 23035 1
+ 59 10623
+ 69 7990
= 23038 1
+ 64 10623
+ 7312 7990
= 23041 10839
refl 23040
law 23043
subst 23042 10623 10615 10628 23044
= 23038 11283
refl 23037
law 23047
subst 23046 59 64 4705 23048
subst 23039 23040 23016 23045 23049
spec 22943 1 22944
subst 23036 23037 23016 23050 23051
= 22843 64
refl 23010
law 23054
subst 23053 698 22861 22956 23055
subst 23033 23034 23016 23052 23056
refl 23011
law 23058
subst 23032 23010 23016 23057 23059
subst 23015 23017 22964 23031 23060
refl 23012
law 23062
subst 23014 23011 22964 23061 23063
+ 1 22844
= 22845 23065
+ 10575 23011
refl 23067
law 23068
subst 23066 10575 10075 10580 23069
subst 22853 23012 22965 23064 23070
subst 22853 22965 22856 23009 23071
subst 22853 22856 22857 22962 23072
subst 22847 113 17 22852 23073
subst 22837 698 127 22842 23074
mp 22833 22834 23075
intro 23076
mp 22830 2143 23077
intro 23078
gen 23079
mp 116 2143 23080
intro 23081
dne 23082
mp 22825 2143 23083
intro 23084
gen 23085
mp 131 2143 23086
intro 23087
dne 23088
intro 23089
intro 23090
gen 23091
gen 23092
gen 23093
gen 23094
mp 158 22820 23095
intro 23096
+ 1033 1
= 23098 133
imp 23099 89
all 23100
imp 23101 89
+ 4281 1
= 23103 1033
imp 23104 89
all 23105
imp 23106 89
+ 1033 8
= 23108 133
spec 23105 8 2143
+ 4281 18
= 23111 2980
+ 16952 1
= 23111 23113
= 23111 1
+ 112 241
+ 5 23116
+ 1 23117
+ 698 113
+ 16952 4569
= 1 23120
= 23120 1
+ 22861 2980
+ 22863 2944
= 23124 1
+ 1 23116
+ 5 23126
spec 32 23116 17390
+ 241 2980
+ 5 23129
+ 382 2944
+ 17 23131
= 23132 25
= 23131 1
+ 1 1033
+ 5 4281
= 23136 8
spec 9247 112 9248
refl 23135
law 23139
subst 23137 1033 23116 23138 23140
+ 382 8
+ 5 1104
= 23142 23143
spec 9108 1 9109
spec 23144 112 23145
subst 23134 23135 23126 23141 23146
refl 23130
law 23148
subst 23133 23129 23126 23147 23149
+ 22863 1
+ 17 1104
= 23151 23152
spec 17054 241 17055
spec 23153 2980 23154
subst 23125 23130 23127 23150 23155
subst 23125 23127 23118 23128 23156
+ 22861 113
+ 22863 4569
= 23159 23151
refl 23158
law 23161
subst 23160 113 2980 22279 23162
+ 1 4569
= 23120 23164
refl 23119
law 23166
subst 23165 698 22861 22956 23167
subst 23122 23158 23123 23163 23168
subst 23122 23123 23118 23157 23169
subst 23121 23119 23118 23170 23167
+ 23116 13
+ 127 382
+ 23173 17104
= 23174 1
+ 1 22861
+ 112 23176
+ 5 22863
+ 127 23178
= 23179 1
+ 112 22861
+ 1 23181
+ 127 22863
+ 5 23183
= 23184 8
+ 127 25
= 23186 22773
spec 17529 5 17530
spec 23187 241 23188
refl 23182
law 23190
subst 23185 23181 23117 23189 23191
spec 17538 22861 17539
subst 23180 23182 23118 23192 23193
+ 241 13
+ 112 23195
+ 382 17104
+ 127 23197
= 23198 128
= 23197 1
+ 1 698
+ 5 16952
= 23202 8
refl 23201
law 23204
subst 23203 698 22861 22956 23205
spec 23144 5 23145
subst 23200 23201 23176 23206 23207
refl 23196
law 23209
subst 23199 23195 23176 23208 23210
+ 23173 1
+ 127 1104
= 23212 23213
+ 698 1
= 23215 17526
all 23216
spec 23 112 2143
spec 23217 241 23218
spec 23214 13 23219
subst 23175 23196 23177 23211 23220
subst 23175 23177 23118 23194 23221
+ 23116 8
+ 23173 18
= 23224 23212
refl 23223
law 23226
subst 23225 8 13 17332 23227
+ 1 18
= 23111 23229
refl 23108
law 23231
subst 23230 1033 23116 23138 23232
subst 23115 23223 23172 23228 23233
subst 23115 23172 23118 23222 23234
subst 23115 23118 23119 23171 23235
subst 23114 113 17 22852 23236
subst 23112 698 127 22842 23237
mp 23109 23110 23238
intro 23239
mp 23107 2143 23240
intro 23241
gen 23242
mp 116 2143 23243
intro 23244
dne 23245
mp 23102 2143 23246
intro 23247
gen 23248
mp 131 2143 23249
intro 23250
dne 23251
intro 23252
intro 23253
gen 23254
gen 23255
gen 23256
gen 23257
mp 145 23097 23258
intro 23259
= 9580 17
spec 2250 8 2143
+ 241 18
= 23263 1
= 23263 13
= 1 14691
subst 23266 4569 112 2143 14812
subst 5764 112 4569 23267 5766
+ 1 2944
+ 14691 5
= 1 23270
= 23270 1
+ 2954 5
= 23273 1
+ 5 2909
spec 32 127 17390
+ 17 698
= 23277 25
spec 11728 1 11729
refl 17537
law 23280
subst 23278 128 2909 23279 23281
+ 17 2248
= 2959 23283
spec 17054 127 17055
spec 23284 1 23285
subst 23274 17537 23275 23282 23286
subst 23274 23275 23269 23276 23287
= 23270 13
spec 11728 5 11729
refl 9579
law 23291
subst 23289 4569 2944 23290 23292
subst 23272 2945 23269 23288 23293
subst 23271 9579 23269 23294 23292
+ 127 13
+ 241 17104
= 23297 1
+ 5 14691
= 23299 8
refl 23164
law 23301
subst 23300 4569 2944 23290 23302
all 23144
spec 34 127 2143
spec 23304 1 23305
spec 17528 5 23306
subst 23298 23164 23269 23303 23307
= 23263 2248
refl 9580
law 23310
subst 23309 8 13 17332 23311
subst 23264 23296 23269 23308 23312
subst 23264 23269 9579 23295 23313
subst 23265 4569 112 23268 23314
subst 23264 113 17 22852 23315
mp 23261 23262 23316
intro 23317
mp 2252 2143 23318
intro 23319
gen 23320
mp 116 2143 23321
intro 23322
dne 23323
mp 2171 2143 23324
intro 23325
gen 23326
mp 116 2143 23327
intro 23328
dne 23329
intro 23330
intro 23331
gen 23332
gen 23333
gen 23334
mp 126 23260 23335
intro 23336
= 6961 1
spec 106 0 2143
= 6963 1
subst 23340 5 1 2143 7218
mp 23338 23339 23341
intro 23342
intro 23343
gen 23344
gen 23345
mp 111 23337 23346
intro 23347
= 19609 193
spec 100 51 2143
= 1 6
subst 23351 193 231 19628 22590
subst 19613 231 193 23352 19611
mp 23349 23350 23353
intro 23354
gen 23355
mp 103 23348 23356
intro 23357
spec 95 1 2143
spec 3 1 2143
mp 3 23359 23360
intro 23361
gen 23362
mp 98 23358 23363
intro 23364
= 19614 1
spec 90 0 2143
mp 23366 23367 19618
intro 23368
gen 23369
mp 93 23365 23370
intro 23371
* 69 193
* 17 221
= 23373 23374
imp 84 23375
all 23376
* 5 4700
= 411 23378
ind 84
* 5 0
* 17 0
= 23382 70
= 1 23381
mul0 1
law 23385
refl 4700
law 23387
subst 23384 4700 0 23386 23388
refl 23381
law 23390
subst 23383 0 4700 23389 23391
= 1 23382
mul0 5
law 23394
subst 23393 23381 0 23395 23391
subst 4646 23381 23378 23392 23396
mul0 59
law 23398
subst 4696 0 23378 23397 23399
mp 23379 23380 23400
* 572 6
= 23402 1
+ 82 69
* 572 5
+ 23405 572
= 23406 1
+ 83 69
+ 20283 572
= 23409 1
+ 59 5
* 17 23411
+ 69 17
* 112 23413
= 23414 480
= 1 22176
mulS 5 1
law 23417
refl 221
law 23419
subst 23416 221 23411 23418 23420
refl 23412
law 23422
subst 23415 23411 221 23421 23423
= 1 23414
+ 69 1
* 112 23426
+ 20283 480
= 23427 23428
spec 17928 59 17929
spec 23429 5 23430
subst 23425 23412 23408 23431 23423
subst 23410 23412 23374 23424 23432
= 23406 19370
refl 23404
law 23435
subst 23434 82 83 2143 23436
subst 23407 23408 23374 23433 23437
mulS 69 1
law 23439
subst 23403 23404 23374 23438 23440
intro 23441
gen 23442
mp 23377 23401 23443
gen 23444
gen 23445
mp 87 23372 23446
intro 23447
* 8229 5
= 23449 1
* 1 18
* 5 8229
= 23452 1
+ 4702 64
+ 10073 7312
= 23455 1
+ 70 64
+ 148 7312
+ 148 1
= 23458 23459
spec 66 1 2143
spec 65 5 23461
refl 23457
law 23463
subst 23460 64 59 23462 23464
= 23455 22255
spec 65 17 23461
refl 23454
law 23468
subst 23466 4702 70 23467 23469
subst 23456 23457 77 23465 23470
* 5 113
+ 10073 59
= 23472 23473
spec 73 17 17194
spec 23474 5 23475
subst 23453 23454 77 23471 23476
* 8229 1
* 1 8229
= 23478 23479
spec 66 18 2143
spec 23480 1 23481
subst 23450 23451 77 23477 23482
gen 23483
gen 23484
gen 23485
mp 81 23448 23486
intro 23487
* 17 22380
+ 69 220
= 23489 23490
imp 72 23491
all 23492
* 5 19614
+ 59 23381
= 23494 23495
ind 72
* 17 6961
= 23498 1
= 69 1
+ 59 0
+ 69 0
= 23502 23426
refl 23501
law 23504
subst 23503 0 23381 23396 23505
= 1 23502
add0 59
law 23508
subst 23507 23501 59 23509 23505
subst 23500 23501 23495 23506 23510
= 23498 70
refl 23494
law 23513
subst 23512 19614 1 19618 23514
subst 23499 59 23495 23511 23515
mp 23496 23497 23516
* 112 22395
= 23518 1
* 17 9
* 112 22393
= 23521 1
+ 68 17
* 112 18
+ 23524 112
= 23525 1
+ 71 17
+ 572 148
+ 23528 112
= 23529 1
+ 70 17
+ 69 23531
+ 148 112
+ 572 23533
+ 572 1
= 23534 23535
mulS 17 1
law 23537
subst 22096 220 23531 23538 22098
refl 23532
law 23540
subst 23536 23531 220 23539 23541
+ 23528 1
+ 572 23459
= 23543 23544
+ 11922 5
+ 23546 1
+ 11922 8
= 23547 23548
all 23549
spec 23 69 2143
spec 23550 70 23551
spec 23545 17 23552
subst 23530 23532 23490 23542 23553
= 23525 2980
refl 23523
law 23556
subst 23555 68 71 2143 23557
subst 23526 23527 23490 23554 23558
mulS 17 8
law 23560
subst 23522 23523 23490 23559 23561
= 23518 480
refl 23489
law 23564
subst 23563 22380 9 22398 23565
subst 23519 23520 23490 23562 23566
intro 23567
gen 23568
mp 23493 23517 23569
gen 23570
gen 23571
mp 75 23488 23572
intro 23573
= 221 21133
imp 65 23575
all 23576
= 4700 48
ind 65
= 23381 1
* 0 5
= 1 23581
spec 49 1 2143
refl 48
law 23584
subst 23582 48 0 23583 23585
subst 23580 0 48 23586 23386
mp 23578 23579 23587
= 22176 1
= 23413 1
+ 64 5
= 1 14169
spec 62 1 2143
spec 61 5 23593
refl 21133
law 23595
subst 23592 21133 23591 23594 23596
= 23413 42
refl 23411
law 23599
subst 23598 59 64 2143 23600
subst 23590 23591 21133 23597 23601
subst 23589 23411 21133 23602 23418
intro 23603
gen 23604
mp 23577 23588 23605
gen 23606
mp 67 23574 23607
intro 23608
* 6 193
+ 221 193
= 23610 23611
imp 61 23612
all 23613
+ 4700 0
= 21256 23615
ind 61
= 21260 1
+ 23381 0
= 1 23619
add0 4700
law 23621
refl 23615
law 23623
subst 23620 23615 4700 23622 23624
subst 4646 4700 23615 23625 23389
subst 23618 0 23615 23626 21264
mp 23616 23617 23627
* 168 6
= 23629 1
+ 280 168
= 23631 1
+ 60 6
+ 69 5
+ 23634 168
= 23635 1
+ 60 5
s 23637
+ 23634 17
s 23639
= 23640 1
+ 23411 1
s 23642
+ 23413 5
s 23644
= 23645 1
+ 23411 193
+ 23413 6
= 23648 22614
refl 23647
law 23650
subst 23649 23411 221 23421 23651
= 1 23648
addS 23411 1
law 23654
subst 23653 23647 23643 23655 23651
subst 23646 23647 23611 23652 23656
= 23640 193
+ 23634 1
+ 23426 5
= 23659 23660
+ 668 1
+ 23535 5
= 23662 23663
all 23664
spec 29 59 2143
spec 23665 1 23666
spec 23661 5 23667
refl 23638
law 23669
subst 23658 23637 23642 23668 23670
subst 23641 23643 23611 23657 23671
addS 60 5
law 23673
subst 23636 23638 23611 23672 23674
= 23631 22618
subst 23676 58 60 2143 21380
subst 23632 23633 23611 23675 23677
mulS 6 1
law 23679
subst 23630 21378 23611 23678 23680
intro 23681
gen 23682
mp 23614 23628 23683
gen 23684
mp 63 23609 23685
intro 23686
* 51 193
= 23688 193
imp 56 23689
all 23690
* 51 0
= 23692 0
ind 56
mul0 51
law 23695
mp 23693 23694 23696
* 51 6
= 23698 1
+ 55 51
+ 245 51
= 23701 1
+ 55 0
s 23703
+ 245 0
s 23705
= 23706 1
s 55
= 246 193
refl 23708
law 23710
subst 23709 55 1 2143 23711
= 23706 193
add0 55
law 23714
refl 23704
law 23716
subst 23713 23703 55 23715 23717
subst 23707 23708 193 23712 23718
addS 55 0
law 23720
subst 23702 23704 193 23719 23721
mulS 51 1
law 23723
subst 23699 23700 193 23722 23724
intro 23725
gen 23726
mp 23691 23697 23727
mp 57 23687 23728
intro 23729
= 7223 1
+ 4700 1
+ 23381 5
= 23733 1
= 23733 13
refl 23732
law 23736
subst 23735 4700 0 23386 23737
subst 23734 2 1 23360 23738
mulS 1 0
law 23740
subst 23731 23732 1 23739 23741
gen 23742
mp 54 23730 23743
intro 23744
* 0 193
= 23746 0
imp 49 23747
all 23748
* 0 0
= 23750 0
ind 49
mul0 0
law 23753
mp 23751 23752 23754
* 0 6
= 23756 1
+ 48 0
+ 23581 0
= 23759 1
add0 48
law 23761
subst 23760 48 0 2143 23762
mulS 0 1
law 23764
subst 23757 23758 0 23763 23765
intro 23766
gen 23767
mp 23749 23755 23768
mp 50 23745 23769
intro 23770
= 113 25
imp 23772 6068
= 128 8
imp 23774 22109
all 23775
spec 40 17 2143
spec 23776 5 23777
spec 23773 1 23778
= 135 1
= 22669 1
spec 14 5 19610
subst 23781 13 8 23782 2143
subst 23780 42 8 23783 22705
mp 36 23779 23784
intro 23785
gen 23786
gen 23787
gen 23788
mp 47 23771 23789
intro 23790
+ 17 193
= 23792 22380
imp 23793 37
imp 38 23794
all 23795
= 6961 19614
imp 23797 104
ind 38
subst 23340 19614 1 19618 2143
subst 6601 6961 1 23800 22630
intro 23801
mp 23798 23799 23802
= 22665 9
inj 25 8
law 23805
+ 112 6
= 23807 1
subst 23808 22380 9 22398 2143
= 1 23807
addS 17 1
law 23811
refl 23792
law 23813
subst 23810 23792 22665 23812 23814
subst 22667 23792 9 23809 23815
mp 23804 23806 23816
mp 36 2143 23817
intro 23818
intro 23819
gen 23820
mp 23796 23803 23821
gen 23822
gen 23823
mp 41 23791 23824
intro 23825
+ 112 18
= 23827 1
+ 8229 5
= 23829 1
+ 17104 1
+ 17 112
+ 23832 1
= 23833 17789
spec 17054 17 17055
spec 23834 1 23835
= 23829 13
spec 14987 5 14988
refl 19
law 23839
subst 23837 18 17104 23838 23840
subst 23830 23831 31 23836 23841
= 1 23829
+ 8229 1
= 23844 17788
spec 9582 5 9583
spec 23845 1 23846
subst 23843 19 20 23847 23840
subst 23828 19 31 23842 23848
gen 23849
gen 23850
gen 23851
mp 35 23826 23852
intro 23853
+ 17 13
+ 135 17
= 1 23856
spec 9582 1 9583
spec 17053 5 23858
refl 26
law 23860
subst 23857 26 23855 23859 23861
= 23827 113
refl 20
law 23864
subst 23863 8 13 17332 23865
subst 23828 23855 26 23862 23866
subst 23830 20 26 23867 23847
gen 23868
gen 23869
gen 23870
mp 30 23854 23871
intro 23872
+ 18 193
+ 17 22380
= 23874 23875
imp 21 23876
all 23877
+ 8 0
+ 5 19614
= 23879 23880
ind 21
+ 18 0
= 23883 1
= 18 25
= 1 6961
refl 19614
law 23887
subst 23886 19614 1 19618 23888
subst 23885 1 19614 23889 6779
add0 8
law 23891
subst 23884 8 23880 23890 23892
mp 23881 23882 23893
+ 8229 6
= 23895 1
s 19
s 23829
= 23898 1
s 20
s 23827
= 23901 1
+ 17 9
+ 112 22393
= 23904 113
refl 23903
law 23906
subst 23905 9 22380 22401 23907
= 1 23904
addS 17 8
law 23910
subst 23909 23903 23900 23911 23907
subst 23902 23903 23875 23908 23912
= 23898 193
refl 23897
law 23915
subst 23914 19 20 2143 23916
subst 23899 23900 23875 23913 23917
addS 18 1
law 23919
subst 23896 23897 23875 23918 23920
intro 23921
gen 23922
mp 23878 23894 23923
gen 23924
gen 23925
mp 24 23873 23926
intro 23927
= 22380 19556
imp 14 23929
all 23930
= 19614 2
ind 14
= 1 13209
refl 2
law 23935
subst 23934 2 1 23360 23936
subst 23338 1 2 23937 19618
mp 23932 23933 23938
s 13
= 1 19559
spec 11 1 2143
spec 10 5 23942
subst 23941 19556 23940 23943 19630
= 22393 193
refl 9
law 23946
subst 23945 8 13 2143 23947
subst 22394 23940 19556 23944 23948
subst 22626 9 19556 23949 22398
intro 23950
gen 23951
mp 23931 23939 23952
gen 23953
mp 16 23928 23954
intro 23955
+ 6 193
s 22380
= 23957 23958
imp 10 23959
all 23960
+ 193 0
= 23962 19615
ind 10
+ 6 0
= 23965 1
subst 22568 1 19614 23889 22590
add0 193
law 23968
subst 23966 193 19615 23967 23969
mp 23963 23964 23970
+ 168 6
= 23972 1
s 7
s 19562
= 23975 1
s 9
s 22393
= 23978 193
refl 23977
law 23980
subst 23979 9 22380 22401 23981
= 23975 193
refl 23974
law 23984
subst 23983 7 9 2143 23985
subst 23976 23977 23958 23982 23986
addS 6 1
law 23988
subst 23973 23974 23958 23987 23989
intro 23990
gen 23991
mp 23961 23971 23992
gen 23993
mp 12 23956 23994
intro 23995
+ 0 193
= 23997 193
imp 3 23998
all 23999
+ 0 0
= 24001 0
ind 3
mp 24002 24003 6863
+ 0 6
= 24005 1
s 2
s 13209
= 24008 193
refl 24007
law 24010
subst 24009 2 1 2143 24011
addS 0 1
law 24013
subst 24006 24007 193 24012 24014
intro 24015
gen 24016
mp 24000 24004 24017
mp 4 23996 24018"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 1 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n1 + n3) = n0) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n1 + n3) = n0) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n2) = n4))))))))))) → (∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)))))))) :=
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
