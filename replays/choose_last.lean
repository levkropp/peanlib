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
= 3 0
bot
imp 4 5
all 6
imp 7 5
z
s 9
= 10 9
imp 8 11
+ 0 2
= 13 0
imp 14 5
all 15
imp 16 5
v n4
v n3
+ 18 19
= 20 18
s 10
+ 22 2
* 10 0
s 24
= 23 25
imp 26 5
all 27
imp 28 5
v n2
* 2 25
+ 31 10
= 30 32
imp 33 5
all 34
imp 35 5
imp 36 5
imp 29 37
imp 38 5
s 30
+ 40 2
v n9
= 41 42
imp 43 5
all 44
imp 45 5
* 40 19
s 47
= 3 48
imp 49 5
all 50
imp 51 5
* 2 48
+ 53 0
= 18 54
imp 55 5
all 56
imp 57 5
imp 58 5
imp 52 59
imp 60 5
* 40 0
s 62
+ 63 2
s 40
* 65 19
s 66
= 64 67
imp 68 5
all 69
imp 70 5
* 2 67
+ 72 62
= 18 73
imp 74 5
all 75
imp 76 5
imp 77 5
imp 71 78
imp 79 5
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
imp 92 5
all 93
imp 94 5
* 2 91
+ 96 85
= 30 97
imp 98 5
all 99
imp 100 5
imp 101 5
imp 95 102
imp 103 5
imp 104 5
imp 84 105
imp 106 5
imp 107 5
imp 39 108
imp 109 5
imp 110 5
all 111
imp 112 5
imp 113 5
all 114
imp 115 5
s 18
+ 117 2
= 118 91
imp 119 5
all 120
imp 121 5
+ 96 18
= 30 123
imp 124 5
all 125
imp 126 5
imp 127 5
imp 122 128
imp 129 5
imp 130 5
imp 84 131
imp 132 5
imp 133 5
imp 39 134
imp 135 5
imp 136 5
all 137
imp 138 5
imp 139 5
all 140
imp 141 5
v n8
= 41 143
imp 144 5
all 145
imp 146 5
imp 147 81
all 148
all 149
s 19
+ 151 2
v n6
s 153
* 154 0
s 155
= 152 156
imp 157 5
all 158
imp 159 5
* 2 156
+ 161 19
= 30 162
imp 163 5
all 164
imp 165 5
imp 166 5
imp 160 167
imp 168 5
imp 169 5
imp 150 170
imp 171 5
imp 172 5
imp 39 173
imp 174 5
imp 175 5
all 176
imp 177 5
imp 178 5
all 179
imp 180 5
* 0 2
* 182 10
= 183 30
imp 184 5
imp 181 185
imp 186 5
imp 187 5
imp 142 188
imp 189 5
imp 190 5
imp 116 191
imp 192 5
imp 193 5
imp 21 194
imp 195 5
imp 196 5
all 197
imp 198 5
imp 199 5
all 200
imp 201 5
imp 202 5
all 203
imp 204 5
imp 205 5
all 206
imp 207 5
imp 17 208
imp 209 5
imp 12 210
imp 211 5
all 212"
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
= 169 17
imp 1119 89
all 1120
imp 1121 89
= 51 0
imp 1122 1123
= 25 17
imp 1125 89
all 1126
imp 1127 89
= 875 420
= 885 924
imp 1130 89
all 1131
imp 1132 89
+ 929 420
= 17 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
imp 1133 1139
imp 1140 89
imp 1141 89
imp 921 1142
imp 1143 89
imp 1144 89
imp 232 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
* 59 51
= 1154 17
imp 1155 89
imp 983 1156
imp 1157 89
imp 1158 89
imp 949 1159
imp 1160 89
imp 1161 89
imp 1153 1162
imp 1163 89
imp 1164 89
imp 1129 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 1128 1179
imp 1180 89
imp 1124 1181
imp 1182 89
* 52 51
= 1184 1
+ 5 0
= 1186 5
+ 17 0
= 1188 17
= 169 575
imp 1190 89
all 1191
imp 1192 89
imp 1193 271
all 1194
all 1195
* 619 5
s 1197
= 618 1198
imp 1199 89
all 1200
imp 1201 89
* 1 1198
+ 1203 127
= 17 1204
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
imp 1202 1209
imp 1210 89
imp 1211 89
imp 1196 1212
imp 1213 89
imp 1214 89
imp 232 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
= 721 219
imp 1224 89
all 1225
imp 1226 89
+ 224 112
= 17 1228
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
imp 1227 1233
imp 1234 89
imp 1235 89
imp 274 1236
imp 1237 89
imp 1238 89
imp 232 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
= 1154 5
= 721 112
imp 1249 89
all 1250
imp 1251 89
imp 1252 1123
= 113 112
imp 1254 89
all 1255
imp 1256 89
+ 568 112
= 1258 568
= 618 888
imp 1260 89
all 1261
imp 1262 89
+ 893 127
= 17 1264
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
imp 1263 1269
imp 1270 89
imp 1271 89
imp 884 1272
imp 1273 89
imp 1274 89
imp 232 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 1159
imp 1284 89
imp 1285 89
imp 913 1286
imp 1287 89
imp 1288 89
imp 1259 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1257 1303
imp 1304 89
imp 1253 1305
imp 1306 89
imp 1248 1307
imp 1247 1308
imp 1223 1309
imp 1223 1310
imp 1189 1311
+ 112 0
= 1313 112
= 885 958
imp 1315 89
all 1316
imp 1317 89
+ 963 420
= 17 1319
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
imp 1318 1324
imp 1325 89
imp 1326 89
imp 956 1327
imp 1328 89
imp 1329 89
imp 232 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
= 618 958
imp 1339 89
all 1340
imp 1341 89
+ 963 127
= 17 1343
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 1342 1348
imp 1349 89
imp 1350 89
imp 956 1351
imp 1352 89
imp 1353 89
imp 232 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
= 618 127
imp 1363 89
all 1364
imp 1365 89
imp 1366 1123
= 128 127
imp 1368 89
all 1369
imp 1370 89
+ 575 112
= 1372 575
= 169 1046
imp 1374 89
all 1375
imp 1376 89
imp 1377 271
all 1378
all 1379
s 914
* 1381 5
s 1382
= 885 1383
imp 1384 89
all 1385
imp 1386 89
* 1 1383
+ 1388 420
= 17 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1387 1394
imp 1395 89
imp 1396 89
imp 1380 1397
imp 1398 89
imp 1399 89
imp 232 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
= 618 1383
imp 1409 89
all 1410
imp 1411 89
+ 1388 127
= 17 1413
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1412 1418
imp 1419 89
imp 1420 89
imp 1380 1421
imp 1422 89
imp 1423 89
imp 232 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1432 1159
imp 1433 89
imp 1434 89
imp 1408 1435
imp 1436 89
imp 1437 89
imp 1373 1438
imp 1439 89
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1371 1452
imp 1453 89
imp 1367 1454
imp 1455 89
imp 1155 1456
imp 1247 1457
imp 1362 1458
imp 1338 1459
imp 1314 1460
all 1461
+ 127 0
= 1463 127
= 169 779
imp 1465 89
all 1466
imp 1467 89
imp 1468 271
all 1469
all 1470
* 986 5
s 1472
= 885 1473
imp 1474 89
all 1475
imp 1476 89
* 1 1473
+ 1478 420
= 17 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
imp 1477 1484
imp 1485 89
imp 1486 89
imp 1471 1487
imp 1488 89
imp 1489 89
imp 232 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
= 618 1473
imp 1499 89
all 1500
imp 1501 89
+ 1478 127
= 17 1503
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 1502 1508
imp 1509 89
imp 1510 89
imp 1471 1511
imp 1512 89
imp 1513 89
imp 232 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
= 885 420
imp 1523 89
all 1524
imp 1525 89
imp 1526 1123
+ 420 1
= 1528 420
imp 1529 89
all 1530
imp 1531 89
+ 746 112
= 1533 746
= 169 1009
imp 1535 89
all 1536
imp 1537 89
imp 1538 271
all 1539
all 1540
s 877
* 1542 5
s 1543
= 885 1544
imp 1545 89
all 1546
imp 1547 89
* 1 1544
+ 1549 420
= 17 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1548 1555
imp 1556 89
imp 1557 89
imp 1541 1558
imp 1559 89
imp 1560 89
imp 232 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
= 618 1544
imp 1570 89
all 1571
imp 1572 89
+ 1549 127
= 17 1574
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
imp 1573 1579
imp 1580 89
imp 1581 89
imp 1541 1582
imp 1583 89
imp 1584 89
imp 232 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 1159
imp 1594 89
imp 1595 89
imp 1569 1596
imp 1597 89
imp 1598 89
imp 1534 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1532 1613
imp 1614 89
imp 1527 1615
imp 1616 89
imp 1155 1617
imp 1247 1618
imp 1522 1619
imp 1498 1620
imp 1464 1621
all 1622
all 1623
+ 829 1
= 1625 568
imp 1626 89
all 1627
imp 1628 89
imp 1629 1123
= 994 568
imp 1631 89
all 1632
imp 1633 89
= 999 779
= 885 1049
imp 1636 89
all 1637
imp 1638 89
+ 1054 420
= 17 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 1639 1645
imp 1646 89
imp 1647 89
imp 1045 1648
imp 1649 89
imp 1650 89
imp 232 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1074 1159
imp 1660 89
imp 1661 89
imp 1659 1662
imp 1663 89
imp 1664 89
imp 1635 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1634 1679
imp 1680 89
imp 1630 1681
imp 1682 89
imp 1155 1683
imp 983 1684
imp 949 1685
imp 1153 1686
imp 1129 1687
all 1688
all 1689
all 1690
= 987 575
imp 1692 89
all 1693
imp 1694 89
imp 1695 992
+ 575 1
= 1697 575
imp 1698 89
all 1699
imp 1700 89
+ 914 112
= 1702 914
= 618 1012
imp 1704 89
all 1705
imp 1706 89
+ 1017 127
= 17 1708
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
imp 1707 1713
imp 1714 89
imp 1715 89
imp 1008 1716
imp 1717 89
imp 1718 89
imp 232 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 1080
imp 1728 89
imp 1729 89
imp 1037 1730
imp 1731 89
imp 1732 89
imp 1703 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1701 1747
imp 1748 89
imp 1696 1749
imp 1750 89
imp 985 1751
imp 983 1752
imp 1283 1753
imp 913 1754
imp 1259 1755
all 1756
all 1757
all 1758
all 1759
= 875 575
+ 922 1
= 1762 568
imp 1763 89
all 1764
imp 1765 89
imp 1766 992
= 994 746
imp 1768 89
all 1769
imp 1770 89
= 999 877
v n16
= 169 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 271
all 1778
all 1779
s 1038
* 1781 5
s 1782
= 885 1783
imp 1784 89
all 1785
imp 1786 89
* 1 1783
+ 1788 420
= 17 1789
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
imp 1787 1794
imp 1795 89
imp 1796 89
imp 1780 1797
imp 1798 89
imp 1799 89
imp 232 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 1083
imp 1809 89
imp 1810 89
imp 1772 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1771 1825
imp 1826 89
imp 1767 1827
imp 1828 89
imp 985 1829
imp 983 1830
imp 949 1831
imp 1408 1832
imp 1761 1833
all 1834
all 1835
all 1836
all 1837
all 1838
spec 1115 5 1117
spec 1839 5 1840
spec 1760 51 1841
spec 1691 0 1842
spec 1624 1 1843
spec 1462 1 1844
spec 1312 51 1845
add0 5
law 1847
mp 1187 1846 1848
mp 828 1849 1117
mp 828 1850 1117
mp 286 1851 1117
* 5 51
* 1853 51
= 1854 1
spec 53 1 1117
= 1854 52
refl 1184
law 1858
subst 1857 52 1 1856 1859
subst 1855 52 1 1856 1860
mp 1185 1852 1861
mp 1183 1117 1862
intro 1863
gen 1864
mp 872 1118 1865
intro 1866
dne 1867
gen 1868
intro 1869
spec 181 568 1117
= 1762 575
imp 1872 89
all 1873
imp 1874 89
= 1697 5
imp 1876 89
all 1877
imp 1878 89
= 1762 5
imp 1880 89
all 1881
imp 1882 89
imp 1879 1883
imp 1875 1884
+ 886 1
= 1886 17
imp 1887 89
all 1888
imp 1889 89
= 1886 5
imp 1891 89
all 1892
imp 1893 89
imp 108 1894
imp 1890 1895
all 1896
spec 125 829 1117
spec 1897 420 1898
spec 1885 568 1899
mp 991 1900 1117
spec 996 112 1117
mp 876 1902 1117
intro 1903
mp 998 1901 1904
mp 1695 1871 1905
intro 1906
dne 1907
intro 1908
mp 993 1117 1909
+ 746 568
= 1911 779
= 721 888
imp 1913 89
all 1914
imp 1915 89
+ 893 112
= 17 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 1916 1922
imp 1923 89
imp 1924 89
imp 884 1925
imp 1926 89
imp 1927 89
imp 232 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
* 59 575
= 1937 17
imp 1938 89
imp 1936 1939
imp 1940 89
imp 1941 89
imp 1593 1942
imp 1943 89
imp 1944 89
imp 1659 1945
imp 1946 89
imp 1947 89
imp 1912 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
spec 1098 112 1117
+ 575 420
= 1961 746
= 987 1544
imp 1963 89
all 1964
imp 1965 89
+ 1549 575
= 17 1967
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 1966 1972
imp 1973 89
imp 1974 89
imp 1541 1975
imp 1976 89
imp 1977 89
imp 232 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
= 721 924
imp 1987 89
all 1988
imp 1989 89
+ 929 112
= 17 1991
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 1990 1996
imp 1997 89
imp 1998 89
imp 921 1999
imp 2000 89
imp 2001 89
imp 232 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
* 59 568
= 2011 127
imp 2012 89
imp 2010 2013
imp 2014 89
imp 2015 89
imp 1432 2016
imp 2017 89
imp 2018 89
imp 1986 2019
imp 2020 89
imp 2021 89
imp 1962 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
spec 1957 17 1117
+ 568 127
= 2032 575
= 1625 1383
imp 2034 89
all 2035
imp 2036 89
+ 1388 568
= 17 2038
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 2037 2043
imp 2044 89
imp 2045 89
imp 1380 2046
imp 2047 89
imp 2048 89
imp 232 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
= 721 1473
imp 2058 89
all 2059
imp 2060 89
+ 1478 112
= 17 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
imp 2061 2067
imp 2068 89
imp 2069 89
imp 1471 2070
imp 2071 89
imp 2072 89
imp 232 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
* 70 420
= 2082 112
imp 2083 89
imp 2081 2084
imp 2085 89
imp 2086 89
imp 913 2087
imp 2088 89
imp 2089 89
imp 2057 2090
imp 2091 89
imp 2092 89
imp 2033 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
spec 2028 5 1117
imp 985 89
imp 983 2100
imp 2101 89
imp 2102 89
imp 949 2103
imp 2104 89
imp 2105 89
imp 913 2106
imp 2107 89
imp 2108 89
imp 876 2109
imp 2110 89
spec 2096 1 1117
mp 876 1117 1117
mp 913 1117 1117
mp 949 1117 1117
mp 983 1117 1117
mp 985 2116 1117
intro 2117
mp 2102 2115 2118
intro 2119
mp 2105 2114 2120
intro 2121
mp 2108 2113 2122
intro 2123
mp 2111 2112 2124
intro 2125
mp 2098 2099 2126
intro 2127
mp 2030 2031 2128
intro 2129
mp 1959 1960 2130
intro 2131
intro 2132
mp 1101 1910 2133
intro 2134
intro 2135
intro 2136
intro 2137
intro 2138
intro 2139
gen 2140
gen 2141
gen 2142
gen 2143
gen 2144
gen 2145
gen 2146
mp 1116 1870 2147
intro 2148
= 721 842
imp 2150 89
all 2151
imp 2152 89
+ 847 112
= 17 2154
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
imp 2153 2159
imp 2160 89
imp 2161 89
imp 836 2162
imp 2163 89
imp 2164 89
imp 232 2165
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
imp 873 2176
all 2177
imp 1247 89
all 2179
imp 2180 89
ind 873
spec 2179 51 1117
mp 286 2183 1117
intro 2184
mp 2181 2182 2185
= 169 986
imp 2187 89
all 2188
imp 2189 89
imp 2190 271
all 2191
all 2192
s 619
* 2194 5
s 2195
= 721 2196
imp 2197 89
all 2198
imp 2199 89
* 1 2196
+ 2201 112
= 17 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 2200 2207
imp 2208 89
imp 2209 89
imp 2193 2210
imp 2211 89
imp 2212 89
imp 232 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
spec 2222 58 1117
= 721 1198
imp 2226 89
all 2227
imp 2228 89
+ 1203 112
= 17 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2229 2235
imp 2236 89
imp 2237 89
imp 1196 2238
imp 2239 89
imp 2240 89
imp 232 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
* 619 112
s 2250
+ 2251 1
= 2252 2196
imp 2253 89
all 2254
imp 2255 89
+ 2201 2250
= 17 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2256 2262
imp 2263 89
imp 2264 89
imp 2193 2265
imp 2266 89
imp 2267 89
imp 232 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2249 2276
spec 869 5 1117
spec 2277 1 2278
mp 828 2279 1117
mp 867 2225 2280
intro 2281
mp 2224 1117 2282
intro 2283
gen 2284
mp 872 1117 2285
intro 2286
dne 2287
intro 2288
gen 2289
mp 2178 2186 2290
mp 874 2149 2291
intro 2292
* 619 127
s 2294
+ 2295 1
= 2296 2196
imp 2297 89
all 2298
imp 2299 89
+ 2201 2294
= 17 2301
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 2300 2306
imp 2307 89
imp 2308 89
imp 2193 2309
imp 2310 89
imp 2311 89
imp 232 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
= 169 922
imp 2321 89
all 2322
imp 2323 89
imp 2324 271
all 2325
all 2326
* 829 420
s 2328
+ 2329 1
s 829
* 2331 5
s 2332
= 2330 2333
imp 2334 89
all 2335
imp 2336 89
* 1 2333
+ 2338 2328
= 17 2339
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 2337 2344
imp 2345 89
imp 2346 89
imp 2327 2347
imp 2348 89
imp 2349 89
imp 232 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
= 7 437
imp 2359 89
all 2360
imp 2361 89
* 1 437
+ 2363 5
= 568 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 2362 2369
imp 2370 89
imp 2371 251
imp 2324 2372
all 2373
all 2374
imp 2375 89
imp 2346 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
all 2382
s 986
* 2384 5
s 2385
= 721 2386
imp 2387 89
all 2388
imp 2389 89
* 1 2386
+ 2391 112
= 17 2392
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
imp 2390 2397
imp 2398 89
= 169 886
imp 2400 89
all 2401
imp 2402 89
imp 584 251
imp 2403 2404
all 2405
all 2406
imp 2407 89
imp 2399 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
* 354 17
= 779 748
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 745 2422
imp 2423 89
imp 2424 251
imp 739 2425
all 2426
all 2427
imp 2428 89
imp 735 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
all 2437
all 2438
spec 771 5 1117
spec 2439 1 2440
spec 769 354 2441
spec 2416 2417 2442
imp 2403 271
all 2444
all 2445
* 986 568
s 2447
+ 2448 1
= 2449 2386
imp 2450 89
all 2451
imp 2452 89
+ 2391 2447
= 17 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 2453 2459
imp 2460 89
imp 2461 89
imp 2446 2462
imp 2463 89
imp 2464 89
imp 232 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
= 169 1381
imp 2474 89
all 2475
imp 2476 89
imp 2477 271
all 2478
all 2479
* 922 575
s 2481
+ 2482 1
s 922
* 2484 5
s 2485
= 2483 2486
imp 2487 89
all 2488
imp 2489 89
* 1 2486
+ 2491 2481
= 17 2492
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 2490 2497
imp 2498 89
imp 2499 89
imp 2480 2500
imp 2501 89
imp 2502 89
imp 232 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
= 112 225
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
imp 223 2516
imp 2517 89
= 420 244
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
imp 242 2523
imp 2524 89
= 420 263
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
imp 261 2530
imp 2531 89
imp 2525 2532
imp 2403 2533
all 2534
all 2535
= 112 2454
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 2453 2541
imp 2542 89
imp 2543 89
imp 2536 2544
imp 2545 89
imp 2546 89
imp 2518 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
spec 2509 5 1117
spec 2550 1 1117
* 51 112
s 2555
= 217 2556
imp 2557 89
all 2558
imp 2559 89
* 1 2556
+ 2561 51
= 127 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 2560 2567
imp 2568 89
= 287 829
imp 2570 89
all 2571
imp 2572 89
= 287 986
imp 2574 89
all 2575
imp 2576 89
* 51 127
s 2578
= 7 2579
imp 2580 89
all 2581
imp 2582 89
* 1 2579
+ 2584 5
= 420 2585
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
imp 2583 2590
imp 2591 89
* 51 17
s 2593
= 7 2594
imp 2595 89
all 2596
imp 2597 89
* 1 2594
+ 2599 5
= 112 2600
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 2598 2605
imp 2606 89
imp 2592 2607
imp 2577 2608
spec 2374 0 1117
spec 2609 51 2610
spec 291 420 1117
mp 2573 2611 2612
mp 2569 2613 1117
mp 232 1117 2614
= 5 575
imp 2616 89
* 255 420
s 2618
= 254 2619
imp 2620 89
all 2621
imp 2622 89
* 1 2619
+ 2624 252
= 568 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 2623 2630
imp 2631 89
+ 255 1
= 2633 922
imp 2634 89
all 2635
imp 2636 89
s 354
+ 2638 1
= 2639 886
imp 2640 89
all 2641
imp 2642 89
* 2638 568
s 2644
= 7 2645
imp 2646 89
all 2647
imp 2648 89
* 1 2645
+ 2650 5
= 575 2651
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
imp 2649 2656
imp 2657 89
* 2638 127
s 2659
= 7 2660
imp 2661 89
all 2662
imp 2663 89
* 1 2660
+ 2665 5
= 420 2666
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
imp 2664 2671
imp 2672 89
imp 2658 2673
imp 2643 2674
imp 755 2371
imp 2477 2676
all 2677
spec 2678 6 1117
spec 2675 58 2679
= 721 5
imp 2681 89
all 2682
imp 2683 89
= 2639 6
imp 2685 89
all 2686
imp 2687 89
imp 2684 2688
spec 175 6 1117
spec 2689 575 2690
mp 953 2691 1117
mp 2637 2680 2692
= 721 779
imp 2694 89
all 2695
imp 2696 89
* 354 568
s 2698
= 7 2699
imp 2700 89
all 2701
imp 2702 89
* 1 2699
+ 2704 5
= 575 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2703 2710
imp 2711 89
* 354 5
s 2713
+ 2714 1
= 2715 2645
imp 2716 89
all 2717
imp 2718 89
+ 2650 2713
= 575 2720
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
imp 2719 2725
imp 2726 89
imp 2712 2727
imp 2697 2728
* 255 575
s 2730
= 254 2731
imp 2732 89
all 2733
imp 2734 89
* 1 2731
+ 2736 252
= 746 2737
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
imp 2735 2742
imp 2743 89
imp 755 2744
imp 918 2745
all 2746
spec 2747 5 1117
spec 2729 1 2748
mp 953 2749 1117
all 2678
= 169 1542
imp 2752 89
all 2753
imp 2754 89
imp 2755 789
all 2756
all 2757
= 721 886
imp 2759 89
all 2760
imp 2761 89
imp 680 2712
imp 2762 2763
imp 2758 2764
= 169 1047
imp 2766 89
all 2767
imp 2768 89
* 168 779
s 2770
= 7 2771
imp 2772 89
all 2773
imp 2774 89
* 1 2771
+ 2776 5
= 914 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 2775 2782
imp 2783 89
imp 2784 755
imp 2769 2785
all 2786
all 2787
imp 2371 755
imp 2477 2789
imp 2788 2790
all 2791
* 168 914
s 2793
= 7 2794
imp 2795 89
all 2796
imp 2797 89
* 1 2794
+ 2799 5
= 877 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 2798 2805
imp 2806 89
imp 2807 788
imp 567 2808
all 2809
all 2810
imp 584 788
imp 796 2812
imp 2811 2813
all 2814
all 2815
* 168 877
s 2817
= 7 2818
imp 2819 89
all 2820
imp 2821 89
* 1 2818
+ 2823 5
= 1046 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2822 2829
imp 2830 89
= 914 577
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
imp 574 2836
imp 2837 89
imp 2831 2838
imp 567 2839
all 2840
all 2841
= 746 699
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 697 2847
imp 2848 89
imp 2849 2784
imp 796 2850
imp 2842 2851
all 2852
all 2853
all 2854
* 168 1046
s 2856
= 7 2857
imp 2858 89
all 2859
imp 2860 89
* 1 2857
+ 2862 5
= 1009 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 2861 2868
imp 2869 89
imp 2870 584
imp 567 2871
all 2872
all 2873
imp 803 2807
imp 796 2875
imp 2874 2876
all 2877
all 2878
all 2879
all 2880
= 1038 781
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
imp 778 2886
imp 2887 89
imp 2888 584
imp 567 2889
all 2890
all 2891
= 1046 577
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
imp 574 2897
imp 2898 89
imp 803 2899
imp 796 2900
imp 2892 2901
all 2902
all 2903
all 2904
all 2905
all 2906
spec 812 420 1117
spec 2907 127 2908
spec 2881 112 2909
spec 2855 17 2910
spec 2816 986 2911
spec 2792 5 2912
spec 2765 1 2913
mp 2751 2914 1117
mp 2324 2915 1117
mp 251 2916 1117
mp 2371 2750 2917
mp 2632 2693 2918
intro 2919
= 25 746
imp 2921 89
all 2922
imp 2923 89
= 17 1
imp 2925 89
imp 2926 2684
imp 121 2927
spec 210 5 1117
spec 2928 575 2929
= 721 6
imp 2931 89
all 2932
imp 2933 89
imp 2934 121
spec 323 5 1117
spec 2935 575 2936
mp 2324 2937 1117
mp 2924 2930 2938
mp 2617 2939 1117
mp 953 2920 2940
mp 270 1117 2941
intro 2942
* 6 17
s 2944
+ 2945 1
s 6
* 2947 127
s 2948
= 2946 2949
imp 2950 89
all 2951
imp 2952 89
* 1 2949
+ 2954 2944
= 420 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2953 2960
imp 2961 89
= 1 17
refl 5
law 2964
subst 2963 5 575 1117 2965
+ 888 1
s 886
* 2968 127
s 2969
= 2967 2970
imp 2971 89
all 2972
imp 2973 89
* 1 2970
+ 2975 887
= 420 2976
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
imp 2974 2981
imp 2982 89
* 922 112
s 2984
= 7 2985
imp 2986 89
all 2987
imp 2988 89
* 1 2985
+ 2990 5
= 127 2991
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 2989 2996
imp 2997 89
= 987 2985
imp 2999 89
all 3000
imp 3001 89
+ 2990 575
= 127 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 3002 3008
imp 3009 89
* 886 127
s 3011
= 1762 3012
imp 3013 89
all 3014
imp 3015 89
* 1 3012
+ 3017 746
= 420 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 3016 3023
imp 3024 89
= 7 3012
imp 3026 89
all 3027
imp 3028 89
+ 3017 5
= 420 3030
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 3029 3035
imp 3036 89
= 575 1
imp 3037 3038
imp 3025 3039
* 1381 420
s 3041
= 169 3042
imp 3043 89
all 3044
imp 3045 89
* 1 3042
+ 3047 17
= 568 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 3046 3053
imp 3054 89
= 7 3042
imp 3056 89
all 3057
imp 3058 89
+ 3047 5
= 568 3060
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 3059 3065
imp 3066 89
imp 3067 104
imp 3055 3068
all 3069
= 169 2699
imp 3071 89
all 3072
imp 3073 89
+ 2704 17
= 575 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 3074 3080
imp 3081 89
imp 2712 104
imp 3082 3083
all 3084
all 3085
= 746 518
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
imp 516 3091
imp 3092 89
= 746 673
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 672 3098
imp 3099 89
imp 3100 104
imp 3093 3101
all 3102
all 3103
all 3104
spec 686 112 1117
spec 3105 17 3106
spec 3086 575 3107
spec 3070 568 3108
spec 3040 1 3109
* 922 420
s 3111
= 987 3112
imp 3113 89
all 3114
imp 3115 89
* 1 3112
+ 3117 575
= 568 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3116 3123
imp 3124 89
= 1762 922
imp 3126 89
all 3127
imp 3128 89
= 1886 886
imp 3130 89
all 3131
imp 3132 89
* 886 568
s 3134
= 7 3135
imp 3136 89
all 3137
imp 3138 89
* 1 3135
+ 3140 5
= 575 3141
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
imp 3139 3146
imp 3147 89
imp 3148 3037
imp 3133 3149
spec 2678 575 1117
spec 3150 568 3151
spec 92 986 1117
mp 3129 3152 3153
mp 3125 3154 1117
mp 3010 3110 3155
= 169 481
imp 3157 89
all 3158
imp 3159 89
* 1 481
+ 3161 17
= 420 3162
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 3160 3167
imp 3168 89
subst 3169 5 575 1117 1117
mp 2998 3156 3170
subst 2983 568 1 3171 1117
subst 2962 575 5 2966 3172
mp 270 1117 3173
intro 3174
mp 2617 2943 3175
intro 3176
dne 3177
intro 3178
intro 3179
gen 3180
gen 3181
mp 2327 1117 3182
mp 2346 3183 1117
intro 3184
mp 2349 2615 3185
intro 3186
mp 2352 2554 3187
intro 3188
mp 2552 2553 3189
intro 3190
intro 3191
mp 2375 1117 1117
intro 3193
intro 3194
mp 2377 1117 3195
intro 3196
dne 3197
mp 2375 3192 3198
intro 3199
mp 2346 1117 1117
intro 3201
intro 3202
mp 2377 1117 3203
intro 3204
dne 3205
mp 2346 3200 3206
intro 3207
mp 2378 3208 1117
mp 2511 1117 3209
intro 3210
gen 3211
mp 2380 1117 3212
intro 3213
dne 3214
mp 2473 1117 3215
intro 3216
gen 3217
mp 2383 2443 3218
intro 3219
dne 3220
intro 3221
mp 735 1117 1117
intro 3223
intro 3224
mp 818 1117 3225
intro 3226
dne 3227
mp 735 3222 3228
intro 3229
mp 816 1117 1117
intro 3231
intro 3232
mp 818 1117 3233
intro 3234
dne 3235
mp 816 3230 3236
intro 3237
mp 819 1117 1117
intro 3239
intro 3240
mp 821 1117 3241
intro 3242
dne 3243
mp 819 3238 3244
intro 3245
mp 232 1117 1117
intro 3247
intro 3248
mp 821 1117 3249
intro 3250
dne 3251
mp 232 3246 3252
intro 3253
mp 822 3254 1117
mp 2358 1117 3255
intro 3256
gen 3257
mp 824 1117 3258
intro 3259
dne 3260
mp 2320 1117 3261
intro 3262
gen 3263
mp 827 1117 3264
intro 3265
dne 3266
intro 3267
gen 3268
gen 3269
mp 870 2293 3270
intro 3271
* 354 575
s 3273
= 7 3274
imp 3275 89
all 3276
imp 3277 89
* 1 3274
+ 3279 5
= 746 3280
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
imp 3278 3285
imp 3286 89
imp 3287 89
all 3288
imp 788 89
all 3290
imp 3291 89
= 914 244
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
imp 242 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
all 3302
spec 391 568 1117
spec 3303 420 3304
spec 3292 5 3305
= 169 3274
imp 3307 89
all 3308
imp 3309 89
+ 3279 17
= 746 3311
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 3310 3316
imp 3317 89
* 617 746
s 3319
= 7 3320
imp 3321 89
all 3322
imp 3323 89
* 1 3320
+ 3325 5
= 779 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 3324 3331
imp 3332 89
= 169 440
imp 3334 89
all 3335
imp 3336 89
* 1 440
+ 3338 17
= 568 3339
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
imp 3337 3344
imp 3345 89
= 7 440
imp 3347 89
all 3348
imp 3349 89
+ 3338 5
= 568 3351
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
imp 3350 3356
imp 3357 89
* 617 568
s 3359
= 169 3360
imp 3361 89
all 3362
imp 3363 89
* 1 3360
+ 3365 17
= 575 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 3364 3371
imp 3372 89
= 7 3360
imp 3374 89
all 3375
imp 3376 89
+ 3365 5
= 575 3378
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 3377 3383
imp 3384 89
imp 3385 104
imp 3373 3386
* 619 575
s 3388
= 169 3389
imp 3390 89
all 3391
imp 3392 89
* 1 3389
+ 3394 17
= 746 3395
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
imp 3393 3400
imp 3401 89
= 7 3389
imp 3403 89
all 3404
imp 3405 89
+ 3394 5
= 746 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 3406 3412
imp 3413 89
imp 3414 104
imp 3402 3415
all 3416
* 354 746
s 3418
= 169 3419
imp 3420 89
all 3421
imp 3422 89
* 1 3419
+ 3424 17
= 779 3425
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
imp 3423 3430
imp 3431 89
= 7 3419
imp 3433 89
all 3434
imp 3435 89
+ 3424 5
= 779 3437
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
imp 3436 3442
imp 3443 89
imp 3444 104
imp 3432 3445
all 3446
all 3447
= 914 518
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 516 3453
imp 3454 89
= 914 673
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 672 3460
imp 3461 89
imp 3462 104
imp 3455 3463
all 3464
all 3465
all 3466
spec 686 420 1117
spec 3467 127 3468
spec 3448 17 3469
spec 3417 1 3470
spec 3387 5 3471
= 721 127
imp 3473 89
all 3474
imp 3475 89
= 618 420
imp 3477 89
all 3478
imp 3479 89
imp 3333 3385
imp 3480 3481
imp 739 2785
all 3483
spec 3484 17 1117
spec 3482 1 3485
mp 3476 3486 1117
mp 3287 3487 1117
mp 3358 3472 3488
mp 3346 3489 1117
subst 3333 1 5 3490 1117
mp 3318 1117 3491
intro 3492
gen 3493
mp 3289 3306 3494
intro 3495
dne 3496
intro 3497
intro 3498
intro 3499
gen 3500
gen 3501
gen 3502
gen 3503
gen 3504
gen 3505
gen 3506
mp 813 3272 3507
intro 3508
imp 419 339
imp 300 3510
all 3511
+ 420 17
+ 3513 1
= 3514 5
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3512 3519
imp 3520 89
imp 3521 89
imp 300 3522
imp 3523 89
imp 3524 89
all 3525
+ 1258 1
= 3527 5
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
imp 342 3532
imp 3533 89
imp 3534 89
imp 300 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
spec 352 113 1117
spec 3540 5 3541
imp 788 251
imp 1193 3543
all 3544
all 3545
imp 3546 89
imp 1211 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 755 706
imp 739 3556
all 3557
all 3558
imp 3559 89
all 3560
= 1528 5
imp 3562 89
all 3563
imp 3564 89
= 8 420
imp 3566 89
all 3567
imp 3568 89
imp 3569 339
imp 300 3570
all 3571
= 994 5
imp 3573 89
all 3574
imp 3575 89
imp 788 706
imp 1193 3577
all 3578
all 3579
imp 3580 89
all 3581
imp 3582 89
imp 3576 3583
imp 3572 3584
imp 300 3585
imp 2784 706
imp 567 3587
all 3588
all 3589
imp 3590 89
all 3591
imp 3592 89
imp 1879 3593
imp 342 3594
imp 300 3595
all 3596
+ 746 1
= 3598 5
imp 3599 89
all 3600
imp 3601 89
= 877 577
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
imp 574 3607
imp 3608 89
imp 3609 706
imp 567 3610
all 3611
all 3612
imp 3613 89
all 3614
imp 3615 89
imp 3602 3616
imp 342 3617
imp 300 3618
all 3619
all 3620
spec 719 127 1117
spec 3621 112 3622
spec 3597 17 3623
spec 3586 1 3624
mp 300 3625 1117
mp 3512 3626 1117
= 1528 3513
imp 3628 89
all 3629
imp 3630 89
= 994 1258
imp 3632 89
all 3633
imp 3634 89
imp 3531 3576
imp 3635 3636
= 1697 17
imp 3638 89
all 3639
imp 3640 89
imp 108 1879
imp 3641 3642
all 3643
+ 127 5
spec 125 127 1117
spec 3644 3645 3646
spec 3637 1 3647
= 3645 3645
spec 3629 5 1117
refl 3645
law 3651
mp 3649 3650 3652
intro 3653
mp 3631 3648 3654
mp 3518 3655 1117
mp 3565 3627 3656
imp 2784 251
imp 953 3658
all 3659
all 3660
imp 3661 89
imp 1326 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
= 618 2251
imp 3671 89
all 3672
imp 3673 89
* 1 2251
+ 3675 127
= 5 3676
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
imp 3674 3681
imp 3682 89
= 127 2364
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
imp 2362 3688
imp 3689 89
= 112 2364
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 2362 3695
imp 3696 89
imp 3690 3697
imp 1193 3698
all 3699
all 3700
imp 3701 89
imp 3683 3702
imp 3703 89
imp 3704 89
all 3705
imp 3569 472
imp 300 3707
all 3708
= 8 568
imp 3710 89
all 3711
imp 3712 89
imp 3713 553
imp 300 3714
all 3715
* 829 127
s 3717
= 169 3718
imp 3719 89
all 3720
imp 3721 89
* 1 3718
+ 3723 17
= 5 3724
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
imp 3722 3729
imp 3730 89
= 420 577
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
imp 574 3736
imp 3737 89
imp 3738 591
imp 953 3739
all 3740
all 3741
imp 3742 89
imp 3731 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 335 3748
imp 3716 3749
imp 549 3750
imp 335 424
imp 300 3752
all 3753
= 5 3339
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3337 3759
imp 3760 89
= 568 748
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
imp 745 3766
imp 3767 89
= 112 748
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
imp 745 3773
imp 3774 89
imp 3768 3775
imp 567 3776
all 3777
all 3778
imp 3779 89
imp 3761 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 419 3785
imp 3754 3786
imp 415 3787
all 3788
spec 607 1 1117
spec 606 5 3790
spec 3789 112 3791
spec 3751 17 3792
mp 296 3793 1117
mp 3709 3794 1117
= 3527 17
imp 3796 89
all 3797
imp 3798 89
= 113 1258
imp 3800 89
all 3801
imp 3802 89
+ 575 127
= 128 3804
imp 3805 89
all 3806
imp 3807 89
+ 3804 1
= 3809 5
imp 3810 89
all 3811
imp 3812 89
imp 3813 691
imp 3808 3814
= 1528 17
imp 3816 89
all 3817
imp 3818 89
imp 108 3565
imp 3819 3820
all 3821
spec 125 17 1117
spec 3822 3513 3823
spec 3815 5 3824
+ 17 420
= 3826 3513
spec 3801 420 1117
+ 1 112
= 113 3829
spec 15 17 1117
spec 3830 420 3831
mp 3827 3828 3832
intro 3833
mp 3803 3825 3834
mp 3799 3835 1117
mp 117 3795 3836
= 1625 1473
imp 3838 89
all 3839
imp 3840 89
+ 1478 568
= 17 3842
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 3841 3847
imp 3848 89
imp 2807 251
imp 1468 3850
all 3851
all 3852
imp 3853 89
imp 3849 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
spec 3860 1 1117
imp 788 3697
imp 1193 3864
all 3865
all 3866
imp 3867 89
imp 3683 3868
imp 3869 89
spec 3665 17 1117
mp 3683 1117 1117
= 721 746
imp 3873 89
all 3874
imp 3875 89
= 420 2705
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 2703 3881
imp 3882 89
= 127 2705
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
imp 2703 3888
imp 3889 89
imp 3883 3890
imp 3876 3891
= 420 748
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
imp 745 3897
imp 3898 89
imp 3768 3899
imp 1468 3900
all 3901
spec 3902 5 1117
spec 3892 1 3903
mp 1193 3904 1117
* 354 779
s 3906
= 7 3907
imp 3908 89
all 3909
imp 3910 89
* 1 3907
+ 3912 5
= 914 3913
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
imp 3911 3918
imp 3919 89
imp 3920 3883
imp 3876 3921
imp 2807 3768
imp 1468 3923
all 3924
spec 3925 5 1117
spec 3922 1 3926
mp 1193 3927 1117
mp 788 3928 1117
mp 3690 3905 3929
intro 3930
intro 3931
gen 3932
gen 3933
mp 3867 3872 3934
intro 3935
mp 3870 3871 3936
intro 3937
mp 3667 3863 3938
intro 3939
intro 3940
mp 3701 1117 1117
intro 3942
intro 3943
mp 3703 1117 3944
intro 3945
dne 3946
mp 3701 3941 3947
intro 3948
intro 3872
intro 3950
mp 3703 1117 3951
intro 3952
dne 3953
mp 3683 3949 3954
intro 3955
mp 3704 3956 1117
mp 3862 1117 3957
intro 3958
gen 3959
mp 3706 3837 3960
intro 3961
dne 3962
mp 3670 1117 3963
intro 3964
gen 3965
mp 3561 3657 3966
intro 3967
dne 3968
intro 3969
mp 3518 1117 1117
intro 3971
intro 3972
mp 3520 1117 3973
intro 3974
dne 3975
mp 3518 3970 3976
intro 3977
mp 3512 1117 1117
intro 3979
intro 3980
mp 3520 1117 3981
intro 3982
dne 3983
mp 3512 3978 3984
intro 3985
mp 3521 1117 1117
intro 3987
intro 3988
mp 3523 1117 3989
intro 3990
dne 3991
mp 3521 3986 3992
intro 3993
mp 300 1117 1117
intro 3995
intro 3996
mp 3523 1117 3997
intro 3998
dne 3999
mp 300 3994 4000
intro 4001
mp 3524 4002 1117
mp 3555 1117 4003
intro 4004
gen 4005
mp 3526 3542 4006
intro 4007
dne 4008
gen 4009
gen 4010
gen 4011
gen 4012
mp 772 3509 4013
intro 4014
= 169 127
imp 4016 89
all 4017
imp 4018 89
imp 755 3697
imp 4019 4020
all 4021
all 4022
imp 4023 89
all 4024
imp 4025 89
imp 335 4026
all 4027
spec 4027 5 1117
spec 92 5 1117
mp 1128 4029 4030
intro 4031
= 169 617
imp 4033 89
all 4034
imp 4035 89
imp 4036 4020
all 4037
all 4038
imp 4039 89
all 4040
imp 4041 89
imp 479 4042
imp 4027 4043
all 4044
= 2 17
imp 4046 89
all 4047
imp 4048 89
imp 236 707
all 4050
all 4051
imp 4052 89
all 4053
imp 4054 89
imp 4049 4055
ind 4027
= 0 244
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 242 4062
imp 4063 89
imp 2371 4064
imp 236 4065
all 4066
all 4067
spec 4053 0 1117
spec 181 5 1117
= 721 0
imp 4071 89
all 4072
imp 4073 89
imp 97 2684
imp 4074 4075
= 618 17
imp 4077 89
all 4078
imp 4079 89
= 618 5
imp 4081 89
all 4082
imp 4083 89
imp 108 4084
imp 4080 4085
all 4086
spec 125 6 1117
spec 4087 0 4088
spec 4076 5 4089
mp 236 4090 1117
spec 97 5 1117
mp 4049 4091 4092
mp 1122 4070 4093
intro 4094
dne 4095
intro 4096
intro 4097
gen 4098
gen 4099
mp 4068 4069 4100
intro 4101
intro 4102
mp 4056 4057 4103
mp 335 1117 1117
= 169 619
imp 4106 89
all 4107
imp 4108 89
imp 788 591
imp 4109 4110
all 4111
all 4112
imp 4113 89
all 4114
imp 4115 89
imp 2712 89
all 4117
imp 755 89
all 4119
imp 4120 89
= 779 244
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
imp 242 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
all 4131
spec 391 420 1117
spec 4132 127 4133
spec 4121 5 4134
imp 2784 3775
imp 833 4136
all 4137
all 4138
imp 4139 89
all 4140
imp 4141 89
* 617 420
s 4143
= 169 4144
imp 4145 89
all 4146
imp 4147 89
* 1 4144
+ 4149 17
= 5 4150
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 4148 4155
imp 4156 89
imp 3899 3775
imp 739 4158
all 4159
all 4160
imp 4161 89
imp 4157 4162
imp 4163 89
imp 4164 89
all 4165
= 287 420
imp 4167 89
all 4168
imp 4169 89
= 59 568
imp 4171 89
all 4172
imp 4173 89
imp 3569 4174
imp 300 4175
all 4176
* 619 568
s 4178
= 169 4179
imp 4180 89
all 4181
imp 4182 89
* 1 4179
+ 4184 17
= 5 4185
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
imp 4183 4190
imp 4191 89
= 568 781
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 778 4197
imp 4198 89
= 112 781
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
imp 778 4204
imp 4205 89
imp 4199 4206
imp 1193 4207
all 4208
all 4209
imp 4210 89
imp 4192 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 3569 4216
imp 4177 4217
imp 4170 4218
= 287 568
imp 4220 89
all 4221
imp 4222 89
= 59 575
imp 4224 89
all 4225
imp 4226 89
imp 335 4227
imp 300 4228
all 4229
= 5 3311
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
imp 3310 4235
imp 4236 89
= 575 2777
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
imp 2775 4242
imp 4243 89
= 112 2777
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
imp 2775 4249
imp 4250 89
imp 4244 4251
imp 567 4252
all 4253
all 4254
imp 4255 89
imp 4237 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 3713 4261
imp 4230 4262
imp 4223 4263
all 4264
= 746 577
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
imp 574 4270
imp 4271 89
imp 4272 591
imp 567 4273
all 4274
all 4275
imp 4276 89
imp 563 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 335 4282
imp 556 4283
imp 549 4284
all 4285
all 4286
spec 607 5 1117
spec 4287 112 4288
spec 4265 17 4289
spec 4219 1 4290
mp 415 4291 1117
= 8 575
imp 4293 89
all 4294
imp 4295 89
imp 4296 4174
imp 300 4297
spec 4298 1 1117
mp 300 4299 1117
= 128 568
imp 4301 89
all 4302
imp 4303 89
= 25 420
imp 4305 89
all 4306
imp 4307 89
imp 3565 108
imp 4308 4309
spec 125 1 1117
spec 124 112 4311
spec 4310 420 4312
mp 419 4313 1117
mp 4304 4314 1117
mp 3713 4300 4315
intro 4316
intro 4317
gen 4318
mp 427 4292 4319
= 1697 127
imp 4321 89
all 4322
imp 4323 89
imp 3602 108
imp 2924 4325
spec 124 568 4311
spec 4326 112 4327
* 617 575
s 4329
= 7 4330
imp 4331 89
all 4332
imp 4333 89
* 1 4330
+ 4335 5
= 746 4336
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
imp 4334 4341
imp 4342 89
= 8 746
imp 4344 89
all 4345
imp 4346 89
imp 4343 4347
= 8 779
imp 4349 89
all 4350
imp 4351 89
imp 788 4352
all 4353
= 8 914
imp 4355 89
all 4356
imp 4357 89
imp 3299 4358
all 4359
all 4360
spec 612 568 1117
spec 4361 420 4362
spec 4354 17 4363
spec 4348 1 4364
mp 2712 4365 1117
mp 4296 4328 4366
mp 4324 4367 1117
mp 419 4320 4368
imp 2807 4206
imp 2190 4370
all 4371
all 4372
imp 4373 89
all 4374
imp 4375 89
spec 4374 1 1117
= 5 420
imp 4378 89
= 721 575
imp 4380 89
all 4381
imp 4382 89
= 568 3437
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
imp 3436 4388
imp 4389 89
= 127 3437
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
imp 3436 4395
imp 4396 89
imp 4390 4397
imp 4383 4398
= 420 2777
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 2775 4404
imp 4405 89
imp 4244 4406
imp 953 4407
all 4408
spec 4409 5 1117
spec 4399 1 4410
mp 739 4411 1117
* 354 914
s 4413
= 7 4414
imp 4415 89
all 4416
imp 4417 89
* 1 4414
+ 4419 5
= 877 4420
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
imp 4418 4425
imp 4426 89
imp 4427 4390
imp 4383 4428
imp 2831 4244
imp 953 4430
all 4431
spec 4432 5 1117
spec 4429 1 4433
mp 739 4434 1117
mp 2784 4435 1117
mp 3899 4412 4436
intro 4437
= 25 568
imp 4439 89
all 4440
imp 4441 89
spec 2928 420 2929
spec 2935 420 2936
mp 833 4444 1117
mp 4442 4443 4445
mp 4379 4446 1117
mp 739 4438 4447
mp 3775 1117 4448
intro 4449
* 6 746
s 4451
= 169 4452
imp 4453 89
all 4454
imp 4455 89
* 1 4452
+ 4457 17
= 127 4458
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
imp 4456 4463
imp 4464 89
subst 2963 5 420 1117 2965
* 829 779
s 4467
= 7 4468
imp 4469 89
all 4470
imp 4471 89
* 1 4468
+ 4473 5
= 914 4474
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 4472 4479
imp 4480 89
* 986 746
s 4482
= 7 4483
imp 4484 89
all 4485
imp 4486 89
* 1 4483
+ 4488 5
= 127 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 4487 4494
imp 4495 89
= 618 4468
imp 4497 89
all 4498
imp 4499 89
+ 4473 127
= 914 4501
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 4500 4506
imp 4507 89
* 986 914
s 4509
= 885 4510
imp 4511 89
all 4512
imp 4513 89
* 1 4510
+ 4515 420
= 877 4516
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 4514 4521
imp 4522 89
= 7 4510
imp 4524 89
all 4525
imp 4526 89
+ 4515 5
= 877 4528
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
imp 4527 4533
imp 4534 89
= 127 1
imp 4535 4536
imp 4523 4537
* 922 877
s 4539
= 169 4540
imp 4541 89
all 4542
imp 4543 89
* 1 4540
+ 4545 17
= 1046 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4544 4551
imp 4552 89
= 7 4540
imp 4554 89
all 4555
imp 4556 89
+ 4545 5
= 1046 4558
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 4557 4563
imp 4564 89
imp 4565 104
imp 4553 4566
all 4567
* 354 1046
s 4569
= 169 4570
imp 4571 89
all 4572
imp 4573 89
* 1 4570
+ 4575 17
= 1009 4576
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 4574 4581
imp 4582 89
= 7 4570
imp 4584 89
all 4585
imp 4586 89
+ 4575 5
= 1009 4588
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
imp 4587 4593
imp 4594 89
imp 4595 104
imp 4583 4596
all 4597
all 4598
= 1038 518
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
imp 516 4604
imp 4605 89
= 1038 673
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
imp 672 4611
imp 4612 89
imp 4613 104
imp 4606 4614
all 4615
all 4616
all 4617
spec 686 779 1117
spec 4618 746 4619
spec 4599 420 4620
spec 4568 112 4621
spec 4538 1 4622
mp 4508 4623 1117
mp 4481 4624 1117
subst 4496 112 1 4625 1117
intro 4626
* 6 914
s 4628
= 169 4629
imp 4630 89
all 4631
imp 4632 89
* 1 4629
+ 4634 17
= 877 4635
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
imp 4633 4640
imp 4641 89
= 1 568
refl 420
law 4644
subst 4643 420 5 4466 4645
subst 4642 5 420 4646 1117
mp 4481 4627 4647
subst 4465 420 5 4466 4648
mp 3775 1117 4649
intro 4650
mp 4379 4450 4651
intro 4652
dne 4653
intro 4654
intro 4655
gen 4656
gen 4657
mp 4139 4377 4658
intro 4659
intro 4660
mp 4161 1117 1117
intro 4662
intro 4663
mp 4163 1117 4664
intro 4665
dne 4666
mp 4161 4661 4667
intro 4668
mp 4157 1117 1117
intro 4670
intro 4671
mp 4163 1117 4672
intro 4673
dne 4674
mp 4157 4669 4675
intro 4676
mp 4164 4677 1117
mp 4376 1117 4678
intro 4679
gen 4680
mp 4166 4369 4681
intro 4682
dne 4683
mp 4142 1117 4684
intro 4685
gen 4686
mp 4118 4135 4687
intro 4688
dne 4689
mp 4116 1117 4690
intro 4691
gen 4692
mp 4025 4105 4693
intro 4694
dne 4695
intro 4696
= 25 168
imp 4698 89
all 4699
imp 4700 89
imp 186 108
imp 4701 4702
spec 124 193 4311
spec 4703 17 4704
spec 102 1 1117
mp 102 4705 4706
mp 479 4707 1117
mp 335 4697 4708
intro 4709
intro 4710
gen 4711
mp 4045 4104 4712
mp 4028 4032 4713
intro 4714
intro 4715
intro 4716
gen 4717
gen 4718
gen 4719
gen 4720
mp 720 4015 4721
intro 4722
+ 526 5
= 4724 420
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
imp 672 4729
imp 4730 89
+ 526 17
= 4732 420
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 516 4737
imp 4738 89
= 721 4144
imp 4740 89
all 4741
imp 4742 89
* 4144 1
+ 4744 112
= 4745 568
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
imp 4743 4750
imp 4751 89
= 7 4144
imp 4753 89
all 4754
imp 4755 89
+ 4744 5
= 4757 568
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
imp 4756 4762
imp 4763 89
imp 4764 2925
imp 4752 4765
* 4179 1
+ 4767 17
= 4768 575
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 4183 4773
imp 4774 89
= 7 4179
imp 4776 89
all 4777
imp 4778 89
+ 4767 5
= 4780 575
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 4779 4785
imp 4786 89
imp 4787 104
imp 4775 4788
all 4789
= 643 746
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
imp 642 4795
imp 4796 89
= 360 746
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
imp 358 4802
imp 4803 89
imp 4804 104
imp 4797 4805
all 4806
all 4807
spec 662 127 1117
spec 4808 237 4809
spec 4790 5 4810
spec 4766 1 4811
+ 4149 5
= 568 4813
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
imp 4756 4818
imp 4819 89
imp 4820 4764
* 570 1
+ 4822 5
= 4823 575
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
imp 574 4828
imp 4829 89
imp 584 4830
all 4831
= 746 244
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 242 4837
imp 4838 89
= 374 746
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
imp 242 4844
imp 4845 89
imp 4839 4846
all 4847
all 4848
spec 667 127 1117
spec 4849 112 4850
spec 4832 17 4851
spec 4821 5 4852
mp 525 4853 1117
mp 4739 4812 4854
spec 4821 1 4852
mp 680 4856 1117
mp 4731 4855 4857
intro 4858
intro 4859
gen 4860
gen 4861
gen 4862
gen 4863
gen 4864
mp 687 4723 4865
intro 4866
mp 242 1117 1117
intro 4868
intro 4869
mp 250 1117 4870
intro 4871
dne 4872
mp 242 1117 4873
mp 248 1117 1117
intro 4875
intro 4876
mp 250 1117 4877
intro 4878
dne 4879
spec 4734 1 1117
* 484 5
+ 4882 17
= 4883 1
= 1 420
refl 127
law 4886
subst 4885 127 244 1117 4887
= 4883 42
= 526 517
spec 66 238 1117
spec 4890 1 4891
refl 374
law 4893
subst 4889 373 243 4892 4894
subst 4884 244 127 4888 4895
mp 375 4881 4896
intro 4897
mp 4736 1117 4898
intro 4899
gen 4900
mp 247 4880 4901
intro 4902
dne 4903
mp 378 4874 4904
intro 4905
intro 4906
gen 4907
gen 4908
gen 4909
gen 4910
mp 668 4867 4911
intro 4912
imp 629 89
all 4914
= 112 17
+ 624 17
= 625 4917
+ 1 127
= 4919 3829
= 127 112
imp 4920 4921
+ 1 420
= 4923 13
= 420 5
imp 4924 4925
all 4926
spec 46 112 1117
spec 4927 17 4928
spec 4922 624 4929
* 619 17
+ 4931 127
= 4932 1
= 568 1
* 619 1
+ 4935 112
+ 4931 112
= 4936 4937
= 1 5
imp 335 2925
imp 121 4940
spec 214 5 1117
spec 4941 1 4942
= 721 619
imp 4944 89
all 4945
imp 4946 89
= 618 829
imp 4948 89
all 4949
imp 4950 89
+ 1197 112
= 4952 568
+ 4935 127
= 4954 568
imp 4955 204
imp 4953 4956
imp 4951 4957
= 885 986
imp 4959 89
all 4960
imp 4961 89
+ 957 127
= 4963 575
* 829 1
+ 4965 420
= 4966 575
imp 4967 204
imp 4964 4968
imp 4962 4969
all 4970
= 1625 922
imp 4972 89
all 4973
imp 4974 89
+ 1472 420
= 4976 746
* 986 1
+ 4978 17
= 4979 746
imp 4980 204
imp 4977 4981
imp 4975 4982
all 4983
all 4984
= 618 886
imp 4986 89
all 4987
imp 4988 89
+ 923 112
= 4990 779
* 922 1
+ 4992 17
= 4993 779
imp 4994 204
imp 4991 4995
imp 4989 4996
all 4997
all 4998
all 4999
= 625 914
= 628 914
imp 5002 204
imp 5001 5003
imp 623 5004
all 5005
all 5006
all 5007
all 5008
spec 637 420 1117
spec 5009 127 5010
spec 5000 17 5011
spec 4985 112 5012
spec 4971 1 5013
spec 4958 5 5014
mp 4947 5015 1117
mp 629 5016 1117
mp 626 5017 1117
mp 108 4943 5018
= 885 829
imp 5020 89
all 5021
imp 5022 89
= 4932 568
= 4936 568
imp 5025 335
imp 5024 5026
imp 5023 5027
= 1625 986
imp 5029 89
all 5030
imp 5031 89
+ 957 420
= 5033 575
+ 4965 127
= 5035 575
imp 5036 204
imp 5034 5037
imp 5032 5038
all 5039
= 987 922
imp 5041 89
all 5042
imp 5043 89
+ 1472 568
= 5045 746
imp 5046 4981
imp 5044 5047
all 5048
all 5049
spec 5000 112 5011
spec 5050 17 5051
spec 5040 5 5052
spec 5028 1 5053
mp 623 5054 1117
mp 626 5055 1117
mp 629 5056 1117
mp 204 5019 5057
subst 2963 5 1 5058 2965
refl 1
law 5060
subst 4939 1 5 5059 5061
refl 4917
law 5063
subst 4938 5 1 5062 5064
= 1 4952
refl 628
law 5067
subst 5066 628 420 1117 5068
subst 4934 628 4917 5065 5069
subst 4933 420 4917 5070 1117
mp 4918 4930 5071
mp 4916 1117 5072
intro 5073
gen 5074
mp 4915 1117 5075
intro 5076
dne 5077
mp 37 1117 5078
intro 5079
gen 5080
mp 646 1117 5081
intro 5082
dne 5083
intro 5084
mp 654 1117 1117
intro 5086
intro 5087
mp 656 1117 5088
intro 5089
dne 5090
mp 654 5085 5091
intro 5092
mp 358 1117 1117
intro 5094
intro 5095
mp 656 1117 5096
intro 5097
dne 5098
mp 358 5093 5099
intro 5100
mp 657 5101 1117
intro 5102
mp 647 1117 1117
intro 5104
intro 5105
mp 649 1117 5106
intro 5107
dne 5108
mp 647 5103 5109
intro 5110
mp 642 1117 1117
intro 5112
intro 5113
mp 649 1117 5114
intro 5115
dne 5116
mp 642 5111 5117
intro 5118
mp 650 5119 1117
intro 5120
intro 5121
gen 5122
gen 5123
gen 5124
gen 5125
mp 663 4913 5126
intro 5127
s 4932
+ 5129 1
= 5130 4932
imp 5131 89
all 5132
imp 5133 89
spec 181 625 1117
+ 4952 1
= 5136 4932
imp 5137 89
all 5138
imp 5139 89
= 5130 4952
imp 5141 89
all 5142
imp 5143 89
* 829 112
+ 5145 420
s 5146
+ 5147 1
* 829 17
+ 5149 127
= 5148 5150
imp 5151 89
all 5152
imp 5153 89
+ 5150 1
= 5155 5
imp 5156 89
all 5157
imp 5158 89
= 5148 5
imp 5160 89
all 5161
imp 5162 89
imp 5159 5163
imp 5154 5164
* 986 127
+ 5166 568
s 5167
+ 5168 1
= 5169 17
imp 5170 89
all 5171
imp 5172 89
= 5169 5
imp 5174 89
all 5175
imp 5176 89
imp 108 5177
imp 5173 5178
all 5179
s 625
spec 125 5181 1117
spec 5180 628 5182
spec 5165 625 5183
+ 4931 619
+ 5185 1
= 5186 4952
imp 5187 89
all 5188
imp 5189 89
= 5130 5185
imp 5191 89
all 5192
imp 5193 89
+ 5145 829
= 5148 5195
imp 5196 89
all 5197
imp 5198 89
+ 5195 1
= 5200 5
imp 5201 89
all 5202
imp 5203 89
imp 5204 5163
imp 5199 5205
+ 624 617
spec 5180 5207 5182
spec 5206 628 5208
+ 4931 617
+ 5210 1
= 5211 5185
imp 5212 89
all 5213
imp 5214 89
= 5130 5210
imp 5216 89
all 5217
imp 5218 89
+ 5145 619
= 5148 5220
imp 5221 89
all 5222
imp 5223 89
+ 5220 1
= 5225 5
imp 5226 89
all 5227
imp 5228 89
imp 5229 5163
imp 5224 5230
+ 624 354
spec 5180 5232 5182
spec 5231 5207 5233
= 5181 5232
= 5129 1
imp 5236 5163
spec 110 5181 1117
spec 5237 5232 5238
= 1 5210
addS 624 112
law 5241
refl 5232
law 5243
subst 5240 5232 5181 5242 5244
mp 5235 5239 5245
mp 5219 5234 5246
+ 4931 1
= 5248 4931
imp 5249 89
all 5250
imp 5251 89
+ 5145 1
= 5253 5145
imp 5254 89
all 5255
imp 5256 89
= 885 5
imp 5258 89
all 5259
imp 5260 89
+ 5145 5
= 5225 5262
imp 5263 89
all 5264
imp 5265 89
imp 5261 5266
imp 5257 5267
+ 5166 1
= 5269 5166
imp 5270 89
all 5271
imp 5272 89
+ 5166 17
+ 5274 1
+ 5166 5
= 5275 5276
imp 5277 89
all 5278
imp 5279 89
imp 108 5280
imp 5273 5281
all 5282
+ 3111 1
= 5284 112
imp 5285 89
all 5286
imp 5287 89
+ 3111 17
+ 5289 1
= 5290 135
imp 5291 89
all 5292
imp 5293 89
imp 108 5294
imp 5288 5295
all 5296
all 5297
spec 144 624 1117
spec 5298 624 5299
spec 5283 354 5300
spec 5268 617 5301
spec 92 624 1117
mp 5252 5302 5303
mp 623 5304 1117
mp 5215 5247 5305
mp 5194 5209 5306
+ 1197 1
= 5308 4952
imp 5309 89
all 5310
imp 5311 89
= 5186 1197
imp 5313 89
all 5314
imp 5315 89
= 5200 5149
imp 5317 89
all 5318
imp 5319 89
+ 5149 1
= 5321 5
imp 5322 89
all 5323
imp 5324 89
imp 5325 5204
imp 5320 5326
+ 5166 986
+ 5328 1
= 5329 17
imp 5330 89
all 5331
imp 5332 89
= 5329 5
imp 5334 89
all 5335
imp 5336 89
imp 108 5337
imp 5333 5338
all 5339
spec 125 5207 1117
spec 5340 627 5341
spec 5327 628 5342
* 619 168
+ 5344 1
= 5345 1197
imp 5346 89
all 5347
imp 5348 89
= 5186 5344
imp 5350 89
all 5351
imp 5352 89
* 829 354
= 5200 5354
imp 5355 89
all 5356
imp 5357 89
+ 5354 1
= 5359 5
imp 5360 89
all 5361
imp 5362 89
imp 5363 5204
imp 5358 5364
* 617 6
spec 5340 5366 5341
spec 5365 627 5367
= 5207 5366
= 5185 1
imp 5370 5204
spec 110 5207 1117
spec 5371 5366 5372
= 1 5344
mulS 617 5
law 5375
refl 5366
law 5377
subst 5374 5366 5207 5376 5378
mp 5369 5373 5379
mp 5353 5368 5380
= 885 619
imp 5382 89
all 5383
imp 5384 89
= 1625 829
imp 5386 89
all 5387
imp 5388 89
= 5359 957
imp 5390 89
all 5391
imp 5392 89
imp 2684 5393
imp 5389 5394
= 987 986
imp 5396 89
all 5397
imp 5398 89
* 986 17
+ 5400 1
= 5401 1472
imp 5402 89
all 5403
imp 5404 89
imp 108 5405
imp 5399 5406
all 5407
= 1762 112
imp 5409 89
all 5410
imp 5411 89
* 922 17
+ 5413 1
= 5414 148
imp 5415 89
all 5416
imp 5417 89
imp 108 5418
imp 5412 5419
all 5420
all 5421
spec 157 617 1117
spec 5422 617 5423
spec 5408 6 5424
spec 5395 1 5425
spec 92 617 1117
mp 5385 5426 5427
mp 186 5428 1117
mp 5349 5381 5429
mp 5316 5343 5430
= 628 628
spec 5310 17 1117
mp 5432 5433 5068
intro 5434
mp 5312 5431 5435
mp 5190 5307 5436
mp 5144 5184 5437
= 628 625
= 4952 1
imp 5440 5159
spec 110 628 1117
spec 5441 625 5442
= 1 4932
refl 625
law 5445
subst 5444 625 420 1117 5446
subst 5440 420 625 5447 1117
mp 5439 5443 5448
mp 5140 5438 5449
mp 5134 5135 5450
intro 5451
imp 204 89
spec 615 1 1117
spec 614 5 5454
mp 5453 5455 1117
mp 186 5452 5456
intro 5457
dne 5458
intro 5459
intro 5460
intro 5461
gen 5462
gen 5463
gen 5464
gen 5465
gen 5466
gen 5467
mp 638 5128 5468
intro 5469
imp 4939 89
spec 210 1 1117
spec 209 5 5472
imp 343 335
spec 206 5 1117
spec 5474 1 5475
mp 200 5476 1117
mp 204 5473 5477
imp 2925 121
spec 110 5 1117
spec 5479 1 5480
subst 4939 1 5 1117 5061
mp 104 5481 5482
mp 108 1117 5483
intro 5484
mp 5471 5478 5485
intro 5486
gen 5487
gen 5488
mp 616 5470 5489
intro 5490
+ 5 243
= 5492 127
spec 4306 243 1117
* 5 484
+ 17 5495
= 5496 1
= 25 42
spec 15 5 1117
spec 5498 243 5499
subst 5497 244 127 4888 5500
mp 5493 5494 5501
intro 5502
mp 4308 1117 5503
intro 5504
gen 5505
mp 247 4880 5506
intro 5507
dne 5508
intro 5509
gen 5510
gen 5511
gen 5512
gen 5513
mp 613 5491 5514
intro 5515
= 7 127
imp 5517 89
all 5518
imp 5519 89
* 6 420
s 5521
* 5522 1
* 4144 17
s 5524
= 5523 5525
imp 5526 89
all 5527
imp 5528 89
imp 5520 5529
all 5530
imp 5531 89
all 5532
imp 204 424
imp 300 5534
all 5535
* 6 568
s 5537
* 5538 1
* 2699 17
s 5540
= 5539 5541
imp 5542 89
all 5543
imp 5544 89
imp 479 5545
all 5546
imp 5547 89
all 5548
imp 5549 89
imp 5536 5550
imp 415 5551
spec 498 17 1117
spec 5552 5 5553
mp 549 5554 1117
mp 556 5555 1117
+ 4149 112
= 5 5557
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
imp 4743 5562
imp 5563 89
imp 755 3775
imp 739 5565
all 5566
all 5567
imp 5568 89
imp 5564 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
s 4882
* 483 420
+ 5576 17
* 5575 5577
+ 420 5578
= 5579 518
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
imp 516 5584
imp 5585 89
* 4179 112
s 5587
* 4178 575
+ 5589 127
* 5588 5590
+ 575 5591
= 5592 577
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
imp 574 5597
imp 5598 89
imp 584 5599
imp 567 5600
all 5601
all 5602
imp 5603 89
imp 5586 5604
imp 5605 89
s 373
* 237 127
+ 5608 5
* 5607 5609
+ 127 5610
spec 5572 5611 1117
= 25 483
imp 5613 89
all 5614
imp 5615 89
imp 121 2934
spec 175 5 1117
spec 5617 237 5618
= 128 483
imp 5620 89
all 5621
imp 5622 89
= 25 127
imp 5624 89
all 5625
imp 5626 89
= 113 420
imp 5628 89
all 5629
imp 5630 89
imp 3565 121
imp 5631 5632
= 128 17
imp 5634 89
all 5635
imp 5636 89
imp 108 691
imp 5637 5638
all 5639
spec 125 5 1117
spec 5640 112 5641
spec 5633 237 5642
mp 5627 5643 1117
+ 2578 1
= 5645 483
imp 5646 89
all 5647
imp 5648 89
= 128 2578
imp 5650 89
all 5651
imp 5652 89
* 51 420
= 1528 5654
imp 5655 89
all 5656
imp 5657 89
+ 5654 1
= 5659 5
imp 5660 89
all 5661
imp 5662 89
imp 5663 3565
imp 5658 5664
= 994 17
imp 5666 89
all 5667
imp 5668 89
imp 108 3576
imp 5669 5670
all 5671
spec 125 112 1117
spec 5672 2555 5673
spec 5665 237 5674
= 112 2555
imp 4536 3565
spec 110 112 1117
spec 5677 2555 5678
= 1 2578
spec 56 112 1117
refl 2555
law 5682
subst 5680 2555 112 5681 5683
mp 5676 5679 5684
mp 5653 5675 5685
= 287 354
imp 5687 89
all 5688
imp 5689 89
= 287 617
imp 5691 89
all 5692
imp 5693 89
= 5659 624
imp 5695 89
all 5696
imp 5697 89
imp 3565 5698
imp 5694 5699
= 287 619
imp 5701 89
all 5702
imp 5703 89
+ 2593 1
= 5705 1197
imp 5706 89
all 5707
imp 5708 89
imp 108 5709
imp 5704 5710
all 5711
= 5705 148
imp 5713 89
all 5714
imp 5715 89
imp 108 5716
imp 549 5717
all 5718
all 5719
spec 157 51 1117
spec 5720 168 5721
spec 5712 112 5722
spec 5700 112 5723
spec 291 17 1117
mp 5690 5724 5725
spec 92 112 1117
mp 1371 5726 5727
mp 5649 5686 5728
mp 5623 5644 5729
mp 5616 5619 5730
mp 516 1117 5731
* 1 5609
+ 5733 127
* 5734 238
+ 5735 5
= 5611 5736
spec 5581 5734 1117
s 526
* 5739 5577
+ 420 5740
* 1 5577
+ 5742 420
* 5743 484
+ 5744 17
= 5741 5745
s 4744
* 4143 568
+ 5748 5
* 5747 5749
+ 568 5750
* 1 5749
+ 5752 568
* 5753 4144
+ 5754 5
= 5751 5755
all 5756
s 4767
* 4178 17
+ 5759 5
* 5758 5760
+ 17 5761
* 1 5760
+ 5763 17
* 5764 4179
+ 5765 5
= 5762 5766
all 5767
all 5768
spec 511 237 1117
spec 5769 127 5770
spec 5757 5 5771
spec 5746 1 5772
mp 5737 5738 5773
intro 5774
mp 5583 5732 5775
intro 5776
mp 5586 1117 5777
= 4822 5591
imp 5779 89
all 5780
imp 5781 89
* 3274 1
= 5783 5
imp 5784 89
all 5785
imp 5786 89
+ 746 5
= 5788 3311
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
imp 3310 5793
imp 5794 89
imp 5787 5795
imp 3318 5796
+ 5748 112
* 5525 5798
= 169 3320
imp 5800 89
all 5801
imp 5802 89
+ 3325 17
= 779 5804
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
imp 5803 5809
imp 5810 89
* 3320 1
= 5812 5
imp 5813 89
all 5814
imp 5815 89
+ 779 5
= 5817 5804
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
imp 5803 5822
imp 5823 89
imp 5816 5824
imp 5811 5825
all 5826
= 169 3907
imp 5828 89
all 5829
imp 5830 89
+ 3912 17
= 914 5832
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
imp 5831 5837
imp 5838 89
* 3907 1
= 5840 5
imp 5841 89
all 5842
imp 5843 89
+ 914 5
= 5845 5832
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
imp 5831 5850
imp 5851 89
imp 5844 5852
imp 5839 5853
all 5854
all 5855
= 877 518
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 516 5861
imp 5862 89
+ 877 5
= 5864 518
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
imp 516 5869
imp 5870 89
imp 530 5871
imp 5863 5872
all 5873
all 5874
all 5875
spec 544 568 1117
spec 5876 420 5877
spec 5856 5 5878
spec 5827 1 5879
spec 5797 5799 5880
mp 584 5881 1117
= 4822 5588
imp 5883 89
all 5884
imp 5885 89
* 829 575
s 5887
* 5888 127
s 5889
= 5783 5890
imp 5891 89
all 5892
imp 5893 89
* 5890 5
= 5783 5895
imp 5896 89
all 5897
imp 5898 89
imp 5894 5899
= 5812 17
imp 5901 89
all 5902
imp 5903 89
= 5812 69
imp 5905 89
all 5906
imp 5907 89
imp 5904 5908
all 5909
spec 320 5522 1117
spec 5910 5525 5911
spec 5900 5798 5912
= 7 568
imp 5914 89
all 5915
imp 5916 89
* 6 575
s 5918
* 5919 1
= 5920 5890
imp 5921 89
all 5922
imp 5923 89
imp 5917 5924
spec 5925 5 1117
mp 567 5926 1117
mp 5886 5913 5927
mp 5782 5882 5928
intro 5929
intro 5930
gen 5931
gen 5932
mp 5603 5778 5933
intro 5934
mp 5606 5612 5935
intro 5936
mp 5574 1117 5937
intro 5938
gen 5939
mp 5533 5556 5940
intro 5941
dne 5942
intro 5943
intro 5944
intro 5945
gen 5946
gen 5947
gen 5948
gen 5949
mp 608 5516 5950
intro 5951
mp 516 1117 1117
intro 5953
intro 5954
mp 524 1117 5955
intro 5956
dne 5957
mp 516 1117 5958
mp 522 1117 1117
intro 5960
intro 5961
mp 524 1117 5962
intro 5963
dne 5964
+ 568 17
= 5966 5557
imp 5967 89
all 5968
imp 5969 89
= 4744 17
imp 5971 89
all 5972
+ 4184 127
= 1372 5974
imp 5975 89
all 5976
imp 5977 89
* 8 4144
+ 5979 112
= 5966 5980
spec 5976 8 1117
* 18 4179
+ 5983 127
= 3829 5984
* 5 4144
+ 5986 112
= 1 575
refl 568
law 5989
subst 5988 568 5987 1117 5990
* 17 4179
+ 5992 127
+ 5993 1
= 5994 5984
= 1 112
* 4179 5
= 1 5997
refl 4744
law 5999
subst 5998 4744 17 1117 6000
refl 17
law 6002
subst 5996 17 4744 6001 6003
+ 5993 5997
= 6005 1
* 127 420
* 1 6007
* 1 420
* 5 6007
* 5 420
+ 6011 112
+ 6010 6012
+ 5 6013
+ 6009 6014
+ 6008 6015
+ 1 6016
= 1 5984
= 5984 1
+ 6010 6011
+ 5 6020
+ 6009 6021
+ 6008 6022
+ 1 6023
+ 6024 112
* 420 568
* 5 6026
* 5 568
* 17 6026
* 17 568
+ 6029 6030
+ 17 6031
+ 6028 6032
+ 6027 6033
+ 5 6034
+ 6035 127
= 6036 1
+ 6023 112
+ 1 6038
+ 6034 127
+ 5 6040
= 6041 8
= 6040 1
+ 6022 112
+ 6008 6044
+ 6033 127
+ 6027 6046
+ 6027 1
= 6047 6048
= 6046 1
+ 6021 112
+ 6009 6051
+ 6032 127
+ 6028 6053
+ 6028 1
= 6054 6055
= 6053 1
+ 6020 112
+ 5 6058
+ 6031 127
+ 17 6060
= 6061 25
+ 6031 1
+ 6030 1
+ 6029 6064
= 6063 6065
* 568 575
* 112 6067
+ 6068 5
+ 6069 1
+ 6068 8
= 6070 6071
all 6072
spec 23 6010 1117
spec 6073 6011 6074
spec 6066 112 6075
refl 6059
law 6077
subst 6062 6058 6013 6076 6078
+ 6032 1
+ 17 6063
= 6080 6081
+ 112 8
= 159 6083
all 6084
spec 23 5 1117
spec 6085 6020 6086
spec 6082 112 6087
subst 6057 6059 6014 6079 6088
refl 6052
law 6090
subst 6056 6051 6014 6089 6091
+ 6033 1
+ 6028 6080
= 6093 6094
* 17 575
+ 6096 5
+ 6097 1
+ 6096 8
= 6098 6099
all 6100
spec 23 6009 1117
spec 6101 6021 6102
spec 6095 112 6103
subst 6050 6052 6015 6092 6104
refl 6045
law 6106
subst 6049 6044 6015 6105 6107
+ 6034 1
+ 6027 6093
= 6109 6110
* 17 6067
+ 6112 5
+ 6113 1
+ 6112 8
= 6114 6115
all 6116
spec 23 6008 1117
spec 6117 6022 6118
spec 6111 112 6119
subst 6043 6045 6016 6108 6120
refl 6039
law 6122
subst 6042 6038 6016 6121 6123
+ 6035 1
+ 5 6109
= 6125 6126
spec 23 1 1117
spec 22 6023 6128
spec 6127 112 6129
subst 6037 6039 6017 6124 6130
= 5984 4919
= 5983 1
+ 6007 420
+ 51 6134
* 13 6135
+ 5 17
+ 6026 568
+ 51 6138
* 6137 6139
= 6140 1
+ 6008 6009
+ 1 6142
+ 6143 6021
+ 6027 6028
+ 5 6145
+ 6146 6032
= 6147 1
+ 6142 6021
+ 1 6149
+ 6145 6032
+ 5 6151
= 6152 8
+ 6145 1
+ 6027 6055
= 6154 6155
spec 6117 6009 6118
spec 6156 6021 6157
refl 6150
law 6159
subst 6153 6149 6023 6158 6160
+ 6146 1
+ 5 6154
= 6162 6163
spec 22 6142 6128
spec 6164 6021 6165
subst 6148 6150 6024 6161 6166
* 1 6135
* 5 6135
+ 6168 6169
* 5 6139
* 17 6139
+ 6171 6172
= 6173 1
+ 6143 6169
+ 6146 6172
= 6176 6162
= 6172 1
* 5 6134
+ 1853 6179
* 17 51
* 17 6138
+ 6181 6182
= 6183 1
+ 5 6179
+ 17 6182
= 6186 25
+ 6026 1
* 17 6188
+ 6029 70
= 6189 6190
* 112 8
+ 148 309
= 6192 6193
all 6194
spec 74 5 1117
spec 6195 6007 6196
spec 6191 420 6197
refl 6185
law 6199
subst 6187 6179 6020 6198 6200
+ 1 6182
= 6183 6202
spec 53 5 1117
refl 6180
law 6205
subst 6203 1853 5 6204 6206
subst 6184 6185 6021 6201 6207
* 17 287
+ 6181 70
= 6209 6210
spec 6195 51 6196
spec 6211 6134 6212
subst 6178 6180 6021 6208 6213
refl 6175
law 6215
subst 6177 6169 6021 6214 6216
+ 1 6172
= 6173 6218
= 6171 1
* 1 6134
+ 52 6221
* 5 6138
+ 1853 6223
= 6224 1
+ 1 6221
+ 5 6223
= 6227 8
* 5 6188
+ 6027 59
= 6229 6230
spec 74 1 1117
spec 73 6007 6232
spec 6231 420 6233
refl 6226
law 6235
subst 6228 6221 6142 6234 6236
+ 1 6223
= 6224 6238
refl 6222
law 6240
subst 6239 52 1 1856 6241
subst 6225 6226 6143 6237 6242
* 5 287
+ 1853 59
= 6244 6245
spec 73 51 6232
spec 6246 6134 6247
subst 6220 6222 6143 6243 6248
refl 6170
law 6250
subst 6219 6168 6143 6249 6251
subst 6174 6175 6144 6217 6252
* 6137 1
+ 59 70
= 6254 6255
spec 80 1 1117
spec 79 5 6257
spec 6256 6135 6258
subst 6141 6170 6144 6253 6259
subst 6141 6144 6024 6167 6260
* 13 4144
* 6137 4179
= 6263 6254
= 4179 1
+ 6134 51
+ 6138 51
= 6267 1
+ 51 420
+ 6007 6269
+ 6026 287
+ 51 6188
= 6271 6272
+ 6067 8
+ 6067 1
+ 5 6275
= 6274 6276
all 6277
spec 34 6007 1117
spec 6278 51 6279
spec 6273 420 6280
+ 420 51
+ 6007 6282
+ 568 51
+ 6026 6284
= 6285 6188
+ 1 568
= 994 6287
spec 15 420 1117
spec 6288 51 6289
refl 6283
law 6291
subst 6286 6282 6269 6290 6292
+ 6138 1
+ 6026 994
= 6294 6295
+ 6067 5
+ 6297 1
= 6298 6274
all 6299
spec 23 6007 1117
spec 6300 420 6301
spec 6296 51 6302
subst 6268 6283 6270 6293 6303
subst 6268 6270 6135 6281 6304
s 6134
= 1 6267
+ 6134 0
s 6308
+ 6138 0
s 6310
= 6311 193
add0 6134
law 6313
refl 6309
law 6315
subst 6312 6308 6134 6314 6316
addS 6134 0
law 6318
subst 6268 6309 6306 6317 6319
refl 6266
law 6321
subst 6307 6266 6306 6320 6322
= 4179 193
= 4178 1
+ 51 127
* 6326 420
* 6269 568
= 6328 1
+ 420 6007
spec 6288 6007 6289
+ 5654 6007
* 51 568
+ 6333 6026
+ 1 6026
= 6334 6335
spec 56 420 1117
refl 6332
law 6338
subst 6336 5654 420 6337 6339
* 6269 1
* 420 1
+ 55 6342
= 6341 6343
+ 51 5
* 6345 1
+ 55 59
= 6346 6347
all 6348
spec 80 51 1117
spec 6349 127 6350
spec 6344 420 6351
subst 6329 6332 6330 6340 6352
subst 6329 6330 6134 6331 6353
* 1 568
= 4178 6355
= 619 1
+ 127 51
= 1528 4923
spec 15 127 1117
spec 6359 51 6360
= 1 6282
= 6282 1
s 1463
+ 420 0
s 6365
= 6366 193
add0 127
law 6368
refl 6364
law 6370
subst 6367 1463 127 6369 6371
addS 127 0
law 6373
subst 6363 6364 617 6372 6374
refl 6358
law 6376
subst 6362 6358 617 6375 6377
subst 6357 6358 6326 6361 6378
refl 4143
law 6380
subst 6356 617 6326 6379 6381
subst 6325 6327 6134 6354 6382
refl 4144
law 6384
subst 6324 4143 6134 6383 6385
subst 6265 6306 6266 6323 6386
subst 6265 6266 6135 6305 6387
refl 6262
law 6389
subst 6264 4144 6135 6388 6390
= 5983 4184
spec 5498 1 5499
refl 5979
law 6394
subst 6392 8 13 6393 6395
subst 6133 6262 6136 6391 6396
subst 6133 6136 6024 6261 6397
refl 5980
law 6399
subst 6132 5979 6024 6398 6400
subst 6019 6025 6017 6131 6401
subst 6018 5980 6017 6402 6400
+ 6014 6143
+ 6030 127
+ 6029 6405
+ 17 6406
+ 6407 6146
= 6408 1
+ 6009 6013
+ 6008 6410
+ 1 6411
+ 5 6412
+ 6028 6406
+ 6027 6414
+ 5 6415
+ 17 6416
= 6417 1
+ 5 6411
+ 1 6419
+ 17 6415
+ 5 6421
= 6422 8
= 6421 1
+ 5 6410
+ 6008 6425
+ 17 6414
+ 6027 6427
= 6428 6048
+ 17 6055
+ 6028 25
= 6430 6431
+ 5 113
= 6083 6433
all 6434
spec 34 5 1117
spec 6435 6009 6436
spec 6432 6013 6437
refl 6426
law 6439
subst 6429 6425 6015 6438 6440
+ 17 6048
+ 6027 25
= 6442 6443
spec 6435 6008 6436
spec 6444 6410 6445
subst 6424 6426 6016 6441 6446
refl 6420
law 6448
subst 6423 6419 6016 6447 6449
spec 6435 1 6436
spec 32 6411 6451
subst 6418 6420 6017 6450 6452
+ 6013 6143
+ 5 6454
+ 6406 6146
+ 17 6456
= 6457 25
= 6456 1
+ 6009 6012
+ 6008 6460
+ 1 6461
+ 6010 6462
+ 6028 6405
+ 6027 6464
+ 5 6465
+ 6029 6466
= 6467 1
+ 6010 6461
+ 1 6469
+ 6029 6465
+ 5 6471
= 6472 8
= 6471 1
+ 6010 6460
+ 6008 6475
+ 6029 6464
+ 6027 6477
= 6478 6048
+ 6029 6055
+ 6029 1
+ 6028 6481
= 6480 6482
+ 6068 1
+ 5 6484
= 6071 6485
all 6486
spec 34 6010 1117
spec 6487 6009 6488
spec 6483 6012 6489
refl 6476
law 6491
subst 6479 6475 6410 6490 6492
+ 6029 6048
+ 6027 6481
= 6494 6495
spec 6487 6008 6488
spec 6496 6460 6497
subst 6474 6476 6411 6493 6498
refl 6470
law 6500
subst 6473 6469 6411 6499 6501
+ 6029 8
+ 5 6481
= 6503 6504
spec 6487 1 6488
spec 6505 6461 6506
subst 6468 6470 6412 6502 6507
+ 6012 6143
+ 6010 6509
+ 6405 6146
+ 6029 6511
= 6512 6481
= 6511 1
+ 6009 112
+ 6008 6515
+ 1 6516
+ 6011 6517
+ 6028 127
+ 6027 6519
+ 5 6520
+ 6030 6521
= 6522 1
+ 6011 6516
+ 1 6524
+ 6030 6520
+ 5 6526
= 6527 8
= 6526 1
+ 6011 6515
+ 6008 6530
+ 6030 6519
+ 6027 6532
= 6533 6048
+ 6030 6055
+ 6028 6064
= 6535 6536
* 112 575
+ 6538 8
+ 6538 1
+ 5 6540
= 6539 6541
all 6542
spec 34 6011 1117
spec 6543 6009 6544
spec 6537 112 6545
refl 6531
law 6547
subst 6534 6530 6460 6546 6548
+ 6030 6048
+ 6027 6064
= 6550 6551
spec 6543 6008 6544
spec 6552 6515 6553
subst 6529 6531 6461 6549 6554
refl 6525
law 6556
subst 6528 6524 6461 6555 6557
+ 6030 8
+ 5 6064
= 6559 6560
spec 6543 1 6544
spec 6561 6516 6562
subst 6523 6525 6462 6558 6563
+ 112 6143
+ 6011 6565
+ 127 6146
+ 6030 6567
= 6568 6064
= 6567 1
+ 112 6142
+ 1 6571
+ 127 6145
+ 5 6573
= 6574 8
= 6573 1
+ 112 6009
+ 6008 6577
+ 127 6028
+ 6027 6579
= 6580 6048
= 128 4919
spec 15 112 1117
spec 6582 6009 6583
refl 6578
law 6585
subst 6581 6577 6515 6584 6586
+ 127 6048
+ 6027 128
= 6588 6589
+ 420 8
+ 5 1528
= 6591 6592
all 6593
spec 34 112 1117
spec 6594 6008 6595
spec 6590 6009 6596
subst 6576 6578 6516 6587 6597
refl 6572
law 6599
subst 6575 6571 6516 6598 6600
+ 127 8
+ 5 128
= 6602 6603
spec 6594 1 6595
spec 6604 6142 6605
subst 6570 6572 6517 6601 6606
refl 6566
law 6608
subst 6569 6565 6517 6607 6609
+ 6405 1
+ 6030 128
= 6611 6612
+ 6538 5
+ 6614 1
= 6615 6539
all 6616
spec 23 6011 1117
spec 6617 112 6618
spec 6613 6143 6619
subst 6514 6566 6518 6610 6620
subst 6514 6518 6462 6564 6621
refl 6510
law 6623
subst 6513 6509 6462 6622 6624
+ 6406 1
+ 6029 6611
= 6626 6627
spec 6073 6012 6074
spec 6628 6143 6629
subst 6459 6510 6463 6625 6630
subst 6459 6463 6412 6508 6631
refl 6455
law 6633
subst 6458 6454 6412 6632 6634
+ 6407 1
+ 17 6626
= 6636 6637
spec 6085 6013 6086
spec 6638 6143 6639
subst 6409 6455 6413 6635 6640
subst 6409 6413 6017 6453 6641
+ 6014 4744
+ 6407 5997
= 6644 6636
= 5997 1
* 6135 1
* 6139 5
= 6648 1
* 6134 1
+ 55 6650
* 6138 5
+ 218 6652
= 6653 1
+ 1 6650
+ 5 6652
= 6656 8
= 6652 1
* 6007 1
+ 6659 6342
* 6026 5
* 568 5
+ 6661 6662
= 6663 1
+ 6008 6342
+ 6027 6662
= 6666 6048
* 568 1
= 6668 6355
spec 66 420 1117
spec 6669 1 6670
refl 6665
law 6672
subst 6667 6342 6009 6671 6673
+ 1 6662
= 6663 6675
= 6661 1
* 127 6009
* 420 6028
= 6679 1
* 1 127
* 6681 420
* 6011 1
* 5 6342
= 6683 6684
spec 86 1 1117
spec 85 127 6686
spec 6685 420 6687
* 127 1
* 6689 420
* 420 5
* 6691 568
= 6692 6355
= 6342 6009
spec 66 127 1117
spec 6694 1 6695
refl 6690
law 6697
subst 6693 6689 6681 6696 6698
= 1 6692
* 6691 1
* 420 59
= 6701 6702
* 6662 1
* 568 59
= 6704 6705
all 6706
spec 86 127 1117
spec 6707 1 6708
spec 6703 420 6709
subst 6700 6690 6678 6710 6698
subst 6680 6690 6682 6699 6711
subst 6680 6682 6008 6688 6712
* 127 6342
* 420 6662
= 6715 6342
refl 6714
law 6717
subst 6716 6342 6009 6671 6718
* 6026 1
* 420 6668
= 6720 6721
spec 6707 420 6708
spec 6722 1 6723
subst 6677 6714 6678 6719 6724
subst 6677 6678 6008 6713 6725
refl 6660
law 6727
subst 6676 6659 6008 6726 6728
subst 6664 6665 6142 6674 6729
* 6138 1
+ 6720 6668
= 6731 6732
* 6297 1
* 6067 1
+ 6735 59
= 6734 6736
all 6737
spec 80 6007 1117
spec 6738 420 6739
spec 6733 1 6740
subst 6658 6660 6142 6730 6741
refl 6655
law 6743
subst 6657 6650 6142 6742 6744
+ 1 6652
= 6653 6746
spec 56 1 1117
refl 6651
law 6749
subst 6747 55 1 6748 6750
subst 6654 6655 6143 6745 6751
* 6139 1
+ 55 6731
= 6753 6754
spec 6349 6134 6350
spec 6755 1 6756
subst 6649 6651 6143 6752 6757
= 5997 64
subst 6759 4144 6135 6388 6000
subst 6646 6647 6143 6758 6760
refl 6643
law 6762
subst 6645 4744 6143 6761 6763
+ 1 5997
= 6005 6765
= 5993 1
= 5993 4919
= 5992 1
= 5992 70
refl 5986
law 6771
subst 6770 4144 6135 6388 6772
subst 6769 6169 6021 6214 6773
refl 5987
law 6775
subst 6768 5986 6021 6774 6776
subst 6767 6051 6014 6089 6777
+ 5987 4744
refl 6779
law 6780
subst 6766 5987 6014 6778 6781
subst 6006 6643 6404 6764 6782
subst 6006 6404 6017 6642 6783
subst 6006 6017 5980 6403 6784
subst 5995 4744 17 6004 6785
subst 5985 5987 568 5991 6786
mp 5981 5982 6787
intro 6788
mp 5978 1117 6789
intro 6790
gen 6791
mp 5973 1117 6792
intro 6793
dne 6794
mp 5970 1117 6795
intro 6796
gen 6797
mp 521 5965 6798
intro 6799
dne 6800
mp 535 5959 6801
intro 6802
intro 6803
intro 6804
gen 6805
gen 6806
gen 6807
gen 6808
gen 6809
mp 545 5952 6810
intro 6811
* 127 112
+ 6813 17
* 722 6814
+ 112 6815
= 6816 1
* 5 112
* 1 6818
* 17 112
* 1 6820
* 112 112
* 17 6822
* 1 6823
+ 17 6820
+ 5 6825
+ 6824 6826
+ 6821 6827
+ 6819 6828
+ 64 6829
* 5 6814
+ 6831 112
* 6832 617
+ 6833 17
= 1 6834
= 6834 1
+ 6824 6825
+ 6821 6837
+ 6819 6838
+ 64 6839
+ 6840 5
* 5 17
* 17 127
* 5 6843
* 112 127
* 5 6845
* 127 127
* 112 6847
* 5 6848
+ 112 6845
+ 6849 6850
+ 6846 6851
+ 6844 6852
+ 6842 6853
+ 6854 17
= 6855 1
+ 6839 5
+ 64 6857
+ 6853 17
+ 6842 6859
+ 6842 1
= 6860 6861
= 6859 1
+ 6838 5
+ 6819 6864
+ 6852 17
+ 6844 6866
+ 6844 1
= 6867 6868
= 6866 1
+ 6837 5
+ 6821 6871
+ 6851 17
+ 6846 6873
+ 6846 1
= 6874 6875
= 6873 1
+ 6825 5
+ 6824 6878
+ 6850 17
+ 6849 6880
+ 6849 1
= 6881 6882
= 6880 1
+ 5 6820
+ 17 6885
+ 112 25
+ 17 113
= 6887 6888
all 6604
spec 34 17 1117
spec 6890 5 6891
spec 6889 6820 6892
+ 6820 5
+ 17 6894
+ 6845 17
+ 112 6896
= 6897 113
+ 6845 1
+ 1 6845
= 6899 6900
spec 15 6820 1117
spec 6901 5 6902
refl 6895
law 6904
subst 6898 6894 6885 6903 6905
+ 6850 1
+ 112 6899
= 6907 6908
+ 3645 1
= 6910 6602
all 6911
spec 23 17 1117
spec 6912 6820 6913
spec 6909 5 6914
subst 6884 6895 6886 6906 6915
subst 6884 6886 6826 6893 6916
refl 6879
law 6918
subst 6883 6878 6826 6917 6919
+ 6851 1
+ 6849 6907
= 6921 6922
* 420 420
* 127 6924
* 17 6925
+ 6926 5
+ 6927 1
+ 6926 8
= 6928 6929
all 6930
spec 23 6824 1117
spec 6931 6825 6932
spec 6923 5 6933
subst 6877 6879 6827 6920 6934
refl 6872
law 6936
subst 6876 6871 6827 6935 6937
+ 6852 1
+ 6846 6921
= 6939 6940
* 17 6007
+ 6942 5
+ 6943 1
+ 6942 8
= 6944 6945
all 6946
spec 23 6821 1117
spec 6947 6837 6948
spec 6941 5 6949
subst 6870 6872 6828 6938 6950
refl 6865
law 6952
subst 6869 6864 6828 6951 6953
+ 6853 1
+ 6844 6939
= 6955 6956
* 112 420
* 17 6958
+ 6959 5
+ 6960 1
+ 6959 8
= 6961 6962
all 6963
spec 23 6819 1117
spec 6964 6838 6965
spec 6957 5 6966
subst 6863 6865 6829 6954 6967
refl 6858
law 6969
subst 6862 6857 6829 6968 6970
+ 6854 1
+ 6842 6955
= 6972 6973
+ 6894 1
+ 6820 8
= 6975 6976
all 6977
spec 23 64 1117
spec 6978 6839 6979
spec 6974 5 6980
subst 6856 6858 6830 6971 6981
= 6834 42
= 6833 1
+ 6821 17
+ 64 6985
+ 51 112
* 6986 6987
+ 6846 112
+ 6842 6989
* 6990 6326
= 6991 1
+ 64 6819
+ 6993 6838
+ 6842 6844
+ 6995 1
+ 6842 6868
= 6996 6997
spec 6978 6819 6979
spec 6998 6838 6999
* 64 6987
* 6985 6987
+ 7001 7002
* 6842 6326
* 6989 6326
+ 7004 7005
= 7006 1
+ 6993 7002
+ 6995 7005
= 7009 6996
= 7005 1
+ 6821 6824
+ 7012 6825
+ 6846 6849
+ 7014 1
+ 6846 6882
= 7015 7016
spec 6947 6824 6948
spec 7017 6825 7018
* 6821 6987
* 17 6987
+ 7020 7021
* 6846 6326
* 112 6326
+ 7023 7024
= 7025 1
+ 7012 7021
+ 7014 7024
= 7028 7015
= 7024 1
+ 6181 6820
* 112 51
+ 7032 6845
= 7033 6900
spec 53 17 1117
refl 7031
law 7036
subst 7034 6181 17 7035 7037
* 112 287
+ 7032 309
= 7039 7040
* 127 8
* 127 5
+ 7043 6689
= 7042 7044
all 7045
spec 74 17 1117
spec 7046 51 7047
spec 7041 112 7048
subst 7030 7031 6825 7038 7049
refl 7027
law 7051
subst 7029 7021 6825 7050 7052
+ 1 7024
= 7025 7054
= 7023 1
* 6821 51
* 6821 112
+ 7057 7058
* 6846 51
* 6846 127
+ 7060 7061
= 7062 1
+ 6821 7058
+ 6846 7061
= 7065 6875
= 7061 1
* 6820 112
* 1 7068
* 6845 127
* 5 7070
= 7071 59
* 6845 1
* 112 6689
= 7073 7074
* 7043 1
* 127 59
= 7076 7077
all 7078
spec 86 17 1117
spec 7079 112 7080
spec 7075 112 7081
refl 7069
law 7083
subst 7072 7068 6823 7082 7084
* 6846 1
* 5 7073
= 7086 7087
spec 85 6820 6686
spec 7088 112 7089
subst 7067 7069 6824 7085 7090
refl 7064
law 7092
subst 7066 7058 6824 7091 7093
+ 1 7061
= 7062 7095
spec 53 6821 1117
refl 7059
law 7098
subst 7096 7057 6821 7097 7099
subst 7063 7064 7012 7094 7100
* 6846 287
+ 7060 7086
= 7102 7103
* 6942 8
* 6942 5
* 6942 1
+ 7106 7107
= 7105 7108
all 7109
spec 74 6821 1117
spec 7110 51 7111
spec 7104 112 7112
subst 7056 7059 7012 7101 7113
refl 7022
law 7115
subst 7055 7020 7012 7114 7116
subst 7026 7027 7013 7053 7117
* 6989 1
+ 7086 309
= 7119 7120
* 6943 1
+ 7107 59
= 7122 7123
all 7124
spec 80 6821 1117
spec 7125 17 7126
spec 7121 6987 7127
subst 7011 7022 7013 7118 7128
subst 7011 7013 6838 7019 7129
refl 7008
law 7131
subst 7010 7002 6838 7130 7132
+ 1 7005
= 7006 7134
= 7004 1
* 64 51
* 64 112
+ 7137 7138
* 6842 51
* 6842 127
+ 7140 7141
= 7142 1
+ 64 7138
+ 6842 7141
= 7145 6861
* 6842 1
* 5 70
= 7147 7148
spec 85 5 6686
spec 7149 112 7150
refl 7144
law 7152
subst 7146 7138 6819 7151 7153
+ 1 7141
= 7142 7155
spec 53 64 1117
refl 7139
law 7158
subst 7156 7137 64 7157 7159
subst 7143 7144 6993 7154 7160
* 6842 287
+ 7140 7147
= 7162 7163
* 6820 8
* 6820 5
* 6820 1
+ 7166 7167
= 7165 7168
all 7169
spec 74 64 1117
spec 7170 51 7171
spec 7164 112 7172
subst 7136 7139 6993 7161 7173
refl 7003
law 7175
subst 7135 7001 6993 7174 7176
subst 7007 7008 6994 7133 7177
* 6990 1
+ 7147 7119
= 7179 7180
* 6894 1
+ 7167 59
= 7182 7183
all 7184
spec 80 64 1117
spec 7185 6985 7186
spec 7181 6987 7187
subst 6992 7003 6994 7178 7188
subst 6992 6994 6840 7000 7189
* 6986 354
* 6990 617
= 7192 7179
= 617 1
+ 112 51
spec 6582 51 6583
= 1 6358
= 6358 1
s 1313
= 6364 193
add0 112
law 7201
refl 7199
law 7203
subst 7200 1313 112 7202 7204
addS 112 0
law 7206
subst 7198 7199 354 7205 7207
refl 7195
law 7209
subst 7197 7195 354 7208 7210
subst 7194 7195 6987 7196 7211
refl 7191
law 7213
subst 7193 354 6987 7212 7214
* 1 617
= 6833 7216
= 6832 1
+ 64 6821
+ 7219 17
+ 6842 6846
+ 7221 1
+ 6842 6875
= 7222 7223
spec 6978 6821 6979
spec 7224 17 7225
= 6832 3829
= 6831 1
* 1 6885
* 5 25
+ 6842 59
= 7230 7231
spec 73 5 6232
spec 7232 6820 7233
= 6831 59
= 6814 1
= 6814 42
= 6689 6681
spec 66 112 1117
spec 7238 17 7239
refl 501
law 7241
subst 7237 404 6820 7240 7242
subst 7236 6894 6885 6903 7243
refl 504
law 7245
subst 7235 501 6885 7244 7246
subst 7228 7229 7219 7234 7247
refl 505
law 7249
subst 7227 504 7219 7248 7250
subst 7218 7220 6986 7226 7251
refl 506
law 7253
subst 7217 505 6986 7252 7254
subst 6984 7191 6988 7215 7255
subst 6984 6988 6840 7190 7256
refl 507
law 7258
subst 6983 506 6840 7257 7259
subst 6836 6841 6830 6982 7260
subst 6835 507 6830 7261 7259
+ 6824 6885
+ 6821 7263
+ 6819 7264
+ 64 7265
+ 17 7266
+ 17 6845
+ 6849 7268
+ 6846 7269
+ 6844 7270
+ 6842 7271
+ 112 7272
= 7273 1
+ 17 7265
+ 64 7275
+ 112 7271
+ 6842 7277
= 7278 6861
= 7277 1
+ 17 7264
+ 6819 7281
+ 112 7270
+ 6844 7283
= 7284 6868
= 7283 1
+ 17 7263
+ 6821 7287
+ 112 7269
+ 6846 7289
= 7290 6875
= 7289 1
+ 6824 6886
+ 112 7268
+ 6849 7294
= 7295 6882
refl 7293
law 7297
subst 7296 6886 6826 6893 7298
+ 112 6882
+ 6849 113
= 7300 7301
spec 6890 6824 6891
spec 7302 6885 7303
subst 7292 7293 6827 7299 7304
refl 7288
law 7306
subst 7291 7287 6827 7305 7307
+ 112 6875
+ 6846 113
= 7309 7310
spec 6890 6821 6891
spec 7311 7263 7312
subst 7286 7288 6828 7308 7313
refl 7282
law 7315
subst 7285 7281 6828 7314 7316
+ 112 6868
+ 6844 113
= 7318 7319
spec 6890 6819 6891
spec 7320 7264 7321
subst 7280 7282 6829 7317 7322
refl 7276
law 7324
subst 7279 7275 6829 7323 7325
+ 112 6861
+ 6842 113
= 7327 7328
spec 6890 64 6891
spec 7329 7265 7330
subst 7274 7276 6830 7326 7331
= 6816 113
= 6815 1
* 1 112
+ 1 7335
+ 51 7336
* 7337 6885
* 5 127
+ 5 7339
+ 51 7340
* 7341 7268
= 7342 1
+ 6819 7012
+ 64 7344
+ 6885 7345
+ 6844 7014
+ 6842 7347
+ 7268 7348
= 7349 1
+ 6824 6820
+ 6821 7351
+ 6819 7352
+ 64 7353
+ 5 7354
+ 6849 6845
+ 6846 7356
+ 6844 7357
+ 6842 7358
+ 17 7359
= 7360 1
+ 5 7353
+ 64 7362
+ 17 7358
+ 6842 7364
= 7365 6861
= 7364 1
+ 5 7352
+ 6819 7368
+ 17 7357
+ 6844 7370
= 7371 6868
= 7370 1
+ 5 7351
+ 6821 7374
+ 17 7356
+ 6846 7376
= 7377 6875
+ 17 6882
+ 6849 25
= 7379 7380
spec 6435 6824 6436
spec 7381 6820 7382
refl 7375
law 7384
subst 7378 7374 7263 7383 7385
+ 17 6875
+ 6846 25
= 7387 7388
spec 6435 6821 6436
spec 7389 7351 7390
subst 7373 7375 7264 7386 7391
refl 7369
law 7393
subst 7372 7368 7264 7392 7394
+ 17 6868
+ 6844 25
= 7396 7397
spec 6435 6819 6436
spec 7398 7352 7399
subst 7367 7369 7265 7395 7400
refl 7363
law 7402
subst 7366 7362 7265 7401 7403
+ 17 6861
+ 6842 25
= 7405 7406
spec 6435 64 6436
spec 7407 7353 7408
subst 7361 7363 7266 7404 7409
+ 6820 7345
+ 5 7411
+ 6845 7348
+ 17 7413
= 7414 25
= 7413 1
+ 6820 7344
+ 64 7417
+ 6845 7347
+ 6842 7419
= 7420 6861
= 7419 1
+ 6820 7012
+ 6819 7423
+ 6845 7014
+ 6844 7425
= 7426 6868
= 7425 1
+ 6820 6824
+ 6821 7429
+ 6845 6849
+ 6846 7431
= 7432 6875
spec 6901 6824 6902
refl 7430
law 7435
subst 7433 7429 7351 7434 7436
+ 6845 6875
+ 6846 6899
= 7438 7439
+ 6007 8
+ 6007 1
+ 5 7442
= 7441 7443
all 7444
spec 34 6820 1117
spec 7445 6821 7446
spec 7440 6824 7447
subst 7428 7430 7352 7437 7448
refl 7424
law 7450
subst 7427 7423 7352 7449 7451
+ 6845 6868
+ 6844 6899
= 7453 7454
spec 7445 6819 7446
spec 7455 7012 7456
subst 7422 7424 7353 7452 7457
refl 7418
law 7459
subst 7421 7417 7353 7458 7460
+ 6845 6861
+ 6842 6899
= 7462 7463
spec 7445 64 7446
spec 7464 7344 7465
subst 7416 7418 7354 7461 7466
refl 7412
law 7468
subst 7415 7411 7354 7467 7469
+ 7268 1
+ 17 6899
= 7471 7472
spec 6085 6820 6086
spec 7473 7345 7474
subst 7350 7412 7355 7470 7475
subst 7350 7355 7266 7410 7476
* 51 6885
* 7336 6885
+ 7478 7479
* 51 7268
* 7340 7268
+ 7481 7482
= 7483 1
+ 6885 7479
+ 7268 7482
= 7486 7471
= 7482 1
+ 6819 6824
+ 7219 7489
+ 6844 6849
+ 7221 7491
= 7492 1
+ 6821 7489
+ 64 7494
+ 6846 7491
+ 6842 7496
= 7497 6861
+ 6846 6868
+ 6844 6875
= 7499 7500
+ 6942 1
+ 5 7502
= 6945 7503
all 7504
spec 34 6821 1117
spec 7505 6819 7506
spec 7501 6824 7507
refl 7495
law 7509
subst 7498 7494 7344 7508 7510
spec 7224 7489 7225
subst 7493 7495 7345 7511 7512
* 7335 6885
+ 7229 7514
* 5 7268
* 7339 7268
+ 7516 7517
= 7518 1
+ 7219 7514
+ 7221 7517
= 7521 7222
= 7517 1
* 7335 5
* 7335 6820
+ 7524 7525
* 7339 17
* 7339 6845
+ 7527 7528
= 7529 1
+ 6819 7525
+ 6844 7528
= 7532 6868
= 7528 1
* 112 6820
* 1 7535
* 127 6845
* 5 7537
= 7538 59
= 7537 1
* 404 112
* 6813 127
= 7542 6681
refl 7541
law 7544
subst 7543 404 6820 7240 7545
= 1 7542
* 6813 1
* 127 309
= 7548 7549
all 6703
spec 86 112 1117
spec 7551 17 7552
spec 7550 112 7553
subst 7547 7541 7535 7554 7545
subst 7540 7541 7068 7546 7555
subst 7540 7068 6823 7082 7556
refl 7536
law 7558
subst 7539 7535 6823 7557 7559
* 7339 1
* 5 6689
= 7561 7562
spec 85 112 6686
spec 7563 6820 7564
subst 7534 7536 6824 7560 7565
refl 7531
law 7567
subst 7533 7525 6824 7566 7568
+ 1 7528
= 7529 7570
= 7527 1
* 1 148
* 5 146
= 7574 59
spec 7238 5 7239
refl 7573
law 7577
subst 7575 148 6818 7576 7578
spec 7563 5 7564
subst 7572 7573 6819 7579 7580
refl 7526
law 7582
subst 7571 7524 6819 7581 7583
subst 7530 7531 7489 7569 7584
* 7339 25
+ 7527 7561
= 7586 7587
* 17 420
* 7589 8
* 7589 5
* 7589 1
+ 7591 7592
= 7590 7593
all 7594
spec 74 7335 1117
spec 7595 5 7596
spec 7588 6820 7597
subst 7523 7526 7489 7585 7598
refl 7520
law 7600
subst 7522 7514 7489 7599 7601
+ 1 7517
= 7518 7603
refl 7515
law 7605
subst 7604 7229 7219 7234 7606
subst 7519 7520 7490 7602 7607
* 7340 1
+ 59 7561
= 7609 7610
spec 79 7335 6257
spec 7611 6885 7612
subst 7488 7515 7490 7608 7613
subst 7488 7490 7345 7513 7614
refl 7485
law 7616
subst 7487 7479 7345 7615 7617
+ 1 7482
= 7483 7619
= 7481 1
* 51 6820
+ 218 7622
* 51 6845
+ 2593 7624
= 7625 1
+ 5 7622
+ 17 7624
= 7628 25
spec 56 6820 1117
refl 7627
law 7631
subst 7629 7622 6820 7630 7632
+ 1 7624
= 7625 7634
spec 56 5 1117
refl 7623
law 7637
subst 7635 218 5 7636 7638
subst 7626 7627 6885 7633 7639
* 51 25
+ 2593 55
= 7641 7642
* 51 8
+ 218 55
= 7644 7645
all 7646
spec 74 51 1117
spec 7647 5 7648
spec 7643 6820 7649
subst 7621 7623 6885 7640 7650
refl 7480
law 7652
subst 7620 7478 6885 7651 7653
subst 7484 7485 7346 7618 7654
* 7341 1
+ 55 7609
= 7656 7657
spec 6349 7336 6350
spec 7658 6885 7659
subst 7343 7480 7346 7655 7660
subst 7343 7346 7266 7477 7661
* 7337 501
* 7341 6814
= 7664 7656
refl 7663
law 7666
subst 7665 501 6885 7244 7667
* 1 6814
= 6815 7669
= 722 1
+ 7336 51
+ 7340 51
= 7673 1
+ 51 7335
+ 1 7675
+ 5 287
+ 51 8
= 7677 7678
spec 34 1 1117
spec 33 51 7680
spec 7679 7335 7681
+ 7335 51
+ 1 7683
+ 7339 51
+ 5 7685
= 7686 8
+ 7339 1
+ 1 7339
= 7688 7689
spec 15 7335 1117
spec 7690 51 7691
refl 7684
law 7693
subst 7687 7683 7675 7692 7694
+ 7340 1
+ 5 7688
= 7696 7697
spec 22 7335 6128
spec 7698 51 7699
subst 7674 7684 7676 7695 7700
subst 7674 7676 7337 7682 7701
s 7336
= 1 7673
+ 7336 0
s 7705
+ 7340 0
s 7707
= 7708 193
add0 7336
law 7710
refl 7706
law 7712
subst 7709 7705 7336 7711 7713
addS 7336 0
law 7715
subst 7674 7706 7703 7714 7716
refl 7672
law 7718
subst 7704 7672 7703 7717 7719
= 722 193
= 624 1
* 6987 1
* 6326 5
= 7724 1
+ 55 309
+ 218 7043
= 7727 1
+ 1 309
+ 5 7043
= 7730 8
spec 7238 1 7239
refl 7729
law 7733
subst 7731 309 7335 7732 7734
+ 1 7043
= 7727 7736
refl 7726
law 7738
subst 7737 55 1 6748 7739
subst 7728 7729 7336 7735 7740
* 6326 1
+ 55 6689
= 7742 7743
spec 6349 112 6350
spec 7744 1 7745
subst 7725 7726 7336 7741 7746
= 624 64
refl 359
law 7749
subst 7748 354 6987 7212 7750
subst 7722 7723 7336 7747 7751
refl 500
law 7753
subst 7721 359 7336 7752 7754
subst 7671 7703 7672 7720 7755
subst 7671 7672 7337 7702 7756
refl 502
law 7758
subst 7670 500 7337 7757 7759
subst 7334 7663 7338 7668 7760
subst 7334 7338 7266 7662 7761
refl 503
law 7763
subst 7333 502 7266 7762 7764
subst 6817 7267 6830 7332 7765
subst 6817 6830 507 7262 7766
gen 7767
gen 7768
gen 7769
gen 7770
mp 512 6812 7771
intro 7772
imp 479 5529
all 7774
imp 7775 89
all 7776
imp 7777 89
imp 204 7778
all 7779
spec 7779 1 1117
spec 92 1 1117
mp 92 7781 7782
intro 7783
imp 358 5529
all 7785
imp 7786 89
all 7787
imp 7788 89
imp 435 7789
imp 7779 7790
all 7791
= 7 0
imp 7793 89
all 7794
imp 7795 89
imp 7796 490
all 7797
imp 7798 89
all 7799
imp 7800 89
imp 97 7801
ind 7779
* 6 112
s 7804
* 7805 1
* 238 0
s 7807
= 7806 7808
imp 7809 89
all 7810
imp 7811 89
imp 7796 7812
all 7813
spec 7799 0 1117
spec 181 1 1117
imp 97 186
imp 236 7817
= 721 17
imp 7819 89
all 7820
imp 7821 89
imp 108 2684
imp 7822 7823
all 7824
spec 125 193 1117
spec 7825 0 7826
spec 7818 1 7827
mp 7796 7828 1117
spec 97 1 1117
mp 97 7829 7830
mp 180 7816 7831
intro 7832
dne 7833
intro 7834
gen 7835
mp 7814 7815 7836
intro 7837
intro 7838
mp 7802 7803 7839
spec 4703 5 4704
mp 102 7841 4706
mp 435 7842 1117
mp 204 1117 7843
= 7 617
imp 7845 89
all 7846
imp 7847 89
* 4179 17
s 7849
= 5539 7850
imp 7851 89
all 7852
imp 7853 89
imp 7848 7854
all 7855
imp 7856 89
all 7857
imp 7858 89
* 440 5
= 7860 5747
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
all 7865
* 570 5
= 7867 5758
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
imp 5520 7874
imp 1371 7875
imp 4177 7876
imp 4170 7877
imp 3713 4227
imp 300 7879
all 7880
* 741 5
s 5783
= 7882 7883
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 435 7890
imp 4308 7891
imp 7881 7892
imp 4223 7893
all 7894
= 287 575
imp 7896 89
all 7897
imp 7898 89
= 59 746
imp 7900 89
all 7901
imp 7902 89
imp 419 7903
imp 300 7904
all 7905
* 774 5
* 3419 1
s 7908
= 7907 7909
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
imp 435 7916
imp 431 7917
imp 7906 7918
imp 7899 7919
all 7920
all 7921
spec 456 112 1117
spec 7922 17 7923
spec 7895 17 7924
spec 7878 5 7925
mp 415 7926 1117
mp 427 7927 1117
spec 92 17 1117
mp 1257 7928 7929
mp 796 7930 1117
= 7 619
imp 7932 89
all 7933
imp 7934 89
* 5888 17
s 7936
= 5920 7937
imp 7938 89
all 7939
imp 7940 89
imp 7935 7941
all 7942
imp 7943 89
all 7944
imp 7945 89
= 7 829
imp 7947 89
all 7948
imp 7949 89
* 4452 1
* 4483 17
s 7952
= 7951 7953
imp 7954 89
all 7955
imp 7956 89
imp 7950 7957
all 7958
imp 7959 89
all 7960
imp 7961 89
* 127 7937
+ 7963 17
* 5888 7964
s 7965
= 5920 7966
imp 7967 89
all 7968
imp 7969 89
imp 7935 7970
all 7971
* 17 5747
+ 7973 1
spec 7960 7974 1117
* 774 1
= 7976 5
imp 7977 89
all 7978
imp 7979 89
s 5997
* 5588 7981
* 112 7981
+ 7983 5
* 4179 7984
s 7985
= 1 7966
* 5888 1
s 7988
* 127 7989
+ 7990 1
* 5888 7991
s 7992
* 5890 7989
= 7993 7994
* 4483 1
s 7996
* 5 7997
+ 7998 1
* 4483 7999
s 8000
* 4483 5
s 8002
* 8003 7997
= 8001 8004
all 8005
spec 467 4179 1117
spec 8006 112 8007
spec 7995 5 8008
refl 7986
law 8010
subst 7987 7986 7982 8009 8011
= 1 127
imp 8013 89
* 5890 7937
= 5920 8015
imp 8016 89
all 8017
imp 8018 89
* 4483 420
s 8020
= 7976 8021
imp 8022 89
all 8023
imp 8024 89
* 8021 5
= 7976 8026
imp 8027 89
all 8028
imp 8029 89
imp 8025 8030
= 5840 17
imp 8032 89
all 8033
imp 8034 89
= 5840 69
imp 8036 89
all 8037
imp 8038 89
imp 8035 8039
all 8040
* 193 568
s 8042
spec 320 8043 1117
spec 8041 5588 8044
spec 8031 7981 8045
= 7 420
imp 8047 89
all 8048
imp 8049 89
= 7951 8021
imp 8051 89
all 8052
imp 8053 89
imp 5917 8054
spec 8055 1 1117
spec 209 127 5472
spec 323 1 1117
spec 322 127 8058
mp 7935 8059 1117
mp 3569 8057 8060
mp 8014 8061 1117
mp 8050 8056 8062
mp 5924 8046 8063
mp 8019 1117 8064
intro 8065
* 4483 112
s 8067
* 8021 8068
= 7951 8069
imp 8070 89
all 8071
imp 8072 89
subst 4939 1 127 1117 5061
* 829 746
s 8075
* 8076 1
= 8077 5
imp 8078 89
all 8079
imp 8080 89
* 7981 5588
= 1 8015
* 5890 1
* 1 5890
= 8084 8085
spec 66 5588 1117
spec 8086 7981 8087
refl 7982
law 8089
subst 8083 7982 8082 8088 8090
* 3389 1
= 8092 7937
imp 8093 89
all 8094
imp 8095 89
= 8077 8068
imp 8097 89
all 8098
imp 8099 89
* 8068 5
= 8077 8101
imp 8102 89
all 8103
imp 8104 89
imp 8100 8105
* 986 779
s 8107
* 8108 1
= 8109 17
imp 8110 89
all 8111
imp 8112 89
= 8109 69
imp 8114 89
all 8115
imp 8116 89
imp 8113 8117
all 8118
spec 320 3360 1117
spec 8119 7981 8120
spec 8106 5588 8121
* 3360 17
= 8123 7981
spec 8094 17 1117
mp 8124 8125 1117
intro 8126
mp 8096 8122 8127
subst 8081 8082 7982 8091 8128
subst 8073 127 1 8074 8129
mp 8019 1117 8130
intro 8131
mp 8014 8066 8132
intro 8133
dne 8134
subst 7980 7982 7986 8012 8135
intro 8136
gen 8137
mp 7972 7975 8138
intro 8139
mp 7962 1117 8140
intro 8141
gen 8142
mp 7863 1117 8143
intro 8144
dne 8145
mp 7946 1117 8146
intro 8147
gen 8148
mp 7866 7931 8149
intro 8150
dne 8151
mp 7859 1117 8152
intro 8153
gen 8154
mp 7777 7844 8155
intro 8156
dne 8157
intro 8158
intro 8159
gen 8160
mp 7792 7840 8161
mp 7780 7784 8162
intro 8163
intro 8164
gen 8165
gen 8166
mp 499 7773 8167
intro 8168
s 148
* 17 8170
+ 8171 5
* 112 8172
s 8173
= 8174 1
* 17 17
* 5 8176
* 1 8177
* 1 17
+ 8179 6842
+ 8178 8180
+ 51 8181
s 404
* 8183 8170
= 1 8184
= 8184 1
+ 51 6842
+ 51 8179
* 8187 8188
+ 51 6820
+ 51 6818
* 8190 8191
= 8192 1
+ 8178 6842
+ 8188 8194
* 5 6823
+ 8196 6820
+ 8191 8197
= 8198 1
+ 8179 8194
+ 51 8200
+ 6818 8197
+ 51 8202
= 8203 287
+ 8196 1
+ 6818 8205
+ 6818 1
+ 8196 8207
= 8206 8208
+ 6843 8
+ 6843 1
+ 5 8211
= 8210 8212
all 8213
spec 34 8179 1117
spec 8214 8178 8215
spec 8209 6842 8216
refl 8201
law 8218
subst 8204 8200 8181 8217 8219
+ 8191 1
+ 51 8207
= 8221 8222
+ 6345 1
= 8224 7678
all 8225
spec 23 51 1117
spec 8226 8179 8227
spec 8223 8194 8228
subst 8199 8201 8182 8220 8229
* 51 8188
* 6842 8188
+ 8231 8232
* 51 8191
* 6820 8191
+ 8234 8235
= 8236 1
+ 8188 8232
+ 8191 8235
= 8239 8221
= 8235 1
+ 6842 8178
+ 6820 1
+ 1 6820
= 8243 8244
spec 15 6842 1117
spec 8245 8178 8246
* 6842 8179
+ 7140 8248
* 6820 51
* 6820 6818
+ 8250 8251
= 8252 1
+ 6842 8248
+ 6820 8251
= 8255 8243
= 8251 1
* 1 8176
* 5 8258
* 5 6822
* 17 8260
= 8261 1
* 64 8176
spec 7149 8176 7150
* 59 8176
* 69 6822
* 1 6822
= 8266 8267
= 70 8179
spec 66 5 1117
spec 8269 1 8270
refl 8265
law 8272
subst 8268 59 64 8271 8273
= 1 8266
* 148 1
* 112 59
= 8276 8277
all 8278
spec 86 5 1117
spec 8279 1 8280
spec 84 8176 8281
subst 8275 8265 8259 8282 8273
subst 8262 8265 8263 8274 8283
subst 8262 8263 8178 8264 8284
* 17 8179
* 5 8286
* 112 6818
* 17 8288
= 8289 70
= 8288 1
* 8179 17
* 6818 1
* 5 309
= 8293 8294
spec 85 17 6686
spec 8295 17 8296
* 70 17
* 148 112
= 8299 7335
= 309 7335
spec 66 17 1117
spec 8301 1 8302
refl 8298
law 8304
subst 8300 70 8179 8303 8305
= 1 8299
spec 7079 1 7080
spec 8278 17 8308
subst 8307 8298 8286 8309 8305
subst 8291 8298 8292 8306 8310
subst 8291 8292 8258 8297 8311
refl 8287
law 8313
subst 8290 8286 8258 8312 8314
* 17 309
= 7167 8316
spec 8279 17 8280
spec 8317 8179 8318
subst 8257 8287 8259 8315 8319
subst 8257 8259 8178 8285 8320
refl 8254
law 8322
subst 8256 8248 8178 8321 8323
+ 1 8251
= 8252 8325
spec 53 6842 1117
refl 8249
law 8328
subst 8326 7140 6842 8327 8329
subst 8253 8254 8242 8324 8330
* 6820 287
+ 8250 7167
= 8332 8333
* 6845 8
* 6845 5
+ 8336 7073
= 8335 8337
all 8338
spec 74 6842 1117
spec 8339 51 8340
spec 8334 8179 8341
subst 8241 8249 8242 8331 8342
subst 8241 8242 8194 8247 8343
refl 8238
law 8345
subst 8240 8232 8194 8344 8346
+ 1 8235
= 8236 8348
= 8234 1
* 51 51
* 51 8179
+ 8351 8352
* 51 6818
+ 8351 8354
= 8355 1
+ 51 8352
+ 51 8354
= 8358 287
spec 56 8179 1117
refl 8357
law 8361
subst 8359 8352 8179 8360 8362
+ 1 8354
= 8355 8364
spec 56 51 1117
refl 8353
law 8367
subst 8365 8351 51 8366 8368
subst 8356 8357 8188 8363 8369
* 51 287
+ 8351 55
= 8371 8372
spec 7647 51 7648
spec 8373 8179 8374
subst 8350 8353 8188 8370 8375
refl 8233
law 8377
subst 8349 8231 8188 8376 8378
subst 8237 8238 8195 8347 8379
* 8190 1
+ 55 7167
= 8381 8382
spec 6349 6842 6350
spec 8383 8188 8384
subst 8193 8233 8195 8380 8385
subst 8193 8195 8182 8230 8386
* 8187 458
* 8190 8170
= 8389 8381
= 8170 1
+ 8179 51
+ 1 6818
= 8207 8393
spec 15 8179 1117
spec 8394 51 8395
s 8179
+ 6818 51
= 1 8398
= 8398 1
+ 8179 0
s 8401
+ 6818 0
s 8403
= 8404 193
add0 8179
law 8406
refl 8402
law 8408
subst 8405 8401 8179 8407 8409
addS 8179 0
law 8411
subst 8400 8402 8397 8410 8412
refl 8392
law 8414
subst 8399 8392 8397 8413 8415
= 8170 193
refl 458
law 8418
subst 8417 70 8179 8303 8419
subst 8391 8397 8392 8416 8420
subst 8391 8392 8188 8396 8421
refl 8388
law 8423
subst 8390 458 8188 8422 8424
* 1 8170
= 8184 8426
= 8183 1
+ 6842 51
spec 8245 51 8246
s 6842
+ 6820 51
= 1 8432
= 8432 1
+ 6842 0
s 8435
+ 6820 0
s 8437
= 8438 193
add0 6842
law 8440
refl 8436
law 8442
subst 8439 8435 6842 8441 8443
addS 6842 0
law 8445
subst 8434 8436 8431 8444 8446
refl 8429
law 8448
subst 8433 8429 8431 8447 8449
= 8183 193
spec 8301 5 8302
refl 463
law 8453
subst 8451 69 6842 8452 8454
subst 8428 8431 8429 8450 8455
subst 8428 8429 8187 8430 8456
refl 464
law 8458
subst 8427 463 8187 8457 8459
subst 8186 8388 8189 8425 8460
subst 8186 8189 8182 8387 8461
subst 8185 464 8182 8462 8459
+ 8181 51
+ 6818 6820
+ 8196 8465
+ 8466 51
= 8467 1
+ 51 8180
+ 8178 8469
+ 8196 287
+ 51 8205
= 8471 8472
* 17 6848
+ 8474 8
+ 8474 1
+ 5 8476
= 8475 8477
all 8478
spec 34 8178 1117
spec 8479 51 8480
spec 8473 8180 8481
+ 8180 51
+ 8178 8483
+ 8465 51
+ 8196 8485
= 8486 8205
= 8485 1
+ 8179 8187
+ 6818 287
= 8490 8222
spec 8214 51 8215
spec 8491 6842 8492
+ 8179 8429
+ 6818 8432
= 8495 8207
refl 8494
law 8497
subst 8496 8429 8187 8430 8498
+ 8465 1
+ 6818 8243
= 8500 8501
+ 6843 5
+ 8503 1
= 8504 8210
all 8505
spec 23 8179 1117
spec 8506 6842 8507
spec 8502 51 8508
subst 8488 8494 8489 8499 8509
subst 8488 8489 8469 8493 8510
refl 8484
law 8512
subst 8487 8483 8469 8511 8513
+ 8466 1
+ 8196 8500
= 8515 8516
+ 8474 5
+ 8518 1
= 8519 8475
all 8520
spec 23 8178 1117
spec 8521 8180 8522
spec 8517 51 8523
subst 8468 8484 8470 8514 8524
subst 8468 8470 8182 8482 8525
s 8181
= 1 8467
+ 8181 0
s 8529
+ 8466 0
s 8531
= 8532 193
add0 8181
law 8534
refl 8530
law 8536
subst 8533 8529 8181 8535 8537
addS 8181 0
law 8539
subst 8468 8530 8527 8538 8540
refl 8464
law 8542
subst 8528 8464 8527 8541 8543
= 8174 193
= 8173 1
* 1 6842
+ 8547 5
+ 1 8548
* 17 8549
* 5 6820
+ 8551 17
+ 5 8552
* 112 8553
= 8554 1
* 17 8548
+ 70 8556
* 112 8552
+ 148 8558
= 8559 1
+ 8179 8556
+ 6818 8558
= 8562 8207
= 8558 1
* 17 8547
+ 8565 69
* 112 8551
+ 8567 404
= 8568 1
+ 8178 69
+ 8196 404
= 8571 8205
refl 8570
law 8573
subst 8572 69 6842 8452 8574
+ 1 404
= 8568 8576
= 8567 1
* 17 6842
* 1 8579
* 5 7535
= 8581 59
= 7535 1
* 6842 17
spec 8317 17 8318
* 69 17
= 7541 7335
refl 8586
law 8588
subst 8587 69 6842 8452 8589
= 1 7541
* 404 1
* 112 70
= 8592 8593
spec 7079 5 7080
spec 8594 17 8595
subst 8591 8586 8579 8596 8589
subst 8583 8586 8584 8590 8597
subst 8583 8584 8177 8585 8598
refl 8580
law 8600
subst 8582 8579 8177 8599 8601
* 8179 6842
spec 8295 6842 8296
* 70 6842
* 148 6820
= 8606 6821
refl 8605
law 8608
subst 8607 70 8179 8303 8609
= 1 8606
spec 8278 6842 8308
subst 8611 8605 8565 8612 8609
subst 8578 8605 8603 8610 8613
subst 8578 8603 8580 8604 8614
subst 8578 8580 8178 8602 8615
refl 8566
law 8617
subst 8577 8565 8178 8616 8618
subst 8569 8570 8194 8575 8619
+ 8551 1
* 112 8621
+ 8567 309
= 8622 8623
spec 7046 8547 7047
spec 8624 5 8625
subst 8564 8566 8194 8620 8626
refl 8561
law 8628
subst 8563 8556 8194 8627 8629
+ 1 8558
= 8559 8631
refl 8557
law 8633
subst 8632 70 8179 8303 8634
subst 8560 8561 8200 8630 8635
spec 7046 1 7047
spec 6194 8548 8637
subst 8555 8557 8200 8636 8638
subst 8555 8200 8181 8217 8639
= 8173 309
= 8172 1
+ 8548 1
+ 8552 5
= 8644 1
+ 8547 13
+ 8551 8
+ 5 8621
= 8647 8648
* 17 6845
+ 8650 8
+ 8650 1
+ 5 8652
= 8651 8653
all 8654
spec 34 8547 1117
spec 8655 1 8656
spec 8649 5 8657
+ 8547 8
+ 8551 18
= 8660 8621
refl 8659
law 8662
subst 8661 8 13 6393 8663
+ 8552 1
+ 8551 25
= 8665 8666
+ 8650 5
+ 8668 1
= 8669 8651
all 8670
spec 23 8547 1117
spec 8671 5 8672
spec 8667 1 8673
subst 8645 8659 8646 8664 8674
subst 8645 8646 8549 8658 8675
= 8172 13
= 8171 1
* 5 8188
* 17 8191
= 8680 1
+ 5 8547
spec 5498 8547 5499
* 5 8179
+ 1853 8684
* 17 6818
+ 6181 8686
= 8687 1
+ 5 8684
+ 17 8686
= 8690 25
= 8686 1
* 64 17
spec 7149 17 7150
* 59 17
* 69 112
= 8696 7335
refl 8695
law 8698
subst 8697 59 64 8271 8699
= 1 8696
spec 84 17 8281
subst 8701 8695 8684 8702 8699
subst 8692 8695 8693 8700 8703
subst 8692 8693 8547 8694 8704
refl 8689
law 8706
subst 8691 8684 8547 8705 8707
+ 1 8686
= 8687 8709
refl 8685
law 8711
subst 8710 1853 5 6204 8712
subst 8688 8689 8682 8708 8713
spec 6211 8179 6212
subst 8681 8685 8682 8714 8715
subst 8681 8682 8548 8683 8716
= 8171 70
refl 459
law 8719
subst 8718 458 8188 8422 8720
subst 8678 8679 8548 8717 8721
refl 460
law 8723
subst 8677 459 8548 8722 8724
subst 8642 8643 8549 8676 8725
refl 461
law 8727
subst 8641 460 8549 8726 8728
subst 8546 8550 8181 8640 8729
refl 462
law 8731
subst 8545 461 8181 8730 8732
subst 8175 8527 8464 8544 8733
subst 8175 8464 8182 8526 8734
subst 8175 8182 464 8463 8735
gen 8736
gen 8737
gen 8738
mp 468 8169 8739
intro 8740
* 2699 5
* 3360 1
s 8743
= 8742 8744
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
= 58 420
imp 8752 89
all 8753
spec 4176 193 1117
spec 291 1 1117
mp 291 8755 8756
= 113 127
imp 8758 89
all 8759
imp 8760 89
imp 691 186
imp 4019 8762
spec 7825 17 7826
spec 8763 112 8764
+ 193 5
= 8766 17
spec 477 5 1117
+ 6 17
= 8769 1
+ 51 13
+ 168 5
= 1 8772
= 8772 1
+ 51 17
+ 8775 5
= 8776 1
+ 51 18
= 8778 287
refl 7678
law 8780
subst 8779 8 13 6393 8781
+ 8775 1
+ 51 25
= 8783 8784
spec 8226 5 8227
spec 8785 1 8786
subst 8777 7678 8771 8782 8787
= 8772 13
= 168 1
+ 5 51
spec 5498 51 5499
+ 17 51
= 1 8793
= 8793 1
s 1186
s 1188
= 8797 193
refl 8796
law 8799
subst 8798 1186 5 1848 8800
addS 5 0
law 8802
subst 8795 8796 6 8801 8803
refl 8791
law 8805
subst 8794 8791 6 8804 8806
subst 8790 8791 6345 8792 8807
refl 7
law 8809
subst 8789 6 6345 8808 8810
subst 8774 8224 8771 8788 8811
subst 8773 7 8771 8812 8810
+ 287 5
spec 8226 1 8227
spec 8225 5 8815
= 8769 42
= 6 1
+ 1 51
spec 15 1 1117
spec 14 51 8820
= 1 8791
= 8791 1
+ 1 0
s 8824
= 8796 193
add0 1
law 8827
refl 8825
law 8829
subst 8826 8824 1 8828 8830
addS 1 0
law 8832
subst 8823 8825 193 8831 8833
refl 8819
law 8835
subst 8822 8819 193 8834 8836
subst 8818 8819 287 8821 8837
refl 8766
law 8839
subst 8817 193 287 8838 8840
subst 8770 8814 8771 8816 8841
subst 8770 8771 7 8813 8842
subst 8770 7 17 1117 8843
mp 8767 8768 8844
intro 8845
mp 479 8765 8846
mp 8761 8847 1117
mp 5520 8757 8848
* 4330 5
s 8092
= 8850 8851
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
* 2699 1
* 2698 2698
* 2698 8860
s 8861
= 8859 8862
imp 8863 89
all 8864
= 287 2698
imp 8866 89
all 8867
imp 8868 89
spec 402 436 1117
= 287 624
imp 8871 89
all 8872
imp 8873 89
imp 300 8874
imp 5694 8875
spec 307 168 1117
spec 8876 420 8877
mp 5690 8878 5725
mp 4223 8879 1117
mp 8869 8870 8880
* 619 746
s 8882
* 8883 5
s 8077
= 8884 8885
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
all 8890
imp 8891 89
* 617 17
* 617 4329
* 8893 8894
+ 8895 5
* 4330 8896
= 8897 8851
imp 8898 89
all 8899
imp 8900 89
* 354 2698
* 2713 8902
+ 8903 1
spec 8890 8904 1117
* 2699 8904
* 3360 8903
s 8907
= 8906 8908
spec 8899 8903 1117
= 8897 1
* 2699 8903
+ 8912 8859
* 4330 8895
+ 8914 8850
= 8915 1
+ 8912 8862
* 4329 4329
* 4329 8918
s 8919
+ 8914 8920
= 8921 1
* 569 8903
s 8923
+ 8912 8924
* 3273 8895
s 8926
+ 8914 8927
= 8928 1
+ 2699 569
* 8930 8903
s 8931
+ 4330 3273
* 8933 8895
s 8934
* 1 8895
s 8936
= 8935 8937
= 1 3389
= 3389 1
+ 354 168
* 8941 568
s 8942
+ 617 354
* 8944 575
s 8945
= 8946 1
+ 2698 569
s 8948
= 1 8933
+ 4330 1
+ 4329 1
s 8952
= 8951 8953
spec 11 2698 1117
spec 8954 569 8955
refl 8930
law 8957
subst 8950 8930 8949 8956 8958
= 8946 193
* 8944 1
+ 627 359
= 8961 8962
+ 619 5
* 8964 1
+ 4935 59
= 8965 8966
all 8967
spec 80 354 1117
spec 8968 168 8969
spec 8963 568 8970
refl 8943
law 8972
subst 8960 8942 8948 8971 8973
subst 8947 8949 8930 8959 8974
* 1 575
s 8976
= 3389 8977
+ 354 17
s 8979
= 1 8944
addS 354 17
law 8982
refl 8941
law 8984
subst 8981 8941 8980 8983 8985
= 619 193
+ 617 112
= 1 8988
refl 8979
law 8990
subst 8989 8979 127 1117 8991
refl 617
law 8993
subst 8987 127 8979 8992 8994
subst 6357 8980 8941 8986 8995
refl 3360
law 8997
subst 8978 617 8941 8996 8998
subst 8940 8943 8930 8975 8999
subst 8939 3360 8930 9000 8998
refl 8932
law 9002
subst 8938 8930 3360 9001 9003
+ 8912 8923
s 9005
+ 8914 8926
s 9007
= 9008 193
= 1 8934
* 8933 1
* 4330 1
* 3273 1
+ 9012 9013
= 9011 9014
+ 8883 5
* 9016 1
* 8883 1
+ 9018 59
= 9017 9019
all 9020
spec 80 2699 1117
spec 9021 569 9022
spec 9015 8903 9023
refl 8931
law 9025
subst 9010 8931 9005 9024 9026
refl 9006
law 9028
subst 9009 9005 8931 9027 9029
addS 8912 8923
law 9031
subst 8929 9006 8932 9030 9032
subst 8929 8932 8908 9004 9033
+ 8914 193
= 8921 9035
= 1 8926
= 8926 1
* 168 2713
* 568 8902
* 9039 9040
* 575 8894
* 1 9042
= 9043 8919
* 354 8893
= 1 9045
= 9045 1
* 354 252
* 617 2417
= 9049 627
refl 9048
law 9051
subst 9050 252 568 1117 9052
+ 8551 6818
+ 6842 9054
+ 5 9055
= 1 9049
= 9049 1
+ 5 6842
* 6987 9059
* 6326 6825
= 9061 1
+ 9059 9054
+ 6825 1
+ 17 8243
= 9064 9065
spec 6085 6842 6086
spec 9066 9054 9067
* 51 9059
* 112 9059
+ 9069 9070
* 51 6825
* 127 6825
+ 9072 9073
= 9074 1
+ 9059 9070
+ 6825 9073
= 9077 9064
= 9073 1
+ 6818 8551
+ 1 6843
= 8211 9081
spec 15 6818 1117
spec 9082 8551 9083
* 112 6842
+ 148 9085
* 127 6820
+ 146 9087
= 9088 1
+ 6818 9085
+ 6843 9087
= 9091 8211
= 9087 1
* 5 404
* 17 6813
= 9095 70
refl 9094
law 9097
subst 9096 404 6820 7240 9098
* 6818 17
* 6843 1
* 17 6689
= 9101 9102
spec 8279 112 8280
spec 9103 17 9104
* 148 17
* 146 112
= 9107 7335
refl 9106
law 9109
subst 9108 148 6818 7576 9110
= 1 9107
* 146 1
* 127 70
= 9113 9114
spec 7551 5 7552
spec 9115 17 9116
subst 9112 9106 9085 9117 9110
subst 9093 9106 9100 9111 9118
subst 9093 9100 9094 9105 9119
subst 9093 9094 8551 9099 9120
refl 9090
law 9122
subst 9092 9085 8551 9121 9123
+ 1 9087
= 9088 9125
refl 9086
law 9127
subst 9126 148 6818 7576 9128
subst 9089 9090 9080 9124 9129
* 127 25
+ 146 6689
= 9131 9132
* 420 8
+ 6691 6342
= 9134 9135
all 9136
spec 74 112 1117
spec 9137 5 9138
spec 9133 6842 9139
subst 9079 9086 9080 9130 9140
subst 9079 9080 9054 9084 9141
refl 9076
law 9143
subst 9078 9070 9054 9142 9144
+ 1 9073
= 9074 9146
= 9072 1
* 51 6842
+ 218 9149
+ 2593 7622
= 9151 1
+ 5 9149
+ 17 7622
= 9154 25
spec 56 6842 1117
refl 9153
law 9157
subst 9155 9149 6842 9156 9158
+ 1 7622
= 9151 9160
refl 9150
law 9162
subst 9161 218 5 7636 9163
subst 9152 9153 9059 9159 9164
spec 7643 6842 7649
subst 9148 9150 9059 9165 9166
refl 9071
law 9168
subst 9147 9069 9059 9167 9169
subst 9075 9076 9063 9145 9170
spec 7744 9059 7745
subst 9062 9071 9063 9171 9172
subst 9062 9063 9056 9068 9173
* 6987 252
* 6326 2417
= 9176 7742
= 2417 1
* 8775 5
* 6987 17
= 9180 1
+ 218 69
+ 2593 404
= 9183 1
+ 5 69
+ 17 404
= 9186 25
refl 9185
law 9188
subst 9187 69 6842 8452 9189
= 9183 8576
refl 9182
law 9192
subst 9191 218 5 7636 9193
subst 9184 9185 9059 9190 9194
= 7723 7726
spec 6349 17 6350
spec 9196 5 9197
subst 9181 9182 9059 9195 9198
= 2417 8179
= 354 1
spec 3830 51 3831
= 1 7195
= 7195 1
= 7199 193
add0 17
law 9206
refl 8797
law 9208
subst 9205 1188 17 9207 9209
addS 17 0
law 9211
subst 9204 8797 168 9210 9212
refl 8793
law 9214
subst 9203 8793 168 9213 9215
subst 9201 8793 8775 9202 9216
refl 252
law 9218
subst 9200 168 8775 9217 9219
subst 9178 9179 9059 9199 9220
refl 9175
law 9222
subst 9177 252 9059 9221 9223
* 1 2417
= 9049 9225
subst 9226 354 6987 7212 9052
subst 9058 9175 9060 9224 9227
subst 9058 9060 9056 9174 9228
subst 9057 9048 9056 9229 9052
+ 5 6818
* 8775 9231
+ 17 6843
* 6987 9233
= 9234 1
+ 6842 8551
+ 9231 9236
+ 6820 8650
+ 9233 9238
= 9239 1
+ 6818 9236
+ 5 9241
+ 6843 9238
+ 17 9243
= 9244 25
= 9243 1
+ 6842 9080
+ 6843 8650
+ 6820 9248
= 9249 8243
refl 9247
law 9251
subst 9250 9080 9054 9084 9252
+ 6843 8243
+ 6820 8211
= 9254 9255
+ 6958 8
+ 6958 1
+ 5 9258
= 9257 9259
all 9260
spec 34 6818 1117
spec 9261 6842 9262
spec 9256 8551 9263
subst 9246 9247 9055 9253 9264
refl 9242
law 9266
subst 9245 9241 9055 9265 9267
+ 9233 1
+ 17 8211
= 9269 9270
spec 6085 6818 6086
spec 9271 9236 9272
subst 9240 9242 9056 9268 9273
* 51 9231
* 17 9231
+ 9275 9276
* 51 9233
* 112 9233
+ 9278 9279
= 9280 1
+ 9231 9276
+ 9233 9279
= 9283 9269
= 9279 1
+ 69 8686
* 112 6843
+ 404 9287
= 9288 1
+ 6842 8686
+ 6820 9287
= 9291 8243
= 9287 1
* 6842 112
spec 8317 112 8318
* 404 127
= 9296 6681
refl 8696
law 9298
subst 9297 69 6842 8452 9299
= 1 9296
spec 8594 112 8595
subst 9301 8696 8686 9302 9299
subst 9293 8696 9294 9300 9303
subst 9293 9294 8551 9295 9304
refl 9290
law 9306
subst 9292 8686 8551 9305 9307
+ 1 9287
= 9288 9309
refl 9286
law 9311
subst 9310 69 6842 8452 9312
subst 9289 9290 9236 9308 9313
* 112 25
+ 404 309
= 9315 9316
spec 7046 5 7047
spec 9317 6818 9318
subst 9285 9286 9236 9314 9319
refl 9282
law 9321
subst 9284 9276 9236 9320 9322
+ 1 9279
= 9280 9324
= 9278 1
+ 218 8354
* 51 6843
+ 2593 9328
= 9329 1
+ 5 8354
+ 17 9328
= 9332 25
spec 56 6818 1117
refl 9331
law 9335
subst 9333 8354 6818 9334 9336
+ 1 9328
= 9329 9338
refl 9327
law 9340
subst 9339 218 5 7636 9341
subst 9330 9331 9231 9337 9342
spec 7643 6818 7649
subst 9326 9327 9231 9343 9344
refl 9277
law 9346
subst 9325 9275 9231 9345 9347
subst 9281 9282 9237 9323 9348
spec 9196 9231 9197
subst 9235 9277 9237 9349 9350
subst 9235 9237 9056 9274 9351
* 8775 2713
* 6987 8893
= 9354 7723
= 8893 1
* 6987 5
* 6326 17
= 9358 1
+ 218 148
+ 2593 146
= 9361 1
+ 5 148
+ 17 146
= 9364 25
refl 9363
law 9366
subst 9365 148 6818 7576 9367
+ 1 146
= 9361 9369
refl 9360
law 9371
subst 9370 218 5 7636 9372
subst 9362 9363 9231 9368 9373
spec 7744 5 7745
subst 9359 9360 9231 9374 9375
= 8893 8179
refl 2713
law 9378
subst 9377 354 6987 7212 9379
subst 9356 9357 9231 9376 9380
refl 9353
law 9382
subst 9355 2713 9231 9381 9383
* 1 8893
= 9045 9385
refl 9039
law 9387
subst 9386 168 8775 9217 9388
subst 9047 9353 9232 9384 9389
subst 9047 9232 9056 9352 9390
subst 9047 9056 9048 9230 9391
subst 9047 9048 2698 9053 9392
subst 9046 9039 2698 9393 9388
* 4329 1
= 9395 8919
= 1 9042
= 9042 1
* 568 354
* 9399 2698
* 575 617
* 9401 4329
* 1 4329
= 9402 9403
* 575 1
= 9405 8976
spec 66 568 1117
spec 9406 354 9407
refl 9400
law 9409
subst 9404 9399 2698 9408 9410
= 1 9402
* 9401 1
* 575 627
= 9413 9414
* 746 5
* 9416 1
* 746 59
= 9417 9418
all 9419
spec 86 568 1117
spec 9420 354 9421
spec 9415 2698 9422
subst 9412 9400 9040 9423 9410
subst 9398 9400 8860 9411 9424
refl 9040
law 9426
subst 9397 9040 8860 9425 9427
refl 8861
law 9429
subst 9396 8860 9040 9428 9430
subst 9044 2698 9039 9394 9431
* 8893 1
* 3273 9433
* 9045 9405
= 9434 9435
* 3319 59
* 746 1
* 624 9438
= 9437 9439
all 9440
* 4931 59
* 1197 70
= 9442 9443
all 9444
all 9445
spec 410 168 1117
spec 9446 568 9447
spec 9441 2713 9448
spec 9436 8902 9449
subst 9038 9041 8861 9432 9450
refl 8923
law 9452
subst 9037 8923 8861 9451 9453
refl 8917
law 9455
subst 9036 8861 8923 9454 9456
subst 8922 8925 8908 9034 9457
+ 8914 1
= 8915 9459
refl 8913
law 9461
subst 9460 8859 8862 1117 9462
subst 8916 8917 8908 9458 9463
+ 8895 1
* 4330 9465
+ 8914 9012
= 9466 9467
* 8883 8
+ 8884 9018
= 9469 9470
all 9471
spec 74 2699 1117
spec 9472 8903 9473
spec 9468 1 9474
subst 8911 8913 8908 9464 9475
mp 8909 8910 9476
intro 9477
mp 8901 8905 9478
intro 9479
mp 8892 1117 9480
intro 9481
gen 9482
mp 8865 8881 9483
intro 9484
dne 9485
mp 8858 1117 9486
intro 9487
gen 9488
mp 8754 8849 9489
intro 9490
dne 9491
mp 8751 1117 9492
intro 9493
gen 9494
mp 434 1117 9495
intro 9496
dne 9497
intro 9498
intro 9499
intro 9500
intro 9501
gen 9502
gen 9503
gen 9504
gen 9505
mp 457 8741 9506
intro 9507
* 6813 69
= 9509 1
* 112 83
* 112 69
* 127 9512
= 9513 1
* 112 7148
* 146 148
= 1 9516
spec 9115 70 9116
refl 406
law 9519
subst 9517 406 9515 9518 9520
= 9513 6689
= 9512 1
* 17 148
= 1 9524
= 9524 1
= 9524 70
refl 7148
law 9528
subst 9527 70 8179 8303 9529
subst 9526 8684 8547 8705 9530
subst 9525 7148 8547 9531 9529
* 17 64
= 9085 1
* 1 69
= 9094 59
refl 9535
law 9537
subst 9536 69 6842 8452 9538
* 8179 5
spec 8295 5 8296
* 70 5
= 9106 8179
refl 9542
law 9544
subst 9543 70 8179 8303 9545
= 1 9106
spec 8278 5 8308
subst 9547 9542 9533 9548 9545
subst 9534 9542 9540 9546 9549
subst 9534 9540 9535 9541 9550
subst 9534 9535 8547 9539 9551
= 9512 309
refl 83
law 9554
subst 9553 59 64 8271 9555
subst 9523 9533 8547 9552 9556
subst 9523 8547 7148 9532 9557
refl 9511
law 9559
subst 9522 83 7148 9558 9560
subst 9514 9515 406 9521 9561
spec 7550 59 7553
subst 9510 9511 406 9562 9563
gen 9564
gen 9565
gen 9566
gen 9567
mp 411 9508 9568
intro 9569
spec 393 1 1117
mp 300 9571 1117
* 168 1
* 17 8176
s 9574
= 9573 9575
imp 9576 89
all 9577
imp 9578 89
s 59
* 6 9580
= 9581 397
spec 9577 9580 1117
s 64
* 193 9584
* 1 1
* 1 9586
s 9587
= 9585 9588
subst 2963 5 193 1117 2965
* 6 5
s 9591
* 2947 9592
= 9593 1
+ 9586 9587
+ 9586 9595
+ 9586 9596
+ 1 9597
+ 1 9598
+ 1 9599
+ 51 9600
+ 51 9601
* 193 193
* 193 9603
s 9604
* 6 6
* 6 9606
s 9607
= 1 9608
= 9608 1
+ 9601 51
+ 395 396
+ 395 9612
+ 395 9613
+ 5 9614
+ 5 9615
+ 5 9616
+ 51 9617
+ 9618 51
= 9619 1
+ 9600 51
+ 51 9621
+ 9617 51
+ 51 9623
= 9624 287
= 9623 1
+ 51 9599
+ 1 9627
spec 7679 9599 7681
+ 9599 51
+ 1 9630
+ 9616 51
+ 5 9632
= 9633 8
= 9632 1
+ 51 9598
+ 1 9636
spec 7679 9598 7681
+ 9598 51
+ 1 9639
+ 9615 51
+ 5 9641
= 9642 8
= 9641 1
+ 51 9597
+ 1 9645
spec 7679 9597 7681
+ 9597 51
+ 1 9648
+ 9614 51
+ 5 9650
= 9651 8
= 9650 1
+ 51 9596
+ 9586 9654
+ 395 287
+ 395 1
+ 51 9657
= 9656 9658
+ 8176 8
+ 8176 1
+ 5 9661
= 9660 9662
all 9663
spec 34 9586 1117
spec 9664 51 9665
spec 9659 9596 9666
+ 9596 51
+ 9586 9668
+ 9613 51
+ 395 9670
= 9671 9657
= 9670 1
+ 51 9595
+ 9586 9674
spec 9659 9595 9666
+ 9595 51
+ 9586 9677
+ 9612 51
+ 395 9679
= 9680 9657
= 9679 1
+ 51 9587
+ 9586 9683
spec 9659 9587 9666
+ 9587 51
+ 9586 9686
+ 396 51
+ 395 9688
= 9689 9657
+ 396 1
+ 1 396
= 9691 9692
spec 15 9587 1117
spec 9693 51 9694
refl 9687
law 9696
subst 9690 9686 9683 9695 9697
+ 9612 1
+ 395 9691
= 9699 9700
+ 8176 5
+ 9702 1
= 9703 9660
all 9704
spec 23 9586 1117
spec 9705 9587 9706
spec 9701 51 9707
subst 9682 9687 9684 9698 9708
subst 9682 9684 9674 9685 9709
refl 9678
law 9711
subst 9681 9677 9674 9710 9712
+ 9613 1
+ 395 9699
= 9714 9715
spec 9705 9595 9706
spec 9716 51 9717
subst 9673 9678 9675 9713 9718
subst 9673 9675 9654 9676 9719
refl 9669
law 9721
subst 9672 9668 9654 9720 9722
+ 9614 1
+ 395 9714
= 9724 9725
spec 9705 9596 9706
spec 9726 51 9727
subst 9653 9669 9655 9723 9728
subst 9653 9655 9645 9667 9729
refl 9649
law 9731
subst 9652 9648 9645 9730 9732
+ 9615 1
+ 5 9724
= 9734 9735
spec 22 9597 6128
spec 9736 51 9737
subst 9644 9649 9646 9733 9738
subst 9644 9646 9636 9647 9739
refl 9640
law 9741
subst 9643 9639 9636 9740 9742
+ 9616 1
+ 5 9734
= 9744 9745
spec 22 9598 6128
spec 9746 51 9747
subst 9635 9640 9637 9743 9748
subst 9635 9637 9627 9638 9749
refl 9631
law 9751
subst 9634 9630 9627 9750 9752
+ 9617 1
+ 5 9744
= 9754 9755
spec 22 9599 6128
spec 9756 51 9757
subst 9626 9631 9628 9753 9758
subst 9626 9628 9601 9629 9759
refl 9622
law 9761
subst 9625 9621 9601 9760 9762
+ 9618 1
+ 51 9754
= 9764 9765
spec 8226 9600 8227
spec 9766 51 9767
subst 9620 9622 9602 9763 9768
s 9601
= 1 9619
+ 9601 0
s 9772
+ 9618 0
s 9774
= 9775 193
add0 9601
law 9777
refl 9773
law 9779
subst 9776 9772 9601 9778 9780
addS 9601 0
law 9782
subst 9620 9773 9770 9781 9783
refl 9611
law 9785
subst 9771 9611 9770 9784 9786
= 9608 193
= 9607 1
+ 1 9586
+ 1 9790
+ 51 9791
* 287 9792
+ 5 395
+ 5 9794
+ 51 9795
* 6345 9796
= 9797 1
+ 1 9596
+ 9792 9799
+ 5 9613
+ 9796 9801
= 9802 1
+ 9791 9799
+ 51 9804
+ 9795 9801
+ 51 9806
= 9807 287
= 9806 1
+ 9790 9799
+ 1 9810
+ 9794 9801
+ 5 9812
= 9813 8
= 9812 1
+ 9586 9799
+ 1 9816
+ 395 9801
+ 5 9818
= 9819 8
+ 395 8
+ 5 9657
= 9821 9822
spec 9664 1 9665
spec 9823 9596 9824
refl 9817
law 9826
subst 9820 9816 9598 9825 9827
+ 9794 1
= 9829 9822
spec 22 9586 6128
spec 9830 9799 9831
subst 9815 9817 9599 9828 9832
refl 9811
law 9834
subst 9814 9810 9599 9833 9835
+ 9795 1
+ 5 9829
= 9837 9838
spec 22 9790 6128
spec 9839 9799 9840
subst 9809 9811 9600 9836 9841
refl 9805
law 9843
subst 9808 9804 9600 9842 9844
+ 9796 1
+ 51 9837
= 9846 9847
spec 8226 9791 8227
spec 9848 9799 9849
subst 9803 9805 9601 9845 9850
* 51 9792
* 1 9792
+ 9852 9853
* 51 9796
* 5 9796
+ 9855 9856
= 9857 1
+ 9792 9853
+ 9796 9856
= 9860 9846
= 9856 1
* 1 9791
+ 52 9863
* 5 9795
+ 1853 9865
= 9866 1
+ 1 9863
+ 5 9865
= 9869 8
= 9865 1
* 1 9790
+ 9586 9872
* 5 9794
+ 395 9874
= 9875 9657
* 5 8
+ 395 59
= 9877 9878
spec 73 1 6232
spec 9879 9586 9880
refl 9873
law 9882
subst 9876 9872 9595 9881 9883
spec 9879 9790 9880
subst 9871 9873 9596 9884 9885
refl 9868
law 9887
subst 9870 9863 9596 9886 9888
+ 1 9865
= 9866 9890
refl 9864
law 9892
subst 9891 52 1 1856 9893
subst 9867 9868 9799 9889 9894
spec 6246 9791 6247
subst 9862 9864 9799 9895 9896
refl 9859
law 9898
subst 9861 9853 9799 9897 9899
+ 1 9856
= 9857 9901
= 9855 1
* 51 9791
+ 8351 9904
* 51 9795
+ 8351 9906
= 9907 1
+ 51 9904
+ 51 9906
= 9910 287
= 9906 1
* 51 9790
+ 55 9913
* 51 9794
+ 218 9915
= 9916 1
+ 1 9913
+ 5 9915
= 9919 8
= 9915 1
* 51 9586
+ 55 9922
* 51 395
+ 218 9924
= 9925 1
+ 1 9922
+ 5 9924
= 9928 8
spec 56 9586 1117
refl 9927
law 9931
subst 9929 9922 9586 9930 9932
+ 1 9924
= 9925 9934
refl 9923
law 9936
subst 9935 55 1 6748 9937
subst 9926 9927 9790 9933 9938
spec 7647 1 7648
spec 7646 9586 9940
subst 9921 9923 9790 9939 9941
refl 9918
law 9943
subst 9920 9913 9790 9942 9944
+ 1 9915
= 9916 9946
refl 9914
law 9948
subst 9947 55 1 6748 9949
subst 9917 9918 9791 9945 9950
spec 7646 9790 9940
subst 9912 9914 9791 9951 9952
refl 9909
law 9954
subst 9911 9904 9791 9953 9955
+ 1 9906
= 9907 9957
refl 9905
law 9959
subst 9958 8351 51 8366 9960
subst 9908 9909 9792 9956 9961
spec 8373 9791 8374
subst 9903 9905 9792 9962 9963
refl 9854
law 9965
subst 9902 9852 9792 9964 9966
subst 9858 9859 9800 9900 9967
spec 6349 1 6350
spec 6348 9792 9969
subst 9798 9854 9800 9968 9970
subst 9798 9800 9601 9851 9971
* 287 9603
* 6345 9606
= 9974 6346
= 9606 1
* 287 287
* 6345 6345
= 9978 1
+ 287 9790
spec 8225 9790 8815
* 1 287
+ 8371 9982
* 51 6345
* 5 6345
+ 9984 9985
= 9986 1
+ 287 9982
+ 6345 9985
= 9989 8224
= 9985 1
+ 52 9586
+ 1853 395
+ 1 395
= 9993 9994
refl 9992
law 9996
subst 9995 52 1 1856 9997
spec 6246 1 6247
subst 9991 9992 9790 9998 9999
refl 9988
law 10001
subst 9990 9982 9790 10000 10002
+ 1 9985
= 9986 10004
= 9984 1
+ 8351 218
= 10007 1
+ 51 55
+ 51 218
= 10010 287
refl 10009
law 10012
subst 10011 55 1 6748 10013
+ 1 218
= 10007 10015
refl 8372
law 10017
subst 10016 8351 51 8366 10018
subst 10008 10009 287 10014 10019
spec 8373 1 8374
subst 10006 8372 287 10020 10021
refl 9983
law 10023
subst 10005 8371 287 10022 10024
subst 9987 9988 9980 10003 10025
spec 6348 287 9969
subst 9979 9983 9980 10026 10027
subst 9979 9980 9792 9981 10028
* 287 193
* 6345 6
= 10031 6346
refl 10030
law 10033
subst 10032 193 287 8838 10034
* 1 6
= 9606 10036
refl 9603
law 10038
subst 10037 193 287 8838 10039
subst 9976 10030 9977 10035 10040
subst 9976 9977 9792 10029 10041
refl 9973
law 10043
subst 9975 9603 9792 10042 10044
* 1 9606
= 9607 10046
refl 9604
law 10048
subst 10047 193 287 8838 10049
subst 9789 9973 9793 10045 10050
subst 9789 9793 9601 9972 10051
refl 9605
law 10053
subst 9788 9604 9601 10052 10054
subst 9610 9770 9611 9787 10055
subst 9610 9611 9602 9769 10056
subst 9609 9605 9602 10057 10054
+ 51 287
+ 51 9790
* 10059 10060
+ 51 6345
+ 51 9794
* 10062 10063
= 10064 1
+ 1 9799
+ 51 10066
+ 10060 10067
+ 5 9801
+ 51 10069
+ 10063 10070
= 10071 1
+ 9790 10067
+ 51 10073
+ 9794 10070
+ 51 10075
= 10076 287
= 10075 1
+ 9586 10067
+ 1 10079
+ 395 10070
+ 5 10081
= 10082 8
= 10081 1
+ 9586 10066
+ 51 10085
+ 395 10069
+ 51 10087
= 10088 287
= 10087 1
spec 9823 9799 9824
subst 10090 9817 9599 9828 10091
refl 10086
law 10093
subst 10089 10085 9599 10092 10094
spec 9659 10066 9666
subst 10084 10086 9627 10095 10096
refl 10080
law 10098
subst 10083 10079 9627 10097 10099
spec 9830 10067 9831
subst 10078 10080 9628 10100 10101
subst 10078 9628 9601 9629 10102
refl 10074
law 10104
subst 10077 10073 9601 10103 10105
+ 10063 1
+ 51 9829
= 10107 10108
spec 8226 9790 8227
spec 10109 10067 10110
subst 10072 10074 9602 10106 10111
* 51 10060
* 287 10060
+ 10113 10114
* 51 10063
* 6345 10063
+ 10116 10117
= 10118 1
+ 10060 10114
+ 10063 10117
= 10121 10107
= 10117 1
+ 1 9595
+ 10060 10124
+ 5 9612
+ 10063 10126
= 10127 1
+ 9790 10124
+ 51 10129
+ 9794 10126
+ 51 10131
= 10132 287
= 10131 1
+ 9586 10124
+ 1 10135
+ 395 10126
+ 5 10137
= 10138 8
spec 9823 9595 9824
refl 10136
law 10141
subst 10139 10135 9799 10140 10142
spec 9830 10124 9831
subst 10134 10136 10066 10143 10144
refl 10130
law 10146
subst 10133 10129 10066 10145 10147
spec 10109 10124 10110
subst 10128 10130 10067 10148 10149
* 1 10060
+ 10113 10151
* 5 10063
+ 10116 10153
= 10154 1
+ 10060 10151
+ 10063 10153
= 10157 10107
= 10153 1
+ 52 9872
+ 1853 9874
= 10161 1
+ 1 9872
+ 5 9874
= 10164 8
refl 10163
law 10166
subst 10165 9872 9595 9881 10167
+ 1 9874
= 10161 10169
refl 10160
law 10171
subst 10170 52 1 1856 10172
subst 10162 10163 10124 10168 10173
spec 6246 9790 6247
subst 10159 10160 10124 10174 10175
refl 10156
law 10177
subst 10158 10151 10124 10176 10178
+ 1 10153
= 10154 10180
= 10116 1
+ 8351 9913
+ 8351 9915
= 10184 1
+ 51 9913
+ 51 9915
= 10187 287
refl 10186
law 10189
subst 10188 9913 9790 9942 10190
= 10184 9946
refl 10183
law 10193
subst 10192 8351 51 8366 10194
subst 10185 10186 10060 10191 10195
spec 8373 9790 8374
subst 10182 10183 10060 10196 10197
refl 10152
law 10199
subst 10181 10113 10060 10198 10200
subst 10155 10156 10125 10179 10201
spec 6348 10060 9969
subst 10123 10152 10125 10202 10203
subst 10123 10125 10067 10150 10204
refl 10120
law 10206
subst 10122 10114 10067 10205 10207
+ 1 10117
= 10118 10209
refl 10115
law 10211
subst 10210 10113 10060 10198 10212
subst 10119 10120 10068 10208 10213
* 10062 1
+ 55 6346
= 10215 10216
spec 6349 287 6350
spec 10217 10060 10218
subst 10065 10115 10068 10214 10219
subst 10065 10068 9602 10112 10220
* 193 1
s 10222
* 10059 10223
* 10062 9592
= 10225 10215
= 9592 1
+ 9790 51
+ 9794 51
= 10229 1
+ 51 9586
+ 1 10231
spec 7679 9586 7681
+ 9586 51
+ 1 10234
+ 395 51
+ 5 10236
= 10237 8
= 9657 9994
spec 15 9586 1117
spec 10239 51 10240
refl 10235
law 10242
subst 10238 10234 10231 10241 10243
spec 9830 51 9831
subst 10230 10235 10232 10244 10245
subst 10230 10232 10060 10233 10246
s 9790
= 1 10229
+ 9790 0
s 10250
+ 9794 0
s 10252
= 10253 193
add0 9790
law 10255
refl 10251
law 10257
subst 10254 10250 9790 10256 10258
addS 9790 0
law 10260
subst 10230 10251 10248 10259 10261
refl 10228
law 10263
subst 10249 10228 10248 10262 10264
= 9592 193
= 9591 1
* 287 1
* 6345 5
= 10269 1
+ 55 9586
+ 218 395
= 10272 9994
refl 10271
law 10274
subst 10273 55 1 6748 10275
spec 6348 1 9969
subst 10270 10271 9790 10276 10277
= 9591 64
refl 10222
law 10280
subst 10279 193 287 8838 10281
subst 10267 10268 9790 10278 10282
refl 10223
law 10284
subst 10266 10222 9790 10283 10285
subst 10227 10248 10228 10265 10286
subst 10227 10228 10060 10247 10287
refl 10224
law 10289
subst 10226 10223 10060 10288 10290
* 1 9592
= 9593 10292
s 193
= 2947 1
+ 287 51
+ 6345 51
= 10297 1
+ 51 8819
+ 51 8791
= 10300 287
refl 10299
law 10302
subst 10301 8819 287 8821 10303
spec 8225 51 8815
subst 10298 10299 10059 10304 10305
s 287
= 1 10297
+ 287 0
s 10309
+ 6345 0
s 10311
= 10312 193
add0 287
law 10314
refl 10310
law 10316
subst 10313 10309 287 10315 10317
addS 287 0
law 10319
subst 10298 10310 10307 10318 10320
refl 10296
law 10322
subst 10308 10296 10307 10321 10323
= 2947 193
refl 10294
law 10326
subst 10325 193 287 8838 10327
subst 10295 10307 10296 10324 10328
subst 10295 10296 10059 10306 10329
* 10294 10223
refl 10331
law 10332
subst 10293 10294 10059 10330 10333
subst 9594 10224 10061 10291 10334
subst 9594 10061 9602 10221 10335
subst 9594 9602 9605 10058 10336
subst 9589 193 5 9590 10337
mp 9582 9583 10338
intro 10339
mp 9579 1117 10340
intro 10341
gen 10342
mp 196 9572 10343
intro 10344
dne 10345
intro 10346
gen 10347
mp 403 9570 10348
intro 10349
spec 198 1 1117
= 0 1
imp 10352 89
imp 300 10353
spec 189 0 1117
spec 10354 1 10355
mp 300 10356 1117
subst 4939 1 0 1117 5061
mp 10352 10357 10358
intro 10359
mp 192 10351 10360
intro 10361
gen 10362
mp 394 10350 10363
intro 10364
imp 381 89
all 10366
= 4724 17
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
imp 672 10372
imp 10373 89
imp 10374 89
all 10375
imp 10376 89
* 193 5
spec 371 10378 1117
spec 10377 17 10379
imp 680 89
all 10381
imp 10382 89
spec 10381 1 1117
imp 4731 680
* 437 1
+ 10386 5
= 10387 568
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
imp 2362 10392
imp 10393 89
imp 10394 2371
all 10395
= 374 575
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
imp 242 10401
imp 10402 89
= 575 244
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
imp 242 10408
imp 10409 89
imp 10403 10410
all 10411
all 10412
spec 385 112 1117
spec 10413 17 10414
spec 10396 5 10415
spec 10385 1 10416
mp 381 10417 1117
mp 251 10384 10418
intro 10419
mp 10383 1117 10420
intro 10421
gen 10422
mp 10367 10380 10423
intro 10424
dne 10425
gen 10426
gen 10427
gen 10428
mp 392 10365 10429
intro 10430
mp 380 1117 4870
intro 10432
dne 10433
mp 242 1117 10434
mp 378 1117 1117
intro 10436
intro 10437
mp 380 1117 10438
intro 10439
dne 10440
spec 520 1 1117
= 420 1
= 1 4883
subst 10444 374 127 1117 4894
subst 10443 374 244 4895 10445
mp 245 10442 10446
intro 10447
mp 522 1117 10448
intro 10449
gen 10450
mp 377 10441 10451
intro 10452
dne 10453
mp 248 10435 10454
intro 10455
intro 10456
gen 10457
gen 10458
gen 10459
gen 10460
mp 386 10431 10461
intro 10462
= 360 168
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
imp 358 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 370 10473
all 10474
= 7 168
imp 10476 89
all 10477
imp 10478 89
+ 9573 5
= 10480 0
imp 10481 89
all 10482
imp 10483 89
imp 10484 89
imp 10479 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
ind 370
+ 58 0
= 10492 0
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
imp 291 10497
imp 10498 89
spec 10488 0 1117
mp 291 1117 8756
* 193 0
+ 10502 0
= 10503 0
spec 10494 0 1117
* 6 0
+ 10506 0
= 10507 1
mul0 193
law 10509
add0 10502
law 10511
subst 10508 10502 0 10510 10512
mp 10504 10505 10513
intro 10514
mp 10496 10501 10515
intro 10516
mp 10499 10500 10517
intro 10518
mp 10490 10491 10519
+ 627 5
= 10521 354
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
imp 7848 10526
imp 10527 89
imp 10528 89
all 10529
imp 10530 89
mp 364 1117 1117
intro 10532
intro 10533
mp 366 1117 10534
intro 10535
dne 10536
+ 4935 5
= 10538 617
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
imp 7935 10543
imp 10544 89
imp 10545 89
all 10546
imp 10547 89
= 6 354
imp 10549 89
= 2633 617
imp 10551 89
all 10552
imp 10553 89
+ 627 168
= 10555 354
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
imp 10554 10560
imp 10561 89
spec 10546 6 1117
imp 8790 89
= 2639 5
imp 10565 89
all 10566
imp 10567 89
imp 10564 10568
imp 2684 10569
spec 210 6 1117
spec 10570 354 10571
mp 4036 10572 1117
mp 10550 10573 1117
mp 10554 1117 10574
+ 359 6
= 10576 168
spec 10557 1 1117
+ 624 168
= 10579 1
s 360
s 4917
= 10582 193
refl 10581
law 10584
subst 10583 360 17 1117 10585
addS 359 5
law 10587
subst 10580 10581 168 10586 10588
mp 10577 10578 10589
intro 10590
mp 10559 10575 10591
intro 10592
mp 10562 10563 10593
intro 10594
mp 10548 1117 10595
intro 10596
+ 627 0
= 10598 354
imp 10599 89
all 10600
imp 10601 89
imp 10602 89
imp 5694 10603
imp 10604 89
spec 10546 0 1117
spec 291 112 1117
mp 5694 1117 10607
* 354 193
+ 10609 0
= 10610 168
spec 10600 193 1117
+ 5366 0
= 10613 1
+ 359 354
= 5207 1
+ 64 1
+ 64 168
= 10617 10618
= 1 617
= 1 168
refl 6
law 10622
subst 10621 6 354 1117 10623
refl 354
law 10625
subst 10620 354 6 10624 10626
+ 58 6
refl 10628
law 10629
subst 10619 6 354 10627 10630
subst 10616 10576 168 10589 10631
mulS 354 1
law 10633
add0 10609
law 10635
subst 10614 10609 10615 10634 10636
subst 10614 10615 168 10632 10637
mp 10611 10612 10638
intro 10639
mp 10602 10608 10640
intro 10641
mp 10605 10606 10642
intro 10643
mp 10548 1117 10644
intro 10645
mp 10550 10597 10646
intro 10647
dne 10648
mp 10548 1117 10649
intro 10650
gen 10651
mp 363 10537 10652
intro 10653
dne 10654
intro 10655
mp 366 1117 5096
intro 10657
dne 10658
mp 358 10656 10659
mp 10531 1117 10660
intro 10661
gen 10662
mp 369 1117 10663
intro 10664
dne 10665
intro 10666
gen 10667
mp 10475 10520 10668
gen 10669
mp 372 10463 10670
intro 10671
= 8 354
imp 10673 89
all 10674
imp 10675 89
imp 10676 339
imp 300 10677
all 10678
imp 10679 343
imp 10680 89
imp 10681 89
imp 300 10682
imp 10683 89
imp 10684 89
all 10685
imp 10686 89
imp 351 10687
all 10688
= 8 0
imp 10690 89
all 10691
imp 10692 89
imp 10693 339
imp 300 10694
all 10695
imp 10696 200
imp 10697 89
imp 10698 89
imp 300 10699
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
ind 351
= 59 168
imp 10706 89
all 10707
imp 10708 89
imp 10693 10709
imp 300 10710
all 10711
imp 102 89
imp 10712 10713
imp 10714 89
imp 10715 89
imp 291 10716
imp 10717 89
spec 10702 193 1117
= 287 0
imp 10720 89
all 10721
imp 10722 89
spec 181 0 1117
imp 108 300
imp 296 10725
all 10726
spec 125 51 1117
spec 10727 1 10728
spec 10726 0 10729
mp 300 10730 1117
mp 10693 10731 1117
mp 10723 10724 10732
intro 10733
dne 10734
intro 10735
intro 10736
gen 10737
mp 10712 1117 10738
mp 102 10739 4706
intro 10740
mp 10715 10501 10741
intro 10742
mp 10718 10719 10743
intro 10744
mp 10704 10705 10745
= 8 617
imp 10747 89
all 10748
imp 10749 89
imp 10750 339
imp 300 10751
all 10752
imp 691 89
imp 10753 10754
imp 10755 89
imp 10756 89
imp 300 10757
imp 10758 89
imp 10759 89
all 10760
imp 10761 89
* 5 168
= 287 10763
imp 10764 89
all 10765
imp 10766 89
* 17 354
= 59 10768
imp 10769 89
all 10770
imp 10771 89
imp 10676 10772
imp 300 10773
all 10774
= 113 10763
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
imp 10775 10780
imp 10781 89
imp 10782 89
imp 10767 10783
imp 10784 89
spec 10760 10036 1117
= 287 168
imp 10787 89
all 10788
imp 10789 89
spec 307 1 1117
spec 306 6 10791
mp 300 10792 1117
spec 291 5 1117
mp 10790 10793 10794
mp 10767 1117 10795
imp 10621 89
= 70 112
imp 10798 89
all 10799
imp 10800 89
= 70 148
imp 10802 89
all 10803
imp 10804 89
imp 10801 10805
spec 320 1 1117
spec 319 5 10807
spec 10806 168 10808
imp 419 472
imp 300 10810
spec 10811 1 1117
mp 300 10812 1117
spec 322 17 8058
spec 209 168 5472
mp 10676 10815 1117
mp 10797 10816 1117
mp 358 10814 10817
mp 335 10813 10818
mp 339 10809 10819
mp 10772 1117 10820
intro 10821
= 64 10763
spec 10770 5 1117
= 8179 10768
subst 4939 1 168 1117 5061
* 1 354
= 359 10827
spec 66 168 1117
spec 10828 5 10829
subst 10825 168 1 10826 10830
mp 10823 10824 10831
intro 10832
mp 10772 1117 10833
intro 10834
mp 10797 10822 10835
intro 10836
dne 10837
intro 10838
intro 10839
gen 10840
mp 10775 1117 10841
= 8 10763
imp 10843 89
all 10844
imp 10845 89
spec 3822 1 3823
spec 5639 10036 10847
mp 121 10848 1117
spec 330 1 1117
spec 329 6 10850
mp 10790 10851 10794
mp 10846 10849 10852
mp 10779 10842 10853
intro 10854
mp 10782 10796 10855
intro 10856
mp 10785 10786 10857
intro 10858
intro 10859
mp 121 1117 1117
intro 10861
intro 10862
mp 344 1117 10863
intro 10864
dne 10865
mp 121 10860 10866
intro 10867
mp 342 1117 1117
intro 10869
intro 10870
mp 344 1117 10871
intro 10872
dne 10873
mp 342 10868 10874
intro 10875
mp 345 1117 1117
intro 10877
intro 10878
mp 347 1117 10879
intro 10880
dne 10881
mp 345 10876 10882
intro 10883
mp 347 1117 3997
intro 10885
dne 10886
mp 300 10884 10887
intro 10888
mp 348 10889 1117
mp 10762 1117 10890
intro 10891
gen 10892
mp 350 1117 10893
intro 10894
dne 10895
intro 10896
gen 10897
mp 10689 10746 10898
gen 10899
mp 353 10672 10900
intro 10901
+ 6181 1
= 10903 69
imp 10904 89
all 10905
imp 10906 89
= 25 6181
imp 10908 89
all 10909
imp 10910 89
= 113 7032
imp 10912 89
all 10913
imp 10914 89
+ 7032 1
= 10916 5
imp 10917 89
all 10918
imp 10919 89
imp 10920 121
imp 10915 10921
spec 5640 1853 5641
spec 10922 59 10923
= 5 1853
spec 5479 1853 5480
= 1 6181
refl 1853
law 10928
subst 10927 1853 5 6204 10929
mp 10925 10926 10930
mp 10911 10924 10931
= 10916 148
imp 10933 89
all 10934
imp 10935 89
imp 300 10936
imp 1257 10937
= 147 7043
imp 10939 89
all 10940
imp 10941 89
imp 108 10942
imp 1371 10943
all 10944
= 1528 112
imp 10946 89
all 10947
imp 10948 89
* 420 17
+ 10950 1
= 10951 148
imp 10952 89
all 10953
imp 10954 89
imp 108 10955
imp 10949 10956
all 10957
all 10958
spec 157 5 1117
spec 10959 5 10960
spec 10945 51 10961
spec 10938 1 10962
mp 1128 10963 4030
mp 300 10964 1117
mp 10907 10932 10965
intro 10966
gen 10967
gen 10968
mp 331 10902 10969
intro 10970
+ 8793 1
= 10972 8791
imp 10973 89
all 10974
imp 10975 89
= 6910 18
imp 10977 89
all 10978
imp 10979 89
imp 10980 5637
all 10981
spec 166 5 1117
spec 10982 1 10983
spec 164 51 10984
= 169 8791
imp 10986 89
all 10987
imp 10988 89
= 10972 168
imp 10990 89
all 10991
imp 10992 89
+ 7195 1
= 10994 354
imp 10995 89
all 10996
imp 10997 89
= 10994 5
imp 10999 89
all 11000
imp 11001 89
imp 2684 11002
imp 10998 11003
+ 6358 1
= 11005 17
imp 11006 89
all 11007
imp 11008 89
= 11005 5
imp 11010 89
all 11011
imp 11012 89
imp 108 11013
imp 11009 11014
all 11015
spec 125 8791 1117
spec 11016 6 11017
spec 11004 8819 11018
= 8791 6
imp 8795 11002
spec 110 8791 1117
spec 11021 6 11022
subst 10621 6 6345 8808 10623
subst 8795 6345 6 11024 8792
mp 11020 11023 11025
mp 10993 11019 11026
= 7 8791
imp 11028 89
all 11029
imp 11030 89
= 721 168
imp 11032 89
all 11033
imp 11034 89
imp 186 2684
imp 11035 11036
spec 4087 193 4088
spec 11037 8819 11038
mp 173 11039 1117
= 193 8819
imp 8818 186
spec 110 193 1117
spec 11042 8819 11043
subst 8822 8819 287 8821 8836
subst 8818 287 8819 11045 8838
mp 11041 11044 11046
mp 11031 11040 11047
mp 10989 11027 11048
mp 10976 10985 11049
intro 11050
gen 11051
gen 11052
mp 324 10971 11053
intro 11054
= 6689 404
imp 11056 89
all 11057
imp 11058 89
* 112 64
= 11060 69
spec 11057 64 1117
* 127 6842
= 11063 1
* 309 5
* 7043 17
= 11066 8179
refl 11065
law 11068
subst 11067 309 17 1117 11069
= 1 11066
spec 7551 1 7552
spec 7078 5 11072
subst 11071 11065 11060 11073 11069
subst 11064 11065 69 11070 11074
mp 11061 11062 11075
intro 11076
mp 11059 1117 11077
intro 11078
gen 11079
mp 312 1117 11080
intro 11081
dne 11082
intro 11083
gen 11084
gen 11085
gen 11086
mp 321 11055 11087
intro 11088
+ 8351 1
= 11090 69
imp 11091 89
all 11092
imp 11093 89
= 287 8351
imp 11095 89
all 11096
imp 11097 89
= 11090 5
imp 11099 89
all 11100
imp 11101 89
imp 11102 300
imp 11098 11103
spec 10727 8351 10728
spec 11104 59 11105
= 51 8351
= 51 1
imp 11108 300
spec 110 51 1117
spec 11109 8351 11110
= 1 8351
refl 8351
law 11113
subst 11112 8351 51 8366 11114
mp 11107 11111 11115
mp 11098 11106 11116
= 11090 148
imp 11118 89
all 11119
imp 11120 89
imp 300 11121
imp 549 11122
= 5705 7043
imp 11124 89
all 11125
imp 11126 89
imp 108 11127
imp 415 11128
all 11129
spec 5720 5 5721
spec 11130 51 11131
spec 11123 1 11132
mp 296 11133 1117
mp 300 11134 1117
mp 11094 11117 11135
intro 11136
intro 11137
gen 11138
gen 11139
mp 308 11089 11140
intro 11141
imp 97 291
spec 175 0 1117
spec 11143 1 11144
mp 97 11145 7830
gen 11146
mp 292 11142 11147
intro 11148
= 51 225
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
imp 223 11154
imp 11155 89
= 51 244
imp 11157 89
all 11158
imp 11159 89
imp 11160 89
imp 242 11161
imp 11162 89
= 51 263
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
imp 261 11168
imp 11169 89
imp 11163 11170
imp 236 11171
all 11172
all 11173
imp 11156 89
imp 11174 11175
imp 11176 89
imp 11177 89
imp 11156 11178
imp 11179 89
imp 11180 89
all 11181
imp 11182 89
spec 284 51 1117
s 8351
= 217 11185
imp 11186 89
all 11187
imp 11188 89
* 1 11185
+ 11190 51
= 51 11191
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
imp 11189 11196
imp 11197 89
* 168 51
s 11199
= 7 11200
imp 11201 89
all 11202
imp 11203 89
* 1 11200
+ 11205 5
= 51 11206
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
imp 11204 11211
imp 11212 89
* 255 51
s 11214
= 254 11215
imp 11216 89
all 11217
imp 11218 89
* 1 11215
+ 11220 252
= 51 11221
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
imp 11219 11226
imp 11227 89
imp 11213 11228
imp 236 11229
all 11230
all 11231
imp 11198 89
imp 11232 11233
imp 11234 89
imp 11235 89
imp 11198 11236
imp 11237 89
spec 11181 51 1117
+ 216 0
= 11240 11185
spec 11187 0 1117
= 11240 1
+ 51 51
= 1 11185
= 11185 1
= 1 11244
= 11244 1
+ 51 0
s 11249
= 11250 193
add0 51
law 11252
refl 11250
law 11254
subst 11251 11249 51 11253 11255
addS 51 0
law 11257
subst 11248 11250 216 11256 11258
refl 11244
law 11260
subst 11247 11244 216 11259 11261
= 11185 193
refl 11185
law 11264
subst 11263 8351 51 8366 11265
subst 11246 216 11244 11262 11266
subst 11245 11185 11244 11267 11265
+ 11244 0
add0 11244
law 11270
= 11240 8824
refl 11240
law 11273
subst 11272 216 11244 11262 11274
subst 11243 11269 11244 11271 11275
subst 11243 11244 11185 11268 11276
mp 11241 11242 11277
intro 11278
mp 11189 1117 11279
* 0 11185
+ 11281 51
= 51 11282
spec 11193 0 1117
= 1 11282
= 11282 1
+ 0 51
spec 3 51 1117
= 11282 8819
= 11281 1
* 0 11244
spec 49 11244 1117
= 11281 48
refl 11281
law 11294
subst 11293 11185 11244 11267 11295
subst 11290 11291 0 11292 11296
refl 11282
law 11298
subst 11289 11281 0 11297 11299
subst 11286 11287 51 11288 11300
subst 11285 11282 51 11301 11299
mp 11283 11284 11302
intro 11303
mp 11195 11280 11304
intro 11305
mp 11198 1117 11306
mp 11232 1117 4100
mp 11198 11308 11306
intro 11309
mp 11235 11307 11310
intro 11311
mp 11238 11239 11312
intro 11313
mp 11183 11184 11314
intro 11315
mp 286 11149 11316
intro 11317
spec 4087 1 4088
spec 7824 5 11319
spec 2928 1 2929
mp 108 11321 1117
mp 187 11322 1117
mp 186 11320 11323
mp 204 11324 1117
mp 1122 4070 11325
intro 11326
dne 11327
intro 11328
intro 11329
gen 11330
gen 11331
mp 215 11318 11332
intro 11333
mp 192 10351 1117
= 618 112
imp 11336 89
all 11337
imp 11338 89
spec 11337 1 1117
+ 617 5
= 11341 1
= 1 133
refl 135
law 11344
subst 11343 135 17 1117 11345
subst 5996 17 135 11346 6003
= 11341 128
+ 51 3829
+ 112 193
+ 127 6
= 1 11351
= 11351 1
+ 112 287
+ 127 6345
= 11355 1
+ 51 113
+ 51 3645
= 11358 287
spec 6582 1 6583
refl 11357
law 11361
subst 11359 113 3829 11360 11362
+ 127 287
+ 51 128
= 11364 11365
spec 6594 51 6595
spec 11366 1 11367
subst 11356 11357 11349 11363 11368
= 11351 128
refl 11350
law 11371
subst 11370 193 287 8838 11372
subst 11353 11354 11349 11369 11373
subst 11352 11350 11349 11374 11372
+ 6987 1
+ 6326 5
= 11377 1
+ 6326 1
= 11379 11365
spec 8226 112 8227
spec 11380 1 11381
subst 11378 11357 11349 11363 11382
= 11341 13
refl 721
law 11385
subst 11384 354 6987 7212 11386
subst 11342 11376 11349 11383 11387
subst 11342 11349 11350 11375 11388
subst 11348 193 5 9590 11389
subst 11342 135 17 11347 11390
mp 7819 11340 11391
intro 11392
mp 11339 1117 11393
intro 11394
gen 11395
mp 196 11335 11396
intro 11397
dne 11398
mp 7822 1117 11399
intro 11400
= 112 1
= 112 113
= 1 1313
refl 1188
law 11405
subst 11404 1188 17 9207 11406
subst 11403 0 1 10358 11407
subst 11402 25 5 1117 11408
mp 37 1117 11409
intro 11410
dne 11411
mp 7822 1117 11412
intro 11413
mp 192 11401 11414
intro 11415
dne 11416
mp 7822 1117 11417
intro 11418
gen 11419
mp 107 1117 11420
intro 11421
dne 11422
intro 11423
intro 11424
gen 11425
gen 11426
mp 211 11334 11427
intro 11428
imp 186 89
= 8 168
imp 11431 89
all 11432
imp 11433 89
imp 11430 11434
all 11435
imp 206 11436
all 11437
imp 97 89
imp 11439 10693
all 11440
ind 206
mp 97 1117 7830
intro 11443
dne 11444
intro 11445
gen 11446
mp 11441 11442 11447
= 25 354
imp 11449 89
all 11450
imp 11451 89
spec 175 1 1117
spec 174 17 11453
imp 10754 419
spec 11455 1 1117
= 618 6
imp 11457 89
all 11458
imp 11459 89
imp 691 11460
spec 175 17 1117
spec 11461 1 11462
mp 121 11463 1117
subst 4084 193 5 9590 11464
mp 7822 1117 11465
intro 11466
mp 343 11456 11467
mp 335 11454 11468
subst 10750 193 5 9590 11469
mp 11452 1117 11470
intro 11471
gen 11472
mp 196 11335 11473
intro 11474
dne 11475
mp 11434 1117 11476
intro 11477
spec 97 6 1117
subst 10676 0 1 10358 11479
mp 11434 1117 11480
intro 11481
mp 192 11478 11482
intro 11483
dne 11484
intro 11485
gen 11486
intro 11487
gen 11488
mp 11438 11448 11489
mp 207 11429 11490
intro 11491
= 193 0
imp 11493 89
= 6 193
imp 11495 89
all 11496
imp 11497 89
imp 11494 11498
imp 198 11499
all 11500
= 0 0
imp 11502 89
= 0 193
imp 11504 89
all 11505
imp 11506 89
imp 11503 11507
ind 198
refl 0
law 11510
mp 11502 1117 11511
intro 11512
dne 11513
intro 11514
mp 11508 11509 11515
= 193 193
spec 11496 1 1117
refl 193
law 11519
mp 11517 11518 11520
intro 11521
intro 11522
intro 11523
gen 11524
mp 11501 11516 11525
mp 199 11492 11526
intro 11527
mp 186 11320 1117
spec 110 1 1117
spec 109 5 11530
subst 2963 5 1 1117 2965
mp 4939 11531 11532
mp 204 11529 11533
mp 1122 4070 11534
intro 11535
intro 11536
gen 11537
gen 11538
mp 190 11528 11539
intro 11540
nz 1
law 11542
+ 5 193
= 11544 1186
+ 1 6
= 11546 8824
= 6 0
imp 11547 11548
+ 1 168
= 11550 13
= 168 5
imp 11551 11552
all 11553
spec 46 193 1117
spec 11554 0 11555
spec 11549 5 11556
+ 17 6
= 11558 1
= 1 1188
refl 1186
law 11561
subst 11560 1186 5 1848 11562
subst 8774 5 1186 11563 1117
+ 17 6345
= 11565 1
+ 17 287
= 11567 8784
spec 6435 51 6436
spec 11568 1 11569
subst 11566 7678 8771 8782 11570
= 11558 25
refl 11544
law 11573
subst 11572 193 287 8838 11574
subst 11559 7677 8771 11571 11575
subst 11559 8771 7 8813 11576
subst 11559 7 1186 11564 11577
mp 11545 11557 11578
mp 11493 11543 11579
mp 89 1117 11580
intro 11581
gen 11582
mp 179 1117 11583
intro 11584
dne 11585
intro 11586
gen 11587
mp 182 11541 11588
intro 11589
spec 11033 1 1117
+ 354 5
= 11592 193
= 1 135
refl 25
law 11595
subst 11594 25 5 1117 11596
subst 2963 5 25 11597 2965
= 11592 1
+ 51 42
s 25
s 135
= 1 11602
= 11602 1
+ 42 51
+ 5 112
+ 11606 51
= 11607 1
+ 1 8775
spec 7679 17 7681
+ 1 8793
+ 5 7195
= 11612 8
refl 11611
law 11614
subst 11613 8793 8775 9202 11615
+ 11606 1
= 11617 6433
spec 22 17 6128
spec 11618 51 11619
subst 11608 11611 11609 11616 11620
subst 11608 11609 11600 11610 11621
s 42
= 1 11607
+ 42 0
s 11625
+ 11606 0
s 11627
= 11628 193
add0 42
law 11630
refl 11626
law 11632
subst 11629 11625 42 11631 11633
addS 42 0
law 11635
subst 11608 11626 11623 11634 11636
refl 11605
law 11638
subst 11624 11605 11623 11637 11639
= 11602 193
spec 3830 1 3831
refl 11601
law 11643
subst 11641 25 42 11642 11644
subst 11604 11623 11605 11640 11645
subst 11604 11605 11600 11622 11646
subst 11603 11601 11600 11647 11644
+ 6987 5
= 11649 1
+ 51 135
= 11651 287
refl 8784
law 11653
subst 11652 25 42 11642 11654
= 11376 11357
spec 8226 17 8227
spec 11656 1 11657
subst 11650 8784 11600 11655 11658
= 11592 13
refl 169
law 11661
subst 11660 168 8775 9217 11662
subst 11599 8783 11600 11659 11663
subst 11599 11600 11601 11648 11664
subst 11593 25 5 11598 11665
mp 170 11591 11666
intro 11667
mp 11035 1117 11668
intro 11669
gen 11670
mp 107 1117 11671
intro 11672
dne 11673
intro 11674
gen 11675
gen 11676
mp 176 11590 11677
intro 11678
spec 130 1 1117
+ 113 5
= 11681 18
= 6910 113
= 3645 112
imp 11683 11684
= 3514 8
= 3513 5
imp 11686 11687
all 11688
spec 40 113 1117
spec 11689 17 11690
spec 11685 5 11691
+ 3645 17
= 11693 1
+ 1 11606
+ 133 5
= 1 11696
= 11696 1
+ 17 127
+ 11699 5
= 11700 1
+ 5 3829
spec 32 112 6451
+ 17 3645
= 11704 25
refl 6433
law 11706
subst 11705 113 3829 11360 11707
+ 11699 1
+ 17 128
= 11709 11710
spec 6085 112 6086
spec 11711 1 11712
subst 11701 6433 11702 11708 11713
subst 11701 11702 11695 11703 11714
= 11696 13
spec 6582 5 6583
refl 159
law 11718
subst 11716 135 11606 11717 11719
subst 11698 11617 11695 11715 11720
subst 11697 159 11695 11721 11719
+ 3829 5
+ 5 127
+ 11724 17
= 11725 1
+ 1 135
+ 5 133
= 11728 8
refl 11727
law 11730
subst 11729 135 11606 11717 11731
+ 11724 1
= 11733 6603
spec 22 112 6128
spec 11734 5 11735
subst 11726 11727 11695 11732 11736
= 11693 42
refl 11681
law 11739
subst 11738 113 3829 11360 11740
subst 11694 11723 11695 11737 11741
subst 11694 11695 159 11722 11742
subst 11694 159 18 1117 11743
mp 11682 11692 11744
mp 114 11680 11745
intro 11746
mp 132 1117 11747
intro 11748
gen 11749
mp 162 1117 11750
intro 11751
dne 11752
intro 11753
gen 11754
gen 11755
gen 11756
mp 167 11679 11757
intro 11758
* 420 112
+ 11760 1
= 11761 146
imp 11762 89
all 11763
imp 11764 89
* 568 127
+ 11766 1
= 11767 11760
imp 11768 89
all 11769
imp 11770 89
+ 6818 6689
+ 11760 11772
= 11773 146
spec 11769 11772 1117
+ 6843 64
+ 11766 11776
= 11777 7335
= 1 5966
refl 531
law 11780
subst 11779 531 127 1117 11781
subst 4885 127 531 11782 4887
* 5966 5
+ 6843 11784
+ 11766 11785
* 5966 1
= 11786 11787
= 1 3645
refl 113
law 11790
subst 11789 113 17 1117 11791
subst 5996 17 113 11792 6003
= 11786 1
+ 6818 6958
+ 6009 11795
+ 64 11796
* 531 113
* 5966 3645
= 1 11799
= 11799 1
+ 5 420
* 11802 3829
+ 17 568
* 11804 11724
= 11805 1
+ 64 6818
+ 6009 6958
+ 11807 11808
+ 6842 6843
* 127 568
+ 6028 11811
+ 11810 11812
= 11813 1
+ 6818 11808
+ 64 11815
+ 6843 11812
+ 6842 11817
= 11818 6861
+ 6843 6055
+ 6028 8211
= 11820 11821
spec 9261 6009 9262
spec 11822 6958 11823
refl 11816
law 11825
subst 11819 11815 11796 11824 11826
+ 11810 1
+ 6842 8211
= 11828 11829
spec 6978 6818 6979
spec 11830 11808 11831
subst 11814 11816 11797 11827 11832
* 5 3829
* 420 3829
+ 11834 11835
* 17 11724
* 568 11724
+ 11837 11838
= 11839 1
+ 11807 11835
+ 11810 11838
= 11842 11828
= 11838 1
+ 6342 11760
+ 6662 11766
= 11846 1
+ 6009 11760
+ 6028 11766
= 11849 6055
spec 6669 112 6670
refl 11848
law 11852
subst 11850 11760 6958 11851 11853
+ 1 11766
= 11846 11855
refl 11845
law 11857
subst 11856 6342 6009 6671 11858
subst 11847 11848 11808 11854 11859
* 568 8
+ 6662 6668
= 11861 11862
* 575 8
* 575 5
+ 11865 9405
= 11864 11866
all 11867
spec 74 420 1117
spec 11868 1 11869
spec 11863 112 11870
subst 11844 11845 11808 11860 11871
refl 11841
law 11873
subst 11843 11835 11808 11872 11874
+ 1 11838
= 11839 11876
= 11837 1
+ 59 6818
+ 69 6843
= 11880 9081
refl 11879
law 11882
subst 11881 59 64 8271 11883
spec 6195 1 6196
spec 72 112 11885
subst 11878 11879 11807 11884 11886
refl 11836
law 11888
subst 11877 11834 11807 11887 11889
subst 11840 11841 11809 11875 11890
* 11804 1
+ 70 6668
= 11892 11893
* 135 1
+ 309 59
= 11895 11896
all 11897
spec 80 5 1117
spec 11898 420 11899
spec 11894 3829 11900
subst 11806 11836 11809 11891 11901
subst 11806 11809 11797 11833 11902
* 11802 113
* 11804 3645
= 11905 11892
refl 11904
law 11907
subst 11906 113 3829 11360 11908
* 1 3645
= 11799 11910
spec 6288 5 6289
refl 11798
law 11913
subst 11911 531 11802 11912 11914
subst 11801 11904 11803 11909 11915
subst 11801 11803 11797 11903 11916
subst 11800 11798 11797 11917 11914
+ 6009 6818
+ 64 11919
+ 6958 11920
+ 6028 6843
+ 6842 11922
+ 11811 11923
= 11924 1
+ 6958 11919
+ 64 11926
+ 11811 11922
+ 6842 11928
= 11929 6861
= 11928 1
+ 6958 6818
+ 6009 11932
+ 11811 6843
+ 6028 11934
= 11935 6055
+ 11811 1
+ 1 11811
= 11937 11938
spec 15 6958 1117
spec 11939 6818 11940
refl 11933
law 11942
subst 11936 11932 11795 11941 11943
+ 11811 6055
+ 6028 11937
= 11945 11946
* 420 575
+ 11948 8
+ 11948 1
+ 5 11950
= 11949 11951
all 11952
spec 34 6958 1117
spec 11953 6009 11954
spec 11947 6818 11955
subst 11931 11933 11796 11944 11956
refl 11927
law 11958
subst 11930 11926 11796 11957 11959
+ 11811 6861
+ 6842 11937
= 11961 11962
spec 11953 64 11954
spec 11963 11919 11964
subst 11925 11927 11797 11960 11965
* 531 1
+ 6818 11967
+ 6958 11968
+ 11811 11785
= 11970 11937
= 11785 1
+ 64 6009
+ 6818 11973
+ 6842 6028
+ 6843 11975
= 11976 1
+ 6818 6009
+ 64 11978
+ 6843 6028
+ 6842 11980
= 11981 6861
spec 9082 6009 9083
refl 11979
law 11984
subst 11982 11978 11919 11983 11985
+ 6843 6861
= 11987 11829
spec 9261 64 9262
spec 11988 6009 11989
subst 11977 11979 11920 11986 11990
= 11785 8211
= 11784 1
* 11802 1
* 11804 5
= 11995 1
+ 59 6342
+ 69 6662
= 11998 1
+ 64 6342
+ 6842 6662
= 12001 6861
refl 12000
law 12003
subst 12002 6342 6009 6671 12004
= 11998 6675
refl 11997
law 12007
subst 12006 59 64 8271 12008
subst 11999 12000 11973 12005 12009
spec 11894 1 11900
subst 11996 11997 11973 12010 12011
= 11784 64
refl 11967
law 12014
subst 12013 531 11802 11912 12015
subst 11993 11994 11973 12012 12016
refl 11968
law 12018
subst 11992 11967 11973 12017 12019
subst 11972 11974 11920 11991 12020
refl 11969
law 12022
subst 11971 11968 11920 12021 12023
+ 1 11785
= 11786 12025
+ 11760 11968
refl 12027
law 12028
subst 12026 11760 6958 11851 12029
subst 11794 11969 11921 12024 12030
subst 11794 11921 11797 11966 12031
subst 11794 11797 11798 11918 12032
subst 11788 113 17 11793 12033
subst 11778 531 127 11783 12034
mp 11774 11775 12035
intro 12036
mp 11771 1117 12037
intro 12038
gen 12039
mp 116 1117 12040
intro 12041
dne 12042
mp 11765 1117 12043
intro 12044
gen 12045
mp 131 1117 12046
intro 12047
dne 12048
intro 12049
intro 12050
gen 12051
gen 12052
gen 12053
gen 12054
mp 158 11759 12055
intro 12056
+ 875 1
= 12058 133
imp 12059 89
all 12060
imp 12061 89
+ 2032 1
= 12063 875
imp 12064 89
all 12065
imp 12066 89
+ 875 8
= 12068 133
spec 12065 8 1117
+ 2032 18
= 12071 3829
+ 5966 1
= 12071 12073
= 12071 1
+ 112 420
+ 5 12076
+ 1 12077
+ 531 113
+ 5966 3645
= 1 12080
= 12080 1
+ 11802 3829
+ 11804 11724
= 12084 1
+ 1 12076
+ 5 12086
spec 32 12076 6451
+ 420 3829
+ 5 12089
+ 568 11724
+ 17 12091
= 12092 25
= 12091 1
+ 1 875
+ 5 2032
= 12096 8
spec 6288 112 6289
refl 12095
law 12099
subst 12097 875 12076 12098 12100
+ 568 8
+ 5 994
= 12102 12103
+ 575 8
+ 5 1697
= 12105 12106
all 12107
spec 34 420 1117
spec 12108 1 12109
spec 12104 112 12110
subst 12094 12095 12086 12101 12111
refl 12090
law 12113
subst 12093 12089 12086 12112 12114
+ 11804 1
+ 17 994
= 12116 12117
spec 6085 420 6086
spec 12118 3829 12119
subst 12085 12090 12087 12115 12120
subst 12085 12087 12078 12088 12121
+ 11802 113
+ 11804 3645
= 12124 12116
refl 12123
law 12126
subst 12125 113 3829 11360 12127
+ 1 3645
= 12080 12129
refl 12079
law 12131
subst 12130 531 11802 11912 12132
subst 12082 12123 12083 12128 12133
subst 12082 12083 12078 12122 12134
subst 12081 12079 12078 12135 12132
+ 12076 13
+ 127 568
+ 12138 6137
= 12139 1
+ 1 11802
+ 112 12141
+ 5 11804
+ 127 12143
= 12144 1
+ 112 11802
+ 1 12146
+ 127 11804
+ 5 12148
= 12149 8
+ 127 25
= 12151 11710
spec 6594 5 6595
spec 12152 420 12153
refl 12147
law 12155
subst 12150 12146 12077 12154 12156
spec 6604 11802 6605
subst 12145 12147 12078 12157 12158
+ 420 13
+ 112 12160
+ 568 6137
+ 127 12162
= 12163 128
= 12162 1
+ 1 531
+ 5 5966
= 12167 8
refl 12166
law 12169
subst 12168 531 11802 11912 12170
spec 12104 5 12110
subst 12165 12166 12141 12171 12172
refl 12161
law 12174
subst 12164 12160 12141 12173 12175
+ 12138 1
+ 127 994
= 12177 12178
+ 531 1
= 12180 6591
all 12181
spec 23 112 1117
spec 12182 420 12183
spec 12179 13 12184
subst 12140 12161 12142 12176 12185
subst 12140 12142 12078 12159 12186
+ 12076 8
+ 12138 18
= 12189 12177
refl 12188
law 12191
subst 12190 8 13 6393 12192
+ 1 18
= 12071 12194
refl 12068
law 12196
subst 12195 875 12076 12098 12197
subst 12075 12188 12137 12193 12198
subst 12075 12137 12078 12187 12199
subst 12075 12078 12079 12136 12200
subst 12074 113 17 11793 12201
subst 12072 531 127 11783 12202
mp 12069 12070 12203
intro 12204
mp 12067 1117 12205
intro 12206
gen 12207
mp 116 1117 12208
intro 12209
dne 12210
mp 12062 1117 12211
intro 12212
gen 12213
mp 131 1117 12214
intro 12215
dne 12216
intro 12217
intro 12218
gen 12219
gen 12220
gen 12221
gen 12222
mp 145 12057 12223
intro 12224
= 6602 17
spec 10947 8 1117
+ 420 18
= 12228 1
= 12228 13
= 1 3513
subst 12231 3645 112 1117 3652
refl 112
law 12233
subst 8013 112 3645 12232 12234
+ 1 11724
+ 3513 5
= 1 12237
= 12237 1
+ 3826 5
= 12240 1
+ 5 4919
spec 32 127 6451
+ 17 531
= 12244 25
spec 6359 1 6360
refl 6603
law 12247
subst 12245 128 4919 12246 12248
+ 3826 1
+ 17 1528
= 12250 12251
spec 6085 127 6086
spec 12252 1 12253
subst 12241 6603 12242 12249 12254
subst 12241 12242 12236 12243 12255
= 12237 13
spec 6359 5 6360
refl 6910
law 12259
subst 12257 3645 11724 12258 12260
subst 12239 11733 12236 12256 12261
subst 12238 6910 12236 12262 12260
+ 127 13
+ 420 6137
= 12265 1
+ 5 3513
= 12267 8
refl 12129
law 12269
subst 12268 3645 11724 12258 12270
all 12104
spec 34 127 1117
spec 12272 1 12273
spec 6593 5 12274
subst 12266 12129 12236 12271 12275
= 12228 1528
refl 6602
law 12278
subst 12277 8 13 6393 12279
subst 12229 12264 12236 12276 12280
subst 12229 12236 6910 12263 12281
subst 12230 3645 112 12235 12282
subst 12229 113 17 11793 12283
mp 12226 12227 12284
intro 12285
mp 10949 1117 12286
intro 12287
gen 12288
mp 116 1117 12289
intro 12290
dne 12291
mp 5637 1117 12292
intro 12293
gen 12294
mp 116 1117 12295
intro 12296
dne 12297
intro 12298
intro 12299
gen 12300
gen 12301
gen 12302
mp 126 12225 12303
intro 12304
= 1186 1
spec 106 0 1117
= 1188 1
subst 12308 5 1 1117 1848
mp 12306 12307 12309
intro 12310
intro 12311
gen 12312
gen 12313
mp 111 12305 12314
intro 12315
= 8819 193
spec 100 51 1117
= 1 6
subst 12319 193 287 8838 11520
subst 8823 287 193 12320 8821
mp 12317 12318 12321
intro 12322
gen 12323
mp 103 12316 12324
intro 12325
spec 95 1 1117
spec 3 1 1117
mp 3 12327 12328
intro 12329
gen 12330
mp 98 12326 12331
intro 12332
= 8824 1
spec 90 0 1117
mp 12334 12335 8828
intro 12336
gen 12337
mp 93 12333 12338
intro 12339
* 69 193
* 5 193
* 17 12342
= 12341 12343
imp 84 12344
all 12345
* 59 0
* 1 0
* 5 12348
= 12347 12349
ind 84
* 69 0
= 12352 1
* 5 0
* 17 0
= 12355 70
= 1 12354
mul0 1
law 12358
refl 12348
law 12360
subst 12357 12348 0 12359 12361
refl 12354
law 12363
subst 12356 0 12348 12362 12364
= 1 12355
mul0 5
law 12367
subst 12366 12354 0 12368 12364
subst 10352 12354 12349 12365 12369
mul0 59
law 12371
subst 12353 0 12349 12370 12372
mp 12350 12351 12373
* 404 6
= 12375 1
+ 82 69
* 404 5
+ 12378 404
= 12379 1
+ 83 69
+ 9512 404
= 12382 1
+ 59 5
* 17 12384
+ 69 17
* 112 12386
= 12387 309
* 17 6
= 1 12389
mulS 5 1
law 12391
refl 12342
law 12393
subst 12390 12342 12384 12392 12394
refl 12385
law 12396
subst 12388 12384 12342 12395 12397
= 1 12387
+ 69 1
* 112 12400
+ 9512 309
= 12401 12402
spec 7046 59 7047
spec 12403 5 12404
subst 12399 12385 12381 12405 12397
subst 12383 12385 12343 12398 12406
= 12379 8576
refl 12377
law 12409
subst 12408 82 83 1117 12410
subst 12380 12381 12343 12407 12411
mulS 69 1
law 12413
subst 12376 12377 12343 12412 12414
intro 12415
gen 12416
mp 12346 12374 12417
gen 12418
gen 12419
mp 87 12340 12420
intro 12421
+ 112 17
* 12423 5
= 12424 1
* 1 18
* 5 12423
= 12427 1
+ 8179 64
+ 6818 6842
= 12430 1
+ 70 64
+ 148 6842
+ 148 1
= 12433 12434
spec 66 1 1117
spec 65 5 12436
refl 12432
law 12438
subst 12435 64 59 12437 12439
+ 1 6842
= 12430 12441
spec 65 17 12436
refl 12429
law 12444
subst 12442 8179 70 12443 12445
subst 12431 12432 77 12440 12446
* 5 113
+ 6818 59
= 12448 12449
spec 73 17 6232
spec 12450 5 12451
subst 12428 12429 77 12447 12452
* 12423 1
* 1 12423
= 12454 12455
spec 66 18 1117
spec 12456 1 12457
subst 12425 12426 77 12453 12458
gen 12459
gen 12460
gen 12461
mp 81 12422 12462
intro 12463
* 17 11544
* 17 193
+ 69 12466
= 12465 12467
imp 72 12468
all 12469
* 5 8824
+ 59 12354
= 12471 12472
ind 72
* 17 1186
= 12475 1
= 69 1
+ 59 0
+ 69 0
= 12479 12400
refl 12478
law 12481
subst 12480 0 12354 12369 12482
= 1 12479
add0 59
law 12485
subst 12484 12478 59 12486 12482
subst 12477 12478 12472 12483 12487
= 12475 70
refl 12471
law 12490
subst 12489 8824 1 8828 12491
subst 12476 59 12472 12488 12492
mp 12473 12474 12493
* 112 11558
= 12495 1
* 17 9
s 18
* 112 12498
= 12499 1
+ 68 17
* 112 18
+ 12502 112
= 12503 1
+ 71 17
+ 404 148
+ 12506 112
= 12507 1
+ 70 17
+ 69 12509
+ 148 112
+ 404 12511
+ 404 1
= 12512 12513
* 112 6
= 1 12515
mulS 17 1
law 12517
refl 12466
law 12519
subst 12516 12466 12509 12518 12520
refl 12510
law 12522
subst 12514 12509 12466 12521 12523
+ 12506 1
+ 404 12434
= 12525 12526
+ 6813 5
+ 12528 1
+ 6813 8
= 12529 12530
all 12531
spec 23 69 1117
spec 12532 70 12533
spec 12527 17 12534
subst 12508 12510 12467 12524 12535
= 12503 3829
refl 12501
law 12538
subst 12537 68 71 1117 12539
subst 12504 12505 12467 12536 12540
mulS 17 8
law 12542
subst 12500 12501 12467 12541 12543
= 12495 309
addS 5 1
law 12546
refl 12465
law 12548
subst 12545 11544 9 12547 12549
subst 12496 12497 12467 12544 12550
intro 12551
gen 12552
mp 12470 12494 12553
gen 12554
gen 12555
mp 75 12464 12556
intro 12557
= 12342 10378
imp 65 12559
all 12560
= 12348 48
ind 65
= 12354 1
* 0 5
= 1 12565
spec 49 1 1117
refl 48
law 12568
subst 12566 48 0 12567 12569
subst 12564 0 48 12570 12359
mp 12562 12563 12571
= 12389 1
= 12386 1
+ 64 5
= 1 2944
spec 62 1 1117
spec 61 5 12577
refl 10378
law 12579
subst 12576 10378 12575 12578 12580
= 12386 42
refl 12384
law 12583
subst 12582 59 64 1117 12584
subst 12574 12575 10378 12581 12585
subst 12573 12384 10378 12586 12392
intro 12587
gen 12588
mp 12561 12572 12589
gen 12590
mp 67 12558 12591
intro 12592
* 6 193
+ 12342 193
= 12594 12595
imp 61 12596
all 12597
+ 12348 0
= 10502 12599
ind 61
= 10506 1
+ 12354 0
= 1 12603
add0 12348
law 12605
refl 12599
law 12607
subst 12604 12599 12348 12606 12608
subst 10352 12348 12599 12609 12362
subst 12602 0 12599 12610 10510
mp 12600 12601 12611
* 168 6
= 12613 1
+ 252 168
= 12615 1
+ 60 6
+ 69 5
+ 12618 168
= 12619 1
+ 60 5
s 12621
+ 12618 17
s 12623
= 12624 1
+ 12384 1
s 12626
+ 12386 5
s 12628
= 12629 1
+ 12384 193
+ 12386 6
= 12632 11546
refl 12631
law 12634
subst 12633 12384 12342 12395 12635
= 1 12632
addS 12384 1
law 12638
subst 12637 12631 12627 12639 12635
subst 12630 12631 12595 12636 12640
= 12624 193
+ 12618 1
+ 12400 5
= 12643 12644
+ 501 1
+ 12513 5
= 12646 12647
all 12648
spec 29 59 1117
spec 12649 1 12650
spec 12645 5 12651
refl 12622
law 12653
subst 12642 12621 12626 12652 12654
subst 12625 12627 12595 12641 12655
addS 60 5
law 12657
subst 12620 12622 12595 12656 12658
= 12615 11550
subst 12660 58 60 1117 10630
subst 12616 12617 12595 12659 12661
mulS 6 1
law 12663
subst 12614 10628 12595 12662 12664
intro 12665
gen 12666
mp 12598 12612 12667
gen 12668
mp 63 12593 12669
intro 12670
* 51 193
= 12672 193
imp 56 12673
all 12674
* 51 0
= 12676 0
ind 56
mul0 51
law 12679
mp 12677 12678 12680
* 51 6
= 12682 1
+ 55 51
+ 218 51
= 12685 1
+ 55 0
s 12687
+ 218 0
s 12689
= 12690 1
s 55
= 219 193
refl 12692
law 12694
subst 12693 55 1 1117 12695
= 12690 193
add0 55
law 12698
refl 12688
law 12700
subst 12697 12687 55 12699 12701
subst 12691 12692 193 12696 12702
addS 55 0
law 12704
subst 12686 12688 193 12703 12705
mulS 51 1
law 12707
subst 12683 12684 193 12706 12708
intro 12709
gen 12710
mp 12675 12681 12711
mp 57 12671 12712
intro 12713
= 1853 1
+ 12348 1
+ 12354 5
= 12717 1
= 12717 13
refl 12716
law 12720
subst 12719 12348 0 12359 12721
subst 12718 2 1 12328 12722
mulS 1 0
law 12724
subst 12715 12716 1 12723 12725
gen 12726
mp 54 12714 12727
intro 12728
* 0 193
= 12730 0
imp 49 12731
all 12732
* 0 0
= 12734 0
ind 49
mul0 0
law 12737
mp 12735 12736 12738
* 0 6
= 12740 1
+ 48 0
+ 12565 0
= 12743 1
add0 48
law 12745
subst 12744 48 0 1117 12746
mulS 0 1
law 12748
subst 12741 12742 0 12747 12749
intro 12750
gen 12751
mp 12733 12739 12752
mp 50 12729 12753
intro 12754
= 113 25
imp 12756 4916
= 128 8
= 127 5
imp 12758 12759
all 12760
spec 40 17 1117
spec 12761 5 12762
spec 12757 1 12763
= 135 1
= 11606 1
spec 14 5 8820
subst 12766 13 8 12767 1117
subst 12765 42 8 12768 11642
mp 36 12764 12769
intro 12770
gen 12771
gen 12772
gen 12773
mp 47 12755 12774
intro 12775
+ 17 193
= 12777 11544
imp 12778 37
imp 38 12779
all 12780
= 1186 8824
imp 12782 104
ind 38
subst 12308 8824 1 8828 1117
subst 2925 1186 1 12785 11563
intro 12786
mp 12783 12784 12787
= 11601 9
inj 25 8
law 12790
+ 112 6
= 12792 1
subst 12793 11544 9 12547 1117
= 1 12792
addS 17 1
law 12796
refl 12777
law 12798
subst 12795 12777 11601 12797 12799
subst 11604 12777 9 12794 12800
mp 12789 12791 12801
mp 36 1117 12802
intro 12803
intro 12804
gen 12805
mp 12781 12788 12806
gen 12807
gen 12808
mp 41 12776 12809
intro 12810
+ 112 18
= 12812 1
+ 12423 5
= 12814 1
+ 6137 1
+ 17 112
+ 12817 1
= 12818 6888
spec 6085 17 6086
spec 12819 1 12820
= 12814 13
spec 3830 5 3831
refl 19
law 12824
subst 12822 18 6137 12823 12825
subst 12815 12816 31 12821 12826
= 1 12814
+ 12423 1
= 12829 6887
spec 6912 5 6913
spec 12830 1 12831
subst 12828 19 20 12832 12825
subst 12813 19 31 12827 12833
gen 12834
gen 12835
gen 12836
mp 35 12811 12837
intro 12838
+ 17 13
+ 135 17
= 1 12841
spec 6912 1 6913
spec 6084 5 12843
refl 26
law 12845
subst 12842 26 12840 12844 12846
= 12812 113
refl 20
law 12849
subst 12848 8 13 6393 12850
subst 12813 12840 26 12847 12851
subst 12815 20 26 12852 12832
gen 12853
gen 12854
gen 12855
mp 30 12839 12856
intro 12857
+ 18 193
+ 17 11544
= 12859 12860
imp 21 12861
all 12862
+ 8 0
+ 5 8824
= 12864 12865
ind 21
+ 18 0
= 12868 1
= 18 25
= 1 1186
refl 8824
law 12872
subst 12871 8824 1 8828 12873
refl 8
law 12875
subst 12870 1 8824 12874 12876
add0 8
law 12878
subst 12869 8 12865 12877 12879
mp 12866 12867 12880
+ 12423 6
= 12882 1
s 19
s 12814
= 12885 1
s 20
s 12812
= 12888 1
+ 17 9
+ 112 12498
= 12891 113
= 1 11558
subst 12893 11544 9 12547 11574
refl 12890
law 12895
subst 12892 9 11544 12894 12896
= 1 12891
addS 17 8
law 12899
subst 12898 12890 12887 12900 12896
subst 12889 12890 12860 12897 12901
= 12885 193
refl 12884
law 12904
subst 12903 19 20 1117 12905
subst 12886 12887 12860 12902 12906
addS 18 1
law 12908
subst 12883 12884 12860 12907 12909
intro 12910
gen 12911
mp 12863 12881 12912
gen 12913
gen 12914
mp 24 12858 12915
intro 12916
= 11544 8766
imp 14 12918
all 12919
= 8824 2
ind 14
+ 0 5
= 1 12923
refl 2
law 12925
subst 12924 2 1 12328 12926
subst 12306 1 2 12927 8828
mp 12921 12922 12928
= 12498 1
s 13
= 1 8769
spec 11 1 1117
spec 10 5 12933
subst 12932 8766 12931 12934 8840
= 12498 193
refl 9
law 12937
subst 12936 8 13 1117 12938
subst 12930 12931 8766 12935 12939
subst 11559 9 8766 12940 12547
intro 12941
gen 12942
mp 12920 12929 12943
gen 12944
mp 16 12917 12945
intro 12946
+ 6 193
s 11544
= 12948 12949
imp 10 12950
all 12951
+ 193 0
= 12953 8825
ind 10
+ 6 0
= 12956 1
subst 11495 1 8824 12874 11520
add0 193
law 12959
subst 12957 193 8825 12958 12960
mp 12954 12955 12961
+ 168 6
= 12963 1
s 7
s 8772
= 12966 1
s 9
s 12498
= 12969 193
refl 12968
law 12971
subst 12970 9 11544 12894 12972
= 12966 193
refl 12965
law 12975
subst 12974 7 9 1117 12976
subst 12967 12968 12949 12973 12977
addS 6 1
law 12979
subst 12964 12965 12949 12978 12980
intro 12981
gen 12982
mp 12952 12962 12983
gen 12984
mp 12 12947 12985
intro 12986
+ 0 193
= 12988 193
imp 3 12989
all 12990
+ 0 0
= 12992 0
ind 3
add0 0
law 12995
mp 12993 12994 12996
+ 0 6
= 12998 1
s 2
s 12923
= 13001 193
refl 13000
law 13003
subst 13002 2 1 1117 13004
addS 0 1
law 13006
subst 12999 13000 193 13005 13007
intro 13008
gen 13009
mp 12991 12997 13010
mp 4 12987 13011"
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
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ n0) + n1) = n0) → False)) → False) → ((Nat.succ 0) = 0)) → ((((∀ n1 : Nat, (((n0 + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((n0 + n1) = n0) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n3 * n4) * (Nat.succ 0)) = n2) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ n0) + n1) = n0)) → ((Nat.succ 0) = 0)) ∧ ((∃ n1 : Nat, ((n0 + n1) = n0)) → (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((n0 + n1) = n0) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n3)))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) ∧ (((n3 * n4) * (Nat.succ 0)) = n2)))))))))))) :=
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
