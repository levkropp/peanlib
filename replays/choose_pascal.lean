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
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
z
= 10 11
imp 9 12
+ 4 2
= 14 0
imp 15 6
all 16
imp 17 6
v n6
+ 19 4
v n7
= 20 21
s 11
s 23
+ 24 2
* 23 10
s 26
= 25 27
imp 28 6
all 29
imp 30 6
v n2
* 2 27
+ 33 23
= 32 34
imp 35 6
all 36
imp 37 6
imp 38 6
imp 31 39
imp 40 6
s 32
+ 42 2
v n12
= 43 44
imp 45 6
all 46
imp 47 6
s 10
+ 49 2
* 42 4
s 51
= 50 52
imp 53 6
all 54
imp 55 6
* 2 52
+ 57 10
= 0 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 56 63
imp 64 6
* 42 10
s 66
+ 67 2
s 42
* 69 4
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 2 71
+ 76 66
= 0 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
imp 65 84
imp 48 85
all 86
all 87
v n5
s 89
+ 90 2
v n10
s 92
* 93 10
s 94
= 91 95
imp 96 6
all 97
imp 98 6
* 2 95
+ 100 89
= 32 101
imp 102 6
all 103
imp 104 6
imp 105 6
imp 99 106
imp 107 6
imp 108 6
imp 88 109
imp 110 6
imp 111 6
imp 41 112
imp 113 6
imp 114 6
all 115
imp 116 6
imp 117 6
all 118
imp 119 6
v n11
= 43 121
imp 122 6
all 123
imp 124 6
imp 125 85
all 126
all 127
v n9
s 129
* 130 10
s 131
= 3 132
imp 133 6
all 134
imp 135 6
* 2 132
+ 137 0
= 32 138
imp 139 6
all 140
imp 141 6
imp 142 6
imp 136 143
imp 144 6
imp 145 6
imp 128 146
imp 147 6
imp 148 6
imp 41 149
imp 150 6
imp 151 6
all 152
imp 153 6
imp 154 6
all 155
imp 156 6
v n8
= 43 158
imp 159 6
all 160
imp 161 6
imp 162 85
all 163
all 164
s 4
+ 166 2
s 19
* 168 10
s 169
= 167 170
imp 171 6
all 172
imp 173 6
* 2 170
+ 175 4
= 32 176
imp 177 6
all 178
imp 179 6
imp 180 6
imp 174 181
imp 182 6
imp 183 6
imp 165 184
imp 185 6
imp 186 6
imp 41 187
imp 188 6
imp 189 6
all 190
imp 191 6
imp 192 6
all 193
imp 194 6
* 10 2
* 196 89
= 197 32
imp 198 6
imp 195 199
imp 200 6
imp 201 6
imp 157 202
imp 203 6
imp 204 6
imp 120 205
imp 206 6
imp 207 6
imp 22 208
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
= 3 166
imp 227 6
all 228
imp 229 6
= 2 11
imp 230 231
= 167 0
imp 233 6
all 234
imp 235 6
+ 168 4
= 237 21
s 121
= 43 239
imp 240 6
all 241
imp 242 6
imp 243 85
all 244
all 245
s 130
* 247 10
s 248
= 3 249
imp 250 6
all 251
imp 252 6
* 2 249
+ 254 0
= 32 255
imp 256 6
all 257
imp 258 6
imp 259 6
imp 253 260
imp 261 6
imp 262 6
imp 246 263
imp 264 6
imp 265 6
imp 41 266
imp 267 6
imp 268 6
all 269
imp 270 6
imp 271 6
all 272
imp 273 6
* 196 0
= 275 32
imp 276 6
imp 195 277
imp 278 6
imp 279 6
imp 274 280
imp 281 6
imp 282 6
imp 120 283
imp 284 6
imp 285 6
imp 238 286
imp 287 6
imp 288 6
all 289
imp 290 6
imp 291 6
all 292
imp 293 6
imp 294 6
all 295
imp 296 6
imp 297 6
all 298
imp 299 6
imp 236 300
imp 301 6
imp 232 302
imp 303 6
s 1
+ 305 2
= 306 166
imp 307 6
all 308
imp 309 6
+ 10 2
= 311 11
imp 310 312
= 167 1
imp 314 6
all 315
imp 316 6
s 21
= 237 318
s 44
= 43 320
imp 321 6
all 322
imp 323 6
imp 324 85
all 325
all 326
s 93
* 328 10
s 329
= 91 330
imp 331 6
all 332
imp 333 6
* 2 330
+ 335 89
= 32 336
imp 337 6
all 338
imp 339 6
imp 340 6
imp 334 341
imp 342 6
imp 343 6
imp 327 344
imp 345 6
imp 346 6
imp 41 347
imp 348 6
imp 349 6
all 350
imp 351 6
imp 352 6
all 353
imp 354 6
+ 89 0
* 196 356
= 357 32
imp 358 6
imp 195 359
imp 360 6
imp 361 6
imp 274 362
imp 363 6
imp 364 6
imp 355 365
imp 366 6
imp 367 6
imp 319 368
imp 369 6
imp 370 6
all 371
imp 372 6
imp 373 6
all 374
imp 375 6
imp 376 6
all 377
imp 378 6
imp 379 6
all 380
imp 381 6
imp 317 382
imp 383 6
imp 313 384
imp 385 6
imp 304 386
imp 226 387
all 388
all 389
all 390
all 391"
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
+ 446 112
= 894 590
v n11
= 169 896
imp 897 89
all 898
imp 899 89
imp 900 297
all 901
all 902
+ 638 1
s 798
* 905 5
s 906
= 904 907
imp 908 89
all 909
imp 910 89
* 1 907
+ 912 446
= 17 913
imp 914 89
all 915
imp 916 89
imp 917 89
imp 911 918
imp 919 89
imp 920 89
imp 903 921
imp 922 89
imp 923 89
imp 258 924
imp 925 89
imp 926 89
all 927
imp 928 89
imp 929 89
all 930
imp 931 89
v n10
= 169 933
imp 934 89
all 935
imp 936 89
imp 937 297
all 938
all 939
s 765
* 941 5
s 942
= 637 943
imp 944 89
all 945
imp 946 89
* 1 943
+ 948 127
= 17 949
imp 950 89
all 951
imp 952 89
imp 953 89
imp 947 954
imp 955 89
imp 956 89
imp 940 957
imp 958 89
imp 959 89
imp 258 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 965 89
all 966
imp 967 89
= 169 765
imp 969 89
all 970
imp 971 89
imp 972 297
all 973
all 974
* 848 5
s 976
= 740 977
imp 978 89
all 979
imp 980 89
* 1 977
+ 982 112
= 17 983
imp 984 89
all 985
imp 986 89
imp 987 89
imp 981 988
imp 989 89
imp 990 89
imp 975 991
imp 992 89
imp 993 89
imp 258 994
imp 995 89
imp 996 89
all 997
imp 998 89
imp 999 89
all 1000
imp 1001 89
* 59 127
= 1003 17
s 597
+ 1005 1
= 1006 590
imp 1007 89
all 1008
imp 1009 89
= 127 0
imp 1010 1011
+ 590 1
= 1013 597
imp 1014 89
all 1015
imp 1016 89
+ 798 112
= 1018 933
v n15
= 169 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 297
all 1025
all 1026
v n13
s 1028
* 1029 5
s 1030
= 904 1031
imp 1032 89
all 1033
imp 1034 89
* 1 1031
+ 1036 446
= 17 1037
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 1035 1042
imp 1043 89
imp 1044 89
imp 1027 1045
imp 1046 89
imp 1047 89
imp 258 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
v n14
= 169 1057
imp 1058 89
all 1059
imp 1060 89
imp 1061 297
all 1062
all 1063
v n12
s 1065
* 1066 5
s 1067
= 637 1068
imp 1069 89
all 1070
imp 1071 89
* 1 1068
+ 1073 127
= 17 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1072 1079
imp 1080 89
imp 1081 89
imp 1064 1082
imp 1083 89
imp 1084 89
imp 258 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
* 59 765
= 1094 17
imp 1095 89
imp 1002 1096
imp 1097 89
imp 1098 89
imp 1093 1099
imp 1100 89
imp 1101 89
imp 1056 1102
imp 1103 89
imp 1104 89
imp 1019 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1017 1119
imp 1120 89
imp 1012 1121
imp 1122 89
imp 1004 1123
imp 1002 1124
imp 968 1125
imp 932 1126
imp 895 1127
all 1128
all 1129
all 1130
all 1131
all 1132
all 1133
all 1134
= 740 245
imp 1136 89
all 1137
imp 1138 89
+ 250 112
= 17 1140
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
imp 1139 1145
imp 1146 89
imp 1147 89
imp 300 1148
imp 1149 89
imp 1150 89
imp 258 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
= 1 51
imp 1159 1160
all 1161
= 740 861
imp 1163 89
all 1164
imp 1165 89
+ 866 112
= 17 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1166 1172
imp 1173 89
imp 1174 89
imp 855 1175
imp 1176 89
imp 1177 89
imp 258 1178
imp 1179 89
imp 1180 89
all 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
= 169 597
imp 1187 89
all 1188
imp 1189 89
imp 1190 297
all 1191
all 1192
* 638 5
s 1194
= 740 1195
imp 1196 89
all 1197
imp 1198 89
* 1 1195
+ 1200 112
= 17 1201
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1199 1206
imp 1207 89
imp 1208 89
imp 1193 1209
imp 1210 89
imp 1211 89
imp 258 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
* 168 1
= 5 1221
imp 1222 89
imp 1220 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1186 1228
all 1229
all 1230
= 637 1195
imp 1232 89
all 1233
imp 1234 89
+ 1200 127
= 17 1236
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
imp 1235 1241
imp 1242 89
imp 1243 89
imp 1193 1244
imp 1245 89
imp 1246 89
imp 258 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1220 104
imp 1255 1256
all 1257
all 1258
all 1259
imp 1002 1004
imp 968 1261
imp 932 1262
imp 895 1263
imp 1123 1264
all 1265
all 1266
all 1267
all 1268
all 1269
all 1270
all 1271
+ 380 17
= 1273 127
= 904 127
imp 1275 89
all 1276
imp 1277 89
= 5 0
imp 1278 1279
= 128 446
imp 1281 89
all 1282
imp 1283 89
+ 597 112
= 1285 765
= 169 1028
imp 1287 89
all 1288
imp 1289 89
imp 1290 297
all 1291
all 1292
s 896
* 1294 5
s 1295
= 904 1296
imp 1297 89
all 1298
imp 1299 89
* 1 1296
+ 1301 446
= 17 1302
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
imp 1300 1307
imp 1308 89
imp 1309 89
imp 1293 1310
imp 1311 89
imp 1312 89
imp 258 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
= 169 1065
imp 1322 89
all 1323
imp 1324 89
imp 1325 297
all 1326
all 1327
s 933
* 1329 5
s 1330
= 637 1331
imp 1332 89
all 1333
imp 1334 89
* 1 1331
+ 1336 127
= 17 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1335 1342
imp 1343 89
imp 1344 89
imp 1328 1345
imp 1346 89
imp 1347 89
imp 258 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
* 59 446
= 1357 17
imp 1358 89
imp 1002 1359
imp 1360 89
imp 1361 89
imp 1356 1362
imp 1363 89
imp 1364 89
imp 1321 1365
imp 1366 89
imp 1367 89
imp 1286 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1284 1382
imp 1383 89
imp 1280 1384
imp 1385 89
= 904 636
imp 1387 89
all 1388
imp 1389 89
imp 1390 191
= 637 446
imp 1392 89
all 1393
imp 1394 89
+ 1005 112
= 1396 765
= 169 1066
imp 1398 89
all 1399
imp 1400 89
imp 1401 297
all 1402
all 1403
s 1329
* 1405 5
s 1406
= 637 1407
imp 1408 89
all 1409
imp 1410 89
* 1 1407
+ 1412 127
= 17 1413
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1411 1418
imp 1419 89
imp 1420 89
imp 1404 1421
imp 1422 89
imp 1423 89
imp 258 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1004 89
imp 1002 1433
imp 1434 89
imp 1435 89
imp 1432 1436
imp 1437 89
imp 1438 89
imp 1321 1439
imp 1440 89
imp 1441 89
imp 1397 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1395 1456
imp 1457 89
imp 1391 1458
imp 1459 89
s 638
+ 1461 1
= 1462 636
imp 1463 89
all 1464
imp 1465 89
imp 1466 216
= 1396 941
= 169 1029
imp 1469 89
all 1470
imp 1471 89
imp 1472 297
all 1473
all 1474
s 1294
* 1476 5
s 1477
= 904 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 446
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
imp 258 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
+ 446 127
* 59 1504
= 1505 17
imp 1506 89
imp 1002 1507
imp 1508 89
imp 1509 89
imp 1432 1510
imp 1511 89
imp 1512 89
imp 1503 1513
imp 1514 89
imp 1515 89
imp 1468 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 642 1530
imp 1531 89
imp 1467 1532
imp 1533 89
imp 1460 1534
imp 1386 1535
imp 1274 1536
all 1537
all 1538
all 1539
all 1540
all 1541
imp 847 326
all 1543
all 1544
= 740 17
imp 1546 89
all 1547
imp 1548 89
imp 1549 191
imp 968 1436
imp 1551 89
imp 1552 89
imp 932 1553
imp 1554 89
imp 1555 89
imp 895 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 457 1570
imp 1571 89
imp 1550 1572
imp 1573 89
imp 1574 191
imp 1549 1575
all 1576
all 1577
all 1578
= 637 112
imp 1580 89
all 1581
imp 1582 89
imp 1583 1279
= 113 127
imp 1585 89
all 1586
imp 1587 89
+ 590 112
= 1589 597
= 904 1331
imp 1591 89
all 1592
imp 1593 89
+ 1336 446
= 17 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1594 1600
imp 1601 89
imp 1602 89
imp 1328 1603
imp 1604 89
imp 1605 89
imp 258 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
= 637 907
imp 1615 89
all 1616
imp 1617 89
+ 912 127
= 17 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1618 1624
imp 1625 89
imp 1626 89
imp 903 1627
imp 1628 89
imp 1629 89
imp 258 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 1362
imp 1639 89
imp 1640 89
imp 1614 1641
imp 1642 89
imp 1643 89
imp 1590 1644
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
imp 1655 89
all 1656
imp 1657 89
imp 1588 1658
imp 1659 89
imp 1584 1660
imp 1661 89
imp 1583 191
imp 1638 1436
imp 1664 89
imp 1665 89
imp 1614 1666
imp 1667 89
imp 1668 89
imp 1590 1669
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
imp 1680 89
all 1681
imp 1682 89
imp 1588 1683
imp 1684 89
imp 1663 1685
imp 1686 89
imp 1687 104
imp 1662 1688
all 1689
all 1690
all 1691
all 1692
= 51 0
imp 180 1694
+ 127 112
= 1696 127
= 169 798
imp 1698 89
all 1699
imp 1700 89
imp 1701 297
all 1702
all 1703
* 1005 5
s 1705
= 904 1706
imp 1707 89
all 1708
imp 1709 89
* 1 1706
+ 1711 446
= 17 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1710 1717
imp 1718 89
imp 1719 89
imp 1704 1720
imp 1721 89
imp 1722 89
imp 258 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
= 637 1706
imp 1732 89
all 1733
imp 1734 89
+ 1711 127
= 17 1736
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1735 1741
imp 1742 89
imp 1743 89
imp 1704 1744
imp 1745 89
imp 1746 89
imp 258 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
* 59 51
= 1756 17
imp 1757 89
imp 1002 1758
imp 1759 89
imp 1760 89
imp 1755 1761
imp 1762 89
imp 1763 89
imp 1731 1764
imp 1765 89
imp 1766 89
imp 1697 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 92 1781
imp 1782 89
imp 1695 1783
imp 1784 89
all 1785
= 0 0
imp 186 1787
= 1696 446
= 904 943
imp 1790 89
all 1791
imp 1792 89
+ 948 446
= 17 1794
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
imp 1793 1799
imp 1800 89
imp 1801 89
imp 940 1802
imp 1803 89
imp 1804 89
imp 258 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
* 59 0
= 1814 17
imp 1815 89
imp 1002 1816
imp 1817 89
imp 1818 89
imp 1755 1819
imp 1820 89
imp 1821 89
imp 1813 1822
imp 1823 89
imp 1824 89
imp 1789 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 204 1839
imp 1840 89
imp 1788 1841
imp 1842 89
imp 186 1843
all 1844
all 1845
imp 1583 89
+ 859 1
= 1848 380
imp 1849 89
all 1850
imp 1851 89
imp 1852 216
= 740 636
imp 1854 89
all 1855
imp 1856 89
+ 848 112
= 1858 1005
= 904 1407
imp 1860 89
all 1861
imp 1862 89
+ 1412 446
= 17 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
imp 1863 1869
imp 1870 89
imp 1871 89
imp 1404 1872
imp 1873 89
imp 1874 89
imp 258 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
= 169 1294
imp 1884 89
all 1885
imp 1886 89
imp 1887 297
all 1888
all 1889
s 905
* 1891 5
s 1892
= 637 1893
imp 1894 89
all 1895
imp 1896 89
* 1 1893
+ 1898 127
= 17 1899
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1897 1904
imp 1905 89
imp 1906 89
imp 1890 1907
imp 1908 89
imp 1909 89
imp 258 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1918 1510
imp 1919 89
imp 1920 89
imp 1883 1921
imp 1922 89
imp 1923 89
imp 1859 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1857 1938
imp 1939 89
imp 1853 1940
imp 1941 89
hyp
= 112 17
imp 1944 89
= 740 127
imp 1946 89
all 1947
= 17 112
imp 1949 89
= 112 1
imp 1951 89
= 637 5
imp 1953 89
all 1954
imp 1955 89
imp 1952 1956
imp 710 1957
spec 210 17 1943
spec 1958 112 1959
= 904 5
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
= 8 446
imp 1966 89
all 1967
imp 1968 89
imp 1965 1969
spec 240 112 1943
spec 1970 17 1971
mp 1847 1972 1943
mp 1588 1960 1973
= 1 112
refl 17
law 1976
subst 1975 17 112 1943 1977
mp 1944 1943 1978
intro 1979
mp 1950 1974 1980
= 18 0
imp 1466 1982
+ 590 446
* 59 1984
= 1985 17
imp 1986 89
imp 1002 1987
imp 1988 89
imp 1989 89
imp 1432 1990
imp 1991 89
imp 1992 89
imp 1503 1993
imp 1994 89
imp 1995 89
imp 1468 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 642 2010
imp 2011 89
imp 1983 2012
imp 2013 89
imp 1390 1279
imp 1432 1362
imp 2016 89
imp 2017 89
imp 1321 2018
imp 2019 89
imp 2020 89
imp 1397 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 1395 2035
imp 2036 89
imp 2015 2037
imp 2038 89
= 17 0
imp 1278 2040
* 59 590
= 2042 17
imp 2043 89
imp 1002 2044
imp 2045 89
imp 2046 89
imp 1356 2047
imp 2048 89
imp 2049 89
imp 1321 2050
imp 2051 89
imp 2052 89
imp 1286 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 1284 2067
imp 2068 89
imp 2041 2069
imp 2070 89
+ 636 5
= 2072 446
+ 848 1
= 2074 446
imp 2075 89
all 2076
imp 2077 89
= 112 0
imp 2078 2079
+ 446 1
= 2081 590
imp 2082 89
all 2083
imp 2084 89
+ 765 112
= 2086 798
= 904 1068
imp 2088 89
all 2089
imp 2090 89
+ 1073 446
= 17 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 2091 2097
imp 2098 89
imp 2099 89
imp 1064 2100
imp 2101 89
imp 2102 89
imp 258 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
= 637 1296
imp 2112 89
all 2113
imp 2114 89
+ 1301 127
= 17 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2115 2121
imp 2122 89
imp 2123 89
imp 1293 2124
imp 2125 89
imp 2126 89
imp 258 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
* 59 597
= 2136 17
imp 2137 89
imp 1002 2138
imp 2139 89
imp 2140 89
imp 2135 2141
imp 2142 89
imp 2143 89
imp 2111 2144
imp 2145 89
imp 2146 89
imp 2087 2147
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
imp 2158 89
all 2159
imp 2160 89
imp 2085 2161
imp 2162 89
imp 2080 2163
imp 2164 89
= 2074 638
imp 2166 89
all 2167
imp 2168 89
imp 2169 191
= 904 590
imp 2171 89
all 2172
imp 2173 89
+ 941 112
= 2175 798
= 637 1478
imp 2177 89
all 2178
imp 2179 89
+ 1483 127
= 17 2181
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 2180 2186
imp 2187 89
imp 2188 89
imp 1475 2189
imp 2190 89
imp 2191 89
imp 258 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 1436
imp 2201 89
imp 2202 89
imp 2111 2203
imp 2204 89
imp 2205 89
imp 2176 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2174 2220
imp 2221 89
imp 2170 2222
imp 2223 89
s 848
+ 2225 1
= 2226 638
imp 2227 89
all 2228
imp 2229 89
= 113 0
imp 2230 2231
= 904 848
imp 2233 89
all 2234
imp 2235 89
= 2175 905
s 1057
= 169 2238
imp 2239 89
all 2240
imp 2241 89
imp 2242 297
all 2243
all 2244
s 1066
* 2246 5
s 2247
= 904 2248
imp 2249 89
all 2250
imp 2251 89
* 1 2248
+ 2253 446
= 17 2254
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
imp 2252 2259
imp 2260 89
imp 2261 89
imp 2245 2262
imp 2263 89
imp 2264 89
imp 258 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
+ 597 127
* 59 2274
= 2275 17
imp 2276 89
imp 1002 2277
imp 2278 89
imp 2279 89
imp 2200 2280
imp 2281 89
imp 2282 89
imp 2273 2283
imp 2284 89
imp 2285 89
imp 2237 2286
imp 2287 89
imp 2288 89
all 2289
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
imp 2236 2300
imp 2301 89
imp 2232 2302
imp 2303 89
imp 2224 2304
imp 2165 2305
imp 2073 2306
+ 638 17
= 2308 590
imp 1010 1279
imp 1093 1362
imp 2311 89
imp 2312 89
imp 1056 2313
imp 2314 89
imp 2315 89
imp 1019 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 1017 2330
imp 2331 89
imp 2310 2332
imp 2333 89
= 1006 848
imp 2335 89
all 2336
imp 2337 89
imp 2338 191
= 2074 597
imp 2340 89
all 2341
imp 2342 89
+ 905 112
= 2344 933
= 637 2248
imp 2346 89
all 2347
imp 2348 89
+ 2253 127
= 17 2350
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
imp 2349 2355
imp 2356 89
imp 2357 89
imp 2245 2358
imp 2359 89
imp 2360 89
imp 258 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 1436
imp 2370 89
imp 2371 89
imp 1056 2372
imp 2373 89
imp 2374 89
imp 2345 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2343 2389
imp 2390 89
imp 2339 2391
imp 2392 89
s 1005
+ 2394 1
= 2395 848
imp 2396 89
all 2397
imp 2398 89
imp 2399 216
= 2074 1005
imp 2401 89
all 2402
imp 2403 89
= 2344 1329
s 1020
= 169 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 297
all 2411
all 2412
s 1029
* 2414 5
s 2415
= 904 2416
imp 2417 89
all 2418
imp 2419 89
* 1 2416
+ 2421 446
= 17 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2420 2427
imp 2428 89
imp 2429 89
imp 2413 2430
imp 2431 89
imp 2432 89
imp 258 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2369 1510
imp 2442 89
imp 2443 89
imp 2441 2444
imp 2445 89
imp 2446 89
imp 2405 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2404 2461
imp 2462 89
imp 2400 2463
imp 2464 89
imp 2393 2465
imp 2334 2466
imp 2309 2467
all 2468
+ 848 17
= 2470 597
+ 941 1
= 2472 597
imp 2473 89
all 2474
imp 2475 89
imp 2476 1279
+ 597 1
= 2478 765
imp 2479 89
all 2480
imp 2481 89
+ 933 112
= 2483 896
v n16
= 169 2485
imp 2486 89
all 2487
imp 2488 89
imp 2489 297
all 2490
all 2491
* 2238 5
s 2493
= 904 2494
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
imp 2492 2508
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
= 637 1031
imp 2520 89
all 2521
imp 2522 89
+ 1036 127
= 17 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 2523 2529
imp 2530 89
imp 2531 89
imp 1027 2532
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
imp 2543 1362
imp 2544 89
imp 2545 89
imp 2519 2546
imp 2547 89
imp 2548 89
imp 2484 2549
imp 2550 89
imp 2551 89
all 2552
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
imp 2482 2563
imp 2564 89
imp 2477 2565
imp 2566 89
= 2472 1005
imp 2568 89
all 2569
imp 2570 89
imp 2571 191
= 1006 765
imp 2573 89
all 2574
imp 2575 89
+ 1329 112
= 2577 896
= 637 2416
imp 2579 89
all 2580
imp 2581 89
+ 2421 127
= 17 2583
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 2582 2588
imp 2589 89
imp 2590 89
imp 2413 2591
imp 2592 89
imp 2593 89
imp 258 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 1436
imp 2603 89
imp 2604 89
imp 2519 2605
imp 2606 89
imp 2607 89
imp 2578 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2576 2622
imp 2623 89
imp 2572 2624
imp 2625 89
s 941
+ 2627 1
= 2628 1005
imp 2629 89
all 2630
imp 2631 89
imp 2632 216
= 1006 941
imp 2634 89
all 2635
imp 2636 89
= 2577 1294
s 2485
= 169 2639
imp 2640 89
all 2641
imp 2642 89
imp 2643 297
all 2644
all 2645
s 2238
* 2647 5
s 2648
= 904 2649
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
imp 2602 1510
imp 2675 89
imp 2676 89
imp 2674 2677
imp 2678 89
imp 2679 89
imp 2638 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2637 2694
imp 2695 89
imp 2633 2696
imp 2697 89
imp 2626 2698
imp 2567 2699
imp 2471 2700
all 2701
all 2702
= 1273 765
+ 905 1
= 2705 127
imp 2706 89
all 2707
imp 2708 89
imp 2709 1279
= 128 798
imp 2711 89
all 2712
imp 2713 89
= 1285 1065
v n17
= 169 2716
imp 2717 89
all 2718
imp 2719 89
imp 2720 297
all 2721
all 2722
* 2406 5
s 2724
= 904 2725
imp 2726 89
all 2727
imp 2728 89
* 1 2725
+ 2730 446
= 17 2731
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 2729 2736
imp 2737 89
imp 2738 89
imp 2723 2739
imp 2740 89
imp 2741 89
imp 258 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 1365
imp 2751 89
imp 2752 89
imp 2715 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2714 2767
imp 2768 89
imp 2710 2769
imp 2770 89
= 2705 636
imp 2772 89
all 2773
imp 2774 89
imp 2775 191
= 637 798
imp 2777 89
all 2778
imp 2779 89
= 1396 1065
imp 2750 1439
imp 2782 89
imp 2783 89
imp 2781 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2780 2798
imp 2799 89
imp 2776 2800
imp 2801 89
+ 1891 1
= 2803 636
imp 2804 89
all 2805
imp 2806 89
imp 2807 216
= 637 905
imp 2809 89
all 2810
imp 2811 89
= 1396 1066
s 2716
= 169 2814
imp 2815 89
all 2816
imp 2817 89
imp 2818 297
all 2819
all 2820
s 2406
* 2822 5
s 2823
= 904 2824
imp 2825 89
all 2826
imp 2827 89
* 1 2824
+ 2829 446
= 17 2830
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
imp 2828 2835
imp 2836 89
imp 2837 89
imp 2821 2838
imp 2839 89
imp 2840 89
imp 258 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 1513
imp 2850 89
imp 2851 89
imp 2813 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2812 2866
imp 2867 89
imp 2808 2868
imp 2869 89
imp 2802 2870
imp 2771 2871
imp 2704 2872
all 2873
all 2874
all 2875
spec 1541 127 1943
spec 2876 112 2877
spec 2703 1 2878
spec 2469 17 2879
spec 2307 5 2880
mp 1946 2881 1943
mp 2071 2882 1943
mp 2039 2883 1943
mp 2014 1943 2884
intro 2885
gen 2886
mp 1948 1981 2887
intro 2888
dne 2889
mp 1942 1943 2890
intro 2891
imp 1466 191
imp 1503 1439
imp 2894 89
imp 2895 89
imp 1468 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 642 2910
imp 2911 89
imp 2893 2912
imp 2913 89
= 1 18
= 13 51
= 1 17
= 740 112
imp 2918 89
all 2919
imp 2920 89
imp 2921 1694
= 113 112
imp 2923 89
all 2924
imp 2925 89
= 1589 590
imp 1638 1761
imp 2928 89
imp 2929 89
imp 932 2930
imp 2931 89
imp 2932 89
imp 2927 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2926 2947
imp 2948 89
imp 2922 2949
imp 2950 89
imp 2921 1279
imp 932 1641
imp 2953 89
imp 2954 89
imp 2927 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2926 2969
imp 2970 89
imp 2952 2971
imp 2972 89
= 637 127
imp 2974 89
all 2975
imp 2976 89
imp 2977 2040
= 128 127
imp 2979 89
all 2980
imp 2981 89
= 1285 597
imp 1614 2050
imp 2984 89
imp 2985 89
imp 2983 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 2982 3000
imp 3001 89
imp 2978 3002
imp 3003 89
imp 2977 191
imp 1356 1436
imp 3006 89
imp 3007 89
imp 1614 3008
imp 3009 89
imp 3010 89
imp 2983 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 2982 3025
imp 3026 89
imp 3005 3027
imp 3028 89
= 17 1
imp 3029 3030
imp 3004 3031
= 904 446
imp 3033 89
all 3034
imp 3035 89
imp 3036 1279
= 2081 446
imp 3038 89
all 3039
imp 3040 89
= 2086 765
imp 2135 1362
imp 3043 89
imp 3044 89
imp 1321 3045
imp 3046 89
imp 3047 89
imp 3042 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3041 3062
imp 3063 89
imp 3037 3064
imp 3065 89
imp 3036 191
imp 2135 1436
imp 3068 89
imp 3069 89
imp 1321 3070
imp 3071 89
imp 3072 89
imp 3042 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3041 3087
imp 3088 89
imp 3067 3089
imp 3090 89
imp 3091 104
imp 3066 3092
all 3093
= 2074 112
imp 3095 89
all 3096
imp 3097 89
imp 3098 1279
= 113 590
imp 3100 89
all 3101
imp 3102 89
= 1589 798
imp 2111 1641
imp 3105 89
imp 3106 89
imp 3104 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3103 3121
imp 3122 89
imp 3099 3123
imp 3124 89
imp 3098 191
imp 2111 1666
imp 3127 89
imp 3128 89
imp 3104 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 3103 3143
imp 3144 89
imp 3126 3145
imp 3146 89
imp 3147 104
imp 3125 3148
all 3149
all 3150
spec 1692 17 1943
spec 3151 17 3152
spec 3094 5 3153
spec 3032 51 3154
= 7 127
imp 3156 89
all 3157
imp 3158 89
imp 3159 2040
= 1285 127
imp 1731 2050
imp 3162 89
imp 3163 89
imp 3161 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 710 3178
imp 3179 89
imp 3160 3180
imp 3181 89
subst 3182 112 17 1943 1943
mp 2973 3155 3183
spec 1785 17 1943
mp 2951 3184 3185
refl 5
law 3187
subst 2917 5 51 3186 3188
= 313 51
= 1 5
= 637 380
imp 3192 89
all 3193
imp 3194 89
imp 3195 191
imp 1948 89
= 1858 597
imp 1918 1436
imp 3199 89
imp 3200 89
imp 1614 3201
imp 3202 89
imp 3203 89
imp 3198 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3197 3218
imp 3219 89
imp 3196 3220
imp 3221 89
imp 1460 191
imp 1390 3223
= 2074 17
imp 3225 89
all 3226
imp 3227 89
imp 3228 191
= 25 590
imp 3230 89
all 3231
imp 3232 89
= 894 798
imp 2111 1553
imp 3235 89
imp 3236 89
imp 3234 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3233 3251
imp 3252 89
imp 3229 3253
imp 3254 89
imp 3255 191
imp 3228 3256
all 3257
spec 1578 112 1943
spec 3258 168 3259
spec 3224 1 3260
= 7 636
imp 3262 89
all 3263
imp 3264 89
= 1 127
refl 112
law 3267
subst 3266 112 17 1943 3268
spec 92 168 1943
subst 3265 17 112 3269 3270
mp 3195 3261 3271
mp 3222 3272 1943
refl 1
law 3274
subst 3191 1 0 3273 3275
add0 51
law 3277
subst 3190 0 1 3276 3278
subst 2916 51 5 3189 3279
refl 8
law 3281
subst 2915 8 51 3280 3282
imp 3265 1694
= 1396 127
imp 1432 1761
imp 3286 89
imp 3287 89
imp 1731 3288
imp 3289 89
imp 3290 89
imp 3285 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 1956 3305
imp 3306 89
imp 3284 3307
imp 3308 89
= 380 193
refl 168
law 3311
subst 3310 17 112 3269 3312
spec 1785 168 1943
subst 3309 168 380 3313 3314
subst 2914 51 8 3283 3315
mp 1942 1943 3316
intro 3317
mp 1945 2892 3318
intro 3319
dne 3320
mp 1942 1943 3321
intro 3322
= 13 0
imp 1278 191
imp 1321 3008
imp 3326 89
imp 3327 89
imp 1286 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 1284 3342
imp 3343 89
imp 3325 3344
imp 3345 89
imp 3346 191
imp 1278 3347
spec 3258 17 3259
spec 3348 5 3349
mp 1583 3350 1943
mp 1662 3351 1943
subst 2917 5 0 3352 3188
= 2 0
= 113 380
imp 3355 89
all 3356
imp 3357 89
imp 710 1964
imp 1278 3359
= 2074 5
imp 3361 89
all 3362
imp 3363 89
imp 108 3364
imp 3228 3365
all 3366
spec 125 380 1943
spec 3367 17 3368
spec 3360 168 3369
mp 1583 3370 1943
spec 102 17 1943
mp 3358 3371 3372
mp 3195 3261 3373
mp 3222 3374 1943
subst 3191 1 0 3375 3275
add0 0
law 3377
subst 3354 0 1 3376 3378
subst 3324 0 5 3353 3379
subst 2915 8 0 3380 3282
= 1462 5
imp 3382 89
all 3383
imp 3384 89
imp 3385 1787
= 8 638
imp 3387 89
all 3388
imp 3389 89
= 1696 941
imp 1503 1822
imp 3392 89
imp 3393 89
imp 3391 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3390 3408
imp 3409 89
imp 3386 3410
imp 3411 89
imp 3385 3412
spec 1845 380 1943
spec 3413 168 3414
= 1462 6
imp 3416 89
all 3417
imp 3418 89
imp 1964 3419
spec 175 380 1943
spec 3420 17 3421
mp 1583 3422 1943
mp 1852 3415 3423
subst 2914 0 8 3381 3424
mp 1942 1943 3425
intro 3426
mp 1847 3323 3427
intro 3428
dne 3429
intro 3430
intro 3431
gen 3432
gen 3433
gen 3434
gen 3435
intro 3436
refl 0
law 3438
intro 3439
mp 1788 1943 3440
= 169 17
imp 3442 89
all 3443
imp 3444 89
spec 181 5 1943
= 740 5
imp 3447 89
all 3448
imp 3449 89
imp 108 3450
imp 1549 3451
= 637 17
imp 3453 89
all 3454
imp 3455 89
imp 108 1956
imp 3456 3457
all 3458
spec 125 6 1943
spec 3459 1 3460
spec 3452 5 3461
mp 186 3462 1943
mp 204 3463 1943
mp 3445 3446 3464
intro 3465
dne 3466
intro 3467
mp 1840 3441 3468
intro 3469
intro 3470
gen 3471
gen 3472
mp 1846 3437 3473
intro 3474
spec 892 1 1943
imp 3445 1694
= 25 17
imp 3478 89
all 3479
imp 3480 89
= 894 446
imp 968 1761
imp 3483 89
imp 3484 89
imp 1813 3485
imp 3486 89
imp 3487 89
imp 3482 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3481 3502
imp 3503 89
imp 3477 3504
imp 3505 89
* 52 51
= 3507 1
+ 5 0
= 3509 5
+ 17 0
= 3511 17
= 1756 5
imp 3513 2951
imp 1159 3514
imp 1255 3515
imp 1255 3516
imp 3512 3517
+ 112 0
= 3519 112
= 904 977
imp 3521 89
all 3522
imp 3523 89
+ 982 446
= 17 3525
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 3524 3530
imp 3531 89
imp 3532 89
imp 975 3533
imp 3534 89
imp 3535 89
imp 258 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
= 637 977
imp 3545 89
all 3546
imp 3547 89
+ 982 127
= 17 3549
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
imp 3548 3554
imp 3555 89
imp 3556 89
imp 975 3557
imp 3558 89
imp 3559 89
imp 258 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 2977 1694
imp 1356 1761
imp 3570 89
imp 3571 89
imp 1614 3572
imp 3573 89
imp 3574 89
imp 2983 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 2982 3589
imp 3590 89
imp 3569 3591
imp 3592 89
imp 1757 3593
imp 1159 3594
imp 3568 3595
imp 3544 3596
imp 3520 3597
all 3598
+ 127 0
= 3600 127
imp 3036 1694
imp 2135 1761
imp 3603 89
imp 3604 89
imp 1321 3605
imp 3606 89
imp 3607 89
imp 3042 3608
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
imp 3041 3622
imp 3623 89
imp 3602 3624
imp 3625 89
imp 1757 3626
imp 1159 3627
imp 1755 3628
imp 1731 3629
imp 3601 3630
all 3631
all 3632
= 2074 590
imp 3634 89
all 3635
imp 3636 89
imp 3637 1694
= 1013 590
imp 3639 89
all 3640
imp 3641 89
= 1018 798
imp 1093 1761
imp 3644 89
imp 3645 89
imp 2111 3646
imp 3647 89
imp 3648 89
imp 3643 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3642 3663
imp 3664 89
imp 3638 3665
imp 3666 89
imp 1757 3667
imp 1002 3668
imp 968 3669
imp 1813 3670
imp 3482 3671
all 3672
all 3673
all 3674
= 1006 597
imp 3676 89
all 3677
imp 3678 89
imp 3679 1011
= 2478 597
imp 3681 89
all 3682
imp 3683 89
= 2483 933
imp 2543 1099
imp 3686 89
imp 3687 89
imp 1056 3688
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
imp 1004 3709
imp 1002 3710
imp 1638 3711
imp 932 3712
imp 2927 3713
all 3714
all 3715
all 3716
all 3717
= 894 597
= 2472 590
imp 3720 89
all 3721
imp 3722 89
imp 3723 1011
= 1013 765
imp 3725 89
all 3726
imp 3727 89
= 1018 896
imp 2519 1102
imp 3730 89
imp 3731 89
imp 3729 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3728 3746
imp 3747 89
imp 3724 3748
imp 3749 89
imp 1004 3750
imp 1002 3751
imp 968 3752
imp 1614 3753
imp 3719 3754
all 3755
all 3756
all 3757
all 3758
all 3759
spec 1134 5 1943
spec 3760 5 3761
spec 3718 51 3762
spec 3675 0 3763
spec 3633 1 3764
spec 3599 1 3765
spec 3518 51 3766
add0 5
law 3768
mp 3510 3767 3769
mp 847 3770 1943
mp 847 3771 1943
mp 312 3772 1943
* 5 51
* 3774 51
= 3775 1
spec 53 1 1943
= 3775 52
refl 3507
law 3779
subst 3778 52 1 3777 3780
subst 3776 52 1 3777 3781
mp 3508 3773 3782
mp 3506 1943 3783
intro 3784
gen 3785
mp 891 3476 3786
intro 3787
dne 3788
gen 3789
mp 1786 3475 3790
intro 3791
= 740 943
imp 3793 89
all 3794
imp 3795 89
+ 948 112
= 17 3797
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
imp 3796 3802
imp 3803 89
imp 3804 89
imp 940 3805
imp 3806 89
imp 3807 89
imp 258 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
spec 892 127 1943
= 127 112
imp 1002 89
all 3821
spec 892 17 1943
= 446 127
= 69 193
imp 3825 89
all 3826
= 59 0
imp 3828 89
spec 198 59 1943
= 0 59
= 0 1
imp 3832 89
imp 326 3833
spec 189 0 1943
spec 3834 59 3835
= 313 148
imp 3837 89
all 3838
imp 3839 89
imp 326 3840
imp 571 3841
spec 333 5 1943
spec 3842 1 3843
= 740 1331
imp 3845 89
all 3846
imp 3847 89
+ 1336 112
= 17 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 3848 3854
imp 3855 89
imp 3856 89
imp 1328 3857
imp 3858 89
imp 3859 89
imp 258 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 326
spec 1544 590 1943
spec 3869 5 3870
mp 1638 3871 1943
mp 322 3844 3872
= 740 1706
imp 3874 89
all 3875
imp 3876 89
+ 1711 112
= 17 3878
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
imp 3877 3883
imp 3884 89
imp 3885 89
imp 1704 3886
imp 3887 89
imp 3888 89
imp 258 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 326
spec 1544 112 1943
spec 3898 1 3899
mp 1002 3900 1943
mp 326 3873 3901
mp 330 3836 3902
= 1 69
refl 59
law 3905
subst 3904 59 0 1943 3906
mp 3831 3903 3907
intro 3908
mp 3829 3830 3909
= 590 446
* 590 193
* 446 193
= 3912 3913
* 597 193
= 3915 3912
= 597 590
imp 3916 3917
* 765 193
= 3919 221
= 765 5
imp 3920 3921
all 3922
spec 229 590 1943
spec 3923 446 3924
spec 3918 1 3925
* 597 1
* 590 1
= 3927 3928
* 597 430
= 3930 1
* 69 590
* 446 69
* 430 597
= 3934 1
= 127 1
* 69 446
* 430 590
= 3938 1
* 17 446
* 5 3940
* 590 430
= 1 3942
= 3942 1
* 5 17
* 446 3945
* 17 112
* 590 3947
= 3948 1
* 446 17
* 5 3950
* 590 112
* 17 3952
= 3953 70
* 1 590
= 3928 3955
spec 66 446 1943
spec 3956 17 3957
refl 3951
law 3959
subst 3954 3950 3940 3958 3960
* 5 446
* 3962 17
* 17 590
* 3964 1
* 17 3928
= 3965 3966
* 148 1
* 112 59
= 3968 3969
all 3970
spec 86 5 1943
spec 3971 446 3972
spec 3967 17 3973
* 446 5
* 3975 17
* 590 17
* 3977 112
* 1 112
= 3978 3979
spec 3956 5 3957
refl 3976
law 3982
subst 3980 3975 3962 3981 3983
= 1 3978
* 3977 1
* 590 70
= 3986 3987
* 597 5
* 3989 1
* 597 59
= 3990 3991
all 3992
spec 86 446 1943
spec 3993 5 3994
spec 3988 17 3995
subst 3985 3976 3946 3996 3983
subst 3949 3976 3963 3984 3997
subst 3949 3963 3951 3974 3998
subst 3949 3951 3941 3961 3999
= 3942 3928
= 335 3979
spec 66 17 1943
spec 4002 5 4003
refl 3933
law 4005
subst 4001 69 3945 4004 4006
subst 3944 3946 3941 4000 4007
subst 3943 3933 3941 4008 4006
* 3945 446
* 3947 1
* 17 335
= 4011 4012
spec 3971 17 3972
spec 4013 446 4014
= 3938 3955
refl 3937
law 4017
subst 4016 69 3945 4004 4018
subst 3939 4010 3941 4015 4019
subst 3939 3941 3933 4009 4020
= 1 3938
= 2074 1296
imp 4023 89
all 4024
imp 4025 89
+ 1301 590
= 17 4027
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
imp 4026 4032
imp 4033 89
imp 4034 89
imp 1293 4035
imp 4036 89
imp 4037 89
imp 258 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
= 2274 765
= 2705 765
imp 4048 89
all 4049
imp 4050 89
= 446 0
imp 4051 4052
+ 765 1
= 4054 798
imp 4055 89
all 4056
imp 4057 89
+ 896 112
= 4059 1065
= 637 2494
imp 4061 89
all 4062
imp 4063 89
+ 2499 127
= 17 4065
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
imp 4064 4070
imp 4071 89
imp 4072 89
imp 2492 4073
imp 4074 89
imp 4075 89
imp 258 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
* 59 798
= 4085 17
imp 4086 89
imp 1002 4087
imp 4088 89
imp 4089 89
imp 4084 4090
imp 4091 89
imp 4092 89
imp 2750 4093
imp 4094 89
imp 4095 89
imp 4060 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4058 4110
imp 4111 89
imp 4053 4112
imp 4113 89
+ 1329 1
= 4115 798
imp 4116 89
all 4117
imp 4118 89
= 590 0
imp 4119 4120
+ 798 1
= 4122 933
imp 4123 89
all 4124
imp 4125 89
+ 1065 112
= 4127 1028
v n18
= 169 4129
imp 4130 89
all 4131
imp 4132 89
imp 4133 297
all 4134
all 4135
* 2639 5
s 4137
= 904 4138
imp 4139 89
all 4140
imp 4141 89
* 1 4138
+ 4143 446
= 17 4144
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
imp 4142 4149
imp 4150 89
imp 4151 89
imp 4136 4152
imp 4153 89
imp 4154 89
imp 258 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
= 637 2725
imp 4164 89
all 4165
imp 4166 89
+ 2730 127
= 17 4168
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
imp 4167 4173
imp 4174 89
imp 4175 89
imp 2723 4176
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
* 59 933
= 4188 17
imp 4189 89
imp 1002 4190
imp 4191 89
imp 4192 89
imp 4187 4193
imp 4194 89
imp 4195 89
imp 4163 4196
imp 4197 89
imp 4198 89
imp 4128 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4126 4213
imp 4214 89
imp 4121 4215
imp 4216 89
+ 765 446
= 4218 798
= 1006 1068
imp 4220 89
all 4221
imp 4222 89
+ 1073 597
= 17 4224
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
imp 4223 4229
imp 4230 89
imp 4231 89
imp 1064 4232
imp 4233 89
imp 4234 89
imp 258 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
* 335 590
= 4244 127
imp 3816 4245
imp 4046 4246
imp 4243 4247
imp 4219 4248
imp 4217 4249
+ 1294 1
= 4251 933
imp 4252 89
all 4253
imp 4254 89
= 597 0
imp 4255 4256
+ 933 1
= 4258 896
imp 4259 89
all 4260
imp 4261 89
+ 1028 112
= 4263 1057
v n19
= 169 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 297
all 4270
all 4271
* 2814 5
s 4273
= 904 4274
imp 4275 89
all 4276
imp 4277 89
* 1 4274
+ 4279 446
= 17 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 4278 4285
imp 4286 89
imp 4287 89
imp 4272 4288
imp 4289 89
imp 4290 89
imp 258 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
= 637 4138
imp 4300 89
all 4301
imp 4302 89
+ 4143 127
= 17 4304
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
imp 4303 4309
imp 4310 89
imp 4311 89
imp 4136 4312
imp 4313 89
imp 4314 89
imp 258 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
* 59 896
= 4324 17
imp 4325 89
imp 1002 4326
imp 4327 89
imp 4328 89
imp 4323 4329
imp 4330 89
imp 4331 89
imp 4299 4332
imp 4333 89
imp 4334 89
imp 4264 4335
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
imp 4346 89
all 4347
imp 4348 89
imp 4262 4349
imp 4350 89
imp 4257 4351
imp 4352 89
+ 798 590
= 4354 933
= 2472 1031
imp 4356 89
all 4357
imp 4358 89
+ 1036 765
= 17 4360
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 4359 4365
imp 4366 89
imp 4367 89
imp 1027 4368
imp 4369 89
imp 4370 89
imp 258 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
= 740 907
imp 4380 89
all 4381
imp 4382 89
+ 912 112
= 17 4384
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
imp 4383 4389
imp 4390 89
imp 4391 89
imp 903 4392
imp 4393 89
imp 4394 89
imp 258 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
= 2136 446
imp 4403 4404
imp 1093 4405
imp 4379 4406
imp 4355 4407
imp 4353 4408
all 4409
+ 1066 1
= 4411 896
imp 4412 89
all 4413
imp 4414 89
= 765 0
imp 4415 4416
+ 896 1
= 4418 1065
imp 4419 89
all 4420
imp 4421 89
+ 1057 112
= 4423 1020
v n20
= 169 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 297
all 4430
all 4431
s 4129
* 4433 5
s 4434
= 904 4435
imp 4436 89
all 4437
imp 4438 89
* 1 4435
+ 4440 446
= 17 4441
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
imp 4439 4446
imp 4447 89
imp 4448 89
imp 4432 4449
imp 4450 89
imp 4451 89
imp 258 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
= 637 4274
imp 4461 89
all 4462
imp 4463 89
+ 4279 127
= 17 4465
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 4464 4470
imp 4471 89
imp 4472 89
imp 4272 4473
imp 4474 89
imp 4475 89
imp 258 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
* 59 1065
= 4485 17
imp 4486 89
imp 1002 4487
imp 4488 89
imp 4489 89
imp 4484 4490
imp 4491 89
imp 4492 89
imp 4460 4493
imp 4494 89
imp 4495 89
imp 4424 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4422 4510
imp 4511 89
imp 4417 4512
imp 4513 89
+ 933 597
= 4515 896
imp 3868 1095
imp 2543 4517
imp 2519 4518
imp 4516 4519
imp 4514 4520
all 4521
all 4522
+ 1029 1
= 4524 1065
imp 4525 89
all 4526
imp 4527 89
= 798 0
imp 4528 4529
+ 1065 1
= 4531 1028
imp 4532 89
all 4533
imp 4534 89
+ 1020 112
= 4536 2485
v n21
= 169 4538
imp 4539 89
all 4540
imp 4541 89
imp 4542 297
all 4543
all 4544
s 4265
* 4546 5
s 4547
= 904 4548
imp 4549 89
all 4550
imp 4551 89
* 1 4548
+ 4553 446
= 17 4554
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
imp 4552 4559
imp 4560 89
imp 4561 89
imp 4545 4562
imp 4563 89
imp 4564 89
imp 258 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
= 637 4435
imp 4574 89
all 4575
imp 4576 89
+ 4440 127
= 17 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 4577 4583
imp 4584 89
imp 4585 89
imp 4432 4586
imp 4587 89
imp 4588 89
imp 258 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
* 59 1028
= 4598 17
imp 4599 89
imp 1002 4600
imp 4601 89
imp 4602 89
imp 4597 4603
imp 4604 89
imp 4605 89
imp 4573 4606
imp 4607 89
imp 4608 89
imp 4537 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4535 4623
imp 4624 89
imp 4530 4625
imp 4626 89
imp 1002 4086
imp 4084 4628
imp 2750 4629
imp 4060 4630
imp 4627 4631
all 4632
all 4633
all 4634
+ 2238 1
= 4636 1028
imp 4637 89
all 4638
imp 4639 89
imp 4640 1011
+ 1028 1
= 4642 1057
imp 4643 89
all 4644
imp 4645 89
+ 2485 112
= 4647 2716
v n22
= 169 4649
imp 4650 89
all 4651
imp 4652 89
imp 4653 297
all 4654
all 4655
s 4425
* 4657 5
s 4658
= 904 4659
imp 4660 89
all 4661
imp 4662 89
* 1 4659
+ 4664 446
= 17 4665
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
imp 4663 4670
imp 4671 89
imp 4672 89
imp 4656 4673
imp 4674 89
imp 4675 89
imp 258 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
= 637 4548
imp 4685 89
all 4686
imp 4687 89
+ 4553 127
= 17 4689
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
imp 4688 4694
imp 4695 89
imp 4696 89
imp 4545 4697
imp 4698 89
imp 4699 89
imp 258 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 4708 1099
imp 4709 89
imp 4710 89
imp 4684 4711
imp 4712 89
imp 4713 89
imp 4648 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4646 4728
imp 4729 89
imp 4641 4730
imp 4731 89
imp 4187 1261
imp 4163 4733
imp 4128 4734
imp 4732 4735
all 4736
all 4737
all 4738
all 4739
+ 2406 1
= 4741 590
imp 4742 89
all 4743
imp 4744 89
imp 4745 1011
= 1013 1020
imp 4747 89
all 4748
imp 4749 89
= 1018 4129
v n23
= 169 4752
imp 4753 89
all 4754
imp 4755 89
imp 4756 297
all 4757
all 4758
s 4538
* 4760 5
s 4761
= 904 4762
imp 4763 89
all 4764
imp 4765 89
* 1 4762
+ 4767 446
= 17 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 4766 4773
imp 4774 89
imp 4775 89
imp 4759 4776
imp 4777 89
imp 4778 89
imp 258 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 1102
imp 4788 89
imp 4789 89
imp 4751 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4750 4804
imp 4805 89
imp 4746 4806
imp 4807 89
= 894 1057
imp 4299 1262
imp 4809 4810
imp 4808 4811
all 4812
all 4813
all 4814
all 4815
all 4816
spec 1271 765 1943
spec 4817 597 4818
spec 4740 446 4819
spec 4635 127 4820
spec 4523 112 4821
spec 4410 17 4822
spec 4250 5 4823
mp 4114 4824 1943
mp 4047 4825 1943
mp 4046 4826 1943
mp 1614 4827 1943
mp 1755 4828 1943
subst 4022 3937 112 4829 4018
subst 3936 3937 3933 4021 4830
imp 4051 4120
imp 4084 4193
imp 4833 89
imp 4834 89
imp 2750 4835
imp 4836 89
imp 4837 89
imp 4060 4838
imp 4839 89
imp 4840 89
all 4841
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
imp 4058 4852
imp 4853 89
imp 4832 4854
imp 4855 89
imp 4119 4256
imp 4187 4329
imp 4858 89
imp 4859 89
imp 4163 4860
imp 4861 89
imp 4862 89
imp 4128 4863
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
imp 4874 89
all 4875
imp 4876 89
imp 4126 4877
imp 4878 89
imp 4857 4879
imp 4880 89
* 335 597
= 4882 127
imp 3816 4883
imp 4046 4884
imp 4243 4885
imp 4219 4886
imp 4881 4887
imp 4255 4416
imp 4323 4490
imp 4890 89
imp 4891 89
imp 4299 4892
imp 4893 89
imp 4894 89
imp 4264 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4262 4909
imp 4910 89
imp 4889 4911
imp 4912 89
= 1094 446
imp 4403 4914
imp 1093 4915
imp 4379 4916
imp 4355 4917
imp 4913 4918
all 4919
imp 4415 4529
imp 4484 4603
imp 4922 89
imp 4923 89
imp 4460 4924
imp 4925 89
imp 4926 89
imp 4424 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4422 4941
imp 4942 89
imp 4921 4943
imp 4944 89
imp 3868 4086
imp 2543 4946
imp 2519 4947
imp 4516 4948
imp 4945 4949
all 4950
all 4951
= 933 0
imp 4528 4953
* 59 1057
= 4955 17
imp 4956 89
imp 1002 4957
imp 4958 89
imp 4959 89
imp 4597 4960
imp 4961 89
imp 4962 89
imp 4573 4963
imp 4964 89
imp 4965 89
imp 4537 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4535 4980
imp 4981 89
imp 4954 4982
imp 4983 89
imp 1002 4189
imp 4084 4985
imp 2750 4986
imp 4060 4987
imp 4984 4988
all 4989
all 4990
all 4991
spec 4740 590 4819
spec 4992 127 4993
spec 4952 112 4994
spec 4920 17 4995
spec 4888 5 4996
mp 4856 4997 1943
mp 4047 4998 1943
mp 4046 4999 1943
mp 1614 5000 1943
mp 1755 5001 1943
subst 3935 112 3933 4831 5002
* 5 3964
= 1 3934
* 3945 590
spec 4013 590 4014
* 1 597
= 3934 5008
refl 3932
law 5010
subst 5009 69 3945 4004 5011
subst 3935 5006 5004 5007 5012
subst 5005 3932 5004 5013 5011
* 590 3945
* 597 3947
= 5016 1
* 5 3977
* 597 112
* 17 5019
= 5020 70
= 3927 5008
spec 66 590 1943
spec 5022 17 5023
refl 5018
law 5025
subst 5021 3977 3964 5024 5026
* 5 590
* 5028 17
* 17 597
* 5030 1
* 17 3927
= 5031 5032
spec 3971 590 3972
spec 5033 17 5034
* 590 5
* 5036 17
* 597 17
* 5038 112
= 5039 3979
spec 5022 5 5023
refl 5037
law 5042
subst 5040 5036 5028 5041 5043
= 1 5039
* 5038 1
* 597 70
= 5046 5047
* 765 5
* 5049 1
* 765 59
= 5050 5051
all 5052
spec 86 590 1943
spec 5053 5 5054
spec 5048 17 5055
subst 5045 5037 5015 5056 5043
subst 5017 5037 5029 5044 5057
subst 5017 5029 5018 5035 5058
subst 5017 5018 5004 5027 5059
= 3930 3927
* 590 69
refl 5062
law 5063
subst 5061 69 3945 4004 5064
subst 3931 5015 5004 5060 5065
subst 3931 5004 3932 5014 5066
subst 3931 3932 3933 5003 5067
subst 3929 69 193 1943 5068
mp 3914 3926 5069
mp 3911 1943 5070
intro 5071
gen 5072
mp 3827 3910 5073
intro 5074
dne 5075
mp 3824 1943 5076
intro 5077
gen 5078
mp 3822 3823 5079
intro 5080
dne 5081
mp 3820 1943 5082
intro 5083
gen 5084
mp 3818 3819 5085
intro 5086
dne 5087
mp 1944 1943 5088
intro 5089
gen 5090
mp 3818 3819 5091
intro 5092
dne 5093
mp 37 1943 5094
intro 5095
gen 5096
mp 1587 1973 5097
intro 5098
dne 5099
mp 104 1943 5100
intro 5101
spec 3348 1 3349
mp 1583 5103 1943
mp 1687 5104 1943
subst 3191 1 0 5105 3275
subst 3030 0 1 5106 3352
mp 104 1943 5107
intro 5108
mp 1847 5102 5109
intro 5110
dne 5111
intro 5112
intro 5113
gen 5114
gen 5115
gen 5116
gen 5117
mp 1693 3792 5118
intro 5119
mp 1550 1943 1943
intro 5121
intro 5122
mp 1573 1943 5123
intro 5124
dne 5125
mp 1549 5126 1943
intro 5127
intro 5128
gen 5129
gen 5130
gen 5131
mp 1579 5120 5132
intro 5133
imp 1186 326
all 5135
imp 1544 5136
all 5137
imp 1159 326
all 5139
ind 1544
spec 1161 1 1943
mp 1159 5142 1943
subst 3191 1 51 5143 3275
spec 317 0 1943
subst 326 51 1 5144 5145
intro 5146
gen 5147
mp 5140 5141 5148
= 169 1005
imp 5150 89
all 5151
imp 5152 89
imp 5153 297
all 5154
all 5155
* 1461 5
s 5157
= 740 5158
imp 5159 89
all 5160
imp 5161 89
* 1 5158
+ 5163 112
= 17 5164
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 5162 5169
imp 5170 89
imp 5171 89
imp 5156 5172
imp 5173 89
imp 5174 89
imp 258 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
= 5 385
imp 5184 89
imp 1002 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5183 5190
spec 1230 5 1943
spec 5191 1 5192
mp 1186 5193 1943
subst 2917 5 1221 1943 3188
= 313 380
imp 5196 89
all 5197
imp 5198 89
= 313 636
imp 5200 89
all 5201
imp 5202 89
= 313 643
imp 5204 89
all 5205
imp 5206 89
imp 326 5207
imp 5203 5208
spec 333 168 1943
spec 5209 1 5210
spec 317 17 1943
mp 5199 5211 5212
imp 1002 326
spec 5214 1 1943
mp 1220 5215 1943
mp 326 5213 5216
subst 326 1221 5 5195 5217
intro 5218
mp 1222 1943 1943
intro 5220
intro 5221
mp 1224 1943 5222
intro 5223
dne 5224
mp 1222 5219 5225
intro 5226
mp 1220 1943 1943
intro 5228
intro 5229
mp 1224 1943 5230
intro 5231
dne 5232
mp 1220 5227 5233
intro 5234
mp 1225 5235 1943
mp 322 1943 5236
intro 5237
gen 5238
mp 1227 5194 5239
intro 5240
dne 5241
intro 5242
gen 5243
intro 5244
gen 5245
mp 5138 5149 5246
mp 1545 5134 5247
intro 5248
imp 2230 1982
imp 2200 1990
imp 5251 89
imp 5252 89
imp 2273 5253
imp 5254 89
imp 5255 89
imp 2237 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 2236 5270
imp 5271 89
imp 5250 5272
imp 5273 89
+ 112 17
= 5275 0
imp 2399 5276
+ 597 590
* 59 5278
= 5279 17
imp 5280 89
imp 1002 5281
imp 5282 89
imp 5283 89
imp 2369 5284
imp 5285 89
imp 5286 89
imp 2441 5287
imp 5288 89
imp 5289 89
imp 2405 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 2404 5304
imp 5305 89
imp 5277 5306
imp 5307 89
= 1696 0
imp 2632 5309
+ 765 597
* 59 5311
= 5312 17
imp 5313 89
imp 1002 5314
imp 5315 89
imp 5316 89
imp 2602 5317
imp 5318 89
imp 5319 89
imp 2674 5320
imp 5321 89
imp 5322 89
imp 2638 5323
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
imp 5334 89
all 5335
imp 5336 89
imp 2637 5337
imp 5338 89
imp 5310 5339
imp 5340 89
* 638 1
* 976 5342
* 5343 1696
* 1005 17
= 5344 5345
= 169 1329
imp 5347 89
all 5348
imp 5349 89
imp 5350 297
all 5351
all 5352
* 941 112
s 5354
+ 5355 1
* 2627 5
s 5357
= 5356 5358
imp 5359 89
all 5360
imp 5361 89
* 1 5358
+ 5363 5354
= 17 5364
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
imp 5362 5369
imp 5370 89
imp 5371 89
imp 5353 5372
imp 5373 89
imp 5374 89
imp 258 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
* 905 127
s 5384
+ 5385 1
= 5386 1893
imp 5387 89
all 5388
imp 5389 89
+ 1898 5384
= 17 5391
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
imp 5390 5396
imp 5397 89
imp 5398 89
imp 1890 5399
imp 5400 89
imp 5401 89
imp 258 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
* 1329 446
s 5411
+ 5412 1
= 5413 1407
imp 5414 89
all 5415
imp 5416 89
+ 1412 5411
= 17 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5417 5423
imp 5424 89
imp 5425 89
imp 1404 5426
imp 5427 89
imp 5428 89
imp 258 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
+ 848 638
= 5438 1005
+ 1005 848
= 5440 941
* 1294 590
s 5442
+ 5443 1
= 5444 1478
imp 5445 89
all 5446
imp 5447 89
+ 1483 5442
= 17 5449
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
imp 5448 5454
imp 5455 89
imp 5456 89
imp 1475 5457
imp 5458 89
imp 5459 89
imp 258 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
= 740 1893
imp 5469 89
all 5470
imp 5471 89
+ 1898 112
= 17 5473
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
imp 5472 5478
imp 5479 89
imp 5480 89
imp 1890 5481
imp 5482 89
imp 5483 89
imp 258 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
* 5345 1
* 5493 1504
= 5494 5354
= 2803 941
imp 5496 89
all 5497
imp 5498 89
= 1504 0
imp 5499 5500
= 2472 905
imp 5502 89
all 5503
imp 5504 89
+ 1294 112
= 5506 1066
= 637 2649
imp 5508 89
all 5509
imp 5510 89
+ 2654 127
= 17 5512
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
imp 5511 5517
imp 5518 89
imp 5519 89
imp 2646 5520
imp 5521 89
imp 5522 89
imp 258 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
+ 798 765
* 59 5532
= 5533 17
imp 5534 89
imp 1002 5535
imp 5536 89
imp 5537 89
imp 5531 5538
imp 5539 89
imp 5540 89
imp 2849 5541
imp 5542 89
imp 5543 89
imp 5507 5544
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
imp 5555 89
all 5556
imp 5557 89
imp 5505 5558
imp 5559 89
imp 5501 5560
imp 5561 89
imp 5495 5562
imp 5492 5563
imp 5437 5564
imp 5468 5565
imp 5441 5566
+ 941 1005
= 5568 905
* 1066 597
s 5570
+ 5571 1
= 5572 2248
imp 5573 89
all 5574
imp 5575 89
+ 2253 5570
= 17 5577
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 5576 5582
imp 5583 89
imp 5584 89
imp 2245 5585
imp 5586 89
imp 5587 89
imp 258 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
= 740 1407
imp 5597 89
all 5598
imp 5599 89
+ 1412 112
= 17 5601
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
imp 5600 5606
imp 5607 89
imp 5608 89
imp 1404 5609
imp 5610 89
imp 5611 89
imp 258 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
= 1985 5384
+ 1405 1
= 5622 905
imp 5623 89
all 5624
imp 5625 89
= 1984 0
imp 5626 5627
= 2705 1329
imp 5629 89
all 5630
imp 5631 89
+ 1066 112
= 5633 1029
= 169 4433
imp 5635 89
all 5636
imp 5637 89
imp 5638 297
all 5639
all 5640
s 2639
* 5642 5
s 5643
= 904 5644
imp 5645 89
all 5646
imp 5647 89
* 1 5644
+ 5649 446
= 17 5650
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
imp 5648 5655
imp 5656 89
imp 5657 89
imp 5641 5658
imp 5659 89
imp 5660 89
imp 258 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
= 637 2824
imp 5670 89
all 5671
imp 5672 89
+ 2829 127
= 17 5674
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 5673 5679
imp 5680 89
imp 5681 89
imp 2821 5682
imp 5683 89
imp 5684 89
imp 258 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
+ 933 798
* 59 5694
= 5695 17
imp 5696 89
imp 1002 5697
imp 5698 89
imp 5699 89
imp 5693 5700
imp 5701 89
imp 5702 89
imp 5669 5703
imp 5704 89
imp 5705 89
imp 5634 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5632 5720
imp 5721 89
imp 5628 5722
imp 5723 89
imp 5621 5724
imp 5620 5725
imp 2200 5726
imp 5596 5727
imp 5569 5728
all 5729
+ 905 941
= 5731 1329
= 740 1478
imp 5733 89
all 5734
imp 5735 89
+ 1483 112
= 17 5737
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 5736 5742
imp 5743 89
imp 5744 89
imp 1475 5745
imp 5746 89
imp 5747 89
imp 258 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
+ 1476 1
= 5757 1329
imp 5758 89
all 5759
imp 5760 89
= 5278 0
imp 5761 5762
= 4115 1294
imp 5764 89
all 5765
imp 5766 89
+ 1029 112
= 5768 2238
= 169 4546
imp 5770 89
all 5771
imp 5772 89
imp 5773 297
all 5774
all 5775
s 2814
* 5777 5
s 5778
= 904 5779
imp 5780 89
all 5781
imp 5782 89
* 1 5779
+ 5784 446
= 17 5785
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
imp 5783 5790
imp 5791 89
imp 5792 89
imp 5776 5793
imp 5794 89
imp 5795 89
imp 258 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
= 637 5644
imp 5805 89
all 5806
imp 5807 89
+ 5649 127
= 17 5809
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
imp 5808 5814
imp 5815 89
imp 5816 89
imp 5641 5817
imp 5818 89
imp 5819 89
imp 258 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
+ 896 933
* 59 5829
= 5830 17
imp 5831 89
imp 1002 5832
imp 5833 89
imp 5834 89
imp 5828 5835
imp 5836 89
imp 5837 89
imp 5804 5838
imp 5839 89
imp 5840 89
imp 5769 5841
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
imp 5767 5855
imp 5856 89
imp 5763 5857
imp 5858 89
imp 5280 5859
imp 5756 5860
imp 2369 5861
imp 2441 5862
imp 5732 5863
all 5864
all 5865
+ 2246 1
= 5867 1294
imp 5868 89
all 5869
imp 5870 89
= 5311 0
imp 5871 5872
= 4251 1066
imp 5874 89
all 5875
imp 5876 89
+ 2238 112
= 5878 2406
= 169 4657
imp 5880 89
all 5881
imp 5882 89
imp 5883 297
all 5884
all 5885
s 4433
* 5887 5
s 5888
= 904 5889
imp 5890 89
all 5891
imp 5892 89
* 1 5889
+ 5894 446
= 17 5895
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 5893 5900
imp 5901 89
imp 5902 89
imp 5886 5903
imp 5904 89
imp 5905 89
imp 258 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
= 637 5779
imp 5915 89
all 5916
imp 5917 89
+ 5784 127
= 17 5919
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
imp 5918 5924
imp 5925 89
imp 5926 89
imp 5776 5927
imp 5928 89
imp 5929 89
imp 258 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
+ 1065 896
* 59 5939
= 5940 17
imp 5941 89
imp 1002 5942
imp 5943 89
imp 5944 89
imp 5938 5945
imp 5946 89
imp 5947 89
imp 5914 5948
imp 5949 89
imp 5950 89
imp 5879 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5877 5965
imp 5966 89
imp 5873 5967
imp 5968 89
imp 5313 5969
imp 1002 5970
imp 2602 5971
imp 2674 5972
imp 2638 5973
all 5974
all 5975
all 5976
+ 2414 1
= 5978 1066
imp 5979 89
all 5980
imp 5981 89
imp 5982 1011
= 4411 1029
imp 5984 89
all 5985
imp 5986 89
+ 2406 112
= 5988 2639
= 169 4760
imp 5990 89
all 5991
imp 5992 89
imp 5993 297
all 5994
all 5995
s 4546
* 5997 5
s 5998
= 904 5999
imp 6000 89
all 6001
imp 6002 89
* 1 5999
+ 6004 446
= 17 6005
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
imp 6003 6010
imp 6011 89
imp 6012 89
imp 5996 6013
imp 6014 89
imp 6015 89
imp 258 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
= 637 5889
imp 6025 89
all 6026
imp 6027 89
+ 5894 127
= 17 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 6028 6034
imp 6035 89
imp 6036 89
imp 5886 6037
imp 6038 89
imp 6039 89
imp 258 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 6048 1099
imp 6049 89
imp 6050 89
imp 6024 6051
imp 6052 89
imp 6053 89
imp 5989 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 5987 6068
imp 6069 89
imp 5983 6070
imp 6071 89
imp 1004 6072
imp 1002 6073
imp 5531 6074
imp 2849 6075
imp 5507 6076
all 6077
all 6078
all 6079
all 6080
= 894 1029
+ 2647 1
= 6083 590
imp 6084 89
all 6085
imp 6086 89
imp 6087 1011
= 1013 2238
imp 6089 89
all 6090
imp 6091 89
= 1018 2814
s 4649
= 169 6094
imp 6095 89
all 6096
imp 6097 89
imp 6098 297
all 6099
all 6100
s 4657
* 6102 5
s 6103
= 904 6104
imp 6105 89
all 6106
imp 6107 89
* 1 6104
+ 6109 446
= 17 6110
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
imp 6108 6115
imp 6116 89
imp 6117 89
imp 6101 6118
imp 6119 89
imp 6120 89
imp 258 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 1102
imp 6130 89
imp 6131 89
imp 6093 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6092 6146
imp 6147 89
imp 6088 6148
imp 6149 89
imp 1004 6150
imp 1002 6151
imp 968 6152
imp 5669 6153
imp 6082 6154
all 6155
all 6156
all 6157
all 6158
all 6159
spec 1134 1005 1943
spec 6160 848 6161
spec 6081 1696 6162
spec 5977 638 6163
spec 5866 5345 6164
spec 5730 976 6165
spec 5567 5342 6166
= 5440 1
+ 848 446
s 6169
+ 1005 590
s 6171
= 6172 193
refl 6170
law 6174
subst 6173 6169 597 1943 6175
+ 446 590
+ 51 6177
+ 51 6178
= 1 6172
= 6172 1
+ 6178 51
+ 590 597
+ 51 6183
+ 6184 51
= 6185 1
+ 6177 51
+ 51 6187
+ 6183 51
+ 51 6189
= 6190 313
= 6189 1
+ 51 590
+ 446 6193
+ 590 313
+ 51 1013
= 6195 6196
+ 597 8
+ 5 2478
= 6198 6199
all 6200
spec 34 446 1943
spec 6201 51 6202
spec 6197 590 6203
+ 590 51
+ 446 6205
+ 597 51
+ 590 6207
= 6208 1013
+ 1 597
= 2478 6210
spec 15 590 1943
spec 6211 51 6212
refl 6206
law 6214
subst 6209 6205 6193 6213 6215
+ 6183 1
+ 590 2478
= 6217 6218
+ 597 5
+ 6220 1
= 6221 6198
all 6222
spec 23 446 1943
spec 6223 590 6224
spec 6219 51 6225
subst 6192 6206 6194 6216 6226
subst 6192 6194 6178 6204 6227
refl 6188
law 6229
subst 6191 6187 6178 6228 6230
+ 6184 1
+ 51 6217
= 6232 6233
+ 51 5
+ 6235 1
+ 51 8
= 6236 6237
all 6238
spec 23 51 1943
spec 6239 6177 6240
spec 6234 51 6241
subst 6186 6188 6179 6231 6242
s 6178
= 1 6185
+ 6178 0
s 6246
+ 6184 0
s 6248
= 6249 193
add0 6178
law 6251
refl 6247
law 6253
subst 6250 6246 6178 6252 6254
addS 6178 0
law 6256
subst 6186 6247 6244 6255 6257
refl 6182
law 6259
subst 6245 6182 6244 6258 6260
= 6171 1
+ 6193 446
+ 51 597
+ 6264 590
= 6265 1
+ 51 1984
+ 51 5278
= 6268 313
spec 6211 446 6212
refl 6267
law 6271
subst 6269 1984 6177 6270 6272
+ 6264 1
+ 51 2478
= 6274 6275
spec 6239 590 6240
spec 6276 446 6277
subst 6266 6267 6178 6273 6278
+ 1 590
= 6171 6280
= 1005 1
= 1 6207
= 6207 1
+ 590 0
s 6285
+ 597 0
s 6287
= 6288 193
add0 590
law 6290
refl 6286
law 6292
subst 6289 6285 590 6291 6293
addS 590 0
law 6295
subst 6284 6286 848 6294 6296
refl 6205
law 6298
subst 6283 6205 848 6297 6299
subst 6282 6205 6193 6213 6300
refl 6169
law 6302
subst 6281 848 6193 6301 6303
subst 6262 6263 6178 6279 6304
subst 6173 6169 6178 6305 6175
subst 6181 6244 6182 6261 6306
subst 6181 6182 6179 6243 6307
subst 6180 6170 6179 6308 6175
+ 51 446
+ 6193 6310
+ 6264 6193
= 6312 1
+ 590 6310
+ 51 6314
+ 597 6193
+ 51 6316
= 6317 313
= 6316 1
+ 597 313
= 6320 6275
+ 765 8
+ 5 4054
= 6322 6323
all 6324
spec 34 590 1943
spec 6325 51 6326
spec 6321 446 6327
subst 6319 6267 6178 6273 6328
refl 6315
law 6330
subst 6318 6314 6178 6329 6331
spec 6276 6310 6277
subst 6313 6315 6179 6332 6333
+ 6193 638
+ 6264 848
= 6336 6274
= 848 1
+ 446 51
= 1013 6280
spec 15 446 1943
spec 6340 51 6341
= 1 6205
= 6205 1
+ 446 0
s 6345
= 6286 193
add0 446
law 6348
refl 6346
law 6350
subst 6347 6345 446 6349 6351
addS 446 0
law 6353
subst 6344 6346 638 6352 6354
refl 6339
law 6356
subst 6343 6339 638 6355 6357
subst 6338 6339 6310 6342 6358
refl 6335
law 6360
subst 6337 638 6310 6359 6361
+ 1 848
= 5440 6363
refl 5438
law 6365
subst 6364 848 6193 6301 6366
subst 6168 6335 6311 6362 6367
subst 6168 6311 6179 6334 6368
subst 6168 6179 6170 6309 6369
subst 6168 6170 1005 6176 6370
mp 5439 6167 6371
= 740 1296
imp 6373 89
all 6374
imp 6375 89
+ 1301 112
= 17 6377
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
imp 6376 6382
imp 6383 89
imp 6384 89
imp 1293 6385
imp 6386 89
imp 6387 89
imp 258 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
* 1294 112
s 6397
+ 6398 1
= 6399 1478
imp 6400 89
all 6401
imp 6402 89
+ 1483 6397
= 17 6404
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
imp 6403 6409
imp 6410 89
imp 6411 89
imp 1475 6412
imp 6413 89
imp 6414 89
imp 258 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6396 6423
spec 888 597 1943
spec 6424 17 6425
mp 1614 6426 1943
mp 5437 6372 6427
* 1329 112
s 6429
+ 6430 1
= 6431 1407
imp 6432 89
all 6433
imp 6434 89
+ 1412 6429
= 17 6436
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 6435 6441
imp 6442 89
imp 6443 89
imp 1404 6444
imp 6445 89
imp 6446 89
imp 258 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 3868 6455
spec 888 590 1943
spec 6456 5 6457
mp 1638 6458 1943
mp 5410 6428 6459
* 905 112
s 6461
+ 6462 1
= 6463 1893
imp 6464 89
all 6465
imp 6466 89
+ 1898 6461
= 17 6468
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
imp 6467 6473
imp 6474 89
imp 6475 89
imp 1890 6476
imp 6477 89
imp 6478 89
imp 258 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 4403 6487
spec 888 446 1943
spec 6488 1 6489
mp 3816 6490 1943
mp 5383 6460 6491
* 5345 976
* 6493 1504
= 6494 1
* 5 5342
* 6496 127
* 848 6497
* 976 1
* 6499 112
* 638 6500
+ 6498 6501
* 17 976
* 6503 446
* 1005 6504
* 5345 5
* 6506 127
* 848 6507
+ 6505 6508
= 6509 1
* 848 17
* 638 17
+ 6511 6512
* 1005 112
* 848 112
+ 6514 6515
* 193 112
= 6516 6517
= 1 765
= 1 6171
subst 6520 6169 597 1943 6303
refl 597
law 6522
subst 6519 597 6169 6521 6523
= 6516 1
+ 3940 3964
+ 17 6526
+ 17 6527
* 6170 17
* 6172 112
= 1 6530
= 6530 1
* 6179 17
+ 51 6184
* 6534 112
= 6535 1
* 51 17
* 6178 17
+ 6537 6538
* 51 112
* 6184 112
+ 6540 6541
= 6542 1
+ 17 6538
+ 112 6541
= 6545 113
= 6541 1
* 6177 17
+ 6537 6548
* 6183 112
+ 6540 6550
= 6551 1
+ 17 6548
+ 112 6550
= 6554 113
= 6550 1
+ 3950 3977
+ 3952 5019
= 6558 1
+ 3940 3977
* 112 590
+ 6561 5019
+ 6561 1
= 6562 6563
refl 6560
law 6565
subst 6564 3977 3964 5024 6566
+ 1 5019
= 6558 6568
refl 6557
law 6570
subst 6569 3950 3940 3958 6571
subst 6559 6560 6526 6567 6572
* 6183 1
+ 3928 3927
= 6574 6575
* 6220 1
+ 3927 59
= 6577 6578
all 6579
spec 80 446 1943
spec 6580 590 6581
spec 6576 17 6582
subst 6556 6557 6526 6573 6583
refl 6553
law 6585
subst 6555 6548 6526 6584 6586
+ 1 6550
= 6551 6588
spec 56 17 1943
refl 6549
law 6591
subst 6589 6537 17 6590 6592
subst 6552 6553 6527 6587 6593
* 6184 1
+ 55 6574
= 6595 6596
* 6235 1
+ 55 59
= 6598 6599
all 6600
spec 80 51 1943
spec 6601 6177 6602
spec 6597 17 6603
subst 6547 6549 6527 6594 6604
refl 6544
law 6606
subst 6546 6538 6527 6605 6607
+ 1 6541
= 6542 6609
refl 6539
law 6611
subst 6610 6537 17 6590 6612
subst 6543 6544 6528 6608 6613
* 6534 1
+ 55 6595
= 6615 6616
spec 6601 6178 6602
spec 6617 17 6618
subst 6536 6539 6528 6614 6619
= 6530 3979
refl 6529
law 6622
subst 6621 6170 6179 6308 6623
subst 6532 6533 6528 6620 6624
subst 6531 6529 6528 6625 6623
+ 17 3964
+ 17 3940
+ 6627 6628
* 112 597
+ 112 6630
+ 112 6561
+ 6631 6632
= 6633 1
+ 3964 6628
+ 17 6635
+ 6630 6632
+ 112 6637
= 6638 113
= 6637 1
+ 3964 3940
+ 17 6641
+ 6630 6561
+ 112 6643
= 6644 113
+ 6630 1
+ 1 6630
= 6646 6647
spec 15 3964 1943
spec 6648 3940 6649
refl 6642
law 6651
subst 6645 6641 6526 6650 6652
+ 6630 113
+ 112 6646
= 6654 6655
* 127 765
+ 6657 8
+ 6657 1
+ 5 6659
= 6658 6660
all 6661
spec 34 3964 1943
spec 6662 17 6663
spec 6656 3940 6664
subst 6640 6642 6527 6653 6665
refl 6636
law 6667
subst 6639 6635 6527 6666 6668
+ 6631 1
= 6670 6655
+ 127 5
+ 6672 1
+ 127 8
= 6673 6674
all 6675
spec 23 17 1943
spec 6676 3964 6677
spec 6671 6628 6678
subst 6634 6636 6528 6669 6679
+ 6627 6512
+ 6631 6515
= 6682 6670
= 6515 1
* 6310 17
* 6193 112
= 6686 1
+ 6537 3950
+ 6540 3952
= 6689 1
+ 17 3950
+ 112 3952
= 6692 113
refl 6691
law 6694
subst 6693 3950 3940 3958 6695
+ 1 3952
= 6689 6697
refl 6688
law 6699
subst 6698 6537 17 6590 6700
subst 6690 6691 6628 6696 6701
* 6193 1
+ 55 3928
= 6703 6704
spec 6601 446 6602
spec 6705 17 6706
subst 6687 6688 6628 6702 6707
= 6515 3979
refl 6512
law 6710
subst 6709 638 6310 6359 6711
subst 6684 6685 6628 6708 6712
refl 6681
law 6714
subst 6683 6512 6628 6713 6715
+ 1 6515
= 6516 6717
= 6514 1
* 6193 17
* 6264 112
= 6721 1
+ 6537 3977
+ 6540 5019
= 6724 1
+ 17 3977
+ 112 5019
= 6727 113
refl 6726
law 6729
subst 6728 3977 3964 5024 6730
= 6724 6568
refl 6723
law 6733
subst 6732 6537 17 6590 6734
subst 6725 6726 6627 6731 6735
* 6264 1
+ 55 3927
= 6737 6738
spec 6601 590 6602
spec 6739 17 6740
subst 6722 6723 6627 6736 6741
= 6514 3979
refl 6511
law 6744
subst 6743 848 6193 6301 6745
subst 6719 6720 6627 6742 6746
refl 6513
law 6748
subst 6718 6511 6627 6747 6749
subst 6525 6681 6629 6716 6750
subst 6525 6629 6528 6680 6751
subst 6525 6528 6529 6626 6752
subst 6518 6169 597 6524 6753
* 1005 1
+ 6755 6508
= 6756 6516
= 1 6504
+ 590 638
= 6759 597
imp 2476 1011
imp 2519 3688
imp 6762 89
imp 6763 89
imp 2484 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 2482 6778
imp 6779 89
imp 6761 6780
imp 6781 89
+ 597 848
= 6783 765
* 70 446
= 6785 112
imp 5492 6786
imp 1614 6787
imp 4046 6788
imp 6784 6789
imp 4114 6790
+ 765 1005
= 6792 798
= 2042 127
imp 5620 6794
imp 2135 6795
imp 4243 6796
imp 6793 6797
imp 4217 6798
all 6799
+ 798 941
= 6801 933
imp 5756 2137
imp 1093 6803
imp 1056 6804
imp 6802 6805
imp 4353 6806
all 6807
all 6808
imp 1002 1095
imp 2543 6810
imp 2519 6811
imp 2484 6812
imp 4514 6813
all 6814
all 6815
all 6816
imp 4528 1011
imp 4597 1099
imp 6819 89
imp 6820 89
imp 4573 6821
imp 6822 89
imp 6823 89
imp 4537 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 4535 6838
imp 6839 89
imp 6818 6840
imp 6841 89
imp 4084 1261
imp 2750 6843
imp 4060 6844
imp 6842 6845
all 6846
all 6847
all 6848
all 6849
= 4636 590
imp 6851 89
all 6852
imp 6853 89
imp 6854 1011
= 1013 1057
imp 6856 89
all 6857
imp 6858 89
= 1018 2716
imp 4684 1102
imp 6861 89
imp 6862 89
imp 6860 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 6859 6877
imp 6878 89
imp 6855 6879
imp 6880 89
= 894 1028
imp 4163 1262
imp 6882 6883
imp 6881 6884
all 6885
all 6886
all 6887
all 6888
all 6889
spec 1271 597 1943
spec 6890 590 6891
spec 6850 127 6892
spec 6817 638 6893
spec 6809 17 6894
spec 6800 5 6895
spec 6791 5342 6896
mp 6782 6897 1943
= 6783 1
subst 6520 6169 6178 6305 6303
= 6783 2478
refl 6759
law 6902
subst 6901 638 6310 6359 6903
subst 6899 6314 6178 6329 6904
subst 6899 6178 6169 6900 6905
subst 6899 6169 597 1943 6906
mp 6760 6898 6907
mp 1614 6908 1943
mp 1638 6909 1943
mp 5383 6910 6491
refl 6497
law 6912
subst 6758 6497 17 6911 6913
* 848 1
+ 6514 6915
= 6916 6516
= 1 6507
= 6169 597
imp 2571 2079
imp 2602 2141
imp 6921 89
imp 6922 89
imp 2519 6923
imp 6924 89
imp 6925 89
imp 2578 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 2576 6940
imp 6941 89
imp 6920 6942
imp 6943 89
= 2705 941
imp 6945 89
all 6946
imp 6947 89
imp 6948 1011
= 2472 798
imp 6950 89
all 6951
imp 6952 89
= 5506 1065
imp 5531 1099
imp 6955 89
imp 6956 89
imp 2750 6957
imp 6958 89
imp 6959 89
imp 6954 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
all 6972
imp 6973 89
imp 6953 6974
imp 6975 89
imp 6949 6976
imp 6977 89
= 6171 765
* 5493 127
= 6980 112
imp 4403 6981
imp 5437 6982
imp 4046 6983
imp 6979 6984
imp 6978 6985
= 4115 905
imp 6987 89
all 6988
imp 6989 89
imp 6990 4052
= 2705 933
imp 6992 89
all 6993
imp 6994 89
= 5633 1028
imp 5693 4090
imp 6997 89
imp 6998 89
imp 4163 6999
imp 7000 89
imp 7001 89
imp 6996 7002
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
imp 6995 7016
imp 7017 89
imp 6991 7018
imp 7019 89
+ 941 597
= 7021 798
= 1357 127
imp 3868 7023
imp 2200 7024
imp 4243 7025
imp 7022 7026
imp 7020 7027
all 7028
= 4251 1329
imp 7030 89
all 7031
imp 7032 89
imp 7033 4120
= 4115 896
imp 7035 89
all 7036
imp 7037 89
= 5768 1057
imp 5828 4193
imp 7040 89
imp 7041 89
imp 4299 7042
imp 7043 89
imp 7044 89
imp 7039 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
imp 7038 7059
imp 7060 89
imp 7034 7061
imp 7062 89
+ 905 765
= 7064 933
imp 6396 2043
imp 2369 7066
imp 1056 7067
imp 7065 7068
imp 7063 7069
all 7070
all 7071
= 4411 1294
imp 7073 89
all 7074
imp 7075 89
imp 7076 4256
= 4251 1065
imp 7078 89
all 7079
imp 7080 89
= 5878 1020
imp 5938 4329
imp 7083 89
imp 7084 89
imp 4460 7085
imp 7086 89
imp 7087 89
imp 7082 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 7081 7102
imp 7103 89
imp 7077 7104
imp 7105 89
imp 1002 2137
imp 2602 7107
imp 2519 7108
imp 2578 7109
imp 7106 7110
all 7111
all 7112
all 7113
= 4524 1066
imp 7115 89
all 7116
imp 7117 89
imp 7118 1011
= 4411 1028
imp 7120 89
all 7121
imp 7122 89
= 5988 2485
imp 4573 6051
imp 7125 89
imp 7126 89
imp 7124 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7123 7141
imp 7142 89
imp 7119 7143
imp 7144 89
imp 5531 1261
imp 2750 7146
imp 6954 7147
imp 7145 7148
all 7149
all 7150
all 7151
all 7152
spec 6890 848 6891
spec 7153 112 7154
spec 7114 446 7155
spec 7072 17 7156
spec 7029 976 7157
spec 6986 1 7158
mp 6944 7159 1943
mp 6919 7160 1943
mp 1614 7161 1943
mp 5410 7162 6459
mp 3816 7163 1943
refl 6500
law 7165
subst 6918 6500 17 7164 7166
subst 6917 17 6500 7167 6749
subst 6757 17 6497 6914 7168
subst 6510 6513 5345 6754 7169
* 5 112
* 1 7171
* 112 446
* 5 7173
* 1 7174
* 446 590
* 112 7176
* 5 7177
* 1 7178
* 5 6561
* 1 7180
* 5 127
* 1 7182
* 127 446
* 5 7184
* 1 7185
* 127 7176
* 5 7187
* 1 7188
* 127 590
* 5 7190
* 1 7191
+ 7189 7192
+ 7186 7193
+ 7183 7194
+ 7181 7195
+ 7179 7196
+ 7175 7197
+ 7172 7198
= 1 6509
+ 7179 7181
+ 7175 7201
+ 7172 7202
+ 7195 7203
* 17 7176
* 5 7205
* 590 597
* 446 7207
* 17 7208
* 5 7209
* 446 597
* 17 7211
* 5 7212
+ 7210 7213
+ 7206 7214
+ 3941 7215
* 17 127
* 5 7217
* 17 7190
* 5 7219
* 127 7207
* 17 7221
* 5 7222
* 127 597
* 17 7224
* 5 7225
+ 7223 7226
+ 7220 7227
+ 7218 7228
+ 7216 7229
= 7230 1
+ 7181 7194
+ 7179 7232
+ 7175 7233
+ 7172 7234
+ 7183 7235
+ 7226 7215
+ 7223 7237
+ 7220 7238
+ 7218 7239
+ 3941 7240
= 7241 1
+ 7183 7234
+ 7172 7243
+ 3941 7239
+ 7218 7245
+ 7218 1
= 7246 7247
= 7245 1
+ 7183 7233
+ 7175 7250
+ 3941 7238
+ 7220 7252
+ 7220 1
= 7253 7254
= 7252 1
+ 7183 7232
+ 7179 7257
+ 3941 7237
+ 7223 7259
+ 7223 1
= 7260 7261
+ 7226 1
+ 3941 7263
+ 3941 1
+ 7226 7265
= 7264 7266
* 17 6561
+ 7268 8
+ 7268 1
+ 5 7270
= 7269 7271
all 7272
spec 34 7183 1943
spec 7273 7181 7274
spec 7267 7194 7275
refl 7258
law 7277
subst 7262 7257 7196 7276 7278
+ 3941 7261
+ 7223 7265
= 7280 7281
spec 7273 7179 7274
spec 7282 7232 7283
subst 7256 7258 7197 7279 7284
refl 7251
law 7286
subst 7255 7250 7197 7285 7287
+ 3941 7254
+ 7220 7265
= 7289 7290
spec 7273 7175 7274
spec 7291 7233 7292
subst 7249 7251 7198 7288 7293
refl 7244
law 7295
subst 7248 7243 7198 7294 7296
+ 3941 7247
+ 7218 7265
= 7298 7299
spec 7273 7172 7274
spec 7300 7234 7301
subst 7242 7244 7199 7297 7302
+ 7194 7203
+ 7183 7304
+ 7215 7229
+ 3941 7306
= 7307 7265
= 7306 1
+ 7181 7193
+ 7179 7310
+ 7175 7311
+ 7172 7312
+ 7186 7313
+ 7226 7214
+ 7223 7315
+ 7220 7316
+ 7218 7317
+ 7206 7318
= 7319 1
+ 7186 7312
+ 7172 7321
+ 7206 7317
+ 7218 7323
= 7324 7247
= 7323 1
+ 7186 7311
+ 7175 7327
+ 7206 7316
+ 7220 7329
= 7330 7254
= 7329 1
+ 7186 7310
+ 7179 7333
+ 7206 7315
+ 7223 7335
= 7336 7261
+ 7206 7263
+ 7206 1
+ 7226 7339
= 7338 7340
* 112 7207
* 17 7342
+ 7343 8
+ 7343 1
+ 5 7345
= 7344 7346
all 7347
spec 34 7186 1943
spec 7348 7181 7349
spec 7341 7193 7350
refl 7334
law 7352
subst 7337 7333 7232 7351 7353
+ 7206 7261
+ 7223 7339
= 7355 7356
spec 7348 7179 7349
spec 7357 7310 7358
subst 7332 7334 7233 7354 7359
refl 7328
law 7361
subst 7331 7327 7233 7360 7362
+ 7206 7254
+ 7220 7339
= 7364 7365
spec 7348 7175 7349
spec 7366 7311 7367
subst 7326 7328 7234 7363 7368
refl 7322
law 7370
subst 7325 7321 7234 7369 7371
+ 7206 7247
+ 7218 7339
= 7373 7374
spec 7348 7172 7349
spec 7375 7312 7376
subst 7320 7322 7235 7372 7377
+ 7193 7203
+ 7186 7379
+ 7214 7229
+ 7206 7381
= 7382 7339
= 7381 1
+ 7181 7192
+ 7179 7385
+ 7175 7386
+ 7172 7387
+ 7189 7388
+ 7226 7213
+ 7223 7390
+ 7220 7391
+ 7218 7392
+ 7210 7393
= 7394 1
+ 7189 7387
+ 7172 7396
+ 7210 7392
+ 7218 7398
= 7399 7247
= 7398 1
+ 7189 7386
+ 7175 7402
+ 7210 7391
+ 7220 7404
= 7405 7254
= 7404 1
+ 7189 7385
+ 7179 7408
+ 7210 7390
+ 7223 7410
= 7411 7261
+ 7210 7263
+ 7210 1
+ 7226 7414
= 7413 7415
* 597 765
* 590 7417
* 112 7418
* 17 7419
+ 7420 8
+ 7420 1
+ 5 7422
= 7421 7423
all 7424
spec 34 7189 1943
spec 7425 7181 7426
spec 7416 7192 7427
refl 7409
law 7429
subst 7412 7408 7310 7428 7430
+ 7210 7261
+ 7223 7414
= 7432 7433
spec 7425 7179 7426
spec 7434 7385 7435
subst 7407 7409 7311 7431 7436
refl 7403
law 7438
subst 7406 7402 7311 7437 7439
+ 7210 7254
+ 7220 7414
= 7441 7442
spec 7425 7175 7426
spec 7443 7386 7444
subst 7401 7403 7312 7440 7445
refl 7397
law 7447
subst 7400 7396 7312 7446 7448
+ 7210 7247
+ 7218 7414
= 7450 7451
spec 7425 7172 7426
spec 7452 7387 7453
subst 7395 7397 7313 7449 7454
+ 7192 7203
+ 7189 7456
+ 7213 7229
+ 7210 7458
= 7459 7414
= 7458 1
+ 7192 7202
+ 7172 7462
+ 7213 7228
+ 7218 7464
= 7465 7247
= 7464 1
+ 7192 7201
+ 7175 7468
+ 7213 7227
+ 7220 7470
= 7471 7254
= 7470 1
+ 7192 7181
+ 7179 7474
+ 7213 7226
+ 7223 7476
= 7477 7261
+ 7213 1
+ 1 7213
= 7479 7480
spec 15 7192 1943
spec 7481 7181 7482
refl 7475
law 7484
subst 7478 7474 7385 7483 7485
+ 7213 7261
+ 7223 7479
= 7487 7488
* 590 765
* 112 7490
* 17 7491
+ 7492 8
+ 7492 1
+ 5 7494
= 7493 7495
all 7496
spec 34 7192 1943
spec 7497 7179 7498
spec 7489 7181 7499
subst 7473 7475 7386 7486 7500
refl 7469
law 7502
subst 7472 7468 7386 7501 7503
+ 7213 7254
+ 7220 7479
= 7505 7506
spec 7497 7175 7498
spec 7507 7201 7508
subst 7467 7469 7387 7504 7509
refl 7463
law 7511
subst 7466 7462 7387 7510 7512
+ 7213 7247
+ 7218 7479
= 7514 7515
spec 7497 7172 7498
spec 7516 7202 7517
subst 7461 7463 7388 7513 7518
refl 7457
law 7520
subst 7460 7456 7388 7519 7521
+ 7214 1
+ 7210 7479
= 7523 7524
+ 7420 5
+ 7526 1
= 7527 7421
all 7528
spec 23 7189 1943
spec 7529 7192 7530
spec 7525 7203 7531
subst 7384 7457 7389 7522 7532
subst 7384 7389 7313 7455 7533
refl 7380
law 7535
subst 7383 7379 7313 7534 7536
+ 7215 1
+ 7206 7523
= 7538 7539
+ 7343 5
+ 7541 1
= 7542 7344
all 7543
spec 23 7186 1943
spec 7544 7193 7545
spec 7540 7203 7546
subst 7309 7380 7314 7537 7547
subst 7309 7314 7235 7378 7548
refl 7305
law 7550
subst 7308 7304 7235 7549 7551
+ 7216 1
+ 3941 7538
= 7553 7554
+ 7268 5
+ 7556 1
= 7557 7269
all 7558
spec 23 7183 1943
spec 7559 7194 7560
spec 7555 7203 7561
subst 7231 7305 7236 7552 7562
subst 7231 7236 7199 7303 7563
+ 7195 6501
+ 7216 6508
= 7566 7553
= 6508 1
+ 7172 7181
* 6310 7569
+ 7218 7226
* 6193 7571
= 7572 1
+ 7175 7179
+ 7569 7574
+ 7220 7223
+ 7571 7576
= 7577 1
+ 7181 7574
+ 7172 7579
+ 7226 7576
+ 7218 7581
= 7582 7247
= 7581 1
+ 7181 7179
+ 7175 7585
+ 7226 7223
+ 7220 7587
= 7588 7254
+ 1 7226
= 7263 7590
spec 15 7181 1943
spec 7591 7179 7592
refl 7586
law 7594
subst 7589 7585 7201 7593 7595
+ 7226 7254
+ 7220 7263
= 7597 7598
* 446 765
* 112 7600
* 17 7601
+ 7602 8
+ 7602 1
+ 5 7604
= 7603 7605
all 7606
spec 34 7181 1943
spec 7607 7175 7608
spec 7599 7179 7609
subst 7584 7586 7202 7596 7610
refl 7580
law 7612
subst 7583 7579 7202 7611 7613
+ 7571 1
+ 7218 7263
= 7615 7616
* 17 7173
+ 7618 5
+ 7619 1
+ 7618 8
= 7620 7621
all 7622
spec 23 7172 1943
spec 7623 7181 7624
spec 7617 7574 7625
subst 7578 7580 7203 7614 7626
* 51 7569
* 446 7569
+ 7628 7629
* 51 7571
* 590 7571
+ 7631 7632
= 7633 1
+ 7569 7629
+ 7571 7632
= 7636 7615
= 7632 1
* 446 7172
* 446 7181
+ 7639 7640
* 590 7218
* 590 7226
+ 7642 7643
= 7644 1
+ 7175 7640
+ 7220 7643
= 7647 7254
= 7643 1
* 446 7180
* 1 7650
* 590 7225
* 5 7652
= 7653 59
= 7652 1
* 446 6561
* 5 7656
* 590 7224
* 17 7658
= 7659 70
= 7658 1
* 7173 590
* 7190 1
* 127 3928
= 7663 7664
* 3975 1
* 446 59
= 7666 7667
all 7668
spec 86 112 1943
spec 7669 446 7670
spec 7665 590 7671
* 446 112
* 7673 590
* 590 127
* 7675 597
= 7676 5008
spec 3956 112 3957
refl 7674
law 7679
subst 7677 7673 7173 7678 7680
= 1 7676
* 7675 1
* 127 1
* 590 7684
= 7683 7685
spec 3993 112 3994
spec 7686 590 7687
subst 7682 7674 7656 7688 7680
subst 7661 7674 7662 7681 7689
subst 7661 7662 7177 7672 7690
refl 7657
law 7692
subst 7660 7656 7177 7691 7693
* 3962 6561
spec 3967 6561 3973
* 3975 6561
* 3977 7224
* 1 7224
= 7698 7699
refl 7697
law 7701
subst 7700 3975 3962 3981 7702
= 1 7698
spec 3988 6561 3995
subst 7704 7697 7650 7705 7702
subst 7655 7697 7695 7703 7706
subst 7655 7695 7657 7696 7707
subst 7655 7657 7178 7694 7708
refl 7651
law 7710
subst 7654 7650 7178 7709 7711
* 1 446
* 7713 7180
* 5028 1
* 5 3928
= 7715 7716
spec 86 1 1943
spec 85 446 7718
spec 7717 7180 7719
* 446 1
* 7721 7180
* 5036 7225
* 1 7225
= 7723 7724
spec 3956 1 3957
refl 7722
law 7727
subst 7725 7721 7713 7726 7728
= 1 7723
* 5036 1
* 590 59
= 7731 7732
spec 3993 1 3994
spec 7733 7180 7734
subst 7730 7722 7640 7735 7728
subst 7649 7722 7714 7729 7736
subst 7649 7714 7651 7720 7737
subst 7649 7651 7179 7712 7738
refl 7646
law 7740
subst 7648 7640 7179 7739 7741
+ 1 7643
= 7644 7743
= 7642 1
* 446 7171
* 1 7746
* 590 7217
* 5 7748
= 7749 59
= 7748 1
* 5 7673
* 17 7675
= 7753 70
refl 7752
law 7755
subst 7754 7673 7173 7678 7756
* 3962 112
spec 3967 112 3973
* 3975 112
* 3977 127
* 1 127
= 7761 7762
refl 7760
law 7764
subst 7763 3975 3962 3981 7765
= 1 7761
spec 3988 112 3995
subst 7767 7760 7746 7768 7765
subst 7751 7760 7758 7766 7769
subst 7751 7758 7752 7759 7770
subst 7751 7752 7174 7757 7771
refl 7747
law 7773
subst 7750 7746 7174 7772 7774
* 7713 7171
spec 7717 7171 7719
* 7721 7171
* 5036 7217
* 1 7217
= 7779 7780
refl 7778
law 7782
subst 7781 7721 7713 7726 7783
= 1 7779
spec 7733 7171 7734
subst 7785 7778 7639 7786 7783
subst 7745 7778 7776 7784 7787
subst 7745 7776 7747 7777 7788
subst 7745 7747 7175 7775 7789
refl 7641
law 7791
subst 7744 7639 7175 7790 7792
subst 7645 7646 7574 7742 7793
* 590 7247
+ 7642 3928
= 7795 7796
* 597 8
+ 3989 3927
= 7798 7799
all 7800
spec 74 446 1943
spec 7801 7172 7802
spec 7797 7181 7803
subst 7638 7641 7574 7794 7804
refl 7635
law 7806
subst 7637 7629 7574 7805 7807
+ 1 7632
= 7633 7809
= 7631 1
* 51 7172
* 51 7181
+ 7812 7813
* 51 7218
* 51 7226
+ 7815 7816
= 7817 1
+ 7172 7813
+ 7218 7816
= 7820 7247
spec 56 7181 1943
refl 7819
law 7823
subst 7821 7813 7181 7822 7824
+ 1 7816
= 7817 7826
spec 56 7172 1943
refl 7814
law 7829
subst 7827 7812 7172 7828 7830
subst 7818 7819 7569 7825 7831
* 51 7247
+ 7815 55
= 7833 7834
* 51 8
+ 244 55
= 7836 7837
all 7838
spec 74 51 1943
spec 7839 7172 7840
spec 7835 7181 7841
subst 7811 7814 7569 7832 7842
refl 7630
law 7844
subst 7810 7628 7569 7843 7845
subst 7634 7635 7575 7808 7846
spec 6705 7569 6706
subst 7573 7630 7575 7847 7848
subst 7573 7575 7203 7627 7849
* 6310 6500
* 6193 6507
= 7852 6703
= 6507 1
* 1 5028
+ 64 7855
* 7856 112
* 5 5030
+ 3945 7858
* 7859 127
= 7860 1
* 64 112
* 7855 112
+ 7862 7863
* 3945 127
* 7858 127
+ 7865 7866
= 7867 1
+ 7172 7863
+ 7218 7866
= 7870 7247
= 7866 1
* 5028 112
* 1 7873
* 5030 127
* 5 7875
= 7876 59
= 7875 1
* 5 3952
* 597 127
* 17 7880
= 7881 70
spec 5022 112 5023
refl 7879
law 7884
subst 7882 3952 6561 7883 7885
spec 5033 112 5034
subst 7878 7879 7180 7886 7887
refl 7874
law 7889
subst 7877 7873 7180 7888 7890
* 7858 1
* 5 5031
= 7892 7893
spec 85 5028 7718
spec 7894 112 7895
subst 7872 7874 7181 7891 7896
refl 7869
law 7898
subst 7871 7863 7181 7897 7899
+ 1 7866
= 7867 7901
* 3945 1
* 5 70
= 7903 7904
spec 85 5 7718
spec 7905 112 7906
refl 7864
law 7908
subst 7902 7862 7172 7907 7909
subst 7868 7869 7569 7900 7910
* 7859 1
+ 7903 7892
= 7912 7913
+ 3947 5
* 7915 1
+ 4011 59
= 7916 7917
all 7918
spec 80 64 1943
spec 7919 7855 7920
spec 7914 112 7921
subst 7861 7864 7569 7911 7922
= 6507 7762
= 6506 1
+ 5 5028
* 7926 1
+ 17 5030
* 7928 5
= 7929 1
+ 59 7715
* 5030 5
+ 69 7932
= 7933 1
+ 64 7715
+ 3945 7932
+ 3945 1
= 7936 7937
= 7932 1
* 5 3955
* 5 597
* 17 7941
= 7942 1
* 64 590
spec 7905 590 7906
* 69 597
= 7946 5008
* 1 17
= 70 7948
spec 66 5 1943
spec 7949 1 7950
refl 2042
law 7952
subst 7947 59 64 7951 7953
= 1 7946
spec 3971 1 3972
spec 84 590 7956
subst 7955 2042 7940 7957 7953
subst 7943 2042 7944 7954 7958
subst 7943 7944 7855 7945 7959
* 17 3989
= 7961 70
spec 5022 1 5023
refl 7716
law 7964
subst 7962 3928 3955 7963 7965
spec 5033 1 5034
subst 7939 7716 7940 7966 7967
subst 7939 7940 7855 7960 7968
refl 7935
law 7970
subst 7938 7715 7855 7969 7971
+ 1 7932
= 7933 7973
refl 7931
law 7975
subst 7974 59 64 7951 7976
subst 7934 7935 7856 7972 7977
* 7928 1
+ 70 5031
= 7979 7980
* 135 1
+ 335 59
= 7982 7983
all 7984
spec 80 5 1943
spec 7985 5028 7986
spec 7981 1 7987
subst 7930 7931 7856 7978 7988
= 6506 64
= 5345 1
* 6193 5
* 6264 17
= 7993 1
+ 244 5036
+ 6537 5038
= 7996 1
+ 5 5036
+ 17 5038
= 7999 25
refl 7998
law 8001
subst 8000 5036 5028 5041 8002
+ 1 5038
= 7996 8004
spec 56 5 1943
refl 7995
law 8007
subst 8005 244 5 8006 8008
subst 7997 7998 7926 8003 8009
spec 6739 5 6740
subst 7994 7995 7926 8010 8011
= 5345 7948
refl 976
law 8014
subst 8013 848 6193 6301 8015
subst 7991 7992 7926 8012 8016
refl 6499
law 8018
subst 7990 976 7926 8017 8019
subst 7925 7927 7856 7989 8020
subst 7924 6499 7856 8021 7166
subst 7854 7857 7569 7923 8022
refl 7851
law 8024
subst 7853 6500 7569 8023 8025
* 1 6507
= 6508 8027
refl 6501
law 8029
subst 8028 638 6310 6359 8030
subst 7568 7851 7570 8026 8031
subst 7568 7570 7203 7850 8032
refl 7565
law 8034
subst 7567 6501 7203 8033 8035
+ 1 6508
= 6509 8037
= 6505 1
+ 7183 7186
* 6193 8040
+ 3941 7206
* 6264 8042
= 8043 1
+ 8040 7193
+ 8042 1
+ 3941 7339
= 8046 8047
spec 7559 7186 7560
spec 8048 7193 8049
* 51 8040
* 590 8040
+ 8051 8052
* 51 8042
* 597 8042
+ 8054 8055
= 8056 1
+ 8040 8052
+ 8042 8055
= 8059 8046
= 8055 1
+ 7192 7189
spec 7481 7189 7482
* 590 7183
* 590 7186
+ 8064 8065
* 597 3941
* 597 7206
+ 8067 8068
= 8069 1
+ 7192 8065
+ 7213 8068
= 8072 7479
= 8068 1
* 590 7185
* 1 8075
* 597 7205
* 5 8077
= 8078 59
= 8077 1
* 590 7184
* 5 8081
* 597 7176
* 17 8083
= 8084 70
= 8083 1
* 590 446
* 127 8087
* 597 590
* 446 8089
= 8090 7721
spec 5022 446 5023
refl 8088
law 8093
subst 8091 8087 7176 8092 8094
* 7190 446
* 7211 1
* 446 3927
= 8097 8098
all 7733
spec 86 127 1943
spec 8100 590 8101
spec 8099 446 8102
* 7675 446
* 597 446
* 8105 590
= 8106 3955
spec 5022 127 5023
refl 8104
law 8109
subst 8107 7675 7190 8108 8110
= 1 8106
* 8105 1
* 597 7721
= 8113 8114
spec 5053 127 5054
spec 8115 446 8116
subst 8112 8104 8081 8117 8110
subst 8086 8104 8096 8111 8118
subst 8086 8096 8088 8103 8119
subst 8086 8088 7187 8095 8120
refl 8082
law 8122
subst 8085 8081 7187 8121 8123
* 5028 7184
spec 5033 7184 5034
* 5036 7184
* 5038 7176
* 1 7176
= 8128 8129
refl 8127
law 8131
subst 8130 5036 5028 5041 8132
= 1 8128
spec 5048 7184 5055
subst 8134 8127 8075 8135 8132
subst 8080 8127 8125 8133 8136
subst 8080 8125 8082 8126 8137
subst 8080 8082 7188 8124 8138
refl 8076
law 8140
subst 8079 8075 7188 8139 8141
* 3955 7185
* 7941 1
* 5 3927
= 8144 8145
spec 85 590 7718
spec 8146 7185 8147
* 3928 7185
* 3989 7205
* 1 7205
= 8150 8151
refl 8149
law 8153
subst 8152 3928 3955 7963 8154
= 1 8150
spec 5053 1 5054
spec 3992 7185 8157
subst 8156 8149 8065 8158 8154
subst 8074 8149 8143 8155 8159
subst 8074 8143 8076 8148 8160
subst 8074 8076 7189 8142 8161
refl 8071
law 8163
subst 8073 8065 7189 8162 8164
+ 1 8068
= 8069 8166
= 8067 1
* 590 7182
* 1 8169
* 597 3940
* 5 8171
= 8172 59
= 8171 1
* 5 7675
* 17 8105
= 8176 70
refl 8175
law 8178
subst 8177 7675 7190 8108 8179
* 5028 127
spec 5033 127 5034
* 5036 127
* 5038 446
= 8184 7713
refl 8183
law 8186
subst 8185 5036 5028 5041 8187
= 1 8184
spec 5048 127 5055
subst 8189 8183 8169 8190 8187
subst 8174 8183 8181 8188 8191
subst 8174 8181 8175 8182 8192
subst 8174 8175 7191 8180 8193
refl 8170
law 8195
subst 8173 8169 7191 8194 8196
* 3955 7182
spec 8146 7182 8147
* 3928 7182
* 3989 3940
* 1 3940
= 8201 8202
refl 8200
law 8204
subst 8203 3928 3955 7963 8205
= 1 8201
spec 3992 7182 8157
subst 8207 8200 8064 8208 8205
subst 8168 8200 8198 8206 8209
subst 8168 8198 8170 8199 8210
subst 8168 8170 7192 8197 8211
refl 8066
law 8213
subst 8167 8064 7192 8212 8214
subst 8070 8071 8062 8165 8215
* 597 7265
+ 8067 3927
= 8217 8218
* 765 8
* 765 1
+ 5049 8221
= 8220 8222
all 8223
spec 74 590 1943
spec 8224 7183 8225
spec 8219 7186 8226
subst 8061 8066 8062 8216 8227
subst 8061 8062 7193 8063 8228
refl 8058
law 8230
subst 8060 8052 7193 8229 8231
+ 1 8055
= 8056 8233
= 8054 1
* 51 7183
* 51 7186
+ 8236 8237
* 51 3941
* 51 7206
+ 8239 8240
= 8241 1
+ 7183 8237
+ 3941 8240
= 8244 7265
spec 56 7186 1943
refl 8243
law 8247
subst 8245 8237 7186 8246 8248
+ 1 8240
= 8241 8250
spec 56 7183 1943
refl 8238
law 8253
subst 8251 8236 7183 8252 8254
subst 8242 8243 8040 8249 8255
* 51 7265
+ 8239 55
= 8257 8258
spec 7839 7183 7840
spec 8259 7186 8260
subst 8235 8238 8040 8256 8261
refl 8053
law 8263
subst 8234 8051 8040 8262 8264
subst 8057 8058 8045 8232 8265
spec 6739 8040 6740
subst 8044 8053 8045 8266 8267
subst 8044 8045 7195 8050 8268
* 6193 6497
* 6264 6504
= 8271 6737
= 6504 1
* 1 3962
+ 64 8274
* 8275 127
+ 3945 5004
* 8277 446
= 8278 1
* 64 127
* 8274 127
+ 8280 8281
* 5004 446
+ 4010 8283
= 8284 1
+ 7183 8281
+ 3941 8283
= 8287 7265
= 8283 1
* 3962 127
* 1 8290
* 3964 446
* 5 8292
= 8293 59
= 8292 1
* 446 127
* 5 8296
* 17 8087
= 8298 70
spec 3956 127 3957
refl 8297
law 8301
subst 8299 8296 7184 8300 8302
spec 3967 127 3973
subst 8295 8297 7185 8303 8304
refl 8291
law 8306
subst 8294 8290 7185 8305 8307
* 5004 1
* 5 3965
= 8309 8310
spec 85 3962 7718
spec 8311 127 8312
subst 8289 8291 7186 8308 8313
refl 8286
law 8315
subst 8288 8281 7186 8314 8316
+ 1 8283
= 8284 8318
spec 7905 127 7906
refl 8282
law 8321
subst 8319 8280 7183 8320 8322
subst 8285 8286 8040 8317 8323
* 8277 1
+ 7903 8309
= 8325 8326
spec 7919 8274 7920
spec 8327 127 8328
subst 8279 8282 8040 8324 8329
= 6504 7713
= 6503 1
+ 1 7713
* 5 8333
* 17 7926
= 8335 1
* 5 7713
+ 59 8337
* 17 5028
+ 69 8339
= 8340 1
+ 64 8337
+ 3945 8339
= 8343 7937
= 8339 1
* 64 446
spec 7905 446 7906
= 3932 3955
refl 1357
law 8349
subst 8348 59 64 7951 8350
= 1 3932
spec 84 446 7956
subst 8352 1357 8337 8353 8350
subst 8345 1357 8346 8351 8354
subst 8345 8346 8274 8347 8355
refl 8342
law 8357
subst 8344 8337 8274 8356 8358
+ 1 8339
= 8340 8360
refl 8338
law 8362
subst 8361 59 64 7951 8363
subst 8341 8342 8275 8359 8364
* 112 8
+ 148 335
= 8366 8367
all 8368
spec 74 5 1943
spec 8369 1 8370
spec 72 7713 8371
subst 8336 8338 8275 8365 8372
= 6503 70
= 976 1
* 6310 1
= 7992 1
+ 55 7721
= 7995 1
+ 1 7721
= 7998 8
refl 8380
law 8382
subst 8381 7721 7713 7726 8383
+ 1 5036
= 7995 8385
spec 56 1 1943
refl 8378
law 8388
subst 8386 55 1 8387 8389
subst 8379 8380 8333 8384 8390
spec 6705 1 6706
subst 8377 8378 8333 8391 8392
= 976 64
refl 5342
law 8395
subst 8394 638 6310 6359 8396
subst 8375 8376 8333 8393 8397
refl 6496
law 8399
subst 8374 5342 8333 8398 8400
subst 8332 8334 8275 8373 8401
subst 8331 6496 8275 8402 6913
subst 8273 8276 8040 8330 8403
refl 8270
law 8405
subst 8272 6497 8040 8404 8406
* 1 6504
= 6505 8408
refl 6498
law 8410
subst 8409 848 6193 6301 8411
subst 8039 8270 8041 8407 8412
subst 8039 8041 7195 8269 8413
refl 6502
law 8415
subst 8038 6498 7195 8414 8416
subst 6510 7565 7204 8036 8417
subst 6510 7204 7199 7564 8418
subst 7200 6502 7199 8419 8416
* 5 7176
* 1 8421
+ 8422 7855
+ 8274 8423
+ 64 8424
+ 112 127
* 8425 8426
* 17 7207
* 5 8428
+ 8429 7858
+ 5004 8430
+ 3945 8431
+ 127 446
* 8432 8433
= 8434 1
+ 7172 7183
+ 8436 7234
+ 7218 3941
+ 8438 7239
= 8439 1
+ 8438 1
= 8441 7299
spec 7623 7183 7624
spec 8442 7234 8443
subst 8440 7244 7199 7297 8444
* 64 8426
* 8424 8426
+ 8446 8447
* 3945 8433
* 8431 8433
+ 8449 8450
= 8451 1
+ 8436 8447
+ 8438 8450
= 8454 8441
= 8450 1
+ 7175 7186
+ 8457 7311
+ 7220 7206
+ 8459 7316
= 8460 1
+ 8459 1
= 8462 7365
* 112 7211
* 17 8464
+ 8465 5
+ 8466 1
+ 8465 8
= 8467 8468
all 8469
spec 23 7175 1943
spec 8470 7186 8471
spec 8463 7311 8472
subst 8461 7328 7234 7363 8473
* 8274 8426
* 8423 8426
+ 8475 8476
* 5004 8433
* 8430 8433
+ 8478 8479
= 8480 1
+ 8457 8476
+ 8459 8479
= 8483 8462
= 8479 1
+ 7179 7189
+ 8486 7385
+ 7223 7210
+ 8488 7390
= 8489 1
+ 8488 1
= 8491 7433
* 446 7417
* 112 8493
* 17 8494
+ 8495 5
+ 8496 1
+ 8495 8
= 8497 8498
all 8499
spec 23 7179 1943
spec 8500 7189 8501
spec 8492 7385 8502
subst 8490 7409 7311 7431 8503
* 8422 8426
* 7855 8426
+ 8505 8506
* 8429 8433
* 7858 8433
+ 8508 8509
= 8510 1
+ 8486 8506
+ 8488 8509
= 8513 8491
= 8509 1
* 7855 127
+ 7863 8516
* 7858 446
+ 7866 8518
= 8519 1
+ 7181 8516
+ 7226 8518
= 8522 7263
= 8518 1
* 1 8181
* 5030 446
* 5 8526
= 8527 59
= 8526 1
subst 8529 8175 7191 8180 8182
refl 8525
law 8531
subst 8528 8181 7191 8530 8532
spec 7894 127 7895
subst 8524 8525 7192 8533 8534
refl 8521
law 8536
subst 8523 8516 7192 8535 8537
+ 1 8518
= 8519 8539
refl 8517
law 8541
subst 8540 7863 7181 7897 8542
subst 8520 8521 7385 8538 8543
* 7858 128
+ 7866 7892
= 8545 8546
* 112 765
* 17 8548
* 8549 8
* 8549 5
* 8549 1
+ 8551 8552
= 8550 8553
all 8554
spec 74 7855 1943
spec 8555 112 8556
spec 8547 127 8557
subst 8515 8517 7385 8544 8558
refl 8512
law 8560
subst 8514 8506 7385 8559 8561
+ 1 8509
= 8510 8563
= 8508 1
* 8422 112
* 8422 127
+ 8566 8567
* 8429 127
* 8429 446
+ 8569 8570
= 8571 1
+ 7179 8567
+ 7223 8570
= 8574 7261
= 8570 1
* 8421 127
* 1 8577
* 8428 446
* 5 8579
= 8580 59
= 8579 1
* 7176 127
* 5 8583
* 7207 446
* 17 8585
= 8586 70
= 8585 1
* 446 7190
* 590 7211
= 8590 1
* 7184 590
* 7176 1
* 446 3928
= 8593 8594
spec 8100 446 8101
spec 8595 590 8596
* 8296 590
* 8087 597
= 8599 5008
refl 8598
law 8601
subst 8600 8296 7184 8300 8602
= 1 8599
* 8087 1
* 590 7721
= 8605 8606
spec 3993 127 3994
spec 8607 590 8608
subst 8604 8598 8589 8609 8602
subst 8591 8598 8592 8603 8610
subst 8591 8592 7187 8597 8611
* 446 7675
* 590 8105
= 8614 3928
refl 8613
law 8616
subst 8615 7675 7190 8108 8617
* 7207 1
* 590 3927
= 8619 8620
spec 3993 590 3994
spec 8621 127 8622
subst 8588 8613 8589 8618 8623
subst 8588 8589 7187 8612 8624
refl 8584
law 8626
subst 8587 8583 7187 8625 8627
* 8428 1
* 17 8619
= 8629 8630
spec 3971 7176 3972
spec 8631 127 8632
subst 8582 8584 7188 8628 8633
refl 8578
law 8635
subst 8581 8577 7188 8634 8636
* 8429 1
* 5 8629
= 8638 8639
spec 85 8421 7718
spec 8640 127 8641
subst 8576 8578 7189 8637 8642
refl 8573
law 8644
subst 8575 8567 7189 8643 8645
+ 1 8570
= 8571 8647
= 8569 1
* 8421 112
* 1 8650
* 8428 127
* 5 8652
= 8653 59
= 8652 1
* 7176 112
* 5 8656
* 7207 127
* 17 8658
= 8659 70
= 8658 1
* 446 3952
* 590 7880
= 8663 3928
refl 8662
law 8665
subst 8664 3952 6561 7883 8666
spec 8621 112 8622
subst 8661 8662 7656 8667 8668
subst 8661 7656 7177 7691 8669
refl 8657
law 8671
subst 8660 8656 7177 8670 8672
spec 8631 112 8632
subst 8655 8657 7178 8673 8674
refl 8651
law 8676
subst 8654 8650 7178 8675 8677
spec 8640 112 8641
subst 8649 8651 7179 8678 8679
refl 8568
law 8681
subst 8648 8566 7179 8680 8682
subst 8572 8573 8486 8646 8683
* 8429 128
+ 8569 8638
= 8685 8686
* 112 7417
* 17 8688
* 8689 8
* 8689 5
* 8689 1
+ 8691 8692
= 8690 8693
all 8694
spec 74 8422 1943
spec 8695 112 8696
spec 8687 127 8697
subst 8565 8568 8486 8684 8698
refl 8507
law 8700
subst 8564 8505 8486 8699 8701
subst 8511 8512 8487 8562 8702
* 8430 1
+ 8638 7892
= 8704 8705
+ 8689 5
* 8707 1
+ 8692 59
= 8708 8709
all 8710
spec 80 8422 1943
spec 8711 7855 8712
spec 8706 8426 8713
subst 8485 8507 8487 8703 8714
subst 8485 8487 7311 8504 8715
refl 8482
law 8717
subst 8484 8476 7311 8716 8718
+ 1 8479
= 8480 8720
= 8478 1
* 8274 112
+ 8723 8281
* 5004 127
+ 8725 8283
= 8726 1
+ 7175 8281
+ 7220 8283
= 8729 7254
refl 8728
law 8731
subst 8730 8281 7186 8314 8732
= 8726 8318
= 8725 1
* 1 7758
* 3964 127
* 5 8737
= 8738 59
= 8737 1
subst 8740 7752 7174 7757 7759
refl 8736
law 8742
subst 8739 7758 7174 8741 8743
spec 8311 112 8312
subst 8735 8736 7175 8744 8745
refl 8724
law 8747
subst 8734 8723 7175 8746 8748
subst 8727 8728 8457 8733 8749
* 5004 128
+ 8725 8309
= 8751 8752
* 17 6630
* 8754 8
* 8754 5
* 8754 1
+ 8756 8757
= 8755 8758
all 8759
spec 74 8274 1943
spec 8760 112 8761
spec 8753 127 8762
subst 8722 8724 8457 8750 8763
refl 8477
law 8765
subst 8721 8475 8457 8764 8766
subst 8481 8482 8458 8719 8767
* 8431 1
+ 8309 8704
= 8769 8770
+ 8754 5
* 8772 1
+ 8757 59
= 8773 8774
all 8775
spec 80 8274 1943
spec 8776 8423 8777
spec 8771 8426 8778
subst 8456 8477 8458 8768 8779
subst 8456 8458 7234 8474 8780
refl 8453
law 8782
subst 8455 8447 7234 8781 8783
+ 1 8450
= 8451 8785
= 8449 1
+ 7862 8280
+ 7865 4010
= 8789 1
+ 7172 8280
+ 7218 4010
= 8792 7247
refl 8791
law 8794
subst 8793 8280 7183 8320 8795
+ 1 4010
= 8789 8797
refl 8788
law 8799
subst 8798 7862 7172 7907 8800
subst 8790 8791 8436 8796 8801
* 3945 128
+ 7865 7903
= 8803 8804
* 3947 8
* 3947 5
+ 8807 4011
= 8806 8808
all 8809
spec 74 64 1943
spec 8810 112 8811
spec 8805 127 8812
subst 8787 8788 8436 8802 8813
refl 8448
law 8815
subst 8786 8446 8436 8814 8816
subst 8452 8453 8437 8784 8817
* 8432 1
+ 7903 8769
= 8819 8820
spec 7919 8424 7920
spec 8821 8426 8822
subst 8435 8448 8437 8818 8823
subst 8435 8437 7199 8445 8824
* 8425 1696
* 8432 1504
= 8827 8819
+ 1 446
= 2081 8829
spec 15 127 1943
spec 8830 112 8831
refl 8826
law 8833
subst 8828 1696 8426 8832 8834
* 1 1504
= 6494 8836
= 6493 1
* 7926 8333
* 7928 7926
= 8840 1
+ 8275 8423
+ 8277 1
+ 5004 1
+ 3945 8844
= 8843 8845
+ 7915 1
+ 3947 8
= 8847 8848
all 8849
spec 23 64 1943
spec 8850 8274 8851
spec 8846 8423 8852
* 5028 8333
+ 8334 8854
* 5030 7926
+ 8335 8856
= 8857 1
+ 8275 8854
+ 8277 8856
= 8860 8843
= 8856 1
+ 7855 8422
+ 7858 1
+ 1 7858
= 8864 8865
spec 15 7855 1943
spec 8866 8422 8867
* 5028 7713
+ 7715 8869
* 5030 5028
+ 7932 8871
= 8872 1
+ 7855 8869
+ 7858 8871
= 8875 8864
= 8871 1
* 5 8129
* 5 7207
* 17 8879
= 8880 1
* 64 7176
spec 7905 7176 7906
* 59 7176
* 69 7207
* 1 7207
= 8885 8886
refl 8884
law 8888
subst 8887 59 64 7951 8889
= 1 8885
spec 84 7176 7956
subst 8891 8884 8878 8892 8889
subst 8881 8884 8882 8890 8893
subst 8881 8882 8422 8883 8894
* 590 7713
* 5 8896
* 597 5028
* 17 8898
= 8899 70
= 8898 1
* 1 8087
* 5 8089
= 8903 59
refl 8902
law 8905
subst 8904 8087 7176 8092 8906
* 3955 446
spec 8146 446 8147
* 3928 446
* 3989 590
= 8911 3955
refl 8910
law 8913
subst 8912 3928 3955 7963 8914
= 1 8911
spec 3992 446 8157
subst 8916 8910 8896 8917 8914
subst 8901 8910 8908 8915 8918
subst 8901 8908 8902 8909 8919
subst 8901 8902 8129 8907 8920
refl 8897
law 8922
subst 8900 8896 8129 8921 8923
spec 5033 7713 5034
subst 8877 8897 8878 8924 8925
subst 8877 8878 8422 8895 8926
refl 8874
law 8928
subst 8876 8869 8422 8927 8929
+ 1 8871
= 8872 8931
refl 8870
law 8933
subst 8932 7715 7855 7969 8934
subst 8873 8874 8863 8930 8935
* 5030 8
+ 7932 5031
= 8937 8938
* 8548 8
* 8548 5
* 8548 1
+ 8941 8942
= 8940 8943
all 8944
spec 74 5028 1943
spec 8945 1 8946
spec 8939 7713 8947
subst 8862 8870 8863 8936 8948
subst 8862 8863 8423 8868 8949
refl 8859
law 8951
subst 8861 8854 8423 8950 8952
+ 1 8856
= 8857 8954
refl 8855
law 8956
subst 8955 8334 8275 8373 8957
subst 8858 8859 8842 8953 8958
spec 7981 8333 7987
subst 8841 8855 8842 8959 8960
subst 8841 8842 8425 8853 8961
* 7926 5342
* 7928 976
= 8964 7979
refl 8963
law 8966
subst 8965 5342 8333 8398 8967
* 1 976
= 6493 8969
refl 5343
law 8971
subst 8970 976 7926 8017 8972
subst 8838 8963 8839 8968 8973
subst 8838 8839 8425 8962 8974
refl 5344
law 8976
subst 8837 5343 8425 8975 8977
subst 6495 8826 8427 8835 8978
subst 6495 8427 7199 8825 8979
subst 6495 7199 6502 8420 8980
subst 6495 6502 5345 7170 8981
mp 5346 6492 8982
mp 5341 1943 8983
intro 8984
gen 8985
mp 3818 3819 8986
intro 8987
dne 8988
mp 5308 1943 8989
intro 8990
gen 8991
mp 3818 3819 8992
intro 8993
dne 8994
mp 5274 1943 8995
intro 8996
gen 8997
mp 3818 3819 8998
intro 8999
dne 9000
intro 9001
intro 9002
intro 9003
gen 9004
gen 9005
gen 9006
gen 9007
gen 9008
mp 1542 5249 9009
intro 9010
mp 1120 1943 1943
intro 9012
intro 9013
mp 1122 1943 9014
intro 9015
dne 9016
spec 1015 112 1943
mp 895 9018 1943
intro 9019
mp 1017 9017 9020
= 3937 112
= 3938 127
* 127 112
* 9024 597
= 9025 446
* 8296 765
= 9027 590
* 8087 798
= 9029 1
= 1 597
= 2705 1031
imp 9032 89
all 9033
imp 9034 89
+ 1036 798
= 17 9036
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
imp 9035 9041
imp 9042 89
imp 9043 89
imp 1027 9044
imp 9045 89
imp 9046 89
imp 258 9047
imp 9048 89
imp 9049 89
all 9050
imp 9051 89
imp 9052 89
all 9053
imp 9054 89
= 4115 2494
imp 9056 89
all 9057
imp 9058 89
+ 2499 933
= 17 9060
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
imp 9059 9065
imp 9066 89
imp 9067 89
imp 2492 9068
imp 9069 89
imp 9070 89
imp 258 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
= 740 2494
imp 9080 89
all 9081
imp 9082 89
+ 2499 112
= 17 9084
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
imp 9083 9089
imp 9090 89
imp 9091 89
imp 2492 9092
imp 9093 89
imp 9094 89
imp 258 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
= 597 1
imp 9103 9104
imp 9079 9105
= 740 2725
imp 9107 89
all 9108
imp 9109 89
+ 2730 112
= 17 9111
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
imp 9110 9116
imp 9117 89
imp 9118 89
imp 2723 9119
imp 9120 89
imp 9121 89
imp 258 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
all 9128
imp 9129 89
imp 9130 104
imp 4187 9131
all 9132
spec 1259 933 1943
spec 9133 590 9134
spec 9106 17 9135
mp 9055 9136 1943
mp 1056 9137 1943
refl 590
law 9139
subst 9031 590 17 9138 9140
* 7713 798
= 9142 112
= 1 590
= 2472 1068
imp 9145 89
all 9146
imp 9147 89
+ 1073 765
= 17 9149
imp 9150 89
all 9151
imp 9152 89
imp 9153 89
imp 9148 9154
imp 9155 89
imp 9156 89
imp 1064 9157
imp 9158 89
imp 9159 89
imp 258 9160
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
imp 9165 89
all 9166
imp 9167 89
= 740 1031
imp 9169 89
all 9170
imp 9171 89
+ 1036 112
= 17 9173
imp 9174 89
all 9175
imp 9176 89
imp 9177 89
imp 9172 9178
imp 9179 89
imp 9180 89
imp 1027 9181
imp 9182 89
imp 9183 89
imp 258 9184
imp 9185 89
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
all 9190
imp 9191 89
= 590 1
imp 9192 9193
imp 9055 9194
imp 9103 104
imp 4084 9196
all 9197
spec 1259 798 1943
spec 9198 446 9199
spec 9195 5 9200
mp 9168 9201 1943
mp 1093 9202 1943
refl 446
law 9204
subst 9144 446 5 9203 9205
* 70 798
= 9207 112
= 1 446
= 1006 1331
imp 9210 89
all 9211
imp 9212 89
+ 1336 597
= 17 9214
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
imp 9213 9219
imp 9220 89
imp 9221 89
imp 1328 9222
imp 9223 89
imp 9224 89
imp 258 9225
imp 9226 89
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
all 9231
imp 9232 89
= 2472 1296
imp 9234 89
all 9235
imp 9236 89
+ 1301 765
= 17 9238
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
imp 9237 9243
imp 9244 89
imp 9245 89
imp 1293 9246
imp 9247 89
imp 9248 89
imp 258 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
= 446 1
imp 6396 9258
imp 9257 9259
= 740 1068
imp 9261 89
all 9262
imp 9263 89
+ 1073 112
= 17 9265
imp 9266 89
all 9267
imp 9268 89
imp 9269 89
imp 9264 9270
imp 9271 89
imp 9272 89
imp 1064 9273
imp 9274 89
imp 9275 89
imp 258 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9284 104
imp 1093 9285
all 9286
spec 1259 597 1943
spec 9287 127 9288
spec 9260 1 9289
mp 9233 9290 1943
imp 589 297
all 9292
all 9293
* 380 5
s 9295
= 637 9296
imp 9297 89
all 9298
imp 9299 89
* 1 9296
+ 9301 127
= 17 9302
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
imp 9300 9307
imp 9308 89
imp 9309 89
imp 9294 9310
imp 9311 89
imp 9312 89
imp 258 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
+ 798 597
= 1018 9322
+ 1 127
+ 1 765
= 9324 9325
= 127 765
imp 9326 9327
= 8829 13
= 446 5
imp 9329 9330
all 9331
spec 46 112 1943
spec 9332 597 9333
spec 9328 798 9334
+ 933 127
= 9336 1
+ 933 765
= 1 9338
refl 9322
law 9340
subst 9339 9322 933 1943 9341
subst 9337 933 9322 9342 1943
mp 9323 9335 9343
subst 9321 112 597 9344 1943
mp 3868 9291 9345
refl 127
law 9347
subst 9209 127 1 9346 9348
subst 9208 1 127 9349 1943
subst 9143 5 446 9206 9350
subst 9030 17 590 9141 9351
intro 9352
mp 1095 1943 1943
intro 9354
intro 9355
mp 1097 1943 9356
intro 9357
dne 9358
mp 1095 9353 9359
intro 9360
mp 1002 1943 1943
intro 9362
intro 9363
mp 1097 1943 9364
intro 9365
dne 9366
mp 1002 9361 9367
intro 9368
mp 1098 1943 1943
intro 9370
intro 9371
mp 1100 1943 9372
intro 9373
dne 9374
mp 1098 9369 9375
intro 9376
mp 1093 1943 1943
intro 9378
intro 9379
mp 1100 1943 9380
intro 9381
dne 9382
mp 1093 9377 9383
intro 9384
mp 1101 1943 1943
intro 9386
intro 9387
mp 1103 1943 9388
intro 9389
dne 9390
mp 1101 9385 9391
intro 9392
mp 1056 1943 1943
intro 9394
intro 9395
mp 1103 1943 9396
intro 9397
dne 9398
mp 1056 9393 9399
intro 9400
mp 1104 1943 1943
intro 9402
intro 9403
mp 1106 1943 9404
intro 9405
dne 9406
mp 1104 9401 9407
intro 9408
mp 1019 1943 1943
intro 9410
intro 9411
mp 1106 1943 9412
intro 9413
dne 9414
mp 1019 9409 9415
intro 9416
mp 1107 9417 1943
mp 9028 1943 9418
intro 9419
gen 9420
mp 1109 1943 9421
intro 9422
dne 9423
mp 9026 1943 9424
intro 9425
gen 9426
mp 1112 1943 9427
intro 9428
dne 9429
mp 9023 1943 9430
intro 9431
gen 9432
mp 1115 1943 9433
intro 9434
dne 9435
mp 9022 1943 9436
intro 9437
gen 9438
mp 1118 9021 9439
intro 9440
dne 9441
intro 9442
intro 9443
intro 9444
intro 9445
intro 9446
gen 9447
gen 9448
gen 9449
gen 9450
gen 9451
gen 9452
gen 9453
mp 1272 9011 9454
intro 9455
= 637 5158
imp 9457 89
all 9458
imp 9459 89
+ 5163 127
= 17 9461
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
imp 9460 9466
imp 9467 89
imp 9468 89
imp 5156 9469
imp 9470 89
imp 9471 89
imp 258 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
imp 5183 104
imp 9480 9481
all 9482
all 9483
imp 1259 9484
all 9485
= 637 245
imp 9487 89
all 9488
imp 9489 89
+ 250 127
= 17 9491
imp 9492 89
all 9493
imp 9494 89
imp 9495 89
imp 9490 9496
imp 9497 89
imp 9498 89
imp 300 9499
imp 9500 89
imp 9501 89
imp 258 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
imp 9507 89
all 9508
imp 9509 89
imp 1159 104
imp 9510 9511
all 9512
all 9513
ind 1259
spec 1161 5 1943
mp 9510 9516 1943
subst 3030 51 1 5144 9517
intro 9518
intro 9519
gen 9520
gen 9521
mp 9514 9515 9522
= 17 385
imp 9524 89
imp 1002 9525
imp 9526 89
imp 9527 89
all 9528
= 169 941
imp 9530 89
all 9531
imp 9532 89
imp 9533 297
all 9534
all 9535
* 2225 5
s 9537
= 740 9538
imp 9539 89
all 9540
imp 9541 89
* 1 9538
+ 9543 112
= 17 9544
imp 9545 89
all 9546
imp 9547 89
imp 9548 89
imp 9542 9549
imp 9550 89
imp 9551 89
imp 9536 9552
imp 9553 89
imp 9554 89
imp 258 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
= 5 646
imp 9564 89
imp 3897 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
imp 9563 9570
spec 1230 17 1943
spec 9571 5 9572
mp 9480 9573 1943
= 17 646
imp 9575 89
imp 3897 9576
imp 9577 89
imp 9578 89
all 9579
= 637 9538
imp 9581 89
all 9582
imp 9583 89
+ 9543 127
= 17 9585
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
imp 9584 9590
imp 9591 89
imp 9592 89
imp 9536 9593
imp 9594 89
imp 9595 89
imp 258 9596
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
all 9602
imp 9603 89
= 169 905
imp 9605 89
all 9606
imp 9607 89
imp 9608 297
all 9609
all 9610
* 2394 5
s 9612
= 740 9613
imp 9614 89
all 9615
imp 9616 89
* 1 9613
+ 9618 112
= 17 9619
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
imp 9617 9624
imp 9625 89
imp 9626 89
imp 9611 9627
imp 9628 89
imp 9629 89
imp 258 9630
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
= 5 5342
imp 9639 89
imp 3816 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 9638 9645
spec 1230 112 1943
spec 9646 5 9647
mp 9604 9648 1943
= 6512 1
mp 9575 1943 1943
intro 9651
intro 9652
mp 9577 1943 9653
intro 9654
dne 9655
subst 1975 17 646 9656 1977
= 6512 5342
imp 3816 3030
imp 1813 9659
imp 4403 104
imp 1638 9661
all 9662
spec 9663 5 1943
spec 9660 1 9664
= 112 643
imp 9666 89
imp 1755 9667
mp 1755 1943 1943
intro 9669
intro 9670
mp 9668 1943 9671
intro 9672
dne 9673
mp 1755 9665 9674
mp 3897 1943 1943
intro 9676
intro 9677
mp 9577 1943 9678
intro 9679
dne 9680
mp 3897 9675 9681
refl 643
law 9683
subst 9658 5 1 9682 9684
subst 9650 646 17 9657 9685
mp 9666 1943 1943
intro 9687
intro 9688
mp 9668 1943 9689
intro 9690
dne 9691
subst 3936 643 17 9686 9692
mp 1944 1943 9693
intro 9694
gen 9695
mp 9580 9649 9696
intro 9697
dne 9698
mp 37 1943 9699
intro 9700
gen 9701
mp 9529 9574 9702
intro 9703
dne 9704
intro 9705
intro 9706
gen 9707
gen 9708
intro 9709
gen 9710
mp 9486 9523 9711
mp 1260 9456 9712
intro 9713
imp 9529 89
= 112 646
imp 9716 89
imp 3897 9717
imp 9718 89
imp 9719 89
all 9720
imp 9721 89
s 6512
= 7 9723
imp 9724 89
all 9725
imp 9726 89
* 1 9723
+ 9728 5
= 112 9729
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
imp 9727 9734
imp 9735 89
imp 9736 89
all 9737
= 446 270
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
imp 268 9743
imp 9744 89
imp 9745 89
all 9746
imp 9747 89
all 9748
spec 417 5 1943
spec 9749 1 9750
spec 415 112 9751
= 127 5342
imp 9753 89
imp 3816 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
spec 9757 1 1943
= 127 251
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
imp 249 9765
imp 9766 89
= 590 270
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
imp 268 9772
imp 9773 89
= 590 289
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
imp 287 9779
imp 9780 89
imp 9774 9781
imp 972 9782
all 9783
all 9784
= 169 977
imp 9786 89
all 9787
imp 9788 89
+ 982 17
= 127 9790
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
imp 9789 9795
imp 9796 89
imp 9797 89
imp 9785 9798
imp 9799 89
imp 9800 89
imp 9767 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
spec 3895 17 1943
s 6537
= 243 9808
imp 9809 89
all 9810
imp 9811 89
* 1 9808
+ 9813 51
= 112 9814
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
imp 9812 9819
imp 9820 89
* 281 127
s 9822
= 280 9823
imp 9824 89
all 9825
imp 9826 89
* 1 9823
+ 9828 278
= 446 9829
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
imp 9827 9834
imp 9835 89
imp 822 9836
imp 1190 9837
all 9838
all 9839
imp 9840 9737
imp 9841 89
imp 9842 89
imp 9821 9843
imp 9844 89
spec 9804 5 1943
mp 9821 1943 1943
= 740 941
imp 9848 89
all 9849
imp 9850 89
= 7 462
imp 9852 89
all 9853
imp 9854 89
* 1 462
+ 9856 5
= 590 9857
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
imp 9855 9862
imp 9863 89
+ 9296 1
s 380
* 9866 446
s 9867
= 9865 9868
imp 9869 89
all 9870
imp 9871 89
* 1 9868
+ 9873 9295
= 590 9874
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
imp 9872 9879
imp 9880 89
imp 9864 9881
imp 9851 9882
* 281 590
s 9884
= 280 9885
imp 9886 89
all 9887
imp 9888 89
* 1 9885
+ 9890 278
= 597 9891
imp 9892 89
all 9893
imp 9894 89
imp 9895 89
imp 9889 9896
imp 9897 89
imp 606 9898
imp 9608 9899
all 9900
spec 9901 5 1943
spec 9883 1 9902
= 2478 1005
imp 9904 89
all 9905
imp 9906 89
= 740 765
imp 9908 89
all 9909
imp 9910 89
= 4054 5
imp 9912 89
all 9913
imp 9914 89
imp 9915 3450
imp 9911 9916
spec 3459 590 3460
spec 9917 848 9918
mp 1190 9919 1943
spec 102 590 1943
mp 9907 9920 9921
mp 5153 9903 9922
mp 822 9923 1943
intro 9924
intro 9925
gen 9926
gen 9927
mp 9840 1943 9928
mp 9736 9929 1943
intro 9930
mp 9842 9847 9931
intro 9932
mp 9845 9846 9933
intro 9934
mp 9806 9807 9935
intro 9936
mp 3897 1943 9937
+ 1195 1
* 1461 17
s 9940
= 9939 9941
imp 9942 89
all 9943
imp 9944 89
* 1 9941
+ 9946 1194
= 112 9947
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
imp 9945 9952
imp 9953 89
= 637 9941
imp 9955 89
all 9956
imp 9957 89
+ 9946 127
= 112 9959
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
imp 9958 9964
imp 9965 89
* 2225 112
s 9967
= 904 9968
imp 9969 89
all 9970
imp 9971 89
* 1 9968
+ 9973 446
= 127 9974
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
imp 9972 9979
imp 9980 89
= 7 9968
imp 9982 89
all 9983
imp 9984 89
+ 9973 5
= 127 9986
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
imp 9985 9991
imp 9992 89
imp 9993 3936
imp 9981 9994
* 2394 127
s 9996
= 169 9997
imp 9998 89
all 9999
imp 10000 89
* 1 9997
+ 10002 17
= 446 10003
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
imp 10001 10008
imp 10009 89
= 7 9997
imp 10011 89
all 10012
imp 10013 89
+ 10002 5
= 446 10015
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
imp 10014 10020
imp 10021 89
imp 10022 104
imp 10010 10023
all 10024
= 169 462
imp 10026 89
all 10027
imp 10028 89
+ 9856 17
= 590 10030
imp 10031 89
all 10032
imp 10033 89
imp 10034 89
imp 10029 10035
imp 10036 89
imp 9864 104
imp 10037 10038
all 10039
all 10040
= 597 540
imp 10042 89
all 10043
imp 10044 89
imp 10045 89
imp 538 10046
imp 10047 89
= 597 692
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
imp 691 10053
imp 10054 89
imp 10055 104
imp 10048 10056
all 10057
all 10058
all 10059
spec 705 17 1943
spec 10060 5 10061
spec 10041 636 10062
spec 10025 112 10063
spec 9995 646 10064
mp 9966 10065 1943
= 904 638
imp 10067 89
all 10068
imp 10069 89
= 2074 848
imp 10071 89
all 10072
imp 10073 89
s 6515
= 7 10075
imp 10076 89
all 10077
imp 10078 89
* 1 10075
+ 10080 5
= 127 10081
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
imp 10079 10086
imp 10087 89
+ 977 1
= 10089 9968
imp 10090 89
all 10091
imp 10092 89
+ 9973 976
= 127 10094
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
imp 10093 10099
imp 10100 89
imp 10088 10101
imp 10074 10102
imp 5153 9837
all 10104
spec 10105 127 1943
spec 10103 1 10106
spec 92 636 1943
mp 10070 10107 10108
mp 9736 10109 1943
mp 9954 10066 10110
mp 9716 9938 10111
intro 10112
mp 9719 9760 10113
intro 10114
mp 9759 1943 10115
intro 10116
gen 10117
mp 9738 9752 10118
intro 10119
dne 10120
intro 10121
mp 1174 1943 1943
intro 10123
intro 10124
mp 1176 1943 10125
intro 10126
dne 10127
mp 1174 10122 10128
intro 10129
mp 855 1943 1943
intro 10131
intro 10132
mp 1176 1943 10133
intro 10134
dne 10135
mp 855 10130 10136
intro 10137
mp 1177 1943 1943
intro 10139
intro 10140
mp 1179 1943 10141
intro 10142
dne 10143
mp 1177 10138 10144
intro 10145
mp 258 1943 1943
intro 10147
intro 10148
mp 1179 1943 10149
intro 10150
dne 10151
mp 258 10146 10152
intro 10153
mp 1180 10154 1943
mp 9722 1943 10155
intro 10156
gen 10157
mp 1182 1943 10158
intro 10159
dne 10160
mp 9715 1943 10161
intro 10162
gen 10163
mp 1185 1943 10164
intro 10165
dne 10166
intro 10167
gen 10168
gen 10169
mp 1231 9714 10170
intro 10171
= 5 51
= 17 51
= 637 9808
imp 10175 89
all 10176
imp 10177 89
+ 9813 127
= 112 10179
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
imp 10178 10184
imp 10185 89
= 7 9808
imp 10187 89
all 10188
imp 10189 89
+ 9813 5
= 112 10191
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
imp 10190 10196
imp 10197 89
imp 10198 1951
imp 10186 10199
s 6540
= 169 10201
imp 10202 89
all 10203
imp 10204 89
* 1 10201
+ 10206 17
= 127 10207
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
imp 10205 10212
imp 10213 89
= 7 10201
imp 10215 89
all 10216
imp 10217 89
+ 10206 5
= 127 10219
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
imp 10218 10224
imp 10225 89
imp 10226 104
imp 10214 10227
all 10228
= 590 540
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
imp 538 10234
imp 10235 89
= 590 692
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
imp 691 10241
imp 10242 89
imp 10243 104
imp 10236 10244
all 10245
all 10246
all 10247
spec 705 5 1943
spec 10248 1 10249
spec 703 0 10250
spec 10229 17 10251
spec 10200 51 10252
mp 1147 10253 1943
mp 258 10254 1943
intro 10255
mp 1147 1943 1943
intro 10257
intro 10258
mp 1149 1943 10259
intro 10260
dne 10261
mp 1147 10256 10262
intro 10263
mp 300 1943 1943
intro 10265
intro 10266
mp 1149 1943 10267
intro 10268
dne 10269
mp 300 10264 10270
intro 10271
mp 1150 1943 1943
intro 10273
intro 10274
mp 1152 1943 10275
intro 10276
dne 10277
mp 1150 10272 10278
intro 10279
mp 1152 1943 10149
intro 10281
dne 10282
mp 258 10280 10283
intro 10284
mp 1153 10285 1943
mp 10174 1943 10286
intro 10287
gen 10288
mp 1155 1943 10289
intro 10290
dne 10291
mp 10173 1943 10292
intro 10293
gen 10294
mp 1158 1943 10295
intro 10296
dne 10297
intro 10298
gen 10299
mp 1162 10172 10300
intro 10301
spec 181 590 1943
= 2478 5
imp 10304 89
all 10305
imp 10306 89
= 2472 5
imp 10308 89
all 10309
imp 10310 89
imp 10307 10311
imp 2476 10312
= 2705 17
imp 10314 89
all 10315
imp 10316 89
= 2705 5
imp 10318 89
all 10319
imp 10320 89
imp 108 10321
imp 10317 10322
all 10323
spec 125 848 1943
spec 10324 446 10325
spec 10313 590 10326
mp 1010 10327 1943
mp 1017 10328 9020
mp 3679 10303 10329
intro 10330
dne 10331
intro 10332
mp 1012 1943 10333
+ 765 590
= 10335 798
imp 4403 2138
imp 10337 89
imp 10338 89
imp 2135 10339
imp 10340 89
imp 10341 89
imp 2111 10342
imp 10343 89
imp 10344 89
imp 10336 10345
imp 10346 89
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
all 10354
imp 10355 89
spec 1117 112 1943
+ 597 446
= 10358 765
= 1006 1296
imp 10360 89
all 10361
imp 10362 89
+ 1301 597
= 17 10364
imp 10365 89
all 10366
imp 10367 89
imp 10368 89
imp 10363 10369
imp 10370 89
imp 10371 89
imp 1293 10372
imp 10373 89
imp 10374 89
imp 258 10375
imp 10376 89
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 6794 89
imp 3816 10384
imp 10385 89
imp 10386 89
imp 1356 10387
imp 10388 89
imp 10389 89
imp 10383 10390
imp 10391 89
imp 10392 89
imp 10359 10393
imp 10394 89
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
all 10399
imp 10400 89
spec 10354 17 1943
+ 590 127
= 10403 597
= 2074 1331
imp 10405 89
all 10406
imp 10407 89
+ 1336 590
= 17 10409
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
imp 10408 10414
imp 10415 89
imp 10416 89
imp 1328 10417
imp 10418 89
imp 10419 89
imp 258 10420
imp 10421 89
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
imp 6786 89
imp 3897 10429
imp 10430 89
imp 10431 89
imp 932 10432
imp 10433 89
imp 10434 89
imp 10428 10435
imp 10436 89
imp 10437 89
imp 10404 10438
imp 10439 89
imp 10440 89
all 10441
imp 10442 89
spec 10399 5 1943
spec 10441 1 1943
mp 895 1943 1943
mp 932 1943 1943
mp 968 1943 1943
mp 1004 9362 1943
intro 10449
mp 1435 10448 10450
intro 10451
mp 1552 10447 10452
intro 10453
mp 1555 10446 10454
intro 10455
mp 1558 10445 10456
intro 10457
mp 10443 10444 10458
intro 10459
mp 10401 10402 10460
intro 10461
mp 10356 10357 10462
intro 10463
intro 10464
mp 1120 10334 10465
intro 10466
intro 10467
intro 10468
intro 10469
intro 10470
intro 10471
gen 10472
gen 10473
gen 10474
gen 10475
gen 10476
gen 10477
gen 10478
mp 1135 10302 10479
intro 10480
imp 1186 89
all 10482
imp 10483 89
imp 892 10484
all 10485
imp 1159 89
all 10487
imp 10488 89
ind 892
spec 10487 51 1943
mp 312 10491 1943
intro 10492
mp 10489 10490 10493
imp 5183 89
all 10495
imp 10496 89
spec 10495 58 1943
* 638 112
s 10499
+ 10500 1
= 10501 5158
imp 10502 89
all 10503
imp 10504 89
+ 5163 10499
= 17 10506
imp 10507 89
all 10508
imp 10509 89
imp 10510 89
imp 10505 10511
imp 10512 89
imp 10513 89
imp 5156 10514
imp 10515 89
imp 10516 89
imp 258 10517
imp 10518 89
imp 10519 89
all 10520
imp 10521 89
imp 10522 89
all 10523
imp 10524 89
imp 1220 10525
spec 888 5 1943
spec 10526 1 10527
mp 847 10528 1943
mp 886 10498 10529
intro 10530
mp 10497 1943 10531
intro 10532
gen 10533
mp 891 1943 10534
intro 10535
dne 10536
intro 10537
gen 10538
mp 10486 10494 10539
mp 893 10481 10540
intro 10541
* 638 127
s 10543
+ 10544 1
= 10545 5158
imp 10546 89
all 10547
imp 10548 89
+ 5163 10543
= 17 10550
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
imp 10549 10555
imp 10556 89
imp 10557 89
imp 5156 10558
imp 10559 89
imp 10560 89
imp 258 10561
imp 10562 89
imp 10563 89
all 10564
imp 10565 89
imp 10566 89
all 10567
imp 10568 89
* 848 446
s 10570
+ 10571 1
= 10572 9538
imp 10573 89
all 10574
imp 10575 89
+ 9543 10570
= 17 10577
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
imp 10576 10582
imp 10583 89
imp 10584 89
imp 9536 10585
imp 10586 89
imp 10587 89
imp 258 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
= 7 459
imp 10597 89
all 10598
imp 10599 89
* 1 459
+ 10601 5
= 590 10602
imp 10603 89
all 10604
imp 10605 89
imp 10606 89
imp 10600 10607
imp 10608 89
imp 10609 277
imp 9533 10610
all 10611
all 10612
imp 10613 89
imp 10584 10614
imp 10615 89
imp 10616 89
all 10617
imp 10618 89
imp 10619 89
all 10620
imp 606 277
imp 9608 10622
all 10623
all 10624
imp 10625 89
imp 9626 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
* 380 17
= 798 767
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
imp 764 10640
imp 10641 89
imp 10642 277
imp 758 10643
all 10644
all 10645
imp 10646 89
imp 754 10647
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
all 10653
imp 10654 89
all 10655
all 10656
spec 790 5 1943
spec 10657 1 10658
spec 788 380 10659
spec 10634 10635 10660
* 1005 590
s 10662
+ 10663 1
= 10664 9613
imp 10665 89
all 10666
imp 10667 89
+ 9618 10662
= 17 10669
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
imp 10668 10674
imp 10675 89
imp 10676 89
imp 9611 10677
imp 10678 89
imp 10679 89
imp 258 10680
imp 10681 89
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
* 941 597
s 10689
+ 10690 1
= 10691 5358
imp 10692 89
all 10693
imp 10694 89
+ 5363 10689
= 17 10696
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
imp 10695 10701
imp 10702 89
imp 10703 89
imp 5353 10704
imp 10705 89
imp 10706 89
imp 258 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
= 112 251
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
imp 249 10720
imp 10721 89
= 446 289
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
imp 287 10727
imp 10728 89
imp 9745 10729
imp 9608 10730
all 10731
all 10732
= 112 10669
imp 10734 89
all 10735
imp 10736 89
imp 10737 89
imp 10668 10738
imp 10739 89
imp 10740 89
imp 10733 10741
imp 10742 89
imp 10743 89
imp 10722 10744
imp 10745 89
imp 10746 89
all 10747
imp 10748 89
spec 10713 5 1943
spec 10747 1 1943
= 243 10201
imp 10752 89
all 10753
imp 10754 89
+ 10206 51
= 127 10756
imp 10757 89
all 10758
imp 10759 89
imp 10760 89
imp 10755 10761
imp 10762 89
= 313 848
imp 10764 89
all 10765
imp 10766 89
= 313 1005
imp 10768 89
all 10769
imp 10770 89
* 51 127
s 10772
= 7 10773
imp 10774 89
all 10775
imp 10776 89
* 1 10773
+ 10778 5
= 446 10779
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
imp 10777 10784
imp 10785 89
imp 10786 10198
imp 10771 10787
spec 10612 0 1943
spec 10788 51 10789
spec 317 446 1943
mp 10767 10790 10791
mp 10763 10792 1943
mp 258 1943 10793
= 5 597
imp 10795 89
* 281 446
s 10797
= 280 10798
imp 10799 89
all 10800
imp 10801 89
* 1 10798
+ 10803 278
= 590 10804
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
imp 10802 10809
imp 10810 89
+ 281 1
= 10812 941
imp 10813 89
all 10814
imp 10815 89
+ 9866 1
= 10817 905
imp 10818 89
all 10819
imp 10820 89
* 9866 590
s 10822
= 7 10823
imp 10824 89
all 10825
imp 10826 89
* 1 10823
+ 10828 5
= 597 10829
imp 10830 89
all 10831
imp 10832 89
imp 10833 89
imp 10827 10834
imp 10835 89
* 9866 127
s 10837
= 7 10838
imp 10839 89
all 10840
imp 10841 89
* 1 10838
+ 10843 5
= 446 10844
imp 10845 89
all 10846
imp 10847 89
imp 10848 89
imp 10842 10849
imp 10850 89
imp 10836 10851
imp 10821 10852
imp 774 10609
imp 5350 10854
all 10855
spec 10856 6 1943
spec 10853 58 10857
= 10817 6
imp 10859 89
all 10860
imp 10861 89
imp 3450 10862
spec 175 6 1943
spec 10863 597 10864
mp 972 10865 1943
mp 10816 10858 10866
= 740 798
imp 10868 89
all 10869
imp 10870 89
* 380 590
s 10872
= 7 10873
imp 10874 89
all 10875
imp 10876 89
* 1 10873
+ 10878 5
= 597 10879
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
imp 10877 10884
imp 10885 89
= 9865 10823
imp 10887 89
all 10888
imp 10889 89
+ 10828 9295
= 597 10891
imp 10892 89
all 10893
imp 10894 89
imp 10895 89
imp 10890 10896
imp 10897 89
imp 10886 10898
imp 10871 10899
* 281 597
s 10901
= 280 10902
imp 10903 89
all 10904
imp 10905 89
* 1 10902
+ 10907 278
= 765 10908
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
imp 10906 10913
imp 10914 89
imp 774 10915
imp 937 10916
all 10917
spec 10918 5 1943
spec 10900 1 10919
mp 972 10920 1943
all 10856
imp 1887 808
all 10923
all 10924
= 740 905
imp 10926 89
all 10927
imp 10928 89
imp 699 10886
imp 10929 10930
imp 10925 10931
* 168 798
s 10933
= 7 10934
imp 10935 89
all 10936
imp 10937 89
* 1 10934
+ 10939 5
= 933 10940
imp 10941 89
all 10942
imp 10943 89
imp 10944 89
imp 10938 10945
imp 10946 89
imp 10947 774
imp 1401 10948
all 10949
all 10950
imp 10609 774
imp 5350 10952
imp 10951 10953
all 10954
* 168 933
s 10956
= 7 10957
imp 10958 89
all 10959
imp 10960 89
* 1 10957
+ 10962 5
= 896 10963
imp 10964 89
all 10965
imp 10966 89
imp 10967 89
imp 10961 10968
imp 10969 89
imp 10970 807
imp 589 10971
all 10972
all 10973
imp 606 807
imp 815 10975
imp 10974 10976
all 10977
all 10978
* 168 896
s 10980
= 7 10981
imp 10982 89
all 10983
imp 10984 89
* 1 10981
+ 10986 5
= 1065 10987
imp 10988 89
all 10989
imp 10990 89
imp 10991 89
imp 10985 10992
imp 10993 89
= 933 599
imp 10995 89
all 10996
imp 10997 89
imp 10998 89
imp 596 10999
imp 11000 89
imp 10994 11001
imp 589 11002
all 11003
all 11004
= 765 718
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
imp 716 11010
imp 11011 89
imp 11012 10947
imp 815 11013
imp 11005 11014
all 11015
all 11016
all 11017
* 168 1065
s 11019
= 7 11020
imp 11021 89
all 11022
imp 11023 89
* 1 11020
+ 11025 5
= 1028 11026
imp 11027 89
all 11028
imp 11029 89
imp 11030 89
imp 11024 11031
imp 11032 89
imp 11033 606
imp 589 11034
all 11035
all 11036
imp 822 10970
imp 815 11038
imp 11037 11039
all 11040
all 11041
all 11042
all 11043
= 1057 800
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
imp 797 11049
imp 11050 89
imp 11051 606
imp 589 11052
all 11053
all 11054
= 1065 599
imp 11056 89
all 11057
imp 11058 89
imp 11059 89
imp 596 11060
imp 11061 89
imp 822 11062
imp 815 11063
imp 11055 11064
all 11065
all 11066
all 11067
all 11068
all 11069
spec 831 446 1943
spec 11070 127 11071
spec 11044 112 11072
spec 11018 17 11073
spec 10979 1005 11074
spec 10955 5 11075
spec 10932 1 11076
mp 10922 11077 1943
mp 9533 11078 1943
mp 277 11079 1943
mp 10609 10921 11080
mp 10811 10867 11081
intro 11082
= 25 765
imp 11084 89
all 11085
imp 11086 89
imp 3030 89
imp 11088 3450
imp 121 11089
spec 210 5 1943
spec 11090 597 11091
= 740 6
imp 11093 89
all 11094
imp 11095 89
imp 11096 121
spec 349 5 1943
spec 11097 597 11098
mp 9533 11099 1943
mp 11087 11092 11100
mp 10796 11101 1943
mp 972 11083 11102
mp 296 1943 11103
intro 11104
* 6 17
s 11106
+ 11107 1
s 6
* 11109 127
s 11110
= 11108 11111
imp 11112 89
all 11113
imp 11114 89
* 1 11111
+ 11116 11106
= 446 11117
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
imp 11115 11122
imp 11123 89
subst 2917 5 597 1943 3188
+ 907 1
* 1891 127
s 11127
= 11126 11128
imp 11129 89
all 11130
imp 11131 89
* 1 11128
+ 11133 906
= 446 11134
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
imp 11132 11139
imp 11140 89
= 7 5355
imp 11142 89
all 11143
imp 11144 89
* 1 5355
+ 11146 5
= 127 11147
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
imp 11145 11152
imp 11153 89
= 1006 5355
imp 11155 89
all 11156
imp 11157 89
+ 11146 597
= 127 11159
imp 11160 89
all 11161
imp 11162 89
imp 11163 89
imp 11158 11164
imp 11165 89
= 2472 5385
imp 11167 89
all 11168
imp 11169 89
* 1 5385
+ 11171 765
= 446 11172
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
imp 11170 11177
imp 11178 89
= 7 5385
imp 11180 89
all 11181
imp 11182 89
+ 11171 5
= 446 11184
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
imp 11183 11189
imp 11190 89
imp 11191 9104
imp 11179 11192
= 169 5412
imp 11194 89
all 11195
imp 11196 89
* 1 5412
+ 11198 17
= 590 11199
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
imp 11197 11204
imp 11205 89
= 7 5412
imp 11207 89
all 11208
imp 11209 89
+ 11198 5
= 590 11211
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
imp 11210 11216
imp 11217 89
imp 11218 104
imp 11206 11219
all 11220
= 169 10873
imp 11222 89
all 11223
imp 11224 89
+ 10878 17
= 597 11226
imp 11227 89
all 11228
imp 11229 89
imp 11230 89
imp 11225 11231
imp 11232 89
imp 10886 104
imp 11233 11234
all 11235
all 11236
= 765 540
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
imp 538 11242
imp 11243 89
= 765 692
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
imp 691 11249
imp 11250 89
imp 11251 104
imp 11244 11252
all 11253
all 11254
all 11255
spec 705 112 1943
spec 11256 17 11257
spec 11237 597 11258
spec 11221 590 11259
spec 11193 1 11260
* 941 446
s 11262
= 1006 11263
imp 11264 89
all 11265
imp 11266 89
* 1 11263
+ 11268 597
= 590 11269
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
imp 11267 11274
imp 11275 89
= 2472 941
imp 11277 89
all 11278
imp 11279 89
= 2705 905
imp 11281 89
all 11282
imp 11283 89
* 905 590
s 11285
= 7 11286
imp 11287 89
all 11288
imp 11289 89
* 1 11286
+ 11291 5
= 597 11292
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
imp 11290 11297
imp 11298 89
imp 11299 11191
imp 11284 11300
spec 10856 597 1943
spec 11301 590 11302
spec 92 1005 1943
mp 11280 11303 11304
mp 11276 11305 1943
mp 11166 11261 11306
= 169 503
imp 11308 89
all 11309
imp 11310 89
* 1 503
+ 11312 17
= 446 11313
imp 11314 89
all 11315
imp 11316 89
imp 11317 89
imp 11311 11318
imp 11319 89
subst 11320 5 597 1943 1943
mp 11154 11307 11321
subst 11141 590 1 11322 1943
subst 11124 597 5 11125 11323
mp 296 1943 11324
intro 11325
mp 10796 11105 11326
intro 11327
dne 11328
intro 11329
intro 11330
gen 11331
gen 11332
mp 9536 1943 11333
mp 10584 11334 1943
intro 11335
mp 10587 10794 11336
intro 11337
mp 10590 10751 11338
intro 11339
mp 10749 10750 11340
intro 11341
intro 11342
mp 10613 1943 1943
intro 11344
intro 11345
mp 10615 1943 11346
intro 11347
dne 11348
mp 10613 11343 11349
intro 11350
mp 10584 1943 1943
intro 11352
intro 11353
mp 10615 1943 11354
intro 11355
dne 11356
mp 10584 11351 11357
intro 11358
mp 10616 11359 1943
mp 10715 1943 11360
intro 11361
gen 11362
mp 10618 1943 11363
intro 11364
dne 11365
mp 10688 1943 11366
intro 11367
gen 11368
mp 10621 10661 11369
intro 11370
dne 11371
intro 11372
mp 754 1943 1943
intro 11374
intro 11375
mp 837 1943 11376
intro 11377
dne 11378
mp 754 11373 11379
intro 11380
mp 835 1943 1943
intro 11382
intro 11383
mp 837 1943 11384
intro 11385
dne 11386
mp 835 11381 11387
intro 11388
mp 838 1943 1943
intro 11390
intro 11391
mp 840 1943 11392
intro 11393
dne 11394
mp 838 11389 11395
intro 11396
mp 840 1943 10149
intro 11398
dne 11399
mp 258 11397 11400
intro 11401
mp 841 11402 1943
mp 10596 1943 11403
intro 11404
gen 11405
mp 843 1943 11406
intro 11407
dne 11408
mp 10569 1943 11409
intro 11410
gen 11411
mp 846 1943 11412
intro 11413
dne 11414
intro 11415
gen 11416
gen 11417
mp 889 10542 11418
intro 11419
* 380 597
s 11421
= 7 11422
imp 11423 89
all 11424
imp 11425 89
* 1 11422
+ 11427 5
= 765 11428
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
imp 11426 11433
imp 11434 89
imp 11435 89
all 11436
imp 807 89
all 11438
imp 11439 89
= 933 270
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
imp 268 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
all 11450
spec 417 590 1943
spec 11451 446 11452
spec 11440 5 11453
= 169 11422
imp 11455 89
all 11456
imp 11457 89
+ 11427 17
= 765 11459
imp 11460 89
all 11461
imp 11462 89
imp 11463 89
imp 11458 11464
imp 11465 89
* 636 765
s 11467
= 7 11468
imp 11469 89
all 11470
imp 11471 89
* 1 11468
+ 11473 5
= 798 11474
imp 11475 89
all 11476
imp 11477 89
imp 11478 89
imp 11472 11479
imp 11480 89
* 636 590
s 11482
= 169 11483
imp 11484 89
all 11485
imp 11486 89
* 1 11483
+ 11488 17
= 597 11489
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
imp 11487 11494
imp 11495 89
= 7 11483
imp 11497 89
all 11498
imp 11499 89
+ 11488 5
= 597 11501
imp 11502 89
all 11503
imp 11504 89
imp 11505 89
imp 11500 11506
imp 11507 89
imp 11508 104
imp 11496 11509
* 638 597
s 11511
= 169 11512
imp 11513 89
all 11514
imp 11515 89
* 1 11512
+ 11517 17
= 765 11518
imp 11519 89
all 11520
imp 11521 89
imp 11522 89
imp 11516 11523
imp 11524 89
= 7 11512
imp 11526 89
all 11527
imp 11528 89
+ 11517 5
= 765 11530
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
imp 11529 11535
imp 11536 89
imp 11537 104
imp 11525 11538
all 11539
* 380 765
s 11541
= 169 11542
imp 11543 89
all 11544
imp 11545 89
* 1 11542
+ 11547 17
= 798 11548
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
imp 11546 11553
imp 11554 89
= 7 11542
imp 11556 89
all 11557
imp 11558 89
+ 11547 5
= 798 11560
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
imp 11559 11565
imp 11566 89
imp 11567 104
imp 11555 11568
all 11569
all 11570
= 933 540
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
imp 538 11576
imp 11577 89
= 933 692
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
imp 691 11583
imp 11584 89
imp 11585 104
imp 11578 11586
all 11587
all 11588
all 11589
spec 705 446 1943
spec 11590 127 11591
spec 11571 17 11592
spec 11540 1 11593
spec 11510 5 11594
imp 11481 11508
imp 1395 11596
imp 758 10948
all 11598
spec 11599 17 1943
spec 11597 1 11600
mp 3197 11601 1943
mp 11435 11602 1943
mp 9864 11595 11603
mp 10037 11604 1943
subst 11481 1 5 11605 1943
mp 11466 1943 11606
intro 11607
gen 11608
mp 11437 11454 11609
intro 11610
dne 11611
intro 11612
intro 11613
intro 11614
gen 11615
gen 11616
gen 11617
gen 11618
gen 11619
gen 11620
gen 11621
mp 832 11420 11622
intro 11623
imp 445 365
imp 326 11625
all 11626
+ 446 17
+ 11628 1
= 11629 5
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
imp 11627 11634
imp 11635 89
imp 11636 89
imp 326 11637
imp 11638 89
imp 11639 89
all 11640
+ 1589 1
= 11642 5
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
imp 368 11647
imp 11648 89
imp 11649 89
imp 326 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
spec 378 113 1943
spec 11655 5 11656
imp 807 277
imp 1190 11658
all 11659
all 11660
imp 11661 89
imp 1243 11662
imp 11663 89
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
all 11668
imp 11669 89
imp 774 725
imp 758 11671
all 11672
all 11673
imp 11674 89
all 11675
= 2081 5
imp 11677 89
all 11678
imp 11679 89
imp 1969 365
imp 326 11681
all 11682
= 1013 5
imp 11684 89
all 11685
imp 11686 89
imp 807 725
imp 1190 11688
all 11689
all 11690
imp 11691 89
all 11692
imp 11693 89
imp 11687 11694
imp 11683 11695
imp 326 11696
imp 10947 725
imp 589 11698
all 11699
all 11700
imp 11701 89
all 11702
imp 11703 89
imp 10307 11704
imp 368 11705
imp 326 11706
all 11707
= 896 599
imp 11709 89
all 11710
imp 11711 89
imp 11712 89
imp 596 11713
imp 11714 89
imp 11715 725
imp 589 11716
all 11717
all 11718
imp 11719 89
all 11720
imp 11721 89
imp 9915 11722
imp 368 11723
imp 326 11724
all 11725
all 11726
spec 738 127 1943
spec 11727 112 11728
spec 11708 17 11729
spec 11697 1 11730
mp 326 11731 1943
mp 11627 11732 1943
= 2081 11628
imp 11734 89
all 11735
imp 11736 89
= 1013 1589
imp 11738 89
all 11739
imp 11740 89
imp 11646 11687
imp 11741 11742
= 2478 17
imp 11744 89
all 11745
imp 11746 89
imp 108 10307
imp 11747 11748
all 11749
spec 125 127 1943
spec 11750 6672 11751
spec 11743 1 11752
= 6672 6672
spec 11735 5 1943
refl 6672
law 11756
mp 11754 11755 11757
intro 11758
mp 11737 11753 11759
mp 11633 11760 1943
mp 11680 11733 11761
imp 10947 277
imp 972 11763
all 11764
all 11765
imp 11766 89
imp 3532 11767
imp 11768 89
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
all 11773
imp 11774 89
= 637 10500
imp 11776 89
all 11777
imp 11778 89
* 1 10500
+ 11780 127
= 5 11781
imp 11782 89
all 11783
imp 11784 89
imp 11785 89
imp 11779 11786
imp 11787 89
= 127 10602
imp 11789 89
all 11790
imp 11791 89
imp 11792 89
imp 10600 11793
imp 11794 89
= 112 10602
imp 11796 89
all 11797
imp 11798 89
imp 11799 89
imp 10600 11800
imp 11801 89
imp 11795 11802
imp 1190 11803
all 11804
all 11805
imp 11806 89
imp 11788 11807
imp 11808 89
imp 11809 89
all 11810
imp 1969 494
imp 326 11812
all 11813
= 8 590
imp 11815 89
all 11816
imp 11817 89
imp 11818 575
imp 326 11819
all 11820
* 848 127
s 11822
= 169 11823
imp 11824 89
all 11825
imp 11826 89
* 1 11823
+ 11828 17
= 5 11829
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
imp 11827 11834
imp 11835 89
= 446 599
imp 11837 89
all 11838
imp 11839 89
imp 11840 89
imp 596 11841
imp 11842 89
imp 11843 613
imp 972 11844
all 11845
all 11846
imp 11847 89
imp 11836 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
imp 361 11853
imp 11821 11854
imp 571 11855
imp 361 450
imp 326 11857
all 11858
= 5 10030
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
imp 10029 11864
imp 11865 89
= 590 767
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
imp 764 11871
imp 11872 89
= 112 767
imp 11874 89
all 11875
imp 11876 89
imp 11877 89
imp 764 11878
imp 11879 89
imp 11873 11880
imp 589 11881
all 11882
all 11883
imp 11884 89
imp 11866 11885
imp 11886 89
imp 11887 89
all 11888
imp 11889 89
imp 445 11890
imp 11859 11891
imp 441 11892
all 11893
spec 629 1 1943
spec 628 5 11895
spec 11894 112 11896
spec 11856 17 11897
mp 322 11898 1943
mp 11814 11899 1943
= 11642 17
imp 11901 89
all 11902
imp 11903 89
= 113 1589
imp 11905 89
all 11906
imp 11907 89
= 128 2274
imp 11909 89
all 11910
imp 11911 89
+ 2274 1
= 11913 5
imp 11914 89
all 11915
imp 11916 89
imp 11917 710
imp 11912 11918
= 2081 17
imp 11920 89
all 11921
imp 11922 89
imp 108 11680
imp 11923 11924
all 11925
spec 125 17 1943
spec 11926 11628 11927
spec 11919 5 11928
+ 17 446
= 11930 11628
spec 11906 446 1943
+ 1 112
= 113 11933
spec 15 17 1943
spec 11934 446 11935
mp 11931 11932 11936
intro 11937
mp 11908 11929 11938
mp 11904 11939 1943
mp 117 11900 11940
= 2074 1706
imp 11942 89
all 11943
imp 11944 89
+ 1711 590
= 17 11946
imp 11947 89
all 11948
imp 11949 89
imp 11950 89
imp 11945 11951
imp 11952 89
imp 10970 277
imp 1701 11954
all 11955
all 11956
imp 11957 89
imp 11953 11958
imp 11959 89
imp 11960 89
all 11961
imp 11962 89
imp 11963 89
all 11964
imp 11965 89
spec 11964 1 1943
imp 807 11802
imp 1190 11968
all 11969
all 11970
imp 11971 89
imp 11788 11972
imp 11973 89
spec 11770 17 1943
mp 11788 1943 1943
= 446 10879
imp 11977 89
all 11978
imp 11979 89
imp 11980 89
imp 10877 11981
imp 11982 89
= 127 10879
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
imp 10877 11988
imp 11989 89
imp 11983 11990
imp 9911 11991
= 446 767
imp 11993 89
all 11994
imp 11995 89
imp 11996 89
imp 764 11997
imp 11998 89
imp 11873 11999
imp 1701 12000
all 12001
spec 12002 5 1943
spec 11992 1 12003
mp 1190 12004 1943
* 380 798
s 12006
= 7 12007
imp 12008 89
all 12009
imp 12010 89
* 1 12007
+ 12012 5
= 933 12013
imp 12014 89
all 12015
imp 12016 89
imp 12017 89
imp 12011 12018
imp 12019 89
imp 12020 11983
imp 9911 12021
imp 10970 11873
imp 1701 12023
all 12024
spec 12025 5 1943
spec 12022 1 12026
mp 1190 12027 1943
mp 807 12028 1943
mp 11795 12005 12029
intro 12030
intro 12031
gen 12032
gen 12033
mp 11971 11976 12034
intro 12035
mp 11974 11975 12036
intro 12037
mp 11772 11967 12038
intro 12039
intro 12040
mp 11806 1943 1943
intro 12042
intro 12043
mp 11808 1943 12044
intro 12045
dne 12046
mp 11806 12041 12047
intro 12048
intro 11976
intro 12050
mp 11808 1943 12051
intro 12052
dne 12053
mp 11788 12049 12054
intro 12055
mp 11809 12056 1943
mp 11966 1943 12057
intro 12058
gen 12059
mp 11811 11941 12060
intro 12061
dne 12062
mp 11775 1943 12063
intro 12064
gen 12065
mp 11676 11762 12066
intro 12067
dne 12068
intro 12069
mp 11633 1943 1943
intro 12071
intro 12072
mp 11635 1943 12073
intro 12074
dne 12075
mp 11633 12070 12076
intro 12077
mp 11627 1943 1943
intro 12079
intro 12080
mp 11635 1943 12081
intro 12082
dne 12083
mp 11627 12078 12084
intro 12085
mp 11636 1943 1943
intro 12087
intro 12088
mp 11638 1943 12089
intro 12090
dne 12091
mp 11636 12086 12092
intro 12093
mp 326 1943 1943
intro 12095
intro 12096
mp 11638 1943 12097
intro 12098
dne 12099
mp 326 12094 12100
intro 12101
mp 11639 12102 1943
mp 11670 1943 12103
intro 12104
gen 12105
mp 11641 11657 12106
intro 12107
dne 12108
gen 12109
gen 12110
gen 12111
gen 12112
mp 791 11624 12113
intro 12114
= 169 127
imp 12116 89
all 12117
imp 12118 89
imp 774 11802
imp 12119 12120
all 12121
all 12122
imp 12123 89
all 12124
imp 12125 89
imp 361 12126
all 12127
spec 12127 5 1943
spec 92 5 1943
mp 3481 12129 12130
intro 12131
= 169 636
imp 12133 89
all 12134
imp 12135 89
imp 12136 12120
all 12137
all 12138
imp 12139 89
all 12140
imp 12141 89
imp 501 12142
imp 12127 12143
all 12144
= 2 17
imp 12146 89
all 12147
imp 12148 89
imp 262 726
all 12150
all 12151
imp 12152 89
all 12153
imp 12154 89
imp 12149 12155
ind 12127
= 0 270
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
imp 268 12162
imp 12163 89
imp 10609 12164
imp 262 12165
all 12166
all 12167
spec 12153 0 1943
= 740 0
imp 12170 89
all 12171
imp 12172 89
imp 97 3450
imp 12173 12174
spec 3459 0 3460
spec 12175 5 12176
mp 262 12177 1943
spec 97 5 1943
mp 12149 12178 12179
mp 3445 3446 12180
intro 12181
dne 12182
intro 12183
intro 12184
gen 12185
gen 12186
mp 12168 12169 12187
intro 12188
intro 12189
mp 12156 12157 12190
mp 361 1943 1943
= 169 638
imp 12193 89
all 12194
imp 12195 89
imp 807 613
imp 12196 12197
all 12198
all 12199
imp 12200 89
all 12201
imp 12202 89
imp 10886 89
all 12204
imp 774 89
all 12206
imp 12207 89
= 798 270
imp 12209 89
all 12210
imp 12211 89
imp 12212 89
imp 268 12213
imp 12214 89
imp 12215 89
all 12216
imp 12217 89
all 12218
spec 417 446 1943
spec 12219 127 12220
spec 12208 5 12221
imp 10947 11880
imp 852 12223
all 12224
all 12225
imp 12226 89
all 12227
imp 12228 89
* 636 446
s 12230
= 169 12231
imp 12232 89
all 12233
imp 12234 89
* 1 12231
+ 12236 17
= 5 12237
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
imp 12235 12242
imp 12243 89
imp 11999 11880
imp 758 12245
all 12246
all 12247
imp 12248 89
imp 12244 12249
imp 12250 89
imp 12251 89
all 12252
= 313 446
imp 12254 89
all 12255
imp 12256 89
= 59 590
imp 12258 89
all 12259
imp 12260 89
imp 1969 12261
imp 326 12262
all 12263
* 638 590
s 12265
= 169 12266
imp 12267 89
all 12268
imp 12269 89
* 1 12266
+ 12271 17
= 5 12272
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
imp 12270 12277
imp 12278 89
= 590 800
imp 12280 89
all 12281
imp 12282 89
imp 12283 89
imp 797 12284
imp 12285 89
= 112 800
imp 12287 89
all 12288
imp 12289 89
imp 12290 89
imp 797 12291
imp 12292 89
imp 12286 12293
imp 1190 12294
all 12295
all 12296
imp 12297 89
imp 12279 12298
imp 12299 89
imp 12300 89
all 12301
imp 12302 89
imp 1969 12303
imp 12264 12304
imp 12257 12305
= 313 590
imp 12307 89
all 12308
imp 12309 89
= 59 597
imp 12311 89
all 12312
imp 12313 89
imp 361 12314
imp 326 12315
all 12316
= 5 11459
imp 12318 89
all 12319
imp 12320 89
imp 12321 89
imp 11458 12322
imp 12323 89
= 597 10940
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
imp 10938 12329
imp 12330 89
= 112 10940
imp 12332 89
all 12333
imp 12334 89
imp 12335 89
imp 10938 12336
imp 12337 89
imp 12331 12338
imp 589 12339
all 12340
all 12341
imp 12342 89
imp 12324 12343
imp 12344 89
imp 12345 89
all 12346
imp 12347 89
imp 11818 12348
imp 12317 12349
imp 12310 12350
all 12351
= 765 599
imp 12353 89
all 12354
imp 12355 89
imp 12356 89
imp 596 12357
imp 12358 89
imp 12359 613
imp 589 12360
all 12361
all 12362
imp 12363 89
imp 585 12364
imp 12365 89
imp 12366 89
all 12367
imp 12368 89
imp 361 12369
imp 578 12370
imp 571 12371
all 12372
all 12373
spec 629 5 1943
spec 12374 112 12375
spec 12352 17 12376
spec 12306 1 12377
mp 441 12378 1943
= 8 597
imp 12380 89
all 12381
imp 12382 89
imp 12383 12261
imp 326 12384
spec 12385 1 1943
mp 326 12386 1943
= 128 590
imp 12388 89
all 12389
imp 12390 89
= 25 446
imp 12392 89
all 12393
imp 12394 89
imp 11680 108
imp 12395 12396
spec 125 1 1943
spec 124 112 12398
spec 12397 446 12399
mp 445 12400 1943
mp 12391 12401 1943
mp 11818 12387 12402
intro 12403
intro 12404
gen 12405
mp 453 12379 12406
= 2478 127
imp 12408 89
all 12409
imp 12410 89
imp 9915 108
imp 11087 12412
spec 124 590 12398
spec 12413 112 12414
* 636 597
s 12416
= 7 12417
imp 12418 89
all 12419
imp 12420 89
* 1 12417
+ 12422 5
= 765 12423
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
imp 12421 12428
imp 12429 89
= 8 765
imp 12431 89
all 12432
imp 12433 89
imp 12430 12434
= 8 798
imp 12436 89
all 12437
imp 12438 89
imp 807 12439
all 12440
= 8 933
imp 12442 89
all 12443
imp 12444 89
imp 11447 12445
all 12446
all 12447
spec 634 590 1943
spec 12448 446 12449
spec 12441 17 12450
spec 12435 1 12451
mp 10886 12452 1943
mp 12383 12415 12453
mp 12411 12454 1943
mp 445 12407 12455
imp 10970 12293
imp 5153 12457
all 12458
all 12459
imp 12460 89
all 12461
imp 12462 89
spec 12461 1 1943
= 5 446
imp 12465 89
= 740 597
imp 12467 89
all 12468
imp 12469 89
= 590 11560
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
imp 11559 12475
imp 12476 89
= 127 11560
imp 12478 89
all 12479
imp 12480 89
imp 12481 89
imp 11559 12482
imp 12483 89
imp 12477 12484
imp 12470 12485
= 446 10940
imp 12487 89
all 12488
imp 12489 89
imp 12490 89
imp 10938 12491
imp 12492 89
imp 12331 12493
imp 972 12494
all 12495
spec 12496 5 1943
spec 12486 1 12497
mp 758 12498 1943
* 380 933
s 12500
= 7 12501
imp 12502 89
all 12503
imp 12504 89
* 1 12501
+ 12506 5
= 896 12507
imp 12508 89
all 12509
imp 12510 89
imp 12511 89
imp 12505 12512
imp 12513 89
imp 12514 12477
imp 12470 12515
imp 10994 12331
imp 972 12517
all 12518
spec 12519 5 1943
spec 12516 1 12520
mp 758 12521 1943
mp 10947 12522 1943
mp 11999 12499 12523
intro 12524
spec 11090 446 11091
spec 11097 446 11098
mp 852 12527 1943
mp 3233 12526 12528
mp 12466 12529 1943
mp 758 12525 12530
mp 11880 1943 12531
intro 12532
* 6 765
s 12534
= 169 12535
imp 12536 89
all 12537
imp 12538 89
* 1 12535
+ 12540 17
= 127 12541
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
imp 12539 12546
imp 12547 89
subst 2917 5 446 1943 3188
* 848 798
s 12550
= 7 12551
imp 12552 89
all 12553
imp 12554 89
* 1 12551
+ 12556 5
= 933 12557
imp 12558 89
all 12559
imp 12560 89
imp 12561 89
imp 12555 12562
imp 12563 89
* 1005 765
s 12565
= 7 12566
imp 12567 89
all 12568
imp 12569 89
* 1 12566
+ 12571 5
= 127 12572
imp 12573 89
all 12574
imp 12575 89
imp 12576 89
imp 12570 12577
imp 12578 89
= 637 12551
imp 12580 89
all 12581
imp 12582 89
+ 12556 127
= 933 12584
imp 12585 89
all 12586
imp 12587 89
imp 12588 89
imp 12583 12589
imp 12590 89
* 1005 933
s 12592
= 904 12593
imp 12594 89
all 12595
imp 12596 89
* 1 12593
+ 12598 446
= 896 12599
imp 12600 89
all 12601
imp 12602 89
imp 12603 89
imp 12597 12604
imp 12605 89
= 7 12593
imp 12607 89
all 12608
imp 12609 89
+ 12598 5
= 896 12611
imp 12612 89
all 12613
imp 12614 89
imp 12615 89
imp 12610 12616
imp 12617 89
imp 12618 3936
imp 12606 12619
* 941 896
s 12621
= 169 12622
imp 12623 89
all 12624
imp 12625 89
* 1 12622
+ 12627 17
= 1065 12628
imp 12629 89
all 12630
imp 12631 89
imp 12632 89
imp 12626 12633
imp 12634 89
= 7 12622
imp 12636 89
all 12637
imp 12638 89
+ 12627 5
= 1065 12640
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
imp 12639 12645
imp 12646 89
imp 12647 104
imp 12635 12648
all 12649
* 380 1065
s 12651
= 169 12652
imp 12653 89
all 12654
imp 12655 89
* 1 12652
+ 12657 17
= 1028 12658
imp 12659 89
all 12660
imp 12661 89
imp 12662 89
imp 12656 12663
imp 12664 89
= 7 12652
imp 12666 89
all 12667
imp 12668 89
+ 12657 5
= 1028 12670
imp 12671 89
all 12672
imp 12673 89
imp 12674 89
imp 12669 12675
imp 12676 89
imp 12677 104
imp 12665 12678
all 12679
all 12680
= 1057 540
imp 12682 89
all 12683
imp 12684 89
imp 12685 89
imp 538 12686
imp 12687 89
= 1057 692
imp 12689 89
all 12690
imp 12691 89
imp 12692 89
imp 691 12693
imp 12694 89
imp 12695 104
imp 12688 12696
all 12697
all 12698
all 12699
spec 705 798 1943
spec 12700 765 12701
spec 12681 446 12702
spec 12650 112 12703
spec 12620 1 12704
mp 12591 12705 1943
mp 12564 12706 1943
subst 12579 112 1 12707 1943
intro 12708
* 6 933
s 12710
= 169 12711
imp 12712 89
all 12713
imp 12714 89
* 1 12711
+ 12716 17
= 896 12717
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
imp 12715 12722
imp 12723 89
subst 9144 446 5 12549 9205
subst 12724 5 446 12725 1943
mp 12564 12709 12726
subst 12548 446 5 12549 12727
mp 11880 1943 12728
intro 12729
mp 12466 12533 12730
intro 12731
dne 12732
intro 12733
intro 12734
gen 12735
gen 12736
mp 12226 12464 12737
intro 12738
intro 12739
mp 12248 1943 1943
intro 12741
intro 12742
mp 12250 1943 12743
intro 12744
dne 12745
mp 12248 12740 12746
intro 12747
mp 12244 1943 1943
intro 12749
intro 12750
mp 12250 1943 12751
intro 12752
dne 12753
mp 12244 12748 12754
intro 12755
mp 12251 12756 1943
mp 12463 1943 12757
intro 12758
gen 12759
mp 12253 12456 12760
intro 12761
dne 12762
mp 12229 1943 12763
intro 12764
gen 12765
mp 12205 12222 12766
intro 12767
dne 12768
mp 12203 1943 12769
intro 12770
gen 12771
mp 12125 12192 12772
intro 12773
dne 12774
intro 12775
= 25 168
imp 12777 89
all 12778
imp 12779 89
imp 186 108
imp 12780 12781
spec 124 193 12398
spec 12782 17 12783
spec 102 1 1943
mp 102 12784 12785
mp 501 12786 1943
mp 361 12776 12787
intro 12788
intro 12789
gen 12790
mp 12145 12191 12791
mp 12128 12132 12792
intro 12793
intro 12794
intro 12795
gen 12796
gen 12797
gen 12798
gen 12799
mp 739 12115 12800
intro 12801
+ 548 5
= 12803 446
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
imp 691 12808
imp 12809 89
+ 548 17
= 12811 446
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
imp 538 12816
imp 12817 89
= 740 12231
imp 12819 89
all 12820
imp 12821 89
* 12231 1
+ 12823 112
= 12824 590
imp 12825 89
all 12826
imp 12827 89
imp 12828 89
imp 12822 12829
imp 12830 89
= 7 12231
imp 12832 89
all 12833
imp 12834 89
+ 12823 5
= 12836 590
imp 12837 89
all 12838
imp 12839 89
imp 12840 89
imp 12835 12841
imp 12842 89
imp 12843 3030
imp 12831 12844
* 12266 1
+ 12846 17
= 12847 597
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
imp 12270 12852
imp 12853 89
= 7 12266
imp 12855 89
all 12856
imp 12857 89
+ 12846 5
= 12859 597
imp 12860 89
all 12861
imp 12862 89
imp 12863 89
imp 12858 12864
imp 12865 89
imp 12866 104
imp 12854 12867
all 12868
= 662 765
imp 12870 89
all 12871
imp 12872 89
imp 12873 89
imp 661 12874
imp 12875 89
= 386 765
imp 12877 89
all 12878
imp 12879 89
imp 12880 89
imp 384 12881
imp 12882 89
imp 12883 104
imp 12876 12884
all 12885
all 12886
spec 681 127 1943
spec 12887 263 12888
spec 12869 5 12889
spec 12845 1 12890
+ 12236 5
= 590 12892
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
imp 12835 12897
imp 12898 89
imp 12899 12843
* 592 1
+ 12901 5
= 12902 597
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
imp 596 12907
imp 12908 89
imp 606 12909
all 12910
= 765 270
imp 12912 89
all 12913
imp 12914 89
imp 12915 89
imp 268 12916
imp 12917 89
= 400 765
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
imp 268 12923
imp 12924 89
imp 12918 12925
all 12926
all 12927
spec 686 127 1943
spec 12928 112 12929
spec 12911 17 12930
spec 12900 5 12931
mp 547 12932 1943
mp 12818 12891 12933
spec 12900 1 12931
mp 699 12935 1943
mp 12810 12934 12936
intro 12937
intro 12938
gen 12939
gen 12940
gen 12941
gen 12942
gen 12943
mp 706 12802 12944
intro 12945
mp 268 1943 1943
intro 12947
intro 12948
mp 276 1943 12949
intro 12950
dne 12951
mp 268 1943 12952
mp 274 1943 1943
intro 12954
intro 12955
mp 276 1943 12956
intro 12957
dne 12958
spec 12813 1 1943
* 506 5
+ 12961 17
= 12962 1
subst 9209 127 270 1943 9348
= 12962 42
= 548 539
spec 66 264 1943
spec 12966 1 12967
refl 400
law 12969
subst 12965 399 269 12968 12970
subst 12963 270 127 12964 12971
mp 401 12960 12972
intro 12973
mp 12815 1943 12974
intro 12975
gen 12976
mp 273 12959 12977
intro 12978
dne 12979
mp 404 12953 12980
intro 12981
intro 12982
gen 12983
gen 12984
gen 12985
gen 12986
mp 687 12946 12987
intro 12988
imp 648 89
all 12990
+ 643 17
= 644 12992
= 9324 11933
imp 12994 3820
spec 9332 17 9333
spec 12995 643 12996
+ 6512 127
= 12998 1
+ 5342 112
+ 6512 112
= 13000 13001
imp 361 3030
imp 121 13003
spec 214 5 1943
spec 13004 1 13005
= 740 638
imp 13007 89
all 13008
imp 13009 89
= 637 848
imp 13011 89
all 13012
imp 13013 89
+ 1194 112
= 13015 590
+ 5342 127
= 13017 590
imp 13018 204
imp 13016 13019
imp 13014 13020
= 904 1005
imp 13022 89
all 13023
imp 13024 89
+ 976 127
= 13026 597
+ 6915 446
= 13028 597
imp 13029 204
imp 13027 13030
imp 13025 13031
all 13032
= 2074 941
imp 13034 89
all 13035
imp 13036 89
+ 1705 446
= 13038 765
+ 6755 17
= 13040 765
imp 13041 204
imp 13039 13042
imp 13037 13043
all 13044
all 13045
+ 942 112
= 13047 798
* 941 1
+ 13049 17
= 13050 798
imp 13051 204
imp 13048 13052
imp 2812 13053
all 13054
all 13055
all 13056
= 644 933
= 647 933
imp 13059 204
imp 13058 13060
imp 642 13061
all 13062
all 13063
all 13064
all 13065
spec 656 446 1943
spec 13066 127 13067
spec 13057 17 13068
spec 13046 112 13069
spec 13033 1 13070
spec 13021 5 13071
mp 13010 13072 1943
mp 648 13073 1943
mp 645 13074 1943
mp 108 13006 13075
= 12998 590
= 13000 590
imp 13078 361
imp 13077 13079
imp 2236 13080
+ 976 446
= 13082 597
+ 6915 127
= 13084 597
imp 13085 204
imp 13083 13086
imp 2404 13087
all 13088
+ 1705 590
= 13090 765
imp 13091 13042
imp 2637 13092
all 13093
all 13094
spec 13057 112 13068
spec 13095 17 13096
spec 13089 5 13097
spec 13081 1 13098
mp 642 13099 1943
mp 645 13100 1943
mp 648 13101 1943
mp 204 13076 13102
subst 2917 5 1 13103 3188
subst 3191 1 5 13104 3275
refl 12992
law 13106
subst 13002 5 1 13105 13107
= 1 13015
refl 647
law 13110
subst 13109 647 446 1943 13111
subst 9193 647 12992 13108 13112
subst 12999 446 12992 13113 1943
mp 12993 12997 13114
mp 1944 1943 13115
intro 13116
gen 13117
mp 12991 1943 13118
intro 13119
dne 13120
mp 37 1943 13121
intro 13122
gen 13123
mp 665 1943 13124
intro 13125
dne 13126
intro 13127
mp 673 1943 1943
intro 13129
intro 13130
mp 675 1943 13131
intro 13132
dne 13133
mp 673 13128 13134
intro 13135
mp 384 1943 1943
intro 13137
intro 13138
mp 675 1943 13139
intro 13140
dne 13141
mp 384 13136 13142
intro 13143
mp 676 13144 1943
intro 13145
mp 666 1943 1943
intro 13147
intro 13148
mp 668 1943 13149
intro 13150
dne 13151
mp 666 13146 13152
intro 13153
mp 661 1943 1943
intro 13155
intro 13156
mp 668 1943 13157
intro 13158
dne 13159
mp 661 13154 13160
intro 13161
mp 669 13162 1943
intro 13163
intro 13164
gen 13165
gen 13166
gen 13167
gen 13168
mp 682 12989 13169
intro 13170
s 12998
+ 13172 1
= 13173 12998
imp 13174 89
all 13175
imp 13176 89
spec 181 644 1943
+ 13015 1
= 13179 12998
imp 13180 89
all 13181
imp 13182 89
= 13173 13015
imp 13184 89
all 13185
imp 13186 89
+ 6515 446
s 13188
+ 13189 1
+ 6511 127
= 13190 13191
imp 13192 89
all 13193
imp 13194 89
+ 13191 1
= 13196 5
imp 13197 89
all 13198
imp 13199 89
= 13190 5
imp 13201 89
all 13202
imp 13203 89
imp 13200 13204
imp 13195 13205
* 1005 127
+ 13207 590
s 13208
+ 13209 1
= 13210 17
imp 13211 89
all 13212
imp 13213 89
= 13210 5
imp 13215 89
all 13216
imp 13217 89
imp 108 13218
imp 13214 13219
all 13220
s 644
spec 125 13222 1943
spec 13221 647 13223
spec 13206 644 13224
+ 6512 638
+ 13226 1
= 13227 13015
imp 13228 89
all 13229
imp 13230 89
= 13173 13226
imp 13232 89
all 13233
imp 13234 89
+ 6515 848
= 13190 13236
imp 13237 89
all 13238
imp 13239 89
+ 13236 1
= 13241 5
imp 13242 89
all 13243
imp 13244 89
imp 13245 13204
imp 13240 13246
+ 643 636
spec 13221 13248 13223
spec 13247 647 13249
+ 6512 636
+ 13251 1
= 13252 13226
imp 13253 89
all 13254
imp 13255 89
= 13173 13251
imp 13257 89
all 13258
imp 13259 89
+ 6515 638
= 13190 13261
imp 13262 89
all 13263
imp 13264 89
+ 13261 1
= 13266 5
imp 13267 89
all 13268
imp 13269 89
imp 13270 13204
imp 13265 13271
+ 643 380
spec 13221 13273 13223
spec 13272 13248 13274
= 13222 13273
= 13172 1
imp 13277 13204
spec 110 13222 1943
spec 13278 13273 13279
= 1 13251
addS 643 112
law 13282
refl 13273
law 13284
subst 13281 13273 13222 13283 13285
mp 13276 13280 13286
mp 13260 13275 13287
+ 6512 1
= 13289 6512
imp 13290 89
all 13291
imp 13292 89
+ 6515 1
= 13294 6515
imp 13295 89
all 13296
imp 13297 89
+ 6515 5
= 13266 13299
imp 13300 89
all 13301
imp 13302 89
imp 1964 13303
imp 13298 13304
+ 13207 1
= 13306 13207
imp 13307 89
all 13308
imp 13309 89
+ 13207 17
+ 13311 1
+ 13207 5
= 13312 13313
imp 13314 89
all 13315
imp 13316 89
imp 108 13317
imp 13310 13318
all 13319
+ 11262 1
= 13321 112
imp 13322 89
all 13323
imp 13324 89
+ 11262 17
+ 13326 1
= 13327 135
imp 13328 89
all 13329
imp 13330 89
imp 108 13331
imp 13325 13332
all 13333
all 13334
spec 144 643 1943
spec 13335 643 13336
spec 13320 380 13337
spec 13305 636 13338
spec 92 643 1943
mp 13293 13339 13340
mp 642 13341 1943
mp 13256 13288 13342
mp 13235 13250 13343
+ 1194 1
= 13345 13015
imp 13346 89
all 13347
imp 13348 89
= 13227 1194
imp 13350 89
all 13351
imp 13352 89
= 13241 6511
imp 13354 89
all 13355
imp 13356 89
+ 6511 1
= 13358 5
imp 13359 89
all 13360
imp 13361 89
imp 13362 13245
imp 13357 13363
+ 13207 1005
+ 13365 1
= 13366 17
imp 13367 89
all 13368
imp 13369 89
= 13366 5
imp 13371 89
all 13372
imp 13373 89
imp 108 13374
imp 13370 13375
all 13376
spec 125 13248 1943
spec 13377 646 13378
spec 13364 647 13379
* 638 168
+ 13381 1
= 13382 1194
imp 13383 89
all 13384
imp 13385 89
= 13227 13381
imp 13387 89
all 13388
imp 13389 89
* 848 380
= 13241 13391
imp 13392 89
all 13393
imp 13394 89
+ 13391 1
= 13396 5
imp 13397 89
all 13398
imp 13399 89
imp 13400 13245
imp 13395 13401
* 636 6
spec 13377 13403 13378
spec 13402 646 13404
= 13248 13403
= 13226 1
imp 13407 13245
spec 110 13248 1943
spec 13408 13403 13409
= 1 13381
mulS 636 5
law 13412
refl 13403
law 13414
subst 13411 13403 13248 13413 13415
mp 13406 13410 13416
mp 13390 13405 13417
= 13396 976
imp 13419 89
all 13420
imp 13421 89
imp 3450 13422
imp 10074 13423
= 1006 1005
imp 13425 89
all 13426
imp 13427 89
+ 5345 1
= 13429 1705
imp 13430 89
all 13431
imp 13432 89
imp 108 13433
imp 13428 13434
all 13435
= 2472 112
imp 13437 89
all 13438
imp 13439 89
* 941 17
+ 13441 1
= 13442 148
imp 13443 89
all 13444
imp 13445 89
imp 108 13446
imp 13440 13447
all 13448
all 13449
spec 157 636 1943
spec 13450 636 13451
spec 13436 6 13452
spec 13424 1 13453
mp 10070 13454 10108
mp 186 13455 1943
mp 13386 13418 13456
mp 13353 13380 13457
= 647 647
spec 13347 17 1943
mp 13459 13460 13111
intro 13461
mp 13349 13458 13462
mp 13231 13344 13463
mp 13187 13225 13464
= 647 644
= 13015 1
imp 13467 13200
spec 110 647 1943
spec 13468 644 13469
= 1 12998
refl 644
law 13472
subst 13471 644 446 1943 13473
subst 13467 446 644 13474 1943
mp 13466 13470 13475
mp 13183 13465 13476
mp 13177 13178 13477
intro 13478
imp 204 89
spec 236 1 1943
spec 235 5 13481
mp 13480 13482 1943
mp 186 13479 13483
intro 13484
dne 13485
intro 13486
intro 13487
intro 13488
gen 13489
gen 13490
gen 13491
gen 13492
gen 13493
gen 13494
mp 657 13171 13495
intro 13496
+ 5 269
= 13498 127
spec 12393 269 1943
* 5 506
+ 17 13501
= 13502 1
= 25 42
spec 15 5 1943
spec 13504 269 13505
subst 13503 270 127 12964 13506
mp 13499 13500 13507
intro 13508
mp 12395 1943 13509
intro 13510
gen 13511
mp 273 12959 13512
intro 13513
dne 13514
intro 13515
gen 13516
gen 13517
gen 13518
gen 13519
mp 635 13497 13520
intro 13521
* 6 446
s 13523
* 13524 1
* 12231 17
s 13526
= 13525 13527
imp 13528 89
all 13529
imp 13530 89
imp 3159 13531
all 13532
imp 13533 89
all 13534
imp 204 450
imp 326 13536
all 13537
* 6 590
s 13539
* 13540 1
* 10873 17
s 13542
= 13541 13543
imp 13544 89
all 13545
imp 13546 89
imp 501 13547
all 13548
imp 13549 89
all 13550
imp 13551 89
imp 13538 13552
imp 441 13553
spec 520 17 1943
spec 13554 5 13555
mp 571 13556 1943
mp 578 13557 1943
+ 12236 112
= 5 13559
imp 13560 89
all 13561
imp 13562 89
imp 13563 89
imp 12822 13564
imp 13565 89
imp 774 11880
imp 758 13567
all 13568
all 13569
imp 13570 89
imp 13566 13571
imp 13572 89
imp 13573 89
all 13574
imp 13575 89
s 12961
* 505 446
+ 13578 17
* 13577 13579
+ 446 13580
= 13581 540
imp 13582 89
all 13583
imp 13584 89
imp 13585 89
imp 538 13586
imp 13587 89
* 12266 112
s 13589
* 12265 597
+ 13591 127
* 13590 13592
+ 597 13593
= 13594 599
imp 13595 89
all 13596
imp 13597 89
imp 13598 89
imp 596 13599
imp 13600 89
imp 606 13601
imp 589 13602
all 13603
all 13604
imp 13605 89
imp 13588 13606
imp 13607 89
s 399
* 263 127
+ 13610 5
* 13609 13611
+ 127 13612
spec 13574 13613 1943
= 25 505
imp 13615 89
all 13616
imp 13617 89
imp 121 11096
spec 175 5 1943
spec 13619 263 13620
= 128 505
imp 13622 89
all 13623
imp 13624 89
= 25 127
imp 13626 89
all 13627
imp 13628 89
= 113 446
imp 13630 89
all 13631
imp 13632 89
imp 11680 121
imp 13633 13634
= 128 17
imp 13636 89
all 13637
imp 13638 89
imp 108 710
imp 13639 13640
all 13641
spec 125 5 1943
spec 13642 112 13643
spec 13635 263 13644
mp 13629 13645 1943
+ 10772 1
= 13647 505
imp 13648 89
all 13649
imp 13650 89
= 128 10772
imp 13652 89
all 13653
imp 13654 89
* 51 446
= 2081 13656
imp 13657 89
all 13658
imp 13659 89
+ 13656 1
= 13661 5
imp 13662 89
all 13663
imp 13664 89
imp 13665 11680
imp 13660 13666
= 1013 17
imp 13668 89
all 13669
imp 13670 89
imp 108 11687
imp 13671 13672
all 13673
spec 125 112 1943
spec 13674 6540 13675
spec 13667 263 13676
= 112 6540
imp 3936 11680
spec 110 112 1943
spec 13679 6540 13680
= 1 10772
spec 56 112 1943
refl 6540
law 13684
subst 13682 6540 112 13683 13685
mp 13678 13681 13686
mp 13655 13677 13687
= 13661 643
imp 13689 89
all 13690
imp 13691 89
imp 11680 13692
imp 5203 13693
= 313 638
imp 13695 89
all 13696
imp 13697 89
+ 6537 1
= 13699 1194
imp 13700 89
all 13701
imp 13702 89
imp 108 13703
imp 13698 13704
all 13705
= 13699 148
imp 13707 89
all 13708
imp 13709 89
imp 108 13710
imp 571 13711
all 13712
all 13713
spec 157 51 1943
spec 13714 168 13715
spec 13706 112 13716
spec 13694 112 13717
mp 5199 13718 5212
spec 92 112 1943
mp 2982 13719 13720
mp 13651 13688 13721
mp 13625 13646 13722
mp 13618 13621 13723
mp 538 1943 13724
* 1 13611
+ 13726 127
* 13727 264
+ 13728 5
= 13613 13729
spec 13583 13727 1943
s 548
* 13732 13579
+ 446 13733
* 1 13579
+ 13735 446
* 13736 506
+ 13737 17
= 13734 13738
s 12823
* 12230 590
+ 13741 5
* 13740 13742
+ 590 13743
* 1 13742
+ 13745 590
* 13746 12231
+ 13747 5
= 13744 13748
all 13749
s 12846
* 12265 17
+ 13752 5
* 13751 13753
+ 17 13754
* 1 13753
+ 13756 17
* 13757 12266
+ 13758 5
= 13755 13759
all 13760
all 13761
spec 533 263 1943
spec 13762 127 13763
spec 13750 5 13764
spec 13739 1 13765
mp 13730 13731 13766
intro 13767
mp 13585 13725 13768
intro 13769
mp 13588 1943 13770
= 12901 13593
imp 13772 89
all 13773
imp 13774 89
* 11422 1
= 13776 5
imp 13777 89
all 13778
imp 13779 89
+ 765 5
= 13781 11459
imp 13782 89
all 13783
imp 13784 89
imp 13785 89
imp 11458 13786
imp 13787 89
imp 13780 13788
imp 11466 13789
+ 13741 112
* 13527 13791
= 169 11468
imp 13793 89
all 13794
imp 13795 89
+ 11473 17
= 798 13797
imp 13798 89
all 13799
imp 13800 89
imp 13801 89
imp 13796 13802
imp 13803 89
* 11468 1
= 13805 5
imp 13806 89
all 13807
imp 13808 89
+ 798 5
= 13810 13797
imp 13811 89
all 13812
imp 13813 89
imp 13814 89
imp 13796 13815
imp 13816 89
imp 13809 13817
imp 13804 13818
all 13819
= 169 12007
imp 13821 89
all 13822
imp 13823 89
+ 12012 17
= 933 13825
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
imp 13824 13830
imp 13831 89
* 12007 1
= 13833 5
imp 13834 89
all 13835
imp 13836 89
+ 933 5
= 13838 13825
imp 13839 89
all 13840
imp 13841 89
imp 13842 89
imp 13824 13843
imp 13844 89
imp 13837 13845
imp 13832 13846
all 13847
all 13848
= 896 540
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
imp 538 13854
imp 13855 89
+ 896 5
= 13857 540
imp 13858 89
all 13859
imp 13860 89
imp 13861 89
imp 538 13862
imp 13863 89
imp 552 13864
imp 13856 13865
all 13866
all 13867
all 13868
spec 566 590 1943
spec 13869 446 13870
spec 13849 5 13871
spec 13820 1 13872
spec 13790 13792 13873
mp 606 13874 1943
= 12901 13590
imp 13876 89
all 13877
imp 13878 89
* 848 597
s 13880
* 13881 127
s 13882
= 13776 13883
imp 13884 89
all 13885
imp 13886 89
* 13883 5
= 13776 13888
imp 13889 89
all 13890
imp 13891 89
imp 13887 13892
= 13805 17
imp 13894 89
all 13895
imp 13896 89
= 13805 69
imp 13898 89
all 13899
imp 13900 89
imp 13897 13901
all 13902
spec 346 13524 1943
spec 13903 13527 13904
spec 13893 13791 13905
= 7 590
imp 13907 89
all 13908
imp 13909 89
* 6 597
s 13911
* 13912 1
= 13913 13883
imp 13914 89
all 13915
imp 13916 89
imp 13910 13917
spec 13918 5 1943
mp 589 13919 1943
mp 13879 13906 13920
mp 13775 13875 13921
intro 13922
intro 13923
gen 13924
gen 13925
mp 13605 13771 13926
intro 13927
mp 13608 13614 13928
intro 13929
mp 13576 1943 13930
intro 13931
gen 13932
mp 13535 13558 13933
intro 13934
dne 13935
intro 13936
intro 13937
intro 13938
gen 13939
gen 13940
gen 13941
gen 13942
mp 630 13522 13943
intro 13944
mp 538 1943 1943
intro 13946
intro 13947
mp 546 1943 13948
intro 13949
dne 13950
mp 538 1943 13951
mp 544 1943 1943
intro 13953
intro 13954
mp 546 1943 13955
intro 13956
dne 13957
+ 590 17
= 13959 13559
imp 13960 89
all 13961
imp 13962 89
= 12823 17
imp 13964 89
all 13965
+ 12271 127
= 1285 13967
imp 13968 89
all 13969
imp 13970 89
* 8 12231
+ 13972 112
= 13959 13973
spec 13969 8 1943
* 18 12266
+ 13976 127
= 11933 13977
* 5 12231
+ 13979 112
subst 9031 590 13980 1943 9140
* 17 12266
+ 13982 127
+ 13983 1
= 13984 13977
* 12266 5
= 1 13986
refl 12823
law 13988
subst 13987 12823 17 1943 13989
subst 1975 17 12823 13990 1977
+ 13983 13986
= 13992 1
* 1 7184
+ 3962 112
+ 7185 13995
+ 5 13996
+ 7713 13997
+ 13994 13998
+ 1 13999
= 1 13977
= 13977 1
+ 7185 3962
+ 5 14003
+ 7713 14004
+ 13994 14005
+ 1 14006
+ 14007 112
+ 7205 3964
+ 17 14009
+ 5028 14010
+ 8421 14011
+ 5 14012
+ 14013 127
= 14014 1
+ 14006 112
+ 1 14016
+ 14012 127
+ 5 14018
= 14019 8
= 14018 1
+ 14005 112
+ 13994 14022
+ 14011 127
+ 8421 14024
+ 8421 1
= 14025 14026
= 14024 1
+ 14004 112
+ 7713 14029
+ 14010 127
+ 5028 14031
+ 5028 1
= 14032 14033
= 14031 1
+ 14003 112
+ 5 14036
+ 14009 127
+ 17 14038
= 14039 25
+ 14009 1
+ 3964 1
+ 7205 14042
= 14041 14043
+ 7342 5
+ 14045 1
+ 7342 8
= 14046 14047
all 14048
spec 23 7185 1943
spec 14049 3962 14050
spec 14044 112 14051
refl 14037
law 14053
subst 14040 14036 13996 14052 14054
+ 14010 1
+ 17 14041
= 14056 14057
+ 112 8
= 159 14059
all 14060
spec 23 5 1943
spec 14061 14003 14062
spec 14058 112 14063
subst 14035 14037 13997 14055 14064
refl 14030
law 14066
subst 14034 14029 13997 14065 14067
+ 14011 1
+ 5028 14056
= 14069 14070
+ 5030 5
+ 14072 1
+ 5030 8
= 14073 14074
all 14075
spec 23 7713 1943
spec 14076 14004 14077
spec 14071 112 14078
subst 14028 14030 13998 14068 14079
refl 14023
law 14081
subst 14027 14022 13998 14080 14082
+ 14012 1
+ 8421 14069
= 14084 14085
+ 8428 5
+ 14087 1
+ 8428 8
= 14088 14089
all 14090
spec 23 13994 1943
spec 14091 14005 14092
spec 14086 112 14093
subst 14021 14023 13999 14083 14094
refl 14017
law 14096
subst 14020 14016 13999 14095 14097
+ 14013 1
+ 5 14084
= 14099 14100
spec 23 1 1943
spec 22 14006 14102
spec 14101 112 14103
subst 14015 14017 14000 14098 14104
= 13977 9324
= 13976 1
+ 7184 446
+ 51 14108
* 13 14109
+ 5 17
+ 7176 590
+ 51 14112
* 14111 14113
= 14114 1
+ 13994 7713
+ 1 14116
+ 14117 14004
+ 8421 5028
+ 5 14119
+ 14120 14010
= 14121 1
+ 14116 14004
+ 1 14123
+ 14119 14010
+ 5 14125
= 14126 8
+ 14119 1
+ 8421 14033
= 14128 14129
spec 14091 7713 14092
spec 14130 14004 14131
refl 14124
law 14133
subst 14127 14123 14006 14132 14134
+ 14120 1
+ 5 14128
= 14136 14137
spec 22 14116 14102
spec 14138 14004 14139
subst 14122 14124 14007 14135 14140
* 1 14109
* 5 14109
+ 14142 14143
* 5 14113
* 17 14113
+ 14145 14146
= 14147 1
+ 14117 14143
+ 14120 14146
= 14150 14136
= 14146 1
* 5 14108
+ 3774 14153
* 17 51
* 17 14112
+ 14155 14156
= 14157 1
+ 5 14153
+ 17 14156
= 14160 25
+ 7176 1
* 17 14162
+ 7205 70
= 14163 14164
spec 8369 7184 8370
spec 14165 446 14166
refl 14159
law 14168
subst 14161 14153 14003 14167 14169
+ 1 14156
= 14157 14171
spec 53 5 1943
refl 14154
law 14174
subst 14172 3774 5 14173 14175
subst 14158 14159 14004 14170 14176
* 17 313
+ 14155 70
= 14178 14179
spec 8369 51 8370
spec 14180 14108 14181
subst 14152 14154 14004 14177 14182
refl 14149
law 14184
subst 14151 14143 14004 14183 14185
+ 1 14146
= 14147 14187
= 14145 1
* 1 14108
+ 52 14190
* 5 14112
+ 3774 14192
= 14193 1
+ 1 14190
+ 5 14192
= 14196 8
* 5 14162
+ 8421 59
= 14198 14199
spec 74 1 1943
spec 73 7184 14201
spec 14200 446 14202
refl 14195
law 14204
subst 14197 14190 14116 14203 14205
+ 1 14192
= 14193 14207
refl 14191
law 14209
subst 14208 52 1 3777 14210
subst 14194 14195 14117 14206 14211
* 5 313
+ 3774 59
= 14213 14214
spec 73 51 14201
spec 14215 14108 14216
subst 14189 14191 14117 14212 14217
refl 14144
law 14219
subst 14188 14142 14117 14218 14220
subst 14148 14149 14118 14186 14221
* 14111 1
+ 59 70
= 14223 14224
spec 80 1 1943
spec 79 5 14226
spec 14225 14109 14227
subst 14115 14144 14118 14222 14228
subst 14115 14118 14007 14141 14229
* 13 12231
* 14111 12266
= 14232 14223
= 12266 1
+ 14108 51
+ 14112 51
= 14236 1
+ 7184 6310
+ 7176 313
+ 51 14162
= 14239 14240
+ 7207 8
+ 7207 1
+ 5 14243
= 14242 14244
all 14245
spec 34 7184 1943
spec 14246 51 14247
spec 14241 446 14248
+ 7184 6339
+ 7176 6205
= 14251 14162
refl 14250
law 14253
subst 14252 6339 6310 6342 14254
+ 14112 1
+ 7176 1013
= 14256 14257
+ 7207 5
+ 14259 1
= 14260 14242
all 14261
spec 23 7184 1943
spec 14262 446 14263
spec 14258 51 14264
subst 14237 14250 14238 14255 14265
subst 14237 14238 14109 14249 14266
s 14108
= 1 14236
+ 14108 0
s 14270
+ 14112 0
s 14272
= 14273 193
add0 14108
law 14275
refl 14271
law 14277
subst 14274 14270 14108 14276 14278
addS 14108 0
law 14280
subst 14237 14271 14268 14279 14281
refl 14235
law 14283
subst 14269 14235 14268 14282 14284
= 12266 193
= 12265 1
+ 51 127
* 14288 446
* 6310 590
= 14290 1
+ 446 7184
spec 6340 7184 6341
+ 13656 7184
* 51 590
+ 14295 7176
+ 1 7176
= 14296 14297
spec 56 446 1943
refl 14294
law 14300
subst 14298 13656 446 14299 14301
= 8376 8378
spec 6601 127 6602
spec 14303 446 14304
subst 14291 14294 14292 14302 14305
subst 14291 14292 14108 14293 14306
= 12265 3955
= 638 1
+ 127 51
spec 8830 51 8831
= 1 6339
= 6339 1
s 3600
= 6346 193
add0 127
law 14316
refl 14314
law 14318
subst 14315 3600 127 14317 14319
addS 127 0
law 14321
subst 14313 14314 636 14320 14322
refl 14310
law 14324
subst 14312 14310 636 14323 14325
subst 14309 14310 14288 14311 14326
refl 12230
law 14328
subst 14308 636 14288 14327 14329
subst 14287 14289 14108 14307 14330
refl 12231
law 14332
subst 14286 12230 14108 14331 14333
subst 14234 14268 14235 14285 14334
subst 14234 14235 14109 14267 14335
refl 14231
law 14337
subst 14233 12231 14109 14336 14338
= 13976 12271
spec 13504 1 13505
refl 13972
law 14342
subst 14340 8 13 14341 14343
subst 14107 14231 14110 14339 14344
subst 14107 14110 14007 14230 14345
refl 13973
law 14347
subst 14106 13972 14007 14346 14348
subst 14002 14008 14000 14105 14349
subst 14001 13973 14000 14350 14348
+ 13997 14117
+ 3964 127
+ 7205 14353
+ 17 14354
+ 14355 14120
= 14356 1
+ 7713 13996
+ 13994 14358
+ 1 14359
+ 5 14360
+ 5028 14354
+ 8421 14362
+ 5 14363
+ 17 14364
= 14365 1
+ 5 14359
+ 1 14367
+ 17 14363
+ 5 14369
= 14370 8
= 14369 1
+ 5 14358
+ 13994 14373
+ 17 14362
+ 8421 14375
= 14376 14026
+ 17 14033
+ 5028 25
= 14378 14379
+ 5 113
= 14059 14381
all 14382
spec 34 5 1943
spec 14383 7713 14384
spec 14380 13996 14385
refl 14374
law 14387
subst 14377 14373 13998 14386 14388
+ 17 14026
+ 8421 25
= 14390 14391
spec 14383 13994 14384
spec 14392 14358 14393
subst 14372 14374 13999 14389 14394
refl 14368
law 14396
subst 14371 14367 13999 14395 14397
spec 14383 1 14384
spec 32 14359 14399
subst 14366 14368 14000 14398 14400
+ 13996 14117
+ 5 14402
+ 14354 14120
+ 17 14404
= 14405 25
= 14404 1
+ 7713 13995
+ 13994 14408
+ 1 14409
+ 7185 14410
+ 5028 14353
+ 8421 14412
+ 5 14413
+ 7205 14414
= 14415 1
+ 7185 14409
+ 1 14417
+ 7205 14413
+ 5 14419
= 14420 8
= 14419 1
+ 7185 14408
+ 13994 14423
+ 7205 14412
+ 8421 14425
= 14426 14026
+ 7205 14033
+ 7205 1
+ 5028 14429
= 14428 14430
+ 7342 1
+ 5 14432
= 14047 14433
all 14434
spec 34 7185 1943
spec 14435 7713 14436
spec 14431 13995 14437
refl 14424
law 14439
subst 14427 14423 14358 14438 14440
+ 7205 14026
+ 8421 14429
= 14442 14443
spec 14435 13994 14436
spec 14444 14408 14445
subst 14422 14424 14359 14441 14446
refl 14418
law 14448
subst 14421 14417 14359 14447 14449
+ 7205 8
+ 5 14429
= 14451 14452
spec 14435 1 14436
spec 14453 14409 14454
subst 14416 14418 14360 14450 14455
+ 13995 14117
+ 7185 14457
+ 14353 14120
+ 7205 14459
= 14460 14429
= 14459 1
+ 7713 112
+ 13994 14463
+ 1 14464
+ 3962 14465
+ 5028 127
+ 8421 14467
+ 5 14468
+ 3964 14469
= 14470 1
+ 3962 14464
+ 1 14472
+ 3964 14468
+ 5 14474
= 14475 8
= 14474 1
+ 3962 14463
+ 13994 14478
+ 3964 14467
+ 8421 14480
= 14481 14026
+ 3964 14033
+ 5028 14042
= 14483 14484
+ 6630 8
+ 5 6646
= 14486 14487
all 14488
spec 34 3962 1943
spec 14489 7713 14490
spec 14485 112 14491
refl 14479
law 14493
subst 14482 14478 14408 14492 14494
+ 3964 14026
+ 8421 14042
= 14496 14497
spec 14489 13994 14490
spec 14498 14463 14499
subst 14477 14479 14409 14495 14500
refl 14473
law 14502
subst 14476 14472 14409 14501 14503
+ 3964 8
+ 5 14042
= 14505 14506
spec 14489 1 14490
spec 14507 14464 14508
subst 14471 14473 14410 14504 14509
+ 112 14117
+ 3962 14511
+ 127 14120
+ 3964 14513
= 14514 14042
= 14513 1
+ 112 14116
+ 1 14517
+ 127 14119
+ 5 14519
= 14520 8
= 14519 1
+ 112 7713
+ 13994 14523
+ 127 5028
+ 8421 14525
= 14526 14026
= 128 9324
spec 15 112 1943
spec 14528 7713 14529
refl 14524
law 14531
subst 14527 14523 14463 14530 14532
+ 127 14026
+ 8421 128
= 14534 14535
+ 446 8
+ 5 2081
= 14537 14538
all 14539
spec 34 112 1943
spec 14540 13994 14541
spec 14536 7713 14542
subst 14522 14524 14464 14533 14543
refl 14518
law 14545
subst 14521 14517 14464 14544 14546
+ 5 128
= 6674 14548
spec 14540 1 14541
spec 14549 14116 14550
subst 14516 14518 14465 14547 14551
refl 14512
law 14553
subst 14515 14511 14465 14552 14554
+ 14353 1
+ 3964 128
= 14556 14557
+ 6630 5
+ 14559 1
= 14560 14486
all 14561
spec 23 3962 1943
spec 14562 112 14563
spec 14558 14117 14564
subst 14462 14512 14466 14555 14565
subst 14462 14466 14410 14510 14566
refl 14458
law 14568
subst 14461 14457 14410 14567 14569
+ 14354 1
+ 7205 14556
= 14571 14572
spec 14049 13995 14050
spec 14573 14117 14574
subst 14407 14458 14411 14570 14575
subst 14407 14411 14360 14456 14576
refl 14403
law 14578
subst 14406 14402 14360 14577 14579
+ 14355 1
+ 17 14571
= 14581 14582
spec 14061 13996 14062
spec 14583 14117 14584
subst 14357 14403 14361 14580 14585
subst 14357 14361 14000 14401 14586
+ 13997 12823
+ 14355 13986
= 14589 14581
= 13986 1
* 14109 1
* 14113 5
= 14593 1
* 14108 1
+ 55 14595
* 14112 5
+ 244 14597
= 14598 1
+ 1 14595
+ 5 14597
= 14601 8
= 14597 1
* 7184 1
+ 14604 7721
* 7176 5
+ 14606 5036
= 14607 1
+ 13994 7721
+ 8421 5036
= 14610 14026
refl 14609
law 14612
subst 14611 7721 7713 7726 14613
= 14607 8385
= 14606 1
* 127 7713
* 446 5028
= 14618 1
* 7762 446
* 3962 1
* 5 7721
= 14621 14622
spec 85 127 7718
spec 14623 446 14624
* 7684 446
* 3975 590
= 14627 3955
= 7721 7713
spec 66 127 1943
spec 14629 1 14630
refl 14626
law 14632
subst 14628 7684 7762 14631 14633
= 1 14627
spec 8100 1 8101
spec 7668 446 14636
subst 14635 14626 14617 14637 14633
subst 14619 14626 14620 14634 14638
subst 14619 14620 13994 14625 14639
* 127 7721
* 446 5036
= 14642 7721
refl 14641
law 14644
subst 14643 7721 7713 7726 14645
spec 8595 1 8596
subst 14616 14641 14617 14646 14647
subst 14616 14617 13994 14640 14648
refl 14605
law 14650
subst 14615 14604 13994 14649 14651
subst 14608 14609 14116 14614 14652
* 14112 1
+ 8593 3928
= 14654 14655
* 14259 1
+ 8619 59
= 14657 14658
all 14659
spec 80 7184 1943
spec 14660 446 14661
spec 14656 1 14662
subst 14603 14605 14116 14653 14663
refl 14600
law 14665
subst 14602 14595 14116 14664 14666
+ 1 14597
= 14598 14668
refl 14596
law 14670
subst 14669 55 1 8387 14671
subst 14599 14600 14117 14667 14672
* 14113 1
+ 55 14654
= 14674 14675
spec 6601 14108 6602
spec 14676 1 14677
subst 14594 14596 14117 14673 14678
= 13986 64
subst 14680 12231 14109 14336 13989
subst 14591 14592 14117 14679 14681
refl 14588
law 14683
subst 14590 12823 14117 14682 14684
+ 1 13986
= 13992 14686
= 13983 1
= 13983 9324
= 13982 1
= 13982 70
refl 13979
law 14692
subst 14691 12231 14109 14336 14693
subst 14690 14143 14004 14183 14694
refl 13980
law 14696
subst 14689 13979 14004 14695 14697
subst 14688 14029 13997 14065 14698
+ 13980 12823
refl 14700
law 14701
subst 14687 13980 13997 14699 14702
subst 13993 14588 14352 14685 14703
subst 13993 14352 14000 14587 14704
subst 13993 14000 13973 14351 14705
subst 13985 12823 17 13991 14706
subst 13978 13980 590 13981 14707
mp 13974 13975 14708
intro 14709
mp 13971 1943 14710
intro 14711
gen 14712
mp 13966 1943 14713
intro 14714
dne 14715
mp 13963 1943 14716
intro 14717
gen 14718
mp 543 13958 14719
intro 14720
dne 14721
mp 557 13952 14722
intro 14723
intro 14724
intro 14725
gen 14726
gen 14727
gen 14728
gen 14729
gen 14730
mp 567 13945 14731
intro 14732
+ 9024 17
* 741 14734
+ 112 14735
= 14736 1
* 1 3947
* 112 112
* 17 14739
* 1 14740
+ 17 3947
+ 5 14742
+ 14741 14743
+ 14738 14744
+ 7172 14745
+ 64 14746
* 5 14734
+ 14748 112
* 14749 636
+ 14750 17
= 1 14751
= 14751 1
+ 14741 14742
+ 14738 14754
+ 7172 14755
+ 64 14756
+ 14757 5
* 112 127
* 5 14759
* 127 127
* 112 14761
* 5 14762
+ 112 14759
+ 14763 14764
+ 14760 14765
+ 7218 14766
+ 3945 14767
+ 14768 17
= 14769 1
+ 14756 5
+ 64 14771
+ 14767 17
+ 3945 14773
= 14774 7937
= 14773 1
+ 14755 5
+ 7172 14777
+ 14766 17
+ 7218 14779
= 14780 7247
= 14779 1
+ 14754 5
+ 14738 14783
+ 14765 17
+ 14760 14785
+ 14760 1
= 14786 14787
= 14785 1
+ 14742 5
+ 14741 14790
+ 14764 17
+ 14763 14792
+ 14763 1
= 14793 14794
= 14792 1
+ 5 3947
+ 17 14797
+ 112 25
+ 17 113
= 14799 14800
all 14549
spec 34 17 1943
spec 14802 5 14803
spec 14801 3947 14804
+ 17 7915
+ 14759 17
+ 112 14807
= 14808 113
+ 14759 1
+ 1 14759
= 14810 14811
spec 15 3947 1943
spec 14812 5 14813
refl 14806
law 14815
subst 14809 7915 14797 14814 14816
+ 14764 1
+ 112 14810
= 14818 14819
spec 6676 3947 6677
spec 14820 5 14821
subst 14796 14806 14798 14817 14822
subst 14796 14798 14743 14805 14823
refl 14791
law 14825
subst 14795 14790 14743 14824 14826
+ 14765 1
+ 14763 14818
= 14828 14829
* 446 446
* 127 14831
* 17 14832
+ 14833 5
+ 14834 1
+ 14833 8
= 14835 14836
all 14837
spec 23 14741 1943
spec 14838 14742 14839
spec 14830 5 14840
subst 14789 14791 14744 14827 14841
refl 14784
law 14843
subst 14788 14783 14744 14842 14844
+ 14766 1
+ 14760 14828
= 14846 14847
* 17 7184
+ 14849 5
+ 14850 1
+ 14849 8
= 14851 14852
all 14853
spec 23 14738 1943
spec 14854 14754 14855
spec 14848 5 14856
subst 14782 14784 14745 14845 14857
refl 14778
law 14859
subst 14781 14777 14745 14858 14860
+ 14767 1
+ 7218 14846
= 14862 14863
spec 7623 14755 7624
spec 14864 5 14865
subst 14776 14778 14746 14861 14866
refl 14772
law 14868
subst 14775 14771 14746 14867 14869
+ 14768 1
+ 3945 14862
= 14871 14872
spec 8850 14756 8851
spec 14873 5 14874
subst 14770 14772 14747 14870 14875
= 14751 42
= 14750 1
+ 14738 17
+ 64 14879
+ 51 112
* 14880 14881
+ 14760 112
+ 3945 14883
* 14884 14288
= 14885 1
+ 64 7172
+ 14887 14755
+ 3945 7218
+ 14889 1
+ 3945 7247
= 14890 14891
spec 8850 7172 8851
spec 14892 14755 14893
* 64 14881
* 14879 14881
+ 14895 14896
* 3945 14288
* 14883 14288
+ 14898 14899
= 14900 1
+ 14887 14896
+ 14889 14899
= 14903 14890
= 14899 1
+ 14738 14741
+ 14906 14742
+ 14760 14763
+ 14908 1
+ 14760 14794
= 14909 14910
spec 14854 14741 14855
spec 14911 14742 14912
* 14738 14881
* 17 14881
+ 14914 14915
* 14760 14288
* 112 14288
+ 14917 14918
= 14919 1
+ 14906 14915
+ 14908 14918
= 14922 14909
= 14918 1
+ 14155 3947
* 112 51
+ 14926 14759
= 14927 14811
spec 53 17 1943
refl 14925
law 14930
subst 14928 14155 17 14929 14931
* 112 313
+ 14926 335
= 14933 14934
* 127 8
* 127 5
+ 14937 7684
= 14936 14938
all 14939
spec 74 17 1943
spec 14940 51 14941
spec 14935 112 14942
subst 14924 14925 14742 14932 14943
refl 14921
law 14945
subst 14923 14915 14742 14944 14946
+ 1 14918
= 14919 14948
= 14917 1
* 14738 51
* 14738 112
+ 14951 14952
* 14760 51
* 14760 127
+ 14954 14955
= 14956 1
+ 14738 14952
+ 14760 14955
= 14959 14787
= 14955 1
* 3947 112
* 1 14962
* 14759 127
* 5 14964
= 14965 59
* 14759 1
* 112 7684
= 14967 14968
* 14937 1
* 127 59
= 14970 14971
all 14972
spec 86 17 1943
spec 14973 112 14974
spec 14969 112 14975
refl 14963
law 14977
subst 14966 14962 14740 14976 14978
* 14760 1
* 5 14967
= 14980 14981
spec 85 3947 7718
spec 14982 112 14983
subst 14961 14963 14741 14979 14984
refl 14958
law 14986
subst 14960 14952 14741 14985 14987
+ 1 14955
= 14956 14989
spec 53 14738 1943
refl 14953
law 14992
subst 14990 14951 14738 14991 14993
subst 14957 14958 14906 14988 14994
* 14760 313
+ 14954 14980
= 14996 14997
* 14849 8
* 14849 5
* 14849 1
+ 15000 15001
= 14999 15002
all 15003
spec 74 14738 1943
spec 15004 51 15005
spec 14998 112 15006
subst 14950 14953 14906 14995 15007
refl 14916
law 15009
subst 14949 14914 14906 15008 15010
subst 14920 14921 14907 14947 15011
* 14883 1
+ 14980 335
= 15013 15014
* 14850 1
+ 15001 59
= 15016 15017
all 15018
spec 80 14738 1943
spec 15019 17 15020
spec 15015 14881 15021
subst 14905 14916 14907 15012 15022
subst 14905 14907 14755 14913 15023
refl 14902
law 15025
subst 14904 14896 14755 15024 15026
+ 1 14899
= 14900 15028
= 14898 1
* 64 51
+ 15031 7862
* 3945 51
+ 15033 7865
= 15034 1
+ 64 7862
+ 3945 7865
= 15037 7937
refl 15036
law 15039
subst 15038 7862 7172 7907 15040
+ 1 7865
= 15034 15042
spec 53 64 1943
refl 15032
law 15045
subst 15043 15031 64 15044 15046
subst 15035 15036 14887 15041 15047
* 3945 313
+ 15033 7903
= 15049 15050
spec 8810 51 8811
spec 15051 112 15052
subst 15030 15032 14887 15048 15053
refl 14897
law 15055
subst 15029 14895 14887 15054 15056
subst 14901 14902 14888 15027 15057
* 14884 1
+ 7903 15013
= 15059 15060
spec 7919 14879 7920
spec 15061 14881 15062
subst 14886 14897 14888 15058 15063
subst 14886 14888 14757 14894 15064
* 14880 380
* 14884 636
= 15067 15059
= 636 1
+ 112 51
spec 14528 51 14529
= 1 14310
= 14310 1
s 3519
= 14314 193
add0 112
law 15076
refl 15074
law 15078
subst 15075 3519 112 15077 15079
addS 112 0
law 15081
subst 15073 15074 380 15080 15082
refl 15070
law 15084
subst 15072 15070 380 15083 15085
subst 15069 15070 14881 15071 15086
refl 15066
law 15088
subst 15068 380 14881 15087 15089
* 1 636
= 14750 15091
= 14749 1
+ 64 14738
+ 15094 17
+ 3945 14760
+ 15096 1
+ 3945 14787
= 15097 15098
spec 8850 14738 8851
spec 15099 17 15100
= 14749 11933
= 14748 1
* 1 14797
* 5 25
+ 3945 59
= 15105 15106
spec 73 5 14201
spec 15107 3947 15108
= 14748 59
= 14734 1
= 14734 42
= 7684 7762
spec 66 112 1943
spec 15113 17 15114
refl 523
law 15116
subst 15112 430 3947 15115 15117
subst 15111 7915 14797 14814 15118
refl 526
law 15120
subst 15110 523 14797 15119 15121
subst 15103 15104 15094 15109 15122
refl 527
law 15124
subst 15102 526 15094 15123 15125
subst 15093 15095 14880 15101 15126
refl 528
law 15128
subst 15092 527 14880 15127 15129
subst 14878 15066 14882 15090 15130
subst 14878 14882 14757 15065 15131
refl 529
law 15133
subst 14877 528 14757 15132 15134
subst 14753 14758 14747 14876 15135
subst 14752 529 14747 15136 15134
+ 14741 14797
+ 14738 15138
+ 7172 15139
+ 64 15140
+ 17 15141
+ 17 14759
+ 14763 15143
+ 14760 15144
+ 7218 15145
+ 3945 15146
+ 112 15147
= 15148 1
+ 17 15140
+ 64 15150
+ 112 15146
+ 3945 15152
= 15153 7937
= 15152 1
+ 17 15139
+ 7172 15156
+ 112 15145
+ 7218 15158
= 15159 7247
= 15158 1
+ 17 15138
+ 14738 15162
+ 112 15144
+ 14760 15164
= 15165 14787
= 15164 1
+ 14741 14798
+ 112 15143
+ 14763 15169
= 15170 14794
refl 15168
law 15172
subst 15171 14798 14743 14805 15173
+ 112 14794
+ 14763 113
= 15175 15176
spec 14802 14741 14803
spec 15177 14797 15178
subst 15167 15168 14744 15174 15179
refl 15163
law 15181
subst 15166 15162 14744 15180 15182
+ 112 14787
+ 14760 113
= 15184 15185
spec 14802 14738 14803
spec 15186 15138 15187
subst 15161 15163 14745 15183 15188
refl 15157
law 15190
subst 15160 15156 14745 15189 15191
+ 112 7247
+ 7218 113
= 15193 15194
spec 14802 7172 14803
spec 15195 15139 15196
subst 15155 15157 14746 15192 15197
refl 15151
law 15199
subst 15154 15150 14746 15198 15200
+ 112 7937
+ 3945 113
= 15202 15203
spec 14802 64 14803
spec 15204 15140 15205
subst 15149 15151 14747 15201 15206
= 14736 113
= 14735 1
+ 1 3979
+ 51 15210
* 15211 14797
+ 5 7182
+ 51 15213
* 15214 15143
= 15215 1
+ 7172 14906
+ 64 15217
+ 14797 15218
+ 7218 14908
+ 3945 15220
+ 15143 15221
= 15222 1
+ 14741 3947
+ 14738 15224
+ 7172 15225
+ 64 15226
+ 5 15227
+ 14763 14759
+ 14760 15229
+ 7218 15230
+ 3945 15231
+ 17 15232
= 15233 1
+ 5 15226
+ 64 15235
+ 17 15231
+ 3945 15237
= 15238 7937
= 15237 1
+ 5 15225
+ 7172 15241
+ 17 15230
+ 7218 15243
= 15244 7247
= 15243 1
+ 5 15224
+ 14738 15247
+ 17 15229
+ 14760 15249
= 15250 14787
+ 17 14794
+ 14763 25
= 15252 15253
spec 14383 14741 14384
spec 15254 3947 15255
refl 15248
law 15257
subst 15251 15247 15138 15256 15258
+ 17 14787
+ 14760 25
= 15260 15261
spec 14383 14738 14384
spec 15262 15224 15263
subst 15246 15248 15139 15259 15264
refl 15242
law 15266
subst 15245 15241 15139 15265 15267
+ 17 7247
+ 7218 25
= 15269 15270
spec 14383 7172 14384
spec 15271 15225 15272
subst 15240 15242 15140 15268 15273
refl 15236
law 15275
subst 15239 15235 15140 15274 15276
+ 17 7937
+ 3945 25
= 15278 15279
spec 14383 64 14384
spec 15280 15226 15281
subst 15234 15236 15141 15277 15282
+ 3947 15218
+ 5 15284
+ 14759 15221
+ 17 15286
= 15287 25
= 15286 1
+ 3947 15217
+ 64 15290
+ 14759 15220
+ 3945 15292
= 15293 7937
= 15292 1
+ 3947 14906
+ 7172 15296
+ 14759 14908
+ 7218 15298
= 15299 7247
= 15298 1
+ 3947 14741
+ 14738 15302
+ 14759 14763
+ 14760 15304
= 15305 14787
spec 14812 14741 14813
refl 15303
law 15308
subst 15306 15302 15224 15307 15309
+ 14759 14787
+ 14760 14810
= 15311 15312
+ 7184 8
+ 7184 1
+ 5 15315
= 15314 15316
all 15317
spec 34 3947 1943
spec 15318 14738 15319
spec 15313 14741 15320
subst 15301 15303 15225 15310 15321
refl 15297
law 15323
subst 15300 15296 15225 15322 15324
+ 14759 7247
+ 7218 14810
= 15326 15327
spec 15318 7172 15319
spec 15328 14906 15329
subst 15295 15297 15226 15325 15330
refl 15291
law 15332
subst 15294 15290 15226 15331 15333
+ 14759 7937
+ 3945 14810
= 15335 15336
spec 15318 64 15319
spec 15337 15217 15338
subst 15289 15291 15227 15334 15339
refl 15285
law 15341
subst 15288 15284 15227 15340 15342
+ 15143 1
+ 17 14810
= 15344 15345
spec 14061 3947 14062
spec 15346 15218 15347
subst 15223 15285 15228 15343 15348
subst 15223 15228 15141 15283 15349
* 51 14797
* 15210 14797
+ 15351 15352
* 51 15143
* 15213 15143
+ 15354 15355
= 15356 1
+ 14797 15352
+ 15143 15355
= 15359 15344
= 15355 1
+ 7172 14741
+ 15094 15362
+ 7218 14763
+ 15096 15364
= 15365 1
+ 14738 15362
+ 64 15367
+ 14760 15364
+ 3945 15369
= 15370 7937
+ 14760 7247
+ 7218 14787
= 15372 15373
+ 14849 1
+ 5 15375
= 14852 15376
all 15377
spec 34 14738 1943
spec 15378 7172 15379
spec 15374 14741 15380
refl 15368
law 15382
subst 15371 15367 15217 15381 15383
spec 15099 15362 15100
subst 15366 15368 15218 15384 15385
* 3979 14797
+ 15104 15387
* 5 15143
* 7182 15143
+ 15389 15390
= 15391 1
+ 15094 15387
+ 15096 15390
= 15394 15097
= 15390 1
* 3979 5
* 3979 3947
+ 15397 15398
* 7182 17
* 7182 14759
+ 15400 15401
= 15402 1
+ 7172 15398
+ 7218 15401
= 15405 7247
= 15401 1
* 112 3947
* 1 15408
* 127 14759
* 5 15410
= 15411 59
= 15410 1
* 430 112
* 9024 127
= 15415 7762
refl 15414
law 15417
subst 15416 430 3947 15115 15418
= 1 15415
* 9024 1
* 127 335
= 15421 15422
spec 7669 17 7670
spec 15423 112 15424
subst 15420 15414 15408 15425 15418
subst 15413 15414 14962 15419 15426
subst 15413 14962 14740 14976 15427
refl 15409
law 15429
subst 15412 15408 14740 15428 15430
* 7182 1
* 5 7684
= 15432 15433
spec 85 112 7718
spec 15434 3947 15435
subst 15407 15409 14741 15431 15436
refl 15404
law 15438
subst 15406 15398 14741 15437 15439
+ 1 15401
= 15402 15441
= 15400 1
* 1 148
* 5 146
= 15445 59
spec 15113 5 15114
refl 15444
law 15448
subst 15446 148 7171 15447 15449
spec 15434 5 15435
subst 15443 15444 7172 15450 15451
refl 15399
law 15453
subst 15442 15397 7172 15452 15454
subst 15403 15404 15362 15440 15455
* 7182 25
+ 15400 15432
= 15457 15458
* 3940 8
* 3940 5
* 3940 1
+ 15461 15462
= 15460 15463
all 15464
spec 74 3979 1943
spec 15465 5 15466
spec 15459 3947 15467
subst 15396 15399 15362 15456 15468
refl 15393
law 15470
subst 15395 15387 15362 15469 15471
+ 1 15390
= 15391 15473
refl 15388
law 15475
subst 15474 15104 15094 15109 15476
subst 15392 15393 15363 15472 15477
* 15213 1
+ 59 15432
= 15479 15480
spec 79 3979 14226
spec 15481 14797 15482
subst 15361 15388 15363 15478 15483
subst 15361 15363 15218 15386 15484
refl 15358
law 15486
subst 15360 15352 15218 15485 15487
+ 1 15355
= 15356 15489
= 15354 1
* 51 3947
+ 244 15492
* 51 14759
+ 6537 15494
= 15495 1
+ 5 15492
+ 17 15494
= 15498 25
spec 56 3947 1943
refl 15497
law 15501
subst 15499 15492 3947 15500 15502
+ 1 15494
= 15495 15504
refl 15493
law 15506
subst 15505 244 5 8006 15507
subst 15496 15497 14797 15503 15508
* 51 25
+ 6537 55
= 15510 15511
spec 7839 5 7840
spec 15512 3947 15513
subst 15491 15493 14797 15509 15514
refl 15353
law 15516
subst 15490 15351 14797 15515 15517
subst 15357 15358 15219 15488 15518
* 15214 1
+ 55 15479
= 15520 15521
spec 6601 15210 6602
spec 15522 14797 15523
subst 15216 15353 15219 15519 15524
subst 15216 15219 15141 15350 15525
* 15211 523
* 15214 14734
= 15528 15520
refl 15527
law 15530
subst 15529 523 14797 15119 15531
* 1 14734
= 14735 15533
= 741 1
+ 15210 51
+ 15213 51
= 15537 1
+ 51 3979
+ 1 15539
+ 5 313
= 15541 6237
spec 34 1 1943
spec 33 51 15543
spec 15542 3979 15544
+ 3979 51
+ 1 15546
+ 7182 51
+ 5 15548
= 15549 8
+ 7182 1
+ 1 7182
= 15551 15552
spec 15 3979 1943
spec 15553 51 15554
refl 15547
law 15556
subst 15550 15546 15539 15555 15557
+ 15213 1
+ 5 15551
= 15559 15560
spec 22 3979 14102
spec 15561 51 15562
subst 15538 15547 15540 15558 15563
subst 15538 15540 15211 15545 15564
s 15210
= 1 15537
+ 15210 0
s 15568
+ 15213 0
s 15570
= 15571 193
add0 15210
law 15573
refl 15569
law 15575
subst 15572 15568 15210 15574 15576
addS 15210 0
law 15578
subst 15538 15569 15566 15577 15579
refl 15536
law 15581
subst 15567 15536 15566 15580 15582
= 741 193
= 643 1
* 14881 1
* 14288 5
= 15587 1
+ 55 335
+ 244 14937
= 15590 1
+ 1 335
+ 5 14937
= 15593 8
spec 15113 1 15114
refl 15592
law 15596
subst 15594 335 3979 15595 15597
+ 1 14937
= 15590 15599
refl 15589
law 15601
subst 15600 55 1 8387 15602
subst 15591 15592 15210 15598 15603
* 14288 1
+ 55 7684
= 15605 15606
spec 6601 112 6602
spec 15607 1 15608
subst 15588 15589 15210 15604 15609
= 643 64
refl 385
law 15612
subst 15611 380 14881 15087 15613
subst 15585 15586 15210 15610 15614
refl 522
law 15616
subst 15584 385 15210 15615 15617
subst 15535 15566 15536 15583 15618
subst 15535 15536 15211 15565 15619
refl 524
law 15621
subst 15534 522 15211 15620 15622
subst 15209 15527 15212 15532 15623
subst 15209 15212 15141 15526 15624
refl 525
law 15626
subst 15208 524 15141 15625 15627
subst 14737 15142 14747 15207 15628
subst 14737 14747 529 15137 15629
gen 15630
gen 15631
gen 15632
gen 15633
mp 534 14733 15634
intro 15635
imp 501 13531
all 15637
imp 15638 89
all 15639
imp 15640 89
imp 204 15641
all 15642
spec 15642 1 1943
spec 92 1 1943
mp 92 15644 15645
intro 15646
imp 384 13531
all 15648
imp 15649 89
all 15650
imp 15651 89
imp 234 15652
imp 15642 15653
all 15654
= 7 0
imp 15656 89
all 15657
imp 15658 89
imp 15659 512
all 15660
imp 15661 89
all 15662
imp 15663 89
imp 97 15664
ind 15642
* 6 112
s 15667
* 15668 1
* 264 0
s 15670
= 15669 15671
imp 15672 89
all 15673
imp 15674 89
imp 15659 15675
all 15676
spec 15662 0 1943
spec 181 1 1943
imp 97 186
imp 262 15680
all 3452
spec 125 193 1943
spec 15682 0 15683
spec 15681 1 15684
mp 15659 15685 1943
spec 97 1 1943
mp 97 15686 15687
mp 180 15679 15688
intro 15689
dne 15690
intro 15691
gen 15692
mp 15677 15678 15693
intro 15694
intro 15695
mp 15665 15666 15696
spec 12782 5 12783
mp 102 15698 12785
mp 234 15699 1943
mp 204 1943 15700
* 12266 17
s 15702
= 13541 15703
imp 15704 89
all 15705
imp 15706 89
imp 3265 15707
all 15708
imp 15709 89
all 15710
imp 15711 89
* 462 5
= 15713 13740
imp 15714 89
all 15715
imp 15716 89
imp 15717 89
all 15718
* 592 5
= 15720 13751
imp 15721 89
all 15722
imp 15723 89
imp 15724 89
all 15725
imp 15726 89
imp 3159 15727
imp 2982 15728
imp 12264 15729
imp 12257 15730
imp 11818 12314
imp 326 15732
all 15733
* 760 5
s 13776
= 15735 15736
imp 15737 89
all 15738
imp 15739 89
imp 15740 89
all 15741
imp 15742 89
imp 234 15743
imp 12395 15744
imp 15734 15745
imp 12310 15746
all 15747
= 313 597
imp 15749 89
all 15750
imp 15751 89
= 59 765
imp 15753 89
all 15754
imp 15755 89
imp 445 15756
imp 326 15757
all 15758
* 793 5
* 11542 1
s 15761
= 15760 15762
imp 15763 89
all 15764
imp 15765 89
imp 15766 89
all 15767
imp 15768 89
imp 234 15769
imp 457 15770
imp 15759 15771
imp 15752 15772
all 15773
all 15774
spec 478 112 1943
spec 15775 17 15776
spec 15748 17 15777
spec 15731 5 15778
mp 441 15779 1943
mp 453 15780 1943
spec 92 17 1943
mp 2926 15781 15782
mp 815 15783 1943
= 7 638
imp 15785 89
all 15786
imp 15787 89
* 13881 17
s 15789
= 13913 15790
imp 15791 89
all 15792
imp 15793 89
imp 15788 15794
all 15795
imp 15796 89
all 15797
imp 15798 89
= 7 848
imp 15800 89
all 15801
imp 15802 89
* 12535 1
* 12566 17
s 15805
= 15804 15806
imp 15807 89
all 15808
imp 15809 89
imp 15803 15810
all 15811
imp 15812 89
all 15813
imp 15814 89
* 127 15790
+ 15816 17
* 13881 15817
s 15818
= 13913 15819
imp 15820 89
all 15821
imp 15822 89
imp 15788 15823
all 15824
* 17 13740
+ 15826 1
spec 15813 15827 1943
* 793 1
= 15829 5
imp 15830 89
all 15831
imp 15832 89
s 13986
* 13590 15834
* 112 15834
+ 15836 5
* 12266 15837
s 15838
= 1 15819
* 13881 1
s 15841
* 127 15842
+ 15843 1
* 13881 15844
s 15845
* 13883 15842
= 15846 15847
* 12566 1
s 15849
* 5 15850
+ 15851 1
* 12566 15852
s 15853
* 12566 5
s 15855
* 15856 15850
= 15854 15857
all 15858
spec 489 12266 1943
spec 15859 112 15860
spec 15848 5 15861
refl 15839
law 15863
subst 15840 15839 15835 15862 15864
imp 3266 89
* 13883 15790
= 13913 15867
imp 15868 89
all 15869
imp 15870 89
* 12566 446
s 15872
= 15829 15873
imp 15874 89
all 15875
imp 15876 89
* 15873 5
= 15829 15878
imp 15879 89
all 15880
imp 15881 89
imp 15877 15882
= 13833 17
imp 15884 89
all 15885
imp 15886 89
= 13833 69
imp 15888 89
all 15889
imp 15890 89
imp 15887 15891
all 15892
* 193 590
s 15894
spec 346 15895 1943
spec 15893 13590 15896
spec 15883 15834 15897
= 7 446
imp 15899 89
all 15900
imp 15901 89
= 15804 15873
imp 15903 89
all 15904
imp 15905 89
imp 13910 15906
spec 15907 1 1943
spec 210 1 1943
spec 209 127 15909
spec 349 1 1943
spec 348 127 15911
mp 15788 15912 1943
mp 1969 15910 15913
mp 15866 15914 1943
mp 15902 15908 15915
mp 13917 15898 15916
mp 15871 1943 15917
intro 15918
* 12566 112
s 15920
* 15873 15921
= 15804 15922
imp 15923 89
all 15924
imp 15925 89
subst 3191 1 127 1943 3275
* 848 765
s 15928
* 15929 1
= 15930 5
imp 15931 89
all 15932
imp 15933 89
* 15834 13590
= 1 15867
* 13883 1
* 1 13883
= 15937 15938
spec 66 13590 1943
spec 15939 15834 15940
refl 15835
law 15942
subst 15936 15835 15935 15941 15943
* 11512 1
= 15945 15790
imp 15946 89
all 15947
imp 15948 89
= 15930 15921
imp 15950 89
all 15951
imp 15952 89
* 15921 5
= 15930 15954
imp 15955 89
all 15956
imp 15957 89
imp 15953 15958
* 1005 798
s 15960
* 15961 1
= 15962 17
imp 15963 89
all 15964
imp 15965 89
= 15962 69
imp 15967 89
all 15968
imp 15969 89
imp 15966 15970
all 15971
spec 346 11483 1943
spec 15972 15834 15973
spec 15959 13590 15974
* 11483 17
= 15976 15834
spec 15947 17 1943
mp 15977 15978 1943
intro 15979
mp 15949 15975 15980
subst 15934 15935 15835 15944 15981
subst 15926 127 1 15927 15982
mp 15871 1943 15983
intro 15984
mp 15866 15919 15985
intro 15986
dne 15987
subst 15833 15835 15839 15865 15988
intro 15989
gen 15990
mp 15825 15828 15991
intro 15992
mp 15815 1943 15993
intro 15994
gen 15995
mp 15716 1943 15996
intro 15997
dne 15998
mp 15799 1943 15999
intro 16000
gen 16001
mp 15719 15784 16002
intro 16003
dne 16004
mp 15712 1943 16005
intro 16006
gen 16007
mp 15640 15701 16008
intro 16009
dne 16010
intro 16011
intro 16012
gen 16013
mp 15655 15697 16014
mp 15643 15647 16015
intro 16016
intro 16017
gen 16018
gen 16019
mp 521 15636 16020
intro 16021
s 148
* 17 16023
+ 16024 5
* 112 16025
s 16026
= 16027 1
* 17 17
* 5 16029
* 1 16030
+ 7948 3945
+ 16031 16032
+ 51 16033
s 430
* 16035 16023
= 1 16036
= 16036 1
+ 51 3945
+ 51 7948
* 16039 16040
+ 51 3947
+ 51 7171
* 16042 16043
= 16044 1
+ 16031 3945
+ 16040 16046
* 5 14740
+ 16048 3947
+ 16043 16049
= 16050 1
+ 7948 16046
+ 51 16052
+ 7171 16049
+ 51 16054
= 16055 313
+ 16048 1
+ 7171 16057
+ 7171 1
+ 16048 16059
= 16058 16060
+ 7217 8
+ 7217 1
+ 5 16063
= 16062 16064
all 16065
spec 34 7948 1943
spec 16066 16031 16067
spec 16061 3945 16068
refl 16053
law 16070
subst 16056 16052 16033 16069 16071
+ 16043 1
+ 51 16059
= 16073 16074
spec 6239 7948 6240
spec 16075 16046 16076
subst 16051 16053 16034 16072 16077
* 51 16040
* 3945 16040
+ 16079 16080
* 51 16043
* 3947 16043
+ 16082 16083
= 16084 1
+ 16040 16080
+ 16043 16083
= 16087 16073
= 16083 1
+ 3945 16031
+ 3947 1
+ 1 3947
= 16091 16092
spec 15 3945 1943
spec 16093 16031 16094
* 3945 7948
+ 15033 16096
* 3947 51
* 3947 7171
+ 16098 16099
= 16100 1
+ 3945 16096
+ 3947 16099
= 16103 16091
= 16099 1
* 1 16029
* 5 16106
* 5 14739
* 17 16108
= 16109 1
* 64 16029
spec 7905 16029 7906
* 59 16029
* 69 14739
* 1 14739
= 16114 16115
refl 16113
law 16117
subst 16116 59 64 7951 16118
= 1 16114
spec 84 16029 7956
subst 16120 16113 16107 16121 16118
subst 16110 16113 16111 16119 16122
subst 16110 16111 16031 16112 16123
* 17 7948
* 5 16125
* 112 7171
* 17 16127
= 16128 70
= 16127 1
* 7948 17
* 7171 1
* 5 335
= 16132 16133
spec 85 17 7718
spec 16134 17 16135
* 70 17
* 148 112
= 16138 3979
spec 4002 1 4003
refl 16137
law 16141
subst 16139 70 7948 16140 16142
= 1 16138
spec 14973 1 14974
spec 3970 17 16145
subst 16144 16137 16125 16146 16142
subst 16130 16137 16131 16143 16147
subst 16130 16131 16106 16136 16148
refl 16126
law 16150
subst 16129 16125 16106 16149 16151
spec 4013 7948 4014
subst 16105 16126 16107 16152 16153
subst 16105 16107 16031 16124 16154
refl 16102
law 16156
subst 16104 16096 16031 16155 16157
+ 1 16099
= 16100 16159
spec 53 3945 1943
refl 16097
law 16162
subst 16160 15033 3945 16161 16163
subst 16101 16102 16090 16158 16164
* 3947 313
+ 16098 4011
= 16166 16167
* 14759 8
* 14759 5
+ 16170 14967
= 16169 16171
all 16172
spec 74 3945 1943
spec 16173 51 16174
spec 16168 7948 16175
subst 16089 16097 16090 16165 16176
subst 16089 16090 16046 16095 16177
refl 16086
law 16179
subst 16088 16080 16046 16178 16180
+ 1 16083
= 16084 16182
= 16082 1
* 51 51
* 51 7948
+ 16185 16186
* 51 7171
+ 16185 16188
= 16189 1
+ 51 16186
+ 51 16188
= 16192 313
spec 56 7948 1943
refl 16191
law 16195
subst 16193 16186 7948 16194 16196
+ 1 16188
= 16189 16198
spec 56 51 1943
refl 16187
law 16201
subst 16199 16185 51 16200 16202
subst 16190 16191 16040 16197 16203
* 51 313
+ 16185 55
= 16205 16206
spec 7839 51 7840
spec 16207 7948 16208
subst 16184 16187 16040 16204 16209
refl 16081
law 16211
subst 16183 16079 16040 16210 16212
subst 16085 16086 16047 16181 16213
* 16042 1
+ 55 4011
= 16215 16216
spec 6601 3945 6602
spec 16217 16040 16218
subst 16045 16081 16047 16214 16219
subst 16045 16047 16034 16078 16220
* 16039 480
* 16042 16023
= 16223 16215
= 16023 1
+ 7948 51
+ 1 7171
= 16059 16227
spec 15 7948 1943
spec 16228 51 16229
s 7948
+ 7171 51
= 1 16232
= 16232 1
+ 7948 0
s 16235
+ 7171 0
s 16237
= 16238 193
add0 7948
law 16240
refl 16236
law 16242
subst 16239 16235 7948 16241 16243
addS 7948 0
law 16245
subst 16234 16236 16231 16244 16246
refl 16226
law 16248
subst 16233 16226 16231 16247 16249
= 16023 193
refl 480
law 16252
subst 16251 70 7948 16140 16253
subst 16225 16231 16226 16250 16254
subst 16225 16226 16040 16230 16255
refl 16222
law 16257
subst 16224 480 16040 16256 16258
* 1 16023
= 16036 16260
= 16035 1
+ 3945 51
spec 16093 51 16094
s 3945
+ 3947 51
= 1 16266
= 16266 1
+ 3945 0
s 16269
+ 3947 0
s 16271
= 16272 193
add0 3945
law 16274
refl 16270
law 16276
subst 16273 16269 3945 16275 16277
addS 3945 0
law 16279
subst 16268 16270 16265 16278 16280
refl 16263
law 16282
subst 16267 16263 16265 16281 16283
= 16035 193
refl 485
law 16286
subst 16285 69 3945 4004 16287
subst 16262 16265 16263 16284 16288
subst 16262 16263 16039 16264 16289
refl 486
law 16291
subst 16261 485 16039 16290 16292
subst 16038 16222 16041 16259 16293
subst 16038 16041 16034 16221 16294
subst 16037 486 16034 16295 16292
+ 16033 51
+ 7171 3947
+ 16048 16298
+ 16299 51
= 16300 1
+ 51 16032
+ 16031 16302
+ 16048 313
+ 51 16057
= 16304 16305
* 17 14762
+ 16307 8
+ 16307 1
+ 5 16309
= 16308 16310
all 16311
spec 34 16031 1943
spec 16312 51 16313
spec 16306 16032 16314
+ 16032 51
+ 16031 16316
+ 16298 51
+ 16048 16318
= 16319 16057
= 16318 1
+ 7948 16039
+ 7171 313
= 16323 16074
spec 16066 51 16067
spec 16324 3945 16325
+ 7948 16263
+ 7171 16266
= 16328 16059
refl 16327
law 16330
subst 16329 16263 16039 16264 16331
+ 16298 1
+ 7171 16091
= 16333 16334
+ 7217 5
+ 16336 1
= 16337 16062
all 16338
spec 23 7948 1943
spec 16339 3945 16340
spec 16335 51 16341
subst 16321 16327 16322 16332 16342
subst 16321 16322 16302 16326 16343
refl 16317
law 16345
subst 16320 16316 16302 16344 16346
+ 16299 1
+ 16048 16333
= 16348 16349
+ 16307 5
+ 16351 1
= 16352 16308
all 16353
spec 23 16031 1943
spec 16354 16032 16355
spec 16350 51 16356
subst 16301 16317 16303 16347 16357
subst 16301 16303 16034 16315 16358
s 16033
= 1 16300
+ 16033 0
s 16362
+ 16299 0
s 16364
= 16365 193
add0 16033
law 16367
refl 16363
law 16369
subst 16366 16362 16033 16368 16370
addS 16033 0
law 16372
subst 16301 16363 16360 16371 16373
refl 16297
law 16375
subst 16361 16297 16360 16374 16376
= 16027 193
= 16026 1
* 1 3945
+ 16380 5
+ 1 16381
* 17 16382
* 5 3947
+ 16384 17
+ 5 16385
* 112 16386
= 16387 1
* 17 16381
+ 70 16389
* 112 16385
+ 148 16391
= 16392 1
+ 7948 16389
+ 7171 16391
= 16395 16059
= 16391 1
* 17 16380
+ 16398 69
* 112 16384
+ 16400 430
= 16401 1
+ 16031 69
+ 16048 430
= 16404 16057
refl 16403
law 16406
subst 16405 69 3945 4004 16407
+ 1 430
= 16401 16409
= 16400 1
* 17 3945
* 1 16412
* 5 15408
= 16414 59
= 15408 1
* 3945 17
spec 4013 17 4014
* 69 17
= 15414 3979
refl 16419
law 16421
subst 16420 69 3945 4004 16422
= 1 15414
* 430 1
* 112 70
= 16425 16426
spec 14973 5 14974
spec 16427 17 16428
subst 16424 16419 16412 16429 16422
subst 16416 16419 16417 16423 16430
subst 16416 16417 16030 16418 16431
refl 16413
law 16433
subst 16415 16412 16030 16432 16434
* 7948 3945
spec 16134 3945 16135
* 70 3945
* 148 3947
= 16439 14738
refl 16438
law 16441
subst 16440 70 7948 16140 16442
= 1 16439
spec 3970 3945 16145
subst 16444 16438 16398 16445 16442
subst 16411 16438 16436 16443 16446
subst 16411 16436 16413 16437 16447
subst 16411 16413 16031 16435 16448
refl 16399
law 16450
subst 16410 16398 16031 16449 16451
subst 16402 16403 16046 16408 16452
+ 16384 1
* 112 16454
+ 16400 335
= 16455 16456
spec 14940 16380 14941
spec 16457 5 16458
subst 16397 16399 16046 16453 16459
refl 16394
law 16461
subst 16396 16389 16046 16460 16462
+ 1 16391
= 16392 16464
refl 16390
law 16466
subst 16465 70 7948 16140 16467
subst 16393 16394 16052 16463 16468
spec 14940 1 14941
spec 8368 16381 16470
subst 16388 16390 16052 16469 16471
subst 16388 16052 16033 16069 16472
= 16026 335
= 16025 1
+ 16381 1
+ 16385 5
= 16477 1
+ 16380 13
+ 16384 8
+ 5 16454
= 16480 16481
* 17 14759
+ 16483 8
+ 16483 1
+ 5 16485
= 16484 16486
all 16487
spec 34 16380 1943
spec 16488 1 16489
spec 16482 5 16490
+ 16380 8
+ 16384 18
= 16493 16454
refl 16492
law 16495
subst 16494 8 13 14341 16496
+ 16385 1
+ 16384 25
= 16498 16499
+ 16483 5
+ 16501 1
= 16502 16484
all 16503
spec 23 16380 1943
spec 16504 5 16505
spec 16500 1 16506
subst 16478 16492 16479 16497 16507
subst 16478 16479 16382 16491 16508
= 16025 13
= 16024 1
* 5 16040
* 17 16043
= 16513 1
+ 5 16380
spec 13504 16380 13505
* 5 7948
+ 3774 16517
* 17 7171
+ 14155 16519
= 16520 1
+ 5 16517
+ 17 16519
= 16523 25
= 16519 1
* 64 17
spec 7905 17 7906
* 59 17
* 69 112
= 16529 3979
refl 16528
law 16531
subst 16530 59 64 7951 16532
= 1 16529
spec 84 17 7956
subst 16534 16528 16517 16535 16532
subst 16525 16528 16526 16533 16536
subst 16525 16526 16380 16527 16537
refl 16522
law 16539
subst 16524 16517 16380 16538 16540
+ 1 16519
= 16520 16542
refl 16518
law 16544
subst 16543 3774 5 14173 16545
subst 16521 16522 16515 16541 16546
spec 14180 7948 14181
subst 16514 16518 16515 16547 16548
subst 16514 16515 16381 16516 16549
= 16024 70
refl 481
law 16552
subst 16551 480 16040 16256 16553
subst 16511 16512 16381 16550 16554
refl 482
law 16556
subst 16510 481 16381 16555 16557
subst 16475 16476 16382 16509 16558
refl 483
law 16560
subst 16474 482 16382 16559 16561
subst 16379 16383 16033 16473 16562
refl 484
law 16564
subst 16378 483 16033 16563 16565
subst 16028 16360 16297 16377 16566
subst 16028 16297 16034 16359 16567
subst 16028 16034 486 16296 16568
gen 16569
gen 16570
gen 16571
mp 490 16022 16572
intro 16573
* 10873 5
* 11483 1
s 16576
= 16575 16577
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
= 58 446
imp 16585 89
all 16586
spec 12263 193 1943
spec 317 1 1943
mp 317 16588 16589
imp 710 186
imp 12119 16591
spec 15682 17 15683
spec 16592 112 16593
+ 193 5
= 16595 17
spec 499 5 1943
+ 6 17
= 16598 1
+ 51 13
+ 168 5
= 1 16601
= 16601 1
+ 51 17
+ 16604 5
= 16605 1
+ 51 18
= 16607 313
refl 6237
law 16609
subst 16608 8 13 14341 16610
+ 16604 1
+ 51 25
= 16612 16613
spec 6239 5 6240
spec 16614 1 16615
subst 16606 6237 16600 16611 16616
= 16601 13
= 168 1
+ 5 51
spec 13504 51 13505
+ 17 51
= 1 16622
= 16622 1
s 3509
s 3511
= 16626 193
refl 16625
law 16628
subst 16627 3509 5 3769 16629
addS 5 0
law 16631
subst 16624 16625 6 16630 16632
refl 16620
law 16634
subst 16623 16620 6 16633 16635
subst 16619 16620 6235 16621 16636
refl 7
law 16638
subst 16618 6 6235 16637 16639
subst 16603 6236 16600 16617 16640
subst 16602 7 16600 16641 16639
+ 313 5
spec 6239 1 6240
spec 6238 5 16644
= 16598 42
= 6 1
+ 1 51
spec 15 1 1943
spec 14 51 16649
= 1 16620
= 16620 1
+ 1 0
s 16653
= 16625 193
add0 1
law 16656
refl 16654
law 16658
subst 16655 16653 1 16657 16659
addS 1 0
law 16661
subst 16652 16654 193 16660 16662
refl 16648
law 16664
subst 16651 16648 193 16663 16665
subst 16647 16648 313 16650 16666
refl 16595
law 16668
subst 16646 193 313 16667 16669
subst 16599 16643 16600 16645 16670
subst 16599 16600 7 16642 16671
subst 16599 7 17 1943 16672
mp 16596 16597 16673
intro 16674
mp 501 16594 16675
mp 1588 16676 1943
mp 3159 16590 16677
* 12417 5
s 15945
= 16679 16680
imp 16681 89
all 16682
imp 16683 89
imp 16684 89
all 16685
imp 16686 89
* 10873 1
* 10872 10872
* 10872 16689
s 16690
= 16688 16691
imp 16692 89
all 16693
= 313 10872
imp 16695 89
all 16696
imp 16697 89
spec 428 458 1943
spec 5209 446 5210
mp 5199 16700 5212
mp 12310 16701 1943
mp 16698 16699 16702
* 638 765
s 16704
* 16705 5
s 15930
= 16706 16707
imp 16708 89
all 16709
imp 16710 89
imp 16711 89
all 16712
imp 16713 89
* 636 17
* 636 12416
* 16715 16716
+ 16717 5
* 12417 16718
= 16719 16680
imp 16720 89
all 16721
imp 16722 89
* 380 10872
* 9295 16724
+ 16725 1
spec 16712 16726 1943
* 10873 16726
* 11483 16725
s 16729
= 16728 16730
spec 16721 16725 1943
= 16719 1
* 10873 16725
+ 16734 16688
* 12417 16717
+ 16736 16679
= 16737 1
+ 16734 16691
* 12416 12416
* 12416 16740
s 16741
+ 16736 16742
= 16743 1
* 591 16725
s 16745
+ 16734 16746
* 11421 16717
s 16748
+ 16736 16749
= 16750 1
+ 10873 591
* 16752 16725
s 16753
+ 12417 11421
* 16755 16717
s 16756
* 1 16717
s 16758
= 16757 16759
= 1 11512
= 11512 1
+ 380 168
* 16763 590
s 16764
+ 636 380
* 16766 597
s 16767
= 16768 1
+ 10872 591
s 16770
= 1 16755
+ 12417 1
+ 12416 1
s 16774
= 16773 16775
spec 11 10872 1943
spec 16776 591 16777
refl 16752
law 16779
subst 16772 16752 16771 16778 16780
= 16768 193
* 16766 1
+ 646 385
= 16783 16784
+ 638 5
* 16786 1
+ 5342 59
= 16787 16788
all 16789
spec 80 380 1943
spec 16790 168 16791
spec 16785 590 16792
refl 16765
law 16794
subst 16782 16764 16770 16793 16795
subst 16769 16771 16752 16781 16796
s 5008
= 11512 16798
s 1273
= 1 16766
addS 380 17
law 16802
refl 16763
law 16804
subst 16801 16763 16800 16803 16805
= 638 193
+ 636 112
= 1 16808
refl 1273
law 16810
subst 16809 1273 127 1943 16811
refl 636
law 16813
subst 16807 127 1273 16812 16814
subst 14309 16800 16763 16806 16815
refl 11483
law 16817
subst 16799 636 16763 16816 16818
subst 16762 16765 16752 16797 16819
subst 16761 11483 16752 16820 16818
refl 16754
law 16822
subst 16760 16752 11483 16821 16823
+ 16734 16745
s 16825
+ 16736 16748
s 16827
= 16828 193
= 1 16756
* 16755 1
* 12417 1
* 11421 1
+ 16832 16833
= 16831 16834
+ 16705 5
* 16836 1
* 16705 1
+ 16838 59
= 16837 16839
all 16840
spec 80 10873 1943
spec 16841 591 16842
spec 16835 16725 16843
refl 16753
law 16845
subst 16830 16753 16825 16844 16846
refl 16826
law 16848
subst 16829 16825 16753 16847 16849
addS 16734 16745
law 16851
subst 16751 16826 16754 16850 16852
subst 16751 16754 16730 16824 16853
+ 16736 193
= 16743 16855
= 1 16748
= 16748 1
* 168 9295
* 590 16724
* 16859 16860
* 597 16716
* 1 16862
= 16863 16741
* 380 16715
= 1 16865
= 16865 1
* 380 278
* 636 10635
= 16869 646
refl 16868
law 16871
subst 16870 278 590 1943 16872
+ 16384 7171
+ 3945 16874
+ 5 16875
= 1 16869
= 16869 1
+ 5 3945
* 14881 16879
* 14288 14742
= 16881 1
+ 16879 16874
+ 14742 1
+ 17 16091
= 16884 16885
spec 14061 3945 14062
spec 16886 16874 16887
* 51 16879
* 112 16879
+ 16889 16890
* 51 14742
* 127 14742
+ 16892 16893
= 16894 1
+ 16879 16890
+ 14742 16893
= 16897 16884
= 16893 1
+ 7171 16384
+ 1 7217
= 16063 16901
spec 15 7171 1943
spec 16902 16384 16903
* 112 3945
+ 148 16905
* 127 3947
+ 146 16907
= 16908 1
+ 7171 16905
+ 7217 16907
= 16911 16063
= 16907 1
* 5 430
* 17 9024
= 16915 70
refl 16914
law 16917
subst 16916 430 3947 15115 16918
* 7171 17
* 7217 1
* 17 7684
= 16921 16922
spec 3971 112 3972
spec 16923 17 16924
* 148 17
* 146 112
= 16927 3979
refl 16926
law 16929
subst 16928 148 7171 15447 16930
= 1 16927
* 146 1
* 127 70
= 16933 16934
spec 7669 5 7670
spec 16935 17 16936
subst 16932 16926 16905 16937 16930
subst 16913 16926 16920 16931 16938
subst 16913 16920 16914 16925 16939
subst 16913 16914 16384 16919 16940
refl 16910
law 16942
subst 16912 16905 16384 16941 16943
+ 1 16907
= 16908 16945
refl 16906
law 16947
subst 16946 148 7171 15447 16948
subst 16909 16910 16900 16944 16949
* 127 25
+ 146 7684
= 16951 16952
* 446 8
+ 3975 7721
= 16954 16955
all 16956
spec 74 112 1943
spec 16957 5 16958
spec 16953 3945 16959
subst 16899 16906 16900 16950 16960
subst 16899 16900 16874 16904 16961
refl 16896
law 16963
subst 16898 16890 16874 16962 16964
+ 1 16893
= 16894 16966
= 16892 1
* 51 3945
+ 244 16969
+ 6537 15492
= 16971 1
+ 5 16969
+ 17 15492
= 16974 25
spec 56 3945 1943
refl 16973
law 16977
subst 16975 16969 3945 16976 16978
+ 1 15492
= 16971 16980
refl 16970
law 16982
subst 16981 244 5 8006 16983
subst 16972 16973 16879 16979 16984
spec 15512 3945 15513
subst 16968 16970 16879 16985 16986
refl 16891
law 16988
subst 16967 16889 16879 16987 16989
subst 16895 16896 16883 16965 16990
spec 15607 16879 15608
subst 16882 16891 16883 16991 16992
subst 16882 16883 16876 16888 16993
* 14881 278
* 14288 10635
= 16996 15605
= 10635 1
* 16604 5
* 14881 17
= 17000 1
+ 244 69
+ 6537 430
= 17003 1
+ 5 69
+ 17 430
= 17006 25
refl 17005
law 17008
subst 17007 69 3945 4004 17009
= 17003 16409
refl 17002
law 17012
subst 17011 244 5 8006 17013
subst 17004 17005 16879 17010 17014
= 15586 15589
spec 6601 17 6602
spec 17016 5 17017
subst 17001 17002 16879 17015 17018
= 10635 7948
= 380 1
spec 11934 51 11935
= 1 15070
= 15070 1
= 15074 193
add0 17
law 17026
refl 16626
law 17028
subst 17025 3511 17 17027 17029
addS 17 0
law 17031
subst 17024 16626 168 17030 17032
refl 16622
law 17034
subst 17023 16622 168 17033 17035
subst 17021 16622 16604 17022 17036
refl 278
law 17038
subst 17020 168 16604 17037 17039
subst 16998 16999 16879 17019 17040
refl 16995
law 17042
subst 16997 278 16879 17041 17043
* 1 10635
= 16869 17045
subst 17046 380 14881 15087 16872
subst 16878 16995 16880 17044 17047
subst 16878 16880 16876 16994 17048
subst 16877 16868 16876 17049 16872
+ 5 7171
* 16604 17051
+ 17 7217
* 14881 17053
= 17054 1
+ 3945 16384
+ 17051 17056
+ 3947 16483
+ 17053 17058
= 17059 1
+ 7171 17056
+ 5 17061
+ 7217 17058
+ 17 17063
= 17064 25
= 17063 1
+ 3945 16900
+ 7217 16483
+ 3947 17068
= 17069 16091
refl 17067
law 17071
subst 17070 16900 16874 16904 17072
+ 7217 16091
+ 3947 16063
= 17074 17075
+ 7173 8
+ 7173 1
+ 5 17078
= 17077 17079
all 17080
spec 34 7171 1943
spec 17081 3945 17082
spec 17076 16384 17083
subst 17066 17067 16875 17073 17084
refl 17062
law 17086
subst 17065 17061 16875 17085 17087
+ 17053 1
+ 17 16063
= 17089 17090
spec 14061 7171 14062
spec 17091 17056 17092
subst 17060 17062 16876 17088 17093
* 51 17051
* 17 17051
+ 17095 17096
* 51 17053
* 112 17053
+ 17098 17099
= 17100 1
+ 17051 17096
+ 17053 17099
= 17103 17089
= 17099 1
+ 69 16519
* 112 7217
+ 430 17107
= 17108 1
+ 3945 16519
+ 3947 17107
= 17111 16091
= 17107 1
* 3945 112
spec 4013 112 4014
* 430 127
= 17116 7762
refl 16529
law 17118
subst 17117 69 3945 4004 17119
= 1 17116
spec 16427 112 16428
subst 17121 16529 16519 17122 17119
subst 17113 16529 17114 17120 17123
subst 17113 17114 16384 17115 17124
refl 17110
law 17126
subst 17112 16519 16384 17125 17127
+ 1 17107
= 17108 17129
refl 17106
law 17131
subst 17130 69 3945 4004 17132
subst 17109 17110 17056 17128 17133
* 112 25
+ 430 335
= 17135 17136
spec 14940 5 14941
spec 17137 7171 17138
subst 17105 17106 17056 17134 17139
refl 17102
law 17141
subst 17104 17096 17056 17140 17142
+ 1 17099
= 17100 17144
= 17098 1
+ 244 16188
* 51 7217
+ 6537 17148
= 17149 1
+ 5 16188
+ 17 17148
= 17152 25
spec 56 7171 1943
refl 17151
law 17155
subst 17153 16188 7171 17154 17156
+ 1 17148
= 17149 17158
refl 17147
law 17160
subst 17159 244 5 8006 17161
subst 17150 17151 17051 17157 17162
spec 15512 7171 15513
subst 17146 17147 17051 17163 17164
refl 17097
law 17166
subst 17145 17095 17051 17165 17167
subst 17101 17102 17057 17143 17168
spec 17016 17051 17017
subst 17055 17097 17057 17169 17170
subst 17055 17057 16876 17094 17171
* 16604 9295
* 14881 16715
= 17174 15586
= 16715 1
* 14881 5
* 14288 17
= 17178 1
+ 244 148
+ 6537 146
= 17181 1
+ 5 148
+ 17 146
= 17184 25
refl 17183
law 17186
subst 17185 148 7171 15447 17187
+ 1 146
= 17181 17189
refl 17180
law 17191
subst 17190 244 5 8006 17192
subst 17182 17183 17051 17188 17193
spec 15607 5 15608
subst 17179 17180 17051 17194 17195
= 16715 7948
refl 9295
law 17198
subst 17197 380 14881 15087 17199
subst 17176 17177 17051 17196 17200
refl 17173
law 17202
subst 17175 9295 17051 17201 17203
* 1 16715
= 16865 17205
refl 16859
law 17207
subst 17206 168 16604 17037 17208
subst 16867 17173 17052 17204 17209
subst 16867 17052 16876 17172 17210
subst 16867 16876 16868 17050 17211
subst 16867 16868 10872 16873 17212
subst 16866 16859 10872 17213 17208
* 12416 1
= 17215 16741
= 1 16862
= 16862 1
* 590 380
* 17219 10872
* 597 636
* 17221 12416
* 1 12416
= 17222 17223
spec 5022 380 5023
refl 17220
law 17226
subst 17224 17219 10872 17225 17227
= 1 17222
* 17221 1
* 597 646
= 17230 17231
spec 5053 380 5054
spec 17232 10872 17233
subst 17229 17220 16860 17234 17227
subst 17218 17220 16689 17228 17235
refl 16860
law 17237
subst 17217 16860 16689 17236 17238
refl 16690
law 17240
subst 17216 16689 16860 17239 17241
subst 16864 10872 16859 17214 17242
* 16715 1
* 11421 17244
* 16865 3927
= 17245 17246
* 11467 59
* 643 8221
= 17248 17249
all 17250
* 6512 59
* 1194 70
= 17252 17253
all 17254
all 17255
spec 436 168 1943
spec 17256 590 17257
spec 17251 9295 17258
spec 17247 16724 17259
subst 16858 16861 16690 17243 17260
refl 16745
law 17262
subst 16857 16745 16690 17261 17263
refl 16739
law 17265
subst 16856 16690 16745 17264 17266
subst 16744 16747 16730 16854 17267
+ 16736 1
= 16737 17269
refl 16735
law 17271
subst 17270 16688 16691 1943 17272
subst 16738 16739 16730 17268 17273
+ 16717 1
* 12417 17275
+ 16736 16832
= 17276 17277
* 16705 8
+ 16706 16838
= 17279 17280
all 17281
spec 74 10873 1943
spec 17282 16725 17283
spec 17278 1 17284
subst 16733 16735 16730 17274 17285
mp 16731 16732 17286
intro 17287
mp 16723 16727 17288
intro 17289
mp 16714 1943 17290
intro 17291
gen 17292
mp 16694 16703 17293
intro 17294
dne 17295
mp 16687 1943 17296
intro 17297
gen 17298
mp 16587 16678 17299
intro 17300
dne 17301
mp 16584 1943 17302
intro 17303
gen 17304
mp 233 1943 17305
intro 17306
dne 17307
intro 17308
intro 17309
intro 17310
intro 17311
gen 17312
gen 17313
gen 17314
gen 17315
mp 479 16574 17316
intro 17317
* 9024 69
= 17319 1
* 112 83
* 112 69
* 127 17322
= 17323 1
* 112 7904
* 146 148
= 1 17326
spec 16935 70 16936
refl 432
law 17329
subst 17327 432 17325 17328 17330
= 17323 7684
= 17322 1
* 17 148
= 1 17334
= 17334 1
= 17334 70
refl 7904
law 17338
subst 17337 70 7948 16140 17339
subst 17336 16517 16380 16538 17340
subst 17335 7904 16380 17341 17339
* 17 64
= 16905 1
* 1 69
= 16914 59
refl 17345
law 17347
subst 17346 69 3945 4004 17348
* 7948 5
spec 16134 5 16135
* 70 5
= 16926 7948
refl 17352
law 17354
subst 17353 70 7948 16140 17355
= 1 16926
spec 3970 5 16145
subst 17357 17352 17343 17358 17355
subst 17344 17352 17350 17356 17359
subst 17344 17350 17345 17351 17360
subst 17344 17345 16380 17349 17361
= 17322 335
refl 83
law 17364
subst 17363 59 64 7951 17365
subst 17333 17343 16380 17362 17366
subst 17333 16380 7904 17342 17367
refl 17321
law 17369
subst 17332 83 7904 17368 17370
subst 17324 17325 432 17331 17371
spec 15423 59 15424
subst 17320 17321 432 17372 17373
gen 17374
gen 17375
gen 17376
gen 17377
mp 437 17318 17378
intro 17379
spec 419 1 1943
mp 326 17381 1943
* 17 16029
s 17383
= 1221 17384
imp 17385 89
all 17386
imp 17387 89
s 59
* 6 17389
= 17390 423
spec 17386 17389 1943
s 64
* 193 17393
* 1 1
* 1 17395
s 17396
= 17394 17397
subst 2917 5 193 1943 3188
* 6 5
s 17400
* 11109 17401
= 17402 1
+ 17395 17396
+ 17395 17404
+ 17395 17405
+ 1 17406
+ 1 17407
+ 1 17408
+ 51 17409
+ 51 17410
* 193 193
* 193 17412
s 17413
* 6 6
* 6 17415
s 17416
= 1 17417
= 17417 1
+ 17410 51
+ 421 422
+ 421 17421
+ 421 17422
+ 5 17423
+ 5 17424
+ 5 17425
+ 51 17426
+ 17427 51
= 17428 1
+ 17409 51
+ 51 17430
+ 17426 51
+ 51 17432
= 17433 313
= 17432 1
+ 51 17408
+ 1 17436
spec 15542 17408 15544
+ 17408 51
+ 1 17439
+ 17425 51
+ 5 17441
= 17442 8
= 17441 1
+ 51 17407
+ 1 17445
spec 15542 17407 15544
+ 17407 51
+ 1 17448
+ 17424 51
+ 5 17450
= 17451 8
= 17450 1
+ 51 17406
+ 1 17454
spec 15542 17406 15544
+ 17406 51
+ 1 17457
+ 17423 51
+ 5 17459
= 17460 8
= 17459 1
+ 51 17405
+ 17395 17463
+ 421 313
+ 421 1
+ 51 17466
= 17465 17467
+ 16029 8
+ 16029 1
+ 5 17470
= 17469 17471
all 17472
spec 34 17395 1943
spec 17473 51 17474
spec 17468 17405 17475
+ 17405 51
+ 17395 17477
+ 17422 51
+ 421 17479
= 17480 17466
= 17479 1
+ 51 17404
+ 17395 17483
spec 17468 17404 17475
+ 17404 51
+ 17395 17486
+ 17421 51
+ 421 17488
= 17489 17466
= 17488 1
+ 51 17396
+ 17395 17492
spec 17468 17396 17475
+ 17396 51
+ 17395 17495
+ 422 51
+ 421 17497
= 17498 17466
+ 422 1
+ 1 422
= 17500 17501
spec 15 17396 1943
spec 17502 51 17503
refl 17496
law 17505
subst 17499 17495 17492 17504 17506
+ 17421 1
+ 421 17500
= 17508 17509
+ 16029 5
+ 17511 1
= 17512 17469
all 17513
spec 23 17395 1943
spec 17514 17396 17515
spec 17510 51 17516
subst 17491 17496 17493 17507 17517
subst 17491 17493 17483 17494 17518
refl 17487
law 17520
subst 17490 17486 17483 17519 17521
+ 17422 1
+ 421 17508
= 17523 17524
spec 17514 17404 17515
spec 17525 51 17526
subst 17482 17487 17484 17522 17527
subst 17482 17484 17463 17485 17528
refl 17478
law 17530
subst 17481 17477 17463 17529 17531
+ 17423 1
+ 421 17523
= 17533 17534
spec 17514 17405 17515
spec 17535 51 17536
subst 17462 17478 17464 17532 17537
subst 17462 17464 17454 17476 17538
refl 17458
law 17540
subst 17461 17457 17454 17539 17541
+ 17424 1
+ 5 17533
= 17543 17544
spec 22 17406 14102
spec 17545 51 17546
subst 17453 17458 17455 17542 17547
subst 17453 17455 17445 17456 17548
refl 17449
law 17550
subst 17452 17448 17445 17549 17551
+ 17425 1
+ 5 17543
= 17553 17554
spec 22 17407 14102
spec 17555 51 17556
subst 17444 17449 17446 17552 17557
subst 17444 17446 17436 17447 17558
refl 17440
law 17560
subst 17443 17439 17436 17559 17561
+ 17426 1
+ 5 17553
= 17563 17564
spec 22 17408 14102
spec 17565 51 17566
subst 17435 17440 17437 17562 17567
subst 17435 17437 17410 17438 17568
refl 17431
law 17570
subst 17434 17430 17410 17569 17571
+ 17427 1
+ 51 17563
= 17573 17574
spec 6239 17409 6240
spec 17575 51 17576
subst 17429 17431 17411 17572 17577
s 17410
= 1 17428
+ 17410 0
s 17581
+ 17427 0
s 17583
= 17584 193
add0 17410
law 17586
refl 17582
law 17588
subst 17585 17581 17410 17587 17589
addS 17410 0
law 17591
subst 17429 17582 17579 17590 17592
refl 17420
law 17594
subst 17580 17420 17579 17593 17595
= 17417 193
= 17416 1
+ 1 17395
+ 1 17599
+ 51 17600
* 313 17601
+ 5 421
+ 5 17603
+ 51 17604
* 6235 17605
= 17606 1
+ 1 17405
+ 17601 17608
+ 5 17422
+ 17605 17610
= 17611 1
+ 17600 17608
+ 51 17613
+ 17604 17610
+ 51 17615
= 17616 313
= 17615 1
+ 17599 17608
+ 1 17619
+ 17603 17610
+ 5 17621
= 17622 8
= 17621 1
+ 17395 17608
+ 1 17625
+ 421 17610
+ 5 17627
= 17628 8
+ 421 8
+ 5 17466
= 17630 17631
spec 17473 1 17474
spec 17632 17405 17633
refl 17626
law 17635
subst 17629 17625 17407 17634 17636
+ 17603 1
= 17638 17631
spec 22 17395 14102
spec 17639 17608 17640
subst 17624 17626 17408 17637 17641
refl 17620
law 17643
subst 17623 17619 17408 17642 17644
+ 17604 1
+ 5 17638
= 17646 17647
spec 22 17599 14102
spec 17648 17608 17649
subst 17618 17620 17409 17645 17650
refl 17614
law 17652
subst 17617 17613 17409 17651 17653
+ 17605 1
+ 51 17646
= 17655 17656
spec 6239 17600 6240
spec 17657 17608 17658
subst 17612 17614 17410 17654 17659
* 51 17601
* 1 17601
+ 17661 17662
* 51 17605
* 5 17605
+ 17664 17665
= 17666 1
+ 17601 17662
+ 17605 17665
= 17669 17655
= 17665 1
* 1 17600
+ 52 17672
* 5 17604
+ 3774 17674
= 17675 1
+ 1 17672
+ 5 17674
= 17678 8
= 17674 1
* 1 17599
+ 17395 17681
* 5 17603
+ 421 17683
= 17684 17466
* 5 8
+ 421 59
= 17686 17687
spec 73 1 14201
spec 17688 17395 17689
refl 17682
law 17691
subst 17685 17681 17404 17690 17692
spec 17688 17599 17689
subst 17680 17682 17405 17693 17694
refl 17677
law 17696
subst 17679 17672 17405 17695 17697
+ 1 17674
= 17675 17699
refl 17673
law 17701
subst 17700 52 1 3777 17702
subst 17676 17677 17608 17698 17703
spec 14215 17600 14216
subst 17671 17673 17608 17704 17705
refl 17668
law 17707
subst 17670 17662 17608 17706 17708
+ 1 17665
= 17666 17710
= 17664 1
* 51 17600
+ 16185 17713
* 51 17604
+ 16185 17715
= 17716 1
+ 51 17713
+ 51 17715
= 17719 313
= 17715 1
* 51 17599
+ 55 17722
* 51 17603
+ 244 17724
= 17725 1
+ 1 17722
+ 5 17724
= 17728 8
= 17724 1
* 51 17395
+ 55 17731
* 51 421
+ 244 17733
= 17734 1
+ 1 17731
+ 5 17733
= 17737 8
spec 56 17395 1943
refl 17736
law 17740
subst 17738 17731 17395 17739 17741
+ 1 17733
= 17734 17743
refl 17732
law 17745
subst 17744 55 1 8387 17746
subst 17735 17736 17599 17742 17747
spec 7839 1 7840
spec 7838 17395 17749
subst 17730 17732 17599 17748 17750
refl 17727
law 17752
subst 17729 17722 17599 17751 17753
+ 1 17724
= 17725 17755
refl 17723
law 17757
subst 17756 55 1 8387 17758
subst 17726 17727 17600 17754 17759
spec 7838 17599 17749
subst 17721 17723 17600 17760 17761
refl 17718
law 17763
subst 17720 17713 17600 17762 17764
+ 1 17715
= 17716 17766
refl 17714
law 17768
subst 17767 16185 51 16200 17769
subst 17717 17718 17601 17765 17770
spec 16207 17600 16208
subst 17712 17714 17601 17771 17772
refl 17663
law 17774
subst 17711 17661 17601 17773 17775
subst 17667 17668 17609 17709 17776
spec 6601 1 6602
spec 6600 17601 17778
subst 17607 17663 17609 17777 17779
subst 17607 17609 17410 17660 17780
* 313 17412
* 6235 17415
= 17783 6598
= 17415 1
* 313 313
* 6235 6235
= 17787 1
+ 313 17599
spec 6238 17599 16644
* 1 313
+ 16205 17791
* 51 6235
* 5 6235
+ 17793 17794
= 17795 1
+ 313 17791
+ 6235 17794
= 17798 6236
= 17794 1
+ 52 17395
+ 3774 421
+ 1 421
= 17802 17803
refl 17801
law 17805
subst 17804 52 1 3777 17806
spec 14215 1 14216
subst 17800 17801 17599 17807 17808
refl 17797
law 17810
subst 17799 17791 17599 17809 17811
+ 1 17794
= 17795 17813
= 17793 1
+ 16185 244
= 17816 1
+ 51 55
+ 51 244
= 17819 313
refl 17818
law 17821
subst 17820 55 1 8387 17822
+ 1 244
= 17816 17824
refl 16206
law 17826
subst 17825 16185 51 16200 17827
subst 17817 17818 313 17823 17828
spec 16207 1 16208
subst 17815 16206 313 17829 17830
refl 17792
law 17832
subst 17814 16205 313 17831 17833
subst 17796 17797 17789 17812 17834
spec 6600 313 17778
subst 17788 17792 17789 17835 17836
subst 17788 17789 17601 17790 17837
* 313 193
* 6235 6
= 17840 6598
refl 17839
law 17842
subst 17841 193 313 16667 17843
* 1 6
= 17415 17845
refl 17412
law 17847
subst 17846 193 313 16667 17848
subst 17785 17839 17786 17844 17849
subst 17785 17786 17601 17838 17850
refl 17782
law 17852
subst 17784 17412 17601 17851 17853
* 1 17415
= 17416 17855
refl 17413
law 17857
subst 17856 193 313 16667 17858
subst 17598 17782 17602 17854 17859
subst 17598 17602 17410 17781 17860
refl 17414
law 17862
subst 17597 17413 17410 17861 17863
subst 17419 17579 17420 17596 17864
subst 17419 17420 17411 17578 17865
subst 17418 17414 17411 17866 17863
+ 51 313
+ 51 17599
* 17868 17869
+ 51 6235
+ 51 17603
* 17871 17872
= 17873 1
+ 1 17608
+ 51 17875
+ 17869 17876
+ 5 17610
+ 51 17878
+ 17872 17879
= 17880 1
+ 17599 17876
+ 51 17882
+ 17603 17879
+ 51 17884
= 17885 313
= 17884 1
+ 17395 17876
+ 1 17888
+ 421 17879
+ 5 17890
= 17891 8
= 17890 1
+ 17395 17875
+ 51 17894
+ 421 17878
+ 51 17896
= 17897 313
= 17896 1
spec 17632 17608 17633
subst 17899 17626 17408 17637 17900
refl 17895
law 17902
subst 17898 17894 17408 17901 17903
spec 17468 17875 17475
subst 17893 17895 17436 17904 17905
refl 17889
law 17907
subst 17892 17888 17436 17906 17908
spec 17639 17876 17640
subst 17887 17889 17437 17909 17910
subst 17887 17437 17410 17438 17911
refl 17883
law 17913
subst 17886 17882 17410 17912 17914
+ 17872 1
+ 51 17638
= 17916 17917
spec 6239 17599 6240
spec 17918 17876 17919
subst 17881 17883 17411 17915 17920
* 51 17869
* 313 17869
+ 17922 17923
* 51 17872
* 6235 17872
+ 17925 17926
= 17927 1
+ 17869 17923
+ 17872 17926
= 17930 17916
= 17926 1
+ 1 17404
+ 17869 17933
+ 5 17421
+ 17872 17935
= 17936 1
+ 17599 17933
+ 51 17938
+ 17603 17935
+ 51 17940
= 17941 313
= 17940 1
+ 17395 17933
+ 1 17944
+ 421 17935
+ 5 17946
= 17947 8
spec 17632 17404 17633
refl 17945
law 17950
subst 17948 17944 17608 17949 17951
spec 17639 17933 17640
subst 17943 17945 17875 17952 17953
refl 17939
law 17955
subst 17942 17938 17875 17954 17956
spec 17918 17933 17919
subst 17937 17939 17876 17957 17958
* 1 17869
+ 17922 17960
* 5 17872
+ 17925 17962
= 17963 1
+ 17869 17960
+ 17872 17962
= 17966 17916
= 17962 1
+ 52 17681
+ 3774 17683
= 17970 1
+ 1 17681
+ 5 17683
= 17973 8
refl 17972
law 17975
subst 17974 17681 17404 17690 17976
+ 1 17683
= 17970 17978
refl 17969
law 17980
subst 17979 52 1 3777 17981
subst 17971 17972 17933 17977 17982
spec 14215 17599 14216
subst 17968 17969 17933 17983 17984
refl 17965
law 17986
subst 17967 17960 17933 17985 17987
+ 1 17962
= 17963 17989
= 17925 1
+ 16185 17722
+ 16185 17724
= 17993 1
+ 51 17722
+ 51 17724
= 17996 313
refl 17995
law 17998
subst 17997 17722 17599 17751 17999
= 17993 17755
refl 17992
law 18002
subst 18001 16185 51 16200 18003
subst 17994 17995 17869 18000 18004
spec 16207 17599 16208
subst 17991 17992 17869 18005 18006
refl 17961
law 18008
subst 17990 17922 17869 18007 18009
subst 17964 17965 17934 17988 18010
spec 6600 17869 17778
subst 17932 17961 17934 18011 18012
subst 17932 17934 17876 17959 18013
refl 17929
law 18015
subst 17931 17923 17876 18014 18016
+ 1 17926
= 17927 18018
refl 17924
law 18020
subst 18019 17922 17869 18007 18021
subst 17928 17929 17877 18017 18022
* 17871 1
+ 55 6598
= 18024 18025
spec 6601 313 6602
spec 18026 17869 18027
subst 17874 17924 17877 18023 18028
subst 17874 17877 17411 17921 18029
* 193 1
s 18031
* 17868 18032
* 17871 17401
= 18034 18024
= 17401 1
+ 17599 51
+ 17603 51
= 18038 1
+ 51 17395
+ 1 18040
spec 15542 17395 15544
+ 17395 51
+ 1 18043
+ 421 51
+ 5 18045
= 18046 8
= 17466 17803
spec 15 17395 1943
spec 18048 51 18049
refl 18044
law 18051
subst 18047 18043 18040 18050 18052
spec 17639 51 17640
subst 18039 18044 18041 18053 18054
subst 18039 18041 17869 18042 18055
s 17599
= 1 18038
+ 17599 0
s 18059
+ 17603 0
s 18061
= 18062 193
add0 17599
law 18064
refl 18060
law 18066
subst 18063 18059 17599 18065 18067
addS 17599 0
law 18069
subst 18039 18060 18057 18068 18070
refl 18037
law 18072
subst 18058 18037 18057 18071 18073
= 17401 193
= 17400 1
* 313 1
* 6235 5
= 18078 1
+ 55 17395
+ 244 421
= 18081 17803
refl 18080
law 18083
subst 18082 55 1 8387 18084
spec 6600 1 17778
subst 18079 18080 17599 18085 18086
= 17400 64
refl 18031
law 18089
subst 18088 193 313 16667 18090
subst 18076 18077 17599 18087 18091
refl 18032
law 18093
subst 18075 18031 17599 18092 18094
subst 18036 18057 18037 18074 18095
subst 18036 18037 17869 18056 18096
refl 18033
law 18098
subst 18035 18032 17869 18097 18099
* 1 17401
= 17402 18101
s 193
= 11109 1
+ 313 51
+ 6235 51
= 18106 1
+ 51 16648
+ 51 16620
= 18109 313
refl 18108
law 18111
subst 18110 16648 313 16650 18112
spec 6238 51 16644
subst 18107 18108 17868 18113 18114
s 313
= 1 18106
+ 313 0
s 18118
+ 6235 0
s 18120
= 18121 193
add0 313
law 18123
refl 18119
law 18125
subst 18122 18118 313 18124 18126
addS 313 0
law 18128
subst 18107 18119 18116 18127 18129
refl 18105
law 18131
subst 18117 18105 18116 18130 18132
= 11109 193
refl 18103
law 18135
subst 18134 193 313 16667 18136
subst 18104 18116 18105 18133 18137
subst 18104 18105 17868 18115 18138
* 18103 18032
refl 18140
law 18141
subst 18102 18103 17868 18139 18142
subst 17403 18033 17870 18100 18143
subst 17403 17870 17411 18030 18144
subst 17403 17411 17414 17867 18145
subst 17398 193 5 17399 18146
mp 17391 17392 18147
intro 18148
mp 17388 1943 18149
intro 18150
gen 18151
mp 196 17382 18152
intro 18153
dne 18154
intro 18155
gen 18156
mp 429 17380 18157
intro 18158
spec 198 1 1943
spec 3834 1 3835
mp 326 18161 1943
subst 3191 1 0 1943 3275
mp 3832 18162 18163
intro 18164
mp 192 18160 18165
intro 18166
gen 18167
mp 420 18159 18168
intro 18169
imp 407 89
all 18171
= 12803 17
imp 18173 89
all 18174
imp 18175 89
imp 18176 89
imp 691 18177
imp 18178 89
imp 18179 89
all 18180
imp 18181 89
* 193 5
spec 397 18183 1943
spec 18182 17 18184
imp 699 89
all 18186
imp 18187 89
spec 18186 1 1943
imp 12810 699
* 459 1
+ 18191 5
= 18192 590
imp 18193 89
all 18194
imp 18195 89
imp 18196 89
imp 10600 18197
imp 18198 89
imp 18199 10609
all 18200
= 400 597
imp 18202 89
all 18203
imp 18204 89
imp 18205 89
imp 268 18206
imp 18207 89
= 597 270
imp 18209 89
all 18210
imp 18211 89
imp 18212 89
imp 268 18213
imp 18214 89
imp 18208 18215
all 18216
all 18217
spec 411 112 1943
spec 18218 17 18219
spec 18201 5 18220
spec 18190 1 18221
mp 407 18222 1943
mp 277 18189 18223
intro 18224
mp 18188 1943 18225
intro 18226
gen 18227
mp 18172 18185 18228
intro 18229
dne 18230
gen 18231
gen 18232
gen 18233
mp 418 18170 18234
intro 18235
mp 406 1943 12949
intro 18237
dne 18238
mp 268 1943 18239
mp 404 1943 1943
intro 18241
intro 18242
mp 406 1943 18243
intro 18244
dne 18245
spec 542 1 1943
= 1 12962
subst 18248 400 127 1943 12970
subst 9258 400 270 12971 18249
mp 271 18247 18250
intro 18251
mp 544 1943 18252
intro 18253
gen 18254
mp 403 18246 18255
intro 18256
dne 18257
mp 274 18240 18258
intro 18259
intro 18260
gen 18261
gen 18262
gen 18263
gen 18264
mp 412 18236 18265
intro 18266
= 386 168
imp 18268 89
all 18269
imp 18270 89
imp 18271 89
imp 384 18272
imp 18273 89
imp 18274 89
all 18275
imp 18276 89
imp 396 18277
all 18278
= 7 168
imp 18280 89
all 18281
imp 18282 89
+ 1221 5
= 18284 0
imp 18285 89
all 18286
imp 18287 89
imp 18288 89
imp 18283 18289
imp 18290 89
imp 18291 89
all 18292
imp 18293 89
ind 396
+ 58 0
= 18296 0
imp 18297 89
all 18298
imp 18299 89
imp 18300 89
imp 317 18301
imp 18302 89
spec 18292 0 1943
mp 317 1943 16589
* 193 0
+ 18306 0
= 18307 0
spec 18298 0 1943
* 6 0
+ 18310 0
= 18311 1
mul0 193
law 18313
add0 18306
law 18315
subst 18312 18306 0 18314 18316
mp 18308 18309 18317
intro 18318
mp 18300 18305 18319
intro 18320
mp 18303 18304 18321
intro 18322
mp 18294 18295 18323
+ 646 5
= 18325 380
imp 18326 89
all 18327
imp 18328 89
imp 18329 89
imp 3265 18330
imp 18331 89
imp 18332 89
all 18333
imp 18334 89
mp 390 1943 1943
intro 18336
intro 18337
mp 392 1943 18338
intro 18339
dne 18340
+ 5342 5
= 18342 636
imp 18343 89
all 18344
imp 18345 89
imp 18346 89
imp 15788 18347
imp 18348 89
imp 18349 89
all 18350
imp 18351 89
= 6 380
imp 18353 89
= 10812 636
imp 18355 89
all 18356
imp 18357 89
+ 646 168
= 18359 380
imp 18360 89
all 18361
imp 18362 89
imp 18363 89
imp 18358 18364
imp 18365 89
spec 18350 6 1943
imp 16619 89
= 10817 5
imp 18369 89
all 18370
imp 18371 89
imp 18368 18372
imp 3450 18373
spec 210 6 1943
spec 18374 380 18375
mp 12136 18376 1943
mp 18354 18377 1943
mp 18358 1943 18378
+ 385 6
= 18380 168
spec 18361 1 1943
+ 643 168
= 18383 1
s 386
s 12992
= 18386 193
refl 18385
law 18388
subst 18387 386 17 1943 18389
addS 385 5
law 18391
subst 18384 18385 168 18390 18392
mp 18381 18382 18393
intro 18394
mp 18363 18379 18395
intro 18396
mp 18366 18367 18397
intro 18398
mp 18352 1943 18399
intro 18400
+ 646 0
= 18402 380
imp 18403 89
all 18404
imp 18405 89
imp 18406 89
imp 5203 18407
imp 18408 89
spec 18350 0 1943
spec 317 112 1943
mp 5203 1943 18411
* 380 193
+ 18413 0
= 18414 168
spec 18404 193 1943
+ 13403 0
= 18417 1
+ 385 380
= 13248 1
+ 64 1
+ 64 168
= 18421 18422
= 1 636
= 1 168
refl 6
law 18426
subst 18425 6 380 1943 18427
refl 380
law 18429
subst 18424 380 6 18428 18430
+ 58 6
refl 18432
law 18433
subst 18423 6 380 18431 18434
subst 18420 18380 168 18393 18435
mulS 380 1
law 18437
add0 18413
law 18439
subst 18418 18413 18419 18438 18440
subst 18418 18419 168 18436 18441
mp 18415 18416 18442
intro 18443
mp 18406 18412 18444
intro 18445
mp 18409 18410 18446
intro 18447
mp 18352 1943 18448
intro 18449
mp 18354 18401 18450
intro 18451
dne 18452
mp 18352 1943 18453
intro 18454
gen 18455
mp 389 18341 18456
intro 18457
dne 18458
intro 18459
mp 392 1943 13139
intro 18461
dne 18462
mp 384 18460 18463
mp 18335 1943 18464
intro 18465
gen 18466
mp 395 1943 18467
intro 18468
dne 18469
intro 18470
gen 18471
mp 18279 18324 18472
gen 18473
mp 398 18267 18474
intro 18475
= 8 380
imp 18477 89
all 18478
imp 18479 89
imp 18480 365
imp 326 18481
all 18482
imp 18483 369
imp 18484 89
imp 18485 89
imp 326 18486
imp 18487 89
imp 18488 89
all 18489
imp 18490 89
imp 377 18491
all 18492
imp 216 89
all 18494
imp 18495 89
imp 18496 365
imp 326 18497
all 18498
imp 18499 200
imp 18500 89
imp 18501 89
imp 326 18502
imp 18503 89
imp 18504 89
all 18505
imp 18506 89
ind 377
= 59 168
imp 18509 89
all 18510
imp 18511 89
imp 18496 18512
imp 326 18513
all 18514
imp 102 89
imp 18515 18516
imp 18517 89
imp 18518 89
imp 317 18519
imp 18520 89
spec 18505 193 1943
= 313 0
imp 18523 89
all 18524
imp 18525 89
spec 181 0 1943
imp 108 326
imp 322 18528
all 18529
spec 125 51 1943
spec 18530 1 18531
spec 18529 0 18532
mp 326 18533 1943
mp 18496 18534 1943
mp 18526 18527 18535
intro 18536
dne 18537
intro 18538
intro 18539
gen 18540
mp 18515 1943 18541
mp 102 18542 12785
intro 18543
mp 18518 18305 18544
intro 18545
mp 18521 18522 18546
intro 18547
mp 18507 18508 18548
= 8 636
imp 18550 89
all 18551
imp 18552 89
imp 18553 365
imp 326 18554
all 18555
imp 710 89
imp 18556 18557
imp 18558 89
imp 18559 89
imp 326 18560
imp 18561 89
imp 18562 89
all 18563
imp 18564 89
* 5 168
= 313 18566
imp 18567 89
all 18568
imp 18569 89
* 17 380
= 59 18571
imp 18572 89
all 18573
imp 18574 89
imp 18480 18575
imp 326 18576
all 18577
= 113 18566
imp 18579 89
all 18580
imp 18581 89
imp 18582 89
imp 18578 18583
imp 18584 89
imp 18585 89
imp 18570 18586
imp 18587 89
spec 18563 17845 1943
= 313 168
imp 18590 89
all 18591
imp 18592 89
spec 333 1 1943
spec 332 6 18594
mp 326 18595 1943
spec 317 5 1943
mp 18593 18596 18597
mp 18570 1943 18598
imp 18425 89
= 70 112
imp 18601 89
all 18602
imp 18603 89
= 70 148
imp 18605 89
all 18606
imp 18607 89
imp 18604 18608
spec 346 1 1943
spec 345 5 18610
spec 18609 168 18611
imp 445 494
imp 326 18613
spec 18614 1 1943
mp 326 18615 1943
spec 348 17 15911
spec 209 168 15909
mp 18480 18618 1943
mp 18600 18619 1943
mp 384 18617 18620
mp 361 18616 18621
mp 365 18612 18622
mp 18575 1943 18623
intro 18624
= 64 18566
spec 18573 5 1943
= 7948 18571
subst 3191 1 168 1943 3275
* 1 380
= 385 18630
spec 66 168 1943
spec 18631 5 18632
subst 18628 168 1 18629 18633
mp 18626 18627 18634
intro 18635
mp 18575 1943 18636
intro 18637
mp 18600 18625 18638
intro 18639
dne 18640
intro 18641
intro 18642
gen 18643
mp 18578 1943 18644
= 8 18566
imp 18646 89
all 18647
imp 18648 89
spec 11926 1 11927
spec 13641 17845 18650
mp 121 18651 1943
spec 356 1 1943
spec 355 6 18653
mp 18593 18654 18597
mp 18649 18652 18655
mp 18582 18645 18656
intro 18657
mp 18585 18599 18658
intro 18659
mp 18588 18589 18660
intro 18661
intro 18662
mp 121 1943 1943
intro 18664
intro 18665
mp 370 1943 18666
intro 18667
dne 18668
mp 121 18663 18669
intro 18670
mp 368 1943 1943
intro 18672
intro 18673
mp 370 1943 18674
intro 18675
dne 18676
mp 368 18671 18677
intro 18678
mp 371 1943 1943
intro 18680
intro 18681
mp 373 1943 18682
intro 18683
dne 18684
mp 371 18679 18685
intro 18686
mp 373 1943 12097
intro 18688
dne 18689
mp 326 18687 18690
intro 18691
mp 374 18692 1943
mp 18565 1943 18693
intro 18694
gen 18695
mp 376 1943 18696
intro 18697
dne 18698
intro 18699
gen 18700
mp 18493 18549 18701
gen 18702
mp 379 18476 18703
intro 18704
+ 14155 1
= 18706 69
imp 18707 89
all 18708
imp 18709 89
= 25 14155
imp 18711 89
all 18712
imp 18713 89
= 113 14926
imp 18715 89
all 18716
imp 18717 89
+ 14926 1
= 18719 5
imp 18720 89
all 18721
imp 18722 89
imp 18723 121
imp 18718 18724
spec 13642 3774 13643
spec 18725 59 18726
= 5 3774
imp 3030 121
spec 110 5 1943
spec 18729 3774 18730
= 1 14155
refl 3774
law 18733
subst 18732 3774 5 14173 18734
mp 18728 18731 18735
mp 18714 18727 18736
= 18719 148
imp 18738 89
all 18739
imp 18740 89
imp 326 18741
imp 2926 18742
= 147 14937
imp 18744 89
all 18745
imp 18746 89
imp 108 18747
imp 2982 18748
all 18749
= 2081 112
imp 18751 89
all 18752
imp 18753 89
+ 3950 1
= 18755 148
imp 18756 89
all 18757
imp 18758 89
imp 108 18759
imp 18754 18760
all 18761
all 18762
spec 157 5 1943
spec 18763 5 18764
spec 18750 51 18765
spec 18743 1 18766
mp 3481 18767 12130
mp 326 18768 1943
mp 18710 18737 18769
intro 18770
gen 18771
gen 18772
mp 357 18705 18773
intro 18774
+ 16622 1
= 18776 16620
imp 18777 89
all 18778
imp 18779 89
= 6673 18
imp 18781 89
all 18782
imp 18783 89
imp 18784 13639
all 18785
spec 166 5 1943
spec 18786 1 18787
spec 164 51 18788
= 169 16620
imp 18790 89
all 18791
imp 18792 89
= 18776 168
imp 18794 89
all 18795
imp 18796 89
+ 15070 1
= 18798 380
imp 18799 89
all 18800
imp 18801 89
= 18798 5
imp 18803 89
all 18804
imp 18805 89
imp 3450 18806
imp 18802 18807
+ 14310 1
= 18809 17
imp 18810 89
all 18811
imp 18812 89
= 18809 5
imp 18814 89
all 18815
imp 18816 89
imp 108 18817
imp 18813 18818
all 18819
spec 125 16620 1943
spec 18820 6 18821
spec 18808 16648 18822
= 16620 6
imp 16624 18806
spec 110 16620 1943
spec 18825 6 18826
subst 18425 6 6235 16637 18427
subst 16624 6235 6 18828 16621
mp 18824 18827 18829
mp 18797 18823 18830
= 7 16620
imp 18832 89
all 18833
imp 18834 89
= 740 168
imp 18836 89
all 18837
imp 18838 89
imp 186 3450
imp 18839 18840
spec 3459 193 3460
spec 18841 16648 18842
mp 173 18843 1943
= 193 16648
imp 16647 186
spec 110 193 1943
spec 18846 16648 18847
subst 16651 16648 313 16650 16665
subst 16647 313 16648 18849 16667
mp 18845 18848 18850
mp 18835 18844 18851
mp 18793 18831 18852
mp 18780 18789 18853
intro 18854
gen 18855
gen 18856
mp 350 18775 18857
intro 18858
= 7684 430
imp 18860 89
all 18861
imp 18862 89
* 112 64
= 18864 69
spec 18861 64 1943
* 127 3945
= 18867 1
* 335 5
* 14937 17
= 18870 7948
refl 18869
law 18872
subst 18871 335 17 1943 18873
= 1 18870
spec 7669 1 7670
spec 14972 5 18876
subst 18875 18869 18864 18877 18873
subst 18868 18869 69 18874 18878
mp 18865 18866 18879
intro 18880
mp 18863 1943 18881
intro 18882
gen 18883
mp 338 1943 18884
intro 18885
dne 18886
intro 18887
gen 18888
gen 18889
gen 18890
mp 347 18859 18891
intro 18892
+ 16185 1
= 18894 69
imp 18895 89
all 18896
imp 18897 89
= 313 16185
imp 18899 89
all 18900
imp 18901 89
= 18894 5
imp 18903 89
all 18904
imp 18905 89
imp 18906 326
imp 18902 18907
spec 18530 16185 18531
spec 18908 59 18909
= 51 16185
= 51 1
imp 18912 326
spec 110 51 1943
spec 18913 16185 18914
= 1 16185
refl 16185
law 18917
subst 18916 16185 51 16200 18918
mp 18911 18915 18919
mp 18902 18910 18920
= 18894 148
imp 18922 89
all 18923
imp 18924 89
imp 326 18925
imp 571 18926
= 13699 14937
imp 18928 89
all 18929
imp 18930 89
imp 108 18931
imp 441 18932
all 18933
spec 13714 5 13715
spec 18934 51 18935
spec 18927 1 18936
mp 322 18937 1943
mp 326 18938 1943
mp 18898 18921 18939
intro 18940
intro 18941
gen 18942
gen 18943
mp 334 18893 18944
intro 18945
imp 97 317
spec 175 0 1943
spec 18947 1 18948
mp 97 18949 15687
gen 18950
mp 318 18946 18951
intro 18952
= 51 251
imp 18954 89
all 18955
imp 18956 89
imp 18957 89
imp 249 18958
imp 18959 89
= 51 270
imp 18961 89
all 18962
imp 18963 89
imp 18964 89
imp 268 18965
imp 18966 89
= 51 289
imp 18968 89
all 18969
imp 18970 89
imp 18971 89
imp 287 18972
imp 18973 89
imp 18967 18974
imp 262 18975
all 18976
all 18977
imp 18960 89
imp 18978 18979
imp 18980 89
imp 18981 89
imp 18960 18982
imp 18983 89
imp 18984 89
all 18985
imp 18986 89
spec 310 51 1943
s 16185
= 243 18989
imp 18990 89
all 18991
imp 18992 89
* 1 18989
+ 18994 51
= 51 18995
imp 18996 89
all 18997
imp 18998 89
imp 18999 89
imp 18993 19000
imp 19001 89
* 168 51
s 19003
= 7 19004
imp 19005 89
all 19006
imp 19007 89
* 1 19004
+ 19009 5
= 51 19010
imp 19011 89
all 19012
imp 19013 89
imp 19014 89
imp 19008 19015
imp 19016 89
* 281 51
s 19018
= 280 19019
imp 19020 89
all 19021
imp 19022 89
* 1 19019
+ 19024 278
= 51 19025
imp 19026 89
all 19027
imp 19028 89
imp 19029 89
imp 19023 19030
imp 19031 89
imp 19017 19032
imp 262 19033
all 19034
all 19035
imp 19002 89
imp 19036 19037
imp 19038 89
imp 19039 89
imp 19002 19040
imp 19041 89
spec 18985 51 1943
+ 242 0
= 19044 18989
spec 18991 0 1943
= 19044 1
+ 51 51
= 1 18989
= 18989 1
= 1 19048
= 19048 1
+ 51 0
s 19053
= 19054 193
refl 19054
law 19056
subst 19055 19053 51 3278 19057
addS 51 0
law 19059
subst 19052 19054 242 19058 19060
refl 19048
law 19062
subst 19051 19048 242 19061 19063
= 18989 193
refl 18989
law 19066
subst 19065 16185 51 16200 19067
subst 19050 242 19048 19064 19068
subst 19049 18989 19048 19069 19067
+ 19048 0
add0 19048
law 19072
= 19044 16653
refl 19044
law 19075
subst 19074 242 19048 19064 19076
subst 19047 19071 19048 19073 19077
subst 19047 19048 18989 19070 19078
mp 19045 19046 19079
intro 19080
mp 18993 1943 19081
* 0 18989
+ 19083 51
= 51 19084
spec 18997 0 1943
= 1 19084
= 19084 1
+ 0 51
spec 3 51 1943
= 19084 16648
= 19083 1
* 0 19048
spec 49 19048 1943
= 19083 48
refl 19083
law 19096
subst 19095 18989 19048 19069 19097
subst 19092 19093 0 19094 19098
refl 19084
law 19100
subst 19091 19083 0 19099 19101
subst 19088 19089 51 19090 19102
subst 19087 19084 51 19103 19101
mp 19085 19086 19104
intro 19105
mp 18999 19082 19106
intro 19107
mp 19002 1943 19108
mp 19036 1943 12187
mp 19002 19110 19108
intro 19111
mp 19039 19109 19112
intro 19113
mp 19042 19043 19114
intro 19115
mp 18987 18988 19116
intro 19117
mp 312 18953 19118
intro 19119
mp 186 1943 13483
intro 19121
dne 19122
intro 19123
gen 19124
gen 19125
mp 241 19120 19126
intro 19127
imp 3191 89
spec 209 5 15909
imp 369 361
spec 206 5 1943
spec 19131 1 19132
mp 200 19133 1943
mp 204 19130 19134
spec 18729 1 18730
subst 3191 1 5 1943 3275
mp 104 19136 19137
mp 108 1943 19138
intro 19139
mp 19129 19135 19140
intro 19141
gen 19142
gen 19143
mp 237 19128 19144
intro 19145
imp 117 89
= 221 220
* 112 193
= 220 19149
imp 19150 1949
imp 1588 19151
= 19149 221
= 112 5
imp 19153 19154
imp 13639 19155
all 19156
spec 226 5 1943
spec 19157 17 19158
spec 19152 1 19159
imp 18557 445
spec 206 17 1943
spec 19161 5 19162
mp 19147 19163 1943
mp 457 19160 19164
* 112 6
= 1 19166
refl 220
law 19168
subst 19167 220 221 1943 19169
mp 19148 19165 19170
subst 2917 5 17 19171 3188
mp 37 1943 19172
intro 19173
= 19149 220
imp 19175 1944
imp 132 19176
* 127 193
= 19178 221
= 127 5
imp 19179 19180
imp 11923 19181
all 19182
spec 226 17 1943
spec 19183 5 19184
spec 19177 1 19185
mp 117 19186 1943
mp 222 19187 1943
mp 37 1943 19188
intro 19189
mp 19147 19174 19190
intro 19191
dne 19192
intro 19193
gen 19194
gen 19195
gen 19196
mp 230 19146 19197
intro 19198
= 17845 0
= 127 128
= 1 3600
refl 3519
law 19203
subst 19202 3519 112 15077 19204
subst 19201 0 1 18163 19205
subst 3936 113 17 1943 19206
intro 19207
= 18421 0
= 7937 0
imp 19210 191
spec 218 64 1943
spec 19211 1 19212
+ 3945 5
= 19214 1
= 1 18566
mulS 1 5
law 19217
refl 17845
law 19219
subst 19216 17845 18421 19218 19220
subst 19215 17845 0 1943 19221
mp 19209 19213 19222
mp 191 19208 19223
intro 19224
+ 19166 17845
+ 19166 0
= 19226 19227
+ 1 18566
= 19229 16653
= 18566 0
imp 19230 19231
+ 1 18571
= 19233 13
= 18571 5
imp 19234 19235
all 19236
spec 46 17845 1943
spec 19237 0 19238
spec 19232 19166 19239
* 127 168
+ 19241 18566
= 19242 1
* 113 6
* 6672 168
= 19245 1
* 17 6
* 112 168
= 19248 1
+ 19241 0
= 1 19250
add0 19166
law 19252
refl 19227
law 19254
subst 19251 19227 19166 19253 19255
= 1 19241
refl 19166
law 19258
subst 19257 19166 19247 1943 19259
subst 19249 19166 19227 19256 19260
* 1 168
= 19245 19262
refl 19244
law 19264
subst 19263 113 17 1943 19265
subst 19246 19247 19227 19261 19266
+ 7171 112
+ 64 19268
+ 1 19269
= 1 19245
* 11933 6235
+ 5 127
* 19273 16604
= 19274 1
+ 1 64
+ 19276 19268
+ 16879 1
+ 5 7937
= 19278 19279
spec 22 64 14102
spec 19280 19268 19281
* 1 6235
* 112 6235
+ 19283 19284
* 5 16604
* 127 16604
+ 19286 19287
= 19288 1
+ 19276 19284
+ 16879 19287
= 19291 19278
= 19287 1
+ 112 7171
spec 14528 7171 14529
+ 14926 148
* 127 51
+ 19297 146
= 19298 1
+ 112 148
+ 127 146
= 19301 128
refl 19300
law 19303
subst 19302 148 7171 15447 19304
= 19298 17189
spec 53 112 1943
refl 19296
law 19308
subst 19306 14926 112 19307 19309
subst 19299 19300 19294 19305 19310
* 127 313
+ 19297 7684
= 19312 19313
spec 16957 51 16958
spec 19314 5 19315
subst 19293 19296 19294 19311 19316
subst 19293 19294 19268 19295 19317
refl 19290
law 19319
subst 19292 19284 19268 19318 19320
+ 1 19287
= 19288 19322
= 19286 1
+ 52 64
+ 3774 3945
+ 1 3945
= 19326 19327
refl 19325
law 19329
subst 19328 52 1 3777 19330
spec 14215 5 14216
subst 19324 19325 19276 19331 19332
refl 19285
law 19334
subst 19323 19283 19276 19333 19335
subst 19289 19290 19277 19321 19336
* 19273 1
+ 59 7684
= 19338 19339
spec 79 112 14226
spec 19340 6235 19341
subst 19275 19285 19277 19337 19342
subst 19275 19277 19270 19282 19343
* 11933 6
* 19273 168
= 19346 19338
refl 19345
law 19348
subst 19347 6 6235 16637 19349
spec 14528 1 14529
subst 19263 113 11933 19351 19265
subst 19246 19345 19272 19350 19352
subst 19246 19272 19270 19344 19353
subst 19271 19244 19270 19354 19265
+ 19268 19276
+ 7217 127
+ 19357 16879
= 19358 1
+ 64 112
+ 1 19360
+ 7171 19361
+ 3945 127
+ 5 19363
+ 7217 19364
= 19365 1
+ 7171 19360
+ 1 19367
+ 7217 19363
+ 5 19369
= 19370 8
+ 7217 7937
+ 3945 16063
= 19372 19373
spec 17081 64 17082
spec 19374 112 19375
refl 19368
law 19377
subst 19371 19367 19269 19376 19378
spec 17081 1 17082
spec 16065 19360 19380
subst 19366 19368 19270 19379 19381
+ 112 19276
+ 7171 19383
+ 127 16879
+ 7217 19385
= 19386 16063
= 19385 1
+ 112 64
+ 1 19389
+ 127 3945
+ 5 19391
= 19392 8
spec 14528 64 14529
refl 19390
law 19395
subst 19393 19389 19360 19394 19396
spec 14549 64 14550
subst 19388 19390 19361 19397 19398
refl 19384
law 19400
subst 19387 19383 19361 19399 19401
+ 19357 1
+ 7217 128
= 19403 19404
+ 7173 5
+ 19406 1
= 19407 17077
all 19408
spec 23 7171 1943
spec 19409 112 19410
spec 19405 19276 19411
subst 19359 19384 19362 19402 19412
subst 19359 19362 19270 19382 19413
+ 19268 17845
+ 19357 18566
= 19416 19403
= 18566 1
= 18566 59
subst 19419 6 6235 16637 19220
subst 19418 19283 19276 19333 19420
refl 19415
law 19422
subst 19417 17845 19276 19421 19423
= 19242 19229
= 19241 1
= 19241 7684
subst 19427 6 6235 16637 19259
subst 19426 19284 19268 19318 19428
refl 19226
law 19430
subst 19425 19166 19268 19429 19431
subst 19243 19415 19356 19424 19432
subst 19243 19356 19270 19414 19433
subst 19243 19270 19244 19355 19434
subst 19243 19244 19227 19267 19435
mp 19228 19240 19436
mp 19200 19225 19437
mp 1944 1943 19438
intro 19439
gen 19440
mp 116 1943 19441
intro 19442
dne 19443
intro 19444
intro 19445
gen 19446
gen 19447
gen 19448
mp 227 19199 19449
intro 19450
+ 5 193
= 19452 0
= 193 0
imp 19453 19454
imp 217 19455
all 19456
= 16653 0
imp 19458 1787
ind 217
mp 19459 19460 3440
= 9 0
nz 8
law 19463
s 18
= 19465 1
+ 17 6
= 1 19467
addS 5 1
law 19469
refl 19452
law 19471
subst 19468 19452 9 19470 19472
subst 19466 19452 0 1943 19473
mp 19462 19464 19474
intro 19475
dne 19476
intro 19477
intro 19478
gen 19479
mp 19457 19461 19480
gen 19481
mp 219 19451 19482
intro 19483
spec 11090 1 11091
mp 108 19485 1943
mp 187 19486 1943
mp 186 3462 19487
mp 204 19488 1943
mp 3445 3446 19489
intro 19490
dne 19491
intro 19492
intro 19493
gen 19494
gen 19495
mp 215 19484 19496
intro 19497
mp 192 18160 1943
spec 1581 1 1943
= 2072 1
= 1 133
refl 135
law 19503
subst 19502 135 17 1943 19504
subst 1975 17 135 19505 1977
= 2072 128
+ 51 11933
+ 112 193
+ 127 6
= 1 19510
= 19510 1
+ 112 313
+ 127 6235
= 19514 1
+ 51 113
+ 51 6672
= 19517 313
refl 19516
law 19519
subst 19518 113 11933 19351 19520
+ 127 313
+ 51 128
= 19522 19523
spec 14540 51 14541
spec 19524 1 19525
subst 19515 19516 19508 19521 19526
= 19510 128
refl 19509
law 19529
subst 19528 193 313 16667 19530
subst 19512 19513 19508 19527 19531
subst 19511 19509 19508 19532 19530
+ 14881 1
+ 14288 5
= 19535 1
+ 14288 1
= 19537 19523
spec 6239 112 6240
spec 19538 1 19539
subst 19536 19516 19508 19521 19540
= 2072 13
refl 740
law 19543
subst 19542 380 14881 15087 19544
subst 19501 19534 19508 19541 19545
subst 19501 19508 19509 19533 19546
subst 19507 193 5 17399 19547
subst 19501 135 17 19506 19548
mp 1546 19500 19549
intro 19550
mp 1583 1943 19551
intro 19552
gen 19553
mp 196 19499 19554
intro 19555
dne 19556
mp 1549 1943 19557
intro 19558
= 112 113
= 1 3519
refl 3511
law 19562
subst 19561 3511 17 17027 19563
subst 19560 0 1 18163 19564
subst 1951 25 5 1943 19565
mp 37 1943 19566
intro 19567
dne 19568
mp 1549 1943 19569
intro 19570
mp 192 19559 19571
intro 19572
dne 19573
mp 1549 1943 19574
intro 19575
gen 19576
mp 107 1943 19577
intro 19578
dne 19579
intro 19580
intro 19581
gen 19582
gen 19583
mp 211 19498 19584
intro 19585
= 8 168
imp 19587 89
all 19588
imp 19589 89
imp 238 19590
all 19591
imp 206 19592
all 19593
imp 97 89
imp 19595 18496
all 19596
ind 206
mp 97 1943 15687
intro 19599
dne 19600
intro 19601
gen 19602
mp 19597 19598 19603
= 25 380
imp 19605 89
all 19606
imp 19607 89
spec 175 1 1943
spec 174 17 19609
spec 19161 1 1943
= 637 6
imp 19612 89
all 19613
imp 19614 89
imp 710 19615
spec 175 17 1943
spec 19616 1 19617
mp 121 19618 1943
subst 1956 193 5 17399 19619
mp 1549 1943 19620
intro 19621
mp 369 19611 19622
mp 361 19610 19623
subst 18553 193 5 17399 19624
mp 19608 1943 19625
intro 19626
gen 19627
mp 196 19499 19628
intro 19629
dne 19630
mp 19590 1943 19631
intro 19632
spec 97 6 1943
subst 18480 0 1 18163 19634
mp 19590 1943 19635
intro 19636
mp 192 19633 19637
intro 19638
dne 19639
intro 19640
gen 19641
intro 19642
gen 19643
mp 19594 19604 19644
mp 207 19586 19645
intro 19646
imp 19454 89
= 6 193
imp 19649 89
all 19650
imp 19651 89
imp 19648 19652
imp 198 19653
all 19654
imp 1787 89
= 0 193
imp 19657 89
all 19658
imp 19659 89
imp 19656 19660
ind 198
mp 1787 1943 3439
intro 19663
dne 19664
intro 19665
mp 19661 19662 19666
= 193 193
spec 19650 1 1943
refl 193
law 19670
mp 19668 19669 19671
intro 19672
intro 19673
intro 19674
gen 19675
mp 19655 19667 19676
mp 199 19647 19677
intro 19678
spec 110 1 1943
spec 109 5 19680
subst 2917 5 1 1943 3188
mp 3191 19681 19682
mp 204 3463 19683
mp 3445 3446 19684
intro 19685
intro 19686
gen 19687
gen 19688
mp 190 19679 19689
intro 19690
nz 1
law 19692
= 19452 3509
+ 1 6
= 19695 16653
= 6 0
imp 19696 19697
+ 1 168
= 19699 13
= 168 5
imp 19700 19701
all 19702
spec 46 193 1943
spec 19703 0 19704
spec 19698 5 19705
= 19467 1
= 1 3511
refl 3509
law 19709
subst 19708 3509 5 3769 19710
subst 16603 5 3509 19711 1943
+ 17 6235
= 19713 1
+ 17 313
= 19715 16613
spec 14383 51 14384
spec 19716 1 19717
subst 19714 6237 16600 16611 19718
= 19467 25
subst 19720 193 313 16667 19472
subst 19707 15541 16600 19719 19721
subst 19707 16600 7 16642 19722
subst 19707 7 3509 19712 19723
mp 19694 19706 19724
mp 19454 19693 19725
mp 89 1943 19726
intro 19727
gen 19728
mp 179 1943 19729
intro 19730
dne 19731
intro 19732
gen 19733
mp 182 19691 19734
intro 19735
spec 18837 1 1943
+ 380 5
= 19738 193
= 1 135
refl 25
law 19741
subst 19740 25 5 1943 19742
subst 2917 5 25 19743 3188
= 19738 1
+ 51 42
s 25
s 135
= 1 19748
= 19748 1
+ 42 51
+ 5 112
+ 19752 51
= 19753 1
+ 1 16604
spec 15542 17 15544
+ 1 16622
+ 5 15070
= 19758 8
refl 19757
law 19760
subst 19759 16622 16604 17022 19761
+ 19752 1
= 19763 14381
spec 22 17 14102
spec 19764 51 19765
subst 19754 19757 19755 19762 19766
subst 19754 19755 19746 19756 19767
s 42
= 1 19753
+ 42 0
s 19771
+ 19752 0
s 19773
= 19774 193
add0 42
law 19776
refl 19772
law 19778
subst 19775 19771 42 19777 19779
addS 42 0
law 19781
subst 19754 19772 19769 19780 19782
refl 19751
law 19784
subst 19770 19751 19769 19783 19785
= 19748 193
spec 11934 1 11935
refl 19747
law 19789
subst 19787 25 42 19788 19790
subst 19750 19769 19751 19786 19791
subst 19750 19751 19746 19768 19792
subst 19749 19747 19746 19793 19790
+ 14881 5
= 19795 1
+ 51 135
= 19797 313
refl 16613
law 19799
subst 19798 25 42 19788 19800
= 19534 19516
spec 6239 17 6240
spec 19802 1 19803
subst 19796 16613 19746 19801 19804
= 19738 13
refl 169
law 19807
subst 19806 168 16604 17037 19808
subst 19745 16612 19746 19805 19809
subst 19745 19746 19747 19794 19810
subst 19739 25 5 19744 19811
mp 170 19737 19812
intro 19813
mp 18839 1943 19814
intro 19815
gen 19816
mp 107 1943 19817
intro 19818
dne 19819
intro 19820
gen 19821
gen 19822
mp 176 19736 19823
intro 19824
spec 130 1 1943
+ 113 5
= 19827 18
= 6673 113
= 6672 112
imp 19829 19830
= 11629 8
= 11628 5
imp 19832 19833
all 19834
spec 40 113 1943
spec 19835 17 19836
spec 19831 5 19837
+ 6672 17
= 19839 1
+ 1 19752
+ 133 5
= 1 19842
= 19842 1
+ 17 127
+ 19845 5
= 19846 1
+ 5 11933
spec 32 112 14399
+ 17 6672
= 19850 25
refl 14381
law 19852
subst 19851 113 11933 19351 19853
+ 19845 1
+ 17 128
= 19855 19856
spec 14061 112 14062
spec 19857 1 19858
subst 19847 14381 19848 19854 19859
subst 19847 19848 19841 19849 19860
= 19842 13
spec 14528 5 14529
refl 159
law 19864
subst 19862 135 19752 19863 19865
subst 19844 19763 19841 19861 19866
subst 19843 159 19841 19867 19865
+ 11933 5
+ 19273 17
= 19870 1
+ 1 135
+ 5 133
= 19873 8
refl 19872
law 19875
subst 19874 135 19752 19863 19876
+ 19273 1
= 19878 14548
spec 22 112 14102
spec 19879 5 19880
subst 19871 19872 19841 19877 19881
= 19839 42
refl 19827
law 19884
subst 19883 113 11933 19351 19885
subst 19840 19869 19841 19882 19886
subst 19840 19841 159 19868 19887
subst 19840 159 18 1943 19888
mp 19828 19838 19889
mp 114 19826 19890
intro 19891
mp 132 1943 19892
intro 19893
gen 19894
mp 162 1943 19895
intro 19896
dne 19897
intro 19898
gen 19899
gen 19900
gen 19901
mp 167 19825 19902
intro 19903
+ 7673 1
= 19905 146
imp 19906 89
all 19907
imp 19908 89
+ 7675 1
= 19910 7673
imp 19911 89
all 19912
imp 19913 89
+ 7171 7684
+ 7673 19915
= 19916 146
spec 19912 19915 1943
+ 7217 64
+ 7675 19919
= 19920 3979
= 1 13959
refl 553
law 19923
subst 19922 553 127 1943 19924
subst 9209 127 553 19925 9348
* 13959 5
+ 7217 19927
+ 7675 19928
* 13959 1
= 19929 19930
= 1 6672
refl 113
law 19933
subst 19932 113 17 1943 19934
subst 1975 17 113 19935 1977
= 19929 1
+ 7171 7173
+ 7713 19938
+ 64 19939
* 553 113
* 13959 6672
= 1 19942
= 19942 1
+ 5 446
* 19945 11933
+ 17 590
* 19947 19273
= 19948 1
+ 64 7171
+ 7713 7173
+ 19950 19951
+ 3945 7217
+ 5028 7190
+ 19953 19954
= 19955 1
+ 7171 19951
+ 64 19957
+ 7217 19954
+ 3945 19959
= 19960 7937
+ 7217 14033
+ 5028 16063
= 19962 19963
spec 17081 7713 17082
spec 19964 7173 19965
refl 19958
law 19967
subst 19961 19957 19939 19966 19968
+ 19953 1
= 19970 19373
spec 8850 7171 8851
spec 19971 19951 19972
subst 19956 19958 19940 19969 19973
* 5 11933
* 446 11933
+ 19975 19976
* 17 19273
* 590 19273
+ 19978 19979
= 19980 1
+ 19950 19976
+ 19953 19979
= 19983 19970
= 19979 1
+ 7721 7673
+ 5036 7675
= 19987 1
+ 7713 7673
+ 5028 7675
= 19990 14033
refl 19989
law 19992
subst 19991 7673 7173 7678 19993
+ 1 7675
= 19987 19995
refl 19986
law 19997
subst 19996 7721 7713 7726 19998
subst 19988 19989 19951 19994 19999
* 590 8
+ 5036 3928
= 20001 20002
spec 7801 1 7802
spec 20003 112 20004
subst 19985 19986 19951 20000 20005
refl 19982
law 20007
subst 19984 19976 19951 20006 20008
+ 1 19979
= 19980 20010
= 19978 1
+ 59 7171
+ 69 7217
= 20014 16901
refl 20013
law 20016
subst 20015 59 64 7951 20017
spec 72 112 8371
subst 20012 20013 19950 20018 20019
refl 19977
law 20021
subst 20011 19975 19950 20020 20022
subst 19981 19982 19952 20009 20023
* 19947 1
+ 70 3928
= 20025 20026
spec 7985 446 7986
spec 20027 11933 20028
subst 19949 19977 19952 20024 20029
subst 19949 19952 19940 19974 20030
* 19945 113
* 19947 6672
= 20033 20025
refl 20032
law 20035
subst 20034 113 11933 19351 20036
* 1 6672
= 19942 20038
spec 6340 5 6341
refl 19941
law 20041
subst 20039 553 19945 20040 20042
subst 19944 20032 19946 20037 20043
subst 19944 19946 19940 20031 20044
subst 19943 19941 19940 20045 20042
+ 7713 7171
+ 64 20047
+ 7173 20048
+ 5028 7217
+ 3945 20050
+ 7190 20051
= 20052 1
+ 7173 20047
+ 64 20054
+ 7190 20050
+ 3945 20056
= 20057 7937
= 20056 1
+ 7173 7171
+ 7713 20060
+ 7190 7217
+ 5028 20062
= 20063 14033
+ 7190 1
+ 1 7190
= 20065 20066
spec 15 7173 1943
spec 20067 7171 20068
refl 20061
law 20070
subst 20064 20060 19938 20069 20071
+ 7190 14033
+ 5028 20065
= 20073 20074
+ 7211 8
+ 7211 1
+ 5 20077
= 20076 20078
all 20079
spec 34 7173 1943
spec 20080 7713 20081
spec 20075 7171 20082
subst 20059 20061 19939 20072 20083
refl 20055
law 20085
subst 20058 20054 19939 20084 20086
+ 7190 7937
+ 3945 20065
= 20088 20089
spec 20080 64 20081
spec 20090 20047 20091
subst 20053 20055 19940 20087 20092
* 553 1
+ 7171 20094
+ 7173 20095
+ 7190 19928
= 20097 20065
= 19928 1
+ 64 7713
+ 7171 20100
+ 3945 5028
+ 7217 20102
= 20103 1
+ 7171 7713
+ 64 20105
+ 7217 5028
+ 3945 20107
= 20108 7937
spec 16902 7713 16903
refl 20106
law 20111
subst 20109 20105 20047 20110 20112
spec 19374 7713 19375
subst 20104 20106 20048 20113 20114
= 19928 16063
= 19927 1
* 19945 1
* 19947 5
= 20119 1
+ 59 7721
+ 69 5036
= 20122 1
+ 64 7721
+ 3945 5036
= 20125 7937
refl 20124
law 20127
subst 20126 7721 7713 7726 20128
= 20122 8385
refl 20121
law 20131
subst 20130 59 64 7951 20132
subst 20123 20124 20100 20129 20133
spec 20027 1 20028
subst 20120 20121 20100 20134 20135
= 19927 64
refl 20094
law 20138
subst 20137 553 19945 20040 20139
subst 20117 20118 20100 20136 20140
refl 20095
law 20142
subst 20116 20094 20100 20141 20143
subst 20099 20101 20048 20115 20144
refl 20096
law 20146
subst 20098 20095 20048 20145 20147
+ 1 19928
= 19929 20149
+ 7673 20095
refl 20151
law 20152
subst 20150 7673 7173 7678 20153
subst 19937 20096 20049 20148 20154
subst 19937 20049 19940 20093 20155
subst 19937 19940 19941 20046 20156
subst 19931 113 17 19936 20157
subst 19921 553 127 19926 20158
mp 19917 19918 20159
intro 20160
mp 19914 1943 20161
intro 20162
gen 20163
mp 116 1943 20164
intro 20165
dne 20166
mp 19909 1943 20167
intro 20168
gen 20169
mp 131 1943 20170
intro 20171
dne 20172
intro 20173
intro 20174
gen 20175
gen 20176
gen 20177
gen 20178
mp 158 19904 20179
intro 20180
+ 894 1
= 20182 133
imp 20183 89
all 20184
imp 20185 89
+ 10403 1
= 20187 894
imp 20188 89
all 20189
imp 20190 89
+ 894 8
= 20192 133
spec 20189 8 1943
+ 10403 18
= 20195 11933
+ 13959 1
= 20195 20197
= 20195 1
+ 112 446
+ 5 20200
+ 1 20201
+ 553 113
+ 13959 6672
= 1 20204
= 20204 1
+ 19945 11933
+ 19947 19273
= 20208 1
+ 1 20200
+ 5 20210
spec 32 20200 14399
+ 446 11933
+ 5 20213
+ 590 19273
+ 17 20215
= 20216 25
= 20215 1
+ 1 894
+ 5 10403
= 20220 8
spec 6340 112 6341
refl 20219
law 20223
subst 20221 894 20200 20222 20224
+ 590 8
+ 5 1013
= 20226 20227
spec 6201 1 6202
spec 20228 112 20229
subst 20218 20219 20210 20225 20230
refl 20214
law 20232
subst 20217 20213 20210 20231 20233
+ 19947 1
+ 17 1013
= 20235 20236
spec 14061 446 14062
spec 20237 11933 20238
subst 20209 20214 20211 20234 20239
subst 20209 20211 20202 20212 20240
+ 19945 113
+ 19947 6672
= 20243 20235
refl 20242
law 20245
subst 20244 113 11933 19351 20246
+ 1 6672
= 20204 20248
refl 20203
law 20250
subst 20249 553 19945 20040 20251
subst 20206 20242 20207 20247 20252
subst 20206 20207 20202 20241 20253
subst 20205 20203 20202 20254 20251
+ 20200 13
+ 127 590
+ 20257 14111
= 20258 1
+ 1 19945
+ 112 20260
+ 5 19947
+ 127 20262
= 20263 1
+ 112 19945
+ 1 20265
+ 127 19947
+ 5 20267
= 20268 8
+ 127 25
= 20270 19856
spec 14540 5 14541
spec 20271 446 20272
refl 20266
law 20274
subst 20269 20265 20201 20273 20275
spec 14549 19945 14550
subst 20264 20266 20202 20276 20277
+ 446 13
+ 112 20279
+ 590 14111
+ 127 20281
= 20282 128
= 20281 1
+ 1 553
+ 5 13959
= 20286 8
refl 20285
law 20288
subst 20287 553 19945 20040 20289
spec 20228 5 20229
subst 20284 20285 20260 20290 20291
refl 20280
law 20293
subst 20283 20279 20260 20292 20294
+ 20257 1
+ 127 1013
= 20296 20297
+ 553 1
= 20299 14537
all 20300
spec 23 112 1943
spec 20301 446 20302
spec 20298 13 20303
subst 20259 20280 20261 20295 20304
subst 20259 20261 20202 20278 20305
+ 20200 8
+ 20257 18
= 20308 20296
refl 20307
law 20310
subst 20309 8 13 14341 20311
+ 1 18
= 20195 20313
refl 20192
law 20315
subst 20314 894 20200 20222 20316
subst 20199 20307 20256 20312 20317
subst 20199 20256 20202 20306 20318
subst 20199 20202 20203 20255 20319
subst 20198 113 17 19936 20320
subst 20196 553 127 19926 20321
mp 20193 20194 20322
intro 20323
mp 20191 1943 20324
intro 20325
gen 20326
mp 116 1943 20327
intro 20328
dne 20329
mp 20186 1943 20330
intro 20331
gen 20332
mp 131 1943 20333
intro 20334
dne 20335
intro 20336
intro 20337
gen 20338
gen 20339
gen 20340
gen 20341
mp 145 20181 20342
intro 20343
= 6674 17
spec 18752 8 1943
+ 446 18
= 20347 1
= 20347 13
= 1 11628
subst 20350 6672 112 1943 11757
subst 3266 112 6672 20351 3268
+ 1 19273
+ 11628 5
= 1 20354
= 20354 1
+ 11930 5
= 20357 1
+ 5 9324
spec 32 127 14399
+ 17 553
= 20361 25
spec 8830 1 8831
refl 14548
law 20364
subst 20362 128 9324 20363 20365
+ 11930 1
+ 17 2081
= 20367 20368
spec 14061 127 14062
spec 20369 1 20370
subst 20358 14548 20359 20366 20371
subst 20358 20359 20353 20360 20372
= 20354 13
spec 8830 5 8831
refl 6673
law 20376
subst 20374 6672 19273 20375 20377
subst 20356 19878 20353 20373 20378
subst 20355 6673 20353 20379 20377
+ 127 13
+ 446 14111
= 20382 1
+ 5 11628
= 20384 8
refl 20248
law 20386
subst 20385 6672 19273 20375 20387
all 20228
spec 34 127 1943
spec 20389 1 20390
spec 14539 5 20391
subst 20383 20248 20353 20388 20392
= 20347 2081
refl 6674
law 20395
subst 20394 8 13 14341 20396
subst 20348 20381 20353 20393 20397
subst 20348 20353 6673 20380 20398
subst 20349 6672 112 20352 20399
subst 20348 113 17 19936 20400
mp 20345 20346 20401
intro 20402
mp 18754 1943 20403
intro 20404
gen 20405
mp 116 1943 20406
intro 20407
dne 20408
mp 13639 1943 20409
intro 20410
gen 20411
mp 116 1943 20412
intro 20413
dne 20414
intro 20415
intro 20416
gen 20417
gen 20418
gen 20419
mp 126 20344 20420
intro 20421
= 3509 1
spec 106 0 1943
= 3511 1
subst 20425 5 1 1943 3769
mp 20423 20424 20426
intro 20427
intro 20428
gen 20429
gen 20430
mp 111 20422 20431
intro 20432
= 16648 193
spec 100 51 1943
= 1 6
subst 20436 193 313 16667 19671
subst 16652 313 193 20437 16650
mp 20434 20435 20438
intro 20439
gen 20440
mp 103 20433 20441
intro 20442
spec 95 1 1943
spec 3 1 1943
mp 3 20444 20445
intro 20446
gen 20447
mp 98 20443 20448
intro 20449
= 16653 1
spec 90 0 1943
mp 20451 20452 16657
intro 20453
gen 20454
mp 93 20450 20455
intro 20456
* 69 193
* 17 221
= 20458 20459
imp 84 20460
all 20461
* 1 0
* 5 20463
= 1814 20464
ind 84
* 69 0
= 20467 1
* 5 0
* 17 0
= 20470 70
= 1 20469
mul0 1
law 20473
refl 20463
law 20475
subst 20472 20463 0 20474 20476
refl 20469
law 20478
subst 20471 0 20463 20477 20479
= 1 20470
mul0 5
law 20482
subst 20481 20469 0 20483 20479
subst 3832 20469 20464 20480 20484
mul0 59
law 20486
subst 20468 0 20464 20485 20487
mp 20465 20466 20488
* 430 6
= 20490 1
+ 82 69
* 430 5
+ 20493 430
= 20494 1
+ 83 69
+ 17322 430
= 20497 1
+ 59 5
* 17 20499
+ 69 17
* 112 20501
= 20502 335
= 1 19247
mulS 5 1
law 20505
refl 221
law 20507
subst 20504 221 20499 20506 20508
refl 20500
law 20510
subst 20503 20499 221 20509 20511
= 1 20502
+ 69 1
* 112 20514
+ 17322 335
= 20515 20516
spec 14940 59 14941
spec 20517 5 20518
subst 20513 20500 20496 20519 20511
subst 20498 20500 20459 20512 20520
= 20494 16409
refl 20492
law 20523
subst 20522 82 83 1943 20524
subst 20495 20496 20459 20521 20525
mulS 69 1
law 20527
subst 20491 20492 20459 20526 20528
intro 20529
gen 20530
mp 20462 20489 20531
gen 20532
gen 20533
mp 87 20457 20534
intro 20535
* 5275 5
= 20537 1
* 1 18
* 5 5275
= 20540 1
+ 7948 64
+ 7171 3945
= 20543 1
+ 70 64
+ 148 3945
+ 148 1
= 20546 20547
spec 66 1 1943
spec 65 5 20549
refl 20545
law 20551
subst 20548 64 59 20550 20552
= 20543 19327
spec 65 17 20549
refl 20542
law 20556
subst 20554 7948 70 20555 20557
subst 20544 20545 77 20553 20558
* 5 113
+ 7171 59
= 20560 20561
spec 73 17 14201
spec 20562 5 20563
subst 20541 20542 77 20559 20564
* 5275 1
* 1 5275
= 20566 20567
spec 66 18 1943
spec 20568 1 20569
subst 20538 20539 77 20565 20570
gen 20571
gen 20572
gen 20573
mp 81 20536 20574
intro 20575
* 17 19452
+ 69 220
= 20577 20578
imp 72 20579
all 20580
* 5 16653
+ 59 20469
= 20582 20583
ind 72
* 17 3509
= 20586 1
= 69 1
+ 59 0
+ 69 0
= 20590 20514
refl 20589
law 20592
subst 20591 0 20469 20484 20593
= 1 20590
add0 59
law 20596
subst 20595 20589 59 20597 20593
subst 20588 20589 20583 20594 20598
= 20586 70
refl 20582
law 20601
subst 20600 16653 1 16657 20602
subst 20587 59 20583 20599 20603
mp 20584 20585 20604
* 112 19467
= 20606 1
* 17 9
* 112 19465
= 20609 1
+ 68 17
* 112 18
+ 20612 112
= 20613 1
+ 71 17
+ 430 148
+ 20616 112
= 20617 1
+ 70 17
+ 69 20619
+ 148 112
+ 430 20621
+ 430 1
= 20622 20623
mulS 17 1
law 20625
subst 19167 220 20619 20626 19169
refl 20620
law 20628
subst 20624 20619 220 20627 20629
+ 20616 1
+ 430 20547
= 20631 20632
+ 9024 5
+ 20634 1
+ 9024 8
= 20635 20636
all 20637
spec 23 69 1943
spec 20638 70 20639
spec 20633 17 20640
subst 20618 20620 20578 20630 20641
= 20613 11933
refl 20611
law 20644
subst 20643 68 71 1943 20645
subst 20614 20615 20578 20642 20646
mulS 17 8
law 20648
subst 20610 20611 20578 20647 20649
= 20606 335
refl 20577
law 20652
subst 20651 19452 9 19470 20653
subst 20607 20608 20578 20650 20654
intro 20655
gen 20656
mp 20581 20605 20657
gen 20658
gen 20659
mp 75 20576 20660
intro 20661
= 221 18183
imp 65 20663
all 20664
= 20463 48
ind 65
= 20469 1
* 0 5
= 1 20669
spec 49 1 1943
refl 48
law 20672
subst 20670 48 0 20671 20673
subst 20668 0 48 20674 20474
mp 20666 20667 20675
= 19247 1
= 20501 1
+ 64 5
= 1 11106
spec 62 1 1943
spec 61 5 20681
refl 18183
law 20683
subst 20680 18183 20679 20682 20684
= 20501 42
refl 20499
law 20687
subst 20686 59 64 1943 20688
subst 20678 20679 18183 20685 20689
subst 20677 20499 18183 20690 20506
intro 20691
gen 20692
mp 20665 20676 20693
gen 20694
mp 67 20662 20695
intro 20696
* 6 193
+ 221 193
= 20698 20699
imp 61 20700
all 20701
+ 20463 0
= 18306 20703
ind 61
= 18310 1
+ 20469 0
= 1 20707
add0 20463
law 20709
refl 20703
law 20711
subst 20708 20703 20463 20710 20712
subst 3832 20463 20703 20713 20477
subst 20706 0 20703 20714 18314
mp 20704 20705 20715
* 168 6
= 20717 1
+ 278 168
= 20719 1
+ 60 6
+ 69 5
+ 20722 168
= 20723 1
+ 60 5
s 20725
+ 20722 17
s 20727
= 20728 1
+ 20499 1
s 20730
+ 20501 5
s 20732
= 20733 1
+ 20499 193
+ 20501 6
= 20736 19695
refl 20735
law 20738
subst 20737 20499 221 20509 20739
= 1 20736
addS 20499 1
law 20742
subst 20741 20735 20731 20743 20739
subst 20734 20735 20699 20740 20744
= 20728 193
+ 20722 1
+ 20514 5
= 20747 20748
+ 523 1
+ 20623 5
= 20750 20751
all 20752
spec 29 59 1943
spec 20753 1 20754
spec 20749 5 20755
refl 20726
law 20757
subst 20746 20725 20730 20756 20758
subst 20729 20731 20699 20745 20759
addS 60 5
law 20761
subst 20724 20726 20699 20760 20762
= 20719 19699
subst 20764 58 60 1943 18434
subst 20720 20721 20699 20763 20765
mulS 6 1
law 20767
subst 20718 18432 20699 20766 20768
intro 20769
gen 20770
mp 20702 20716 20771
gen 20772
mp 63 20697 20773
intro 20774
* 51 193
= 20776 193
imp 56 20777
all 20778
* 51 0
= 20780 0
ind 56
mul0 51
law 20783
mp 20781 20782 20784
* 51 6
= 20786 1
+ 55 51
+ 244 51
= 20789 1
+ 55 0
s 20791
+ 244 0
s 20793
= 20794 1
s 55
= 245 193
refl 20796
law 20798
subst 20797 55 1 1943 20799
= 20794 193
add0 55
law 20802
refl 20792
law 20804
subst 20801 20791 55 20803 20805
subst 20795 20796 193 20800 20806
addS 55 0
law 20808
subst 20790 20792 193 20807 20809
mulS 51 1
law 20811
subst 20787 20788 193 20810 20812
intro 20813
gen 20814
mp 20779 20785 20815
mp 57 20775 20816
intro 20817
= 3774 1
+ 20463 1
+ 20469 5
= 20821 1
= 20821 13
refl 20820
law 20824
subst 20823 20463 0 20474 20825
subst 20822 2 1 20445 20826
mulS 1 0
law 20828
subst 20819 20820 1 20827 20829
gen 20830
mp 54 20818 20831
intro 20832
* 0 193
= 20834 0
imp 49 20835
all 20836
* 0 0
= 20838 0
ind 49
mul0 0
law 20841
mp 20839 20840 20842
* 0 6
= 20844 1
+ 48 0
+ 20669 0
= 20847 1
add0 48
law 20849
subst 20848 48 0 1943 20850
mulS 0 1
law 20852
subst 20845 20846 0 20851 20853
intro 20854
gen 20855
mp 20837 20843 20856
mp 50 20833 20857
intro 20858
= 113 25
imp 20860 1944
= 128 8
imp 20862 19180
all 20863
spec 40 17 1943
spec 20864 5 20865
spec 20861 1 20866
= 135 1
= 19752 1
spec 14 5 16649
subst 20869 13 8 20870 1943
subst 20868 42 8 20871 19788
mp 36 20867 20872
intro 20873
gen 20874
gen 20875
gen 20876
mp 47 20859 20877
intro 20878
+ 17 193
= 20880 19452
imp 20881 37
imp 38 20882
all 20883
= 3509 16653
imp 20885 104
ind 38
subst 20425 16653 1 16657 1943
subst 3030 3509 1 20888 19711
intro 20889
mp 20886 20887 20890
= 19747 9
inj 25 8
law 20893
+ 112 6
= 20895 1
subst 20896 19452 9 19470 1943
= 1 20895
addS 17 1
law 20899
refl 20880
law 20901
subst 20898 20880 19747 20900 20902
subst 19750 20880 9 20897 20903
mp 20892 20894 20904
mp 36 1943 20905
intro 20906
intro 20907
gen 20908
mp 20884 20891 20909
gen 20910
gen 20911
mp 41 20879 20912
intro 20913
+ 112 18
= 20915 1
+ 5275 5
= 20917 1
+ 14111 1
+ 17 112
+ 20920 1
= 20921 14800
spec 14061 17 14062
spec 20922 1 20923
= 20917 13
spec 11934 5 11935
refl 19
law 20927
subst 20925 18 14111 20926 20928
subst 20918 20919 31 20924 20929
= 1 20917
+ 5275 1
= 20932 14799
spec 6676 5 6677
spec 20933 1 20934
subst 20931 19 20 20935 20928
subst 20916 19 31 20930 20936
gen 20937
gen 20938
gen 20939
mp 35 20914 20940
intro 20941
+ 17 13
+ 135 17
= 1 20944
spec 6676 1 6677
spec 14060 5 20946
refl 26
law 20948
subst 20945 26 20943 20947 20949
= 20915 113
refl 20
law 20952
subst 20951 8 13 14341 20953
subst 20916 20943 26 20950 20954
subst 20918 20 26 20955 20935
gen 20956
gen 20957
gen 20958
mp 30 20942 20959
intro 20960
+ 18 193
+ 17 19452
= 20962 20963
imp 21 20964
all 20965
+ 8 0
+ 5 16653
= 20967 20968
ind 21
+ 18 0
= 20971 1
= 18 25
= 1 3509
refl 16653
law 20975
subst 20974 16653 1 16657 20976
subst 20973 1 16653 20977 3282
add0 8
law 20979
subst 20972 8 20968 20978 20980
mp 20969 20970 20981
+ 5275 6
= 20983 1
s 19
s 20917
= 20986 1
s 20
s 20915
= 20989 1
+ 17 9
+ 112 19465
= 20992 113
refl 20991
law 20994
subst 20993 9 19452 19473 20995
= 1 20992
addS 17 8
law 20998
subst 20997 20991 20988 20999 20995
subst 20990 20991 20963 20996 21000
= 20986 193
refl 20985
law 21003
subst 21002 19 20 1943 21004
subst 20987 20988 20963 21001 21005
addS 18 1
law 21007
subst 20984 20985 20963 21006 21008
intro 21009
gen 21010
mp 20966 20982 21011
gen 21012
gen 21013
mp 24 20961 21014
intro 21015
= 19452 16595
imp 14 21017
all 21018
= 16653 2
ind 14
+ 0 5
= 1 21022
refl 2
law 21024
subst 21023 2 1 20445 21025
subst 20423 1 2 21026 16657
mp 21020 21021 21027
s 13
= 1 16598
spec 11 1 1943
spec 10 5 21031
subst 21030 16595 21029 21032 16669
= 19465 193
refl 9
law 21035
subst 21034 8 13 1943 21036
subst 19466 21029 16595 21033 21037
subst 19707 9 16595 21038 19470
intro 21039
gen 21040
mp 21019 21028 21041
gen 21042
mp 16 21016 21043
intro 21044
+ 6 193
s 19452
= 21046 21047
imp 10 21048
all 21049
+ 193 0
= 21051 16654
ind 10
+ 6 0
= 21054 1
subst 19649 1 16653 20977 19671
add0 193
law 21057
subst 21055 193 16654 21056 21058
mp 21052 21053 21059
+ 168 6
= 21061 1
s 7
s 16601
= 21064 1
s 9
s 19465
= 21067 193
refl 21066
law 21069
subst 21068 9 19452 19473 21070
= 21064 193
refl 21063
law 21073
subst 21072 7 9 1943 21074
subst 21065 21066 21047 21071 21075
addS 6 1
law 21077
subst 21062 21063 21047 21076 21078
intro 21079
gen 21080
mp 21050 21060 21081
gen 21082
mp 12 21045 21083
intro 21084
+ 0 193
= 21086 193
imp 3 21087
all 21088
+ 0 0
= 21090 0
ind 3
mp 21091 21092 3378
+ 0 6
= 21094 1
s 2
s 21022
= 21097 193
refl 21096
law 21099
subst 21098 2 1 1943 21100
addS 0 1
law 21102
subst 21095 21096 193 21101 21103
intro 21104
gen 21105
mp 21089 21093 21106
mp 4 21085 21107"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 5 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (Nat.succ n1)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((Nat.succ n1) + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1)) → False)) → False) → ((n2 + n3) = 0)) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((Nat.succ n1) + n4) = (Nat.succ n0)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * (n2 + n3)) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = (Nat.succ n1))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((Nat.succ n1) + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1))) → ((n2 + n3) = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ n0))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n0))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * (n2 + n3)) = n5))))))))))))))))) :=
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
