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
  peanis_table% "v n7
s 0
v n0
+ 1 2
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n4
z
= 10 11
imp 9 12
+ 4 2
= 14 0
imp 15 6
all 16
imp 17 6
v n9
v n3
+ 19 20
v n10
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
v n2
* 2 29
+ 35 24
= 34 36
imp 37 6
all 38
imp 39 6
imp 40 6
imp 33 41
imp 42 6
s 34
+ 44 2
v n15
= 45 46
imp 47 6
all 48
imp 49 6
s 27
+ 51 2
* 44 20
s 53
= 52 54
imp 55 6
all 56
imp 57 6
* 2 54
+ 59 27
= 10 60
imp 61 6
all 62
imp 63 6
imp 64 6
imp 58 65
imp 66 6
* 44 27
s 68
+ 69 2
s 44
* 71 20
s 72
= 70 73
imp 74 6
all 75
imp 76 6
* 2 73
+ 78 68
= 10 79
imp 80 6
all 81
imp 82 6
imp 83 6
imp 77 84
imp 85 6
imp 67 86
imp 50 87
all 88
all 89
v n5
s 91
+ 92 2
v n13
s 94
* 95 27
s 96
= 93 97
imp 98 6
all 99
imp 100 6
* 2 97
+ 102 91
= 34 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 101 108
imp 109 6
imp 110 6
imp 90 111
imp 112 6
imp 113 6
imp 43 114
imp 115 6
imp 116 6
all 117
imp 118 6
imp 119 6
all 120
imp 121 6
v n14
= 45 123
imp 124 6
all 125
imp 126 6
imp 127 87
all 128
all 129
s 10
+ 131 2
v n12
s 133
* 134 27
s 135
= 132 136
imp 137 6
all 138
imp 139 6
* 2 136
+ 141 10
= 34 142
imp 143 6
all 144
imp 145 6
imp 146 6
imp 140 147
imp 148 6
imp 149 6
imp 130 150
imp 151 6
imp 152 6
imp 43 153
imp 154 6
imp 155 6
all 156
imp 157 6
imp 158 6
all 159
imp 160 6
v n8
= 45 162
imp 163 6
all 164
imp 165 6
imp 166 87
all 167
all 168
s 20
+ 170 2
s 4
* 172 27
s 173
= 171 174
imp 175 6
all 176
imp 177 6
* 2 174
+ 179 20
= 34 180
imp 181 6
all 182
imp 183 6
imp 184 6
imp 178 185
imp 186 6
imp 187 6
imp 169 188
imp 189 6
imp 190 6
imp 43 191
imp 192 6
imp 193 6
all 194
imp 195 6
imp 196 6
all 197
imp 198 6
* 27 2
* 200 162
= 201 34
imp 202 6
imp 199 203
imp 204 6
imp 205 6
imp 161 206
imp 207 6
imp 208 6
imp 122 209
imp 210 6
imp 211 6
imp 23 212
imp 213 6
imp 214 6
all 215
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
imp 18 226
imp 227 6
imp 13 228
imp 229 6
+ 91 20
= 231 4
v n11
= 45 233
imp 234 6
all 235
imp 236 6
imp 237 87
all 238
all 239
s 19
* 241 27
s 242
= 93 243
imp 244 6
all 245
imp 246 6
* 2 243
+ 248 91
= 34 249
imp 250 6
all 251
imp 252 6
imp 253 6
imp 247 254
imp 255 6
imp 256 6
imp 240 257
imp 258 6
imp 259 6
imp 43 260
imp 261 6
imp 262 6
all 263
imp 264 6
imp 265 6
all 266
imp 267 6
= 45 22
imp 269 6
all 270
imp 271 6
imp 272 87
all 273
all 274
s 162
* 276 27
s 277
= 132 278
imp 279 6
all 280
imp 281 6
* 2 278
+ 283 10
= 34 284
imp 285 6
all 286
imp 287 6
imp 288 6
imp 282 289
imp 290 6
imp 291 6
imp 275 292
imp 293 6
imp 294 6
imp 43 295
imp 296 6
imp 297 6
all 298
imp 299 6
imp 300 6
all 301
imp 302 6
* 200 10
= 304 34
imp 199 305
imp 303 306
imp 268 307
imp 232 308
imp 230 309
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
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 1 0
imp 174 89
s 1
= 5 176
imp 177 89
all 178
imp 179 89
imp 175 180
all 181
imp 108 89
= 8 17
imp 184 89
all 185
imp 186 89
imp 183 187
all 188
all 189
imp 104 89
= 160 5
imp 192 89
all 193
imp 194 89
imp 191 195
imp 108 196
all 197
all 198
imp 187 104
imp 108 200
all 201
all 202
= 7 17
imp 204 89
all 205
imp 206 89
imp 183 207
all 208
all 209
s 127
+ 211 1
v n5
s 213
= 212 214
imp 215 89
all 216
imp 217 89
* 211 5
+ 219 112
= 220 213
* 211 1
+ 222 17
= 223 213
imp 224 187
imp 221 225
imp 218 226
all 227
all 228
all 229
all 230
all 231
all 232
s 112
= 160 234
imp 235 89
all 236
imp 237 89
* 234 1
+ 239 17
= 240 127
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 7 234
imp 248 89
all 249
imp 250 89
+ 239 5
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 251 257
imp 258 89
imp 259 104
imp 247 260
all 261
all 262
all 263
all 264
* 159 112
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 127 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
* 267 1
+ 281 5
= 282 127
imp 283 89
all 284
imp 285 89
imp 286 89
imp 271 287
imp 288 89
imp 280 289
all 290
all 291
all 292
all 293
* 234 127
s 295
= 160 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 17
= 213 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
= 7 296
imp 310 89
all 311
imp 312 89
+ 301 5
= 213 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
imp 321 104
imp 309 322
all 323
all 324
all 325
all 326
all 327
s 51
+ 329 1
* 51 5
s 331
= 330 332
imp 333 89
all 334
imp 335 89
* 1 332
+ 337 51
= 17 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 336 343
imp 344 89
= 160 0
imp 346 89
all 347
imp 348 89
* 159 5
s 350
+ 351 1
s 159
* 353 112
s 354
= 352 355
imp 356 89
all 357
imp 358 89
* 1 355
+ 360 350
= 127 361
imp 362 89
all 363
imp 364 89
imp 365 89
imp 359 366
imp 367 89
imp 280 368
imp 349 369
all 370
all 371
+ 234 1
= 373 332
imp 374 89
all 375
imp 376 89
+ 337 112
= 17 378
imp 379 89
all 380
imp 381 89
imp 382 89
imp 377 383
imp 384 89
imp 385 89
imp 372 386
imp 387 89
imp 388 89
imp 345 389
imp 390 89
imp 391 89
all 392
imp 393 89
imp 394 89
all 395
imp 396 89
= 1 51
imp 397 398
all 399
+ 51 1
= 401 6
imp 402 89
all 403
imp 404 89
all 405
= 252 17
imp 407 89
all 408
imp 409 89
imp 410 89
imp 251 411
imp 412 89
imp 413 89
all 414
imp 415 89
all 416
all 417
imp 289 280
all 419
all 420
all 421
all 422
imp 280 89
all 424
imp 425 89
all 426
all 427
all 428
v n6
s 430
= 160 431
imp 432 89
all 433
imp 434 89
imp 435 369
all 436
all 437
s 211
* 439 5
s 440
= 373 441
imp 442 89
all 443
imp 444 89
* 1 441
+ 446 112
= 17 447
imp 448 89
all 449
imp 450 89
imp 451 89
imp 445 452
imp 453 89
imp 454 89
imp 438 455
imp 456 89
imp 457 89
imp 345 458
imp 459 89
imp 460 89
all 461
imp 462 89
imp 463 89
all 464
imp 465 89
v n7
= 160 467
imp 468 89
all 469
imp 470 89
imp 471 369
all 472
all 473
* 214 5
s 475
= 373 476
imp 477 89
all 478
imp 479 89
* 1 476
+ 481 112
= 17 482
imp 483 89
all 484
imp 485 89
imp 486 89
imp 480 487
imp 488 89
imp 489 89
imp 474 490
imp 491 89
imp 492 89
imp 345 493
imp 494 89
imp 495 89
all 496
imp 497 89
imp 498 89
all 499
imp 500 89
* 159 1
= 5 502
imp 503 89
imp 501 504
imp 505 89
imp 506 89
all 507
imp 508 89
imp 466 509
all 510
all 511
= 212 476
imp 513 89
all 514
imp 515 89
+ 481 127
= 17 517
imp 518 89
all 519
imp 520 89
imp 521 89
imp 516 522
imp 523 89
imp 524 89
imp 474 525
imp 526 89
imp 527 89
imp 345 528
imp 529 89
imp 530 89
all 531
imp 532 89
imp 533 89
all 534
imp 535 89
imp 501 104
imp 536 537
all 538
all 539
all 540
v n9
+ 542 112
v n10
= 543 544
v n15
= 160 546
imp 547 89
all 548
imp 549 89
imp 550 369
all 551
all 552
+ 214 1
v n13
s 555
* 556 5
s 557
= 554 558
imp 559 89
all 560
imp 561 89
* 1 558
+ 563 213
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 562 569
imp 570 89
imp 571 89
imp 553 572
imp 573 89
imp 574 89
imp 345 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
v n14
= 160 584
imp 585 89
all 586
imp 587 89
imp 588 369
all 589
all 590
v n12
s 592
* 593 5
s 594
= 212 595
imp 596 89
all 597
imp 598 89
* 1 595
+ 600 127
= 17 601
imp 602 89
all 603
imp 604 89
imp 605 89
imp 599 606
imp 607 89
imp 608 89
imp 591 609
imp 610 89
imp 611 89
imp 345 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 617 89
all 618
imp 619 89
v n8
= 160 621
imp 622 89
all 623
imp 624 89
imp 625 369
all 626
all 627
* 431 5
s 629
= 373 630
imp 631 89
all 632
imp 633 89
* 1 630
+ 635 112
= 17 636
imp 637 89
all 638
imp 639 89
imp 640 89
imp 634 641
imp 642 89
imp 643 89
imp 628 644
imp 645 89
imp 646 89
imp 345 647
imp 648 89
imp 649 89
all 650
imp 651 89
imp 652 89
all 653
imp 654 89
* 59 621
= 656 17
imp 657 89
imp 655 658
imp 659 89
imp 660 89
imp 620 661
imp 662 89
imp 663 89
imp 583 664
imp 665 89
imp 666 89
imp 545 667
imp 668 89
imp 669 89
all 670
imp 671 89
imp 672 89
all 673
imp 674 89
imp 675 89
all 676
imp 677 89
imp 678 89
all 679
+ 430 1
= 681 467
imp 682 89
all 683
imp 684 89
s 467
+ 686 1
= 687 430
imp 688 89
all 689
imp 690 89
= 127 0
imp 691 692
imp 680 89
imp 685 694
imp 695 89
imp 693 696
hyp
mp 695 698 698
intro 699
intro 700
mp 697 698 701
intro 702
dne 703
+ 213 112
= 705 430
spec 683 112 698
mp 706 707 698
intro 708
mp 685 704 709
* 69 213
= 711 112
* 112 17
* 713 430
= 714 127
* 127 112
* 716 467
= 717 213
* 213 127
* 719 621
= 720 430
* 430 213
* 722 542
= 723 1
= 1 467
s 542
+ 726 1
= 727 558
imp 728 89
all 729
imp 730 89
+ 563 542
= 17 732
imp 733 89
all 734
imp 735 89
imp 736 89
imp 731 737
imp 738 89
imp 739 89
imp 553 740
imp 741 89
imp 742 89
imp 345 743
imp 744 89
imp 745 89
all 746
imp 747 89
imp 748 89
all 749
imp 750 89
v n16
= 160 752
imp 753 89
all 754
imp 755 89
imp 756 369
all 757
all 758
s 544
+ 760 1
s 584
* 762 5
s 763
= 761 764
imp 765 89
all 766
imp 767 89
* 1 764
+ 769 544
= 17 770
imp 771 89
all 772
imp 773 89
imp 774 89
imp 768 775
imp 776 89
imp 777 89
imp 759 778
imp 779 89
imp 780 89
imp 345 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
= 373 764
imp 790 89
all 791
imp 792 89
+ 769 112
= 17 794
imp 795 89
all 796
imp 797 89
imp 798 89
imp 793 799
imp 800 89
imp 801 89
imp 759 802
imp 803 89
imp 804 89
imp 345 805
imp 806 89
imp 807 89
all 808
imp 809 89
imp 810 89
all 811
imp 812 89
= 467 1
imp 813 814
imp 789 815
v n17
= 160 817
imp 818 89
all 819
imp 820 89
imp 821 369
all 822
all 823
s 546
* 825 5
s 826
= 212 827
imp 828 89
all 829
imp 830 89
* 1 827
+ 832 127
= 17 833
imp 834 89
all 835
imp 836 89
imp 837 89
imp 831 838
imp 839 89
imp 840 89
imp 824 841
imp 842 89
imp 843 89
imp 345 844
imp 845 89
imp 846 89
all 847
imp 848 89
imp 849 89
all 850
imp 851 89
= 373 827
imp 853 89
all 854
imp 855 89
+ 832 112
= 17 857
imp 858 89
all 859
imp 860 89
imp 861 89
imp 856 862
imp 863 89
imp 864 89
imp 824 865
imp 866 89
imp 867 89
imp 345 868
imp 869 89
imp 870 89
all 871
imp 872 89
imp 873 89
all 874
imp 875 89
imp 876 104
imp 852 877
all 878
spec 540 544 698
spec 879 430 880
spec 816 17 881
mp 751 882 698
mp 583 883 698
refl 430
law 885
subst 725 430 17 884 886
* 1 213
* 888 542
= 889 112
= 1 430
s 621
+ 892 1
= 893 595
imp 894 89
all 895
imp 896 89
+ 600 621
= 17 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 897 903
imp 904 89
imp 905 89
imp 591 906
imp 907 89
imp 908 89
imp 345 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
= 373 558
imp 918 89
all 919
imp 920 89
+ 563 112
= 17 922
imp 923 89
all 924
imp 925 89
imp 926 89
imp 921 927
imp 928 89
imp 929 89
imp 553 930
imp 931 89
imp 932 89
imp 345 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 938 89
all 939
imp 940 89
= 430 1
imp 941 942
imp 751 943
= 212 764
imp 945 89
all 946
imp 947 89
+ 769 127
= 17 949
imp 950 89
all 951
imp 952 89
imp 953 89
imp 948 954
imp 955 89
imp 956 89
imp 759 957
imp 958 89
imp 959 89
imp 345 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 965 89
all 966
imp 967 89
imp 813 104
imp 968 969
all 970
spec 540 542 698
spec 971 213 972
spec 944 5 973
mp 917 974 698
mp 620 975 698
refl 213
law 977
subst 891 213 5 976 978
* 70 542
= 980 112
= 1 213
= 160 592
imp 983 89
all 984
imp 985 89
imp 986 369
all 987
all 988
* 760 5
s 990
= 373 991
imp 992 89
all 993
imp 994 89
* 1 991
+ 996 112
= 17 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 995 1002
imp 1003 89
imp 1004 89
imp 989 1005
imp 1006 89
imp 1007 89
imp 345 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
= 687 991
imp 1017 89
all 1018
imp 1019 89
+ 996 467
= 17 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1020 1026
imp 1027 89
imp 1028 89
imp 989 1029
imp 1030 89
imp 1031 89
imp 345 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
= 160 555
imp 1041 89
all 1042
imp 1043 89
imp 1044 369
all 1045
all 1046
v n11
s 1048
* 1049 5
s 1050
= 893 1051
imp 1052 89
all 1053
imp 1054 89
* 1 1051
+ 1056 621
= 17 1057
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
imp 1055 1062
imp 1063 89
imp 1064 89
imp 1047 1065
imp 1066 89
imp 1067 89
imp 345 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
= 373 1051
imp 1077 89
all 1078
imp 1079 89
+ 1056 112
= 17 1081
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
imp 1080 1086
imp 1087 89
imp 1088 89
imp 1047 1089
imp 1090 89
imp 1091 89
imp 345 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
= 213 1
imp 1100 1101
imp 1076 1102
= 373 595
imp 1104 89
all 1105
imp 1106 89
+ 600 112
= 17 1108
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
imp 1107 1113
imp 1114 89
imp 1115 89
imp 591 1116
imp 1117 89
imp 1118 89
imp 345 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1127 104
imp 620 1128
all 1129
spec 540 467 698
spec 1130 127 1131
spec 1103 1 1132
mp 1040 1133 698
= 160 213
imp 1135 89
all 1136
imp 1137 89
imp 1138 369
all 1139
all 1140
* 234 5
s 1142
= 212 1143
imp 1144 89
all 1145
imp 1146 89
* 1 1143
+ 1148 127
= 17 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 1147 1154
imp 1155 89
imp 1156 89
imp 1141 1157
imp 1158 89
imp 1159 89
imp 345 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
+ 542 467
= 543 1169
+ 1 127
+ 1 621
= 1171 1172
= 127 621
imp 1173 1174
+ 1 213
= 1176 13
= 213 5
imp 1177 1178
all 1179
spec 46 112 698
spec 1180 467 1181
spec 1175 542 1182
+ 544 127
= 1184 1
+ 544 621
= 1 1186
refl 1169
law 1188
subst 1187 1169 544 698 1189
subst 1185 544 1169 1190 698
mp 1170 1183 1191
subst 1168 112 467 1192 698
mp 1016 1134 1193
refl 127
law 1195
subst 982 127 1 1194 1196
subst 981 1 127 1197 698
subst 890 5 213 979 1198
subst 724 17 430 887 1199
intro 1200
mp 657 698 698
intro 1202
intro 1203
mp 659 698 1204
intro 1205
dne 1206
mp 657 1201 1207
intro 1208
mp 655 698 698
intro 1210
intro 1211
mp 659 698 1212
intro 1213
dne 1214
mp 655 1209 1215
intro 1216
mp 660 698 698
intro 1218
intro 1219
mp 662 698 1220
intro 1221
dne 1222
mp 660 1217 1223
intro 1224
mp 620 698 698
intro 1226
intro 1227
mp 662 698 1228
intro 1229
dne 1230
mp 620 1225 1231
intro 1232
mp 663 698 698
intro 1234
intro 1235
mp 665 698 1236
intro 1237
dne 1238
mp 663 1233 1239
intro 1240
mp 583 698 698
intro 1242
intro 1243
mp 665 698 1244
intro 1245
dne 1246
mp 583 1241 1247
intro 1248
mp 666 698 698
intro 1250
intro 1251
mp 668 698 1252
intro 1253
dne 1254
mp 666 1249 1255
intro 1256
mp 545 698 698
intro 1258
intro 1259
mp 668 698 1260
intro 1261
dne 1262
mp 545 1257 1263
intro 1264
mp 669 1265 698
mp 721 698 1266
intro 1267
gen 1268
mp 671 698 1269
intro 1270
dne 1271
mp 718 698 1272
intro 1273
gen 1274
mp 674 698 1275
intro 1276
dne 1277
mp 715 698 1278
intro 1279
gen 1280
mp 677 698 1281
intro 1282
dne 1283
mp 712 698 1284
intro 1285
gen 1286
mp 680 710 1287
intro 1288
dne 1289
intro 1290
intro 1291
intro 1292
intro 1293
intro 1294
gen 1295
gen 1296
gen 1297
gen 1298
gen 1299
gen 1300
gen 1301
intro 1302
= 160 686
imp 1304 89
all 1305
imp 1306 89
imp 1307 369
all 1308
all 1309
s 214
* 1311 5
s 1312
= 212 1313
imp 1314 89
all 1315
imp 1316 89
* 1 1313
+ 1318 127
= 17 1319
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
imp 1317 1324
imp 1325 89
imp 1326 89
imp 1310 1327
imp 1328 89
imp 1329 89
imp 345 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
= 373 1313
imp 1339 89
all 1340
imp 1341 89
+ 1318 112
= 17 1343
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 1342 1348
imp 1349 89
imp 1350 89
imp 1310 1351
imp 1352 89
imp 1353 89
imp 345 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
imp 1362 104
imp 1338 1363
all 1364
all 1365
imp 540 1366
all 1367
= 212 332
imp 1369 89
all 1370
imp 1371 89
+ 337 127
= 17 1373
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 372 1381
imp 1382 89
imp 1383 89
imp 345 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 397 104
imp 1392 1393
all 1394
all 1395
ind 540
= 17 1
= 1 5
spec 399 1 698
mp 397 1400 698
refl 1
law 1402
subst 1399 1 51 1401 1403
spec 399 5 698
mp 1392 1405 698
subst 1398 51 1 1404 1406
intro 1407
intro 1408
gen 1409
gen 1410
mp 1396 1397 1411
= 17 239
imp 1413 89
imp 655 1414
imp 1415 89
imp 1416 89
all 1417
= 160 892
imp 1419 89
all 1420
imp 1421 89
imp 1422 369
all 1423
all 1424
s 431
* 1426 5
s 1427
= 373 1428
imp 1429 89
all 1430
imp 1431 89
* 1 1428
+ 1433 112
= 17 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 1432 1439
imp 1440 89
imp 1441 89
imp 1425 1442
imp 1443 89
imp 1444 89
imp 345 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
= 160 542
imp 1454 89
all 1455
imp 1456 89
imp 1457 369
all 1458
all 1459
* 686 5
s 1461
= 373 1462
imp 1463 89
all 1464
imp 1465 89
* 1 1462
+ 1467 112
= 17 1468
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
imp 1466 1473
imp 1474 89
imp 1475 89
imp 1460 1476
imp 1477 89
imp 1478 89
imp 345 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
= 5 222
imp 1488 89
imp 1487 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1453 1494
spec 511 17 698
spec 1495 5 1496
mp 1338 1497 698
= 17 222
imp 1499 89
imp 1487 1500
imp 1501 89
imp 1502 89
all 1503
= 212 1428
imp 1505 89
all 1506
imp 1507 89
+ 1433 127
= 17 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1508 1514
imp 1515 89
imp 1516 89
imp 1425 1517
imp 1518 89
imp 1519 89
imp 345 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
= 160 726
imp 1529 89
all 1530
imp 1531 89
imp 1532 369
all 1533
all 1534
s 686
* 1536 5
s 1537
= 373 1538
imp 1539 89
all 1540
imp 1541 89
* 1 1538
+ 1543 112
= 17 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1542 1549
imp 1550 89
imp 1551 89
imp 1535 1552
imp 1553 89
imp 1554 89
imp 345 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
= 160 544
imp 1564 89
all 1565
imp 1566 89
imp 1567 369
all 1568
all 1569
* 892 5
s 1571
= 373 1572
imp 1573 89
all 1574
imp 1575 89
* 1 1572
+ 1577 112
= 17 1578
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1576 1583
imp 1584 89
imp 1585 89
imp 1570 1586
imp 1587 89
imp 1588 89
imp 345 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
* 214 1
= 5 1598
imp 1599 89
imp 1597 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1563 1605
spec 511 112 698
spec 1606 5 1607
mp 1528 1608 698
= 112 17
= 127 1
* 214 17
= 1612 1
= 1 112
mp 1499 698 698
intro 1615
intro 1616
mp 1501 698 1617
intro 1618
dne 1619
refl 17
law 1621
subst 1614 17 222 1620 1622
= 1612 1598
= 212 1462
imp 1625 89
all 1626
imp 1627 89
+ 1467 127
= 17 1629
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1628 1634
imp 1635 89
imp 1636 89
imp 1460 1637
imp 1638 89
imp 1639 89
imp 345 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
= 554 1572
imp 1649 89
all 1650
imp 1651 89
+ 1577 213
= 17 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1652 1658
imp 1659 89
imp 1660 89
imp 1570 1661
imp 1662 89
imp 1663 89
imp 345 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1597 1398
imp 1672 1673
= 160 1048
imp 1675 89
all 1676
imp 1677 89
imp 1678 369
all 1679
all 1680
* 726 5
s 1682
= 212 1683
imp 1684 89
all 1685
imp 1686 89
* 1 1683
+ 1688 127
= 17 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 1687 1694
imp 1695 89
imp 1696 89
imp 1681 1697
imp 1698 89
imp 1699 89
imp 345 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
= 373 1683
imp 1709 89
all 1710
imp 1711 89
+ 1688 112
= 17 1713
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
imp 1712 1718
imp 1719 89
imp 1720 89
imp 1681 1721
imp 1722 89
imp 1723 89
imp 345 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 104
imp 1708 1733
all 1734
spec 1735 5 698
spec 1674 1 1736
= 112 219
imp 1738 89
imp 1648 1739
mp 1648 698 698
intro 1741
intro 1742
mp 1740 698 1743
intro 1744
dne 1745
mp 1648 1737 1746
mp 1487 698 698
intro 1748
intro 1749
mp 1501 698 1750
intro 1751
dne 1752
mp 1487 1747 1753
refl 219
law 1755
subst 1624 5 1 1754 1756
subst 1613 222 17 1623 1757
mp 1738 698 698
intro 1759
intro 1760
mp 1740 698 1761
intro 1762
dne 1763
subst 1611 219 17 1758 1764
mp 1610 698 1765
intro 1766
gen 1767
mp 1504 1609 1768
intro 1769
dne 1770
mp 37 698 1771
intro 1772
gen 1773
mp 1418 1498 1774
intro 1775
dne 1776
intro 1777
intro 1778
gen 1779
gen 1780
intro 1781
gen 1782
mp 1368 1412 1783
mp 541 1303 1784
intro 1785
imp 1418 89
= 112 222
imp 1788 89
imp 1487 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
s 1612
= 7 1795
imp 1796 89
all 1797
imp 1798 89
* 1 1795
+ 1800 5
= 112 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1799 1806
imp 1807 89
imp 1808 89
all 1809
= 213 273
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
imp 271 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
all 1820
spec 428 5 698
spec 1821 1 1822
spec 426 112 1823
= 127 1598
imp 1825 89
imp 1597 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
spec 1829 1 698
= 127 338
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
imp 336 1837
imp 1838 89
= 430 273
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 271 1844
imp 1845 89
= 430 361
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
imp 359 1851
imp 1852 89
imp 1846 1853
imp 625 1854
all 1855
all 1856
= 160 630
imp 1858 89
all 1859
imp 1860 89
+ 635 17
= 127 1862
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 1861 1867
imp 1868 89
imp 1869 89
imp 1857 1870
imp 1871 89
imp 1872 89
imp 1839 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
spec 1485 17 698
* 51 17
s 1880
= 330 1881
imp 1882 89
all 1883
imp 1884 89
* 1 1881
+ 1886 51
= 112 1887
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
imp 1885 1892
imp 1893 89
* 159 127
s 1895
= 7 1896
imp 1897 89
all 1898
imp 1899 89
* 1 1896
+ 1901 5
= 213 1902
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
imp 1900 1907
imp 1908 89
* 353 127
s 1910
= 352 1911
imp 1912 89
all 1913
imp 1914 89
* 1 1911
+ 1916 350
= 213 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 1915 1922
imp 1923 89
imp 1909 1924
imp 471 1925
all 1926
all 1927
imp 1928 1809
imp 1929 89
imp 1930 89
imp 1894 1931
imp 1932 89
spec 1876 5 698
mp 1894 698 698
= 373 892
imp 1936 89
all 1937
imp 1938 89
* 234 213
s 1940
= 7 1941
imp 1942 89
all 1943
imp 1944 89
* 1 1941
+ 1946 5
= 430 1947
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1945 1952
imp 1953 89
+ 1143 1
s 234
* 1956 213
s 1957
= 1955 1958
imp 1959 89
all 1960
imp 1961 89
* 1 1958
+ 1963 1142
= 430 1964
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 1962 1969
imp 1970 89
imp 1954 1971
imp 1939 1972
* 159 430
s 1974
= 7 1975
imp 1976 89
all 1977
imp 1978 89
* 1 1975
+ 1980 5
= 467 1981
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 1979 1986
imp 1987 89
* 353 430
s 1989
= 352 1990
imp 1991 89
all 1992
imp 1993 89
* 1 1990
+ 1995 350
= 467 1996
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
imp 1994 2001
imp 2002 89
imp 1988 2003
imp 1532 2004
all 2005
spec 2006 5 698
spec 1973 1 2007
+ 467 1
= 2009 686
imp 2010 89
all 2011
imp 2012 89
= 373 621
imp 2014 89
all 2015
imp 2016 89
+ 621 1
= 2018 5
imp 2019 89
all 2020
imp 2021 89
= 373 5
imp 2023 89
all 2024
imp 2025 89
imp 2022 2026
imp 2017 2027
= 212 17
imp 2029 89
all 2030
imp 2031 89
= 212 5
imp 2033 89
all 2034
imp 2035 89
imp 108 2036
imp 2032 2037
all 2038
spec 125 6 698
spec 2039 430 2040
spec 2028 431 2041
mp 471 2042 698
spec 102 430 698
mp 2013 2043 2044
mp 1307 2008 2045
mp 1909 2046 698
intro 2047
intro 2048
gen 2049
gen 2050
mp 1928 698 2051
mp 1808 2052 698
intro 2053
mp 1930 1935 2054
intro 2055
mp 1933 1934 2056
intro 2057
mp 1878 1879 2058
intro 2059
mp 1487 698 2060
+ 476 1
* 1311 17
s 2063
= 2062 2064
imp 2065 89
all 2066
imp 2067 89
* 1 2064
+ 2069 475
= 112 2070
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
imp 2068 2075
imp 2076 89
= 212 2064
imp 2078 89
all 2079
imp 2080 89
+ 2069 127
= 112 2082
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
imp 2081 2087
imp 2088 89
* 1426 112
s 2090
= 554 2091
imp 2092 89
all 2093
imp 2094 89
* 1 2091
+ 2096 213
= 127 2097
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 2095 2102
imp 2103 89
= 7 2091
imp 2105 89
all 2106
imp 2107 89
+ 2096 5
= 127 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 2108 2114
imp 2115 89
imp 2116 1611
imp 2104 2117
* 1536 127
s 2119
= 160 2120
imp 2121 89
all 2122
imp 2123 89
* 1 2120
+ 2125 17
= 213 2126
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
imp 2124 2131
imp 2132 89
= 7 2120
imp 2134 89
all 2135
imp 2136 89
+ 2125 5
= 213 2138
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
imp 2137 2143
imp 2144 89
imp 2145 104
imp 2133 2146
all 2147
= 160 1941
imp 2149 89
all 2150
imp 2151 89
+ 1946 17
= 430 2153
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
imp 2152 2158
imp 2159 89
imp 1954 104
imp 2160 2161
all 2162
all 2163
= 467 302
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
imp 300 2169
imp 2170 89
= 467 314
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
imp 313 2176
imp 2177 89
imp 2178 104
imp 2171 2179
all 2180
all 2181
all 2182
spec 327 17 698
spec 2183 5 2184
spec 2164 211 2185
spec 2148 112 2186
spec 2118 222 2187
mp 2089 2188 698
= 554 214
imp 2190 89
all 2191
imp 2192 89
+ 431 1
= 2194 431
imp 2195 89
all 2196
imp 2197 89
* 431 112
s 2199
= 7 2200
imp 2201 89
all 2202
imp 2203 89
* 1 2200
+ 2205 5
= 127 2206
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
imp 2204 2211
imp 2212 89
+ 630 1
= 2214 2091
imp 2215 89
all 2216
imp 2217 89
+ 2096 629
= 127 2219
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2218 2224
imp 2225 89
imp 2213 2226
imp 2198 2227
imp 1307 1925
all 2229
spec 2230 127 698
spec 2228 1 2231
spec 92 211 698
mp 2193 2232 2233
mp 1808 2234 698
mp 2077 2189 2235
mp 1788 2061 2236
intro 2237
mp 1791 1832 2238
intro 2239
mp 1831 698 2240
intro 2241
gen 2242
mp 1810 1824 2243
intro 2244
dne 2245
intro 2246
mp 454 698 698
intro 2248
intro 2249
mp 456 698 2250
intro 2251
dne 2252
mp 454 2247 2253
intro 2254
mp 438 698 698
intro 2256
intro 2257
mp 456 698 2258
intro 2259
dne 2260
mp 438 2255 2261
intro 2262
mp 457 698 698
intro 2264
intro 2265
mp 459 698 2266
intro 2267
dne 2268
mp 457 2263 2269
intro 2270
mp 345 698 698
intro 2272
intro 2273
mp 459 698 2274
intro 2275
dne 2276
mp 345 2271 2277
intro 2278
mp 460 2279 698
mp 1794 698 2280
intro 2281
gen 2282
mp 462 698 2283
intro 2284
dne 2285
mp 1787 698 2286
intro 2287
gen 2288
mp 465 698 2289
intro 2290
dne 2291
intro 2292
gen 2293
gen 2294
mp 512 1786 2295
intro 2296
imp 289 89
all 2298
* 296 1
+ 2300 5
= 2301 17
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 313 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
* 176 5
spec 417 2312 698
spec 2311 17 2313
imp 321 89
all 2315
imp 2316 89
spec 2315 1 698
= 2301 213
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 313 2323
imp 2324 89
imp 2325 321
* 159 213
s 2327
= 7 2328
imp 2329 89
all 2330
imp 2331 89
* 2328 1
+ 2333 5
= 2334 430
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2332 2339
imp 2340 89
* 1 2328
+ 2342 5
= 430 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2332 2348
imp 2349 89
imp 2341 2350
all 2351
= 282 467
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 271 2357
imp 2358 89
= 467 273
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 271 2364
imp 2365 89
imp 2359 2366
all 2367
all 2368
spec 422 112 698
spec 2369 17 2370
spec 2352 5 2371
spec 2326 1 2372
mp 289 2373 698
mp 280 2318 2374
intro 2375
mp 2317 698 2376
intro 2377
gen 2378
mp 2299 2314 2379
intro 2380
dne 2381
gen 2382
gen 2383
gen 2384
mp 429 2297 2385
intro 2386
mp 271 698 698
intro 2388
intro 2389
mp 288 698 2390
intro 2391
dne 2392
mp 271 698 2393
mp 286 698 698
intro 2395
intro 2396
mp 288 698 2397
intro 2398
dne 2399
spec 304 1 698
* 296 5
+ 2402 17
= 2403 42
= 2300 301
spec 66 267 698
spec 2405 1 2406
refl 282
law 2408
subst 2404 281 272 2407 2409
= 1 2403
subst 2411 282 127 698 2409
subst 1101 282 273 2410 2412
mp 274 2401 2413
intro 2414
mp 306 698 2415
intro 2416
gen 2417
mp 285 2400 2418
intro 2419
dne 2420
mp 277 2394 2421
intro 2422
intro 2423
gen 2424
gen 2425
gen 2426
gen 2427
mp 423 2387 2428
intro 2429
= 252 159
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 251 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 416 2440
all 2441
= 7 159
imp 2443 89
all 2444
imp 2445 89
+ 502 5
= 2447 0
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
imp 2446 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
ind 416
+ 58 0
= 2459 0
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
imp 405 2464
imp 2465 89
spec 2455 0 698
spec 405 1 698
mp 405 698 2468
* 176 0
+ 2470 0
= 2471 0
spec 2461 0 698
* 6 0
+ 2474 0
= 2475 1
mul0 176
law 2477
add0 2470
law 2479
subst 2476 2470 0 2478 2480
mp 2472 2473 2481
intro 2482
mp 2463 2469 2483
intro 2484
mp 2466 2467 2485
intro 2486
mp 2457 2458 2487
= 7 211
imp 2489 89
all 2490
imp 2491 89
+ 222 5
= 2493 234
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 2492 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
mp 410 698 698
intro 2504
intro 2505
mp 412 698 2506
intro 2507
dne 2508
= 7 214
imp 2510 89
all 2511
imp 2512 89
+ 1598 5
= 2514 211
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
imp 2513 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
= 6 234
imp 2525 89
+ 353 1
= 2527 211
imp 2528 89
all 2529
imp 2530 89
+ 222 159
= 2532 234
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2531 2537
imp 2538 89
spec 2522 6 698
= 160 211
imp 2541 89
all 2542
imp 2543 89
= 159 1
imp 2545 89
+ 1956 1
= 2547 5
imp 2548 89
all 2549
imp 2550 89
imp 2546 2551
imp 2026 2552
spec 198 6 698
spec 2553 234 2554
mp 2544 2555 698
mp 2526 2556 698
mp 2531 698 2557
+ 239 6
= 2559 159
spec 2534 1 698
+ 219 159
= 2562 1
s 252
+ 219 17
s 2565
= 2566 176
refl 2564
law 2568
subst 2567 252 17 698 2569
addS 239 5
law 2571
subst 2563 2564 159 2570 2572
mp 2560 2561 2573
intro 2574
mp 2536 2558 2575
intro 2576
mp 2539 2540 2577
intro 2578
mp 2524 698 2579
intro 2580
= 401 211
imp 2582 89
all 2583
imp 2584 89
+ 222 0
= 2586 234
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2585 2591
imp 2592 89
spec 2522 0 698
spec 405 112 698
mp 2585 698 2595
* 234 176
+ 2597 0
= 2598 159
spec 2588 176 698
* 211 6
+ 2601 0
= 2602 1
+ 239 234
+ 219 211
= 2605 1
+ 64 1
+ 64 159
= 2607 2608
= 1 211
= 1 159
refl 6
law 2612
subst 2611 6 234 698 2613
refl 234
law 2615
subst 2610 234 6 2614 2616
+ 58 6
refl 2618
law 2619
subst 2609 6 234 2617 2620
subst 2606 2559 159 2573 2621
mulS 234 1
law 2623
add0 2597
law 2625
subst 2603 2597 2604 2624 2626
subst 2603 2604 159 2622 2627
mp 2599 2600 2628
intro 2629
mp 2590 2596 2630
intro 2631
mp 2593 2594 2632
intro 2633
mp 2524 698 2634
intro 2635
mp 2526 2581 2636
intro 2637
dne 2638
mp 2524 698 2639
intro 2640
gen 2641
mp 409 2509 2642
intro 2643
dne 2644
intro 2645
mp 251 698 698
intro 2647
intro 2648
mp 412 698 2649
intro 2650
dne 2651
mp 251 2646 2652
mp 2503 698 2653
intro 2654
gen 2655
mp 415 698 2656
intro 2657
dne 2658
intro 2659
gen 2660
mp 2442 2488 2661
gen 2662
mp 418 2430 2663
intro 2664
imp 97 405
spec 166 0 698
spec 2666 1 2667
spec 97 1 698
mp 97 2668 2669
gen 2670
mp 406 2665 2671
intro 2672
= 5 51
= 17 51
= 212 1881
imp 2676 89
all 2677
imp 2678 89
+ 1886 127
= 112 2680
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 2679 2685
imp 2686 89
= 7 1881
imp 2688 89
all 2689
imp 2690 89
+ 1886 5
= 112 2692
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
imp 2691 2697
imp 2698 89
= 112 1
imp 2699 2700
imp 2687 2701
* 51 112
s 2703
= 160 2704
imp 2705 89
all 2706
imp 2707 89
* 1 2704
+ 2709 17
= 127 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2708 2715
imp 2716 89
= 7 2704
imp 2718 89
all 2719
imp 2720 89
+ 2709 5
= 127 2722
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2721 2727
imp 2728 89
imp 2729 104
imp 2717 2730
all 2731
= 430 302
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
imp 300 2737
imp 2738 89
= 430 314
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 313 2744
imp 2745 89
imp 2746 104
imp 2739 2747
all 2748
all 2749
all 2750
spec 327 5 698
spec 2751 1 2752
spec 325 0 2753
spec 2732 17 2754
spec 2702 51 2755
mp 385 2756 698
mp 345 2757 698
intro 2758
mp 385 698 698
intro 2760
intro 2761
mp 387 698 2762
intro 2763
dne 2764
mp 385 2759 2765
intro 2766
mp 372 698 698
intro 2768
intro 2769
mp 387 698 2770
intro 2771
dne 2772
mp 372 2767 2773
intro 2774
mp 388 698 698
intro 2776
intro 2777
mp 390 698 2778
intro 2779
dne 2780
mp 388 2775 2781
intro 2782
mp 390 698 2274
intro 2784
dne 2785
mp 345 2783 2786
intro 2787
mp 391 2788 698
mp 2675 698 2789
intro 2790
gen 2791
mp 393 698 2792
intro 2793
dne 2794
mp 2674 698 2795
intro 2796
gen 2797
mp 396 698 2798
intro 2799
dne 2800
intro 2801
gen 2802
mp 400 2673 2803
intro 2804
+ 2300 17
= 2806 213
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 300 2811
imp 2812 89
* 211 213
s 2814
= 373 2815
imp 2816 89
all 2817
imp 2818 89
* 2815 1
+ 2820 112
= 2821 430
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
imp 2819 2826
imp 2827 89
= 7 2815
imp 2829 89
all 2830
imp 2831 89
+ 2820 5
= 2833 430
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2832 2838
imp 2839 89
imp 2840 1398
imp 2828 2841
* 214 430
s 2843
= 160 2844
imp 2845 89
all 2846
imp 2847 89
* 2844 1
+ 2849 17
= 2850 467
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 2848 2855
imp 2856 89
= 7 2844
imp 2858 89
all 2859
imp 2860 89
+ 2849 5
= 2862 467
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
imp 2861 2867
imp 2868 89
imp 2869 104
imp 2857 2870
all 2871
= 240 621
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
imp 238 2877
imp 2878 89
= 252 621
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 251 2884
imp 2885 89
imp 2886 104
imp 2879 2887
all 2888
all 2889
spec 264 127 698
spec 2890 266 2891
spec 2872 5 2892
spec 2842 1 2893
* 1 2815
+ 2895 5
= 430 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 2832 2901
imp 2902 89
imp 2903 2840
* 1975 1
+ 2905 5
= 2906 467
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 1979 2911
imp 2912 89
imp 1988 2913
all 2914
= 621 273
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 271 2920
imp 2921 89
= 282 621
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
imp 271 2927
imp 2928 89
imp 2922 2929
all 2930
all 2931
spec 293 127 698
spec 2932 112 2933
spec 2915 17 2934
spec 2904 5 2935
mp 309 2936 698
mp 2813 2894 2937
spec 2904 1 2935
mp 321 2939 698
mp 2325 2938 2940
intro 2941
intro 2942
gen 2943
gen 2944
gen 2945
gen 2946
gen 2947
mp 328 2805 2948
intro 2949
mp 279 698 2390
intro 2951
dne 2952
mp 271 698 2953
mp 277 698 698
intro 2955
intro 2956
mp 279 698 2957
intro 2958
dne 2959
spec 2808 1 698
= 2403 1
subst 982 127 273 698 1196
subst 2962 273 127 2963 2410
mp 283 2961 2964
intro 2965
mp 2810 698 2966
intro 2967
gen 2968
mp 276 2960 2969
intro 2970
dne 2971
mp 286 2954 2972
intro 2973
intro 2974
gen 2975
gen 2976
gen 2977
gen 2978
mp 294 2950 2979
intro 2980
imp 224 89
all 2982
= 220 2565
+ 1 112
= 1171 2985
= 127 112
imp 2986 2987
spec 1180 17 1181
spec 2988 219 2989
+ 1612 127
= 2991 1
+ 1598 112
+ 1612 112
= 2993 2994
= 1 17
= 8 112
imp 2997 89
all 2998
imp 2999 89
imp 3000 1398
imp 121 3001
spec 202 5 698
spec 3002 1 3003
= 373 214
imp 3005 89
all 3006
imp 3007 89
= 212 431
imp 3009 89
all 3010
imp 3011 89
+ 475 112
= 3013 430
+ 1598 127
= 3015 430
imp 3016 187
imp 3014 3017
imp 3012 3018
= 554 686
imp 3020 89
all 3021
imp 3022 89
+ 629 127
= 3024 467
* 431 1
+ 3026 213
= 3027 467
imp 3028 187
imp 3025 3029
imp 3023 3030
all 3031
= 2194 892
imp 3033 89
all 3034
imp 3035 89
+ 1461 213
= 3037 621
* 686 1
+ 3039 17
= 3040 621
imp 3041 187
imp 3038 3042
imp 3036 3043
all 3044
all 3045
= 212 726
imp 3047 89
all 3048
imp 3049 89
+ 1571 112
= 3051 542
* 892 1
+ 3053 17
= 3054 542
imp 3055 187
imp 3052 3056
imp 3050 3057
all 3058
all 3059
all 3060
= 220 544
= 223 544
imp 3063 187
imp 3062 3064
imp 218 3065
all 3066
all 3067
all 3068
all 3069
spec 232 213 698
spec 3070 127 3071
spec 3061 17 3072
spec 3046 112 3073
spec 3032 1 3074
spec 3019 5 3075
mp 3008 3076 698
mp 224 3077 698
mp 221 3078 698
mp 108 3004 3079
= 554 431
imp 3081 89
all 3082
imp 3083 89
= 2991 430
= 2993 430
imp 3086 3000
imp 3085 3087
imp 3084 3088
= 2194 686
imp 3090 89
all 3091
imp 3092 89
+ 629 213
= 3094 467
+ 3026 127
= 3096 467
imp 3097 187
imp 3095 3098
imp 3093 3099
all 3100
= 687 892
imp 3102 89
all 3103
imp 3104 89
+ 1461 430
= 3106 621
imp 3107 3042
imp 3105 3108
all 3109
all 3110
spec 3061 112 3072
spec 3111 17 3112
spec 3101 5 3113
spec 3089 1 3114
mp 218 3115 698
mp 221 3116 698
mp 224 3117 698
mp 187 3080 3118
refl 5
law 3120
subst 2996 5 1 3119 3121
subst 1399 1 5 3122 1403
refl 2565
law 3124
subst 2995 5 1 3123 3125
= 1 3013
refl 223
law 3128
subst 3127 223 213 698 3129
subst 942 223 2565 3126 3130
subst 2992 213 2565 3131 698
mp 2984 2990 3132
mp 1610 698 3133
intro 3134
gen 3135
mp 2983 698 3136
intro 3137
dne 3138
mp 37 698 3139
intro 3140
gen 3141
mp 243 698 3142
intro 3143
dne 3144
intro 3145
mp 256 698 698
intro 3147
intro 3148
mp 258 698 3149
intro 3150
dne 3151
mp 256 3146 3152
intro 3153
mp 258 698 2649
intro 3155
dne 3156
mp 251 3154 3157
intro 3158
mp 259 3159 698
intro 3160
mp 244 698 698
intro 3162
intro 3163
mp 246 698 3164
intro 3165
dne 3166
mp 244 3161 3167
intro 3168
mp 238 698 698
intro 3170
intro 3171
mp 246 698 3172
intro 3173
dne 3174
mp 238 3169 3175
intro 3176
mp 247 3177 698
intro 3178
intro 3179
gen 3180
gen 3181
gen 3182
gen 3183
mp 265 2981 3184
intro 3185
s 2991
+ 3187 1
= 3188 2991
imp 3189 89
all 3190
imp 3191 89
spec 172 220 698
+ 3013 1
= 3194 2991
imp 3195 89
all 3196
imp 3197 89
= 3188 3013
imp 3199 89
all 3200
imp 3201 89
+ 2199 213
s 3203
+ 3204 1
* 431 17
+ 3206 127
= 3205 3207
imp 3208 89
all 3209
imp 3210 89
+ 3207 1
= 3212 5
imp 3213 89
all 3214
imp 3215 89
= 3205 5
imp 3217 89
all 3218
imp 3219 89
imp 3216 3220
imp 3211 3221
* 686 127
+ 3223 430
s 3224
+ 3225 1
= 3226 17
imp 3227 89
all 3228
imp 3229 89
= 3226 5
imp 3231 89
all 3232
imp 3233 89
imp 108 3234
imp 3230 3235
all 3236
s 220
spec 125 3238 698
spec 3237 223 3239
spec 3222 220 3240
+ 1612 214
+ 3242 1
= 3243 3013
imp 3244 89
all 3245
imp 3246 89
= 3188 3242
imp 3248 89
all 3249
imp 3250 89
+ 2199 431
= 3205 3252
imp 3253 89
all 3254
imp 3255 89
+ 3252 1
= 3257 5
imp 3258 89
all 3259
imp 3260 89
imp 3261 3220
imp 3256 3262
spec 3237 2605 3239
spec 3263 223 3264
+ 1612 211
+ 3266 1
= 3267 3242
imp 3268 89
all 3269
imp 3270 89
= 3188 3266
imp 3272 89
all 3273
imp 3274 89
+ 2199 214
= 3205 3276
imp 3277 89
all 3278
imp 3279 89
+ 3276 1
= 3281 5
imp 3282 89
all 3283
imp 3284 89
imp 3285 3220
imp 3280 3286
+ 219 234
spec 3237 3288 3239
spec 3287 2605 3289
= 3238 3288
= 3187 1
imp 3292 3220
spec 110 3238 698
spec 3293 3288 3294
= 1 3266
addS 219 112
law 3297
refl 3288
law 3299
subst 3296 3288 3238 3298 3300
mp 3291 3295 3301
mp 3275 3290 3302
+ 1612 1
= 3304 1612
imp 3305 89
all 3306
imp 3307 89
+ 2199 1
= 3309 2199
imp 3310 89
all 3311
imp 3312 89
= 554 5
imp 3314 89
all 3315
imp 3316 89
+ 2199 5
= 3281 3318
imp 3319 89
all 3320
imp 3321 89
imp 3317 3322
imp 3313 3323
+ 3223 1
= 3325 3223
imp 3326 89
all 3327
imp 3328 89
+ 3223 17
+ 3330 1
+ 3223 5
= 3331 3332
imp 3333 89
all 3334
imp 3335 89
imp 108 3336
imp 3329 3337
all 3338
* 892 213
+ 3340 1
= 3341 112
imp 3342 89
all 3343
imp 3344 89
+ 3340 17
+ 3346 1
= 3347 135
imp 3348 89
all 3349
imp 3350 89
imp 108 3351
imp 3345 3352
all 3353
all 3354
spec 144 219 698
spec 3355 219 3356
spec 3339 234 3357
spec 3324 211 3358
spec 92 219 698
mp 3308 3359 3360
mp 218 3361 698
mp 3271 3303 3362
mp 3251 3265 3363
+ 475 1
= 3365 3013
imp 3366 89
all 3367
imp 3368 89
= 3243 475
imp 3370 89
all 3371
imp 3372 89
= 3257 3206
imp 3374 89
all 3375
imp 3376 89
+ 3206 1
= 3378 5
imp 3379 89
all 3380
imp 3381 89
imp 3382 3261
imp 3377 3383
+ 3223 686
+ 3385 1
= 3386 17
imp 3387 89
all 3388
imp 3389 89
= 3386 5
imp 3391 89
all 3392
imp 3393 89
imp 108 3394
imp 3390 3395
all 3396
spec 125 2605 698
spec 3397 222 3398
spec 3384 223 3399
* 214 159
+ 3401 1
= 3402 475
imp 3403 89
all 3404
imp 3405 89
= 3243 3401
imp 3407 89
all 3408
imp 3409 89
* 431 234
= 3257 3411
imp 3412 89
all 3413
imp 3414 89
+ 3411 1
= 3416 5
imp 3417 89
all 3418
imp 3419 89
imp 3420 3261
imp 3415 3421
spec 3397 2601 3398
spec 3422 222 3423
= 2605 2601
= 3242 1
imp 3426 3261
spec 110 2605 698
spec 3427 2601 3428
= 1 3401
mulS 211 5
law 3431
refl 2601
law 3433
subst 3430 2601 2605 3432 3434
mp 3425 3429 3435
mp 3410 3424 3436
= 3416 629
imp 3438 89
all 3439
imp 3440 89
imp 2026 3441
imp 2198 3442
= 687 686
imp 3444 89
all 3445
imp 3446 89
* 686 17
+ 3448 1
= 3449 1461
imp 3450 89
all 3451
imp 3452 89
imp 108 3453
imp 3447 3454
all 3455
= 893 112
imp 3457 89
all 3458
imp 3459 89
* 892 17
+ 3461 1
= 3462 148
imp 3463 89
all 3464
imp 3465 89
imp 108 3466
imp 3460 3467
all 3468
all 3469
spec 157 211 698
spec 3470 211 3471
spec 3456 6 3472
spec 3443 1 3473
mp 2193 3474 2233
mp 195 3475 698
mp 3406 3437 3476
mp 3373 3400 3477
= 223 223
spec 3367 17 698
mp 3479 3480 3129
intro 3481
mp 3369 3478 3482
mp 3247 3364 3483
mp 3202 3241 3484
= 223 220
= 3013 1
imp 3487 3216
spec 110 223 698
spec 3488 220 3489
= 1 2991
refl 220
law 3492
subst 3491 220 213 698 3493
subst 3487 213 220 3494 698
mp 3486 3490 3495
mp 3198 3485 3496
mp 3192 3193 3497
intro 3498
imp 187 89
spec 209 1 698
spec 208 5 3501
mp 3500 3502 698
mp 195 3499 3503
intro 3504
dne 3505
intro 3506
intro 3507
intro 3508
gen 3509
gen 3510
gen 3511
gen 3512
gen 3513
gen 3514
mp 233 3186 3515
intro 3516
imp 1399 89
spec 198 1 698
spec 197 5 3519
imp 121 89
imp 3521 3000
spec 189 5 698
spec 3522 1 3523
mp 183 3524 698
mp 187 3520 3525
imp 1398 121
spec 110 5 698
spec 3527 1 3528
subst 1399 1 5 698 1403
mp 104 3529 3530
mp 108 698 3531
intro 3532
mp 3518 3526 3533
intro 3534
gen 3535
gen 3536
mp 210 3517 3537
intro 3538
= 160 17
imp 3540 89
all 3541
imp 3542 89
spec 172 5 698
= 373 17
imp 3545 89
all 3546
imp 3547 89
imp 108 2026
imp 3548 3549
spec 2039 1 2040
spec 3550 5 3551
imp 1398 89
imp 3553 2026
imp 121 3554
spec 198 5 698
spec 3555 1 3556
mp 108 3557 698
mp 191 3558 698
mp 195 3552 3559
mp 187 3560 698
mp 3543 3544 3561
intro 3562
dne 3563
intro 3564
intro 3565
gen 3566
gen 3567
mp 203 3539 3568
intro 3569
spec 181 1 698
mp 175 3571 698
= 212 112
imp 3573 89
all 3574
imp 3575 89
spec 3574 1 698
+ 211 5
= 3578 1
= 1 133
refl 135
law 3581
subst 3580 135 17 698 3582
subst 1614 17 135 3583 1622
= 3578 128
subst 2996 5 176 698 3121
+ 51 2985
+ 112 176
+ 127 6
= 1 3589
= 3589 1
+ 112 401
+ 51 5
+ 127 3593
= 3594 1
+ 51 113
+ 127 5
+ 51 3597
= 3598 401
= 128 1171
spec 15 112 698
spec 3600 1 3601
refl 3596
law 3603
subst 3599 113 2985 3602 3604
+ 127 401
+ 51 128
= 3606 3607
+ 213 8
+ 213 1
+ 5 3610
= 3609 3611
all 3612
spec 34 112 698
spec 3613 51 3614
spec 3608 1 3615
subst 3595 3596 3587 3605 3616
= 3589 128
= 6 1
+ 1 51
spec 15 1 698
spec 14 51 3621
+ 5 51
= 1 3623
= 3623 1
+ 1 0
s 3626
+ 5 0
s 3628
= 3629 176
add0 1
law 3631
refl 3627
law 3633
subst 3630 3626 1 3632 3634
addS 1 0
law 3636
subst 3625 3627 176 3635 3637
refl 3620
law 3639
subst 3624 3620 176 3638 3640
subst 3619 3620 401 3622 3641
refl 3588
law 3643
subst 3618 176 401 3642 3644
subst 3591 3592 3587 3617 3645
subst 3590 3588 3587 3646 3644
+ 51 112
+ 3648 1
+ 51 127
+ 3650 5
= 3651 1
+ 3650 1
= 3653 3607
+ 3593 1
+ 51 8
= 3655 3656
all 3657
spec 23 51 698
spec 3658 112 3659
spec 3654 1 3660
subst 3652 3596 3587 3605 3661
= 3578 13
= 211 1
+ 112 51
spec 3600 51 3601
+ 127 51
= 1 3667
= 3667 1
+ 112 0
s 3670
+ 127 0
s 3672
= 3673 176
add0 112
law 3675
refl 3671
law 3677
subst 3674 3670 112 3676 3678
addS 112 0
law 3680
subst 3669 3671 234 3679 3681
refl 3665
law 3683
subst 3668 3665 234 3682 3684
subst 3664 3665 3648 3666 3685
refl 373
law 3687
subst 3663 234 3648 3686 3688
subst 3579 3649 3587 3662 3689
subst 3579 3587 3588 3647 3690
subst 3585 176 5 3586 3691
subst 3579 135 17 3584 3692
mp 3545 3577 3693
intro 3694
mp 3576 698 3695
intro 3696
gen 3697
mp 179 3572 3698
intro 3699
dne 3700
mp 3548 698 3701
intro 3702
= 112 113
subst 1399 1 0 698 1403
= 1 3670
+ 17 0
add0 17
law 3708
refl 3707
law 3710
subst 3706 3707 17 3709 3711
subst 3704 0 1 3705 3712
subst 2700 25 5 698 3713
mp 37 698 3714
intro 3715
dne 3716
mp 3548 698 3717
intro 3718
mp 175 3703 3719
intro 3720
dne 3721
mp 3548 698 3722
intro 3723
gen 3724
mp 107 698 3725
intro 3726
dne 3727
intro 3728
intro 3729
gen 3730
gen 3731
mp 199 3570 3732
intro 3733
imp 195 89
= 8 159
imp 3736 89
all 3737
imp 3738 89
imp 3735 3739
all 3740
imp 189 3741
all 3742
imp 97 89
= 8 0
imp 3745 89
all 3746
imp 3747 89
imp 3744 3748
all 3749
ind 189
mp 97 698 2669
intro 3752
dne 3753
intro 3754
gen 3755
mp 3750 3751 3756
= 25 234
imp 3758 89
all 3759
imp 3760 89
= 8 211
imp 3762 89
all 3763
imp 3764 89
spec 166 1 698
spec 165 17 3766
= 128 5
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
= 8 127
imp 3773 89
all 3774
imp 3775 89
imp 3772 3776
spec 3777 1 698
= 212 6
imp 3779 89
all 3780
imp 3781 89
imp 3771 3782
spec 166 17 698
spec 3783 1 3784
mp 121 3785 698
subst 2036 176 5 3586 3786
mp 3548 698 3787
intro 3788
mp 3521 3778 3789
mp 3000 3767 3790
subst 3765 176 5 3586 3791
mp 3761 698 3792
intro 3793
gen 3794
mp 179 3572 3795
intro 3796
dne 3797
mp 3739 698 3798
intro 3799
= 8 234
imp 3801 89
all 3802
imp 3803 89
spec 97 6 698
subst 3804 0 1 3705 3805
mp 3739 698 3806
intro 3807
mp 175 3800 3808
intro 3809
dne 3810
intro 3811
gen 3812
intro 3813
gen 3814
mp 3743 3757 3815
mp 190 3734 3816
intro 3817
= 176 0
imp 3819 89
= 6 176
imp 3821 89
all 3822
imp 3823 89
imp 3820 3824
imp 181 3825
all 3826
= 0 0
imp 3828 89
= 0 176
imp 3830 89
all 3831
imp 3832 89
imp 3829 3833
ind 181
refl 0
law 3836
mp 3828 698 3837
intro 3838
dne 3839
intro 3840
mp 3834 3835 3841
= 176 176
spec 3822 1 698
refl 176
law 3845
mp 3843 3844 3846
intro 3847
intro 3848
intro 3849
gen 3850
mp 3827 3842 3851
mp 182 3818 3852
intro 3853
nz 1
law 3855
+ 5 176
= 3857 3628
+ 1 6
= 3859 3626
= 6 0
imp 3860 3861
+ 1 159
= 3863 13
= 159 5
imp 3864 3865
all 3866
spec 46 176 698
spec 3867 0 3868
spec 3862 5 3869
+ 17 6
= 3871 1
+ 159 5
= 3873 1
= 1 3707
add0 5
law 3876
refl 3628
law 3878
subst 3875 3628 5 3877 3879
subst 3874 5 3628 3880 698
+ 51 13
= 1 3873
+ 51 17
+ 3884 5
= 3885 1
+ 51 18
= 3887 401
= 25 42
spec 15 5 698
spec 3889 1 3890
refl 3656
law 3892
subst 3888 8 13 3891 3893
+ 3884 1
+ 51 25
= 3895 3896
spec 3658 5 3659
spec 3897 1 3898
subst 3886 3656 3882 3894 3899
= 3873 13
spec 3889 51 3890
+ 17 51
= 1 3903
= 3903 1
s 3707
= 3906 176
refl 3629
law 3908
subst 3907 3628 5 3877 3909
addS 5 0
law 3911
subst 3905 3629 6 3910 3912
refl 3623
law 3914
subst 3904 3623 6 3913 3915
subst 2545 3623 3593 3902 3916
refl 7
law 3918
subst 3901 6 3593 3917 3919
subst 3874 3655 3882 3900 3920
subst 3883 7 3882 3921 3919
+ 5 401
+ 17 3593
= 3924 1
+ 17 401
= 3926 3896
+ 112 8
+ 5 113
= 3928 3929
all 3930
spec 34 5 698
spec 3931 51 3932
spec 3927 1 3933
subst 3925 3656 3882 3894 3934
= 3871 25
refl 3857
law 3937
subst 3936 176 401 3642 3938
subst 3872 3923 3882 3935 3939
subst 3872 3882 7 3922 3940
subst 3872 7 3628 3881 3941
mp 3858 3870 3942
mp 3819 3856 3943
mp 89 698 3944
intro 3945
gen 3946
mp 170 698 3947
intro 3948
dne 3949
intro 3950
gen 3951
mp 173 3854 3952
intro 3953
= 373 159
imp 3955 89
all 3956
imp 3957 89
spec 3956 1 698
+ 234 5
= 3960 176
= 1 135
refl 25
law 3963
subst 3962 25 5 698 3964
subst 2996 5 25 3965 3121
= 3960 1
+ 51 42
s 25
s 135
= 1 3970
= 3970 1
+ 42 51
+ 5 112
+ 3974 51
= 3975 1
+ 1 3884
= 3923 3656
spec 34 1 698
spec 33 51 3979
spec 3978 17 3980
+ 1 3903
+ 5 3665
= 3983 8
= 113 2985
spec 15 17 698
spec 3985 51 3986
refl 3982
law 3988
subst 3984 3903 3884 3987 3989
+ 3974 1
= 3991 3929
spec 23 1 698
spec 22 17 3993
spec 3992 51 3994
subst 3976 3982 3977 3990 3995
subst 3976 3977 3968 3981 3996
s 42
= 1 3975
+ 42 0
s 4000
+ 3974 0
s 4002
= 4003 176
add0 42
law 4005
refl 4001
law 4007
subst 4004 4000 42 4006 4008
addS 42 0
law 4010
subst 3976 4001 3998 4009 4011
refl 3973
law 4013
subst 3999 3973 3998 4012 4014
= 3970 176
spec 3985 1 3986
refl 3969
law 4018
subst 4016 25 42 4017 4019
subst 3972 3998 3973 4015 4020
subst 3972 3973 3968 3997 4021
subst 3971 3969 3968 4022 4019
+ 3648 5
= 4024 1
+ 51 135
= 4026 401
refl 3896
law 4028
subst 4027 25 42 4017 4029
= 3649 3596
spec 3658 17 3659
spec 4031 1 4032
subst 4025 3896 3968 4030 4033
= 3960 13
= 234 1
= 1 3665
= 3665 1
= 3671 176
refl 3906
law 4040
subst 4039 3707 17 3709 4041
addS 17 0
law 4043
subst 4038 3906 159 4042 4044
refl 3903
law 4046
subst 4037 3903 159 4045 4047
subst 4036 3903 3884 3987 4048
refl 160
law 4050
subst 4035 159 3884 4049 4051
subst 3967 3895 3968 4034 4052
subst 3967 3968 3969 4023 4053
subst 3961 25 5 3966 4054
mp 161 3959 4055
intro 4056
mp 3958 698 4057
intro 4058
gen 4059
mp 107 698 4060
intro 4061
dne 4062
intro 4063
gen 4064
gen 4065
mp 167 3954 4066
intro 4067
* 213 112
+ 4069 1
= 4070 146
imp 4071 89
all 4072
imp 4073 89
* 430 127
+ 4075 1
= 4076 4069
imp 4077 89
all 4078
imp 4079 89
* 5 112
* 127 1
+ 4081 4082
+ 4069 4083
= 4084 146
spec 4078 4083 698
* 17 127
+ 4087 64
+ 4075 4088
* 1 112
= 4089 4090
+ 213 5
+ 430 17
= 1 4093
refl 4092
law 4095
subst 4094 4092 127 698 4096
subst 982 127 4092 4097 1196
* 4093 5
+ 4087 4099
+ 4075 4100
* 4093 1
= 4101 4102
= 1 3597
refl 113
law 4105
subst 4104 113 17 698 4106
subst 1614 17 113 4107 1622
= 4101 1
* 112 213
+ 4081 4110
+ 888 4111
+ 64 4112
* 4092 113
* 4093 3597
= 1 4115
= 4115 1
+ 5 213
* 4118 2985
+ 17 430
+ 5 127
* 4120 4121
= 4122 1
+ 64 4081
+ 888 4110
+ 4124 4125
* 5 17
+ 4127 4087
* 5 430
* 127 430
+ 4129 4130
+ 4128 4131
= 4132 1
+ 4081 4125
+ 64 4134
+ 4087 4131
+ 4127 4136
+ 4127 1
= 4137 4138
+ 4129 1
+ 4087 4140
+ 4087 1
+ 4129 4142
= 4141 4143
+ 4110 8
+ 4110 1
+ 5 4146
= 4145 4147
all 4148
spec 34 4081 698
spec 4149 888 4150
spec 4144 4110 4151
refl 4135
law 4153
subst 4139 4134 4112 4152 4154
+ 4128 1
+ 4127 4142
= 4156 4157
* 17 112
+ 4159 5
+ 4160 1
+ 4159 8
= 4161 4162
all 4163
spec 23 64 698
spec 4164 4081 4165
spec 4158 4125 4166
subst 4133 4135 4113 4155 4167
* 5 2985
* 213 2985
+ 4169 4170
* 17 4121
* 430 4121
+ 4172 4173
= 4174 1
+ 4124 4170
+ 4128 4173
= 4177 4156
= 4173 1
* 213 1
+ 4180 4069
* 430 5
+ 4182 4075
= 4183 1
+ 888 4069
+ 4129 4075
= 4186 4140
* 430 1
* 1 430
= 4188 4189
spec 66 213 698
spec 4190 112 4191
refl 4185
law 4193
subst 4187 4069 4110 4192 4194
+ 1 4075
= 4183 4196
spec 4190 1 4191
refl 4181
law 4199
subst 4197 4180 888 4198 4200
subst 4184 4185 4125 4195 4201
* 430 8
+ 4182 4188
= 4203 4204
* 467 8
* 467 5
* 467 1
+ 4207 4208
= 4206 4209
all 4210
spec 74 213 698
spec 4211 1 4212
spec 4205 112 4213
subst 4179 4181 4125 4202 4214
refl 4176
law 4216
subst 4178 4170 4125 4215 4217
+ 1 4173
= 4174 4219
= 4172 1
+ 59 4081
+ 69 4087
+ 1 4087
= 4223 4224
* 1 17
= 70 4226
spec 66 5 698
spec 4227 1 4228
refl 4222
law 4230
subst 4225 59 64 4229 4231
* 112 8
* 112 1
+ 148 4234
= 4233 4235
all 4236
spec 74 5 698
spec 4237 1 4238
spec 72 112 4239
subst 4221 4222 4124 4232 4240
refl 4171
law 4242
subst 4220 4169 4124 4241 4243
subst 4175 4176 4126 4218 4244
* 4120 1
+ 70 4188
= 4246 4247
* 135 1
+ 4234 59
= 4249 4250
all 4251
spec 80 5 698
spec 4252 213 4253
spec 4248 2985 4254
subst 4123 4171 4126 4245 4255
subst 4123 4126 4113 4168 4256
* 4118 113
* 4120 3597
= 4259 4246
refl 4258
law 4261
subst 4260 113 2985 3602 4262
* 1 3597
= 4115 4264
+ 1 430
= 681 4266
spec 15 213 698
spec 4267 5 4268
refl 4114
law 4270
subst 4265 4092 4118 4269 4271
subst 4117 4258 4119 4263 4272
subst 4117 4119 4113 4257 4273
subst 4116 4114 4113 4274 4271
+ 888 4081
+ 64 4276
+ 4110 4277
+ 4129 4087
+ 4127 4279
+ 4130 4280
= 4281 1
+ 4110 4276
+ 64 4283
+ 4130 4279
+ 4127 4285
= 4286 4138
= 4285 1
+ 4110 4081
+ 888 4289
+ 4130 4087
+ 4129 4291
= 4292 4140
+ 4130 1
+ 1 4130
= 4294 4295
spec 15 4110 698
spec 4296 4081 4297
refl 4290
law 4299
subst 4293 4289 4111 4298 4300
+ 4130 4140
+ 4129 4294
= 4302 4303
* 213 467
+ 4305 8
+ 4305 1
+ 5 4307
= 4306 4308
all 4309
spec 34 4110 698
spec 4310 888 4311
spec 4304 4081 4312
subst 4288 4290 4112 4301 4313
refl 4284
law 4315
subst 4287 4283 4112 4314 4316
+ 4130 4138
+ 4127 4294
= 4318 4319
spec 4310 64 4311
spec 4320 4276 4321
subst 4282 4284 4113 4317 4322
* 4092 1
+ 4081 4324
+ 4110 4325
+ 4130 4100
= 4327 4294
= 4100 1
+ 64 888
+ 4081 4330
+ 4127 4129
+ 4087 4332
= 4333 1
+ 4081 888
+ 64 4335
+ 4087 4129
+ 4127 4337
= 4338 4138
= 4142 4224
spec 15 4081 698
spec 4340 888 4341
refl 4336
law 4343
subst 4339 4335 4276 4342 4344
+ 4087 4138
= 4346 4157
spec 4149 64 4150
spec 4347 888 4348
subst 4334 4336 4277 4345 4349
= 4100 4142
= 4099 1
* 4118 1
* 4120 5
= 4354 1
+ 59 4180
+ 69 4182
= 4357 1
+ 64 4180
+ 4127 4182
= 4360 4138
refl 4359
law 4362
subst 4361 4180 888 4198 4363
+ 1 4182
= 4357 4365
refl 4356
law 4367
subst 4366 59 64 4229 4368
subst 4358 4359 4330 4364 4369
spec 4248 1 4254
subst 4355 4356 4330 4370 4371
= 4099 64
refl 4324
law 4374
subst 4373 4092 4118 4269 4375
subst 4352 4353 4330 4372 4376
refl 4325
law 4378
subst 4351 4324 4330 4377 4379
subst 4329 4331 4277 4350 4380
refl 4326
law 4382
subst 4328 4325 4277 4381 4383
+ 1 4100
= 4101 4385
+ 4069 4325
refl 4387
law 4388
subst 4386 4069 4110 4192 4389
subst 4109 4326 4278 4384 4390
subst 4109 4278 4113 4323 4391
subst 4109 4113 4114 4275 4392
subst 4103 113 17 4108 4393
subst 4091 4092 127 4098 4394
mp 4085 4086 4395
intro 4396
mp 4080 698 4397
intro 4398
gen 4399
mp 116 698 4400
intro 4401
dne 4402
mp 4074 698 4403
intro 4404
gen 4405
mp 131 698 4406
intro 4407
dne 4408
intro 4409
intro 4410
gen 4411
gen 4412
gen 4413
gen 4414
mp 158 4068 4415
intro 4416
+ 705 1
= 4418 133
imp 4419 89
all 4420
imp 4421 89
+ 430 127
+ 4423 1
= 4424 705
imp 4425 89
all 4426
imp 4427 89
+ 705 8
= 4429 133
spec 4426 8 698
+ 4423 18
= 4432 2985
+ 4093 1
= 4432 4434
= 4432 1
+ 112 213
+ 5 4437
+ 1 4438
+ 4092 113
+ 4093 3597
= 1 4441
= 4441 1
+ 4118 2985
+ 4120 4121
= 4445 1
+ 1 4437
+ 5 4447
spec 3931 1 3932
spec 32 4437 4449
+ 213 2985
+ 5 4451
+ 430 4121
+ 17 4453
= 4454 25
= 4453 1
+ 1 705
+ 5 4423
= 4458 8
spec 4267 112 4268
refl 4457
law 4461
subst 4459 705 4437 4460 4462
+ 430 8
+ 5 681
= 4464 4465
+ 467 8
+ 5 2009
= 4467 4468
all 4469
spec 34 213 698
spec 4470 1 4471
spec 4466 112 4472
subst 4456 4457 4447 4463 4473
refl 4452
law 4475
subst 4455 4451 4447 4474 4476
+ 4120 1
+ 17 681
= 4478 4479
+ 135 1
= 4481 3928
all 4482
spec 23 5 698
spec 4483 213 4484
spec 4480 2985 4485
subst 4446 4452 4448 4477 4486
subst 4446 4448 4439 4450 4487
+ 4118 113
+ 4120 3597
= 4490 4478
refl 4489
law 4492
subst 4491 113 2985 3602 4493
+ 1 3597
= 4441 4495
refl 4440
law 4497
subst 4496 4092 4118 4269 4498
subst 4443 4489 4444 4494 4499
subst 4443 4444 4439 4488 4500
subst 4442 4440 4439 4501 4498
+ 4437 13
+ 127 430
+ 5 17
+ 4504 4505
= 4506 1
+ 1 4118
+ 112 4508
+ 5 4120
+ 127 4510
= 4511 1
+ 112 4118
+ 1 4513
+ 127 4120
+ 5 4515
= 4516 8
+ 127 25
+ 17 128
= 4518 4519
spec 3613 5 3614
spec 4520 213 4521
refl 4514
law 4523
subst 4517 4513 4438 4522 4524
+ 127 8
+ 5 128
= 4526 4527
spec 3613 1 3614
spec 4528 4118 4529
subst 4512 4514 4439 4525 4530
+ 213 13
+ 112 4532
+ 430 4505
+ 127 4534
= 4535 128
= 4534 1
+ 1 4092
+ 5 4093
= 4539 8
refl 4538
law 4541
subst 4540 4092 4118 4269 4542
spec 4466 5 4472
subst 4537 4538 4508 4543 4544
refl 4533
law 4546
subst 4536 4532 4508 4545 4547
+ 4504 1
+ 127 681
= 4549 4550
+ 4092 1
= 4552 3609
all 4553
spec 23 112 698
spec 4554 213 4555
spec 4551 13 4556
subst 4507 4533 4509 4548 4557
subst 4507 4509 4439 4531 4558
+ 4437 8
+ 4504 18
= 4561 4549
refl 4560
law 4563
subst 4562 8 13 3891 4564
+ 1 18
= 4432 4566
refl 4429
law 4568
subst 4567 705 4437 4460 4569
subst 4436 4560 4503 4565 4570
subst 4436 4503 4439 4559 4571
subst 4436 4439 4440 4502 4572
subst 4435 113 17 4108 4573
subst 4433 4092 127 4098 4574
mp 4430 4431 4575
intro 4576
mp 4428 698 4577
intro 4578
gen 4579
mp 116 698 4580
intro 4581
dne 4582
mp 4422 698 4583
intro 4584
gen 4585
mp 131 698 4586
intro 4587
dne 4588
intro 4589
intro 4590
gen 4591
gen 4592
gen 4593
gen 4594
mp 145 4417 4595
intro 4596
= 128 17
imp 4598 89
all 4599
imp 4600 89
= 3610 112
imp 4602 89
all 4603
imp 4604 89
= 4526 17
spec 4603 8 698
+ 213 18
= 4608 1
= 4608 13
= 1 127
+ 213 17
= 1 4612
refl 3597
law 4614
subst 4613 3597 112 698 4615
refl 112
law 4617
subst 4611 112 3597 4616 4618
+ 1 4121
+ 3597 1
+ 4612 5
= 1 4622
= 4622 1
+ 4121 1
+ 17 213
+ 4626 5
= 4627 1
+ 5 1171
spec 32 127 4449
+ 17 4092
= 4631 25
= 3610 1176
spec 15 127 698
spec 4633 1 4634
refl 4527
law 4636
subst 4632 128 1171 4635 4637
+ 4626 1
+ 17 3610
= 4639 4640
spec 4483 127 4484
spec 4641 1 4642
subst 4628 4527 4629 4638 4643
subst 4628 4629 4620 4630 4644
= 4622 13
spec 4633 5 4634
refl 4621
law 4648
subst 4646 3597 4121 4647 4649
subst 4624 4625 4620 4645 4650
subst 4623 4621 4620 4651 4649
+ 127 13
+ 213 4505
= 4654 1
+ 5 4612
= 4656 8
refl 4495
law 4658
subst 4657 3597 4121 4647 4659
all 4466
spec 34 127 698
spec 4661 1 4662
spec 3612 5 4663
subst 4655 4495 4620 4660 4664
= 4608 3610
refl 4526
law 4667
subst 4666 8 13 3891 4668
subst 4609 4653 4620 4665 4669
subst 4609 4620 4621 4652 4670
subst 4610 3597 112 4619 4671
subst 4609 113 17 4108 4672
mp 4606 4607 4673
intro 4674
mp 4605 698 4675
intro 4676
gen 4677
mp 116 698 4678
intro 4679
dne 4680
mp 4601 698 4681
intro 4682
gen 4683
mp 116 698 4684
intro 4685
dne 4686
intro 4687
intro 4688
gen 4689
gen 4690
gen 4691
mp 126 4597 4692
intro 4693
= 3628 1
spec 106 0 698
= 3707 1
subst 4697 5 1 698 3877
mp 4695 4696 4698
intro 4699
intro 4700
gen 4701
gen 4702
mp 111 4694 4703
intro 4704
= 3620 176
spec 100 51 698
= 1 6
subst 4708 176 401 3642 3846
subst 3625 401 176 4709 3622
mp 4706 4707 4710
intro 4711
gen 4712
mp 103 4705 4713
intro 4714
spec 95 1 698
spec 3 1 698
mp 3 4716 4717
intro 4718
gen 4719
mp 98 4715 4720
intro 4721
= 3626 1
spec 90 0 698
mp 4723 4724 3632
intro 4725
gen 4726
mp 93 4722 4727
intro 4728
* 69 176
* 5 176
* 17 4731
= 4730 4732
imp 84 4733
all 4734
* 59 0
* 1 0
* 5 4737
= 4736 4738
ind 84
* 69 0
= 4741 1
= 0 1
* 5 0
* 17 0
= 4745 70
= 1 4744
mul0 1
law 4748
refl 4737
law 4750
subst 4747 4737 0 4749 4751
refl 4744
law 4753
subst 4746 0 4737 4752 4754
= 1 4745
mul0 5
law 4757
subst 4756 4744 0 4758 4754
subst 4743 4744 4738 4755 4759
mul0 59
law 4761
subst 4742 0 4738 4760 4762
mp 4739 4740 4763
* 713 6
= 4765 1
+ 82 69
* 713 5
+ 4768 713
= 4769 1
+ 83 69
* 112 69
+ 4772 713
= 4773 1
+ 59 5
* 17 4775
+ 69 17
* 112 4777
= 4778 4234
* 17 6
= 1 4780
mulS 5 1
law 4782
refl 4731
law 4784
subst 4781 4731 4775 4783 4785
refl 4776
law 4787
subst 4779 4775 4731 4786 4788
= 1 4778
+ 69 1
* 112 4791
+ 4772 4234
= 4792 4793
* 127 8
* 127 5
+ 4796 4082
= 4795 4797
all 4798
spec 74 17 698
spec 4799 59 4800
spec 4794 5 4801
subst 4790 4776 4771 4802 4788
subst 4774 4776 4732 4789 4803
+ 1 713
= 4769 4805
refl 4767
law 4807
subst 4806 82 83 698 4808
subst 4770 4771 4732 4804 4809
mulS 69 1
law 4811
subst 4766 4767 4732 4810 4812
intro 4813
gen 4814
mp 4735 4764 4815
gen 4816
gen 4817
mp 87 4729 4818
intro 4819
+ 112 17
* 4821 5
= 4822 1
* 1 18
* 5 4821
= 4825 1
+ 4226 64
+ 4081 4127
= 4828 1
+ 70 64
+ 148 4127
+ 148 1
= 4831 4832
spec 66 1 698
spec 65 5 4834
refl 4830
law 4836
subst 4833 64 59 4835 4837
+ 1 4127
= 4828 4839
spec 65 17 4834
refl 4827
law 4842
subst 4840 4226 70 4841 4843
subst 4829 4830 77 4838 4844
* 5 113
+ 4081 59
= 4846 4847
spec 74 1 698
spec 73 17 4849
spec 4848 5 4850
subst 4826 4827 77 4845 4851
* 4821 1
* 1 4821
= 4853 4854
spec 66 18 698
spec 4855 1 4856
subst 4823 4824 77 4852 4857
gen 4858
gen 4859
gen 4860
mp 81 4820 4861
intro 4862
* 17 3857
* 17 176
+ 69 4865
= 4864 4866
imp 72 4867
all 4868
* 5 3626
+ 59 4744
= 4870 4871
ind 72
* 17 3628
= 4874 1
= 69 1
+ 59 0
+ 69 0
= 4878 4791
refl 4877
law 4880
subst 4879 0 4744 4759 4881
= 1 4878
add0 59
law 4884
subst 4883 4877 59 4885 4881
subst 4876 4877 4871 4882 4886
= 4874 70
refl 4870
law 4889
subst 4888 3626 1 3632 4890
subst 4875 59 4871 4887 4891
mp 4872 4873 4892
* 112 3871
= 4894 1
* 17 9
s 18
* 112 4897
= 4898 1
+ 68 17
* 112 18
+ 4901 112
= 4902 1
+ 71 17
+ 713 148
+ 4905 112
= 4906 1
+ 70 17
+ 69 4908
+ 148 112
+ 713 4910
+ 713 1
= 4911 4912
* 112 6
= 1 4914
mulS 17 1
law 4916
refl 4865
law 4918
subst 4915 4865 4908 4917 4919
refl 4909
law 4921
subst 4913 4908 4865 4920 4922
+ 4905 1
+ 713 4832
= 4924 4925
+ 716 5
+ 4927 1
+ 716 8
= 4928 4929
all 4930
spec 23 69 698
spec 4931 70 4932
spec 4926 17 4933
subst 4907 4909 4866 4923 4934
= 4902 2985
refl 4900
law 4937
subst 4936 68 71 698 4938
subst 4903 4904 4866 4935 4939
mulS 17 8
law 4941
subst 4899 4900 4866 4940 4942
= 4894 4234
addS 5 1
law 4945
refl 4864
law 4947
subst 4944 3857 9 4946 4948
subst 4895 4896 4866 4943 4949
intro 4950
gen 4951
mp 4869 4893 4952
gen 4953
gen 4954
mp 75 4863 4955
intro 4956
= 4731 2312
imp 65 4958
all 4959
= 4737 48
ind 65
= 4744 1
* 0 5
= 1 4964
spec 49 1 698
refl 48
law 4967
subst 4965 48 0 4966 4968
subst 4963 0 48 4969 4749
mp 4961 4962 4970
= 4780 1
= 4777 1
+ 64 5
* 6 17
= 1 4975
spec 62 1 698
spec 61 5 4977
refl 2312
law 4979
subst 4976 2312 4974 4978 4980
= 4777 42
refl 4775
law 4983
subst 4982 59 64 698 4984
subst 4973 4974 2312 4981 4985
subst 4972 4775 2312 4986 4783
intro 4987
gen 4988
mp 4960 4971 4989
gen 4990
mp 67 4957 4991
intro 4992
* 6 176
+ 4731 176
= 4994 4995
imp 61 4996
all 4997
+ 4737 0
= 2470 4999
ind 61
= 2474 1
+ 4744 0
= 1 5003
add0 4737
law 5005
refl 4999
law 5007
subst 5004 4999 4737 5006 5008
subst 4743 4737 4999 5009 4752
subst 5002 0 4999 5010 2478
mp 5000 5001 5011
* 159 6
= 5013 1
+ 350 159
= 5015 1
+ 60 6
+ 69 5
+ 5018 159
= 5019 1
+ 60 5
s 5021
+ 5018 17
s 5023
= 5024 1
+ 4775 1
s 5026
+ 4777 5
s 5028
= 5029 1
+ 4775 176
+ 4777 6
= 5032 3859
refl 5031
law 5034
subst 5033 4775 4731 4786 5035
= 1 5032
addS 4775 1
law 5038
subst 5037 5031 5027 5039 5035
subst 5030 5031 4995 5036 5040
= 5024 176
+ 5018 1
+ 4791 5
= 5043 5044
+ 713 5
+ 5046 1
+ 4912 5
= 5047 5048
all 5049
spec 29 59 698
spec 5050 1 5051
spec 5045 5 5052
refl 5022
law 5054
subst 5042 5021 5026 5053 5055
subst 5025 5027 4995 5041 5056
addS 60 5
law 5058
subst 5020 5022 4995 5057 5059
= 5015 3863
subst 5061 58 60 698 2620
subst 5016 5017 4995 5060 5062
mulS 6 1
law 5064
subst 5014 2618 4995 5063 5065
intro 5066
gen 5067
mp 4998 5012 5068
gen 5069
mp 63 4993 5070
intro 5071
* 51 176
= 5073 176
imp 56 5074
all 5075
* 51 0
= 5077 0
ind 56
mul0 51
law 5080
mp 5078 5079 5081
* 51 6
= 5083 1
+ 55 51
+ 331 51
= 5086 1
+ 55 0
s 5088
+ 331 0
s 5090
= 5091 1
s 55
= 332 176
refl 5093
law 5095
subst 5094 55 1 698 5096
= 5091 176
add0 55
law 5099
refl 5089
law 5101
subst 5098 5088 55 5100 5102
subst 5092 5093 176 5097 5103
addS 55 0
law 5105
subst 5087 5089 176 5104 5106
mulS 51 1
law 5108
subst 5084 5085 176 5107 5109
intro 5110
gen 5111
mp 5076 5082 5112
mp 57 5072 5113
intro 5114
* 5 51
= 5116 1
+ 4737 1
+ 4744 5
= 5119 1
= 5119 13
refl 5118
law 5122
subst 5121 4737 0 4749 5123
subst 5120 2 1 4717 5124
mulS 1 0
law 5126
subst 5117 5118 1 5125 5127
gen 5128
mp 54 5115 5129
intro 5130
* 0 176
= 5132 0
imp 49 5133
all 5134
* 0 0
= 5136 0
ind 49
mul0 0
law 5139
mp 5137 5138 5140
* 0 6
= 5142 1
+ 48 0
+ 4964 0
= 5145 1
add0 48
law 5147
subst 5146 48 0 698 5148
mulS 0 1
law 5150
subst 5143 5144 0 5149 5151
intro 5152
gen 5153
mp 5135 5141 5154
mp 50 5131 5155
intro 5156
= 113 25
imp 5158 1610
= 128 8
= 127 5
imp 5160 5161
all 5162
spec 40 17 698
spec 5163 5 5164
spec 5159 1 5165
= 135 1
= 3974 1
spec 14 5 3621
subst 5168 13 8 5169 698
subst 5167 42 8 5170 4017
mp 36 5166 5171
intro 5172
gen 5173
gen 5174
gen 5175
mp 47 5157 5176
intro 5177
+ 17 176
= 5179 3857
imp 5180 37
imp 38 5181
all 5182
= 3628 3626
imp 5184 104
ind 38
subst 4697 3626 1 3632 698
subst 1398 3628 1 5187 3880
intro 5188
mp 5185 5186 5189
= 3969 9
inj 25 8
law 5192
+ 112 6
= 5194 1
subst 5195 3857 9 4946 698
= 1 5194
addS 17 1
law 5198
refl 5179
law 5200
subst 5197 5179 3969 5199 5201
subst 3972 5179 9 5196 5202
mp 5191 5193 5203
mp 36 698 5204
intro 5205
intro 5206
gen 5207
mp 5183 5190 5208
gen 5209
gen 5210
mp 41 5178 5211
intro 5212
+ 112 18
= 5214 1
+ 4821 5
= 5216 1
+ 4505 1
+ 17 112
+ 5219 1
+ 17 113
= 5220 5221
spec 4483 17 4484
spec 5222 1 5223
= 5216 13
spec 3985 5 3986
refl 19
law 5227
subst 5225 18 4505 5226 5228
subst 5217 5218 31 5224 5229
= 1 5216
+ 4821 1
+ 112 25
= 5232 5233
= 4621 4526
all 5235
spec 23 17 698
spec 5236 5 5237
spec 5234 1 5238
subst 5231 19 20 5239 5228
subst 5215 19 31 5230 5240
gen 5241
gen 5242
gen 5243
mp 35 5213 5244
intro 5245
+ 17 13
+ 135 17
= 1 5248
spec 5236 1 5237
spec 4482 5 5250
refl 26
law 5252
subst 5249 26 5247 5251 5253
= 5214 113
refl 20
law 5256
subst 5255 8 13 3891 5257
subst 5215 5247 26 5254 5258
subst 5217 20 26 5259 5239
gen 5260
gen 5261
gen 5262
mp 30 5246 5263
intro 5264
+ 18 176
+ 17 3857
= 5266 5267
imp 21 5268
all 5269
+ 8 0
+ 5 3626
= 5271 5272
ind 21
+ 18 0
= 5275 1
= 18 25
= 1 3628
refl 3626
law 5279
subst 5278 3626 1 3632 5280
refl 8
law 5282
subst 5277 1 3626 5281 5283
add0 8
law 5285
subst 5276 8 5272 5284 5286
mp 5273 5274 5287
+ 4821 6
= 5289 1
s 19
s 5216
= 5292 1
s 20
s 5214
= 5295 1
+ 17 9
+ 112 4897
= 5298 113
= 1 3871
subst 5300 3857 9 4946 3938
refl 5297
law 5302
subst 5299 9 3857 5301 5303
= 1 5298
addS 17 8
law 5306
subst 5305 5297 5294 5307 5303
subst 5296 5297 5267 5304 5308
= 5292 176
refl 5291
law 5311
subst 5310 19 20 698 5312
subst 5293 5294 5267 5309 5313
addS 18 1
law 5315
subst 5290 5291 5267 5314 5316
intro 5317
gen 5318
mp 5270 5288 5319
gen 5320
gen 5321
mp 24 5265 5322
intro 5323
+ 176 5
= 3857 5325
imp 14 5326
all 5327
= 3626 2
ind 14
+ 0 5
= 1 5331
refl 2
law 5333
subst 5332 2 1 4717 5334
subst 4695 1 2 5335 3632
mp 5329 5330 5336
= 4897 1
s 13
+ 6 17
= 1 5340
spec 11 1 698
spec 10 5 5342
refl 5325
law 5344
subst 5341 5325 5339 5343 5345
= 4897 176
refl 9
law 5348
subst 5347 8 13 698 5349
subst 5338 5339 5325 5346 5350
subst 3872 9 5325 5351 4946
intro 5352
gen 5353
mp 5328 5337 5354
gen 5355
mp 16 5324 5356
intro 5357
+ 6 176
s 3857
= 5359 5360
imp 10 5361
all 5362
+ 176 0
= 5364 3627
ind 10
+ 6 0
= 5367 1
subst 3821 1 3626 5281 3846
add0 176
law 5370
subst 5368 176 3627 5369 5371
mp 5365 5366 5372
+ 159 6
= 5374 1
s 7
s 3873
= 5377 1
s 9
s 4897
= 5380 176
refl 5379
law 5382
subst 5381 9 3857 5301 5383
= 5377 176
refl 5376
law 5386
subst 5385 7 9 698 5387
subst 5378 5379 5360 5384 5388
addS 6 1
law 5390
subst 5375 5376 5360 5389 5391
intro 5392
gen 5393
mp 5363 5373 5394
gen 5395
mp 12 5358 5396
intro 5397
+ 0 176
= 5399 176
imp 3 5400
all 5401
+ 0 0
= 5403 0
ind 3
add0 0
law 5406
mp 5404 5405 5407
+ 0 6
= 5409 1
s 2
s 5331
= 5412 176
refl 5411
law 5414
subst 5413 2 1 698 5415
addS 0 1
law 5417
subst 5410 5411 176 5416 5418
intro 5419
gen 5420
mp 5402 5408 5421
mp 4 5398 5422"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 5 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n0) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n2) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((n1 + n3) = n0) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n6) * n2) = n4))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ n0) + n7) = n1)) → (n2 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n0)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n0) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n2) = n8))))))))))) → (((n1 + n3) = n0) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) → (((n5 * n6) * n2) = n4))))))))))))) :=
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
