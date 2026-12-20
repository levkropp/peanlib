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
s 1
+ 227 2
= 228 166
imp 229 6
all 230
imp 231 6
= 2 11
imp 232 233
= 167 1
imp 235 6
all 236
imp 237 6
+ 168 4
s 21
= 239 240
s 44
= 43 242
imp 243 6
all 244
imp 245 6
imp 246 85
all 247
all 248
s 93
* 250 10
s 251
= 91 252
imp 253 6
all 254
imp 255 6
* 2 252
+ 257 89
= 32 258
imp 259 6
all 260
imp 261 6
imp 262 6
imp 256 263
imp 264 6
imp 265 6
imp 249 266
imp 267 6
imp 268 6
imp 41 269
imp 270 6
imp 271 6
all 272
imp 273 6
imp 274 6
all 275
imp 276 6
s 121
= 43 278
imp 279 6
all 280
imp 281 6
imp 282 85
all 283
all 284
s 130
* 286 10
s 287
= 3 288
imp 289 6
all 290
imp 291 6
* 2 288
+ 293 0
= 32 294
imp 295 6
all 296
imp 297 6
imp 298 6
imp 292 299
imp 300 6
imp 301 6
imp 285 302
imp 303 6
imp 304 6
imp 41 305
imp 306 6
imp 307 6
all 308
imp 309 6
imp 310 6
all 311
imp 312 6
* 196 0
= 314 32
imp 315 6
imp 195 316
imp 317 6
imp 318 6
imp 313 319
imp 320 6
imp 321 6
imp 277 322
imp 323 6
imp 324 6
imp 241 325
imp 326 6
imp 327 6
all 328
imp 329 6
imp 330 6
all 331
imp 332 6
imp 333 6
all 334
imp 335 6
imp 336 6
all 337
imp 338 6
imp 238 339
imp 340 6
imp 234 341
imp 342 6
* 166 10
* 2 42
= 344 345
imp 343 346
imp 226 347
all 348
all 349
all 350
all 351"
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
imp 1305 89
* 380 5
* 1 168
= 1307 1308
hyp
= 113 127
imp 1311 89
all 1312
= 1046 5
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
= 8 446
imp 1319 89
all 1320
imp 1321 89
imp 1318 1322
spec 240 112 1310
spec 1323 17 1324
mp 1306 1325 1310
* 636 17
* 5 380
= 1327 1328
= 740 1224
imp 1330 89
all 1331
imp 1332 89
+ 1229 112
= 17 1334
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
imp 1333 1339
imp 1340 89
imp 1341 89
imp 1221 1342
imp 1343 89
imp 1344 89
imp 258 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
spec 892 127 1310
* 638 112
* 17 636
= 1357 1358
* 848 127
* 112 638
= 1360 1361
imp 1146 89
all 1363
spec 892 17 1310
* 1022 446
* 127 848
= 1366 1367
= 69 193
imp 1369 89
all 1370
= 59 0
imp 1372 89
spec 198 59 1310
= 0 59
= 0 1
imp 1376 89
imp 326 1377
spec 189 0 1310
spec 1378 59 1379
= 313 148
imp 1381 89
all 1382
imp 1383 89
imp 326 1384
imp 571 1385
spec 333 5 1310
spec 1386 1 1387
= 637 1189
imp 1389 89
all 1390
imp 1391 89
+ 1194 127
= 17 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1392 1398
imp 1399 89
imp 1400 89
imp 1186 1401
imp 1402 89
imp 1403 89
imp 258 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
= 169 1084
imp 1413 89
all 1414
imp 1415 89
imp 1416 297
all 1417
all 1418
s 1036
* 1420 5
s 1421
= 740 1422
imp 1423 89
all 1424
imp 1425 89
* 1 1422
+ 1427 112
= 17 1428
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1426 1433
imp 1434 89
imp 1435 89
imp 1419 1436
imp 1437 89
imp 1438 89
imp 258 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1447 326
spec 991 590 1310
spec 1448 5 1449
mp 1412 1450 1310
mp 322 1388 1451
= 169 798
imp 1453 89
all 1454
imp 1455 89
imp 1456 297
all 1457
all 1458
* 1022 5
s 1460
= 740 1461
imp 1462 89
all 1463
imp 1464 89
* 1 1461
+ 1466 112
= 17 1467
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
imp 1465 1472
imp 1473 89
imp 1474 89
imp 1459 1475
imp 1476 89
imp 1477 89
imp 258 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1486 326
spec 991 112 1310
spec 1487 1 1488
mp 1146 1489 1310
mp 326 1452 1490
mp 330 1380 1491
= 1 69
refl 59
law 1494
subst 1493 59 0 1310 1495
mp 1375 1492 1496
intro 1497
mp 1373 1374 1498
* 1222 590
* 446 1022
= 1500 1501
* 1500 193
* 1501 193
= 1503 1504
* 1187 597
* 1506 193
* 590 1222
* 1508 193
= 1507 1509
= 1506 1508
imp 1510 1511
* 1420 765
* 1513 193
= 1514 221
= 1513 5
imp 1515 1516
all 1517
spec 229 1500 1310
spec 1518 1501 1519
spec 1512 1 1520
* 1506 1
* 1508 1
= 1522 1523
* 1506 430
= 1525 1
* 69 590
* 1222 1527
* 1501 69
* 430 597
* 1187 1530
= 1531 1
* 1222 112
* 1187 127
= 1534 1
* 1022 17
* 1536 5
* 1537 446
* 1533 17
* 1539 590
= 1540 1
* 17 446
* 5 1542
* 446 597
* 17 1544
* 5 1545
+ 1543 1546
* 1508 430
= 1 1548
= 1548 1
+ 446 1544
* 5 17
* 1551 1552
* 590 765
+ 590 1554
* 17 112
* 1555 1556
= 1557 1
* 446 1552
* 1544 1552
+ 1559 1560
* 590 1556
* 1554 1556
+ 1562 1563
= 1564 1
+ 1543 1560
* 112 590
* 17 1567
+ 1568 1563
+ 1568 1
= 1569 1570
= 1563 1
* 17 597
* 5 1573
* 446 1574
* 112 765
* 17 1576
* 590 1577
= 1578 1
* 446 1573
* 5 1580
* 590 1576
* 17 1582
= 1583 70
= 1582 1
* 1542 597
* 1567 1
* 590 1
* 112 1588
= 1587 1589
* 127 5
* 1591 1
* 127 59
= 1592 1593
all 1594
spec 86 17 1310
spec 1595 446 1596
spec 1590 597 1597
* 446 17
* 1599 597
* 590 112
* 1601 765
* 1 765
= 1602 1603
* 1 590
= 1588 1605
spec 66 446 1310
spec 1606 17 1607
refl 1600
law 1609
subst 1604 1599 1542 1608 1610
= 1 1602
* 1601 1
* 590 335
= 1613 1614
* 597 5
* 1616 1
* 597 59
= 1617 1618
all 1619
spec 86 446 1310
spec 1620 17 1621
spec 1615 597 1622
subst 1612 1600 1580 1623 1610
subst 1585 1600 1586 1611 1624
subst 1585 1586 1545 1598 1625
refl 1581
law 1627
subst 1584 1580 1545 1626 1628
* 5 446
* 1630 1573
* 17 590
* 1632 1
* 17 1588
= 1633 1634
* 148 1
* 112 59
= 1636 1637
all 1638
spec 86 5 1310
spec 1639 446 1640
spec 1635 1573 1641
* 446 5
* 1643 1573
* 590 17
* 1645 1576
* 1 1576
= 1646 1647
spec 1606 5 1607
refl 1644
law 1650
subst 1648 1643 1630 1649 1651
= 1 1646
* 1645 1
* 590 70
= 1654 1655
spec 1620 5 1621
spec 1656 1573 1657
subst 1653 1644 1575 1658 1651
subst 1579 1644 1631 1652 1659
subst 1579 1631 1581 1642 1660
subst 1579 1581 1546 1629 1661
* 597 1552
* 446 1663
* 765 1556
* 590 1665
= 1666 1588
= 1665 1
* 597 17
* 5 1669
* 765 112
* 17 1671
= 1672 70
* 765 1
= 1674 1603
spec 66 597 1310
spec 1675 17 1676
refl 1670
law 1678
subst 1673 1669 1573 1677 1679
* 5 597
* 1681 17
* 17 765
* 1683 1
* 17 1674
= 1684 1685
spec 1639 597 1640
spec 1686 17 1687
* 1616 17
* 765 17
* 1690 112
* 1 112
= 1691 1692
spec 1675 5 1676
refl 1689
law 1695
subst 1693 1616 1681 1694 1696
= 1 1691
* 1690 1
* 765 70
= 1699 1700
* 798 5
* 1702 1
* 798 59
= 1703 1704
all 1705
spec 86 597 1310
spec 1706 5 1707
spec 1701 17 1708
subst 1698 1689 1663 1709 1696
subst 1668 1689 1682 1697 1710
subst 1668 1682 1670 1688 1711
subst 1668 1670 1574 1680 1712
refl 1664
law 1714
subst 1667 1663 1574 1713 1715
* 1554 1
* 590 1674
= 1717 1718
spec 1620 597 1621
spec 1719 1552 1720
subst 1572 1664 1575 1716 1721
subst 1572 1575 1546 1662 1722
refl 1566
law 1724
subst 1571 1560 1546 1723 1725
+ 1 1563
= 1564 1727
= 1562 1
* 5 1599
* 17 1601
= 1731 70
refl 1730
law 1733
subst 1732 1599 1542 1608 1734
* 1630 17
spec 1635 17 1641
* 1643 17
* 1645 112
= 1739 1692
refl 1738
law 1741
subst 1740 1643 1630 1649 1742
= 1 1739
spec 1656 17 1657
subst 1744 1738 1559 1745 1742
subst 1729 1738 1736 1743 1746
subst 1729 1736 1730 1737 1747
subst 1729 1730 1543 1735 1748
refl 1561
law 1750
subst 1728 1559 1543 1749 1751
subst 1565 1566 1547 1726 1752
* 1555 1
+ 1588 1717
= 1754 1755
+ 597 5
* 1757 1
* 597 1
+ 1759 59
= 1758 1760
all 1761
spec 80 446 1310
spec 1762 1544 1763
spec 1756 1552 1764
subst 1558 1561 1547 1753 1765
* 1551 69
* 1555 430
= 1768 1754
= 335 1692
spec 66 17 1310
spec 1770 5 1771
refl 1767
law 1773
subst 1769 69 1552 1772 1774
* 1 430
= 1548 1776
= 1508 1
+ 51 597
* 446 1779
+ 51 765
* 590 1781
= 1782 1
* 446 51
+ 1784 1544
* 590 51
+ 1786 1554
+ 1 1554
= 1787 1788
spec 53 446 1310
refl 1785
law 1791
subst 1789 1784 446 1790 1792
* 590 313
+ 1786 1588
= 1794 1795
* 597 8
+ 1616 1759
= 1797 1798
all 1799
spec 74 446 1310
spec 1800 51 1801
spec 1796 597 1802
subst 1783 1785 1551 1793 1803
= 1508 1588
= 1222 1
+ 597 51
+ 765 1
+ 1 765
= 1808 1809
spec 15 597 1310
spec 1810 51 1811
+ 765 51
= 1 1813
= 1813 1
+ 597 0
s 1816
+ 765 0
s 1818
= 1819 193
add0 597
law 1821
refl 1817
law 1823
subst 1820 1816 597 1822 1824
addS 597 0
law 1826
subst 1815 1817 1022 1825 1827
refl 1807
law 1829
subst 1814 1807 1022 1828 1830
subst 1806 1807 1779 1812 1831
refl 1501
law 1833
subst 1805 1022 1779 1832 1834
subst 1778 1780 1551 1804 1835
refl 1529
law 1837
subst 1777 1501 1551 1836 1838
subst 1550 1767 1553 1775 1839
subst 1550 1553 1547 1766 1840
subst 1549 1529 1547 1841 1838
+ 1552 1574
* 1843 446
+ 1556 1577
* 1845 590
= 1846 1
* 1552 446
* 1574 446
+ 1848 1849
* 1556 590
* 1577 590
+ 1851 1852
= 1853 1
+ 1543 1849
+ 1568 1852
= 1856 1570
= 1852 1
* 1573 446
* 5 1859
* 1576 590
* 17 1861
= 1862 70
= 1861 1
* 597 446
* 17 1865
* 765 590
* 112 1867
= 1868 335
spec 1675 446 1676
refl 1866
law 1871
subst 1869 1865 1544 1870 1872
* 1576 1
* 112 1674
= 1874 1875
spec 1595 597 1596
spec 1876 446 1877
subst 1864 1866 1545 1873 1878
refl 1860
law 1880
subst 1863 1859 1545 1879 1881
* 1577 1
* 17 1874
= 1883 1884
spec 1639 1573 1640
spec 1885 446 1886
subst 1858 1860 1546 1882 1887
refl 1855
law 1889
subst 1857 1849 1546 1888 1890
+ 1 1852
= 1853 1892
* 1556 1
* 17 335
= 1894 1895
spec 1639 17 1640
spec 1896 446 1897
refl 1850
law 1899
subst 1893 1848 1543 1898 1900
subst 1854 1855 1547 1891 1901
* 1845 1
+ 1894 1883
= 1903 1904
* 112 127
+ 1906 5
* 1907 1
* 1906 1
+ 1909 59
= 1908 1910
all 1911
spec 80 1552 1310
spec 1912 1574 1913
spec 1905 446 1914
subst 1847 1850 1547 1902 1915
= 1540 1605
= 1539 1
+ 17 1573
* 1919 5
+ 112 1576
* 1921 17
= 1922 1
* 1573 5
+ 69 1924
* 1576 17
+ 430 1926
= 1927 1
+ 1552 1924
+ 1556 1926
+ 1556 1
= 1930 1931
= 1926 1
* 17 1681
* 112 1683
= 1935 1
* 1552 597
spec 1896 597 1897
* 69 597
* 430 765
= 1940 1603
refl 1939
law 1942
subst 1941 69 1552 1772 1943
= 1 1940
* 430 1
* 112 70
= 1946 1947
spec 1595 5 1596
spec 1948 597 1949
subst 1945 1939 1934 1950 1943
subst 1936 1939 1937 1944 1951
subst 1936 1937 1574 1938 1952
* 17 1616
* 112 1690
= 1955 335
refl 1954
law 1957
subst 1956 1616 1681 1694 1958
spec 1876 5 1877
subst 1933 1954 1934 1959 1960
subst 1933 1934 1574 1953 1961
refl 1929
law 1963
subst 1932 1924 1574 1962 1964
+ 1 1926
= 1927 1966
refl 1925
law 1968
subst 1967 69 1552 1772 1969
subst 1928 1929 1843 1965 1970
* 1921 1
+ 335 1874
= 1972 1973
+ 127 5
* 1975 1
* 127 1
+ 1977 59
= 1976 1978
all 1979
spec 80 17 1310
spec 1980 1573 1981
spec 1974 5 1982
subst 1923 1925 1843 1971 1983
* 1 17
= 1539 1985
= 1533 1
* 1779 17
* 1781 112
= 1989 1
* 51 17
+ 1991 1669
* 51 112
+ 1993 1671
= 1994 1
+ 17 1669
+ 112 1671
= 1997 113
refl 1996
law 1999
subst 1998 1669 1573 1677 2000
+ 1 1671
= 1994 2002
spec 56 17 1310
refl 1992
law 2005
subst 2003 1991 17 2004 2006
subst 1995 1996 1919 2001 2007
* 1781 1
+ 55 1674
= 2009 2010
+ 51 5
* 2012 1
+ 55 59
= 2013 2014
all 2015
spec 80 51 1310
spec 2016 597 2017
spec 2011 17 2018
subst 1990 1992 1919 2008 2019
= 1533 1692
refl 1536
law 2022
subst 2021 1022 1779 1832 2023
subst 1987 1988 1919 2020 2024
refl 1537
law 2026
subst 1986 1536 1919 2025 2027
subst 1918 1920 1843 1984 2028
refl 1538
law 2030
subst 1917 1537 1843 2029 2031
subst 1541 1844 1547 1916 2032
subst 1541 1547 1529 1842 2033
= 1 1540
= 637 1461
imp 2036 89
all 2037
imp 2038 89
+ 1466 127
= 17 2040
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
imp 2039 2045
imp 2046 89
imp 2047 89
imp 1459 2048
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
= 169 1085
imp 2060 89
all 2061
imp 2062 89
imp 2063 297
all 2064
all 2065
* 1420 446
s 2067
+ 2068 1
s 1420
* 2070 5
s 2071
= 2069 2072
imp 2073 89
all 2074
imp 2075 89
* 1 2072
+ 2077 2067
= 17 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
imp 2076 2083
imp 2084 89
imp 2085 89
imp 2066 2086
imp 2087 89
imp 2088 89
imp 258 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
= 169 1048
imp 2098 89
all 2099
imp 2100 89
imp 2101 297
all 2102
all 2103
s 1179
* 2105 590
s 2106
+ 2107 1
s 2105
* 2109 5
s 2110
= 2108 2111
imp 2112 89
all 2113
imp 2114 89
* 1 2111
+ 2116 2106
= 17 2117
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 2115 2122
imp 2123 89
imp 2124 89
imp 2104 2125
imp 2126 89
imp 2127 89
imp 258 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
+ 1022 127
= 2137 1222
s 1187
+ 2139 1
= 2140 1222
imp 2141 89
all 2142
imp 2143 89
= 446 0
imp 2144 2145
+ 1222 1
= 2147 1187
imp 2148 89
all 2149
imp 2150 89
+ 2105 112
= 2152 1085
v n17
s 2154
= 169 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 297
all 2160
all 2161
s 1038
s 2163
* 2164 5
s 2165
= 1046 2166
imp 2167 89
all 2168
imp 2169 89
* 1 2166
+ 2171 446
= 17 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 2170 2177
imp 2178 89
imp 2179 89
imp 2162 2180
imp 2181 89
imp 2182 89
imp 258 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
v n16
s 2192
= 169 2193
imp 2194 89
all 2195
imp 2196 89
imp 2197 297
all 2198
all 2199
s 1076
s 2201
* 2202 5
s 2203
= 637 2204
imp 2205 89
all 2206
imp 2207 89
* 1 2204
+ 2209 127
= 17 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2208 2215
imp 2216 89
imp 2217 89
imp 2200 2218
imp 2219 89
imp 2220 89
imp 258 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
* 59 798
= 2230 17
imp 2231 89
imp 1146 2232
imp 2233 89
imp 2234 89
imp 2229 2235
imp 2236 89
imp 2237 89
imp 2191 2238
imp 2239 89
imp 2240 89
imp 2153 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2151 2255
imp 2256 89
imp 2146 2257
imp 2258 89
+ 2070 1
= 2260 1187
imp 2261 89
all 2262
imp 2263 89
= 590 0
imp 2264 2265
+ 1187 1
= 2267 1420
imp 2268 89
all 2269
imp 2270 89
+ 1085 112
= 2272 1048
v n18
s 2274
= 169 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 297
all 2280
all 2281
s 2193
* 2283 5
s 2284
= 1046 2285
imp 2286 89
all 2287
imp 2288 89
* 1 2285
+ 2290 446
= 17 2291
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
imp 2289 2296
imp 2297 89
imp 2298 89
imp 2282 2299
imp 2300 89
imp 2301 89
imp 258 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
= 637 2166
imp 2311 89
all 2312
imp 2313 89
+ 2171 127
= 17 2315
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
imp 2314 2320
imp 2321 89
imp 2322 89
imp 2162 2323
imp 2324 89
imp 2325 89
imp 258 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
* 59 1036
= 2335 17
imp 2336 89
imp 1146 2337
imp 2338 89
imp 2339 89
imp 2334 2340
imp 2341 89
imp 2342 89
imp 2310 2343
imp 2344 89
imp 2345 89
imp 2273 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2271 2360
imp 2361 89
imp 2266 2362
imp 2363 89
+ 1222 446
= 2365 1187
= 169 2201
imp 2367 89
all 2368
imp 2369 89
imp 2370 297
all 2371
all 2372
* 1085 597
s 2374
+ 2375 1
s 1085
* 2377 5
s 2378
= 2376 2379
imp 2380 89
all 2381
imp 2382 89
* 1 2379
+ 2384 2374
= 17 2385
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
imp 2383 2390
imp 2391 89
imp 2392 89
imp 2373 2393
imp 2394 89
imp 2395 89
imp 258 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
* 1533 1
* 2405 590
= 2406 1534
imp 1353 2407
imp 2136 2408
imp 2404 2409
imp 2366 2410
imp 2364 2411
+ 2109 1
= 2413 1420
imp 2414 89
all 2415
imp 2416 89
= 597 0
imp 2417 2418
+ 1420 1
= 2420 2105
imp 2421 89
all 2422
imp 2423 89
+ 1048 112
= 2425 2201
v n19
s 2427
= 169 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 297
all 2433
all 2434
s 2155
* 2436 5
s 2437
= 1046 2438
imp 2439 89
all 2440
imp 2441 89
* 1 2438
+ 2443 446
= 17 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 2442 2449
imp 2450 89
imp 2451 89
imp 2435 2452
imp 2453 89
imp 2454 89
imp 258 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
= 637 2285
imp 2464 89
all 2465
imp 2466 89
+ 2290 127
= 17 2468
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
imp 2467 2473
imp 2474 89
imp 2475 89
imp 2282 2476
imp 2477 89
imp 2478 89
imp 258 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
* 59 1179
= 2488 17
imp 2489 89
imp 1146 2490
imp 2491 89
imp 2492 89
imp 2487 2493
imp 2494 89
imp 2495 89
imp 2463 2496
imp 2497 89
imp 2498 89
imp 2426 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2424 2513
imp 2514 89
imp 2419 2515
imp 2516 89
+ 1187 590
= 2518 1420
= 169 2163
imp 2520 89
all 2521
imp 2522 89
imp 2523 297
all 2524
all 2525
* 1048 765
s 2527
+ 2528 1
s 1048
* 2530 5
s 2531
= 2529 2532
imp 2533 89
all 2534
imp 2535 89
* 1 2532
+ 2537 2527
= 17 2538
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
imp 2536 2543
imp 2544 89
imp 2545 89
imp 2526 2546
imp 2547 89
imp 2548 89
imp 258 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
= 637 2379
imp 2558 89
all 2559
imp 2560 89
+ 2384 127
= 17 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 2561 2567
imp 2568 89
imp 2569 89
imp 2373 2570
imp 2571 89
imp 2572 89
imp 258 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
= 740 1189
imp 2582 89
all 2583
imp 2584 89
+ 1194 112
= 17 2586
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2585 2591
imp 2592 89
imp 2593 89
imp 1186 2594
imp 2595 89
imp 2596 89
imp 258 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
* 59 597
= 2606 2067
imp 2605 2607
imp 2581 2608
imp 2557 2609
imp 2519 2610
imp 2517 2611
all 2612
+ 2377 1
= 2614 2105
imp 2615 89
all 2616
imp 2617 89
= 765 0
imp 2618 2619
+ 2105 1
= 2621 1085
imp 2622 89
all 2623
imp 2624 89
+ 2201 112
= 2626 2163
v n20
s 2628
= 169 2629
imp 2630 89
all 2631
imp 2632 89
imp 2633 297
all 2634
all 2635
s 2275
* 2637 5
s 2638
= 1046 2639
imp 2640 89
all 2641
imp 2642 89
* 1 2639
+ 2644 446
= 17 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
imp 2643 2650
imp 2651 89
imp 2652 89
imp 2636 2653
imp 2654 89
imp 2655 89
imp 258 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
= 637 2438
imp 2665 89
all 2666
imp 2667 89
+ 2443 127
= 17 2669
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
imp 2668 2674
imp 2675 89
imp 2676 89
imp 2435 2677
imp 2678 89
imp 2679 89
imp 258 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
* 59 1084
= 2689 17
imp 2690 89
imp 1146 2691
imp 2692 89
imp 2693 89
imp 2688 2694
imp 2695 89
imp 2696 89
imp 2664 2697
imp 2698 89
imp 2699 89
imp 2627 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2625 2714
imp 2715 89
imp 2620 2716
imp 2717 89
+ 1420 597
= 2719 2105
= 1046 2204
imp 2721 89
all 2722
imp 2723 89
+ 2209 446
= 17 2725
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 2724 2730
imp 2731 89
imp 2732 89
imp 2200 2733
imp 2734 89
imp 2735 89
imp 258 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
= 637 2532
imp 2745 89
all 2746
imp 2747 89
+ 2537 127
= 17 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
imp 2748 2754
imp 2755 89
imp 2756 89
imp 2526 2757
imp 2758 89
imp 2759 89
imp 258 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 1447 1148
imp 2768 2769
imp 2744 2770
imp 2720 2771
imp 2718 2772
all 2773
all 2774
+ 2530 1
= 2776 1085
imp 2777 89
all 2778
imp 2779 89
= 798 0
imp 2780 2781
+ 1085 1
= 2783 1048
imp 2784 89
all 2785
imp 2786 89
+ 2163 112
= 2788 2193
v n21
s 2790
= 169 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 297
all 2796
all 2797
s 2428
* 2799 5
s 2800
= 1046 2801
imp 2802 89
all 2803
imp 2804 89
* 1 2801
+ 2806 446
= 17 2807
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 2805 2812
imp 2813 89
imp 2814 89
imp 2798 2815
imp 2816 89
imp 2817 89
imp 258 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
= 637 2639
imp 2827 89
all 2828
imp 2829 89
+ 2644 127
= 17 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
imp 2830 2836
imp 2837 89
imp 2838 89
imp 2636 2839
imp 2840 89
imp 2841 89
imp 258 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
* 59 1047
= 2851 17
imp 2852 89
imp 1146 2853
imp 2854 89
imp 2855 89
imp 2850 2856
imp 2857 89
imp 2858 89
imp 2826 2859
imp 2860 89
imp 2861 89
imp 2789 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2787 2876
imp 2877 89
imp 2782 2878
imp 2879 89
imp 1146 2231
imp 2229 2881
imp 2191 2882
imp 2153 2883
imp 2880 2884
all 2885
all 2886
all 2887
+ 2202 1
= 2889 1048
imp 2890 89
all 2891
imp 2892 89
imp 2893 1028
+ 1048 1
= 2895 2201
imp 2896 89
all 2897
imp 2898 89
+ 2193 112
= 2900 2155
v n22
s 2902
= 169 2903
imp 2904 89
all 2905
imp 2906 89
imp 2907 297
all 2908
all 2909
s 2629
* 2911 5
s 2912
= 1046 2913
imp 2914 89
all 2915
imp 2916 89
* 1 2913
+ 2918 446
= 17 2919
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
imp 2917 2924
imp 2925 89
imp 2926 89
imp 2910 2927
imp 2928 89
imp 2929 89
imp 258 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
= 637 2801
imp 2939 89
all 2940
imp 2941 89
+ 2806 127
= 17 2943
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 2942 2948
imp 2949 89
imp 2950 89
imp 2798 2951
imp 2952 89
imp 2953 89
imp 258 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 1152
imp 2963 89
imp 2964 89
imp 2938 2965
imp 2966 89
imp 2967 89
imp 2901 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2899 2982
imp 2983 89
imp 2894 2984
imp 2985 89
imp 2334 1252
imp 2310 2987
imp 2273 2988
imp 2986 2989
all 2990
all 2991
all 2992
all 2993
+ 2164 1
= 2995 590
imp 2996 89
all 2997
imp 2998 89
imp 2999 1028
= 1030 2163
imp 3001 89
all 3002
imp 3003 89
= 1035 2275
v n23
s 3006
= 169 3007
imp 3008 89
all 3009
imp 3010 89
imp 3011 297
all 3012
all 3013
s 2791
* 3015 5
s 3016
= 1046 3017
imp 3018 89
all 3019
imp 3020 89
* 1 3017
+ 3022 446
= 17 3023
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
imp 3021 3028
imp 3029 89
imp 3030 89
imp 3014 3031
imp 3032 89
imp 3033 89
imp 258 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3042 1155
imp 3043 89
imp 3044 89
imp 3005 3045
imp 3046 89
imp 3047 89
all 3048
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
imp 3004 3059
imp 3060 89
imp 3000 3061
imp 3062 89
= 1177 2201
imp 2463 1253
imp 3064 3065
imp 3063 3066
all 3067
all 3068
all 3069
all 3070
all 3071
spec 1262 1222 1310
spec 3072 1022 3073
spec 2994 446 3074
spec 2888 127 3075
spec 2775 1533 3076
spec 2613 1536 3077
spec 2412 5 3078
mp 2259 3079 1310
= 2365 1
+ 597 127
s 3082
+ 765 446
s 3084
= 3085 193
refl 3083
law 3087
subst 3086 3082 765 1310 3088
+ 127 597
+ 51 3090
= 1 3085
= 3085 1
+ 3090 51
+ 446 765
+ 3095 51
= 3096 1
+ 127 1779
+ 446 313
+ 446 1
+ 51 3100
= 3099 3101
+ 590 8
+ 5 1030
= 3103 3104
all 3105
spec 34 127 1310
spec 3106 51 3107
spec 3102 597 3108
+ 127 1807
+ 446 1813
= 3111 3100
refl 3110
law 3113
subst 3112 1807 1779 1812 3114
+ 3095 1
+ 446 1808
= 3116 3117
+ 590 5
+ 3119 1
= 3120 3103
all 3121
spec 23 127 1310
spec 3122 597 3123
spec 3118 51 3124
subst 3097 3110 3098 3115 3125
subst 3097 3098 3091 3109 3126
s 3090
= 1 3096
+ 3090 0
s 3130
+ 3095 0
s 3132
= 3133 193
add0 3090
law 3135
refl 3131
law 3137
subst 3134 3130 3090 3136 3138
addS 3090 0
law 3140
subst 3097 3131 3128 3139 3141
refl 3094
law 3143
subst 3129 3094 3128 3142 3144
spec 1810 127 1811
subst 3086 3082 3090 3146 3088
subst 3093 3128 3094 3145 3147
subst 3093 3094 3091 3127 3148
subst 3092 3083 3091 3149 3088
+ 1779 127
+ 1781 446
= 3152 1
+ 51 3082
+ 51 3084
= 3155 313
refl 3154
law 3157
subst 3156 3082 3090 3146 3158
+ 1781 1
+ 51 1808
= 3160 3161
+ 2012 1
+ 51 8
= 3163 3164
all 3165
spec 23 51 1310
spec 3166 597 3167
spec 3162 127 3168
subst 3153 3154 3091 3159 3169
+ 1 446
= 2365 3171
refl 2137
law 3173
subst 3172 1022 1779 1832 3174
subst 3081 3151 3091 3170 3175
subst 3081 3091 3083 3150 3176
subst 3081 3083 1222 3089 3177
mp 2138 3080 3178
= 169 1047
imp 3180 89
all 3181
imp 3182 89
imp 3183 297
all 3184
all 3185
+ 848 1
* 2105 5
s 3188
= 3187 3189
imp 3190 89
all 3191
imp 3192 89
* 1 3189
+ 3194 590
= 17 3195
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
imp 3193 3200
imp 3201 89
imp 3202 89
imp 3186 3203
imp 3204 89
imp 3205 89
imp 258 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
= 740 1087
imp 3215 89
all 3216
imp 3217 89
+ 1092 112
= 17 3219
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
imp 3218 3224
imp 3225 89
imp 3226 89
imp 1083 3227
imp 3228 89
imp 3229 89
imp 258 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
* 1085 112
s 3239
+ 3240 1
= 3241 2379
imp 3242 89
all 3243
imp 3244 89
+ 2384 3239
= 17 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 3245 3251
imp 3252 89
imp 3253 89
imp 2373 3254
imp 3255 89
imp 3256 89
imp 258 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3238 3265
spec 888 765 1310
spec 3266 112 3267
mp 3214 3268 1310
mp 2136 3179 3269
= 1046 1422
imp 3271 89
all 3272
imp 3273 89
+ 1427 446
= 17 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3274 3280
imp 3281 89
imp 3282 89
imp 1419 3283
imp 3284 89
imp 3285 89
imp 258 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
= 740 3189
imp 3295 89
all 3296
imp 3297 89
+ 3194 112
= 17 3299
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 3298 3304
imp 3305 89
imp 3306 89
imp 3186 3307
imp 3308 89
imp 3309 89
imp 258 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
* 2105 112
s 3319
+ 3320 1
= 3321 2111
imp 3322 89
all 3323
imp 3324 89
+ 2116 3319
= 17 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 3325 3331
imp 3332 89
imp 3333 89
imp 2104 3334
imp 3335 89
imp 3336 89
imp 258 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3318 3345
spec 888 597 1310
spec 3346 17 3347
mp 3294 3348 1310
mp 2097 3270 3349
mp 2059 3350 1310
subst 2035 1538 1533 3351 2031
subst 1535 1538 1529 2034 3352
* 1187 1
= 1531 3354
= 3082 765
= 2267 765
imp 3357 89
all 3358
imp 3359 89
imp 3360 2265
= 1808 798
imp 3362 89
all 3363
imp 3364 89
+ 1179 112
= 3366 1084
= 169 2154
imp 3368 89
all 3369
imp 3370 89
imp 3371 297
all 3372
all 3373
* 2163 5
s 3375
= 1046 3376
imp 3377 89
all 3378
imp 3379 89
* 1 3376
+ 3381 446
= 17 3382
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
imp 3380 3387
imp 3388 89
imp 3389 89
imp 3374 3390
imp 3391 89
imp 3392 89
imp 258 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
= 169 2192
imp 3402 89
all 3403
imp 3404 89
imp 3405 297
all 3406
all 3407
* 2201 5
s 3409
= 637 3410
imp 3411 89
all 3412
imp 3413 89
* 1 3410
+ 3415 127
= 17 3416
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
imp 3414 3421
imp 3422 89
imp 3423 89
imp 3408 3424
imp 3425 89
imp 3426 89
imp 258 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3435 2340
imp 3436 89
imp 3437 89
imp 3401 3438
imp 3439 89
imp 3440 89
imp 3367 3441
imp 3442 89
imp 3443 89
all 3444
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
imp 3365 3455
imp 3456 89
imp 3361 3457
imp 3458 89
= 2420 798
imp 3460 89
all 3461
imp 3462 89
imp 3463 2418
+ 798 1
= 3465 1036
imp 3466 89
all 3467
imp 3468 89
+ 1084 112
= 3470 1047
= 169 2274
imp 3472 89
all 3473
imp 3474 89
imp 3475 297
all 3476
all 3477
* 2193 5
s 3479
= 1046 3480
imp 3481 89
all 3482
imp 3483 89
* 1 3480
+ 3485 446
= 17 3486
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
imp 3484 3491
imp 3492 89
imp 3493 89
imp 3478 3494
imp 3495 89
imp 3496 89
imp 258 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
= 637 3376
imp 3506 89
all 3507
imp 3508 89
+ 3381 127
= 17 3510
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
imp 3509 3515
imp 3516 89
imp 3517 89
imp 3374 3518
imp 3519 89
imp 3520 89
imp 258 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 2493
imp 3530 89
imp 3531 89
imp 3505 3532
imp 3533 89
imp 3534 89
imp 3471 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3469 3549
imp 3550 89
imp 3464 3551
imp 3552 89
= 3084 798
= 1023 1087
imp 3555 89
all 3556
imp 3557 89
+ 1092 597
= 17 3559
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
imp 3558 3564
imp 3565 89
imp 3566 89
imp 1083 3567
imp 3568 89
imp 3569 89
imp 258 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
* 335 597
= 3579 127
imp 1353 3580
imp 3214 3581
imp 3578 3582
imp 3554 3583
imp 3553 3584
= 2621 1036
imp 3586 89
all 3587
imp 3588 89
imp 3589 2619
+ 1036 1
= 3591 1179
imp 3592 89
all 3593
imp 3594 89
+ 1047 112
= 3596 1076
= 169 2427
imp 3598 89
all 3599
imp 3600 89
imp 3601 297
all 3602
all 3603
* 2155 5
s 3605
= 1046 3606
imp 3607 89
all 3608
imp 3609 89
* 1 3606
+ 3611 446
= 17 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 3610 3617
imp 3618 89
imp 3619 89
imp 3604 3620
imp 3621 89
imp 3622 89
imp 258 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
= 637 3480
imp 3632 89
all 3633
imp 3634 89
+ 3485 127
= 17 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 3635 3641
imp 3642 89
imp 3643 89
imp 3478 3644
imp 3645 89
imp 3646 89
imp 258 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 2694
imp 3656 89
imp 3657 89
imp 3631 3658
imp 3659 89
imp 3660 89
imp 3597 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3595 3675
imp 3676 89
imp 3590 3677
imp 3678 89
+ 798 590
= 3680 1036
= 2147 1050
imp 3682 89
all 3683
imp 3684 89
+ 1055 765
= 17 3686
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
imp 3685 3691
imp 3692 89
imp 3693 89
imp 1045 3694
imp 3695 89
imp 3696 89
imp 258 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
= 1147 446
imp 2605 3706
imp 1112 3707
imp 3705 3708
imp 3681 3709
imp 3679 3710
all 3711
= 2783 1179
imp 3713 89
all 3714
imp 3715 89
imp 3716 2781
+ 1179 1
= 3718 1084
imp 3719 89
all 3720
imp 3721 89
+ 1076 112
= 3723 1038
= 169 2628
imp 3725 89
all 3726
imp 3727 89
imp 3728 297
all 3729
all 3730
* 2275 5
s 3732
= 1046 3733
imp 3734 89
all 3735
imp 3736 89
* 1 3733
+ 3738 446
= 17 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 3737 3744
imp 3745 89
imp 3746 89
imp 3731 3747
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
= 637 3606
imp 3759 89
all 3760
imp 3761 89
+ 3611 127
= 17 3763
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 3762 3768
imp 3769 89
imp 3770 89
imp 3604 3771
imp 3772 89
imp 3773 89
imp 258 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 2856
imp 3783 89
imp 3784 89
imp 3758 3785
imp 3786 89
imp 3787 89
imp 3724 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3722 3802
imp 3803 89
imp 3717 3804
imp 3805 89
+ 1036 597
= 3807 1179
= 1046 3410
imp 3809 89
all 3810
imp 3811 89
+ 3415 446
= 17 3813
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
imp 3812 3818
imp 3819 89
imp 3820 89
imp 3408 3821
imp 3822 89
imp 3823 89
imp 258 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
= 637 1050
imp 3833 89
all 3834
imp 3835 89
+ 1055 127
= 17 3837
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 3836 3842
imp 3843 89
imp 3844 89
imp 1045 3845
imp 3846 89
imp 3847 89
imp 258 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 1447 2231
imp 3856 3857
imp 3832 3858
imp 3808 3859
imp 3806 3860
all 3861
all 3862
= 2895 1084
imp 3864 89
all 3865
imp 3866 89
= 1036 0
imp 3867 3868
+ 1084 1
= 3870 1047
imp 3871 89
all 3872
imp 3873 89
+ 1038 112
= 3875 2192
= 169 2790
imp 3877 89
all 3878
imp 3879 89
imp 3880 297
all 3881
all 3882
* 2428 5
s 3884
= 1046 3885
imp 3886 89
all 3887
imp 3888 89
* 1 3885
+ 3890 446
= 17 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 3889 3896
imp 3897 89
imp 3898 89
imp 3883 3899
imp 3900 89
imp 3901 89
imp 258 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
= 637 3733
imp 3911 89
all 3912
imp 3913 89
+ 3738 127
= 17 3915
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
imp 3914 3920
imp 3921 89
imp 3922 89
imp 3731 3923
imp 3924 89
imp 3925 89
imp 258 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
* 59 1076
= 3935 17
imp 3936 89
imp 1146 3937
imp 3938 89
imp 3939 89
imp 3934 3940
imp 3941 89
imp 3942 89
imp 3910 3943
imp 3944 89
imp 3945 89
imp 3876 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3874 3960
imp 3961 89
imp 3869 3962
imp 3963 89
imp 1146 2336
imp 3435 3965
imp 3401 3966
imp 3367 3967
imp 3964 3968
all 3969
all 3970
all 3971
+ 2201 1
= 3973 1047
imp 3974 89
all 3975
imp 3976 89
imp 3977 1028
+ 1047 1
= 3979 1076
imp 3980 89
all 3981
imp 3982 89
+ 2192 112
= 3984 2154
= 169 2902
imp 3986 89
all 3987
imp 3988 89
imp 3989 297
all 3990
all 3991
* 2629 5
s 3993
= 1046 3994
imp 3995 89
all 3996
imp 3997 89
* 1 3994
+ 3999 446
= 17 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
imp 3998 4005
imp 4006 89
imp 4007 89
imp 3992 4008
imp 4009 89
imp 4010 89
imp 258 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
= 637 3885
imp 4020 89
all 4021
imp 4022 89
+ 3890 127
= 17 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 4023 4029
imp 4030 89
imp 4031 89
imp 3883 4032
imp 4033 89
imp 4034 89
imp 258 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4043 1152
imp 4044 89
imp 4045 89
imp 4019 4046
imp 4047 89
imp 4048 89
imp 3985 4049
imp 4050 89
imp 4051 89
all 4052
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
imp 3983 4063
imp 4064 89
imp 3978 4065
imp 4066 89
imp 3529 1252
imp 3505 4068
imp 3471 4069
imp 4067 4070
all 4071
all 4072
all 4073
all 4074
+ 2163 1
= 4076 590
imp 4077 89
all 4078
imp 4079 89
imp 4080 1028
= 1030 1038
imp 4082 89
all 4083
imp 4084 89
= 1035 2274
= 169 3006
imp 4087 89
all 4088
imp 4089 89
imp 4090 297
all 4091
all 4092
* 2791 5
s 4094
= 1046 4095
imp 4096 89
all 4097
imp 4098 89
* 1 4095
+ 4100 446
= 17 4101
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
imp 4099 4106
imp 4107 89
imp 4108 89
imp 4093 4109
imp 4110 89
imp 4111 89
imp 258 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4120 1155
imp 4121 89
imp 4122 89
imp 4086 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4085 4137
imp 4138 89
imp 4081 4139
imp 4140 89
= 1177 1076
imp 3631 1253
imp 4142 4143
imp 4141 4144
all 4145
all 4146
all 4147
all 4148
all 4149
spec 1262 765 1310
spec 4150 597 4151
spec 4075 590 4152
spec 3972 127 4153
spec 3863 112 4154
spec 3712 17 4155
spec 3585 5 4156
mp 3459 4157 1310
mp 3356 4158 1310
mp 3214 4159 1310
mp 3294 4160 1310
mp 2059 4161 1310
refl 1528
law 4163
subst 3355 1527 112 4162 4164
subst 1532 1533 1529 3353 4165
* 5 1632
* 17 1554
* 5 4168
+ 4167 4169
= 1 1531
* 1781 4167
+ 51 798
* 112 597
* 17 4174
* 4173 4175
= 4176 1
* 51 4167
* 765 4167
+ 4178 4179
* 51 4175
* 798 4175
+ 4181 4182
= 4183 1
+ 4167 4179
+ 4175 4182
+ 4175 1
= 4186 4187
= 4182 1
* 765 1632
* 5 4190
* 798 4174
* 17 4192
= 4193 70
= 4192 1
* 17 1867
* 798 597
* 112 4197
= 4198 335
* 798 1
* 1 798
= 4200 4201
spec 66 765 1310
spec 4202 590 4203
refl 4196
law 4205
subst 4199 1867 1554 4204 4206
* 1683 590
* 112 798
* 4209 1
* 112 4200
= 4210 4211
spec 1595 765 1596
spec 4212 590 4213
* 1690 590
* 798 112
* 4216 597
* 1 597
= 4217 4218
spec 4202 17 4203
refl 4215
law 4221
subst 4219 1690 1683 4220 4222
= 1 4217
* 4216 1
* 798 335
= 4225 4226
* 1036 5
* 4228 1
* 1036 59
= 4229 4230
all 4231
spec 86 765 1310
spec 4232 17 4233
spec 4227 590 4234
subst 4224 4215 4190 4235 4222
subst 4195 4215 4208 4223 4236
subst 4195 4208 4196 4214 4237
subst 4195 4196 4168 4207 4238
refl 4191
law 4240
subst 4194 4190 4168 4239 4241
* 5 765
* 4243 1632
* 17 798
* 4245 1
* 17 4200
= 4246 4247
spec 1639 765 1640
spec 4248 1632 4249
* 765 5
* 4251 1632
* 798 17
* 4253 4174
* 1 4174
= 4254 4255
spec 4202 5 4203
refl 4252
law 4258
subst 4256 4251 4243 4257 4259
= 1 4254
* 4253 1
* 798 70
= 4262 4263
spec 4232 5 4233
spec 4264 1632 4265
subst 4261 4252 4179 4266 4259
subst 4189 4252 4244 4260 4267
subst 4189 4244 4191 4250 4268
subst 4189 4191 4169 4242 4269
refl 4185
law 4271
subst 4188 4179 4169 4270 4272
+ 1 4182
= 4183 4274
spec 56 4167 1310
refl 4180
law 4277
subst 4275 4178 4167 4276 4278
subst 4184 4185 4170 4273 4279
* 4173 1
+ 55 4200
= 4281 4282
spec 2016 765 2017
spec 4283 4167 4284
subst 4177 4180 4170 4280 4285
* 1781 1527
* 4173 1530
= 4288 4281
= 1530 1
* 1552 590
spec 1896 590 1897
= 1530 4218
refl 1527
law 4294
subst 4293 69 1552 1772 4295
subst 4290 4291 4167 4292 4296
refl 4287
law 4298
subst 4289 1527 4167 4297 4299
* 1 1530
= 1531 4301
= 1187 1
+ 1 798
= 3465 4304
spec 15 765 1310
spec 4305 51 4306
+ 798 51
= 1 4308
= 4308 1
+ 798 0
s 4311
= 4312 193
add0 765
law 4314
refl 1819
law 4316
subst 4313 1818 765 4315 4317
addS 765 0
law 4319
subst 4310 1819 1222 4318 4320
refl 1813
law 4322
subst 4309 1813 1222 4321 4323
subst 4303 1813 1781 4307 4324
subst 4302 1222 1781 4325 4164
subst 1532 4287 4172 4300 4326
subst 1532 4172 4170 4286 4327
subst 4171 1528 4170 4328 4164
* 1555 1552
* 597 798
+ 597 4331
* 4332 1556
= 4333 1
* 590 1552
* 1554 1552
+ 4335 4336
* 597 1556
* 4331 1556
+ 4338 4339
= 4340 1
+ 4167 4336
+ 4175 4339
= 4343 4187
= 4339 1
* 5 1683
* 590 4346
* 17 4209
* 597 4348
= 4349 1
* 590 1683
* 5 4351
* 597 4209
* 17 4353
= 4354 70
= 4353 1
* 1632 765
* 4174 1
* 112 1759
= 4358 4359
spec 1595 590 1596
spec 4360 765 4361
* 1645 765
* 597 112
* 4364 798
= 4365 4201
= 1759 4218
spec 66 590 1310
spec 4367 17 4368
refl 4363
law 4370
subst 4366 1645 1632 4369 4371
= 1 4365
* 4364 1
* 597 335
= 4374 4375
* 4251 1
* 765 59
= 4377 4378
all 4379
spec 86 590 1310
spec 4380 17 4381
spec 4376 765 4382
subst 4373 4363 4351 4383 4371
subst 4356 4363 4357 4372 4384
subst 4356 4357 4168 4362 4385
refl 4352
law 4387
subst 4355 4351 4168 4386 4388
* 5 590
* 4390 1683
* 1573 1
* 17 1759
= 4392 4393
spec 1639 590 1640
spec 4394 1683 4395
* 590 5
* 4397 1683
* 1669 4209
* 1 4209
= 4399 4400
spec 4367 5 4368
refl 4398
law 4403
subst 4401 4397 4390 4402 4404
= 1 4399
* 1669 1
* 597 70
= 4407 4408
spec 4380 5 4381
spec 4409 1683 4410
subst 4406 4398 4347 4411 4404
subst 4350 4398 4391 4405 4412
subst 4350 4391 4352 4396 4413
subst 4350 4352 4169 4389 4414
* 765 1552
* 590 4416
* 798 1556
* 597 4418
= 4419 1759
= 4418 1
* 5 1690
* 17 4216
= 4423 70
refl 4422
law 4425
subst 4424 1690 1683 4220 4426
* 4243 17
spec 4248 17 4249
* 4251 17
* 4253 112
= 4431 1692
refl 4430
law 4433
subst 4432 4251 4243 4257 4434
= 1 4431
spec 4264 17 4265
subst 4436 4430 4416 4437 4434
subst 4421 4430 4428 4435 4438
subst 4421 4428 4422 4429 4439
subst 4421 4422 4346 4427 4440
refl 4417
law 4442
subst 4420 4416 4346 4441 4443
* 4331 1
* 597 4200
= 4445 4446
spec 4380 765 4381
spec 4447 1552 4448
subst 4345 4417 4347 4444 4449
subst 4345 4347 4169 4415 4450
refl 4342
law 4452
subst 4344 4336 4169 4451 4453
+ 1 4339
= 4340 4455
= 4338 1
* 5 1645
* 17 4364
= 4459 70
refl 4458
law 4461
subst 4460 1645 1632 4369 4462
* 4390 17
spec 4394 17 4395
* 4397 17
* 1669 112
= 4467 1692
refl 4466
law 4469
subst 4468 4397 4390 4402 4470
= 1 4467
spec 4409 17 4410
subst 4472 4466 4335 4473 4470
subst 4457 4466 4464 4471 4474
subst 4457 4464 4458 4465 4475
subst 4457 4458 4167 4463 4476
refl 4337
law 4478
subst 4456 4335 4167 4477 4479
subst 4341 4342 4170 4454 4480
* 4332 1
+ 1759 4445
= 4482 4483
+ 765 5
* 4485 1
+ 1674 59
= 4486 4487
all 4488
spec 80 590 1310
spec 4489 1554 4490
spec 4484 1552 4491
subst 4334 4337 4170 4481 4492
* 1555 69
* 4332 430
= 4495 4482
refl 4494
law 4497
subst 4496 69 1552 1772 4498
= 1525 1776
= 1506 1
* 1781 590
* 4173 597
= 4503 1
* 51 590
+ 4505 1867
* 51 597
+ 4507 4197
= 4508 1
+ 590 1867
+ 597 4197
+ 597 1
= 4511 4512
refl 4510
law 4514
subst 4513 1867 1554 4204 4515
+ 1 4197
= 4508 4517
spec 56 590 1310
refl 4506
law 4520
subst 4518 4505 590 4519 4521
subst 4509 4510 1555 4516 4522
spec 4283 590 4284
subst 4504 4506 1555 4523 4524
= 1506 4218
refl 1500
law 4527
subst 4526 1222 1781 4325 4528
subst 4501 4502 1555 4525 4529
* 1500 69
refl 4531
law 4532
subst 4500 1500 1555 4530 4533
subst 1526 4494 4330 4499 4534
subst 1526 4330 4170 4493 4535
subst 1526 4170 1528 4329 4536
subst 1526 1528 1529 4166 4537
subst 1524 69 193 1310 4538
mp 1505 1521 4539
mp 1502 1310 4540
intro 4541
gen 4542
mp 1371 1499 4543
intro 4544
dne 4545
mp 1368 1310 4546
intro 4547
gen 4548
mp 1364 1365 4549
intro 4550
dne 4551
mp 1362 1310 4552
intro 4553
gen 4554
mp 1355 1356 4555
intro 4556
dne 4557
mp 1359 1310 4558
intro 4559
gen 4560
mp 1355 1356 4561
intro 4562
dne 4563
mp 1329 1310 4564
intro 4565
gen 4566
mp 1313 1326 4567
intro 4568
dne 4569
mp 1309 1310 4570
intro 4571
= 646 1328
= 1 17
= 5 0
imp 1305 4575
imp 1313 89
+ 590 112
= 4578 597
* 59 446
= 4580 17
imp 4581 89
imp 1146 4582
imp 4583 89
imp 4584 89
imp 1412 4585
imp 4586 89
imp 4587 89
imp 3294 4588
imp 4589 89
imp 4590 89
imp 4579 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4577 4605
imp 4606 89
imp 4576 4607
imp 4608 89
= 1046 127
imp 4610 89
all 4611
imp 4612 89
imp 4613 191
= 128 446
imp 4615 89
all 4616
imp 4617 89
+ 597 112
= 4619 765
= 1046 3189
imp 4621 89
all 4622
imp 4623 89
+ 3194 446
= 17 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 4624 4630
imp 4631 89
imp 4632 89
imp 3186 4633
imp 4634 89
imp 4635 89
imp 258 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
= 637 1422
imp 4645 89
all 4646
imp 4647 89
+ 1427 127
= 17 4649
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
imp 4648 4654
imp 4655 89
imp 4656 89
imp 1419 4657
imp 4658 89
imp 4659 89
imp 258 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 1272
imp 4669 89
imp 4670 89
imp 4644 4671
imp 4672 89
imp 4673 89
imp 4620 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4618 4688
imp 4689 89
imp 4614 4690
imp 4691 89
imp 4692 191
imp 4613 4693
= 3187 17
imp 4695 89
all 4696
imp 4697 89
imp 4698 191
= 25 590
imp 4700 89
all 4701
imp 4702 89
= 1177 798
= 1046 1087
imp 4705 89
all 4706
imp 4707 89
+ 1092 446
= 17 4709
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
imp 4708 4714
imp 4715 89
imp 4716 89
imp 1083 4717
imp 4718 89
imp 4719 89
imp 258 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4728 1275
imp 4729 89
imp 4730 89
imp 4704 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4703 4745
imp 4746 89
imp 4699 4747
imp 4748 89
imp 4749 191
imp 4698 4750
all 4751
spec 1300 112 1310
spec 4752 17 4753
spec 4694 5 4754
mp 1305 4755 1310
mp 4609 4756 1310
refl 5
law 4758
subst 4574 5 0 4757 4759
* 636 0
* 1 380
= 4761 4762
= 1 5
+ 859 1
= 4765 380
imp 4766 89
all 4767
imp 4768 89
imp 4769 191
= 740 636
imp 4771 89
all 4772
imp 4773 89
+ 848 112
= 4775 1022
= 1046 2072
imp 4777 89
all 4778
imp 4779 89
+ 2077 446
= 17 4781
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
imp 4780 4786
imp 4787 89
imp 4788 89
imp 2066 4789
imp 4790 89
imp 4791 89
imp 258 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
= 169 2105
imp 4801 89
all 4802
imp 4803 89
imp 4804 297
all 4805
all 4806
* 2139 5
s 4808
= 637 4809
imp 4810 89
all 4811
imp 4812 89
* 1 4809
+ 4814 127
= 17 4815
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
imp 4813 4820
imp 4821 89
imp 4822 89
imp 4807 4823
imp 4824 89
imp 4825 89
imp 258 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 1272
imp 4835 89
imp 4836 89
imp 4800 4837
imp 4838 89
imp 4839 89
imp 4776 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4774 4854
imp 4855 89
imp 4770 4856
imp 4857 89
s 638
+ 4859 1
= 4860 636
imp 4861 89
all 4862
imp 4863 89
imp 4864 191
+ 1022 112
= 4866 1222
= 1046 2111
imp 4868 89
all 4869
imp 4870 89
+ 2116 446
= 17 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 4871 4877
imp 4878 89
imp 4879 89
imp 2104 4880
imp 4881 89
imp 4882 89
imp 258 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
= 637 2072
imp 4892 89
all 4893
imp 4894 89
+ 2077 127
= 17 4896
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 4895 4901
imp 4902 89
imp 4903 89
imp 2066 4904
imp 4905 89
imp 4906 89
imp 258 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4915 1272
imp 4916 89
imp 4917 89
imp 4891 4918
imp 4919 89
imp 4920 89
imp 4867 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 642 4935
imp 4936 89
imp 4865 4937
imp 4938 89
imp 4939 191
imp 4864 4940
s 848
+ 4942 1
= 4943 17
imp 4944 89
all 4945
imp 4946 89
imp 4947 191
= 25 848
imp 4949 89
all 4950
imp 4951 89
= 1177 1187
= 1046 2379
imp 4954 89
all 4955
imp 4956 89
+ 2384 446
= 17 4958
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
imp 4957 4963
imp 4964 89
imp 4965 89
imp 2373 4966
imp 4967 89
imp 4968 89
imp 258 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 1275
imp 4978 89
imp 4979 89
imp 4953 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
imp 4952 4994
imp 4995 89
imp 4948 4996
imp 4997 89
imp 4998 191
imp 4947 4999
all 5000
spec 1300 380 1310
spec 5001 168 5002
spec 4941 1 5003
= 4860 6
imp 5005 89
all 5006
imp 5007 89
imp 1317 5008
spec 175 380 1310
spec 5009 17 5010
mp 1305 5011 1310
mp 4769 5004 5012
mp 4858 5013 1310
refl 1
law 5015
subst 4764 1 0 5014 5016
= 4761 1
* 0 168
* 0 380
= 1 5020
= 5020 1
+ 51 17
* 0 5023
spec 49 5023 1310
= 5020 48
= 380 1
+ 17 51
+ 1 112
= 113 5029
spec 15 17 1310
spec 5030 51 5031
+ 112 51
= 1 5033
= 5033 1
+ 17 0
s 5036
+ 112 0
s 5038
= 5039 193
add0 17
law 5041
refl 5037
law 5043
subst 5040 5036 17 5042 5044
addS 17 0
law 5046
subst 5035 5037 168 5045 5047
refl 5028
law 5049
subst 5034 5028 168 5048 5050
subst 5027 5028 5023 5032 5051
refl 5019
law 5053
subst 5026 168 5023 5052 5054
subst 5022 5024 0 5025 5055
subst 5021 5019 0 5056 5054
+ 51 112
* 5058 0
mul0 5058
law 5060
* 1 0
= 4761 5062
= 636 1
+ 1 127
= 128 5065
spec 15 112 1310
spec 5066 51 5067
+ 127 51
= 1 5069
= 5069 1
+ 127 0
s 5072
= 5073 193
add0 112
law 5075
refl 5039
law 5077
subst 5074 5038 112 5076 5078
addS 112 0
law 5080
subst 5071 5039 380 5079 5081
refl 5033
law 5083
subst 5070 5033 380 5082 5084
subst 5064 5033 5058 5068 5085
* 380 0
refl 5087
law 5088
subst 5063 380 5058 5086 5089
subst 5018 5059 0 5061 5090
subst 5018 0 5019 5057 5091
subst 4763 0 1 5017 5092
subst 4573 0 5 4760 5093
mp 1309 1310 5094
intro 5095
mp 1306 4572 5096
intro 5097
dne 5098
intro 5099
intro 5100
gen 5101
gen 5102
gen 5103
gen 5104
intro 5105
mp 1268 1310 1310
intro 5107
intro 5108
mp 1295 1310 5109
intro 5110
dne 5111
mp 1267 5112 1310
intro 5113
intro 5114
gen 5115
gen 5116
gen 5117
mp 1301 5106 5118
intro 5119
mp 1173 1310 1310
intro 5121
intro 5122
mp 1175 1310 5123
intro 5124
dne 5125
spec 1032 112 1310
mp 1178 5127 1310
intro 5128
mp 1034 5126 5129
* 69 446
= 5131 112
* 430 590
= 5133 127
* 127 112
* 5135 597
= 5136 446
* 446 127
* 5138 765
= 5139 590
* 590 446
* 5141 798
= 5142 1
= 1 597
= 2267 1050
imp 5145 89
all 5146
imp 5147 89
+ 1055 798
= 17 5149
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
imp 5148 5154
imp 5155 89
imp 5156 89
imp 1045 5157
imp 5158 89
imp 5159 89
imp 258 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
= 2420 3410
imp 5169 89
all 5170
imp 5171 89
+ 3415 1036
= 17 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5172 5178
imp 5179 89
imp 5180 89
imp 3408 5181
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
= 740 3410
imp 5193 89
all 5194
imp 5195 89
+ 3415 112
= 17 5197
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
imp 5196 5202
imp 5203 89
imp 5204 89
imp 3408 5205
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
= 597 1
imp 5216 5217
imp 5192 5218
= 740 3376
imp 5220 89
all 5221
imp 5222 89
+ 3381 112
= 17 5224
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
imp 5223 5229
imp 5230 89
imp 5231 89
imp 3374 5232
imp 5233 89
imp 5234 89
imp 258 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 104
imp 3529 5244
all 5245
spec 1020 1036 1310
spec 5246 590 5247
spec 5219 17 5248
mp 5168 5249 1310
mp 1075 5250 1310
refl 590
law 5252
subst 5144 590 17 5251 5253
* 1 446
* 5255 798
= 5256 112
= 1 590
= 2147 1087
imp 5259 89
all 5260
imp 5261 89
+ 1092 765
= 17 5263
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
imp 5262 5268
imp 5269 89
imp 5270 89
imp 1083 5271
imp 5272 89
imp 5273 89
imp 258 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
= 740 1050
imp 5283 89
all 5284
imp 5285 89
+ 1055 112
= 17 5287
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
imp 5286 5292
imp 5293 89
imp 5294 89
imp 1045 5295
imp 5296 89
imp 5297 89
imp 258 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
= 590 1
imp 5306 5307
imp 5168 5308
imp 5216 104
imp 3435 5310
all 5311
spec 1020 798 1310
spec 5312 446 5313
spec 5309 5 5314
mp 5282 5315 1310
mp 1112 5316 1310
refl 446
law 5318
subst 5258 446 5 5317 5319
* 70 798
= 5321 112
= 1 446
= 1023 1422
imp 5324 89
all 5325
imp 5326 89
+ 1427 597
= 17 5328
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
imp 5327 5333
imp 5334 89
imp 5335 89
imp 1419 5336
imp 5337 89
imp 5338 89
imp 258 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
= 2147 3189
imp 5348 89
all 5349
imp 5350 89
+ 3194 765
= 17 5352
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 5351 5357
imp 5358 89
imp 5359 89
imp 3186 5360
imp 5361 89
imp 5362 89
imp 258 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
= 446 1
imp 3318 5372
imp 5371 5373
imp 3238 104
imp 1112 5375
all 5376
spec 1020 597 1310
spec 5377 127 5378
spec 5374 1 5379
mp 5347 5380 1310
imp 589 297
all 5382
all 5383
s 1307
= 637 5385
imp 5386 89
all 5387
imp 5388 89
* 1 5385
+ 5390 127
= 17 5391
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
imp 5389 5396
imp 5397 89
imp 5398 89
imp 5384 5399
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
+ 798 597
= 1035 5411
= 5065 1809
= 127 765
imp 5413 5414
= 3171 13
= 446 5
imp 5416 5417
all 5418
spec 46 112 1310
spec 5419 597 5420
spec 5415 798 5421
+ 1036 127
= 5423 1
+ 1036 765
= 1 5425
refl 5411
law 5427
subst 5426 5411 1036 1310 5428
subst 5424 1036 5411 5429 1310
mp 5412 5422 5430
subst 5410 112 597 5431 1310
mp 1447 5381 5432
refl 127
law 5434
subst 5323 127 1 5433 5435
subst 5322 1 127 5436 1310
subst 5257 5 446 5320 5437
subst 5143 17 590 5254 5438
intro 5439
mp 1148 1310 1310
intro 5441
intro 5442
mp 1150 1310 5443
intro 5444
dne 5445
mp 1148 5440 5446
intro 5447
mp 1146 1310 1310
intro 5449
intro 5450
mp 1150 1310 5451
intro 5452
dne 5453
mp 1146 5448 5454
intro 5455
mp 1151 1310 1310
intro 5457
intro 5458
mp 1153 1310 5459
intro 5460
dne 5461
mp 1151 5456 5462
intro 5463
mp 1112 1310 1310
intro 5465
intro 5466
mp 1153 1310 5467
intro 5468
dne 5469
mp 1112 5464 5470
intro 5471
mp 1154 1310 1310
intro 5473
intro 5474
mp 1156 1310 5475
intro 5476
dne 5477
mp 1154 5472 5478
intro 5479
mp 1075 1310 1310
intro 5481
intro 5482
mp 1156 1310 5483
intro 5484
dne 5485
mp 1075 5480 5486
intro 5487
mp 1157 1310 1310
intro 5489
intro 5490
mp 1159 1310 5491
intro 5492
dne 5493
mp 1157 5488 5494
intro 5495
mp 1037 1310 1310
intro 5497
intro 5498
mp 1159 1310 5499
intro 5500
dne 5501
mp 1037 5496 5502
intro 5503
mp 1160 5504 1310
mp 5140 1310 5505
intro 5506
gen 5507
mp 1162 1310 5508
intro 5509
dne 5510
mp 5137 1310 5511
intro 5512
gen 5513
mp 1165 1310 5514
intro 5515
dne 5516
mp 5134 1310 5517
intro 5518
gen 5519
mp 1168 1310 5520
intro 5521
dne 5522
mp 5132 1310 5523
intro 5524
gen 5525
mp 1171 5130 5526
intro 5527
dne 5528
intro 5529
intro 5530
intro 5531
intro 5532
intro 5533
gen 5534
gen 5535
gen 5536
gen 5537
gen 5538
gen 5539
gen 5540
mp 1263 5120 5541
intro 5542
= 169 1022
imp 5544 89
all 5545
imp 5546 89
imp 5547 297
all 5548
all 5549
* 4859 5
s 5551
= 637 5552
imp 5553 89
all 5554
imp 5555 89
* 1 5552
+ 5557 127
= 17 5558
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
imp 5556 5563
imp 5564 89
imp 5565 89
imp 5550 5566
imp 5567 89
imp 5568 89
imp 258 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
= 740 5552
imp 5578 89
all 5579
imp 5580 89
+ 5557 112
= 17 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
imp 5581 5587
imp 5588 89
imp 5589 89
imp 5550 5590
imp 5591 89
imp 5592 89
imp 258 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 104
imp 5577 5602
all 5603
all 5604
imp 1020 5605
all 5606
= 637 245
imp 5608 89
all 5609
imp 5610 89
+ 250 127
= 17 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 5611 5617
imp 5618 89
imp 5619 89
imp 300 5620
imp 5621 89
imp 5622 89
imp 258 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 917 104
imp 5631 5632
all 5633
all 5634
ind 1020
= 17 1
spec 919 1 1310
mp 917 5638 1310
subst 4764 1 51 5639 5016
spec 919 5 1310
mp 5631 5641 1310
subst 5637 51 1 5640 5642
intro 5643
intro 5644
gen 5645
gen 5646
mp 5635 5636 5647
= 17 385
imp 5649 89
imp 1146 5650
imp 5651 89
imp 5652 89
all 5653
= 169 1222
imp 5655 89
all 5656
imp 5657 89
imp 5658 297
all 5659
all 5660
* 4942 5
s 5662
= 740 5663
imp 5664 89
all 5665
imp 5666 89
* 1 5663
+ 5668 112
= 17 5669
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
imp 5667 5674
imp 5675 89
imp 5676 89
imp 5661 5677
imp 5678 89
imp 5679 89
imp 258 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
= 5 646
imp 5689 89
imp 1486 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5688 5695
spec 988 17 1310
spec 5696 5 5697
mp 5577 5698 1310
= 17 646
imp 5700 89
imp 1486 5701
imp 5702 89
imp 5703 89
all 5704
= 637 5663
imp 5706 89
all 5707
imp 5708 89
+ 5668 127
= 17 5710
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
imp 5709 5715
imp 5716 89
imp 5717 89
imp 5661 5718
imp 5719 89
imp 5720 89
imp 258 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
= 169 1187
imp 5730 89
all 5731
imp 5732 89
imp 5733 297
all 5734
all 5735
s 1022
* 5737 5
s 5738
= 740 5739
imp 5740 89
all 5741
imp 5742 89
* 1 5739
+ 5744 112
= 17 5745
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
imp 5743 5750
imp 5751 89
imp 5752 89
imp 5736 5753
imp 5754 89
imp 5755 89
imp 258 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
* 638 1
= 5 5765
imp 5766 89
imp 1353 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5764 5772
spec 988 112 1310
spec 5773 5 5774
mp 5729 5775 1310
= 112 17
= 127 1
* 638 17
= 5779 1
= 1 112
mp 5700 1310 1310
intro 5782
intro 5783
mp 5702 1310 5784
intro 5785
dne 5786
refl 17
law 5788
subst 5781 17 646 5787 5789
= 5779 5765
= 1046 1224
imp 5792 89
all 5793
imp 5794 89
+ 1229 446
= 17 5796
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
imp 5795 5801
imp 5802 89
imp 5803 89
imp 1221 5804
imp 5805 89
imp 5806 89
imp 258 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 1353 5637
imp 5815 5816
imp 2605 104
imp 1412 5818
all 5819
spec 5820 5 1310
spec 5817 1 5821
= 112 643
imp 5823 89
imp 2059 5824
mp 2059 1310 1310
intro 5826
intro 5827
mp 5825 1310 5828
intro 5829
dne 5830
mp 2059 5822 5831
mp 1486 1310 1310
intro 5833
intro 5834
mp 5702 1310 5835
intro 5836
dne 5837
mp 1486 5832 5838
refl 643
law 5840
subst 5791 5 1 5839 5841
subst 5780 646 17 5790 5842
mp 5823 1310 1310
intro 5844
intro 5845
mp 5825 1310 5846
intro 5847
dne 5848
subst 5778 643 17 5843 5849
mp 5777 1310 5850
intro 5851
gen 5852
mp 5705 5776 5853
intro 5854
dne 5855
mp 37 1310 5856
intro 5857
gen 5858
mp 5654 5699 5859
intro 5860
dne 5861
intro 5862
intro 5863
gen 5864
gen 5865
intro 5866
gen 5867
mp 5607 5648 5868
mp 1021 5543 5869
intro 5870
imp 944 326
all 5872
imp 991 5873
all 5874
imp 917 326
all 5876
ind 991
spec 317 0 1310
subst 326 51 1 5640 5879
intro 5880
gen 5881
mp 5877 5878 5882
= 5 385
imp 5884 89
imp 1146 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
imp 5601 5890
spec 988 5 1310
spec 5891 1 5892
mp 944 5893 1310
subst 4574 5 979 1310 4759
= 313 380
imp 5896 89
all 5897
imp 5898 89
= 313 636
imp 5900 89
all 5901
imp 5902 89
= 313 643
imp 5904 89
all 5905
imp 5906 89
imp 326 5907
imp 5903 5908
spec 333 168 1310
spec 5909 1 5910
spec 317 17 1310
mp 5899 5911 5912
imp 1146 326
spec 5914 1 1310
mp 978 5915 1310
mp 326 5913 5916
subst 326 979 5 5895 5917
intro 5918
mp 980 1310 1310
intro 5920
intro 5921
mp 982 1310 5922
intro 5923
dne 5924
mp 980 5919 5925
intro 5926
mp 978 1310 1310
intro 5928
intro 5929
mp 982 1310 5930
intro 5931
dne 5932
mp 978 5927 5933
intro 5934
mp 983 5935 1310
mp 322 1310 5936
intro 5937
gen 5938
mp 985 5894 5939
intro 5940
dne 5941
intro 5942
gen 5943
intro 5944
gen 5945
mp 5875 5883 5946
mp 992 5871 5947
intro 5948
imp 5654 89
= 112 646
imp 5951 89
imp 1486 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
s 5779
= 7 5958
imp 5959 89
all 5960
imp 5961 89
* 1 5958
+ 5963 5
= 112 5964
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
imp 5962 5969
imp 5970 89
imp 5971 89
all 5972
= 446 270
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
imp 268 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
all 5983
spec 417 5 1310
spec 5984 1 5985
spec 415 112 5986
= 127 5765
imp 5988 89
imp 1353 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
spec 5992 1 1310
= 127 251
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
imp 249 6000
imp 6001 89
= 590 270
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 268 6007
imp 6008 89
= 590 289
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
imp 287 6014
imp 6015 89
imp 6009 6016
imp 1116 6017
all 6018
all 6019
= 169 1121
imp 6021 89
all 6022
imp 6023 89
+ 1126 17
= 127 6025
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 6024 6030
imp 6031 89
imp 6032 89
imp 6020 6033
imp 6034 89
imp 6035 89
imp 6002 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
spec 1484 17 1310
s 1991
= 243 6043
imp 6044 89
all 6045
imp 6046 89
* 1 6043
+ 6048 51
= 112 6049
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 6047 6054
imp 6055 89
* 281 127
s 6057
= 280 6058
imp 6059 89
all 6060
imp 6061 89
* 1 6058
+ 6063 278
= 446 6064
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
imp 6062 6069
imp 6070 89
imp 822 6071
imp 948 6072
all 6073
all 6074
imp 6075 5972
imp 6076 89
imp 6077 89
imp 6056 6078
imp 6079 89
spec 6039 5 1310
mp 6056 1310 1310
= 740 1222
imp 6083 89
all 6084
imp 6085 89
= 7 462
imp 6087 89
all 6088
imp 6089 89
* 1 462
+ 6091 5
= 590 6092
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
imp 6090 6097
imp 6098 89
+ 5385 1
s 380
* 6101 446
s 6102
= 6100 6103
imp 6104 89
all 6105
imp 6106 89
* 1 6103
+ 6108 1307
= 590 6109
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
imp 6107 6114
imp 6115 89
imp 6099 6116
imp 6086 6117
* 281 590
s 6119
= 280 6120
imp 6121 89
all 6122
imp 6123 89
* 1 6120
+ 6125 278
= 597 6126
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
imp 6124 6131
imp 6132 89
imp 606 6133
imp 5733 6134
all 6135
spec 6136 5 1310
spec 6118 1 6137
= 4512 1022
imp 6139 89
all 6140
imp 6141 89
= 740 765
imp 6143 89
all 6144
imp 6145 89
= 1808 5
imp 6147 89
all 6148
imp 6149 89
= 740 5
imp 6151 89
all 6152
imp 6153 89
imp 6150 6154
imp 6146 6155
= 637 17
imp 6157 89
all 6158
imp 6159 89
= 637 5
imp 6161 89
all 6162
imp 6163 89
imp 108 6164
imp 6160 6165
all 6166
spec 125 6 1310
spec 6167 590 6168
spec 6156 848 6169
mp 948 6170 1310
spec 102 590 1310
mp 6142 6171 6172
mp 5547 6138 6173
mp 822 6174 1310
intro 6175
intro 6176
gen 6177
gen 6178
mp 6075 1310 6179
mp 5971 6180 1310
intro 6181
mp 6077 6082 6182
intro 6183
mp 6080 6081 6184
intro 6185
mp 6041 6042 6186
intro 6187
mp 1486 1310 6188
+ 953 1
* 4859 17
s 6191
= 6190 6192
imp 6193 89
all 6194
imp 6195 89
* 1 6192
+ 6197 952
= 112 6198
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
imp 6196 6203
imp 6204 89
= 637 6192
imp 6206 89
all 6207
imp 6208 89
+ 6197 127
= 112 6210
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
imp 6209 6215
imp 6216 89
* 4942 112
s 6218
= 1046 6219
imp 6220 89
all 6221
imp 6222 89
* 1 6219
+ 6224 446
= 127 6225
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
imp 6223 6230
imp 6231 89
= 7 6219
imp 6233 89
all 6234
imp 6235 89
+ 6224 5
= 127 6237
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 6236 6242
imp 6243 89
imp 6244 5778
imp 6232 6245
* 5737 127
s 6247
= 169 6248
imp 6249 89
all 6250
imp 6251 89
* 1 6248
+ 6253 17
= 446 6254
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
imp 6252 6259
imp 6260 89
= 7 6248
imp 6262 89
all 6263
imp 6264 89
+ 6253 5
= 446 6266
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
imp 6265 6271
imp 6272 89
imp 6273 104
imp 6261 6274
all 6275
= 169 462
imp 6277 89
all 6278
imp 6279 89
+ 6091 17
= 590 6281
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
imp 6280 6286
imp 6287 89
imp 6099 104
imp 6288 6289
all 6290
all 6291
= 597 540
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
imp 538 6297
imp 6298 89
= 597 692
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
imp 691 6304
imp 6305 89
imp 6306 104
imp 6299 6307
all 6308
all 6309
all 6310
spec 705 17 1310
spec 6311 5 6312
spec 6292 636 6313
spec 6276 112 6314
spec 6246 646 6315
mp 6217 6316 1310
= 1046 638
imp 6318 89
all 6319
imp 6320 89
= 3187 848
imp 6322 89
all 6323
imp 6324 89
* 848 112
s 6326
= 7 6327
imp 6328 89
all 6329
imp 6330 89
* 1 6327
+ 6332 5
= 127 6333
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 6331 6338
imp 6339 89
+ 1121 1
= 6341 6219
imp 6342 89
all 6343
imp 6344 89
+ 6224 1120
= 127 6346
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
imp 6345 6351
imp 6352 89
imp 6340 6353
imp 6325 6354
imp 5547 6072
all 6356
spec 6357 127 1310
spec 6355 1 6358
spec 92 636 1310
mp 6321 6359 6360
mp 5971 6361 1310
mp 6205 6317 6362
mp 5951 6189 6363
intro 6364
mp 5954 5995 6365
intro 6366
mp 5994 1310 6367
intro 6368
gen 6369
mp 5973 5987 6370
intro 6371
dne 6372
intro 6373
mp 932 1310 1310
intro 6375
intro 6376
mp 934 1310 6377
intro 6378
dne 6379
mp 932 6374 6380
intro 6381
mp 855 1310 1310
intro 6383
intro 6384
mp 934 1310 6385
intro 6386
dne 6387
mp 855 6382 6388
intro 6389
mp 935 1310 1310
intro 6391
intro 6392
mp 937 1310 6393
intro 6394
dne 6395
mp 935 6390 6396
intro 6397
mp 258 1310 1310
intro 6399
intro 6400
mp 937 1310 6401
intro 6402
dne 6403
mp 258 6398 6404
intro 6405
mp 938 6406 1310
mp 5957 1310 6407
intro 6408
gen 6409
mp 940 1310 6410
intro 6411
dne 6412
mp 5950 1310 6413
intro 6414
gen 6415
mp 943 1310 6416
intro 6417
dne 6418
intro 6419
gen 6420
gen 6421
mp 989 5949 6422
intro 6423
= 5 51
= 17 51
= 637 6043
imp 6427 89
all 6428
imp 6429 89
+ 6048 127
= 112 6431
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
imp 6430 6436
imp 6437 89
= 7 6043
imp 6439 89
all 6440
imp 6441 89
+ 6048 5
= 112 6443
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
imp 6442 6448
imp 6449 89
= 112 1
imp 6450 6451
imp 6438 6452
s 1993
= 169 6454
imp 6455 89
all 6456
imp 6457 89
* 1 6454
+ 6459 17
= 127 6460
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
imp 6458 6465
imp 6466 89
= 7 6454
imp 6468 89
all 6469
imp 6470 89
+ 6459 5
= 127 6472
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
imp 6471 6477
imp 6478 89
imp 6479 104
imp 6467 6480
all 6481
= 590 540
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 538 6487
imp 6488 89
= 590 692
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
imp 691 6494
imp 6495 89
imp 6496 104
imp 6489 6497
all 6498
all 6499
all 6500
spec 705 5 1310
spec 6501 1 6502
spec 703 0 6503
spec 6482 17 6504
spec 6453 51 6505
mp 905 6506 1310
mp 258 6507 1310
intro 6508
mp 905 1310 1310
intro 6510
intro 6511
mp 907 1310 6512
intro 6513
dne 6514
mp 905 6509 6515
intro 6516
mp 300 1310 1310
intro 6518
intro 6519
mp 907 1310 6520
intro 6521
dne 6522
mp 300 6517 6523
intro 6524
mp 908 1310 1310
intro 6526
intro 6527
mp 910 1310 6528
intro 6529
dne 6530
mp 908 6525 6531
intro 6532
mp 910 1310 6401
intro 6534
dne 6535
mp 258 6533 6536
intro 6537
mp 911 6538 1310
mp 6426 1310 6539
intro 6540
gen 6541
mp 913 1310 6542
intro 6543
dne 6544
mp 6425 1310 6545
intro 6546
gen 6547
mp 916 1310 6548
intro 6549
dne 6550
intro 6551
gen 6552
mp 920 6424 6553
intro 6554
imp 944 89
all 6556
imp 6557 89
imp 892 6558
all 6559
imp 917 89
all 6561
imp 6562 89
ind 892
spec 6561 51 1310
mp 312 6565 1310
intro 6566
mp 6563 6564 6567
imp 5601 89
all 6569
imp 6570 89
spec 6569 58 1310
s 1357
+ 6573 1
= 6574 5552
imp 6575 89
all 6576
imp 6577 89
+ 5557 1357
= 17 6579
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 6578 6584
imp 6585 89
imp 6586 89
imp 5550 6587
imp 6588 89
imp 6589 89
imp 258 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 978 6598
spec 888 5 1310
spec 6599 1 6600
mp 847 6601 1310
mp 886 6572 6602
intro 6603
mp 6571 1310 6604
intro 6605
gen 6606
mp 891 1310 6607
intro 6608
dne 6609
intro 6610
gen 6611
mp 6560 6568 6612
mp 893 6555 6613
intro 6614
* 638 127
s 6616
+ 6617 1
= 6618 5552
imp 6619 89
all 6620
imp 6621 89
+ 5557 6616
= 17 6623
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
imp 6622 6628
imp 6629 89
imp 6630 89
imp 5550 6631
imp 6632 89
imp 6633 89
imp 258 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
* 848 446
s 6643
+ 6644 1
= 6645 5663
imp 6646 89
all 6647
imp 6648 89
+ 5668 6643
= 17 6650
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
imp 6649 6655
imp 6656 89
imp 6657 89
imp 5661 6658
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
= 7 459
imp 6670 89
all 6671
imp 6672 89
* 1 459
+ 6674 5
= 590 6675
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
imp 6673 6680
imp 6681 89
imp 6682 277
imp 5658 6683
all 6684
all 6685
imp 6686 89
imp 6657 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
all 6693
imp 606 277
imp 5733 6695
all 6696
all 6697
imp 6698 89
imp 5752 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
* 380 17
= 798 767
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
imp 764 6713
imp 6714 89
imp 6715 277
imp 758 6716
all 6717
all 6718
imp 6719 89
imp 754 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
all 6728
all 6729
spec 790 5 1310
spec 6730 1 6731
spec 788 380 6732
spec 6707 6708 6733
* 1022 590
s 6735
+ 6736 1
= 6737 5739
imp 6738 89
all 6739
imp 6740 89
+ 5744 6735
= 17 6742
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
imp 6741 6747
imp 6748 89
imp 6749 89
imp 5736 6750
imp 6751 89
imp 6752 89
imp 258 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
= 169 1420
imp 6762 89
all 6763
imp 6764 89
imp 6765 297
all 6766
all 6767
* 1222 597
s 6769
+ 6770 1
s 1222
* 6772 5
s 6773
= 6771 6774
imp 6775 89
all 6776
imp 6777 89
* 1 6774
+ 6779 6769
= 17 6780
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
imp 6778 6785
imp 6786 89
imp 6787 89
imp 6768 6788
imp 6789 89
imp 6790 89
imp 258 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
= 112 251
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
imp 249 6804
imp 6805 89
= 446 289
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
imp 287 6811
imp 6812 89
imp 5980 6813
imp 5733 6814
all 6815
all 6816
= 112 6742
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
imp 6741 6822
imp 6823 89
imp 6824 89
imp 6817 6825
imp 6826 89
imp 6827 89
imp 6806 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
spec 6797 5 1310
spec 6831 1 1310
= 243 6454
imp 6836 89
all 6837
imp 6838 89
+ 6459 51
= 127 6840
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
imp 6839 6845
imp 6846 89
= 313 848
imp 6848 89
all 6849
imp 6850 89
= 313 1022
imp 6852 89
all 6853
imp 6854 89
* 51 127
s 6856
= 7 6857
imp 6858 89
all 6859
imp 6860 89
* 1 6857
+ 6862 5
= 446 6863
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
imp 6861 6868
imp 6869 89
imp 6870 6450
imp 6855 6871
spec 6685 0 1310
spec 6872 51 6873
spec 317 446 1310
mp 6851 6874 6875
mp 6847 6876 1310
mp 258 1310 6877
= 5 597
imp 6879 89
* 281 446
s 6881
= 280 6882
imp 6883 89
all 6884
imp 6885 89
* 1 6882
+ 6887 278
= 590 6888
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 6886 6893
imp 6894 89
+ 281 1
= 6896 1222
imp 6897 89
all 6898
imp 6899 89
+ 6101 1
= 6901 1187
imp 6902 89
all 6903
imp 6904 89
* 6101 590
s 6906
= 7 6907
imp 6908 89
all 6909
imp 6910 89
* 1 6907
+ 6912 5
= 597 6913
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
imp 6911 6918
imp 6919 89
* 6101 127
s 6921
= 7 6922
imp 6923 89
all 6924
imp 6925 89
* 1 6922
+ 6927 5
= 446 6928
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 6926 6933
imp 6934 89
imp 6920 6935
imp 6905 6936
imp 774 6682
imp 6765 6938
all 6939
spec 6940 6 1310
spec 6937 58 6941
= 6901 6
imp 6943 89
all 6944
imp 6945 89
imp 6154 6946
spec 175 6 1310
spec 6947 597 6948
mp 1116 6949 1310
mp 6900 6942 6950
= 740 798
imp 6952 89
all 6953
imp 6954 89
* 380 590
s 6956
= 7 6957
imp 6958 89
all 6959
imp 6960 89
* 1 6957
+ 6962 5
= 597 6963
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
imp 6961 6968
imp 6969 89
= 6100 6907
imp 6971 89
all 6972
imp 6973 89
+ 6912 1307
= 597 6975
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 6974 6980
imp 6981 89
imp 6970 6982
imp 6955 6983
* 281 597
s 6985
= 280 6986
imp 6987 89
all 6988
imp 6989 89
* 1 6986
+ 6991 278
= 765 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 6990 6997
imp 6998 89
imp 774 6999
imp 1218 7000
all 7001
spec 7002 5 1310
spec 6984 1 7003
mp 1116 7004 1310
all 6940
imp 4804 808
all 7007
all 7008
= 740 1187
imp 7010 89
all 7011
imp 7012 89
imp 699 6970
imp 7013 7014
imp 7009 7015
* 168 798
s 7017
= 7 7018
imp 7019 89
all 7020
imp 7021 89
* 1 7018
+ 7023 5
= 1036 7024
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
imp 7022 7029
imp 7030 89
imp 7031 774
imp 2063 7032
all 7033
all 7034
imp 6682 774
imp 6765 7036
imp 7035 7037
all 7038
* 168 1036
s 7040
= 7 7041
imp 7042 89
all 7043
imp 7044 89
* 1 7041
+ 7046 5
= 1179 7047
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
imp 7045 7052
imp 7053 89
imp 7054 807
imp 589 7055
all 7056
all 7057
imp 606 807
imp 815 7059
imp 7058 7060
all 7061
all 7062
* 168 1179
s 7064
= 7 7065
imp 7066 89
all 7067
imp 7068 89
* 1 7065
+ 7070 5
= 1084 7071
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
imp 7069 7076
imp 7077 89
= 1036 599
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
imp 596 7083
imp 7084 89
imp 7078 7085
imp 589 7086
all 7087
all 7088
= 765 718
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
imp 716 7094
imp 7095 89
imp 7096 7031
imp 815 7097
imp 7089 7098
all 7099
all 7100
all 7101
* 168 1084
s 7103
= 7 7104
imp 7105 89
all 7106
imp 7107 89
* 1 7104
+ 7109 5
= 1047 7110
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
imp 7108 7115
imp 7116 89
imp 7117 606
imp 589 7118
all 7119
all 7120
imp 822 7054
imp 815 7122
imp 7121 7123
all 7124
all 7125
all 7126
all 7127
= 1076 800
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
imp 797 7133
imp 7134 89
imp 7135 606
imp 589 7136
all 7137
all 7138
= 1084 599
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 596 7144
imp 7145 89
imp 822 7146
imp 815 7147
imp 7139 7148
all 7149
all 7150
all 7151
all 7152
all 7153
spec 831 446 1310
spec 7154 127 7155
spec 7128 112 7156
spec 7102 17 7157
spec 7063 1022 7158
spec 7039 5 7159
spec 7016 1 7160
mp 7006 7161 1310
mp 5658 7162 1310
mp 277 7163 1310
mp 6682 7005 7164
mp 6895 6951 7165
intro 7166
= 25 765
imp 7168 89
all 7169
imp 7170 89
imp 5637 89
imp 7172 6154
imp 121 7173
spec 210 5 1310
spec 7174 597 7175
= 740 6
imp 7177 89
all 7178
imp 7179 89
imp 7180 121
spec 349 5 1310
spec 7181 597 7182
mp 5658 7183 1310
mp 7171 7176 7184
mp 6880 7185 1310
mp 1116 7167 7186
mp 296 1310 7187
intro 7188
* 6 17
s 7190
+ 7191 1
s 6
* 7193 127
s 7194
= 7192 7195
imp 7196 89
all 7197
imp 7198 89
* 1 7195
+ 7200 7190
= 446 7201
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
imp 7199 7206
imp 7207 89
subst 4574 5 597 1310 4759
+ 1189 1
* 2139 127
s 7211
= 7210 7212
imp 7213 89
all 7214
imp 7215 89
* 1 7212
+ 7217 1188
= 446 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7216 7223
imp 7224 89
s 1533
= 7 7226
imp 7227 89
all 7228
imp 7229 89
* 1 7226
+ 7231 5
= 127 7232
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
imp 7230 7237
imp 7238 89
= 1023 7226
imp 7240 89
all 7241
imp 7242 89
+ 7231 597
= 127 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
imp 7243 7249
imp 7250 89
s 1534
= 2147 7252
imp 7253 89
all 7254
imp 7255 89
* 1 7252
+ 7257 765
= 446 7258
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
imp 7256 7263
imp 7264 89
= 7 7252
imp 7266 89
all 7267
imp 7268 89
+ 7257 5
= 446 7270
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
imp 7269 7275
imp 7276 89
imp 7277 5217
imp 7265 7278
= 169 2068
imp 7280 89
all 7281
imp 7282 89
* 1 2068
+ 7284 17
= 590 7285
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
imp 7283 7290
imp 7291 89
= 7 2068
imp 7293 89
all 7294
imp 7295 89
+ 7284 5
= 590 7297
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
imp 7296 7302
imp 7303 89
imp 7304 104
imp 7292 7305
all 7306
= 169 6957
imp 7308 89
all 7309
imp 7310 89
+ 6962 17
= 597 7312
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 7311 7317
imp 7318 89
imp 6970 104
imp 7319 7320
all 7321
all 7322
= 765 540
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
imp 538 7328
imp 7329 89
= 765 692
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
imp 691 7335
imp 7336 89
imp 7337 104
imp 7330 7338
all 7339
all 7340
all 7341
spec 705 112 1310
spec 7342 17 7343
spec 7323 597 7344
spec 7307 590 7345
spec 7279 1 7346
* 1222 446
s 7348
= 1023 7349
imp 7350 89
all 7351
imp 7352 89
* 1 7349
+ 7354 597
= 590 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 7353 7360
imp 7361 89
= 2147 1222
imp 7363 89
all 7364
imp 7365 89
= 2267 1187
imp 7367 89
all 7368
imp 7369 89
* 1187 590
s 7371
= 7 7372
imp 7373 89
all 7374
imp 7375 89
* 1 7372
+ 7377 5
= 597 7378
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
imp 7376 7383
imp 7384 89
imp 7385 7277
imp 7370 7386
spec 6940 597 1310
spec 7387 590 7388
spec 92 1022 1310
mp 7366 7389 7390
mp 7362 7391 1310
mp 7251 7347 7392
= 169 503
imp 7394 89
all 7395
imp 7396 89
* 1 503
+ 7398 17
= 446 7399
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
imp 7397 7404
imp 7405 89
subst 7406 5 597 1310 1310
mp 7239 7393 7407
subst 7225 590 1 7408 1310
subst 7208 597 5 7209 7409
mp 296 1310 7410
intro 7411
mp 6880 7189 7412
intro 7413
dne 7414
intro 7415
intro 7416
gen 7417
gen 7418
mp 5661 1310 7419
mp 6657 7420 1310
intro 7421
mp 6660 6878 7422
intro 7423
mp 6663 6835 7424
intro 7425
mp 6833 6834 7426
intro 7427
intro 7428
mp 6686 1310 1310
intro 7430
intro 7431
mp 6688 1310 7432
intro 7433
dne 7434
mp 6686 7429 7435
intro 7436
mp 6657 1310 1310
intro 7438
intro 7439
mp 6688 1310 7440
intro 7441
dne 7442
mp 6657 7437 7443
intro 7444
mp 6689 7445 1310
mp 6799 1310 7446
intro 7447
gen 7448
mp 6691 1310 7449
intro 7450
dne 7451
mp 6761 1310 7452
intro 7453
gen 7454
mp 6694 6734 7455
intro 7456
dne 7457
intro 7458
mp 754 1310 1310
intro 7460
intro 7461
mp 837 1310 7462
intro 7463
dne 7464
mp 754 7459 7465
intro 7466
mp 835 1310 1310
intro 7468
intro 7469
mp 837 1310 7470
intro 7471
dne 7472
mp 835 7467 7473
intro 7474
mp 838 1310 1310
intro 7476
intro 7477
mp 840 1310 7478
intro 7479
dne 7480
mp 838 7475 7481
intro 7482
mp 840 1310 6401
intro 7484
dne 7485
mp 258 7483 7486
intro 7487
mp 841 7488 1310
mp 6669 1310 7489
intro 7490
gen 7491
mp 843 1310 7492
intro 7493
dne 7494
mp 6642 1310 7495
intro 7496
gen 7497
mp 846 1310 7498
intro 7499
dne 7500
intro 7501
gen 7502
gen 7503
mp 889 6615 7504
intro 7505
* 380 597
s 7507
= 7 7508
imp 7509 89
all 7510
imp 7511 89
* 1 7508
+ 7513 5
= 765 7514
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
imp 7512 7519
imp 7520 89
imp 7521 89
all 7522
imp 807 89
all 7524
imp 7525 89
= 1036 270
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
imp 268 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
all 7536
spec 417 590 1310
spec 7537 446 7538
spec 7526 5 7539
= 169 7508
imp 7541 89
all 7542
imp 7543 89
+ 7513 17
= 765 7545
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
imp 7544 7550
imp 7551 89
* 636 765
s 7553
= 7 7554
imp 7555 89
all 7556
imp 7557 89
* 1 7554
+ 7559 5
= 798 7560
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
imp 7558 7565
imp 7566 89
* 636 590
s 7568
= 169 7569
imp 7570 89
all 7571
imp 7572 89
* 1 7569
+ 7574 17
= 597 7575
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
imp 7573 7580
imp 7581 89
= 7 7569
imp 7583 89
all 7584
imp 7585 89
+ 7574 5
= 597 7587
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
imp 7586 7592
imp 7593 89
imp 7594 104
imp 7582 7595
* 638 597
s 7597
= 169 7598
imp 7599 89
all 7600
imp 7601 89
* 1 7598
+ 7603 17
= 765 7604
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
imp 7602 7609
imp 7610 89
= 7 7598
imp 7612 89
all 7613
imp 7614 89
+ 7603 5
= 765 7616
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
imp 7615 7621
imp 7622 89
imp 7623 104
imp 7611 7624
all 7625
* 380 765
s 7627
= 169 7628
imp 7629 89
all 7630
imp 7631 89
* 1 7628
+ 7633 17
= 798 7634
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
imp 7632 7639
imp 7640 89
= 7 7628
imp 7642 89
all 7643
imp 7644 89
+ 7633 5
= 798 7646
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
imp 7645 7651
imp 7652 89
imp 7653 104
imp 7641 7654
all 7655
all 7656
= 1036 540
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
imp 538 7662
imp 7663 89
= 1036 692
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
imp 691 7669
imp 7670 89
imp 7671 104
imp 7664 7672
all 7673
all 7674
all 7675
spec 705 446 1310
spec 7676 127 7677
spec 7657 17 7678
spec 7626 1 7679
spec 7596 5 7680
= 740 127
imp 7682 89
all 7683
imp 7684 89
= 637 446
imp 7686 89
all 7687
imp 7688 89
imp 7567 7594
imp 7689 7690
imp 758 7032
all 7692
spec 7693 17 1310
spec 7691 1 7694
mp 7685 7695 1310
mp 7521 7696 1310
mp 6099 7681 7697
mp 6288 7698 1310
subst 7567 1 5 7699 1310
mp 7552 1310 7700
intro 7701
gen 7702
mp 7523 7540 7703
intro 7704
dne 7705
intro 7706
intro 7707
intro 7708
gen 7709
gen 7710
gen 7711
gen 7712
gen 7713
gen 7714
gen 7715
mp 832 7506 7716
intro 7717
imp 445 365
imp 326 7719
all 7720
+ 446 17
+ 7722 1
= 7723 5
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
imp 7721 7728
imp 7729 89
imp 7730 89
imp 326 7731
imp 7732 89
imp 7733 89
all 7734
+ 4578 1
= 7736 5
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
imp 368 7741
imp 7742 89
imp 7743 89
imp 326 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
spec 378 113 1310
spec 7749 5 7750
imp 807 277
imp 948 7752
all 7753
all 7754
imp 7755 89
imp 1004 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
imp 774 725
imp 758 7765
all 7766
all 7767
imp 7768 89
all 7769
= 3100 5
imp 7771 89
all 7772
imp 7773 89
imp 1322 365
imp 326 7775
all 7776
= 1030 5
imp 7778 89
all 7779
imp 7780 89
imp 807 725
imp 948 7782
all 7783
all 7784
imp 7785 89
all 7786
imp 7787 89
imp 7781 7788
imp 7777 7789
imp 326 7790
= 4512 5
imp 7792 89
all 7793
imp 7794 89
imp 7031 725
imp 589 7796
all 7797
all 7798
imp 7799 89
all 7800
imp 7801 89
imp 7795 7802
imp 368 7803
imp 326 7804
all 7805
= 1179 599
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 596 7811
imp 7812 89
imp 7813 725
imp 589 7814
all 7815
all 7816
imp 7817 89
all 7818
imp 7819 89
imp 6150 7820
imp 368 7821
imp 326 7822
all 7823
all 7824
spec 738 127 1310
spec 7825 112 7826
spec 7806 17 7827
spec 7791 1 7828
mp 326 7829 1310
mp 7721 7830 1310
= 3100 7722
imp 7832 89
all 7833
imp 7834 89
= 1030 4578
imp 7836 89
all 7837
imp 7838 89
imp 7740 7781
imp 7839 7840
= 4512 17
imp 7842 89
all 7843
imp 7844 89
imp 108 7795
imp 7845 7846
all 7847
spec 125 127 1310
spec 7848 1975 7849
spec 7841 1 7850
= 1975 1975
spec 7833 5 1310
refl 1975
law 7854
mp 7852 7853 7855
intro 7856
mp 7835 7851 7857
mp 7727 7858 1310
mp 7774 7831 7859
= 1046 1121
imp 7861 89
all 7862
imp 7863 89
+ 1126 446
= 17 7865
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
imp 7864 7870
imp 7871 89
imp 7031 277
imp 1116 7873
all 7874
all 7875
imp 7876 89
imp 7872 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
= 637 6573
imp 7886 89
all 7887
imp 7888 89
* 1 6573
+ 7890 127
= 5 7891
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
imp 7889 7896
imp 7897 89
= 127 6675
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
imp 6673 7903
imp 7904 89
= 112 6675
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
imp 6673 7910
imp 7911 89
imp 7905 7912
imp 948 7913
all 7914
all 7915
imp 7916 89
imp 7898 7917
imp 7918 89
imp 7919 89
all 7920
imp 1322 494
imp 326 7922
all 7923
= 8 590
imp 7925 89
all 7926
imp 7927 89
imp 7928 575
imp 326 7929
all 7930
s 1360
= 169 7932
imp 7933 89
all 7934
imp 7935 89
* 1 7932
+ 7937 17
= 5 7938
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
imp 7936 7943
imp 7944 89
= 446 599
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
imp 596 7950
imp 7951 89
imp 7952 613
imp 1116 7953
all 7954
all 7955
imp 7956 89
imp 7945 7957
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
imp 361 7962
imp 7931 7963
imp 571 7964
imp 361 450
imp 326 7966
all 7967
= 5 6281
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
imp 6280 7973
imp 7974 89
= 590 767
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
imp 764 7980
imp 7981 89
= 112 767
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
imp 764 7987
imp 7988 89
imp 7982 7989
imp 589 7990
all 7991
all 7992
imp 7993 89
imp 7975 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
imp 445 7999
imp 7968 8000
imp 441 8001
all 8002
spec 629 1 1310
spec 628 5 8004
spec 8003 112 8005
spec 7965 17 8006
mp 322 8007 1310
mp 7924 8008 1310
= 7736 17
imp 8010 89
all 8011
imp 8012 89
= 113 4578
imp 8014 89
all 8015
imp 8016 89
= 128 3082
imp 8018 89
all 8019
imp 8020 89
+ 3082 1
= 8022 5
imp 8023 89
all 8024
imp 8025 89
imp 8026 710
imp 8021 8027
= 3100 17
imp 8029 89
all 8030
imp 8031 89
imp 108 7774
imp 8032 8033
all 8034
spec 125 17 1310
spec 8035 7722 8036
spec 8028 5 8037
+ 17 446
= 8039 7722
spec 8015 446 1310
spec 5030 446 5031
mp 8040 8041 8042
intro 8043
mp 8017 8038 8044
mp 8013 8045 1310
mp 117 8009 8046
= 3187 1461
imp 8048 89
all 8049
imp 8050 89
+ 1466 590
= 17 8052
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
imp 8051 8057
imp 8058 89
imp 7054 277
imp 1456 8060
all 8061
all 8062
imp 8063 89
imp 8059 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
imp 8069 89
all 8070
imp 8071 89
spec 8070 1 1310
imp 807 7912
imp 948 8074
all 8075
all 8076
imp 8077 89
imp 7898 8078
imp 8079 89
spec 7880 17 1310
mp 7898 1310 1310
= 446 6963
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
imp 6961 8087
imp 8088 89
= 127 6963
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
imp 6961 8094
imp 8095 89
imp 8089 8096
imp 6146 8097
= 446 767
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
imp 764 8103
imp 8104 89
imp 7982 8105
imp 1456 8106
all 8107
spec 8108 5 1310
spec 8098 1 8109
mp 948 8110 1310
* 380 798
s 8112
= 7 8113
imp 8114 89
all 8115
imp 8116 89
* 1 8113
+ 8118 5
= 1036 8119
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 8117 8124
imp 8125 89
imp 8126 8089
imp 6146 8127
imp 7054 7982
imp 1456 8129
all 8130
spec 8131 5 1310
spec 8128 1 8132
mp 948 8133 1310
mp 807 8134 1310
mp 7905 8111 8135
intro 8136
intro 8137
gen 8138
gen 8139
mp 8077 8082 8140
intro 8141
mp 8080 8081 8142
intro 8143
mp 7882 8073 8144
intro 8145
intro 8146
mp 7916 1310 1310
intro 8148
intro 8149
mp 7918 1310 8150
intro 8151
dne 8152
mp 7916 8147 8153
intro 8154
intro 8082
intro 8156
mp 7918 1310 8157
intro 8158
dne 8159
mp 7898 8155 8160
intro 8161
mp 7919 8162 1310
mp 8072 1310 8163
intro 8164
gen 8165
mp 7921 8047 8166
intro 8167
dne 8168
mp 7885 1310 8169
intro 8170
gen 8171
mp 7770 7860 8172
intro 8173
dne 8174
intro 8175
mp 7727 1310 1310
intro 8177
intro 8178
mp 7729 1310 8179
intro 8180
dne 8181
mp 7727 8176 8182
intro 8183
mp 7721 1310 1310
intro 8185
intro 8186
mp 7729 1310 8187
intro 8188
dne 8189
mp 7721 8184 8190
intro 8191
mp 7730 1310 1310
intro 8193
intro 8194
mp 7732 1310 8195
intro 8196
dne 8197
mp 7730 8192 8198
intro 8199
mp 326 1310 1310
intro 8201
intro 8202
mp 7732 1310 8203
intro 8204
dne 8205
mp 326 8200 8206
intro 8207
mp 7733 8208 1310
mp 7764 1310 8209
intro 8210
gen 8211
mp 7735 7751 8212
intro 8213
dne 8214
gen 8215
gen 8216
gen 8217
gen 8218
mp 791 7718 8219
intro 8220
= 169 127
imp 8222 89
all 8223
imp 8224 89
imp 774 7912
imp 8225 8226
all 8227
all 8228
imp 8229 89
all 8230
imp 8231 89
imp 361 8232
all 8233
= 25 17
imp 8235 89
all 8236
imp 8237 89
spec 8233 5 1310
spec 92 5 1310
mp 8238 8239 8240
intro 8241
= 169 636
imp 8243 89
all 8244
imp 8245 89
imp 8246 8226
all 8247
all 8248
imp 8249 89
all 8250
imp 8251 89
imp 501 8252
imp 8233 8253
all 8254
= 2 17
imp 8256 89
all 8257
imp 8258 89
imp 262 726
all 8260
all 8261
imp 8262 89
all 8263
imp 8264 89
imp 8259 8265
ind 8233
= 0 270
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
imp 268 8272
imp 8273 89
imp 6682 8274
imp 262 8275
all 8276
all 8277
spec 8263 0 1310
= 169 17
imp 8280 89
all 8281
imp 8282 89
spec 181 5 1310
= 740 0
imp 8285 89
all 8286
imp 8287 89
imp 97 6154
imp 8288 8289
spec 6167 0 6168
spec 8290 5 8291
mp 262 8292 1310
spec 97 5 1310
mp 8259 8293 8294
mp 8283 8284 8295
intro 8296
dne 8297
intro 8298
intro 8299
gen 8300
gen 8301
mp 8278 8279 8302
intro 8303
intro 8304
mp 8266 8267 8305
mp 361 1310 1310
= 169 638
imp 8308 89
all 8309
imp 8310 89
imp 807 613
imp 8311 8312
all 8313
all 8314
imp 8315 89
all 8316
imp 8317 89
imp 6970 89
all 8319
imp 774 89
all 8321
imp 8322 89
= 798 270
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
imp 268 8328
imp 8329 89
imp 8330 89
all 8331
imp 8332 89
all 8333
spec 417 446 1310
spec 8334 127 8335
spec 8323 5 8336
imp 7031 7989
imp 852 8338
all 8339
all 8340
imp 8341 89
all 8342
imp 8343 89
* 636 446
s 8345
= 169 8346
imp 8347 89
all 8348
imp 8349 89
* 1 8346
+ 8351 17
= 5 8352
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 8350 8357
imp 8358 89
imp 8105 7989
imp 758 8360
all 8361
all 8362
imp 8363 89
imp 8359 8364
imp 8365 89
imp 8366 89
all 8367
= 313 446
imp 8369 89
all 8370
imp 8371 89
= 59 590
imp 8373 89
all 8374
imp 8375 89
imp 1322 8376
imp 326 8377
all 8378
* 638 590
s 8380
= 169 8381
imp 8382 89
all 8383
imp 8384 89
* 1 8381
+ 8386 17
= 5 8387
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
imp 8385 8392
imp 8393 89
= 590 800
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
imp 797 8399
imp 8400 89
= 112 800
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
imp 797 8406
imp 8407 89
imp 8401 8408
imp 948 8409
all 8410
all 8411
imp 8412 89
imp 8394 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
imp 1322 8418
imp 8379 8419
imp 8372 8420
= 313 590
imp 8422 89
all 8423
imp 8424 89
= 59 597
imp 8426 89
all 8427
imp 8428 89
imp 361 8429
imp 326 8430
all 8431
= 5 7545
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
imp 7544 8437
imp 8438 89
= 597 7024
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
imp 7022 8444
imp 8445 89
= 112 7024
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
imp 7022 8451
imp 8452 89
imp 8446 8453
imp 589 8454
all 8455
all 8456
imp 8457 89
imp 8439 8458
imp 8459 89
imp 8460 89
all 8461
imp 8462 89
imp 7928 8463
imp 8432 8464
imp 8425 8465
all 8466
= 765 599
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
imp 596 8472
imp 8473 89
imp 8474 613
imp 589 8475
all 8476
all 8477
imp 8478 89
imp 585 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
imp 361 8484
imp 578 8485
imp 571 8486
all 8487
all 8488
spec 629 5 1310
spec 8489 112 8490
spec 8467 17 8491
spec 8421 1 8492
mp 441 8493 1310
= 8 597
imp 8495 89
all 8496
imp 8497 89
imp 8498 8376
imp 326 8499
spec 8500 1 1310
mp 326 8501 1310
= 128 590
imp 8503 89
all 8504
imp 8505 89
= 25 446
imp 8507 89
all 8508
imp 8509 89
imp 7774 108
imp 8510 8511
spec 125 1 1310
spec 124 112 8513
spec 8512 446 8514
mp 445 8515 1310
mp 8506 8516 1310
mp 7928 8502 8517
intro 8518
intro 8519
gen 8520
mp 453 8494 8521
= 4512 127
imp 8523 89
all 8524
imp 8525 89
imp 6150 108
imp 7171 8527
spec 124 590 8513
spec 8528 112 8529
* 636 597
s 8531
= 7 8532
imp 8533 89
all 8534
imp 8535 89
* 1 8532
+ 8537 5
= 765 8538
imp 8539 89
all 8540
imp 8541 89
imp 8542 89
imp 8536 8543
imp 8544 89
= 8 765
imp 8546 89
all 8547
imp 8548 89
imp 8545 8549
= 8 798
imp 8551 89
all 8552
imp 8553 89
imp 807 8554
all 8555
= 8 1036
imp 8557 89
all 8558
imp 8559 89
imp 7533 8560
all 8561
all 8562
spec 634 590 1310
spec 8563 446 8564
spec 8556 17 8565
spec 8550 1 8566
mp 6970 8567 1310
mp 8498 8530 8568
mp 8526 8569 1310
mp 445 8522 8570
imp 7054 8408
imp 5547 8572
all 8573
all 8574
imp 8575 89
all 8576
imp 8577 89
spec 8576 1 1310
= 5 446
imp 8580 89
= 740 597
imp 8582 89
all 8583
imp 8584 89
= 590 7646
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
imp 7645 8590
imp 8591 89
= 127 7646
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
imp 7645 8597
imp 8598 89
imp 8592 8599
imp 8585 8600
= 446 7024
imp 8602 89
all 8603
imp 8604 89
imp 8605 89
imp 7022 8606
imp 8607 89
imp 8446 8608
imp 1116 8609
all 8610
spec 8611 5 1310
spec 8601 1 8612
mp 758 8613 1310
* 380 1036
s 8615
= 7 8616
imp 8617 89
all 8618
imp 8619 89
* 1 8616
+ 8621 5
= 1179 8622
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
imp 8620 8627
imp 8628 89
imp 8629 8592
imp 8585 8630
imp 7078 8446
imp 1116 8632
all 8633
spec 8634 5 1310
spec 8631 1 8635
mp 758 8636 1310
mp 7031 8637 1310
mp 8105 8614 8638
intro 8639
spec 7174 446 7175
spec 7181 446 7182
mp 852 8642 1310
mp 4703 8641 8643
mp 8581 8644 1310
mp 758 8640 8645
mp 7989 1310 8646
intro 8647
* 6 765
s 8649
= 169 8650
imp 8651 89
all 8652
imp 8653 89
* 1 8650
+ 8655 17
= 127 8656
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
imp 8654 8661
imp 8662 89
subst 4574 5 446 1310 4759
* 848 798
s 8665
= 7 8666
imp 8667 89
all 8668
imp 8669 89
* 1 8666
+ 8671 5
= 1036 8672
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
imp 8670 8677
imp 8678 89
* 1022 765
s 8680
= 7 8681
imp 8682 89
all 8683
imp 8684 89
* 1 8681
+ 8686 5
= 127 8687
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
imp 8685 8692
imp 8693 89
= 637 8666
imp 8695 89
all 8696
imp 8697 89
+ 8671 127
= 1036 8699
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
imp 8698 8704
imp 8705 89
* 1022 1036
s 8707
= 1046 8708
imp 8709 89
all 8710
imp 8711 89
* 1 8708
+ 8713 446
= 1179 8714
imp 8715 89
all 8716
imp 8717 89
imp 8718 89
imp 8712 8719
imp 8720 89
= 7 8708
imp 8722 89
all 8723
imp 8724 89
+ 8713 5
= 1179 8726
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
imp 8725 8731
imp 8732 89
imp 8733 5778
imp 8721 8734
* 1222 1179
s 8736
= 169 8737
imp 8738 89
all 8739
imp 8740 89
* 1 8737
+ 8742 17
= 1084 8743
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
imp 8741 8748
imp 8749 89
= 7 8737
imp 8751 89
all 8752
imp 8753 89
+ 8742 5
= 1084 8755
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
imp 8754 8760
imp 8761 89
imp 8762 104
imp 8750 8763
all 8764
* 380 1084
s 8766
= 169 8767
imp 8768 89
all 8769
imp 8770 89
* 1 8767
+ 8772 17
= 1047 8773
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
imp 8771 8778
imp 8779 89
= 7 8767
imp 8781 89
all 8782
imp 8783 89
+ 8772 5
= 1047 8785
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
imp 8784 8790
imp 8791 89
imp 8792 104
imp 8780 8793
all 8794
all 8795
= 1076 540
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
imp 538 8801
imp 8802 89
= 1076 692
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
imp 691 8808
imp 8809 89
imp 8810 104
imp 8803 8811
all 8812
all 8813
all 8814
spec 705 798 1310
spec 8815 765 8816
spec 8796 446 8817
spec 8765 112 8818
spec 8735 1 8819
mp 8706 8820 1310
mp 8679 8821 1310
subst 8694 112 1 8822 1310
intro 8823
* 6 1036
s 8825
= 169 8826
imp 8827 89
all 8828
imp 8829 89
* 1 8826
+ 8831 17
= 1179 8832
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
imp 8830 8837
imp 8838 89
subst 5258 446 5 8664 5319
subst 8839 5 446 8840 1310
mp 8679 8824 8841
subst 8663 446 5 8664 8842
mp 7989 1310 8843
intro 8844
mp 8581 8648 8845
intro 8846
dne 8847
intro 8848
intro 8849
gen 8850
gen 8851
mp 8341 8579 8852
intro 8853
intro 8854
mp 8363 1310 1310
intro 8856
intro 8857
mp 8365 1310 8858
intro 8859
dne 8860
mp 8363 8855 8861
intro 8862
mp 8359 1310 1310
intro 8864
intro 8865
mp 8365 1310 8866
intro 8867
dne 8868
mp 8359 8863 8869
intro 8870
mp 8366 8871 1310
mp 8578 1310 8872
intro 8873
gen 8874
mp 8368 8571 8875
intro 8876
dne 8877
mp 8344 1310 8878
intro 8879
gen 8880
mp 8320 8337 8881
intro 8882
dne 8883
mp 8318 1310 8884
intro 8885
gen 8886
mp 8231 8307 8887
intro 8888
dne 8889
intro 8890
= 25 168
imp 8892 89
all 8893
imp 8894 89
imp 186 108
imp 8895 8896
spec 124 193 8513
spec 8897 17 8898
spec 102 1 1310
mp 102 8899 8900
mp 501 8901 1310
mp 361 8891 8902
intro 8903
intro 8904
gen 8905
mp 8255 8306 8906
mp 8234 8242 8907
intro 8908
intro 8909
intro 8910
gen 8911
gen 8912
gen 8913
gen 8914
mp 739 8221 8915
intro 8916
+ 548 5
= 8918 446
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
imp 691 8923
imp 8924 89
+ 548 17
= 8926 446
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
imp 538 8931
imp 8932 89
= 740 8346
imp 8934 89
all 8935
imp 8936 89
* 8346 1
+ 8938 112
= 8939 590
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
imp 8937 8944
imp 8945 89
= 7 8346
imp 8947 89
all 8948
imp 8949 89
+ 8938 5
= 8951 590
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
imp 8950 8956
imp 8957 89
imp 8958 5637
imp 8946 8959
* 8381 1
+ 8961 17
= 8962 597
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 8385 8967
imp 8968 89
= 7 8381
imp 8970 89
all 8971
imp 8972 89
+ 8961 5
= 8974 597
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
imp 8973 8979
imp 8980 89
imp 8981 104
imp 8969 8982
all 8983
= 662 765
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
imp 661 8989
imp 8990 89
= 386 765
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
imp 384 8996
imp 8997 89
imp 8998 104
imp 8991 8999
all 9000
all 9001
spec 681 127 1310
spec 9002 263 9003
spec 8984 5 9004
spec 8960 1 9005
+ 8351 5
= 590 9007
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
imp 8950 9012
imp 9013 89
imp 9014 8958
* 592 1
+ 9016 5
= 9017 597
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
imp 596 9022
imp 9023 89
imp 606 9024
all 9025
= 765 270
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
imp 268 9031
imp 9032 89
= 400 765
imp 9034 89
all 9035
imp 9036 89
imp 9037 89
imp 268 9038
imp 9039 89
imp 9033 9040
all 9041
all 9042
spec 686 127 1310
spec 9043 112 9044
spec 9026 17 9045
spec 9015 5 9046
mp 547 9047 1310
mp 8933 9006 9048
spec 9015 1 9046
mp 699 9050 1310
mp 8925 9049 9051
intro 9052
intro 9053
gen 9054
gen 9055
gen 9056
gen 9057
gen 9058
mp 706 8917 9059
intro 9060
mp 268 1310 1310
intro 9062
intro 9063
mp 276 1310 9064
intro 9065
dne 9066
mp 268 1310 9067
mp 274 1310 1310
intro 9069
intro 9070
mp 276 1310 9071
intro 9072
dne 9073
spec 8928 1 1310
* 506 5
+ 9076 17
= 9077 1
subst 5323 127 270 1310 5435
= 9077 42
= 548 539
spec 66 264 1310
spec 9081 1 9082
refl 400
law 9084
subst 9080 399 269 9083 9085
subst 9078 270 127 9079 9086
mp 401 9075 9087
intro 9088
mp 8930 1310 9089
intro 9090
gen 9091
mp 273 9074 9092
intro 9093
dne 9094
mp 404 9068 9095
intro 9096
intro 9097
gen 9098
gen 9099
gen 9100
gen 9101
mp 687 9061 9102
intro 9103
imp 648 89
all 9105
+ 643 17
= 644 9107
= 5065 5029
= 127 112
imp 9109 9110
spec 5419 17 5420
spec 9111 643 9112
+ 5779 127
= 9114 1
+ 5765 112
+ 5779 112
= 9116 9117
imp 361 5637
imp 121 9119
spec 214 5 1310
spec 9120 1 9121
= 740 638
imp 9123 89
all 9124
imp 9125 89
= 637 848
imp 9127 89
all 9128
imp 9129 89
+ 952 112
= 9131 590
+ 5765 127
= 9133 590
imp 9134 204
imp 9132 9135
imp 9130 9136
= 1046 1022
imp 9138 89
all 9139
imp 9140 89
+ 1120 127
= 9142 597
* 848 1
+ 9144 446
= 9145 597
imp 9146 204
imp 9143 9147
imp 9141 9148
all 9149
= 3187 1222
imp 9151 89
all 9152
imp 9153 89
+ 1460 446
= 9155 765
* 1022 1
+ 9157 17
= 9158 765
imp 9159 204
imp 9156 9160
imp 9154 9161
all 9162
all 9163
= 637 1187
imp 9165 89
all 9166
imp 9167 89
+ 1223 112
= 9169 798
* 1222 1
+ 9171 17
= 9172 798
imp 9173 204
imp 9170 9174
imp 9168 9175
all 9176
all 9177
all 9178
= 644 1036
= 647 1036
imp 9181 204
imp 9180 9182
imp 642 9183
all 9184
all 9185
all 9186
all 9187
spec 656 446 1310
spec 9188 127 9189
spec 9179 17 9190
spec 9164 112 9191
spec 9150 1 9192
spec 9137 5 9193
mp 9126 9194 1310
mp 648 9195 1310
mp 645 9196 1310
mp 108 9122 9197
= 1046 848
imp 9199 89
all 9200
imp 9201 89
= 9114 590
= 9116 590
imp 9204 361
imp 9203 9205
imp 9202 9206
= 3187 1022
imp 9208 89
all 9209
imp 9210 89
+ 1120 446
= 9212 597
+ 9144 127
= 9214 597
imp 9215 204
imp 9213 9216
imp 9211 9217
all 9218
= 1023 1222
imp 9220 89
all 9221
imp 9222 89
+ 1460 590
= 9224 765
imp 9225 9160
imp 9223 9226
all 9227
all 9228
spec 9179 112 9190
spec 9229 17 9230
spec 9219 5 9231
spec 9207 1 9232
mp 642 9233 1310
mp 645 9234 1310
mp 648 9235 1310
mp 204 9198 9236
subst 4574 5 1 9237 4759
subst 4764 1 5 9238 5016
refl 9107
law 9240
subst 9118 5 1 9239 9241
= 1 9131
refl 647
law 9244
subst 9243 647 446 1310 9245
subst 5307 647 9107 9242 9246
subst 9115 446 9107 9247 1310
mp 9108 9113 9248
mp 5777 1310 9249
intro 9250
gen 9251
mp 9106 1310 9252
intro 9253
dne 9254
mp 37 1310 9255
intro 9256
gen 9257
mp 665 1310 9258
intro 9259
dne 9260
intro 9261
mp 673 1310 1310
intro 9263
intro 9264
mp 675 1310 9265
intro 9266
dne 9267
mp 673 9262 9268
intro 9269
mp 384 1310 1310
intro 9271
intro 9272
mp 675 1310 9273
intro 9274
dne 9275
mp 384 9270 9276
intro 9277
mp 676 9278 1310
intro 9279
mp 666 1310 1310
intro 9281
intro 9282
mp 668 1310 9283
intro 9284
dne 9285
mp 666 9280 9286
intro 9287
mp 661 1310 1310
intro 9289
intro 9290
mp 668 1310 9291
intro 9292
dne 9293
mp 661 9288 9294
intro 9295
mp 669 9296 1310
intro 9297
intro 9298
gen 9299
gen 9300
gen 9301
gen 9302
mp 682 9104 9303
intro 9304
s 9114
+ 9306 1
= 9307 9114
imp 9308 89
all 9309
imp 9310 89
spec 181 644 1310
+ 9131 1
= 9313 9114
imp 9314 89
all 9315
imp 9316 89
= 9307 9131
imp 9318 89
all 9319
imp 9320 89
+ 6326 446
s 9322
+ 9323 1
* 848 17
+ 9325 127
= 9324 9326
imp 9327 89
all 9328
imp 9329 89
+ 9326 1
= 9331 5
imp 9332 89
all 9333
imp 9334 89
= 9324 5
imp 9336 89
all 9337
imp 9338 89
imp 9335 9339
imp 9330 9340
* 1022 127
+ 9342 590
s 9343
+ 9344 1
= 9345 17
imp 9346 89
all 9347
imp 9348 89
= 9345 5
imp 9350 89
all 9351
imp 9352 89
imp 108 9353
imp 9349 9354
all 9355
s 644
spec 125 9357 1310
spec 9356 647 9358
spec 9341 644 9359
+ 5779 638
+ 9361 1
= 9362 9131
imp 9363 89
all 9364
imp 9365 89
= 9307 9361
imp 9367 89
all 9368
imp 9369 89
+ 6326 848
= 9324 9371
imp 9372 89
all 9373
imp 9374 89
+ 9371 1
= 9376 5
imp 9377 89
all 9378
imp 9379 89
imp 9380 9339
imp 9375 9381
+ 643 636
spec 9356 9383 9358
spec 9382 647 9384
+ 5779 636
+ 9386 1
= 9387 9361
imp 9388 89
all 9389
imp 9390 89
= 9307 9386
imp 9392 89
all 9393
imp 9394 89
+ 6326 638
= 9324 9396
imp 9397 89
all 9398
imp 9399 89
+ 9396 1
= 9401 5
imp 9402 89
all 9403
imp 9404 89
imp 9405 9339
imp 9400 9406
+ 643 380
spec 9356 9408 9358
spec 9407 9383 9409
= 9357 9408
= 9306 1
imp 9412 9339
spec 110 9357 1310
spec 9413 9408 9414
= 1 9386
addS 643 112
law 9417
refl 9408
law 9419
subst 9416 9408 9357 9418 9420
mp 9411 9415 9421
mp 9395 9410 9422
+ 5779 1
= 9424 5779
imp 9425 89
all 9426
imp 9427 89
+ 6326 1
= 9429 6326
imp 9430 89
all 9431
imp 9432 89
+ 6326 5
= 9401 9434
imp 9435 89
all 9436
imp 9437 89
imp 1317 9438
imp 9433 9439
+ 9342 1
= 9441 9342
imp 9442 89
all 9443
imp 9444 89
+ 9342 17
+ 9446 1
+ 9342 5
= 9447 9448
imp 9449 89
all 9450
imp 9451 89
imp 108 9452
imp 9445 9453
all 9454
+ 7348 1
= 9456 112
imp 9457 89
all 9458
imp 9459 89
+ 7348 17
+ 9461 1
= 9462 135
imp 9463 89
all 9464
imp 9465 89
imp 108 9466
imp 9460 9467
all 9468
all 9469
spec 144 643 1310
spec 9470 643 9471
spec 9455 380 9472
spec 9440 636 9473
spec 92 643 1310
mp 9428 9474 9475
mp 642 9476 1310
mp 9391 9423 9477
mp 9370 9385 9478
+ 952 1
= 9480 9131
imp 9481 89
all 9482
imp 9483 89
= 9362 952
imp 9485 89
all 9486
imp 9487 89
= 9376 9325
imp 9489 89
all 9490
imp 9491 89
+ 9325 1
= 9493 5
imp 9494 89
all 9495
imp 9496 89
imp 9497 9380
imp 9492 9498
+ 9342 1022
+ 9500 1
= 9501 17
imp 9502 89
all 9503
imp 9504 89
= 9501 5
imp 9506 89
all 9507
imp 9508 89
imp 108 9509
imp 9505 9510
all 9511
spec 125 9383 1310
spec 9512 646 9513
spec 9499 647 9514
* 638 168
+ 9516 1
= 9517 952
imp 9518 89
all 9519
imp 9520 89
= 9362 9516
imp 9522 89
all 9523
imp 9524 89
* 848 380
= 9376 9526
imp 9527 89
all 9528
imp 9529 89
+ 9526 1
= 9531 5
imp 9532 89
all 9533
imp 9534 89
imp 9535 9380
imp 9530 9536
* 636 6
spec 9512 9538 9513
spec 9537 646 9539
= 9383 9538
= 9361 1
imp 9542 9380
spec 110 9383 1310
spec 9543 9538 9544
= 1 9516
mulS 636 5
law 9547
refl 9538
law 9549
subst 9546 9538 9383 9548 9550
mp 9541 9545 9551
mp 9525 9540 9552
= 9531 1120
imp 9554 89
all 9555
imp 9556 89
imp 6154 9557
imp 6325 9558
= 1023 1022
imp 9560 89
all 9561
imp 9562 89
+ 1536 1
= 9564 1460
imp 9565 89
all 9566
imp 9567 89
imp 108 9568
imp 9563 9569
all 9570
= 2147 112
imp 9572 89
all 9573
imp 9574 89
* 1222 17
+ 9576 1
= 9577 148
imp 9578 89
all 9579
imp 9580 89
imp 108 9581
imp 9575 9582
all 9583
all 9584
spec 157 636 1310
spec 9585 636 9586
spec 9571 6 9587
spec 9559 1 9588
mp 6321 9589 6360
mp 186 9590 1310
mp 9521 9553 9591
mp 9488 9515 9592
= 647 647
spec 9482 17 1310
mp 9594 9595 9245
intro 9596
mp 9484 9593 9597
mp 9366 9479 9598
mp 9321 9360 9599
= 647 644
= 9131 1
imp 9602 9335
spec 110 647 1310
spec 9603 644 9604
= 1 9114
refl 644
law 9607
subst 9606 644 446 1310 9608
subst 9602 446 644 9609 1310
mp 9601 9605 9610
mp 9317 9600 9611
mp 9311 9312 9612
intro 9613
imp 204 89
spec 236 1 1310
spec 235 5 9616
mp 9615 9617 1310
mp 186 9614 9618
intro 9619
dne 9620
intro 9621
intro 9622
intro 9623
gen 9624
gen 9625
gen 9626
gen 9627
gen 9628
gen 9629
mp 657 9305 9630
intro 9631
+ 5 269
= 9633 127
spec 8508 269 1310
* 5 506
+ 17 9636
= 9637 1
= 25 42
spec 15 5 1310
spec 9639 269 9640
subst 9638 270 127 9079 9641
mp 9634 9635 9642
intro 9643
mp 8510 1310 9644
intro 9645
gen 9646
mp 273 9074 9647
intro 9648
dne 9649
intro 9650
gen 9651
gen 9652
gen 9653
gen 9654
mp 635 9632 9655
intro 9656
= 7 127
imp 9658 89
all 9659
imp 9660 89
* 6 446
s 9662
* 9663 1
* 8346 17
s 9665
= 9664 9666
imp 9667 89
all 9668
imp 9669 89
imp 9661 9670
all 9671
imp 9672 89
all 9673
imp 204 450
imp 326 9675
all 9676
* 6 590
s 9678
* 9679 1
* 6957 17
s 9681
= 9680 9682
imp 9683 89
all 9684
imp 9685 89
imp 501 9686
all 9687
imp 9688 89
all 9689
imp 9690 89
imp 9677 9691
imp 441 9692
spec 520 17 1310
spec 9693 5 9694
mp 571 9695 1310
mp 578 9696 1310
+ 8351 112
= 5 9698
imp 9699 89
all 9700
imp 9701 89
imp 9702 89
imp 8937 9703
imp 9704 89
imp 774 7989
imp 758 9706
all 9707
all 9708
imp 9709 89
imp 9705 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
s 9076
* 505 446
+ 9717 17
* 9716 9718
+ 446 9719
= 9720 540
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
imp 538 9725
imp 9726 89
* 8381 112
s 9728
* 8380 597
+ 9730 127
* 9729 9731
+ 597 9732
= 9733 599
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
imp 596 9738
imp 9739 89
imp 606 9740
imp 589 9741
all 9742
all 9743
imp 9744 89
imp 9727 9745
imp 9746 89
s 399
* 263 127
+ 9749 5
* 9748 9750
+ 127 9751
spec 9713 9752 1310
= 25 505
imp 9754 89
all 9755
imp 9756 89
imp 121 7180
spec 175 5 1310
spec 9758 263 9759
= 128 505
imp 9761 89
all 9762
imp 9763 89
= 25 127
imp 9765 89
all 9766
imp 9767 89
= 113 446
imp 9769 89
all 9770
imp 9771 89
imp 7774 121
imp 9772 9773
= 128 17
imp 9775 89
all 9776
imp 9777 89
imp 108 710
imp 9778 9779
all 9780
spec 125 5 1310
spec 9781 112 9782
spec 9774 263 9783
mp 9768 9784 1310
+ 6856 1
= 9786 505
imp 9787 89
all 9788
imp 9789 89
= 128 6856
imp 9791 89
all 9792
imp 9793 89
* 51 446
= 3100 9795
imp 9796 89
all 9797
imp 9798 89
+ 9795 1
= 9800 5
imp 9801 89
all 9802
imp 9803 89
imp 9804 7774
imp 9799 9805
= 1030 17
imp 9807 89
all 9808
imp 9809 89
imp 108 7781
imp 9810 9811
all 9812
spec 125 112 1310
spec 9813 1993 9814
spec 9806 263 9815
= 112 1993
imp 5778 7774
spec 110 112 1310
spec 9818 1993 9819
= 1 6856
spec 56 112 1310
refl 1993
law 9823
subst 9821 1993 112 9822 9824
mp 9817 9820 9825
mp 9794 9816 9826
= 128 127
imp 9828 89
all 9829
imp 9830 89
= 9800 643
imp 9832 89
all 9833
imp 9834 89
imp 7774 9835
imp 5903 9836
= 313 638
imp 9838 89
all 9839
imp 9840 89
+ 1991 1
= 9842 952
imp 9843 89
all 9844
imp 9845 89
imp 108 9846
imp 9841 9847
all 9848
= 9842 148
imp 9850 89
all 9851
imp 9852 89
imp 108 9853
imp 571 9854
all 9855
all 9856
spec 157 51 1310
spec 9857 168 9858
spec 9849 112 9859
spec 9837 112 9860
mp 5899 9861 5912
spec 92 112 1310
mp 9831 9862 9863
mp 9790 9827 9864
mp 9764 9785 9865
mp 9757 9760 9866
mp 538 1310 9867
* 1 9750
+ 9869 127
* 9870 264
+ 9871 5
= 9752 9872
spec 9722 9870 1310
s 548
* 9875 9718
+ 446 9876
* 1 9718
+ 9878 446
* 9879 506
+ 9880 17
= 9877 9881
s 8938
* 8345 590
+ 9884 5
* 9883 9885
+ 590 9886
* 1 9885
+ 9888 590
* 9889 8346
+ 9890 5
= 9887 9891
all 9892
s 8961
* 8380 17
+ 9895 5
* 9894 9896
+ 17 9897
* 1 9896
+ 9899 17
* 9900 8381
+ 9901 5
= 9898 9902
all 9903
all 9904
spec 533 263 1310
spec 9905 127 9906
spec 9893 5 9907
spec 9882 1 9908
mp 9873 9874 9909
intro 9910
mp 9724 9868 9911
intro 9912
mp 9727 1310 9913
= 9016 9732
imp 9915 89
all 9916
imp 9917 89
* 7508 1
= 9919 5
imp 9920 89
all 9921
imp 9922 89
= 4485 7545
imp 9924 89
all 9925
imp 9926 89
imp 9927 89
imp 7544 9928
imp 9929 89
imp 9923 9930
imp 7552 9931
+ 9884 112
* 9666 9933
= 169 7554
imp 9935 89
all 9936
imp 9937 89
+ 7559 17
= 798 9939
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
imp 9938 9944
imp 9945 89
* 7554 1
= 9947 5
imp 9948 89
all 9949
imp 9950 89
+ 798 5
= 9952 9939
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
imp 9938 9957
imp 9958 89
imp 9951 9959
imp 9946 9960
all 9961
= 169 8113
imp 9963 89
all 9964
imp 9965 89
+ 8118 17
= 1036 9967
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
imp 9966 9972
imp 9973 89
* 8113 1
= 9975 5
imp 9976 89
all 9977
imp 9978 89
+ 1036 5
= 9980 9967
imp 9981 89
all 9982
imp 9983 89
imp 9984 89
imp 9966 9985
imp 9986 89
imp 9979 9987
imp 9974 9988
all 9989
all 9990
= 1179 540
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
imp 538 9996
imp 9997 89
+ 1179 5
= 9999 540
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
imp 538 10004
imp 10005 89
imp 552 10006
imp 9998 10007
all 10008
all 10009
all 10010
spec 566 590 1310
spec 10011 446 10012
spec 9991 5 10013
spec 9962 1 10014
spec 9932 9934 10015
mp 606 10016 1310
= 9016 9729
imp 10018 89
all 10019
imp 10020 89
* 848 597
s 10022
* 10023 127
s 10024
= 9919 10025
imp 10026 89
all 10027
imp 10028 89
* 10025 5
= 9919 10030
imp 10031 89
all 10032
imp 10033 89
imp 10029 10034
= 9947 17
imp 10036 89
all 10037
imp 10038 89
= 9947 69
imp 10040 89
all 10041
imp 10042 89
imp 10039 10043
all 10044
spec 346 9663 1310
spec 10045 9666 10046
spec 10035 9933 10047
= 7 590
imp 10049 89
all 10050
imp 10051 89
* 6 597
s 10053
* 10054 1
= 10055 10025
imp 10056 89
all 10057
imp 10058 89
imp 10052 10059
spec 10060 5 1310
mp 589 10061 1310
mp 10021 10048 10062
mp 9918 10017 10063
intro 10064
intro 10065
gen 10066
gen 10067
mp 9744 9914 10068
intro 10069
mp 9747 9753 10070
intro 10071
mp 9715 1310 10072
intro 10073
gen 10074
mp 9674 9697 10075
intro 10076
dne 10077
intro 10078
intro 10079
intro 10080
gen 10081
gen 10082
gen 10083
gen 10084
mp 630 9657 10085
intro 10086
mp 538 1310 1310
intro 10088
intro 10089
mp 546 1310 10090
intro 10091
dne 10092
mp 538 1310 10093
mp 544 1310 1310
intro 10095
intro 10096
mp 546 1310 10097
intro 10098
dne 10099
+ 590 17
= 10101 9698
imp 10102 89
all 10103
imp 10104 89
= 8938 17
imp 10106 89
all 10107
+ 8386 127
= 4619 10109
imp 10110 89
all 10111
imp 10112 89
* 8 8346
+ 10114 112
= 10101 10115
spec 10111 8 1310
* 18 8381
+ 10118 127
= 5029 10119
* 5 8346
+ 10121 112
subst 5144 590 10122 1310 5253
* 17 8381
+ 10124 127
+ 10125 1
= 10126 10119
* 8381 5
= 1 10128
refl 8938
law 10130
subst 10129 8938 17 1310 10131
subst 5781 17 8938 10132 5789
+ 10125 10128
= 10134 1
* 127 446
* 1 10136
* 5 10136
+ 1630 112
+ 10138 10139
+ 5 10140
+ 5255 10141
+ 10137 10142
+ 1 10143
= 1 10119
= 10119 1
+ 10138 1630
+ 5 10147
+ 5255 10148
+ 10137 10149
+ 1 10150
+ 10151 112
* 446 590
* 5 10153
* 17 10153
+ 10155 1632
+ 17 10156
+ 4390 10157
+ 10154 10158
+ 5 10159
+ 10160 127
= 10161 1
+ 10150 112
+ 1 10163
+ 10159 127
+ 5 10165
= 10166 8
= 10165 1
+ 10149 112
+ 10137 10169
+ 10158 127
+ 10154 10171
+ 10154 1
= 10172 10173
= 10171 1
+ 10148 112
+ 5255 10176
+ 10157 127
+ 4390 10178
+ 4390 1
= 10179 10180
= 10178 1
+ 10147 112
+ 5 10183
+ 10156 127
+ 17 10185
= 10186 25
+ 10156 1
+ 1632 1
+ 10155 10189
= 10188 10190
* 590 597
* 112 10192
+ 10193 5
+ 10194 1
+ 10193 8
= 10195 10196
all 10197
spec 23 10138 1310
spec 10198 1630 10199
spec 10191 112 10200
refl 10184
law 10202
subst 10187 10183 10140 10201 10203
+ 10157 1
+ 17 10188
= 10205 10206
+ 112 8
= 159 10208
all 10209
spec 23 5 1310
spec 10210 10147 10211
spec 10207 112 10212
subst 10182 10184 10141 10204 10213
refl 10177
law 10215
subst 10181 10176 10141 10214 10216
+ 10158 1
+ 4390 10205
= 10218 10219
+ 1573 5
+ 10221 1
+ 1573 8
= 10222 10223
all 10224
spec 23 5255 1310
spec 10225 10148 10226
spec 10220 112 10227
subst 10175 10177 10142 10217 10228
refl 10170
law 10230
subst 10174 10169 10142 10229 10231
+ 10159 1
+ 10154 10218
= 10233 10234
* 17 10192
+ 10236 5
+ 10237 1
+ 10236 8
= 10238 10239
all 10240
spec 23 10137 1310
spec 10241 10149 10242
spec 10235 112 10243
subst 10168 10170 10143 10232 10244
refl 10164
law 10246
subst 10167 10163 10143 10245 10247
+ 10160 1
+ 5 10233
= 10249 10250
spec 23 1 1310
spec 22 10150 10252
spec 10251 112 10253
subst 10162 10164 10144 10248 10254
= 10119 5065
= 10118 1
+ 10136 446
+ 51 10258
* 13 10259
+ 5 17
+ 10153 590
+ 51 10262
* 10261 10263
= 10264 1
+ 10137 5255
+ 1 10266
+ 10267 10148
+ 10154 4390
+ 5 10269
+ 10270 10157
= 10271 1
+ 10266 10148
+ 1 10273
+ 10269 10157
+ 5 10275
= 10276 8
+ 10269 1
+ 10154 10180
= 10278 10279
spec 10241 5255 10242
spec 10280 10148 10281
refl 10274
law 10283
subst 10277 10273 10150 10282 10284
+ 10270 1
+ 5 10278
= 10286 10287
spec 22 10266 10252
spec 10288 10148 10289
subst 10272 10274 10151 10285 10290
* 1 10259
* 5 10259
+ 10292 10293
* 5 10263
* 17 10263
+ 10295 10296
= 10297 1
+ 10267 10293
+ 10270 10296
= 10300 10286
= 10296 1
* 5 51
* 5 10258
+ 10303 10304
* 17 51
* 17 10262
+ 10306 10307
= 10308 1
+ 5 10304
+ 17 10307
= 10311 25
+ 10153 1
* 17 10313
+ 10155 70
= 10314 10315
* 112 8
+ 148 335
= 10317 10318
all 10319
spec 74 5 1310
spec 10320 10136 10321
spec 10316 446 10322
refl 10310
law 10324
subst 10312 10304 10147 10323 10325
+ 1 10307
= 10308 10327
spec 53 5 1310
refl 10305
law 10330
subst 10328 10303 5 10329 10331
subst 10309 10310 10148 10326 10332
* 17 313
+ 10306 70
= 10334 10335
spec 10320 51 10321
spec 10336 10258 10337
subst 10302 10305 10148 10333 10338
refl 10299
law 10340
subst 10301 10293 10148 10339 10341
+ 1 10296
= 10297 10343
= 10295 1
* 1 10258
+ 52 10346
* 5 10262
+ 10303 10348
= 10349 1
+ 1 10346
+ 5 10348
= 10352 8
* 5 10313
+ 10154 59
= 10354 10355
spec 74 1 1310
spec 73 10136 10357
spec 10356 446 10358
refl 10351
law 10360
subst 10353 10346 10266 10359 10361
+ 1 10348
= 10349 10363
spec 53 1 1310
refl 10347
law 10366
subst 10364 52 1 10365 10367
subst 10350 10351 10267 10362 10368
* 5 313
+ 10303 59
= 10370 10371
spec 73 51 10357
spec 10372 10258 10373
subst 10345 10347 10267 10369 10374
refl 10294
law 10376
subst 10344 10292 10267 10375 10377
subst 10298 10299 10268 10342 10378
* 10261 1
+ 59 70
= 10380 10381
spec 80 1 1310
spec 79 5 10383
spec 10382 10259 10384
subst 10265 10294 10268 10379 10385
subst 10265 10268 10151 10291 10386
* 13 8346
* 10261 8381
= 10389 10380
= 8381 1
+ 10258 51
+ 10262 51
= 10393 1
+ 51 446
+ 10136 10395
+ 10153 313
+ 51 10313
= 10397 10398
+ 10192 8
+ 10192 1
+ 5 10401
= 10400 10402
all 10403
spec 34 10136 1310
spec 10404 51 10405
spec 10399 446 10406
+ 446 51
+ 10136 10408
+ 590 51
+ 10153 10410
= 10411 10313
+ 1 590
= 1030 10413
spec 15 446 1310
spec 10414 51 10415
refl 10409
law 10417
subst 10412 10408 10395 10416 10418
+ 10262 1
+ 10153 1030
= 10420 10421
+ 10192 5
+ 10423 1
= 10424 10400
all 10425
spec 23 10136 1310
spec 10426 446 10427
spec 10422 51 10428
subst 10394 10409 10396 10419 10429
subst 10394 10396 10259 10407 10430
s 10258
= 1 10393
+ 10258 0
s 10434
+ 10262 0
s 10436
= 10437 193
add0 10258
law 10439
refl 10435
law 10441
subst 10438 10434 10258 10440 10442
addS 10258 0
law 10444
subst 10394 10435 10432 10443 10445
refl 10392
law 10447
subst 10433 10392 10432 10446 10448
= 8381 193
= 8380 1
+ 51 127
* 10452 446
* 10395 590
= 10454 1
+ 446 10136
spec 10414 10136 10415
+ 9795 10136
+ 4505 10153
+ 1 10153
= 10459 10460
spec 56 446 1310
refl 10458
law 10463
subst 10461 9795 446 10462 10464
* 10395 1
* 446 1
+ 55 10467
= 10466 10468
spec 2016 127 2017
spec 10469 446 10470
subst 10455 10458 10456 10465 10471
subst 10455 10456 10258 10457 10472
= 8380 1605
= 638 1
= 3100 3171
spec 15 127 1310
spec 10476 51 10477
= 1 10408
= 10408 1
+ 446 0
s 10481
= 10482 193
add0 127
law 10484
refl 5073
law 10486
subst 10483 5072 127 10485 10487
addS 127 0
law 10489
subst 10480 5073 636 10488 10490
refl 5069
law 10492
subst 10479 5069 636 10491 10493
subst 10475 5069 10452 10478 10494
refl 8345
law 10496
subst 10474 636 10452 10495 10497
subst 10451 10453 10258 10473 10498
refl 8346
law 10500
subst 10450 8345 10258 10499 10501
subst 10391 10432 10392 10449 10502
subst 10391 10392 10259 10431 10503
refl 10388
law 10505
subst 10390 8346 10259 10504 10506
= 10118 8386
spec 9639 1 9640
refl 10114
law 10510
subst 10508 8 13 10509 10511
subst 10257 10388 10260 10507 10512
subst 10257 10260 10151 10387 10513
refl 10115
law 10515
subst 10256 10114 10151 10514 10516
subst 10146 10152 10144 10255 10517
subst 10145 10115 10144 10518 10516
+ 10141 10267
+ 1632 127
+ 10155 10521
+ 17 10522
+ 10523 10270
= 10524 1
+ 5255 10140
+ 10137 10526
+ 1 10527
+ 5 10528
+ 4390 10522
+ 10154 10530
+ 5 10531
+ 17 10532
= 10533 1
+ 5 10527
+ 1 10535
+ 17 10531
+ 5 10537
= 10538 8
= 10537 1
+ 5 10526
+ 10137 10541
+ 17 10530
+ 10154 10543
= 10544 10173
+ 17 10180
+ 4390 25
= 10546 10547
+ 5 113
= 10208 10549
all 10550
spec 34 5 1310
spec 10551 5255 10552
spec 10548 10140 10553
refl 10542
law 10555
subst 10545 10541 10142 10554 10556
+ 17 10173
+ 10154 25
= 10558 10559
spec 10551 10137 10552
spec 10560 10526 10561
subst 10540 10542 10143 10557 10562
refl 10536
law 10564
subst 10539 10535 10143 10563 10565
spec 10551 1 10552
spec 32 10527 10567
subst 10534 10536 10144 10566 10568
+ 10140 10267
+ 5 10570
+ 10522 10270
+ 17 10572
= 10573 25
= 10572 1
+ 5255 10139
+ 10137 10576
+ 1 10577
+ 10138 10578
+ 4390 10521
+ 10154 10580
+ 5 10581
+ 10155 10582
= 10583 1
+ 10138 10577
+ 1 10585
+ 10155 10581
+ 5 10587
= 10588 8
= 10587 1
+ 10138 10576
+ 10137 10591
+ 10155 10580
+ 10154 10593
= 10594 10173
+ 10155 10180
+ 10155 1
+ 4390 10597
= 10596 10598
+ 10193 1
+ 5 10600
= 10196 10601
all 10602
spec 34 10138 1310
spec 10603 5255 10604
spec 10599 10139 10605
refl 10592
law 10607
subst 10595 10591 10526 10606 10608
+ 10155 10173
+ 10154 10597
= 10610 10611
spec 10603 10137 10604
spec 10612 10576 10613
subst 10590 10592 10527 10609 10614
refl 10586
law 10616
subst 10589 10585 10527 10615 10617
+ 10155 8
+ 5 10597
= 10619 10620
spec 10603 1 10604
spec 10621 10577 10622
subst 10584 10586 10528 10618 10623
+ 10139 10267
+ 10138 10625
+ 10521 10270
+ 10155 10627
= 10628 10597
= 10627 1
+ 5255 112
+ 10137 10631
+ 1 10632
+ 1630 10633
+ 4390 127
+ 10154 10635
+ 5 10636
+ 1632 10637
= 10638 1
+ 1630 10632
+ 1 10640
+ 1632 10636
+ 5 10642
= 10643 8
= 10642 1
+ 1630 10631
+ 10137 10646
+ 1632 10635
+ 10154 10648
= 10649 10173
+ 1632 10180
+ 4390 10189
= 10651 10652
+ 4174 8
+ 4174 1
+ 5 10655
= 10654 10656
all 10657
spec 34 1630 1310
spec 10658 5255 10659
spec 10653 112 10660
refl 10647
law 10662
subst 10650 10646 10576 10661 10663
+ 1632 10173
+ 10154 10189
= 10665 10666
spec 10658 10137 10659
spec 10667 10631 10668
subst 10645 10647 10577 10664 10669
refl 10641
law 10671
subst 10644 10640 10577 10670 10672
+ 1632 8
+ 5 10189
= 10674 10675
spec 10658 1 10659
spec 10676 10632 10677
subst 10639 10641 10578 10673 10678
+ 112 10267
+ 1630 10680
+ 127 10270
+ 1632 10682
= 10683 10189
= 10682 1
+ 112 10266
+ 1 10686
+ 127 10269
+ 5 10688
= 10689 8
= 10688 1
+ 112 5255
+ 10137 10692
+ 127 4390
+ 10154 10694
= 10695 10173
spec 5066 5255 5067
refl 10693
law 10698
subst 10696 10692 10631 10697 10699
+ 127 10173
+ 10154 128
= 10701 10702
+ 446 8
+ 5 3100
= 10704 10705
all 10706
spec 34 112 1310
spec 10707 10137 10708
spec 10703 5255 10709
subst 10691 10693 10632 10700 10710
refl 10687
law 10712
subst 10690 10686 10632 10711 10713
+ 127 8
+ 5 128
= 10715 10716
spec 10707 1 10708
spec 10717 10266 10718
subst 10685 10687 10633 10714 10719
refl 10681
law 10721
subst 10684 10680 10633 10720 10722
+ 10521 1
+ 1632 128
= 10724 10725
+ 4174 5
+ 10727 1
= 10728 10654
all 10729
spec 23 1630 1310
spec 10730 112 10731
spec 10726 10267 10732
subst 10630 10681 10634 10723 10733
subst 10630 10634 10578 10679 10734
refl 10626
law 10736
subst 10629 10625 10578 10735 10737
+ 10522 1
+ 10155 10724
= 10739 10740
spec 10198 10139 10199
spec 10741 10267 10742
subst 10575 10626 10579 10738 10743
subst 10575 10579 10528 10624 10744
refl 10571
law 10746
subst 10574 10570 10528 10745 10747
+ 10523 1
+ 17 10739
= 10749 10750
spec 10210 10140 10211
spec 10751 10267 10752
subst 10525 10571 10529 10748 10753
subst 10525 10529 10144 10569 10754
+ 10141 8938
+ 10523 10128
= 10757 10749
= 10128 1
* 10259 1
* 10263 5
= 10761 1
* 10258 1
+ 55 10763
* 10262 5
+ 244 10765
= 10766 1
+ 1 10763
+ 5 10765
= 10769 8
= 10765 1
* 10136 1
+ 10772 10467
* 10153 5
+ 10774 4397
= 10775 1
+ 10137 10467
+ 10154 4397
= 10778 10173
spec 1606 1 1607
refl 10777
law 10781
subst 10779 10467 5255 10780 10782
+ 1 4397
= 10775 10784
= 10774 1
* 127 5255
* 446 4390
= 10788 1
* 1 127
* 10790 446
* 1630 1
* 5 10467
= 10792 10793
spec 86 1 1310
spec 85 127 10795
spec 10794 446 10796
* 1977 446
* 1643 590
= 10799 1605
= 10467 5255
spec 66 127 1310
spec 10801 1 10802
refl 10798
law 10804
subst 10800 1977 10790 10803 10805
= 1 10799
* 1643 1
* 446 59
= 10808 10809
* 4397 1
* 590 59
= 10811 10812
all 10813
spec 86 127 1310
spec 10814 1 10815
spec 10810 446 10816
subst 10807 10798 10787 10817 10805
subst 10789 10798 10791 10806 10818
subst 10789 10791 10137 10797 10819
* 127 10467
* 446 4397
= 10822 10467
refl 10821
law 10824
subst 10823 10467 5255 10780 10825
* 10153 1
* 446 1588
= 10827 10828
spec 10814 446 10815
spec 10829 1 10830
subst 10786 10821 10787 10826 10831
subst 10786 10787 10137 10820 10832
refl 10773
law 10834
subst 10785 10772 10137 10833 10835
subst 10776 10777 10266 10783 10836
* 10262 1
+ 10827 1588
= 10838 10839
* 10423 1
* 10192 1
+ 10842 59
= 10841 10843
all 10844
spec 80 10136 1310
spec 10845 446 10846
spec 10840 1 10847
subst 10771 10773 10266 10837 10848
refl 10768
law 10850
subst 10770 10763 10266 10849 10851
+ 1 10765
= 10766 10853
spec 56 1 1310
refl 10764
law 10856
subst 10854 55 1 10855 10857
subst 10767 10768 10267 10852 10858
* 10263 1
+ 55 10838
= 10860 10861
spec 2016 10258 2017
spec 10862 1 10863
subst 10762 10764 10267 10859 10864
= 10128 64
subst 10866 8346 10259 10504 10131
subst 10759 10760 10267 10865 10867
refl 10756
law 10869
subst 10758 8938 10267 10868 10870
+ 1 10128
= 10134 10872
= 10125 1
= 10125 5065
= 10124 1
= 10124 70
refl 10121
law 10878
subst 10877 8346 10259 10504 10879
subst 10876 10293 10148 10339 10880
refl 10122
law 10882
subst 10875 10121 10148 10881 10883
subst 10874 10176 10141 10214 10884
+ 10122 8938
refl 10886
law 10887
subst 10873 10122 10141 10885 10888
subst 10135 10756 10520 10871 10889
subst 10135 10520 10144 10755 10890
subst 10135 10144 10115 10519 10891
subst 10127 8938 17 10133 10892
subst 10120 10122 590 10123 10893
mp 10116 10117 10894
intro 10895
mp 10113 1310 10896
intro 10897
gen 10898
mp 10108 1310 10899
intro 10900
dne 10901
mp 10105 1310 10902
intro 10903
gen 10904
mp 543 10100 10905
intro 10906
dne 10907
mp 557 10094 10908
intro 10909
intro 10910
intro 10911
gen 10912
gen 10913
gen 10914
gen 10915
gen 10916
mp 567 10087 10917
intro 10918
+ 5135 17
* 741 10920
+ 112 10921
= 10922 1
* 5 112
* 1 10924
* 1 1556
* 112 112
* 17 10927
* 1 10928
+ 17 1556
+ 5 10930
+ 10929 10931
+ 10926 10932
+ 10925 10933
+ 64 10934
* 5 10920
+ 10936 112
* 10937 636
+ 10938 17
= 1 10939
= 10939 1
+ 10929 10930
+ 10926 10942
+ 10925 10943
+ 64 10944
+ 10945 5
* 17 127
* 5 10947
* 5 1906
* 127 127
* 112 10950
* 5 10951
+ 112 1906
+ 10952 10953
+ 10949 10954
+ 10948 10955
+ 1552 10956
+ 10957 17
= 10958 1
+ 10944 5
+ 64 10960
+ 10956 17
+ 1552 10962
+ 1552 1
= 10963 10964
= 10962 1
+ 10943 5
+ 10925 10967
+ 10955 17
+ 10948 10969
+ 10948 1
= 10970 10971
= 10969 1
+ 10942 5
+ 10926 10974
+ 10954 17
+ 10949 10976
+ 10949 1
= 10977 10978
= 10976 1
+ 10930 5
+ 10929 10981
+ 10953 17
+ 10952 10983
+ 10952 1
= 10984 10985
= 10983 1
+ 5 1556
+ 17 10988
+ 112 25
+ 17 113
= 10990 10991
all 10717
spec 34 17 1310
spec 10993 5 10994
spec 10992 1556 10995
+ 1556 5
+ 17 10997
+ 1906 17
+ 112 10999
= 11000 113
+ 1906 1
+ 1 1906
= 11002 11003
spec 15 1556 1310
spec 11004 5 11005
refl 10998
law 11007
subst 11001 10997 10988 11006 11008
+ 10953 1
+ 112 11002
= 11010 11011
+ 1975 1
= 11013 10715
all 11014
spec 23 17 1310
spec 11015 1556 11016
spec 11012 5 11017
subst 10987 10998 10989 11009 11018
subst 10987 10989 10931 10996 11019
refl 10982
law 11021
subst 10986 10981 10931 11020 11022
+ 10954 1
+ 10952 11010
= 11024 11025
* 446 446
* 127 11027
* 17 11028
+ 11029 5
+ 11030 1
+ 11029 8
= 11031 11032
all 11033
spec 23 10929 1310
spec 11034 10930 11035
spec 11026 5 11036
subst 10980 10982 10932 11023 11037
refl 10975
law 11039
subst 10979 10974 10932 11038 11040
+ 10955 1
+ 10949 11024
= 11042 11043
* 17 10136
+ 11045 5
+ 11046 1
+ 11045 8
= 11047 11048
all 11049
spec 23 10926 1310
spec 11050 10942 11051
spec 11044 5 11052
subst 10973 10975 10933 11041 11053
refl 10968
law 11055
subst 10972 10967 10933 11054 11056
+ 10956 1
+ 10948 11042
= 11058 11059
* 112 446
* 17 11061
+ 11062 5
+ 11063 1
+ 11062 8
= 11064 11065
all 11066
spec 23 10925 1310
spec 11067 10943 11068
spec 11060 5 11069
subst 10966 10968 10934 11057 11070
refl 10961
law 11072
subst 10965 10960 10934 11071 11073
+ 10957 1
+ 1552 11058
= 11075 11076
+ 10997 1
+ 1556 8
= 11078 11079
all 11080
spec 23 64 1310
spec 11081 10944 11082
spec 11077 5 11083
subst 10959 10961 10935 11074 11084
= 10939 42
= 10938 1
+ 10926 17
+ 64 11088
* 11089 5058
+ 10949 112
+ 1552 11091
* 11092 10452
= 11093 1
+ 64 10925
+ 11095 10943
+ 1552 10948
+ 11097 1
+ 1552 10971
= 11098 11099
spec 11081 10925 11082
spec 11100 10943 11101
* 64 5058
* 11088 5058
+ 11103 11104
* 1552 10452
* 11091 10452
+ 11106 11107
= 11108 1
+ 11095 11104
+ 11097 11107
= 11111 11098
= 11107 1
+ 10926 10929
+ 11114 10930
+ 10949 10952
+ 11116 1
+ 10949 10985
= 11117 11118
spec 11050 10929 11051
spec 11119 10930 11120
* 10926 5058
* 17 5058
+ 11122 11123
* 10949 10452
* 112 10452
+ 11125 11126
= 11127 1
+ 11114 11123
+ 11116 11126
= 11130 11117
= 11126 1
+ 10306 1556
* 112 51
+ 11134 1906
= 11135 11003
spec 53 17 1310
refl 11133
law 11138
subst 11136 10306 17 11137 11139
* 112 313
+ 11134 335
= 11141 11142
* 127 8
+ 1591 1977
= 11144 11145
all 11146
spec 74 17 1310
spec 11147 51 11148
spec 11143 112 11149
subst 11132 11133 10930 11140 11150
refl 11129
law 11152
subst 11131 11123 10930 11151 11153
+ 1 11126
= 11127 11155
= 11125 1
* 10926 51
* 10926 112
+ 11158 11159
* 10949 51
* 10949 127
+ 11161 11162
= 11163 1
+ 10926 11159
+ 10949 11162
= 11166 10978
= 11162 1
* 1556 112
* 1 11169
* 1906 127
* 5 11171
= 11172 59
* 112 1977
= 1909 11174
spec 1595 112 1596
spec 11175 112 11176
refl 11170
law 11178
subst 11173 11169 10928 11177 11179
* 10949 1
* 5 1909
= 11181 11182
spec 85 1556 10795
spec 11183 112 11184
subst 11168 11170 10929 11180 11185
refl 11165
law 11187
subst 11167 11159 10929 11186 11188
+ 1 11162
= 11163 11190
spec 53 10926 1310
refl 11160
law 11193
subst 11191 11158 10926 11192 11194
subst 11164 11165 11114 11189 11195
* 10949 313
+ 11161 11181
= 11197 11198
* 11045 8
* 11045 5
* 11045 1
+ 11201 11202
= 11200 11203
all 11204
spec 74 10926 1310
spec 11205 51 11206
spec 11199 112 11207
subst 11157 11160 11114 11196 11208
refl 11124
law 11210
subst 11156 11122 11114 11209 11211
subst 11128 11129 11115 11154 11212
* 11091 1
+ 11181 335
= 11214 11215
* 11046 1
+ 11202 59
= 11217 11218
all 11219
spec 80 10926 1310
spec 11220 17 11221
spec 11216 5058 11222
subst 11113 11124 11115 11213 11223
subst 11113 11115 10943 11121 11224
refl 11110
law 11226
subst 11112 11104 10943 11225 11227
+ 1 11107
= 11108 11229
= 11106 1
* 64 51
* 64 112
+ 11232 11233
* 1552 51
* 1552 127
+ 11235 11236
= 11237 1
+ 64 11233
+ 1552 11236
= 11240 10964
* 1552 1
* 5 70
= 11242 11243
spec 85 5 10795
spec 11244 112 11245
refl 11239
law 11247
subst 11241 11233 10925 11246 11248
+ 1 11236
= 11237 11250
spec 53 64 1310
refl 11234
law 11253
subst 11251 11232 64 11252 11254
subst 11238 11239 11095 11249 11255
* 1552 313
+ 11235 11242
= 11257 11258
* 1556 8
* 1556 5
+ 11261 1894
= 11260 11262
all 11263
spec 74 64 1310
spec 11264 51 11265
spec 11259 112 11266
subst 11231 11234 11095 11256 11267
refl 11105
law 11269
subst 11230 11103 11095 11268 11270
subst 11109 11110 11096 11228 11271
* 11092 1
+ 11242 11214
= 11273 11274
* 10997 1
+ 1894 59
= 11276 11277
all 11278
spec 80 64 1310
spec 11279 11088 11280
spec 11275 5058 11281
subst 11094 11105 11096 11272 11282
subst 11094 11096 10945 11102 11283
* 11089 380
* 11092 636
= 11286 11273
refl 11285
law 11288
subst 11287 380 5058 5086 11289
* 1 636
= 10938 11291
= 10937 1
+ 64 10926
+ 11294 17
+ 1552 10949
+ 11296 1
+ 1552 10978
= 11297 11298
spec 11081 10926 11082
spec 11299 17 11300
= 10937 5029
= 10936 1
* 1 10988
* 5 25
+ 1552 59
= 11305 11306
spec 73 5 10357
spec 11307 1556 11308
= 10936 59
= 10920 1
= 10920 42
= 1977 10790
spec 66 112 1310
spec 11313 17 11314
refl 523
law 11316
subst 11312 430 1556 11315 11317
subst 11311 10997 10988 11006 11318
refl 526
law 11320
subst 11310 523 10988 11319 11321
subst 11303 11304 11294 11309 11322
refl 527
law 11324
subst 11302 526 11294 11323 11325
subst 11293 11295 11089 11301 11326
refl 528
law 11328
subst 11292 527 11089 11327 11329
subst 11087 11285 11090 11290 11330
subst 11087 11090 10945 11284 11331
refl 529
law 11333
subst 11086 528 10945 11332 11334
subst 10941 10946 10935 11085 11335
subst 10940 529 10935 11336 11334
+ 10929 10988
+ 10926 11338
+ 10925 11339
+ 64 11340
+ 17 11341
+ 17 1906
+ 10952 11343
+ 10949 11344
+ 10948 11345
+ 1552 11346
+ 112 11347
= 11348 1
+ 17 11340
+ 64 11350
+ 112 11346
+ 1552 11352
= 11353 10964
= 11352 1
+ 17 11339
+ 10925 11356
+ 112 11345
+ 10948 11358
= 11359 10971
= 11358 1
+ 17 11338
+ 10926 11362
+ 112 11344
+ 10949 11364
= 11365 10978
= 11364 1
+ 10929 10989
+ 112 11343
+ 10952 11369
= 11370 10985
refl 11368
law 11372
subst 11371 10989 10931 10996 11373
+ 112 10985
+ 10952 113
= 11375 11376
spec 10993 10929 10994
spec 11377 10988 11378
subst 11367 11368 10932 11374 11379
refl 11363
law 11381
subst 11366 11362 10932 11380 11382
+ 112 10978
+ 10949 113
= 11384 11385
spec 10993 10926 10994
spec 11386 11338 11387
subst 11361 11363 10933 11383 11388
refl 11357
law 11390
subst 11360 11356 10933 11389 11391
+ 112 10971
+ 10948 113
= 11393 11394
spec 10993 10925 10994
spec 11395 11339 11396
subst 11355 11357 10934 11392 11397
refl 11351
law 11399
subst 11354 11350 10934 11398 11400
+ 112 10964
+ 1552 113
= 11402 11403
spec 10993 64 10994
spec 11404 11340 11405
subst 11349 11351 10935 11401 11406
= 10922 113
= 10921 1
+ 1 1692
+ 51 11410
* 11411 10988
* 5 127
+ 5 11413
+ 51 11414
* 11415 11343
= 11416 1
+ 10925 11114
+ 64 11418
+ 10988 11419
+ 10948 11116
+ 1552 11421
+ 11343 11422
= 11423 1
+ 10929 1556
+ 10926 11425
+ 10925 11426
+ 64 11427
+ 5 11428
+ 10952 1906
+ 10949 11430
+ 10948 11431
+ 1552 11432
+ 17 11433
= 11434 1
+ 5 11427
+ 64 11436
+ 17 11432
+ 1552 11438
= 11439 10964
= 11438 1
+ 5 11426
+ 10925 11442
+ 17 11431
+ 10948 11444
= 11445 10971
= 11444 1
+ 5 11425
+ 10926 11448
+ 17 11430
+ 10949 11450
= 11451 10978
+ 17 10985
+ 10952 25
= 11453 11454
spec 10551 10929 10552
spec 11455 1556 11456
refl 11449
law 11458
subst 11452 11448 11338 11457 11459
+ 17 10978
+ 10949 25
= 11461 11462
spec 10551 10926 10552
spec 11463 11425 11464
subst 11447 11449 11339 11460 11465
refl 11443
law 11467
subst 11446 11442 11339 11466 11468
+ 17 10971
+ 10948 25
= 11470 11471
spec 10551 10925 10552
spec 11472 11426 11473
subst 11441 11443 11340 11469 11474
refl 11437
law 11476
subst 11440 11436 11340 11475 11477
+ 17 10964
+ 1552 25
= 11479 11480
spec 10551 64 10552
spec 11481 11427 11482
subst 11435 11437 11341 11478 11483
+ 1556 11419
+ 5 11485
+ 1906 11422
+ 17 11487
= 11488 25
= 11487 1
+ 1556 11418
+ 64 11491
+ 1906 11421
+ 1552 11493
= 11494 10964
= 11493 1
+ 1556 11114
+ 10925 11497
+ 1906 11116
+ 10948 11499
= 11500 10971
= 11499 1
+ 1556 10929
+ 10926 11503
+ 1906 10952
+ 10949 11505
= 11506 10978
spec 11004 10929 11005
refl 11504
law 11509
subst 11507 11503 11425 11508 11510
+ 1906 10978
+ 10949 11002
= 11512 11513
+ 10136 8
+ 10136 1
+ 5 11516
= 11515 11517
all 11518
spec 34 1556 1310
spec 11519 10926 11520
spec 11514 10929 11521
subst 11502 11504 11426 11511 11522
refl 11498
law 11524
subst 11501 11497 11426 11523 11525
+ 1906 10971
+ 10948 11002
= 11527 11528
spec 11519 10925 11520
spec 11529 11114 11530
subst 11496 11498 11427 11526 11531
refl 11492
law 11533
subst 11495 11491 11427 11532 11534
+ 1906 10964
+ 1552 11002
= 11536 11537
spec 11519 64 11520
spec 11538 11418 11539
subst 11490 11492 11428 11535 11540
refl 11486
law 11542
subst 11489 11485 11428 11541 11543
+ 11343 1
+ 17 11002
= 11545 11546
spec 10210 1556 10211
spec 11547 11419 11548
subst 11424 11486 11429 11544 11549
subst 11424 11429 11341 11484 11550
* 51 10988
* 11410 10988
+ 11552 11553
* 51 11343
* 11414 11343
+ 11555 11556
= 11557 1
+ 10988 11553
+ 11343 11556
= 11560 11545
= 11556 1
+ 10925 10929
+ 11294 11563
+ 10948 10952
+ 11296 11565
= 11566 1
+ 10926 11563
+ 64 11568
+ 10949 11565
+ 1552 11570
= 11571 10964
+ 10949 10971
+ 10948 10978
= 11573 11574
+ 11045 1
+ 5 11576
= 11048 11577
all 11578
spec 34 10926 1310
spec 11579 10925 11580
spec 11575 10929 11581
refl 11569
law 11583
subst 11572 11568 11418 11582 11584
spec 11299 11563 11300
subst 11567 11569 11419 11585 11586
* 1692 10988
+ 11304 11588
* 5 11343
* 11413 11343
+ 11590 11591
= 11592 1
+ 11294 11588
+ 11296 11591
= 11595 11297
= 11591 1
* 1692 5
* 1692 1556
+ 11598 11599
* 11413 17
* 11413 1906
+ 11601 11602
= 11603 1
+ 10925 11599
+ 10948 11602
= 11606 10971
= 11602 1
* 112 1556
* 1 11609
* 127 1906
* 5 11611
= 11612 59
= 11611 1
* 430 112
* 5135 127
= 11616 10790
refl 11615
law 11618
subst 11617 430 1556 11315 11619
= 1 11616
* 5135 1
* 127 335
= 11622 11623
all 10810
spec 86 112 1310
spec 11625 17 11626
spec 11624 112 11627
subst 11621 11615 11609 11628 11619
subst 11614 11615 11169 11620 11629
subst 11614 11169 10928 11177 11630
refl 11610
law 11632
subst 11613 11609 10928 11631 11633
* 11413 1
* 5 1977
= 11635 11636
spec 85 112 10795
spec 11637 1556 11638
subst 11608 11610 10929 11634 11639
refl 11605
law 11641
subst 11607 11599 10929 11640 11642
+ 1 11602
= 11603 11644
= 11601 1
* 1 148
* 5 146
= 11648 59
spec 11313 5 11314
refl 11647
law 11651
subst 11649 148 10924 11650 11652
spec 11637 5 11638
subst 11646 11647 10925 11653 11654
refl 11600
law 11656
subst 11645 11598 10925 11655 11657
subst 11604 11605 11563 11643 11658
* 11413 25
+ 11601 11635
= 11660 11661
* 1542 8
* 1542 5
* 1542 1
+ 11664 11665
= 11663 11666
all 11667
spec 74 1692 1310
spec 11668 5 11669
spec 11662 1556 11670
subst 11597 11600 11563 11659 11671
refl 11594
law 11673
subst 11596 11588 11563 11672 11674
+ 1 11591
= 11592 11676
refl 11589
law 11678
subst 11677 11304 11294 11309 11679
subst 11593 11594 11564 11675 11680
* 11414 1
+ 59 11635
= 11682 11683
spec 79 1692 10383
spec 11684 10988 11685
subst 11562 11589 11564 11681 11686
subst 11562 11564 11419 11587 11687
refl 11559
law 11689
subst 11561 11553 11419 11688 11690
+ 1 11556
= 11557 11692
= 11555 1
* 51 1556
+ 244 11695
* 51 1906
+ 1991 11697
= 11698 1
+ 5 11695
+ 17 11697
= 11701 25
spec 56 1556 1310
refl 11700
law 11704
subst 11702 11695 1556 11703 11705
+ 1 11697
= 11698 11707
spec 56 5 1310
refl 11696
law 11710
subst 11708 244 5 11709 11711
subst 11699 11700 10988 11706 11712
* 51 25
+ 1991 55
= 11714 11715
* 51 8
+ 244 55
= 11717 11718
all 11719
spec 74 51 1310
spec 11720 5 11721
spec 11716 1556 11722
subst 11694 11696 10988 11713 11723
refl 11554
law 11725
subst 11693 11552 10988 11724 11726
subst 11558 11559 11420 11691 11727
* 11415 1
+ 55 11682
= 11729 11730
spec 2016 11410 2017
spec 11731 10988 11732
subst 11417 11554 11420 11728 11733
subst 11417 11420 11341 11551 11734
* 11411 523
* 11415 10920
= 11737 11729
refl 11736
law 11739
subst 11738 523 10988 11319 11740
* 1 10920
= 10921 11742
= 741 1
+ 11410 51
+ 11414 51
= 11746 1
+ 51 1692
+ 1 11748
+ 5 313
= 11750 3164
spec 34 1 1310
spec 33 51 11752
spec 11751 1692 11753
+ 1692 51
+ 1 11755
+ 11413 51
+ 5 11757
= 11758 8
+ 11413 1
+ 1 11413
= 11760 11761
spec 15 1692 1310
spec 11762 51 11763
refl 11756
law 11765
subst 11759 11755 11748 11764 11766
+ 11414 1
+ 5 11760
= 11768 11769
spec 22 1692 10252
spec 11770 51 11771
subst 11747 11756 11749 11767 11772
subst 11747 11749 11411 11754 11773
s 11410
= 1 11746
+ 11410 0
s 11777
+ 11414 0
s 11779
= 11780 193
add0 11410
law 11782
refl 11778
law 11784
subst 11781 11777 11410 11783 11785
addS 11410 0
law 11787
subst 11747 11778 11775 11786 11788
refl 11745
law 11790
subst 11776 11745 11775 11789 11791
= 741 193
= 643 1
* 5058 1
* 10452 5
= 11796 1
+ 55 335
+ 244 1591
= 11799 1
+ 1 335
+ 5 1591
= 11802 8
spec 11313 1 11314
refl 11801
law 11805
subst 11803 335 1692 11804 11806
+ 1 1591
= 11799 11808
refl 11798
law 11810
subst 11809 55 1 10855 11811
subst 11800 11801 11410 11807 11812
* 10452 1
+ 55 1977
= 11814 11815
spec 2016 112 2017
spec 11816 1 11817
subst 11797 11798 11410 11813 11818
= 643 64
refl 385
law 11821
subst 11820 380 5058 5086 11822
subst 11794 11795 11410 11819 11823
refl 522
law 11825
subst 11793 385 11410 11824 11826
subst 11744 11775 11745 11792 11827
subst 11744 11745 11411 11774 11828
refl 524
law 11830
subst 11743 522 11411 11829 11831
subst 11409 11736 11412 11741 11832
subst 11409 11412 11341 11735 11833
refl 525
law 11835
subst 11408 524 11341 11834 11836
subst 10923 11342 10935 11407 11837
subst 10923 10935 529 11337 11838
gen 11839
gen 11840
gen 11841
gen 11842
mp 534 10919 11843
intro 11844
imp 501 9670
all 11846
imp 11847 89
all 11848
imp 11849 89
imp 204 11850
all 11851
spec 11851 1 1310
spec 92 1 1310
mp 92 11853 11854
intro 11855
imp 384 9670
all 11857
imp 11858 89
all 11859
imp 11860 89
imp 234 11861
imp 11851 11862
all 11863
= 7 0
imp 11865 89
all 11866
imp 11867 89
imp 11868 512
all 11869
imp 11870 89
all 11871
imp 11872 89
imp 97 11873
ind 11851
* 6 112
s 11876
* 11877 1
* 264 0
s 11879
= 11878 11880
imp 11881 89
all 11882
imp 11883 89
imp 11868 11884
all 11885
spec 11871 0 1310
spec 181 1 1310
imp 97 186
imp 262 11889
imp 108 6154
imp 1267 11891
all 11892
spec 125 193 1310
spec 11893 0 11894
spec 11890 1 11895
mp 11868 11896 1310
spec 97 1 1310
mp 97 11897 11898
mp 180 11888 11899
intro 11900
dne 11901
intro 11902
gen 11903
mp 11886 11887 11904
intro 11905
intro 11906
mp 11874 11875 11907
spec 8897 5 8898
mp 102 11909 8900
mp 234 11910 1310
mp 204 1310 11911
= 7 636
imp 11913 89
all 11914
imp 11915 89
* 8381 17
s 11917
= 9680 11918
imp 11919 89
all 11920
imp 11921 89
imp 11916 11922
all 11923
imp 11924 89
all 11925
imp 11926 89
* 462 5
= 11928 9883
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
all 11933
= 113 112
imp 11935 89
all 11936
imp 11937 89
* 592 5
= 11939 9894
imp 11940 89
all 11941
imp 11942 89
imp 11943 89
all 11944
imp 11945 89
imp 9661 11946
imp 9831 11947
imp 8379 11948
imp 8372 11949
imp 7928 8429
imp 326 11951
all 11952
* 760 5
s 9919
= 11954 11955
imp 11956 89
all 11957
imp 11958 89
imp 11959 89
all 11960
imp 11961 89
imp 234 11962
imp 8510 11963
imp 11953 11964
imp 8425 11965
all 11966
= 313 597
imp 11968 89
all 11969
imp 11970 89
= 59 765
imp 11972 89
all 11973
imp 11974 89
imp 445 11975
imp 326 11976
all 11977
* 793 5
* 7628 1
s 11980
= 11979 11981
imp 11982 89
all 11983
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
imp 234 11988
imp 457 11989
imp 11978 11990
imp 11971 11991
all 11992
all 11993
spec 478 112 1310
spec 11994 17 11995
spec 11967 17 11996
spec 11950 5 11997
mp 441 11998 1310
mp 453 11999 1310
spec 92 17 1310
mp 11938 12000 12001
mp 815 12002 1310
= 7 638
imp 12004 89
all 12005
imp 12006 89
* 10023 17
s 12008
= 10055 12009
imp 12010 89
all 12011
imp 12012 89
imp 12007 12013
all 12014
imp 12015 89
all 12016
imp 12017 89
= 7 848
imp 12019 89
all 12020
imp 12021 89
* 8650 1
* 8681 17
s 12024
= 12023 12025
imp 12026 89
all 12027
imp 12028 89
imp 12022 12029
all 12030
imp 12031 89
all 12032
imp 12033 89
* 127 12009
+ 12035 17
* 10023 12036
s 12037
= 10055 12038
imp 12039 89
all 12040
imp 12041 89
imp 12007 12042
all 12043
* 17 9883
+ 12045 1
spec 12032 12046 1310
* 793 1
= 12048 5
imp 12049 89
all 12050
imp 12051 89
s 10128
* 9729 12053
* 112 12053
+ 12055 5
* 8381 12056
s 12057
= 1 12038
* 10023 1
s 12060
* 127 12061
+ 12062 1
* 10023 12063
s 12064
* 10025 12061
= 12065 12066
* 8681 1
s 12068
* 5 12069
+ 12070 1
* 8681 12071
s 12072
* 8681 5
s 12074
* 12075 12069
= 12073 12076
all 12077
spec 489 8381 1310
spec 12078 112 12079
spec 12067 5 12080
refl 12058
law 12082
subst 12059 12058 12054 12081 12083
= 1 127
imp 12085 89
* 10025 12009
= 10055 12087
imp 12088 89
all 12089
imp 12090 89
* 8681 446
s 12092
= 12048 12093
imp 12094 89
all 12095
imp 12096 89
* 12093 5
= 12048 12098
imp 12099 89
all 12100
imp 12101 89
imp 12097 12102
= 9975 17
imp 12104 89
all 12105
imp 12106 89
= 9975 69
imp 12108 89
all 12109
imp 12110 89
imp 12107 12111
all 12112
* 193 590
s 12114
spec 346 12115 1310
spec 12113 9729 12116
spec 12103 12053 12117
= 7 446
imp 12119 89
all 12120
imp 12121 89
= 12023 12093
imp 12123 89
all 12124
imp 12125 89
imp 10052 12126
spec 12127 1 1310
spec 210 1 1310
spec 209 127 12129
spec 349 1 1310
spec 348 127 12131
mp 12007 12132 1310
mp 1322 12130 12133
mp 12086 12134 1310
mp 12122 12128 12135
mp 10059 12118 12136
mp 12091 1310 12137
intro 12138
* 8681 112
s 12140
* 12093 12141
= 12023 12142
imp 12143 89
all 12144
imp 12145 89
subst 4764 1 127 1310 5016
* 848 765
s 12148
* 12149 1
= 12150 5
imp 12151 89
all 12152
imp 12153 89
* 12053 9729
= 1 12087
* 10025 1
* 1 10025
= 12157 12158
spec 66 9729 1310
spec 12159 12053 12160
refl 12054
law 12162
subst 12156 12054 12155 12161 12163
* 7598 1
= 12165 12009
imp 12166 89
all 12167
imp 12168 89
= 12150 12141
imp 12170 89
all 12171
imp 12172 89
* 12141 5
= 12150 12174
imp 12175 89
all 12176
imp 12177 89
imp 12173 12178
* 1022 798
s 12180
* 12181 1
= 12182 17
imp 12183 89
all 12184
imp 12185 89
= 12182 69
imp 12187 89
all 12188
imp 12189 89
imp 12186 12190
all 12191
spec 346 7569 1310
spec 12192 12053 12193
spec 12179 9729 12194
* 7569 17
= 12196 12053
spec 12167 17 1310
mp 12197 12198 1310
intro 12199
mp 12169 12195 12200
subst 12154 12155 12054 12164 12201
subst 12146 127 1 12147 12202
mp 12091 1310 12203
intro 12204
mp 12086 12139 12205
intro 12206
dne 12207
subst 12052 12054 12058 12084 12208
intro 12209
gen 12210
mp 12044 12047 12211
intro 12212
mp 12034 1310 12213
intro 12214
gen 12215
mp 11931 1310 12216
intro 12217
dne 12218
mp 12018 1310 12219
intro 12220
gen 12221
mp 11934 12003 12222
intro 12223
dne 12224
mp 11927 1310 12225
intro 12226
gen 12227
mp 11849 11912 12228
intro 12229
dne 12230
intro 12231
intro 12232
gen 12233
mp 11864 11908 12234
mp 11852 11856 12235
intro 12236
intro 12237
gen 12238
gen 12239
mp 521 11845 12240
intro 12241
s 148
* 17 12243
+ 12244 5
* 112 12245
s 12246
= 12247 1
* 17 17
* 5 12249
* 1 12250
+ 1985 1552
+ 12251 12252
+ 51 12253
s 430
* 12255 12243
= 1 12256
= 12256 1
+ 51 1552
+ 51 1985
* 12259 12260
+ 51 1556
+ 51 10924
* 12262 12263
= 12264 1
+ 12251 1552
+ 12260 12266
* 5 10928
+ 12268 1556
+ 12263 12269
= 12270 1
+ 1985 12266
+ 51 12272
+ 10924 12269
+ 51 12274
= 12275 313
+ 12268 1
+ 10924 12277
+ 10924 1
+ 12268 12279
= 12278 12280
+ 10947 8
+ 10947 1
+ 5 12283
= 12282 12284
all 12285
spec 34 1985 1310
spec 12286 12251 12287
spec 12281 1552 12288
refl 12273
law 12290
subst 12276 12272 12253 12289 12291
+ 12263 1
+ 51 12279
= 12293 12294
spec 3166 1985 3167
spec 12295 12266 12296
subst 12271 12273 12254 12292 12297
* 51 12260
* 1552 12260
+ 12299 12300
* 51 12263
* 1556 12263
+ 12302 12303
= 12304 1
+ 12260 12300
+ 12263 12303
= 12307 12293
= 12303 1
+ 1552 12251
+ 1 1556
= 1931 12311
spec 15 1552 1310
spec 12312 12251 12313
* 1552 1985
+ 11235 12315
* 1556 51
* 1556 10924
+ 12317 12318
= 12319 1
+ 1552 12315
+ 1556 12318
= 12322 1931
= 12318 1
* 1 12249
* 5 12325
* 5 10927
* 17 12327
= 12328 1
* 64 12249
spec 11244 12249 11245
* 59 12249
* 69 10927
* 1 10927
= 12333 12334
= 70 1985
spec 66 5 1310
spec 12336 1 12337
refl 12332
law 12339
subst 12335 59 64 12338 12340
= 1 12333
spec 1639 1 1640
spec 84 12249 12343
subst 12342 12332 12326 12344 12340
subst 12329 12332 12330 12341 12345
subst 12329 12330 12251 12331 12346
* 17 1985
* 5 12348
* 112 10924
* 17 12350
= 12351 70
= 12350 1
* 1985 17
* 10924 1
* 5 335
= 12355 12356
spec 85 17 10795
spec 12357 17 12358
* 70 17
* 148 112
= 12361 1692
spec 1770 1 1771
refl 12360
law 12364
subst 12362 70 1985 12363 12365
= 1 12361
spec 1595 1 1596
spec 1638 17 12368
subst 12367 12360 12348 12369 12365
subst 12353 12360 12354 12366 12370
subst 12353 12354 12325 12359 12371
refl 12349
law 12373
subst 12352 12348 12325 12372 12374
spec 1896 1985 1897
subst 12324 12349 12326 12375 12376
subst 12324 12326 12251 12347 12377
refl 12321
law 12379
subst 12323 12315 12251 12378 12380
+ 1 12318
= 12319 12382
spec 53 1552 1310
refl 12316
law 12385
subst 12383 11235 1552 12384 12386
subst 12320 12321 12310 12381 12387
* 1556 313
+ 12317 1894
= 12389 12390
* 1906 8
* 1906 5
+ 12393 1909
= 12392 12394
all 12395
spec 74 1552 1310
spec 12396 51 12397
spec 12391 1985 12398
subst 12309 12316 12310 12388 12399
subst 12309 12310 12266 12314 12400
refl 12306
law 12402
subst 12308 12300 12266 12401 12403
+ 1 12303
= 12304 12405
= 12302 1
* 51 51
* 51 1985
+ 12408 12409
* 51 10924
+ 12408 12411
= 12412 1
+ 51 12409
+ 51 12411
= 12415 313
spec 56 1985 1310
refl 12414
law 12418
subst 12416 12409 1985 12417 12419
+ 1 12411
= 12412 12421
spec 56 51 1310
refl 12410
law 12424
subst 12422 12408 51 12423 12425
subst 12413 12414 12260 12420 12426
* 51 313
+ 12408 55
= 12428 12429
spec 11720 51 11721
spec 12430 1985 12431
subst 12407 12410 12260 12427 12432
refl 12301
law 12434
subst 12406 12299 12260 12433 12435
subst 12305 12306 12267 12404 12436
* 12262 1
+ 55 1894
= 12438 12439
spec 2016 1552 2017
spec 12440 12260 12441
subst 12265 12301 12267 12437 12442
subst 12265 12267 12254 12298 12443
* 12259 480
* 12262 12243
= 12446 12438
= 12243 1
+ 1985 51
+ 1 10924
= 12279 12450
spec 15 1985 1310
spec 12451 51 12452
s 1985
+ 10924 51
= 1 12455
= 12455 1
+ 1985 0
s 12458
+ 10924 0
s 12460
= 12461 193
add0 1985
law 12463
refl 12459
law 12465
subst 12462 12458 1985 12464 12466
addS 1985 0
law 12468
subst 12457 12459 12454 12467 12469
refl 12449
law 12471
subst 12456 12449 12454 12470 12472
= 12243 193
refl 480
law 12475
subst 12474 70 1985 12363 12476
subst 12448 12454 12449 12473 12477
subst 12448 12449 12260 12453 12478
refl 12445
law 12480
subst 12447 480 12260 12479 12481
* 1 12243
= 12256 12483
= 12255 1
+ 1552 51
spec 12312 51 12313
s 1552
+ 1556 51
= 1 12489
= 12489 1
+ 1552 0
s 12492
+ 1556 0
s 12494
= 12495 193
add0 1552
law 12497
refl 12493
law 12499
subst 12496 12492 1552 12498 12500
addS 1552 0
law 12502
subst 12491 12493 12488 12501 12503
refl 12486
law 12505
subst 12490 12486 12488 12504 12506
= 12255 193
refl 485
law 12509
subst 12508 69 1552 1772 12510
subst 12485 12488 12486 12507 12511
subst 12485 12486 12259 12487 12512
refl 486
law 12514
subst 12484 485 12259 12513 12515
subst 12258 12445 12261 12482 12516
subst 12258 12261 12254 12444 12517
subst 12257 486 12254 12518 12515
+ 12253 51
+ 10924 1556
+ 12268 12521
+ 12522 51
= 12523 1
+ 51 12252
+ 12251 12525
+ 12268 313
+ 51 12277
= 12527 12528
* 17 10951
+ 12530 8
+ 12530 1
+ 5 12532
= 12531 12533
all 12534
spec 34 12251 1310
spec 12535 51 12536
spec 12529 12252 12537
+ 12252 51
+ 12251 12539
+ 12521 51
+ 12268 12541
= 12542 12277
= 12541 1
+ 1985 12259
+ 10924 313
= 12546 12294
spec 12286 51 12287
spec 12547 1552 12548
+ 1985 12486
+ 10924 12489
= 12551 12279
refl 12550
law 12553
subst 12552 12486 12259 12487 12554
+ 12521 1
+ 10924 1931
= 12556 12557
+ 10947 5
+ 12559 1
= 12560 12282
all 12561
spec 23 1985 1310
spec 12562 1552 12563
spec 12558 51 12564
subst 12544 12550 12545 12555 12565
subst 12544 12545 12525 12549 12566
refl 12540
law 12568
subst 12543 12539 12525 12567 12569
+ 12522 1
+ 12268 12556
= 12571 12572
+ 12530 5
+ 12574 1
= 12575 12531
all 12576
spec 23 12251 1310
spec 12577 12252 12578
spec 12573 51 12579
subst 12524 12540 12526 12570 12580
subst 12524 12526 12254 12538 12581
s 12253
= 1 12523
+ 12253 0
s 12585
+ 12522 0
s 12587
= 12588 193
add0 12253
law 12590
refl 12586
law 12592
subst 12589 12585 12253 12591 12593
addS 12253 0
law 12595
subst 12524 12586 12583 12594 12596
refl 12520
law 12598
subst 12584 12520 12583 12597 12599
= 12247 193
= 12246 1
* 1 1552
+ 12603 5
+ 1 12604
* 17 12605
* 5 1556
+ 12607 17
+ 5 12608
* 112 12609
= 12610 1
* 17 12604
+ 70 12612
* 112 12608
+ 148 12614
= 12615 1
+ 1985 12612
+ 10924 12614
= 12618 12279
= 12614 1
* 17 12603
+ 12621 69
* 112 12607
+ 12623 430
= 12624 1
+ 12251 69
+ 12268 430
= 12627 12277
refl 12626
law 12629
subst 12628 69 1552 1772 12630
+ 1 430
= 12624 12632
= 12623 1
* 17 1552
* 1 12635
* 5 11609
= 12637 59
= 11609 1
* 1552 17
spec 1896 17 1897
* 69 17
= 11615 1692
refl 12642
law 12644
subst 12643 69 1552 1772 12645
= 1 11615
spec 1948 17 1949
subst 12647 12642 12635 12648 12645
subst 12639 12642 12640 12646 12649
subst 12639 12640 12250 12641 12650
refl 12636
law 12652
subst 12638 12635 12250 12651 12653
* 1985 1552
spec 12357 1552 12358
* 70 1552
* 148 1556
= 12658 10926
refl 12657
law 12660
subst 12659 70 1985 12363 12661
= 1 12658
spec 1638 1552 12368
subst 12663 12657 12621 12664 12661
subst 12634 12657 12655 12662 12665
subst 12634 12655 12636 12656 12666
subst 12634 12636 12251 12654 12667
refl 12622
law 12669
subst 12633 12621 12251 12668 12670
subst 12625 12626 12266 12631 12671
+ 12607 1
* 112 12673
+ 12623 335
= 12674 12675
spec 11147 12603 11148
spec 12676 5 12677
subst 12620 12622 12266 12672 12678
refl 12617
law 12680
subst 12619 12612 12266 12679 12681
+ 1 12614
= 12615 12683
refl 12613
law 12685
subst 12684 70 1985 12363 12686
subst 12616 12617 12272 12682 12687
spec 11147 1 11148
spec 10319 12604 12689
subst 12611 12613 12272 12688 12690
subst 12611 12272 12253 12289 12691
= 12246 335
= 12245 1
+ 12604 1
+ 12608 5
= 12696 1
+ 12603 13
+ 12607 8
+ 5 12673
= 12699 12700
* 17 1906
+ 12702 8
+ 12702 1
+ 5 12704
= 12703 12705
all 12706
spec 34 12603 1310
spec 12707 1 12708
spec 12701 5 12709
+ 12603 8
+ 12607 18
= 12712 12673
refl 12711
law 12714
subst 12713 8 13 10509 12715
+ 12608 1
+ 12607 25
= 12717 12718
+ 12702 5
+ 12720 1
= 12721 12703
all 12722
spec 23 12603 1310
spec 12723 5 12724
spec 12719 1 12725
subst 12697 12711 12698 12716 12726
subst 12697 12698 12605 12710 12727
= 12245 13
= 12244 1
* 5 12260
* 17 12263
= 12732 1
+ 5 12603
spec 9639 12603 9640
* 5 1985
+ 10303 12736
* 17 10924
+ 10306 12738
= 12739 1
+ 5 12736
+ 17 12738
= 12742 25
= 12738 1
* 64 17
spec 11244 17 11245
* 59 17
* 69 112
= 12748 1692
refl 12747
law 12750
subst 12749 59 64 12338 12751
= 1 12748
spec 84 17 12343
subst 12753 12747 12736 12754 12751
subst 12744 12747 12745 12752 12755
subst 12744 12745 12603 12746 12756
refl 12741
law 12758
subst 12743 12736 12603 12757 12759
+ 1 12738
= 12739 12761
refl 12737
law 12763
subst 12762 10303 5 10329 12764
subst 12740 12741 12734 12760 12765
spec 10336 1985 10337
subst 12733 12737 12734 12766 12767
subst 12733 12734 12604 12735 12768
= 12244 70
refl 481
law 12771
subst 12770 480 12260 12479 12772
subst 12730 12731 12604 12769 12773
refl 482
law 12775
subst 12729 481 12604 12774 12776
subst 12694 12695 12605 12728 12777
refl 483
law 12779
subst 12693 482 12605 12778 12780
subst 12602 12606 12253 12692 12781
refl 484
law 12783
subst 12601 483 12253 12782 12784
subst 12248 12583 12520 12600 12785
subst 12248 12520 12254 12582 12786
subst 12248 12254 486 12519 12787
gen 12788
gen 12789
gen 12790
mp 490 12242 12791
intro 12792
* 6957 5
* 7569 1
s 12795
= 12794 12796
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
= 58 446
imp 12804 89
all 12805
spec 8378 193 1310
spec 317 1 1310
mp 317 12807 12808
imp 710 186
imp 8225 12810
spec 11893 17 11894
spec 12811 112 12812
+ 193 5
= 12814 17
spec 499 5 1310
+ 6 17
= 12817 1
+ 51 13
+ 168 5
= 1 12820
= 12820 1
+ 5023 5
= 12823 1
+ 51 18
= 12825 313
refl 3164
law 12827
subst 12826 8 13 10509 12828
+ 5023 1
+ 51 25
= 12830 12831
spec 3166 5 3167
spec 12832 1 12833
subst 12824 3164 12819 12829 12834
= 12820 13
= 168 1
+ 5 51
spec 9639 51 9640
= 1 5028
= 5028 1
+ 5 0
s 12842
= 5037 193
add0 5
law 12845
refl 12843
law 12847
subst 12844 12842 5 12846 12848
addS 5 0
law 12850
subst 12841 12843 6 12849 12851
refl 12838
law 12853
subst 12840 12838 6 12852 12854
subst 12837 12838 2012 12839 12855
refl 7
law 12857
subst 12836 6 2012 12856 12858
subst 12822 3163 12819 12835 12859
subst 12821 7 12819 12860 12858
+ 313 5
spec 3166 1 3167
spec 3165 5 12863
= 12817 42
= 6 1
+ 1 51
spec 15 1 1310
spec 14 51 12868
= 1 12838
= 12838 1
+ 1 0
s 12872
= 12843 193
add0 1
law 12875
refl 12873
law 12877
subst 12874 12872 1 12876 12878
addS 1 0
law 12880
subst 12871 12873 193 12879 12881
refl 12867
law 12883
subst 12870 12867 193 12882 12884
subst 12866 12867 313 12869 12885
refl 12814
law 12887
subst 12865 193 313 12886 12888
subst 12818 12862 12819 12864 12889
subst 12818 12819 7 12861 12890
subst 12818 7 17 1310 12891
mp 12815 12816 12892
intro 12893
mp 501 12813 12894
mp 4577 12895 1310
mp 9661 12809 12896
* 8532 5
s 12165
= 12898 12899
imp 12900 89
all 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
* 6957 1
* 6956 6956
* 6956 12908
s 12909
= 12907 12910
imp 12911 89
all 12912
= 313 6956
imp 12914 89
all 12915
imp 12916 89
spec 428 458 1310
spec 5909 446 5910
mp 5899 12919 5912
mp 8425 12920 1310
mp 12917 12918 12921
* 638 765
s 12923
* 12924 5
s 12150
= 12925 12926
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
* 636 8531
* 1327 12934
+ 12935 5
* 8532 12936
= 12937 12899
imp 12938 89
all 12939
imp 12940 89
* 380 6956
* 1307 12942
+ 12943 1
spec 12931 12944 1310
* 6957 12944
* 7569 12943
s 12947
= 12946 12948
spec 12939 12943 1310
= 12937 1
* 6957 12943
+ 12952 12907
* 8532 12935
+ 12954 12898
= 12955 1
+ 12952 12910
* 8531 8531
* 8531 12958
s 12959
+ 12954 12960
= 12961 1
* 591 12943
s 12963
+ 12952 12964
* 7507 12935
s 12966
+ 12954 12967
= 12968 1
+ 6957 591
* 12970 12943
s 12971
+ 8532 7507
* 12973 12935
s 12974
* 1 12935
s 12976
= 12975 12977
= 1 7598
= 7598 1
+ 380 168
* 12981 590
s 12982
+ 636 380
* 12984 597
s 12985
= 12986 1
+ 6956 591
s 12988
= 1 12973
+ 8532 1
+ 8531 1
s 12992
= 12991 12993
spec 11 6956 1310
spec 12994 591 12995
refl 12970
law 12997
subst 12990 12970 12989 12996 12998
= 12986 193
* 12984 1
+ 646 385
= 13001 13002
+ 638 5
* 13004 1
+ 5765 59
= 13005 13006
all 13007
spec 80 380 1310
spec 13008 168 13009
spec 13003 590 13010
refl 12983
law 13012
subst 13000 12982 12988 13011 13013
subst 12987 12989 12970 12999 13014
s 4218
= 7598 13016
+ 380 17
s 13018
= 1 12984
addS 380 17
law 13021
refl 12981
law 13023
subst 13020 12981 13019 13022 13024
= 638 193
+ 636 112
= 1 13027
refl 13018
law 13029
subst 13028 13018 127 1310 13030
refl 636
law 13032
subst 13026 127 13018 13031 13033
subst 10475 13019 12981 13025 13034
refl 7569
law 13036
subst 13017 636 12981 13035 13037
subst 12980 12983 12970 13015 13038
subst 12979 7569 12970 13039 13037
refl 12972
law 13041
subst 12978 12970 7569 13040 13042
+ 12952 12963
s 13044
+ 12954 12966
s 13046
= 13047 193
= 1 12974
* 12973 1
* 8532 1
* 7507 1
+ 13051 13052
= 13050 13053
+ 12924 5
* 13055 1
* 12924 1
+ 13057 59
= 13056 13058
all 13059
spec 80 6957 1310
spec 13060 591 13061
spec 13054 12943 13062
refl 12971
law 13064
subst 13049 12971 13044 13063 13065
refl 13045
law 13067
subst 13048 13044 12971 13066 13068
addS 12952 12963
law 13070
subst 12969 13045 12972 13069 13071
subst 12969 12972 12948 13043 13072
+ 12954 193
= 12961 13074
= 1 12966
= 12966 1
* 168 1307
* 590 12942
* 13078 13079
* 597 12934
* 1 13081
= 13082 12959
* 380 1327
= 1 13084
= 13084 1
* 380 278
* 636 6708
= 13088 646
refl 13087
law 13090
subst 13089 278 590 1310 13091
+ 12607 10924
+ 1552 13093
+ 5 13094
= 1 13088
= 13088 1
+ 5 1552
* 5058 13098
* 10452 10930
= 13100 1
+ 13098 13093
+ 10930 1
+ 17 1931
= 13103 13104
spec 10210 1552 10211
spec 13105 13093 13106
* 51 13098
* 112 13098
+ 13108 13109
* 51 10930
* 127 10930
+ 13111 13112
= 13113 1
+ 13098 13109
+ 10930 13112
= 13116 13103
= 13112 1
+ 10924 12607
+ 1 10947
= 12283 13120
spec 15 10924 1310
spec 13121 12607 13122
* 112 1552
+ 148 13124
* 127 1556
+ 146 13126
= 13127 1
+ 10924 13124
+ 10947 13126
= 13130 12283
= 13126 1
* 5 430
* 17 5135
= 13134 70
refl 13133
law 13136
subst 13135 430 1556 11315 13137
* 10924 17
* 10947 1
* 17 1977
= 13140 13141
spec 1639 112 1640
spec 13142 17 13143
* 148 17
* 146 112
= 13146 1692
refl 13145
law 13148
subst 13147 148 10924 11650 13149
= 1 13146
* 146 1
* 127 70
= 13152 13153
spec 11625 5 11626
spec 13154 17 13155
subst 13151 13145 13124 13156 13149
subst 13132 13145 13139 13150 13157
subst 13132 13139 13133 13144 13158
subst 13132 13133 12607 13138 13159
refl 13129
law 13161
subst 13131 13124 12607 13160 13162
+ 1 13126
= 13127 13164
refl 13125
law 13166
subst 13165 148 10924 11650 13167
subst 13128 13129 13119 13163 13168
* 127 25
+ 146 1977
= 13170 13171
* 446 8
+ 1643 10467
= 13173 13174
all 13175
spec 74 112 1310
spec 13176 5 13177
spec 13172 1552 13178
subst 13118 13125 13119 13169 13179
subst 13118 13119 13093 13123 13180
refl 13115
law 13182
subst 13117 13109 13093 13181 13183
+ 1 13112
= 13113 13185
= 13111 1
* 51 1552
+ 244 13188
+ 1991 11695
= 13190 1
+ 5 13188
+ 17 11695
= 13193 25
spec 56 1552 1310
refl 13192
law 13196
subst 13194 13188 1552 13195 13197
+ 1 11695
= 13190 13199
refl 13189
law 13201
subst 13200 244 5 11709 13202
subst 13191 13192 13098 13198 13203
spec 11716 1552 11722
subst 13187 13189 13098 13204 13205
refl 13110
law 13207
subst 13186 13108 13098 13206 13208
subst 13114 13115 13102 13184 13209
spec 11816 13098 11817
subst 13101 13110 13102 13210 13211
subst 13101 13102 13095 13107 13212
* 5058 278
* 10452 6708
= 13215 11814
= 6708 1
* 5023 5
* 5058 17
= 13219 1
+ 244 69
+ 1991 430
= 13222 1
+ 5 69
+ 17 430
= 13225 25
refl 13224
law 13227
subst 13226 69 1552 1772 13228
= 13222 12632
refl 13221
law 13231
subst 13230 244 5 11709 13232
subst 13223 13224 13098 13229 13233
= 11795 11798
spec 2016 17 2017
spec 13235 5 13236
subst 13220 13221 13098 13234 13237
= 6708 1985
refl 278
law 13240
subst 13239 168 5023 5052 13241
subst 13217 13218 13098 13238 13242
refl 13214
law 13244
subst 13216 278 13098 13243 13245
* 1 6708
= 13088 13247
subst 13248 380 5058 5086 13091
subst 13097 13214 13099 13246 13249
subst 13097 13099 13095 13213 13250
subst 13096 13087 13095 13251 13091
+ 5 10924
* 5023 13253
+ 17 10947
* 5058 13255
= 13256 1
+ 1552 12607
+ 13253 13258
+ 1556 12702
+ 13255 13260
= 13261 1
+ 10924 13258
+ 5 13263
+ 10947 13260
+ 17 13265
= 13266 25
= 13265 1
+ 1552 13119
+ 10947 12702
+ 1556 13270
= 13271 1931
refl 13269
law 13273
subst 13272 13119 13093 13123 13274
+ 10947 1931
+ 1556 12283
= 13276 13277
+ 11061 8
+ 11061 1
+ 5 13280
= 13279 13281
all 13282
spec 34 10924 1310
spec 13283 1552 13284
spec 13278 12607 13285
subst 13268 13269 13094 13275 13286
refl 13264
law 13288
subst 13267 13263 13094 13287 13289
+ 13255 1
+ 17 12283
= 13291 13292
spec 10210 10924 10211
spec 13293 13258 13294
subst 13262 13264 13095 13290 13295
* 51 13253
* 17 13253
+ 13297 13298
* 51 13255
* 112 13255
+ 13300 13301
= 13302 1
+ 13253 13298
+ 13255 13301
= 13305 13291
= 13301 1
+ 69 12738
* 112 10947
+ 430 13309
= 13310 1
+ 1552 12738
+ 1556 13309
= 13313 1931
= 13309 1
* 1552 112
spec 1896 112 1897
* 430 127
= 13318 10790
refl 12748
law 13320
subst 13319 69 1552 1772 13321
= 1 13318
spec 1948 112 1949
subst 13323 12748 12738 13324 13321
subst 13315 12748 13316 13322 13325
subst 13315 13316 12607 13317 13326
refl 13312
law 13328
subst 13314 12738 12607 13327 13329
+ 1 13309
= 13310 13331
refl 13308
law 13333
subst 13332 69 1552 1772 13334
subst 13311 13312 13258 13330 13335
* 112 25
+ 430 335
= 13337 13338
spec 11147 5 11148
spec 13339 10924 13340
subst 13307 13308 13258 13336 13341
refl 13304
law 13343
subst 13306 13298 13258 13342 13344
+ 1 13301
= 13302 13346
= 13300 1
+ 244 12411
* 51 10947
+ 1991 13350
= 13351 1
+ 5 12411
+ 17 13350
= 13354 25
spec 56 10924 1310
refl 13353
law 13357
subst 13355 12411 10924 13356 13358
+ 1 13350
= 13351 13360
refl 13349
law 13362
subst 13361 244 5 11709 13363
subst 13352 13353 13253 13359 13364
spec 11716 10924 11722
subst 13348 13349 13253 13365 13366
refl 13299
law 13368
subst 13347 13297 13253 13367 13369
subst 13303 13304 13259 13345 13370
spec 13235 13253 13236
subst 13257 13299 13259 13371 13372
subst 13257 13259 13095 13296 13373
* 5023 1307
* 5058 1327
= 13376 11795
= 1327 1
* 5058 5
* 10452 17
= 13380 1
+ 244 148
+ 1991 146
= 13383 1
+ 5 148
+ 17 146
= 13386 25
refl 13385
law 13388
subst 13387 148 10924 11650 13389
+ 1 146
= 13383 13391
refl 13382
law 13393
subst 13392 244 5 11709 13394
subst 13384 13385 13253 13390 13395
spec 11816 5 11817
subst 13381 13382 13253 13396 13397
= 1327 1985
refl 1307
law 13400
subst 13399 380 5058 5086 13401
subst 13378 13379 13253 13398 13402
refl 13375
law 13404
subst 13377 1307 13253 13403 13405
* 1 1327
= 13084 13407
refl 13078
law 13409
subst 13408 168 5023 5052 13410
subst 13086 13375 13254 13406 13411
subst 13086 13254 13095 13374 13412
subst 13086 13095 13087 13252 13413
subst 13086 13087 6956 13092 13414
subst 13085 13078 6956 13415 13410
* 8531 1
= 13417 12959
= 1 13081
= 13081 1
* 590 380
* 13421 6956
* 597 636
* 13423 8531
* 1 8531
= 13424 13425
spec 4367 380 4368
refl 13422
law 13428
subst 13426 13421 6956 13427 13429
= 1 13424
* 13423 1
* 597 646
= 13432 13433
spec 4380 380 4381
spec 13434 6956 13435
subst 13431 13422 13079 13436 13429
subst 13420 13422 12908 13430 13437
refl 13079
law 13439
subst 13419 13079 12908 13438 13440
refl 12909
law 13442
subst 13418 12908 13079 13441 13443
subst 13083 6956 13078 13416 13444
* 1327 1
* 7507 13446
* 13084 1759
= 13447 13448
* 7553 59
* 643 1674
= 13450 13451
all 13452
* 5779 59
* 952 70
= 13454 13455
all 13456
all 13457
spec 436 168 1310
spec 13458 590 13459
spec 13453 1307 13460
spec 13449 12942 13461
subst 13077 13080 12909 13445 13462
refl 12963
law 13464
subst 13076 12963 12909 13463 13465
refl 12957
law 13467
subst 13075 12909 12963 13466 13468
subst 12962 12965 12948 13073 13469
+ 12954 1
= 12955 13471
refl 12953
law 13473
subst 13472 12907 12910 1310 13474
subst 12956 12957 12948 13470 13475
+ 12935 1
* 8532 13477
+ 12954 13051
= 13478 13479
* 12924 8
+ 12925 13057
= 13481 13482
all 13483
spec 74 6957 1310
spec 13484 12943 13485
spec 13480 1 13486
subst 12951 12953 12948 13476 13487
mp 12949 12950 13488
intro 13489
mp 12941 12945 13490
intro 13491
mp 12933 1310 13492
intro 13493
gen 13494
mp 12913 12922 13495
intro 13496
dne 13497
mp 12906 1310 13498
intro 13499
gen 13500
mp 12806 12897 13501
intro 13502
dne 13503
mp 12803 1310 13504
intro 13505
gen 13506
mp 233 1310 13507
intro 13508
dne 13509
intro 13510
intro 13511
intro 13512
intro 13513
gen 13514
gen 13515
gen 13516
gen 13517
mp 479 12793 13518
intro 13519
* 5135 69
= 13521 1
* 112 83
* 112 69
* 127 13524
= 13525 1
* 112 11243
* 146 148
= 1 13528
spec 13154 70 13155
refl 432
law 13531
subst 13529 432 13527 13530 13532
= 13525 1977
= 13524 1
* 17 148
= 1 13536
= 13536 1
= 13536 70
refl 11243
law 13540
subst 13539 70 1985 12363 13541
subst 13538 12736 12603 12757 13542
subst 13537 11243 12603 13543 13541
* 17 64
= 13124 1
* 1 69
= 13133 59
refl 13547
law 13549
subst 13548 69 1552 1772 13550
* 1985 5
spec 12357 5 12358
* 70 5
= 13145 1985
refl 13554
law 13556
subst 13555 70 1985 12363 13557
= 1 13145
spec 1638 5 12368
subst 13559 13554 13545 13560 13557
subst 13546 13554 13552 13558 13561
subst 13546 13552 13547 13553 13562
subst 13546 13547 12603 13551 13563
= 13524 335
refl 83
law 13566
subst 13565 59 64 12338 13567
subst 13535 13545 12603 13564 13568
subst 13535 12603 11243 13544 13569
refl 13523
law 13571
subst 13534 83 11243 13570 13572
subst 13526 13527 432 13533 13573
spec 11624 59 11627
subst 13522 13523 432 13574 13575
gen 13576
gen 13577
gen 13578
gen 13579
mp 437 13520 13580
intro 13581
spec 419 1 1310
mp 326 13583 1310
* 17 12249
s 13585
= 979 13586
imp 13587 89
all 13588
imp 13589 89
s 59
* 6 13591
= 13592 423
spec 13588 13591 1310
s 64
* 193 13595
* 1 1
* 1 13597
s 13598
= 13596 13599
subst 4574 5 193 1310 4759
* 6 5
s 13602
* 7193 13603
= 13604 1
+ 13597 13598
+ 13597 13606
+ 13597 13607
+ 1 13608
+ 1 13609
+ 1 13610
+ 51 13611
+ 51 13612
* 193 193
* 193 13614
s 13615
* 6 6
* 6 13617
s 13618
= 1 13619
= 13619 1
+ 13612 51
+ 421 422
+ 421 13623
+ 421 13624
+ 5 13625
+ 5 13626
+ 5 13627
+ 51 13628
+ 13629 51
= 13630 1
+ 13611 51
+ 51 13632
+ 13628 51
+ 51 13634
= 13635 313
= 13634 1
+ 51 13610
+ 1 13638
spec 11751 13610 11753
+ 13610 51
+ 1 13641
+ 13627 51
+ 5 13643
= 13644 8
= 13643 1
+ 51 13609
+ 1 13647
spec 11751 13609 11753
+ 13609 51
+ 1 13650
+ 13626 51
+ 5 13652
= 13653 8
= 13652 1
+ 51 13608
+ 1 13656
spec 11751 13608 11753
+ 13608 51
+ 1 13659
+ 13625 51
+ 5 13661
= 13662 8
= 13661 1
+ 51 13607
+ 13597 13665
+ 421 313
+ 421 1
+ 51 13668
= 13667 13669
+ 12249 8
+ 12249 1
+ 5 13672
= 13671 13673
all 13674
spec 34 13597 1310
spec 13675 51 13676
spec 13670 13607 13677
+ 13607 51
+ 13597 13679
+ 13624 51
+ 421 13681
= 13682 13668
= 13681 1
+ 51 13606
+ 13597 13685
spec 13670 13606 13677
+ 13606 51
+ 13597 13688
+ 13623 51
+ 421 13690
= 13691 13668
= 13690 1
+ 51 13598
+ 13597 13694
spec 13670 13598 13677
+ 13598 51
+ 13597 13697
+ 422 51
+ 421 13699
= 13700 13668
+ 422 1
+ 1 422
= 13702 13703
spec 15 13598 1310
spec 13704 51 13705
refl 13698
law 13707
subst 13701 13697 13694 13706 13708
+ 13623 1
+ 421 13702
= 13710 13711
+ 12249 5
+ 13713 1
= 13714 13671
all 13715
spec 23 13597 1310
spec 13716 13598 13717
spec 13712 51 13718
subst 13693 13698 13695 13709 13719
subst 13693 13695 13685 13696 13720
refl 13689
law 13722
subst 13692 13688 13685 13721 13723
+ 13624 1
+ 421 13710
= 13725 13726
spec 13716 13606 13717
spec 13727 51 13728
subst 13684 13689 13686 13724 13729
subst 13684 13686 13665 13687 13730
refl 13680
law 13732
subst 13683 13679 13665 13731 13733
+ 13625 1
+ 421 13725
= 13735 13736
spec 13716 13607 13717
spec 13737 51 13738
subst 13664 13680 13666 13734 13739
subst 13664 13666 13656 13678 13740
refl 13660
law 13742
subst 13663 13659 13656 13741 13743
+ 13626 1
+ 5 13735
= 13745 13746
spec 22 13608 10252
spec 13747 51 13748
subst 13655 13660 13657 13744 13749
subst 13655 13657 13647 13658 13750
refl 13651
law 13752
subst 13654 13650 13647 13751 13753
+ 13627 1
+ 5 13745
= 13755 13756
spec 22 13609 10252
spec 13757 51 13758
subst 13646 13651 13648 13754 13759
subst 13646 13648 13638 13649 13760
refl 13642
law 13762
subst 13645 13641 13638 13761 13763
+ 13628 1
+ 5 13755
= 13765 13766
spec 22 13610 10252
spec 13767 51 13768
subst 13637 13642 13639 13764 13769
subst 13637 13639 13612 13640 13770
refl 13633
law 13772
subst 13636 13632 13612 13771 13773
+ 13629 1
+ 51 13765
= 13775 13776
spec 3166 13611 3167
spec 13777 51 13778
subst 13631 13633 13613 13774 13779
s 13612
= 1 13630
+ 13612 0
s 13783
+ 13629 0
s 13785
= 13786 193
add0 13612
law 13788
refl 13784
law 13790
subst 13787 13783 13612 13789 13791
addS 13612 0
law 13793
subst 13631 13784 13781 13792 13794
refl 13622
law 13796
subst 13782 13622 13781 13795 13797
= 13619 193
= 13618 1
+ 1 13597
+ 1 13801
+ 51 13802
* 313 13803
+ 5 421
+ 5 13805
+ 51 13806
* 2012 13807
= 13808 1
+ 1 13607
+ 13803 13810
+ 5 13624
+ 13807 13812
= 13813 1
+ 13802 13810
+ 51 13815
+ 13806 13812
+ 51 13817
= 13818 313
= 13817 1
+ 13801 13810
+ 1 13821
+ 13805 13812
+ 5 13823
= 13824 8
= 13823 1
+ 13597 13810
+ 1 13827
+ 421 13812
+ 5 13829
= 13830 8
+ 421 8
+ 5 13668
= 13832 13833
spec 13675 1 13676
spec 13834 13607 13835
refl 13828
law 13837
subst 13831 13827 13609 13836 13838
+ 13805 1
= 13840 13833
spec 22 13597 10252
spec 13841 13810 13842
subst 13826 13828 13610 13839 13843
refl 13822
law 13845
subst 13825 13821 13610 13844 13846
+ 13806 1
+ 5 13840
= 13848 13849
spec 22 13801 10252
spec 13850 13810 13851
subst 13820 13822 13611 13847 13852
refl 13816
law 13854
subst 13819 13815 13611 13853 13855
+ 13807 1
+ 51 13848
= 13857 13858
spec 3166 13802 3167
spec 13859 13810 13860
subst 13814 13816 13612 13856 13861
* 51 13803
* 1 13803
+ 13863 13864
* 51 13807
* 5 13807
+ 13866 13867
= 13868 1
+ 13803 13864
+ 13807 13867
= 13871 13857
= 13867 1
* 1 13802
+ 52 13874
* 5 13806
+ 10303 13876
= 13877 1
+ 1 13874
+ 5 13876
= 13880 8
= 13876 1
* 1 13801
+ 13597 13883
* 5 13805
+ 421 13885
= 13886 13668
* 5 8
+ 421 59
= 13888 13889
spec 73 1 10357
spec 13890 13597 13891
refl 13884
law 13893
subst 13887 13883 13606 13892 13894
spec 13890 13801 13891
subst 13882 13884 13607 13895 13896
refl 13879
law 13898
subst 13881 13874 13607 13897 13899
+ 1 13876
= 13877 13901
refl 13875
law 13903
subst 13902 52 1 10365 13904
subst 13878 13879 13810 13900 13905
spec 10372 13802 10373
subst 13873 13875 13810 13906 13907
refl 13870
law 13909
subst 13872 13864 13810 13908 13910
+ 1 13867
= 13868 13912
= 13866 1
* 51 13802
+ 12408 13915
* 51 13806
+ 12408 13917
= 13918 1
+ 51 13915
+ 51 13917
= 13921 313
= 13917 1
* 51 13801
+ 55 13924
* 51 13805
+ 244 13926
= 13927 1
+ 1 13924
+ 5 13926
= 13930 8
= 13926 1
* 51 13597
+ 55 13933
* 51 421
+ 244 13935
= 13936 1
+ 1 13933
+ 5 13935
= 13939 8
spec 56 13597 1310
refl 13938
law 13942
subst 13940 13933 13597 13941 13943
+ 1 13935
= 13936 13945
refl 13934
law 13947
subst 13946 55 1 10855 13948
subst 13937 13938 13801 13944 13949
spec 11720 1 11721
spec 11719 13597 13951
subst 13932 13934 13801 13950 13952
refl 13929
law 13954
subst 13931 13924 13801 13953 13955
+ 1 13926
= 13927 13957
refl 13925
law 13959
subst 13958 55 1 10855 13960
subst 13928 13929 13802 13956 13961
spec 11719 13801 13951
subst 13923 13925 13802 13962 13963
refl 13920
law 13965
subst 13922 13915 13802 13964 13966
+ 1 13917
= 13918 13968
refl 13916
law 13970
subst 13969 12408 51 12423 13971
subst 13919 13920 13803 13967 13972
spec 12430 13802 12431
subst 13914 13916 13803 13973 13974
refl 13865
law 13976
subst 13913 13863 13803 13975 13977
subst 13869 13870 13811 13911 13978
spec 2016 1 2017
spec 2015 13803 13980
subst 13809 13865 13811 13979 13981
subst 13809 13811 13612 13862 13982
* 313 13614
* 2012 13617
= 13985 2013
= 13617 1
* 313 313
* 2012 2012
= 13989 1
+ 313 13801
spec 3165 13801 12863
* 1 313
+ 12428 13993
* 51 2012
* 5 2012
+ 13995 13996
= 13997 1
+ 313 13993
+ 2012 13996
= 14000 3163
= 13996 1
+ 52 13597
+ 10303 421
+ 1 421
= 14004 14005
refl 14003
law 14007
subst 14006 52 1 10365 14008
spec 10372 1 10373
subst 14002 14003 13801 14009 14010
refl 13999
law 14012
subst 14001 13993 13801 14011 14013
+ 1 13996
= 13997 14015
= 13995 1
+ 12408 244
= 14018 1
+ 51 55
+ 51 244
= 14021 313
refl 14020
law 14023
subst 14022 55 1 10855 14024
+ 1 244
= 14018 14026
refl 12429
law 14028
subst 14027 12408 51 12423 14029
subst 14019 14020 313 14025 14030
spec 12430 1 12431
subst 14017 12429 313 14031 14032
refl 13994
law 14034
subst 14016 12428 313 14033 14035
subst 13998 13999 13991 14014 14036
spec 2015 313 13980
subst 13990 13994 13991 14037 14038
subst 13990 13991 13803 13992 14039
* 313 193
* 2012 6
= 14042 2013
refl 14041
law 14044
subst 14043 193 313 12886 14045
* 1 6
= 13617 14047
refl 13614
law 14049
subst 14048 193 313 12886 14050
subst 13987 14041 13988 14046 14051
subst 13987 13988 13803 14040 14052
refl 13984
law 14054
subst 13986 13614 13803 14053 14055
* 1 13617
= 13618 14057
refl 13615
law 14059
subst 14058 193 313 12886 14060
subst 13800 13984 13804 14056 14061
subst 13800 13804 13612 13983 14062
refl 13616
law 14064
subst 13799 13615 13612 14063 14065
subst 13621 13781 13622 13798 14066
subst 13621 13622 13613 13780 14067
subst 13620 13616 13613 14068 14065
+ 51 313
+ 51 13801
* 14070 14071
+ 51 2012
+ 51 13805
* 14073 14074
= 14075 1
+ 1 13810
+ 51 14077
+ 14071 14078
+ 5 13812
+ 51 14080
+ 14074 14081
= 14082 1
+ 13801 14078
+ 51 14084
+ 13805 14081
+ 51 14086
= 14087 313
= 14086 1
+ 13597 14078
+ 1 14090
+ 421 14081
+ 5 14092
= 14093 8
= 14092 1
+ 13597 14077
+ 51 14096
+ 421 14080
+ 51 14098
= 14099 313
= 14098 1
spec 13834 13810 13835
subst 14101 13828 13610 13839 14102
refl 14097
law 14104
subst 14100 14096 13610 14103 14105
spec 13670 14077 13677
subst 14095 14097 13638 14106 14107
refl 14091
law 14109
subst 14094 14090 13638 14108 14110
spec 13841 14078 13842
subst 14089 14091 13639 14111 14112
subst 14089 13639 13612 13640 14113
refl 14085
law 14115
subst 14088 14084 13612 14114 14116
+ 14074 1
+ 51 13840
= 14118 14119
spec 3166 13801 3167
spec 14120 14078 14121
subst 14083 14085 13613 14117 14122
* 51 14071
* 313 14071
+ 14124 14125
* 51 14074
* 2012 14074
+ 14127 14128
= 14129 1
+ 14071 14125
+ 14074 14128
= 14132 14118
= 14128 1
+ 1 13606
+ 14071 14135
+ 5 13623
+ 14074 14137
= 14138 1
+ 13801 14135
+ 51 14140
+ 13805 14137
+ 51 14142
= 14143 313
= 14142 1
+ 13597 14135
+ 1 14146
+ 421 14137
+ 5 14148
= 14149 8
spec 13834 13606 13835
refl 14147
law 14152
subst 14150 14146 13810 14151 14153
spec 13841 14135 13842
subst 14145 14147 14077 14154 14155
refl 14141
law 14157
subst 14144 14140 14077 14156 14158
spec 14120 14135 14121
subst 14139 14141 14078 14159 14160
* 1 14071
+ 14124 14162
* 5 14074
+ 14127 14164
= 14165 1
+ 14071 14162
+ 14074 14164
= 14168 14118
= 14164 1
+ 52 13883
+ 10303 13885
= 14172 1
+ 1 13883
+ 5 13885
= 14175 8
refl 14174
law 14177
subst 14176 13883 13606 13892 14178
+ 1 13885
= 14172 14180
refl 14171
law 14182
subst 14181 52 1 10365 14183
subst 14173 14174 14135 14179 14184
spec 10372 13801 10373
subst 14170 14171 14135 14185 14186
refl 14167
law 14188
subst 14169 14162 14135 14187 14189
+ 1 14164
= 14165 14191
= 14127 1
+ 12408 13924
+ 12408 13926
= 14195 1
+ 51 13924
+ 51 13926
= 14198 313
refl 14197
law 14200
subst 14199 13924 13801 13953 14201
= 14195 13957
refl 14194
law 14204
subst 14203 12408 51 12423 14205
subst 14196 14197 14071 14202 14206
spec 12430 13801 12431
subst 14193 14194 14071 14207 14208
refl 14163
law 14210
subst 14192 14124 14071 14209 14211
subst 14166 14167 14136 14190 14212
spec 2015 14071 13980
subst 14134 14163 14136 14213 14214
subst 14134 14136 14078 14161 14215
refl 14131
law 14217
subst 14133 14125 14078 14216 14218
+ 1 14128
= 14129 14220
refl 14126
law 14222
subst 14221 14124 14071 14209 14223
subst 14130 14131 14079 14219 14224
* 14073 1
+ 55 2013
= 14226 14227
spec 2016 313 2017
spec 14228 14071 14229
subst 14076 14126 14079 14225 14230
subst 14076 14079 13613 14123 14231
* 193 1
s 14233
* 14070 14234
* 14073 13603
= 14236 14226
= 13603 1
+ 13801 51
+ 13805 51
= 14240 1
+ 51 13597
+ 1 14242
spec 11751 13597 11753
+ 13597 51
+ 1 14245
+ 421 51
+ 5 14247
= 14248 8
= 13668 14005
spec 15 13597 1310
spec 14250 51 14251
refl 14246
law 14253
subst 14249 14245 14242 14252 14254
spec 13841 51 13842
subst 14241 14246 14243 14255 14256
subst 14241 14243 14071 14244 14257
s 13801
= 1 14240
+ 13801 0
s 14261
+ 13805 0
s 14263
= 14264 193
add0 13801
law 14266
refl 14262
law 14268
subst 14265 14261 13801 14267 14269
addS 13801 0
law 14271
subst 14241 14262 14259 14270 14272
refl 14239
law 14274
subst 14260 14239 14259 14273 14275
= 13603 193
= 13602 1
* 313 1
* 2012 5
= 14280 1
+ 55 13597
+ 244 421
= 14283 14005
refl 14282
law 14285
subst 14284 55 1 10855 14286
spec 2015 1 13980
subst 14281 14282 13801 14287 14288
= 13602 64
refl 14233
law 14291
subst 14290 193 313 12886 14292
subst 14278 14279 13801 14289 14293
refl 14234
law 14295
subst 14277 14233 13801 14294 14296
subst 14238 14259 14239 14276 14297
subst 14238 14239 14071 14258 14298
refl 14235
law 14300
subst 14237 14234 14071 14299 14301
* 1 13603
= 13604 14303
s 193
= 7193 1
+ 313 51
+ 2012 51
= 14308 1
+ 51 12867
+ 51 12838
= 14311 313
refl 14310
law 14313
subst 14312 12867 313 12869 14314
spec 3165 51 12863
subst 14309 14310 14070 14315 14316
s 313
= 1 14308
+ 313 0
s 14320
+ 2012 0
s 14322
= 14323 193
add0 313
law 14325
refl 14321
law 14327
subst 14324 14320 313 14326 14328
addS 313 0
law 14330
subst 14309 14321 14318 14329 14331
refl 14307
law 14333
subst 14319 14307 14318 14332 14334
= 7193 193
refl 14305
law 14337
subst 14336 193 313 12886 14338
subst 14306 14318 14307 14335 14339
subst 14306 14307 14070 14317 14340
* 14305 14234
refl 14342
law 14343
subst 14304 14305 14070 14341 14344
subst 13605 14235 14072 14302 14345
subst 13605 14072 13613 14232 14346
subst 13605 13613 13616 14069 14347
subst 13600 193 5 13601 14348
mp 13593 13594 14349
intro 14350
mp 13590 1310 14351
intro 14352
gen 14353
mp 196 13584 14354
intro 14355
dne 14356
intro 14357
gen 14358
mp 429 13582 14359
intro 14360
spec 198 1 1310
spec 1378 1 1379
mp 326 14363 1310
subst 4764 1 0 1310 5016
mp 1376 14364 14365
intro 14366
mp 192 14362 14367
intro 14368
gen 14369
mp 420 14361 14370
intro 14371
imp 407 89
all 14373
= 8918 17
imp 14375 89
all 14376
imp 14377 89
imp 14378 89
imp 691 14379
imp 14380 89
imp 14381 89
all 14382
imp 14383 89
* 193 5
spec 397 14385 1310
spec 14384 17 14386
imp 699 89
all 14388
imp 14389 89
spec 14388 1 1310
imp 8925 699
* 459 1
+ 14393 5
= 14394 590
imp 14395 89
all 14396
imp 14397 89
imp 14398 89
imp 6673 14399
imp 14400 89
imp 14401 6682
all 14402
= 400 597
imp 14404 89
all 14405
imp 14406 89
imp 14407 89
imp 268 14408
imp 14409 89
= 597 270
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
imp 268 14415
imp 14416 89
imp 14410 14417
all 14418
all 14419
spec 411 112 1310
spec 14420 17 14421
spec 14403 5 14422
spec 14392 1 14423
mp 407 14424 1310
mp 277 14391 14425
intro 14426
mp 14390 1310 14427
intro 14428
gen 14429
mp 14374 14387 14430
intro 14431
dne 14432
gen 14433
gen 14434
gen 14435
mp 418 14372 14436
intro 14437
mp 406 1310 9064
intro 14439
dne 14440
mp 268 1310 14441
mp 404 1310 1310
intro 14443
intro 14444
mp 406 1310 14445
intro 14446
dne 14447
spec 542 1 1310
= 1 9077
subst 14450 400 127 1310 9085
subst 5372 400 270 9086 14451
mp 271 14449 14452
intro 14453
mp 544 1310 14454
intro 14455
gen 14456
mp 403 14448 14457
intro 14458
dne 14459
mp 274 14442 14460
intro 14461
intro 14462
gen 14463
gen 14464
gen 14465
gen 14466
mp 412 14438 14467
intro 14468
= 386 168
imp 14470 89
all 14471
imp 14472 89
imp 14473 89
imp 384 14474
imp 14475 89
imp 14476 89
all 14477
imp 14478 89
imp 396 14479
all 14480
= 7 168
imp 14482 89
all 14483
imp 14484 89
+ 979 5
= 14486 0
imp 14487 89
all 14488
imp 14489 89
imp 14490 89
imp 14485 14491
imp 14492 89
imp 14493 89
all 14494
imp 14495 89
ind 396
+ 58 0
= 14498 0
imp 14499 89
all 14500
imp 14501 89
imp 14502 89
imp 317 14503
imp 14504 89
spec 14494 0 1310
mp 317 1310 12808
* 193 0
+ 14508 0
= 14509 0
spec 14500 0 1310
* 6 0
+ 14512 0
= 14513 1
mul0 193
law 14515
add0 14508
law 14517
subst 14514 14508 0 14516 14518
mp 14510 14511 14519
intro 14520
mp 14502 14507 14521
intro 14522
mp 14505 14506 14523
intro 14524
mp 14496 14497 14525
+ 646 5
= 14527 380
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
imp 11916 14532
imp 14533 89
imp 14534 89
all 14535
imp 14536 89
mp 390 1310 1310
intro 14538
intro 14539
mp 392 1310 14540
intro 14541
dne 14542
+ 5765 5
= 14544 636
imp 14545 89
all 14546
imp 14547 89
imp 14548 89
imp 12007 14549
imp 14550 89
imp 14551 89
all 14552
imp 14553 89
= 6 380
imp 14555 89
= 6896 636
imp 14557 89
all 14558
imp 14559 89
+ 646 168
= 14561 380
imp 14562 89
all 14563
imp 14564 89
imp 14565 89
imp 14560 14566
imp 14567 89
spec 14552 6 1310
imp 12837 89
= 6901 5
imp 14571 89
all 14572
imp 14573 89
imp 14570 14574
imp 6154 14575
spec 210 6 1310
spec 14576 380 14577
mp 8246 14578 1310
mp 14556 14579 1310
mp 14560 1310 14580
+ 385 6
= 14582 168
spec 14563 1 1310
+ 643 168
= 14585 1
s 386
s 9107
= 14588 193
refl 14587
law 14590
subst 14589 386 17 1310 14591
addS 385 5
law 14593
subst 14586 14587 168 14592 14594
mp 14583 14584 14595
intro 14596
mp 14565 14581 14597
intro 14598
mp 14568 14569 14599
intro 14600
mp 14554 1310 14601
intro 14602
+ 646 0
= 14604 380
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
imp 5903 14609
imp 14610 89
spec 14552 0 1310
spec 317 112 1310
mp 5903 1310 14613
* 380 193
+ 14615 0
= 14616 168
spec 14606 193 1310
+ 9538 0
= 14619 1
+ 385 380
= 9383 1
+ 64 1
+ 64 168
= 14623 14624
= 1 636
= 1 168
refl 6
law 14628
subst 14627 6 380 1310 14629
refl 380
law 14631
subst 14626 380 6 14630 14632
+ 58 6
refl 14634
law 14635
subst 14625 6 380 14633 14636
subst 14622 14582 168 14595 14637
mulS 380 1
law 14639
add0 14615
law 14641
subst 14620 14615 14621 14640 14642
subst 14620 14621 168 14638 14643
mp 14617 14618 14644
intro 14645
mp 14608 14614 14646
intro 14647
mp 14611 14612 14648
intro 14649
mp 14554 1310 14650
intro 14651
mp 14556 14603 14652
intro 14653
dne 14654
mp 14554 1310 14655
intro 14656
gen 14657
mp 389 14543 14658
intro 14659
dne 14660
intro 14661
mp 392 1310 9273
intro 14663
dne 14664
mp 384 14662 14665
mp 14537 1310 14666
intro 14667
gen 14668
mp 395 1310 14669
intro 14670
dne 14671
intro 14672
gen 14673
mp 14481 14526 14674
gen 14675
mp 398 14469 14676
intro 14677
= 8 380
imp 14679 89
all 14680
imp 14681 89
imp 14682 365
imp 326 14683
all 14684
imp 14685 369
imp 14686 89
imp 14687 89
imp 326 14688
imp 14689 89
imp 14690 89
all 14691
imp 14692 89
imp 377 14693
all 14694
imp 216 89
all 14696
imp 14697 89
imp 14698 365
imp 326 14699
all 14700
imp 14701 200
imp 14702 89
imp 14703 89
imp 326 14704
imp 14705 89
imp 14706 89
all 14707
imp 14708 89
ind 377
= 59 168
imp 14711 89
all 14712
imp 14713 89
imp 14698 14714
imp 326 14715
all 14716
imp 102 89
imp 14717 14718
imp 14719 89
imp 14720 89
imp 317 14721
imp 14722 89
spec 14707 193 1310
= 313 0
imp 14725 89
all 14726
imp 14727 89
spec 181 0 1310
imp 108 326
imp 322 14730
all 14731
spec 125 51 1310
spec 14732 1 14733
spec 14731 0 14734
mp 326 14735 1310
mp 14698 14736 1310
mp 14728 14729 14737
intro 14738
dne 14739
intro 14740
intro 14741
gen 14742
mp 14717 1310 14743
mp 102 14744 8900
intro 14745
mp 14720 14507 14746
intro 14747
mp 14723 14724 14748
intro 14749
mp 14709 14710 14750
= 8 636
imp 14752 89
all 14753
imp 14754 89
imp 14755 365
imp 326 14756
all 14757
imp 710 89
imp 14758 14759
imp 14760 89
imp 14761 89
imp 326 14762
imp 14763 89
imp 14764 89
all 14765
imp 14766 89
* 5 168
= 313 14768
imp 14769 89
all 14770
imp 14771 89
* 17 380
= 59 14773
imp 14774 89
all 14775
imp 14776 89
imp 14682 14777
imp 326 14778
all 14779
= 113 14768
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
imp 14780 14785
imp 14786 89
imp 14787 89
imp 14772 14788
imp 14789 89
spec 14765 14047 1310
= 313 168
imp 14792 89
all 14793
imp 14794 89
spec 333 1 1310
spec 332 6 14796
mp 326 14797 1310
spec 317 5 1310
mp 14795 14798 14799
mp 14772 1310 14800
imp 14627 89
= 70 112
imp 14803 89
all 14804
imp 14805 89
= 70 148
imp 14807 89
all 14808
imp 14809 89
imp 14806 14810
spec 346 1 1310
spec 345 5 14812
spec 14811 168 14813
imp 445 494
imp 326 14815
spec 14816 1 1310
mp 326 14817 1310
spec 348 17 12131
spec 209 168 12129
mp 14682 14820 1310
mp 14802 14821 1310
mp 384 14819 14822
mp 361 14818 14823
mp 365 14814 14824
mp 14777 1310 14825
intro 14826
= 64 14768
spec 14775 5 1310
= 1985 14773
subst 4764 1 168 1310 5016
= 385 4762
spec 66 168 1310
spec 14832 5 14833
subst 14830 168 1 14831 14834
mp 14828 14829 14835
intro 14836
mp 14777 1310 14837
intro 14838
mp 14802 14827 14839
intro 14840
dne 14841
intro 14842
intro 14843
gen 14844
mp 14780 1310 14845
= 8 14768
imp 14847 89
all 14848
imp 14849 89
spec 8035 1 8036
spec 9780 14047 14851
mp 121 14852 1310
spec 356 1 1310
spec 355 6 14854
mp 14795 14855 14799
mp 14850 14853 14856
mp 14784 14846 14857
intro 14858
mp 14787 14801 14859
intro 14860
mp 14790 14791 14861
intro 14862
intro 14863
mp 121 1310 1310
intro 14865
intro 14866
mp 370 1310 14867
intro 14868
dne 14869
mp 121 14864 14870
intro 14871
mp 368 1310 1310
intro 14873
intro 14874
mp 370 1310 14875
intro 14876
dne 14877
mp 368 14872 14878
intro 14879
mp 371 1310 1310
intro 14881
intro 14882
mp 373 1310 14883
intro 14884
dne 14885
mp 371 14880 14886
intro 14887
mp 373 1310 8203
intro 14889
dne 14890
mp 326 14888 14891
intro 14892
mp 374 14893 1310
mp 14767 1310 14894
intro 14895
gen 14896
mp 376 1310 14897
intro 14898
dne 14899
intro 14900
gen 14901
mp 14695 14751 14902
gen 14903
mp 379 14678 14904
intro 14905
+ 10306 1
= 14907 69
imp 14908 89
all 14909
imp 14910 89
= 25 10306
imp 14912 89
all 14913
imp 14914 89
= 113 11134
imp 14916 89
all 14917
imp 14918 89
+ 11134 1
= 14920 5
imp 14921 89
all 14922
imp 14923 89
imp 14924 121
imp 14919 14925
spec 9781 10303 9782
spec 14926 59 14927
= 5 10303
imp 5637 121
spec 110 5 1310
spec 14930 10303 14931
= 1 10306
refl 10303
law 14934
subst 14933 10303 5 10329 14935
mp 14929 14932 14936
mp 14915 14928 14937
= 14920 148
imp 14939 89
all 14940
imp 14941 89
imp 326 14942
imp 11938 14943
= 147 1591
imp 14945 89
all 14946
imp 14947 89
imp 108 14948
imp 9831 14949
all 14950
= 3100 112
imp 14952 89
all 14953
imp 14954 89
+ 1599 1
= 14956 148
imp 14957 89
all 14958
imp 14959 89
imp 108 14960
imp 14955 14961
all 14962
all 14963
spec 157 5 1310
spec 14964 5 14965
spec 14951 51 14966
spec 14944 1 14967
mp 8238 14968 8240
mp 326 14969 1310
mp 14911 14938 14970
intro 14971
gen 14972
gen 14973
mp 357 14906 14974
intro 14975
+ 5028 1
= 14977 12838
imp 14978 89
all 14979
imp 14980 89
= 11013 18
imp 14982 89
all 14983
imp 14984 89
imp 14985 9778
all 14986
spec 166 5 1310
spec 14987 1 14988
spec 164 51 14989
= 169 12838
imp 14991 89
all 14992
imp 14993 89
= 14977 168
imp 14995 89
all 14996
imp 14997 89
+ 5033 1
= 14999 380
imp 15000 89
all 15001
imp 15002 89
= 14999 5
imp 15004 89
all 15005
imp 15006 89
imp 6154 15007
imp 15003 15008
+ 5069 1
= 15010 17
imp 15011 89
all 15012
imp 15013 89
= 15010 5
imp 15015 89
all 15016
imp 15017 89
imp 108 15018
imp 15014 15019
all 15020
spec 125 12838 1310
spec 15021 6 15022
spec 15009 12867 15023
= 12838 6
imp 12841 15007
spec 110 12838 1310
spec 15026 6 15027
subst 14627 6 2012 12856 14629
subst 12841 2012 6 15029 12839
mp 15025 15028 15030
mp 14998 15024 15031
= 7 12838
imp 15033 89
all 15034
imp 15035 89
= 740 168
imp 15037 89
all 15038
imp 15039 89
imp 186 6154
imp 15040 15041
spec 6167 193 6168
spec 15042 12867 15043
mp 173 15044 1310
= 193 12867
imp 12866 186
spec 110 193 1310
spec 15047 12867 15048
subst 12870 12867 313 12869 12884
subst 12866 313 12867 15050 12886
mp 15046 15049 15051
mp 15036 15045 15052
mp 14994 15032 15053
mp 14981 14990 15054
intro 15055
gen 15056
gen 15057
mp 350 14976 15058
intro 15059
= 1977 430
imp 15061 89
all 15062
imp 15063 89
* 112 64
= 15065 69
spec 15062 64 1310
* 127 1552
= 15068 1
* 335 5
* 1591 17
= 15071 1985
refl 15070
law 15073
subst 15072 335 17 1310 15074
= 1 15071
spec 11625 1 11626
spec 1594 5 15077
subst 15076 15070 15065 15078 15074
subst 15069 15070 69 15075 15079
mp 15066 15067 15080
intro 15081
mp 15064 1310 15082
intro 15083
gen 15084
mp 338 1310 15085
intro 15086
dne 15087
intro 15088
gen 15089
gen 15090
gen 15091
mp 347 15060 15092
intro 15093
+ 12408 1
= 15095 69
imp 15096 89
all 15097
imp 15098 89
= 313 12408
imp 15100 89
all 15101
imp 15102 89
= 15095 5
imp 15104 89
all 15105
imp 15106 89
imp 15107 326
imp 15103 15108
spec 14732 12408 14733
spec 15109 59 15110
= 51 12408
= 51 1
imp 15113 326
spec 110 51 1310
spec 15114 12408 15115
= 1 12408
refl 12408
law 15118
subst 15117 12408 51 12423 15119
mp 15112 15116 15120
mp 15103 15111 15121
= 15095 148
imp 15123 89
all 15124
imp 15125 89
imp 326 15126
imp 571 15127
= 9842 1591
imp 15129 89
all 15130
imp 15131 89
imp 108 15132
imp 441 15133
all 15134
spec 9857 5 9858
spec 15135 51 15136
spec 15128 1 15137
mp 322 15138 1310
mp 326 15139 1310
mp 15099 15122 15140
intro 15141
intro 15142
gen 15143
gen 15144
mp 334 15094 15145
intro 15146
imp 97 317
spec 175 0 1310
spec 15148 1 15149
mp 97 15150 11898
gen 15151
mp 318 15147 15152
intro 15153
= 51 251
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
imp 249 15159
imp 15160 89
= 51 270
imp 15162 89
all 15163
imp 15164 89
imp 15165 89
imp 268 15166
imp 15167 89
= 51 289
imp 15169 89
all 15170
imp 15171 89
imp 15172 89
imp 287 15173
imp 15174 89
imp 15168 15175
imp 262 15176
all 15177
all 15178
imp 15161 89
imp 15179 15180
imp 15181 89
imp 15182 89
imp 15161 15183
imp 15184 89
imp 15185 89
all 15186
imp 15187 89
spec 310 51 1310
s 12408
= 243 15190
imp 15191 89
all 15192
imp 15193 89
* 1 15190
+ 15195 51
= 51 15196
imp 15197 89
all 15198
imp 15199 89
imp 15200 89
imp 15194 15201
imp 15202 89
* 168 51
s 15204
= 7 15205
imp 15206 89
all 15207
imp 15208 89
* 1 15205
+ 15210 5
= 51 15211
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
imp 15209 15216
imp 15217 89
* 281 51
s 15219
= 280 15220
imp 15221 89
all 15222
imp 15223 89
* 1 15220
+ 15225 278
= 51 15226
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
imp 15224 15231
imp 15232 89
imp 15218 15233
imp 262 15234
all 15235
all 15236
imp 15203 89
imp 15237 15238
imp 15239 89
imp 15240 89
imp 15203 15241
imp 15242 89
spec 15186 51 1310
+ 242 0
= 15245 15190
spec 15192 0 1310
= 15245 1
+ 51 51
= 1 15190
= 15190 1
= 1 15249
= 15249 1
+ 51 0
s 15254
= 15255 193
add0 51
law 15257
refl 15255
law 15259
subst 15256 15254 51 15258 15260
addS 51 0
law 15262
subst 15253 15255 242 15261 15263
refl 15249
law 15265
subst 15252 15249 242 15264 15266
= 15190 193
refl 15190
law 15269
subst 15268 12408 51 12423 15270
subst 15251 242 15249 15267 15271
subst 15250 15190 15249 15272 15270
+ 15249 0
add0 15249
law 15275
= 15245 12872
refl 15245
law 15278
subst 15277 242 15249 15267 15279
subst 15248 15274 15249 15276 15280
subst 15248 15249 15190 15273 15281
mp 15246 15247 15282
intro 15283
mp 15194 1310 15284
* 0 15190
+ 15286 51
= 51 15287
spec 15198 0 1310
= 1 15287
= 15287 1
+ 0 51
spec 3 51 1310
= 15287 12867
= 15286 1
* 0 15249
spec 49 15249 1310
= 15286 48
refl 15286
law 15299
subst 15298 15190 15249 15272 15300
subst 15295 15296 0 15297 15301
refl 15287
law 15303
subst 15294 15286 0 15302 15304
subst 15291 15292 51 15293 15305
subst 15290 15287 51 15306 15304
mp 15288 15289 15307
intro 15308
mp 15200 15285 15309
intro 15310
mp 15203 1310 15311
mp 15237 1310 8302
mp 15203 15313 15311
intro 15314
mp 15240 15312 15315
intro 15316
mp 15243 15244 15317
intro 15318
mp 15188 15189 15319
intro 15320
mp 312 15154 15321
intro 15322
mp 186 1310 9618
intro 15324
dne 15325
intro 15326
gen 15327
gen 15328
mp 241 15323 15329
intro 15330
imp 4764 89
spec 209 5 12129
imp 369 361
spec 206 5 1310
spec 15334 1 15335
mp 200 15336 1310
mp 204 15333 15337
spec 14930 1 14931
subst 4764 1 5 1310 5016
mp 104 15339 15340
mp 108 1310 15341
intro 15342
mp 15332 15338 15343
intro 15344
gen 15345
gen 15346
mp 237 15331 15347
intro 15348
imp 117 89
= 221 220
* 112 193
= 220 15352
= 17 112
imp 15353 15354
imp 4577 15355
= 15352 221
= 112 5
imp 15357 15358
imp 9778 15359
all 15360
spec 226 5 1310
spec 15361 17 15362
spec 15356 1 15363
imp 14759 445
spec 206 17 1310
spec 15365 5 15366
mp 15350 15367 1310
mp 457 15364 15368
* 112 6
= 1 15370
refl 220
law 15372
subst 15371 220 221 1310 15373
mp 15351 15369 15374
subst 4574 5 17 15375 4759
mp 37 1310 15376
intro 15377
= 15352 220
imp 15379 5777
imp 132 15380
* 127 193
= 15382 221
= 127 5
imp 15383 15384
imp 8032 15385
all 15386
spec 226 17 1310
spec 15387 5 15388
spec 15381 1 15389
mp 117 15390 1310
mp 222 15391 1310
mp 37 1310 15392
intro 15393
mp 15350 15378 15394
intro 15395
dne 15396
intro 15397
gen 15398
gen 15399
gen 15400
mp 230 15349 15401
intro 15402
= 14047 0
= 127 128
= 1 5072
refl 5038
law 15407
subst 15406 5038 112 5076 15408
subst 15405 0 1 14365 15409
subst 5778 113 17 1310 15410
intro 15411
= 14623 0
= 10964 0
imp 15414 191
spec 218 64 1310
spec 15415 1 15416
+ 1552 5
= 15418 1
= 1 14768
mulS 1 5
law 15421
refl 14047
law 15423
subst 15420 14047 14623 15422 15424
subst 15419 14047 0 1310 15425
mp 15413 15417 15426
mp 191 15412 15427
intro 15428
+ 15370 14047
+ 15370 0
= 15430 15431
+ 1 14768
= 15433 12872
= 14768 0
imp 15434 15435
+ 1 14773
= 15437 13
= 14773 5
imp 15438 15439
all 15440
spec 46 14047 1310
spec 15441 0 15442
spec 15436 15370 15443
* 127 168
+ 15445 14768
= 15446 1
* 113 6
* 1975 168
= 15449 1
* 17 6
* 112 168
= 15452 1
+ 15445 0
= 1 15454
add0 15370
law 15456
refl 15431
law 15458
subst 15455 15431 15370 15457 15459
= 1 15445
refl 15370
law 15462
subst 15461 15370 15451 1310 15463
subst 15453 15370 15431 15460 15464
= 15449 1308
refl 15448
law 15467
subst 15466 113 17 1310 15468
subst 15450 15451 15431 15465 15469
+ 10924 112
+ 64 15471
+ 1 15472
= 1 15449
* 5029 2012
+ 5 127
* 15476 5023
= 15477 1
+ 1 64
+ 15479 15471
+ 13098 1
+ 5 10964
= 15481 15482
spec 22 64 10252
spec 15483 15471 15484
* 1 2012
* 112 2012
+ 15486 15487
* 5 5023
* 127 5023
+ 15489 15490
= 15491 1
+ 15479 15487
+ 13098 15490
= 15494 15481
= 15490 1
+ 112 10924
spec 5066 10924 5067
+ 11134 148
* 127 51
+ 15500 146
= 15501 1
+ 112 148
+ 127 146
= 15504 128
refl 15503
law 15506
subst 15505 148 10924 11650 15507
= 15501 13391
spec 53 112 1310
refl 15499
law 15511
subst 15509 11134 112 15510 15512
subst 15502 15503 15497 15508 15513
* 127 313
+ 15500 1977
= 15515 15516
spec 13176 51 13177
spec 15517 5 15518
subst 15496 15499 15497 15514 15519
subst 15496 15497 15471 15498 15520
refl 15493
law 15522
subst 15495 15487 15471 15521 15523
+ 1 15490
= 15491 15525
= 15489 1
+ 52 64
+ 10303 1552
+ 1 1552
= 15529 15530
refl 15528
law 15532
subst 15531 52 1 10365 15533
spec 10372 5 10373
subst 15527 15528 15479 15534 15535
refl 15488
law 15537
subst 15526 15486 15479 15536 15538
subst 15492 15493 15480 15524 15539
* 15476 1
+ 59 1977
= 15541 15542
spec 79 112 10383
spec 15543 2012 15544
subst 15478 15488 15480 15540 15545
subst 15478 15480 15473 15485 15546
* 5029 6
* 15476 168
= 15549 15541
refl 15548
law 15551
subst 15550 6 2012 12856 15552
spec 5066 1 5067
subst 15466 113 5029 15554 15468
subst 15450 15548 15475 15553 15555
subst 15450 15475 15473 15547 15556
subst 15474 15448 15473 15557 15468
+ 15471 15479
+ 10947 127
+ 15560 13098
= 15561 1
+ 64 112
+ 1 15563
+ 10924 15564
+ 1552 127
+ 5 15566
+ 10947 15567
= 15568 1
+ 10924 15563
+ 1 15570
+ 10947 15566
+ 5 15572
= 15573 8
+ 10947 10964
+ 1552 12283
= 15575 15576
spec 13283 64 13284
spec 15577 112 15578
refl 15571
law 15580
subst 15574 15570 15472 15579 15581
spec 13283 1 13284
spec 12285 15563 15583
subst 15569 15571 15473 15582 15584
+ 112 15479
+ 10924 15586
+ 127 13098
+ 10947 15588
= 15589 12283
= 15588 1
+ 112 64
+ 1 15592
+ 127 1552
+ 5 15594
= 15595 8
spec 5066 64 5067
refl 15593
law 15598
subst 15596 15592 15563 15597 15599
spec 10717 64 10718
subst 15591 15593 15564 15600 15601
refl 15587
law 15603
subst 15590 15586 15564 15602 15604
+ 15560 1
+ 10947 128
= 15606 15607
+ 11061 5
+ 15609 1
= 15610 13279
all 15611
spec 23 10924 1310
spec 15612 112 15613
spec 15608 15479 15614
subst 15562 15587 15565 15605 15615
subst 15562 15565 15473 15585 15616
+ 15471 14047
+ 15560 14768
= 15619 15606
= 14768 1
= 14768 59
subst 15622 6 2012 12856 15424
subst 15621 15486 15479 15536 15623
refl 15618
law 15625
subst 15620 14047 15479 15624 15626
= 15446 15433
= 15445 1
= 15445 1977
subst 15630 6 2012 12856 15463
subst 15629 15487 15471 15521 15631
refl 15430
law 15633
subst 15628 15370 15471 15632 15634
subst 15447 15618 15559 15627 15635
subst 15447 15559 15473 15617 15636
subst 15447 15473 15448 15558 15637
subst 15447 15448 15431 15470 15638
mp 15432 15444 15639
mp 15404 15429 15640
mp 5777 1310 15641
intro 15642
gen 15643
mp 116 1310 15644
intro 15645
dne 15646
intro 15647
intro 15648
gen 15649
gen 15650
gen 15651
mp 227 15403 15652
intro 15653
+ 5 193
= 15655 0
= 193 0
imp 15656 15657
imp 217 15658
all 15659
= 12872 0
= 0 0
imp 15661 15662
ind 217
refl 0
law 15665
intro 15666
mp 15663 15664 15667
= 9 0
nz 8
law 15670
s 18
= 15672 1
+ 17 6
= 1 15674
addS 5 1
law 15676
refl 15655
law 15678
subst 15675 15655 9 15677 15679
subst 15673 15655 0 1310 15680
mp 15669 15671 15681
intro 15682
dne 15683
intro 15684
intro 15685
gen 15686
mp 15660 15668 15687
gen 15688
mp 219 15654 15689
intro 15690
spec 6167 1 6168
spec 11892 5 15692
spec 7174 1 7175
mp 108 15694 1310
mp 187 15695 1310
mp 186 15693 15696
mp 204 15697 1310
mp 8283 8284 15698
intro 15699
dne 15700
intro 15701
intro 15702
gen 15703
gen 15704
mp 215 15691 15705
intro 15706
mp 192 14362 1310
spec 1303 1 1310
+ 636 5
= 15710 1
= 1 133
refl 135
law 15713
subst 15712 135 17 1310 15714
subst 5781 17 135 15715 5789
= 15710 128
+ 51 5029
+ 112 193
+ 127 6
= 1 15720
= 15720 1
+ 112 313
+ 127 2012
= 15724 1
+ 51 113
+ 51 1975
= 15727 313
refl 15726
law 15729
subst 15728 113 5029 15554 15730
+ 127 313
+ 51 128
= 15732 15733
spec 10707 51 10708
spec 15734 1 15735
subst 15725 15726 15718 15731 15736
= 15720 128
refl 15719
law 15739
subst 15738 193 313 12886 15740
subst 15722 15723 15718 15737 15741
subst 15721 15719 15718 15742 15740
+ 5058 1
+ 10452 5
= 15745 1
+ 10452 1
= 15747 15733
spec 3166 112 3167
spec 15748 1 15749
subst 15746 15726 15718 15731 15750
= 15710 13
refl 740
law 15753
subst 15752 380 5058 5086 15754
subst 15711 15744 15718 15751 15755
subst 15711 15718 15719 15743 15756
subst 15717 193 5 13601 15757
subst 15711 135 17 15716 15758
mp 1264 15709 15759
intro 15760
mp 1305 1310 15761
intro 15762
gen 15763
mp 196 15708 15764
intro 15765
dne 15766
mp 1267 1310 15767
intro 15768
= 112 113
= 1 5038
refl 5036
law 15772
subst 15771 5036 17 5042 15773
subst 15770 0 1 14365 15774
subst 6451 25 5 1310 15775
mp 37 1310 15776
intro 15777
dne 15778
mp 1267 1310 15779
intro 15780
mp 192 15769 15781
intro 15782
dne 15783
mp 1267 1310 15784
intro 15785
gen 15786
mp 107 1310 15787
intro 15788
dne 15789
intro 15790
intro 15791
gen 15792
gen 15793
mp 211 15707 15794
intro 15795
= 8 168
imp 15797 89
all 15798
imp 15799 89
imp 238 15800
all 15801
imp 206 15802
all 15803
imp 97 89
imp 15805 14698
all 15806
ind 206
mp 97 1310 11898
intro 15809
dne 15810
intro 15811
gen 15812
mp 15807 15808 15813
= 25 380
imp 15815 89
all 15816
imp 15817 89
spec 175 1 1310
spec 174 17 15819
spec 15365 1 1310
= 637 6
imp 15822 89
all 15823
imp 15824 89
imp 710 15825
spec 175 17 1310
spec 15826 1 15827
mp 121 15828 1310
subst 6164 193 5 13601 15829
mp 1267 1310 15830
intro 15831
mp 369 15821 15832
mp 361 15820 15833
subst 14755 193 5 13601 15834
mp 15818 1310 15835
intro 15836
gen 15837
mp 196 15708 15838
intro 15839
dne 15840
mp 15800 1310 15841
intro 15842
spec 97 6 1310
subst 14682 0 1 14365 15844
mp 15800 1310 15845
intro 15846
mp 192 15843 15847
intro 15848
dne 15849
intro 15850
gen 15851
intro 15852
gen 15853
mp 15804 15814 15854
mp 207 15796 15855
intro 15856
imp 15657 89
= 6 193
imp 15859 89
all 15860
imp 15861 89
imp 15858 15862
imp 198 15863
all 15864
imp 15662 89
= 0 193
imp 15867 89
all 15868
imp 15869 89
imp 15866 15870
ind 198
mp 15662 1310 15666
intro 15873
dne 15874
intro 15875
mp 15871 15872 15876
= 193 193
spec 15860 1 1310
refl 193
law 15880
mp 15878 15879 15881
intro 15882
intro 15883
intro 15884
gen 15885
mp 15865 15877 15886
mp 199 15857 15887
intro 15888
mp 186 15693 1310
spec 110 1 1310
spec 109 5 15891
subst 4574 5 1 1310 4759
mp 4764 15892 15893
mp 204 15890 15894
mp 8283 8284 15895
intro 15896
intro 15897
gen 15898
gen 15899
mp 190 15889 15900
intro 15901
nz 1
law 15903
= 15655 12842
+ 1 6
= 15906 12872
= 6 0
imp 15907 15908
+ 1 168
= 15910 13
= 168 5
imp 15911 15912
all 15913
spec 46 193 1310
spec 15914 0 15915
spec 15909 5 15916
= 15674 1
= 1 5036
refl 12842
law 15920
subst 15919 12842 5 12846 15921
subst 12822 5 12842 15922 1310
+ 17 2012
= 15924 1
+ 17 313
= 15926 12831
spec 10551 51 10552
spec 15927 1 15928
subst 15925 3164 12819 12829 15929
= 15674 25
subst 15931 193 313 12886 15679
subst 15918 11750 12819 15930 15932
subst 15918 12819 7 12861 15933
subst 15918 7 12842 15923 15934
mp 15905 15917 15935
mp 15657 15904 15936
mp 89 1310 15937
intro 15938
gen 15939
mp 179 1310 15940
intro 15941
dne 15942
intro 15943
gen 15944
mp 182 15902 15945
intro 15946
spec 15038 1 1310
+ 380 5
= 15949 193
= 1 135
refl 25
law 15952
subst 15951 25 5 1310 15953
subst 4574 5 25 15954 4759
= 15949 1
+ 51 42
s 25
s 135
= 1 15959
= 15959 1
+ 42 51
+ 5 112
+ 15963 51
= 15964 1
+ 1 5023
spec 11751 17 11753
+ 1 5028
+ 5 5033
= 15969 8
refl 15968
law 15971
subst 15970 5028 5023 5032 15972
+ 15963 1
= 15974 10549
spec 22 17 10252
spec 15975 51 15976
subst 15965 15968 15966 15973 15977
subst 15965 15966 15957 15967 15978
s 42
= 1 15964
+ 42 0
s 15982
+ 15963 0
s 15984
= 15985 193
add0 42
law 15987
refl 15983
law 15989
subst 15986 15982 42 15988 15990
addS 42 0
law 15992
subst 15965 15983 15980 15991 15993
refl 15962
law 15995
subst 15981 15962 15980 15994 15996
= 15959 193
spec 5030 1 5031
refl 15958
law 16000
subst 15998 25 42 15999 16001
subst 15961 15980 15962 15997 16002
subst 15961 15962 15957 15979 16003
subst 15960 15958 15957 16004 16001
+ 5058 5
= 16006 1
+ 51 135
= 16008 313
refl 12831
law 16010
subst 16009 25 42 15999 16011
= 15744 15726
spec 3166 17 3167
spec 16013 1 16014
subst 16007 12831 15957 16012 16015
= 15949 13
refl 169
law 16018
subst 16017 168 5023 5052 16019
subst 15956 12830 15957 16016 16020
subst 15956 15957 15958 16005 16021
subst 15950 25 5 15955 16022
mp 170 15948 16023
intro 16024
mp 15040 1310 16025
intro 16026
gen 16027
mp 107 1310 16028
intro 16029
dne 16030
intro 16031
gen 16032
gen 16033
mp 176 15947 16034
intro 16035
spec 130 1 1310
+ 113 5
= 16038 18
= 11013 113
= 1975 112
imp 16040 16041
= 7723 8
= 7722 5
imp 16043 16044
all 16045
spec 40 113 1310
spec 16046 17 16047
spec 16042 5 16048
+ 1975 17
= 16050 1
+ 1 15963
+ 133 5
= 1 16053
= 16053 1
+ 17 127
+ 16056 5
= 16057 1
+ 5 5029
spec 32 112 10567
+ 17 1975
= 16061 25
refl 10549
law 16063
subst 16062 113 5029 15554 16064
+ 16056 1
+ 17 128
= 16066 16067
spec 10210 112 10211
spec 16068 1 16069
subst 16058 10549 16059 16065 16070
subst 16058 16059 16052 16060 16071
= 16053 13
spec 5066 5 5067
refl 159
law 16075
subst 16073 135 15963 16074 16076
subst 16055 15974 16052 16072 16077
subst 16054 159 16052 16078 16076
+ 5029 5
+ 15476 17
= 16081 1
+ 1 135
+ 5 133
= 16084 8
refl 16083
law 16086
subst 16085 135 15963 16074 16087
+ 15476 1
= 16089 10716
spec 22 112 10252
spec 16090 5 16091
subst 16082 16083 16052 16088 16092
= 16050 42
refl 16038
law 16095
subst 16094 113 5029 15554 16096
subst 16051 16080 16052 16093 16097
subst 16051 16052 159 16079 16098
subst 16051 159 18 1310 16099
mp 16039 16049 16100
mp 114 16037 16101
intro 16102
mp 132 1310 16103
intro 16104
gen 16105
mp 162 1310 16106
intro 16107
dne 16108
intro 16109
gen 16110
gen 16111
gen 16112
mp 167 16036 16113
intro 16114
* 446 112
+ 16116 1
= 16117 146
imp 16118 89
all 16119
imp 16120 89
* 590 127
+ 16122 1
= 16123 16116
imp 16124 89
all 16125
imp 16126 89
+ 10924 1977
+ 16116 16128
= 16129 146
spec 16125 16128 1310
+ 10947 64
+ 16122 16132
= 16133 1692
= 1 10101
refl 553
law 16136
subst 16135 553 127 1310 16137
subst 5323 127 553 16138 5435
* 10101 5
+ 10947 16140
+ 16122 16141
* 10101 1
= 16142 16143
= 1 1975
refl 113
law 16146
subst 16145 113 17 1310 16147
subst 5781 17 113 16148 5789
= 16142 1
+ 10924 11061
+ 5255 16151
+ 64 16152
* 553 113
* 10101 1975
= 1 16155
= 16155 1
+ 5 446
* 16158 5029
+ 17 590
* 16160 15476
= 16161 1
+ 64 10924
+ 5255 11061
+ 16163 16164
+ 1552 10947
* 127 590
+ 4390 16167
+ 16166 16168
= 16169 1
+ 10924 16164
+ 64 16171
+ 10947 16168
+ 1552 16173
= 16174 10964
+ 10947 10180
+ 4390 12283
= 16176 16177
spec 13283 5255 13284
spec 16178 11061 16179
refl 16172
law 16181
subst 16175 16171 16152 16180 16182
+ 16166 1
= 16184 15576
spec 11081 10924 11082
spec 16185 16164 16186
subst 16170 16172 16153 16183 16187
* 5 5029
* 446 5029
+ 16189 16190
* 17 15476
* 590 15476
+ 16192 16193
= 16194 1
+ 16163 16190
+ 16166 16193
= 16197 16184
= 16193 1
+ 10467 16116
+ 4397 16122
= 16201 1
+ 5255 16116
+ 4390 16122
= 16204 10180
spec 1606 112 1607
refl 16203
law 16207
subst 16205 16116 11061 16206 16208
+ 1 16122
= 16201 16210
refl 16200
law 16212
subst 16211 10467 5255 10780 16213
subst 16202 16203 16164 16209 16214
* 590 8
+ 4397 1588
= 16216 16217
spec 1800 1 1801
spec 16218 112 16219
subst 16199 16200 16164 16215 16220
refl 16196
law 16222
subst 16198 16190 16164 16221 16223
+ 1 16193
= 16194 16225
= 16192 1
+ 59 10924
+ 69 10947
= 16229 13120
refl 16228
law 16231
subst 16230 59 64 12338 16232
spec 10320 1 10321
spec 72 112 16234
subst 16227 16228 16163 16233 16235
refl 16191
law 16237
subst 16226 16189 16163 16236 16238
subst 16195 16196 16165 16224 16239
* 16160 1
+ 70 1588
= 16241 16242
* 135 1
+ 335 59
= 16244 16245
all 16246
spec 80 5 1310
spec 16247 446 16248
spec 16243 5029 16249
subst 16162 16191 16165 16240 16250
subst 16162 16165 16153 16188 16251
* 16158 113
* 16160 1975
= 16254 16241
refl 16253
law 16256
subst 16255 113 5029 15554 16257
* 1 1975
= 16155 16259
spec 10414 5 10415
refl 16154
law 16262
subst 16260 553 16158 16261 16263
subst 16157 16253 16159 16258 16264
subst 16157 16159 16153 16252 16265
subst 16156 16154 16153 16266 16263
+ 5255 10924
+ 64 16268
+ 11061 16269
+ 4390 10947
+ 1552 16271
+ 16167 16272
= 16273 1
+ 11061 16268
+ 64 16275
+ 16167 16271
+ 1552 16277
= 16278 10964
= 16277 1
+ 11061 10924
+ 5255 16281
+ 16167 10947
+ 4390 16283
= 16284 10180
+ 16167 1
+ 1 16167
= 16286 16287
spec 15 11061 1310
spec 16288 10924 16289
refl 16282
law 16291
subst 16285 16281 16151 16290 16292
+ 16167 10180
+ 4390 16286
= 16294 16295
+ 1544 8
+ 1544 1
+ 5 16298
= 16297 16299
all 16300
spec 34 11061 1310
spec 16301 5255 16302
spec 16296 10924 16303
subst 16280 16282 16152 16293 16304
refl 16276
law 16306
subst 16279 16275 16152 16305 16307
+ 16167 10964
+ 1552 16286
= 16309 16310
spec 16301 64 16302
spec 16311 16268 16312
subst 16274 16276 16153 16308 16313
* 553 1
+ 10924 16315
+ 11061 16316
+ 16167 16141
= 16318 16286
= 16141 1
+ 64 5255
+ 10924 16321
+ 1552 4390
+ 10947 16323
= 16324 1
+ 10924 5255
+ 64 16326
+ 10947 4390
+ 1552 16328
= 16329 10964
spec 13121 5255 13122
refl 16327
law 16332
subst 16330 16326 16268 16331 16333
spec 15577 5255 15578
subst 16325 16327 16269 16334 16335
= 16141 12283
= 16140 1
* 16158 1
* 16160 5
= 16340 1
+ 59 10467
+ 69 4397
= 16343 1
+ 64 10467
+ 1552 4397
= 16346 10964
refl 16345
law 16348
subst 16347 10467 5255 10780 16349
= 16343 10784
refl 16342
law 16352
subst 16351 59 64 12338 16353
subst 16344 16345 16321 16350 16354
spec 16243 1 16249
subst 16341 16342 16321 16355 16356
= 16140 64
refl 16315
law 16359
subst 16358 553 16158 16261 16360
subst 16338 16339 16321 16357 16361
refl 16316
law 16363
subst 16337 16315 16321 16362 16364
subst 16320 16322 16269 16336 16365
refl 16317
law 16367
subst 16319 16316 16269 16366 16368
+ 1 16141
= 16142 16370
+ 16116 16316
refl 16372
law 16373
subst 16371 16116 11061 16206 16374
subst 16150 16317 16270 16369 16375
subst 16150 16270 16153 16314 16376
subst 16150 16153 16154 16267 16377
subst 16144 113 17 16149 16378
subst 16134 553 127 16139 16379
mp 16130 16131 16380
intro 16381
mp 16127 1310 16382
intro 16383
gen 16384
mp 116 1310 16385
intro 16386
dne 16387
mp 16121 1310 16388
intro 16389
gen 16390
mp 131 1310 16391
intro 16392
dne 16393
intro 16394
intro 16395
gen 16396
gen 16397
gen 16398
gen 16399
mp 158 16115 16400
intro 16401
+ 1177 1
= 16403 133
imp 16404 89
all 16405
imp 16406 89
+ 590 127
+ 16408 1
= 16409 1177
imp 16410 89
all 16411
imp 16412 89
+ 1177 8
= 16414 133
spec 16411 8 1310
+ 16408 18
= 16417 5029
+ 10101 1
= 16417 16419
= 16417 1
+ 112 446
+ 5 16422
+ 1 16423
+ 553 113
+ 10101 1975
= 1 16426
= 16426 1
+ 16158 5029
+ 16160 15476
= 16430 1
+ 1 16422
+ 5 16432
spec 32 16422 10567
+ 446 5029
+ 5 16435
+ 590 15476
+ 17 16437
= 16438 25
= 16437 1
+ 1 1177
+ 5 16408
= 16442 8
spec 10414 112 10415
refl 16441
law 16445
subst 16443 1177 16422 16444 16446
+ 597 8
+ 5 4512
= 16448 16449
all 16450
spec 34 446 1310
spec 16451 1 16452
spec 3105 112 16453
subst 16440 16441 16432 16447 16454
refl 16436
law 16456
subst 16439 16435 16432 16455 16457
+ 16160 1
+ 17 1030
= 16459 16460
spec 10210 446 10211
spec 16461 5029 16462
subst 16431 16436 16433 16458 16463
subst 16431 16433 16424 16434 16464
+ 16158 113
+ 16160 1975
= 16467 16459
refl 16466
law 16469
subst 16468 113 5029 15554 16470
+ 1 1975
= 16426 16472
refl 16425
law 16474
subst 16473 553 16158 16261 16475
subst 16428 16466 16429 16471 16476
subst 16428 16429 16424 16465 16477
subst 16427 16425 16424 16478 16475
+ 16422 13
+ 127 590
+ 16481 10261
= 16482 1
+ 1 16158
+ 112 16484
+ 5 16160
+ 127 16486
= 16487 1
+ 112 16158
+ 1 16489
+ 127 16160
+ 5 16491
= 16492 8
+ 127 25
= 16494 16067
spec 10707 5 10708
spec 16495 446 16496
refl 16490
law 16498
subst 16493 16489 16423 16497 16499
spec 10717 16158 10718
subst 16488 16490 16424 16500 16501
+ 446 13
+ 112 16503
+ 590 10261
+ 127 16505
= 16506 128
= 16505 1
+ 1 553
+ 5 10101
= 16510 8
refl 16509
law 16512
subst 16511 553 16158 16261 16513
spec 3105 5 16453
subst 16508 16509 16484 16514 16515
refl 16504
law 16517
subst 16507 16503 16484 16516 16518
+ 16481 1
+ 127 1030
= 16520 16521
+ 553 1
= 16523 10704
all 16524
spec 23 112 1310
spec 16525 446 16526
spec 16522 13 16527
subst 16483 16504 16485 16519 16528
subst 16483 16485 16424 16502 16529
+ 16422 8
+ 16481 18
= 16532 16520
refl 16531
law 16534
subst 16533 8 13 10509 16535
+ 1 18
= 16417 16537
refl 16414
law 16539
subst 16538 1177 16422 16444 16540
subst 16421 16531 16480 16536 16541
subst 16421 16480 16424 16530 16542
subst 16421 16424 16425 16479 16543
subst 16420 113 17 16149 16544
subst 16418 553 127 16139 16545
mp 16415 16416 16546
intro 16547
mp 16413 1310 16548
intro 16549
gen 16550
mp 116 1310 16551
intro 16552
dne 16553
mp 16407 1310 16554
intro 16555
gen 16556
mp 131 1310 16557
intro 16558
dne 16559
intro 16560
intro 16561
gen 16562
gen 16563
gen 16564
gen 16565
mp 145 16402 16566
intro 16567
= 10715 17
spec 14953 8 1310
+ 446 18
= 16571 1
= 16571 13
= 1 7722
subst 16574 1975 112 1310 7855
refl 112
law 16576
subst 12085 112 1975 16575 16577
+ 1 15476
+ 7722 5
= 1 16580
= 16580 1
+ 8039 5
= 16583 1
+ 5 5065
spec 32 127 10567
+ 17 553
= 16587 25
spec 10476 1 10477
refl 10716
law 16590
subst 16588 128 5065 16589 16591
+ 8039 1
+ 17 3100
= 16593 16594
spec 10210 127 10211
spec 16595 1 16596
subst 16584 10716 16585 16592 16597
subst 16584 16585 16579 16586 16598
= 16580 13
spec 10476 5 10477
refl 11013
law 16602
subst 16600 1975 15476 16601 16603
subst 16582 16089 16579 16599 16604
subst 16581 11013 16579 16605 16603
+ 127 13
+ 446 10261
= 16608 1
+ 5 7722
= 16610 8
refl 16472
law 16612
subst 16611 1975 15476 16601 16613
spec 3106 1 3107
spec 10706 5 16615
subst 16609 16472 16579 16614 16616
= 16571 3100
refl 10715
law 16619
subst 16618 8 13 10509 16620
subst 16572 16607 16579 16617 16621
subst 16572 16579 11013 16606 16622
subst 16573 1975 112 16578 16623
subst 16572 113 17 16149 16624
mp 16569 16570 16625
intro 16626
mp 14955 1310 16627
intro 16628
gen 16629
mp 116 1310 16630
intro 16631
dne 16632
mp 9778 1310 16633
intro 16634
gen 16635
mp 116 1310 16636
intro 16637
dne 16638
intro 16639
intro 16640
gen 16641
gen 16642
gen 16643
mp 126 16568 16644
intro 16645
= 12842 1
spec 106 0 1310
= 5036 1
subst 16649 5 1 1310 12846
mp 16647 16648 16650
intro 16651
intro 16652
gen 16653
gen 16654
mp 111 16646 16655
intro 16656
= 12867 193
spec 100 51 1310
= 1 6
subst 16660 193 313 12886 15881
subst 12871 313 193 16661 12869
mp 16658 16659 16662
intro 16663
gen 16664
mp 103 16657 16665
intro 16666
spec 95 1 1310
spec 3 1 1310
mp 3 16668 16669
intro 16670
gen 16671
mp 98 16667 16672
intro 16673
= 12872 1
spec 90 0 1310
mp 16675 16676 12876
intro 16677
gen 16678
mp 93 16674 16679
intro 16680
* 69 193
* 17 221
= 16682 16683
imp 84 16684
all 16685
* 59 0
* 5 5062
= 16687 16688
ind 84
* 69 0
= 16691 1
* 5 0
* 17 0
= 16694 70
= 1 16693
mul0 1
law 16697
refl 5062
law 16699
subst 16696 5062 0 16698 16700
refl 16693
law 16702
subst 16695 0 5062 16701 16703
= 1 16694
mul0 5
law 16706
subst 16705 16693 0 16707 16703
subst 1376 16693 16688 16704 16708
mul0 59
law 16710
subst 16692 0 16688 16709 16711
mp 16689 16690 16712
* 430 6
= 16714 1
+ 82 69
* 430 5
+ 16717 430
= 16718 1
+ 83 69
+ 13524 430
= 16721 1
+ 59 5
* 17 16723
+ 69 17
* 112 16725
= 16726 335
= 1 15451
mulS 5 1
law 16729
refl 221
law 16731
subst 16728 221 16723 16730 16732
refl 16724
law 16734
subst 16727 16723 221 16733 16735
= 1 16726
+ 69 1
* 112 16738
+ 13524 335
= 16739 16740
spec 11147 59 11148
spec 16741 5 16742
subst 16737 16724 16720 16743 16735
subst 16722 16724 16683 16736 16744
= 16718 12632
refl 16716
law 16747
subst 16746 82 83 1310 16748
subst 16719 16720 16683 16745 16749
mulS 69 1
law 16751
subst 16715 16716 16683 16750 16752
intro 16753
gen 16754
mp 16686 16713 16755
gen 16756
gen 16757
mp 87 16681 16758
intro 16759
+ 112 17
* 16761 5
= 16762 1
* 1 18
* 5 16761
= 16765 1
+ 1985 64
+ 10924 1552
= 16768 1
+ 70 64
+ 148 1552
+ 148 1
= 16771 16772
spec 66 1 1310
spec 65 5 16774
refl 16770
law 16776
subst 16773 64 59 16775 16777
= 16768 15530
spec 65 17 16774
refl 16767
law 16781
subst 16779 1985 70 16780 16782
subst 16769 16770 77 16778 16783
* 5 113
+ 10924 59
= 16785 16786
spec 73 17 10357
spec 16787 5 16788
subst 16766 16767 77 16784 16789
* 16761 1
* 1 16761
= 16791 16792
spec 66 18 1310
spec 16793 1 16794
subst 16763 16764 77 16790 16795
gen 16796
gen 16797
gen 16798
mp 81 16760 16799
intro 16800
* 17 15655
+ 69 220
= 16802 16803
imp 72 16804
all 16805
* 5 12872
+ 59 16693
= 16807 16808
ind 72
* 17 12842
= 16811 1
= 69 1
+ 59 0
+ 69 0
= 16815 16738
refl 16814
law 16817
subst 16816 0 16693 16708 16818
= 1 16815
add0 59
law 16821
subst 16820 16814 59 16822 16818
subst 16813 16814 16808 16819 16823
= 16811 70
refl 16807
law 16826
subst 16825 12872 1 12876 16827
subst 16812 59 16808 16824 16828
mp 16809 16810 16829
* 112 15674
= 16831 1
* 17 9
* 112 15672
= 16834 1
+ 68 17
* 112 18
+ 16837 112
= 16838 1
+ 71 17
+ 430 148
+ 16841 112
= 16842 1
+ 70 17
+ 69 16844
+ 148 112
+ 430 16846
+ 430 1
= 16847 16848
mulS 17 1
law 16850
subst 15371 220 16844 16851 15373
refl 16845
law 16853
subst 16849 16844 220 16852 16854
+ 16841 1
+ 430 16772
= 16856 16857
+ 5135 5
+ 16859 1
+ 5135 8
= 16860 16861
all 16862
spec 23 69 1310
spec 16863 70 16864
spec 16858 17 16865
subst 16843 16845 16803 16855 16866
= 16838 5029
refl 16836
law 16869
subst 16868 68 71 1310 16870
subst 16839 16840 16803 16867 16871
mulS 17 8
law 16873
subst 16835 16836 16803 16872 16874
= 16831 335
refl 16802
law 16877
subst 16876 15655 9 15677 16878
subst 16832 16833 16803 16875 16879
intro 16880
gen 16881
mp 16806 16830 16882
gen 16883
gen 16884
mp 75 16801 16885
intro 16886
= 221 14385
imp 65 16888
all 16889
= 5062 48
ind 65
= 16693 1
* 0 5
= 1 16894
spec 49 1 1310
refl 48
law 16897
subst 16895 48 0 16896 16898
subst 16893 0 48 16899 16698
mp 16891 16892 16900
= 15451 1
= 16725 1
+ 64 5
= 1 7190
spec 62 1 1310
spec 61 5 16906
refl 14385
law 16908
subst 16905 14385 16904 16907 16909
= 16725 42
refl 16723
law 16912
subst 16911 59 64 1310 16913
subst 16903 16904 14385 16910 16914
subst 16902 16723 14385 16915 16730
intro 16916
gen 16917
mp 16890 16901 16918
gen 16919
mp 67 16887 16920
intro 16921
* 6 193
+ 221 193
= 16923 16924
imp 61 16925
all 16926
+ 5062 0
= 14508 16928
ind 61
= 14512 1
+ 16693 0
= 1 16932
add0 5062
law 16934
refl 16928
law 16936
subst 16933 16928 5062 16935 16937
subst 1376 5062 16928 16938 16701
subst 16931 0 16928 16939 14516
mp 16929 16930 16940
* 168 6
= 16942 1
+ 278 168
= 16944 1
+ 60 6
+ 69 5
+ 16947 168
= 16948 1
+ 60 5
s 16950
+ 16947 17
s 16952
= 16953 1
+ 16723 1
s 16955
+ 16725 5
s 16957
= 16958 1
+ 16723 193
+ 16725 6
= 16961 15906
refl 16960
law 16963
subst 16962 16723 221 16733 16964
= 1 16961
addS 16723 1
law 16967
subst 16966 16960 16956 16968 16964
subst 16959 16960 16924 16965 16969
= 16953 193
+ 16947 1
+ 16738 5
= 16972 16973
+ 523 1
+ 16848 5
= 16975 16976
all 16977
spec 29 59 1310
spec 16978 1 16979
spec 16974 5 16980
refl 16951
law 16982
subst 16971 16950 16955 16981 16983
subst 16954 16956 16924 16970 16984
addS 60 5
law 16986
subst 16949 16951 16924 16985 16987
= 16944 15910
subst 16989 58 60 1310 14636
subst 16945 16946 16924 16988 16990
mulS 6 1
law 16992
subst 16943 14634 16924 16991 16993
intro 16994
gen 16995
mp 16927 16941 16996
gen 16997
mp 63 16922 16998
intro 16999
* 51 193
= 17001 193
imp 56 17002
all 17003
* 51 0
= 17005 0
ind 56
mul0 51
law 17008
mp 17006 17007 17009
* 51 6
= 17011 1
+ 55 51
+ 244 51
= 17014 1
+ 55 0
s 17016
+ 244 0
s 17018
= 17019 1
s 55
= 245 193
refl 17021
law 17023
subst 17022 55 1 1310 17024
= 17019 193
add0 55
law 17027
refl 17017
law 17029
subst 17026 17016 55 17028 17030
subst 17020 17021 193 17025 17031
addS 55 0
law 17033
subst 17015 17017 193 17032 17034
mulS 51 1
law 17036
subst 17012 17013 193 17035 17037
intro 17038
gen 17039
mp 17004 17010 17040
mp 57 17000 17041
intro 17042
= 10303 1
+ 5062 1
+ 16693 5
= 17046 1
= 17046 13
refl 17045
law 17049
subst 17048 5062 0 16698 17050
subst 17047 2 1 16669 17051
mulS 1 0
law 17053
subst 17044 17045 1 17052 17054
gen 17055
mp 54 17043 17056
intro 17057
* 0 193
= 17059 0
imp 49 17060
all 17061
* 0 0
= 17063 0
ind 49
mul0 0
law 17066
mp 17064 17065 17067
* 0 6
= 17069 1
+ 48 0
+ 16894 0
= 17072 1
add0 48
law 17074
subst 17073 48 0 1310 17075
mulS 0 1
law 17077
subst 17070 17071 0 17076 17078
intro 17079
gen 17080
mp 17062 17068 17081
mp 50 17058 17082
intro 17083
= 113 25
imp 17085 5777
= 128 8
imp 17087 15384
all 17088
spec 40 17 1310
spec 17089 5 17090
spec 17086 1 17091
= 135 1
= 15963 1
spec 14 5 12868
subst 17094 13 8 17095 1310
subst 17093 42 8 17096 15999
mp 36 17092 17097
intro 17098
gen 17099
gen 17100
gen 17101
mp 47 17084 17102
intro 17103
+ 17 193
= 17105 15655
imp 17106 37
imp 38 17107
all 17108
= 12842 12872
imp 17110 104
ind 38
subst 16649 12872 1 12876 1310
subst 5637 12842 1 17113 15922
intro 17114
mp 17111 17112 17115
= 15958 9
inj 25 8
law 17118
+ 112 6
= 17120 1
subst 17121 15655 9 15677 1310
= 1 17120
addS 17 1
law 17124
refl 17105
law 17126
subst 17123 17105 15958 17125 17127
subst 15961 17105 9 17122 17128
mp 17117 17119 17129
mp 36 1310 17130
intro 17131
intro 17132
gen 17133
mp 17109 17116 17134
gen 17135
gen 17136
mp 41 17104 17137
intro 17138
+ 112 18
= 17140 1
+ 16761 5
= 17142 1
+ 10261 1
+ 17 112
+ 17145 1
= 17146 10991
spec 10210 17 10211
spec 17147 1 17148
= 17142 13
spec 5030 5 5031
refl 19
law 17152
subst 17150 18 10261 17151 17153
subst 17143 17144 31 17149 17154
= 1 17142
+ 16761 1
= 17157 10990
spec 11015 5 11016
spec 17158 1 17159
subst 17156 19 20 17160 17153
subst 17141 19 31 17155 17161
gen 17162
gen 17163
gen 17164
mp 35 17139 17165
intro 17166
+ 17 13
+ 135 17
= 1 17169
spec 11015 1 11016
spec 10209 5 17171
refl 26
law 17173
subst 17170 26 17168 17172 17174
= 17140 113
refl 20
law 17177
subst 17176 8 13 10509 17178
subst 17141 17168 26 17175 17179
subst 17143 20 26 17180 17160
gen 17181
gen 17182
gen 17183
mp 30 17167 17184
intro 17185
+ 18 193
+ 17 15655
= 17187 17188
imp 21 17189
all 17190
+ 8 0
+ 5 12872
= 17192 17193
ind 21
+ 18 0
= 17196 1
= 18 25
= 1 12842
refl 12872
law 17200
subst 17199 12872 1 12876 17201
refl 8
law 17203
subst 17198 1 12872 17202 17204
add0 8
law 17206
subst 17197 8 17193 17205 17207
mp 17194 17195 17208
+ 16761 6
= 17210 1
s 19
s 17142
= 17213 1
s 20
s 17140
= 17216 1
+ 17 9
+ 112 15672
= 17219 113
refl 17218
law 17221
subst 17220 9 15655 15680 17222
= 1 17219
addS 17 8
law 17225
subst 17224 17218 17215 17226 17222
subst 17217 17218 17188 17223 17227
= 17213 193
refl 17212
law 17230
subst 17229 19 20 1310 17231
subst 17214 17215 17188 17228 17232
addS 18 1
law 17234
subst 17211 17212 17188 17233 17235
intro 17236
gen 17237
mp 17191 17209 17238
gen 17239
gen 17240
mp 24 17186 17241
intro 17242
= 15655 12814
imp 14 17244
all 17245
= 12872 2
ind 14
+ 0 5
= 1 17249
refl 2
law 17251
subst 17250 2 1 16669 17252
subst 16647 1 2 17253 12876
mp 17247 17248 17254
s 13
= 1 12817
spec 11 1 1310
spec 10 5 17258
subst 17257 12814 17256 17259 12888
= 15672 193
refl 9
law 17262
subst 17261 8 13 1310 17263
subst 15673 17256 12814 17260 17264
subst 15918 9 12814 17265 15677
intro 17266
gen 17267
mp 17246 17255 17268
gen 17269
mp 16 17243 17270
intro 17271
+ 6 193
s 15655
= 17273 17274
imp 10 17275
all 17276
+ 193 0
= 17278 12873
ind 10
+ 6 0
= 17281 1
subst 15859 1 12872 17202 15881
add0 193
law 17284
subst 17282 193 12873 17283 17285
mp 17279 17280 17286
+ 168 6
= 17288 1
s 7
s 12820
= 17291 1
s 9
s 15672
= 17294 193
refl 17293
law 17296
subst 17295 9 15655 15680 17297
= 17291 193
refl 17290
law 17300
subst 17299 7 9 1310 17301
subst 17292 17293 17274 17298 17302
addS 6 1
law 17304
subst 17289 17290 17274 17303 17305
intro 17306
gen 17307
mp 17277 17287 17308
gen 17309
mp 12 17272 17310
intro 17311
+ 0 193
= 17313 193
imp 3 17314
all 17315
+ 0 0
= 17317 0
ind 3
add0 0
law 17320
mp 17318 17319 17321
+ 0 6
= 17323 1
s 2
s 17249
= 17326 193
refl 17325
law 17328
subst 17327 2 1 1310 17329
addS 0 1
law 17331
subst 17324 17325 193 17330 17332
intro 17333
gen 17334
mp 17316 17322 17335
mp 4 17312 17336"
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
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 2 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((Nat.succ n1) + n4) = (Nat.succ n0)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((Nat.succ n0) * n2) = (n3 * (Nat.succ n1))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ n0))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n0))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (((Nat.succ n0) * n2) = (n3 * (Nat.succ n1))))))))) :=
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
