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
  peanis_table% "v n2
v n1
+ 0 1
v n3
= 2 3
v n4
s 5
v n0
+ 6 7
= 8 3
bot
imp 9 10
all 11
imp 12 10
z
= 7 14
imp 13 15
+ 3 7
= 17 5
imp 18 10
all 19
imp 20 10
v n6
+ 22 3
v n7
= 23 24
s 14
s 26
+ 27 7
* 26 1
s 29
= 28 30
imp 31 10
all 32
imp 33 10
* 7 30
+ 35 26
= 0 36
imp 37 10
all 38
imp 39 10
imp 40 10
imp 34 41
imp 42 10
s 0
+ 44 7
v n12
= 45 46
imp 47 10
all 48
imp 49 10
s 1
+ 51 7
* 44 3
s 53
= 52 54
imp 55 10
all 56
imp 57 10
* 7 54
+ 59 1
= 5 60
imp 61 10
all 62
imp 63 10
imp 64 10
imp 58 65
imp 66 10
* 44 1
s 68
+ 69 7
s 44
* 71 3
s 72
= 70 73
imp 74 10
all 75
imp 76 10
* 7 73
+ 78 68
= 5 79
imp 80 10
all 81
imp 82 10
imp 83 10
imp 77 84
imp 85 10
imp 67 86
imp 50 87
all 88
all 89
v n5
s 91
+ 92 7
v n10
s 94
* 95 1
s 96
= 93 97
imp 98 10
all 99
imp 100 10
* 7 97
+ 102 91
= 0 103
imp 104 10
all 105
imp 106 10
imp 107 10
imp 101 108
imp 109 10
imp 110 10
imp 90 111
imp 112 10
imp 113 10
imp 43 114
imp 115 10
imp 116 10
all 117
imp 118 10
imp 119 10
all 120
imp 121 10
v n11
= 45 123
imp 124 10
all 125
imp 126 10
imp 127 87
all 128
all 129
v n9
s 131
* 132 1
s 133
= 8 134
imp 135 10
all 136
imp 137 10
* 7 134
+ 139 5
= 0 140
imp 141 10
all 142
imp 143 10
imp 144 10
imp 138 145
imp 146 10
imp 147 10
imp 130 148
imp 149 10
imp 150 10
imp 43 151
imp 152 10
imp 153 10
all 154
imp 155 10
imp 156 10
all 157
imp 158 10
v n8
= 45 160
imp 161 10
all 162
imp 163 10
imp 164 87
all 165
all 166
s 3
+ 168 7
s 22
* 170 1
s 171
= 169 172
imp 173 10
all 174
imp 175 10
* 7 172
+ 177 3
= 0 178
imp 179 10
all 180
imp 181 10
imp 182 10
imp 176 183
imp 184 10
imp 185 10
imp 167 186
imp 187 10
imp 188 10
imp 43 189
imp 190 10
imp 191 10
all 192
imp 193 10
imp 194 10
all 195
imp 196 10
* 1 7
* 198 5
= 199 0
imp 200 10
imp 197 201
imp 202 10
imp 203 10
imp 159 204
imp 205 10
imp 206 10
imp 122 207
imp 208 10
imp 209 10
imp 25 210
imp 211 10
imp 212 10
all 213
imp 214 10
imp 215 10
all 216
imp 217 10
imp 218 10
all 219
imp 220 10
imp 221 10
all 222
imp 223 10
imp 21 224
imp 225 10
imp 16 226
imp 227 10
= 8 0
imp 229 10
all 230
imp 231 10
imp 232 15
+ 0 7
= 234 5
imp 235 10
all 236
imp 237 10
+ 91 3
= 239 24
= 45 94
imp 241 10
all 242
imp 243 10
imp 244 87
all 245
all 246
s 160
* 248 1
s 249
= 8 250
imp 251 10
all 252
imp 253 10
* 7 250
+ 255 5
= 0 256
imp 257 10
all 258
imp 259 10
imp 260 10
imp 254 261
imp 262 10
imp 263 10
imp 247 264
imp 265 10
imp 266 10
imp 43 267
imp 268 10
imp 269 10
all 270
imp 271 10
imp 272 10
all 273
imp 274 10
imp 275 204
imp 276 10
imp 277 10
imp 122 278
imp 279 10
imp 280 10
imp 240 281
imp 282 10
imp 283 10
all 284
imp 285 10
imp 286 10
all 287
imp 288 10
imp 289 10
all 290
imp 291 10
imp 292 10
all 293
imp 294 10
imp 238 295
imp 296 10
imp 233 297
imp 298 10
imp 228 299
imp 4 300
all 301
all 302
all 303
all 304"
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
= 721 219
imp 1117 89
all 1118
imp 1119 89
+ 224 112
= 17 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
imp 1120 1126
imp 1127 89
imp 1128 89
imp 274 1129
imp 1130 89
imp 1131 89
imp 232 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
all 1138
imp 1139 89
= 1 51
imp 1140 1141
all 1142
= 721 842
imp 1144 89
all 1145
imp 1146 89
+ 847 112
= 17 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
imp 1147 1153
imp 1154 89
imp 1155 89
imp 836 1156
imp 1157 89
imp 1158 89
imp 232 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
= 169 575
imp 1168 89
all 1169
imp 1170 89
imp 1171 271
all 1172
all 1173
* 619 5
s 1175
= 721 1176
imp 1177 89
all 1178
imp 1179 89
* 1 1176
+ 1181 112
= 17 1182
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
imp 1180 1187
imp 1188 89
imp 1189 89
imp 1174 1190
imp 1191 89
imp 1192 89
imp 232 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
* 168 1
= 5 1202
imp 1203 89
imp 1201 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1167 1209
all 1210
all 1211
= 618 1176
imp 1213 89
all 1214
imp 1215 89
+ 1181 127
= 17 1217
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
imp 1216 1222
imp 1223 89
imp 1224 89
imp 1174 1225
imp 1226 89
imp 1227 89
imp 232 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
imp 1201 104
imp 1236 1237
all 1238
all 1239
all 1240
imp 983 985
imp 949 1242
imp 913 1243
imp 876 1244
imp 1104 1245
all 1246
all 1247
all 1248
all 1249
all 1250
all 1251
all 1252
= 169 779
imp 1254 89
all 1255
imp 1256 89
imp 1257 271
all 1258
all 1259
* 986 5
s 1261
= 721 1262
imp 1263 89
all 1264
imp 1265 89
* 1 1262
+ 1267 112
= 17 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1266 1273
imp 1274 89
imp 1275 89
imp 1260 1276
imp 1277 89
imp 1278 89
imp 232 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
all 1288
hyp
spec 873 112 1290
= 885 112
imp 1292 89
all 1293
imp 1294 89
= 5 0
imp 1295 1296
= 113 420
imp 1298 89
all 1299
imp 1300 89
+ 568 112
= 1302 746
= 169 1009
imp 1304 89
all 1305
imp 1306 89
imp 1307 271
all 1308
all 1309
s 877
* 1311 5
s 1312
= 885 1313
imp 1314 89
all 1315
imp 1316 89
* 1 1313
+ 1318 420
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
imp 232 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
= 618 888
imp 1339 89
all 1340
imp 1341 89
+ 893 127
= 17 1343
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 1342 1348
imp 1349 89
imp 1350 89
imp 884 1351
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
* 59 420
= 1363 17
imp 1364 89
imp 983 1365
imp 1366 89
imp 1367 89
imp 1362 1368
imp 1369 89
imp 1370 89
imp 1338 1371
imp 1372 89
imp 1373 89
imp 1303 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1301 1388
imp 1389 89
imp 1297 1390
imp 1391 89
+ 829 1
= 1393 127
imp 1394 89
all 1395
imp 1396 89
= 17 0
imp 1397 1398
= 128 568
imp 1400 89
all 1401
imp 1402 89
+ 575 112
= 1404 779
= 885 1049
imp 1406 89
all 1407
imp 1408 89
+ 1054 420
= 17 1410
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
imp 1409 1415
imp 1416 89
imp 1417 89
imp 1045 1418
imp 1419 89
imp 1420 89
imp 232 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
= 169 1046
imp 1430 89
all 1431
imp 1432 89
imp 1433 271
all 1434
all 1435
s 914
* 1437 5
s 1438
= 618 1439
imp 1440 89
all 1441
imp 1442 89
* 1 1439
+ 1444 127
= 17 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 1443 1450
imp 1451 89
imp 1452 89
imp 1436 1453
imp 1454 89
imp 1455 89
imp 232 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
* 59 568
= 1465 17
imp 1466 89
imp 983 1467
imp 1468 89
imp 1469 89
imp 1464 1470
imp 1471 89
imp 1472 89
imp 1429 1473
imp 1474 89
imp 1475 89
imp 1405 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1403 1490
imp 1491 89
imp 1399 1492
imp 1493 89
= 987 420
imp 1495 89
all 1496
imp 1497 89
= 112 0
imp 1498 1499
+ 420 1
= 1501 575
imp 1502 89
all 1503
imp 1504 89
+ 746 112
= 1506 914
= 618 1313
imp 1508 89
all 1509
imp 1510 89
+ 1318 127
= 17 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1511 1517
imp 1518 89
imp 1519 89
imp 1310 1520
imp 1521 89
imp 1522 89
imp 232 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
* 59 575
= 1532 17
imp 1533 89
imp 983 1534
imp 1535 89
imp 1536 89
imp 1531 1537
imp 1538 89
imp 1539 89
imp 1037 1540
imp 1541 89
imp 1542 89
imp 1507 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1505 1557
imp 1558 89
imp 1500 1559
imp 1560 89
* 64 112
= 1562 17
+ 127 420
= 1564 568
+ 420 568
= 1566 575
= 1393 1439
imp 1568 89
all 1569
imp 1570 89
+ 1444 568
= 17 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1571 1577
imp 1578 89
imp 1579 89
imp 1436 1580
imp 1581 89
imp 1582 89
imp 232 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
= 721 888
imp 1592 89
all 1593
imp 1594 89
+ 893 112
= 17 1596
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
imp 1595 1601
imp 1602 89
imp 1603 89
imp 884 1604
imp 1605 89
imp 1606 89
imp 232 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
= 984 112
+ 922 1
= 1617 568
imp 1618 89
all 1619
imp 1620 89
imp 1621 992
= 994 746
imp 1623 89
all 1624
imp 1625 89
= 999 877
v n16
= 169 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 271
all 1633
all 1634
s 1038
* 1636 5
s 1637
= 885 1638
imp 1639 89
all 1640
imp 1641 89
* 1 1638
+ 1643 420
= 17 1644
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
imp 1642 1649
imp 1650 89
imp 1651 89
imp 1635 1652
imp 1653 89
imp 1654 89
imp 232 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1663 1083
imp 1664 89
imp 1665 89
imp 1627 1666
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
imp 1626 1680
imp 1681 89
imp 1622 1682
imp 1683 89
imp 1616 1684
imp 1615 1685
imp 949 1686
imp 1591 1687
imp 1567 1688
+ 568 575
= 1690 746
= 987 1313
imp 1692 89
all 1693
imp 1694 89
+ 1318 575
= 17 1696
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
imp 1695 1701
imp 1702 89
imp 1703 89
imp 1310 1704
imp 1705 89
imp 1706 89
imp 232 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
= 721 1439
imp 1716 89
all 1717
imp 1718 89
+ 1444 112
= 17 1720
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
imp 1719 1725
imp 1726 89
imp 1727 89
imp 1436 1728
imp 1729 89
imp 1730 89
imp 232 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
= 1363 127
+ 886 1
= 1741 575
imp 1742 89
all 1743
imp 1744 89
= 420 0
imp 1745 1746
+ 575 1
= 1748 779
imp 1749 89
all 1750
imp 1751 89
+ 914 112
= 1753 1046
v n17
= 169 1755
imp 1756 89
all 1757
imp 1758 89
imp 1759 271
all 1760
all 1761
s 1001
* 1763 5
s 1764
= 885 1765
imp 1766 89
all 1767
imp 1768 89
* 1 1765
+ 1770 420
= 17 1771
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
imp 1769 1776
imp 1777 89
imp 1778 89
imp 1762 1779
imp 1780 89
imp 1781 89
imp 232 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
= 618 1012
imp 1791 89
all 1792
imp 1793 89
+ 1017 127
= 17 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1794 1800
imp 1801 89
imp 1802 89
imp 1008 1803
imp 1804 89
imp 1805 89
imp 232 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
* 59 779
= 1815 17
imp 1816 89
imp 983 1817
imp 1818 89
imp 1819 89
imp 1814 1820
imp 1821 89
imp 1822 89
imp 1790 1823
imp 1824 89
imp 1825 89
imp 1754 1826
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
imp 1752 1840
imp 1841 89
imp 1747 1842
imp 1843 89
imp 1740 1844
imp 1739 1845
imp 1362 1846
imp 1715 1847
imp 1691 1848
all 1849
+ 575 746
= 1851 779
= 721 1313
imp 1853 89
all 1854
imp 1855 89
+ 1318 112
= 17 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1856 1862
imp 1863 89
imp 1864 89
imp 1310 1865
imp 1866 89
imp 1867 89
imp 232 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
+ 1437 1
= 1877 746
imp 1878 89
all 1879
imp 1880 89
= 568 0
imp 1881 1882
+ 746 1
= 1884 914
imp 1885 89
all 1886
imp 1887 89
+ 877 112
= 1889 1009
v n18
= 169 1891
imp 1892 89
all 1893
imp 1894 89
imp 1895 271
all 1896
all 1897
s 1628
* 1899 5
s 1900
= 885 1901
imp 1902 89
all 1903
imp 1904 89
* 1 1901
+ 1906 420
= 17 1907
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
imp 1905 1912
imp 1913 89
imp 1914 89
imp 1898 1915
imp 1916 89
imp 1917 89
imp 232 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
= 618 1638
imp 1927 89
all 1928
imp 1929 89
+ 1643 127
= 17 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1930 1936
imp 1937 89
imp 1938 89
imp 1635 1939
imp 1940 89
imp 1941 89
imp 232 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
* 59 914
= 1951 17
imp 1952 89
imp 983 1953
imp 1954 89
imp 1955 89
imp 1950 1956
imp 1957 89
imp 1958 89
imp 1926 1959
imp 1960 89
imp 1961 89
imp 1890 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1888 1976
imp 1977 89
imp 1883 1978
imp 1979 89
imp 1466 1980
imp 1876 1981
imp 1464 1982
imp 1429 1983
imp 1852 1984
all 1985
all 1986
+ 1311 1
= 1988 779
imp 1989 89
all 1990
imp 1991 89
= 575 0
imp 1992 1993
+ 779 1
= 1995 877
imp 1996 89
all 1997
imp 1998 89
+ 1046 112
= 2000 1038
v n19
= 169 2002
imp 2003 89
all 2004
imp 2005 89
imp 2006 271
all 2007
all 2008
s 1755
* 2010 5
s 2011
= 885 2012
imp 2013 89
all 2014
imp 2015 89
* 1 2012
+ 2017 420
= 17 2018
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
imp 2016 2023
imp 2024 89
imp 2025 89
imp 2009 2026
imp 2027 89
imp 2028 89
imp 232 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
= 618 1765
imp 2038 89
all 2039
imp 2040 89
+ 1770 127
= 17 2042
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
imp 2041 2047
imp 2048 89
imp 2049 89
imp 1762 2050
imp 2051 89
imp 2052 89
imp 232 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
* 59 877
= 2062 17
imp 2063 89
imp 983 2064
imp 2065 89
imp 2066 89
imp 2061 2067
imp 2068 89
imp 2069 89
imp 2037 2070
imp 2071 89
imp 2072 89
imp 2001 2073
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
imp 1999 2087
imp 2088 89
imp 1994 2089
imp 2090 89
imp 1533 2091
imp 983 2092
imp 1531 2093
imp 1037 2094
imp 1507 2095
all 2096
all 2097
all 2098
+ 1047 1
= 2100 914
imp 2101 89
all 2102
imp 2103 89
imp 2104 992
+ 914 1
= 2106 1046
imp 2107 89
all 2108
imp 2109 89
+ 1009 112
= 2111 1001
v n20
= 169 2113
imp 2114 89
all 2115
imp 2116 89
imp 2117 271
all 2118
all 2119
s 1891
* 2121 5
s 2122
= 885 2123
imp 2124 89
all 2125
imp 2126 89
* 1 2123
+ 2128 420
= 17 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 2127 2134
imp 2135 89
imp 2136 89
imp 2120 2137
imp 2138 89
imp 2139 89
imp 232 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
= 618 1901
imp 2149 89
all 2150
imp 2151 89
+ 1906 127
= 17 2153
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
imp 2152 2158
imp 2159 89
imp 2160 89
imp 1898 2161
imp 2162 89
imp 2163 89
imp 232 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 1080
imp 2173 89
imp 2174 89
imp 2148 2175
imp 2176 89
imp 2177 89
imp 2112 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2110 2192
imp 2193 89
imp 2105 2194
imp 2195 89
imp 985 2196
imp 983 2197
imp 1074 2198
imp 1663 2199
imp 1627 2200
all 2201
all 2202
all 2203
all 2204
= 875 1046
+ 1010 1
= 2207 568
imp 2208 89
all 2209
imp 2210 89
imp 2211 992
= 994 1009
imp 2213 89
all 2214
imp 2215 89
= 999 1628
v n21
= 169 2218
imp 2219 89
all 2220
imp 2221 89
imp 2222 271
all 2223
all 2224
s 2002
* 2226 5
s 2227
= 885 2228
imp 2229 89
all 2230
imp 2231 89
* 1 2228
+ 2233 420
= 17 2234
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
imp 2232 2239
imp 2240 89
imp 2241 89
imp 2225 2242
imp 2243 89
imp 2244 89
imp 232 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2253 1083
imp 2254 89
imp 2255 89
imp 2217 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2216 2270
imp 2271 89
imp 2212 2272
imp 2273 89
imp 985 2274
imp 983 2275
imp 949 2276
imp 1790 2277
imp 2206 2278
all 2279
all 2280
all 2281
all 2282
all 2283
spec 1115 568 1290
spec 2284 127 2285
spec 2205 112 2286
spec 2099 420 2287
spec 1987 17 2288
spec 1850 1 2289
spec 1689 5 2290
= 1566 1
+ 420 127
+ 568 420
= 1 2294
+ 1 568
= 994 2296
spec 15 420 1290
spec 2297 127 2298
refl 2293
law 2300
subst 2295 2293 1564 2299 2301
subst 2292 2293 568 1290 2302
mp 1565 2291 2303
mp 913 2304 1290
mp 1287 2305 1290
mp 949 2306 1290
* 5 17
* 2308 127
= 2309 1
* 59 112
= 2293 568
imp 991 1499
imp 1074 1537
imp 2314 89
imp 2315 89
imp 1037 2316
imp 2317 89
imp 2318 89
imp 1000 2319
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
imp 2330 89
all 2331
imp 2332 89
imp 998 2333
imp 2334 89
imp 2313 2335
imp 2336 89
= 1617 575
imp 2338 89
all 2339
imp 2340 89
imp 2341 992
= 1748 746
imp 2343 89
all 2344
imp 2345 89
= 1753 877
imp 1814 1080
imp 2348 89
imp 2349 89
imp 1663 2350
imp 2351 89
imp 2352 89
imp 2347 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2346 2367
imp 2368 89
imp 2342 2369
imp 2370 89
= 2294 575
= 721 924
imp 2373 89
all 2374
imp 2375 89
+ 929 112
= 17 2377
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 2376 2382
imp 2383 89
imp 2384 89
imp 921 2385
imp 2386 89
imp 2387 89
imp 232 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
* 70 127
= 2397 112
imp 2396 2398
imp 913 2399
imp 1591 2400
imp 2372 2401
imp 2371 2402
= 1741 746
imp 2404 89
all 2405
imp 2406 89
imp 2407 1746
= 1884 779
imp 2409 89
all 2410
imp 2411 89
= 1889 1046
imp 1950 1820
imp 2414 89
imp 2415 89
imp 1790 2416
imp 2417 89
imp 2418 89
imp 2413 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2412 2433
imp 2434 89
imp 2408 2435
imp 2436 89
+ 575 568
= 2438 746
imp 1615 1740
imp 1464 2440
imp 1715 2441
imp 2439 2442
imp 2437 2443
all 2444
= 1877 779
imp 2446 89
all 2447
imp 2448 89
imp 2449 1882
= 1995 914
imp 2451 89
all 2452
imp 2453 89
= 2000 1009
imp 2061 1956
imp 2456 89
imp 2457 89
imp 1926 2458
imp 2459 89
imp 2460 89
imp 2455 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2454 2475
imp 2476 89
imp 2450 2477
imp 2478 89
+ 746 575
= 2480 779
imp 1739 1466
imp 1531 2482
imp 1429 2483
imp 2481 2484
imp 2479 2485
all 2486
all 2487
= 1988 914
imp 2489 89
all 2490
imp 2491 89
imp 2492 1993
= 2106 877
imp 2494 89
all 2495
imp 2496 89
= 2111 1038
imp 2172 2067
imp 2499 89
imp 2500 89
imp 2037 2501
imp 2502 89
imp 2503 89
imp 2498 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2497 2518
imp 2519 89
imp 2493 2520
imp 2521 89
imp 983 1533
imp 1074 2523
imp 1037 2524
imp 1000 2525
imp 2522 2526
all 2527
all 2528
all 2529
= 2100 877
imp 2531 89
all 2532
imp 2533 89
imp 2534 992
+ 877 1
= 2536 1046
imp 2537 89
all 2538
imp 2539 89
+ 1038 112
= 2541 1001
= 618 2012
imp 2543 89
all 2544
imp 2545 89
+ 2017 127
= 17 2547
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
imp 2546 2552
imp 2553 89
imp 2554 89
imp 2009 2555
imp 2556 89
imp 2557 89
imp 232 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 1080
imp 2567 89
imp 2568 89
imp 2148 2569
imp 2570 89
imp 2571 89
imp 2542 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2540 2586
imp 2587 89
imp 2535 2588
imp 2589 89
imp 1814 1242
imp 1663 2591
imp 2347 2592
imp 2590 2593
all 2594
all 2595
all 2596
all 2597
imp 1790 1243
imp 2206 2599
imp 2274 2600
all 2601
all 2602
all 2603
all 2604
all 2605
spec 1252 568 1290
spec 2606 420 2607
spec 2598 112 2608
spec 2530 127 2609
spec 2488 17 2610
spec 2445 5 2611
spec 2403 1 2612
mp 2337 2613 1290
mp 2312 2614 1290
mp 913 2615 1290
mp 949 2616 1290
mp 1287 2617 1290
* 5 112
* 1 2619
* 69 127
= 1 2621
= 2621 1
* 2308 1
* 5 70
= 2624 2625
spec 86 1 1290
spec 85 5 2627
spec 2626 112 2628
* 1 127
= 2621 2630
* 1 17
= 70 2632
spec 66 5 1290
spec 2633 1 2634
refl 2311
law 2636
subst 2631 59 64 2635 2637
subst 2623 1562 2620 2629 2638
subst 2622 2311 2620 2639 2637
subst 2310 2620 2311 2640 2629
subst 2310 2311 17 2618 2641
mp 1563 2307 2642
mp 1561 1290 2643
intro 2644
gen 2645
mp 1289 1291 2646
intro 2647
dne 2648
mp 1494 1290 2649
intro 2650
gen 2651
mp 1289 1291 2652
intro 2653
dne 2654
mp 1392 1290 2655
intro 2656
gen 2657
mp 1289 1291 2658
intro 2659
dne 2660
intro 2661
intro 2662
gen 2663
gen 2664
gen 2665
gen 2666
intro 2667
mp 1101 1290 1290
intro 2669
intro 2670
mp 1103 1290 2671
intro 2672
dne 2673
spec 996 112 1290
mp 876 2675 1290
intro 2676
mp 998 2674 2677
* 69 420
= 2679 112
* 404 568
= 2681 127
* 127 112
* 2683 575
= 2684 420
* 420 127
* 2686 746
= 2687 568
* 568 420
* 2689 779
= 2690 1
= 1 575
= 1741 1012
imp 2693 89
all 2694
imp 2695 89
+ 1017 779
= 17 2697
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 2696 2702
imp 2703 89
imp 2704 89
imp 1008 2705
imp 2706 89
imp 2707 89
imp 232 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
= 1877 1638
imp 2717 89
all 2718
imp 2719 89
+ 1643 914
= 17 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 2720 2726
imp 2727 89
imp 2728 89
imp 1635 2729
imp 2730 89
imp 2731 89
imp 232 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
= 721 1638
imp 2741 89
all 2742
imp 2743 89
+ 1643 112
= 17 2745
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
imp 2744 2750
imp 2751 89
imp 2752 89
imp 1635 2753
imp 2754 89
imp 2755 89
imp 232 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
= 575 1
imp 2764 2765
imp 2740 2766
= 721 1765
imp 2768 89
all 2769
imp 2770 89
+ 1770 112
= 17 2772
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
imp 2771 2777
imp 2778 89
imp 2779 89
imp 1762 2780
imp 2781 89
imp 2782 89
imp 232 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 104
imp 2061 2792
all 2793
spec 1240 914 1290
spec 2794 568 2795
spec 2767 17 2796
mp 2716 2797 1290
mp 1037 2798 1290
refl 568
law 2800
subst 2692 568 17 2799 2801
* 1 420
* 2803 779
= 2804 112
= 1 568
= 1617 1049
imp 2807 89
all 2808
imp 2809 89
+ 1054 746
= 17 2811
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
imp 2810 2816
imp 2817 89
imp 2818 89
imp 1045 2819
imp 2820 89
imp 2821 89
imp 232 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
= 721 1012
imp 2831 89
all 2832
imp 2833 89
+ 1017 112
= 17 2835
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
imp 2834 2840
imp 2841 89
imp 2842 89
imp 1008 2843
imp 2844 89
imp 2845 89
imp 232 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
= 568 1
imp 2854 2855
imp 2716 2856
imp 2764 104
imp 1950 2858
all 2859
spec 1240 779 1290
spec 2860 420 2861
spec 2857 5 2862
mp 2830 2863 1290
mp 1074 2864 1290
refl 420
law 2866
subst 2806 420 5 2865 2867
* 70 779
= 2869 112
= 1 420
= 987 1439
imp 2872 89
all 2873
imp 2874 89
+ 1444 575
= 17 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
imp 2875 2881
imp 2882 89
imp 2883 89
imp 1436 2884
imp 2885 89
imp 2886 89
imp 232 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
= 1617 1313
imp 2896 89
all 2897
imp 2898 89
+ 1318 746
= 17 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2899 2905
imp 2906 89
imp 2907 89
imp 1310 2908
imp 2909 89
imp 2910 89
imp 232 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
= 420 1
imp 1876 2920
imp 2919 2921
= 721 1049
imp 2923 89
all 2924
imp 2925 89
+ 1054 112
= 17 2927
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 2926 2932
imp 2933 89
imp 2934 89
imp 1045 2935
imp 2936 89
imp 2937 89
imp 232 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 104
imp 1074 2947
all 2948
spec 1240 575 1290
spec 2949 127 2950
spec 2922 1 2951
mp 2895 2952 1290
imp 567 271
all 2954
all 2955
* 354 5
s 2957
= 618 2958
imp 2959 89
all 2960
imp 2961 89
* 1 2958
+ 2963 127
= 17 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 2962 2969
imp 2970 89
imp 2971 89
imp 2956 2972
imp 2973 89
imp 2974 89
imp 232 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
+ 779 575
= 999 2984
+ 1 127
+ 1 746
= 2986 2987
= 127 746
imp 2988 2989
+ 1 420
= 2991 13
= 420 5
imp 2992 2993
all 2994
spec 46 112 1290
spec 2995 575 2996
spec 2990 779 2997
+ 914 127
= 2999 1
+ 914 746
= 1 3001
refl 2984
law 3003
subst 3002 2984 914 1290 3004
subst 3000 914 2984 3005 1290
mp 2985 2998 3006
subst 2983 112 575 3007 1290
mp 1739 2953 3008
refl 127
law 3010
subst 2871 127 1 3009 3011
subst 2870 1 127 3012 1290
subst 2805 5 420 2868 3013
subst 2691 17 568 2802 3014
intro 3015
mp 1076 1290 1290
intro 3017
intro 3018
mp 1078 1290 3019
intro 3020
dne 3021
mp 1076 3016 3022
intro 3023
mp 983 1290 1290
intro 3025
intro 3026
mp 1078 1290 3027
intro 3028
dne 3029
mp 983 3024 3030
intro 3031
mp 1079 1290 1290
intro 3033
intro 3034
mp 1081 1290 3035
intro 3036
dne 3037
mp 1079 3032 3038
intro 3039
mp 1074 1290 1290
intro 3041
intro 3042
mp 1081 1290 3043
intro 3044
dne 3045
mp 1074 3040 3046
intro 3047
mp 1082 1290 1290
intro 3049
intro 3050
mp 1084 1290 3051
intro 3052
dne 3053
mp 1082 3048 3054
intro 3055
mp 1037 1290 1290
intro 3057
intro 3058
mp 1084 1290 3059
intro 3060
dne 3061
mp 1037 3056 3062
intro 3063
mp 1085 1290 1290
intro 3065
intro 3066
mp 1087 1290 3067
intro 3068
dne 3069
mp 1085 3064 3070
intro 3071
mp 1000 1290 1290
intro 3073
intro 3074
mp 1087 1290 3075
intro 3076
dne 3077
mp 1000 3072 3078
intro 3079
mp 1088 3080 1290
mp 2688 1290 3081
intro 3082
gen 3083
mp 1090 1290 3084
intro 3085
dne 3086
mp 2685 1290 3087
intro 3088
gen 3089
mp 1093 1290 3090
intro 3091
dne 3092
mp 2682 1290 3093
intro 3094
gen 3095
mp 1096 1290 3096
intro 3097
dne 3098
mp 2680 1290 3099
intro 3100
gen 3101
mp 1099 2678 3102
intro 3103
dne 3104
intro 3105
intro 3106
intro 3107
intro 3108
intro 3109
gen 3110
gen 3111
gen 3112
gen 3113
gen 3114
gen 3115
gen 3116
mp 1253 2668 3117
intro 3118
= 169 986
imp 3120 89
all 3121
imp 3122 89
imp 3123 271
all 3124
all 3125
s 619
* 3127 5
s 3128
= 618 3129
imp 3130 89
all 3131
imp 3132 89
* 1 3129
+ 3134 127
= 17 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
imp 3133 3140
imp 3141 89
imp 3142 89
imp 3126 3143
imp 3144 89
imp 3145 89
imp 232 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
= 721 3129
imp 3155 89
all 3156
imp 3157 89
+ 3134 112
= 17 3159
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 3158 3164
imp 3165 89
imp 3166 89
imp 3126 3167
imp 3168 89
imp 3169 89
imp 232 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 104
imp 3154 3179
all 3180
all 3181
imp 1240 3182
all 3183
= 618 219
imp 3185 89
all 3186
imp 3187 89
+ 224 127
= 17 3189
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
imp 3188 3194
imp 3195 89
imp 3196 89
imp 274 3197
imp 3198 89
imp 3199 89
imp 232 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 1140 104
imp 3208 3209
all 3210
all 3211
ind 1240
= 17 1
= 1 5
spec 1142 1 1290
mp 1140 3216 1290
refl 1
law 3218
subst 3215 1 51 3217 3219
spec 1142 5 1290
mp 3208 3221 1290
subst 3214 51 1 3220 3222
intro 3223
intro 3224
gen 3225
gen 3226
mp 3212 3213 3227
= 17 359
imp 3229 89
imp 983 3230
imp 3231 89
imp 3232 89
all 3233
= 169 922
imp 3235 89
all 3236
imp 3237 89
imp 3238 271
all 3239
all 3240
s 829
* 3242 5
s 3243
= 721 3244
imp 3245 89
all 3246
imp 3247 89
* 1 3244
+ 3249 112
= 17 3250
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
imp 3248 3255
imp 3256 89
imp 3257 89
imp 3241 3258
imp 3259 89
imp 3260 89
imp 232 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
= 5 627
imp 3270 89
imp 1287 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3269 3276
spec 1211 17 1290
spec 3277 5 3278
mp 3154 3279 1290
= 17 627
imp 3281 89
imp 1287 3282
imp 3283 89
imp 3284 89
all 3285
= 618 3244
imp 3287 89
all 3288
imp 3289 89
+ 3249 127
= 17 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3290 3296
imp 3297 89
imp 3298 89
imp 3241 3299
imp 3300 89
imp 3301 89
imp 232 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
= 169 886
imp 3311 89
all 3312
imp 3313 89
imp 3314 271
all 3315
all 3316
s 986
* 3318 5
s 3319
= 721 3320
imp 3321 89
all 3322
imp 3323 89
* 1 3320
+ 3325 112
= 17 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 3324 3331
imp 3332 89
imp 3333 89
imp 3317 3334
imp 3335 89
imp 3336 89
imp 232 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
* 619 1
= 5 3346
imp 3347 89
imp 2396 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3345 3353
spec 1211 112 1290
spec 3354 5 3355
mp 3310 3356 1290
= 112 17
= 127 1
* 619 17
= 3360 1
= 1 112
mp 3281 1290 1290
intro 3363
intro 3364
mp 3283 1290 3365
intro 3366
dne 3367
refl 17
law 3369
subst 3362 17 627 3368 3370
= 3360 3346
= 618 1262
imp 3373 89
all 3374
imp 3375 89
+ 1267 127
= 17 3377
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
imp 3376 3382
imp 3383 89
imp 3384 89
imp 1260 3385
imp 3386 89
imp 3387 89
imp 232 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
= 885 924
imp 3397 89
all 3398
imp 3399 89
+ 929 420
= 17 3401
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
imp 3400 3406
imp 3407 89
imp 3408 89
imp 921 3409
imp 3410 89
imp 3411 89
imp 232 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 2396 3214
imp 3420 3421
imp 1615 104
imp 1362 3423
all 3424
spec 3425 5 1290
spec 3422 1 3426
= 112 624
imp 3428 89
imp 3396 3429
mp 3396 1290 1290
intro 3431
intro 3432
mp 3430 1290 3433
intro 3434
dne 3435
mp 3396 3427 3436
mp 1287 1290 1290
intro 3438
intro 3439
mp 3283 1290 3440
intro 3441
dne 3442
mp 1287 3437 3443
refl 624
law 3445
subst 3372 5 1 3444 3446
subst 3361 627 17 3371 3447
mp 3428 1290 1290
intro 3449
intro 3450
mp 3430 1290 3451
intro 3452
dne 3453
subst 3359 624 17 3448 3454
mp 3358 1290 3455
intro 3456
gen 3457
mp 3286 3357 3458
intro 3459
dne 3460
mp 37 1290 3461
intro 3462
gen 3463
mp 3234 3280 3464
intro 3465
dne 3466
intro 3467
intro 3468
gen 3469
gen 3470
intro 3471
gen 3472
mp 3184 3228 3473
mp 1241 3119 3474
intro 3475
imp 3234 89
= 112 627
imp 3478 89
imp 1287 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
s 3360
= 7 3485
imp 3486 89
all 3487
imp 3488 89
* 1 3485
+ 3490 5
= 112 3491
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
imp 3489 3496
imp 3497 89
imp 3498 89
all 3499
= 420 244
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
imp 242 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
all 3510
spec 391 5 1290
spec 3511 1 3512
spec 389 112 3513
= 127 3346
imp 3515 89
imp 2396 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
spec 3519 1 1290
= 127 225
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
imp 223 3527
imp 3528 89
= 568 244
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 242 3534
imp 3535 89
= 568 263
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 261 3541
imp 3542 89
imp 3536 3543
imp 953 3544
all 3545
all 3546
= 169 958
imp 3548 89
all 3549
imp 3550 89
+ 963 17
= 127 3552
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
imp 3551 3557
imp 3558 89
imp 3559 89
imp 3547 3560
imp 3561 89
imp 3562 89
imp 3529 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
spec 1285 17 1290
* 51 17
s 3570
= 217 3571
imp 3572 89
all 3573
imp 3574 89
* 1 3571
+ 3576 51
= 112 3577
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
imp 3575 3582
imp 3583 89
* 255 127
s 3585
= 254 3586
imp 3587 89
all 3588
imp 3589 89
* 1 3586
+ 3591 252
= 420 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 3590 3597
imp 3598 89
imp 803 3599
imp 1171 3600
all 3601
all 3602
imp 3603 3499
imp 3604 89
imp 3605 89
imp 3584 3606
imp 3607 89
spec 3566 5 1290
mp 3584 1290 1290
= 721 922
imp 3611 89
all 3612
imp 3613 89
= 7 440
imp 3615 89
all 3616
imp 3617 89
* 1 440
+ 3619 5
= 568 3620
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 3618 3625
imp 3626 89
+ 2958 1
s 354
* 3629 420
s 3630
= 3628 3631
imp 3632 89
all 3633
imp 3634 89
* 1 3631
+ 3636 2957
= 568 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3635 3642
imp 3643 89
imp 3627 3644
imp 3614 3645
* 255 568
s 3647
= 254 3648
imp 3649 89
all 3650
imp 3651 89
* 1 3648
+ 3653 252
= 575 3654
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 3652 3659
imp 3660 89
imp 584 3661
imp 3314 3662
all 3663
spec 3664 5 1290
spec 3646 1 3665
= 1748 986
imp 3667 89
all 3668
imp 3669 89
= 721 746
imp 3671 89
all 3672
imp 3673 89
= 1884 5
imp 3675 89
all 3676
imp 3677 89
= 721 5
imp 3679 89
all 3680
imp 3681 89
imp 3678 3682
imp 3674 3683
= 618 17
imp 3685 89
all 3686
imp 3687 89
= 618 5
imp 3689 89
all 3690
imp 3691 89
imp 108 3692
imp 3688 3693
all 3694
spec 125 6 1290
spec 3695 568 3696
spec 3684 829 3697
mp 1171 3698 1290
spec 102 568 1290
mp 3670 3699 3700
mp 3123 3666 3701
mp 803 3702 1290
intro 3703
intro 3704
gen 3705
gen 3706
mp 3603 1290 3707
mp 3498 3708 1290
intro 3709
mp 3605 3610 3710
intro 3711
mp 3608 3609 3712
intro 3713
mp 3568 3569 3714
intro 3715
mp 1287 1290 3716
+ 1176 1
* 3127 17
s 3719
= 3718 3720
imp 3721 89
all 3722
imp 3723 89
* 1 3720
+ 3725 1175
= 112 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 3724 3731
imp 3732 89
= 618 3720
imp 3734 89
all 3735
imp 3736 89
+ 3725 127
= 112 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 3737 3743
imp 3744 89
* 3242 112
s 3746
= 885 3747
imp 3748 89
all 3749
imp 3750 89
* 1 3747
+ 3752 420
= 127 3753
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
imp 3751 3758
imp 3759 89
= 7 3747
imp 3761 89
all 3762
imp 3763 89
+ 3752 5
= 127 3765
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
imp 3764 3770
imp 3771 89
imp 3772 3359
imp 3760 3773
* 3318 127
s 3775
= 169 3776
imp 3777 89
all 3778
imp 3779 89
* 1 3776
+ 3781 17
= 420 3782
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
imp 3780 3787
imp 3788 89
= 7 3776
imp 3790 89
all 3791
imp 3792 89
+ 3781 5
= 420 3794
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
imp 3793 3799
imp 3800 89
imp 3801 104
imp 3789 3802
all 3803
= 169 440
imp 3805 89
all 3806
imp 3807 89
+ 3619 17
= 568 3809
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
imp 3808 3814
imp 3815 89
imp 3627 104
imp 3816 3817
all 3818
all 3819
= 575 518
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
imp 516 3825
imp 3826 89
= 575 673
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
imp 672 3832
imp 3833 89
imp 3834 104
imp 3827 3835
all 3836
all 3837
all 3838
spec 686 17 1290
spec 3839 5 3840
spec 3820 617 3841
spec 3804 112 3842
spec 3774 627 3843
mp 3745 3844 1290
= 885 619
imp 3846 89
all 3847
imp 3848 89
= 1393 829
imp 3850 89
all 3851
imp 3852 89
* 829 112
s 3854
= 7 3855
imp 3856 89
all 3857
imp 3858 89
* 1 3855
+ 3860 5
= 127 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3859 3866
imp 3867 89
+ 958 1
= 3869 3747
imp 3870 89
all 3871
imp 3872 89
+ 3752 957
= 127 3874
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
imp 3873 3879
imp 3880 89
imp 3868 3881
imp 3853 3882
imp 3123 3600
all 3884
spec 3885 127 1290
spec 3883 1 3886
spec 92 617 1290
mp 3849 3887 3888
mp 3498 3889 1290
mp 3733 3845 3890
mp 3478 3717 3891
intro 3892
mp 3481 3522 3893
intro 3894
mp 3521 1290 3895
intro 3896
gen 3897
mp 3500 3514 3898
intro 3899
dne 3900
intro 3901
mp 1155 1290 1290
intro 3903
intro 3904
mp 1157 1290 3905
intro 3906
dne 3907
mp 1155 3902 3908
intro 3909
mp 836 1290 1290
intro 3911
intro 3912
mp 1157 1290 3913
intro 3914
dne 3915
mp 836 3910 3916
intro 3917
mp 1158 1290 1290
intro 3919
intro 3920
mp 1160 1290 3921
intro 3922
dne 3923
mp 1158 3918 3924
intro 3925
mp 232 1290 1290
intro 3927
intro 3928
mp 1160 1290 3929
intro 3930
dne 3931
mp 232 3926 3932
intro 3933
mp 1161 3934 1290
mp 3484 1290 3935
intro 3936
gen 3937
mp 1163 1290 3938
intro 3939
dne 3940
mp 3477 1290 3941
intro 3942
gen 3943
mp 1166 1290 3944
intro 3945
dne 3946
intro 3947
gen 3948
gen 3949
mp 1212 3476 3950
intro 3951
= 5 51
= 17 51
= 618 3571
imp 3955 89
all 3956
imp 3957 89
+ 3576 127
= 112 3959
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
imp 3958 3964
imp 3965 89
= 7 3571
imp 3967 89
all 3968
imp 3969 89
+ 3576 5
= 112 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
imp 3970 3976
imp 3977 89
= 112 1
imp 3978 3979
imp 3966 3980
* 51 112
s 3982
= 169 3983
imp 3984 89
all 3985
imp 3986 89
* 1 3983
+ 3988 17
= 127 3989
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 3987 3994
imp 3995 89
= 7 3983
imp 3997 89
all 3998
imp 3999 89
+ 3988 5
= 127 4001
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
imp 4000 4006
imp 4007 89
imp 4008 104
imp 3996 4009
all 4010
= 568 518
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
imp 516 4016
imp 4017 89
= 568 673
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
imp 672 4023
imp 4024 89
imp 4025 104
imp 4018 4026
all 4027
all 4028
all 4029
spec 686 5 1290
spec 4030 1 4031
spec 684 0 4032
spec 4011 17 4033
spec 3981 51 4034
mp 1128 4035 1290
mp 232 4036 1290
intro 4037
mp 1128 1290 1290
intro 4039
intro 4040
mp 1130 1290 4041
intro 4042
dne 4043
mp 1128 4038 4044
intro 4045
mp 274 1290 1290
intro 4047
intro 4048
mp 1130 1290 4049
intro 4050
dne 4051
mp 274 4046 4052
intro 4053
mp 1131 1290 1290
intro 4055
intro 4056
mp 1133 1290 4057
intro 4058
dne 4059
mp 1131 4054 4060
intro 4061
mp 1133 1290 3929
intro 4063
dne 4064
mp 232 4062 4065
intro 4066
mp 1134 4067 1290
mp 3954 1290 4068
intro 4069
gen 4070
mp 1136 1290 4071
intro 4072
dne 4073
mp 3953 1290 4074
intro 4075
gen 4076
mp 1139 1290 4077
intro 4078
dne 4079
intro 4080
gen 4081
mp 1143 3952 4082
intro 4083
= 987 575
imp 4085 89
all 4086
imp 4087 89
spec 181 568 1290
= 1748 5
imp 4090 89
all 4091
imp 4092 89
= 1617 5
imp 4094 89
all 4095
imp 4096 89
imp 4093 4097
imp 2341 4098
= 1741 17
imp 4100 89
all 4101
imp 4102 89
= 1741 5
imp 4104 89
all 4105
imp 4106 89
imp 108 4107
imp 4103 4108
all 4109
spec 125 829 1290
spec 4110 420 4111
spec 4099 568 4112
mp 991 4113 1290
mp 998 4114 2677
mp 4088 4089 4115
intro 4116
dne 4117
intro 4118
mp 993 1290 4119
+ 746 568
= 4121 779
imp 1615 1534
imp 4123 89
imp 4124 89
imp 1531 4125
imp 4126 89
imp 4127 89
imp 1429 4128
imp 4129 89
imp 4130 89
imp 4122 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
spec 1098 112 1290
+ 575 420
= 4144 746
= 1465 127
imp 4146 89
imp 2396 4147
imp 4148 89
imp 4149 89
imp 1464 4150
imp 4151 89
imp 4152 89
imp 1715 4153
imp 4154 89
imp 4155 89
imp 4145 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
spec 4140 17 1290
+ 568 127
= 4166 575
* 70 420
= 4168 112
imp 4169 89
imp 1287 4170
imp 4171 89
imp 4172 89
imp 913 4173
imp 4174 89
imp 4175 89
imp 1591 4176
imp 4177 89
imp 4178 89
imp 4167 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
spec 4162 5 1290
imp 985 89
imp 983 4186
imp 4187 89
imp 4188 89
imp 949 4189
imp 4190 89
imp 4191 89
imp 913 4192
imp 4193 89
imp 4194 89
imp 876 4195
imp 4196 89
spec 4182 1 1290
mp 876 1290 1290
mp 913 1290 1290
mp 949 1290 1290
mp 985 3025 1290
intro 4202
mp 4188 4201 4203
intro 4204
mp 4191 4200 4205
intro 4206
mp 4194 4199 4207
intro 4208
mp 4197 4198 4209
intro 4210
mp 4184 4185 4211
intro 4212
mp 4164 4165 4213
intro 4214
mp 4142 4143 4215
intro 4216
intro 4217
mp 1101 4120 4218
intro 4219
intro 4220
intro 4221
intro 4222
intro 4223
intro 4224
gen 4225
gen 4226
gen 4227
gen 4228
gen 4229
gen 4230
gen 4231
mp 1116 4084 4232
intro 4233
imp 1167 89
all 4235
imp 4236 89
imp 873 4237
all 4238
imp 1140 89
all 4240
imp 4241 89
ind 873
spec 4240 51 1290
mp 286 4244 1290
intro 4245
mp 4242 4243 4246
imp 3178 89
all 4248
imp 4249 89
spec 4248 58 1290
* 619 112
s 4252
+ 4253 1
= 4254 3129
imp 4255 89
all 4256
imp 4257 89
+ 3134 4252
= 17 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
imp 4258 4264
imp 4265 89
imp 4266 89
imp 3126 4267
imp 4268 89
imp 4269 89
imp 232 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 1201 4278
spec 869 5 1290
spec 4279 1 4280
mp 828 4281 1290
mp 867 4251 4282
intro 4283
mp 4250 1290 4284
intro 4285
gen 4286
mp 872 1290 4287
intro 4288
dne 4289
intro 4290
gen 4291
mp 4239 4247 4292
mp 874 4234 4293
intro 4294
* 619 127
s 4296
+ 4297 1
= 4298 3129
imp 4299 89
all 4300
imp 4301 89
+ 3134 4296
= 17 4303
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
imp 4302 4308
imp 4309 89
imp 4310 89
imp 3126 4311
imp 4312 89
imp 4313 89
imp 232 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
* 829 420
s 4323
+ 4324 1
= 4325 3244
imp 4326 89
all 4327
imp 4328 89
+ 3249 4323
= 17 4330
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
imp 4329 4335
imp 4336 89
imp 4337 89
imp 3241 4338
imp 4339 89
imp 4340 89
imp 232 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
= 7 437
imp 4350 89
all 4351
imp 4352 89
* 1 437
+ 4354 5
= 568 4355
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 4353 4360
imp 4361 89
imp 4362 251
imp 3238 4363
all 4364
all 4365
imp 4366 89
imp 4337 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 584 251
imp 3314 4375
all 4376
all 4377
imp 4378 89
imp 3333 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
* 354 17
= 779 748
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
imp 745 4393
imp 4394 89
imp 4395 251
imp 739 4396
all 4397
all 4398
imp 4399 89
imp 735 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
all 4408
all 4409
spec 771 5 1290
spec 4410 1 4411
spec 769 354 4412
spec 4387 4388 4413
* 986 568
s 4415
+ 4416 1
= 4417 3320
imp 4418 89
all 4419
imp 4420 89
+ 3325 4415
= 17 4422
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
imp 4421 4427
imp 4428 89
imp 4429 89
imp 3317 4430
imp 4431 89
imp 4432 89
imp 232 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
= 169 1437
imp 4442 89
all 4443
imp 4444 89
imp 4445 271
all 4446
all 4447
* 922 575
s 4449
+ 4450 1
s 922
* 4452 5
s 4453
= 4451 4454
imp 4455 89
all 4456
imp 4457 89
* 1 4454
+ 4459 4449
= 17 4460
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
imp 4458 4465
imp 4466 89
imp 4467 89
imp 4448 4468
imp 4469 89
imp 4470 89
imp 232 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
= 112 225
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
imp 223 4484
imp 4485 89
= 420 263
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 261 4491
imp 4492 89
imp 3507 4493
imp 3314 4494
all 4495
all 4496
= 112 4422
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
imp 4421 4502
imp 4503 89
imp 4504 89
imp 4497 4505
imp 4506 89
imp 4507 89
imp 4486 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
spec 4477 5 1290
spec 4511 1 1290
= 217 3983
imp 4516 89
all 4517
imp 4518 89
+ 3988 51
= 127 4520
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
imp 4519 4525
imp 4526 89
= 287 829
imp 4528 89
all 4529
imp 4530 89
= 287 986
imp 4532 89
all 4533
imp 4534 89
* 51 127
s 4536
= 7 4537
imp 4538 89
all 4539
imp 4540 89
* 1 4537
+ 4542 5
= 420 4543
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
imp 4541 4548
imp 4549 89
imp 4550 3978
imp 4535 4551
spec 4365 0 1290
spec 4552 51 4553
spec 291 420 1290
mp 4531 4554 4555
mp 4527 4556 1290
mp 232 1290 4557
= 5 575
imp 4559 89
* 255 420
s 4561
= 254 4562
imp 4563 89
all 4564
imp 4565 89
* 1 4562
+ 4567 252
= 568 4568
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
imp 4566 4573
imp 4574 89
+ 255 1
= 4576 922
imp 4577 89
all 4578
imp 4579 89
+ 3629 1
= 4581 886
imp 4582 89
all 4583
imp 4584 89
* 3629 568
s 4586
= 7 4587
imp 4588 89
all 4589
imp 4590 89
* 1 4587
+ 4592 5
= 575 4593
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
imp 4591 4598
imp 4599 89
* 3629 127
s 4601
= 7 4602
imp 4603 89
all 4604
imp 4605 89
* 1 4602
+ 4607 5
= 420 4608
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
imp 4606 4613
imp 4614 89
imp 4600 4615
imp 4585 4616
imp 755 4362
imp 4445 4618
all 4619
spec 4620 6 1290
spec 4617 58 4621
= 4581 6
imp 4623 89
all 4624
imp 4625 89
imp 3682 4626
spec 175 6 1290
spec 4627 575 4628
mp 953 4629 1290
mp 4580 4622 4630
= 721 779
imp 4632 89
all 4633
imp 4634 89
* 354 568
s 4636
= 7 4637
imp 4638 89
all 4639
imp 4640 89
* 1 4637
+ 4642 5
= 575 4643
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
imp 4641 4648
imp 4649 89
= 3628 4587
imp 4651 89
all 4652
imp 4653 89
+ 4592 2957
= 575 4655
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
imp 4654 4660
imp 4661 89
imp 4650 4662
imp 4635 4663
* 255 575
s 4665
= 254 4666
imp 4667 89
all 4668
imp 4669 89
* 1 4666
+ 4671 252
= 746 4672
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
imp 4670 4677
imp 4678 89
imp 755 4679
imp 918 4680
all 4681
spec 4682 5 1290
spec 4664 1 4683
mp 953 4684 1290
all 4620
= 169 1311
imp 4687 89
all 4688
imp 4689 89
imp 4690 789
all 4691
all 4692
= 721 886
imp 4694 89
all 4695
imp 4696 89
imp 680 4650
imp 4697 4698
imp 4693 4699
= 169 1047
imp 4701 89
all 4702
imp 4703 89
* 168 779
s 4705
= 7 4706
imp 4707 89
all 4708
imp 4709 89
* 1 4706
+ 4711 5
= 914 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 4710 4717
imp 4718 89
imp 4719 755
imp 4704 4720
all 4721
all 4722
imp 4362 755
imp 4445 4724
imp 4723 4725
all 4726
* 168 914
s 4728
= 7 4729
imp 4730 89
all 4731
imp 4732 89
* 1 4729
+ 4734 5
= 877 4735
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
imp 4733 4740
imp 4741 89
imp 4742 788
imp 567 4743
all 4744
all 4745
imp 584 788
imp 796 4747
imp 4746 4748
all 4749
all 4750
* 168 877
s 4752
= 7 4753
imp 4754 89
all 4755
imp 4756 89
* 1 4753
+ 4758 5
= 1046 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 4757 4764
imp 4765 89
= 914 577
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
imp 574 4771
imp 4772 89
imp 4766 4773
imp 567 4774
all 4775
all 4776
= 746 699
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 697 4782
imp 4783 89
imp 4784 4719
imp 796 4785
imp 4777 4786
all 4787
all 4788
all 4789
* 168 1046
s 4791
= 7 4792
imp 4793 89
all 4794
imp 4795 89
* 1 4792
+ 4797 5
= 1009 4798
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 4796 4803
imp 4804 89
imp 4805 584
imp 567 4806
all 4807
all 4808
imp 803 4742
imp 796 4810
imp 4809 4811
all 4812
all 4813
all 4814
all 4815
= 1038 781
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
imp 778 4821
imp 4822 89
imp 4823 584
imp 567 4824
all 4825
all 4826
= 1046 577
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
imp 574 4832
imp 4833 89
imp 803 4834
imp 796 4835
imp 4827 4836
all 4837
all 4838
all 4839
all 4840
all 4841
spec 812 420 1290
spec 4842 127 4843
spec 4816 112 4844
spec 4790 17 4845
spec 4751 986 4846
spec 4727 5 4847
spec 4700 1 4848
mp 4686 4849 1290
mp 3238 4850 1290
mp 251 4851 1290
mp 4362 4685 4852
mp 4575 4631 4853
intro 4854
= 25 746
imp 4856 89
all 4857
imp 4858 89
imp 3214 89
imp 4860 3682
imp 121 4861
spec 210 5 1290
spec 4862 575 4863
= 721 6
imp 4865 89
all 4866
imp 4867 89
imp 4868 121
spec 323 5 1290
spec 4869 575 4870
mp 3238 4871 1290
mp 4859 4864 4872
mp 4560 4873 1290
mp 953 4855 4874
mp 270 1290 4875
intro 4876
* 6 17
s 4878
+ 4879 1
s 6
* 4881 127
s 4882
= 4880 4883
imp 4884 89
all 4885
imp 4886 89
* 1 4883
+ 4888 4878
= 420 4889
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
imp 4887 4894
imp 4895 89
= 1 17
refl 5
law 4898
subst 4897 5 575 1290 4899
+ 888 1
s 886
* 4902 127
s 4903
= 4901 4904
imp 4905 89
all 4906
imp 4907 89
* 1 4904
+ 4909 887
= 420 4910
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
imp 4908 4915
imp 4916 89
* 922 112
s 4918
= 7 4919
imp 4920 89
all 4921
imp 4922 89
* 1 4919
+ 4924 5
= 127 4925
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
imp 4923 4930
imp 4931 89
= 987 4919
imp 4933 89
all 4934
imp 4935 89
+ 4924 575
= 127 4937
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
imp 4936 4942
imp 4943 89
* 886 127
s 4945
= 1617 4946
imp 4947 89
all 4948
imp 4949 89
* 1 4946
+ 4951 746
= 420 4952
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 4950 4957
imp 4958 89
= 7 4946
imp 4960 89
all 4961
imp 4962 89
+ 4951 5
= 420 4964
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 4963 4969
imp 4970 89
imp 4971 2765
imp 4959 4972
* 1437 420
s 4974
= 169 4975
imp 4976 89
all 4977
imp 4978 89
* 1 4975
+ 4980 17
= 568 4981
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
imp 4979 4986
imp 4987 89
= 7 4975
imp 4989 89
all 4990
imp 4991 89
+ 4980 5
= 568 4993
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
imp 4992 4998
imp 4999 89
imp 5000 104
imp 4988 5001
all 5002
= 169 4637
imp 5004 89
all 5005
imp 5006 89
+ 4642 17
= 575 5008
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 5007 5013
imp 5014 89
imp 4650 104
imp 5015 5016
all 5017
all 5018
= 746 518
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
imp 516 5024
imp 5025 89
= 746 673
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
imp 672 5031
imp 5032 89
imp 5033 104
imp 5026 5034
all 5035
all 5036
all 5037
spec 686 112 1290
spec 5038 17 5039
spec 5019 575 5040
spec 5003 568 5041
spec 4973 1 5042
* 922 420
s 5044
= 987 5045
imp 5046 89
all 5047
imp 5048 89
* 1 5045
+ 5050 575
= 568 5051
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
imp 5049 5056
imp 5057 89
= 1617 922
imp 5059 89
all 5060
imp 5061 89
= 1741 886
imp 5063 89
all 5064
imp 5065 89
* 886 568
s 5067
= 7 5068
imp 5069 89
all 5070
imp 5071 89
* 1 5068
+ 5073 5
= 575 5074
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 5072 5079
imp 5080 89
imp 5081 4971
imp 5066 5082
spec 4620 575 1290
spec 5083 568 5084
spec 92 986 1290
mp 5062 5085 5086
mp 5058 5087 1290
mp 4944 5043 5088
= 169 481
imp 5090 89
all 5091
imp 5092 89
* 1 481
+ 5094 17
= 420 5095
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
imp 5093 5100
imp 5101 89
subst 5102 5 575 1290 1290
mp 4932 5089 5103
subst 4917 568 1 5104 1290
subst 4896 575 5 4900 5105
mp 270 1290 5106
intro 5107
mp 4560 4877 5108
intro 5109
dne 5110
intro 5111
intro 5112
gen 5113
gen 5114
mp 3241 1290 5115
mp 4337 5116 1290
intro 5117
mp 4340 4558 5118
intro 5119
mp 4343 4515 5120
intro 5121
mp 4513 4514 5122
intro 5123
intro 5124
mp 4366 1290 1290
intro 5126
intro 5127
mp 4368 1290 5128
intro 5129
dne 5130
mp 4366 5125 5131
intro 5132
mp 4337 1290 1290
intro 5134
intro 5135
mp 4368 1290 5136
intro 5137
dne 5138
mp 4337 5133 5139
intro 5140
mp 4369 5141 1290
mp 4479 1290 5142
intro 5143
gen 5144
mp 4371 1290 5145
intro 5146
dne 5147
mp 4441 1290 5148
intro 5149
gen 5150
mp 4374 4414 5151
intro 5152
dne 5153
intro 5154
mp 735 1290 1290
intro 5156
intro 5157
mp 818 1290 5158
intro 5159
dne 5160
mp 735 5155 5161
intro 5162
mp 816 1290 1290
intro 5164
intro 5165
mp 818 1290 5166
intro 5167
dne 5168
mp 816 5163 5169
intro 5170
mp 819 1290 1290
intro 5172
intro 5173
mp 821 1290 5174
intro 5175
dne 5176
mp 819 5171 5177
intro 5178
mp 821 1290 3929
intro 5180
dne 5181
mp 232 5179 5182
intro 5183
mp 822 5184 1290
mp 4349 1290 5185
intro 5186
gen 5187
mp 824 1290 5188
intro 5189
dne 5190
mp 4322 1290 5191
intro 5192
gen 5193
mp 827 1290 5194
intro 5195
dne 5196
intro 5197
gen 5198
gen 5199
mp 870 4295 5200
intro 5201
* 354 575
s 5203
= 7 5204
imp 5205 89
all 5206
imp 5207 89
* 1 5204
+ 5209 5
= 746 5210
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 5208 5215
imp 5216 89
imp 5217 89
all 5218
imp 788 89
all 5220
imp 5221 89
= 914 244
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
imp 242 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
all 5232
spec 391 568 1290
spec 5233 420 5234
spec 5222 5 5235
= 169 5204
imp 5237 89
all 5238
imp 5239 89
+ 5209 17
= 746 5241
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 5240 5246
imp 5247 89
* 617 746
s 5249
= 7 5250
imp 5251 89
all 5252
imp 5253 89
* 1 5250
+ 5255 5
= 779 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5254 5261
imp 5262 89
* 617 568
s 5264
= 169 5265
imp 5266 89
all 5267
imp 5268 89
* 1 5265
+ 5270 17
= 575 5271
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 5269 5276
imp 5277 89
= 7 5265
imp 5279 89
all 5280
imp 5281 89
+ 5270 5
= 575 5283
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
imp 5282 5288
imp 5289 89
imp 5290 104
imp 5278 5291
* 619 575
s 5293
= 169 5294
imp 5295 89
all 5296
imp 5297 89
* 1 5294
+ 5299 17
= 746 5300
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
imp 5298 5305
imp 5306 89
= 7 5294
imp 5308 89
all 5309
imp 5310 89
+ 5299 5
= 746 5312
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 5311 5317
imp 5318 89
imp 5319 104
imp 5307 5320
all 5321
* 354 746
s 5323
= 169 5324
imp 5325 89
all 5326
imp 5327 89
* 1 5324
+ 5329 17
= 779 5330
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
imp 5328 5335
imp 5336 89
= 7 5324
imp 5338 89
all 5339
imp 5340 89
+ 5329 5
= 779 5342
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 5341 5347
imp 5348 89
imp 5349 104
imp 5337 5350
all 5351
all 5352
= 914 518
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 516 5358
imp 5359 89
= 914 673
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 672 5365
imp 5366 89
imp 5367 104
imp 5360 5368
all 5369
all 5370
all 5371
spec 686 420 1290
spec 5372 127 5373
spec 5353 17 5374
spec 5322 1 5375
spec 5292 5 5376
= 721 127
imp 5378 89
all 5379
imp 5380 89
= 618 420
imp 5382 89
all 5383
imp 5384 89
imp 5263 5290
imp 5385 5386
imp 739 4720
all 5388
spec 5389 17 1290
spec 5387 1 5390
mp 5381 5391 1290
mp 5217 5392 1290
mp 3627 5377 5393
mp 3816 5394 1290
subst 5263 1 5 5395 1290
mp 5248 1290 5396
intro 5397
gen 5398
mp 5219 5236 5399
intro 5400
dne 5401
intro 5402
intro 5403
intro 5404
gen 5405
gen 5406
gen 5407
gen 5408
gen 5409
gen 5410
gen 5411
mp 813 5202 5412
intro 5413
imp 419 339
imp 300 5415
all 5416
+ 420 17
+ 5418 1
= 5419 5
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
imp 5417 5424
imp 5425 89
imp 5426 89
imp 300 5427
imp 5428 89
imp 5429 89
all 5430
+ 1302 1
= 5432 5
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
imp 342 5437
imp 5438 89
imp 5439 89
imp 300 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
spec 352 113 1290
spec 5445 5 5446
imp 788 251
imp 1171 5448
all 5449
all 5450
imp 5451 89
imp 1224 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 755 706
imp 739 5461
all 5462
all 5463
imp 5464 89
all 5465
= 1501 5
imp 5467 89
all 5468
imp 5469 89
= 8 420
imp 5471 89
all 5472
imp 5473 89
imp 5474 339
imp 300 5475
all 5476
= 994 5
imp 5478 89
all 5479
imp 5480 89
imp 788 706
imp 1171 5482
all 5483
all 5484
imp 5485 89
all 5486
imp 5487 89
imp 5481 5488
imp 5477 5489
imp 300 5490
imp 4719 706
imp 567 5492
all 5493
all 5494
imp 5495 89
all 5496
imp 5497 89
imp 4093 5498
imp 342 5499
imp 300 5500
all 5501
= 877 577
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
imp 574 5507
imp 5508 89
imp 5509 706
imp 567 5510
all 5511
all 5512
imp 5513 89
all 5514
imp 5515 89
imp 3678 5516
imp 342 5517
imp 300 5518
all 5519
all 5520
spec 719 127 1290
spec 5521 112 5522
spec 5502 17 5523
spec 5491 1 5524
mp 300 5525 1290
mp 5417 5526 1290
= 1501 5418
imp 5528 89
all 5529
imp 5530 89
= 994 1302
imp 5532 89
all 5533
imp 5534 89
imp 5436 5481
imp 5535 5536
= 1748 17
imp 5538 89
all 5539
imp 5540 89
imp 108 4093
imp 5541 5542
all 5543
+ 127 5
spec 125 127 1290
spec 5544 5545 5546
spec 5537 1 5547
= 5545 5545
spec 5529 5 1290
refl 5545
law 5551
mp 5549 5550 5552
intro 5553
mp 5531 5548 5554
mp 5423 5555 1290
mp 5470 5527 5556
= 885 958
imp 5558 89
all 5559
imp 5560 89
+ 963 420
= 17 5562
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
imp 5561 5567
imp 5568 89
imp 4719 251
imp 953 5570
all 5571
all 5572
imp 5573 89
imp 5569 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
= 618 4253
imp 5583 89
all 5584
imp 5585 89
* 1 4253
+ 5587 127
= 5 5588
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
imp 5586 5593
imp 5594 89
= 127 4355
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
imp 4353 5600
imp 5601 89
= 112 4355
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 4353 5607
imp 5608 89
imp 5602 5609
imp 1171 5610
all 5611
all 5612
imp 5613 89
imp 5595 5614
imp 5615 89
imp 5616 89
all 5617
imp 5474 472
imp 300 5619
all 5620
= 8 568
imp 5622 89
all 5623
imp 5624 89
imp 5625 553
imp 300 5626
all 5627
* 829 127
s 5629
= 169 5630
imp 5631 89
all 5632
imp 5633 89
* 1 5630
+ 5635 17
= 5 5636
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 5634 5641
imp 5642 89
= 420 577
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
imp 574 5648
imp 5649 89
imp 5650 591
imp 953 5651
all 5652
all 5653
imp 5654 89
imp 5643 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 335 5660
imp 5628 5661
imp 549 5662
imp 335 424
imp 300 5664
all 5665
= 5 3809
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
imp 3808 5671
imp 5672 89
= 568 748
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
imp 745 5678
imp 5679 89
= 112 748
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
imp 745 5685
imp 5686 89
imp 5680 5687
imp 567 5688
all 5689
all 5690
imp 5691 89
imp 5673 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 419 5697
imp 5666 5698
imp 415 5699
all 5700
spec 607 1 1290
spec 606 5 5702
spec 5701 112 5703
spec 5663 17 5704
mp 296 5705 1290
mp 5621 5706 1290
= 5432 17
imp 5708 89
all 5709
imp 5710 89
= 113 1302
imp 5712 89
all 5713
imp 5714 89
+ 575 127
= 128 5716
imp 5717 89
all 5718
imp 5719 89
+ 5716 1
= 5721 5
imp 5722 89
all 5723
imp 5724 89
imp 5725 691
imp 5720 5726
= 1501 17
imp 5728 89
all 5729
imp 5730 89
imp 108 5470
imp 5731 5732
all 5733
spec 125 17 1290
spec 5734 5418 5735
spec 5727 5 5736
+ 17 420
= 5738 5418
spec 5713 420 1290
+ 1 112
= 113 5741
spec 15 17 1290
spec 5742 420 5743
mp 5739 5740 5744
intro 5745
mp 5715 5737 5746
mp 5711 5747 1290
mp 117 5707 5748
= 1393 1262
imp 5750 89
all 5751
imp 5752 89
+ 1267 568
= 17 5754
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
imp 5753 5759
imp 5760 89
imp 4742 251
imp 1257 5762
all 5763
all 5764
imp 5765 89
imp 5761 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
spec 5772 1 1290
imp 788 5609
imp 1171 5776
all 5777
all 5778
imp 5779 89
imp 5595 5780
imp 5781 89
spec 5577 17 1290
mp 5595 1290 1290
= 420 4643
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
imp 4641 5789
imp 5790 89
= 127 4643
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
imp 4641 5796
imp 5797 89
imp 5791 5798
imp 3674 5799
= 420 748
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
imp 745 5805
imp 5806 89
imp 5680 5807
imp 1257 5808
all 5809
spec 5810 5 1290
spec 5800 1 5811
mp 1171 5812 1290
* 354 779
s 5814
= 7 5815
imp 5816 89
all 5817
imp 5818 89
* 1 5815
+ 5820 5
= 914 5821
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
imp 5819 5826
imp 5827 89
imp 5828 5791
imp 3674 5829
imp 4742 5680
imp 1257 5831
all 5832
spec 5833 5 1290
spec 5830 1 5834
mp 1171 5835 1290
mp 788 5836 1290
mp 5602 5813 5837
intro 5838
intro 5839
gen 5840
gen 5841
mp 5779 5784 5842
intro 5843
mp 5782 5783 5844
intro 5845
mp 5579 5775 5846
intro 5847
intro 5848
mp 5613 1290 1290
intro 5850
intro 5851
mp 5615 1290 5852
intro 5853
dne 5854
mp 5613 5849 5855
intro 5856
intro 5784
intro 5858
mp 5615 1290 5859
intro 5860
dne 5861
mp 5595 5857 5862
intro 5863
mp 5616 5864 1290
mp 5774 1290 5865
intro 5866
gen 5867
mp 5618 5749 5868
intro 5869
dne 5870
mp 5582 1290 5871
intro 5872
gen 5873
mp 5466 5557 5874
intro 5875
dne 5876
intro 5877
mp 5423 1290 1290
intro 5879
intro 5880
mp 5425 1290 5881
intro 5882
dne 5883
mp 5423 5878 5884
intro 5885
mp 5417 1290 1290
intro 5887
intro 5888
mp 5425 1290 5889
intro 5890
dne 5891
mp 5417 5886 5892
intro 5893
mp 5426 1290 1290
intro 5895
intro 5896
mp 5428 1290 5897
intro 5898
dne 5899
mp 5426 5894 5900
intro 5901
mp 300 1290 1290
intro 5903
intro 5904
mp 5428 1290 5905
intro 5906
dne 5907
mp 300 5902 5908
intro 5909
mp 5429 5910 1290
mp 5460 1290 5911
intro 5912
gen 5913
mp 5431 5447 5914
intro 5915
dne 5916
gen 5917
gen 5918
gen 5919
gen 5920
mp 772 5414 5921
intro 5922
= 169 127
imp 5924 89
all 5925
imp 5926 89
imp 755 5609
imp 5927 5928
all 5929
all 5930
imp 5931 89
all 5932
imp 5933 89
imp 335 5934
all 5935
= 25 17
imp 5937 89
all 5938
imp 5939 89
spec 5935 5 1290
spec 92 5 1290
mp 5940 5941 5942
intro 5943
= 169 617
imp 5945 89
all 5946
imp 5947 89
imp 5948 5928
all 5949
all 5950
imp 5951 89
all 5952
imp 5953 89
imp 479 5954
imp 5935 5955
all 5956
= 2 17
imp 5958 89
all 5959
imp 5960 89
imp 236 707
all 5962
all 5963
imp 5964 89
all 5965
imp 5966 89
imp 5961 5967
ind 5935
= 0 244
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
imp 242 5974
imp 5975 89
imp 4362 5976
imp 236 5977
all 5978
all 5979
spec 5965 0 1290
= 169 17
imp 5982 89
all 5983
imp 5984 89
spec 181 5 1290
= 721 0
imp 5987 89
all 5988
imp 5989 89
imp 97 3682
imp 5990 5991
spec 3695 0 3696
spec 5992 5 5993
mp 236 5994 1290
spec 97 5 1290
mp 5961 5995 5996
mp 5985 5986 5997
intro 5998
dne 5999
intro 6000
intro 6001
gen 6002
gen 6003
mp 5980 5981 6004
intro 6005
intro 6006
mp 5968 5969 6007
mp 335 1290 1290
= 169 619
imp 6010 89
all 6011
imp 6012 89
imp 788 591
imp 6013 6014
all 6015
all 6016
imp 6017 89
all 6018
imp 6019 89
imp 4650 89
all 6021
imp 755 89
all 6023
imp 6024 89
= 779 244
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 242 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
all 6035
spec 391 420 1290
spec 6036 127 6037
spec 6025 5 6038
imp 4719 5687
imp 833 6040
all 6041
all 6042
imp 6043 89
all 6044
imp 6045 89
* 617 420
s 6047
= 169 6048
imp 6049 89
all 6050
imp 6051 89
* 1 6048
+ 6053 17
= 5 6054
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
imp 6052 6059
imp 6060 89
imp 5807 5687
imp 739 6062
all 6063
all 6064
imp 6065 89
imp 6061 6066
imp 6067 89
imp 6068 89
all 6069
= 287 420
imp 6071 89
all 6072
imp 6073 89
= 59 568
imp 6075 89
all 6076
imp 6077 89
imp 5474 6078
imp 300 6079
all 6080
* 619 568
s 6082
= 169 6083
imp 6084 89
all 6085
imp 6086 89
* 1 6083
+ 6088 17
= 5 6089
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6087 6094
imp 6095 89
= 568 781
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
imp 778 6101
imp 6102 89
= 112 781
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
imp 778 6108
imp 6109 89
imp 6103 6110
imp 1171 6111
all 6112
all 6113
imp 6114 89
imp 6096 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 5474 6120
imp 6081 6121
imp 6074 6122
= 287 568
imp 6124 89
all 6125
imp 6126 89
= 59 575
imp 6128 89
all 6129
imp 6130 89
imp 335 6131
imp 300 6132
all 6133
= 5 5241
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
imp 5240 6139
imp 6140 89
= 575 4712
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
imp 4710 6146
imp 6147 89
= 112 4712
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
imp 4710 6153
imp 6154 89
imp 6148 6155
imp 567 6156
all 6157
all 6158
imp 6159 89
imp 6141 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 5625 6165
imp 6134 6166
imp 6127 6167
all 6168
= 746 577
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
imp 574 6174
imp 6175 89
imp 6176 591
imp 567 6177
all 6178
all 6179
imp 6180 89
imp 563 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 335 6186
imp 556 6187
imp 549 6188
all 6189
all 6190
spec 607 5 1290
spec 6191 112 6192
spec 6169 17 6193
spec 6123 1 6194
mp 415 6195 1290
= 8 575
imp 6197 89
all 6198
imp 6199 89
imp 6200 6078
imp 300 6201
spec 6202 1 1290
mp 300 6203 1290
= 25 420
imp 6205 89
all 6206
imp 6207 89
imp 5470 108
imp 6208 6209
spec 125 1 1290
spec 124 112 6211
spec 6210 420 6212
mp 419 6213 1290
mp 1403 6214 1290
mp 5625 6204 6215
intro 6216
intro 6217
gen 6218
mp 427 6196 6219
= 1748 127
imp 6221 89
all 6222
imp 6223 89
imp 3678 108
imp 4859 6225
spec 124 568 6211
spec 6226 112 6227
* 617 575
s 6229
= 7 6230
imp 6231 89
all 6232
imp 6233 89
* 1 6230
+ 6235 5
= 746 6236
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
imp 6234 6241
imp 6242 89
= 8 746
imp 6244 89
all 6245
imp 6246 89
imp 6243 6247
= 8 779
imp 6249 89
all 6250
imp 6251 89
imp 788 6252
all 6253
= 8 914
imp 6255 89
all 6256
imp 6257 89
imp 5229 6258
all 6259
all 6260
spec 612 568 1290
spec 6261 420 6262
spec 6254 17 6263
spec 6248 1 6264
mp 4650 6265 1290
mp 6200 6228 6266
mp 6224 6267 1290
mp 419 6220 6268
imp 4742 6110
imp 3123 6270
all 6271
all 6272
imp 6273 89
all 6274
imp 6275 89
spec 6274 1 1290
= 5 420
imp 6278 89
= 721 575
imp 6280 89
all 6281
imp 6282 89
= 568 5342
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 5341 6288
imp 6289 89
= 127 5342
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 5341 6295
imp 6296 89
imp 6290 6297
imp 6283 6298
= 420 4712
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
imp 4710 6304
imp 6305 89
imp 6148 6306
imp 953 6307
all 6308
spec 6309 5 1290
spec 6299 1 6310
mp 739 6311 1290
* 354 914
s 6313
= 7 6314
imp 6315 89
all 6316
imp 6317 89
* 1 6314
+ 6319 5
= 877 6320
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
imp 6318 6325
imp 6326 89
imp 6327 6290
imp 6283 6328
imp 4766 6148
imp 953 6330
all 6331
spec 6332 5 1290
spec 6329 1 6333
mp 739 6334 1290
mp 4719 6335 1290
mp 5807 6312 6336
intro 6337
= 25 568
imp 6339 89
all 6340
imp 6341 89
spec 4862 420 4863
spec 4869 420 4870
mp 833 6344 1290
mp 6342 6343 6345
mp 6279 6346 1290
mp 739 6338 6347
mp 5687 1290 6348
intro 6349
* 6 746
s 6351
= 169 6352
imp 6353 89
all 6354
imp 6355 89
* 1 6352
+ 6357 17
= 127 6358
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 6356 6363
imp 6364 89
subst 4897 5 420 1290 4899
* 829 779
s 6367
= 7 6368
imp 6369 89
all 6370
imp 6371 89
* 1 6368
+ 6373 5
= 914 6374
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
imp 6372 6379
imp 6380 89
* 986 746
s 6382
= 7 6383
imp 6384 89
all 6385
imp 6386 89
* 1 6383
+ 6388 5
= 127 6389
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
imp 6387 6394
imp 6395 89
= 618 6368
imp 6397 89
all 6398
imp 6399 89
+ 6373 127
= 914 6401
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
imp 6400 6406
imp 6407 89
* 986 914
s 6409
= 885 6410
imp 6411 89
all 6412
imp 6413 89
* 1 6410
+ 6415 420
= 877 6416
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
imp 6414 6421
imp 6422 89
= 7 6410
imp 6424 89
all 6425
imp 6426 89
+ 6415 5
= 877 6428
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 6427 6433
imp 6434 89
imp 6435 3359
imp 6423 6436
* 922 877
s 6438
= 169 6439
imp 6440 89
all 6441
imp 6442 89
* 1 6439
+ 6444 17
= 1046 6445
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
imp 6443 6450
imp 6451 89
= 7 6439
imp 6453 89
all 6454
imp 6455 89
+ 6444 5
= 1046 6457
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
imp 6456 6462
imp 6463 89
imp 6464 104
imp 6452 6465
all 6466
* 354 1046
s 6468
= 169 6469
imp 6470 89
all 6471
imp 6472 89
* 1 6469
+ 6474 17
= 1009 6475
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
imp 6473 6480
imp 6481 89
= 7 6469
imp 6483 89
all 6484
imp 6485 89
+ 6474 5
= 1009 6487
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
imp 6486 6492
imp 6493 89
imp 6494 104
imp 6482 6495
all 6496
all 6497
= 1038 518
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
imp 516 6503
imp 6504 89
= 1038 673
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
imp 672 6510
imp 6511 89
imp 6512 104
imp 6505 6513
all 6514
all 6515
all 6516
spec 686 779 1290
spec 6517 746 6518
spec 6498 420 6519
spec 6467 112 6520
spec 6437 1 6521
mp 6408 6522 1290
mp 6381 6523 1290
subst 6396 112 1 6524 1290
intro 6525
* 6 914
s 6527
= 169 6528
imp 6529 89
all 6530
imp 6531 89
* 1 6528
+ 6533 17
= 877 6534
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
imp 6532 6539
imp 6540 89
subst 2806 420 5 6366 2867
subst 6541 5 420 6542 1290
mp 6381 6526 6543
subst 6365 420 5 6366 6544
mp 5687 1290 6545
intro 6546
mp 6279 6350 6547
intro 6548
dne 6549
intro 6550
intro 6551
gen 6552
gen 6553
mp 6043 6277 6554
intro 6555
intro 6556
mp 6065 1290 1290
intro 6558
intro 6559
mp 6067 1290 6560
intro 6561
dne 6562
mp 6065 6557 6563
intro 6564
mp 6061 1290 1290
intro 6566
intro 6567
mp 6067 1290 6568
intro 6569
dne 6570
mp 6061 6565 6571
intro 6572
mp 6068 6573 1290
mp 6276 1290 6574
intro 6575
gen 6576
mp 6070 6269 6577
intro 6578
dne 6579
mp 6046 1290 6580
intro 6581
gen 6582
mp 6022 6039 6583
intro 6584
dne 6585
mp 6020 1290 6586
intro 6587
gen 6588
mp 5933 6009 6589
intro 6590
dne 6591
intro 6592
= 25 168
imp 6594 89
all 6595
imp 6596 89
imp 186 108
imp 6597 6598
spec 124 193 6211
spec 6599 17 6600
spec 102 1 1290
mp 102 6601 6602
mp 479 6603 1290
mp 335 6593 6604
intro 6605
intro 6606
gen 6607
mp 5957 6008 6608
mp 5936 5944 6609
intro 6610
intro 6611
intro 6612
gen 6613
gen 6614
gen 6615
gen 6616
mp 720 5923 6617
intro 6618
+ 526 5
= 6620 420
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
imp 672 6625
imp 6626 89
+ 526 17
= 6628 420
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 516 6633
imp 6634 89
= 721 6048
imp 6636 89
all 6637
imp 6638 89
* 6048 1
+ 6640 112
= 6641 568
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 6639 6646
imp 6647 89
= 7 6048
imp 6649 89
all 6650
imp 6651 89
+ 6640 5
= 6653 568
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 6652 6658
imp 6659 89
imp 6660 3214
imp 6648 6661
* 6083 1
+ 6663 17
= 6664 575
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
imp 6087 6669
imp 6670 89
= 7 6083
imp 6672 89
all 6673
imp 6674 89
+ 6663 5
= 6676 575
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
imp 6675 6681
imp 6682 89
imp 6683 104
imp 6671 6684
all 6685
= 643 746
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
imp 642 6691
imp 6692 89
= 360 746
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
imp 358 6698
imp 6699 89
imp 6700 104
imp 6693 6701
all 6702
all 6703
spec 662 127 1290
spec 6704 237 6705
spec 6686 5 6706
spec 6662 1 6707
+ 6053 5
= 568 6709
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
imp 6652 6714
imp 6715 89
imp 6716 6660
* 570 1
+ 6718 5
= 6719 575
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 574 6724
imp 6725 89
imp 584 6726
all 6727
= 746 244
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
imp 242 6733
imp 6734 89
= 374 746
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
imp 242 6740
imp 6741 89
imp 6735 6742
all 6743
all 6744
spec 667 127 1290
spec 6745 112 6746
spec 6728 17 6747
spec 6717 5 6748
mp 525 6749 1290
mp 6635 6708 6750
spec 6717 1 6748
mp 680 6752 1290
mp 6627 6751 6753
intro 6754
intro 6755
gen 6756
gen 6757
gen 6758
gen 6759
gen 6760
mp 687 6619 6761
intro 6762
mp 242 1290 1290
intro 6764
intro 6765
mp 250 1290 6766
intro 6767
dne 6768
mp 242 1290 6769
mp 248 1290 1290
intro 6771
intro 6772
mp 250 1290 6773
intro 6774
dne 6775
spec 6630 1 1290
* 484 5
+ 6778 17
= 6779 1
subst 2871 127 244 1290 3011
= 6779 42
= 526 517
spec 66 238 1290
spec 6783 1 6784
refl 374
law 6786
subst 6782 373 243 6785 6787
subst 6780 244 127 6781 6788
mp 375 6777 6789
intro 6790
mp 6632 1290 6791
intro 6792
gen 6793
mp 247 6776 6794
intro 6795
dne 6796
mp 378 6770 6797
intro 6798
intro 6799
gen 6800
gen 6801
gen 6802
gen 6803
mp 668 6763 6804
intro 6805
imp 629 89
all 6807
+ 624 17
= 625 6809
= 2986 5741
= 127 112
imp 6811 6812
spec 2995 17 2996
spec 6813 624 6814
+ 3360 127
= 6816 1
+ 3346 112
+ 3360 112
= 6818 6819
imp 335 3214
imp 121 6821
spec 214 5 1290
spec 6822 1 6823
= 721 619
imp 6825 89
all 6826
imp 6827 89
= 618 829
imp 6829 89
all 6830
imp 6831 89
+ 1175 112
= 6833 568
+ 3346 127
= 6835 568
imp 6836 204
imp 6834 6837
imp 6832 6838
= 885 986
imp 6840 89
all 6841
imp 6842 89
+ 957 127
= 6844 575
* 829 1
+ 6846 420
= 6847 575
imp 6848 204
imp 6845 6849
imp 6843 6850
all 6851
= 1393 922
imp 6853 89
all 6854
imp 6855 89
+ 1261 420
= 6857 746
* 986 1
+ 6859 17
= 6860 746
imp 6861 204
imp 6858 6862
imp 6856 6863
all 6864
all 6865
= 618 886
imp 6867 89
all 6868
imp 6869 89
+ 923 112
= 6871 779
* 922 1
+ 6873 17
= 6874 779
imp 6875 204
imp 6872 6876
imp 6870 6877
all 6878
all 6879
all 6880
= 625 914
= 628 914
imp 6883 204
imp 6882 6884
imp 623 6885
all 6886
all 6887
all 6888
all 6889
spec 637 420 1290
spec 6890 127 6891
spec 6881 17 6892
spec 6866 112 6893
spec 6852 1 6894
spec 6839 5 6895
mp 6828 6896 1290
mp 629 6897 1290
mp 626 6898 1290
mp 108 6824 6899
= 885 829
imp 6901 89
all 6902
imp 6903 89
= 6816 568
= 6818 568
imp 6906 335
imp 6905 6907
imp 6904 6908
= 1393 986
imp 6910 89
all 6911
imp 6912 89
+ 957 420
= 6914 575
+ 6846 127
= 6916 575
imp 6917 204
imp 6915 6918
imp 6913 6919
all 6920
= 987 922
imp 6922 89
all 6923
imp 6924 89
+ 1261 568
= 6926 746
imp 6927 6862
imp 6925 6928
all 6929
all 6930
spec 6881 112 6892
spec 6931 17 6932
spec 6921 5 6933
spec 6909 1 6934
mp 623 6935 1290
mp 626 6936 1290
mp 629 6937 1290
mp 204 6900 6938
subst 4897 5 1 6939 4899
subst 3215 1 5 6940 3219
refl 6809
law 6942
subst 6820 5 1 6941 6943
= 1 6833
refl 628
law 6946
subst 6945 628 420 1290 6947
subst 2855 628 6809 6944 6948
subst 6817 420 6809 6949 1290
mp 6810 6815 6950
mp 3358 1290 6951
intro 6952
gen 6953
mp 6808 1290 6954
intro 6955
dne 6956
mp 37 1290 6957
intro 6958
gen 6959
mp 646 1290 6960
intro 6961
dne 6962
intro 6963
mp 654 1290 1290
intro 6965
intro 6966
mp 656 1290 6967
intro 6968
dne 6969
mp 654 6964 6970
intro 6971
mp 358 1290 1290
intro 6973
intro 6974
mp 656 1290 6975
intro 6976
dne 6977
mp 358 6972 6978
intro 6979
mp 657 6980 1290
intro 6981
mp 647 1290 1290
intro 6983
intro 6984
mp 649 1290 6985
intro 6986
dne 6987
mp 647 6982 6988
intro 6989
mp 642 1290 1290
intro 6991
intro 6992
mp 649 1290 6993
intro 6994
dne 6995
mp 642 6990 6996
intro 6997
mp 650 6998 1290
intro 6999
intro 7000
gen 7001
gen 7002
gen 7003
gen 7004
mp 663 6806 7005
intro 7006
s 6816
+ 7008 1
= 7009 6816
imp 7010 89
all 7011
imp 7012 89
spec 181 625 1290
+ 6833 1
= 7015 6816
imp 7016 89
all 7017
imp 7018 89
= 7009 6833
imp 7020 89
all 7021
imp 7022 89
+ 3854 420
s 7024
+ 7025 1
* 829 17
+ 7027 127
= 7026 7028
imp 7029 89
all 7030
imp 7031 89
+ 7028 1
= 7033 5
imp 7034 89
all 7035
imp 7036 89
= 7026 5
imp 7038 89
all 7039
imp 7040 89
imp 7037 7041
imp 7032 7042
* 986 127
+ 7044 568
s 7045
+ 7046 1
= 7047 17
imp 7048 89
all 7049
imp 7050 89
= 7047 5
imp 7052 89
all 7053
imp 7054 89
imp 108 7055
imp 7051 7056
all 7057
s 625
spec 125 7059 1290
spec 7058 628 7060
spec 7043 625 7061
+ 3360 619
+ 7063 1
= 7064 6833
imp 7065 89
all 7066
imp 7067 89
= 7009 7063
imp 7069 89
all 7070
imp 7071 89
+ 3854 829
= 7026 7073
imp 7074 89
all 7075
imp 7076 89
+ 7073 1
= 7078 5
imp 7079 89
all 7080
imp 7081 89
imp 7082 7041
imp 7077 7083
+ 624 617
spec 7058 7085 7060
spec 7084 628 7086
+ 3360 617
+ 7088 1
= 7089 7063
imp 7090 89
all 7091
imp 7092 89
= 7009 7088
imp 7094 89
all 7095
imp 7096 89
+ 3854 619
= 7026 7098
imp 7099 89
all 7100
imp 7101 89
+ 7098 1
= 7103 5
imp 7104 89
all 7105
imp 7106 89
imp 7107 7041
imp 7102 7108
+ 624 354
spec 7058 7110 7060
spec 7109 7085 7111
= 7059 7110
= 7008 1
imp 7114 7041
spec 110 7059 1290
spec 7115 7110 7116
= 1 7088
addS 624 112
law 7119
refl 7110
law 7121
subst 7118 7110 7059 7120 7122
mp 7113 7117 7123
mp 7097 7112 7124
+ 3360 1
= 7126 3360
imp 7127 89
all 7128
imp 7129 89
+ 3854 1
= 7131 3854
imp 7132 89
all 7133
imp 7134 89
= 885 5
imp 7136 89
all 7137
imp 7138 89
+ 3854 5
= 7103 7140
imp 7141 89
all 7142
imp 7143 89
imp 7139 7144
imp 7135 7145
+ 7044 1
= 7147 7044
imp 7148 89
all 7149
imp 7150 89
+ 7044 17
+ 7152 1
+ 7044 5
= 7153 7154
imp 7155 89
all 7156
imp 7157 89
imp 108 7158
imp 7151 7159
all 7160
+ 5044 1
= 7162 112
imp 7163 89
all 7164
imp 7165 89
+ 5044 17
+ 7167 1
= 7168 135
imp 7169 89
all 7170
imp 7171 89
imp 108 7172
imp 7166 7173
all 7174
all 7175
spec 144 624 1290
spec 7176 624 7177
spec 7161 354 7178
spec 7146 617 7179
spec 92 624 1290
mp 7130 7180 7181
mp 623 7182 1290
mp 7093 7125 7183
mp 7072 7087 7184
+ 1175 1
= 7186 6833
imp 7187 89
all 7188
imp 7189 89
= 7064 1175
imp 7191 89
all 7192
imp 7193 89
= 7078 7027
imp 7195 89
all 7196
imp 7197 89
+ 7027 1
= 7199 5
imp 7200 89
all 7201
imp 7202 89
imp 7203 7082
imp 7198 7204
+ 7044 986
+ 7206 1
= 7207 17
imp 7208 89
all 7209
imp 7210 89
= 7207 5
imp 7212 89
all 7213
imp 7214 89
imp 108 7215
imp 7211 7216
all 7217
spec 125 7085 1290
spec 7218 627 7219
spec 7205 628 7220
* 619 168
+ 7222 1
= 7223 1175
imp 7224 89
all 7225
imp 7226 89
= 7064 7222
imp 7228 89
all 7229
imp 7230 89
* 829 354
= 7078 7232
imp 7233 89
all 7234
imp 7235 89
+ 7232 1
= 7237 5
imp 7238 89
all 7239
imp 7240 89
imp 7241 7082
imp 7236 7242
* 617 6
spec 7218 7244 7219
spec 7243 627 7245
= 7085 7244
= 7063 1
imp 7248 7082
spec 110 7085 1290
spec 7249 7244 7250
= 1 7222
mulS 617 5
law 7253
refl 7244
law 7255
subst 7252 7244 7085 7254 7256
mp 7247 7251 7257
mp 7231 7246 7258
= 7237 957
imp 7260 89
all 7261
imp 7262 89
imp 3682 7263
imp 3853 7264
= 987 986
imp 7266 89
all 7267
imp 7268 89
* 986 17
+ 7270 1
= 7271 1261
imp 7272 89
all 7273
imp 7274 89
imp 108 7275
imp 7269 7276
all 7277
= 1617 112
imp 7279 89
all 7280
imp 7281 89
* 922 17
+ 7283 1
= 7284 148
imp 7285 89
all 7286
imp 7287 89
imp 108 7288
imp 7282 7289
all 7290
all 7291
spec 157 617 1290
spec 7292 617 7293
spec 7278 6 7294
spec 7265 1 7295
mp 3849 7296 3888
mp 186 7297 1290
mp 7227 7259 7298
mp 7194 7221 7299
= 628 628
spec 7188 17 1290
mp 7301 7302 6947
intro 7303
mp 7190 7300 7304
mp 7068 7185 7305
mp 7023 7062 7306
= 628 625
= 6833 1
imp 7309 7037
spec 110 628 1290
spec 7310 625 7311
= 1 6816
refl 625
law 7314
subst 7313 625 420 1290 7315
subst 7309 420 625 7316 1290
mp 7308 7312 7317
mp 7019 7307 7318
mp 7013 7014 7319
intro 7320
imp 204 89
spec 615 1 1290
spec 614 5 7323
mp 7322 7324 1290
mp 186 7321 7325
intro 7326
dne 7327
intro 7328
intro 7329
intro 7330
gen 7331
gen 7332
gen 7333
gen 7334
gen 7335
gen 7336
mp 638 7007 7337
intro 7338
imp 3215 89
spec 210 1 1290
spec 209 5 7341
imp 343 335
spec 206 5 1290
spec 7343 1 7344
mp 200 7345 1290
mp 204 7342 7346
imp 3214 121
spec 110 5 1290
spec 7348 1 7349
subst 3215 1 5 1290 3219
mp 104 7350 7351
mp 108 1290 7352
intro 7353
mp 7340 7347 7354
intro 7355
gen 7356
gen 7357
mp 616 7339 7358
intro 7359
+ 5 243
= 7361 127
spec 6206 243 1290
* 5 484
+ 17 7364
= 7365 1
= 25 42
spec 15 5 1290
spec 7367 243 7368
subst 7366 244 127 6781 7369
mp 7362 7363 7370
intro 7371
mp 6208 1290 7372
intro 7373
gen 7374
mp 247 6776 7375
intro 7376
dne 7377
intro 7378
gen 7379
gen 7380
gen 7381
gen 7382
mp 613 7360 7383
intro 7384
= 7 127
imp 7386 89
all 7387
imp 7388 89
* 6 420
s 7390
* 7391 1
* 6048 17
s 7393
= 7392 7394
imp 7395 89
all 7396
imp 7397 89
imp 7389 7398
all 7399
imp 7400 89
all 7401
imp 204 424
imp 300 7403
all 7404
* 6 568
s 7406
* 7407 1
* 4637 17
s 7409
= 7408 7410
imp 7411 89
all 7412
imp 7413 89
imp 479 7414
all 7415
imp 7416 89
all 7417
imp 7418 89
imp 7405 7419
imp 415 7420
spec 498 17 1290
spec 7421 5 7422
mp 549 7423 1290
mp 556 7424 1290
+ 6053 112
= 5 7426
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
imp 6639 7431
imp 7432 89
imp 755 5687
imp 739 7434
all 7435
all 7436
imp 7437 89
imp 7433 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
s 6778
* 483 420
+ 7445 17
* 7444 7446
+ 420 7447
= 7448 518
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
imp 516 7453
imp 7454 89
* 6083 112
s 7456
* 6082 575
+ 7458 127
* 7457 7459
+ 575 7460
= 7461 577
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
imp 574 7466
imp 7467 89
imp 584 7468
imp 567 7469
all 7470
all 7471
imp 7472 89
imp 7455 7473
imp 7474 89
s 373
* 237 127
+ 7477 5
* 7476 7478
+ 127 7479
spec 7441 7480 1290
= 25 483
imp 7482 89
all 7483
imp 7484 89
imp 121 4868
spec 175 5 1290
spec 7486 237 7487
= 128 483
imp 7489 89
all 7490
imp 7491 89
= 25 127
imp 7493 89
all 7494
imp 7495 89
imp 5470 121
imp 1301 7497
= 128 17
imp 7499 89
all 7500
imp 7501 89
imp 108 691
imp 7502 7503
all 7504
spec 125 5 1290
spec 7505 112 7506
spec 7498 237 7507
mp 7496 7508 1290
+ 4536 1
= 7510 483
imp 7511 89
all 7512
imp 7513 89
= 128 4536
imp 7515 89
all 7516
imp 7517 89
* 51 420
= 1501 7519
imp 7520 89
all 7521
imp 7522 89
+ 7519 1
= 7524 5
imp 7525 89
all 7526
imp 7527 89
imp 7528 5470
imp 7523 7529
= 994 17
imp 7531 89
all 7532
imp 7533 89
imp 108 5481
imp 7534 7535
all 7536
spec 125 112 1290
spec 7537 3982 7538
spec 7530 237 7539
= 112 3982
imp 3359 5470
spec 110 112 1290
spec 7542 3982 7543
= 1 4536
spec 56 112 1290
refl 3982
law 7547
subst 7545 3982 112 7546 7548
mp 7541 7544 7549
mp 7518 7540 7550
= 128 127
imp 7552 89
all 7553
imp 7554 89
= 287 354
imp 7556 89
all 7557
imp 7558 89
= 287 617
imp 7560 89
all 7561
imp 7562 89
= 7524 624
imp 7564 89
all 7565
imp 7566 89
imp 5470 7567
imp 7563 7568
= 287 619
imp 7570 89
all 7571
imp 7572 89
+ 3570 1
= 7574 1175
imp 7575 89
all 7576
imp 7577 89
imp 108 7578
imp 7573 7579
all 7580
= 7574 148
imp 7582 89
all 7583
imp 7584 89
imp 108 7585
imp 549 7586
all 7587
all 7588
spec 157 51 1290
spec 7589 168 7590
spec 7581 112 7591
spec 7569 112 7592
spec 291 17 1290
mp 7559 7593 7594
spec 92 112 1290
mp 7555 7595 7596
mp 7514 7551 7597
mp 7492 7509 7598
mp 7485 7488 7599
mp 516 1290 7600
* 1 7478
+ 7602 127
* 7603 238
+ 7604 5
= 7480 7605
spec 7450 7603 1290
s 526
* 7608 7446
+ 420 7609
* 1 7446
+ 7611 420
* 7612 484
+ 7613 17
= 7610 7614
s 6640
* 6047 568
+ 7617 5
* 7616 7618
+ 568 7619
* 1 7618
+ 7621 568
* 7622 6048
+ 7623 5
= 7620 7624
all 7625
s 6663
* 6082 17
+ 7628 5
* 7627 7629
+ 17 7630
* 1 7629
+ 7632 17
* 7633 6083
+ 7634 5
= 7631 7635
all 7636
all 7637
spec 511 237 1290
spec 7638 127 7639
spec 7626 5 7640
spec 7615 1 7641
mp 7606 7607 7642
intro 7643
mp 7452 7601 7644
intro 7645
mp 7455 1290 7646
= 6718 7460
imp 7648 89
all 7649
imp 7650 89
* 5204 1
= 7652 5
imp 7653 89
all 7654
imp 7655 89
+ 746 5
= 7657 5241
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
imp 5240 7662
imp 7663 89
imp 7656 7664
imp 5248 7665
+ 7617 112
* 7394 7667
= 169 5250
imp 7669 89
all 7670
imp 7671 89
+ 5255 17
= 779 7673
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
imp 7672 7678
imp 7679 89
* 5250 1
= 7681 5
imp 7682 89
all 7683
imp 7684 89
+ 779 5
= 7686 7673
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
imp 7672 7691
imp 7692 89
imp 7685 7693
imp 7680 7694
all 7695
= 169 5815
imp 7697 89
all 7698
imp 7699 89
+ 5820 17
= 914 7701
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
imp 7700 7706
imp 7707 89
* 5815 1
= 7709 5
imp 7710 89
all 7711
imp 7712 89
+ 914 5
= 7714 7701
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
imp 7700 7719
imp 7720 89
imp 7713 7721
imp 7708 7722
all 7723
all 7724
= 877 518
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
imp 516 7730
imp 7731 89
+ 877 5
= 7733 518
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
imp 516 7738
imp 7739 89
imp 530 7740
imp 7732 7741
all 7742
all 7743
all 7744
spec 544 568 1290
spec 7745 420 7746
spec 7725 5 7747
spec 7696 1 7748
spec 7666 7668 7749
mp 584 7750 1290
= 6718 7457
imp 7752 89
all 7753
imp 7754 89
* 829 575
s 7756
* 7757 127
s 7758
= 7652 7759
imp 7760 89
all 7761
imp 7762 89
* 7759 5
= 7652 7764
imp 7765 89
all 7766
imp 7767 89
imp 7763 7768
= 7681 17
imp 7770 89
all 7771
imp 7772 89
= 7681 69
imp 7774 89
all 7775
imp 7776 89
imp 7773 7777
all 7778
spec 320 7391 1290
spec 7779 7394 7780
spec 7769 7667 7781
= 7 568
imp 7783 89
all 7784
imp 7785 89
* 6 575
s 7787
* 7788 1
= 7789 7759
imp 7790 89
all 7791
imp 7792 89
imp 7786 7793
spec 7794 5 1290
mp 567 7795 1290
mp 7755 7782 7796
mp 7651 7751 7797
intro 7798
intro 7799
gen 7800
gen 7801
mp 7472 7647 7802
intro 7803
mp 7475 7481 7804
intro 7805
mp 7443 1290 7806
intro 7807
gen 7808
mp 7402 7425 7809
intro 7810
dne 7811
intro 7812
intro 7813
intro 7814
gen 7815
gen 7816
gen 7817
gen 7818
mp 608 7385 7819
intro 7820
mp 516 1290 1290
intro 7822
intro 7823
mp 524 1290 7824
intro 7825
dne 7826
mp 516 1290 7827
mp 522 1290 1290
intro 7829
intro 7830
mp 524 1290 7831
intro 7832
dne 7833
+ 568 17
= 7835 7426
imp 7836 89
all 7837
imp 7838 89
= 6640 17
imp 7840 89
all 7841
+ 6088 127
= 1404 7843
imp 7844 89
all 7845
imp 7846 89
* 8 6048
+ 7848 112
= 7835 7849
spec 7845 8 1290
* 18 6083
+ 7852 127
= 5741 7853
* 5 6048
+ 7855 112
subst 2692 568 7856 1290 2801
* 17 6083
+ 7858 127
+ 7859 1
= 7860 7853
* 6083 5
= 1 7862
refl 6640
law 7864
subst 7863 6640 17 1290 7865
subst 3362 17 6640 7866 3370
+ 7859 7862
= 7868 1
* 127 420
* 1 7870
* 5 7870
* 5 420
+ 7873 112
+ 7872 7874
+ 5 7875
+ 2803 7876
+ 7871 7877
+ 1 7878
= 1 7853
= 7853 1
+ 7872 7873
+ 5 7882
+ 2803 7883
+ 7871 7884
+ 1 7885
+ 7886 112
* 420 568
* 5 7888
* 5 568
* 17 7888
* 17 568
+ 7891 7892
+ 17 7893
+ 7890 7894
+ 7889 7895
+ 5 7896
+ 7897 127
= 7898 1
+ 7885 112
+ 1 7900
+ 7896 127
+ 5 7902
= 7903 8
= 7902 1
+ 7884 112
+ 7871 7906
+ 7895 127
+ 7889 7908
+ 7889 1
= 7909 7910
= 7908 1
+ 7883 112
+ 2803 7913
+ 7894 127
+ 7890 7915
+ 7890 1
= 7916 7917
= 7915 1
+ 7882 112
+ 5 7920
+ 7893 127
+ 17 7922
= 7923 25
+ 7893 1
+ 7892 1
+ 7891 7926
= 7925 7927
* 568 575
* 112 7929
+ 7930 5
+ 7931 1
+ 7930 8
= 7932 7933
all 7934
spec 23 7872 1290
spec 7935 7873 7936
spec 7928 112 7937
refl 7921
law 7939
subst 7924 7920 7875 7938 7940
+ 7894 1
+ 17 7925
= 7942 7943
+ 112 8
= 159 7945
all 7946
spec 23 5 1290
spec 7947 7882 7948
spec 7944 112 7949
subst 7919 7921 7876 7941 7950
refl 7914
law 7952
subst 7918 7913 7876 7951 7953
+ 7895 1
+ 7890 7942
= 7955 7956
* 17 575
+ 7958 5
+ 7959 1
+ 7958 8
= 7960 7961
all 7962
spec 23 2803 1290
spec 7963 7883 7964
spec 7957 112 7965
subst 7912 7914 7877 7954 7966
refl 7907
law 7968
subst 7911 7906 7877 7967 7969
+ 7896 1
+ 7889 7955
= 7971 7972
* 17 7929
+ 7974 5
+ 7975 1
+ 7974 8
= 7976 7977
all 7978
spec 23 7871 1290
spec 7979 7884 7980
spec 7973 112 7981
subst 7905 7907 7878 7970 7982
refl 7901
law 7984
subst 7904 7900 7878 7983 7985
+ 7897 1
+ 5 7971
= 7987 7988
spec 23 1 1290
spec 22 7885 7990
spec 7989 112 7991
subst 7899 7901 7879 7986 7992
= 7853 2986
= 7852 1
+ 7870 420
+ 51 7996
* 13 7997
+ 5 17
+ 7888 568
+ 51 8000
* 7999 8001
= 8002 1
+ 7871 2803
+ 1 8004
+ 8005 7883
+ 7889 7890
+ 5 8007
+ 8008 7894
= 8009 1
+ 8004 7883
+ 1 8011
+ 8007 7894
+ 5 8013
= 8014 8
+ 8007 1
+ 7889 7917
= 8016 8017
spec 7979 2803 7980
spec 8018 7883 8019
refl 8012
law 8021
subst 8015 8011 7885 8020 8022
+ 8008 1
+ 5 8016
= 8024 8025
spec 22 8004 7990
spec 8026 7883 8027
subst 8010 8012 7886 8023 8028
* 1 7997
* 5 7997
+ 8030 8031
* 5 8001
* 17 8001
+ 8033 8034
= 8035 1
+ 8005 8031
+ 8008 8034
= 8038 8024
= 8034 1
* 5 51
* 5 7996
+ 8041 8042
* 17 51
* 17 8000
+ 8044 8045
= 8046 1
+ 5 8042
+ 17 8045
= 8049 25
+ 7888 1
* 17 8051
+ 7891 70
= 8052 8053
* 112 8
+ 148 309
= 8055 8056
all 8057
spec 74 5 1290
spec 8058 7870 8059
spec 8054 420 8060
refl 8048
law 8062
subst 8050 8042 7882 8061 8063
+ 1 8045
= 8046 8065
spec 53 5 1290
refl 8043
law 8068
subst 8066 8041 5 8067 8069
subst 8047 8048 7883 8064 8070
* 17 287
+ 8044 70
= 8072 8073
spec 8058 51 8059
spec 8074 7996 8075
subst 8040 8043 7883 8071 8076
refl 8037
law 8078
subst 8039 8031 7883 8077 8079
+ 1 8034
= 8035 8081
= 8033 1
* 1 7996
+ 52 8084
* 5 8000
+ 8041 8086
= 8087 1
+ 1 8084
+ 5 8086
= 8090 8
* 5 8051
+ 7889 59
= 8092 8093
spec 74 1 1290
spec 73 7870 8095
spec 8094 420 8096
refl 8089
law 8098
subst 8091 8084 8004 8097 8099
+ 1 8086
= 8087 8101
spec 53 1 1290
refl 8085
law 8104
subst 8102 52 1 8103 8105
subst 8088 8089 8005 8100 8106
* 5 287
+ 8041 59
= 8108 8109
spec 73 51 8095
spec 8110 7996 8111
subst 8083 8085 8005 8107 8112
refl 8032
law 8114
subst 8082 8030 8005 8113 8115
subst 8036 8037 8006 8080 8116
* 7999 1
+ 59 70
= 8118 8119
spec 80 1 1290
spec 79 5 8121
spec 8120 7997 8122
subst 8003 8032 8006 8117 8123
subst 8003 8006 7886 8029 8124
* 13 6048
* 7999 6083
= 8127 8118
= 6083 1
+ 7996 51
+ 8000 51
= 8131 1
+ 51 420
+ 7870 8133
+ 7888 287
+ 51 8051
= 8135 8136
+ 7929 8
+ 7929 1
+ 5 8139
= 8138 8140
all 8141
spec 34 7870 1290
spec 8142 51 8143
spec 8137 420 8144
+ 420 51
+ 7870 8146
+ 568 51
+ 7888 8148
= 8149 8051
spec 2297 51 2298
refl 8147
law 8152
subst 8150 8146 8133 8151 8153
+ 8000 1
+ 7888 994
= 8155 8156
+ 7929 5
+ 8158 1
= 8159 8138
all 8160
spec 23 7870 1290
spec 8161 420 8162
spec 8157 51 8163
subst 8132 8147 8134 8154 8164
subst 8132 8134 7997 8145 8165
s 7996
= 1 8131
+ 7996 0
s 8169
+ 8000 0
s 8171
= 8172 193
add0 7996
law 8174
refl 8170
law 8176
subst 8173 8169 7996 8175 8177
addS 7996 0
law 8179
subst 8132 8170 8167 8178 8180
refl 8130
law 8182
subst 8168 8130 8167 8181 8183
= 6083 193
= 6082 1
+ 51 127
* 8187 420
* 8133 568
= 8189 1
+ 420 7870
spec 2297 7870 2298
+ 7519 7870
* 51 568
+ 8194 7888
+ 1 7888
= 8195 8196
spec 56 420 1290
refl 8193
law 8199
subst 8197 7519 420 8198 8200
* 8133 1
* 420 1
+ 55 8203
= 8202 8204
+ 51 5
* 8206 1
+ 55 59
= 8207 8208
all 8209
spec 80 51 1290
spec 8210 127 8211
spec 8205 420 8212
subst 8190 8193 8191 8201 8213
subst 8190 8191 7996 8192 8214
* 1 568
= 6082 8216
= 619 1
+ 127 51
= 1501 2991
spec 15 127 1290
spec 8220 51 8221
= 1 8146
= 8146 1
+ 127 0
s 8225
+ 420 0
s 8227
= 8228 193
add0 127
law 8230
refl 8226
law 8232
subst 8229 8225 127 8231 8233
addS 127 0
law 8235
subst 8224 8226 617 8234 8236
refl 8219
law 8238
subst 8223 8219 617 8237 8239
subst 8218 8219 8187 8222 8240
refl 6047
law 8242
subst 8217 617 8187 8241 8243
subst 8186 8188 7996 8215 8244
refl 6048
law 8246
subst 8185 6047 7996 8245 8247
subst 8129 8167 8130 8184 8248
subst 8129 8130 7997 8166 8249
refl 8126
law 8251
subst 8128 6048 7997 8250 8252
= 7852 6088
spec 7367 1 7368
refl 7848
law 8256
subst 8254 8 13 8255 8257
subst 7995 8126 7998 8253 8258
subst 7995 7998 7886 8125 8259
refl 7849
law 8261
subst 7994 7848 7886 8260 8262
subst 7881 7887 7879 7993 8263
subst 7880 7849 7879 8264 8262
+ 7876 8005
+ 7892 127
+ 7891 8267
+ 17 8268
+ 8269 8008
= 8270 1
+ 2803 7875
+ 7871 8272
+ 1 8273
+ 5 8274
+ 7890 8268
+ 7889 8276
+ 5 8277
+ 17 8278
= 8279 1
+ 5 8273
+ 1 8281
+ 17 8277
+ 5 8283
= 8284 8
= 8283 1
+ 5 8272
+ 7871 8287
+ 17 8276
+ 7889 8289
= 8290 7910
+ 17 7917
+ 7890 25
= 8292 8293
+ 5 113
= 7945 8295
all 8296
spec 34 5 1290
spec 8297 2803 8298
spec 8294 7875 8299
refl 8288
law 8301
subst 8291 8287 7877 8300 8302
+ 17 7910
+ 7889 25
= 8304 8305
spec 8297 7871 8298
spec 8306 8272 8307
subst 8286 8288 7878 8303 8308
refl 8282
law 8310
subst 8285 8281 7878 8309 8311
spec 8297 1 8298
spec 32 8273 8313
subst 8280 8282 7879 8312 8314
+ 7875 8005
+ 5 8316
+ 8268 8008
+ 17 8318
= 8319 25
= 8318 1
+ 2803 7874
+ 7871 8322
+ 1 8323
+ 7872 8324
+ 7890 8267
+ 7889 8326
+ 5 8327
+ 7891 8328
= 8329 1
+ 7872 8323
+ 1 8331
+ 7891 8327
+ 5 8333
= 8334 8
= 8333 1
+ 7872 8322
+ 7871 8337
+ 7891 8326
+ 7889 8339
= 8340 7910
+ 7891 7917
+ 7891 1
+ 7890 8343
= 8342 8344
+ 7930 1
+ 5 8346
= 7933 8347
all 8348
spec 34 7872 1290
spec 8349 2803 8350
spec 8345 7874 8351
refl 8338
law 8353
subst 8341 8337 8272 8352 8354
+ 7891 7910
+ 7889 8343
= 8356 8357
spec 8349 7871 8350
spec 8358 8322 8359
subst 8336 8338 8273 8355 8360
refl 8332
law 8362
subst 8335 8331 8273 8361 8363
+ 7891 8
+ 5 8343
= 8365 8366
spec 8349 1 8350
spec 8367 8323 8368
subst 8330 8332 8274 8364 8369
+ 7874 8005
+ 7872 8371
+ 8267 8008
+ 7891 8373
= 8374 8343
= 8373 1
+ 2803 112
+ 7871 8377
+ 1 8378
+ 7873 8379
+ 7890 127
+ 7889 8381
+ 5 8382
+ 7892 8383
= 8384 1
+ 7873 8378
+ 1 8386
+ 7892 8382
+ 5 8388
= 8389 8
= 8388 1
+ 7873 8377
+ 7871 8392
+ 7892 8381
+ 7889 8394
= 8395 7910
+ 7892 7917
+ 7890 7926
= 8397 8398
* 112 575
+ 8400 8
+ 8400 1
+ 5 8402
= 8401 8403
all 8404
spec 34 7873 1290
spec 8405 2803 8406
spec 8399 112 8407
refl 8393
law 8409
subst 8396 8392 8322 8408 8410
+ 7892 7910
+ 7889 7926
= 8412 8413
spec 8405 7871 8406
spec 8414 8377 8415
subst 8391 8393 8323 8411 8416
refl 8387
law 8418
subst 8390 8386 8323 8417 8419
+ 7892 8
+ 5 7926
= 8421 8422
spec 8405 1 8406
spec 8423 8378 8424
subst 8385 8387 8324 8420 8425
+ 112 8005
+ 7873 8427
+ 127 8008
+ 7892 8429
= 8430 7926
= 8429 1
+ 112 8004
+ 1 8433
+ 127 8007
+ 5 8435
= 8436 8
= 8435 1
+ 112 2803
+ 7871 8439
+ 127 7890
+ 7889 8441
= 8442 7910
= 128 2986
spec 15 112 1290
spec 8444 2803 8445
refl 8440
law 8447
subst 8443 8439 8377 8446 8448
+ 127 7910
+ 7889 128
= 8450 8451
+ 420 8
+ 5 1501
= 8453 8454
all 8455
spec 34 112 1290
spec 8456 7871 8457
spec 8452 2803 8458
subst 8438 8440 8378 8449 8459
refl 8434
law 8461
subst 8437 8433 8378 8460 8462
+ 127 8
+ 5 128
= 8464 8465
spec 8456 1 8457
spec 8466 8004 8467
subst 8432 8434 8379 8463 8468
refl 8428
law 8470
subst 8431 8427 8379 8469 8471
+ 8267 1
+ 7892 128
= 8473 8474
+ 8400 5
+ 8476 1
= 8477 8401
all 8478
spec 23 7873 1290
spec 8479 112 8480
spec 8475 8005 8481
subst 8376 8428 8380 8472 8482
subst 8376 8380 8324 8426 8483
refl 8372
law 8485
subst 8375 8371 8324 8484 8486
+ 8268 1
+ 7891 8473
= 8488 8489
spec 7935 7874 7936
spec 8490 8005 8491
subst 8321 8372 8325 8487 8492
subst 8321 8325 8274 8370 8493
refl 8317
law 8495
subst 8320 8316 8274 8494 8496
+ 8269 1
+ 17 8488
= 8498 8499
spec 7947 7875 7948
spec 8500 8005 8501
subst 8271 8317 8275 8497 8502
subst 8271 8275 7879 8315 8503
+ 7876 6640
+ 8269 7862
= 8506 8498
= 7862 1
* 7997 1
* 8001 5
= 8510 1
* 7996 1
+ 55 8512
* 8000 5
+ 218 8514
= 8515 1
+ 1 8512
+ 5 8514
= 8518 8
= 8514 1
* 7870 1
+ 8521 8203
* 7888 5
* 568 5
+ 8523 8524
= 8525 1
+ 7871 8203
+ 7889 8524
= 8528 7910
* 568 1
= 8530 8216
spec 66 420 1290
spec 8531 1 8532
refl 8527
law 8534
subst 8529 8203 2803 8533 8535
+ 1 8524
= 8525 8537
= 8523 1
* 127 2803
* 420 7890
= 8541 1
* 2630 420
* 7873 1
* 5 8203
= 8544 8545
spec 85 127 2627
spec 8546 420 8547
* 127 1
* 8549 420
* 420 5
* 8551 568
= 8552 8216
= 8203 2803
spec 66 127 1290
spec 8554 1 8555
refl 8550
law 8557
subst 8553 8549 2630 8556 8558
= 1 8552
* 8551 1
* 420 59
= 8561 8562
* 8524 1
* 568 59
= 8564 8565
all 8566
spec 86 127 1290
spec 8567 1 8568
spec 8563 420 8569
subst 8560 8550 8540 8570 8558
subst 8542 8550 8543 8559 8571
subst 8542 8543 7871 8548 8572
* 127 8203
* 420 8524
= 8575 8203
refl 8574
law 8577
subst 8576 8203 2803 8533 8578
* 7888 1
* 420 8530
= 8580 8581
spec 8567 420 8568
spec 8582 1 8583
subst 8539 8574 8540 8579 8584
subst 8539 8540 7871 8573 8585
refl 8522
law 8587
subst 8538 8521 7871 8586 8588
subst 8526 8527 8004 8536 8589
* 8000 1
+ 8580 8530
= 8591 8592
* 8158 1
* 7929 1
+ 8595 59
= 8594 8596
all 8597
spec 80 7870 1290
spec 8598 420 8599
spec 8593 1 8600
subst 8520 8522 8004 8590 8601
refl 8517
law 8603
subst 8519 8512 8004 8602 8604
+ 1 8514
= 8515 8606
spec 56 1 1290
refl 8513
law 8609
subst 8607 55 1 8608 8610
subst 8516 8517 8005 8605 8611
* 8001 1
+ 55 8591
= 8613 8614
spec 8210 7996 8211
spec 8615 1 8616
subst 8511 8513 8005 8612 8617
= 7862 64
subst 8619 6048 7997 8250 7865
subst 8508 8509 8005 8618 8620
refl 8505
law 8622
subst 8507 6640 8005 8621 8623
+ 1 7862
= 7868 8625
= 7859 1
= 7859 2986
= 7858 1
= 7858 70
refl 7855
law 8631
subst 8630 6048 7997 8250 8632
subst 8629 8031 7883 8077 8633
refl 7856
law 8635
subst 8628 7855 7883 8634 8636
subst 8627 7913 7876 7951 8637
+ 7856 6640
refl 8639
law 8640
subst 8626 7856 7876 8638 8641
subst 7869 8505 8266 8624 8642
subst 7869 8266 7879 8504 8643
subst 7869 7879 7849 8265 8644
subst 7861 6640 17 7867 8645
subst 7854 7856 568 7857 8646
mp 7850 7851 8647
intro 8648
mp 7847 1290 8649
intro 8650
gen 8651
mp 7842 1290 8652
intro 8653
dne 8654
mp 7839 1290 8655
intro 8656
gen 8657
mp 521 7834 8658
intro 8659
dne 8660
mp 535 7828 8661
intro 8662
intro 8663
intro 8664
gen 8665
gen 8666
gen 8667
gen 8668
gen 8669
mp 545 7821 8670
intro 8671
+ 2683 17
* 722 8673
+ 112 8674
= 8675 1
* 17 112
* 1 8677
* 112 112
* 17 8679
* 1 8680
+ 17 8677
+ 5 8682
+ 8681 8683
+ 8678 8684
+ 2620 8685
+ 64 8686
* 5 8673
+ 8688 112
* 8689 617
+ 8690 17
= 1 8691
= 8691 1
+ 8681 8682
+ 8678 8694
+ 2620 8695
+ 64 8696
+ 8697 5
* 17 127
* 5 8699
* 112 127
* 5 8701
* 127 127
* 112 8703
* 5 8704
+ 112 8701
+ 8705 8706
+ 8702 8707
+ 8700 8708
+ 2308 8709
+ 8710 17
= 8711 1
+ 8696 5
+ 64 8713
+ 8709 17
+ 2308 8715
+ 2308 1
= 8716 8717
= 8715 1
+ 8695 5
+ 2620 8720
+ 8708 17
+ 8700 8722
+ 8700 1
= 8723 8724
= 8722 1
+ 8694 5
+ 8678 8727
+ 8707 17
+ 8702 8729
+ 8702 1
= 8730 8731
= 8729 1
+ 8682 5
+ 8681 8734
+ 8706 17
+ 8705 8736
+ 8705 1
= 8737 8738
= 8736 1
+ 5 8677
+ 17 8741
+ 112 25
+ 17 113
= 8743 8744
all 8466
spec 34 17 1290
spec 8746 5 8747
spec 8745 8677 8748
+ 8677 5
+ 17 8750
+ 8701 17
+ 112 8752
= 8753 113
+ 8701 1
+ 1 8701
= 8755 8756
spec 15 8677 1290
spec 8757 5 8758
refl 8751
law 8760
subst 8754 8750 8741 8759 8761
+ 8706 1
+ 112 8755
= 8763 8764
+ 5545 1
= 8766 8464
all 8767
spec 23 17 1290
spec 8768 8677 8769
spec 8765 5 8770
subst 8740 8751 8742 8762 8771
subst 8740 8742 8683 8749 8772
refl 8735
law 8774
subst 8739 8734 8683 8773 8775
+ 8707 1
+ 8705 8763
= 8777 8778
* 420 420
* 127 8780
* 17 8781
+ 8782 5
+ 8783 1
+ 8782 8
= 8784 8785
all 8786
spec 23 8681 1290
spec 8787 8682 8788
spec 8779 5 8789
subst 8733 8735 8684 8776 8790
refl 8728
law 8792
subst 8732 8727 8684 8791 8793
+ 8708 1
+ 8702 8777
= 8795 8796
* 17 7870
+ 8798 5
+ 8799 1
+ 8798 8
= 8800 8801
all 8802
spec 23 8678 1290
spec 8803 8694 8804
spec 8797 5 8805
subst 8726 8728 8685 8794 8806
refl 8721
law 8808
subst 8725 8720 8685 8807 8809
+ 8709 1
+ 8700 8795
= 8811 8812
* 112 420
* 17 8814
+ 8815 5
+ 8816 1
+ 8815 8
= 8817 8818
all 8819
spec 23 2620 1290
spec 8820 8695 8821
spec 8813 5 8822
subst 8719 8721 8686 8810 8823
refl 8714
law 8825
subst 8718 8713 8686 8824 8826
+ 8710 1
+ 2308 8811
= 8828 8829
+ 8750 1
+ 8677 8
= 8831 8832
all 8833
spec 23 64 1290
spec 8834 8696 8835
spec 8830 5 8836
subst 8712 8714 8687 8827 8837
= 8691 42
= 8690 1
+ 8678 17
+ 64 8841
+ 51 112
* 8842 8843
+ 8702 112
+ 2308 8845
* 8846 8187
= 8847 1
+ 64 2620
+ 8849 8695
+ 2308 8700
+ 8851 1
+ 2308 8724
= 8852 8853
spec 8834 2620 8835
spec 8854 8695 8855
* 64 8843
* 8841 8843
+ 8857 8858
* 2308 8187
* 8845 8187
+ 8860 8861
= 8862 1
+ 8849 8858
+ 8851 8861
= 8865 8852
= 8861 1
+ 8678 8681
+ 8868 8682
+ 8702 8705
+ 8870 1
+ 8702 8738
= 8871 8872
spec 8803 8681 8804
spec 8873 8682 8874
* 8678 8843
* 17 8843
+ 8876 8877
* 8702 8187
* 112 8187
+ 8879 8880
= 8881 1
+ 8868 8877
+ 8870 8880
= 8884 8871
= 8880 1
+ 8044 8677
* 112 51
+ 8888 8701
= 8889 8756
spec 53 17 1290
refl 8887
law 8892
subst 8890 8044 17 8891 8893
* 112 287
+ 8888 309
= 8895 8896
* 127 8
* 127 5
+ 8899 8549
= 8898 8900
all 8901
spec 74 17 1290
spec 8902 51 8903
spec 8897 112 8904
subst 8886 8887 8682 8894 8905
refl 8883
law 8907
subst 8885 8877 8682 8906 8908
+ 1 8880
= 8881 8910
= 8879 1
* 8678 51
* 8678 112
+ 8913 8914
* 8702 51
* 8702 127
+ 8916 8917
= 8918 1
+ 8678 8914
+ 8702 8917
= 8921 8731
= 8917 1
* 8677 112
* 1 8924
* 8701 127
* 5 8926
= 8927 59
* 8701 1
* 112 8549
= 8929 8930
* 8899 1
* 127 59
= 8932 8933
all 8934
spec 86 17 1290
spec 8935 112 8936
spec 8931 112 8937
refl 8925
law 8939
subst 8928 8924 8680 8938 8940
* 8702 1
* 5 8929
= 8942 8943
spec 85 8677 2627
spec 8944 112 8945
subst 8923 8925 8681 8941 8946
refl 8920
law 8948
subst 8922 8914 8681 8947 8949
+ 1 8917
= 8918 8951
spec 53 8678 1290
refl 8915
law 8954
subst 8952 8913 8678 8953 8955
subst 8919 8920 8868 8950 8956
* 8702 287
+ 8916 8942
= 8958 8959
* 8798 8
* 8798 5
* 8798 1
+ 8962 8963
= 8961 8964
all 8965
spec 74 8678 1290
spec 8966 51 8967
spec 8960 112 8968
subst 8912 8915 8868 8957 8969
refl 8878
law 8971
subst 8911 8876 8868 8970 8972
subst 8882 8883 8869 8909 8973
* 8845 1
+ 8942 309
= 8975 8976
* 8799 1
+ 8963 59
= 8978 8979
all 8980
spec 80 8678 1290
spec 8981 17 8982
spec 8977 8843 8983
subst 8867 8878 8869 8974 8984
subst 8867 8869 8695 8875 8985
refl 8864
law 8987
subst 8866 8858 8695 8986 8988
+ 1 8861
= 8862 8990
= 8860 1
* 64 51
+ 8993 1562
* 2308 51
+ 8995 2309
= 8996 1
+ 64 1562
+ 2308 2309
= 8999 8717
refl 8998
law 9001
subst 9000 1562 2620 2629 9002
+ 1 2309
= 8996 9004
spec 53 64 1290
refl 8994
law 9007
subst 9005 8993 64 9006 9008
subst 8997 8998 8849 9003 9009
* 2308 287
+ 8995 2624
= 9011 9012
* 8677 8
* 8677 5
* 8677 1
+ 9015 9016
= 9014 9017
all 9018
spec 74 64 1290
spec 9019 51 9020
spec 9013 112 9021
subst 8992 8994 8849 9010 9022
refl 8859
law 9024
subst 8991 8857 8849 9023 9025
subst 8863 8864 8850 8989 9026
* 8846 1
+ 2624 8975
= 9028 9029
* 8750 1
+ 9016 59
= 9031 9032
all 9033
spec 80 64 1290
spec 9034 8841 9035
spec 9030 8843 9036
subst 8848 8859 8850 9027 9037
subst 8848 8850 8697 8856 9038
* 8842 354
* 8846 617
= 9041 9028
= 617 1
+ 112 51
spec 8444 51 8445
= 1 8219
= 8219 1
+ 112 0
s 9048
= 8226 193
add0 112
law 9051
refl 9049
law 9053
subst 9050 9048 112 9052 9054
addS 112 0
law 9056
subst 9047 9049 354 9055 9057
refl 9044
law 9059
subst 9046 9044 354 9058 9060
subst 9043 9044 8843 9045 9061
refl 9040
law 9063
subst 9042 354 8843 9062 9064
* 1 617
= 8690 9066
= 8689 1
+ 64 8678
+ 9069 17
+ 2308 8702
+ 9071 1
+ 2308 8731
= 9072 9073
spec 8834 8678 8835
spec 9074 17 9075
= 8689 5741
= 8688 1
* 1 8741
* 5 25
+ 2308 59
= 9080 9081
spec 73 5 8095
spec 9082 8677 9083
= 8688 59
= 8673 1
= 8673 42
= 8549 2630
spec 66 112 1290
spec 9088 17 9089
refl 501
law 9091
subst 9087 404 8677 9090 9092
subst 9086 8750 8741 8759 9093
refl 504
law 9095
subst 9085 501 8741 9094 9096
subst 9078 9079 9069 9084 9097
refl 505
law 9099
subst 9077 504 9069 9098 9100
subst 9068 9070 8842 9076 9101
refl 506
law 9103
subst 9067 505 8842 9102 9104
subst 8840 9040 8844 9065 9105
subst 8840 8844 8697 9039 9106
refl 507
law 9108
subst 8839 506 8697 9107 9109
subst 8693 8698 8687 8838 9110
subst 8692 507 8687 9111 9109
+ 8681 8741
+ 8678 9113
+ 2620 9114
+ 64 9115
+ 17 9116
+ 17 8701
+ 8705 9118
+ 8702 9119
+ 8700 9120
+ 2308 9121
+ 112 9122
= 9123 1
+ 17 9115
+ 64 9125
+ 112 9121
+ 2308 9127
= 9128 8717
= 9127 1
+ 17 9114
+ 2620 9131
+ 112 9120
+ 8700 9133
= 9134 8724
= 9133 1
+ 17 9113
+ 8678 9137
+ 112 9119
+ 8702 9139
= 9140 8731
= 9139 1
+ 8681 8742
+ 112 9118
+ 8705 9144
= 9145 8738
refl 9143
law 9147
subst 9146 8742 8683 8749 9148
+ 112 8738
+ 8705 113
= 9150 9151
spec 8746 8681 8747
spec 9152 8741 9153
subst 9142 9143 8684 9149 9154
refl 9138
law 9156
subst 9141 9137 8684 9155 9157
+ 112 8731
+ 8702 113
= 9159 9160
spec 8746 8678 8747
spec 9161 9113 9162
subst 9136 9138 8685 9158 9163
refl 9132
law 9165
subst 9135 9131 8685 9164 9166
+ 112 8724
+ 8700 113
= 9168 9169
spec 8746 2620 8747
spec 9170 9114 9171
subst 9130 9132 8686 9167 9172
refl 9126
law 9174
subst 9129 9125 8686 9173 9175
+ 112 8717
+ 2308 113
= 9177 9178
spec 8746 64 8747
spec 9179 9115 9180
subst 9124 9126 8687 9176 9181
= 8675 113
= 8674 1
* 1 112
+ 1 9185
+ 51 9186
* 9187 8741
* 5 127
+ 5 9189
+ 51 9190
* 9191 9118
= 9192 1
+ 2620 8868
+ 64 9194
+ 8741 9195
+ 8700 8870
+ 2308 9197
+ 9118 9198
= 9199 1
+ 8681 8677
+ 8678 9201
+ 2620 9202
+ 64 9203
+ 5 9204
+ 8705 8701
+ 8702 9206
+ 8700 9207
+ 2308 9208
+ 17 9209
= 9210 1
+ 5 9203
+ 64 9212
+ 17 9208
+ 2308 9214
= 9215 8717
= 9214 1
+ 5 9202
+ 2620 9218
+ 17 9207
+ 8700 9220
= 9221 8724
= 9220 1
+ 5 9201
+ 8678 9224
+ 17 9206
+ 8702 9226
= 9227 8731
+ 17 8738
+ 8705 25
= 9229 9230
spec 8297 8681 8298
spec 9231 8677 9232
refl 9225
law 9234
subst 9228 9224 9113 9233 9235
+ 17 8731
+ 8702 25
= 9237 9238
spec 8297 8678 8298
spec 9239 9201 9240
subst 9223 9225 9114 9236 9241
refl 9219
law 9243
subst 9222 9218 9114 9242 9244
+ 17 8724
+ 8700 25
= 9246 9247
spec 8297 2620 8298
spec 9248 9202 9249
subst 9217 9219 9115 9245 9250
refl 9213
law 9252
subst 9216 9212 9115 9251 9253
+ 17 8717
+ 2308 25
= 9255 9256
spec 8297 64 8298
spec 9257 9203 9258
subst 9211 9213 9116 9254 9259
+ 8677 9195
+ 5 9261
+ 8701 9198
+ 17 9263
= 9264 25
= 9263 1
+ 8677 9194
+ 64 9267
+ 8701 9197
+ 2308 9269
= 9270 8717
= 9269 1
+ 8677 8868
+ 2620 9273
+ 8701 8870
+ 8700 9275
= 9276 8724
= 9275 1
+ 8677 8681
+ 8678 9279
+ 8701 8705
+ 8702 9281
= 9282 8731
spec 8757 8681 8758
refl 9280
law 9285
subst 9283 9279 9201 9284 9286
+ 8701 8731
+ 8702 8755
= 9288 9289
+ 7870 8
+ 7870 1
+ 5 9292
= 9291 9293
all 9294
spec 34 8677 1290
spec 9295 8678 9296
spec 9290 8681 9297
subst 9278 9280 9202 9287 9298
refl 9274
law 9300
subst 9277 9273 9202 9299 9301
+ 8701 8724
+ 8700 8755
= 9303 9304
spec 9295 2620 9296
spec 9305 8868 9306
subst 9272 9274 9203 9302 9307
refl 9268
law 9309
subst 9271 9267 9203 9308 9310
+ 8701 8717
+ 2308 8755
= 9312 9313
spec 9295 64 9296
spec 9314 9194 9315
subst 9266 9268 9204 9311 9316
refl 9262
law 9318
subst 9265 9261 9204 9317 9319
+ 9118 1
+ 17 8755
= 9321 9322
spec 7947 8677 7948
spec 9323 9195 9324
subst 9200 9262 9205 9320 9325
subst 9200 9205 9116 9260 9326
* 51 8741
* 9186 8741
+ 9328 9329
* 51 9118
* 9190 9118
+ 9331 9332
= 9333 1
+ 8741 9329
+ 9118 9332
= 9336 9321
= 9332 1
+ 2620 8681
+ 9069 9339
+ 8700 8705
+ 9071 9341
= 9342 1
+ 8678 9339
+ 64 9344
+ 8702 9341
+ 2308 9346
= 9347 8717
+ 8702 8724
+ 8700 8731
= 9349 9350
+ 8798 1
+ 5 9352
= 8801 9353
all 9354
spec 34 8678 1290
spec 9355 2620 9356
spec 9351 8681 9357
refl 9345
law 9359
subst 9348 9344 9194 9358 9360
spec 9074 9339 9075
subst 9343 9345 9195 9361 9362
* 9185 8741
+ 9079 9364
* 5 9118
* 9189 9118
+ 9366 9367
= 9368 1
+ 9069 9364
+ 9071 9367
= 9371 9072
= 9367 1
* 9185 5
* 9185 8677
+ 9374 9375
* 9189 17
* 9189 8701
+ 9377 9378
= 9379 1
+ 2620 9375
+ 8700 9378
= 9382 8724
= 9378 1
* 112 8677
* 1 9385
* 127 8701
* 5 9387
= 9388 59
= 9387 1
* 404 112
* 2683 127
= 9392 2630
refl 9391
law 9394
subst 9393 404 8677 9090 9395
= 1 9392
* 2683 1
* 127 309
= 9398 9399
all 8563
spec 86 112 1290
spec 9401 17 9402
spec 9400 112 9403
subst 9397 9391 9385 9404 9395
subst 9390 9391 8924 9396 9405
subst 9390 8924 8680 8938 9406
refl 9386
law 9408
subst 9389 9385 8680 9407 9409
* 9189 1
* 5 8549
= 9411 9412
spec 85 112 2627
spec 9413 8677 9414
subst 9384 9386 8681 9410 9415
refl 9381
law 9417
subst 9383 9375 8681 9416 9418
+ 1 9378
= 9379 9420
= 9377 1
* 1 148
* 5 146
= 9424 59
spec 9088 5 9089
refl 9423
law 9427
subst 9425 148 2619 9426 9428
spec 9413 5 9414
subst 9422 9423 2620 9429 9430
refl 9376
law 9432
subst 9421 9374 2620 9431 9433
subst 9380 9381 9339 9419 9434
* 9189 25
+ 9377 9411
= 9436 9437
* 17 420
* 9439 8
* 9439 5
* 9439 1
+ 9441 9442
= 9440 9443
all 9444
spec 74 9185 1290
spec 9445 5 9446
spec 9438 8677 9447
subst 9373 9376 9339 9435 9448
refl 9370
law 9450
subst 9372 9364 9339 9449 9451
+ 1 9367
= 9368 9453
refl 9365
law 9455
subst 9454 9079 9069 9084 9456
subst 9369 9370 9340 9452 9457
* 9190 1
+ 59 9411
= 9459 9460
spec 79 9185 8121
spec 9461 8741 9462
subst 9338 9365 9340 9458 9463
subst 9338 9340 9195 9363 9464
refl 9335
law 9466
subst 9337 9329 9195 9465 9467
+ 1 9332
= 9333 9469
= 9331 1
* 51 8677
+ 218 9472
* 51 8701
+ 3570 9474
= 9475 1
+ 5 9472
+ 17 9474
= 9478 25
spec 56 8677 1290
refl 9477
law 9481
subst 9479 9472 8677 9480 9482
+ 1 9474
= 9475 9484
spec 56 5 1290
refl 9473
law 9487
subst 9485 218 5 9486 9488
subst 9476 9477 8741 9483 9489
* 51 25
+ 3570 55
= 9491 9492
* 51 8
+ 218 55
= 9494 9495
all 9496
spec 74 51 1290
spec 9497 5 9498
spec 9493 8677 9499
subst 9471 9473 8741 9490 9500
refl 9330
law 9502
subst 9470 9328 8741 9501 9503
subst 9334 9335 9196 9468 9504
* 9191 1
+ 55 9459
= 9506 9507
spec 8210 9186 8211
spec 9508 8741 9509
subst 9193 9330 9196 9505 9510
subst 9193 9196 9116 9327 9511
* 9187 501
* 9191 8673
= 9514 9506
refl 9513
law 9516
subst 9515 501 8741 9094 9517
* 1 8673
= 8674 9519
= 722 1
+ 9186 51
+ 9190 51
= 9523 1
+ 51 9185
+ 1 9525
+ 5 287
+ 51 8
= 9527 9528
spec 34 1 1290
spec 33 51 9530
spec 9529 9185 9531
+ 9185 51
+ 1 9533
+ 9189 51
+ 5 9535
= 9536 8
+ 9189 1
+ 1 9189
= 9538 9539
spec 15 9185 1290
spec 9540 51 9541
refl 9534
law 9543
subst 9537 9533 9525 9542 9544
+ 9190 1
+ 5 9538
= 9546 9547
spec 22 9185 7990
spec 9548 51 9549
subst 9524 9534 9526 9545 9550
subst 9524 9526 9187 9532 9551
s 9186
= 1 9523
+ 9186 0
s 9555
+ 9190 0
s 9557
= 9558 193
add0 9186
law 9560
refl 9556
law 9562
subst 9559 9555 9186 9561 9563
addS 9186 0
law 9565
subst 9524 9556 9553 9564 9566
refl 9522
law 9568
subst 9554 9522 9553 9567 9569
= 722 193
= 624 1
* 8843 1
* 8187 5
= 9574 1
+ 55 309
+ 218 8899
= 9577 1
+ 1 309
+ 5 8899
= 9580 8
spec 9088 1 9089
refl 9579
law 9583
subst 9581 309 9185 9582 9584
+ 1 8899
= 9577 9586
refl 9576
law 9588
subst 9587 55 1 8608 9589
subst 9578 9579 9186 9585 9590
* 8187 1
+ 55 8549
= 9592 9593
spec 8210 112 8211
spec 9594 1 9595
subst 9575 9576 9186 9591 9596
= 624 64
refl 359
law 9599
subst 9598 354 8843 9062 9600
subst 9572 9573 9186 9597 9601
refl 500
law 9603
subst 9571 359 9186 9602 9604
subst 9521 9553 9522 9570 9605
subst 9521 9522 9187 9552 9606
refl 502
law 9608
subst 9520 500 9187 9607 9609
subst 9184 9513 9188 9518 9610
subst 9184 9188 9116 9512 9611
refl 503
law 9613
subst 9183 502 9116 9612 9614
subst 8676 9117 8687 9182 9615
subst 8676 8687 507 9112 9616
gen 9617
gen 9618
gen 9619
gen 9620
mp 512 8672 9621
intro 9622
imp 479 7398
all 9624
imp 9625 89
all 9626
imp 9627 89
imp 204 9628
all 9629
spec 9629 1 1290
spec 92 1 1290
mp 92 9631 9632
intro 9633
imp 358 7398
all 9635
imp 9636 89
all 9637
imp 9638 89
imp 435 9639
imp 9629 9640
all 9641
= 7 0
imp 9643 89
all 9644
imp 9645 89
imp 9646 490
all 9647
imp 9648 89
all 9649
imp 9650 89
imp 97 9651
ind 9629
* 6 112
s 9654
* 9655 1
* 238 0
s 9657
= 9656 9658
imp 9659 89
all 9660
imp 9661 89
imp 9646 9662
all 9663
spec 9649 0 1290
spec 181 1 1290
imp 97 186
imp 236 9667
= 721 17
imp 9669 89
all 9670
imp 9671 89
imp 108 3682
imp 9672 9673
all 9674
spec 125 193 1290
spec 9675 0 9676
spec 9668 1 9677
mp 9646 9678 1290
spec 97 1 1290
mp 97 9679 9680
mp 180 9666 9681
intro 9682
dne 9683
intro 9684
gen 9685
mp 9664 9665 9686
intro 9687
intro 9688
mp 9652 9653 9689
spec 6599 5 6600
mp 102 9691 6602
mp 435 9692 1290
mp 204 1290 9693
= 7 617
imp 9695 89
all 9696
imp 9697 89
* 6083 17
s 9699
= 7408 9700
imp 9701 89
all 9702
imp 9703 89
imp 9698 9704
all 9705
imp 9706 89
all 9707
imp 9708 89
* 440 5
= 9710 7616
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
all 9715
= 113 112
imp 9717 89
all 9718
imp 9719 89
* 570 5
= 9721 7627
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
all 9726
imp 9727 89
imp 7389 9728
imp 7555 9729
imp 6081 9730
imp 6074 9731
imp 5625 6131
imp 300 9733
all 9734
* 741 5
s 7652
= 9736 9737
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
imp 435 9744
imp 6208 9745
imp 9735 9746
imp 6127 9747
all 9748
= 287 575
imp 9750 89
all 9751
imp 9752 89
= 59 746
imp 9754 89
all 9755
imp 9756 89
imp 419 9757
imp 300 9758
all 9759
* 774 5
* 5324 1
s 9762
= 9761 9763
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
imp 435 9770
imp 431 9771
imp 9760 9772
imp 9753 9773
all 9774
all 9775
spec 456 112 1290
spec 9776 17 9777
spec 9749 17 9778
spec 9732 5 9779
mp 415 9780 1290
mp 427 9781 1290
spec 92 17 1290
mp 9720 9782 9783
mp 796 9784 1290
= 7 619
imp 9786 89
all 9787
imp 9788 89
* 7757 17
s 9790
= 7789 9791
imp 9792 89
all 9793
imp 9794 89
imp 9789 9795
all 9796
imp 9797 89
all 9798
imp 9799 89
= 7 829
imp 9801 89
all 9802
imp 9803 89
* 6352 1
* 6383 17
s 9806
= 9805 9807
imp 9808 89
all 9809
imp 9810 89
imp 9804 9811
all 9812
imp 9813 89
all 9814
imp 9815 89
* 127 9791
+ 9817 17
* 7757 9818
s 9819
= 7789 9820
imp 9821 89
all 9822
imp 9823 89
imp 9789 9824
all 9825
* 17 7616
+ 9827 1
spec 9814 9828 1290
* 774 1
= 9830 5
imp 9831 89
all 9832
imp 9833 89
s 7862
* 7457 9835
* 112 9835
+ 9837 5
* 6083 9838
s 9839
= 1 9820
* 7757 1
s 9842
* 127 9843
+ 9844 1
* 7757 9845
s 9846
* 7759 9843
= 9847 9848
* 6383 1
s 9850
* 5 9851
+ 9852 1
* 6383 9853
s 9854
* 6383 5
s 9856
* 9857 9851
= 9855 9858
all 9859
spec 467 6083 1290
spec 9860 112 9861
spec 9849 5 9862
refl 9840
law 9864
subst 9841 9840 9836 9863 9865
= 1 127
imp 9867 89
* 7759 9791
= 7789 9869
imp 9870 89
all 9871
imp 9872 89
* 6383 420
s 9874
= 9830 9875
imp 9876 89
all 9877
imp 9878 89
* 9875 5
= 9830 9880
imp 9881 89
all 9882
imp 9883 89
imp 9879 9884
= 7709 17
imp 9886 89
all 9887
imp 9888 89
= 7709 69
imp 9890 89
all 9891
imp 9892 89
imp 9889 9893
all 9894
* 193 568
s 9896
spec 320 9897 1290
spec 9895 7457 9898
spec 9885 9835 9899
= 7 420
imp 9901 89
all 9902
imp 9903 89
= 9805 9875
imp 9905 89
all 9906
imp 9907 89
imp 7786 9908
spec 9909 1 1290
spec 209 127 7341
spec 323 1 1290
spec 322 127 9912
mp 9789 9913 1290
mp 5474 9911 9914
mp 9868 9915 1290
mp 9904 9910 9916
mp 7793 9900 9917
mp 9873 1290 9918
intro 9919
* 6383 112
s 9921
* 9875 9922
= 9805 9923
imp 9924 89
all 9925
imp 9926 89
subst 3215 1 127 1290 3219
* 829 746
s 9929
* 9930 1
= 9931 5
imp 9932 89
all 9933
imp 9934 89
* 9835 7457
= 1 9869
* 7759 1
* 1 7759
= 9938 9939
spec 66 7457 1290
spec 9940 9835 9941
refl 9836
law 9943
subst 9937 9836 9936 9942 9944
* 5294 1
= 9946 9791
imp 9947 89
all 9948
imp 9949 89
= 9931 9922
imp 9951 89
all 9952
imp 9953 89
* 9922 5
= 9931 9955
imp 9956 89
all 9957
imp 9958 89
imp 9954 9959
* 986 779
s 9961
* 9962 1
= 9963 17
imp 9964 89
all 9965
imp 9966 89
= 9963 69
imp 9968 89
all 9969
imp 9970 89
imp 9967 9971
all 9972
spec 320 5265 1290
spec 9973 9835 9974
spec 9960 7457 9975
* 5265 17
= 9977 9835
spec 9948 17 1290
mp 9978 9979 1290
intro 9980
mp 9950 9976 9981
subst 9935 9936 9836 9945 9982
subst 9927 127 1 9928 9983
mp 9873 1290 9984
intro 9985
mp 9868 9920 9986
intro 9987
dne 9988
subst 9834 9836 9840 9866 9989
intro 9990
gen 9991
mp 9826 9829 9992
intro 9993
mp 9816 1290 9994
intro 9995
gen 9996
mp 9713 1290 9997
intro 9998
dne 9999
mp 9800 1290 10000
intro 10001
gen 10002
mp 9716 9785 10003
intro 10004
dne 10005
mp 9709 1290 10006
intro 10007
gen 10008
mp 9627 9694 10009
intro 10010
dne 10011
intro 10012
intro 10013
gen 10014
mp 9642 9690 10015
mp 9630 9634 10016
intro 10017
intro 10018
gen 10019
gen 10020
mp 499 9623 10021
intro 10022
s 148
* 17 10024
+ 10025 5
* 112 10026
s 10027
= 10028 1
* 17 17
* 5 10030
* 1 10031
+ 2632 2308
+ 10032 10033
+ 51 10034
s 404
* 10036 10024
= 1 10037
= 10037 1
+ 51 2308
+ 51 2632
* 10040 10041
+ 51 8677
+ 51 2619
* 10043 10044
= 10045 1
+ 10032 2308
+ 10041 10047
* 5 8680
+ 10049 8677
+ 10044 10050
= 10051 1
+ 2632 10047
+ 51 10053
+ 2619 10050
+ 51 10055
= 10056 287
+ 10049 1
+ 2619 10058
+ 2619 1
+ 10049 10060
= 10059 10061
+ 8699 8
+ 8699 1
+ 5 10064
= 10063 10065
all 10066
spec 34 2632 1290
spec 10067 10032 10068
spec 10062 2308 10069
refl 10054
law 10071
subst 10057 10053 10034 10070 10072
+ 10044 1
+ 51 10060
= 10074 10075
+ 8206 1
= 10077 9528
all 10078
spec 23 51 1290
spec 10079 2632 10080
spec 10076 10047 10081
subst 10052 10054 10035 10073 10082
* 51 10041
* 2308 10041
+ 10084 10085
* 51 10044
* 8677 10044
+ 10087 10088
= 10089 1
+ 10041 10085
+ 10044 10088
= 10092 10074
= 10088 1
+ 2308 10032
+ 8677 1
+ 1 8677
= 10096 10097
spec 15 2308 1290
spec 10098 10032 10099
* 2308 2632
+ 8995 10101
* 8677 51
* 8677 2619
+ 10103 10104
= 10105 1
+ 2308 10101
+ 8677 10104
= 10108 10096
= 10104 1
* 1 10030
* 5 10111
* 5 8679
* 17 10113
= 10114 1
* 64 10030
spec 2626 10030 2628
* 59 10030
* 69 8679
* 1 8679
= 10119 10120
refl 10118
law 10122
subst 10121 59 64 2635 10123
= 1 10119
* 148 1
* 112 59
= 10126 10127
all 10128
spec 86 5 1290
spec 10129 1 10130
spec 84 10030 10131
subst 10125 10118 10112 10132 10123
subst 10115 10118 10116 10124 10133
subst 10115 10116 10032 10117 10134
* 17 2632
* 5 10136
* 112 2619
* 17 10138
= 10139 70
= 10138 1
* 2632 17
* 2619 1
* 5 309
= 10143 10144
spec 85 17 2627
spec 10145 17 10146
* 70 17
* 148 112
= 10149 9185
= 309 9185
spec 66 17 1290
spec 10151 1 10152
refl 10148
law 10154
subst 10150 70 2632 10153 10155
= 1 10149
spec 8935 1 8936
spec 10128 17 10158
subst 10157 10148 10136 10159 10155
subst 10141 10148 10142 10156 10160
subst 10141 10142 10111 10147 10161
refl 10137
law 10163
subst 10140 10136 10111 10162 10164
* 17 309
= 9016 10166
spec 10129 17 10130
spec 10167 2632 10168
subst 10110 10137 10112 10165 10169
subst 10110 10112 10032 10135 10170
refl 10107
law 10172
subst 10109 10101 10032 10171 10173
+ 1 10104
= 10105 10175
spec 53 2308 1290
refl 10102
law 10178
subst 10176 8995 2308 10177 10179
subst 10106 10107 10095 10174 10180
* 8677 287
+ 10103 9016
= 10182 10183
* 8701 8
* 8701 5
+ 10186 8929
= 10185 10187
all 10188
spec 74 2308 1290
spec 10189 51 10190
spec 10184 2632 10191
subst 10094 10102 10095 10181 10192
subst 10094 10095 10047 10100 10193
refl 10091
law 10195
subst 10093 10085 10047 10194 10196
+ 1 10088
= 10089 10198
= 10087 1
* 51 51
* 51 2632
+ 10201 10202
* 51 2619
+ 10201 10204
= 10205 1
+ 51 10202
+ 51 10204
= 10208 287
spec 56 2632 1290
refl 10207
law 10211
subst 10209 10202 2632 10210 10212
+ 1 10204
= 10205 10214
spec 56 51 1290
refl 10203
law 10217
subst 10215 10201 51 10216 10218
subst 10206 10207 10041 10213 10219
* 51 287
+ 10201 55
= 10221 10222
spec 9497 51 9498
spec 10223 2632 10224
subst 10200 10203 10041 10220 10225
refl 10086
law 10227
subst 10199 10084 10041 10226 10228
subst 10090 10091 10048 10197 10229
* 10043 1
+ 55 9016
= 10231 10232
spec 8210 2308 8211
spec 10233 10041 10234
subst 10046 10086 10048 10230 10235
subst 10046 10048 10035 10083 10236
* 10040 458
* 10043 10024
= 10239 10231
= 10024 1
+ 2632 51
+ 1 2619
= 10060 10243
spec 15 2632 1290
spec 10244 51 10245
s 2632
+ 2619 51
= 1 10248
= 10248 1
+ 2632 0
s 10251
+ 2619 0
s 10253
= 10254 193
add0 2632
law 10256
refl 10252
law 10258
subst 10255 10251 2632 10257 10259
addS 2632 0
law 10261
subst 10250 10252 10247 10260 10262
refl 10242
law 10264
subst 10249 10242 10247 10263 10265
= 10024 193
refl 458
law 10268
subst 10267 70 2632 10153 10269
subst 10241 10247 10242 10266 10270
subst 10241 10242 10041 10246 10271
refl 10238
law 10273
subst 10240 458 10041 10272 10274
* 1 10024
= 10037 10276
= 10036 1
+ 2308 51
spec 10098 51 10099
s 2308
+ 8677 51
= 1 10282
= 10282 1
+ 2308 0
s 10285
+ 8677 0
s 10287
= 10288 193
add0 2308
law 10290
refl 10286
law 10292
subst 10289 10285 2308 10291 10293
addS 2308 0
law 10295
subst 10284 10286 10281 10294 10296
refl 10279
law 10298
subst 10283 10279 10281 10297 10299
= 10036 193
spec 10151 5 10152
refl 463
law 10303
subst 10301 69 2308 10302 10304
subst 10278 10281 10279 10300 10305
subst 10278 10279 10040 10280 10306
refl 464
law 10308
subst 10277 463 10040 10307 10309
subst 10039 10238 10042 10275 10310
subst 10039 10042 10035 10237 10311
subst 10038 464 10035 10312 10309
+ 10034 51
+ 2619 8677
+ 10049 10315
+ 10316 51
= 10317 1
+ 51 10033
+ 10032 10319
+ 10049 287
+ 51 10058
= 10321 10322
* 17 8704
+ 10324 8
+ 10324 1
+ 5 10326
= 10325 10327
all 10328
spec 34 10032 1290
spec 10329 51 10330
spec 10323 10033 10331
+ 10033 51
+ 10032 10333
+ 10315 51
+ 10049 10335
= 10336 10058
= 10335 1
+ 2632 10040
+ 2619 287
= 10340 10075
spec 10067 51 10068
spec 10341 2308 10342
+ 2632 10279
+ 2619 10282
= 10345 10060
refl 10344
law 10347
subst 10346 10279 10040 10280 10348
+ 10315 1
+ 2619 10096
= 10350 10351
+ 8699 5
+ 10353 1
= 10354 10063
all 10355
spec 23 2632 1290
spec 10356 2308 10357
spec 10352 51 10358
subst 10338 10344 10339 10349 10359
subst 10338 10339 10319 10343 10360
refl 10334
law 10362
subst 10337 10333 10319 10361 10363
+ 10316 1
+ 10049 10350
= 10365 10366
+ 10324 5
+ 10368 1
= 10369 10325
all 10370
spec 23 10032 1290
spec 10371 10033 10372
spec 10367 51 10373
subst 10318 10334 10320 10364 10374
subst 10318 10320 10035 10332 10375
s 10034
= 1 10317
+ 10034 0
s 10379
+ 10316 0
s 10381
= 10382 193
add0 10034
law 10384
refl 10380
law 10386
subst 10383 10379 10034 10385 10387
addS 10034 0
law 10389
subst 10318 10380 10377 10388 10390
refl 10314
law 10392
subst 10378 10314 10377 10391 10393
= 10028 193
= 10027 1
* 1 2308
+ 10397 5
+ 1 10398
* 17 10399
* 5 8677
+ 10401 17
+ 5 10402
* 112 10403
= 10404 1
* 17 10398
+ 70 10406
* 112 10402
+ 148 10408
= 10409 1
+ 2632 10406
+ 2619 10408
= 10412 10060
= 10408 1
* 17 10397
+ 10415 69
* 112 10401
+ 10417 404
= 10418 1
+ 10032 69
+ 10049 404
= 10421 10058
refl 10420
law 10423
subst 10422 69 2308 10302 10424
+ 1 404
= 10418 10426
= 10417 1
* 17 2308
* 1 10429
* 5 9385
= 10431 59
= 9385 1
* 2308 17
spec 10167 17 10168
* 69 17
= 9391 9185
refl 10436
law 10438
subst 10437 69 2308 10302 10439
= 1 9391
* 404 1
* 112 70
= 10442 10443
spec 8935 5 8936
spec 10444 17 10445
subst 10441 10436 10429 10446 10439
subst 10433 10436 10434 10440 10447
subst 10433 10434 10031 10435 10448
refl 10430
law 10450
subst 10432 10429 10031 10449 10451
* 2632 2308
spec 10145 2308 10146
* 70 2308
* 148 8677
= 10456 8678
refl 10455
law 10458
subst 10457 70 2632 10153 10459
= 1 10456
spec 10128 2308 10158
subst 10461 10455 10415 10462 10459
subst 10428 10455 10453 10460 10463
subst 10428 10453 10430 10454 10464
subst 10428 10430 10032 10452 10465
refl 10416
law 10467
subst 10427 10415 10032 10466 10468
subst 10419 10420 10047 10425 10469
+ 10401 1
* 112 10471
+ 10417 309
= 10472 10473
spec 8902 10397 8903
spec 10474 5 10475
subst 10414 10416 10047 10470 10476
refl 10411
law 10478
subst 10413 10406 10047 10477 10479
+ 1 10408
= 10409 10481
refl 10407
law 10483
subst 10482 70 2632 10153 10484
subst 10410 10411 10053 10480 10485
spec 8902 1 8903
spec 8057 10398 10487
subst 10405 10407 10053 10486 10488
subst 10405 10053 10034 10070 10489
= 10027 309
= 10026 1
+ 10398 1
+ 10402 5
= 10494 1
+ 10397 13
+ 10401 8
+ 5 10471
= 10497 10498
* 17 8701
+ 10500 8
+ 10500 1
+ 5 10502
= 10501 10503
all 10504
spec 34 10397 1290
spec 10505 1 10506
spec 10499 5 10507
+ 10397 8
+ 10401 18
= 10510 10471
refl 10509
law 10512
subst 10511 8 13 8255 10513
+ 10402 1
+ 10401 25
= 10515 10516
+ 10500 5
+ 10518 1
= 10519 10501
all 10520
spec 23 10397 1290
spec 10521 5 10522
spec 10517 1 10523
subst 10495 10509 10496 10514 10524
subst 10495 10496 10399 10508 10525
= 10026 13
= 10025 1
* 5 10041
* 17 10044
= 10530 1
+ 5 10397
spec 7367 10397 7368
* 5 2632
+ 8041 10534
* 17 2619
+ 8044 10536
= 10537 1
+ 5 10534
+ 17 10536
= 10540 25
= 10536 1
* 64 17
spec 2626 17 2628
* 59 17
* 69 112
= 10546 9185
refl 10545
law 10548
subst 10547 59 64 2635 10549
= 1 10546
spec 84 17 10131
subst 10551 10545 10534 10552 10549
subst 10542 10545 10543 10550 10553
subst 10542 10543 10397 10544 10554
refl 10539
law 10556
subst 10541 10534 10397 10555 10557
+ 1 10536
= 10537 10559
refl 10535
law 10561
subst 10560 8041 5 8067 10562
subst 10538 10539 10532 10558 10563
spec 8074 2632 8075
subst 10531 10535 10532 10564 10565
subst 10531 10532 10398 10533 10566
= 10025 70
refl 459
law 10569
subst 10568 458 10041 10272 10570
subst 10528 10529 10398 10567 10571
refl 460
law 10573
subst 10527 459 10398 10572 10574
subst 10492 10493 10399 10526 10575
refl 461
law 10577
subst 10491 460 10399 10576 10578
subst 10396 10400 10034 10490 10579
refl 462
law 10581
subst 10395 461 10034 10580 10582
subst 10029 10377 10314 10394 10583
subst 10029 10314 10035 10376 10584
subst 10029 10035 464 10313 10585
gen 10586
gen 10587
gen 10588
mp 468 10023 10589
intro 10590
* 4637 5
* 5265 1
s 10593
= 10592 10594
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
= 58 420
imp 10602 89
all 10603
spec 6080 193 1290
spec 291 1 1290
mp 291 10605 10606
= 113 127
imp 10608 89
all 10609
imp 10610 89
imp 691 186
imp 5927 10612
spec 9675 17 9676
spec 10613 112 10614
+ 193 5
= 10616 17
spec 477 5 1290
+ 6 17
= 10619 1
+ 51 13
+ 168 5
= 1 10622
= 10622 1
+ 51 17
+ 10625 5
= 10626 1
+ 51 18
= 10628 287
refl 9528
law 10630
subst 10629 8 13 8255 10631
+ 10625 1
+ 51 25
= 10633 10634
spec 10079 5 10080
spec 10635 1 10636
subst 10627 9528 10621 10632 10637
= 10622 13
= 168 1
+ 5 51
spec 7367 51 7368
+ 17 51
= 1 10643
= 10643 1
+ 5 0
s 10646
+ 17 0
s 10648
= 10649 193
add0 5
law 10651
refl 10647
law 10653
subst 10650 10646 5 10652 10654
addS 5 0
law 10656
subst 10645 10647 6 10655 10657
refl 10641
law 10659
subst 10644 10641 6 10658 10660
subst 10640 10641 8206 10642 10661
refl 7
law 10663
subst 10639 6 8206 10662 10664
subst 10624 10077 10621 10638 10665
subst 10623 7 10621 10666 10664
+ 287 5
spec 10079 1 10080
spec 10078 5 10669
= 10619 42
= 6 1
+ 1 51
spec 15 1 1290
spec 14 51 10674
= 1 10641
= 10641 1
+ 1 0
s 10678
= 10647 193
add0 1
law 10681
refl 10679
law 10683
subst 10680 10678 1 10682 10684
addS 1 0
law 10686
subst 10677 10679 193 10685 10687
refl 10673
law 10689
subst 10676 10673 193 10688 10690
subst 10672 10673 287 10675 10691
refl 10616
law 10693
subst 10671 193 287 10692 10694
subst 10620 10668 10621 10670 10695
subst 10620 10621 7 10667 10696
subst 10620 7 17 1290 10697
mp 10617 10618 10698
intro 10699
mp 479 10615 10700
mp 10611 10701 1290
mp 7389 10607 10702
* 6230 5
s 9946
= 10704 10705
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
* 4637 1
* 4636 4636
* 4636 10714
s 10715
= 10713 10716
imp 10717 89
all 10718
= 287 4636
imp 10720 89
all 10721
imp 10722 89
spec 402 436 1290
= 287 624
imp 10725 89
all 10726
imp 10727 89
imp 300 10728
imp 7563 10729
spec 307 168 1290
spec 10730 420 10731
mp 7559 10732 7594
mp 6127 10733 1290
mp 10723 10724 10734
* 619 746
s 10736
* 10737 5
s 9931
= 10738 10739
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
* 617 17
* 617 6229
* 10747 10748
+ 10749 5
* 6230 10750
= 10751 10705
imp 10752 89
all 10753
imp 10754 89
* 354 4636
* 2957 10756
+ 10757 1
spec 10744 10758 1290
* 4637 10758
* 5265 10757
s 10761
= 10760 10762
spec 10753 10757 1290
= 10751 1
* 4637 10757
+ 10766 10713
* 6230 10749
+ 10768 10704
= 10769 1
+ 10766 10716
* 6229 6229
* 6229 10772
s 10773
+ 10768 10774
= 10775 1
* 569 10757
s 10777
+ 10766 10778
* 5203 10749
s 10780
+ 10768 10781
= 10782 1
+ 4637 569
* 10784 10757
s 10785
+ 6230 5203
* 10787 10749
s 10788
* 1 10749
s 10790
= 10789 10791
= 1 5294
= 5294 1
+ 354 168
* 10795 568
s 10796
+ 617 354
* 10798 575
s 10799
= 10800 1
+ 4636 569
s 10802
= 1 10787
+ 6230 1
+ 6229 1
s 10806
= 10805 10807
spec 11 4636 1290
spec 10808 569 10809
refl 10784
law 10811
subst 10804 10784 10803 10810 10812
= 10800 193
* 10798 1
+ 627 359
= 10815 10816
+ 619 5
* 10818 1
+ 3346 59
= 10819 10820
all 10821
spec 80 354 1290
spec 10822 168 10823
spec 10817 568 10824
refl 10797
law 10826
subst 10814 10796 10802 10825 10827
subst 10801 10803 10784 10813 10828
* 1 575
s 10830
= 5294 10831
+ 354 17
s 10833
= 1 10798
addS 354 17
law 10836
refl 10795
law 10838
subst 10835 10795 10834 10837 10839
= 619 193
+ 617 112
= 1 10842
refl 10833
law 10844
subst 10843 10833 127 1290 10845
refl 617
law 10847
subst 10841 127 10833 10846 10848
subst 8218 10834 10795 10840 10849
refl 5265
law 10851
subst 10832 617 10795 10850 10852
subst 10794 10797 10784 10829 10853
subst 10793 5265 10784 10854 10852
refl 10786
law 10856
subst 10792 10784 5265 10855 10857
+ 10766 10777
s 10859
+ 10768 10780
s 10861
= 10862 193
= 1 10788
* 10787 1
* 6230 1
* 5203 1
+ 10866 10867
= 10865 10868
+ 10737 5
* 10870 1
* 10737 1
+ 10872 59
= 10871 10873
all 10874
spec 80 4637 1290
spec 10875 569 10876
spec 10869 10757 10877
refl 10785
law 10879
subst 10864 10785 10859 10878 10880
refl 10860
law 10882
subst 10863 10859 10785 10881 10883
addS 10766 10777
law 10885
subst 10783 10860 10786 10884 10886
subst 10783 10786 10762 10858 10887
+ 10768 193
= 10775 10889
= 1 10780
= 10780 1
* 168 2957
* 568 10756
* 10893 10894
* 575 10748
* 1 10896
= 10897 10773
* 354 10747
= 1 10899
= 10899 1
* 354 252
* 617 4388
= 10903 627
refl 10902
law 10905
subst 10904 252 568 1290 10906
+ 10401 2619
+ 2308 10908
+ 5 10909
= 1 10903
= 10903 1
+ 5 2308
* 8843 10913
* 8187 8682
= 10915 1
+ 10913 10908
+ 8682 1
+ 17 10096
= 10918 10919
spec 7947 2308 7948
spec 10920 10908 10921
* 51 10913
* 112 10913
+ 10923 10924
* 51 8682
* 127 8682
+ 10926 10927
= 10928 1
+ 10913 10924
+ 8682 10927
= 10931 10918
= 10927 1
+ 2619 10401
+ 1 8699
= 10064 10935
spec 15 2619 1290
spec 10936 10401 10937
* 112 2308
+ 148 10939
* 127 8677
+ 146 10941
= 10942 1
+ 2619 10939
+ 8699 10941
= 10945 10064
= 10941 1
* 5 404
* 17 2683
= 10949 70
refl 10948
law 10951
subst 10950 404 8677 9090 10952
* 2619 17
* 8699 1
* 17 8549
= 10955 10956
spec 10129 112 10130
spec 10957 17 10958
* 148 17
* 146 112
= 10961 9185
refl 10960
law 10963
subst 10962 148 2619 9426 10964
= 1 10961
* 146 1
* 127 70
= 10967 10968
spec 9401 5 9402
spec 10969 17 10970
subst 10966 10960 10939 10971 10964
subst 10947 10960 10954 10965 10972
subst 10947 10954 10948 10959 10973
subst 10947 10948 10401 10953 10974
refl 10944
law 10976
subst 10946 10939 10401 10975 10977
+ 1 10941
= 10942 10979
refl 10940
law 10981
subst 10980 148 2619 9426 10982
subst 10943 10944 10934 10978 10983
* 127 25
+ 146 8549
= 10985 10986
* 420 8
+ 8551 8203
= 10988 10989
all 10990
spec 74 112 1290
spec 10991 5 10992
spec 10987 2308 10993
subst 10933 10940 10934 10984 10994
subst 10933 10934 10908 10938 10995
refl 10930
law 10997
subst 10932 10924 10908 10996 10998
+ 1 10927
= 10928 11000
= 10926 1
* 51 2308
+ 218 11003
+ 3570 9472
= 11005 1
+ 5 11003
+ 17 9472
= 11008 25
spec 56 2308 1290
refl 11007
law 11011
subst 11009 11003 2308 11010 11012
+ 1 9472
= 11005 11014
refl 11004
law 11016
subst 11015 218 5 9486 11017
subst 11006 11007 10913 11013 11018
spec 9493 2308 9499
subst 11002 11004 10913 11019 11020
refl 10925
law 11022
subst 11001 10923 10913 11021 11023
subst 10929 10930 10917 10999 11024
spec 9594 10913 9595
subst 10916 10925 10917 11025 11026
subst 10916 10917 10910 10922 11027
* 8843 252
* 8187 4388
= 11030 9592
= 4388 1
* 10625 5
* 8843 17
= 11034 1
+ 218 69
+ 3570 404
= 11037 1
+ 5 69
+ 17 404
= 11040 25
refl 11039
law 11042
subst 11041 69 2308 10302 11043
= 11037 10426
refl 11036
law 11046
subst 11045 218 5 9486 11047
subst 11038 11039 10913 11044 11048
= 9573 9576
spec 8210 17 8211
spec 11050 5 11051
subst 11035 11036 10913 11049 11052
= 4388 2632
= 354 1
spec 5742 51 5743
= 1 9044
= 9044 1
= 9049 193
add0 17
law 11060
refl 10649
law 11062
subst 11059 10648 17 11061 11063
addS 17 0
law 11065
subst 11058 10649 168 11064 11066
refl 10643
law 11068
subst 11057 10643 168 11067 11069
subst 11055 10643 10625 11056 11070
refl 252
law 11072
subst 11054 168 10625 11071 11073
subst 11032 11033 10913 11053 11074
refl 11029
law 11076
subst 11031 252 10913 11075 11077
* 1 4388
= 10903 11079
subst 11080 354 8843 9062 10906
subst 10912 11029 10914 11078 11081
subst 10912 10914 10910 11028 11082
subst 10911 10902 10910 11083 10906
+ 5 2619
* 10625 11085
+ 17 8699
* 8843 11087
= 11088 1
+ 2308 10401
+ 11085 11090
+ 8677 10500
+ 11087 11092
= 11093 1
+ 2619 11090
+ 5 11095
+ 8699 11092
+ 17 11097
= 11098 25
= 11097 1
+ 2308 10934
+ 8699 10500
+ 8677 11102
= 11103 10096
refl 11101
law 11105
subst 11104 10934 10908 10938 11106
+ 8699 10096
+ 8677 10064
= 11108 11109
+ 8814 8
+ 8814 1
+ 5 11112
= 11111 11113
all 11114
spec 34 2619 1290
spec 11115 2308 11116
spec 11110 10401 11117
subst 11100 11101 10909 11107 11118
refl 11096
law 11120
subst 11099 11095 10909 11119 11121
+ 11087 1
+ 17 10064
= 11123 11124
spec 7947 2619 7948
spec 11125 11090 11126
subst 11094 11096 10910 11122 11127
* 51 11085
* 17 11085
+ 11129 11130
* 51 11087
* 112 11087
+ 11132 11133
= 11134 1
+ 11085 11130
+ 11087 11133
= 11137 11123
= 11133 1
+ 69 10536
* 112 8699
+ 404 11141
= 11142 1
+ 2308 10536
+ 8677 11141
= 11145 10096
= 11141 1
* 2308 112
spec 10167 112 10168
* 404 127
= 11150 2630
refl 10546
law 11152
subst 11151 69 2308 10302 11153
= 1 11150
spec 10444 112 10445
subst 11155 10546 10536 11156 11153
subst 11147 10546 11148 11154 11157
subst 11147 11148 10401 11149 11158
refl 11144
law 11160
subst 11146 10536 10401 11159 11161
+ 1 11141
= 11142 11163
refl 11140
law 11165
subst 11164 69 2308 10302 11166
subst 11143 11144 11090 11162 11167
* 112 25
+ 404 309
= 11169 11170
spec 8902 5 8903
spec 11171 2619 11172
subst 11139 11140 11090 11168 11173
refl 11136
law 11175
subst 11138 11130 11090 11174 11176
+ 1 11133
= 11134 11178
= 11132 1
+ 218 10204
* 51 8699
+ 3570 11182
= 11183 1
+ 5 10204
+ 17 11182
= 11186 25
spec 56 2619 1290
refl 11185
law 11189
subst 11187 10204 2619 11188 11190
+ 1 11182
= 11183 11192
refl 11181
law 11194
subst 11193 218 5 9486 11195
subst 11184 11185 11085 11191 11196
spec 9493 2619 9499
subst 11180 11181 11085 11197 11198
refl 11131
law 11200
subst 11179 11129 11085 11199 11201
subst 11135 11136 11091 11177 11202
spec 11050 11085 11051
subst 11089 11131 11091 11203 11204
subst 11089 11091 10910 11128 11205
* 10625 2957
* 8843 10747
= 11208 9573
= 10747 1
* 8843 5
* 8187 17
= 11212 1
+ 218 148
+ 3570 146
= 11215 1
+ 5 148
+ 17 146
= 11218 25
refl 11217
law 11220
subst 11219 148 2619 9426 11221
+ 1 146
= 11215 11223
refl 11214
law 11225
subst 11224 218 5 9486 11226
subst 11216 11217 11085 11222 11227
spec 9594 5 9595
subst 11213 11214 11085 11228 11229
= 10747 2632
refl 2957
law 11232
subst 11231 354 8843 9062 11233
subst 11210 11211 11085 11230 11234
refl 11207
law 11236
subst 11209 2957 11085 11235 11237
* 1 10747
= 10899 11239
refl 10893
law 11241
subst 11240 168 10625 11071 11242
subst 10901 11207 11086 11238 11243
subst 10901 11086 10910 11206 11244
subst 10901 10910 10902 11084 11245
subst 10901 10902 4636 10907 11246
subst 10900 10893 4636 11247 11242
* 6229 1
= 11249 10773
= 1 10896
= 10896 1
* 568 354
* 11253 4636
* 575 617
* 11255 6229
* 1 6229
= 11256 11257
* 575 1
= 11259 10830
spec 66 568 1290
spec 11260 354 11261
refl 11254
law 11263
subst 11258 11253 4636 11262 11264
= 1 11256
* 11255 1
* 575 627
= 11267 11268
* 746 5
* 11270 1
* 746 59
= 11271 11272
all 11273
spec 86 568 1290
spec 11274 354 11275
spec 11269 4636 11276
subst 11266 11254 10894 11277 11264
subst 11252 11254 10714 11265 11278
refl 10894
law 11280
subst 11251 10894 10714 11279 11281
refl 10715
law 11283
subst 11250 10714 10894 11282 11284
subst 10898 4636 10893 11248 11285
* 10747 1
* 5203 11287
* 10899 11259
= 11288 11289
* 5249 59
* 746 1
* 624 11292
= 11291 11293
all 11294
* 3360 59
* 1175 70
= 11296 11297
all 11298
all 11299
spec 410 168 1290
spec 11300 568 11301
spec 11295 2957 11302
spec 11290 10756 11303
subst 10892 10895 10715 11286 11304
refl 10777
law 11306
subst 10891 10777 10715 11305 11307
refl 10771
law 11309
subst 10890 10715 10777 11308 11310
subst 10776 10779 10762 10888 11311
+ 10768 1
= 10769 11313
refl 10767
law 11315
subst 11314 10713 10716 1290 11316
subst 10770 10771 10762 11312 11317
+ 10749 1
* 6230 11319
+ 10768 10866
= 11320 11321
* 10737 8
+ 10738 10872
= 11323 11324
all 11325
spec 74 4637 1290
spec 11326 10757 11327
spec 11322 1 11328
subst 10765 10767 10762 11318 11329
mp 10763 10764 11330
intro 11331
mp 10755 10759 11332
intro 11333
mp 10746 1290 11334
intro 11335
gen 11336
mp 10719 10735 11337
intro 11338
dne 11339
mp 10712 1290 11340
intro 11341
gen 11342
mp 10604 10703 11343
intro 11344
dne 11345
mp 10601 1290 11346
intro 11347
gen 11348
mp 434 1290 11349
intro 11350
dne 11351
intro 11352
intro 11353
intro 11354
intro 11355
gen 11356
gen 11357
gen 11358
gen 11359
mp 457 10591 11360
intro 11361
* 2683 69
= 11363 1
* 112 83
* 112 69
* 127 11366
= 11367 1
* 112 2625
* 146 148
= 1 11370
spec 10969 70 10970
refl 406
law 11373
subst 11371 406 11369 11372 11374
= 11367 8549
= 11366 1
* 17 148
= 1 11378
= 11378 1
= 11378 70
refl 2625
law 11382
subst 11381 70 2632 10153 11383
subst 11380 10534 10397 10555 11384
subst 11379 2625 10397 11385 11383
* 17 64
= 10939 1
* 1 69
= 10948 59
refl 11389
law 11391
subst 11390 69 2308 10302 11392
* 2632 5
spec 10145 5 10146
* 70 5
= 10960 2632
refl 11396
law 11398
subst 11397 70 2632 10153 11399
= 1 10960
spec 10128 5 10158
subst 11401 11396 11387 11402 11399
subst 11388 11396 11394 11400 11403
subst 11388 11394 11389 11395 11404
subst 11388 11389 10397 11393 11405
= 11366 309
refl 83
law 11408
subst 11407 59 64 2635 11409
subst 11377 11387 10397 11406 11410
subst 11377 10397 2625 11386 11411
refl 11365
law 11413
subst 11376 83 2625 11412 11414
subst 11368 11369 406 11375 11415
spec 9400 59 9403
subst 11364 11365 406 11416 11417
gen 11418
gen 11419
gen 11420
gen 11421
mp 411 11362 11422
intro 11423
spec 393 1 1290
mp 300 11425 1290
* 17 10030
s 11427
= 1202 11428
imp 11429 89
all 11430
imp 11431 89
s 59
* 6 11433
= 11434 397
spec 11430 11433 1290
s 64
* 193 11437
* 1 1
* 1 11439
s 11440
= 11438 11441
subst 4897 5 193 1290 4899
* 6 5
s 11444
* 4881 11445
= 11446 1
+ 11439 11440
+ 11439 11448
+ 11439 11449
+ 1 11450
+ 1 11451
+ 1 11452
+ 51 11453
+ 51 11454
* 193 193
* 193 11456
s 11457
* 6 6
* 6 11459
s 11460
= 1 11461
= 11461 1
+ 11454 51
+ 395 396
+ 395 11465
+ 395 11466
+ 5 11467
+ 5 11468
+ 5 11469
+ 51 11470
+ 11471 51
= 11472 1
+ 11453 51
+ 51 11474
+ 11470 51
+ 51 11476
= 11477 287
= 11476 1
+ 51 11452
+ 1 11480
spec 9529 11452 9531
+ 11452 51
+ 1 11483
+ 11469 51
+ 5 11485
= 11486 8
= 11485 1
+ 51 11451
+ 1 11489
spec 9529 11451 9531
+ 11451 51
+ 1 11492
+ 11468 51
+ 5 11494
= 11495 8
= 11494 1
+ 51 11450
+ 1 11498
spec 9529 11450 9531
+ 11450 51
+ 1 11501
+ 11467 51
+ 5 11503
= 11504 8
= 11503 1
+ 51 11449
+ 11439 11507
+ 395 287
+ 395 1
+ 51 11510
= 11509 11511
+ 10030 8
+ 10030 1
+ 5 11514
= 11513 11515
all 11516
spec 34 11439 1290
spec 11517 51 11518
spec 11512 11449 11519
+ 11449 51
+ 11439 11521
+ 11466 51
+ 395 11523
= 11524 11510
= 11523 1
+ 51 11448
+ 11439 11527
spec 11512 11448 11519
+ 11448 51
+ 11439 11530
+ 11465 51
+ 395 11532
= 11533 11510
= 11532 1
+ 51 11440
+ 11439 11536
spec 11512 11440 11519
+ 11440 51
+ 11439 11539
+ 396 51
+ 395 11541
= 11542 11510
+ 396 1
+ 1 396
= 11544 11545
spec 15 11440 1290
spec 11546 51 11547
refl 11540
law 11549
subst 11543 11539 11536 11548 11550
+ 11465 1
+ 395 11544
= 11552 11553
+ 10030 5
+ 11555 1
= 11556 11513
all 11557
spec 23 11439 1290
spec 11558 11440 11559
spec 11554 51 11560
subst 11535 11540 11537 11551 11561
subst 11535 11537 11527 11538 11562
refl 11531
law 11564
subst 11534 11530 11527 11563 11565
+ 11466 1
+ 395 11552
= 11567 11568
spec 11558 11448 11559
spec 11569 51 11570
subst 11526 11531 11528 11566 11571
subst 11526 11528 11507 11529 11572
refl 11522
law 11574
subst 11525 11521 11507 11573 11575
+ 11467 1
+ 395 11567
= 11577 11578
spec 11558 11449 11559
spec 11579 51 11580
subst 11506 11522 11508 11576 11581
subst 11506 11508 11498 11520 11582
refl 11502
law 11584
subst 11505 11501 11498 11583 11585
+ 11468 1
+ 5 11577
= 11587 11588
spec 22 11450 7990
spec 11589 51 11590
subst 11497 11502 11499 11586 11591
subst 11497 11499 11489 11500 11592
refl 11493
law 11594
subst 11496 11492 11489 11593 11595
+ 11469 1
+ 5 11587
= 11597 11598
spec 22 11451 7990
spec 11599 51 11600
subst 11488 11493 11490 11596 11601
subst 11488 11490 11480 11491 11602
refl 11484
law 11604
subst 11487 11483 11480 11603 11605
+ 11470 1
+ 5 11597
= 11607 11608
spec 22 11452 7990
spec 11609 51 11610
subst 11479 11484 11481 11606 11611
subst 11479 11481 11454 11482 11612
refl 11475
law 11614
subst 11478 11474 11454 11613 11615
+ 11471 1
+ 51 11607
= 11617 11618
spec 10079 11453 10080
spec 11619 51 11620
subst 11473 11475 11455 11616 11621
s 11454
= 1 11472
+ 11454 0
s 11625
+ 11471 0
s 11627
= 11628 193
add0 11454
law 11630
refl 11626
law 11632
subst 11629 11625 11454 11631 11633
addS 11454 0
law 11635
subst 11473 11626 11623 11634 11636
refl 11464
law 11638
subst 11624 11464 11623 11637 11639
= 11461 193
= 11460 1
+ 1 11439
+ 1 11643
+ 51 11644
* 287 11645
+ 5 395
+ 5 11647
+ 51 11648
* 8206 11649
= 11650 1
+ 1 11449
+ 11645 11652
+ 5 11466
+ 11649 11654
= 11655 1
+ 11644 11652
+ 51 11657
+ 11648 11654
+ 51 11659
= 11660 287
= 11659 1
+ 11643 11652
+ 1 11663
+ 11647 11654
+ 5 11665
= 11666 8
= 11665 1
+ 11439 11652
+ 1 11669
+ 395 11654
+ 5 11671
= 11672 8
+ 395 8
+ 5 11510
= 11674 11675
spec 11517 1 11518
spec 11676 11449 11677
refl 11670
law 11679
subst 11673 11669 11451 11678 11680
+ 11647 1
= 11682 11675
spec 22 11439 7990
spec 11683 11652 11684
subst 11668 11670 11452 11681 11685
refl 11664
law 11687
subst 11667 11663 11452 11686 11688
+ 11648 1
+ 5 11682
= 11690 11691
spec 22 11643 7990
spec 11692 11652 11693
subst 11662 11664 11453 11689 11694
refl 11658
law 11696
subst 11661 11657 11453 11695 11697
+ 11649 1
+ 51 11690
= 11699 11700
spec 10079 11644 10080
spec 11701 11652 11702
subst 11656 11658 11454 11698 11703
* 51 11645
* 1 11645
+ 11705 11706
* 51 11649
* 5 11649
+ 11708 11709
= 11710 1
+ 11645 11706
+ 11649 11709
= 11713 11699
= 11709 1
* 1 11644
+ 52 11716
* 5 11648
+ 8041 11718
= 11719 1
+ 1 11716
+ 5 11718
= 11722 8
= 11718 1
* 1 11643
+ 11439 11725
* 5 11647
+ 395 11727
= 11728 11510
* 5 8
+ 395 59
= 11730 11731
spec 73 1 8095
spec 11732 11439 11733
refl 11726
law 11735
subst 11729 11725 11448 11734 11736
spec 11732 11643 11733
subst 11724 11726 11449 11737 11738
refl 11721
law 11740
subst 11723 11716 11449 11739 11741
+ 1 11718
= 11719 11743
refl 11717
law 11745
subst 11744 52 1 8103 11746
subst 11720 11721 11652 11742 11747
spec 8110 11644 8111
subst 11715 11717 11652 11748 11749
refl 11712
law 11751
subst 11714 11706 11652 11750 11752
+ 1 11709
= 11710 11754
= 11708 1
* 51 11644
+ 10201 11757
* 51 11648
+ 10201 11759
= 11760 1
+ 51 11757
+ 51 11759
= 11763 287
= 11759 1
* 51 11643
+ 55 11766
* 51 11647
+ 218 11768
= 11769 1
+ 1 11766
+ 5 11768
= 11772 8
= 11768 1
* 51 11439
+ 55 11775
* 51 395
+ 218 11777
= 11778 1
+ 1 11775
+ 5 11777
= 11781 8
spec 56 11439 1290
refl 11780
law 11784
subst 11782 11775 11439 11783 11785
+ 1 11777
= 11778 11787
refl 11776
law 11789
subst 11788 55 1 8608 11790
subst 11779 11780 11643 11786 11791
spec 9497 1 9498
spec 9496 11439 11793
subst 11774 11776 11643 11792 11794
refl 11771
law 11796
subst 11773 11766 11643 11795 11797
+ 1 11768
= 11769 11799
refl 11767
law 11801
subst 11800 55 1 8608 11802
subst 11770 11771 11644 11798 11803
spec 9496 11643 11793
subst 11765 11767 11644 11804 11805
refl 11762
law 11807
subst 11764 11757 11644 11806 11808
+ 1 11759
= 11760 11810
refl 11758
law 11812
subst 11811 10201 51 10216 11813
subst 11761 11762 11645 11809 11814
spec 10223 11644 10224
subst 11756 11758 11645 11815 11816
refl 11707
law 11818
subst 11755 11705 11645 11817 11819
subst 11711 11712 11653 11753 11820
spec 8210 1 8211
spec 8209 11645 11822
subst 11651 11707 11653 11821 11823
subst 11651 11653 11454 11704 11824
* 287 11456
* 8206 11459
= 11827 8207
= 11459 1
* 287 287
* 8206 8206
= 11831 1
+ 287 11643
spec 10078 11643 10669
* 1 287
+ 10221 11835
* 51 8206
* 5 8206
+ 11837 11838
= 11839 1
+ 287 11835
+ 8206 11838
= 11842 10077
= 11838 1
+ 52 11439
+ 8041 395
+ 1 395
= 11846 11847
refl 11845
law 11849
subst 11848 52 1 8103 11850
spec 8110 1 8111
subst 11844 11845 11643 11851 11852
refl 11841
law 11854
subst 11843 11835 11643 11853 11855
+ 1 11838
= 11839 11857
= 11837 1
+ 10201 218
= 11860 1
+ 51 55
+ 51 218
= 11863 287
refl 11862
law 11865
subst 11864 55 1 8608 11866
+ 1 218
= 11860 11868
refl 10222
law 11870
subst 11869 10201 51 10216 11871
subst 11861 11862 287 11867 11872
spec 10223 1 10224
subst 11859 10222 287 11873 11874
refl 11836
law 11876
subst 11858 10221 287 11875 11877
subst 11840 11841 11833 11856 11878
spec 8209 287 11822
subst 11832 11836 11833 11879 11880
subst 11832 11833 11645 11834 11881
* 287 193
* 8206 6
= 11884 8207
refl 11883
law 11886
subst 11885 193 287 10692 11887
* 1 6
= 11459 11889
refl 11456
law 11891
subst 11890 193 287 10692 11892
subst 11829 11883 11830 11888 11893
subst 11829 11830 11645 11882 11894
refl 11826
law 11896
subst 11828 11456 11645 11895 11897
* 1 11459
= 11460 11899
refl 11457
law 11901
subst 11900 193 287 10692 11902
subst 11642 11826 11646 11898 11903
subst 11642 11646 11454 11825 11904
refl 11458
law 11906
subst 11641 11457 11454 11905 11907
subst 11463 11623 11464 11640 11908
subst 11463 11464 11455 11622 11909
subst 11462 11458 11455 11910 11907
+ 51 287
+ 51 11643
* 11912 11913
+ 51 8206
+ 51 11647
* 11915 11916
= 11917 1
+ 1 11652
+ 51 11919
+ 11913 11920
+ 5 11654
+ 51 11922
+ 11916 11923
= 11924 1
+ 11643 11920
+ 51 11926
+ 11647 11923
+ 51 11928
= 11929 287
= 11928 1
+ 11439 11920
+ 1 11932
+ 395 11923
+ 5 11934
= 11935 8
= 11934 1
+ 11439 11919
+ 51 11938
+ 395 11922
+ 51 11940
= 11941 287
= 11940 1
spec 11676 11652 11677
subst 11943 11670 11452 11681 11944
refl 11939
law 11946
subst 11942 11938 11452 11945 11947
spec 11512 11919 11519
subst 11937 11939 11480 11948 11949
refl 11933
law 11951
subst 11936 11932 11480 11950 11952
spec 11683 11920 11684
subst 11931 11933 11481 11953 11954
subst 11931 11481 11454 11482 11955
refl 11927
law 11957
subst 11930 11926 11454 11956 11958
+ 11916 1
+ 51 11682
= 11960 11961
spec 10079 11643 10080
spec 11962 11920 11963
subst 11925 11927 11455 11959 11964
* 51 11913
* 287 11913
+ 11966 11967
* 51 11916
* 8206 11916
+ 11969 11970
= 11971 1
+ 11913 11967
+ 11916 11970
= 11974 11960
= 11970 1
+ 1 11448
+ 11913 11977
+ 5 11465
+ 11916 11979
= 11980 1
+ 11643 11977
+ 51 11982
+ 11647 11979
+ 51 11984
= 11985 287
= 11984 1
+ 11439 11977
+ 1 11988
+ 395 11979
+ 5 11990
= 11991 8
spec 11676 11448 11677
refl 11989
law 11994
subst 11992 11988 11652 11993 11995
spec 11683 11977 11684
subst 11987 11989 11919 11996 11997
refl 11983
law 11999
subst 11986 11982 11919 11998 12000
spec 11962 11977 11963
subst 11981 11983 11920 12001 12002
* 1 11913
+ 11966 12004
* 5 11916
+ 11969 12006
= 12007 1
+ 11913 12004
+ 11916 12006
= 12010 11960
= 12006 1
+ 52 11725
+ 8041 11727
= 12014 1
+ 1 11725
+ 5 11727
= 12017 8
refl 12016
law 12019
subst 12018 11725 11448 11734 12020
+ 1 11727
= 12014 12022
refl 12013
law 12024
subst 12023 52 1 8103 12025
subst 12015 12016 11977 12021 12026
spec 8110 11643 8111
subst 12012 12013 11977 12027 12028
refl 12009
law 12030
subst 12011 12004 11977 12029 12031
+ 1 12006
= 12007 12033
= 11969 1
+ 10201 11766
+ 10201 11768
= 12037 1
+ 51 11766
+ 51 11768
= 12040 287
refl 12039
law 12042
subst 12041 11766 11643 11795 12043
= 12037 11799
refl 12036
law 12046
subst 12045 10201 51 10216 12047
subst 12038 12039 11913 12044 12048
spec 10223 11643 10224
subst 12035 12036 11913 12049 12050
refl 12005
law 12052
subst 12034 11966 11913 12051 12053
subst 12008 12009 11978 12032 12054
spec 8209 11913 11822
subst 11976 12005 11978 12055 12056
subst 11976 11978 11920 12003 12057
refl 11973
law 12059
subst 11975 11967 11920 12058 12060
+ 1 11970
= 11971 12062
refl 11968
law 12064
subst 12063 11966 11913 12051 12065
subst 11972 11973 11921 12061 12066
* 11915 1
+ 55 8207
= 12068 12069
spec 8210 287 8211
spec 12070 11913 12071
subst 11918 11968 11921 12067 12072
subst 11918 11921 11455 11965 12073
* 193 1
s 12075
* 11912 12076
* 11915 11445
= 12078 12068
= 11445 1
+ 11643 51
+ 11647 51
= 12082 1
+ 51 11439
+ 1 12084
spec 9529 11439 9531
+ 11439 51
+ 1 12087
+ 395 51
+ 5 12089
= 12090 8
= 11510 11847
spec 15 11439 1290
spec 12092 51 12093
refl 12088
law 12095
subst 12091 12087 12084 12094 12096
spec 11683 51 11684
subst 12083 12088 12085 12097 12098
subst 12083 12085 11913 12086 12099
s 11643
= 1 12082
+ 11643 0
s 12103
+ 11647 0
s 12105
= 12106 193
add0 11643
law 12108
refl 12104
law 12110
subst 12107 12103 11643 12109 12111
addS 11643 0
law 12113
subst 12083 12104 12101 12112 12114
refl 12081
law 12116
subst 12102 12081 12101 12115 12117
= 11445 193
= 11444 1
* 287 1
* 8206 5
= 12122 1
+ 55 11439
+ 218 395
= 12125 11847
refl 12124
law 12127
subst 12126 55 1 8608 12128
spec 8209 1 11822
subst 12123 12124 11643 12129 12130
= 11444 64
refl 12075
law 12133
subst 12132 193 287 10692 12134
subst 12120 12121 11643 12131 12135
refl 12076
law 12137
subst 12119 12075 11643 12136 12138
subst 12080 12101 12081 12118 12139
subst 12080 12081 11913 12100 12140
refl 12077
law 12142
subst 12079 12076 11913 12141 12143
* 1 11445
= 11446 12145
s 193
= 4881 1
+ 287 51
+ 8206 51
= 12150 1
+ 51 10673
+ 51 10641
= 12153 287
refl 12152
law 12155
subst 12154 10673 287 10675 12156
spec 10078 51 10669
subst 12151 12152 11912 12157 12158
s 287
= 1 12150
+ 287 0
s 12162
+ 8206 0
s 12164
= 12165 193
add0 287
law 12167
refl 12163
law 12169
subst 12166 12162 287 12168 12170
addS 287 0
law 12172
subst 12151 12163 12160 12171 12173
refl 12149
law 12175
subst 12161 12149 12160 12174 12176
= 4881 193
refl 12147
law 12179
subst 12178 193 287 10692 12180
subst 12148 12160 12149 12177 12181
subst 12148 12149 11912 12159 12182
* 12147 12076
refl 12184
law 12185
subst 12146 12147 11912 12183 12186
subst 11447 12077 11914 12144 12187
subst 11447 11914 11455 12074 12188
subst 11447 11455 11458 11911 12189
subst 11442 193 5 11443 12190
mp 11435 11436 12191
intro 12192
mp 11432 1290 12193
intro 12194
gen 12195
mp 196 11426 12196
intro 12197
dne 12198
intro 12199
gen 12200
mp 403 11424 12201
intro 12202
spec 198 1 1290
= 0 1
imp 12205 89
imp 300 12206
spec 189 0 1290
spec 12207 1 12208
mp 300 12209 1290
subst 3215 1 0 1290 3219
mp 12205 12210 12211
intro 12212
mp 192 12204 12213
intro 12214
gen 12215
mp 394 12203 12216
intro 12217
imp 381 89
all 12219
= 6620 17
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
imp 672 12225
imp 12226 89
imp 12227 89
all 12228
imp 12229 89
* 193 5
spec 371 12231 1290
spec 12230 17 12232
imp 680 89
all 12234
imp 12235 89
spec 12234 1 1290
imp 6627 680
* 437 1
+ 12239 5
= 12240 568
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
imp 4353 12245
imp 12246 89
imp 12247 4362
all 12248
= 374 575
imp 12250 89
all 12251
imp 12252 89
imp 12253 89
imp 242 12254
imp 12255 89
= 575 244
imp 12257 89
all 12258
imp 12259 89
imp 12260 89
imp 242 12261
imp 12262 89
imp 12256 12263
all 12264
all 12265
spec 385 112 1290
spec 12266 17 12267
spec 12249 5 12268
spec 12238 1 12269
mp 381 12270 1290
mp 251 12237 12271
intro 12272
mp 12236 1290 12273
intro 12274
gen 12275
mp 12220 12233 12276
intro 12277
dne 12278
gen 12279
gen 12280
gen 12281
mp 392 12218 12282
intro 12283
mp 380 1290 6766
intro 12285
dne 12286
mp 242 1290 12287
mp 378 1290 1290
intro 12289
intro 12290
mp 380 1290 12291
intro 12292
dne 12293
spec 520 1 1290
= 1 6779
subst 12296 374 127 1290 6787
subst 2920 374 244 6788 12297
mp 245 12295 12298
intro 12299
mp 522 1290 12300
intro 12301
gen 12302
mp 377 12294 12303
intro 12304
dne 12305
mp 248 12288 12306
intro 12307
intro 12308
gen 12309
gen 12310
gen 12311
gen 12312
mp 386 12284 12313
intro 12314
= 360 168
imp 12316 89
all 12317
imp 12318 89
imp 12319 89
imp 358 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
imp 370 12325
all 12326
= 7 168
imp 12328 89
all 12329
imp 12330 89
+ 1202 5
= 12332 0
imp 12333 89
all 12334
imp 12335 89
imp 12336 89
imp 12331 12337
imp 12338 89
imp 12339 89
all 12340
imp 12341 89
ind 370
+ 58 0
= 12344 0
imp 12345 89
all 12346
imp 12347 89
imp 12348 89
imp 291 12349
imp 12350 89
spec 12340 0 1290
mp 291 1290 10606
* 193 0
+ 12354 0
= 12355 0
spec 12346 0 1290
* 6 0
+ 12358 0
= 12359 1
mul0 193
law 12361
add0 12354
law 12363
subst 12360 12354 0 12362 12364
mp 12356 12357 12365
intro 12366
mp 12348 12353 12367
intro 12368
mp 12351 12352 12369
intro 12370
mp 12342 12343 12371
+ 627 5
= 12373 354
imp 12374 89
all 12375
imp 12376 89
imp 12377 89
imp 9698 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
mp 364 1290 1290
intro 12384
intro 12385
mp 366 1290 12386
intro 12387
dne 12388
+ 3346 5
= 12390 617
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
imp 9789 12395
imp 12396 89
imp 12397 89
all 12398
imp 12399 89
= 6 354
imp 12401 89
= 4576 617
imp 12403 89
all 12404
imp 12405 89
+ 627 168
= 12407 354
imp 12408 89
all 12409
imp 12410 89
imp 12411 89
imp 12406 12412
imp 12413 89
spec 12398 6 1290
imp 10640 89
= 4581 5
imp 12417 89
all 12418
imp 12419 89
imp 12416 12420
imp 3682 12421
spec 210 6 1290
spec 12422 354 12423
mp 5948 12424 1290
mp 12402 12425 1290
mp 12406 1290 12426
+ 359 6
= 12428 168
spec 12409 1 1290
+ 624 168
= 12431 1
s 360
s 6809
= 12434 193
refl 12433
law 12436
subst 12435 360 17 1290 12437
addS 359 5
law 12439
subst 12432 12433 168 12438 12440
mp 12429 12430 12441
intro 12442
mp 12411 12427 12443
intro 12444
mp 12414 12415 12445
intro 12446
mp 12400 1290 12447
intro 12448
+ 627 0
= 12450 354
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
imp 7563 12455
imp 12456 89
spec 12398 0 1290
spec 291 112 1290
mp 7563 1290 12459
* 354 193
+ 12461 0
= 12462 168
spec 12452 193 1290
+ 7244 0
= 12465 1
+ 359 354
= 7085 1
+ 64 1
+ 64 168
= 12469 12470
= 1 617
= 1 168
refl 6
law 12474
subst 12473 6 354 1290 12475
refl 354
law 12477
subst 12472 354 6 12476 12478
+ 58 6
refl 12480
law 12481
subst 12471 6 354 12479 12482
subst 12468 12428 168 12441 12483
mulS 354 1
law 12485
add0 12461
law 12487
subst 12466 12461 12467 12486 12488
subst 12466 12467 168 12484 12489
mp 12463 12464 12490
intro 12491
mp 12454 12460 12492
intro 12493
mp 12457 12458 12494
intro 12495
mp 12400 1290 12496
intro 12497
mp 12402 12449 12498
intro 12499
dne 12500
mp 12400 1290 12501
intro 12502
gen 12503
mp 363 12389 12504
intro 12505
dne 12506
intro 12507
mp 366 1290 6975
intro 12509
dne 12510
mp 358 12508 12511
mp 12383 1290 12512
intro 12513
gen 12514
mp 369 1290 12515
intro 12516
dne 12517
intro 12518
gen 12519
mp 12327 12372 12520
gen 12521
mp 372 12315 12522
intro 12523
= 8 354
imp 12525 89
all 12526
imp 12527 89
imp 12528 339
imp 300 12529
all 12530
imp 12531 343
imp 12532 89
imp 12533 89
imp 300 12534
imp 12535 89
imp 12536 89
all 12537
imp 12538 89
imp 351 12539
all 12540
= 8 0
imp 12542 89
all 12543
imp 12544 89
imp 12545 339
imp 300 12546
all 12547
imp 12548 200
imp 12549 89
imp 12550 89
imp 300 12551
imp 12552 89
imp 12553 89
all 12554
imp 12555 89
ind 351
= 59 168
imp 12558 89
all 12559
imp 12560 89
imp 12545 12561
imp 300 12562
all 12563
imp 102 89
imp 12564 12565
imp 12566 89
imp 12567 89
imp 291 12568
imp 12569 89
spec 12554 193 1290
= 287 0
imp 12572 89
all 12573
imp 12574 89
spec 181 0 1290
imp 108 300
imp 296 12577
all 12578
spec 125 51 1290
spec 12579 1 12580
spec 12578 0 12581
mp 300 12582 1290
mp 12545 12583 1290
mp 12575 12576 12584
intro 12585
dne 12586
intro 12587
intro 12588
gen 12589
mp 12564 1290 12590
mp 102 12591 6602
intro 12592
mp 12567 12353 12593
intro 12594
mp 12570 12571 12595
intro 12596
mp 12556 12557 12597
= 8 617
imp 12599 89
all 12600
imp 12601 89
imp 12602 339
imp 300 12603
all 12604
imp 691 89
imp 12605 12606
imp 12607 89
imp 12608 89
imp 300 12609
imp 12610 89
imp 12611 89
all 12612
imp 12613 89
* 5 168
= 287 12615
imp 12616 89
all 12617
imp 12618 89
* 17 354
= 59 12620
imp 12621 89
all 12622
imp 12623 89
imp 12528 12624
imp 300 12625
all 12626
= 113 12615
imp 12628 89
all 12629
imp 12630 89
imp 12631 89
imp 12627 12632
imp 12633 89
imp 12634 89
imp 12619 12635
imp 12636 89
spec 12612 11889 1290
= 287 168
imp 12639 89
all 12640
imp 12641 89
spec 307 1 1290
spec 306 6 12643
mp 300 12644 1290
spec 291 5 1290
mp 12642 12645 12646
mp 12619 1290 12647
imp 12473 89
= 70 112
imp 12650 89
all 12651
imp 12652 89
= 70 148
imp 12654 89
all 12655
imp 12656 89
imp 12653 12657
spec 320 1 1290
spec 319 5 12659
spec 12658 168 12660
imp 419 472
imp 300 12662
spec 12663 1 1290
mp 300 12664 1290
spec 322 17 9912
spec 209 168 7341
mp 12528 12667 1290
mp 12649 12668 1290
mp 358 12666 12669
mp 335 12665 12670
mp 339 12661 12671
mp 12624 1290 12672
intro 12673
= 64 12615
spec 12622 5 1290
= 2632 12620
subst 3215 1 168 1290 3219
* 1 354
= 359 12679
spec 66 168 1290
spec 12680 5 12681
subst 12677 168 1 12678 12682
mp 12675 12676 12683
intro 12684
mp 12624 1290 12685
intro 12686
mp 12649 12674 12687
intro 12688
dne 12689
intro 12690
intro 12691
gen 12692
mp 12627 1290 12693
= 8 12615
imp 12695 89
all 12696
imp 12697 89
spec 5734 1 5735
spec 7504 11889 12699
mp 121 12700 1290
spec 330 1 1290
spec 329 6 12702
mp 12642 12703 12646
mp 12698 12701 12704
mp 12631 12694 12705
intro 12706
mp 12634 12648 12707
intro 12708
mp 12637 12638 12709
intro 12710
intro 12711
mp 121 1290 1290
intro 12713
intro 12714
mp 344 1290 12715
intro 12716
dne 12717
mp 121 12712 12718
intro 12719
mp 342 1290 1290
intro 12721
intro 12722
mp 344 1290 12723
intro 12724
dne 12725
mp 342 12720 12726
intro 12727
mp 345 1290 1290
intro 12729
intro 12730
mp 347 1290 12731
intro 12732
dne 12733
mp 345 12728 12734
intro 12735
mp 347 1290 5905
intro 12737
dne 12738
mp 300 12736 12739
intro 12740
mp 348 12741 1290
mp 12614 1290 12742
intro 12743
gen 12744
mp 350 1290 12745
intro 12746
dne 12747
intro 12748
gen 12749
mp 12541 12598 12750
gen 12751
mp 353 12524 12752
intro 12753
+ 8044 1
= 12755 69
imp 12756 89
all 12757
imp 12758 89
= 25 8044
imp 12760 89
all 12761
imp 12762 89
= 113 8888
imp 12764 89
all 12765
imp 12766 89
+ 8888 1
= 12768 5
imp 12769 89
all 12770
imp 12771 89
imp 12772 121
imp 12767 12773
spec 7505 8041 7506
spec 12774 59 12775
= 5 8041
spec 7348 8041 7349
= 1 8044
refl 8041
law 12780
subst 12779 8041 5 8067 12781
mp 12777 12778 12782
mp 12763 12776 12783
= 12768 148
imp 12785 89
all 12786
imp 12787 89
imp 300 12788
imp 9720 12789
= 147 8899
imp 12791 89
all 12792
imp 12793 89
imp 108 12794
imp 7555 12795
all 12796
= 1501 112
imp 12798 89
all 12799
imp 12800 89
* 420 17
+ 12802 1
= 12803 148
imp 12804 89
all 12805
imp 12806 89
imp 108 12807
imp 12801 12808
all 12809
all 12810
spec 157 5 1290
spec 12811 5 12812
spec 12797 51 12813
spec 12790 1 12814
mp 5940 12815 5942
mp 300 12816 1290
mp 12759 12784 12817
intro 12818
gen 12819
gen 12820
mp 331 12754 12821
intro 12822
+ 10643 1
= 12824 10641
imp 12825 89
all 12826
imp 12827 89
= 8766 18
imp 12829 89
all 12830
imp 12831 89
imp 12832 7502
all 12833
spec 166 5 1290
spec 12834 1 12835
spec 164 51 12836
= 169 10641
imp 12838 89
all 12839
imp 12840 89
= 12824 168
imp 12842 89
all 12843
imp 12844 89
+ 9044 1
= 12846 354
imp 12847 89
all 12848
imp 12849 89
= 12846 5
imp 12851 89
all 12852
imp 12853 89
imp 3682 12854
imp 12850 12855
+ 8219 1
= 12857 17
imp 12858 89
all 12859
imp 12860 89
= 12857 5
imp 12862 89
all 12863
imp 12864 89
imp 108 12865
imp 12861 12866
all 12867
spec 125 10641 1290
spec 12868 6 12869
spec 12856 10673 12870
= 10641 6
imp 10645 12854
spec 110 10641 1290
spec 12873 6 12874
subst 12473 6 8206 10662 12475
subst 10645 8206 6 12876 10642
mp 12872 12875 12877
mp 12845 12871 12878
= 7 10641
imp 12880 89
all 12881
imp 12882 89
= 721 168
imp 12884 89
all 12885
imp 12886 89
imp 186 3682
imp 12887 12888
spec 3695 193 3696
spec 12889 10673 12890
mp 173 12891 1290
= 193 10673
imp 10672 186
spec 110 193 1290
spec 12894 10673 12895
subst 10676 10673 287 10675 10690
subst 10672 287 10673 12897 10692
mp 12893 12896 12898
mp 12883 12892 12899
mp 12841 12879 12900
mp 12828 12837 12901
intro 12902
gen 12903
gen 12904
mp 324 12823 12905
intro 12906
= 8549 404
imp 12908 89
all 12909
imp 12910 89
* 112 64
= 12912 69
spec 12909 64 1290
* 127 2308
= 12915 1
* 309 5
* 8899 17
= 12918 2632
refl 12917
law 12920
subst 12919 309 17 1290 12921
= 1 12918
spec 9401 1 9402
spec 8934 5 12924
subst 12923 12917 12912 12925 12921
subst 12916 12917 69 12922 12926
mp 12913 12914 12927
intro 12928
mp 12911 1290 12929
intro 12930
gen 12931
mp 312 1290 12932
intro 12933
dne 12934
intro 12935
gen 12936
gen 12937
gen 12938
mp 321 12907 12939
intro 12940
+ 10201 1
= 12942 69
imp 12943 89
all 12944
imp 12945 89
= 287 10201
imp 12947 89
all 12948
imp 12949 89
= 12942 5
imp 12951 89
all 12952
imp 12953 89
imp 12954 300
imp 12950 12955
spec 12579 10201 12580
spec 12956 59 12957
= 51 10201
= 51 1
imp 12960 300
spec 110 51 1290
spec 12961 10201 12962
= 1 10201
refl 10201
law 12965
subst 12964 10201 51 10216 12966
mp 12959 12963 12967
mp 12950 12958 12968
= 12942 148
imp 12970 89
all 12971
imp 12972 89
imp 300 12973
imp 549 12974
= 7574 8899
imp 12976 89
all 12977
imp 12978 89
imp 108 12979
imp 415 12980
all 12981
spec 7589 5 7590
spec 12982 51 12983
spec 12975 1 12984
mp 296 12985 1290
mp 300 12986 1290
mp 12946 12969 12987
intro 12988
intro 12989
gen 12990
gen 12991
mp 308 12941 12992
intro 12993
imp 97 291
spec 175 0 1290
spec 12995 1 12996
mp 97 12997 9680
gen 12998
mp 292 12994 12999
intro 13000
= 51 225
imp 13002 89
all 13003
imp 13004 89
imp 13005 89
imp 223 13006
imp 13007 89
= 51 244
imp 13009 89
all 13010
imp 13011 89
imp 13012 89
imp 242 13013
imp 13014 89
= 51 263
imp 13016 89
all 13017
imp 13018 89
imp 13019 89
imp 261 13020
imp 13021 89
imp 13015 13022
imp 236 13023
all 13024
all 13025
imp 13008 89
imp 13026 13027
imp 13028 89
imp 13029 89
imp 13008 13030
imp 13031 89
imp 13032 89
all 13033
imp 13034 89
spec 284 51 1290
s 10201
= 217 13037
imp 13038 89
all 13039
imp 13040 89
* 1 13037
+ 13042 51
= 51 13043
imp 13044 89
all 13045
imp 13046 89
imp 13047 89
imp 13041 13048
imp 13049 89
* 168 51
s 13051
= 7 13052
imp 13053 89
all 13054
imp 13055 89
* 1 13052
+ 13057 5
= 51 13058
imp 13059 89
all 13060
imp 13061 89
imp 13062 89
imp 13056 13063
imp 13064 89
* 255 51
s 13066
= 254 13067
imp 13068 89
all 13069
imp 13070 89
* 1 13067
+ 13072 252
= 51 13073
imp 13074 89
all 13075
imp 13076 89
imp 13077 89
imp 13071 13078
imp 13079 89
imp 13065 13080
imp 236 13081
all 13082
all 13083
imp 13050 89
imp 13084 13085
imp 13086 89
imp 13087 89
imp 13050 13088
imp 13089 89
spec 13033 51 1290
+ 216 0
= 13092 13037
spec 13039 0 1290
= 13092 1
+ 51 51
= 1 13037
= 13037 1
= 1 13096
= 13096 1
+ 51 0
s 13101
= 13102 193
add0 51
law 13104
refl 13102
law 13106
subst 13103 13101 51 13105 13107
addS 51 0
law 13109
subst 13100 13102 216 13108 13110
refl 13096
law 13112
subst 13099 13096 216 13111 13113
= 13037 193
refl 13037
law 13116
subst 13115 10201 51 10216 13117
subst 13098 216 13096 13114 13118
subst 13097 13037 13096 13119 13117
+ 13096 0
add0 13096
law 13122
= 13092 10678
refl 13092
law 13125
subst 13124 216 13096 13114 13126
subst 13095 13121 13096 13123 13127
subst 13095 13096 13037 13120 13128
mp 13093 13094 13129
intro 13130
mp 13041 1290 13131
* 0 13037
+ 13133 51
= 51 13134
spec 13045 0 1290
= 1 13134
= 13134 1
+ 0 51
spec 3 51 1290
= 13134 10673
= 13133 1
* 0 13096
spec 49 13096 1290
= 13133 48
refl 13133
law 13146
subst 13145 13037 13096 13119 13147
subst 13142 13143 0 13144 13148
refl 13134
law 13150
subst 13141 13133 0 13149 13151
subst 13138 13139 51 13140 13152
subst 13137 13134 51 13153 13151
mp 13135 13136 13154
intro 13155
mp 13047 13132 13156
intro 13157
mp 13050 1290 13158
mp 13084 1290 6004
mp 13050 13160 13158
intro 13161
mp 13087 13159 13162
intro 13163
mp 13090 13091 13164
intro 13165
mp 13035 13036 13166
intro 13167
mp 286 13001 13168
intro 13169
spec 3695 1 3696
spec 9674 5 13171
spec 4862 1 4863
mp 108 13173 1290
mp 187 13174 1290
mp 186 13172 13175
mp 204 13176 1290
mp 5985 5986 13177
intro 13178
dne 13179
intro 13180
intro 13181
gen 13182
gen 13183
mp 215 13170 13184
intro 13185
mp 192 12204 1290
= 618 112
imp 13188 89
all 13189
imp 13190 89
spec 13189 1 1290
+ 617 5
= 13193 1
= 1 133
refl 135
law 13196
subst 13195 135 17 1290 13197
subst 3362 17 135 13198 3370
= 13193 128
+ 51 5741
+ 112 193
+ 127 6
= 1 13203
= 13203 1
+ 112 287
+ 127 8206
= 13207 1
+ 51 113
+ 51 5545
= 13210 287
spec 8444 1 8445
refl 13209
law 13213
subst 13211 113 5741 13212 13214
+ 127 287
+ 51 128
= 13216 13217
spec 8456 51 8457
spec 13218 1 13219
subst 13208 13209 13201 13215 13220
= 13203 128
refl 13202
law 13223
subst 13222 193 287 10692 13224
subst 13205 13206 13201 13221 13225
subst 13204 13202 13201 13226 13224
+ 8843 1
+ 8187 5
= 13229 1
+ 8187 1
= 13231 13217
spec 10079 112 10080
spec 13232 1 13233
subst 13230 13209 13201 13215 13234
= 13193 13
refl 721
law 13237
subst 13236 354 8843 9062 13238
subst 13194 13228 13201 13235 13239
subst 13194 13201 13202 13227 13240
subst 13200 193 5 11443 13241
subst 13194 135 17 13199 13242
mp 9669 13192 13243
intro 13244
mp 13191 1290 13245
intro 13246
gen 13247
mp 196 13187 13248
intro 13249
dne 13250
mp 9672 1290 13251
intro 13252
= 112 113
= 1 9048
refl 10648
law 13256
subst 13255 10648 17 11061 13257
subst 13254 0 1 12211 13258
subst 3979 25 5 1290 13259
mp 37 1290 13260
intro 13261
dne 13262
mp 9672 1290 13263
intro 13264
mp 192 13253 13265
intro 13266
dne 13267
mp 9672 1290 13268
intro 13269
gen 13270
mp 107 1290 13271
intro 13272
dne 13273
intro 13274
intro 13275
gen 13276
gen 13277
mp 211 13186 13278
intro 13279
imp 186 89
= 8 168
imp 13282 89
all 13283
imp 13284 89
imp 13281 13285
all 13286
imp 206 13287
all 13288
imp 97 89
imp 13290 12545
all 13291
ind 206
mp 97 1290 9680
intro 13294
dne 13295
intro 13296
gen 13297
mp 13292 13293 13298
= 25 354
imp 13300 89
all 13301
imp 13302 89
spec 175 1 1290
spec 174 17 13304
imp 12606 419
spec 13306 1 1290
= 618 6
imp 13308 89
all 13309
imp 13310 89
imp 691 13311
spec 175 17 1290
spec 13312 1 13313
mp 121 13314 1290
subst 3692 193 5 11443 13315
mp 9672 1290 13316
intro 13317
mp 343 13307 13318
mp 335 13305 13319
subst 12602 193 5 11443 13320
mp 13303 1290 13321
intro 13322
gen 13323
mp 196 13187 13324
intro 13325
dne 13326
mp 13285 1290 13327
intro 13328
spec 97 6 1290
subst 12528 0 1 12211 13330
mp 13285 1290 13331
intro 13332
mp 192 13329 13333
intro 13334
dne 13335
intro 13336
gen 13337
intro 13338
gen 13339
mp 13289 13299 13340
mp 207 13280 13341
intro 13342
= 193 0
imp 13344 89
= 6 193
imp 13346 89
all 13347
imp 13348 89
imp 13345 13349
imp 198 13350
all 13351
= 0 0
imp 13353 89
= 0 193
imp 13355 89
all 13356
imp 13357 89
imp 13354 13358
ind 198
refl 0
law 13361
mp 13353 1290 13362
intro 13363
dne 13364
intro 13365
mp 13359 13360 13366
= 193 193
spec 13347 1 1290
refl 193
law 13370
mp 13368 13369 13371
intro 13372
intro 13373
intro 13374
gen 13375
mp 13352 13367 13376
mp 199 13343 13377
intro 13378
mp 186 13172 1290
spec 110 1 1290
spec 109 5 13381
subst 4897 5 1 1290 4899
mp 3215 13382 13383
mp 204 13380 13384
mp 5985 5986 13385
intro 13386
intro 13387
gen 13388
gen 13389
mp 190 13379 13390
intro 13391
nz 1
law 13393
+ 5 193
= 13395 10646
+ 1 6
= 13397 10678
= 6 0
imp 13398 13399
+ 1 168
= 13401 13
= 168 5
imp 13402 13403
all 13404
spec 46 193 1290
spec 13405 0 13406
spec 13400 5 13407
+ 17 6
= 13409 1
= 1 10648
refl 10646
law 13412
subst 13411 10646 5 10652 13413
subst 10624 5 10646 13414 1290
+ 17 8206
= 13416 1
+ 17 287
= 13418 10634
spec 8297 51 8298
spec 13419 1 13420
subst 13417 9528 10621 10632 13421
= 13409 25
refl 13395
law 13424
subst 13423 193 287 10692 13425
subst 13410 9527 10621 13422 13426
subst 13410 10621 7 10667 13427
subst 13410 7 10646 13415 13428
mp 13396 13408 13429
mp 13344 13394 13430
mp 89 1290 13431
intro 13432
gen 13433
mp 179 1290 13434
intro 13435
dne 13436
intro 13437
gen 13438
mp 182 13392 13439
intro 13440
spec 12885 1 1290
+ 354 5
= 13443 193
= 1 135
refl 25
law 13446
subst 13445 25 5 1290 13447
subst 4897 5 25 13448 4899
= 13443 1
+ 51 42
s 25
s 135
= 1 13453
= 13453 1
+ 42 51
+ 5 112
+ 13457 51
= 13458 1
+ 1 10625
spec 9529 17 9531
+ 1 10643
+ 5 9044
= 13463 8
refl 13462
law 13465
subst 13464 10643 10625 11056 13466
+ 13457 1
= 13468 8295
spec 22 17 7990
spec 13469 51 13470
subst 13459 13462 13460 13467 13471
subst 13459 13460 13451 13461 13472
s 42
= 1 13458
+ 42 0
s 13476
+ 13457 0
s 13478
= 13479 193
add0 42
law 13481
refl 13477
law 13483
subst 13480 13476 42 13482 13484
addS 42 0
law 13486
subst 13459 13477 13474 13485 13487
refl 13456
law 13489
subst 13475 13456 13474 13488 13490
= 13453 193
spec 5742 1 5743
refl 13452
law 13494
subst 13492 25 42 13493 13495
subst 13455 13474 13456 13491 13496
subst 13455 13456 13451 13473 13497
subst 13454 13452 13451 13498 13495
+ 8843 5
= 13500 1
+ 51 135
= 13502 287
refl 10634
law 13504
subst 13503 25 42 13493 13505
= 13228 13209
spec 10079 17 10080
spec 13507 1 13508
subst 13501 10634 13451 13506 13509
= 13443 13
refl 169
law 13512
subst 13511 168 10625 11071 13513
subst 13450 10633 13451 13510 13514
subst 13450 13451 13452 13499 13515
subst 13444 25 5 13449 13516
mp 170 13442 13517
intro 13518
mp 12887 1290 13519
intro 13520
gen 13521
mp 107 1290 13522
intro 13523
dne 13524
intro 13525
gen 13526
gen 13527
mp 176 13441 13528
intro 13529
spec 130 1 1290
+ 113 5
= 13532 18
= 8766 113
= 5545 112
imp 13534 13535
= 5419 8
= 5418 5
imp 13537 13538
all 13539
spec 40 113 1290
spec 13540 17 13541
spec 13536 5 13542
+ 5545 17
= 13544 1
+ 1 13457
+ 133 5
= 1 13547
= 13547 1
+ 17 127
+ 13550 5
= 13551 1
+ 5 5741
spec 32 112 8313
+ 17 5545
= 13555 25
refl 8295
law 13557
subst 13556 113 5741 13212 13558
+ 13550 1
+ 17 128
= 13560 13561
spec 7947 112 7948
spec 13562 1 13563
subst 13552 8295 13553 13559 13564
subst 13552 13553 13546 13554 13565
= 13547 13
spec 8444 5 8445
refl 159
law 13569
subst 13567 135 13457 13568 13570
subst 13549 13468 13546 13566 13571
subst 13548 159 13546 13572 13570
+ 5741 5
+ 5 127
+ 13575 17
= 13576 1
+ 1 135
+ 5 133
= 13579 8
refl 13578
law 13581
subst 13580 135 13457 13568 13582
+ 13575 1
= 13584 8465
spec 22 112 7990
spec 13585 5 13586
subst 13577 13578 13546 13583 13587
= 13544 42
refl 13532
law 13590
subst 13589 113 5741 13212 13591
subst 13545 13574 13546 13588 13592
subst 13545 13546 159 13573 13593
subst 13545 159 18 1290 13594
mp 13533 13543 13595
mp 114 13531 13596
intro 13597
mp 132 1290 13598
intro 13599
gen 13600
mp 162 1290 13601
intro 13602
dne 13603
intro 13604
gen 13605
gen 13606
gen 13607
mp 167 13530 13608
intro 13609
* 420 112
+ 13611 1
= 13612 146
imp 13613 89
all 13614
imp 13615 89
* 568 127
+ 13617 1
= 13618 13611
imp 13619 89
all 13620
imp 13621 89
+ 2619 8549
+ 13611 13623
= 13624 146
spec 13620 13623 1290
+ 8699 64
+ 13617 13627
= 13628 9185
= 1 7835
refl 531
law 13631
subst 13630 531 127 1290 13632
subst 2871 127 531 13633 3011
* 7835 5
+ 8699 13635
+ 13617 13636
* 7835 1
= 13637 13638
= 1 5545
refl 113
law 13641
subst 13640 113 17 1290 13642
subst 3362 17 113 13643 3370
= 13637 1
+ 2619 8814
+ 2803 13646
+ 64 13647
* 531 113
* 7835 5545
= 1 13650
= 13650 1
+ 5 420
* 13653 5741
+ 17 568
* 13655 13575
= 13656 1
+ 64 2619
+ 2803 8814
+ 13658 13659
+ 2308 8699
* 127 568
+ 7890 13662
+ 13661 13663
= 13664 1
+ 2619 13659
+ 64 13666
+ 8699 13663
+ 2308 13668
= 13669 8717
+ 8699 7917
+ 7890 10064
= 13671 13672
spec 11115 2803 11116
spec 13673 8814 13674
refl 13667
law 13676
subst 13670 13666 13647 13675 13677
+ 13661 1
+ 2308 10064
= 13679 13680
spec 8834 2619 8835
spec 13681 13659 13682
subst 13665 13667 13648 13678 13683
* 5 5741
* 420 5741
+ 13685 13686
* 17 13575
* 568 13575
+ 13688 13689
= 13690 1
+ 13658 13686
+ 13661 13689
= 13693 13679
= 13689 1
+ 8203 13611
+ 8524 13617
= 13697 1
+ 2803 13611
+ 7890 13617
= 13700 7917
spec 8531 112 8532
refl 13699
law 13703
subst 13701 13611 8814 13702 13704
+ 1 13617
= 13697 13706
refl 13696
law 13708
subst 13707 8203 2803 8533 13709
subst 13698 13699 13659 13705 13710
* 568 8
+ 8524 8530
= 13712 13713
* 575 8
* 575 5
+ 13716 11259
= 13715 13717
all 13718
spec 74 420 1290
spec 13719 1 13720
spec 13714 112 13721
subst 13695 13696 13659 13711 13722
refl 13692
law 13724
subst 13694 13686 13659 13723 13725
+ 1 13689
= 13690 13727
= 13688 1
+ 59 2619
+ 69 8699
= 13731 10935
refl 13730
law 13733
subst 13732 59 64 2635 13734
spec 8058 1 8059
spec 72 112 13736
subst 13729 13730 13658 13735 13737
refl 13687
law 13739
subst 13728 13685 13658 13738 13740
subst 13691 13692 13660 13726 13741
* 13655 1
+ 70 8530
= 13743 13744
* 135 1
+ 309 59
= 13746 13747
all 13748
spec 80 5 1290
spec 13749 420 13750
spec 13745 5741 13751
subst 13657 13687 13660 13742 13752
subst 13657 13660 13648 13684 13753
* 13653 113
* 13655 5545
= 13756 13743
refl 13755
law 13758
subst 13757 113 5741 13212 13759
* 1 5545
= 13650 13761
spec 2297 5 2298
refl 13649
law 13764
subst 13762 531 13653 13763 13765
subst 13652 13755 13654 13760 13766
subst 13652 13654 13648 13754 13767
subst 13651 13649 13648 13768 13765
+ 2803 2619
+ 64 13770
+ 8814 13771
+ 7890 8699
+ 2308 13773
+ 13662 13774
= 13775 1
+ 8814 13770
+ 64 13777
+ 13662 13773
+ 2308 13779
= 13780 8717
= 13779 1
+ 8814 2619
+ 2803 13783
+ 13662 8699
+ 7890 13785
= 13786 7917
+ 13662 1
+ 1 13662
= 13788 13789
spec 15 8814 1290
spec 13790 2619 13791
refl 13784
law 13793
subst 13787 13783 13646 13792 13794
+ 13662 7917
+ 7890 13788
= 13796 13797
* 420 575
+ 13799 8
+ 13799 1
+ 5 13801
= 13800 13802
all 13803
spec 34 8814 1290
spec 13804 2803 13805
spec 13798 2619 13806
subst 13782 13784 13647 13795 13807
refl 13778
law 13809
subst 13781 13777 13647 13808 13810
+ 13662 8717
+ 2308 13788
= 13812 13813
spec 13804 64 13805
spec 13814 13770 13815
subst 13776 13778 13648 13811 13816
* 531 1
+ 2619 13818
+ 8814 13819
+ 13662 13636
= 13821 13788
= 13636 1
+ 64 2803
+ 2619 13824
+ 2308 7890
+ 8699 13826
= 13827 1
+ 2619 2803
+ 64 13829
+ 8699 7890
+ 2308 13831
= 13832 8717
spec 10936 2803 10937
refl 13830
law 13835
subst 13833 13829 13770 13834 13836
+ 8699 8717
= 13838 13680
spec 11115 64 11116
spec 13839 2803 13840
subst 13828 13830 13771 13837 13841
= 13636 10064
= 13635 1
* 13653 1
* 13655 5
= 13846 1
+ 59 8203
+ 69 8524
= 13849 1
+ 64 8203
+ 2308 8524
= 13852 8717
refl 13851
law 13854
subst 13853 8203 2803 8533 13855
= 13849 8537
refl 13848
law 13858
subst 13857 59 64 2635 13859
subst 13850 13851 13824 13856 13860
spec 13745 1 13751
subst 13847 13848 13824 13861 13862
= 13635 64
refl 13818
law 13865
subst 13864 531 13653 13763 13866
subst 13844 13845 13824 13863 13867
refl 13819
law 13869
subst 13843 13818 13824 13868 13870
subst 13823 13825 13771 13842 13871
refl 13820
law 13873
subst 13822 13819 13771 13872 13874
+ 1 13636
= 13637 13876
+ 13611 13819
refl 13878
law 13879
subst 13877 13611 8814 13702 13880
subst 13645 13820 13772 13875 13881
subst 13645 13772 13648 13817 13882
subst 13645 13648 13649 13769 13883
subst 13639 113 17 13644 13884
subst 13629 531 127 13634 13885
mp 13625 13626 13886
intro 13887
mp 13622 1290 13888
intro 13889
gen 13890
mp 116 1290 13891
intro 13892
dne 13893
mp 13616 1290 13894
intro 13895
gen 13896
mp 131 1290 13897
intro 13898
dne 13899
intro 13900
intro 13901
gen 13902
gen 13903
gen 13904
gen 13905
mp 158 13610 13906
intro 13907
+ 875 1
= 13909 133
imp 13910 89
all 13911
imp 13912 89
+ 4166 1
= 13914 875
imp 13915 89
all 13916
imp 13917 89
+ 875 8
= 13919 133
spec 13916 8 1290
+ 4166 18
= 13922 5741
+ 7835 1
= 13922 13924
= 13922 1
+ 112 420
+ 5 13927
+ 1 13928
+ 531 113
+ 7835 5545
= 1 13931
= 13931 1
+ 13653 5741
+ 13655 13575
= 13935 1
+ 1 13927
+ 5 13937
spec 32 13927 8313
+ 420 5741
+ 5 13940
+ 568 13575
+ 17 13942
= 13943 25
= 13942 1
+ 1 875
+ 5 4166
= 13947 8
spec 2297 112 2298
refl 13946
law 13950
subst 13948 875 13927 13949 13951
+ 568 8
+ 5 994
= 13953 13954
+ 575 8
+ 5 1748
= 13956 13957
all 13958
spec 34 420 1290
spec 13959 1 13960
spec 13955 112 13961
subst 13945 13946 13937 13952 13962
refl 13941
law 13964
subst 13944 13940 13937 13963 13965
+ 13655 1
+ 17 994
= 13967 13968
spec 7947 420 7948
spec 13969 5741 13970
subst 13936 13941 13938 13966 13971
subst 13936 13938 13929 13939 13972
+ 13653 113
+ 13655 5545
= 13975 13967
refl 13974
law 13977
subst 13976 113 5741 13212 13978
+ 1 5545
= 13931 13980
refl 13930
law 13982
subst 13981 531 13653 13763 13983
subst 13933 13974 13934 13979 13984
subst 13933 13934 13929 13973 13985
subst 13932 13930 13929 13986 13983
+ 13927 13
+ 127 568
+ 13989 7999
= 13990 1
+ 1 13653
+ 112 13992
+ 5 13655
+ 127 13994
= 13995 1
+ 112 13653
+ 1 13997
+ 127 13655
+ 5 13999
= 14000 8
+ 127 25
= 14002 13561
spec 8456 5 8457
spec 14003 420 14004
refl 13998
law 14006
subst 14001 13997 13928 14005 14007
spec 8466 13653 8467
subst 13996 13998 13929 14008 14009
+ 420 13
+ 112 14011
+ 568 7999
+ 127 14013
= 14014 128
= 14013 1
+ 1 531
+ 5 7835
= 14018 8
refl 14017
law 14020
subst 14019 531 13653 13763 14021
spec 13955 5 13961
subst 14016 14017 13992 14022 14023
refl 14012
law 14025
subst 14015 14011 13992 14024 14026
+ 13989 1
+ 127 994
= 14028 14029
+ 531 1
= 14031 8453
all 14032
spec 23 112 1290
spec 14033 420 14034
spec 14030 13 14035
subst 13991 14012 13993 14027 14036
subst 13991 13993 13929 14010 14037
+ 13927 8
+ 13989 18
= 14040 14028
refl 14039
law 14042
subst 14041 8 13 8255 14043
+ 1 18
= 13922 14045
refl 13919
law 14047
subst 14046 875 13927 13949 14048
subst 13926 14039 13988 14044 14049
subst 13926 13988 13929 14038 14050
subst 13926 13929 13930 13987 14051
subst 13925 113 17 13644 14052
subst 13923 531 127 13634 14053
mp 13920 13921 14054
intro 14055
mp 13918 1290 14056
intro 14057
gen 14058
mp 116 1290 14059
intro 14060
dne 14061
mp 13913 1290 14062
intro 14063
gen 14064
mp 131 1290 14065
intro 14066
dne 14067
intro 14068
intro 14069
gen 14070
gen 14071
gen 14072
gen 14073
mp 145 13908 14074
intro 14075
= 8464 17
spec 12799 8 1290
+ 420 18
= 14079 1
= 14079 13
= 1 5418
subst 14082 5545 112 1290 5552
refl 112
law 14084
subst 9867 112 5545 14083 14085
+ 1 13575
+ 5418 5
= 1 14088
= 14088 1
+ 5738 5
= 14091 1
+ 5 2986
spec 32 127 8313
+ 17 531
= 14095 25
spec 8220 1 8221
refl 8465
law 14098
subst 14096 128 2986 14097 14099
+ 5738 1
+ 17 1501
= 14101 14102
spec 7947 127 7948
spec 14103 1 14104
subst 14092 8465 14093 14100 14105
subst 14092 14093 14087 14094 14106
= 14088 13
spec 8220 5 8221
refl 8766
law 14110
subst 14108 5545 13575 14109 14111
subst 14090 13584 14087 14107 14112
subst 14089 8766 14087 14113 14111
+ 127 13
+ 420 7999
= 14116 1
+ 5 5418
= 14118 8
refl 13980
law 14120
subst 14119 5545 13575 14109 14121
all 13955
spec 34 127 1290
spec 14123 1 14124
spec 8455 5 14125
subst 14117 13980 14087 14122 14126
= 14079 1501
refl 8464
law 14129
subst 14128 8 13 8255 14130
subst 14080 14115 14087 14127 14131
subst 14080 14087 8766 14114 14132
subst 14081 5545 112 14086 14133
subst 14080 113 17 13644 14134
mp 14077 14078 14135
intro 14136
mp 12801 1290 14137
intro 14138
gen 14139
mp 116 1290 14140
intro 14141
dne 14142
mp 7502 1290 14143
intro 14144
gen 14145
mp 116 1290 14146
intro 14147
dne 14148
intro 14149
intro 14150
gen 14151
gen 14152
gen 14153
mp 126 14076 14154
intro 14155
= 10646 1
spec 106 0 1290
= 10648 1
subst 14159 5 1 1290 10652
mp 14157 14158 14160
intro 14161
intro 14162
gen 14163
gen 14164
mp 111 14156 14165
intro 14166
= 10673 193
spec 100 51 1290
= 1 6
subst 14170 193 287 10692 13371
subst 10677 287 193 14171 10675
mp 14168 14169 14172
intro 14173
gen 14174
mp 103 14167 14175
intro 14176
spec 95 1 1290
spec 3 1 1290
mp 3 14178 14179
intro 14180
gen 14181
mp 98 14177 14182
intro 14183
= 10678 1
spec 90 0 1290
mp 14185 14186 10682
intro 14187
gen 14188
mp 93 14184 14189
intro 14190
* 69 193
* 5 193
* 17 14193
= 14192 14194
imp 84 14195
all 14196
* 59 0
* 1 0
* 5 14199
= 14198 14200
ind 84
* 69 0
= 14203 1
* 5 0
* 17 0
= 14206 70
= 1 14205
mul0 1
law 14209
refl 14199
law 14211
subst 14208 14199 0 14210 14212
refl 14205
law 14214
subst 14207 0 14199 14213 14215
= 1 14206
mul0 5
law 14218
subst 14217 14205 0 14219 14215
subst 12205 14205 14200 14216 14220
mul0 59
law 14222
subst 14204 0 14200 14221 14223
mp 14201 14202 14224
* 404 6
= 14226 1
+ 82 69
* 404 5
+ 14229 404
= 14230 1
+ 83 69
+ 11366 404
= 14233 1
+ 59 5
* 17 14235
+ 69 17
* 112 14237
= 14238 309
* 17 6
= 1 14240
mulS 5 1
law 14242
refl 14193
law 14244
subst 14241 14193 14235 14243 14245
refl 14236
law 14247
subst 14239 14235 14193 14246 14248
= 1 14238
+ 69 1
* 112 14251
+ 11366 309
= 14252 14253
spec 8902 59 8903
spec 14254 5 14255
subst 14250 14236 14232 14256 14248
subst 14234 14236 14194 14249 14257
= 14230 10426
refl 14228
law 14260
subst 14259 82 83 1290 14261
subst 14231 14232 14194 14258 14262
mulS 69 1
law 14264
subst 14227 14228 14194 14263 14265
intro 14266
gen 14267
mp 14197 14225 14268
gen 14269
gen 14270
mp 87 14191 14271
intro 14272
+ 112 17
* 14274 5
= 14275 1
* 1 18
* 5 14274
= 14278 1
+ 2632 64
+ 2619 2308
= 14281 1
+ 70 64
+ 148 2308
+ 148 1
= 14284 14285
spec 66 1 1290
spec 65 5 14287
refl 14283
law 14289
subst 14286 64 59 14288 14290
+ 1 2308
= 14281 14292
spec 65 17 14287
refl 14280
law 14295
subst 14293 2632 70 14294 14296
subst 14282 14283 77 14291 14297
* 5 113
+ 2619 59
= 14299 14300
spec 73 17 8095
spec 14301 5 14302
subst 14279 14280 77 14298 14303
* 14274 1
* 1 14274
= 14305 14306
spec 66 18 1290
spec 14307 1 14308
subst 14276 14277 77 14304 14309
gen 14310
gen 14311
gen 14312
mp 81 14273 14313
intro 14314
* 17 13395
* 17 193
+ 69 14317
= 14316 14318
imp 72 14319
all 14320
* 5 10678
+ 59 14205
= 14322 14323
ind 72
* 17 10646
= 14326 1
= 69 1
+ 59 0
+ 69 0
= 14330 14251
refl 14329
law 14332
subst 14331 0 14205 14220 14333
= 1 14330
add0 59
law 14336
subst 14335 14329 59 14337 14333
subst 14328 14329 14323 14334 14338
= 14326 70
refl 14322
law 14341
subst 14340 10678 1 10682 14342
subst 14327 59 14323 14339 14343
mp 14324 14325 14344
* 112 13409
= 14346 1
* 17 9
s 18
* 112 14349
= 14350 1
+ 68 17
* 112 18
+ 14353 112
= 14354 1
+ 71 17
+ 404 148
+ 14357 112
= 14358 1
+ 70 17
+ 69 14360
+ 148 112
+ 404 14362
+ 404 1
= 14363 14364
* 112 6
= 1 14366
mulS 17 1
law 14368
refl 14317
law 14370
subst 14367 14317 14360 14369 14371
refl 14361
law 14373
subst 14365 14360 14317 14372 14374
+ 14357 1
+ 404 14285
= 14376 14377
+ 2683 5
+ 14379 1
+ 2683 8
= 14380 14381
all 14382
spec 23 69 1290
spec 14383 70 14384
spec 14378 17 14385
subst 14359 14361 14318 14375 14386
= 14354 5741
refl 14352
law 14389
subst 14388 68 71 1290 14390
subst 14355 14356 14318 14387 14391
mulS 17 8
law 14393
subst 14351 14352 14318 14392 14394
= 14346 309
addS 5 1
law 14397
refl 14316
law 14399
subst 14396 13395 9 14398 14400
subst 14347 14348 14318 14395 14401
intro 14402
gen 14403
mp 14321 14345 14404
gen 14405
gen 14406
mp 75 14315 14407
intro 14408
= 14193 12231
imp 65 14410
all 14411
= 14199 48
ind 65
= 14205 1
* 0 5
= 1 14416
spec 49 1 1290
refl 48
law 14419
subst 14417 48 0 14418 14420
subst 14415 0 48 14421 14210
mp 14413 14414 14422
= 14240 1
= 14237 1
+ 64 5
= 1 4878
spec 62 1 1290
spec 61 5 14428
refl 12231
law 14430
subst 14427 12231 14426 14429 14431
= 14237 42
refl 14235
law 14434
subst 14433 59 64 1290 14435
subst 14425 14426 12231 14432 14436
subst 14424 14235 12231 14437 14243
intro 14438
gen 14439
mp 14412 14423 14440
gen 14441
mp 67 14409 14442
intro 14443
* 6 193
+ 14193 193
= 14445 14446
imp 61 14447
all 14448
+ 14199 0
= 12354 14450
ind 61
= 12358 1
+ 14205 0
= 1 14454
add0 14199
law 14456
refl 14450
law 14458
subst 14455 14450 14199 14457 14459
subst 12205 14199 14450 14460 14213
subst 14453 0 14450 14461 12362
mp 14451 14452 14462
* 168 6
= 14464 1
+ 252 168
= 14466 1
+ 60 6
+ 69 5
+ 14469 168
= 14470 1
+ 60 5
s 14472
+ 14469 17
s 14474
= 14475 1
+ 14235 1
s 14477
+ 14237 5
s 14479
= 14480 1
+ 14235 193
+ 14237 6
= 14483 13397
refl 14482
law 14485
subst 14484 14235 14193 14246 14486
= 1 14483
addS 14235 1
law 14489
subst 14488 14482 14478 14490 14486
subst 14481 14482 14446 14487 14491
= 14475 193
+ 14469 1
+ 14251 5
= 14494 14495
+ 501 1
+ 14364 5
= 14497 14498
all 14499
spec 29 59 1290
spec 14500 1 14501
spec 14496 5 14502
refl 14473
law 14504
subst 14493 14472 14477 14503 14505
subst 14476 14478 14446 14492 14506
addS 60 5
law 14508
subst 14471 14473 14446 14507 14509
= 14466 13401
subst 14511 58 60 1290 12482
subst 14467 14468 14446 14510 14512
mulS 6 1
law 14514
subst 14465 12480 14446 14513 14515
intro 14516
gen 14517
mp 14449 14463 14518
gen 14519
mp 63 14444 14520
intro 14521
* 51 193
= 14523 193
imp 56 14524
all 14525
* 51 0
= 14527 0
ind 56
mul0 51
law 14530
mp 14528 14529 14531
* 51 6
= 14533 1
+ 55 51
+ 218 51
= 14536 1
+ 55 0
s 14538
+ 218 0
s 14540
= 14541 1
s 55
= 219 193
refl 14543
law 14545
subst 14544 55 1 1290 14546
= 14541 193
add0 55
law 14549
refl 14539
law 14551
subst 14548 14538 55 14550 14552
subst 14542 14543 193 14547 14553
addS 55 0
law 14555
subst 14537 14539 193 14554 14556
mulS 51 1
law 14558
subst 14534 14535 193 14557 14559
intro 14560
gen 14561
mp 14526 14532 14562
mp 57 14522 14563
intro 14564
= 8041 1
+ 14199 1
+ 14205 5
= 14568 1
= 14568 13
refl 14567
law 14571
subst 14570 14199 0 14210 14572
subst 14569 2 1 14179 14573
mulS 1 0
law 14575
subst 14566 14567 1 14574 14576
gen 14577
mp 54 14565 14578
intro 14579
* 0 193
= 14581 0
imp 49 14582
all 14583
* 0 0
= 14585 0
ind 49
mul0 0
law 14588
mp 14586 14587 14589
* 0 6
= 14591 1
+ 48 0
+ 14416 0
= 14594 1
add0 48
law 14596
subst 14595 48 0 1290 14597
mulS 0 1
law 14599
subst 14592 14593 0 14598 14600
intro 14601
gen 14602
mp 14584 14590 14603
mp 50 14580 14604
intro 14605
= 113 25
imp 14607 3358
= 128 8
= 127 5
imp 14609 14610
all 14611
spec 40 17 1290
spec 14612 5 14613
spec 14608 1 14614
= 135 1
= 13457 1
spec 14 5 10674
subst 14617 13 8 14618 1290
subst 14616 42 8 14619 13493
mp 36 14615 14620
intro 14621
gen 14622
gen 14623
gen 14624
mp 47 14606 14625
intro 14626
+ 17 193
= 14628 13395
imp 14629 37
imp 38 14630
all 14631
= 10646 10678
imp 14633 104
ind 38
subst 14159 10678 1 10682 1290
subst 3214 10646 1 14636 13414
intro 14637
mp 14634 14635 14638
= 13452 9
inj 25 8
law 14641
+ 112 6
= 14643 1
subst 14644 13395 9 14398 1290
= 1 14643
addS 17 1
law 14647
refl 14628
law 14649
subst 14646 14628 13452 14648 14650
subst 13455 14628 9 14645 14651
mp 14640 14642 14652
mp 36 1290 14653
intro 14654
intro 14655
gen 14656
mp 14632 14639 14657
gen 14658
gen 14659
mp 41 14627 14660
intro 14661
+ 112 18
= 14663 1
+ 14274 5
= 14665 1
+ 7999 1
+ 17 112
+ 14668 1
= 14669 8744
spec 7947 17 7948
spec 14670 1 14671
= 14665 13
spec 5742 5 5743
refl 19
law 14675
subst 14673 18 7999 14674 14676
subst 14666 14667 31 14672 14677
= 1 14665
+ 14274 1
= 14680 8743
spec 8768 5 8769
spec 14681 1 14682
subst 14679 19 20 14683 14676
subst 14664 19 31 14678 14684
gen 14685
gen 14686
gen 14687
mp 35 14662 14688
intro 14689
+ 17 13
+ 135 17
= 1 14692
spec 8768 1 8769
spec 7946 5 14694
refl 26
law 14696
subst 14693 26 14691 14695 14697
= 14663 113
refl 20
law 14700
subst 14699 8 13 8255 14701
subst 14664 14691 26 14698 14702
subst 14666 20 26 14703 14683
gen 14704
gen 14705
gen 14706
mp 30 14690 14707
intro 14708
+ 18 193
+ 17 13395
= 14710 14711
imp 21 14712
all 14713
+ 8 0
+ 5 10678
= 14715 14716
ind 21
+ 18 0
= 14719 1
= 18 25
= 1 10646
refl 10678
law 14723
subst 14722 10678 1 10682 14724
refl 8
law 14726
subst 14721 1 10678 14725 14727
add0 8
law 14729
subst 14720 8 14716 14728 14730
mp 14717 14718 14731
+ 14274 6
= 14733 1
s 19
s 14665
= 14736 1
s 20
s 14663
= 14739 1
+ 17 9
+ 112 14349
= 14742 113
= 1 13409
subst 14744 13395 9 14398 13425
refl 14741
law 14746
subst 14743 9 13395 14745 14747
= 1 14742
addS 17 8
law 14750
subst 14749 14741 14738 14751 14747
subst 14740 14741 14711 14748 14752
= 14736 193
refl 14735
law 14755
subst 14754 19 20 1290 14756
subst 14737 14738 14711 14753 14757
addS 18 1
law 14759
subst 14734 14735 14711 14758 14760
intro 14761
gen 14762
mp 14714 14732 14763
gen 14764
gen 14765
mp 24 14709 14766
intro 14767
= 13395 10616
imp 14 14769
all 14770
= 10678 2
ind 14
+ 0 5
= 1 14774
refl 2
law 14776
subst 14775 2 1 14179 14777
subst 14157 1 2 14778 10682
mp 14772 14773 14779
= 14349 1
s 13
= 1 10619
spec 11 1 1290
spec 10 5 14784
subst 14783 10616 14782 14785 10694
= 14349 193
refl 9
law 14788
subst 14787 8 13 1290 14789
subst 14781 14782 10616 14786 14790
subst 13410 9 10616 14791 14398
intro 14792
gen 14793
mp 14771 14780 14794
gen 14795
mp 16 14768 14796
intro 14797
+ 6 193
s 13395
= 14799 14800
imp 10 14801
all 14802
+ 193 0
= 14804 10679
ind 10
+ 6 0
= 14807 1
subst 13346 1 10678 14725 13371
add0 193
law 14810
subst 14808 193 10679 14809 14811
mp 14805 14806 14812
+ 168 6
= 14814 1
s 7
s 10622
= 14817 1
s 9
s 14349
= 14820 193
refl 14819
law 14822
subst 14821 9 13395 14745 14823
= 14817 193
refl 14816
law 14826
subst 14825 7 9 1290 14827
subst 14818 14819 14800 14824 14828
addS 6 1
law 14830
subst 14815 14816 14800 14829 14831
intro 14832
gen 14833
mp 14803 14813 14834
gen 14835
mp 12 14798 14836
intro 14837
+ 0 193
= 14839 193
imp 3 14840
all 14841
+ 0 0
= 14843 0
ind 3
add0 0
law 14846
mp 14844 14845 14847
+ 0 6
= 14849 1
s 2
s 14774
= 14852 193
refl 14851
law 14854
subst 14853 2 1 1290 14855
addS 0 1
law 14857
subst 14850 14851 193 14856 14858
intro 14859
gen 14860
mp 14842 14848 14861
mp 4 14838 14862"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 1 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 + n2) = n0) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n2) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n2 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n2 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 + n2) = n0) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (((∃ n4 : Nat, (((Nat.succ n0) + n4) = n2)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n2 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n2 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))))))))) :=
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
