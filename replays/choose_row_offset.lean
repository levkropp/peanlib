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
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
= 2 10
imp 9 11
+ 4 2
= 13 0
imp 14 6
all 15
imp 16 6
v n5
+ 18 0
v n6
= 19 20
s 10
s 22
+ 23 2
v n1
* 22 25
s 26
= 24 27
imp 28 6
all 29
imp 30 6
* 2 27
+ 32 22
= 4 33
imp 34 6
all 35
imp 36 6
imp 37 6
imp 31 38
imp 39 6
s 4
+ 41 2
v n11
= 42 43
imp 44 6
all 45
imp 46 6
s 25
+ 48 2
* 41 0
s 50
= 49 51
imp 52 6
all 53
imp 54 6
v n4
* 2 51
+ 57 25
= 56 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 55 63
imp 64 6
* 41 25
s 66
+ 67 2
s 41
* 69 0
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 2 71
+ 76 66
= 56 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
imp 65 84
imp 47 85
all 86
all 87
s 18
+ 89 2
v n9
s 91
* 92 25
s 93
= 90 94
imp 95 6
all 96
imp 97 6
* 2 94
+ 99 18
= 4 100
imp 101 6
all 102
imp 103 6
imp 104 6
imp 98 105
imp 106 6
imp 107 6
imp 88 108
imp 109 6
imp 110 6
imp 40 111
imp 112 6
imp 113 6
all 114
imp 115 6
imp 116 6
all 117
imp 118 6
v n10
= 42 120
imp 121 6
all 122
imp 123 6
imp 124 85
all 125
all 126
s 56
+ 128 2
v n8
s 130
* 131 25
s 132
= 129 133
imp 134 6
all 135
imp 136 6
* 2 133
+ 138 56
= 4 139
imp 140 6
all 141
imp 142 6
imp 143 6
imp 137 144
imp 145 6
imp 146 6
imp 127 147
imp 148 6
imp 149 6
imp 40 150
imp 151 6
imp 152 6
all 153
imp 154 6
imp 155 6
all 156
imp 157 6
= 42 130
imp 159 6
all 160
imp 161 6
imp 162 85
all 163
all 164
s 20
* 166 25
s 167
= 3 168
imp 169 6
all 170
imp 171 6
* 2 168
+ 173 0
= 4 174
imp 175 6
all 176
imp 177 6
imp 178 6
imp 172 179
imp 180 6
imp 181 6
imp 165 182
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
* 25 2
* 194 56
= 195 4
imp 196 6
imp 193 197
imp 198 6
imp 199 6
imp 158 200
imp 201 6
imp 202 6
imp 119 203
imp 204 6
imp 205 6
imp 21 206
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
+ 18 4
s 225
+ 226 2
= 227 56
imp 228 6
all 229
imp 230 6
imp 231 11
+ 56 2
= 233 225
imp 234 6
all 235
imp 236 6
v n7
+ 238 0
+ 130 18
= 239 240
v n13
+ 242 120
= 42 243
imp 244 6
all 245
imp 246 6
imp 247 85
all 248
all 249
+ 43 130
s 251
* 252 25
s 253
= 90 254
imp 255 6
all 256
imp 257 6
* 2 254
+ 259 18
= 4 260
imp 261 6
all 262
imp 263 6
imp 264 6
imp 258 265
imp 266 6
imp 267 6
imp 250 268
imp 269 6
imp 270 6
imp 40 271
imp 272 6
imp 273 6
all 274
imp 275 6
imp 276 6
all 277
imp 278 6
v n12
= 42 280
imp 281 6
all 282
imp 283 6
imp 284 85
all 285
all 286
s 120
* 288 25
s 289
= 129 290
imp 291 6
all 292
imp 293 6
* 2 290
+ 295 56
= 4 296
imp 297 6
all 298
imp 299 6
imp 300 6
imp 294 301
imp 302 6
imp 303 6
imp 287 304
imp 305 6
imp 306 6
imp 40 307
imp 308 6
imp 309 6
all 310
imp 311 6
imp 312 6
all 313
imp 314 6
imp 315 200
imp 316 6
imp 317 6
imp 279 318
imp 319 6
imp 320 6
imp 241 321
imp 322 6
imp 323 6
all 324
imp 325 6
imp 326 6
all 327
imp 328 6
imp 329 6
all 330
imp 331 6
imp 332 6
all 333
imp 334 6
imp 237 335
imp 336 6
imp 232 337
imp 338 6
+ 0 2
= 340 25
imp 341 6
all 342
imp 343 6
imp 339 344
all 345
all 346
imp 224 347
all 348
all 349
all 350"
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
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 590 112
= 1312 597
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 297
all 1318
all 1319
s 1036
* 1321 5
s 1322
= 1046 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 446
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
imp 1320 1337
imp 1338 89
imp 1339 89
imp 258 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 637 1189
imp 1349 89
all 1350
imp 1351 89
+ 1194 127
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1186 1361
imp 1362 89
imp 1363 89
imp 258 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 446
= 1373 17
imp 1374 89
imp 1146 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1348 1381
imp 1382 89
imp 1383 89
imp 1313 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1311 1398
imp 1399 89
imp 1307 1400
imp 1401 89
imp 1305 191
imp 1372 1272
imp 1404 89
imp 1405 89
imp 1348 1406
imp 1407 89
imp 1408 89
imp 1313 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1311 1423
imp 1424 89
imp 1403 1425
imp 1426 89
imp 1427 104
imp 1402 1428
all 1429
all 1430
all 1431
all 1432
= 0 0
imp 186 1434
+ 127 112
= 1436 446
= 1046 1224
imp 1438 89
all 1439
imp 1440 89
+ 1229 446
= 17 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1441 1447
imp 1448 89
imp 1449 89
imp 1221 1450
imp 1451 89
imp 1452 89
imp 258 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
= 169 798
imp 1462 89
all 1463
imp 1464 89
imp 1465 297
all 1466
all 1467
* 1022 5
s 1469
= 637 1470
imp 1471 89
all 1472
imp 1473 89
* 1 1470
+ 1475 127
= 17 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1474 1481
imp 1482 89
imp 1483 89
imp 1468 1484
imp 1485 89
imp 1486 89
imp 258 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
* 59 0
= 1496 17
imp 1497 89
imp 1146 1498
imp 1499 89
imp 1500 89
imp 1495 1501
imp 1502 89
imp 1503 89
imp 1461 1504
imp 1505 89
imp 1506 89
imp 1437 1507
imp 1508 89
imp 1509 89
all 1510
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
imp 204 1521
imp 1522 89
imp 1435 1523
imp 1524 89
imp 186 1525
all 1526
all 1527
imp 1251 1176
imp 1146 1529
imp 1249 1530
imp 1214 1531
imp 1178 1532
all 1533
all 1534
all 1535
all 1536
all 1537
all 1538
all 1539
= 7 0
imp 1541 89
all 1542
imp 1543 89
= 51 0
imp 1544 1545
+ 0 112
= 1547 127
= 1046 1470
imp 1549 89
all 1550
imp 1551 89
+ 1475 446
= 17 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1552 1558
imp 1559 89
imp 1560 89
imp 1468 1561
imp 1562 89
imp 1563 89
imp 258 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
= 637 245
imp 1573 89
all 1574
imp 1575 89
+ 250 127
= 17 1577
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1576 1582
imp 1583 89
imp 1584 89
imp 300 1585
imp 1586 89
imp 1587 89
imp 258 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
* 59 51
= 1597 17
imp 1598 89
imp 1146 1599
imp 1600 89
imp 1601 89
imp 1596 1602
imp 1603 89
imp 1604 89
imp 1572 1605
imp 1606 89
imp 1607 89
imp 1548 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 97 1622
imp 1623 89
imp 1546 1624
imp 1625 89
all 1626
+ 380 17
= 1628 127
= 1046 127
imp 1630 89
all 1631
imp 1632 89
imp 1633 1306
= 128 446
imp 1635 89
all 1636
imp 1637 89
+ 597 112
= 1639 765
= 169 1047
imp 1641 89
all 1642
imp 1643 89
imp 1644 297
all 1645
all 1646
s 1179
* 1648 5
s 1649
= 1046 1650
imp 1651 89
all 1652
imp 1653 89
* 1 1650
+ 1655 446
= 17 1656
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
imp 1654 1661
imp 1662 89
imp 1663 89
imp 1647 1664
imp 1665 89
imp 1666 89
imp 258 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
= 637 1323
imp 1676 89
all 1677
imp 1678 89
+ 1328 127
= 17 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 1679 1685
imp 1686 89
imp 1687 89
imp 1320 1688
imp 1689 89
imp 1690 89
imp 258 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 1378
imp 1700 89
imp 1701 89
imp 1675 1702
imp 1703 89
imp 1704 89
imp 1640 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1638 1719
imp 1720 89
imp 1634 1721
imp 1722 89
= 1046 636
imp 1724 89
all 1725
imp 1726 89
imp 1727 191
= 637 446
imp 1729 89
all 1730
imp 1731 89
+ 1022 112
= 1733 765
= 169 1085
imp 1735 89
all 1736
imp 1737 89
imp 1738 297
all 1739
all 1740
s 1321
* 1742 5
s 1743
= 637 1744
imp 1745 89
all 1746
imp 1747 89
* 1 1744
+ 1749 127
= 17 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1748 1755
imp 1756 89
imp 1757 89
imp 1741 1758
imp 1759 89
imp 1760 89
imp 258 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1769 1272
imp 1770 89
imp 1771 89
imp 1675 1772
imp 1773 89
imp 1774 89
imp 1734 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1732 1789
imp 1790 89
imp 1728 1791
imp 1792 89
s 638
+ 1794 1
= 1795 636
imp 1796 89
all 1797
imp 1798 89
imp 1799 216
= 1733 1222
= 169 1048
imp 1802 89
all 1803
imp 1804 89
imp 1805 297
all 1806
all 1807
s 1648
* 1809 5
s 1810
= 1046 1811
imp 1812 89
all 1813
imp 1814 89
* 1 1811
+ 1816 446
= 17 1817
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
imp 1815 1822
imp 1823 89
imp 1824 89
imp 1808 1825
imp 1826 89
imp 1827 89
imp 258 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
+ 446 127
* 59 1837
= 1838 17
imp 1839 89
imp 1146 1840
imp 1841 89
imp 1842 89
imp 1769 1843
imp 1844 89
imp 1845 89
imp 1836 1846
imp 1847 89
imp 1848 89
imp 1801 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 642 1863
imp 1864 89
imp 1800 1865
imp 1866 89
imp 1793 1867
imp 1723 1868
imp 1629 1869
all 1870
all 1871
all 1872
all 1873
all 1874
imp 180 1545
= 1436 127
imp 1495 1602
imp 1878 89
imp 1879 89
imp 1572 1880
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
= 637 380
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 740 127
imp 1908 89
all 1909
imp 1910 89
+ 848 112
= 1912 597
= 169 1648
imp 1914 89
all 1915
imp 1916 89
imp 1917 297
all 1918
all 1919
s 1187
* 1921 5
s 1922
= 637 1923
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
imp 258 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1272
imp 1949 89
imp 1950 89
imp 1348 1951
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
+ 859 1
= 1973 380
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 740 636
imp 1979 89
all 1980
imp 1981 89
= 1912 1022
= 1046 1744
imp 1984 89
all 1985
imp 1986 89
+ 1749 446
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1741 1996
imp 1997 89
imp 1998 89
imp 258 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1948 1843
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
imp 1402 2032
all 2033
all 2034
all 2035
all 2036
imp 1296 89
all 2038
imp 2039 89
all 2040
all 2041
= 17 0
imp 1799 2043
* 59 590
= 2045 17
imp 2046 89
imp 1146 2047
imp 2048 89
imp 2049 89
imp 1769 2050
imp 2051 89
imp 2052 89
imp 1836 2053
imp 2054 89
imp 2055 89
imp 1801 2056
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
imp 2067 89
all 2068
imp 2069 89
imp 642 2070
imp 2071 89
imp 2044 2072
imp 2073 89
= 17 8
imp 1793 2075
imp 1723 2076
imp 2074 2077
all 2078
all 2079
all 2080
all 2081
all 2082
= 1973 112
imp 2084 89
all 2085
imp 2086 89
imp 2087 191
= 113 636
imp 2089 89
all 2090
imp 2091 89
= 1312 1022
imp 2007 1406
imp 2094 89
imp 2095 89
imp 2093 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2092 2110
imp 2111 89
imp 2088 2112
imp 2113 89
imp 2114 108
imp 1402 2115
all 2116
all 2117
all 2118
all 2119
+ 446 17
s 2121
+ 2122 1
= 2123 127
imp 2124 89
all 2125
imp 2126 89
imp 2127 191
= 128 2121
imp 2129 89
all 2130
imp 2131 89
+ 765 446
= 1639 2133
+ 1047 1036
= 169 2135
imp 2136 89
all 2137
imp 2138 89
imp 2139 297
all 2140
all 2141
+ 1179 765
s 2143
* 2144 5
s 2145
= 1046 2146
imp 2147 89
all 2148
imp 2149 89
* 1 2146
+ 2151 446
= 17 2152
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2150 2157
imp 2158 89
imp 2159 89
imp 2142 2160
imp 2161 89
imp 2162 89
imp 258 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 1699 1272
imp 2172 89
imp 2173 89
imp 2171 2174
imp 2175 89
imp 2176 89
imp 2134 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2132 2191
imp 2192 89
imp 2128 2193
imp 2194 89
imp 2195 121
all 2196
+ 446 168
s 2198
+ 2199 1
= 2200 127
imp 2201 89
all 2202
imp 2203 89
imp 2204 191
= 128 2198
imp 2206 89
all 2207
imp 2208 89
+ 765 638
= 1639 2210
+ 1047 1321
= 169 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 297
all 2217
all 2218
+ 1179 1222
s 2220
* 2221 5
s 2222
= 1046 2223
imp 2224 89
all 2225
imp 2226 89
* 1 2223
+ 2228 446
= 17 2229
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 2227 2234
imp 2235 89
imp 2236 89
imp 2219 2237
imp 2238 89
imp 2239 89
imp 258 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 2174
imp 2249 89
imp 2250 89
imp 2211 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2209 2265
imp 2266 89
imp 2205 2267
imp 2268 89
imp 2269 121
all 2270
imp 2197 2271
all 2272
+ 127 0
s 2274
+ 2275 1
= 2276 112
imp 2277 89
all 2278
imp 2279 89
imp 2280 191
= 113 2274
imp 2282 89
all 2283
imp 2284 89
+ 597 0
= 1312 2286
+ 1084 0
= 169 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 297
all 2293
all 2294
+ 1036 0
s 2296
* 2297 5
s 2298
= 1046 2299
imp 2300 89
all 2301
imp 2302 89
* 1 2299
+ 2304 446
= 17 2305
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 2303 2310
imp 2311 89
imp 2312 89
imp 2295 2313
imp 2314 89
imp 2315 89
imp 258 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 1406
imp 2325 89
imp 2326 89
imp 2287 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2285 2341
imp 2342 89
imp 2281 2343
imp 2344 89
imp 2345 108
all 2346
ind 2197
= 17 1
imp 2349 121
hyp
spec 110 5 2351
spec 2350 1 2352
imp 1633 2043
imp 1699 2050
imp 2355 89
imp 2356 89
imp 1675 2357
imp 2358 89
imp 2359 89
imp 1640 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 1638 2374
imp 2375 89
imp 2354 2376
imp 2377 89
imp 1633 191
imp 1675 2174
imp 2380 89
imp 2381 89
imp 1640 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 1638 2396
imp 2397 89
imp 2379 2398
imp 2399 89
imp 2400 2349
imp 2378 2401
+ 848 1
= 2403 446
imp 2404 89
all 2405
imp 2406 89
imp 2407 1306
+ 446 1
= 2409 590
imp 2410 89
all 2411
imp 2412 89
+ 765 112
= 2414 798
= 1046 1087
imp 2416 89
all 2417
imp 2418 89
+ 1092 446
= 17 2420
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 2419 2425
imp 2426 89
imp 2427 89
imp 1083 2428
imp 2429 89
imp 2430 89
imp 258 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
= 637 1650
imp 2440 89
all 2441
imp 2442 89
+ 1655 127
= 17 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 2443 2449
imp 2450 89
imp 2451 89
imp 1647 2452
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
imp 2463 1378
imp 2464 89
imp 2465 89
imp 2439 2466
imp 2467 89
imp 2468 89
imp 2415 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2413 2483
imp 2484 89
imp 2408 2485
imp 2486 89
imp 2407 191
imp 2463 1272
imp 2489 89
imp 2490 89
imp 2439 2491
imp 2492 89
imp 2493 89
imp 2415 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2413 2508
imp 2509 89
imp 2488 2510
imp 2511 89
imp 2512 104
imp 2487 2513
all 2514
= 1023 112
imp 2516 89
all 2517
imp 2518 89
imp 2519 1306
= 113 597
imp 2521 89
all 2522
imp 2523 89
= 1312 1036
imp 1075 1381
imp 2526 89
imp 2527 89
imp 2525 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2524 2542
imp 2543 89
imp 2520 2544
imp 2545 89
imp 2519 191
imp 1075 1406
imp 2548 89
imp 2549 89
imp 2525 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2524 2564
imp 2565 89
imp 2547 2566
imp 2567 89
imp 2568 104
imp 2546 2569
all 2570
all 2571
spec 1432 112 2351
spec 2572 17 2573
spec 2515 5 2574
spec 2402 1 2575
mp 1402 2576 2351
= 7 127
imp 2578 89
all 2579
imp 2580 89
imp 2581 1306
= 1639 127
imp 1572 1702
imp 2584 89
imp 2585 89
imp 2583 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 710 2600
imp 2601 89
imp 2582 2602
imp 2603 89
+ 112 0
add0 112
law 2606
subst 2604 2605 112 2607 2351
mp 1427 2577 2608
mp 104 2353 2609
intro 2610
gen 2611
mp 2347 2348 2612
s 1312
+ 2614 1
= 2615 446
imp 2616 89
all 2617
imp 2618 89
imp 2619 191
= 2409 1312
imp 2621 89
all 2622
imp 2623 89
+ 798 590
= 2414 2625
+ 1076 1179
= 169 2627
imp 2628 89
all 2629
imp 2630 89
imp 2631 297
all 2632
all 2633
+ 1084 798
s 2635
* 2636 5
s 2637
= 1046 2638
imp 2639 89
all 2640
imp 2641 89
* 1 2638
+ 2643 446
= 17 2644
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
imp 2642 2649
imp 2650 89
imp 2651 89
imp 2634 2652
imp 2653 89
imp 2654 89
imp 258 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2663 2491
imp 2664 89
imp 2665 89
imp 2626 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2624 2680
imp 2681 89
imp 2620 2682
imp 2683 89
imp 2684 89
all 2685
+ 597 127
s 2687
+ 2688 1
= 2689 17
imp 2690 89
all 2691
imp 2692 89
imp 2693 191
= 25 2687
imp 2695 89
all 2696
imp 2697 89
+ 1036 597
= 1177 2699
+ 1038 1084
= 169 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 297
all 2706
all 2707
s 2135
* 2709 5
s 2710
= 1046 2711
imp 2712 89
all 2713
imp 2714 89
* 1 2711
+ 2716 446
= 17 2717
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 2715 2722
imp 2723 89
imp 2724 89
imp 2708 2725
imp 2726 89
imp 2727 89
imp 258 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2736 1275
imp 2737 89
imp 2738 89
imp 2700 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2698 2753
imp 2754 89
imp 2694 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
+ 127 5
spec 2041 2761 2351
spec 2760 112 2762
= 128 17
imp 2764 89
all 2765
imp 2766 89
= 2409 17
imp 2768 89
all 2769
imp 2770 89
= 2409 5
imp 2772 89
all 2773
imp 2774 89
imp 108 2775
imp 2771 2776
= 1030 17
imp 2778 89
all 2779
imp 2780 89
= 1030 5
imp 2782 89
all 2783
imp 2784 89
imp 108 2785
imp 2781 2786
all 2787
spec 125 112 2351
spec 2788 1 2789
spec 2777 5 2790
= 2689 590
imp 2792 89
all 2793
imp 2794 89
imp 2795 191
= 1030 2687
imp 2797 89
all 2798
imp 2799 89
= 1035 2699
imp 1112 1272
imp 2802 89
imp 2803 89
imp 2736 2804
imp 2805 89
imp 2806 89
imp 2801 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2800 2821
imp 2822 89
imp 2796 2823
imp 2824 89
imp 2825 2775
spec 2826 1 2351
mp 2684 2827 2351
mp 710 2791 2828
s 2614
+ 2830 1
= 2831 446
imp 2832 89
all 2833
imp 2834 89
imp 2835 1306
= 2409 2614
imp 2837 89
all 2838
imp 2839 89
s 2625
= 2414 2841
s 2627
= 169 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 297
all 2848
all 2849
s 2636
* 2851 5
s 2852
= 1046 2853
imp 2854 89
all 2855
imp 2856 89
* 1 2853
+ 2858 446
= 17 2859
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
imp 2857 2864
imp 2865 89
imp 2866 89
imp 2850 2867
imp 2868 89
imp 2869 89
imp 258 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 2466
imp 2879 89
imp 2880 89
imp 2842 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2840 2895
imp 2896 89
imp 2836 2897
imp 2898 89
imp 2795 1306
imp 1112 1378
imp 2901 89
imp 2902 89
imp 2736 2903
imp 2904 89
imp 2905 89
imp 2801 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2800 2920
imp 2921 89
imp 2900 2922
imp 2923 89
s 2688
+ 2925 1
= 2926 590
imp 2927 89
all 2928
imp 2929 89
imp 2930 191
= 1030 2688
imp 2932 89
all 2933
imp 2934 89
s 2699
= 1035 2936
s 2701
= 169 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 297
all 2943
all 2944
s 2709
* 2946 5
s 2947
= 1046 2948
imp 2949 89
all 2950
imp 2951 89
* 1 2948
+ 2953 446
= 17 2954
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 2952 2959
imp 2960 89
imp 2961 89
imp 2945 2962
imp 2963 89
imp 2964 89
imp 258 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 2804
imp 2974 89
imp 2975 89
imp 2937 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2935 2990
imp 2991 89
imp 2931 2992
imp 2993 89
imp 2994 108
imp 2924 2995
s 2133
+ 2997 1
= 2998 597
imp 2999 89
all 3000
imp 3001 89
imp 3002 1306
+ 597 1
= 3004 2133
imp 3005 89
all 3006
imp 3007 89
+ 1036 112
= 3009 2143
v n16
+ 3011 1047
= 169 3012
imp 3013 89
all 3014
imp 3015 89
imp 3016 297
all 3017
all 3018
* 2843 5
s 3020
= 1046 3021
imp 3022 89
all 3023
imp 3024 89
* 1 3021
+ 3026 446
= 17 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
imp 3025 3032
imp 3033 89
imp 3034 89
imp 3019 3035
imp 3036 89
imp 3037 89
imp 258 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
= 637 1050
imp 3047 89
all 3048
imp 3049 89
+ 1055 127
= 17 3051
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 3050 3056
imp 3057 89
imp 3058 89
imp 1045 3059
imp 3060 89
imp 3061 89
imp 258 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3070 1378
imp 3071 89
imp 3072 89
imp 3046 3073
imp 3074 89
imp 3075 89
imp 3010 3076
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
imp 3087 89
all 3088
imp 3089 89
imp 3008 3090
imp 3091 89
imp 3003 3092
imp 3093 89
s 2997
+ 3095 1
= 3096 597
imp 3097 89
all 3098
imp 3099 89
imp 3100 191
= 3004 2997
imp 3102 89
all 3103
imp 3104 89
= 3009 2144
s 3012
= 169 3107
imp 3108 89
all 3109
imp 3110 89
imp 3111 297
all 3112
all 3113
s 2843
* 3115 5
s 3116
= 1046 3117
imp 3118 89
all 3119
imp 3120 89
* 1 3117
+ 3122 446
= 17 3123
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 3121 3128
imp 3129 89
imp 3130 89
imp 3114 3131
imp 3132 89
imp 3133 89
imp 258 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3070 1272
imp 3143 89
imp 3144 89
imp 3142 3145
imp 3146 89
imp 3147 89
imp 3106 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3105 3162
imp 3163 89
imp 3101 3164
imp 3165 89
imp 3166 108
imp 3094 3167
all 3168
+ 2841 1
= 3170 112
imp 3171 89
all 3172
imp 3173 89
imp 3174 1306
= 113 2625
imp 3176 89
all 3177
imp 3178 89
= 1312 2635
v n17
+ 3181 1076
= 169 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 297
all 3187
all 3188
* 2938 5
s 3190
= 1046 3191
imp 3192 89
all 3193
imp 3194 89
* 1 3191
+ 3196 446
= 17 3197
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
imp 3195 3202
imp 3203 89
imp 3204 89
imp 3189 3205
imp 3206 89
imp 3207 89
imp 258 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 1381
imp 3217 89
imp 3218 89
imp 3180 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3179 3233
imp 3234 89
imp 3175 3235
imp 3236 89
s 2841
+ 3238 1
= 3239 112
imp 3240 89
all 3241
imp 3242 89
imp 3243 191
= 113 2841
imp 3245 89
all 3246
imp 3247 89
= 1312 2636
s 3182
= 169 3250
imp 3251 89
all 3252
imp 3253 89
imp 3254 297
all 3255
all 3256
s 2938
* 3258 5
s 3259
= 1046 3260
imp 3261 89
all 3262
imp 3263 89
* 1 3260
+ 3265 446
= 17 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3264 3271
imp 3272 89
imp 3273 89
imp 3257 3274
imp 3275 89
imp 3276 89
imp 258 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3285 1406
imp 3286 89
imp 3287 89
imp 3249 3288
imp 3289 89
imp 3290 89
all 3291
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
imp 3248 3302
imp 3303 89
imp 3244 3304
imp 3305 89
imp 3306 108
imp 3237 3307
all 3308
all 3309
spec 2119 2121 2351
spec 3310 127 3311
spec 3169 1 3312
spec 2996 5 3313
mp 2684 3314 2351
= 7 590
imp 3316 89
all 3317
imp 3318 89
imp 3319 2043
= 1035 127
imp 1112 2050
imp 3322 89
imp 3323 89
imp 1572 3324
imp 3325 89
imp 3326 89
imp 3321 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 2785 3341
imp 3342 89
imp 3320 3343
imp 3344 89
+ 590 380
= 3346 1
+ 17 446
+ 51 3348
= 1 2614
= 2614 1
+ 3348 51
+ 112 590
+ 3353 51
= 3354 1
+ 51 446
+ 17 3356
+ 112 313
+ 51 113
= 3358 3359
+ 127 8
+ 5 128
= 3361 3362
all 3363
spec 34 17 2351
spec 3364 51 3365
spec 3360 446 3366
+ 446 51
+ 17 3368
+ 590 51
+ 112 3370
= 3371 113
+ 1 590
= 1030 3373
spec 15 446 2351
spec 3374 51 3375
refl 3369
law 3377
subst 3372 3368 3356 3376 3378
+ 3353 1
+ 112 1030
= 3380 3381
+ 2761 1
= 3383 3361
all 3384
spec 23 17 2351
spec 3385 446 3386
spec 3382 51 3387
subst 3355 3369 3357 3379 3388
subst 3355 3357 3349 3367 3389
s 3348
= 1 3354
+ 3348 0
s 3393
+ 3353 0
s 3395
= 3396 193
add0 3348
law 3398
refl 3394
law 3400
subst 3397 3393 3348 3399 3401
addS 3348 0
law 3403
subst 3355 3394 3391 3402 3404
refl 3352
law 3406
subst 3392 3352 3391 3405 3407
= 2614 193
spec 3374 17 3375
refl 2122
law 3411
subst 3409 2121 3348 3410 3412
subst 3351 3391 3352 3408 3413
subst 3351 3352 3349 3390 3414
subst 3350 2122 3349 3415 3412
+ 51 17
+ 446 3417
+ 51 112
+ 590 3419
= 3420 1
+ 51 2121
+ 51 1312
= 3423 313
refl 3422
law 3425
subst 3424 2121 3348 3410 3426
+ 590 313
+ 51 1030
= 3428 3429
+ 597 8
+ 5 3004
= 3431 3432
all 3433
spec 34 446 2351
spec 3434 51 3435
spec 3430 17 3436
subst 3421 3422 3349 3427 3437
= 3346 1030
= 380 1
+ 17 51
+ 1 112
= 113 3442
spec 15 17 2351
spec 3443 51 3444
+ 112 51
= 1 3446
= 3446 1
+ 17 0
s 3449
s 2605
= 3451 193
add0 17
law 3453
refl 3450
law 3455
subst 3452 3449 17 3454 3456
addS 17 0
law 3458
subst 3448 3450 168 3457 3459
refl 3441
law 3461
subst 3447 3441 168 3460 3462
subst 3440 3441 3417 3445 3463
refl 2198
law 3465
subst 3439 168 3417 3464 3466
subst 3347 3418 3349 3438 3467
subst 3347 3349 2122 3416 3468
subst 3345 2198 2122 3469 2351
mp 2899 3315 3470
mp 204 2829 3471
mp 2767 2351 3472
intro 3473
gen 3474
mp 2686 2763 3475
intro 3476
dne 3477
intro 3478
gen 3479
intro 3480
gen 3481
mp 2273 2613 3482
intro 3483
gen 3484
gen 3485
gen 3486
intro 3487
imp 2043 89
= 112 193
imp 3490 89
all 3491
spec 198 17 2351
mp 3489 3493 2351
= 2403 17
imp 3495 89
all 3496
imp 3497 89
imp 3498 191
= 25 590
imp 3500 89
all 3501
imp 3502 89
= 1177 798
imp 2439 1275
imp 3505 89
imp 3506 89
imp 3504 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3503 3521
imp 3522 89
imp 3499 3523
imp 3524 89
imp 3525 89
all 3526
= 1023 17
imp 3528 89
all 3529
imp 3530 89
imp 3531 191
= 25 597
imp 3533 89
all 3534
imp 3535 89
= 1177 1036
imp 1075 1275
imp 3538 89
imp 3539 89
imp 3537 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3536 3554
imp 3555 89
imp 3532 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
spec 2041 127 2351
spec 3561 1 3562
spec 130 1 2351
= 2761 1
= 1 112
= 2403 168
imp 3567 89
all 3568
imp 3569 89
= 112 0
imp 3570 3571
+ 638 112
= 3573 798
= 169 1321
imp 3575 89
all 3576
imp 3577 89
imp 3578 297
all 3579
all 3580
s 1222
* 3582 5
s 3583
= 637 3584
imp 3585 89
all 3586
imp 3587 89
* 1 3584
+ 3589 127
= 17 3590
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 3588 3595
imp 3596 89
imp 3597 89
imp 3581 3598
imp 3599 89
imp 3600 89
imp 258 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
* 59 597
= 3610 17
imp 3611 89
imp 1146 3612
imp 3613 89
imp 3614 89
imp 3609 3615
imp 3616 89
imp 3617 89
imp 2439 3618
imp 3619 89
imp 3620 89
imp 3574 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 758 3635
imp 3636 89
imp 3572 3637
imp 3638 89
s 848
+ 3640 1
= 3641 168
imp 3642 89
all 3643
imp 3644 89
imp 3645 2043
= 3573 1187
s 1076
= 169 3648
imp 3649 89
all 3650
imp 3651 89
imp 3652 297
all 3653
all 3654
s 1085
* 3656 5
s 3657
= 1046 3658
imp 3659 89
all 3660
imp 3661 89
* 1 3658
+ 3663 446
= 17 3664
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
imp 3662 3669
imp 3670 89
imp 3671 89
imp 3655 3672
imp 3673 89
imp 3674 89
imp 258 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3609 2050
imp 3684 89
imp 3685 89
imp 3683 3686
imp 3687 89
imp 3688 89
imp 3647 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 852 3703
imp 3704 89
imp 3646 3705
imp 3706 89
s 1022
+ 3708 1
= 3709 380
imp 3710 89
all 3711
imp 3712 89
imp 3713 3571
= 740 1022
imp 3715 89
all 3716
imp 3717 89
= 1912 1321
s 1038
= 169 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 297
all 3725
all 3726
s 1048
* 3728 5
s 3729
= 1046 3730
imp 3731 89
all 3732
imp 3733 89
* 1 3730
+ 3735 446
= 17 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 3734 3741
imp 3742 89
imp 3743 89
imp 3727 3744
imp 3745 89
imp 3746 89
imp 258 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 1948 3615
imp 3756 89
imp 3757 89
imp 3755 3758
imp 3759 89
imp 3760 89
imp 3719 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3718 3775
imp 3776 89
imp 3714 3777
imp 3778 89
= 1023 380
imp 3780 89
all 3781
imp 3782 89
imp 3783 191
= 740 597
imp 3785 89
all 3786
imp 3787 89
= 1912 1036
imp 1075 1951
imp 3790 89
imp 3791 89
imp 3789 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3788 3806
imp 3807 89
imp 3784 3808
imp 3809 89
= 112 8
imp 3810 3811
imp 2546 3812
imp 3779 3813
+ 3582 1
= 3815 636
imp 3816 89
all 3817
imp 3818 89
imp 3819 1028
= 637 1222
imp 3821 89
all 3822
imp 3823 89
= 1733 1648
s 3011
= 169 3826
imp 3827 89
all 3828
imp 3829 89
imp 3830 297
all 3831
all 3832
s 3648
* 3834 5
s 3835
= 1046 3836
imp 3837 89
all 3838
imp 3839 89
* 1 3836
+ 3841 446
= 17 3842
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 3840 3847
imp 3848 89
imp 3849 89
imp 3833 3850
imp 3851 89
imp 3852 89
imp 258 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 1769 1152
imp 3862 89
imp 3863 89
imp 3861 3864
imp 3865 89
imp 3866 89
imp 3825 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3824 3881
imp 3882 89
imp 3820 3883
imp 3884 89
+ 1222 1
= 3886 127
imp 3887 89
all 3888
imp 3889 89
imp 3890 1306
= 128 765
imp 3892 89
all 3893
imp 3894 89
= 1639 1179
= 169 3011
imp 3897 89
all 3898
imp 3899 89
imp 3900 297
all 3901
all 3902
* 3648 5
s 3904
= 1046 3905
imp 3906 89
all 3907
imp 3908 89
* 1 3905
+ 3910 446
= 17 3911
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
imp 3909 3916
imp 3917 89
imp 3918 89
imp 3903 3919
imp 3920 89
imp 3921 89
imp 258 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 1702
imp 3931 89
imp 3932 89
imp 3896 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3895 3947
imp 3948 89
imp 3891 3949
imp 3950 89
= 3886 636
imp 3952 89
all 3953
imp 3954 89
imp 3955 191
= 637 765
imp 3957 89
all 3958
imp 3959 89
= 1733 1179
imp 3930 1772
imp 3962 89
imp 3963 89
imp 3961 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3960 3978
imp 3979 89
imp 3956 3980
imp 3981 89
= 127 8
imp 3982 3983
imp 3951 3984
imp 3885 3985
all 3986
+ 1921 1
= 3988 638
imp 3989 89
all 3990
imp 3991 89
imp 3992 2043
= 1046 1187
imp 3994 89
all 3995
imp 3996 89
+ 1222 112
= 3998 1085
s 3181
= 169 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 297
all 4005
all 4006
s 3720
* 4008 5
s 4009
= 1046 4010
imp 4011 89
all 4012
imp 4013 89
* 1 4010
+ 4015 446
= 17 4016
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 4014 4021
imp 4022 89
imp 4023 89
imp 4007 4024
imp 4025 89
imp 4026 89
imp 258 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
= 637 1811
imp 4036 89
all 4037
imp 4038 89
+ 1816 127
= 17 4040
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 4039 4045
imp 4046 89
imp 4047 89
imp 1808 4048
imp 4049 89
imp 4050 89
imp 258 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 2050
imp 4060 89
imp 4061 89
imp 4035 4062
imp 4063 89
imp 4064 89
imp 3999 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 3997 4079
imp 4080 89
imp 3993 4081
imp 4082 89
+ 1187 1
= 4084 446
imp 4085 89
all 4086
imp 4087 89
imp 4088 1306
= 2409 798
imp 4090 89
all 4091
imp 4092 89
= 2414 1084
= 169 3181
imp 4095 89
all 4096
imp 4097 89
imp 4098 297
all 4099
all 4100
* 3720 5
s 4102
= 1046 4103
imp 4104 89
all 4105
imp 4106 89
* 1 4103
+ 4108 446
= 17 4109
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
imp 4107 4114
imp 4115 89
imp 4116 89
imp 4101 4117
imp 4118 89
imp 4119 89
imp 258 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 2466
imp 4129 89
imp 4130 89
imp 4094 4131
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
imp 4142 89
all 4143
imp 4144 89
imp 4093 4145
imp 4146 89
imp 4089 4147
imp 4148 89
= 4084 638
imp 4150 89
all 4151
imp 4152 89
imp 4153 191
= 1046 798
imp 4155 89
all 4156
imp 4157 89
= 3998 1084
imp 4059 1272
imp 4160 89
imp 4161 89
imp 4128 4162
imp 4163 89
imp 4164 89
imp 4159 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4158 4179
imp 4180 89
imp 4154 4181
imp 4182 89
imp 4183 2075
imp 4149 4184
imp 4083 4185
all 4186
all 4187
+ 1742 1
= 4189 636
imp 4190 89
all 4191
imp 4192 89
imp 4193 2043
= 637 1321
imp 4195 89
all 4196
imp 4197 89
= 1733 1048
v n18
s 4200
= 169 4201
imp 4202 89
all 4203
imp 4204 89
imp 4205 297
all 4206
all 4207
s 3826
* 4209 5
s 4210
= 1046 4211
imp 4212 89
all 4213
imp 4214 89
* 1 4211
+ 4216 446
= 17 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 4215 4222
imp 4223 89
imp 4224 89
imp 4208 4225
imp 4226 89
imp 4227 89
imp 258 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 2053
imp 4237 89
imp 4238 89
imp 4199 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4198 4253
imp 4254 89
imp 4194 4255
imp 4256 89
+ 1321 1
= 4258 127
imp 4259 89
all 4260
imp 4261 89
imp 4262 1306
= 128 1036
imp 4264 89
all 4265
imp 4266 89
= 1639 1047
= 169 4200
imp 4269 89
all 4270
imp 4271 89
imp 4272 297
all 4273
all 4274
* 3826 5
s 4276
= 1046 4277
imp 4278 89
all 4279
imp 4280 89
* 1 4277
+ 4282 446
= 17 4283
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
imp 4281 4288
imp 4289 89
imp 4290 89
imp 4275 4291
imp 4292 89
imp 4293 89
imp 258 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 1702
imp 4303 89
imp 4304 89
imp 4268 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4267 4319
imp 4320 89
imp 4263 4321
imp 4322 89
= 4258 636
imp 4324 89
all 4325
imp 4326 89
imp 4327 191
= 637 1036
imp 4329 89
all 4330
imp 4331 89
= 1733 1047
imp 4302 1772
imp 4334 89
imp 4335 89
imp 4333 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4332 4350
imp 4351 89
imp 4328 4352
imp 4353 89
imp 4354 2075
imp 4323 4355
imp 4257 4356
all 4357
all 4358
all 4359
spec 2082 446 2351
spec 4360 5 4361
spec 4188 17 4362
spec 3987 1 4363
spec 3814 112 4364
= 3709 5
imp 4366 89
all 4367
imp 4368 89
imp 4369 3571
= 8 1022
imp 4371 89
all 4372
imp 4373 89
= 1436 1321
imp 1495 3615
imp 4376 89
imp 4377 89
imp 3755 4378
imp 4379 89
imp 4380 89
imp 4375 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4374 4395
imp 4396 89
imp 4370 4397
imp 4398 89
subst 4399 127 6 2351 2351
mp 3707 4365 4400
mp 3525 4401 2351
= 1023 5
imp 4403 89
all 4404
imp 4405 89
imp 4406 1028
= 8 597
imp 4408 89
all 4409
imp 4410 89
= 1436 1036
imp 1495 1152
imp 4413 89
imp 4414 89
imp 1075 4415
imp 4416 89
imp 4417 89
imp 4412 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4411 4432
imp 4433 89
imp 4407 4434
imp 4435 89
subst 4436 127 6 2351 2351
mp 3639 4402 4437
refl 17
law 4439
subst 3566 17 3442 4438 4440
+ 1 127
= 128 4442
spec 15 112 2351
spec 4443 1 4444
subst 3565 3442 17 4441 4445
mp 114 3564 4446
intro 4447
mp 132 2351 4448
intro 4449
gen 4450
mp 3527 3563 4451
intro 4452
dne 4453
mp 117 2351 4454
intro 4455
gen 4456
mp 3492 3494 4457
intro 4458
dne 4459
mp 108 2351 4460
intro 4461
= 1 5
= 1973 0
imp 4464 89
all 4465
imp 4466 89
imp 4467 1545
= 2 636
imp 4469 89
all 4470
imp 4471 89
= 1547 1022
imp 2007 1605
imp 4474 89
imp 4475 89
imp 4473 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4472 4490
imp 4491 89
imp 4468 4492
imp 4493 89
imp 4467 191
imp 1596 1272
imp 4496 89
imp 4497 89
imp 2007 4498
imp 4499 89
imp 4500 89
imp 4473 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4472 4515
imp 4516 89
imp 4495 4517
imp 4518 89
= 1795 0
imp 4520 89
all 4521
imp 4522 89
imp 4523 1306
= 2 638
imp 4525 89
all 4526
imp 4527 89
= 1547 1222
imp 1596 1378
imp 4530 89
imp 4531 89
imp 1836 4532
imp 4533 89
imp 4534 89
imp 4529 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 4528 4549
imp 4550 89
imp 4524 4551
imp 4552 89
imp 4523 191
imp 1836 4498
imp 4555 89
imp 4556 89
imp 4529 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4528 4571
imp 4572 89
imp 4554 4573
imp 4574 89
imp 4575 104
imp 4553 4576
= 3641 0
imp 4578 89
all 4579
imp 4580 89
imp 4581 1306
= 2 848
imp 4583 89
all 4584
imp 4585 89
= 1547 1187
imp 3683 4532
imp 4588 89
imp 4589 89
imp 4587 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4586 4604
imp 4605 89
imp 4582 4606
imp 4607 89
imp 4581 191
imp 3683 4498
imp 4610 89
imp 4611 89
imp 4587 4612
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
imp 4623 89
all 4624
imp 4625 89
imp 4586 4626
imp 4627 89
imp 4609 4628
imp 4629 89
imp 4630 104
imp 4608 4631
all 4632
= 3709 112
imp 4634 89
all 4635
imp 4636 89
imp 4637 1306
= 113 1022
imp 4639 89
all 4640
imp 4641 89
= 1312 1321
imp 3755 1381
imp 4644 89
imp 4645 89
imp 4643 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4642 4660
imp 4661 89
imp 4638 4662
imp 4663 89
imp 4637 191
imp 3755 1406
imp 4666 89
imp 4667 89
imp 4643 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4642 4682
imp 4683 89
imp 4665 4684
imp 4685 89
imp 4686 104
imp 4664 4687
all 4688
all 4689
spec 1432 380 2351
spec 4690 0 4691
spec 4633 1 4692
spec 4577 51 4693
= 1795 5
imp 4695 89
all 4696
imp 4697 89
imp 4698 1306
= 8 638
imp 4700 89
all 4701
imp 4702 89
= 1436 1222
imp 1495 1378
imp 4705 89
imp 4706 89
imp 1836 4707
imp 4708 89
imp 4709 89
imp 4704 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4703 4724
imp 4725 89
imp 4699 4726
imp 4727 89
subst 4728 17 0 2351 2351
mp 4519 4694 4729
spec 1626 380 2351
mp 4494 4730 4731
refl 1
law 4733
subst 4463 1 51 4732 4734
= 637 0
imp 4736 89
all 4737
imp 4738 89
imp 4739 1545
= 2 127
imp 4741 89
all 4742
imp 4743 89
= 1547 597
imp 1348 1605
imp 4746 89
imp 4747 89
imp 4745 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4744 4762
imp 4763 89
imp 4740 4764
imp 4765 89
imp 4739 1306
imp 1348 4532
imp 4768 89
imp 4769 89
imp 4745 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4744 4784
imp 4785 89
imp 4767 4786
imp 4787 89
= 1046 0
imp 4789 89
all 4790
imp 4791 89
imp 4792 2043
= 2 446
imp 4794 89
all 4795
imp 4796 89
= 1547 765
imp 1596 2050
imp 4799 89
imp 4800 89
imp 1675 4801
imp 4802 89
imp 4803 89
imp 4798 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4797 4818
imp 4819 89
imp 4793 4820
imp 4821 89
imp 4792 191
imp 1675 4498
imp 4824 89
imp 4825 89
imp 4798 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4797 4840
imp 4841 89
imp 4823 4842
imp 4843 89
imp 4844 2349
imp 4822 4845
= 2403 0
imp 4847 89
all 4848
imp 4849 89
imp 4850 1306
= 2 590
imp 4852 89
all 4853
imp 4854 89
= 1547 798
imp 2439 4532
imp 4857 89
imp 4858 89
imp 4856 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4855 4873
imp 4874 89
imp 4851 4875
imp 4876 89
imp 4850 191
imp 2439 4498
imp 4879 89
imp 4880 89
imp 4856 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
imp 4855 4895
imp 4896 89
imp 4878 4897
imp 4898 89
imp 4899 104
imp 4877 4900
all 4901
spec 2572 0 2573
spec 4902 5 4903
spec 4846 51 4904
= 1046 5
imp 4906 89
all 4907
imp 4908 89
imp 4909 2043
= 8 446
imp 4911 89
all 4912
imp 4913 89
= 1436 765
imp 1495 2050
imp 4916 89
imp 4917 89
imp 1675 4918
imp 4919 89
imp 4920 89
imp 4915 4921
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
imp 4914 4935
imp 4936 89
imp 4910 4937
imp 4938 89
subst 4939 17 0 2351 2351
mp 4788 4905 4940
spec 1626 112 2351
mp 4766 4941 4942
subst 2349 51 1 4735 4943
mp 104 2353 4944
mp 108 2351 4945
intro 4946
mp 3489 4462 4947
intro 4948
dne 4949
intro 4950
intro 4951
gen 4952
gen 4953
gen 4954
gen 4955
mp 2120 3488 4956
intro 4957
= 3641 638
imp 4959 89
all 4960
imp 4961 89
imp 4962 3571
= 1046 848
imp 4964 89
all 4965
imp 4966 89
= 3998 1187
imp 4059 3615
imp 4969 89
imp 4970 89
imp 3683 4971
imp 4972 89
imp 4973 89
imp 4968 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4967 4988
imp 4989 89
imp 4963 4990
imp 4991 89
imp 4962 191
imp 3683 4162
imp 4994 89
imp 4995 89
imp 4968 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 4967 5010
imp 5011 89
imp 4993 5012
imp 5013 89
= 112 1
imp 5014 5015
imp 4992 5016
= 3709 848
imp 5018 89
all 5019
imp 5020 89
imp 5021 1306
= 2403 1022
imp 5023 89
all 5024
imp 5025 89
+ 1187 112
= 5027 1321
= 637 3658
imp 5029 89
all 5030
imp 5031 89
+ 3663 127
= 17 5033
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
imp 5032 5038
imp 5039 89
imp 5040 89
imp 3655 5041
imp 5042 89
imp 5043 89
imp 258 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 1378
imp 5053 89
imp 5054 89
imp 3755 5055
imp 5056 89
imp 5057 89
imp 5028 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5026 5072
imp 5073 89
imp 5022 5074
imp 5075 89
imp 5021 191
imp 5052 1272
imp 5078 89
imp 5079 89
imp 3755 5080
imp 5081 89
imp 5082 89
imp 5028 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5026 5097
imp 5098 89
imp 5077 5099
imp 5100 89
imp 5101 104
imp 5076 5102
all 5103
= 3815 112
imp 5105 89
all 5106
imp 5107 89
imp 5108 1306
= 113 1222
imp 5110 89
all 5111
imp 5112 89
= 1312 1648
imp 3861 1381
imp 5115 89
imp 5116 89
imp 5114 5117
imp 5118 89
imp 5119 89
all 5120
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
imp 5113 5131
imp 5132 89
imp 5109 5133
imp 5134 89
imp 5108 191
imp 3861 1406
imp 5137 89
imp 5138 89
imp 5114 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 5113 5153
imp 5154 89
imp 5136 5155
imp 5156 89
imp 5157 104
imp 5135 5158
all 5159
all 5160
spec 1432 636 2351
spec 5161 380 5162
spec 5104 17 5163
spec 5017 8 5164
mp 2074 5165 2351
imp 2407 2043
imp 2463 2050
imp 5168 89
imp 5169 89
imp 2439 5170
imp 5171 89
imp 5172 89
imp 2415 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 2413 5187
imp 5188 89
imp 5167 5189
imp 5190 89
= 2403 638
imp 5192 89
all 5193
imp 5194 89
imp 5195 191
= 1046 590
imp 5197 89
all 5198
imp 5199 89
= 3998 798
imp 2439 4162
imp 5202 89
imp 5203 89
imp 5201 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5200 5218
imp 5219 89
imp 5196 5220
imp 5221 89
= 25 0
imp 4962 5223
+ 590 127
* 59 5225
= 5226 17
imp 5227 89
imp 1146 5228
imp 5229 89
imp 5230 89
imp 4059 5231
imp 5232 89
imp 5233 89
imp 3683 5234
imp 5235 89
imp 5236 89
imp 4968 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 4967 5251
imp 5252 89
imp 5224 5253
imp 5254 89
imp 5222 5255
imp 5191 5256
imp 1027 1306
imp 1075 2903
imp 5259 89
imp 5260 89
imp 1037 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 1034 5275
imp 5276 89
imp 5258 5277
imp 5278 89
= 1023 848
imp 5280 89
all 5281
imp 5282 89
imp 5283 191
= 2403 597
imp 5285 89
all 5286
imp 5287 89
= 5027 1036
imp 1075 5080
imp 5290 89
imp 5291 89
imp 5289 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5288 5306
imp 5307 89
imp 5284 5308
imp 5309 89
imp 5021 216
imp 5052 1843
imp 5312 89
imp 5313 89
imp 3755 5314
imp 5315 89
imp 5316 89
imp 5028 5317
imp 5318 89
imp 5319 89
all 5320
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
imp 5026 5331
imp 5332 89
imp 5311 5333
imp 5334 89
imp 5310 5335
imp 5279 5336
all 5337
= 3886 112
imp 5339 89
all 5340
imp 5341 89
imp 5342 1306
= 113 765
imp 5344 89
all 5345
imp 5346 89
= 1312 1179
imp 3930 1381
imp 5349 89
imp 5350 89
imp 5348 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5347 5365
imp 5366 89
imp 5343 5367
imp 5368 89
= 3886 380
imp 5370 89
all 5371
imp 5372 89
imp 5373 191
= 740 765
imp 5375 89
all 5376
imp 5377 89
= 1912 1179
imp 3930 1951
imp 5380 89
imp 5381 89
imp 5379 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5378 5396
imp 5397 89
imp 5374 5398
imp 5399 89
= 3815 380
imp 5401 89
all 5402
imp 5403 89
imp 5404 216
= 740 1222
imp 5406 89
all 5407
imp 5408 89
= 1912 1648
imp 3861 2010
imp 5411 89
imp 5412 89
imp 5410 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5409 5427
imp 5428 89
imp 5405 5429
imp 5430 89
imp 5400 5431
imp 5369 5432
all 5433
all 5434
spec 2036 127 2351
spec 5435 112 5436
spec 5338 5 5437
spec 5257 1 5438
mp 1723 5439 2351
mp 1793 5440 2351
mp 1867 5166 5441
intro 5442
intro 5443
intro 5444
gen 5445
gen 5446
gen 5447
gen 5448
gen 5449
mp 2083 4958 5450
intro 5451
s 380
+ 5453 1
= 5454 17
imp 5455 89
all 5456
imp 5457 89
imp 5458 191
= 25 380
imp 5460 89
all 5461
imp 5462 89
= 1177 848
= 1046 1923
imp 5465 89
all 5466
imp 5467 89
+ 1928 446
= 17 5469
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
imp 5468 5474
imp 5475 89
imp 5476 89
imp 1920 5477
imp 5478 89
imp 5479 89
imp 258 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 5488 1275
imp 5489 89
imp 5490 89
imp 5464 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5463 5505
imp 5506 89
imp 5459 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
all 5512
imp 2041 5513
all 5514
imp 322 191
imp 5223 89
all 5517
imp 5518 89
= 1177 0
= 1046 245
imp 5521 89
all 5522
imp 5523 89
+ 250 446
= 17 5525
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
imp 5524 5530
imp 5531 89
imp 5532 89
imp 300 5533
imp 5534 89
imp 5535 89
imp 258 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5544 1275
imp 5545 89
imp 5546 89
imp 5520 5547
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
imp 5558 89
all 5559
imp 5560 89
imp 5519 5561
imp 5562 89
imp 5516 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
all 5568
ind 2041
imp 326 1434
imp 216 89
all 5572
imp 5573 89
= 1436 0
imp 5544 1504
imp 5576 89
imp 5577 89
imp 5575 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5574 5592
imp 5593 89
imp 5571 5594
imp 5595 89
spec 5566 0 2351
imp 326 5596
spec 1527 0 2351
spec 5598 1 5599
= 0 1
imp 5601 89
imp 5602 326
imp 97 5603
spec 210 0 2351
spec 5604 1 5605
spec 97 1 2351
mp 97 5606 5607
refl 0
law 5609
subst 191 0 1 2351 5610
mp 191 2351 5611
intro 5612
mp 5602 5608 5613
mp 326 5600 5614
mp 5596 5597 5615
intro 5616
mp 5568 2351 5617
intro 5618
imp 326 1545
imp 5544 1880
imp 5621 89
imp 5622 89
imp 5575 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5574 5637
imp 5638 89
imp 5620 5639
imp 5640 89
spec 5566 51 2351
subst 4463 1 0 2351 4734
spec 1626 0 2351
subst 5641 0 1 5643 5644
mp 5641 5642 5645
intro 5646
mp 5568 2351 5647
intro 5648
mp 192 5619 5649
intro 5650
dne 5651
gen 5652
mp 5569 5570 5653
spec 198 1 2351
mp 192 5655 2351
imp 2114 89
all 5657
imp 5658 89
= 637 17
imp 5660 89
all 5661
imp 5662 89
imp 5663 191
= 25 127
imp 5665 89
all 5666
imp 5667 89
= 1177 597
imp 1348 1275
imp 5670 89
imp 5671 89
imp 5669 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5668 5686
imp 5687 89
imp 5664 5688
imp 5689 89
imp 5690 89
all 5691
= 1046 17
imp 5693 89
all 5694
imp 5695 89
imp 5696 191
= 25 446
imp 5698 89
all 5699
imp 5700 89
= 1177 765
imp 1675 1275
imp 5703 89
imp 5704 89
imp 5702 5705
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
imp 5716 89
all 5717
imp 5718 89
imp 5701 5719
imp 5720 89
imp 5697 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
spec 5726 1 2351
= 1795 127
imp 5728 89
all 5729
imp 5730 89
imp 5731 191
= 128 638
imp 5733 89
all 5734
imp 5735 89
= 1639 1222
imp 1836 2174
imp 5738 89
imp 5739 89
imp 5737 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5736 5754
imp 5755 89
imp 5732 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
= 1046 380
imp 5762 89
all 5763
imp 5764 89
imp 5765 191
= 740 446
imp 5767 89
all 5768
imp 5769 89
= 1912 765
imp 1675 1951
imp 5772 89
imp 5773 89
imp 5771 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 5770 5788
imp 5789 89
imp 5766 5790
imp 5791 89
imp 5792 89
all 5793
imp 3527 89
spec 5795 6 2351
= 3641 446
imp 5797 89
all 5798
imp 5799 89
imp 5800 191
= 2409 848
imp 5802 89
all 5803
imp 5804 89
= 2414 1187
imp 3683 2491
imp 5807 89
imp 5808 89
imp 5806 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 5805 5823
imp 5824 89
imp 5801 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5731 216
imp 1699 1843
imp 5832 89
imp 5833 89
imp 1836 5834
imp 5835 89
imp 5836 89
imp 5737 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
imp 5736 5851
imp 5852 89
imp 5831 5853
imp 5854 89
spec 5828 8 2351
= 3641 5
imp 5857 89
all 5858
imp 5859 89
= 18 0
imp 5860 5861
= 8 848
imp 5863 89
all 5864
imp 5865 89
= 1436 1187
+ 590 446
* 59 5868
= 5869 17
imp 5870 89
imp 1146 5871
imp 5872 89
imp 5873 89
imp 1495 5874
imp 5875 89
imp 5876 89
imp 3683 5877
imp 5878 89
imp 5879 89
imp 5867 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5866 5894
imp 5895 89
imp 5862 5896
imp 5897 89
= 1 127
refl 112
law 5900
subst 5899 112 168 2351 5901
= 1046 112
imp 5903 89
all 5904
imp 5905 89
imp 5906 1306
= 113 446
imp 5908 89
all 5909
imp 5910 89
= 1312 765
imp 1675 1381
imp 5913 89
imp 5914 89
imp 5912 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5911 5929
imp 5930 89
imp 5907 5931
imp 5932 89
= 2403 127
imp 5934 89
all 5935
imp 5936 89
imp 5937 2043
= 128 590
imp 5939 89
all 5940
imp 5941 89
= 1639 798
imp 2439 2357
imp 5944 89
imp 5945 89
imp 5943 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5942 5960
imp 5961 89
imp 5938 5962
imp 5963 89
= 2403 636
imp 5965 89
all 5966
imp 5967 89
imp 5968 191
= 637 590
imp 5970 89
all 5971
imp 5972 89
= 1733 798
imp 2439 1772
imp 5975 89
imp 5976 89
imp 5974 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5973 5991
imp 5992 89
imp 5969 5993
imp 5994 89
= 3641 636
imp 5996 89
all 5997
imp 5998 89
imp 5999 5223
= 637 848
imp 6001 89
all 6002
imp 6003 89
= 1733 1187
imp 1769 5231
imp 6006 89
imp 6007 89
imp 3683 6008
imp 6009 89
imp 6010 89
imp 6005 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 6004 6025
imp 6026 89
imp 6000 6027
imp 6028 89
imp 5995 6029
imp 5964 6030
= 1023 446
imp 6032 89
all 6033
imp 6034 89
imp 6035 1306
= 2409 597
imp 6037 89
all 6038
imp 6039 89
= 2414 1036
imp 1075 2466
imp 6042 89
imp 6043 89
imp 6041 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 6040 6058
imp 6059 89
imp 6036 6060
imp 6061 89
= 1023 638
imp 6063 89
all 6064
imp 6065 89
imp 6066 191
= 1046 597
imp 6068 89
all 6069
imp 6070 89
= 3998 1036
imp 1075 4162
imp 6073 89
imp 6074 89
imp 6072 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 6071 6089
imp 6090 89
imp 6067 6091
imp 6092 89
= 3709 638
imp 6094 89
all 6095
imp 6096 89
imp 6097 216
= 1046 1022
imp 6099 89
all 6100
imp 6101 89
= 3998 1321
imp 4059 1843
imp 6104 89
imp 6105 89
imp 3755 6106
imp 6107 89
imp 6108 89
imp 6103 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 6102 6123
imp 6124 89
imp 6098 6125
imp 6126 89
imp 6093 6127
imp 6062 6128
all 6129
spec 5435 17 5436
spec 6130 5 6131
spec 6031 1 6132
mp 5933 6133 2351
mp 5792 6134 2351
subst 5898 168 112 5902 6135
mp 5855 5856 6136
intro 6137
mp 5830 2351 6138
intro 6139
gen 6140
mp 5794 5796 6141
intro 6142
dne 6143
mp 5761 2351 6144
intro 6145
gen 6146
mp 5692 5727 6147
intro 6148
dne 6149
mp 5659 2351 6150
intro 6151
gen 6152
mp 196 5656 6153
intro 6154
dne 6155
mp 5512 2351 6156
intro 6157
+ 281 1
= 6159 5
imp 6160 89
all 6161
imp 6162 89
imp 6163 1545
= 8 168
imp 6165 89
all 6166
imp 6167 89
= 1436 638
= 1046 3584
imp 6170 89
all 6171
imp 6172 89
+ 3589 446
= 17 6174
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
imp 6173 6179
imp 6180 89
imp 6181 89
imp 3581 6182
imp 6183 89
imp 6184 89
imp 258 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 6193 1880
imp 6194 89
imp 6195 89
imp 6169 6196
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
imp 6207 89
all 6208
imp 6209 89
imp 6168 6210
imp 6211 89
imp 6164 6212
imp 6213 89
spec 5510 51 2351
= 5454 5
imp 6216 89
all 6217
imp 6218 89
imp 6219 1545
= 8 380
imp 6221 89
all 6222
imp 6223 89
= 1436 848
imp 5488 1880
imp 6226 89
imp 6227 89
imp 6225 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 6224 6242
imp 6243 89
imp 6220 6244
imp 6245 89
spec 1626 6 2351
subst 6246 0 1 5643 6247
mp 6214 6215 6248
intro 6249
mp 5512 2351 6250
intro 6251
mp 192 6158 6252
intro 6253
dne 6254
gen 6255
intro 6256
gen 6257
mp 5515 5654 6258
mp 2042 5452 6259
intro 6260
imp 1305 89
= 112 17
imp 6263 89
= 17 112
imp 6265 89
imp 5015 89
= 637 5
imp 6268 89
all 6269
imp 6270 89
imp 6267 6271
imp 710 6272
spec 210 17 2351
spec 6273 112 6274
imp 4909 89
imp 6276 4914
spec 240 112 2351
spec 6277 17 6278
mp 6262 6279 2351
mp 1311 6275 6280
subst 3566 17 112 2351 4440
mp 6263 2351 6282
intro 6283
mp 6266 6281 6284
imp 1799 5861
imp 1769 5874
imp 6287 89
imp 6288 89
imp 1836 6289
imp 6290 89
imp 6291 89
imp 1801 6292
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
imp 642 6306
imp 6307 89
imp 6286 6308
imp 6309 89
imp 1727 1306
imp 1769 1378
imp 6312 89
imp 6313 89
imp 1675 6314
imp 6315 89
imp 6316 89
imp 1734 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 1732 6331
imp 6332 89
imp 6311 6333
imp 6334 89
+ 636 5
= 6336 446
imp 2407 3571
imp 2463 3615
imp 6339 89
imp 6340 89
imp 2439 6341
imp 6342 89
imp 6343 89
imp 2415 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 2413 6358
imp 6359 89
imp 6338 6360
imp 6361 89
= 113 0
imp 4962 6363
* 59 2687
= 6365 17
imp 6366 89
imp 1146 6367
imp 6368 89
imp 6369 89
imp 4059 6370
imp 6371 89
imp 6372 89
imp 3683 6373
imp 6374 89
imp 6375 89
imp 4968 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 4967 6390
imp 6391 89
imp 6364 6392
imp 6393 89
imp 5222 6394
imp 6362 6395
imp 6337 6396
+ 638 17
= 6398 590
imp 6399 5337
all 6400
+ 848 17
= 6402 597
= 3886 597
imp 6404 89
all 6405
imp 6406 89
imp 6407 1306
= 3004 765
imp 6409 89
all 6410
imp 6411 89
= 3009 1179
imp 3930 3073
imp 6414 89
imp 6415 89
imp 6413 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6412 6430
imp 6431 89
imp 6408 6432
imp 6433 89
= 3886 1022
imp 6435 89
all 6436
imp 6437 89
imp 6438 191
= 1023 765
imp 6440 89
all 6441
imp 6442 89
+ 1321 112
= 6444 1179
= 637 3730
imp 6446 89
all 6447
imp 6448 89
+ 3735 127
= 17 6450
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
imp 6449 6455
imp 6456 89
imp 6457 89
imp 3727 6458
imp 6459 89
imp 6460 89
imp 258 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 6469 1272
imp 6470 89
imp 6471 89
imp 3930 6472
imp 6473 89
imp 6474 89
imp 6445 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
imp 6443 6489
imp 6490 89
imp 6439 6491
imp 6492 89
= 3815 1022
imp 6494 89
all 6495
imp 6496 89
imp 6497 216
= 1023 1222
imp 6499 89
all 6500
imp 6501 89
= 6444 1648
imp 6469 1843
imp 6504 89
imp 6505 89
imp 3861 6506
imp 6507 89
imp 6508 89
imp 6503 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6502 6523
imp 6524 89
imp 6498 6525
imp 6526 89
imp 6493 6527
imp 6434 6528
imp 6403 6529
all 6530
all 6531
= 1628 765
= 4084 127
imp 6534 89
all 6535
imp 6536 89
imp 6537 1306
= 128 798
imp 6539 89
all 6540
imp 6541 89
= 1639 1084
imp 4128 1702
imp 6544 89
imp 6545 89
imp 6543 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6542 6560
imp 6561 89
imp 6538 6562
imp 6563 89
= 4084 636
imp 6565 89
all 6566
imp 6567 89
imp 6568 191
= 637 798
imp 6570 89
all 6571
imp 6572 89
= 1733 1084
imp 4128 1772
imp 6575 89
imp 6576 89
imp 6574 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6573 6591
imp 6592 89
imp 6569 6593
imp 6594 89
= 3988 636
imp 6596 89
all 6597
imp 6598 89
imp 6599 216
= 637 1187
imp 6601 89
all 6602
imp 6603 89
= 1733 1085
imp 4035 1846
imp 6606 89
imp 6607 89
imp 6605 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6604 6622
imp 6623 89
imp 6600 6624
imp 6625 89
imp 6595 6626
imp 6564 6627
imp 6533 6628
all 6629
all 6630
all 6631
spec 1874 127 2351
spec 6632 112 6633
spec 6532 1 6634
spec 6401 17 6635
spec 6397 5 6636
mp 1908 6637 2351
mp 2378 6638 2351
mp 6335 6639 2351
mp 6310 2351 6640
intro 6641
gen 6642
mp 1910 6285 6643
intro 6644
dne 6645
mp 2031 2351 6646
intro 6647
imp 1799 191
imp 1836 1772
imp 6650 89
imp 6651 89
imp 1801 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 642 6666
imp 6667 89
imp 6649 6668
imp 6669 89
= 1 18
= 13 51
= 1 17
= 740 112
imp 6674 89
all 6675
imp 6676 89
imp 6677 1545
= 113 112
imp 6679 89
all 6680
imp 6681 89
= 1312 590
imp 1372 1602
imp 6684 89
imp 6685 89
imp 1214 6686
imp 6687 89
imp 6688 89
imp 6683 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 6682 6703
imp 6704 89
imp 6678 6705
imp 6706 89
imp 6677 1306
imp 1214 1381
imp 6709 89
imp 6710 89
imp 6683 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 6682 6725
imp 6726 89
imp 6708 6727
imp 6728 89
= 637 127
imp 6730 89
all 6731
imp 6732 89
imp 6733 2043
= 128 127
imp 6735 89
all 6736
imp 6737 89
= 1639 597
imp 1348 2357
imp 6740 89
imp 6741 89
imp 6739 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
imp 6738 6756
imp 6757 89
imp 6734 6758
imp 6759 89
imp 6733 191
imp 1348 2174
imp 6762 89
imp 6763 89
imp 6739 6764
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
imp 6738 6778
imp 6779 89
imp 6761 6780
imp 6781 89
imp 6782 2349
imp 6760 6783
= 1046 446
imp 6785 89
all 6786
imp 6787 89
imp 6788 1306
= 2409 446
imp 6790 89
all 6791
imp 6792 89
= 2414 765
imp 1675 2466
imp 6795 89
imp 6796 89
imp 6794 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6793 6811
imp 6812 89
imp 6789 6813
imp 6814 89
imp 6788 191
imp 1675 2491
imp 6817 89
imp 6818 89
imp 6794 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 6793 6833
imp 6834 89
imp 6816 6835
imp 6836 89
imp 6837 104
imp 6815 6838
all 6839
= 2403 112
imp 6841 89
all 6842
imp 6843 89
imp 6844 1306
= 113 590
imp 6846 89
all 6847
imp 6848 89
= 1312 798
imp 2439 1381
imp 6851 89
imp 6852 89
imp 6850 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6849 6867
imp 6868 89
imp 6845 6869
imp 6870 89
imp 6844 191
imp 2439 1406
imp 6873 89
imp 6874 89
imp 6850 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6849 6889
imp 6890 89
imp 6872 6891
imp 6892 89
imp 6893 104
imp 6871 6894
all 6895
all 6896
spec 1432 17 2351
spec 6897 17 6898
spec 6840 5 6899
spec 6784 51 6900
imp 2581 2043
imp 1572 2357
imp 6903 89
imp 6904 89
imp 2583 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 710 6919
imp 6920 89
imp 6902 6921
imp 6922 89
subst 6923 112 17 2351 2351
mp 6729 6901 6924
spec 1901 17 2351
mp 6707 6925 6926
refl 5
law 6928
subst 6673 5 51 6927 6929
= 313 51
imp 1793 191
imp 1727 6932
imp 3525 191
imp 3498 6934
all 6935
spec 1300 112 2351
spec 6936 168 6937
spec 6933 1 6938
= 7 636
imp 6940 89
all 6941
imp 6942 89
subst 5899 112 17 2351 5901
spec 92 168 2351
subst 6943 17 112 6944 6945
mp 1906 6939 6946
mp 1972 6947 2351
subst 4463 1 0 6948 4734
add0 51
law 6950
subst 6931 0 1 6949 6951
subst 6672 51 5 6930 6952
refl 8
law 6954
subst 6671 8 51 6953 6955
imp 6943 1545
= 1733 127
imp 1769 1602
imp 6959 89
imp 6960 89
imp 1572 6961
imp 6962 89
imp 6963 89
imp 6958 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6271 6978
imp 6979 89
imp 6957 6980
imp 6981 89
= 380 193
refl 168
law 6984
subst 6983 17 112 6944 6985
spec 1901 168 2351
subst 6982 168 380 6986 6987
subst 6670 51 8 6956 6988
mp 2031 2351 6989
intro 6990
mp 6264 6648 6991
intro 6992
dne 6993
mp 2031 2351 6994
intro 6995
= 13 0
imp 2400 191
imp 1633 6998
spec 6936 17 6937
spec 6999 5 7000
mp 1305 7001 2351
mp 1402 7002 2351
subst 6673 5 0 7003 6929
= 2 0
= 113 380
imp 7006 89
all 7007
imp 7008 89
imp 710 4909
imp 1633 7010
= 2403 5
imp 7012 89
all 7013
imp 7014 89
imp 108 7015
imp 3498 7016
all 7017
spec 125 380 2351
spec 7018 17 7019
spec 7011 168 7020
mp 1305 7021 2351
spec 102 17 2351
mp 7009 7022 7023
mp 1906 6939 7024
mp 1972 7025 2351
subst 4463 1 0 7026 4734
add0 0
law 7028
subst 7005 0 1 7027 7029
subst 6997 0 5 7004 7030
subst 6671 8 0 7031 6955
imp 4698 1434
imp 1836 1504
imp 7034 89
imp 7035 89
imp 4704 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 4703 7050
imp 7051 89
imp 7033 7052
imp 7053 89
imp 4698 7054
spec 1527 380 2351
spec 7055 168 7056
= 1795 6
imp 7058 89
all 7059
imp 7060 89
imp 4909 7061
spec 175 380 2351
spec 7062 17 7063
mp 1305 7064 2351
mp 1977 7057 7065
subst 6670 0 8 7032 7066
mp 2031 2351 7067
intro 7068
mp 6262 6996 7069
intro 7070
dne 7071
intro 7072
intro 7073
gen 7074
gen 7075
gen 7076
gen 7077
mp 2037 6261 7078
intro 7079
spec 892 1 2351
= 169 17
imp 7082 89
all 7083
imp 7084 89
imp 7085 1545
= 25 17
imp 7087 89
all 7088
imp 7089 89
= 1177 446
imp 1249 1602
imp 7092 89
imp 7093 89
imp 1461 7094
imp 7095 89
imp 7096 89
imp 7091 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 7090 7111
imp 7112 89
imp 7086 7113
imp 7114 89
* 52 51
= 7116 1
+ 5 0
= 7118 5
= 3449 17
= 1597 5
imp 7121 6707
imp 917 7122
imp 1016 7123
imp 1016 7124
imp 7120 7125
= 2605 112
= 1046 1121
imp 7128 89
all 7129
imp 7130 89
+ 1126 446
= 17 7132
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 7131 7137
imp 7138 89
imp 7139 89
imp 1119 7140
imp 7141 89
imp 7142 89
imp 258 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
= 637 1121
imp 7152 89
all 7153
imp 7154 89
+ 1126 127
= 17 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7155 7161
imp 7162 89
imp 7163 89
imp 1119 7164
imp 7165 89
imp 7166 89
imp 258 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
imp 6733 1545
imp 1699 1602
imp 7177 89
imp 7178 89
imp 1348 7179
imp 7180 89
imp 7181 89
imp 6739 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 6738 7196
imp 7197 89
imp 7176 7198
imp 7199 89
imp 1598 7200
imp 917 7201
imp 7175 7202
imp 7151 7203
imp 7127 7204
all 7205
= 2274 127
imp 6788 1545
imp 2463 1602
imp 7209 89
imp 7210 89
imp 1675 7211
imp 7212 89
imp 7213 89
imp 6794 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 6793 7228
imp 7229 89
imp 7208 7230
imp 7231 89
imp 1598 7232
imp 917 7233
imp 1495 7234
imp 1572 7235
imp 7207 7236
all 7237
all 7238
= 2403 590
imp 7240 89
all 7241
imp 7242 89
imp 7243 1545
= 1030 590
imp 7245 89
all 7246
imp 7247 89
= 1035 798
imp 1112 1602
imp 7250 89
imp 7251 89
imp 2439 7252
imp 7253 89
imp 7254 89
imp 7249 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
imp 7248 7269
imp 7270 89
imp 7244 7271
imp 7272 89
imp 1598 7273
imp 1146 7274
imp 1249 7275
imp 1461 7276
imp 7091 7277
all 7278
all 7279
all 7280
= 1023 597
imp 7282 89
all 7283
imp 7284 89
imp 7285 1028
= 3004 597
imp 7287 89
all 7288
imp 7289 89
= 3009 1036
imp 3070 1152
imp 7292 89
imp 7293 89
imp 1075 7294
imp 7295 89
imp 7296 89
imp 7291 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7290 7311
imp 7312 89
imp 7286 7313
imp 7314 89
imp 1251 7315
imp 1146 7316
imp 1372 7317
imp 1214 7318
imp 6683 7319
all 7320
all 7321
all 7322
all 7323
= 3886 590
imp 7325 89
all 7326
imp 7327 89
imp 7328 1028
= 1030 765
imp 7330 89
all 7331
imp 7332 89
= 1035 1179
imp 3930 1155
imp 7335 89
imp 7336 89
imp 7334 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 7333 7351
imp 7352 89
imp 7329 7353
imp 7354 89
imp 1251 7355
imp 1146 7356
imp 1249 7357
imp 1348 7358
imp 5669 7359
all 7360
all 7361
all 7362
all 7363
all 7364
spec 1539 5 2351
spec 7365 5 7366
spec 7324 51 7367
spec 7281 0 7368
spec 7239 1 7369
spec 7206 1 7370
spec 7126 51 7371
add0 5
law 7373
mp 7119 7372 7374
mp 847 7375 2351
mp 847 7376 2351
mp 312 7377 2351
* 5 51
* 7379 51
= 7380 1
spec 53 1 2351
= 7380 52
refl 7116
law 7384
subst 7383 52 1 7382 7385
subst 7381 52 1 7382 7386
mp 7117 7378 7387
mp 7115 2351 7388
intro 7389
gen 7390
mp 891 7081 7391
intro 7392
dne 7393
gen 7394
mp 1902 7080 7395
intro 7396
= 740 1224
imp 7398 89
all 7399
imp 7400 89
+ 1229 112
= 17 7402
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
imp 7401 7407
imp 7408 89
imp 7409 89
imp 1221 7410
imp 7411 89
imp 7412 89
imp 258 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
all 7422
spec 892 127 2351
imp 4962 5861
imp 4059 5874
imp 7426 89
imp 7427 89
imp 3683 7428
imp 7429 89
imp 7430 89
imp 4968 7431
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 4967 7445
imp 7446 89
imp 7425 7447
imp 7448 89
+ 112 17
= 7450 0
imp 5021 7451
+ 597 590
* 59 7453
= 7454 17
imp 7455 89
imp 1146 7456
imp 7457 89
imp 7458 89
imp 5052 7459
imp 7460 89
imp 7461 89
imp 3755 7462
imp 7463 89
imp 7464 89
imp 5028 7465
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 5026 7479
imp 7480 89
imp 7452 7481
imp 7482 89
imp 6497 5575
+ 765 597
* 59 7485
= 7486 17
imp 7487 89
imp 1146 7488
imp 7489 89
imp 7490 89
imp 6469 7491
imp 7492 89
imp 7493 89
imp 3861 7494
imp 7495 89
imp 7496 89
imp 6503 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 6502 7511
imp 7512 89
imp 7484 7513
imp 7514 89
* 638 1
* 1120 7516
* 7517 1436
* 1022 17
= 7518 7519
* 1222 112
s 7521
+ 7522 1
= 7523 3584
imp 7524 89
all 7525
imp 7526 89
+ 3589 7521
= 17 7528
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
imp 7527 7533
imp 7534 89
imp 7535 89
imp 3581 7536
imp 7537 89
imp 7538 89
imp 258 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
* 1187 127
s 7548
+ 7549 1
= 7550 1923
imp 7551 89
all 7552
imp 7553 89
+ 1928 7548
= 17 7555
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
imp 7554 7560
imp 7561 89
imp 7562 89
imp 1920 7563
imp 7564 89
imp 7565 89
imp 258 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
* 1321 446
s 7575
+ 7576 1
= 7577 1744
imp 7578 89
all 7579
imp 7580 89
+ 1749 7575
= 17 7582
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
imp 7581 7587
imp 7588 89
imp 7589 89
imp 1741 7590
imp 7591 89
imp 7592 89
imp 258 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
+ 848 638
= 7602 1022
+ 1022 848
= 7604 1222
* 1648 590
s 7606
+ 7607 1
= 7608 1811
imp 7609 89
all 7610
imp 7611 89
+ 1816 7606
= 17 7613
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
imp 7612 7618
imp 7619 89
imp 7620 89
imp 1808 7621
imp 7622 89
imp 7623 89
imp 258 7624
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
all 7630
imp 7631 89
= 740 1923
imp 7633 89
all 7634
imp 7635 89
+ 1928 112
= 17 7637
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
imp 7636 7642
imp 7643 89
imp 7644 89
imp 1920 7645
imp 7646 89
imp 7647 89
imp 258 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
* 7519 1
* 7657 1837
= 7658 7521
= 3988 1222
imp 7660 89
all 7661
imp 7662 89
= 1837 0
imp 7663 7664
= 3886 1187
imp 7666 89
all 7667
imp 7668 89
+ 1648 112
= 7670 1085
= 637 3836
imp 7672 89
all 7673
imp 7674 89
+ 3841 127
= 17 7676
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
imp 7675 7681
imp 7682 89
imp 7683 89
imp 3833 7684
imp 7685 89
imp 7686 89
imp 258 7687
imp 7688 89
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
+ 798 765
* 59 7696
= 7697 17
imp 7698 89
imp 1146 7699
imp 7700 89
imp 7701 89
imp 7695 7702
imp 7703 89
imp 7704 89
imp 4035 7705
imp 7706 89
imp 7707 89
imp 7671 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 7669 7722
imp 7723 89
imp 7665 7724
imp 7725 89
imp 7659 7726
imp 7656 7727
imp 7601 7728
imp 7632 7729
imp 7605 7730
+ 1222 1022
= 7732 1187
* 1085 597
s 7734
+ 7735 1
= 7736 3658
imp 7737 89
all 7738
imp 7739 89
+ 3663 7734
= 17 7741
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
imp 7740 7746
imp 7747 89
imp 7748 89
imp 3655 7749
imp 7750 89
imp 7751 89
imp 258 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
= 740 1744
imp 7761 89
all 7762
imp 7763 89
+ 1749 112
= 17 7765
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
imp 7764 7770
imp 7771 89
imp 7772 89
imp 1741 7773
imp 7774 89
imp 7775 89
imp 258 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
= 5869 7548
= 4189 1187
imp 7786 89
all 7787
imp 7788 89
= 5868 0
imp 7789 7790
= 4084 1321
imp 7792 89
all 7793
imp 7794 89
+ 1085 112
= 7796 1048
= 637 4010
imp 7798 89
all 7799
imp 7800 89
+ 4015 127
= 17 7802
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
imp 7801 7807
imp 7808 89
imp 7809 89
imp 4007 7810
imp 7811 89
imp 7812 89
imp 258 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
+ 1036 798
* 59 7822
= 7823 17
imp 7824 89
imp 1146 7825
imp 7826 89
imp 7827 89
imp 7821 7828
imp 7829 89
imp 7830 89
imp 4236 7831
imp 7832 89
imp 7833 89
imp 7797 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7795 7848
imp 7849 89
imp 7791 7850
imp 7851 89
imp 7785 7852
imp 7784 7853
imp 4059 7854
imp 7760 7855
imp 7733 7856
all 7857
+ 1187 1222
= 7859 1321
= 740 1811
imp 7861 89
all 7862
imp 7863 89
+ 1816 112
= 17 7865
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
imp 7864 7870
imp 7871 89
imp 7872 89
imp 1808 7873
imp 7874 89
imp 7875 89
imp 258 7876
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
+ 1809 1
= 7885 1321
imp 7886 89
all 7887
imp 7888 89
= 7453 0
imp 7889 7890
= 4258 1648
imp 7892 89
all 7893
imp 7894 89
+ 1048 112
= 7896 3648
v n19
s 7898
= 169 7899
imp 7900 89
all 7901
imp 7902 89
imp 7903 297
all 7904
all 7905
s 4000
* 7907 5
s 7908
= 1046 7909
imp 7910 89
all 7911
imp 7912 89
* 1 7909
+ 7914 446
= 17 7915
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
imp 7913 7920
imp 7921 89
imp 7922 89
imp 7906 7923
imp 7924 89
imp 7925 89
imp 258 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
= 637 4211
imp 7935 89
all 7936
imp 7937 89
+ 4216 127
= 17 7939
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
imp 7938 7944
imp 7945 89
imp 7946 89
imp 4208 7947
imp 7948 89
imp 7949 89
imp 258 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
+ 1179 1036
* 59 7959
= 7960 17
imp 7961 89
imp 1146 7962
imp 7963 89
imp 7964 89
imp 7958 7965
imp 7966 89
imp 7967 89
imp 7934 7968
imp 7969 89
imp 7970 89
imp 7897 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 7895 7985
imp 7986 89
imp 7891 7987
imp 7988 89
imp 7455 7989
imp 7884 7990
imp 5052 7991
imp 3755 7992
imp 7860 7993
all 7994
all 7995
+ 3656 1
= 7997 1648
imp 7998 89
all 7999
imp 8000 89
= 7485 0
imp 8001 8002
+ 1648 1
= 8004 1085
imp 8005 89
all 8006
imp 8007 89
+ 3648 112
= 8009 3720
v n20
s 8011
= 169 8012
imp 8013 89
all 8014
imp 8015 89
imp 8016 297
all 8017
all 8018
s 4201
* 8020 5
s 8021
= 1046 8022
imp 8023 89
all 8024
imp 8025 89
* 1 8022
+ 8027 446
= 17 8028
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
imp 8026 8033
imp 8034 89
imp 8035 89
imp 8019 8036
imp 8037 89
imp 8038 89
imp 258 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
= 637 7909
imp 8048 89
all 8049
imp 8050 89
+ 7914 127
= 17 8052
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
imp 8051 8057
imp 8058 89
imp 8059 89
imp 7906 8060
imp 8061 89
imp 8062 89
imp 258 8063
imp 8064 89
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
+ 1084 1179
* 59 8072
= 8073 17
imp 8074 89
imp 1146 8075
imp 8076 89
imp 8077 89
imp 8071 8078
imp 8079 89
imp 8080 89
imp 8047 8081
imp 8082 89
imp 8083 89
imp 8010 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 8008 8098
imp 8099 89
imp 8003 8100
imp 8101 89
imp 7487 8102
imp 1146 8103
imp 6469 8104
imp 3861 8105
imp 6503 8106
all 8107
all 8108
all 8109
+ 3728 1
= 8111 1085
imp 8112 89
all 8113
imp 8114 89
imp 8115 1028
+ 1085 1
= 8117 1048
imp 8118 89
all 8119
imp 8120 89
+ 3720 112
= 8122 3826
v n21
s 8124
= 169 8125
imp 8126 89
all 8127
imp 8128 89
imp 8129 297
all 8130
all 8131
s 7899
* 8133 5
s 8134
= 1046 8135
imp 8136 89
all 8137
imp 8138 89
* 1 8135
+ 8140 446
= 17 8141
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
imp 8139 8146
imp 8147 89
imp 8148 89
imp 8132 8149
imp 8150 89
imp 8151 89
imp 258 8152
imp 8153 89
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
= 637 8022
imp 8161 89
all 8162
imp 8163 89
+ 8027 127
= 17 8165
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
imp 8164 8170
imp 8171 89
imp 8172 89
imp 8019 8173
imp 8174 89
imp 8175 89
imp 258 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
imp 8184 1152
imp 8185 89
imp 8186 89
imp 8160 8187
imp 8188 89
imp 8189 89
imp 8123 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 8121 8204
imp 8205 89
imp 8116 8206
imp 8207 89
imp 1251 8208
imp 1146 8209
imp 7695 8210
imp 4035 8211
imp 7671 8212
all 8213
all 8214
all 8215
all 8216
= 1177 1048
+ 3834 1
= 8219 590
imp 8220 89
all 8221
imp 8222 89
imp 8223 1028
= 1030 3648
imp 8225 89
all 8226
imp 8227 89
= 1035 4000
v n22
s 8230
= 169 8231
imp 8232 89
all 8233
imp 8234 89
imp 8235 297
all 8236
all 8237
s 8012
* 8239 5
s 8240
= 1046 8241
imp 8242 89
all 8243
imp 8244 89
* 1 8241
+ 8246 446
= 17 8247
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
imp 8245 8252
imp 8253 89
imp 8254 89
imp 8238 8255
imp 8256 89
imp 8257 89
imp 258 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 8266 1155
imp 8267 89
imp 8268 89
imp 8229 8269
imp 8270 89
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
all 8281
imp 8282 89
imp 8228 8283
imp 8284 89
imp 8224 8285
imp 8286 89
imp 1251 8287
imp 1146 8288
imp 1249 8289
imp 4236 8290
imp 8218 8291
all 8292
all 8293
all 8294
all 8295
all 8296
spec 1539 1022 2351
spec 8297 848 8298
spec 8217 1436 8299
spec 8110 638 8300
spec 7996 7519 8301
spec 7858 1120 8302
spec 7731 7516 8303
= 7604 1
+ 848 446
s 8306
+ 1022 590
s 8308
= 8309 193
refl 8307
law 8311
subst 8310 8306 597 2351 8312
+ 446 590
+ 51 8314
+ 51 8315
= 1 8309
= 8309 1
+ 8315 51
+ 590 597
+ 51 8320
+ 8321 51
= 8322 1
+ 8314 51
+ 51 8324
+ 8320 51
+ 51 8326
= 8327 313
= 8326 1
+ 51 590
+ 446 8330
spec 3430 590 3436
+ 446 3370
+ 597 51
+ 590 8334
= 8335 1030
+ 1 597
= 3004 8337
spec 15 590 2351
spec 8338 51 8339
refl 8333
law 8341
subst 8336 3370 8330 8340 8342
+ 8320 1
+ 590 3004
= 8344 8345
+ 597 5
+ 8347 1
= 8348 3431
all 8349
spec 23 446 2351
spec 8350 590 8351
spec 8346 51 8352
subst 8329 8333 8331 8343 8353
subst 8329 8331 8315 8332 8354
refl 8325
law 8356
subst 8328 8324 8315 8355 8357
+ 8321 1
+ 51 8344
= 8359 8360
+ 51 5
+ 8362 1
+ 51 8
= 8363 8364
all 8365
spec 23 51 2351
spec 8366 8314 8367
spec 8361 51 8368
subst 8323 8325 8316 8358 8369
s 8315
= 1 8322
+ 8315 0
s 8373
+ 8321 0
s 8375
= 8376 193
add0 8315
law 8378
refl 8374
law 8380
subst 8377 8373 8315 8379 8381
addS 8315 0
law 8383
subst 8323 8374 8371 8382 8384
refl 8319
law 8386
subst 8372 8319 8371 8385 8387
= 8308 1
+ 8330 446
+ 51 597
+ 8391 590
= 8392 1
+ 51 5868
+ 51 7453
= 8395 313
spec 8338 446 8339
refl 8394
law 8398
subst 8396 5868 8314 8397 8399
+ 8391 1
+ 51 3004
= 8401 8402
spec 8366 590 8367
spec 8403 446 8404
subst 8393 8394 8315 8400 8405
= 8308 3373
= 1022 1
= 1 8334
= 8334 1
+ 590 0
s 8411
s 2286
= 8413 193
add0 590
law 8415
refl 8412
law 8417
subst 8414 8411 590 8416 8418
addS 590 0
law 8420
subst 8410 8412 848 8419 8421
refl 3370
law 8423
subst 8409 3370 848 8422 8424
subst 8408 3370 8330 8340 8425
refl 8306
law 8427
subst 8407 848 8330 8426 8428
subst 8389 8390 8315 8406 8429
subst 8310 8306 8315 8430 8312
subst 8318 8371 8319 8388 8431
subst 8318 8319 8316 8370 8432
subst 8317 8307 8316 8433 8312
+ 8330 3356
+ 8391 8330
= 8436 1
+ 590 3356
+ 51 8438
+ 597 8330
+ 51 8440
= 8441 313
= 8440 1
+ 597 313
= 8444 8402
+ 765 8
+ 765 1
+ 5 8447
= 8446 8448
all 8449
spec 34 590 2351
spec 8450 51 8451
spec 8445 446 8452
subst 8443 8394 8315 8400 8453
refl 8439
law 8455
subst 8442 8438 8315 8454 8456
spec 8403 3356 8404
subst 8437 8439 8316 8457 8458
+ 8330 638
+ 8391 848
= 8461 8401
= 848 1
= 1 3370
= 3370 1
+ 446 0
s 8466
= 8412 193
add0 446
law 8469
refl 8467
law 8471
subst 8468 8466 446 8470 8472
addS 446 0
law 8474
subst 8465 8467 638 8473 8475
refl 3368
law 8477
subst 8464 3368 638 8476 8478
subst 8463 3368 3356 3376 8479
refl 8460
law 8481
subst 8462 638 3356 8480 8482
+ 1 848
= 7604 8484
refl 7602
law 8486
subst 8485 848 8330 8426 8487
subst 8305 8460 8435 8483 8488
subst 8305 8435 8316 8459 8489
subst 8305 8316 8307 8434 8490
subst 8305 8307 1022 8313 8491
mp 7603 8304 8492
= 740 1650
imp 8494 89
all 8495
imp 8496 89
+ 1655 112
= 17 8498
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
imp 8497 8503
imp 8504 89
imp 8505 89
imp 1647 8506
imp 8507 89
imp 8508 89
imp 258 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
* 1648 112
s 8518
+ 8519 1
= 8520 1811
imp 8521 89
all 8522
imp 8523 89
+ 1816 8518
= 17 8525
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
imp 8524 8530
imp 8531 89
imp 8532 89
imp 1808 8533
imp 8534 89
imp 8535 89
imp 258 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 8517 8544
spec 888 597 2351
spec 8545 17 8546
mp 1348 8547 2351
mp 7601 8493 8548
= 740 1323
imp 8550 89
all 8551
imp 8552 89
+ 1328 112
= 17 8554
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
imp 8553 8559
imp 8560 89
imp 8561 89
imp 1320 8562
imp 8563 89
imp 8564 89
imp 258 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
* 1321 112
s 8574
+ 8575 1
= 8576 1744
imp 8577 89
all 8578
imp 8579 89
+ 1749 8574
= 17 8581
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
imp 8580 8586
imp 8587 89
imp 8588 89
imp 1741 8589
imp 8590 89
imp 8591 89
imp 258 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
imp 8573 8600
spec 888 590 2351
spec 8601 5 8602
mp 1372 8603 2351
mp 7574 8549 8604
= 740 1189
imp 8606 89
all 8607
imp 8608 89
+ 1194 112
= 17 8610
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
imp 8609 8615
imp 8616 89
imp 8617 89
imp 1186 8618
imp 8619 89
imp 8620 89
imp 258 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
all 8627
imp 8628 89
* 1187 112
s 8630
+ 8631 1
= 8632 1923
imp 8633 89
all 8634
imp 8635 89
+ 1928 8630
= 17 8637
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
imp 8636 8642
imp 8643 89
imp 8644 89
imp 1920 8645
imp 8646 89
imp 8647 89
imp 258 8648
imp 8649 89
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
imp 8629 8656
spec 888 446 2351
spec 8657 1 8658
mp 7421 8659 2351
mp 7547 8605 8660
* 7519 1120
* 8662 1837
= 8663 1
* 5 7516
* 8665 127
* 848 8666
* 1120 1
* 8668 112
* 638 8669
+ 8667 8670
* 17 1120
* 8672 446
* 1022 8673
* 7519 5
* 8675 127
* 848 8676
+ 8674 8677
= 8678 1
* 848 17
* 638 17
+ 8680 8681
* 1022 112
* 848 112
+ 8683 8684
* 193 112
= 8685 8686
= 1 765
= 1 8308
subst 8689 8306 597 2351 8428
refl 597
law 8691
subst 8688 597 8306 8690 8692
= 8685 1
* 17 446
* 17 590
+ 8695 8696
+ 17 8697
+ 17 8698
* 8307 17
* 8309 112
= 1 8701
= 8701 1
* 8316 17
+ 51 8321
* 8705 112
= 8706 1
* 51 17
* 8315 17
+ 8708 8709
* 51 112
* 8321 112
+ 8711 8712
= 8713 1
+ 17 8709
+ 112 8712
= 8716 113
= 8712 1
* 8314 17
+ 8708 8719
* 8320 112
+ 8711 8721
= 8722 1
+ 17 8719
+ 112 8721
= 8725 113
= 8721 1
* 446 17
* 590 17
+ 8728 8729
* 590 112
* 597 112
+ 8731 8732
= 8733 1
+ 8695 8729
* 112 590
+ 8736 8732
+ 8736 1
= 8737 8738
* 597 1
* 1 597
= 8740 8741
spec 66 590 2351
spec 8742 17 8743
refl 8735
law 8745
subst 8739 8729 8696 8744 8746
+ 1 8732
= 8733 8748
* 590 1
* 1 590
= 8750 8751
spec 66 446 2351
spec 8752 17 8753
refl 8730
law 8755
subst 8749 8728 8695 8754 8756
subst 8734 8735 8697 8747 8757
* 8320 1
+ 8750 8740
= 8759 8760
* 8347 1
+ 8740 59
= 8762 8763
all 8764
spec 80 446 2351
spec 8765 590 8766
spec 8761 17 8767
subst 8727 8730 8697 8758 8768
refl 8724
law 8770
subst 8726 8719 8697 8769 8771
+ 1 8721
= 8722 8773
spec 56 17 2351
refl 8720
law 8776
subst 8774 8708 17 8775 8777
subst 8723 8724 8698 8772 8778
* 8321 1
+ 55 8759
= 8780 8781
* 8362 1
+ 55 59
= 8783 8784
all 8785
spec 80 51 2351
spec 8786 8314 8787
spec 8782 17 8788
subst 8718 8720 8698 8779 8789
refl 8715
law 8791
subst 8717 8709 8698 8790 8792
+ 1 8712
= 8713 8794
refl 8710
law 8796
subst 8795 8708 17 8775 8797
subst 8714 8715 8699 8793 8798
* 8705 1
+ 55 8780
= 8800 8801
spec 8786 8315 8787
spec 8802 17 8803
subst 8707 8710 8699 8799 8804
* 1 112
= 8701 8806
refl 8700
law 8808
subst 8807 8307 8316 8433 8809
subst 8703 8704 8699 8805 8810
subst 8702 8700 8699 8811 8809
+ 17 8696
+ 17 8695
+ 8813 8814
* 112 597
+ 112 8816
+ 112 8736
+ 8817 8818
= 8819 1
+ 8696 8814
+ 17 8821
+ 8816 8818
+ 112 8823
= 8824 113
= 8823 1
+ 8696 8695
+ 17 8827
+ 8816 8736
+ 112 8829
= 8830 113
+ 8816 1
+ 1 8816
= 8832 8833
spec 15 8696 2351
spec 8834 8695 8835
refl 8828
law 8837
subst 8831 8827 8697 8836 8838
+ 8816 113
+ 112 8832
= 8840 8841
* 127 765
+ 8843 8
+ 8843 1
+ 5 8845
= 8844 8846
all 8847
spec 34 8696 2351
spec 8848 17 8849
spec 8842 8695 8850
subst 8826 8828 8698 8839 8851
refl 8822
law 8853
subst 8825 8821 8698 8852 8854
+ 8817 1
= 8856 8841
spec 3385 8696 3386
spec 8857 8814 8858
subst 8820 8822 8699 8855 8859
+ 8813 8681
+ 8817 8684
= 8862 8856
= 8684 1
* 3356 17
* 8330 112
= 8866 1
+ 8708 8728
+ 8711 8731
= 8869 1
+ 17 8728
+ 112 8731
= 8872 113
refl 8871
law 8874
subst 8873 8728 8695 8754 8875
+ 1 8731
= 8869 8877
refl 8868
law 8879
subst 8878 8708 17 8775 8880
subst 8870 8871 8814 8876 8881
* 8330 1
+ 55 8750
= 8883 8884
spec 8786 446 8787
spec 8885 17 8886
subst 8867 8868 8814 8882 8887
= 8684 8806
refl 8681
law 8890
subst 8889 638 3356 8480 8891
subst 8864 8865 8814 8888 8892
refl 8861
law 8894
subst 8863 8681 8814 8893 8895
+ 1 8684
= 8685 8897
= 8683 1
* 8330 17
* 8391 112
= 8901 1
+ 8708 8729
+ 8711 8732
= 8904 1
+ 17 8729
+ 112 8732
= 8907 113
refl 8906
law 8909
subst 8908 8729 8696 8744 8910
= 8904 8748
refl 8903
law 8913
subst 8912 8708 17 8775 8914
subst 8905 8906 8813 8911 8915
* 8391 1
+ 55 8740
= 8917 8918
spec 8786 590 8787
spec 8919 17 8920
subst 8902 8903 8813 8916 8921
= 8683 8806
refl 8680
law 8924
subst 8923 848 8330 8426 8925
subst 8899 8900 8813 8922 8926
refl 8682
law 8928
subst 8898 8680 8813 8927 8929
subst 8694 8861 8815 8896 8930
subst 8694 8815 8699 8860 8931
subst 8694 8699 8700 8812 8932
subst 8687 8306 597 8693 8933
* 1022 1
+ 8935 8677
= 8936 8685
= 1 8673
+ 590 638
= 8939 597
imp 6407 1028
imp 3930 7294
imp 8942 89
imp 8943 89
imp 6413 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
all 8956
imp 8957 89
imp 6412 8958
imp 8959 89
imp 8941 8960
imp 8961 89
= 4084 765
imp 8963 89
all 8964
imp 8965 89
= 446 0
imp 8966 8967
= 8447 798
imp 8969 89
all 8970
imp 8971 89
+ 1179 112
= 8973 1084
= 637 3905
imp 8975 89
all 8976
imp 8977 89
+ 3910 127
= 17 8979
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
imp 8978 8984
imp 8985 89
imp 8986 89
imp 3903 8987
imp 8988 89
imp 8989 89
imp 258 8990
imp 8991 89
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
* 59 798
= 8999 17
imp 9000 89
imp 1146 9001
imp 9002 89
imp 9003 89
imp 8998 9004
imp 9005 89
imp 9006 89
imp 4128 9007
imp 9008 89
imp 9009 89
imp 8974 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 8972 9024
imp 9025 89
imp 8968 9026
imp 9027 89
+ 597 848
= 9029 765
= 2403 1650
imp 9031 89
all 9032
imp 9033 89
+ 1655 590
= 17 9035
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
imp 9034 9040
imp 9041 89
imp 9042 89
imp 1647 9043
imp 9044 89
imp 9045 89
imp 258 9046
imp 9047 89
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
all 9052
imp 9053 89
* 70 446
= 9055 112
imp 7656 9056
imp 1348 9057
imp 9054 9058
imp 9030 9059
imp 9028 9060
= 4258 798
imp 9062 89
all 9063
imp 9064 89
= 590 0
imp 9065 9066
+ 798 1
= 9068 1036
imp 9069 89
all 9070
imp 9071 89
+ 1084 112
= 9073 1047
= 637 4103
imp 9075 89
all 9076
imp 9077 89
+ 4108 127
= 17 9079
imp 9080 89
all 9081
imp 9082 89
imp 9083 89
imp 9078 9084
imp 9085 89
imp 9086 89
imp 4101 9087
imp 9088 89
imp 9089 89
imp 258 9090
imp 9091 89
imp 9092 89
all 9093
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
* 59 1036
= 9099 17
imp 9100 89
imp 1146 9101
imp 9102 89
imp 9103 89
imp 9098 9104
imp 9105 89
imp 9106 89
imp 4302 9107
imp 9108 89
imp 9109 89
imp 9074 9110
imp 9111 89
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
imp 9072 9124
imp 9125 89
imp 9067 9126
imp 9127 89
+ 765 1022
= 9129 798
= 1023 1087
imp 9131 89
all 9132
imp 9133 89
+ 1092 597
= 17 9135
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
imp 9134 9140
imp 9141 89
imp 9142 89
imp 1083 9143
imp 9144 89
imp 9145 89
imp 258 9146
imp 9147 89
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
all 9152
imp 9153 89
= 2045 127
imp 7784 9155
imp 2463 9156
imp 9154 9157
imp 9130 9158
imp 9128 9159
all 9160
= 8004 1036
imp 9162 89
all 9163
imp 9164 89
= 597 0
imp 9165 9166
+ 1036 1
= 9168 1179
imp 9169 89
all 9170
imp 9171 89
+ 1047 112
= 9173 1076
= 169 7898
imp 9175 89
all 9176
imp 9177 89
imp 9178 297
all 9179
all 9180
* 4000 5
s 9182
= 1046 9183
imp 9184 89
all 9185
imp 9186 89
* 1 9183
+ 9188 446
= 17 9189
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
imp 9187 9194
imp 9195 89
imp 9196 89
imp 9181 9197
imp 9198 89
imp 9199 89
imp 258 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
all 9206
imp 9207 89
= 637 4277
imp 9209 89
all 9210
imp 9211 89
+ 4282 127
= 17 9213
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
imp 9212 9218
imp 9219 89
imp 9220 89
imp 4275 9221
imp 9222 89
imp 9223 89
imp 258 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
* 59 1179
= 9233 17
imp 9234 89
imp 1146 9235
imp 9236 89
imp 9237 89
imp 9232 9238
imp 9239 89
imp 9240 89
imp 9208 9241
imp 9242 89
imp 9243 89
imp 9174 9244
imp 9245 89
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
all 9256
imp 9257 89
imp 9172 9258
imp 9259 89
imp 9167 9260
imp 9261 89
+ 798 1222
= 9263 1036
imp 7884 3611
imp 1112 9265
imp 1075 9266
imp 9264 9267
imp 9262 9268
all 9269
all 9270
= 8117 1179
imp 9272 89
all 9273
imp 9274 89
= 765 0
imp 9275 9276
+ 1179 1
= 9278 1084
imp 9279 89
all 9280
imp 9281 89
+ 1076 112
= 9283 1038
= 169 8011
imp 9285 89
all 9286
imp 9287 89
imp 9288 297
all 9289
all 9290
* 4201 5
s 9292
= 1046 9293
imp 9294 89
all 9295
imp 9296 89
* 1 9293
+ 9298 446
= 17 9299
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
imp 9297 9304
imp 9305 89
imp 9306 89
imp 9291 9307
imp 9308 89
imp 9309 89
imp 258 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
= 637 9183
imp 9319 89
all 9320
imp 9321 89
+ 9188 127
= 17 9323
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
imp 9322 9328
imp 9329 89
imp 9330 89
imp 9181 9331
imp 9332 89
imp 9333 89
imp 258 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
* 59 1084
= 9343 17
imp 9344 89
imp 1146 9345
imp 9346 89
imp 9347 89
imp 9342 9348
imp 9349 89
imp 9350 89
imp 9318 9351
imp 9352 89
imp 9353 89
imp 9284 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 9282 9368
imp 9369 89
imp 9277 9370
imp 9371 89
imp 1146 1148
imp 3070 9373
imp 3930 9374
imp 6413 9375
imp 9372 9376
all 9377
all 9378
all 9379
+ 1048 1
= 9381 1084
imp 9382 89
all 9383
imp 9384 89
imp 9385 1028
+ 1084 1
= 9387 1047
imp 9388 89
all 9389
imp 9390 89
+ 1038 112
= 9392 3011
= 169 8124
imp 9394 89
all 9395
imp 9396 89
imp 9397 297
all 9398
all 9399
* 7899 5
s 9401
= 1046 9402
imp 9403 89
all 9404
imp 9405 89
* 1 9402
+ 9407 446
= 17 9408
imp 9409 89
all 9410
imp 9411 89
imp 9412 89
imp 9406 9413
imp 9414 89
imp 9415 89
imp 9400 9416
imp 9417 89
imp 9418 89
imp 258 9419
imp 9420 89
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
= 637 9293
imp 9428 89
all 9429
imp 9430 89
+ 9298 127
= 17 9432
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
imp 9431 9437
imp 9438 89
imp 9439 89
imp 9291 9440
imp 9441 89
imp 9442 89
imp 258 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
imp 9451 1152
imp 9452 89
imp 9453 89
imp 9427 9454
imp 9455 89
imp 9456 89
imp 9393 9457
imp 9458 89
imp 9459 89
all 9460
imp 9461 89
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9391 9471
imp 9472 89
imp 9386 9473
imp 9474 89
imp 8998 1252
imp 4128 9476
imp 8974 9477
imp 9475 9478
all 9479
all 9480
all 9481
all 9482
+ 3648 1
= 9484 590
imp 9485 89
all 9486
imp 9487 89
imp 9488 1028
= 1030 1076
imp 9490 89
all 9491
imp 9492 89
= 1035 3181
= 169 8230
imp 9495 89
all 9496
imp 9497 89
imp 9498 297
all 9499
all 9500
* 8012 5
s 9502
= 1046 9503
imp 9504 89
all 9505
imp 9506 89
* 1 9503
+ 9508 446
= 17 9509
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
imp 9507 9514
imp 9515 89
imp 9516 89
imp 9501 9517
imp 9518 89
imp 9519 89
imp 258 9520
imp 9521 89
imp 9522 89
all 9523
imp 9524 89
imp 9525 89
all 9526
imp 9527 89
imp 9528 1155
imp 9529 89
imp 9530 89
imp 9494 9531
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
imp 9542 89
all 9543
imp 9544 89
imp 9493 9545
imp 9546 89
imp 9489 9547
imp 9548 89
= 1177 1047
imp 4302 1253
imp 9550 9551
imp 9549 9552
all 9553
all 9554
all 9555
all 9556
all 9557
spec 1262 597 2351
spec 9558 590 9559
spec 9483 127 9560
spec 9380 638 9561
spec 9271 17 9562
spec 9161 5 9563
spec 9061 7516 9564
mp 8962 9565 2351
= 9029 1
subst 8689 8306 8315 8430 8428
= 9029 3004
refl 8939
law 9570
subst 9569 638 3356 8480 9571
subst 9567 8438 8315 8454 9572
subst 9567 8315 8306 9568 9573
subst 9567 8306 597 2351 9574
mp 8940 9566 9575
mp 1348 9576 2351
mp 1372 9577 2351
mp 7547 9578 8660
refl 8666
law 9580
subst 8938 8666 17 9579 9581
* 848 1
+ 8683 9583
= 9584 8685
= 1 8676
= 8306 597
imp 6438 3571
imp 6469 3615
imp 9589 89
imp 9590 89
imp 3930 9591
imp 9592 89
imp 9593 89
imp 6445 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
imp 6443 9608
imp 9609 89
imp 9588 9610
imp 9611 89
= 4084 1222
imp 9613 89
all 9614
imp 9615 89
imp 9616 1028
= 3886 798
imp 9618 89
all 9619
imp 9620 89
= 7670 1084
imp 7695 1152
imp 9623 89
imp 9624 89
imp 4128 9625
imp 9626 89
imp 9627 89
imp 9622 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
imp 9621 9642
imp 9643 89
imp 9617 9644
imp 9645 89
= 8308 765
* 7657 127
= 9648 112
imp 8629 9649
imp 7601 9650
imp 9054 9651
imp 9647 9652
imp 9646 9653
= 4258 1187
imp 9655 89
all 9656
imp 9657 89
imp 9658 8967
= 4084 1036
imp 9660 89
all 9661
imp 9662 89
= 7796 1047
imp 7821 9004
imp 9665 89
imp 9666 89
imp 4302 9667
imp 9668 89
imp 9669 89
imp 9664 9670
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
imp 9663 9684
imp 9685 89
imp 9659 9686
imp 9687 89
+ 1222 597
= 9689 798
= 1373 127
imp 8573 9691
imp 4059 9692
imp 9154 9693
imp 9690 9694
imp 9688 9695
all 9696
= 8004 1321
imp 9698 89
all 9699
imp 9700 89
imp 9701 9066
= 4258 1179
imp 9703 89
all 9704
imp 9705 89
= 7896 1076
imp 7958 9104
imp 9708 89
imp 9709 89
imp 9208 9710
imp 9711 89
imp 9712 89
imp 9707 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
imp 9718 89
all 9719
imp 9720 89
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 9706 9727
imp 9728 89
imp 9702 9729
imp 9730 89
+ 1187 765
= 9732 1036
imp 8517 2046
imp 5052 9734
imp 1075 9735
imp 9733 9736
imp 9731 9737
all 9738
all 9739
= 8117 1648
imp 9741 89
all 9742
imp 9743 89
imp 9744 9166
= 8004 1084
imp 9746 89
all 9747
imp 9748 89
= 8009 1038
imp 8071 9238
imp 9751 89
imp 9752 89
imp 9318 9753
imp 9754 89
imp 9755 89
imp 9750 9756
imp 9757 89
imp 9758 89
all 9759
imp 9760 89
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
imp 9749 9770
imp 9771 89
imp 9745 9772
imp 9773 89
imp 1146 3611
imp 6469 9775
imp 3930 9776
imp 6445 9777
imp 9774 9778
all 9779
all 9780
all 9781
= 9381 1085
imp 9783 89
all 9784
imp 9785 89
imp 9786 1028
= 8117 1047
imp 9788 89
all 9789
imp 9790 89
= 8122 3011
imp 9427 8187
imp 9793 89
imp 9794 89
imp 9792 9795
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 9791 9809
imp 9810 89
imp 9787 9811
imp 9812 89
imp 7695 1252
imp 4128 9814
imp 9622 9815
imp 9813 9816
all 9817
all 9818
all 9819
all 9820
spec 9558 848 9559
spec 9821 112 9822
spec 9782 446 9823
spec 9740 17 9824
spec 9697 1120 9825
spec 9654 1 9826
mp 9612 9827 2351
mp 9587 9828 2351
mp 1348 9829 2351
mp 7574 9830 8604
mp 7421 9831 2351
refl 8669
law 9833
subst 9586 8669 17 9832 9834
subst 9585 17 8669 9835 8929
subst 8937 17 8666 9582 9836
subst 8679 8682 7519 8934 9837
* 5 112
* 1 9839
* 112 446
* 5 9841
* 1 9842
* 446 590
* 112 9844
* 5 9845
* 1 9846
* 5 8736
* 1 9848
* 5 127
* 1 9850
* 127 446
* 5 9852
* 1 9853
* 127 9844
* 5 9855
* 1 9856
* 127 590
* 5 9858
* 1 9859
+ 9857 9860
+ 9854 9861
+ 9851 9862
+ 9849 9863
+ 9847 9864
+ 9843 9865
+ 9840 9866
= 1 8678
+ 9847 9849
+ 9843 9869
+ 9840 9870
+ 9863 9871
* 5 8695
* 17 9844
* 5 9874
* 590 597
* 446 9876
* 17 9877
* 5 9878
* 446 597
* 17 9880
* 5 9881
+ 9879 9882
+ 9875 9883
+ 9873 9884
* 17 127
* 5 9886
* 17 9858
* 5 9888
* 127 9876
* 17 9890
* 5 9891
* 127 597
* 17 9893
* 5 9894
+ 9892 9895
+ 9889 9896
+ 9887 9897
+ 9885 9898
= 9899 1
+ 9849 9862
+ 9847 9901
+ 9843 9902
+ 9840 9903
+ 9851 9904
+ 9895 9884
+ 9892 9906
+ 9889 9907
+ 9887 9908
+ 9873 9909
= 9910 1
+ 9851 9903
+ 9840 9912
+ 9873 9908
+ 9887 9914
+ 9887 1
= 9915 9916
= 9914 1
+ 9851 9902
+ 9843 9919
+ 9873 9907
+ 9889 9921
+ 9889 1
= 9922 9923
= 9921 1
+ 9851 9901
+ 9847 9926
+ 9873 9906
+ 9892 9928
+ 9892 1
= 9929 9930
+ 9895 1
+ 9873 9932
+ 9873 1
+ 9895 9934
= 9933 9935
* 17 8736
+ 9937 8
+ 9937 1
+ 5 9939
= 9938 9940
all 9941
spec 34 9851 2351
spec 9942 9849 9943
spec 9936 9862 9944
refl 9927
law 9946
subst 9931 9926 9864 9945 9947
+ 9873 9930
+ 9892 9934
= 9949 9950
spec 9942 9847 9943
spec 9951 9901 9952
subst 9925 9927 9865 9948 9953
refl 9920
law 9955
subst 9924 9919 9865 9954 9956
+ 9873 9923
+ 9889 9934
= 9958 9959
spec 9942 9843 9943
spec 9960 9902 9961
subst 9918 9920 9866 9957 9962
refl 9913
law 9964
subst 9917 9912 9866 9963 9965
+ 9873 9916
+ 9887 9934
= 9967 9968
spec 9942 9840 9943
spec 9969 9903 9970
subst 9911 9913 9867 9966 9971
+ 9862 9871
+ 9851 9973
+ 9884 9898
+ 9873 9975
= 9976 9934
= 9975 1
+ 9849 9861
+ 9847 9979
+ 9843 9980
+ 9840 9981
+ 9854 9982
+ 9895 9883
+ 9892 9984
+ 9889 9985
+ 9887 9986
+ 9875 9987
= 9988 1
+ 9854 9981
+ 9840 9990
+ 9875 9986
+ 9887 9992
= 9993 9916
= 9992 1
+ 9854 9980
+ 9843 9996
+ 9875 9985
+ 9889 9998
= 9999 9923
= 9998 1
+ 9854 9979
+ 9847 10002
+ 9875 9984
+ 9892 10004
= 10005 9930
+ 9875 9932
+ 9875 1
+ 9895 10008
= 10007 10009
* 112 9876
* 17 10011
+ 10012 8
+ 10012 1
+ 5 10014
= 10013 10015
all 10016
spec 34 9854 2351
spec 10017 9849 10018
spec 10010 9861 10019
refl 10003
law 10021
subst 10006 10002 9901 10020 10022
+ 9875 9930
+ 9892 10008
= 10024 10025
spec 10017 9847 10018
spec 10026 9979 10027
subst 10001 10003 9902 10023 10028
refl 9997
law 10030
subst 10000 9996 9902 10029 10031
+ 9875 9923
+ 9889 10008
= 10033 10034
spec 10017 9843 10018
spec 10035 9980 10036
subst 9995 9997 9903 10032 10037
refl 9991
law 10039
subst 9994 9990 9903 10038 10040
+ 9875 9916
+ 9887 10008
= 10042 10043
spec 10017 9840 10018
spec 10044 9981 10045
subst 9989 9991 9904 10041 10046
+ 9861 9871
+ 9854 10048
+ 9883 9898
+ 9875 10050
= 10051 10008
= 10050 1
+ 9849 9860
+ 9847 10054
+ 9843 10055
+ 9840 10056
+ 9857 10057
+ 9895 9882
+ 9892 10059
+ 9889 10060
+ 9887 10061
+ 9879 10062
= 10063 1
+ 9857 10056
+ 9840 10065
+ 9879 10061
+ 9887 10067
= 10068 9916
= 10067 1
+ 9857 10055
+ 9843 10071
+ 9879 10060
+ 9889 10073
= 10074 9923
= 10073 1
+ 9857 10054
+ 9847 10077
+ 9879 10059
+ 9892 10079
= 10080 9930
+ 9879 9932
+ 9879 1
+ 9895 10083
= 10082 10084
* 597 765
* 590 10086
* 112 10087
* 17 10088
+ 10089 8
+ 10089 1
+ 5 10091
= 10090 10092
all 10093
spec 34 9857 2351
spec 10094 9849 10095
spec 10085 9860 10096
refl 10078
law 10098
subst 10081 10077 9979 10097 10099
+ 9879 9930
+ 9892 10083
= 10101 10102
spec 10094 9847 10095
spec 10103 10054 10104
subst 10076 10078 9980 10100 10105
refl 10072
law 10107
subst 10075 10071 9980 10106 10108
+ 9879 9923
+ 9889 10083
= 10110 10111
spec 10094 9843 10095
spec 10112 10055 10113
subst 10070 10072 9981 10109 10114
refl 10066
law 10116
subst 10069 10065 9981 10115 10117
+ 9879 9916
+ 9887 10083
= 10119 10120
spec 10094 9840 10095
spec 10121 10056 10122
subst 10064 10066 9982 10118 10123
+ 9860 9871
+ 9857 10125
+ 9882 9898
+ 9879 10127
= 10128 10083
= 10127 1
+ 9860 9870
+ 9840 10131
+ 9882 9897
+ 9887 10133
= 10134 9916
= 10133 1
+ 9860 9869
+ 9843 10137
+ 9882 9896
+ 9889 10139
= 10140 9923
= 10139 1
+ 9860 9849
+ 9847 10143
+ 9882 9895
+ 9892 10145
= 10146 9930
+ 9882 1
+ 1 9882
= 10148 10149
spec 15 9860 2351
spec 10150 9849 10151
refl 10144
law 10153
subst 10147 10143 10054 10152 10154
+ 9882 9930
+ 9892 10148
= 10156 10157
* 590 765
* 112 10159
* 17 10160
+ 10161 8
+ 10161 1
+ 5 10163
= 10162 10164
all 10165
spec 34 9860 2351
spec 10166 9847 10167
spec 10158 9849 10168
subst 10142 10144 10055 10155 10169
refl 10138
law 10171
subst 10141 10137 10055 10170 10172
+ 9882 9923
+ 9889 10148
= 10174 10175
spec 10166 9843 10167
spec 10176 9869 10177
subst 10136 10138 10056 10173 10178
refl 10132
law 10180
subst 10135 10131 10056 10179 10181
+ 9882 9916
+ 9887 10148
= 10183 10184
spec 10166 9840 10167
spec 10185 9870 10186
subst 10130 10132 10057 10182 10187
refl 10126
law 10189
subst 10129 10125 10057 10188 10190
+ 9883 1
+ 9879 10148
= 10192 10193
+ 10089 5
+ 10195 1
= 10196 10090
all 10197
spec 23 9857 2351
spec 10198 9860 10199
spec 10194 9871 10200
subst 10053 10126 10058 10191 10201
subst 10053 10058 9982 10124 10202
refl 10049
law 10204
subst 10052 10048 9982 10203 10205
+ 9884 1
+ 9875 10192
= 10207 10208
+ 10012 5
+ 10210 1
= 10211 10013
all 10212
spec 23 9854 2351
spec 10213 9861 10214
spec 10209 9871 10215
subst 9978 10049 9983 10206 10216
subst 9978 9983 9904 10047 10217
refl 9974
law 10219
subst 9977 9973 9904 10218 10220
+ 9885 1
+ 9873 10207
= 10222 10223
+ 9937 5
+ 10225 1
= 10226 9938
all 10227
spec 23 9851 2351
spec 10228 9862 10229
spec 10224 9871 10230
subst 9900 9974 9905 10221 10231
subst 9900 9905 9867 9972 10232
+ 9863 8670
+ 9885 8677
= 10235 10222
= 8677 1
+ 9840 9849
* 3356 10238
+ 9887 9895
* 8330 10240
= 10241 1
+ 9843 9847
+ 10238 10243
+ 9889 9892
+ 10240 10245
= 10246 1
+ 9849 10243
+ 9840 10248
+ 9895 10245
+ 9887 10250
= 10251 9916
= 10250 1
+ 9849 9847
+ 9843 10254
+ 9895 9892
+ 9889 10256
= 10257 9923
+ 1 9895
= 9932 10259
spec 15 9849 2351
spec 10260 9847 10261
refl 10255
law 10263
subst 10258 10254 9869 10262 10264
+ 9895 9923
+ 9889 9932
= 10266 10267
* 446 765
* 112 10269
* 17 10270
+ 10271 8
+ 10271 1
+ 5 10273
= 10272 10274
all 10275
spec 34 9849 2351
spec 10276 9843 10277
spec 10268 9847 10278
subst 10253 10255 9870 10265 10279
refl 10249
law 10281
subst 10252 10248 9870 10280 10282
+ 10240 1
+ 9887 9932
= 10284 10285
* 17 9841
+ 10287 5
+ 10288 1
+ 10287 8
= 10289 10290
all 10291
spec 23 9840 2351
spec 10292 9849 10293
spec 10286 10243 10294
subst 10247 10249 9871 10283 10295
* 51 10238
* 446 10238
+ 10297 10298
* 51 10240
* 590 10240
+ 10300 10301
= 10302 1
+ 10238 10298
+ 10240 10301
= 10305 10284
= 10301 1
* 446 9840
* 446 9849
+ 10308 10309
* 590 9887
* 590 9895
+ 10311 10312
= 10313 1
+ 9843 10309
+ 9889 10312
= 10316 9923
= 10312 1
* 446 9848
* 1 10319
* 590 9894
* 5 10321
= 10322 59
= 10321 1
* 446 8736
* 5 10325
* 590 9893
* 17 10327
= 10328 70
= 10327 1
* 9841 590
* 9858 1
* 127 8750
= 10332 10333
* 446 5
* 10335 1
* 446 59
= 10336 10337
all 10338
spec 86 112 2351
spec 10339 446 10340
spec 10334 590 10341
* 446 112
* 10343 590
* 590 127
* 10345 597
= 10346 8741
spec 8752 112 8753
refl 10344
law 10349
subst 10347 10343 9841 10348 10350
= 1 10346
* 10345 1
* 127 1
* 590 10354
= 10353 10355
* 597 5
* 10357 1
* 597 59
= 10358 10359
all 10360
spec 86 446 2351
spec 10361 112 10362
spec 10356 590 10363
subst 10352 10344 10325 10364 10350
subst 10330 10344 10331 10351 10365
subst 10330 10331 9845 10342 10366
refl 10326
law 10368
subst 10329 10325 9845 10367 10369
* 5 446
* 10371 8736
* 8696 1
* 17 8750
= 10373 10374
* 148 1
* 112 59
= 10376 10377
all 10378
spec 86 5 2351
spec 10379 446 10380
spec 10375 8736 10381
* 10335 8736
* 8729 9893
* 1 9893
= 10384 10385
spec 8752 5 8753
refl 10383
law 10388
subst 10386 10335 10371 10387 10389
= 1 10384
* 8729 1
* 590 70
= 10392 10393
spec 10361 5 10362
spec 10394 8736 10395
subst 10391 10383 10319 10396 10389
subst 10324 10383 10372 10390 10397
subst 10324 10372 10326 10382 10398
subst 10324 10326 9846 10370 10399
refl 10320
law 10401
subst 10323 10319 9846 10400 10402
* 1 446
* 10404 9848
* 5 590
* 10406 1
* 5 8750
= 10407 10408
spec 86 1 2351
spec 85 446 10410
spec 10409 9848 10411
* 446 1
* 10413 9848
* 590 5
* 10415 9894
* 1 9894
= 10416 10417
spec 8752 1 8753
refl 10414
law 10420
subst 10418 10413 10404 10419 10421
= 1 10416
* 10415 1
* 590 59
= 10424 10425
spec 10361 1 10362
spec 10426 9848 10427
subst 10423 10414 10309 10428 10421
subst 10318 10414 10405 10422 10429
subst 10318 10405 10320 10412 10430
subst 10318 10320 9847 10403 10431
refl 10315
law 10433
subst 10317 10309 9847 10432 10434
+ 1 10312
= 10313 10436
= 10311 1
* 446 9839
* 1 10439
* 590 9886
* 5 10441
= 10442 59
= 10441 1
* 5 10343
* 17 10345
= 10446 70
refl 10445
law 10448
subst 10447 10343 9841 10348 10449
* 10371 112
spec 10375 112 10381
* 10335 112
* 8729 127
* 1 127
= 10454 10455
refl 10453
law 10457
subst 10456 10335 10371 10387 10458
= 1 10454
spec 10394 112 10395
subst 10460 10453 10439 10461 10458
subst 10444 10453 10451 10459 10462
subst 10444 10451 10445 10452 10463
subst 10444 10445 9842 10450 10464
refl 10440
law 10466
subst 10443 10439 9842 10465 10467
* 10404 9839
spec 10409 9839 10411
* 10413 9839
* 10415 9886
* 1 9886
= 10472 10473
refl 10471
law 10475
subst 10474 10413 10404 10419 10476
= 1 10472
spec 10426 9839 10427
subst 10478 10471 10308 10479 10476
subst 10438 10471 10469 10477 10480
subst 10438 10469 10440 10470 10481
subst 10438 10440 9843 10468 10482
refl 10310
law 10484
subst 10437 10308 9843 10483 10485
subst 10314 10315 10243 10435 10486
* 590 9916
+ 10311 8750
= 10488 10489
* 597 8
+ 10357 8740
= 10491 10492
all 10493
spec 74 446 2351
spec 10494 9840 10495
spec 10490 9849 10496
subst 10307 10310 10243 10487 10497
refl 10304
law 10499
subst 10306 10298 10243 10498 10500
+ 1 10301
= 10302 10502
= 10300 1
* 51 9840
* 51 9849
+ 10505 10506
* 51 9887
* 51 9895
+ 10508 10509
= 10510 1
+ 9840 10506
+ 9887 10509
= 10513 9916
spec 56 9849 2351
refl 10512
law 10516
subst 10514 10506 9849 10515 10517
+ 1 10509
= 10510 10519
spec 56 9840 2351
refl 10507
law 10522
subst 10520 10505 9840 10521 10523
subst 10511 10512 10238 10518 10524
* 51 9916
+ 10508 55
= 10526 10527
* 51 8
+ 244 55
= 10529 10530
all 10531
spec 74 51 2351
spec 10532 9840 10533
spec 10528 9849 10534
subst 10504 10507 10238 10525 10535
refl 10299
law 10537
subst 10503 10297 10238 10536 10538
subst 10303 10304 10244 10501 10539
spec 8885 10238 8886
subst 10242 10299 10244 10540 10541
subst 10242 10244 9871 10296 10542
* 3356 8669
* 8330 8676
= 10545 8883
= 8676 1
* 1 10406
+ 64 10548
* 10549 112
* 5 17
* 17 597
* 5 10552
+ 10551 10553
* 10554 127
= 10555 1
* 64 112
* 10548 112
+ 10557 10558
* 10551 127
* 10553 127
+ 10560 10561
= 10562 1
+ 9840 10558
+ 9887 10561
= 10565 9916
= 10561 1
* 10406 112
* 1 10568
* 10552 127
* 5 10570
= 10571 59
= 10570 1
* 5 8731
* 597 127
* 17 10575
= 10576 70
spec 8742 112 8743
refl 10574
law 10579
subst 10577 8731 8736 10578 10580
* 10552 1
* 17 8740
= 10582 10583
spec 10379 590 10380
spec 10584 112 10585
subst 10573 10574 9848 10581 10586
refl 10569
law 10588
subst 10572 10568 9848 10587 10589
* 10553 1
* 5 10582
= 10591 10592
spec 85 10406 10410
spec 10593 112 10594
subst 10567 10569 9849 10590 10595
refl 10564
law 10597
subst 10566 10558 9849 10596 10598
+ 1 10561
= 10562 10600
* 10551 1
* 5 70
= 10602 10603
spec 85 5 10410
spec 10604 112 10605
refl 10559
law 10607
subst 10601 10557 9840 10606 10608
subst 10563 10564 10238 10599 10609
* 10554 1
+ 10602 10591
= 10611 10612
* 17 112
+ 10614 5
* 10615 1
* 10614 1
+ 10617 59
= 10616 10618
all 10619
spec 80 64 2351
spec 10620 10548 10621
spec 10613 112 10622
subst 10556 10559 10238 10610 10623
= 8676 10455
= 8675 1
+ 5 10406
* 10627 1
+ 17 10552
* 10629 5
= 10630 1
+ 59 10407
* 10552 5
+ 69 10633
= 10634 1
+ 64 10407
+ 10551 10633
+ 10551 1
= 10637 10638
= 10633 1
* 5 8751
* 5 597
* 17 10642
= 10643 1
* 64 590
spec 10604 590 10605
* 69 597
= 10647 8741
* 1 17
= 70 10649
spec 66 5 2351
spec 10650 1 10651
refl 2045
law 10653
subst 10648 59 64 10652 10654
= 1 10647
spec 10379 1 10380
spec 84 590 10657
subst 10656 2045 10641 10658 10654
subst 10644 2045 10645 10655 10659
subst 10644 10645 10548 10646 10660
* 17 10357
= 10662 70
spec 8742 1 8743
refl 10408
law 10665
subst 10663 8750 8751 10664 10666
spec 10584 1 10585
subst 10640 10408 10641 10667 10668
subst 10640 10641 10548 10661 10669
refl 10636
law 10671
subst 10639 10407 10548 10670 10672
+ 1 10633
= 10634 10674
refl 10632
law 10676
subst 10675 59 64 10652 10677
subst 10635 10636 10549 10673 10678
* 10629 1
+ 70 10582
= 10680 10681
* 135 1
+ 335 59
= 10683 10684
all 10685
spec 80 5 2351
spec 10686 10406 10687
spec 10682 1 10688
subst 10631 10632 10549 10679 10689
= 8675 64
= 7519 1
* 8330 5
* 8391 17
= 10694 1
+ 244 10415
* 597 17
+ 8708 10697
= 10698 1
+ 5 10415
+ 17 10697
= 10701 25
spec 8742 5 8743
refl 10700
law 10704
subst 10702 10415 10406 10703 10705
+ 1 10697
= 10698 10707
spec 56 5 2351
refl 10696
law 10710
subst 10708 244 5 10709 10711
subst 10699 10700 10627 10706 10712
spec 8919 5 8920
subst 10695 10696 10627 10713 10714
= 7519 10649
refl 1120
law 10717
subst 10716 848 8330 8426 10718
subst 10692 10693 10627 10715 10719
refl 8668
law 10721
subst 10691 1120 10627 10720 10722
subst 10626 10628 10549 10690 10723
subst 10625 8668 10549 10724 9834
subst 10547 10550 10238 10624 10725
refl 10544
law 10727
subst 10546 8669 10238 10726 10728
* 1 8676
= 8677 10730
refl 8670
law 10732
subst 10731 638 3356 8480 10733
subst 10237 10544 10239 10729 10734
subst 10237 10239 9871 10543 10735
refl 10234
law 10737
subst 10236 8670 9871 10736 10738
+ 1 8677
= 8678 10740
= 8674 1
+ 9851 9854
* 8330 10743
+ 9873 9875
* 8391 10745
= 10746 1
+ 10743 9861
+ 10745 1
+ 9873 10008
= 10749 10750
spec 10228 9854 10229
spec 10751 9861 10752
* 51 10743
* 590 10743
+ 10754 10755
* 51 10745
* 597 10745
+ 10757 10758
= 10759 1
+ 10743 10755
+ 10745 10758
= 10762 10749
= 10758 1
+ 9860 9857
spec 10150 9857 10151
* 590 9851
* 590 9854
+ 10767 10768
* 597 9873
* 597 9875
+ 10770 10771
= 10772 1
+ 9860 10768
+ 9882 10771
= 10775 10148
= 10771 1
* 590 9853
* 1 10778
* 597 9874
* 5 10780
= 10781 59
= 10780 1
* 590 9852
* 5 10784
* 597 9844
* 17 10786
= 10787 70
= 10786 1
* 590 446
* 127 10790
* 597 590
* 446 10792
= 10793 10413
spec 8742 446 8743
refl 10791
law 10796
subst 10794 10790 9844 10795 10797
* 9858 446
* 9880 1
* 446 8740
= 10800 10801
all 10426
spec 86 127 2351
spec 10803 590 10804
spec 10802 446 10805
* 10345 446
* 597 446
* 10808 590
= 10809 8751
spec 8742 127 8743
refl 10807
law 10812
subst 10810 10345 9858 10811 10813
= 1 10809
* 10808 1
* 597 10413
= 10816 10817
* 765 5
* 10819 1
* 765 59
= 10820 10821
all 10822
spec 86 590 2351
spec 10823 127 10824
spec 10818 446 10825
subst 10815 10807 10784 10826 10813
subst 10789 10807 10799 10814 10827
subst 10789 10799 10791 10806 10828
subst 10789 10791 9855 10798 10829
refl 10785
law 10831
subst 10788 10784 9855 10830 10832
* 10406 9852
spec 10584 9852 10585
* 10415 9852
* 10697 9844
* 1 9844
= 10837 10838
refl 10836
law 10840
subst 10839 10415 10406 10703 10841
= 1 10837
* 10697 1
* 597 70
= 10844 10845
spec 10823 5 10824
spec 10846 9852 10847
subst 10843 10836 10778 10848 10841
subst 10783 10836 10834 10842 10849
subst 10783 10834 10785 10835 10850
subst 10783 10785 9856 10833 10851
refl 10779
law 10853
subst 10782 10778 9856 10852 10854
* 8751 9853
* 10642 1
* 5 8740
= 10857 10858
spec 85 590 10410
spec 10859 9853 10860
* 8750 9853
* 10357 9874
* 1 9874
= 10863 10864
refl 10862
law 10866
subst 10865 8750 8751 10664 10867
= 1 10863
spec 10823 1 10824
spec 10360 9853 10870
subst 10869 10862 10768 10871 10867
subst 10777 10862 10856 10868 10872
subst 10777 10856 10779 10861 10873
subst 10777 10779 9857 10855 10874
refl 10774
law 10876
subst 10776 10768 9857 10875 10877
+ 1 10771
= 10772 10879
= 10770 1
* 590 9850
* 1 10882
* 597 8695
* 5 10884
= 10885 59
= 10884 1
* 5 10345
* 17 10808
= 10889 70
refl 10888
law 10891
subst 10890 10345 9858 10811 10892
* 10406 127
spec 10584 127 10585
* 10415 127
* 10697 446
= 10897 10404
refl 10896
law 10899
subst 10898 10415 10406 10703 10900
= 1 10897
spec 10846 127 10847
subst 10902 10896 10882 10903 10900
subst 10887 10896 10894 10901 10904
subst 10887 10894 10888 10895 10905
subst 10887 10888 9859 10893 10906
refl 10883
law 10908
subst 10886 10882 9859 10907 10909
* 8751 9850
spec 10859 9850 10860
* 8750 9850
* 10357 8695
* 1 8695
= 10914 10915
refl 10913
law 10917
subst 10916 8750 8751 10664 10918
= 1 10914
spec 10360 9850 10870
subst 10920 10913 10767 10921 10918
subst 10881 10913 10911 10919 10922
subst 10881 10911 10883 10912 10923
subst 10881 10883 9860 10910 10924
refl 10769
law 10926
subst 10880 10767 9860 10925 10927
subst 10773 10774 10765 10878 10928
* 597 9934
+ 10770 8740
= 10930 10931
* 765 8
* 765 1
+ 10819 10934
= 10933 10935
all 10936
spec 74 590 2351
spec 10937 9851 10938
spec 10932 9854 10939
subst 10764 10769 10765 10929 10940
subst 10764 10765 9861 10766 10941
refl 10761
law 10943
subst 10763 10755 9861 10942 10944
+ 1 10758
= 10759 10946
= 10757 1
* 51 9851
* 51 9854
+ 10949 10950
* 51 9873
* 51 9875
+ 10952 10953
= 10954 1
+ 9851 10950
+ 9873 10953
= 10957 9934
spec 56 9854 2351
refl 10956
law 10960
subst 10958 10950 9854 10959 10961
+ 1 10953
= 10954 10963
spec 56 9851 2351
refl 10951
law 10966
subst 10964 10949 9851 10965 10967
subst 10955 10956 10743 10962 10968
* 51 9934
+ 10952 55
= 10970 10971
spec 10532 9851 10533
spec 10972 9854 10973
subst 10948 10951 10743 10969 10974
refl 10756
law 10976
subst 10947 10754 10743 10975 10977
subst 10760 10761 10748 10945 10978
spec 8919 10743 8920
subst 10747 10756 10748 10979 10980
subst 10747 10748 9863 10753 10981
* 8330 8666
* 8391 8673
= 10984 8917
= 8673 1
* 1 10371
+ 64 10987
* 10988 127
* 5 8696
+ 10551 10990
* 10991 446
= 10992 1
* 64 127
* 10987 127
+ 10994 10995
* 10551 446
* 10990 446
+ 10997 10998
= 10999 1
+ 9851 10995
+ 9873 10998
= 11002 9934
= 10998 1
* 10371 127
* 1 11005
* 8696 446
* 5 11007
= 11008 59
= 11007 1
* 446 127
* 5 11011
* 17 10790
= 11013 70
spec 8752 127 8753
refl 11012
law 11016
subst 11014 11011 9852 11015 11017
spec 10375 127 10381
subst 11010 11012 9853 11018 11019
refl 11006
law 11021
subst 11009 11005 9853 11020 11022
* 10990 1
* 5 10373
= 11024 11025
spec 85 10371 10410
spec 11026 127 11027
subst 11004 11006 9854 11023 11028
refl 11001
law 11030
subst 11003 10995 9854 11029 11031
+ 1 10998
= 10999 11033
spec 10604 127 10605
refl 10996
law 11036
subst 11034 10994 9851 11035 11037
subst 11000 11001 10743 11032 11038
* 10991 1
+ 10602 11024
= 11040 11041
spec 10620 10987 10621
spec 11042 127 11043
subst 10993 10996 10743 11039 11044
= 8673 10404
= 8672 1
+ 1 10404
* 5 11048
* 17 10627
= 11050 1
* 5 10404
+ 59 11052
* 17 10406
+ 69 11054
= 11055 1
+ 64 11052
+ 10551 11054
= 11058 10638
= 11054 1
* 64 446
spec 10604 446 10605
* 69 590
= 11063 8751
refl 1373
law 11065
subst 11064 59 64 10652 11066
= 1 11063
spec 84 446 10657
subst 11068 1373 11052 11069 11066
subst 11060 1373 11061 11067 11070
subst 11060 11061 10987 11062 11071
refl 11057
law 11073
subst 11059 11052 10987 11072 11074
+ 1 11054
= 11055 11076
refl 11053
law 11078
subst 11077 59 64 10652 11079
subst 11056 11057 10988 11075 11080
* 112 8
+ 148 335
= 11082 11083
all 11084
spec 74 5 2351
spec 11085 1 11086
spec 72 10404 11087
subst 11051 11053 10988 11081 11088
= 8672 70
= 1120 1
* 3356 1
= 10693 1
+ 55 10413
= 10696 1
+ 1 10413
= 10700 8
refl 11096
law 11098
subst 11097 10413 10404 10419 11099
+ 1 10415
= 10696 11101
spec 56 1 2351
refl 11094
law 11104
subst 11102 55 1 11103 11105
subst 11095 11096 11048 11100 11106
spec 8885 1 8886
subst 11093 11094 11048 11107 11108
= 1120 64
refl 7516
law 11111
subst 11110 638 3356 8480 11112
subst 11091 11092 11048 11109 11113
refl 8665
law 11115
subst 11090 7516 11048 11114 11116
subst 11047 11049 10988 11089 11117
subst 11046 8665 10988 11118 9581
subst 10986 10989 10743 11045 11119
refl 10983
law 11121
subst 10985 8666 10743 11120 11122
* 1 8673
= 8674 11124
refl 8667
law 11126
subst 11125 848 8330 8426 11127
subst 10742 10983 10744 11123 11128
subst 10742 10744 9863 10982 11129
refl 8671
law 11131
subst 10741 8667 9863 11130 11132
subst 8679 10234 9872 10739 11133
subst 8679 9872 9867 10233 11134
subst 9868 8671 9867 11135 11132
* 5 9844
* 1 11137
+ 11138 10548
+ 10987 11139
+ 64 11140
+ 112 127
* 11141 11142
* 17 9876
* 5 11144
+ 11145 10553
+ 10990 11146
+ 10551 11147
+ 127 446
* 11148 11149
= 11150 1
+ 9840 9851
+ 11152 9903
+ 9887 9873
+ 11154 9908
= 11155 1
+ 11154 1
= 11157 9968
spec 10292 9851 10293
spec 11158 9903 11159
subst 11156 9913 9867 9966 11160
* 64 11142
* 11140 11142
+ 11162 11163
* 10551 11149
* 11147 11149
+ 11165 11166
= 11167 1
+ 11152 11163
+ 11154 11166
= 11170 11157
= 11166 1
+ 9843 9854
+ 11173 9980
+ 9889 9875
+ 11175 9985
= 11176 1
+ 11175 1
= 11178 10034
* 112 9880
* 17 11180
+ 11181 5
+ 11182 1
+ 11181 8
= 11183 11184
all 11185
spec 23 9843 2351
spec 11186 9854 11187
spec 11179 9980 11188
subst 11177 9997 9903 10032 11189
* 10987 11142
* 11139 11142
+ 11191 11192
* 10990 11149
* 11146 11149
+ 11194 11195
= 11196 1
+ 11173 11192
+ 11175 11195
= 11199 11178
= 11195 1
+ 9847 9857
+ 11202 10054
+ 9892 9879
+ 11204 10059
= 11205 1
+ 11204 1
= 11207 10102
* 446 10086
* 112 11209
* 17 11210
+ 11211 5
+ 11212 1
+ 11211 8
= 11213 11214
all 11215
spec 23 9847 2351
spec 11216 9857 11217
spec 11208 10054 11218
subst 11206 10078 9980 10100 11219
* 11138 11142
* 10548 11142
+ 11221 11222
* 11145 11149
* 10553 11149
+ 11224 11225
= 11226 1
+ 11202 11222
+ 11204 11225
= 11229 11207
= 11225 1
* 10548 127
+ 10558 11232
* 10553 446
+ 10561 11234
= 11235 1
+ 9849 11232
+ 9895 11234
= 11238 9932
= 11234 1
* 1 10894
* 10552 446
* 5 11242
= 11243 59
= 11242 1
subst 11245 10888 9859 10893 10895
refl 11241
law 11247
subst 11244 10894 9859 11246 11248
spec 10593 127 10594
subst 11240 11241 9860 11249 11250
refl 11237
law 11252
subst 11239 11232 9860 11251 11253
+ 1 11234
= 11235 11255
refl 11233
law 11257
subst 11256 10558 9849 10596 11258
subst 11236 11237 10054 11254 11259
* 10553 128
+ 10561 10591
= 11261 11262
* 112 765
* 17 11264
* 11265 8
* 11265 5
* 11265 1
+ 11267 11268
= 11266 11269
all 11270
spec 74 10548 2351
spec 11271 112 11272
spec 11263 127 11273
subst 11231 11233 10054 11260 11274
refl 11228
law 11276
subst 11230 11222 10054 11275 11277
+ 1 11225
= 11226 11279
= 11224 1
* 11138 112
* 11138 127
+ 11282 11283
* 11145 127
* 11145 446
+ 11285 11286
= 11287 1
+ 9847 11283
+ 9892 11286
= 11290 9930
= 11286 1
* 11137 127
* 1 11293
* 11144 446
* 5 11295
= 11296 59
= 11295 1
* 9844 127
* 5 11299
* 9876 446
* 17 11301
= 11302 70
= 11301 1
* 446 9858
* 590 9880
= 11306 1
* 9852 590
* 9844 1
* 446 8750
= 11309 11310
spec 10803 446 10804
spec 11311 590 11312
* 11011 590
* 10790 597
= 11315 8741
refl 11314
law 11317
subst 11316 11011 9852 11015 11318
= 1 11315
* 10790 1
* 590 10413
= 11321 11322
spec 10361 127 10362
spec 11323 590 11324
subst 11320 11314 11305 11325 11318
subst 11307 11314 11308 11319 11326
subst 11307 11308 9855 11313 11327
* 446 10345
* 590 10808
= 11330 8750
refl 11329
law 11332
subst 11331 10345 9858 10811 11333
* 9876 1
* 590 8740
= 11335 11336
spec 10361 590 10362
spec 11337 127 11338
subst 11304 11329 11305 11334 11339
subst 11304 11305 9855 11328 11340
refl 11300
law 11342
subst 11303 11299 9855 11341 11343
* 11144 1
* 17 11335
= 11345 11346
spec 10379 9844 10380
spec 11347 127 11348
subst 11298 11300 9856 11344 11349
refl 11294
law 11351
subst 11297 11293 9856 11350 11352
* 11145 1
* 5 11345
= 11354 11355
spec 85 11137 10410
spec 11356 127 11357
subst 11292 11294 9857 11353 11358
refl 11289
law 11360
subst 11291 11283 9857 11359 11361
+ 1 11286
= 11287 11363
= 11285 1
* 11137 112
* 1 11366
* 11144 127
* 5 11368
= 11369 59
= 11368 1
* 9844 112
* 5 11372
* 9876 127
* 17 11374
= 11375 70
= 11374 1
* 446 8731
* 590 10575
= 11379 8750
refl 11378
law 11381
subst 11380 8731 8736 10578 11382
spec 11337 112 11338
subst 11377 11378 10325 11383 11384
subst 11377 10325 9845 10367 11385
refl 11373
law 11387
subst 11376 11372 9845 11386 11388
spec 11347 112 11348
subst 11371 11373 9846 11389 11390
refl 11367
law 11392
subst 11370 11366 9846 11391 11393
spec 11356 112 11357
subst 11365 11367 9847 11394 11395
refl 11284
law 11397
subst 11364 11282 9847 11396 11398
subst 11288 11289 11202 11362 11399
* 11145 128
+ 11285 11354
= 11401 11402
* 112 10086
* 17 11404
* 11405 8
* 11405 5
* 11405 1
+ 11407 11408
= 11406 11409
all 11410
spec 74 11138 2351
spec 11411 112 11412
spec 11403 127 11413
subst 11281 11284 11202 11400 11414
refl 11223
law 11416
subst 11280 11221 11202 11415 11417
subst 11227 11228 11203 11278 11418
* 11146 1
+ 11354 10591
= 11420 11421
+ 11405 5
* 11423 1
+ 11408 59
= 11424 11425
all 11426
spec 80 11138 2351
spec 11427 10548 11428
spec 11422 11142 11429
subst 11201 11223 11203 11419 11430
subst 11201 11203 9980 11220 11431
refl 11198
law 11433
subst 11200 11192 9980 11432 11434
+ 1 11195
= 11196 11436
= 11194 1
* 10987 112
+ 11439 10995
* 10990 127
+ 11441 10998
= 11442 1
+ 9843 10995
+ 9889 10998
= 11445 9923
refl 11444
law 11447
subst 11446 10995 9854 11029 11448
= 11442 11033
= 11441 1
* 1 10451
* 8696 127
* 5 11453
= 11454 59
= 11453 1
subst 11456 10445 9842 10450 10452
refl 11452
law 11458
subst 11455 10451 9842 11457 11459
spec 11026 112 11027
subst 11451 11452 9843 11460 11461
refl 11440
law 11463
subst 11450 11439 9843 11462 11464
subst 11443 11444 11173 11449 11465
* 10990 128
+ 11441 11024
= 11467 11468
* 17 8816
* 11470 8
* 11470 5
* 11470 1
+ 11472 11473
= 11471 11474
all 11475
spec 74 10987 2351
spec 11476 112 11477
spec 11469 127 11478
subst 11438 11440 11173 11466 11479
refl 11193
law 11481
subst 11437 11191 11173 11480 11482
subst 11197 11198 11174 11435 11483
* 11147 1
+ 11024 11420
= 11485 11486
+ 11470 5
* 11488 1
+ 11473 59
= 11489 11490
all 11491
spec 80 10987 2351
spec 11492 11139 11493
spec 11487 11142 11494
subst 11172 11193 11174 11484 11495
subst 11172 11174 9903 11190 11496
refl 11169
law 11498
subst 11171 11163 9903 11497 11499
+ 1 11166
= 11167 11501
= 11165 1
+ 10557 10994
+ 10560 10997
= 11505 1
+ 9840 10994
+ 9887 10997
= 11508 9916
refl 11507
law 11510
subst 11509 10994 9851 11035 11511
+ 1 10997
= 11505 11513
refl 11504
law 11515
subst 11514 10557 9840 10606 11516
subst 11506 11507 11152 11512 11517
* 10551 128
+ 10560 10602
= 11519 11520
* 10614 8
* 10614 5
+ 11523 10617
= 11522 11524
all 11525
spec 74 64 2351
spec 11526 112 11527
spec 11521 127 11528
subst 11503 11504 11152 11518 11529
refl 11164
law 11531
subst 11502 11162 11152 11530 11532
subst 11168 11169 11153 11500 11533
* 11148 1
+ 10602 11485
= 11535 11536
spec 10620 11140 10621
spec 11537 11142 11538
subst 11151 11164 11153 11534 11539
subst 11151 11153 9867 11161 11540
* 11141 1436
* 11148 1837
= 11543 11535
+ 1 446
= 2409 11545
spec 15 127 2351
spec 11546 112 11547
refl 11542
law 11549
subst 11544 1436 11142 11548 11550
* 1 1837
= 8663 11552
= 8662 1
* 10627 11048
* 10629 10627
= 11556 1
+ 10988 11139
+ 10991 1
+ 10990 1
+ 10551 11560
= 11559 11561
+ 10615 1
+ 10614 8
= 11563 11564
all 11565
spec 23 64 2351
spec 11566 10987 11567
spec 11562 11139 11568
* 10406 11048
+ 11049 11570
* 10552 10627
+ 11050 11572
= 11573 1
+ 10988 11570
+ 10991 11572
= 11576 11559
= 11572 1
+ 10548 11138
+ 10553 1
+ 1 10553
= 11580 11581
spec 15 10548 2351
spec 11582 11138 11583
* 10406 10404
+ 10407 11585
* 10552 10406
+ 10633 11587
= 11588 1
+ 10548 11585
+ 10553 11587
= 11591 11580
= 11587 1
* 5 10838
* 5 9876
* 17 11595
= 11596 1
* 64 9844
spec 10604 9844 10605
* 59 9844
* 69 9876
* 1 9876
= 11601 11602
refl 11600
law 11604
subst 11603 59 64 10652 11605
= 1 11601
spec 84 9844 10657
subst 11607 11600 11594 11608 11605
subst 11597 11600 11598 11606 11609
subst 11597 11598 11138 11599 11610
* 590 10404
* 5 11612
* 597 10406
* 17 11614
= 11615 70
= 11614 1
* 1 10790
* 5 10792
= 11619 59
refl 11618
law 11621
subst 11620 10790 9844 10795 11622
* 8751 446
spec 10859 446 10860
* 8750 446
* 10357 590
= 11627 8751
refl 11626
law 11629
subst 11628 8750 8751 10664 11630
= 1 11627
spec 10360 446 10870
subst 11632 11626 11612 11633 11630
subst 11617 11626 11624 11631 11634
subst 11617 11624 11618 11625 11635
subst 11617 11618 10838 11623 11636
refl 11613
law 11638
subst 11616 11612 10838 11637 11639
spec 10584 10404 10585
subst 11593 11613 11594 11640 11641
subst 11593 11594 11138 11611 11642
refl 11590
law 11644
subst 11592 11585 11138 11643 11645
+ 1 11587
= 11588 11647
refl 11586
law 11649
subst 11648 10407 10548 10670 11650
subst 11589 11590 11579 11646 11651
* 10552 8
+ 10633 10582
= 11653 11654
* 11264 8
* 11264 5
* 11264 1
+ 11657 11658
= 11656 11659
all 11660
spec 74 10406 2351
spec 11661 1 11662
spec 11655 10404 11663
subst 11578 11586 11579 11652 11664
subst 11578 11579 11139 11584 11665
refl 11575
law 11667
subst 11577 11570 11139 11666 11668
+ 1 11572
= 11573 11670
refl 11571
law 11672
subst 11671 11049 10988 11089 11673
subst 11574 11575 11558 11669 11674
spec 10682 11048 10688
subst 11557 11571 11558 11675 11676
subst 11557 11558 11141 11569 11677
* 10627 7516
* 10629 1120
= 11680 10680
refl 11679
law 11682
subst 11681 7516 11048 11114 11683
* 1 1120
= 8662 11685
refl 7517
law 11687
subst 11686 1120 10627 10720 11688
subst 11554 11679 11555 11684 11689
subst 11554 11555 11141 11678 11690
refl 7518
law 11692
subst 11553 7517 11141 11691 11693
subst 8664 11542 11143 11551 11694
subst 8664 11143 9867 11541 11695
subst 8664 9867 8671 11136 11696
subst 8664 8671 7519 9838 11697
mp 7520 8661 11698
mp 7515 2351 11699
intro 11700
gen 11701
mp 7423 7424 11702
intro 11703
dne 11704
mp 7483 2351 11705
intro 11706
gen 11707
mp 7423 7424 11708
intro 11709
dne 11710
mp 7449 2351 11711
intro 11712
gen 11713
mp 7423 7424 11714
intro 11715
dne 11716
intro 11717
intro 11718
intro 11719
gen 11720
gen 11721
gen 11722
gen 11723
gen 11724
mp 1875 7397 11725
intro 11726
imp 262 1545
= 2 17
imp 11729 89
all 11730
imp 11731 89
= 1547 446
imp 1461 1605
imp 11734 89
imp 11735 89
imp 11733 11736
imp 11737 89
imp 11738 89
all 11739
imp 11740 89
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
all 11745
imp 11746 89
imp 11747 89
all 11748
imp 11749 89
imp 11732 11750
imp 11751 89
imp 11728 11752
imp 11753 89
* 55 51
= 11755 1
+ 0 5
= 11757 5
+ 0 17
= 11759 17
= 11755 5
= 740 0
imp 11762 89
all 11763
imp 11764 89
imp 11765 1545
= 2 112
imp 11767 89
all 11768
imp 11769 89
= 1547 590
imp 1214 1605
imp 11772 89
imp 11773 89
imp 11771 11774
imp 11775 89
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
all 11780
imp 11781 89
imp 11782 89
all 11783
imp 11784 89
imp 11785 89
all 11786
imp 11787 89
imp 11770 11788
imp 11789 89
imp 11766 11790
imp 11791 89
imp 11761 11792
imp 978 11793
imp 312 11794
imp 1016 11795
imp 11760 11796
= 1547 112
imp 1598 4766
imp 1146 11799
imp 1596 11800
imp 7151 11801
imp 11798 11802
all 11803
+ 0 127
= 11805 127
= 740 1470
imp 11807 89
all 11808
imp 11809 89
+ 1475 112
= 17 11811
imp 11812 89
all 11813
imp 11814 89
imp 11815 89
imp 11810 11816
imp 11817 89
imp 11818 89
imp 1468 11819
imp 11820 89
imp 11821 89
imp 258 11822
imp 11823 89
imp 11824 89
all 11825
imp 11826 89
imp 11827 89
all 11828
imp 11829 89
imp 4792 1545
imp 1675 1605
imp 11832 89
imp 11833 89
imp 4798 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
all 11846
imp 11847 89
imp 4797 11848
imp 11849 89
imp 11831 11850
imp 11851 89
imp 1598 11852
imp 11830 11853
imp 1596 11854
imp 1572 11855
imp 11806 11856
all 11857
all 11858
imp 4850 1545
imp 2439 1605
imp 11861 89
imp 11862 89
imp 4856 11863
imp 11864 89
imp 11865 89
all 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
all 11875
imp 11876 89
imp 4855 11877
imp 11878 89
imp 11860 11879
imp 11880 89
imp 1598 11881
imp 1146 11882
imp 1596 11883
imp 1461 11884
imp 11733 11885
all 11886
all 11887
all 11888
= 1023 0
imp 11890 89
all 11891
imp 11892 89
imp 11893 1028
= 2 597
imp 11895 89
all 11896
imp 11897 89
= 1547 1036
imp 1596 1152
imp 11900 89
imp 11901 89
imp 1075 11902
imp 11903 89
imp 11904 89
imp 11899 11905
imp 11906 89
imp 11907 89
all 11908
imp 11909 89
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
all 11917
imp 11918 89
imp 11898 11919
imp 11920 89
imp 11894 11921
imp 11922 89
imp 1251 11923
imp 1146 11924
imp 1596 11925
imp 1214 11926
imp 11771 11927
all 11928
all 11929
all 11930
all 11931
spec 7365 0 7366
spec 11932 51 11933
spec 11889 5 11934
spec 11859 1 11935
spec 11804 51 11936
spec 11797 1 11937
spec 3 5 2351
mp 11758 11938 11939
mp 847 11940 2351
mp 312 11941 2351
mp 847 11942 2351
* 244 51
= 11944 1
= 11944 52
refl 11755
law 11947
subst 11946 55 1 11103 11948
subst 11945 52 1 7382 11949
mp 11756 11943 11950
mp 11754 2351 11951
intro 11952
gen 11953
mp 891 7081 11954
intro 11955
dne 11956
gen 11957
mp 1627 11727 11958
intro 11959
spec 181 590 2351
= 3004 5
imp 11962 89
all 11963
imp 11964 89
= 3886 5
imp 11966 89
all 11967
imp 11968 89
imp 11965 11969
imp 6407 11970
= 4084 17
imp 11972 89
all 11973
imp 11974 89
= 4084 5
imp 11976 89
all 11977
imp 11978 89
imp 108 11979
imp 11975 11980
all 11981
spec 125 848 2351
spec 11982 446 11983
spec 11971 590 11984
mp 1027 11985 2351
spec 1032 112 2351
mp 1178 11987 2351
intro 11988
mp 1034 11986 11989
mp 7285 11961 11990
intro 11991
dne 11992
intro 11993
mp 1029 2351 11994
+ 765 590
= 11996 798
imp 8629 3612
imp 11998 89
imp 11999 89
imp 2463 12000
imp 12001 89
imp 12002 89
imp 2439 12003
imp 12004 89
imp 12005 89
imp 11997 12006
imp 12007 89
imp 12008 89
all 12009
imp 12010 89
imp 12011 89
all 12012
imp 12013 89
imp 12014 89
all 12015
imp 12016 89
spec 1170 112 2351
+ 597 446
= 12019 765
= 1023 1650
imp 12021 89
all 12022
imp 12023 89
+ 1655 597
= 17 12025
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
imp 12024 12030
imp 12031 89
imp 12032 89
imp 1647 12033
imp 12034 89
imp 12035 89
imp 258 12036
imp 12037 89
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
imp 9155 89
imp 7421 12045
imp 12046 89
imp 12047 89
imp 1699 12048
imp 12049 89
imp 12050 89
imp 12044 12051
imp 12052 89
imp 12053 89
imp 12020 12054
imp 12055 89
imp 12056 89
all 12057
imp 12058 89
imp 12059 89
all 12060
imp 12061 89
spec 12015 17 2351
= 5225 597
= 2403 1323
imp 12065 89
all 12066
imp 12067 89
+ 1328 590
= 17 12069
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
imp 12068 12074
imp 12075 89
imp 12076 89
imp 1320 12077
imp 12078 89
imp 12079 89
imp 258 12080
imp 12081 89
imp 12082 89
all 12083
imp 12084 89
imp 12085 89
all 12086
imp 12087 89
imp 9056 89
imp 11830 12089
imp 12090 89
imp 12091 89
imp 1214 12092
imp 12093 89
imp 12094 89
imp 12088 12095
imp 12096 89
imp 12097 89
imp 12064 12098
imp 12099 89
imp 12100 89
all 12101
imp 12102 89
spec 12060 5 2351
spec 12101 1 2351
mp 1178 2351 2351
mp 1214 2351 2351
mp 1249 2351 2351
mp 1146 2351 2351
mp 1251 12109 2351
intro 12110
mp 1271 12108 12111
intro 12112
mp 1274 12107 12113
intro 12114
mp 1277 12106 12115
intro 12116
mp 1280 12105 12117
intro 12118
mp 12103 12104 12119
intro 12120
mp 12062 12063 12121
intro 12122
mp 12017 12018 12123
intro 12124
intro 12125
mp 1173 11995 12126
intro 12127
intro 12128
intro 12129
intro 12130
intro 12131
intro 12132
gen 12133
gen 12134
gen 12135
gen 12136
gen 12137
gen 12138
gen 12139
mp 1540 11960 12140
intro 12141
intro 5610
mp 1435 2351 12143
spec 181 5 2351
= 740 5
imp 12146 89
all 12147
imp 12148 89
imp 108 12149
imp 1267 12150
imp 108 6271
imp 5663 12152
all 12153
spec 125 6 2351
spec 12154 1 12155
spec 12151 5 12156
mp 186 12157 2351
mp 204 12158 2351
mp 7085 12145 12159
intro 12160
dne 12161
intro 12162
mp 1522 12144 12163
intro 12164
intro 12165
gen 12166
gen 12167
mp 1528 12142 12168
intro 12169
= 127 112
imp 1146 89
all 12172
spec 892 17 2351
= 446 127
= 69 193
imp 12176 89
all 12177
= 59 0
imp 12179 89
spec 198 59 2351
= 0 59
imp 326 5602
spec 189 0 2351
spec 12183 59 12184
= 313 148
imp 12186 89
all 12187
imp 12188 89
imp 326 12189
imp 571 12190
spec 333 5 2351
spec 12191 1 12192
imp 8573 326
spec 991 590 2351
spec 12194 5 12195
mp 1372 12196 2351
mp 322 12193 12197
imp 11830 326
spec 991 112 2351
spec 12199 1 12200
mp 1146 12201 2351
mp 326 12198 12202
mp 330 12185 12203
= 1 69
refl 59
law 12206
subst 12205 59 0 2351 12207
mp 12182 12204 12208
intro 12209
mp 12180 12181 12210
= 590 446
* 590 193
* 446 193
= 12213 12214
* 597 193
= 12216 12213
= 597 590
imp 12217 12218
* 765 193
= 12220 221
= 765 5
imp 12221 12222
all 12223
spec 229 590 2351
spec 12224 446 12225
spec 12219 1 12226
= 8740 8750
* 597 430
= 12229 1
* 446 69
* 430 597
= 12232 1
= 127 1
* 69 446
* 430 590
= 12236 1
* 590 430
= 1 12238
= 12238 1
* 446 10551
* 590 10614
= 12242 1
* 5 8728
* 17 8731
= 12245 70
refl 12244
law 12247
subst 12246 8728 8695 8754 12248
* 10371 17
spec 10375 17 10381
* 10335 17
* 8729 112
= 12253 8806
refl 12252
law 12255
subst 12254 10335 10371 10387 12256
= 1 12253
spec 10394 17 10395
subst 12258 12252 12241 12259 12256
subst 12243 12252 12250 12257 12260
subst 12243 12250 12244 12251 12261
subst 12243 12244 9873 12249 12262
= 12238 8750
= 335 8806
spec 66 17 2351
spec 12265 5 12266
refl 12231
law 12268
subst 12264 69 10551 12267 12269
subst 12240 12241 9873 12263 12270
subst 12239 12231 9873 12271 12269
* 17 335
= 10617 12273
spec 10379 17 10380
spec 12274 446 12275
= 12236 8751
refl 12235
law 12278
subst 12277 69 10551 12267 12279
subst 12237 10997 9873 12276 12280
subst 12237 9873 12231 12272 12281
= 1 12236
= 2687 765
= 2133 798
* 335 590
= 12286 127
imp 7421 12287
imp 9054 12288
imp 9154 12289
imp 12285 12290
imp 9128 12291
= 2625 1036
= 3886 1050
imp 12294 89
all 12295
imp 12296 89
+ 1055 765
= 17 12298
imp 12299 89
all 12300
imp 12301 89
imp 12302 89
imp 12297 12303
imp 12304 89
imp 12305 89
imp 1045 12306
imp 12307 89
imp 12308 89
imp 258 12309
imp 12310 89
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
all 12315
imp 12316 89
= 3610 446
imp 8629 12318
imp 1112 12319
imp 12317 12320
imp 12293 12321
imp 9262 12322
all 12323
= 2699 1179
imp 8573 1148
imp 3070 12326
imp 3930 12327
imp 12325 12328
imp 9372 12329
all 12330
all 12331
= 798 0
imp 9385 12333
* 59 1047
= 12335 17
imp 12336 89
imp 1146 12337
imp 12338 89
imp 12339 89
imp 9451 12340
imp 12341 89
imp 12342 89
imp 9427 12343
imp 12344 89
imp 12345 89
imp 9393 12346
imp 12347 89
imp 12348 89
all 12349
imp 12350 89
imp 12351 89
all 12352
imp 12353 89
imp 12354 89
all 12355
imp 12356 89
imp 12357 89
all 12358
imp 12359 89
imp 9391 12360
imp 12361 89
imp 12334 12362
imp 12363 89
imp 1146 9000
imp 8998 12365
imp 4128 12366
imp 8974 12367
imp 12364 12368
all 12369
all 12370
all 12371
= 9484 1047
imp 12373 89
all 12374
imp 12375 89
imp 12376 1028
+ 1047 1
= 12378 1076
imp 12379 89
all 12380
imp 12381 89
+ 3011 112
= 12383 3181
= 637 9402
imp 12385 89
all 12386
imp 12387 89
+ 9407 127
= 17 12389
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
imp 12388 12394
imp 12395 89
imp 12396 89
imp 9400 12397
imp 12398 89
imp 12399 89
imp 258 12400
imp 12401 89
imp 12402 89
all 12403
imp 12404 89
imp 12405 89
all 12406
imp 12407 89
imp 12408 1152
imp 12409 89
imp 12410 89
imp 9528 12411
imp 12412 89
imp 12413 89
imp 12384 12414
imp 12415 89
imp 12416 89
all 12417
imp 12418 89
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
all 12423
imp 12424 89
imp 12425 89
all 12426
imp 12427 89
imp 12382 12428
imp 12429 89
imp 12377 12430
imp 12431 89
imp 9098 1252
imp 4302 12433
imp 9074 12434
imp 12432 12435
all 12436
all 12437
all 12438
all 12439
+ 3720 1
= 12441 590
imp 12442 89
all 12443
imp 12444 89
imp 12445 1028
= 1030 1038
imp 12447 89
all 12448
imp 12449 89
= 1035 4200
v n23
= 169 12452
imp 12453 89
all 12454
imp 12455 89
imp 12456 297
all 12457
all 12458
* 8125 5
s 12460
= 1046 12461
imp 12462 89
all 12463
imp 12464 89
* 1 12461
+ 12466 446
= 17 12467
imp 12468 89
all 12469
imp 12470 89
imp 12471 89
imp 12465 12472
imp 12473 89
imp 12474 89
imp 12459 12475
imp 12476 89
imp 12477 89
imp 258 12478
imp 12479 89
imp 12480 89
all 12481
imp 12482 89
imp 12483 89
all 12484
imp 12485 89
imp 12486 1155
imp 12487 89
imp 12488 89
imp 12451 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
all 12498
imp 12499 89
imp 12500 89
all 12501
imp 12502 89
imp 12450 12503
imp 12504 89
imp 12446 12505
imp 12506 89
= 1177 1076
imp 9208 1253
imp 12508 12509
imp 12507 12510
all 12511
all 12512
all 12513
all 12514
all 12515
spec 1262 765 2351
spec 12516 597 12517
spec 12440 446 12518
spec 12372 127 12519
spec 12332 112 12520
spec 12324 17 12521
spec 12292 5 12522
mp 9028 12523 2351
mp 12284 12524 2351
mp 9054 12525 2351
mp 1348 12526 2351
mp 1495 12527 2351
subst 12283 12235 112 12528 12279
subst 12234 12235 12231 12282 12529
imp 8966 9066
imp 8998 9104
imp 12532 89
imp 12533 89
imp 4128 12534
imp 12535 89
imp 12536 89
imp 8974 12537
imp 12538 89
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
all 12546
imp 12547 89
imp 12548 89
all 12549
imp 12550 89
imp 8972 12551
imp 12552 89
imp 12531 12553
imp 12554 89
imp 9065 9166
imp 9098 9238
imp 12557 89
imp 12558 89
imp 4302 12559
imp 12560 89
imp 12561 89
imp 9074 12562
imp 12563 89
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
all 12571
imp 12572 89
imp 12573 89
all 12574
imp 12575 89
imp 9072 12576
imp 12577 89
imp 12556 12578
imp 12579 89
* 335 597
= 12581 127
imp 7421 12582
imp 9054 12583
imp 9154 12584
imp 12285 12585
imp 12580 12586
imp 9165 9276
imp 9232 9348
imp 12589 89
imp 12590 89
imp 9208 12591
imp 12592 89
imp 12593 89
imp 9174 12594
imp 12595 89
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
all 12606
imp 12607 89
imp 9172 12608
imp 12609 89
imp 12588 12610
imp 12611 89
= 1147 446
imp 8629 12613
imp 1112 12614
imp 12317 12615
imp 12293 12616
imp 12612 12617
all 12618
imp 9275 12333
imp 9342 12340
imp 12621 89
imp 12622 89
imp 9318 12623
imp 12624 89
imp 12625 89
imp 9284 12626
imp 12627 89
imp 12628 89
all 12629
imp 12630 89
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
imp 9282 12640
imp 12641 89
imp 12620 12642
imp 12643 89
imp 8573 9000
imp 3070 12645
imp 3930 12646
imp 12325 12647
imp 12644 12648
all 12649
all 12650
= 1036 0
imp 9385 12652
* 59 1076
= 12654 17
imp 12655 89
imp 1146 12656
imp 12657 89
imp 12658 89
imp 9451 12659
imp 12660 89
imp 12661 89
imp 9427 12662
imp 12663 89
imp 12664 89
imp 9393 12665
imp 12666 89
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
all 12671
imp 12672 89
imp 12673 89
all 12674
imp 12675 89
imp 12676 89
all 12677
imp 12678 89
imp 9391 12679
imp 12680 89
imp 12653 12681
imp 12682 89
imp 1146 9100
imp 8998 12684
imp 4128 12685
imp 8974 12686
imp 12683 12687
all 12688
all 12689
all 12690
spec 12440 590 12518
spec 12691 127 12692
spec 12651 112 12693
spec 12619 17 12694
spec 12587 5 12695
mp 12555 12696 2351
mp 12284 12697 2351
mp 9054 12698 2351
mp 1348 12699 2351
mp 1495 12700 2351
subst 12233 112 12231 12530 12701
= 1 12232
* 10551 590
spec 12274 590 12275
= 12232 8741
refl 11063
law 12707
subst 12706 69 10551 12267 12708
subst 12233 12704 10990 12705 12709
subst 12703 11063 10990 12710 12708
* 590 10551
* 597 10614
= 12713 1
* 5 8729
* 17 8732
= 12716 70
refl 12715
law 12718
subst 12717 8729 8696 8744 12719
* 10406 17
spec 10584 17 10585
* 10415 17
* 10697 112
= 12724 8806
refl 12723
law 12726
subst 12725 10415 10406 10703 12727
= 1 12724
spec 10846 17 10847
subst 12729 12723 12712 12730 12727
subst 12714 12723 12721 12728 12731
subst 12714 12721 12715 12722 12732
subst 12714 12715 10990 12720 12733
= 12229 8740
* 590 69
refl 12736
law 12737
subst 12735 69 10551 12267 12738
subst 12230 12712 10990 12734 12739
subst 12230 10990 11063 12711 12740
subst 12230 11063 12231 12702 12741
subst 12228 69 193 2351 12742
mp 12215 12227 12743
mp 12212 2351 12744
intro 12745
gen 12746
mp 12178 12211 12747
intro 12748
dne 12749
mp 12175 2351 12750
intro 12751
gen 12752
mp 12173 12174 12753
intro 12754
dne 12755
mp 12171 2351 12756
intro 12757
gen 12758
mp 7423 7424 12759
intro 12760
dne 12761
mp 6263 2351 12762
intro 12763
gen 12764
mp 7423 7424 12765
intro 12766
dne 12767
mp 37 2351 12768
intro 12769
gen 12770
mp 1310 6280 12771
intro 12772
dne 12773
mp 104 2351 12774
intro 12775
spec 6999 1 7000
mp 1305 12777 2351
mp 1427 12778 2351
subst 4463 1 0 12779 4734
subst 2349 0 1 12780 7003
mp 104 2351 12781
intro 12782
mp 6262 12776 12783
intro 12784
dne 12785
intro 12786
intro 12787
gen 12788
gen 12789
gen 12790
gen 12791
mp 1433 12170 12792
intro 12793
mp 1268 2351 2351
intro 12795
intro 12796
mp 1295 2351 12797
intro 12798
dne 12799
mp 1267 12800 2351
intro 12801
intro 12802
gen 12803
gen 12804
gen 12805
mp 1301 12794 12806
intro 12807
mp 1173 2351 2351
intro 12809
intro 12810
mp 1175 2351 12811
intro 12812
dne 12813
mp 1034 12814 11989
= 12235 112
= 12236 127
* 127 112
* 12818 597
= 12819 446
* 11011 765
= 12821 590
* 10790 798
= 12823 1
= 1 597
= 4084 1050
imp 12826 89
all 12827
imp 12828 89
+ 1055 798
= 17 12830
imp 12831 89
all 12832
imp 12833 89
imp 12834 89
imp 12829 12835
imp 12836 89
imp 12837 89
imp 1045 12838
imp 12839 89
imp 12840 89
imp 258 12841
imp 12842 89
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
all 12847
imp 12848 89
= 4258 3905
imp 12850 89
all 12851
imp 12852 89
+ 3910 1036
= 17 12854
imp 12855 89
all 12856
imp 12857 89
imp 12858 89
imp 12853 12859
imp 12860 89
imp 12861 89
imp 3903 12862
imp 12863 89
imp 12864 89
imp 258 12865
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
imp 12870 89
all 12871
imp 12872 89
= 740 3905
imp 12874 89
all 12875
imp 12876 89
+ 3910 112
= 17 12878
imp 12879 89
all 12880
imp 12881 89
imp 12882 89
imp 12877 12883
imp 12884 89
imp 12885 89
imp 3903 12886
imp 12887 89
imp 12888 89
imp 258 12889
imp 12890 89
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
all 12895
imp 12896 89
= 597 1
imp 12897 12898
imp 12873 12899
= 740 4103
imp 12901 89
all 12902
imp 12903 89
+ 4108 112
= 17 12905
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
imp 12904 12910
imp 12911 89
imp 12912 89
imp 4101 12913
imp 12914 89
imp 12915 89
imp 258 12916
imp 12917 89
imp 12918 89
all 12919
imp 12920 89
imp 12921 89
all 12922
imp 12923 89
imp 12924 104
imp 9098 12925
all 12926
spec 1020 1036 2351
spec 12927 590 12928
spec 12900 17 12929
mp 12849 12930 2351
mp 1075 12931 2351
refl 590
law 12933
subst 12825 590 17 12932 12934
* 10404 798
= 12936 112
= 1 590
= 3886 1087
imp 12939 89
all 12940
imp 12941 89
+ 1092 765
= 17 12943
imp 12944 89
all 12945
imp 12946 89
imp 12947 89
imp 12942 12948
imp 12949 89
imp 12950 89
imp 1083 12951
imp 12952 89
imp 12953 89
imp 258 12954
imp 12955 89
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
all 12960
imp 12961 89
= 740 1050
imp 12963 89
all 12964
imp 12965 89
+ 1055 112
= 17 12967
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
imp 12966 12972
imp 12973 89
imp 12974 89
imp 1045 12975
imp 12976 89
imp 12977 89
imp 258 12978
imp 12979 89
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
all 12984
imp 12985 89
= 590 1
imp 12986 12987
imp 12849 12988
imp 12897 104
imp 8998 12990
all 12991
spec 1020 798 2351
spec 12992 446 12993
spec 12989 5 12994
mp 12962 12995 2351
mp 1112 12996 2351
refl 446
law 12998
subst 12938 446 5 12997 12999
* 70 798
= 13001 112
= 1 446
= 1023 1323
imp 13004 89
all 13005
imp 13006 89
+ 1328 597
= 17 13008
imp 13009 89
all 13010
imp 13011 89
imp 13012 89
imp 13007 13013
imp 13014 89
imp 13015 89
imp 1320 13016
imp 13017 89
imp 13018 89
imp 258 13019
imp 13020 89
imp 13021 89
all 13022
imp 13023 89
imp 13024 89
all 13025
imp 13026 89
= 3886 1650
imp 13028 89
all 13029
imp 13030 89
+ 1655 765
= 17 13032
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
imp 13031 13037
imp 13038 89
imp 13039 89
imp 1647 13040
imp 13041 89
imp 13042 89
imp 258 13043
imp 13044 89
imp 13045 89
all 13046
imp 13047 89
imp 13048 89
all 13049
imp 13050 89
= 446 1
imp 8517 13052
imp 13051 13053
= 740 1087
imp 13055 89
all 13056
imp 13057 89
+ 1092 112
= 17 13059
imp 13060 89
all 13061
imp 13062 89
imp 13063 89
imp 13058 13064
imp 13065 89
imp 13066 89
imp 1083 13067
imp 13068 89
imp 13069 89
imp 258 13070
imp 13071 89
imp 13072 89
all 13073
imp 13074 89
imp 13075 89
all 13076
imp 13077 89
imp 13078 104
imp 1112 13079
all 13080
spec 1020 597 2351
spec 13081 127 13082
spec 13054 1 13083
mp 13027 13084 2351
imp 589 297
all 13086
all 13087
* 380 5
s 13089
= 637 13090
imp 13091 89
all 13092
imp 13093 89
* 1 13090
+ 13095 127
= 17 13096
imp 13097 89
all 13098
imp 13099 89
imp 13100 89
imp 13094 13101
imp 13102 89
imp 13103 89
imp 13088 13104
imp 13105 89
imp 13106 89
imp 258 13107
imp 13108 89
imp 13109 89
all 13110
imp 13111 89
imp 13112 89
all 13113
imp 13114 89
+ 798 597
= 1035 13116
+ 1 765
= 4442 13118
= 127 765
imp 13119 13120
= 11545 13
= 446 5
imp 13122 13123
all 13124
spec 46 112 2351
spec 13125 597 13126
spec 13121 798 13127
+ 1036 127
= 13129 1
+ 1036 765
= 1 13131
refl 13116
law 13133
subst 13132 13116 1036 2351 13134
subst 13130 1036 13116 13135 2351
mp 13117 13128 13136
subst 13115 112 597 13137 2351
mp 8573 13085 13138
refl 127
law 13140
subst 13003 127 1 13139 13141
subst 13002 1 127 13142 2351
subst 12937 5 446 13000 13143
subst 12824 17 590 12935 13144
intro 13145
mp 1148 2351 2351
intro 13147
intro 13148
mp 1150 2351 13149
intro 13150
dne 13151
mp 1148 13146 13152
intro 13153
intro 12109
intro 13155
mp 1150 2351 13156
intro 13157
dne 13158
mp 1146 13154 13159
intro 13160
mp 1151 2351 2351
intro 13162
intro 13163
mp 1153 2351 13164
intro 13165
dne 13166
mp 1151 13161 13167
intro 13168
mp 1112 2351 2351
intro 13170
intro 13171
mp 1153 2351 13172
intro 13173
dne 13174
mp 1112 13169 13175
intro 13176
mp 1154 2351 2351
intro 13178
intro 13179
mp 1156 2351 13180
intro 13181
dne 13182
mp 1154 13177 13183
intro 13184
mp 1075 2351 2351
intro 13186
intro 13187
mp 1156 2351 13188
intro 13189
dne 13190
mp 1075 13185 13191
intro 13192
mp 1157 2351 2351
intro 13194
intro 13195
mp 1159 2351 13196
intro 13197
dne 13198
mp 1157 13193 13199
intro 13200
mp 1037 2351 2351
intro 13202
intro 13203
mp 1159 2351 13204
intro 13205
dne 13206
mp 1037 13201 13207
intro 13208
mp 1160 13209 2351
mp 12822 2351 13210
intro 13211
gen 13212
mp 1162 2351 13213
intro 13214
dne 13215
mp 12820 2351 13216
intro 13217
gen 13218
mp 1165 2351 13219
intro 13220
dne 13221
mp 12817 2351 13222
intro 13223
gen 13224
mp 1168 2351 13225
intro 13226
dne 13227
mp 12816 2351 13228
intro 13229
gen 13230
mp 1171 12815 13231
intro 13232
dne 13233
intro 13234
intro 13235
intro 13236
intro 13237
intro 13238
gen 13239
gen 13240
gen 13241
gen 13242
gen 13243
gen 13244
gen 13245
mp 1263 12808 13246
intro 13247
= 169 1022
imp 13249 89
all 13250
imp 13251 89
imp 13252 297
all 13253
all 13254
* 1794 5
s 13256
= 637 13257
imp 13258 89
all 13259
imp 13260 89
* 1 13257
+ 13262 127
= 17 13263
imp 13264 89
all 13265
imp 13266 89
imp 13267 89
imp 13261 13268
imp 13269 89
imp 13270 89
imp 13255 13271
imp 13272 89
imp 13273 89
imp 258 13274
imp 13275 89
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
all 13280
imp 13281 89
= 740 13257
imp 13283 89
all 13284
imp 13285 89
+ 13262 112
= 17 13287
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
imp 13286 13292
imp 13293 89
imp 13294 89
imp 13255 13295
imp 13296 89
imp 13297 89
imp 258 13298
imp 13299 89
imp 13300 89
all 13301
imp 13302 89
imp 13303 89
all 13304
imp 13305 89
imp 13306 104
imp 13282 13307
all 13308
all 13309
imp 1020 13310
all 13311
imp 917 104
imp 1596 13313
all 13314
all 13315
ind 1020
spec 919 1 2351
mp 917 13318 2351
subst 4463 1 51 13319 4734
spec 919 5 2351
mp 1596 13321 2351
subst 2349 51 1 13320 13322
intro 13323
intro 13324
gen 13325
gen 13326
mp 13316 13317 13327
= 17 385
imp 13329 89
imp 1146 13330
imp 13331 89
imp 13332 89
all 13333
= 169 1222
imp 13335 89
all 13336
imp 13337 89
imp 13338 297
all 13339
all 13340
* 3640 5
s 13342
= 740 13343
imp 13344 89
all 13345
imp 13346 89
* 1 13343
+ 13348 112
= 17 13349
imp 13350 89
all 13351
imp 13352 89
imp 13353 89
imp 13347 13354
imp 13355 89
imp 13356 89
imp 13341 13357
imp 13358 89
imp 13359 89
imp 258 13360
imp 13361 89
imp 13362 89
all 13363
imp 13364 89
imp 13365 89
all 13366
imp 13367 89
= 5 646
imp 13369 89
imp 11830 13370
imp 13371 89
imp 13372 89
all 13373
imp 13374 89
imp 13368 13375
spec 988 17 2351
spec 13376 5 13377
mp 13282 13378 2351
= 17 646
imp 13380 89
imp 11830 13381
imp 13382 89
imp 13383 89
all 13384
= 637 13343
imp 13386 89
all 13387
imp 13388 89
+ 13348 127
= 17 13390
imp 13391 89
all 13392
imp 13393 89
imp 13394 89
imp 13389 13395
imp 13396 89
imp 13397 89
imp 13341 13398
imp 13399 89
imp 13400 89
imp 258 13401
imp 13402 89
imp 13403 89
all 13404
imp 13405 89
imp 13406 89
all 13407
imp 13408 89
= 169 1187
imp 13410 89
all 13411
imp 13412 89
imp 13413 297
all 13414
all 13415
* 3708 5
s 13417
= 740 13418
imp 13419 89
all 13420
imp 13421 89
* 1 13418
+ 13423 112
= 17 13424
imp 13425 89
all 13426
imp 13427 89
imp 13428 89
imp 13422 13429
imp 13430 89
imp 13431 89
imp 13416 13432
imp 13433 89
imp 13434 89
imp 258 13435
imp 13436 89
imp 13437 89
all 13438
imp 13439 89
imp 13440 89
all 13441
imp 13442 89
= 5 7516
imp 13444 89
imp 7421 13445
imp 13446 89
imp 13447 89
all 13448
imp 13449 89
imp 13443 13450
spec 988 112 2351
spec 13451 5 13452
mp 13409 13453 2351
= 8681 1
mp 13380 2351 2351
intro 13456
intro 13457
mp 13382 2351 13458
intro 13459
dne 13460
subst 3566 17 646 13461 4440
= 8681 7516
imp 7421 2349
imp 1461 13464
imp 8629 104
imp 1372 13466
all 13467
spec 13468 5 2351
spec 13465 1 13469
= 112 643
imp 13471 89
imp 1495 13472
mp 1495 2351 2351
intro 13474
intro 13475
mp 13473 2351 13476
intro 13477
dne 13478
mp 1495 13470 13479
mp 11830 2351 2351
intro 13481
intro 13482
mp 13382 2351 13483
intro 13484
dne 13485
mp 11830 13480 13486
refl 643
law 13488
subst 13463 5 1 13487 13489
subst 13455 646 17 13462 13490
mp 13471 2351 2351
intro 13492
intro 13493
mp 13473 2351 13494
intro 13495
dne 13496
subst 12234 643 17 13491 13497
mp 6263 2351 13498
intro 13499
gen 13500
mp 13385 13454 13501
intro 13502
dne 13503
mp 37 2351 13504
intro 13505
gen 13506
mp 13334 13379 13507
intro 13508
dne 13509
intro 13510
intro 13511
gen 13512
gen 13513
intro 13514
gen 13515
mp 13312 13328 13516
mp 1021 13248 13517
intro 13518
imp 944 326
all 13520
imp 991 13521
all 13522
imp 917 326
all 13524
ind 991
spec 317 0 2351
subst 326 51 1 13320 13527
intro 13528
gen 13529
mp 13525 13526 13530
= 5 385
imp 13532 89
imp 1146 13533
imp 13534 89
imp 13535 89
all 13536
imp 13537 89
imp 13306 13538
spec 988 5 2351
spec 13539 1 13540
mp 944 13541 2351
subst 6673 5 979 2351 6929
= 313 380
imp 13544 89
all 13545
imp 13546 89
= 313 636
imp 13548 89
all 13549
imp 13550 89
= 313 643
imp 13552 89
all 13553
imp 13554 89
imp 326 13555
imp 13551 13556
spec 333 168 2351
spec 13557 1 13558
spec 317 17 2351
mp 13547 13559 13560
imp 1146 326
spec 13562 1 2351
mp 978 13563 2351
mp 326 13561 13564
subst 326 979 5 13543 13565
intro 13566
mp 980 2351 2351
intro 13568
intro 13569
mp 982 2351 13570
intro 13571
dne 13572
mp 980 13567 13573
intro 13574
mp 978 2351 2351
intro 13576
intro 13577
mp 982 2351 13578
intro 13579
dne 13580
mp 978 13575 13581
intro 13582
mp 983 13583 2351
mp 322 2351 13584
intro 13585
gen 13586
mp 985 13542 13587
intro 13588
dne 13589
intro 13590
gen 13591
intro 13592
gen 13593
mp 13523 13531 13594
mp 992 13519 13595
intro 13596
imp 13334 89
= 112 646
imp 13599 89
imp 11830 13600
imp 13601 89
imp 13602 89
all 13603
imp 13604 89
s 8681
= 7 13606
imp 13607 89
all 13608
imp 13609 89
* 1 13606
+ 13611 5
= 112 13612
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
imp 13610 13617
imp 13618 89
imp 13619 89
all 13620
= 446 270
imp 13622 89
all 13623
imp 13624 89
imp 13625 89
imp 268 13626
imp 13627 89
imp 13628 89
all 13629
imp 13630 89
all 13631
spec 417 5 2351
spec 13632 1 13633
spec 415 112 13634
= 127 7516
imp 13636 89
imp 7421 13637
imp 13638 89
imp 13639 89
all 13640
imp 13641 89
spec 13640 1 2351
= 127 251
imp 13644 89
all 13645
imp 13646 89
imp 13647 89
imp 249 13648
imp 13649 89
= 590 270
imp 13651 89
all 13652
imp 13653 89
imp 13654 89
imp 268 13655
imp 13656 89
= 590 289
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
imp 287 13662
imp 13663 89
imp 13657 13664
imp 1116 13665
all 13666
all 13667
= 169 1121
imp 13669 89
all 13670
imp 13671 89
+ 1126 17
= 127 13673
imp 13674 89
all 13675
imp 13676 89
imp 13677 89
imp 13672 13678
imp 13679 89
imp 13680 89
imp 13668 13681
imp 13682 89
imp 13683 89
imp 13650 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
spec 11828 17 2351
s 8708
= 243 13691
imp 13692 89
all 13693
imp 13694 89
* 1 13691
+ 13696 51
= 112 13697
imp 13698 89
all 13699
imp 13700 89
imp 13701 89
imp 13695 13702
imp 13703 89
* 281 127
s 13705
= 280 13706
imp 13707 89
all 13708
imp 13709 89
* 1 13706
+ 13711 278
= 446 13712
imp 13713 89
all 13714
imp 13715 89
imp 13716 89
imp 13710 13717
imp 13718 89
imp 822 13719
imp 948 13720
all 13721
all 13722
imp 13723 13620
imp 13724 89
imp 13725 89
imp 13704 13726
imp 13727 89
spec 13687 5 2351
mp 13704 2351 2351
= 7 462
imp 13731 89
all 13732
imp 13733 89
* 1 462
+ 13735 5
= 590 13736
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
imp 13734 13741
imp 13742 89
+ 13090 1
* 5453 446
s 13745
= 13744 13746
imp 13747 89
all 13748
imp 13749 89
* 1 13746
+ 13751 13089
= 590 13752
imp 13753 89
all 13754
imp 13755 89
imp 13756 89
imp 13750 13757
imp 13758 89
imp 13743 13759
imp 5409 13760
* 281 590
s 13762
= 280 13763
imp 13764 89
all 13765
imp 13766 89
* 1 13763
+ 13768 278
= 597 13769
imp 13770 89
all 13771
imp 13772 89
imp 13773 89
imp 13767 13774
imp 13775 89
imp 606 13776
imp 13413 13777
all 13778
spec 13779 5 2351
spec 13761 1 13780
= 3004 1022
imp 13782 89
all 13783
imp 13784 89
= 8447 5
imp 13786 89
all 13787
imp 13788 89
imp 13789 12149
imp 5378 13790
spec 12154 590 12155
spec 13791 848 13792
mp 948 13793 2351
spec 102 590 2351
mp 13785 13794 13795
mp 13252 13781 13796
mp 822 13797 2351
intro 13798
intro 13799
gen 13800
gen 13801
mp 13723 2351 13802
mp 13619 13803 2351
intro 13804
mp 13725 13730 13805
intro 13806
mp 13728 13729 13807
intro 13808
mp 13689 13690 13809
intro 13810
mp 11830 2351 13811
+ 953 1
* 1794 17
s 13814
= 13813 13815
imp 13816 89
all 13817
imp 13818 89
* 1 13815
+ 13820 952
= 112 13821
imp 13822 89
all 13823
imp 13824 89
imp 13825 89
imp 13819 13826
imp 13827 89
= 637 13815
imp 13829 89
all 13830
imp 13831 89
+ 13820 127
= 112 13833
imp 13834 89
all 13835
imp 13836 89
imp 13837 89
imp 13832 13838
imp 13839 89
* 3640 112
s 13841
= 1046 13842
imp 13843 89
all 13844
imp 13845 89
* 1 13842
+ 13847 446
= 127 13848
imp 13849 89
all 13850
imp 13851 89
imp 13852 89
imp 13846 13853
imp 13854 89
= 7 13842
imp 13856 89
all 13857
imp 13858 89
+ 13847 5
= 127 13860
imp 13861 89
all 13862
imp 13863 89
imp 13864 89
imp 13859 13865
imp 13866 89
imp 13867 12234
imp 13855 13868
* 3708 127
s 13870
= 169 13871
imp 13872 89
all 13873
imp 13874 89
* 1 13871
+ 13876 17
= 446 13877
imp 13878 89
all 13879
imp 13880 89
imp 13881 89
imp 13875 13882
imp 13883 89
= 7 13871
imp 13885 89
all 13886
imp 13887 89
+ 13876 5
= 446 13889
imp 13890 89
all 13891
imp 13892 89
imp 13893 89
imp 13888 13894
imp 13895 89
imp 13896 104
imp 13884 13897
all 13898
= 169 462
imp 13900 89
all 13901
imp 13902 89
+ 13735 17
= 590 13904
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
imp 13903 13909
imp 13910 89
imp 13743 104
imp 13911 13912
all 13913
all 13914
= 597 540
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
imp 538 13920
imp 13921 89
= 597 692
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
imp 691 13927
imp 13928 89
imp 13929 104
imp 13922 13930
all 13931
all 13932
all 13933
spec 705 17 2351
spec 13934 5 13935
spec 13915 636 13936
spec 13899 112 13937
spec 13869 646 13938
mp 13840 13939 2351
= 1046 638
imp 13941 89
all 13942
imp 13943 89
= 2403 848
imp 13945 89
all 13946
imp 13947 89
s 8684
= 7 13949
imp 13950 89
all 13951
imp 13952 89
* 1 13949
+ 13954 5
= 127 13955
imp 13956 89
all 13957
imp 13958 89
imp 13959 89
imp 13953 13960
imp 13961 89
+ 1121 1
= 13963 13842
imp 13964 89
all 13965
imp 13966 89
+ 13847 1120
= 127 13968
imp 13969 89
all 13970
imp 13971 89
imp 13972 89
imp 13967 13973
imp 13974 89
imp 13962 13975
imp 13948 13976
imp 13252 13720
all 13978
spec 13979 127 2351
spec 13977 1 13980
spec 92 636 2351
mp 13944 13981 13982
mp 13619 13983 2351
mp 13828 13940 13984
mp 13599 13812 13985
intro 13986
mp 13602 13643 13987
intro 13988
mp 13642 2351 13989
intro 13990
gen 13991
mp 13621 13635 13992
intro 13993
dne 13994
intro 13995
mp 932 2351 2351
intro 13997
intro 13998
mp 934 2351 13999
intro 14000
dne 14001
mp 932 13996 14002
intro 14003
mp 855 2351 2351
intro 14005
intro 14006
mp 934 2351 14007
intro 14008
dne 14009
mp 855 14004 14010
intro 14011
mp 935 2351 2351
intro 14013
intro 14014
mp 937 2351 14015
intro 14016
dne 14017
mp 935 14012 14018
intro 14019
mp 258 2351 2351
intro 14021
intro 14022
mp 937 2351 14023
intro 14024
dne 14025
mp 258 14020 14026
intro 14027
mp 938 14028 2351
mp 13605 2351 14029
intro 14030
gen 14031
mp 940 2351 14032
intro 14033
dne 14034
mp 13598 2351 14035
intro 14036
gen 14037
mp 943 2351 14038
intro 14039
dne 14040
intro 14041
gen 14042
gen 14043
mp 989 13597 14044
intro 14045
= 5 51
= 17 51
= 637 13691
imp 14049 89
all 14050
imp 14051 89
+ 13696 127
= 112 14053
imp 14054 89
all 14055
imp 14056 89
imp 14057 89
imp 14052 14058
imp 14059 89
= 7 13691
imp 14061 89
all 14062
imp 14063 89
+ 13696 5
= 112 14065
imp 14066 89
all 14067
imp 14068 89
imp 14069 89
imp 14064 14070
imp 14071 89
imp 14072 5015
imp 14060 14073
s 8711
= 169 14075
imp 14076 89
all 14077
imp 14078 89
* 1 14075
+ 14080 17
= 127 14081
imp 14082 89
all 14083
imp 14084 89
imp 14085 89
imp 14079 14086
imp 14087 89
= 7 14075
imp 14089 89
all 14090
imp 14091 89
+ 14080 5
= 127 14093
imp 14094 89
all 14095
imp 14096 89
imp 14097 89
imp 14092 14098
imp 14099 89
imp 14100 104
imp 14088 14101
all 14102
= 590 540
imp 14104 89
all 14105
imp 14106 89
imp 14107 89
imp 538 14108
imp 14109 89
= 590 692
imp 14111 89
all 14112
imp 14113 89
imp 14114 89
imp 691 14115
imp 14116 89
imp 14117 104
imp 14110 14118
all 14119
all 14120
all 14121
spec 705 5 2351
spec 14122 1 14123
spec 703 0 14124
spec 14103 17 14125
spec 14074 51 14126
mp 905 14127 2351
mp 258 14128 2351
intro 14129
mp 905 2351 2351
intro 14131
intro 14132
mp 907 2351 14133
intro 14134
dne 14135
mp 905 14130 14136
intro 14137
mp 300 2351 2351
intro 14139
intro 14140
mp 907 2351 14141
intro 14142
dne 14143
mp 300 14138 14144
intro 14145
mp 908 2351 2351
intro 14147
intro 14148
mp 910 2351 14149
intro 14150
dne 14151
mp 908 14146 14152
intro 14153
mp 910 2351 14023
intro 14155
dne 14156
mp 258 14154 14157
intro 14158
mp 911 14159 2351
mp 14048 2351 14160
intro 14161
gen 14162
mp 913 2351 14163
intro 14164
dne 14165
mp 14047 2351 14166
intro 14167
gen 14168
mp 916 2351 14169
intro 14170
dne 14171
intro 14172
gen 14173
mp 920 14046 14174
intro 14175
imp 944 89
all 14177
imp 14178 89
imp 892 14179
all 14180
imp 917 89
all 14182
imp 14183 89
ind 892
spec 14182 51 2351
mp 312 14186 2351
intro 14187
mp 14184 14185 14188
imp 13306 89
all 14190
imp 14191 89
spec 14190 58 2351
* 638 112
s 14194
+ 14195 1
= 14196 13257
imp 14197 89
all 14198
imp 14199 89
+ 13262 14194
= 17 14201
imp 14202 89
all 14203
imp 14204 89
imp 14205 89
imp 14200 14206
imp 14207 89
imp 14208 89
imp 13255 14209
imp 14210 89
imp 14211 89
imp 258 14212
imp 14213 89
imp 14214 89
all 14215
imp 14216 89
imp 14217 89
all 14218
imp 14219 89
imp 978 14220
spec 888 5 2351
spec 14221 1 14222
mp 847 14223 2351
mp 886 14193 14224
intro 14225
mp 14192 2351 14226
intro 14227
gen 14228
mp 891 2351 14229
intro 14230
dne 14231
intro 14232
gen 14233
mp 14181 14189 14234
mp 893 14176 14235
intro 14236
* 638 127
s 14238
+ 14239 1
= 14240 13257
imp 14241 89
all 14242
imp 14243 89
+ 13262 14238
= 17 14245
imp 14246 89
all 14247
imp 14248 89
imp 14249 89
imp 14244 14250
imp 14251 89
imp 14252 89
imp 13255 14253
imp 14254 89
imp 14255 89
imp 258 14256
imp 14257 89
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
all 14262
imp 14263 89
* 848 446
s 14265
+ 14266 1
= 14267 13343
imp 14268 89
all 14269
imp 14270 89
+ 13348 14265
= 17 14272
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
imp 14271 14277
imp 14278 89
imp 14279 89
imp 13341 14280
imp 14281 89
imp 14282 89
imp 258 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
imp 14288 89
all 14289
imp 14290 89
= 7 459
imp 14292 89
all 14293
imp 14294 89
* 1 459
+ 14296 5
= 590 14297
imp 14298 89
all 14299
imp 14300 89
imp 14301 89
imp 14295 14302
imp 14303 89
imp 14304 277
imp 13338 14305
all 14306
all 14307
imp 14308 89
imp 14279 14309
imp 14310 89
imp 14311 89
all 14312
imp 14313 89
imp 14314 89
all 14315
imp 606 277
imp 13413 14317
all 14318
all 14319
imp 14320 89
imp 13431 14321
imp 14322 89
imp 14323 89
all 14324
imp 14325 89
imp 14326 89
all 14327
imp 14328 89
* 380 17
= 798 767
imp 14331 89
all 14332
imp 14333 89
imp 14334 89
imp 764 14335
imp 14336 89
imp 14337 277
imp 758 14338
all 14339
all 14340
imp 14341 89
imp 754 14342
imp 14343 89
imp 14344 89
all 14345
imp 14346 89
imp 14347 89
all 14348
imp 14349 89
all 14350
all 14351
spec 790 5 2351
spec 14352 1 14353
spec 788 380 14354
spec 14329 14330 14355
* 1022 590
s 14357
+ 14358 1
= 14359 13418
imp 14360 89
all 14361
imp 14362 89
+ 13423 14357
= 17 14364
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
imp 14363 14369
imp 14370 89
imp 14371 89
imp 13416 14372
imp 14373 89
imp 14374 89
imp 258 14375
imp 14376 89
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
all 14381
imp 14382 89
* 1222 597
s 14384
+ 14385 1
= 14386 3584
imp 14387 89
all 14388
imp 14389 89
+ 3589 14384
= 17 14391
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
imp 14390 14396
imp 14397 89
imp 14398 89
imp 3581 14399
imp 14400 89
imp 14401 89
imp 258 14402
imp 14403 89
imp 14404 89
all 14405
imp 14406 89
imp 14407 89
all 14408
imp 14409 89
= 112 251
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
imp 249 14415
imp 14416 89
= 446 289
imp 14418 89
all 14419
imp 14420 89
imp 14421 89
imp 287 14422
imp 14423 89
imp 13628 14424
imp 13413 14425
all 14426
all 14427
= 112 14364
imp 14429 89
all 14430
imp 14431 89
imp 14432 89
imp 14363 14433
imp 14434 89
imp 14435 89
imp 14428 14436
imp 14437 89
imp 14438 89
imp 14417 14439
imp 14440 89
imp 14441 89
all 14442
imp 14443 89
spec 14408 5 2351
spec 14442 1 2351
= 243 14075
imp 14447 89
all 14448
imp 14449 89
+ 14080 51
= 127 14451
imp 14452 89
all 14453
imp 14454 89
imp 14455 89
imp 14450 14456
imp 14457 89
= 313 848
imp 14459 89
all 14460
imp 14461 89
= 313 1022
imp 14463 89
all 14464
imp 14465 89
* 51 127
s 14467
= 7 14468
imp 14469 89
all 14470
imp 14471 89
* 1 14468
+ 14473 5
= 446 14474
imp 14475 89
all 14476
imp 14477 89
imp 14478 89
imp 14472 14479
imp 14480 89
imp 14481 14072
imp 14466 14482
spec 14307 0 2351
spec 14483 51 14484
spec 317 446 2351
mp 14462 14485 14486
mp 14458 14487 2351
mp 258 2351 14488
= 5 597
imp 14490 89
* 281 446
s 14492
= 280 14493
imp 14494 89
all 14495
imp 14496 89
* 1 14493
+ 14498 278
= 590 14499
imp 14500 89
all 14501
imp 14502 89
imp 14503 89
imp 14497 14504
imp 14505 89
= 6159 1222
imp 14507 89
all 14508
imp 14509 89
= 5454 1187
imp 14511 89
all 14512
imp 14513 89
* 5453 590
s 14515
= 7 14516
imp 14517 89
all 14518
imp 14519 89
* 1 14516
+ 14521 5
= 597 14522
imp 14523 89
all 14524
imp 14525 89
imp 14526 89
imp 14520 14527
imp 14528 89
* 5453 127
s 14530
= 7 14531
imp 14532 89
all 14533
imp 14534 89
* 1 14531
+ 14536 5
= 446 14537
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
imp 14535 14542
imp 14543 89
imp 14529 14544
imp 14514 14545
imp 774 14304
imp 3578 14547
all 14548
spec 14549 6 2351
spec 14546 58 14550
= 5454 6
imp 14552 89
all 14553
imp 14554 89
imp 12149 14555
spec 175 6 2351
spec 14556 597 14557
mp 1116 14558 2351
mp 14510 14551 14559
= 740 798
imp 14561 89
all 14562
imp 14563 89
* 380 590
s 14565
= 7 14566
imp 14567 89
all 14568
imp 14569 89
* 1 14566
+ 14571 5
= 597 14572
imp 14573 89
all 14574
imp 14575 89
imp 14576 89
imp 14570 14577
imp 14578 89
= 13744 14516
imp 14580 89
all 14581
imp 14582 89
+ 14521 13089
= 597 14584
imp 14585 89
all 14586
imp 14587 89
imp 14588 89
imp 14583 14589
imp 14590 89
imp 14579 14591
imp 14564 14592
* 281 597
s 14594
= 280 14595
imp 14596 89
all 14597
imp 14598 89
* 1 14595
+ 14600 278
= 765 14601
imp 14602 89
all 14603
imp 14604 89
imp 14605 89
imp 14599 14606
imp 14607 89
imp 774 14608
imp 1218 14609
all 14610
spec 14611 5 2351
spec 14593 1 14612
mp 1116 14613 2351
all 14549
imp 1917 808
all 14616
all 14617
= 740 1187
imp 14619 89
all 14620
imp 14621 89
imp 699 14579
imp 14622 14623
imp 14618 14624
* 168 798
s 14626
= 7 14627
imp 14628 89
all 14629
imp 14630 89
* 1 14627
+ 14632 5
= 1036 14633
imp 14634 89
all 14635
imp 14636 89
imp 14637 89
imp 14631 14638
imp 14639 89
imp 14640 774
imp 1738 14641
all 14642
all 14643
imp 14304 774
imp 3578 14645
imp 14644 14646
all 14647
* 168 1036
s 14649
= 7 14650
imp 14651 89
all 14652
imp 14653 89
* 1 14650
+ 14655 5
= 1179 14656
imp 14657 89
all 14658
imp 14659 89
imp 14660 89
imp 14654 14661
imp 14662 89
imp 14663 807
imp 589 14664
all 14665
all 14666
imp 606 807
imp 815 14668
imp 14667 14669
all 14670
all 14671
* 168 1179
s 14673
= 7 14674
imp 14675 89
all 14676
imp 14677 89
* 1 14674
+ 14679 5
= 1084 14680
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
imp 14678 14685
imp 14686 89
= 1036 599
imp 14688 89
all 14689
imp 14690 89
imp 14691 89
imp 596 14692
imp 14693 89
imp 14687 14694
imp 589 14695
all 14696
all 14697
= 765 718
imp 14699 89
all 14700
imp 14701 89
imp 14702 89
imp 716 14703
imp 14704 89
imp 14705 14640
imp 815 14706
imp 14698 14707
all 14708
all 14709
all 14710
* 168 1084
s 14712
= 7 14713
imp 14714 89
all 14715
imp 14716 89
* 1 14713
+ 14718 5
= 1047 14719
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
imp 14717 14724
imp 14725 89
imp 14726 606
imp 589 14727
all 14728
all 14729
imp 822 14663
imp 815 14731
imp 14730 14732
all 14733
all 14734
all 14735
all 14736
= 1076 800
imp 14738 89
all 14739
imp 14740 89
imp 14741 89
imp 797 14742
imp 14743 89
imp 14744 606
imp 589 14745
all 14746
all 14747
= 1084 599
imp 14749 89
all 14750
imp 14751 89
imp 14752 89
imp 596 14753
imp 14754 89
imp 822 14755
imp 815 14756
imp 14748 14757
all 14758
all 14759
all 14760
all 14761
all 14762
spec 831 446 2351
spec 14763 127 14764
spec 14737 112 14765
spec 14711 17 14766
spec 14672 1022 14767
spec 14648 5 14768
spec 14625 1 14769
mp 14615 14770 2351
mp 13338 14771 2351
mp 277 14772 2351
mp 14304 14614 14773
mp 14506 14560 14774
intro 14775
= 25 765
imp 14777 89
all 14778
imp 14779 89
imp 2349 89
imp 14781 12149
imp 121 14782
spec 210 5 2351
spec 14783 597 14784
= 740 6
imp 14786 89
all 14787
imp 14788 89
imp 14789 121
spec 349 5 2351
spec 14790 597 14791
mp 13338 14792 2351
mp 14780 14785 14793
mp 14491 14794 2351
mp 1116 14776 14795
mp 296 2351 14796
intro 14797
* 6 17
s 14799
+ 14800 1
s 6
* 14802 127
s 14803
= 14801 14804
imp 14805 89
all 14806
imp 14807 89
* 1 14804
+ 14809 14799
= 446 14810
imp 14811 89
all 14812
imp 14813 89
imp 14814 89
imp 14808 14815
imp 14816 89
subst 6673 5 597 2351 6929
+ 1189 1
* 1921 127
s 14820
= 14819 14821
imp 14822 89
all 14823
imp 14824 89
* 1 14821
+ 14826 1188
= 446 14827
imp 14828 89
all 14829
imp 14830 89
imp 14831 89
imp 14825 14832
imp 14833 89
= 7 7522
imp 14835 89
all 14836
imp 14837 89
* 1 7522
+ 14839 5
= 127 14840
imp 14841 89
all 14842
imp 14843 89
imp 14844 89
imp 14838 14845
imp 14846 89
= 1023 7522
imp 14848 89
all 14849
imp 14850 89
+ 14839 597
= 127 14852
imp 14853 89
all 14854
imp 14855 89
imp 14856 89
imp 14851 14857
imp 14858 89
= 3886 7549
imp 14860 89
all 14861
imp 14862 89
* 1 7549
+ 14864 765
= 446 14865
imp 14866 89
all 14867
imp 14868 89
imp 14869 89
imp 14863 14870
imp 14871 89
= 7 7549
imp 14873 89
all 14874
imp 14875 89
+ 14864 5
= 446 14877
imp 14878 89
all 14879
imp 14880 89
imp 14881 89
imp 14876 14882
imp 14883 89
imp 14884 12898
imp 14872 14885
= 169 7576
imp 14887 89
all 14888
imp 14889 89
* 1 7576
+ 14891 17
= 590 14892
imp 14893 89
all 14894
imp 14895 89
imp 14896 89
imp 14890 14897
imp 14898 89
= 7 7576
imp 14900 89
all 14901
imp 14902 89
+ 14891 5
= 590 14904
imp 14905 89
all 14906
imp 14907 89
imp 14908 89
imp 14903 14909
imp 14910 89
imp 14911 104
imp 14899 14912
all 14913
= 169 14566
imp 14915 89
all 14916
imp 14917 89
+ 14571 17
= 597 14919
imp 14920 89
all 14921
imp 14922 89
imp 14923 89
imp 14918 14924
imp 14925 89
imp 14579 104
imp 14926 14927
all 14928
all 14929
= 765 540
imp 14931 89
all 14932
imp 14933 89
imp 14934 89
imp 538 14935
imp 14936 89
= 765 692
imp 14938 89
all 14939
imp 14940 89
imp 14941 89
imp 691 14942
imp 14943 89
imp 14944 104
imp 14937 14945
all 14946
all 14947
all 14948
spec 705 112 2351
spec 14949 17 14950
spec 14930 597 14951
spec 14914 590 14952
spec 14886 1 14953
* 1222 446
s 14955
= 1023 14956
imp 14957 89
all 14958
imp 14959 89
* 1 14956
+ 14961 597
= 590 14962
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
imp 14960 14967
imp 14968 89
= 3886 1222
imp 14970 89
all 14971
imp 14972 89
= 4084 1187
imp 14974 89
all 14975
imp 14976 89
* 1187 590
s 14978
= 7 14979
imp 14980 89
all 14981
imp 14982 89
* 1 14979
+ 14984 5
= 597 14985
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
imp 14983 14990
imp 14991 89
imp 14992 14884
imp 14977 14993
spec 14549 597 2351
spec 14994 590 14995
spec 92 1022 2351
mp 14973 14996 14997
mp 14969 14998 2351
mp 14859 14954 14999
= 169 503
imp 15001 89
all 15002
imp 15003 89
* 1 503
+ 15005 17
= 446 15006
imp 15007 89
all 15008
imp 15009 89
imp 15010 89
imp 15004 15011
imp 15012 89
subst 15013 5 597 2351 2351
mp 14847 15000 15014
subst 14834 590 1 15015 2351
subst 14817 597 5 14818 15016
mp 296 2351 15017
intro 15018
mp 14491 14798 15019
intro 15020
dne 15021
intro 15022
intro 15023
gen 15024
gen 15025
mp 13341 2351 15026
mp 14279 15027 2351
intro 15028
mp 14282 14489 15029
intro 15030
mp 14285 14446 15031
intro 15032
mp 14444 14445 15033
intro 15034
intro 15035
mp 14308 2351 2351
intro 15037
intro 15038
mp 14310 2351 15039
intro 15040
dne 15041
mp 14308 15036 15042
intro 15043
mp 14279 2351 2351
intro 15045
intro 15046
mp 14310 2351 15047
intro 15048
dne 15049
mp 14279 15044 15050
intro 15051
mp 14311 15052 2351
mp 14410 2351 15053
intro 15054
gen 15055
mp 14313 2351 15056
intro 15057
dne 15058
mp 14383 2351 15059
intro 15060
gen 15061
mp 14316 14356 15062
intro 15063
dne 15064
intro 15065
mp 754 2351 2351
intro 15067
intro 15068
mp 837 2351 15069
intro 15070
dne 15071
mp 754 15066 15072
intro 15073
mp 835 2351 2351
intro 15075
intro 15076
mp 837 2351 15077
intro 15078
dne 15079
mp 835 15074 15080
intro 15081
mp 838 2351 2351
intro 15083
intro 15084
mp 840 2351 15085
intro 15086
dne 15087
mp 838 15082 15088
intro 15089
mp 840 2351 14023
intro 15091
dne 15092
mp 258 15090 15093
intro 15094
mp 841 15095 2351
mp 14291 2351 15096
intro 15097
gen 15098
mp 843 2351 15099
intro 15100
dne 15101
mp 14264 2351 15102
intro 15103
gen 15104
mp 846 2351 15105
intro 15106
dne 15107
intro 15108
gen 15109
gen 15110
mp 889 14237 15111
intro 15112
* 380 597
s 15114
= 7 15115
imp 15116 89
all 15117
imp 15118 89
* 1 15115
+ 15120 5
= 765 15121
imp 15122 89
all 15123
imp 15124 89
imp 15125 89
imp 15119 15126
imp 15127 89
imp 15128 89
all 15129
imp 807 89
all 15131
imp 15132 89
= 1036 270
imp 15134 89
all 15135
imp 15136 89
imp 15137 89
imp 268 15138
imp 15139 89
imp 15140 89
all 15141
imp 15142 89
all 15143
spec 417 590 2351
spec 15144 446 15145
spec 15133 5 15146
= 169 15115
imp 15148 89
all 15149
imp 15150 89
+ 15120 17
= 765 15152
imp 15153 89
all 15154
imp 15155 89
imp 15156 89
imp 15151 15157
imp 15158 89
* 636 765
s 15160
= 7 15161
imp 15162 89
all 15163
imp 15164 89
* 1 15161
+ 15166 5
= 798 15167
imp 15168 89
all 15169
imp 15170 89
imp 15171 89
imp 15165 15172
imp 15173 89
* 636 590
s 15175
= 169 15176
imp 15177 89
all 15178
imp 15179 89
* 1 15176
+ 15181 17
= 597 15182
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
imp 15180 15187
imp 15188 89
= 7 15176
imp 15190 89
all 15191
imp 15192 89
+ 15181 5
= 597 15194
imp 15195 89
all 15196
imp 15197 89
imp 15198 89
imp 15193 15199
imp 15200 89
imp 15201 104
imp 15189 15202
* 638 597
s 15204
= 169 15205
imp 15206 89
all 15207
imp 15208 89
* 1 15205
+ 15210 17
= 765 15211
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
imp 15209 15216
imp 15217 89
= 7 15205
imp 15219 89
all 15220
imp 15221 89
+ 15210 5
= 765 15223
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
imp 15222 15228
imp 15229 89
imp 15230 104
imp 15218 15231
all 15232
* 380 765
s 15234
= 169 15235
imp 15236 89
all 15237
imp 15238 89
* 1 15235
+ 15240 17
= 798 15241
imp 15242 89
all 15243
imp 15244 89
imp 15245 89
imp 15239 15246
imp 15247 89
= 7 15235
imp 15249 89
all 15250
imp 15251 89
+ 15240 5
= 798 15253
imp 15254 89
all 15255
imp 15256 89
imp 15257 89
imp 15252 15258
imp 15259 89
imp 15260 104
imp 15248 15261
all 15262
all 15263
= 1036 540
imp 15265 89
all 15266
imp 15267 89
imp 15268 89
imp 538 15269
imp 15270 89
= 1036 692
imp 15272 89
all 15273
imp 15274 89
imp 15275 89
imp 691 15276
imp 15277 89
imp 15278 104
imp 15271 15279
all 15280
all 15281
all 15282
spec 705 446 2351
spec 15283 127 15284
spec 15264 17 15285
spec 15233 1 15286
spec 15203 5 15287
imp 15174 15201
imp 1732 15289
imp 758 14641
all 15291
spec 15292 17 2351
spec 15290 1 15293
mp 1911 15294 2351
mp 15128 15295 2351
mp 13743 15288 15296
mp 13911 15297 2351
subst 15174 1 5 15298 2351
mp 15159 2351 15299
intro 15300
gen 15301
mp 15130 15147 15302
intro 15303
dne 15304
intro 15305
intro 15306
intro 15307
gen 15308
gen 15309
gen 15310
gen 15311
gen 15312
gen 15313
gen 15314
mp 832 15113 15315
intro 15316
imp 445 365
imp 326 15318
all 15319
+ 2121 1
= 15321 5
imp 15322 89
all 15323
imp 15324 89
imp 15325 89
imp 15320 15326
imp 15327 89
imp 15328 89
imp 326 15329
imp 15330 89
imp 15331 89
all 15332
+ 1312 1
= 15334 5
imp 15335 89
all 15336
imp 15337 89
imp 15338 89
imp 368 15339
imp 15340 89
imp 15341 89
imp 326 15342
imp 15343 89
imp 15344 89
all 15345
imp 15346 89
spec 378 113 2351
spec 15347 5 15348
imp 807 277
imp 948 15350
all 15351
all 15352
imp 15353 89
imp 1004 15354
imp 15355 89
imp 15356 89
all 15357
imp 15358 89
imp 15359 89
all 15360
imp 15361 89
imp 774 725
imp 758 15363
all 15364
all 15365
imp 15366 89
all 15367
imp 4914 365
imp 326 15369
all 15370
imp 807 725
imp 948 15372
all 15373
all 15374
imp 15375 89
all 15376
imp 15377 89
imp 2785 15378
imp 15371 15379
imp 326 15380
imp 14640 725
imp 589 15382
all 15383
all 15384
imp 15385 89
all 15386
imp 15387 89
imp 11965 15388
imp 368 15389
imp 326 15390
all 15391
= 1179 599
imp 15393 89
all 15394
imp 15395 89
imp 15396 89
imp 596 15397
imp 15398 89
imp 15399 725
imp 589 15400
all 15401
all 15402
imp 15403 89
all 15404
imp 15405 89
imp 13789 15406
imp 368 15407
imp 326 15408
all 15409
all 15410
spec 738 127 2351
spec 15411 112 15412
spec 15392 17 15413
spec 15381 1 15414
mp 326 15415 2351
mp 15320 15416 2351
= 2409 2121
imp 15418 89
all 15419
imp 15420 89
= 1030 1312
imp 15422 89
all 15423
imp 15424 89
imp 15338 2785
imp 15425 15426
= 3004 17
imp 15428 89
all 15429
imp 15430 89
imp 108 11965
imp 15431 15432
all 15433
spec 125 127 2351
spec 15434 2761 15435
spec 15427 1 15436
= 2761 2761
spec 15419 5 2351
refl 2761
law 15440
mp 15438 15439 15441
intro 15442
mp 15421 15437 15443
mp 15325 15444 2351
mp 2775 15417 15445
imp 14640 277
imp 1116 15447
all 15448
all 15449
imp 15450 89
imp 7139 15451
imp 15452 89
imp 15453 89
all 15454
imp 15455 89
imp 15456 89
all 15457
imp 15458 89
= 637 14195
imp 15460 89
all 15461
imp 15462 89
* 1 14195
+ 15464 127
= 5 15465
imp 15466 89
all 15467
imp 15468 89
imp 15469 89
imp 15463 15470
imp 15471 89
= 127 14297
imp 15473 89
all 15474
imp 15475 89
imp 15476 89
imp 14295 15477
imp 15478 89
= 112 14297
imp 15480 89
all 15481
imp 15482 89
imp 15483 89
imp 14295 15484
imp 15485 89
imp 15479 15486
imp 948 15487
all 15488
all 15489
imp 15490 89
imp 15472 15491
imp 15492 89
imp 15493 89
all 15494
imp 4914 494
imp 326 15496
all 15497
= 8 590
imp 15499 89
all 15500
imp 15501 89
imp 15502 575
imp 326 15503
all 15504
* 848 127
s 15506
= 169 15507
imp 15508 89
all 15509
imp 15510 89
* 1 15507
+ 15512 17
= 5 15513
imp 15514 89
all 15515
imp 15516 89
imp 15517 89
imp 15511 15518
imp 15519 89
= 446 599
imp 15521 89
all 15522
imp 15523 89
imp 15524 89
imp 596 15525
imp 15526 89
imp 15527 613
imp 1116 15528
all 15529
all 15530
imp 15531 89
imp 15520 15532
imp 15533 89
imp 15534 89
all 15535
imp 15536 89
imp 361 15537
imp 15505 15538
imp 571 15539
imp 361 450
imp 326 15541
all 15542
= 5 13904
imp 15544 89
all 15545
imp 15546 89
imp 15547 89
imp 13903 15548
imp 15549 89
= 590 767
imp 15551 89
all 15552
imp 15553 89
imp 15554 89
imp 764 15555
imp 15556 89
= 112 767
imp 15558 89
all 15559
imp 15560 89
imp 15561 89
imp 764 15562
imp 15563 89
imp 15557 15564
imp 589 15565
all 15566
all 15567
imp 15568 89
imp 15550 15569
imp 15570 89
imp 15571 89
all 15572
imp 15573 89
imp 445 15574
imp 15543 15575
imp 441 15576
all 15577
spec 629 1 2351
spec 628 5 15579
spec 15578 112 15580
spec 15540 17 15581
mp 322 15582 2351
mp 15498 15583 2351
= 15334 17
imp 15585 89
all 15586
imp 15587 89
= 113 1312
imp 15589 89
all 15590
imp 15591 89
= 128 2687
imp 15593 89
all 15594
imp 15595 89
+ 2687 1
= 15597 5
imp 15598 89
all 15599
imp 15600 89
imp 15601 710
imp 15596 15602
all 2777
spec 125 17 2351
spec 15604 2121 15605
spec 15603 5 15606
= 3348 2121
spec 15590 446 2351
spec 3443 446 3444
mp 15608 15609 15610
intro 15611
mp 15592 15607 15612
mp 15588 15613 2351
mp 117 15584 15614
= 2403 1470
imp 15616 89
all 15617
imp 15618 89
+ 1475 590
= 17 15620
imp 15621 89
all 15622
imp 15623 89
imp 15624 89
imp 15619 15625
imp 15626 89
imp 14663 277
imp 1465 15628
all 15629
all 15630
imp 15631 89
imp 15627 15632
imp 15633 89
imp 15634 89
all 15635
imp 15636 89
imp 15637 89
all 15638
imp 15639 89
spec 15638 1 2351
imp 807 15486
imp 948 15642
all 15643
all 15644
imp 15645 89
imp 15472 15646
imp 15647 89
spec 15454 17 2351
mp 15472 2351 2351
= 446 14572
imp 15651 89
all 15652
imp 15653 89
imp 15654 89
imp 14570 15655
imp 15656 89
= 127 14572
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
imp 14570 15662
imp 15663 89
imp 15657 15664
imp 5378 15665
= 446 767
imp 15667 89
all 15668
imp 15669 89
imp 15670 89
imp 764 15671
imp 15672 89
imp 15557 15673
imp 1465 15674
all 15675
spec 15676 5 2351
spec 15666 1 15677
mp 948 15678 2351
* 380 798
s 15680
= 7 15681
imp 15682 89
all 15683
imp 15684 89
* 1 15681
+ 15686 5
= 1036 15687
imp 15688 89
all 15689
imp 15690 89
imp 15691 89
imp 15685 15692
imp 15693 89
imp 15694 15657
imp 5378 15695
imp 14663 15557
imp 1465 15697
all 15698
spec 15699 5 2351
spec 15696 1 15700
mp 948 15701 2351
mp 807 15702 2351
mp 15479 15679 15703
intro 15704
intro 15705
gen 15706
gen 15707
mp 15645 15650 15708
intro 15709
mp 15648 15649 15710
intro 15711
mp 15456 15641 15712
intro 15713
intro 15714
mp 15490 2351 2351
intro 15716
intro 15717
mp 15492 2351 15718
intro 15719
dne 15720
mp 15490 15715 15721
intro 15722
intro 15650
intro 15724
mp 15492 2351 15725
intro 15726
dne 15727
mp 15472 15723 15728
intro 15729
mp 15493 15730 2351
mp 15640 2351 15731
intro 15732
gen 15733
mp 15495 15615 15734
intro 15735
dne 15736
mp 15459 2351 15737
intro 15738
gen 15739
mp 15368 15446 15740
intro 15741
dne 15742
intro 15743
mp 15325 2351 2351
intro 15745
intro 15746
mp 15327 2351 15747
intro 15748
dne 15749
mp 15325 15744 15750
intro 15751
mp 15320 2351 2351
intro 15753
intro 15754
mp 15327 2351 15755
intro 15756
dne 15757
mp 15320 15752 15758
intro 15759
mp 15328 2351 2351
intro 15761
intro 15762
mp 15330 2351 15763
intro 15764
dne 15765
mp 15328 15760 15766
intro 15767
mp 326 2351 2351
intro 15769
intro 15770
mp 15330 2351 15771
intro 15772
dne 15773
mp 326 15768 15774
intro 15775
mp 15331 15776 2351
mp 15362 2351 15777
intro 15778
gen 15779
mp 15333 15349 15780
intro 15781
dne 15782
gen 15783
gen 15784
gen 15785
gen 15786
mp 791 15317 15787
intro 15788
= 169 127
imp 15790 89
all 15791
imp 15792 89
imp 774 15486
imp 15793 15794
all 15795
all 15796
imp 15797 89
all 15798
imp 15799 89
imp 361 15800
all 15801
spec 15801 5 2351
spec 92 5 2351
mp 7090 15803 15804
intro 15805
= 169 636
imp 15807 89
all 15808
imp 15809 89
imp 15810 15794
all 15811
all 15812
imp 15813 89
all 15814
imp 15815 89
imp 501 15816
imp 15801 15817
all 15818
imp 262 726
all 15820
all 15821
imp 15822 89
all 15823
imp 15824 89
imp 11732 15825
ind 15801
= 0 270
imp 15828 89
all 15829
imp 15830 89
imp 15831 89
imp 268 15832
imp 15833 89
imp 14304 15834
imp 262 15835
all 15836
all 15837
spec 15823 0 2351
imp 97 12149
imp 11765 15840
spec 12154 0 12155
spec 15841 5 15842
mp 262 15843 2351
spec 97 5 2351
mp 11732 15844 15845
mp 7085 12145 15846
intro 15847
dne 15848
intro 15849
intro 15850
gen 15851
gen 15852
mp 15838 15839 15853
intro 15854
intro 15855
mp 15826 15827 15856
mp 361 2351 2351
= 169 638
imp 15859 89
all 15860
imp 15861 89
imp 807 613
imp 15862 15863
all 15864
all 15865
imp 15866 89
all 15867
imp 15868 89
imp 14579 89
all 15870
imp 774 89
all 15872
imp 15873 89
= 798 270
imp 15875 89
all 15876
imp 15877 89
imp 15878 89
imp 268 15879
imp 15880 89
imp 15881 89
all 15882
imp 15883 89
all 15884
spec 417 446 2351
spec 15885 127 15886
spec 15874 5 15887
imp 14640 15564
imp 852 15889
all 15890
all 15891
imp 15892 89
all 15893
imp 15894 89
* 636 446
s 15896
= 169 15897
imp 15898 89
all 15899
imp 15900 89
* 1 15897
+ 15902 17
= 5 15903
imp 15904 89
all 15905
imp 15906 89
imp 15907 89
imp 15901 15908
imp 15909 89
imp 15673 15564
imp 758 15911
all 15912
all 15913
imp 15914 89
imp 15910 15915
imp 15916 89
imp 15917 89
all 15918
= 313 446
imp 15920 89
all 15921
imp 15922 89
= 59 590
imp 15924 89
all 15925
imp 15926 89
imp 4914 15927
imp 326 15928
all 15929
* 638 590
s 15931
= 169 15932
imp 15933 89
all 15934
imp 15935 89
* 1 15932
+ 15937 17
= 5 15938
imp 15939 89
all 15940
imp 15941 89
imp 15942 89
imp 15936 15943
imp 15944 89
= 590 800
imp 15946 89
all 15947
imp 15948 89
imp 15949 89
imp 797 15950
imp 15951 89
= 112 800
imp 15953 89
all 15954
imp 15955 89
imp 15956 89
imp 797 15957
imp 15958 89
imp 15952 15959
imp 948 15960
all 15961
all 15962
imp 15963 89
imp 15945 15964
imp 15965 89
imp 15966 89
all 15967
imp 15968 89
imp 4914 15969
imp 15930 15970
imp 15923 15971
= 313 590
imp 15973 89
all 15974
imp 15975 89
= 59 597
imp 15977 89
all 15978
imp 15979 89
imp 361 15980
imp 326 15981
all 15982
= 5 15152
imp 15984 89
all 15985
imp 15986 89
imp 15987 89
imp 15151 15988
imp 15989 89
= 597 14633
imp 15991 89
all 15992
imp 15993 89
imp 15994 89
imp 14631 15995
imp 15996 89
= 112 14633
imp 15998 89
all 15999
imp 16000 89
imp 16001 89
imp 14631 16002
imp 16003 89
imp 15997 16004
imp 589 16005
all 16006
all 16007
imp 16008 89
imp 15990 16009
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
imp 15502 16014
imp 15983 16015
imp 15976 16016
all 16017
= 765 599
imp 16019 89
all 16020
imp 16021 89
imp 16022 89
imp 596 16023
imp 16024 89
imp 16025 613
imp 589 16026
all 16027
all 16028
imp 16029 89
imp 585 16030
imp 16031 89
imp 16032 89
all 16033
imp 16034 89
imp 361 16035
imp 578 16036
imp 571 16037
all 16038
all 16039
spec 629 5 2351
spec 16040 112 16041
spec 16018 17 16042
spec 15972 1 16043
mp 441 16044 2351
imp 4411 15927
imp 326 16046
spec 16047 1 2351
mp 326 16048 2351
imp 2775 108
imp 5701 16050
spec 125 1 2351
spec 124 112 16052
spec 16051 446 16053
mp 445 16054 2351
mp 5942 16055 2351
mp 15502 16049 16056
intro 16057
intro 16058
gen 16059
mp 453 16045 16060
= 3004 127
imp 16062 89
all 16063
imp 16064 89
imp 13789 108
imp 14780 16066
spec 124 590 16052
spec 16067 112 16068
* 636 597
s 16070
= 7 16071
imp 16072 89
all 16073
imp 16074 89
* 1 16071
+ 16076 5
= 765 16077
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
imp 16075 16082
imp 16083 89
= 8 765
imp 16085 89
all 16086
imp 16087 89
imp 16084 16088
= 8 798
imp 16090 89
all 16091
imp 16092 89
imp 807 16093
all 16094
= 8 1036
imp 16096 89
all 16097
imp 16098 89
imp 15140 16099
all 16100
all 16101
spec 634 590 2351
spec 16102 446 16103
spec 16095 17 16104
spec 16089 1 16105
mp 14579 16106 2351
mp 4411 16069 16107
mp 16065 16108 2351
mp 445 16061 16109
imp 14663 15959
imp 13252 16111
all 16112
all 16113
imp 16114 89
all 16115
imp 16116 89
spec 16115 1 2351
= 5 446
imp 16119 89
= 590 15253
imp 16121 89
all 16122
imp 16123 89
imp 16124 89
imp 15252 16125
imp 16126 89
= 127 15253
imp 16128 89
all 16129
imp 16130 89
imp 16131 89
imp 15252 16132
imp 16133 89
imp 16127 16134
imp 3788 16135
= 446 14633
imp 16137 89
all 16138
imp 16139 89
imp 16140 89
imp 14631 16141
imp 16142 89
imp 15997 16143
imp 1116 16144
all 16145
spec 16146 5 2351
spec 16136 1 16147
mp 758 16148 2351
* 380 1036
s 16150
= 7 16151
imp 16152 89
all 16153
imp 16154 89
* 1 16151
+ 16156 5
= 1179 16157
imp 16158 89
all 16159
imp 16160 89
imp 16161 89
imp 16155 16162
imp 16163 89
imp 16164 16127
imp 3788 16165
imp 14687 15997
imp 1116 16167
all 16168
spec 16169 5 2351
spec 16166 1 16170
mp 758 16171 2351
mp 14640 16172 2351
mp 15673 16149 16173
intro 16174
spec 14783 446 14784
spec 14790 446 14791
mp 852 16177 2351
mp 3503 16176 16178
mp 16120 16179 2351
mp 758 16175 16180
mp 15564 2351 16181
intro 16182
* 6 765
s 16184
= 169 16185
imp 16186 89
all 16187
imp 16188 89
* 1 16185
+ 16190 17
= 127 16191
imp 16192 89
all 16193
imp 16194 89
imp 16195 89
imp 16189 16196
imp 16197 89
subst 6673 5 446 2351 6929
* 848 798
s 16200
= 7 16201
imp 16202 89
all 16203
imp 16204 89
* 1 16201
+ 16206 5
= 1036 16207
imp 16208 89
all 16209
imp 16210 89
imp 16211 89
imp 16205 16212
imp 16213 89
* 1022 765
s 16215
= 7 16216
imp 16217 89
all 16218
imp 16219 89
* 1 16216
+ 16221 5
= 127 16222
imp 16223 89
all 16224
imp 16225 89
imp 16226 89
imp 16220 16227
imp 16228 89
= 637 16201
imp 16230 89
all 16231
imp 16232 89
+ 16206 127
= 1036 16234
imp 16235 89
all 16236
imp 16237 89
imp 16238 89
imp 16233 16239
imp 16240 89
* 1022 1036
s 16242
= 1046 16243
imp 16244 89
all 16245
imp 16246 89
* 1 16243
+ 16248 446
= 1179 16249
imp 16250 89
all 16251
imp 16252 89
imp 16253 89
imp 16247 16254
imp 16255 89
= 7 16243
imp 16257 89
all 16258
imp 16259 89
+ 16248 5
= 1179 16261
imp 16262 89
all 16263
imp 16264 89
imp 16265 89
imp 16260 16266
imp 16267 89
imp 16268 12234
imp 16256 16269
* 1222 1179
s 16271
= 169 16272
imp 16273 89
all 16274
imp 16275 89
* 1 16272
+ 16277 17
= 1084 16278
imp 16279 89
all 16280
imp 16281 89
imp 16282 89
imp 16276 16283
imp 16284 89
= 7 16272
imp 16286 89
all 16287
imp 16288 89
+ 16277 5
= 1084 16290
imp 16291 89
all 16292
imp 16293 89
imp 16294 89
imp 16289 16295
imp 16296 89
imp 16297 104
imp 16285 16298
all 16299
* 380 1084
s 16301
= 169 16302
imp 16303 89
all 16304
imp 16305 89
* 1 16302
+ 16307 17
= 1047 16308
imp 16309 89
all 16310
imp 16311 89
imp 16312 89
imp 16306 16313
imp 16314 89
= 7 16302
imp 16316 89
all 16317
imp 16318 89
+ 16307 5
= 1047 16320
imp 16321 89
all 16322
imp 16323 89
imp 16324 89
imp 16319 16325
imp 16326 89
imp 16327 104
imp 16315 16328
all 16329
all 16330
= 1076 540
imp 16332 89
all 16333
imp 16334 89
imp 16335 89
imp 538 16336
imp 16337 89
= 1076 692
imp 16339 89
all 16340
imp 16341 89
imp 16342 89
imp 691 16343
imp 16344 89
imp 16345 104
imp 16338 16346
all 16347
all 16348
all 16349
spec 705 798 2351
spec 16350 765 16351
spec 16331 446 16352
spec 16300 112 16353
spec 16270 1 16354
mp 16241 16355 2351
mp 16214 16356 2351
subst 16229 112 1 16357 2351
intro 16358
* 6 1036
s 16360
= 169 16361
imp 16362 89
all 16363
imp 16364 89
* 1 16361
+ 16366 17
= 1179 16367
imp 16368 89
all 16369
imp 16370 89
imp 16371 89
imp 16365 16372
imp 16373 89
subst 12938 446 5 16199 12999
subst 16374 5 446 16375 2351
mp 16214 16359 16376
subst 16198 446 5 16199 16377
mp 15564 2351 16378
intro 16379
mp 16120 16183 16380
intro 16381
dne 16382
intro 16383
intro 16384
gen 16385
gen 16386
mp 15892 16118 16387
intro 16388
intro 16389
mp 15914 2351 2351
intro 16391
intro 16392
mp 15916 2351 16393
intro 16394
dne 16395
mp 15914 16390 16396
intro 16397
mp 15910 2351 2351
intro 16399
intro 16400
mp 15916 2351 16401
intro 16402
dne 16403
mp 15910 16398 16404
intro 16405
mp 15917 16406 2351
mp 16117 2351 16407
intro 16408
gen 16409
mp 15919 16110 16410
intro 16411
dne 16412
mp 15895 2351 16413
intro 16414
gen 16415
mp 15871 15888 16416
intro 16417
dne 16418
mp 15869 2351 16419
intro 16420
gen 16421
mp 15799 15858 16422
intro 16423
dne 16424
intro 16425
= 25 168
imp 16427 89
all 16428
imp 16429 89
imp 186 108
imp 16430 16431
spec 124 193 16052
spec 16432 17 16433
spec 102 1 2351
mp 102 16434 16435
mp 501 16436 2351
mp 361 16426 16437
intro 16438
intro 16439
gen 16440
mp 15819 15857 16441
mp 15802 15806 16442
intro 16443
intro 16444
intro 16445
gen 16446
gen 16447
gen 16448
gen 16449
mp 739 15789 16450
intro 16451
+ 548 5
= 16453 446
imp 16454 89
all 16455
imp 16456 89
imp 16457 89
imp 691 16458
imp 16459 89
+ 548 17
= 16461 446
imp 16462 89
all 16463
imp 16464 89
imp 16465 89
imp 538 16466
imp 16467 89
= 740 15897
imp 16469 89
all 16470
imp 16471 89
* 15897 1
+ 16473 112
= 16474 590
imp 16475 89
all 16476
imp 16477 89
imp 16478 89
imp 16472 16479
imp 16480 89
= 7 15897
imp 16482 89
all 16483
imp 16484 89
+ 16473 5
= 16486 590
imp 16487 89
all 16488
imp 16489 89
imp 16490 89
imp 16485 16491
imp 16492 89
imp 16493 2349
imp 16481 16494
* 15932 1
+ 16496 17
= 16497 597
imp 16498 89
all 16499
imp 16500 89
imp 16501 89
imp 15936 16502
imp 16503 89
= 7 15932
imp 16505 89
all 16506
imp 16507 89
+ 16496 5
= 16509 597
imp 16510 89
all 16511
imp 16512 89
imp 16513 89
imp 16508 16514
imp 16515 89
imp 16516 104
imp 16504 16517
all 16518
= 662 765
imp 16520 89
all 16521
imp 16522 89
imp 16523 89
imp 661 16524
imp 16525 89
= 386 765
imp 16527 89
all 16528
imp 16529 89
imp 16530 89
imp 384 16531
imp 16532 89
imp 16533 104
imp 16526 16534
all 16535
all 16536
spec 681 127 2351
spec 16537 263 16538
spec 16519 5 16539
spec 16495 1 16540
+ 15902 5
= 590 16542
imp 16543 89
all 16544
imp 16545 89
imp 16546 89
imp 16485 16547
imp 16548 89
imp 16549 16493
* 592 1
+ 16551 5
= 16552 597
imp 16553 89
all 16554
imp 16555 89
imp 16556 89
imp 596 16557
imp 16558 89
imp 606 16559
all 16560
= 765 270
imp 16562 89
all 16563
imp 16564 89
imp 16565 89
imp 268 16566
imp 16567 89
= 400 765
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
imp 268 16573
imp 16574 89
imp 16568 16575
all 16576
all 16577
spec 686 127 2351
spec 16578 112 16579
spec 16561 17 16580
spec 16550 5 16581
mp 547 16582 2351
mp 16468 16541 16583
spec 16550 1 16581
mp 699 16585 2351
mp 16460 16584 16586
intro 16587
intro 16588
gen 16589
gen 16590
gen 16591
gen 16592
gen 16593
mp 706 16452 16594
intro 16595
mp 268 2351 2351
intro 16597
intro 16598
mp 276 2351 16599
intro 16600
dne 16601
mp 268 2351 16602
mp 274 2351 2351
intro 16604
intro 16605
mp 276 2351 16606
intro 16607
dne 16608
spec 16463 1 2351
* 506 5
+ 16611 17
= 16612 1
subst 13003 127 270 2351 13141
= 16612 42
= 548 539
spec 66 264 2351
spec 16616 1 16617
refl 400
law 16619
subst 16615 399 269 16618 16620
subst 16613 270 127 16614 16621
mp 401 16610 16622
intro 16623
mp 16465 2351 16624
intro 16625
gen 16626
mp 273 16609 16627
intro 16628
dne 16629
mp 404 16603 16630
intro 16631
intro 16632
gen 16633
gen 16634
gen 16635
gen 16636
mp 687 16596 16637
intro 16638
imp 648 89
all 16640
+ 643 17
= 644 16642
= 4442 3442
imp 16644 12171
spec 13125 17 13126
spec 16645 643 16646
+ 8681 127
= 16648 1
+ 7516 112
+ 8681 112
= 16650 16651
imp 361 2349
imp 121 16653
spec 214 5 2351
spec 16654 1 16655
= 740 638
imp 16657 89
all 16658
imp 16659 89
+ 952 112
= 16661 590
+ 7516 127
= 16663 590
imp 16664 204
imp 16662 16665
imp 6004 16666
+ 1120 127
= 16668 597
+ 9583 446
= 16670 597
imp 16671 204
imp 16669 16672
imp 6102 16673
all 16674
= 2403 1222
imp 16676 89
all 16677
imp 16678 89
+ 1469 446
= 16680 765
+ 8935 17
= 16682 765
imp 16683 204
imp 16681 16684
imp 16679 16685
all 16686
all 16687
+ 1223 112
= 16689 798
* 1222 1
+ 16691 17
= 16692 798
imp 16693 204
imp 16690 16694
imp 6604 16695
all 16696
all 16697
all 16698
= 644 1036
= 647 1036
imp 16701 204
imp 16700 16702
imp 642 16703
all 16704
all 16705
all 16706
all 16707
spec 656 446 2351
spec 16708 127 16709
spec 16699 17 16710
spec 16688 112 16711
spec 16675 1 16712
spec 16667 5 16713
mp 16660 16714 2351
mp 648 16715 2351
mp 645 16716 2351
mp 108 16656 16717
= 16648 590
= 16650 590
imp 16720 361
imp 16719 16721
imp 4967 16722
+ 1120 446
= 16724 597
+ 9583 127
= 16726 597
imp 16727 204
imp 16725 16728
imp 5026 16729
all 16730
+ 1469 590
= 16732 765
imp 16733 16684
imp 6502 16734
all 16735
all 16736
spec 16699 112 16710
spec 16737 17 16738
spec 16731 5 16739
spec 16723 1 16740
mp 642 16741 2351
mp 645 16742 2351
mp 648 16743 2351
mp 204 16718 16744
subst 6673 5 1 16745 6929
subst 4463 1 5 16746 4734
refl 16642
law 16748
subst 16652 5 1 16747 16749
= 1 16661
refl 647
law 16752
subst 16751 647 446 2351 16753
subst 12987 647 16642 16750 16754
subst 16649 446 16642 16755 2351
mp 16643 16647 16756
mp 6263 2351 16757
intro 16758
gen 16759
mp 16641 2351 16760
intro 16761
dne 16762
mp 37 2351 16763
intro 16764
gen 16765
mp 665 2351 16766
intro 16767
dne 16768
intro 16769
mp 673 2351 2351
intro 16771
intro 16772
mp 675 2351 16773
intro 16774
dne 16775
mp 673 16770 16776
intro 16777
mp 384 2351 2351
intro 16779
intro 16780
mp 675 2351 16781
intro 16782
dne 16783
mp 384 16778 16784
intro 16785
mp 676 16786 2351
intro 16787
mp 666 2351 2351
intro 16789
intro 16790
mp 668 2351 16791
intro 16792
dne 16793
mp 666 16788 16794
intro 16795
mp 661 2351 2351
intro 16797
intro 16798
mp 668 2351 16799
intro 16800
dne 16801
mp 661 16796 16802
intro 16803
mp 669 16804 2351
intro 16805
intro 16806
gen 16807
gen 16808
gen 16809
gen 16810
mp 682 16639 16811
intro 16812
s 16648
+ 16814 1
= 16815 16648
imp 16816 89
all 16817
imp 16818 89
spec 181 644 2351
+ 16661 1
= 16821 16648
imp 16822 89
all 16823
imp 16824 89
= 16815 16661
imp 16826 89
all 16827
imp 16828 89
+ 8684 446
s 16830
+ 16831 1
+ 8680 127
= 16832 16833
imp 16834 89
all 16835
imp 16836 89
+ 16833 1
= 16838 5
imp 16839 89
all 16840
imp 16841 89
= 16832 5
imp 16843 89
all 16844
imp 16845 89
imp 16842 16846
imp 16837 16847
* 1022 127
+ 16849 590
s 16850
+ 16851 1
= 16852 17
imp 16853 89
all 16854
imp 16855 89
= 16852 5
imp 16857 89
all 16858
imp 16859 89
imp 108 16860
imp 16856 16861
all 16862
s 644
spec 125 16864 2351
spec 16863 647 16865
spec 16848 644 16866
+ 8681 638
+ 16868 1
= 16869 16661
imp 16870 89
all 16871
imp 16872 89
= 16815 16868
imp 16874 89
all 16875
imp 16876 89
+ 8684 848
= 16832 16878
imp 16879 89
all 16880
imp 16881 89
+ 16878 1
= 16883 5
imp 16884 89
all 16885
imp 16886 89
imp 16887 16846
imp 16882 16888
+ 643 636
spec 16863 16890 16865
spec 16889 647 16891
+ 8681 636
+ 16893 1
= 16894 16868
imp 16895 89
all 16896
imp 16897 89
= 16815 16893
imp 16899 89
all 16900
imp 16901 89
+ 8684 638
= 16832 16903
imp 16904 89
all 16905
imp 16906 89
+ 16903 1
= 16908 5
imp 16909 89
all 16910
imp 16911 89
imp 16912 16846
imp 16907 16913
+ 643 380
spec 16863 16915 16865
spec 16914 16890 16916
= 16864 16915
= 16814 1
imp 16919 16846
spec 110 16864 2351
spec 16920 16915 16921
= 1 16893
addS 643 112
law 16924
refl 16915
law 16926
subst 16923 16915 16864 16925 16927
mp 16918 16922 16928
mp 16902 16917 16929
+ 8681 1
= 16931 8681
imp 16932 89
all 16933
imp 16934 89
+ 8684 1
= 16936 8684
imp 16937 89
all 16938
imp 16939 89
+ 8684 5
= 16908 16941
imp 16942 89
all 16943
imp 16944 89
imp 4909 16945
imp 16940 16946
+ 16849 1
= 16948 16849
imp 16949 89
all 16950
imp 16951 89
+ 16849 17
+ 16953 1
+ 16849 5
= 16954 16955
imp 16956 89
all 16957
imp 16958 89
imp 108 16959
imp 16952 16960
all 16961
+ 14955 1
= 16963 112
imp 16964 89
all 16965
imp 16966 89
+ 14955 17
+ 16968 1
= 16969 135
imp 16970 89
all 16971
imp 16972 89
imp 108 16973
imp 16967 16974
all 16975
all 16976
spec 144 643 2351
spec 16977 643 16978
spec 16962 380 16979
spec 16947 636 16980
spec 92 643 2351
mp 16935 16981 16982
mp 642 16983 2351
mp 16898 16930 16984
mp 16877 16892 16985
+ 952 1
= 16987 16661
imp 16988 89
all 16989
imp 16990 89
= 16869 952
imp 16992 89
all 16993
imp 16994 89
= 16883 8680
imp 16996 89
all 16997
imp 16998 89
+ 8680 1
= 17000 5
imp 17001 89
all 17002
imp 17003 89
imp 17004 16887
imp 16999 17005
+ 16849 1022
+ 17007 1
= 17008 17
imp 17009 89
all 17010
imp 17011 89
= 17008 5
imp 17013 89
all 17014
imp 17015 89
imp 108 17016
imp 17012 17017
all 17018
spec 125 16890 2351
spec 17019 646 17020
spec 17006 647 17021
* 638 168
+ 17023 1
= 17024 952
imp 17025 89
all 17026
imp 17027 89
= 16869 17023
imp 17029 89
all 17030
imp 17031 89
* 848 380
= 16883 17033
imp 17034 89
all 17035
imp 17036 89
+ 17033 1
= 17038 5
imp 17039 89
all 17040
imp 17041 89
imp 17042 16887
imp 17037 17043
* 636 6
spec 17019 17045 17020
spec 17044 646 17046
= 16890 17045
= 16868 1
imp 17049 16887
spec 110 16890 2351
spec 17050 17045 17051
= 1 17023
mulS 636 5
law 17054
refl 17045
law 17056
subst 17053 17045 16890 17055 17057
mp 17048 17052 17058
mp 17032 17047 17059
= 17038 1120
imp 17061 89
all 17062
imp 17063 89
imp 12149 17064
imp 13948 17065
= 1023 1022
imp 17067 89
all 17068
imp 17069 89
+ 7519 1
= 17071 1469
imp 17072 89
all 17073
imp 17074 89
imp 108 17075
imp 17070 17076
all 17077
* 1222 17
+ 17079 1
= 17080 148
imp 17081 89
all 17082
imp 17083 89
imp 108 17084
imp 5342 17085
all 17086
all 17087
spec 157 636 2351
spec 17088 636 17089
spec 17078 6 17090
spec 17066 1 17091
mp 13944 17092 13982
mp 186 17093 2351
mp 17028 17060 17094
mp 16995 17022 17095
= 647 647
spec 16989 17 2351
mp 17097 17098 16753
intro 17099
mp 16991 17096 17100
mp 16873 16986 17101
mp 16829 16867 17102
= 647 644
= 16661 1
imp 17105 16842
spec 110 647 2351
spec 17106 644 17107
= 1 16648
refl 644
law 17110
subst 17109 644 446 2351 17111
subst 17105 446 644 17112 2351
mp 17104 17108 17113
mp 16825 17103 17114
mp 16819 16820 17115
intro 17116
imp 204 89
spec 236 1 2351
spec 235 5 17119
mp 17118 17120 2351
mp 186 17117 17121
intro 17122
dne 17123
intro 17124
intro 17125
intro 17126
gen 17127
gen 17128
gen 17129
gen 17130
gen 17131
gen 17132
mp 657 16813 17133
intro 17134
+ 5 269
= 17136 127
spec 5699 269 2351
* 5 506
+ 17 17139
= 17140 1
= 25 42
spec 15 5 2351
spec 17142 269 17143
subst 17141 270 127 16614 17144
mp 17137 17138 17145
intro 17146
mp 5701 2351 17147
intro 17148
gen 17149
mp 273 16609 17150
intro 17151
dne 17152
intro 17153
gen 17154
gen 17155
gen 17156
gen 17157
mp 635 17135 17158
intro 17159
* 6 446
s 17161
* 17162 1
* 15897 17
s 17164
= 17163 17165
imp 17166 89
all 17167
imp 17168 89
imp 2581 17169
all 17170
imp 17171 89
all 17172
imp 204 450
imp 326 17174
all 17175
* 6 590
s 17177
* 17178 1
* 14566 17
s 17180
= 17179 17181
imp 17182 89
all 17183
imp 17184 89
imp 501 17185
all 17186
imp 17187 89
all 17188
imp 17189 89
imp 17176 17190
imp 441 17191
spec 520 17 2351
spec 17192 5 17193
mp 571 17194 2351
mp 578 17195 2351
+ 15902 112
= 5 17197
imp 17198 89
all 17199
imp 17200 89
imp 17201 89
imp 16472 17202
imp 17203 89
imp 774 15564
imp 758 17205
all 17206
all 17207
imp 17208 89
imp 17204 17209
imp 17210 89
imp 17211 89
all 17212
imp 17213 89
s 16611
* 505 446
+ 17216 17
* 17215 17217
+ 446 17218
= 17219 540
imp 17220 89
all 17221
imp 17222 89
imp 17223 89
imp 538 17224
imp 17225 89
* 15932 112
s 17227
* 15931 597
+ 17229 127
* 17228 17230
+ 597 17231
= 17232 599
imp 17233 89
all 17234
imp 17235 89
imp 17236 89
imp 596 17237
imp 17238 89
imp 606 17239
imp 589 17240
all 17241
all 17242
imp 17243 89
imp 17226 17244
imp 17245 89
s 399
* 263 127
+ 17248 5
* 17247 17249
+ 127 17250
spec 17212 17251 2351
= 25 505
imp 17253 89
all 17254
imp 17255 89
imp 121 14789
spec 175 5 2351
spec 17257 263 17258
= 128 505
imp 17260 89
all 17261
imp 17262 89
imp 2775 121
imp 5911 17264
imp 108 710
imp 2767 17266
all 17267
spec 125 5 2351
spec 17268 112 17269
spec 17265 263 17270
mp 5668 17271 2351
+ 14467 1
= 17273 505
imp 17274 89
all 17275
imp 17276 89
= 128 14467
imp 17278 89
all 17279
imp 17280 89
* 51 446
= 2409 17282
imp 17283 89
all 17284
imp 17285 89
+ 17282 1
= 17287 5
imp 17288 89
all 17289
imp 17290 89
imp 17291 2775
imp 17286 17292
spec 2788 8711 2789
spec 17293 263 17294
= 112 8711
imp 12234 2775
spec 110 112 2351
spec 17297 8711 17298
= 1 14467
spec 56 112 2351
refl 8711
law 17302
subst 17300 8711 112 17301 17303
mp 17296 17299 17304
mp 17281 17295 17305
= 17287 643
imp 17307 89
all 17308
imp 17309 89
imp 2775 17310
imp 13551 17311
= 313 638
imp 17313 89
all 17314
imp 17315 89
+ 8708 1
= 17317 952
imp 17318 89
all 17319
imp 17320 89
imp 108 17321
imp 17316 17322
all 17323
= 17317 148
imp 17325 89
all 17326
imp 17327 89
imp 108 17328
imp 571 17329
all 17330
all 17331
spec 157 51 2351
spec 17332 168 17333
spec 17324 112 17334
spec 17312 112 17335
mp 13547 17336 13560
spec 92 112 2351
mp 6738 17337 17338
mp 17277 17306 17339
mp 17263 17272 17340
mp 17256 17259 17341
mp 538 2351 17342
* 1 17249
+ 17344 127
* 17345 264
+ 17346 5
= 17251 17347
spec 17221 17345 2351
s 548
* 17350 17217
+ 446 17351
* 1 17217
+ 17353 446
* 17354 506
+ 17355 17
= 17352 17356
s 16473
* 15896 590
+ 17359 5
* 17358 17360
+ 590 17361
* 1 17360
+ 17363 590
* 17364 15897
+ 17365 5
= 17362 17366
all 17367
s 16496
* 15931 17
+ 17370 5
* 17369 17371
+ 17 17372
* 1 17371
+ 17374 17
* 17375 15932
+ 17376 5
= 17373 17377
all 17378
all 17379
spec 533 263 2351
spec 17380 127 17381
spec 17368 5 17382
spec 17357 1 17383
mp 17348 17349 17384
intro 17385
mp 17223 17343 17386
intro 17387
mp 17226 2351 17388
= 16551 17231
imp 17390 89
all 17391
imp 17392 89
* 15115 1
= 17394 5
imp 17395 89
all 17396
imp 17397 89
+ 765 5
= 17399 15152
imp 17400 89
all 17401
imp 17402 89
imp 17403 89
imp 15151 17404
imp 17405 89
imp 17398 17406
imp 15159 17407
+ 17359 112
* 17165 17409
= 169 15161
imp 17411 89
all 17412
imp 17413 89
+ 15166 17
= 798 17415
imp 17416 89
all 17417
imp 17418 89
imp 17419 89
imp 17414 17420
imp 17421 89
* 15161 1
= 17423 5
imp 17424 89
all 17425
imp 17426 89
+ 798 5
= 17428 17415
imp 17429 89
all 17430
imp 17431 89
imp 17432 89
imp 17414 17433
imp 17434 89
imp 17427 17435
imp 17422 17436
all 17437
= 169 15681
imp 17439 89
all 17440
imp 17441 89
+ 15686 17
= 1036 17443
imp 17444 89
all 17445
imp 17446 89
imp 17447 89
imp 17442 17448
imp 17449 89
* 15681 1
= 17451 5
imp 17452 89
all 17453
imp 17454 89
+ 1036 5
= 17456 17443
imp 17457 89
all 17458
imp 17459 89
imp 17460 89
imp 17442 17461
imp 17462 89
imp 17455 17463
imp 17450 17464
all 17465
all 17466
= 1179 540
imp 17468 89
all 17469
imp 17470 89
imp 17471 89
imp 538 17472
imp 17473 89
+ 1179 5
= 17475 540
imp 17476 89
all 17477
imp 17478 89
imp 17479 89
imp 538 17480
imp 17481 89
imp 552 17482
imp 17474 17483
all 17484
all 17485
all 17486
spec 566 590 2351
spec 17487 446 17488
spec 17467 5 17489
spec 17438 1 17490
spec 17408 17410 17491
mp 606 17492 2351
= 16551 17228
imp 17494 89
all 17495
imp 17496 89
* 848 597
s 17498
* 17499 127
s 17500
= 17394 17501
imp 17502 89
all 17503
imp 17504 89
* 17501 5
= 17394 17506
imp 17507 89
all 17508
imp 17509 89
imp 17505 17510
= 17423 17
imp 17512 89
all 17513
imp 17514 89
= 17423 69
imp 17516 89
all 17517
imp 17518 89
imp 17515 17519
all 17520
spec 346 17162 2351
spec 17521 17165 17522
spec 17511 17409 17523
* 6 597
s 17525
* 17526 1
= 17527 17501
imp 17528 89
all 17529
imp 17530 89
imp 3319 17531
spec 17532 5 2351
mp 589 17533 2351
mp 17497 17524 17534
mp 17393 17493 17535
intro 17536
intro 17537
gen 17538
gen 17539
mp 17243 17389 17540
intro 17541
mp 17246 17252 17542
intro 17543
mp 17214 2351 17544
intro 17545
gen 17546
mp 17173 17196 17547
intro 17548
dne 17549
intro 17550
intro 17551
intro 17552
gen 17553
gen 17554
gen 17555
gen 17556
mp 630 17160 17557
intro 17558
mp 538 2351 2351
intro 17560
intro 17561
mp 546 2351 17562
intro 17563
dne 17564
mp 538 2351 17565
mp 544 2351 2351
intro 17567
intro 17568
mp 546 2351 17569
intro 17570
dne 17571
+ 590 17
= 17573 17197
imp 17574 89
all 17575
imp 17576 89
= 16473 17
imp 17578 89
all 17579
+ 15937 127
= 1639 17581
imp 17582 89
all 17583
imp 17584 89
* 8 15897
+ 17586 112
= 17573 17587
spec 17583 8 2351
* 18 15932
+ 17590 127
= 3442 17591
* 5 15897
+ 17593 112
subst 12825 590 17594 2351 12934
* 17 15932
+ 17596 127
+ 17597 1
= 17598 17591
* 15932 5
= 1 17600
refl 16473
law 17602
subst 17601 16473 17 2351 17603
subst 3566 17 16473 17604 4440
+ 17597 17600
= 17606 1
* 1 9852
+ 10371 112
+ 9853 17609
+ 5 17610
+ 10404 17611
+ 17608 17612
+ 1 17613
= 1 17591
= 17591 1
+ 9853 10371
+ 5 17617
+ 10404 17618
+ 17608 17619
+ 1 17620
+ 17621 112
+ 9874 8696
+ 17 17623
+ 10406 17624
+ 11137 17625
+ 5 17626
+ 17627 127
= 17628 1
+ 17620 112
+ 1 17630
+ 17626 127
+ 5 17632
= 17633 8
= 17632 1
+ 17619 112
+ 17608 17636
+ 17625 127
+ 11137 17638
+ 11137 1
= 17639 17640
= 17638 1
+ 17618 112
+ 10404 17643
+ 17624 127
+ 10406 17645
+ 10406 1
= 17646 17647
= 17645 1
+ 17617 112
+ 5 17650
+ 17623 127
+ 17 17652
= 17653 25
+ 17623 1
+ 8696 1
+ 9874 17656
= 17655 17657
+ 10011 5
+ 17659 1
+ 10011 8
= 17660 17661
all 17662
spec 23 9853 2351
spec 17663 10371 17664
spec 17658 112 17665
refl 17651
law 17667
subst 17654 17650 17610 17666 17668
+ 17624 1
+ 17 17655
= 17670 17671
+ 112 8
= 159 17673
all 17674
spec 23 5 2351
spec 17675 17617 17676
spec 17672 112 17677
subst 17649 17651 17611 17669 17678
refl 17644
law 17680
subst 17648 17643 17611 17679 17681
+ 17625 1
+ 10406 17670
= 17683 17684
+ 10552 5
+ 17686 1
+ 10552 8
= 17687 17688
all 17689
spec 23 10404 2351
spec 17690 17618 17691
spec 17685 112 17692
subst 17642 17644 17612 17682 17693
refl 17637
law 17695
subst 17641 17636 17612 17694 17696
+ 17626 1
+ 11137 17683
= 17698 17699
+ 11144 5
+ 17701 1
+ 11144 8
= 17702 17703
all 17704
spec 23 17608 2351
spec 17705 17619 17706
spec 17700 112 17707
subst 17635 17637 17613 17697 17708
refl 17631
law 17710
subst 17634 17630 17613 17709 17711
+ 17627 1
+ 5 17698
= 17713 17714
spec 23 1 2351
spec 22 17620 17716
spec 17715 112 17717
subst 17629 17631 17614 17712 17718
= 17591 4442
= 17590 1
+ 9852 446
+ 51 17722
* 13 17723
+ 5 17
+ 9844 590
+ 51 17726
* 17725 17727
= 17728 1
+ 17608 10404
+ 1 17730
+ 17731 17618
+ 11137 10406
+ 5 17733
+ 17734 17624
= 17735 1
+ 17730 17618
+ 1 17737
+ 17733 17624
+ 5 17739
= 17740 8
+ 17733 1
+ 11137 17647
= 17742 17743
spec 17705 10404 17706
spec 17744 17618 17745
refl 17738
law 17747
subst 17741 17737 17620 17746 17748
+ 17734 1
+ 5 17742
= 17750 17751
spec 22 17730 17716
spec 17752 17618 17753
subst 17736 17738 17621 17749 17754
* 1 17723
* 5 17723
+ 17756 17757
* 5 17727
* 17 17727
+ 17759 17760
= 17761 1
+ 17731 17757
+ 17734 17760
= 17764 17750
= 17760 1
* 5 17722
+ 7379 17767
* 17 51
* 17 17726
+ 17769 17770
= 17771 1
+ 5 17767
+ 17 17770
= 17774 25
+ 9844 1
* 17 17776
+ 9874 70
= 17777 17778
spec 11085 9852 11086
spec 17779 446 17780
refl 17773
law 17782
subst 17775 17767 17617 17781 17783
+ 1 17770
= 17771 17785
spec 53 5 2351
refl 17768
law 17788
subst 17786 7379 5 17787 17789
subst 17772 17773 17618 17784 17790
* 17 313
+ 17769 70
= 17792 17793
spec 11085 51 11086
spec 17794 17722 17795
subst 17766 17768 17618 17791 17796
refl 17763
law 17798
subst 17765 17757 17618 17797 17799
+ 1 17760
= 17761 17801
= 17759 1
* 1 17722
+ 52 17804
* 5 17726
+ 7379 17806
= 17807 1
+ 1 17804
+ 5 17806
= 17810 8
* 5 17776
+ 11137 59
= 17812 17813
spec 74 1 2351
spec 73 9852 17815
spec 17814 446 17816
refl 17809
law 17818
subst 17811 17804 17730 17817 17819
+ 1 17806
= 17807 17821
refl 17805
law 17823
subst 17822 52 1 7382 17824
subst 17808 17809 17731 17820 17825
* 5 313
+ 7379 59
= 17827 17828
spec 73 51 17815
spec 17829 17722 17830
subst 17803 17805 17731 17826 17831
refl 17758
law 17833
subst 17802 17756 17731 17832 17834
subst 17762 17763 17732 17800 17835
* 17725 1
+ 59 70
= 17837 17838
spec 80 1 2351
spec 79 5 17840
spec 17839 17723 17841
subst 17729 17758 17732 17836 17842
subst 17729 17732 17621 17755 17843
* 13 15897
* 17725 15932
= 17846 17837
= 15932 1
+ 17722 51
+ 17726 51
= 17850 1
+ 9852 3356
+ 9844 313
+ 51 17776
= 17853 17854
+ 9876 8
+ 9876 1
+ 5 17857
= 17856 17858
all 17859
spec 34 9852 2351
spec 17860 51 17861
spec 17855 446 17862
+ 9852 3368
+ 9844 3370
= 17865 17776
refl 17864
law 17867
subst 17866 3368 3356 3376 17868
+ 17726 1
+ 9844 1030
= 17870 17871
+ 9876 5
+ 17873 1
= 17874 17856
all 17875
spec 23 9852 2351
spec 17876 446 17877
spec 17872 51 17878
subst 17851 17864 17852 17869 17879
subst 17851 17852 17723 17863 17880
s 17722
= 1 17850
+ 17722 0
s 17884
+ 17726 0
s 17886
= 17887 193
add0 17722
law 17889
refl 17885
law 17891
subst 17888 17884 17722 17890 17892
addS 17722 0
law 17894
subst 17851 17885 17882 17893 17895
refl 17849
law 17897
subst 17883 17849 17882 17896 17898
= 15932 193
= 15931 1
+ 51 127
* 17902 446
* 3356 590
= 17904 1
+ 446 9852
spec 3374 9852 3375
+ 17282 9852
* 51 590
+ 17909 9844
+ 1 9844
= 17910 17911
spec 56 446 2351
refl 17908
law 17914
subst 17912 17282 446 17913 17915
= 11092 11094
spec 8786 127 8787
spec 17917 446 17918
subst 17905 17908 17906 17916 17919
subst 17905 17906 17722 17907 17920
= 15931 8751
= 638 1
+ 127 51
spec 11546 51 11547
= 1 3368
= 3368 1
= 8467 193
add0 127
law 17929
refl 2275
law 17931
subst 17928 2274 127 17930 17932
addS 127 0
law 17934
subst 17927 2275 636 17933 17935
refl 17924
law 17937
subst 17926 17924 636 17936 17938
subst 17923 17924 17902 17925 17939
refl 15896
law 17941
subst 17922 636 17902 17940 17942
subst 17901 17903 17722 17921 17943
refl 15897
law 17945
subst 17900 15896 17722 17944 17946
subst 17848 17882 17849 17899 17947
subst 17848 17849 17723 17881 17948
refl 17845
law 17950
subst 17847 15897 17723 17949 17951
= 17590 15937
spec 17142 1 17143
refl 17586
law 17955
subst 17953 8 13 17954 17956
subst 17721 17845 17724 17952 17957
subst 17721 17724 17621 17844 17958
refl 17587
law 17960
subst 17720 17586 17621 17959 17961
subst 17616 17622 17614 17719 17962
subst 17615 17587 17614 17963 17961
+ 17611 17731
+ 8696 127
+ 9874 17966
+ 17 17967
+ 17968 17734
= 17969 1
+ 10404 17610
+ 17608 17971
+ 1 17972
+ 5 17973
+ 10406 17967
+ 11137 17975
+ 5 17976
+ 17 17977
= 17978 1
+ 5 17972
+ 1 17980
+ 17 17976
+ 5 17982
= 17983 8
= 17982 1
+ 5 17971
+ 17608 17986
+ 17 17975
+ 11137 17988
= 17989 17640
+ 17 17647
+ 10406 25
= 17991 17992
+ 5 113
= 17673 17994
all 17995
spec 34 5 2351
spec 17996 10404 17997
spec 17993 17610 17998
refl 17987
law 18000
subst 17990 17986 17612 17999 18001
+ 17 17640
+ 11137 25
= 18003 18004
spec 17996 17608 17997
spec 18005 17971 18006
subst 17985 17987 17613 18002 18007
refl 17981
law 18009
subst 17984 17980 17613 18008 18010
spec 17996 1 17997
spec 32 17972 18012
subst 17979 17981 17614 18011 18013
+ 17610 17731
+ 5 18015
+ 17967 17734
+ 17 18017
= 18018 25
= 18017 1
+ 10404 17609
+ 17608 18021
+ 1 18022
+ 9853 18023
+ 10406 17966
+ 11137 18025
+ 5 18026
+ 9874 18027
= 18028 1
+ 9853 18022
+ 1 18030
+ 9874 18026
+ 5 18032
= 18033 8
= 18032 1
+ 9853 18021
+ 17608 18036
+ 9874 18025
+ 11137 18038
= 18039 17640
+ 9874 17647
+ 9874 1
+ 10406 18042
= 18041 18043
+ 10011 1
+ 5 18045
= 17661 18046
all 18047
spec 34 9853 2351
spec 18048 10404 18049
spec 18044 17609 18050
refl 18037
law 18052
subst 18040 18036 17971 18051 18053
+ 9874 17640
+ 11137 18042
= 18055 18056
spec 18048 17608 18049
spec 18057 18021 18058
subst 18035 18037 17972 18054 18059
refl 18031
law 18061
subst 18034 18030 17972 18060 18062
+ 9874 8
+ 5 18042
= 18064 18065
spec 18048 1 18049
spec 18066 18022 18067
subst 18029 18031 17973 18063 18068
+ 17609 17731
+ 9853 18070
+ 17966 17734
+ 9874 18072
= 18073 18042
= 18072 1
+ 10404 112
+ 17608 18076
+ 1 18077
+ 10371 18078
+ 10406 127
+ 11137 18080
+ 5 18081
+ 8696 18082
= 18083 1
+ 10371 18077
+ 1 18085
+ 8696 18081
+ 5 18087
= 18088 8
= 18087 1
+ 10371 18076
+ 17608 18091
+ 8696 18080
+ 11137 18093
= 18094 17640
+ 8696 17647
+ 10406 17656
= 18096 18097
+ 8816 8
+ 5 8832
= 18099 18100
all 18101
spec 34 10371 2351
spec 18102 10404 18103
spec 18098 112 18104
refl 18092
law 18106
subst 18095 18091 18021 18105 18107
+ 8696 17640
+ 11137 17656
= 18109 18110
spec 18102 17608 18103
spec 18111 18076 18112
subst 18090 18092 18022 18108 18113
refl 18086
law 18115
subst 18089 18085 18022 18114 18116
+ 8696 8
+ 5 17656
= 18118 18119
spec 18102 1 18103
spec 18120 18077 18121
subst 18084 18086 18023 18117 18122
+ 112 17731
+ 10371 18124
+ 127 17734
+ 8696 18126
= 18127 17656
= 18126 1
+ 112 17730
+ 1 18130
+ 127 17733
+ 5 18132
= 18133 8
= 18132 1
+ 112 10404
+ 17608 18136
+ 127 10406
+ 11137 18138
= 18139 17640
spec 4443 10404 4444
refl 18137
law 18142
subst 18140 18136 18076 18141 18143
+ 127 17640
+ 11137 128
= 18145 18146
+ 446 8
+ 5 2409
= 18148 18149
all 18150
spec 34 112 2351
spec 18151 17608 18152
spec 18147 10404 18153
subst 18135 18137 18077 18144 18154
refl 18131
law 18156
subst 18134 18130 18077 18155 18157
spec 18151 1 18152
spec 3363 17730 18159
subst 18129 18131 18078 18158 18160
refl 18125
law 18162
subst 18128 18124 18078 18161 18163
+ 17966 1
+ 8696 128
= 18165 18166
+ 8816 5
+ 18168 1
= 18169 18099
all 18170
spec 23 10371 2351
spec 18171 112 18172
spec 18167 17731 18173
subst 18075 18125 18079 18164 18174
subst 18075 18079 18023 18123 18175
refl 18071
law 18177
subst 18074 18070 18023 18176 18178
+ 17967 1
+ 9874 18165
= 18180 18181
spec 17663 17609 17664
spec 18182 17731 18183
subst 18020 18071 18024 18179 18184
subst 18020 18024 17973 18069 18185
refl 18016
law 18187
subst 18019 18015 17973 18186 18188
+ 17968 1
+ 17 18180
= 18190 18191
spec 17675 17610 17676
spec 18192 17731 18193
subst 17970 18016 17974 18189 18194
subst 17970 17974 17614 18014 18195
+ 17611 16473
+ 17968 17600
= 18198 18190
= 17600 1
* 17723 1
* 17727 5
= 18202 1
* 17722 1
+ 55 18204
* 17726 5
+ 244 18206
= 18207 1
+ 1 18204
+ 5 18206
= 18210 8
= 18206 1
* 9852 1
+ 18213 10413
* 9844 5
+ 18215 10415
= 18216 1
+ 17608 10413
+ 11137 10415
= 18219 17640
refl 18218
law 18221
subst 18220 10413 10404 10419 18222
= 18216 11101
= 18215 1
* 127 10404
* 446 10406
= 18227 1
* 10455 446
* 10371 1
* 5 10413
= 18230 18231
spec 85 127 10410
spec 18232 446 18233
* 10354 446
* 10335 590
= 18236 8751
= 10413 10404
spec 66 127 2351
spec 18238 1 18239
refl 18235
law 18241
subst 18237 10354 10455 18240 18242
= 1 18236
spec 10803 1 10804
spec 10338 446 18245
subst 18244 18235 18226 18246 18242
subst 18228 18235 18229 18243 18247
subst 18228 18229 17608 18234 18248
* 127 10413
* 446 10415
= 18251 10413
refl 18250
law 18253
subst 18252 10413 10404 10419 18254
spec 11311 1 11312
subst 18225 18250 18226 18255 18256
subst 18225 18226 17608 18249 18257
refl 18214
law 18259
subst 18224 18213 17608 18258 18260
subst 18217 18218 17730 18223 18261
* 17726 1
+ 11309 8750
= 18263 18264
* 17873 1
+ 11335 59
= 18266 18267
all 18268
spec 80 9852 2351
spec 18269 446 18270
spec 18265 1 18271
subst 18212 18214 17730 18262 18272
refl 18209
law 18274
subst 18211 18204 17730 18273 18275
+ 1 18206
= 18207 18277
refl 18205
law 18279
subst 18278 55 1 11103 18280
subst 18208 18209 17731 18276 18281
* 17727 1
+ 55 18263
= 18283 18284
spec 8786 17722 8787
spec 18285 1 18286
subst 18203 18205 17731 18282 18287
= 17600 64
subst 18289 15897 17723 17949 17603
subst 18200 18201 17731 18288 18290
refl 18197
law 18292
subst 18199 16473 17731 18291 18293
+ 1 17600
= 17606 18295
= 17597 1
= 17597 4442
= 17596 1
= 17596 70
refl 17593
law 18301
subst 18300 15897 17723 17949 18302
subst 18299 17757 17618 17797 18303
refl 17594
law 18305
subst 18298 17593 17618 18304 18306
subst 18297 17643 17611 17679 18307
+ 17594 16473
refl 18309
law 18310
subst 18296 17594 17611 18308 18311
subst 17607 18197 17965 18294 18312
subst 17607 17965 17614 18196 18313
subst 17607 17614 17587 17964 18314
subst 17599 16473 17 17605 18315
subst 17592 17594 590 17595 18316
mp 17588 17589 18317
intro 18318
mp 17585 2351 18319
intro 18320
gen 18321
mp 17580 2351 18322
intro 18323
dne 18324
mp 17577 2351 18325
intro 18326
gen 18327
mp 543 17572 18328
intro 18329
dne 18330
mp 557 17566 18331
intro 18332
intro 18333
intro 18334
gen 18335
gen 18336
gen 18337
gen 18338
gen 18339
mp 567 17559 18340
intro 18341
+ 12818 17
* 741 18343
+ 112 18344
= 18345 1
* 1 10614
* 112 112
* 17 18348
* 1 18349
+ 17 10614
+ 5 18351
+ 18350 18352
+ 18347 18353
+ 9840 18354
+ 64 18355
* 5 18343
+ 18357 112
* 18358 636
+ 18359 17
= 1 18360
= 18360 1
+ 18350 18351
+ 18347 18363
+ 9840 18364
+ 64 18365
+ 18366 5
* 112 127
* 5 18368
* 127 127
* 112 18370
* 5 18371
+ 112 18368
+ 18372 18373
+ 18369 18374
+ 9887 18375
+ 10551 18376
+ 18377 17
= 18378 1
+ 18365 5
+ 64 18380
+ 18376 17
+ 10551 18382
= 18383 10638
= 18382 1
+ 18364 5
+ 9840 18386
+ 18375 17
+ 9887 18388
= 18389 9916
= 18388 1
+ 18363 5
+ 18347 18392
+ 18374 17
+ 18369 18394
+ 18369 1
= 18395 18396
= 18394 1
+ 18351 5
+ 18350 18399
+ 18373 17
+ 18372 18401
+ 18372 1
= 18402 18403
= 18401 1
+ 5 10614
+ 17 18406
+ 112 25
+ 17 113
= 18408 18409
spec 3364 5 3365
spec 18410 10614 18411
+ 17 10615
+ 18368 17
+ 112 18414
= 18415 113
+ 18368 1
+ 1 18368
= 18417 18418
spec 15 10614 2351
spec 18419 5 18420
refl 18413
law 18422
subst 18416 10615 18406 18421 18423
+ 18373 1
+ 112 18417
= 18425 18426
spec 3385 10614 3386
spec 18427 5 18428
subst 18405 18413 18407 18424 18429
subst 18405 18407 18352 18412 18430
refl 18400
law 18432
subst 18404 18399 18352 18431 18433
+ 18374 1
+ 18372 18425
= 18435 18436
* 446 446
* 127 18438
* 17 18439
+ 18440 5
+ 18441 1
+ 18440 8
= 18442 18443
all 18444
spec 23 18350 2351
spec 18445 18351 18446
spec 18437 5 18447
subst 18398 18400 18353 18434 18448
refl 18393
law 18450
subst 18397 18392 18353 18449 18451
+ 18375 1
+ 18369 18435
= 18453 18454
* 17 9852
+ 18456 5
+ 18457 1
+ 18456 8
= 18458 18459
all 18460
spec 23 18347 2351
spec 18461 18363 18462
spec 18455 5 18463
subst 18391 18393 18354 18452 18464
refl 18387
law 18466
subst 18390 18386 18354 18465 18467
+ 18376 1
+ 9887 18453
= 18469 18470
spec 10292 18364 10293
spec 18471 5 18472
subst 18385 18387 18355 18468 18473
refl 18381
law 18475
subst 18384 18380 18355 18474 18476
+ 18377 1
+ 10551 18469
= 18478 18479
spec 11566 18365 11567
spec 18480 5 18481
subst 18379 18381 18356 18477 18482
= 18360 42
= 18359 1
+ 18347 17
+ 64 18486
* 18487 3419
+ 18369 112
+ 10551 18489
* 18490 17902
= 18491 1
+ 64 9840
+ 18493 18364
+ 10551 9887
+ 18495 1
+ 10551 9916
= 18496 18497
spec 11566 9840 11567
spec 18498 18364 18499
* 64 3419
* 18486 3419
+ 18501 18502
* 10551 17902
* 18489 17902
+ 18504 18505
= 18506 1
+ 18493 18502
+ 18495 18505
= 18509 18496
= 18505 1
+ 18347 18350
+ 18512 18351
+ 18369 18372
+ 18514 1
+ 18369 18403
= 18515 18516
spec 18461 18350 18462
spec 18517 18351 18518
* 18347 3419
* 17 3419
+ 18520 18521
* 18369 17902
* 112 17902
+ 18523 18524
= 18525 1
+ 18512 18521
+ 18514 18524
= 18528 18515
= 18524 1
+ 17769 10614
* 112 51
+ 18532 18368
= 18533 18418
spec 53 17 2351
refl 18531
law 18536
subst 18534 17769 17 18535 18537
* 112 313
+ 18532 335
= 18539 18540
* 127 8
* 127 5
+ 18543 10354
= 18542 18544
all 18545
spec 74 17 2351
spec 18546 51 18547
spec 18541 112 18548
subst 18530 18531 18351 18538 18549
refl 18527
law 18551
subst 18529 18521 18351 18550 18552
+ 1 18524
= 18525 18554
= 18523 1
* 18347 51
* 18347 112
+ 18557 18558
* 18369 51
* 18369 127
+ 18560 18561
= 18562 1
+ 18347 18558
+ 18369 18561
= 18565 18396
= 18561 1
* 10614 112
* 1 18568
* 18368 127
* 5 18570
= 18571 59
* 18368 1
* 112 10354
= 18573 18574
* 18543 1
* 127 59
= 18576 18577
all 18578
spec 86 17 2351
spec 18579 112 18580
spec 18575 112 18581
refl 18569
law 18583
subst 18572 18568 18349 18582 18584
* 18369 1
* 5 18573
= 18586 18587
spec 85 10614 10410
spec 18588 112 18589
subst 18567 18569 18350 18585 18590
refl 18564
law 18592
subst 18566 18558 18350 18591 18593
+ 1 18561
= 18562 18595
spec 53 18347 2351
refl 18559
law 18598
subst 18596 18557 18347 18597 18599
subst 18563 18564 18512 18594 18600
* 18369 313
+ 18560 18586
= 18602 18603
* 18456 8
* 18456 5
* 18456 1
+ 18606 18607
= 18605 18608
all 18609
spec 74 18347 2351
spec 18610 51 18611
spec 18604 112 18612
subst 18556 18559 18512 18601 18613
refl 18522
law 18615
subst 18555 18520 18512 18614 18616
subst 18526 18527 18513 18553 18617
* 18489 1
+ 18586 335
= 18619 18620
* 18457 1
+ 18607 59
= 18622 18623
all 18624
spec 80 18347 2351
spec 18625 17 18626
spec 18621 3419 18627
subst 18511 18522 18513 18618 18628
subst 18511 18513 18364 18519 18629
refl 18508
law 18631
subst 18510 18502 18364 18630 18632
+ 1 18505
= 18506 18634
= 18504 1
* 64 51
+ 18637 10557
* 10551 51
+ 18639 10560
= 18640 1
+ 64 10557
+ 10551 10560
= 18643 10638
refl 18642
law 18645
subst 18644 10557 9840 10606 18646
+ 1 10560
= 18640 18648
spec 53 64 2351
refl 18638
law 18651
subst 18649 18637 64 18650 18652
subst 18641 18642 18493 18647 18653
* 10551 313
+ 18639 10602
= 18655 18656
spec 11526 51 11527
spec 18657 112 18658
subst 18636 18638 18493 18654 18659
refl 18503
law 18661
subst 18635 18501 18493 18660 18662
subst 18507 18508 18494 18633 18663
* 18490 1
+ 10602 18619
= 18665 18666
spec 10620 18486 10621
spec 18667 3419 18668
subst 18492 18503 18494 18664 18669
subst 18492 18494 18366 18500 18670
* 18487 380
* 18490 636
= 18673 18665
= 636 1
spec 4443 51 4444
= 1 17924
= 17924 1
= 2275 193
refl 3451
law 18680
subst 18679 2605 112 2607 18681
addS 112 0
law 18683
subst 18678 3451 380 18682 18684
refl 3446
law 18686
subst 18677 3446 380 18685 18687
subst 18675 3446 3419 18676 18688
refl 18672
law 18690
subst 18674 380 3419 18689 18691
* 1 636
= 18359 18693
= 18358 1
+ 64 18347
+ 18696 17
+ 10551 18369
+ 18698 1
+ 10551 18396
= 18699 18700
spec 11566 18347 11567
spec 18701 17 18702
= 18358 3442
= 18357 1
* 1 18406
* 5 25
+ 10551 59
= 18707 18708
spec 73 5 17815
spec 18709 10614 18710
= 18357 59
= 18343 1
= 18343 42
= 10354 10455
spec 66 112 2351
spec 18715 17 18716
refl 523
law 18718
subst 18714 430 10614 18717 18719
subst 18713 10615 18406 18421 18720
refl 526
law 18722
subst 18712 523 18406 18721 18723
subst 18705 18706 18696 18711 18724
refl 527
law 18726
subst 18704 526 18696 18725 18727
subst 18695 18697 18487 18703 18728
refl 528
law 18730
subst 18694 527 18487 18729 18731
subst 18485 18672 18488 18692 18732
subst 18485 18488 18366 18671 18733
refl 529
law 18735
subst 18484 528 18366 18734 18736
subst 18362 18367 18356 18483 18737
subst 18361 529 18356 18738 18736
+ 18350 18406
+ 18347 18740
+ 9840 18741
+ 64 18742
+ 17 18743
+ 17 18368
+ 18372 18745
+ 18369 18746
+ 9887 18747
+ 10551 18748
+ 112 18749
= 18750 1
+ 17 18742
+ 64 18752
+ 112 18748
+ 10551 18754
= 18755 10638
= 18754 1
+ 17 18741
+ 9840 18758
+ 112 18747
+ 9887 18760
= 18761 9916
= 18760 1
+ 17 18740
+ 18347 18764
+ 112 18746
+ 18369 18766
= 18767 18396
= 18766 1
+ 18350 18407
+ 112 18745
+ 18372 18771
= 18772 18403
refl 18770
law 18774
subst 18773 18407 18352 18412 18775
+ 112 18403
+ 18372 113
= 18777 18778
spec 3364 18350 3365
spec 18779 18406 18780
subst 18769 18770 18353 18776 18781
refl 18765
law 18783
subst 18768 18764 18353 18782 18784
+ 112 18396
+ 18369 113
= 18786 18787
spec 3364 18347 3365
spec 18788 18740 18789
subst 18763 18765 18354 18785 18790
refl 18759
law 18792
subst 18762 18758 18354 18791 18793
+ 112 9916
+ 9887 113
= 18795 18796
spec 3364 9840 3365
spec 18797 18741 18798
subst 18757 18759 18355 18794 18799
refl 18753
law 18801
subst 18756 18752 18355 18800 18802
+ 112 10638
+ 10551 113
= 18804 18805
spec 3364 64 3365
spec 18806 18742 18807
subst 18751 18753 18356 18803 18808
= 18345 113
= 18344 1
+ 1 8806
+ 51 18812
* 18813 18406
+ 5 9850
+ 51 18815
* 18816 18745
= 18817 1
+ 9840 18512
+ 64 18819
+ 18406 18820
+ 9887 18514
+ 10551 18822
+ 18745 18823
= 18824 1
+ 18350 10614
+ 18347 18826
+ 9840 18827
+ 64 18828
+ 5 18829
+ 18372 18368
+ 18369 18831
+ 9887 18832
+ 10551 18833
+ 17 18834
= 18835 1
+ 5 18828
+ 64 18837
+ 17 18833
+ 10551 18839
= 18840 10638
= 18839 1
+ 5 18827
+ 9840 18843
+ 17 18832
+ 9887 18845
= 18846 9916
= 18845 1
+ 5 18826
+ 18347 18849
+ 17 18831
+ 18369 18851
= 18852 18396
+ 17 18403
+ 18372 25
= 18854 18855
spec 17996 18350 17997
spec 18856 10614 18857
refl 18850
law 18859
subst 18853 18849 18740 18858 18860
+ 17 18396
+ 18369 25
= 18862 18863
spec 17996 18347 17997
spec 18864 18826 18865
subst 18848 18850 18741 18861 18866
refl 18844
law 18868
subst 18847 18843 18741 18867 18869
+ 17 9916
+ 9887 25
= 18871 18872
spec 17996 9840 17997
spec 18873 18827 18874
subst 18842 18844 18742 18870 18875
refl 18838
law 18877
subst 18841 18837 18742 18876 18878
+ 17 10638
+ 10551 25
= 18880 18881
spec 17996 64 17997
spec 18882 18828 18883
subst 18836 18838 18743 18879 18884
+ 10614 18820
+ 5 18886
+ 18368 18823
+ 17 18888
= 18889 25
= 18888 1
+ 10614 18819
+ 64 18892
+ 18368 18822
+ 10551 18894
= 18895 10638
= 18894 1
+ 10614 18512
+ 9840 18898
+ 18368 18514
+ 9887 18900
= 18901 9916
= 18900 1
+ 10614 18350
+ 18347 18904
+ 18368 18372
+ 18369 18906
= 18907 18396
spec 18419 18350 18420
refl 18905
law 18910
subst 18908 18904 18826 18909 18911
+ 18368 18396
+ 18369 18417
= 18913 18914
+ 9852 8
+ 9852 1
+ 5 18917
= 18916 18918
all 18919
spec 34 10614 2351
spec 18920 18347 18921
spec 18915 18350 18922
subst 18903 18905 18827 18912 18923
refl 18899
law 18925
subst 18902 18898 18827 18924 18926
+ 18368 9916
+ 9887 18417
= 18928 18929
spec 18920 9840 18921
spec 18930 18512 18931
subst 18897 18899 18828 18927 18932
refl 18893
law 18934
subst 18896 18892 18828 18933 18935
+ 18368 10638
+ 10551 18417
= 18937 18938
spec 18920 64 18921
spec 18939 18819 18940
subst 18891 18893 18829 18936 18941
refl 18887
law 18943
subst 18890 18886 18829 18942 18944
+ 18745 1
+ 17 18417
= 18946 18947
spec 17675 10614 17676
spec 18948 18820 18949
subst 18825 18887 18830 18945 18950
subst 18825 18830 18743 18885 18951
* 51 18406
* 18812 18406
+ 18953 18954
* 51 18745
* 18815 18745
+ 18956 18957
= 18958 1
+ 18406 18954
+ 18745 18957
= 18961 18946
= 18957 1
+ 9840 18350
+ 18696 18964
+ 9887 18372
+ 18698 18966
= 18967 1
+ 18347 18964
+ 64 18969
+ 18369 18966
+ 10551 18971
= 18972 10638
+ 18369 9916
+ 9887 18396
= 18974 18975
+ 18456 1
+ 5 18977
= 18459 18978
all 18979
spec 34 18347 2351
spec 18980 9840 18981
spec 18976 18350 18982
refl 18970
law 18984
subst 18973 18969 18819 18983 18985
spec 18701 18964 18702
subst 18968 18970 18820 18986 18987
* 8806 18406
+ 18706 18989
* 5 18745
* 9850 18745
+ 18991 18992
= 18993 1
+ 18696 18989
+ 18698 18992
= 18996 18699
= 18992 1
* 8806 5
* 8806 10614
+ 18999 19000
* 9850 17
* 9850 18368
+ 19002 19003
= 19004 1
+ 9840 19000
+ 9887 19003
= 19007 9916
= 19003 1
* 112 10614
* 1 19010
* 127 18368
* 5 19012
= 19013 59
= 19012 1
* 430 112
* 12818 127
= 19017 10455
refl 19016
law 19019
subst 19018 430 10614 18717 19020
= 1 19017
* 12818 1
* 127 335
= 19023 19024
spec 10339 17 10340
spec 19025 112 19026
subst 19022 19016 19010 19027 19020
subst 19015 19016 18568 19021 19028
subst 19015 18568 18349 18582 19029
refl 19011
law 19031
subst 19014 19010 18349 19030 19032
* 9850 1
* 5 10354
= 19034 19035
spec 85 112 10410
spec 19036 10614 19037
subst 19009 19011 18350 19033 19038
refl 19006
law 19040
subst 19008 19000 18350 19039 19041
+ 1 19003
= 19004 19043
= 19002 1
* 1 148
* 5 146
= 19047 59
spec 18715 5 18716
refl 19046
law 19050
subst 19048 148 9839 19049 19051
spec 19036 5 19037
subst 19045 19046 9840 19052 19053
refl 19001
law 19055
subst 19044 18999 9840 19054 19056
subst 19005 19006 18964 19042 19057
* 9850 25
+ 19002 19034
= 19059 19060
* 8695 8
* 8695 5
* 8695 1
+ 19063 19064
= 19062 19065
all 19066
spec 74 8806 2351
spec 19067 5 19068
spec 19061 10614 19069
subst 18998 19001 18964 19058 19070
refl 18995
law 19072
subst 18997 18989 18964 19071 19073
+ 1 18992
= 18993 19075
refl 18990
law 19077
subst 19076 18706 18696 18711 19078
subst 18994 18995 18965 19074 19079
* 18815 1
+ 59 19034
= 19081 19082
spec 79 8806 17840
spec 19083 18406 19084
subst 18963 18990 18965 19080 19085
subst 18963 18965 18820 18988 19086
refl 18960
law 19088
subst 18962 18954 18820 19087 19089
+ 1 18957
= 18958 19091
= 18956 1
* 51 10614
+ 244 19094
* 51 18368
+ 8708 19096
= 19097 1
+ 5 19094
+ 17 19096
= 19100 25
spec 56 10614 2351
refl 19099
law 19103
subst 19101 19094 10614 19102 19104
+ 1 19096
= 19097 19106
refl 19095
law 19108
subst 19107 244 5 10709 19109
subst 19098 19099 18406 19105 19110
* 51 25
+ 8708 55
= 19112 19113
spec 10532 5 10533
spec 19114 10614 19115
subst 19093 19095 18406 19111 19116
refl 18955
law 19118
subst 19092 18953 18406 19117 19119
subst 18959 18960 18821 19090 19120
* 18816 1
+ 55 19081
= 19122 19123
spec 8786 18812 8787
spec 19124 18406 19125
subst 18818 18955 18821 19121 19126
subst 18818 18821 18743 18952 19127
* 18813 523
* 18816 18343
= 19130 19122
refl 19129
law 19132
subst 19131 523 18406 18721 19133
* 1 18343
= 18344 19135
= 741 1
+ 18812 51
+ 18815 51
= 19139 1
+ 51 8806
+ 1 19141
+ 5 313
= 19143 8364
spec 34 1 2351
spec 33 51 19145
spec 19144 8806 19146
+ 8806 51
+ 1 19148
+ 9850 51
+ 5 19150
= 19151 8
+ 9850 1
+ 1 9850
= 19153 19154
spec 15 8806 2351
spec 19155 51 19156
refl 19149
law 19158
subst 19152 19148 19141 19157 19159
+ 18815 1
+ 5 19153
= 19161 19162
spec 22 8806 17716
spec 19163 51 19164
subst 19140 19149 19142 19160 19165
subst 19140 19142 18813 19147 19166
s 18812
= 1 19139
+ 18812 0
s 19170
+ 18815 0
s 19172
= 19173 193
add0 18812
law 19175
refl 19171
law 19177
subst 19174 19170 18812 19176 19178
addS 18812 0
law 19180
subst 19140 19171 19168 19179 19181
refl 19138
law 19183
subst 19169 19138 19168 19182 19184
= 741 193
= 643 1
* 3419 1
* 17902 5
= 19189 1
+ 55 335
+ 244 18543
= 19192 1
+ 1 335
+ 5 18543
= 19195 8
spec 18715 1 18716
refl 19194
law 19198
subst 19196 335 8806 19197 19199
+ 1 18543
= 19192 19201
refl 19191
law 19203
subst 19202 55 1 11103 19204
subst 19193 19194 18812 19200 19205
* 17902 1
+ 55 10354
= 19207 19208
spec 8786 112 8787
spec 19209 1 19210
subst 19190 19191 18812 19206 19211
= 643 64
refl 385
law 19214
subst 19213 380 3419 18689 19215
subst 19187 19188 18812 19212 19216
refl 522
law 19218
subst 19186 385 18812 19217 19219
subst 19137 19168 19138 19185 19220
subst 19137 19138 18813 19167 19221
refl 524
law 19223
subst 19136 522 18813 19222 19224
subst 18811 19129 18814 19134 19225
subst 18811 18814 18743 19128 19226
refl 525
law 19228
subst 18810 524 18743 19227 19229
subst 18346 18744 18356 18809 19230
subst 18346 18356 529 18739 19231
gen 19232
gen 19233
gen 19234
gen 19235
mp 534 18342 19236
intro 19237
imp 501 17169
all 19239
imp 19240 89
all 19241
imp 19242 89
imp 204 19243
all 19244
spec 19244 1 2351
spec 92 1 2351
mp 92 19246 19247
intro 19248
imp 384 17169
all 19250
imp 19251 89
all 19252
imp 19253 89
imp 234 19254
imp 19244 19255
all 19256
imp 1544 512
all 19258
imp 19259 89
all 19260
imp 19261 89
imp 97 19262
ind 19244
* 6 112
s 19265
* 19266 1
* 264 0
s 19268
= 19267 19269
imp 19270 89
all 19271
imp 19272 89
imp 1544 19273
all 19274
spec 19260 0 2351
spec 181 1 2351
imp 97 186
imp 262 19278
all 12151
spec 125 193 2351
spec 19280 0 19281
spec 19279 1 19282
mp 1544 19283 2351
mp 97 19284 5607
mp 180 19277 19285
intro 19286
dne 19287
intro 19288
gen 19289
mp 19275 19276 19290
intro 19291
intro 19292
mp 19263 19264 19293
spec 16432 5 16433
mp 102 19295 16435
mp 234 19296 2351
mp 204 2351 19297
* 15932 17
s 19299
= 17179 19300
imp 19301 89
all 19302
imp 19303 89
imp 6943 19304
all 19305
imp 19306 89
all 19307
imp 19308 89
* 462 5
= 19310 17358
imp 19311 89
all 19312
imp 19313 89
imp 19314 89
all 19315
* 592 5
= 19317 17369
imp 19318 89
all 19319
imp 19320 89
imp 19321 89
all 19322
imp 19323 89
imp 2581 19324
imp 6738 19325
imp 15930 19326
imp 15923 19327
imp 15502 15980
imp 326 19329
all 19330
* 760 5
s 17394
= 19332 19333
imp 19334 89
all 19335
imp 19336 89
imp 19337 89
all 19338
imp 19339 89
imp 234 19340
imp 5701 19341
imp 19331 19342
imp 15976 19343
all 19344
= 313 597
imp 19346 89
all 19347
imp 19348 89
= 59 765
imp 19350 89
all 19351
imp 19352 89
imp 445 19353
imp 326 19354
all 19355
* 793 5
* 15235 1
s 19358
= 19357 19359
imp 19360 89
all 19361
imp 19362 89
imp 19363 89
all 19364
imp 19365 89
imp 234 19366
imp 457 19367
imp 19356 19368
imp 19349 19369
all 19370
all 19371
spec 478 112 2351
spec 19372 17 19373
spec 19345 17 19374
spec 19328 5 19375
mp 441 19376 2351
mp 453 19377 2351
spec 92 17 2351
mp 6682 19378 19379
mp 815 19380 2351
= 7 638
imp 19382 89
all 19383
imp 19384 89
* 17499 17
s 19386
= 17527 19387
imp 19388 89
all 19389
imp 19390 89
imp 19385 19391
all 19392
imp 19393 89
all 19394
imp 19395 89
= 7 848
imp 19397 89
all 19398
imp 19399 89
* 16185 1
* 16216 17
s 19402
= 19401 19403
imp 19404 89
all 19405
imp 19406 89
imp 19400 19407
all 19408
imp 19409 89
all 19410
imp 19411 89
* 127 19387
+ 19413 17
* 17499 19414
s 19415
= 17527 19416
imp 19417 89
all 19418
imp 19419 89
imp 19385 19420
all 19421
* 17 17358
+ 19423 1
spec 19410 19424 2351
* 793 1
= 19426 5
imp 19427 89
all 19428
imp 19429 89
s 17600
* 17228 19431
* 112 19431
+ 19433 5
* 15932 19434
s 19435
= 1 19416
* 17499 1
s 19438
* 127 19439
+ 19440 1
* 17499 19441
s 19442
* 17501 19439
= 19443 19444
* 16216 1
s 19446
* 5 19447
+ 19448 1
* 16216 19449
s 19450
* 16216 5
s 19452
* 19453 19447
= 19451 19454
all 19455
spec 489 15932 2351
spec 19456 112 19457
spec 19445 5 19458
refl 19436
law 19460
subst 19437 19436 19432 19459 19461
imp 5899 89
* 17501 19387
= 17527 19464
imp 19465 89
all 19466
imp 19467 89
* 16216 446
s 19469
= 19426 19470
imp 19471 89
all 19472
imp 19473 89
* 19470 5
= 19426 19475
imp 19476 89
all 19477
imp 19478 89
imp 19474 19479
= 17451 17
imp 19481 89
all 19482
imp 19483 89
= 17451 69
imp 19485 89
all 19486
imp 19487 89
imp 19484 19488
all 19489
* 193 590
s 19491
spec 346 19492 2351
spec 19490 17228 19493
spec 19480 19431 19494
= 7 446
imp 19496 89
all 19497
imp 19498 89
= 19401 19470
imp 19500 89
all 19501
imp 19502 89
imp 3319 19503
spec 19504 1 2351
spec 210 1 2351
spec 209 127 19506
spec 349 1 2351
spec 348 127 19508
mp 19385 19509 2351
mp 4914 19507 19510
mp 19463 19511 2351
mp 19499 19505 19512
mp 17531 19495 19513
mp 19468 2351 19514
intro 19515
* 16216 112
s 19517
* 19470 19518
= 19401 19519
imp 19520 89
all 19521
imp 19522 89
subst 4463 1 127 2351 4734
* 848 765
s 19525
* 19526 1
= 19527 5
imp 19528 89
all 19529
imp 19530 89
* 19431 17228
= 1 19464
* 17501 1
* 1 17501
= 19534 19535
spec 66 17228 2351
spec 19536 19431 19537
refl 19432
law 19539
subst 19533 19432 19532 19538 19540
* 15205 1
= 19542 19387
imp 19543 89
all 19544
imp 19545 89
= 19527 19518
imp 19547 89
all 19548
imp 19549 89
* 19518 5
= 19527 19551
imp 19552 89
all 19553
imp 19554 89
imp 19550 19555
* 1022 798
s 19557
* 19558 1
= 19559 17
imp 19560 89
all 19561
imp 19562 89
= 19559 69
imp 19564 89
all 19565
imp 19566 89
imp 19563 19567
all 19568
spec 346 15176 2351
spec 19569 19431 19570
spec 19556 17228 19571
* 15176 17
= 19573 19431
spec 19544 17 2351
mp 19574 19575 2351
intro 19576
mp 19546 19572 19577
subst 19531 19532 19432 19541 19578
subst 19523 127 1 19524 19579
mp 19468 2351 19580
intro 19581
mp 19463 19516 19582
intro 19583
dne 19584
subst 19430 19432 19436 19462 19585
intro 19586
gen 19587
mp 19422 19425 19588
intro 19589
mp 19412 2351 19590
intro 19591
gen 19592
mp 19313 2351 19593
intro 19594
dne 19595
mp 19396 2351 19596
intro 19597
gen 19598
mp 19316 19381 19599
intro 19600
dne 19601
mp 19309 2351 19602
intro 19603
gen 19604
mp 19242 19298 19605
intro 19606
dne 19607
intro 19608
intro 19609
gen 19610
mp 19257 19294 19611
mp 19245 19249 19612
intro 19613
intro 19614
gen 19615
gen 19616
mp 521 19238 19617
intro 19618
s 148
* 17 19620
+ 19621 5
* 112 19622
s 19623
= 19624 1
* 17 17
* 5 19626
* 1 19627
+ 10649 10551
+ 19628 19629
+ 51 19630
s 430
* 19632 19620
= 1 19633
= 19633 1
+ 51 10551
+ 51 10649
* 19636 19637
+ 51 10614
+ 51 9839
* 19639 19640
= 19641 1
+ 19628 10551
+ 19637 19643
* 5 18349
+ 19645 10614
+ 19640 19646
= 19647 1
+ 10649 19643
+ 51 19649
+ 9839 19646
+ 51 19651
= 19652 313
+ 19645 1
+ 9839 19654
+ 9839 1
+ 19645 19656
= 19655 19657
+ 9886 8
+ 9886 1
+ 5 19660
= 19659 19661
all 19662
spec 34 10649 2351
spec 19663 19628 19664
spec 19658 10551 19665
refl 19650
law 19667
subst 19653 19649 19630 19666 19668
+ 19640 1
+ 51 19656
= 19670 19671
spec 8366 10649 8367
spec 19672 19643 19673
subst 19648 19650 19631 19669 19674
* 51 19637
* 10551 19637
+ 19676 19677
* 51 19640
* 10614 19640
+ 19679 19680
= 19681 1
+ 19637 19677
+ 19640 19680
= 19684 19670
= 19680 1
+ 10551 19628
+ 10614 1
+ 1 10614
= 19688 19689
spec 15 10551 2351
spec 19690 19628 19691
* 10551 10649
+ 18639 19693
* 10614 51
* 10614 9839
+ 19695 19696
= 19697 1
+ 10551 19693
+ 10614 19696
= 19700 19688
= 19696 1
* 1 19626
* 5 19703
* 5 18348
* 17 19705
= 19706 1
* 64 19626
spec 10604 19626 10605
* 59 19626
* 69 18348
* 1 18348
= 19711 19712
refl 19710
law 19714
subst 19713 59 64 10652 19715
= 1 19711
spec 84 19626 10657
subst 19717 19710 19704 19718 19715
subst 19707 19710 19708 19716 19719
subst 19707 19708 19628 19709 19720
* 17 10649
* 5 19722
* 112 9839
* 17 19724
= 19725 70
= 19724 1
* 10649 17
* 9839 1
* 5 335
= 19729 19730
spec 85 17 10410
spec 19731 17 19732
* 70 17
* 148 112
= 19735 8806
spec 12265 1 12266
refl 19734
law 19738
subst 19736 70 10649 19737 19739
= 1 19735
spec 18579 1 18580
spec 10378 17 19742
subst 19741 19734 19722 19743 19739
subst 19727 19734 19728 19740 19744
subst 19727 19728 19703 19733 19745
refl 19723
law 19747
subst 19726 19722 19703 19746 19748
spec 12274 10649 12275
subst 19702 19723 19704 19749 19750
subst 19702 19704 19628 19721 19751
refl 19699
law 19753
subst 19701 19693 19628 19752 19754
+ 1 19696
= 19697 19756
spec 53 10551 2351
refl 19694
law 19759
subst 19757 18639 10551 19758 19760
subst 19698 19699 19687 19755 19761
* 10614 313
+ 19695 10617
= 19763 19764
* 18368 8
* 18368 5
+ 19767 18573
= 19766 19768
all 19769
spec 74 10551 2351
spec 19770 51 19771
spec 19765 10649 19772
subst 19686 19694 19687 19762 19773
subst 19686 19687 19643 19692 19774
refl 19683
law 19776
subst 19685 19677 19643 19775 19777
+ 1 19680
= 19681 19779
= 19679 1
* 51 51
* 51 10649
+ 19782 19783
* 51 9839
+ 19782 19785
= 19786 1
+ 51 19783
+ 51 19785
= 19789 313
spec 56 10649 2351
refl 19788
law 19792
subst 19790 19783 10649 19791 19793
+ 1 19785
= 19786 19795
spec 56 51 2351
refl 19784
law 19798
subst 19796 19782 51 19797 19799
subst 19787 19788 19637 19794 19800
* 51 313
+ 19782 55
= 19802 19803
spec 10532 51 10533
spec 19804 10649 19805
subst 19781 19784 19637 19801 19806
refl 19678
law 19808
subst 19780 19676 19637 19807 19809
subst 19682 19683 19644 19778 19810
* 19639 1
+ 55 10617
= 19812 19813
spec 8786 10551 8787
spec 19814 19637 19815
subst 19642 19678 19644 19811 19816
subst 19642 19644 19631 19675 19817
* 19636 480
* 19639 19620
= 19820 19812
= 19620 1
+ 10649 51
+ 1 9839
= 19656 19824
spec 15 10649 2351
spec 19825 51 19826
s 10649
+ 9839 51
= 1 19829
= 19829 1
+ 10649 0
s 19832
+ 9839 0
s 19834
= 19835 193
add0 10649
law 19837
refl 19833
law 19839
subst 19836 19832 10649 19838 19840
addS 10649 0
law 19842
subst 19831 19833 19828 19841 19843
refl 19823
law 19845
subst 19830 19823 19828 19844 19846
= 19620 193
refl 480
law 19849
subst 19848 70 10649 19737 19850
subst 19822 19828 19823 19847 19851
subst 19822 19823 19637 19827 19852
refl 19819
law 19854
subst 19821 480 19637 19853 19855
* 1 19620
= 19633 19857
= 19632 1
+ 10551 51
spec 19690 51 19691
s 10551
+ 10614 51
= 1 19863
= 19863 1
+ 10551 0
s 19866
+ 10614 0
s 19868
= 19869 193
add0 10551
law 19871
refl 19867
law 19873
subst 19870 19866 10551 19872 19874
addS 10551 0
law 19876
subst 19865 19867 19862 19875 19877
refl 19860
law 19879
subst 19864 19860 19862 19878 19880
= 19632 193
refl 485
law 19883
subst 19882 69 10551 12267 19884
subst 19859 19862 19860 19881 19885
subst 19859 19860 19636 19861 19886
refl 486
law 19888
subst 19858 485 19636 19887 19889
subst 19635 19819 19638 19856 19890
subst 19635 19638 19631 19818 19891
subst 19634 486 19631 19892 19889
+ 19630 51
+ 9839 10614
+ 19645 19895
+ 19896 51
= 19897 1
+ 51 19629
+ 19628 19899
+ 19645 313
+ 51 19654
= 19901 19902
* 17 18371
+ 19904 8
+ 19904 1
+ 5 19906
= 19905 19907
all 19908
spec 34 19628 2351
spec 19909 51 19910
spec 19903 19629 19911
+ 19629 51
+ 19628 19913
+ 19895 51
+ 19645 19915
= 19916 19654
= 19915 1
+ 10649 19636
+ 9839 313
= 19920 19671
spec 19663 51 19664
spec 19921 10551 19922
+ 10649 19860
+ 9839 19863
= 19925 19656
refl 19924
law 19927
subst 19926 19860 19636 19861 19928
+ 19895 1
+ 9839 19688
= 19930 19931
+ 9886 5
+ 19933 1
= 19934 19659
all 19935
spec 23 10649 2351
spec 19936 10551 19937
spec 19932 51 19938
subst 19918 19924 19919 19929 19939
subst 19918 19919 19899 19923 19940
refl 19914
law 19942
subst 19917 19913 19899 19941 19943
+ 19896 1
+ 19645 19930
= 19945 19946
+ 19904 5
+ 19948 1
= 19949 19905
all 19950
spec 23 19628 2351
spec 19951 19629 19952
spec 19947 51 19953
subst 19898 19914 19900 19944 19954
subst 19898 19900 19631 19912 19955
s 19630
= 1 19897
+ 19630 0
s 19959
+ 19896 0
s 19961
= 19962 193
add0 19630
law 19964
refl 19960
law 19966
subst 19963 19959 19630 19965 19967
addS 19630 0
law 19969
subst 19898 19960 19957 19968 19970
refl 19894
law 19972
subst 19958 19894 19957 19971 19973
= 19624 193
= 19623 1
* 1 10551
+ 19977 5
+ 1 19978
* 17 19979
* 5 10614
+ 19981 17
+ 5 19982
* 112 19983
= 19984 1
* 17 19978
+ 70 19986
* 112 19982
+ 148 19988
= 19989 1
+ 10649 19986
+ 9839 19988
= 19992 19656
= 19988 1
* 17 19977
+ 19995 69
* 112 19981
+ 19997 430
= 19998 1
+ 19628 69
+ 19645 430
= 20001 19654
refl 20000
law 20003
subst 20002 69 10551 12267 20004
+ 1 430
= 19998 20006
= 19997 1
* 17 10551
* 1 20009
* 5 19010
= 20011 59
= 19010 1
* 10551 17
spec 12274 17 12275
* 69 17
= 19016 8806
refl 20016
law 20018
subst 20017 69 10551 12267 20019
= 1 19016
* 430 1
* 112 70
= 20022 20023
spec 18579 5 18580
spec 20024 17 20025
subst 20021 20016 20009 20026 20019
subst 20013 20016 20014 20020 20027
subst 20013 20014 19627 20015 20028
refl 20010
law 20030
subst 20012 20009 19627 20029 20031
* 10649 10551
spec 19731 10551 19732
* 70 10551
* 148 10614
= 20036 18347
refl 20035
law 20038
subst 20037 70 10649 19737 20039
= 1 20036
spec 10378 10551 19742
subst 20041 20035 19995 20042 20039
subst 20008 20035 20033 20040 20043
subst 20008 20033 20010 20034 20044
subst 20008 20010 19628 20032 20045
refl 19996
law 20047
subst 20007 19995 19628 20046 20048
subst 19999 20000 19643 20005 20049
+ 19981 1
* 112 20051
+ 19997 335
= 20052 20053
spec 18546 19977 18547
spec 20054 5 20055
subst 19994 19996 19643 20050 20056
refl 19991
law 20058
subst 19993 19986 19643 20057 20059
+ 1 19988
= 19989 20061
refl 19987
law 20063
subst 20062 70 10649 19737 20064
subst 19990 19991 19649 20060 20065
spec 18546 1 18547
spec 11084 19978 20067
subst 19985 19987 19649 20066 20068
subst 19985 19649 19630 19666 20069
= 19623 335
= 19622 1
+ 19978 1
+ 19982 5
= 20074 1
+ 19977 13
+ 19981 8
+ 5 20051
= 20077 20078
* 17 18368
+ 20080 8
+ 20080 1
+ 5 20082
= 20081 20083
all 20084
spec 34 19977 2351
spec 20085 1 20086
spec 20079 5 20087
+ 19977 8
+ 19981 18
= 20090 20051
refl 20089
law 20092
subst 20091 8 13 17954 20093
+ 19982 1
+ 19981 25
= 20095 20096
+ 20080 5
+ 20098 1
= 20099 20081
all 20100
spec 23 19977 2351
spec 20101 5 20102
spec 20097 1 20103
subst 20075 20089 20076 20094 20104
subst 20075 20076 19979 20088 20105
= 19622 13
= 19621 1
* 5 19637
* 17 19640
= 20110 1
+ 5 19977
spec 17142 19977 17143
* 5 10649
+ 7379 20114
* 17 9839
+ 17769 20116
= 20117 1
+ 5 20114
+ 17 20116
= 20120 25
= 20116 1
* 64 17
spec 10604 17 10605
* 59 17
* 69 112
= 20126 8806
refl 20125
law 20128
subst 20127 59 64 10652 20129
= 1 20126
spec 84 17 10657
subst 20131 20125 20114 20132 20129
subst 20122 20125 20123 20130 20133
subst 20122 20123 19977 20124 20134
refl 20119
law 20136
subst 20121 20114 19977 20135 20137
+ 1 20116
= 20117 20139
refl 20115
law 20141
subst 20140 7379 5 17787 20142
subst 20118 20119 20112 20138 20143
spec 17794 10649 17795
subst 20111 20115 20112 20144 20145
subst 20111 20112 19978 20113 20146
= 19621 70
refl 481
law 20149
subst 20148 480 19637 19853 20150
subst 20108 20109 19978 20147 20151
refl 482
law 20153
subst 20107 481 19978 20152 20154
subst 20072 20073 19979 20106 20155
refl 483
law 20157
subst 20071 482 19979 20156 20158
subst 19976 19980 19630 20070 20159
refl 484
law 20161
subst 19975 483 19630 20160 20162
subst 19625 19957 19894 19974 20163
subst 19625 19894 19631 19956 20164
subst 19625 19631 486 19893 20165
gen 20166
gen 20167
gen 20168
mp 490 19619 20169
intro 20170
* 14566 5
* 15176 1
s 20173
= 20172 20174
imp 20175 89
all 20176
imp 20177 89
imp 20178 89
all 20179
imp 20180 89
= 58 446
imp 20182 89
all 20183
spec 15929 193 2351
spec 317 1 2351
mp 317 20185 20186
imp 710 186
imp 15793 20188
spec 19280 17 19281
spec 20189 112 20190
+ 193 5
= 20192 17
spec 499 5 2351
+ 6 17
= 20195 1
+ 51 13
+ 168 5
= 1 20198
= 20198 1
+ 3417 5
= 20201 1
+ 51 18
= 20203 313
refl 8364
law 20205
subst 20204 8 13 17954 20206
+ 3417 1
+ 51 25
= 20208 20209
spec 8366 5 8367
spec 20210 1 20211
subst 20202 8364 20197 20207 20212
= 20198 13
= 168 1
+ 5 51
spec 17142 51 17143
= 1 3441
= 3441 1
s 7118
= 3450 193
refl 20220
law 20222
subst 20221 7118 5 7374 20223
addS 5 0
law 20225
subst 20219 20220 6 20224 20226
refl 20216
law 20228
subst 20218 20216 6 20227 20229
subst 20215 20216 8362 20217 20230
refl 7
law 20232
subst 20214 6 8362 20231 20233
subst 20200 8363 20197 20213 20234
subst 20199 7 20197 20235 20233
+ 313 5
spec 8366 1 8367
spec 8365 5 20238
= 20195 42
= 6 1
+ 1 51
spec 15 1 2351
spec 14 51 20243
= 1 20216
= 20216 1
+ 1 0
s 20247
= 20220 193
add0 1
law 20250
refl 20248
law 20252
subst 20249 20247 1 20251 20253
addS 1 0
law 20255
subst 20246 20248 193 20254 20256
refl 20242
law 20258
subst 20245 20242 193 20257 20259
subst 20241 20242 313 20244 20260
refl 20192
law 20262
subst 20240 193 313 20261 20263
subst 20196 20237 20197 20239 20264
subst 20196 20197 7 20236 20265
subst 20196 7 17 2351 20266
mp 20193 20194 20267
intro 20268
mp 501 20191 20269
mp 1311 20270 2351
mp 2581 20187 20271
* 16071 5
s 19542
= 20273 20274
imp 20275 89
all 20276
imp 20277 89
imp 20278 89
all 20279
imp 20280 89
* 14566 1
* 14565 14565
* 14565 20283
s 20284
= 20282 20285
imp 20286 89
all 20287
= 313 14565
imp 20289 89
all 20290
imp 20291 89
spec 428 458 2351
spec 13557 446 13558
mp 13547 20294 13560
mp 15976 20295 2351
mp 20292 20293 20296
* 638 765
s 20298
* 20299 5
s 19527
= 20300 20301
imp 20302 89
all 20303
imp 20304 89
imp 20305 89
all 20306
imp 20307 89
* 636 17
* 636 16070
* 20309 20310
+ 20311 5
* 16071 20312
= 20313 20274
imp 20314 89
all 20315
imp 20316 89
* 380 14565
* 13089 20318
+ 20319 1
spec 20306 20320 2351
* 14566 20320
* 15176 20319
s 20323
= 20322 20324
spec 20315 20319 2351
= 20313 1
* 14566 20319
+ 20328 20282
* 16071 20311
+ 20330 20273
= 20331 1
+ 20328 20285
* 16070 16070
* 16070 20334
s 20335
+ 20330 20336
= 20337 1
* 591 20319
s 20339
+ 20328 20340
* 15114 20311
s 20342
+ 20330 20343
= 20344 1
+ 14566 591
* 20346 20319
s 20347
+ 16071 15114
* 20349 20311
s 20350
* 1 20311
s 20352
= 20351 20353
= 1 15205
= 15205 1
+ 380 168
* 20357 590
s 20358
+ 636 380
* 20360 597
s 20361
= 20362 1
+ 14565 591
s 20364
= 1 20349
+ 16071 1
+ 16070 1
s 20368
= 20367 20369
spec 11 14565 2351
spec 20370 591 20371
refl 20346
law 20373
subst 20366 20346 20365 20372 20374
= 20362 193
* 20360 1
+ 646 385
= 20377 20378
+ 638 5
* 20380 1
+ 7516 59
= 20381 20382
all 20383
spec 80 380 2351
spec 20384 168 20385
spec 20379 590 20386
refl 20359
law 20388
subst 20376 20358 20364 20387 20389
subst 20363 20365 20346 20375 20390
s 8741
= 15205 20392
s 1628
= 1 20360
addS 380 17
law 20396
refl 20357
law 20398
subst 20395 20357 20394 20397 20399
= 638 193
+ 636 112
= 1 20402
refl 1628
law 20404
subst 20403 1628 127 2351 20405
refl 636
law 20407
subst 20401 127 1628 20406 20408
subst 17923 20394 20357 20400 20409
refl 15176
law 20411
subst 20393 636 20357 20410 20412
subst 20356 20359 20346 20391 20413
subst 20355 15176 20346 20414 20412
refl 20348
law 20416
subst 20354 20346 15176 20415 20417
+ 20328 20339
s 20419
+ 20330 20342
s 20421
= 20422 193
= 1 20350
* 20349 1
* 16071 1
* 15114 1
+ 20426 20427
= 20425 20428
+ 20299 5
* 20430 1
* 20299 1
+ 20432 59
= 20431 20433
all 20434
spec 80 14566 2351
spec 20435 591 20436
spec 20429 20319 20437
refl 20347
law 20439
subst 20424 20347 20419 20438 20440
refl 20420
law 20442
subst 20423 20419 20347 20441 20443
addS 20328 20339
law 20445
subst 20345 20420 20348 20444 20446
subst 20345 20348 20324 20418 20447
+ 20330 193
= 20337 20449
= 1 20342
= 20342 1
* 168 13089
* 590 20318
* 20453 20454
* 597 20310
* 1 20456
= 20457 20335
* 380 20309
= 1 20459
= 20459 1
* 380 278
* 636 14330
= 20463 646
refl 20462
law 20465
subst 20464 278 590 2351 20466
+ 19981 9839
+ 10551 20468
+ 5 20469
= 1 20463
= 20463 1
+ 5 10551
* 3419 20473
* 17902 18351
= 20475 1
+ 20473 20468
+ 18351 1
+ 17 19688
= 20478 20479
spec 17675 10551 17676
spec 20480 20468 20481
* 51 20473
* 112 20473
+ 20483 20484
* 51 18351
* 127 18351
+ 20486 20487
= 20488 1
+ 20473 20484
+ 18351 20487
= 20491 20478
= 20487 1
+ 9839 19981
+ 1 9886
= 19660 20495
spec 15 9839 2351
spec 20496 19981 20497
* 112 10551
+ 148 20499
* 127 10614
+ 146 20501
= 20502 1
+ 9839 20499
+ 9886 20501
= 20505 19660
= 20501 1
* 5 430
* 17 12818
= 20509 70
refl 20508
law 20511
subst 20510 430 10614 18717 20512
* 9839 17
* 9886 1
* 17 10354
= 20515 20516
spec 10379 112 10380
spec 20517 17 20518
* 148 17
* 146 112
= 20521 8806
refl 20520
law 20523
subst 20522 148 9839 19049 20524
= 1 20521
* 146 1
* 127 70
= 20527 20528
spec 10339 5 10340
spec 20529 17 20530
subst 20526 20520 20499 20531 20524
subst 20507 20520 20514 20525 20532
subst 20507 20514 20508 20519 20533
subst 20507 20508 19981 20513 20534
refl 20504
law 20536
subst 20506 20499 19981 20535 20537
+ 1 20501
= 20502 20539
refl 20500
law 20541
subst 20540 148 9839 19049 20542
subst 20503 20504 20494 20538 20543
* 127 25
+ 146 10354
= 20545 20546
* 446 8
+ 10335 10413
= 20548 20549
all 20550
spec 74 112 2351
spec 20551 5 20552
spec 20547 10551 20553
subst 20493 20500 20494 20544 20554
subst 20493 20494 20468 20498 20555
refl 20490
law 20557
subst 20492 20484 20468 20556 20558
+ 1 20487
= 20488 20560
= 20486 1
* 51 10551
+ 244 20563
+ 8708 19094
= 20565 1
+ 5 20563
+ 17 19094
= 20568 25
spec 56 10551 2351
refl 20567
law 20571
subst 20569 20563 10551 20570 20572
+ 1 19094
= 20565 20574
refl 20564
law 20576
subst 20575 244 5 10709 20577
subst 20566 20567 20473 20573 20578
spec 19114 10551 19115
subst 20562 20564 20473 20579 20580
refl 20485
law 20582
subst 20561 20483 20473 20581 20583
subst 20489 20490 20477 20559 20584
spec 19209 20473 19210
subst 20476 20485 20477 20585 20586
subst 20476 20477 20470 20482 20587
* 3419 278
* 17902 14330
= 20590 19207
= 14330 1
* 3417 5
* 3419 17
= 20594 1
+ 244 69
+ 8708 430
= 20597 1
+ 5 69
+ 17 430
= 20600 25
refl 20599
law 20602
subst 20601 69 10551 12267 20603
= 20597 20006
refl 20596
law 20606
subst 20605 244 5 10709 20607
subst 20598 20599 20473 20604 20608
= 19188 19191
spec 8786 17 8787
spec 20610 5 20611
subst 20595 20596 20473 20609 20612
= 14330 10649
refl 278
law 20615
subst 20614 168 3417 3464 20616
subst 20592 20593 20473 20613 20617
refl 20589
law 20619
subst 20591 278 20473 20618 20620
* 1 14330
= 20463 20622
subst 20623 380 3419 18689 20466
subst 20472 20589 20474 20621 20624
subst 20472 20474 20470 20588 20625
subst 20471 20462 20470 20626 20466
+ 5 9839
* 3417 20628
+ 17 9886
* 3419 20630
= 20631 1
+ 10551 19981
+ 20628 20633
+ 10614 20080
+ 20630 20635
= 20636 1
+ 9839 20633
+ 5 20638
+ 9886 20635
+ 17 20640
= 20641 25
= 20640 1
+ 10551 20494
+ 9886 20080
+ 10614 20645
= 20646 19688
refl 20644
law 20648
subst 20647 20494 20468 20498 20649
+ 9886 19688
+ 10614 19660
= 20651 20652
+ 9841 8
+ 9841 1
+ 5 20655
= 20654 20656
all 20657
spec 34 9839 2351
spec 20658 10551 20659
spec 20653 19981 20660
subst 20643 20644 20469 20650 20661
refl 20639
law 20663
subst 20642 20638 20469 20662 20664
+ 20630 1
+ 17 19660
= 20666 20667
spec 17675 9839 17676
spec 20668 20633 20669
subst 20637 20639 20470 20665 20670
* 51 20628
* 17 20628
+ 20672 20673
* 51 20630
* 112 20630
+ 20675 20676
= 20677 1
+ 20628 20673
+ 20630 20676
= 20680 20666
= 20676 1
+ 69 20116
* 112 9886
+ 430 20684
= 20685 1
+ 10551 20116
+ 10614 20684
= 20688 19688
= 20684 1
* 10551 112
spec 12274 112 12275
* 430 127
= 20693 10455
refl 20126
law 20695
subst 20694 69 10551 12267 20696
= 1 20693
spec 20024 112 20025
subst 20698 20126 20116 20699 20696
subst 20690 20126 20691 20697 20700
subst 20690 20691 19981 20692 20701
refl 20687
law 20703
subst 20689 20116 19981 20702 20704
+ 1 20684
= 20685 20706
refl 20683
law 20708
subst 20707 69 10551 12267 20709
subst 20686 20687 20633 20705 20710
* 112 25
+ 430 335
= 20712 20713
spec 18546 5 18547
spec 20714 9839 20715
subst 20682 20683 20633 20711 20716
refl 20679
law 20718
subst 20681 20673 20633 20717 20719
+ 1 20676
= 20677 20721
= 20675 1
+ 244 19785
* 51 9886
+ 8708 20725
= 20726 1
+ 5 19785
+ 17 20725
= 20729 25
spec 56 9839 2351
refl 20728
law 20732
subst 20730 19785 9839 20731 20733
+ 1 20725
= 20726 20735
refl 20724
law 20737
subst 20736 244 5 10709 20738
subst 20727 20728 20628 20734 20739
spec 19114 9839 19115
subst 20723 20724 20628 20740 20741
refl 20674
law 20743
subst 20722 20672 20628 20742 20744
subst 20678 20679 20634 20720 20745
spec 20610 20628 20611
subst 20632 20674 20634 20746 20747
subst 20632 20634 20470 20671 20748
* 3417 13089
* 3419 20309
= 20751 19188
= 20309 1
* 3419 5
* 17902 17
= 20755 1
+ 244 148
+ 8708 146
= 20758 1
+ 5 148
+ 17 146
= 20761 25
refl 20760
law 20763
subst 20762 148 9839 19049 20764
+ 1 146
= 20758 20766
refl 20757
law 20768
subst 20767 244 5 10709 20769
subst 20759 20760 20628 20765 20770
spec 19209 5 19210
subst 20756 20757 20628 20771 20772
= 20309 10649
refl 13089
law 20775
subst 20774 380 3419 18689 20776
subst 20753 20754 20628 20773 20777
refl 20750
law 20779
subst 20752 13089 20628 20778 20780
* 1 20309
= 20459 20782
refl 20453
law 20784
subst 20783 168 3417 3464 20785
subst 20461 20750 20629 20781 20786
subst 20461 20629 20470 20749 20787
subst 20461 20470 20462 20627 20788
subst 20461 20462 14565 20467 20789
subst 20460 20453 14565 20790 20785
* 16070 1
= 20792 20335
= 1 20456
= 20456 1
* 590 380
* 20796 14565
* 597 636
* 20798 16070
* 1 16070
= 20799 20800
spec 8742 380 8743
refl 20797
law 20803
subst 20801 20796 14565 20802 20804
= 1 20799
* 20798 1
* 597 646
= 20807 20808
spec 10823 380 10824
spec 20809 14565 20810
subst 20806 20797 20454 20811 20804
subst 20795 20797 20283 20805 20812
refl 20454
law 20814
subst 20794 20454 20283 20813 20815
refl 20284
law 20817
subst 20793 20283 20454 20816 20818
subst 20458 14565 20453 20791 20819
* 20309 1
* 15114 20821
* 20459 8740
= 20822 20823
* 15160 59
* 643 10934
= 20825 20826
all 20827
* 8681 59
* 952 70
= 20829 20830
all 20831
all 20832
spec 436 168 2351
spec 20833 590 20834
spec 20828 13089 20835
spec 20824 20318 20836
subst 20452 20455 20284 20820 20837
refl 20339
law 20839
subst 20451 20339 20284 20838 20840
refl 20333
law 20842
subst 20450 20284 20339 20841 20843
subst 20338 20341 20324 20448 20844
+ 20330 1
= 20331 20846
refl 20329
law 20848
subst 20847 20282 20285 2351 20849
subst 20332 20333 20324 20845 20850
+ 20311 1
* 16071 20852
+ 20330 20426
= 20853 20854
* 20299 8
+ 20300 20432
= 20856 20857
all 20858
spec 74 14566 2351
spec 20859 20319 20860
spec 20855 1 20861
subst 20327 20329 20324 20851 20862
mp 20325 20326 20863
intro 20864
mp 20317 20321 20865
intro 20866
mp 20308 2351 20867
intro 20868
gen 20869
mp 20288 20297 20870
intro 20871
dne 20872
mp 20281 2351 20873
intro 20874
gen 20875
mp 20184 20272 20876
intro 20877
dne 20878
mp 20181 2351 20879
intro 20880
gen 20881
mp 233 2351 20882
intro 20883
dne 20884
intro 20885
intro 20886
intro 20887
intro 20888
gen 20889
gen 20890
gen 20891
gen 20892
mp 479 20171 20893
intro 20894
* 12818 69
= 20896 1
* 112 83
* 112 69
* 127 20899
= 20900 1
* 112 10603
* 146 148
= 1 20903
spec 20529 70 20530
refl 432
law 20906
subst 20904 432 20902 20905 20907
= 20900 10354
= 20899 1
* 17 148
= 1 20911
= 20911 1
= 20911 70
refl 10603
law 20915
subst 20914 70 10649 19737 20916
subst 20913 20114 19977 20135 20917
subst 20912 10603 19977 20918 20916
* 17 64
= 20499 1
* 1 69
= 20508 59
refl 20922
law 20924
subst 20923 69 10551 12267 20925
* 10649 5
spec 19731 5 19732
* 70 5
= 20520 10649
refl 20929
law 20931
subst 20930 70 10649 19737 20932
= 1 20520
spec 10378 5 19742
subst 20934 20929 20920 20935 20932
subst 20921 20929 20927 20933 20936
subst 20921 20927 20922 20928 20937
subst 20921 20922 19977 20926 20938
= 20899 335
refl 83
law 20941
subst 20940 59 64 10652 20942
subst 20910 20920 19977 20939 20943
subst 20910 19977 10603 20919 20944
refl 20898
law 20946
subst 20909 83 10603 20945 20947
subst 20901 20902 432 20908 20948
spec 19025 59 19026
subst 20897 20898 432 20949 20950
gen 20951
gen 20952
gen 20953
gen 20954
mp 437 20895 20955
intro 20956
spec 419 1 2351
mp 326 20958 2351
* 17 19626
s 20960
= 979 20961
imp 20962 89
all 20963
imp 20964 89
s 59
* 6 20966
= 20967 423
spec 20963 20966 2351
s 64
* 193 20970
* 1 1
* 1 20972
s 20973
= 20971 20974
subst 6673 5 193 2351 6929
* 6 5
s 20977
* 14802 20978
= 20979 1
+ 20972 20973
+ 20972 20981
+ 20972 20982
+ 1 20983
+ 1 20984
+ 1 20985
+ 51 20986
+ 51 20987
* 193 193
* 193 20989
s 20990
* 6 6
* 6 20992
s 20993
= 1 20994
= 20994 1
+ 20987 51
+ 421 422
+ 421 20998
+ 421 20999
+ 5 21000
+ 5 21001
+ 5 21002
+ 51 21003
+ 21004 51
= 21005 1
+ 20986 51
+ 51 21007
+ 21003 51
+ 51 21009
= 21010 313
= 21009 1
+ 51 20985
+ 1 21013
spec 19144 20985 19146
+ 20985 51
+ 1 21016
+ 21002 51
+ 5 21018
= 21019 8
= 21018 1
+ 51 20984
+ 1 21022
spec 19144 20984 19146
+ 20984 51
+ 1 21025
+ 21001 51
+ 5 21027
= 21028 8
= 21027 1
+ 51 20983
+ 1 21031
spec 19144 20983 19146
+ 20983 51
+ 1 21034
+ 21000 51
+ 5 21036
= 21037 8
= 21036 1
+ 51 20982
+ 20972 21040
+ 421 313
+ 421 1
+ 51 21043
= 21042 21044
+ 19626 8
+ 19626 1
+ 5 21047
= 21046 21048
all 21049
spec 34 20972 2351
spec 21050 51 21051
spec 21045 20982 21052
+ 20982 51
+ 20972 21054
+ 20999 51
+ 421 21056
= 21057 21043
= 21056 1
+ 51 20981
+ 20972 21060
spec 21045 20981 21052
+ 20981 51
+ 20972 21063
+ 20998 51
+ 421 21065
= 21066 21043
= 21065 1
+ 51 20973
+ 20972 21069
spec 21045 20973 21052
+ 20973 51
+ 20972 21072
+ 422 51
+ 421 21074
= 21075 21043
+ 422 1
+ 1 422
= 21077 21078
spec 15 20973 2351
spec 21079 51 21080
refl 21073
law 21082
subst 21076 21072 21069 21081 21083
+ 20998 1
+ 421 21077
= 21085 21086
+ 19626 5
+ 21088 1
= 21089 21046
all 21090
spec 23 20972 2351
spec 21091 20973 21092
spec 21087 51 21093
subst 21068 21073 21070 21084 21094
subst 21068 21070 21060 21071 21095
refl 21064
law 21097
subst 21067 21063 21060 21096 21098
+ 20999 1
+ 421 21085
= 21100 21101
spec 21091 20981 21092
spec 21102 51 21103
subst 21059 21064 21061 21099 21104
subst 21059 21061 21040 21062 21105
refl 21055
law 21107
subst 21058 21054 21040 21106 21108
+ 21000 1
+ 421 21100
= 21110 21111
spec 21091 20982 21092
spec 21112 51 21113
subst 21039 21055 21041 21109 21114
subst 21039 21041 21031 21053 21115
refl 21035
law 21117
subst 21038 21034 21031 21116 21118
+ 21001 1
+ 5 21110
= 21120 21121
spec 22 20983 17716
spec 21122 51 21123
subst 21030 21035 21032 21119 21124
subst 21030 21032 21022 21033 21125
refl 21026
law 21127
subst 21029 21025 21022 21126 21128
+ 21002 1
+ 5 21120
= 21130 21131
spec 22 20984 17716
spec 21132 51 21133
subst 21021 21026 21023 21129 21134
subst 21021 21023 21013 21024 21135
refl 21017
law 21137
subst 21020 21016 21013 21136 21138
+ 21003 1
+ 5 21130
= 21140 21141
spec 22 20985 17716
spec 21142 51 21143
subst 21012 21017 21014 21139 21144
subst 21012 21014 20987 21015 21145
refl 21008
law 21147
subst 21011 21007 20987 21146 21148
+ 21004 1
+ 51 21140
= 21150 21151
spec 8366 20986 8367
spec 21152 51 21153
subst 21006 21008 20988 21149 21154
s 20987
= 1 21005
+ 20987 0
s 21158
+ 21004 0
s 21160
= 21161 193
add0 20987
law 21163
refl 21159
law 21165
subst 21162 21158 20987 21164 21166
addS 20987 0
law 21168
subst 21006 21159 21156 21167 21169
refl 20997
law 21171
subst 21157 20997 21156 21170 21172
= 20994 193
= 20993 1
+ 1 20972
+ 1 21176
+ 51 21177
* 313 21178
+ 5 421
+ 5 21180
+ 51 21181
* 8362 21182
= 21183 1
+ 1 20982
+ 21178 21185
+ 5 20999
+ 21182 21187
= 21188 1
+ 21177 21185
+ 51 21190
+ 21181 21187
+ 51 21192
= 21193 313
= 21192 1
+ 21176 21185
+ 1 21196
+ 21180 21187
+ 5 21198
= 21199 8
= 21198 1
+ 20972 21185
+ 1 21202
+ 421 21187
+ 5 21204
= 21205 8
+ 421 8
+ 5 21043
= 21207 21208
spec 21050 1 21051
spec 21209 20982 21210
refl 21203
law 21212
subst 21206 21202 20984 21211 21213
+ 21180 1
= 21215 21208
spec 22 20972 17716
spec 21216 21185 21217
subst 21201 21203 20985 21214 21218
refl 21197
law 21220
subst 21200 21196 20985 21219 21221
+ 21181 1
+ 5 21215
= 21223 21224
spec 22 21176 17716
spec 21225 21185 21226
subst 21195 21197 20986 21222 21227
refl 21191
law 21229
subst 21194 21190 20986 21228 21230
+ 21182 1
+ 51 21223
= 21232 21233
spec 8366 21177 8367
spec 21234 21185 21235
subst 21189 21191 20987 21231 21236
* 51 21178
* 1 21178
+ 21238 21239
* 51 21182
* 5 21182
+ 21241 21242
= 21243 1
+ 21178 21239
+ 21182 21242
= 21246 21232
= 21242 1
* 1 21177
+ 52 21249
* 5 21181
+ 7379 21251
= 21252 1
+ 1 21249
+ 5 21251
= 21255 8
= 21251 1
* 1 21176
+ 20972 21258
* 5 21180
+ 421 21260
= 21261 21043
* 5 8
+ 421 59
= 21263 21264
spec 73 1 17815
spec 21265 20972 21266
refl 21259
law 21268
subst 21262 21258 20981 21267 21269
spec 21265 21176 21266
subst 21257 21259 20982 21270 21271
refl 21254
law 21273
subst 21256 21249 20982 21272 21274
+ 1 21251
= 21252 21276
refl 21250
law 21278
subst 21277 52 1 7382 21279
subst 21253 21254 21185 21275 21280
spec 17829 21177 17830
subst 21248 21250 21185 21281 21282
refl 21245
law 21284
subst 21247 21239 21185 21283 21285
+ 1 21242
= 21243 21287
= 21241 1
* 51 21177
+ 19782 21290
* 51 21181
+ 19782 21292
= 21293 1
+ 51 21290
+ 51 21292
= 21296 313
= 21292 1
* 51 21176
+ 55 21299
* 51 21180
+ 244 21301
= 21302 1
+ 1 21299
+ 5 21301
= 21305 8
= 21301 1
* 51 20972
+ 55 21308
* 51 421
+ 244 21310
= 21311 1
+ 1 21308
+ 5 21310
= 21314 8
spec 56 20972 2351
refl 21313
law 21317
subst 21315 21308 20972 21316 21318
+ 1 21310
= 21311 21320
refl 21309
law 21322
subst 21321 55 1 11103 21323
subst 21312 21313 21176 21319 21324
spec 10532 1 10533
spec 10531 20972 21326
subst 21307 21309 21176 21325 21327
refl 21304
law 21329
subst 21306 21299 21176 21328 21330
+ 1 21301
= 21302 21332
refl 21300
law 21334
subst 21333 55 1 11103 21335
subst 21303 21304 21177 21331 21336
spec 10531 21176 21326
subst 21298 21300 21177 21337 21338
refl 21295
law 21340
subst 21297 21290 21177 21339 21341
+ 1 21292
= 21293 21343
refl 21291
law 21345
subst 21344 19782 51 19797 21346
subst 21294 21295 21178 21342 21347
spec 19804 21177 19805
subst 21289 21291 21178 21348 21349
refl 21240
law 21351
subst 21288 21238 21178 21350 21352
subst 21244 21245 21186 21286 21353
spec 8786 1 8787
spec 8785 21178 21355
subst 21184 21240 21186 21354 21356
subst 21184 21186 20987 21237 21357
* 313 20989
* 8362 20992
= 21360 8783
= 20992 1
* 313 313
* 8362 8362
= 21364 1
+ 313 21176
spec 8365 21176 20238
* 1 313
+ 19802 21368
* 51 8362
* 5 8362
+ 21370 21371
= 21372 1
+ 313 21368
+ 8362 21371
= 21375 8363
= 21371 1
+ 52 20972
+ 7379 421
+ 1 421
= 21379 21380
refl 21378
law 21382
subst 21381 52 1 7382 21383
spec 17829 1 17830
subst 21377 21378 21176 21384 21385
refl 21374
law 21387
subst 21376 21368 21176 21386 21388
+ 1 21371
= 21372 21390
= 21370 1
+ 19782 244
= 21393 1
+ 51 55
+ 51 244
= 21396 313
refl 21395
law 21398
subst 21397 55 1 11103 21399
+ 1 244
= 21393 21401
refl 19803
law 21403
subst 21402 19782 51 19797 21404
subst 21394 21395 313 21400 21405
spec 19804 1 19805
subst 21392 19803 313 21406 21407
refl 21369
law 21409
subst 21391 19802 313 21408 21410
subst 21373 21374 21366 21389 21411
spec 8785 313 21355
subst 21365 21369 21366 21412 21413
subst 21365 21366 21178 21367 21414
* 313 193
* 8362 6
= 21417 8783
refl 21416
law 21419
subst 21418 193 313 20261 21420
* 1 6
= 20992 21422
refl 20989
law 21424
subst 21423 193 313 20261 21425
subst 21362 21416 21363 21421 21426
subst 21362 21363 21178 21415 21427
refl 21359
law 21429
subst 21361 20989 21178 21428 21430
* 1 20992
= 20993 21432
refl 20990
law 21434
subst 21433 193 313 20261 21435
subst 21175 21359 21179 21431 21436
subst 21175 21179 20987 21358 21437
refl 20991
law 21439
subst 21174 20990 20987 21438 21440
subst 20996 21156 20997 21173 21441
subst 20996 20997 20988 21155 21442
subst 20995 20991 20988 21443 21440
+ 51 313
+ 51 21176
* 21445 21446
+ 51 8362
+ 51 21180
* 21448 21449
= 21450 1
+ 1 21185
+ 51 21452
+ 21446 21453
+ 5 21187
+ 51 21455
+ 21449 21456
= 21457 1
+ 21176 21453
+ 51 21459
+ 21180 21456
+ 51 21461
= 21462 313
= 21461 1
+ 20972 21453
+ 1 21465
+ 421 21456
+ 5 21467
= 21468 8
= 21467 1
+ 20972 21452
+ 51 21471
+ 421 21455
+ 51 21473
= 21474 313
= 21473 1
spec 21209 21185 21210
subst 21476 21203 20985 21214 21477
refl 21472
law 21479
subst 21475 21471 20985 21478 21480
spec 21045 21452 21052
subst 21470 21472 21013 21481 21482
refl 21466
law 21484
subst 21469 21465 21013 21483 21485
spec 21216 21453 21217
subst 21464 21466 21014 21486 21487
subst 21464 21014 20987 21015 21488
refl 21460
law 21490
subst 21463 21459 20987 21489 21491
+ 21449 1
+ 51 21215
= 21493 21494
spec 8366 21176 8367
spec 21495 21453 21496
subst 21458 21460 20988 21492 21497
* 51 21446
* 313 21446
+ 21499 21500
* 51 21449
* 8362 21449
+ 21502 21503
= 21504 1
+ 21446 21500
+ 21449 21503
= 21507 21493
= 21503 1
+ 1 20981
+ 21446 21510
+ 5 20998
+ 21449 21512
= 21513 1
+ 21176 21510
+ 51 21515
+ 21180 21512
+ 51 21517
= 21518 313
= 21517 1
+ 20972 21510
+ 1 21521
+ 421 21512
+ 5 21523
= 21524 8
spec 21209 20981 21210
refl 21522
law 21527
subst 21525 21521 21185 21526 21528
spec 21216 21510 21217
subst 21520 21522 21452 21529 21530
refl 21516
law 21532
subst 21519 21515 21452 21531 21533
spec 21495 21510 21496
subst 21514 21516 21453 21534 21535
* 1 21446
+ 21499 21537
* 5 21449
+ 21502 21539
= 21540 1
+ 21446 21537
+ 21449 21539
= 21543 21493
= 21539 1
+ 52 21258
+ 7379 21260
= 21547 1
+ 1 21258
+ 5 21260
= 21550 8
refl 21549
law 21552
subst 21551 21258 20981 21267 21553
+ 1 21260
= 21547 21555
refl 21546
law 21557
subst 21556 52 1 7382 21558
subst 21548 21549 21510 21554 21559
spec 17829 21176 17830
subst 21545 21546 21510 21560 21561
refl 21542
law 21563
subst 21544 21537 21510 21562 21564
+ 1 21539
= 21540 21566
= 21502 1
+ 19782 21299
+ 19782 21301
= 21570 1
+ 51 21299
+ 51 21301
= 21573 313
refl 21572
law 21575
subst 21574 21299 21176 21328 21576
= 21570 21332
refl 21569
law 21579
subst 21578 19782 51 19797 21580
subst 21571 21572 21446 21577 21581
spec 19804 21176 19805
subst 21568 21569 21446 21582 21583
refl 21538
law 21585
subst 21567 21499 21446 21584 21586
subst 21541 21542 21511 21565 21587
spec 8785 21446 21355
subst 21509 21538 21511 21588 21589
subst 21509 21511 21453 21536 21590
refl 21506
law 21592
subst 21508 21500 21453 21591 21593
+ 1 21503
= 21504 21595
refl 21501
law 21597
subst 21596 21499 21446 21584 21598
subst 21505 21506 21454 21594 21599
* 21448 1
+ 55 8783
= 21601 21602
spec 8786 313 8787
spec 21603 21446 21604
subst 21451 21501 21454 21600 21605
subst 21451 21454 20988 21498 21606
* 193 1
s 21608
* 21445 21609
* 21448 20978
= 21611 21601
= 20978 1
+ 21176 51
+ 21180 51
= 21615 1
+ 51 20972
+ 1 21617
spec 19144 20972 19146
+ 20972 51
+ 1 21620
+ 421 51
+ 5 21622
= 21623 8
= 21043 21380
spec 15 20972 2351
spec 21625 51 21626
refl 21621
law 21628
subst 21624 21620 21617 21627 21629
spec 21216 51 21217
subst 21616 21621 21618 21630 21631
subst 21616 21618 21446 21619 21632
s 21176
= 1 21615
+ 21176 0
s 21636
+ 21180 0
s 21638
= 21639 193
add0 21176
law 21641
refl 21637
law 21643
subst 21640 21636 21176 21642 21644
addS 21176 0
law 21646
subst 21616 21637 21634 21645 21647
refl 21614
law 21649
subst 21635 21614 21634 21648 21650
= 20978 193
= 20977 1
* 313 1
* 8362 5
= 21655 1
+ 55 20972
+ 244 421
= 21658 21380
refl 21657
law 21660
subst 21659 55 1 11103 21661
spec 8785 1 21355
subst 21656 21657 21176 21662 21663
= 20977 64
refl 21608
law 21666
subst 21665 193 313 20261 21667
subst 21653 21654 21176 21664 21668
refl 21609
law 21670
subst 21652 21608 21176 21669 21671
subst 21613 21634 21614 21651 21672
subst 21613 21614 21446 21633 21673
refl 21610
law 21675
subst 21612 21609 21446 21674 21676
* 1 20978
= 20979 21678
s 193
= 14802 1
+ 313 51
+ 8362 51
= 21683 1
+ 51 20242
+ 51 20216
= 21686 313
refl 21685
law 21688
subst 21687 20242 313 20244 21689
spec 8365 51 20238
subst 21684 21685 21445 21690 21691
s 313
= 1 21683
+ 313 0
s 21695
+ 8362 0
s 21697
= 21698 193
add0 313
law 21700
refl 21696
law 21702
subst 21699 21695 313 21701 21703
addS 313 0
law 21705
subst 21684 21696 21693 21704 21706
refl 21682
law 21708
subst 21694 21682 21693 21707 21709
= 14802 193
refl 21680
law 21712
subst 21711 193 313 20261 21713
subst 21681 21693 21682 21710 21714
subst 21681 21682 21445 21692 21715
* 21680 21609
refl 21717
law 21718
subst 21679 21680 21445 21716 21719
subst 20980 21610 21447 21677 21720
subst 20980 21447 20988 21607 21721
subst 20980 20988 20991 21444 21722
subst 20975 193 5 20976 21723
mp 20968 20969 21724
intro 21725
mp 20965 2351 21726
intro 21727
gen 21728
mp 196 20959 21729
intro 21730
dne 21731
intro 21732
gen 21733
mp 429 20957 21734
intro 21735
spec 12183 1 12184
mp 326 21737 2351
mp 5601 21738 5643
intro 21739
mp 192 5655 21740
intro 21741
gen 21742
mp 420 21736 21743
intro 21744
imp 407 89
all 21746
= 16453 17
imp 21748 89
all 21749
imp 21750 89
imp 21751 89
imp 691 21752
imp 21753 89
imp 21754 89
all 21755
imp 21756 89
* 193 5
spec 397 21758 2351
spec 21757 17 21759
imp 699 89
all 21761
imp 21762 89
spec 21761 1 2351
imp 16460 699
* 459 1
+ 21766 5
= 21767 590
imp 21768 89
all 21769
imp 21770 89
imp 21771 89
imp 14295 21772
imp 21773 89
imp 21774 14304
all 21775
= 400 597
imp 21777 89
all 21778
imp 21779 89
imp 21780 89
imp 268 21781
imp 21782 89
= 597 270
imp 21784 89
all 21785
imp 21786 89
imp 21787 89
imp 268 21788
imp 21789 89
imp 21783 21790
all 21791
all 21792
spec 411 112 2351
spec 21793 17 21794
spec 21776 5 21795
spec 21765 1 21796
mp 407 21797 2351
mp 277 21764 21798
intro 21799
mp 21763 2351 21800
intro 21801
gen 21802
mp 21747 21760 21803
intro 21804
dne 21805
gen 21806
gen 21807
gen 21808
mp 418 21745 21809
intro 21810
mp 406 2351 16599
intro 21812
dne 21813
mp 268 2351 21814
mp 404 2351 2351
intro 21816
intro 21817
mp 406 2351 21818
intro 21819
dne 21820
spec 542 1 2351
= 1 16612
subst 21823 400 127 2351 16620
subst 13052 400 270 16621 21824
mp 271 21822 21825
intro 21826
mp 544 2351 21827
intro 21828
gen 21829
mp 403 21821 21830
intro 21831
dne 21832
mp 274 21815 21833
intro 21834
intro 21835
gen 21836
gen 21837
gen 21838
gen 21839
mp 412 21811 21840
intro 21841
= 386 168
imp 21843 89
all 21844
imp 21845 89
imp 21846 89
imp 384 21847
imp 21848 89
imp 21849 89
all 21850
imp 21851 89
imp 396 21852
all 21853
= 7 168
imp 21855 89
all 21856
imp 21857 89
+ 979 5
= 21859 0
imp 21860 89
all 21861
imp 21862 89
imp 21863 89
imp 21858 21864
imp 21865 89
imp 21866 89
all 21867
imp 21868 89
ind 396
+ 58 0
= 21871 0
imp 21872 89
all 21873
imp 21874 89
imp 21875 89
imp 317 21876
imp 21877 89
spec 21867 0 2351
mp 317 2351 20186
* 193 0
+ 21881 0
= 21882 0
spec 21873 0 2351
* 6 0
+ 21885 0
= 21886 1
mul0 193
law 21888
add0 21881
law 21890
subst 21887 21881 0 21889 21891
mp 21883 21884 21892
intro 21893
mp 21875 21880 21894
intro 21895
mp 21878 21879 21896
intro 21897
mp 21869 21870 21898
+ 646 5
= 21900 380
imp 21901 89
all 21902
imp 21903 89
imp 21904 89
imp 6943 21905
imp 21906 89
imp 21907 89
all 21908
imp 21909 89
mp 390 2351 2351
intro 21911
intro 21912
mp 392 2351 21913
intro 21914
dne 21915
+ 7516 5
= 21917 636
imp 21918 89
all 21919
imp 21920 89
imp 21921 89
imp 19385 21922
imp 21923 89
imp 21924 89
all 21925
imp 21926 89
= 6 380
imp 21928 89
= 6159 636
imp 21930 89
all 21931
imp 21932 89
+ 646 168
= 21934 380
imp 21935 89
all 21936
imp 21937 89
imp 21938 89
imp 21933 21939
imp 21940 89
spec 21925 6 2351
imp 20215 89
imp 21943 6219
imp 12149 21944
spec 210 6 2351
spec 21945 380 21946
mp 15810 21947 2351
mp 21929 21948 2351
mp 21933 2351 21949
+ 385 6
= 21951 168
spec 21936 1 2351
+ 643 168
= 21954 1
s 386
s 16642
= 21957 193
refl 21956
law 21959
subst 21958 386 17 2351 21960
addS 385 5
law 21962
subst 21955 21956 168 21961 21963
mp 21952 21953 21964
intro 21965
mp 21938 21950 21966
intro 21967
mp 21941 21942 21968
intro 21969
mp 21927 2351 21970
intro 21971
+ 646 0
= 21973 380
imp 21974 89
all 21975
imp 21976 89
imp 21977 89
imp 13551 21978
imp 21979 89
spec 21925 0 2351
spec 317 112 2351
mp 13551 2351 21982
* 380 193
+ 21984 0
= 21985 168
spec 21975 193 2351
+ 17045 0
= 21988 1
+ 385 380
= 16890 1
+ 64 1
+ 64 168
= 21992 21993
= 1 636
= 1 168
refl 6
law 21997
subst 21996 6 380 2351 21998
refl 380
law 22000
subst 21995 380 6 21999 22001
+ 58 6
refl 22003
law 22004
subst 21994 6 380 22002 22005
subst 21991 21951 168 21964 22006
mulS 380 1
law 22008
add0 21984
law 22010
subst 21989 21984 21990 22009 22011
subst 21989 21990 168 22007 22012
mp 21986 21987 22013
intro 22014
mp 21977 21983 22015
intro 22016
mp 21980 21981 22017
intro 22018
mp 21927 2351 22019
intro 22020
mp 21929 21972 22021
intro 22022
dne 22023
mp 21927 2351 22024
intro 22025
gen 22026
mp 389 21916 22027
intro 22028
dne 22029
intro 22030
mp 392 2351 16781
intro 22032
dne 22033
mp 384 22031 22034
mp 21910 2351 22035
intro 22036
gen 22037
mp 395 2351 22038
intro 22039
dne 22040
intro 22041
gen 22042
mp 21854 21899 22043
gen 22044
mp 398 21842 22045
intro 22046
imp 6224 365
imp 326 22048
all 22049
imp 22050 369
imp 22051 89
imp 22052 89
imp 326 22053
imp 22054 89
imp 22055 89
all 22056
imp 22057 89
imp 377 22058
all 22059
imp 5574 365
imp 326 22061
all 22062
imp 22063 200
imp 22064 89
imp 22065 89
imp 326 22066
imp 22067 89
imp 22068 89
all 22069
imp 22070 89
ind 377
= 59 168
imp 22073 89
all 22074
imp 22075 89
imp 5574 22076
imp 326 22077
all 22078
imp 102 89
imp 22079 22080
imp 22081 89
imp 22082 89
imp 317 22083
imp 22084 89
spec 22069 193 2351
= 313 0
imp 22087 89
all 22088
imp 22089 89
spec 181 0 2351
imp 108 326
imp 322 22092
all 22093
spec 125 51 2351
spec 22094 1 22095
spec 22093 0 22096
mp 326 22097 2351
mp 5574 22098 2351
mp 22090 22091 22099
intro 22100
dne 22101
intro 22102
intro 22103
gen 22104
mp 22079 2351 22105
mp 102 22106 16435
intro 22107
mp 22082 21880 22108
intro 22109
mp 22085 22086 22110
intro 22111
mp 22071 22072 22112
= 8 636
imp 22114 89
all 22115
imp 22116 89
imp 22117 365
imp 326 22118
all 22119
imp 710 89
imp 22120 22121
imp 22122 89
imp 22123 89
imp 326 22124
imp 22125 89
imp 22126 89
all 22127
imp 22128 89
* 5 168
= 313 22130
imp 22131 89
all 22132
imp 22133 89
* 17 380
= 59 22135
imp 22136 89
all 22137
imp 22138 89
imp 6224 22139
imp 326 22140
all 22141
= 113 22130
imp 22143 89
all 22144
imp 22145 89
imp 22146 89
imp 22142 22147
imp 22148 89
imp 22149 89
imp 22134 22150
imp 22151 89
spec 22127 21422 2351
= 313 168
imp 22154 89
all 22155
imp 22156 89
spec 333 1 2351
spec 332 6 22158
mp 326 22159 2351
spec 317 5 2351
mp 22157 22160 22161
mp 22134 2351 22162
imp 21996 89
= 70 112
imp 22165 89
all 22166
imp 22167 89
= 70 148
imp 22169 89
all 22170
imp 22171 89
imp 22168 22172
spec 346 1 2351
spec 345 5 22174
spec 22173 168 22175
imp 445 494
imp 326 22177
spec 22178 1 2351
mp 326 22179 2351
spec 348 17 19508
spec 209 168 19506
mp 6224 22182 2351
mp 22164 22183 2351
mp 384 22181 22184
mp 361 22180 22185
mp 365 22176 22186
mp 22139 2351 22187
intro 22188
= 64 22130
spec 22137 5 2351
= 10649 22135
subst 4463 1 168 2351 4734
* 1 380
= 385 22194
spec 66 168 2351
spec 22195 5 22196
subst 22192 168 1 22193 22197
mp 22190 22191 22198
intro 22199
mp 22139 2351 22200
intro 22201
mp 22164 22189 22202
intro 22203
dne 22204
intro 22205
intro 22206
gen 22207
mp 22142 2351 22208
= 8 22130
imp 22210 89
all 22211
imp 22212 89
spec 15604 1 15605
spec 17267 21422 22214
mp 121 22215 2351
spec 356 1 2351
spec 355 6 22217
mp 22157 22218 22161
mp 22213 22216 22219
mp 22146 22209 22220
intro 22221
mp 22149 22163 22222
intro 22223
mp 22152 22153 22224
intro 22225
intro 22226
mp 121 2351 2351
intro 22228
intro 22229
mp 370 2351 22230
intro 22231
dne 22232
mp 121 22227 22233
intro 22234
mp 368 2351 2351
intro 22236
intro 22237
mp 370 2351 22238
intro 22239
dne 22240
mp 368 22235 22241
intro 22242
mp 371 2351 2351
intro 22244
intro 22245
mp 373 2351 22246
intro 22247
dne 22248
mp 371 22243 22249
intro 22250
mp 373 2351 15771
intro 22252
dne 22253
mp 326 22251 22254
intro 22255
mp 374 22256 2351
mp 22129 2351 22257
intro 22258
gen 22259
mp 376 2351 22260
intro 22261
dne 22262
intro 22263
gen 22264
mp 22060 22113 22265
gen 22266
mp 379 22047 22267
intro 22268
+ 17769 1
= 22270 69
imp 22271 89
all 22272
imp 22273 89
= 25 17769
imp 22275 89
all 22276
imp 22277 89
= 113 18532
imp 22279 89
all 22280
imp 22281 89
+ 18532 1
= 22283 5
imp 22284 89
all 22285
imp 22286 89
imp 22287 121
imp 22282 22288
spec 17268 7379 17269
spec 22289 59 22290
= 5 7379
spec 2350 7379 2352
= 1 17769
refl 7379
law 22295
subst 22294 7379 5 17787 22296
mp 22292 22293 22297
mp 22278 22291 22298
= 22283 148
imp 22300 89
all 22301
imp 22302 89
imp 326 22303
imp 6682 22304
= 147 18543
imp 22306 89
all 22307
imp 22308 89
imp 108 22309
imp 6738 22310
all 22311
= 2409 112
imp 22313 89
all 22314
imp 22315 89
+ 8728 1
= 22317 148
imp 22318 89
all 22319
imp 22320 89
imp 108 22321
imp 22316 22322
all 22323
all 22324
spec 157 5 2351
spec 22325 5 22326
spec 22312 51 22327
spec 22305 1 22328
mp 7090 22329 15804
mp 326 22330 2351
mp 22274 22299 22331
intro 22332
gen 22333
gen 22334
mp 357 22269 22335
intro 22336
+ 3441 1
= 22338 20216
imp 22339 89
all 22340
imp 22341 89
= 3383 18
imp 22343 89
all 22344
imp 22345 89
imp 22346 2767
all 22347
spec 166 5 2351
spec 22348 1 22349
spec 164 51 22350
= 169 20216
imp 22352 89
all 22353
imp 22354 89
= 22338 168
imp 22356 89
all 22357
imp 22358 89
+ 3446 1
= 22360 380
imp 22361 89
all 22362
imp 22363 89
= 22360 5
imp 22365 89
all 22366
imp 22367 89
imp 12149 22368
imp 22364 22369
+ 17924 1
= 22371 17
imp 22372 89
all 22373
imp 22374 89
= 22371 5
imp 22376 89
all 22377
imp 22378 89
imp 108 22379
imp 22375 22380
all 22381
spec 125 20216 2351
spec 22382 6 22383
spec 22370 20242 22384
= 20216 6
imp 20219 22368
spec 110 20216 2351
spec 22387 6 22388
subst 21996 6 8362 20231 21998
subst 20219 8362 6 22390 20217
mp 22386 22389 22391
mp 22359 22385 22392
= 7 20216
imp 22394 89
all 22395
imp 22396 89
= 740 168
imp 22398 89
all 22399
imp 22400 89
imp 186 12149
imp 22401 22402
spec 12154 193 12155
spec 22403 20242 22404
mp 173 22405 2351
= 193 20242
imp 20241 186
spec 110 193 2351
spec 22408 20242 22409
subst 20245 20242 313 20244 20259
subst 20241 313 20242 22411 20261
mp 22407 22410 22412
mp 22397 22406 22413
mp 22355 22393 22414
mp 22342 22351 22415
intro 22416
gen 22417
gen 22418
mp 350 22337 22419
intro 22420
= 10354 430
imp 22422 89
all 22423
imp 22424 89
* 112 64
= 22426 69
spec 22423 64 2351
* 127 10551
= 22429 1
* 335 5
* 18543 17
= 22432 10649
refl 22431
law 22434
subst 22433 335 17 2351 22435
= 1 22432
spec 10339 1 10340
spec 18578 5 22438
subst 22437 22431 22426 22439 22435
subst 22430 22431 69 22436 22440
mp 22427 22428 22441
intro 22442
mp 22425 2351 22443
intro 22444
gen 22445
mp 338 2351 22446
intro 22447
dne 22448
intro 22449
gen 22450
gen 22451
gen 22452
mp 347 22421 22453
intro 22454
+ 19782 1
= 22456 69
imp 22457 89
all 22458
imp 22459 89
= 313 19782
imp 22461 89
all 22462
imp 22463 89
= 22456 5
imp 22465 89
all 22466
imp 22467 89
imp 22468 326
imp 22464 22469
spec 22094 19782 22095
spec 22470 59 22471
= 51 19782
= 51 1
imp 22474 326
spec 110 51 2351
spec 22475 19782 22476
= 1 19782
refl 19782
law 22479
subst 22478 19782 51 19797 22480
mp 22473 22477 22481
mp 22464 22472 22482
= 22456 148
imp 22484 89
all 22485
imp 22486 89
imp 326 22487
imp 571 22488
= 17317 18543
imp 22490 89
all 22491
imp 22492 89
imp 108 22493
imp 441 22494
all 22495
spec 17332 5 17333
spec 22496 51 22497
spec 22489 1 22498
mp 322 22499 2351
mp 326 22500 2351
mp 22460 22483 22501
intro 22502
intro 22503
gen 22504
gen 22505
mp 334 22455 22506
intro 22507
imp 97 317
spec 175 0 2351
spec 22509 1 22510
mp 97 22511 5607
gen 22512
mp 318 22508 22513
intro 22514
= 51 251
imp 22516 89
all 22517
imp 22518 89
imp 22519 89
imp 249 22520
imp 22521 89
= 51 270
imp 22523 89
all 22524
imp 22525 89
imp 22526 89
imp 268 22527
imp 22528 89
= 51 289
imp 22530 89
all 22531
imp 22532 89
imp 22533 89
imp 287 22534
imp 22535 89
imp 22529 22536
imp 262 22537
all 22538
all 22539
imp 22522 89
imp 22540 22541
imp 22542 89
imp 22543 89
imp 22522 22544
imp 22545 89
imp 22546 89
all 22547
imp 22548 89
spec 310 51 2351
s 19782
= 243 22551
imp 22552 89
all 22553
imp 22554 89
* 1 22551
+ 22556 51
= 51 22557
imp 22558 89
all 22559
imp 22560 89
imp 22561 89
imp 22555 22562
imp 22563 89
* 168 51
s 22565
= 7 22566
imp 22567 89
all 22568
imp 22569 89
* 1 22566
+ 22571 5
= 51 22572
imp 22573 89
all 22574
imp 22575 89
imp 22576 89
imp 22570 22577
imp 22578 89
* 281 51
s 22580
= 280 22581
imp 22582 89
all 22583
imp 22584 89
* 1 22581
+ 22586 278
= 51 22587
imp 22588 89
all 22589
imp 22590 89
imp 22591 89
imp 22585 22592
imp 22593 89
imp 22579 22594
imp 262 22595
all 22596
all 22597
imp 22564 89
imp 22598 22599
imp 22600 89
imp 22601 89
imp 22564 22602
imp 22603 89
spec 22547 51 2351
+ 242 0
= 22606 22551
spec 22553 0 2351
= 22606 1
+ 51 51
= 1 22551
= 22551 1
= 1 22610
= 22610 1
+ 51 0
s 22615
= 22616 193
refl 22616
law 22618
subst 22617 22615 51 6951 22619
addS 51 0
law 22621
subst 22614 22616 242 22620 22622
refl 22610
law 22624
subst 22613 22610 242 22623 22625
= 22551 193
refl 22551
law 22628
subst 22627 19782 51 19797 22629
subst 22612 242 22610 22626 22630
subst 22611 22551 22610 22631 22629
+ 22610 0
add0 22610
law 22634
= 22606 20247
refl 22606
law 22637
subst 22636 242 22610 22626 22638
subst 22609 22633 22610 22635 22639
subst 22609 22610 22551 22632 22640
mp 22607 22608 22641
intro 22642
mp 22555 2351 22643
* 0 22551
+ 22645 51
= 51 22646
spec 22559 0 2351
= 1 22646
= 22646 1
+ 0 51
spec 3 51 2351
= 22646 20242
= 22645 1
* 0 22610
spec 49 22610 2351
= 22645 48
refl 22645
law 22658
subst 22657 22551 22610 22631 22659
subst 22654 22655 0 22656 22660
refl 22646
law 22662
subst 22653 22645 0 22661 22663
subst 22650 22651 51 22652 22664
subst 22649 22646 51 22665 22663
mp 22647 22648 22666
intro 22667
mp 22561 22644 22668
intro 22669
mp 22564 2351 22670
mp 22598 2351 15853
mp 22564 22672 22670
intro 22673
mp 22601 22671 22674
intro 22675
mp 22604 22605 22676
intro 22677
mp 22549 22550 22678
intro 22679
mp 312 22515 22680
intro 22681
mp 186 2351 17121
intro 22683
dne 22684
intro 22685
gen 22686
gen 22687
mp 241 22682 22688
intro 22689
imp 4463 89
spec 209 5 19506
imp 369 361
spec 206 5 2351
spec 22693 1 22694
mp 200 22695 2351
mp 204 22692 22696
subst 4463 1 5 2351 4734
mp 104 2353 22698
mp 108 2351 22699
intro 22700
mp 22691 22697 22701
intro 22702
gen 22703
gen 22704
mp 237 22690 22705
intro 22706
imp 117 89
= 221 220
* 112 193
= 220 22710
imp 22711 6265
imp 1311 22712
= 22710 221
= 112 5
imp 22714 22715
imp 2767 22716
all 22717
spec 226 5 2351
spec 22718 17 22719
spec 22713 1 22720
imp 22121 445
spec 206 17 2351
spec 22722 5 22723
mp 22708 22724 2351
mp 457 22721 22725
* 112 6
= 1 22727
refl 220
law 22729
subst 22728 220 221 2351 22730
mp 22709 22726 22731
subst 6673 5 17 22732 6929
mp 37 2351 22733
intro 22734
= 22710 220
imp 22736 6263
imp 132 22737
* 127 193
= 22739 221
= 127 5
imp 22740 22741
imp 2771 22742
all 22743
spec 226 17 2351
spec 22744 5 22745
spec 22738 1 22746
mp 117 22747 2351
mp 222 22748 2351
mp 37 2351 22749
intro 22750
mp 22708 22735 22751
intro 22752
dne 22753
intro 22754
gen 22755
gen 22756
gen 22757
mp 230 22707 22758
intro 22759
= 21422 0
= 127 128
= 1 2274
refl 2605
law 22764
subst 22763 2605 112 2607 22765
subst 22762 0 1 5643 22766
subst 12234 113 17 2351 22767
intro 22768
= 21992 0
= 10638 0
imp 22771 191
spec 218 64 2351
spec 22772 1 22773
+ 10551 5
= 22775 1
= 1 22130
mulS 1 5
law 22778
refl 21422
law 22780
subst 22777 21422 21992 22779 22781
subst 22776 21422 0 2351 22782
mp 22770 22774 22783
mp 191 22769 22784
intro 22785
+ 22727 21422
+ 22727 0
= 22787 22788
+ 1 22130
= 22790 20247
= 22130 0
imp 22791 22792
+ 1 22135
= 22794 13
= 22135 5
imp 22795 22796
all 22797
spec 46 21422 2351
spec 22798 0 22799
spec 22793 22727 22800
* 127 168
+ 22802 22130
= 22803 1
* 113 6
* 2761 168
= 22806 1
* 17 6
* 112 168
= 22809 1
+ 22802 0
= 1 22811
add0 22727
law 22813
refl 22788
law 22815
subst 22812 22788 22727 22814 22816
= 1 22802
refl 22727
law 22819
subst 22818 22727 22808 2351 22820
subst 22810 22727 22788 22817 22821
* 1 168
= 22806 22823
refl 22805
law 22825
subst 22824 113 17 2351 22826
subst 22807 22808 22788 22822 22827
+ 9839 112
+ 64 22829
+ 1 22830
= 1 22806
* 3442 8362
+ 5 127
* 22834 3417
= 22835 1
+ 1 64
+ 22837 22829
+ 20473 1
+ 5 10638
= 22839 22840
spec 22 64 17716
spec 22841 22829 22842
* 1 8362
* 112 8362
+ 22844 22845
* 5 3417
* 127 3417
+ 22847 22848
= 22849 1
+ 22837 22845
+ 20473 22848
= 22852 22839
= 22848 1
+ 112 9839
spec 4443 9839 4444
+ 18532 148
* 127 51
+ 22858 146
= 22859 1
+ 112 148
+ 127 146
= 22862 128
refl 22861
law 22864
subst 22863 148 9839 19049 22865
= 22859 20766
spec 53 112 2351
refl 22857
law 22869
subst 22867 18532 112 22868 22870
subst 22860 22861 22855 22866 22871
* 127 313
+ 22858 10354
= 22873 22874
spec 20551 51 20552
spec 22875 5 22876
subst 22854 22857 22855 22872 22877
subst 22854 22855 22829 22856 22878
refl 22851
law 22880
subst 22853 22845 22829 22879 22881
+ 1 22848
= 22849 22883
= 22847 1
+ 52 64
+ 7379 10551
+ 1 10551
= 22887 22888
refl 22886
law 22890
subst 22889 52 1 7382 22891
spec 17829 5 17830
subst 22885 22886 22837 22892 22893
refl 22846
law 22895
subst 22884 22844 22837 22894 22896
subst 22850 22851 22838 22882 22897
* 22834 1
+ 59 10354
= 22899 22900
spec 79 112 17840
spec 22901 8362 22902
subst 22836 22846 22838 22898 22903
subst 22836 22838 22831 22843 22904
* 3442 6
* 22834 168
= 22907 22899
refl 22906
law 22909
subst 22908 6 8362 20231 22910
subst 22824 113 3442 4445 22826
subst 22807 22906 22833 22911 22912
subst 22807 22833 22831 22905 22913
subst 22832 22805 22831 22914 22826
+ 22829 22837
+ 9886 127
+ 22917 20473
= 22918 1
+ 64 112
+ 1 22920
+ 9839 22921
+ 10551 127
+ 5 22923
+ 9886 22924
= 22925 1
+ 9839 22920
+ 1 22927
+ 9886 22923
+ 5 22929
= 22930 8
+ 9886 10638
+ 10551 19660
= 22932 22933
spec 20658 64 20659
spec 22934 112 22935
refl 22928
law 22937
subst 22931 22927 22830 22936 22938
spec 20658 1 20659
spec 19662 22920 22940
subst 22926 22928 22831 22939 22941
+ 112 22837
+ 9839 22943
+ 127 20473
+ 9886 22945
= 22946 19660
= 22945 1
+ 112 64
+ 1 22949
+ 127 10551
+ 5 22951
= 22952 8
spec 4443 64 4444
refl 22950
law 22955
subst 22953 22949 22920 22954 22956
spec 3363 64 18159
subst 22948 22950 22921 22957 22958
refl 22944
law 22960
subst 22947 22943 22921 22959 22961
+ 22917 1
+ 9886 128
= 22963 22964
+ 9841 5
+ 22966 1
= 22967 20654
all 22968
spec 23 9839 2351
spec 22969 112 22970
spec 22965 22837 22971
subst 22919 22944 22922 22962 22972
subst 22919 22922 22831 22942 22973
+ 22829 21422
+ 22917 22130
= 22976 22963
= 22130 1
= 22130 59
subst 22979 6 8362 20231 22781
subst 22978 22844 22837 22894 22980
refl 22975
law 22982
subst 22977 21422 22837 22981 22983
= 22803 22790
= 22802 1
= 22802 10354
subst 22987 6 8362 20231 22820
subst 22986 22845 22829 22879 22988
refl 22787
law 22990
subst 22985 22727 22829 22989 22991
subst 22804 22975 22916 22984 22992
subst 22804 22916 22831 22974 22993
subst 22804 22831 22805 22915 22994
subst 22804 22805 22788 22828 22995
mp 22789 22801 22996
mp 22761 22786 22997
mp 6263 2351 22998
intro 22999
gen 23000
mp 116 2351 23001
intro 23002
dne 23003
intro 23004
intro 23005
gen 23006
gen 23007
gen 23008
mp 227 22760 23009
intro 23010
+ 5 193
= 23012 0
= 193 0
imp 23013 23014
imp 217 23015
all 23016
= 20247 0
imp 23018 1434
ind 217
mp 23019 23020 12143
= 9 0
nz 8
law 23023
s 18
= 23025 1
+ 17 6
= 1 23027
addS 5 1
law 23029
refl 23012
law 23031
subst 23028 23012 9 23030 23032
subst 23026 23012 0 2351 23033
mp 23022 23024 23034
intro 23035
dne 23036
intro 23037
intro 23038
gen 23039
mp 23017 23021 23040
gen 23041
mp 219 23011 23042
intro 23043
spec 14783 1 14784
mp 108 23045 2351
mp 187 23046 2351
mp 186 12157 23047
mp 204 23048 2351
mp 7085 12145 23049
intro 23050
dne 23051
intro 23052
intro 23053
gen 23054
gen 23055
mp 215 23044 23056
intro 23057
spec 1303 1 2351
= 6336 1
= 1 133
refl 135
law 23062
subst 23061 135 17 2351 23063
subst 3566 17 135 23064 4440
= 6336 128
+ 51 3442
+ 112 193
+ 127 6
= 1 23069
= 23069 1
+ 127 8362
= 23072 1
+ 51 2761
= 23074 313
refl 3359
law 23076
subst 23075 113 3442 4445 23077
+ 127 313
+ 51 128
= 23079 23080
spec 18151 51 18152
spec 23081 1 23082
subst 23073 3359 23067 23078 23083
= 23069 128
refl 23068
law 23086
subst 23085 193 313 20261 23087
subst 23071 3358 23067 23084 23088
subst 23070 23068 23067 23089 23087
+ 3419 1
+ 17902 5
= 23092 1
+ 17902 1
= 23094 23080
spec 8366 112 8367
spec 23095 1 23096
subst 23093 3359 23067 23078 23097
= 6336 13
refl 740
law 23100
subst 23099 380 3419 18689 23101
subst 23060 23091 23067 23098 23102
subst 23060 23067 23068 23090 23103
subst 23066 193 5 20976 23104
subst 23060 135 17 23065 23105
mp 1264 23059 23106
intro 23107
mp 1305 2351 23108
intro 23109
gen 23110
mp 196 5656 23111
intro 23112
dne 23113
mp 1267 2351 23114
intro 23115
= 112 113
= 1 2605
refl 3449
law 23119
subst 23118 3449 17 3454 23120
subst 23117 0 1 5643 23121
subst 5015 25 5 2351 23122
mp 37 2351 23123
intro 23124
dne 23125
mp 1267 2351 23126
intro 23127
mp 192 23116 23128
intro 23129
dne 23130
mp 1267 2351 23131
intro 23132
gen 23133
mp 107 2351 23134
intro 23135
dne 23136
intro 23137
intro 23138
gen 23139
gen 23140
mp 211 23058 23141
intro 23142
imp 238 6168
all 23144
imp 206 23145
all 23146
imp 97 89
imp 23148 5574
all 23149
ind 206
mp 97 2351 5607
intro 23152
dne 23153
intro 23154
gen 23155
mp 23150 23151 23156
spec 175 1 2351
spec 174 17 23158
spec 22722 1 2351
= 637 6
imp 23161 89
all 23162
imp 23163 89
imp 710 23164
spec 175 17 2351
spec 23165 1 23166
mp 121 23167 2351
subst 6271 193 5 20976 23168
mp 1267 2351 23169
intro 23170
mp 369 23160 23171
mp 361 23159 23172
subst 22117 193 5 20976 23173
mp 5463 2351 23174
intro 23175
gen 23176
mp 196 5656 23177
intro 23178
dne 23179
mp 6168 2351 23180
intro 23181
spec 97 6 2351
subst 6224 0 1 5643 23183
mp 6168 2351 23184
intro 23185
mp 192 23182 23186
intro 23187
dne 23188
intro 23189
gen 23190
intro 23191
gen 23192
mp 23147 23157 23193
mp 207 23143 23194
intro 23195
imp 23014 89
= 6 193
imp 23198 89
all 23199
imp 23200 89
imp 23197 23201
imp 198 23202
all 23203
imp 1434 89
= 0 193
imp 23206 89
all 23207
imp 23208 89
imp 23205 23209
ind 198
mp 1434 2351 5610
intro 23212
dne 23213
intro 23214
mp 23210 23211 23215
= 193 193
spec 23199 1 2351
refl 193
law 23219
mp 23217 23218 23220
intro 23221
intro 23222
intro 23223
gen 23224
mp 23204 23216 23225
mp 199 23196 23226
intro 23227
spec 110 1 2351
spec 109 5 23229
subst 6673 5 1 2351 6929
mp 4463 23230 23231
mp 204 12158 23232
mp 7085 12145 23233
intro 23234
intro 23235
gen 23236
gen 23237
mp 190 23228 23238
intro 23239
nz 1
law 23241
= 23012 7118
+ 1 6
= 23244 20247
= 6 0
imp 23245 23246
+ 1 168
= 23248 13
= 168 5
imp 23249 23250
all 23251
spec 46 193 2351
spec 23252 0 23253
spec 23247 5 23254
= 23027 1
= 1 3449
refl 7118
law 23258
subst 23257 7118 5 7374 23259
subst 20200 5 7118 23260 2351
+ 17 8362
= 23262 1
+ 17 313
= 23264 20209
spec 17996 51 17997
spec 23265 1 23266
subst 23263 8364 20197 20207 23267
= 23027 25
subst 23269 193 313 20261 23032
subst 23256 19143 20197 23268 23270
subst 23256 20197 7 20236 23271
subst 23256 7 7118 23261 23272
mp 23243 23255 23273
mp 23014 23242 23274
mp 89 2351 23275
intro 23276
gen 23277
mp 179 2351 23278
intro 23279
dne 23280
intro 23281
gen 23282
mp 182 23240 23283
intro 23284
spec 22399 1 2351
+ 380 5
= 23287 193
= 1 135
refl 25
law 23290
subst 23289 25 5 2351 23291
subst 6673 5 25 23292 6929
= 23287 1
+ 51 42
s 25
s 135
= 1 23297
= 23297 1
+ 42 51
+ 5 112
+ 23301 51
= 23302 1
+ 1 3417
spec 19144 17 19146
+ 1 3441
+ 5 3446
= 23307 8
refl 23306
law 23309
subst 23308 3441 3417 3445 23310
+ 23301 1
= 23312 17994
spec 22 17 17716
spec 23313 51 23314
subst 23303 23306 23304 23311 23315
subst 23303 23304 23295 23305 23316
s 42
= 1 23302
+ 42 0
s 23320
+ 23301 0
s 23322
= 23323 193
add0 42
law 23325
refl 23321
law 23327
subst 23324 23320 42 23326 23328
addS 42 0
law 23330
subst 23303 23321 23318 23329 23331
refl 23300
law 23333
subst 23319 23300 23318 23332 23334
= 23297 193
spec 3443 1 3444
refl 23296
law 23338
subst 23336 25 42 23337 23339
subst 23299 23318 23300 23335 23340
subst 23299 23300 23295 23317 23341
subst 23298 23296 23295 23342 23339
+ 3419 5
= 23344 1
+ 51 135
= 23346 313
refl 20209
law 23348
subst 23347 25 42 23337 23349
= 23091 3359
spec 8366 17 8367
spec 23351 1 23352
subst 23345 20209 23295 23350 23353
= 23287 13
refl 169
law 23356
subst 23355 168 3417 3464 23357
subst 23294 20208 23295 23354 23358
subst 23294 23295 23296 23343 23359
subst 23288 25 5 23293 23360
mp 170 23286 23361
intro 23362
mp 22401 2351 23363
intro 23364
gen 23365
mp 107 2351 23366
intro 23367
dne 23368
intro 23369
gen 23370
gen 23371
mp 176 23285 23372
intro 23373
+ 113 5
= 23375 18
= 3383 113
= 2761 112
imp 23377 23378
= 15321 8
= 2121 5
imp 23380 23381
all 23382
spec 40 113 2351
spec 23383 17 23384
spec 23379 5 23385
+ 2761 17
= 23387 1
+ 1 23301
+ 133 5
= 1 23390
= 23390 1
+ 17 127
+ 23393 5
= 23394 1
+ 5 3442
spec 32 112 18012
+ 17 2761
= 23398 25
refl 17994
law 23400
subst 23399 113 3442 4445 23401
+ 23393 1
+ 17 128
= 23403 23404
spec 17675 112 17676
spec 23405 1 23406
subst 23395 17994 23396 23402 23407
subst 23395 23396 23389 23397 23408
= 23390 13
spec 4443 5 4444
refl 159
law 23412
subst 23410 135 23301 23411 23413
subst 23392 23312 23389 23409 23414
subst 23391 159 23389 23415 23413
+ 3442 5
+ 22834 17
= 23418 1
+ 1 135
+ 5 133
= 23421 8
refl 23420
law 23423
subst 23422 135 23301 23411 23424
+ 22834 1
= 23426 3362
spec 22 112 17716
spec 23427 5 23428
subst 23419 23420 23389 23425 23429
= 23387 42
refl 23375
law 23432
subst 23431 113 3442 4445 23433
subst 23388 23417 23389 23430 23434
subst 23388 23389 159 23416 23435
subst 23388 159 18 2351 23436
mp 23376 23386 23437
mp 114 3564 23438
intro 23439
mp 132 2351 23440
intro 23441
gen 23442
mp 162 2351 23443
intro 23444
dne 23445
intro 23446
gen 23447
gen 23448
gen 23449
mp 167 23374 23450
intro 23451
+ 10343 1
= 23453 146
imp 23454 89
all 23455
imp 23456 89
+ 10345 1
= 23458 10343
imp 23459 89
all 23460
imp 23461 89
+ 9839 10354
+ 10343 23463
= 23464 146
spec 23460 23463 2351
+ 9886 64
+ 10345 23467
= 23468 8806
= 1 17573
refl 553
law 23471
subst 23470 553 127 2351 23472
subst 13003 127 553 23473 13141
* 17573 5
+ 9886 23475
+ 10345 23476
* 17573 1
= 23477 23478
= 1 2761
refl 113
law 23481
subst 23480 113 17 2351 23482
subst 3566 17 113 23483 4440
= 23477 1
+ 9839 9841
+ 10404 23486
+ 64 23487
* 553 113
* 17573 2761
= 1 23490
= 23490 1
+ 5 446
* 23493 3442
+ 17 590
* 23495 22834
= 23496 1
+ 64 9839
+ 10404 9841
+ 23498 23499
+ 10551 9886
+ 10406 9858
+ 23501 23502
= 23503 1
+ 9839 23499
+ 64 23505
+ 9886 23502
+ 10551 23507
= 23508 10638
+ 9886 17647
+ 10406 19660
= 23510 23511
spec 20658 10404 20659
spec 23512 9841 23513
refl 23506
law 23515
subst 23509 23505 23487 23514 23516
+ 23501 1
= 23518 22933
spec 11566 9839 11567
spec 23519 23499 23520
subst 23504 23506 23488 23517 23521
* 5 3442
* 446 3442
+ 23523 23524
* 17 22834
* 590 22834
+ 23526 23527
= 23528 1
+ 23498 23524
+ 23501 23527
= 23531 23518
= 23527 1
+ 10413 10343
+ 10415 10345
= 23535 1
+ 10404 10343
+ 10406 10345
= 23538 17647
refl 23537
law 23540
subst 23539 10343 9841 10348 23541
+ 1 10345
= 23535 23543
refl 23534
law 23545
subst 23544 10413 10404 10419 23546
subst 23536 23537 23499 23542 23547
* 590 8
+ 10415 8750
= 23549 23550
spec 10494 1 10495
spec 23551 112 23552
subst 23533 23534 23499 23548 23553
refl 23530
law 23555
subst 23532 23524 23499 23554 23556
+ 1 23527
= 23528 23558
= 23526 1
+ 59 9839
+ 69 9886
= 23562 20495
refl 23561
law 23564
subst 23563 59 64 10652 23565
spec 72 112 11087
subst 23560 23561 23498 23566 23567
refl 23525
law 23569
subst 23559 23523 23498 23568 23570
subst 23529 23530 23500 23557 23571
* 23495 1
+ 70 8750
= 23573 23574
spec 10686 446 10687
spec 23575 3442 23576
subst 23497 23525 23500 23572 23577
subst 23497 23500 23488 23522 23578
* 23493 113
* 23495 2761
= 23581 23573
refl 23580
law 23583
subst 23582 113 3442 4445 23584
* 1 2761
= 23490 23586
spec 3374 5 3375
refl 23489
law 23589
subst 23587 553 23493 23588 23590
subst 23492 23580 23494 23585 23591
subst 23492 23494 23488 23579 23592
subst 23491 23489 23488 23593 23590
+ 10404 9839
+ 64 23595
+ 9841 23596
+ 10406 9886
+ 10551 23598
+ 9858 23599
= 23600 1
+ 9841 23595
+ 64 23602
+ 9858 23598
+ 10551 23604
= 23605 10638
= 23604 1
+ 9841 9839
+ 10404 23608
+ 9858 9886
+ 10406 23610
= 23611 17647
+ 9858 1
+ 1 9858
= 23613 23614
spec 15 9841 2351
spec 23615 9839 23616
refl 23609
law 23618
subst 23612 23608 23486 23617 23619
+ 9858 17647
+ 10406 23613
= 23621 23622
+ 9880 8
+ 9880 1
+ 5 23625
= 23624 23626
all 23627
spec 34 9841 2351
spec 23628 10404 23629
spec 23623 9839 23630
subst 23607 23609 23487 23620 23631
refl 23603
law 23633
subst 23606 23602 23487 23632 23634
+ 9858 10638
+ 10551 23613
= 23636 23637
spec 23628 64 23629
spec 23638 23595 23639
subst 23601 23603 23488 23635 23640
* 553 1
+ 9839 23642
+ 9841 23643
+ 9858 23476
= 23645 23613
= 23476 1
+ 64 10404
+ 9839 23648
+ 10551 10406
+ 9886 23650
= 23651 1
+ 9839 10404
+ 64 23653
+ 9886 10406
+ 10551 23655
= 23656 10638
spec 20496 10404 20497
refl 23654
law 23659
subst 23657 23653 23595 23658 23660
spec 22934 10404 22935
subst 23652 23654 23596 23661 23662
= 23476 19660
= 23475 1
* 23493 1
* 23495 5
= 23667 1
+ 59 10413
+ 69 10415
= 23670 1
+ 64 10413
+ 10551 10415
= 23673 10638
refl 23672
law 23675
subst 23674 10413 10404 10419 23676
= 23670 11101
refl 23669
law 23679
subst 23678 59 64 10652 23680
subst 23671 23672 23648 23677 23681
spec 23575 1 23576
subst 23668 23669 23648 23682 23683
= 23475 64
refl 23642
law 23686
subst 23685 553 23493 23588 23687
subst 23665 23666 23648 23684 23688
refl 23643
law 23690
subst 23664 23642 23648 23689 23691
subst 23647 23649 23596 23663 23692
refl 23644
law 23694
subst 23646 23643 23596 23693 23695
+ 1 23476
= 23477 23697
+ 10343 23643
refl 23699
law 23700
subst 23698 10343 9841 10348 23701
subst 23485 23644 23597 23696 23702
subst 23485 23597 23488 23641 23703
subst 23485 23488 23489 23594 23704
subst 23479 113 17 23484 23705
subst 23469 553 127 23474 23706
mp 23465 23466 23707
intro 23708
mp 23462 2351 23709
intro 23710
gen 23711
mp 116 2351 23712
intro 23713
dne 23714
mp 23457 2351 23715
intro 23716
gen 23717
mp 131 2351 23718
intro 23719
dne 23720
intro 23721
intro 23722
gen 23723
gen 23724
gen 23725
gen 23726
mp 158 23452 23727
intro 23728
+ 1177 1
= 23730 133
imp 23731 89
all 23732
imp 23733 89
+ 5225 1
= 23735 1177
imp 23736 89
all 23737
imp 23738 89
+ 1177 8
= 23740 133
spec 23737 8 2351
+ 5225 18
= 23743 3442
+ 17573 1
= 23743 23745
= 23743 1
+ 112 446
+ 5 23748
+ 1 23749
+ 553 113
+ 17573 2761
= 1 23752
= 23752 1
+ 23493 3442
+ 23495 22834
= 23756 1
+ 1 23748
+ 5 23758
spec 32 23748 18012
+ 446 3442
+ 5 23761
+ 590 22834
+ 17 23763
= 23764 25
= 23763 1
+ 1 1177
+ 5 5225
= 23768 8
spec 3374 112 3375
refl 23767
law 23771
subst 23769 1177 23748 23770 23772
+ 590 8
+ 5 1030
= 23774 23775
spec 3434 1 3435
spec 23776 112 23777
subst 23766 23767 23758 23773 23778
refl 23762
law 23780
subst 23765 23761 23758 23779 23781
+ 23495 1
+ 17 1030
= 23783 23784
spec 17675 446 17676
spec 23785 3442 23786
subst 23757 23762 23759 23782 23787
subst 23757 23759 23750 23760 23788
+ 23493 113
+ 23495 2761
= 23791 23783
refl 23790
law 23793
subst 23792 113 3442 4445 23794
+ 1 2761
= 23752 23796
refl 23751
law 23798
subst 23797 553 23493 23588 23799
subst 23754 23790 23755 23795 23800
subst 23754 23755 23750 23789 23801
subst 23753 23751 23750 23802 23799
+ 23748 13
+ 127 590
+ 23805 17725
= 23806 1
+ 1 23493
+ 112 23808
+ 5 23495
+ 127 23810
= 23811 1
+ 112 23493
+ 1 23813
+ 127 23495
+ 5 23815
= 23816 8
+ 127 25
= 23818 23404
spec 18151 5 18152
spec 23819 446 23820
refl 23814
law 23822
subst 23817 23813 23749 23821 23823
spec 3363 23493 18159
subst 23812 23814 23750 23824 23825
+ 446 13
+ 112 23827
+ 590 17725
+ 127 23829
= 23830 128
= 23829 1
+ 1 553
+ 5 17573
= 23834 8
refl 23833
law 23836
subst 23835 553 23493 23588 23837
spec 23776 5 23777
subst 23832 23833 23808 23838 23839
refl 23828
law 23841
subst 23831 23827 23808 23840 23842
+ 23805 1
+ 127 1030
= 23844 23845
+ 553 1
= 23847 18148
all 23848
spec 23 112 2351
spec 23849 446 23850
spec 23846 13 23851
subst 23807 23828 23809 23843 23852
subst 23807 23809 23750 23826 23853
+ 23748 8
+ 23805 18
= 23856 23844
refl 23855
law 23858
subst 23857 8 13 17954 23859
+ 1 18
= 23743 23861
refl 23740
law 23863
subst 23862 1177 23748 23770 23864
subst 23747 23855 23804 23860 23865
subst 23747 23804 23750 23854 23866
subst 23747 23750 23751 23803 23867
subst 23746 113 17 23484 23868
subst 23744 553 127 23474 23869
mp 23741 23742 23870
intro 23871
mp 23739 2351 23872
intro 23873
gen 23874
mp 116 2351 23875
intro 23876
dne 23877
mp 23734 2351 23878
intro 23879
gen 23880
mp 131 2351 23881
intro 23882
dne 23883
intro 23884
intro 23885
gen 23886
gen 23887
gen 23888
gen 23889
mp 145 23729 23890
intro 23891
= 3361 17
spec 22314 8 2351
+ 446 18
= 23895 1
= 23895 13
= 1 2121
subst 23898 2761 112 2351 15441
subst 5899 112 2761 23899 5901
+ 1 22834
+ 2121 5
= 1 23902
= 23902 1
+ 3348 5
= 23905 1
+ 5 4442
spec 32 127 18012
+ 17 553
= 23909 25
spec 11546 1 11547
refl 3362
law 23912
subst 23910 128 4442 23911 23913
+ 3348 1
+ 17 2409
= 23915 23916
spec 17675 127 17676
spec 23917 1 23918
subst 23906 3362 23907 23914 23919
subst 23906 23907 23901 23908 23920
= 23902 13
spec 11546 5 11547
refl 3383
law 23924
subst 23922 2761 22834 23923 23925
subst 23904 23426 23901 23921 23926
subst 23903 3383 23901 23927 23925
+ 127 13
+ 446 17725
= 23930 1
+ 5 2121
= 23932 8
refl 23796
law 23934
subst 23933 2761 22834 23923 23935
all 23776
spec 34 127 2351
spec 23937 1 23938
spec 18150 5 23939
subst 23931 23796 23901 23936 23940
= 23895 2409
refl 3361
law 23943
subst 23942 8 13 17954 23944
subst 23896 23929 23901 23941 23945
subst 23896 23901 3383 23928 23946
subst 23897 2761 112 23900 23947
subst 23896 113 17 23484 23948
mp 23893 23894 23949
intro 23950
mp 22316 2351 23951
intro 23952
gen 23953
mp 116 2351 23954
intro 23955
dne 23956
mp 2767 2351 23957
intro 23958
gen 23959
mp 116 2351 23960
intro 23961
dne 23962
intro 23963
intro 23964
gen 23965
gen 23966
gen 23967
mp 126 23892 23968
intro 23969
= 7118 1
spec 106 0 2351
= 3449 1
subst 23973 5 1 2351 7374
mp 23971 23972 23974
intro 23975
intro 23976
gen 23977
gen 23978
mp 111 23970 23979
intro 23980
= 20242 193
spec 100 51 2351
= 1 6
subst 23984 193 313 20261 23220
subst 20246 313 193 23985 20244
mp 23982 23983 23986
intro 23987
gen 23988
mp 103 23981 23989
intro 23990
spec 95 1 2351
spec 3 1 2351
mp 3 23992 23993
intro 23994
gen 23995
mp 98 23991 23996
intro 23997
= 20247 1
spec 90 0 2351
mp 23999 24000 20251
intro 24001
gen 24002
mp 93 23998 24003
intro 24004
* 69 193
* 17 221
= 24006 24007
imp 84 24008
all 24009
* 1 0
* 5 24011
= 1496 24012
ind 84
* 69 0
= 24015 1
* 5 0
* 17 0
= 24018 70
= 1 24017
mul0 1
law 24021
refl 24011
law 24023
subst 24020 24011 0 24022 24024
refl 24017
law 24026
subst 24019 0 24011 24025 24027
= 1 24018
mul0 5
law 24030
subst 24029 24017 0 24031 24027
subst 5601 24017 24012 24028 24032
mul0 59
law 24034
subst 24016 0 24012 24033 24035
mp 24013 24014 24036
* 430 6
= 24038 1
+ 82 69
* 430 5
+ 24041 430
= 24042 1
+ 83 69
+ 20899 430
= 24045 1
+ 59 5
* 17 24047
+ 69 17
* 112 24049
= 24050 335
= 1 22808
mulS 5 1
law 24053
refl 221
law 24055
subst 24052 221 24047 24054 24056
refl 24048
law 24058
subst 24051 24047 221 24057 24059
= 1 24050
+ 69 1
* 112 24062
+ 20899 335
= 24063 24064
spec 18546 59 18547
spec 24065 5 24066
subst 24061 24048 24044 24067 24059
subst 24046 24048 24007 24060 24068
= 24042 20006
refl 24040
law 24071
subst 24070 82 83 2351 24072
subst 24043 24044 24007 24069 24073
mulS 69 1
law 24075
subst 24039 24040 24007 24074 24076
intro 24077
gen 24078
mp 24010 24037 24079
gen 24080
gen 24081
mp 87 24005 24082
intro 24083
* 7450 5
= 24085 1
* 1 18
* 5 7450
= 24088 1
+ 10649 64
+ 9839 10551
= 24091 1
+ 70 64
+ 148 10551
+ 148 1
= 24094 24095
spec 66 1 2351
spec 65 5 24097
refl 24093
law 24099
subst 24096 64 59 24098 24100
= 24091 22888
spec 65 17 24097
refl 24090
law 24104
subst 24102 10649 70 24103 24105
subst 24092 24093 77 24101 24106
* 5 113
+ 9839 59
= 24108 24109
spec 73 17 17815
spec 24110 5 24111
subst 24089 24090 77 24107 24112
* 7450 1
* 1 7450
= 24114 24115
spec 66 18 2351
spec 24116 1 24117
subst 24086 24087 77 24113 24118
gen 24119
gen 24120
gen 24121
mp 81 24084 24122
intro 24123
* 17 23012
+ 69 220
= 24125 24126
imp 72 24127
all 24128
* 5 20247
+ 59 24017
= 24130 24131
ind 72
* 17 7118
= 24134 1
= 69 1
+ 59 0
+ 69 0
= 24138 24062
refl 24137
law 24140
subst 24139 0 24017 24032 24141
= 1 24138
add0 59
law 24144
subst 24143 24137 59 24145 24141
subst 24136 24137 24131 24142 24146
= 24134 70
refl 24130
law 24149
subst 24148 20247 1 20251 24150
subst 24135 59 24131 24147 24151
mp 24132 24133 24152
* 112 23027
= 24154 1
* 17 9
* 112 23025
= 24157 1
+ 68 17
* 112 18
+ 24160 112
= 24161 1
+ 71 17
+ 430 148
+ 24164 112
= 24165 1
+ 70 17
+ 69 24167
+ 148 112
+ 430 24169
+ 430 1
= 24170 24171
mulS 17 1
law 24173
subst 22728 220 24167 24174 22730
refl 24168
law 24176
subst 24172 24167 220 24175 24177
+ 24164 1
+ 430 24095
= 24179 24180
+ 12818 5
+ 24182 1
+ 12818 8
= 24183 24184
all 24185
spec 23 69 2351
spec 24186 70 24187
spec 24181 17 24188
subst 24166 24168 24126 24178 24189
= 24161 3442
refl 24159
law 24192
subst 24191 68 71 2351 24193
subst 24162 24163 24126 24190 24194
mulS 17 8
law 24196
subst 24158 24159 24126 24195 24197
= 24154 335
refl 24125
law 24200
subst 24199 23012 9 23030 24201
subst 24155 24156 24126 24198 24202
intro 24203
gen 24204
mp 24129 24153 24205
gen 24206
gen 24207
mp 75 24124 24208
intro 24209
= 221 21758
imp 65 24211
all 24212
= 24011 48
ind 65
= 24017 1
* 0 5
= 1 24217
spec 49 1 2351
refl 48
law 24220
subst 24218 48 0 24219 24221
subst 24216 0 48 24222 24022
mp 24214 24215 24223
= 22808 1
= 24049 1
+ 64 5
= 1 14799
spec 62 1 2351
spec 61 5 24229
refl 21758
law 24231
subst 24228 21758 24227 24230 24232
= 24049 42
refl 24047
law 24235
subst 24234 59 64 2351 24236
subst 24226 24227 21758 24233 24237
subst 24225 24047 21758 24238 24054
intro 24239
gen 24240
mp 24213 24224 24241
gen 24242
mp 67 24210 24243
intro 24244
* 6 193
+ 221 193
= 24246 24247
imp 61 24248
all 24249
+ 24011 0
= 21881 24251
ind 61
= 21885 1
+ 24017 0
= 1 24255
add0 24011
law 24257
refl 24251
law 24259
subst 24256 24251 24011 24258 24260
subst 5601 24011 24251 24261 24025
subst 24254 0 24251 24262 21889
mp 24252 24253 24263
* 168 6
= 24265 1
+ 278 168
= 24267 1
+ 60 6
+ 69 5
+ 24270 168
= 24271 1
+ 60 5
s 24273
+ 24270 17
s 24275
= 24276 1
+ 24047 1
s 24278
+ 24049 5
s 24280
= 24281 1
+ 24047 193
+ 24049 6
= 24284 23244
refl 24283
law 24286
subst 24285 24047 221 24057 24287
= 1 24284
addS 24047 1
law 24290
subst 24289 24283 24279 24291 24287
subst 24282 24283 24247 24288 24292
= 24276 193
+ 24270 1
+ 24062 5
= 24295 24296
+ 523 1
+ 24171 5
= 24298 24299
all 24300
spec 29 59 2351
spec 24301 1 24302
spec 24297 5 24303
refl 24274
law 24305
subst 24294 24273 24278 24304 24306
subst 24277 24279 24247 24293 24307
addS 60 5
law 24309
subst 24272 24274 24247 24308 24310
= 24267 23248
subst 24312 58 60 2351 22005
subst 24268 24269 24247 24311 24313
mulS 6 1
law 24315
subst 24266 22003 24247 24314 24316
intro 24317
gen 24318
mp 24250 24264 24319
gen 24320
mp 63 24245 24321
intro 24322
* 51 193
= 24324 193
imp 56 24325
all 24326
* 51 0
= 24328 0
ind 56
mul0 51
law 24331
mp 24329 24330 24332
* 51 6
= 24334 1
+ 55 51
+ 244 51
= 24337 1
+ 55 0
s 24339
+ 244 0
s 24341
= 24342 1
s 55
= 245 193
refl 24344
law 24346
subst 24345 55 1 2351 24347
= 24342 193
add0 55
law 24350
refl 24340
law 24352
subst 24349 24339 55 24351 24353
subst 24343 24344 193 24348 24354
addS 55 0
law 24356
subst 24338 24340 193 24355 24357
mulS 51 1
law 24359
subst 24335 24336 193 24358 24360
intro 24361
gen 24362
mp 24327 24333 24363
mp 57 24323 24364
intro 24365
= 7379 1
+ 24011 1
+ 24017 5
= 24369 1
= 24369 13
refl 24368
law 24372
subst 24371 24011 0 24022 24373
subst 24370 2 1 23993 24374
mulS 1 0
law 24376
subst 24367 24368 1 24375 24377
gen 24378
mp 54 24366 24379
intro 24380
* 0 193
= 24382 0
imp 49 24383
all 24384
* 0 0
= 24386 0
ind 49
mul0 0
law 24389
mp 24387 24388 24390
* 0 6
= 24392 1
+ 48 0
+ 24217 0
= 24395 1
add0 48
law 24397
subst 24396 48 0 2351 24398
mulS 0 1
law 24400
subst 24393 24394 0 24399 24401
intro 24402
gen 24403
mp 24385 24391 24404
mp 50 24381 24405
intro 24406
= 113 25
imp 24408 6263
= 128 8
imp 24410 22741
all 24411
spec 40 17 2351
spec 24412 5 24413
spec 24409 1 24414
= 135 1
= 23301 1
spec 14 5 20243
subst 24417 13 8 24418 2351
subst 24416 42 8 24419 23337
mp 36 24415 24420
intro 24421
gen 24422
gen 24423
gen 24424
mp 47 24407 24425
intro 24426
+ 17 193
= 24428 23012
imp 24429 37
imp 38 24430
all 24431
= 7118 20247
imp 24433 104
ind 38
subst 23973 20247 1 20251 2351
subst 2349 7118 1 24436 23260
intro 24437
mp 24434 24435 24438
= 23296 9
inj 25 8
law 24441
+ 112 6
= 24443 1
subst 24444 23012 9 23030 2351
= 1 24443
addS 17 1
law 24447
refl 24428
law 24449
subst 24446 24428 23296 24448 24450
subst 23299 24428 9 24445 24451
mp 24440 24442 24452
mp 36 2351 24453
intro 24454
intro 24455
gen 24456
mp 24432 24439 24457
gen 24458
gen 24459
mp 41 24427 24460
intro 24461
+ 112 18
= 24463 1
+ 7450 5
= 24465 1
+ 17725 1
+ 17 112
+ 24468 1
= 24469 18409
spec 17675 17 17676
spec 24470 1 24471
= 24465 13
spec 3443 5 3444
refl 19
law 24475
subst 24473 18 17725 24474 24476
subst 24466 24467 31 24472 24477
= 1 24465
+ 7450 1
= 24480 18408
spec 3385 5 3386
spec 24481 1 24482
subst 24479 19 20 24483 24476
subst 24464 19 31 24478 24484
gen 24485
gen 24486
gen 24487
mp 35 24462 24488
intro 24489
+ 17 13
+ 135 17
= 1 24492
spec 3385 1 3386
spec 17674 5 24494
refl 26
law 24496
subst 24493 26 24491 24495 24497
= 24463 113
refl 20
law 24500
subst 24499 8 13 17954 24501
subst 24464 24491 26 24498 24502
subst 24466 20 26 24503 24483
gen 24504
gen 24505
gen 24506
mp 30 24490 24507
intro 24508
+ 18 193
+ 17 23012
= 24510 24511
imp 21 24512
all 24513
+ 8 0
+ 5 20247
= 24515 24516
ind 21
+ 18 0
= 24519 1
= 18 25
= 1 7118
refl 20247
law 24523
subst 24522 20247 1 20251 24524
subst 24521 1 20247 24525 6955
add0 8
law 24527
subst 24520 8 24516 24526 24528
mp 24517 24518 24529
+ 7450 6
= 24531 1
s 19
s 24465
= 24534 1
s 20
s 24463
= 24537 1
+ 17 9
+ 112 23025
= 24540 113
refl 24539
law 24542
subst 24541 9 23012 23033 24543
= 1 24540
addS 17 8
law 24546
subst 24545 24539 24536 24547 24543
subst 24538 24539 24511 24544 24548
= 24534 193
refl 24533
law 24551
subst 24550 19 20 2351 24552
subst 24535 24536 24511 24549 24553
addS 18 1
law 24555
subst 24532 24533 24511 24554 24556
intro 24557
gen 24558
mp 24514 24530 24559
gen 24560
gen 24561
mp 24 24509 24562
intro 24563
= 23012 20192
imp 14 24565
all 24566
= 20247 2
ind 14
= 1 11757
refl 2
law 24571
subst 24570 2 1 23993 24572
subst 23971 1 2 24573 20251
mp 24568 24569 24574
s 13
= 1 20195
spec 11 1 2351
spec 10 5 24578
subst 24577 20192 24576 24579 20263
= 23025 193
refl 9
law 24582
subst 24581 8 13 2351 24583
subst 23026 24576 20192 24580 24584
subst 23256 9 20192 24585 23030
intro 24586
gen 24587
mp 24567 24575 24588
gen 24589
mp 16 24564 24590
intro 24591
+ 6 193
s 23012
= 24593 24594
imp 10 24595
all 24596
+ 193 0
= 24598 20248
ind 10
+ 6 0
= 24601 1
subst 23198 1 20247 24525 23220
add0 193
law 24604
subst 24602 193 20248 24603 24605
mp 24599 24600 24606
+ 168 6
= 24608 1
s 7
s 20198
= 24611 1
s 9
s 23025
= 24614 193
refl 24613
law 24616
subst 24615 9 23012 23033 24617
= 24611 193
refl 24610
law 24620
subst 24619 7 9 2351 24621
subst 24612 24613 24594 24618 24622
addS 6 1
law 24624
subst 24609 24610 24594 24623 24625
intro 24626
gen 24627
mp 24597 24607 24628
gen 24629
mp 12 24592 24630
intro 24631
+ 0 193
= 24633 193
imp 3 24634
all 24635
+ 0 0
= 24637 0
ind 3
mp 24638 24639 7029
+ 0 6
= 24641 1
s 2
s 11757
= 24644 193
refl 24643
law 24646
subst 24645 2 1 2351 24647
addS 0 1
law 24649
subst 24642 24643 193 24648 24650
intro 24651
gen 24652
mp 24636 24640 24653
mp 4 24632 24654"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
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
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 5 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n1 + n3) = n0) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ (n0 + n3)) + n5) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = (n0 + n3)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = (n0 + n3)) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (n0 + n3)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (n0 + n3)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (n0 + n3)) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((n2 + n5) = n4) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n1 + n3) = n0) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n2) = n4))))))))))) → (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ (n0 + n3)) + n5) = n1)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (n0 + n3))) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = (n0 + n3)) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (n0 + n3))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (n0 + n3)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (n0 + n3)) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (∃ n5 : Nat, ((n2 + n5) = n4))))))))) :=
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
