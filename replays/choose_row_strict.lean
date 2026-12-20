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
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
+ 4 2
v n4
s 11
= 10 12
imp 13 6
all 14
imp 15 6
+ 12 2
= 17 4
imp 18 6
all 19
imp 20 6
v n1
= 22 0
imp 21 23
= 10 11
imp 25 6
all 26
imp 27 6
v n6
+ 29 4
v n7
= 30 31
s 1
+ 33 2
* 1 22
s 35
= 34 36
imp 37 6
all 38
imp 39 6
v n2
* 2 36
+ 42 1
= 41 43
imp 44 6
all 45
imp 46 6
imp 47 6
imp 40 48
imp 49 6
s 41
+ 51 2
v n12
= 52 53
imp 54 6
all 55
imp 56 6
s 22
+ 58 2
* 51 4
s 60
= 59 61
imp 62 6
all 63
imp 64 6
* 2 61
+ 66 22
= 11 67
imp 68 6
all 69
imp 70 6
imp 71 6
imp 65 72
imp 73 6
* 51 22
s 75
+ 76 2
s 51
* 78 4
s 79
= 77 80
imp 81 6
all 82
imp 83 6
* 2 80
+ 85 75
= 11 86
imp 87 6
all 88
imp 89 6
imp 90 6
imp 84 91
imp 92 6
imp 74 93
imp 57 94
all 95
all 96
v n5
s 98
+ 99 2
v n10
s 101
* 102 22
s 103
= 100 104
imp 105 6
all 106
imp 107 6
* 2 104
+ 109 98
= 41 110
imp 111 6
all 112
imp 113 6
imp 114 6
imp 108 115
imp 116 6
imp 117 6
imp 97 118
imp 119 6
imp 120 6
imp 50 121
imp 122 6
imp 123 6
all 124
imp 125 6
imp 126 6
all 127
imp 128 6
v n11
= 52 130
imp 131 6
all 132
imp 133 6
imp 134 94
all 135
all 136
v n9
s 138
* 139 22
s 140
= 17 141
imp 142 6
all 143
imp 144 6
* 2 141
+ 146 11
= 41 147
imp 148 6
all 149
imp 150 6
imp 151 6
imp 145 152
imp 153 6
imp 154 6
imp 137 155
imp 156 6
imp 157 6
imp 50 158
imp 159 6
imp 160 6
all 161
imp 162 6
imp 163 6
all 164
imp 165 6
v n8
= 52 167
imp 168 6
all 169
imp 170 6
imp 171 94
all 172
all 173
s 4
+ 175 2
s 29
* 177 22
s 178
= 176 179
imp 180 6
all 181
imp 182 6
* 2 179
+ 184 4
= 41 185
imp 186 6
all 187
imp 188 6
imp 189 6
imp 183 190
imp 191 6
imp 192 6
imp 174 193
imp 194 6
imp 195 6
imp 50 196
imp 197 6
imp 198 6
all 199
imp 200 6
imp 201 6
all 202
imp 203 6
* 22 2
* 205 98
= 206 41
imp 207 6
imp 204 208
imp 209 6
imp 210 6
imp 166 211
imp 212 6
imp 213 6
imp 129 214
imp 215 6
imp 216 6
imp 32 217
imp 218 6
imp 219 6
all 220
imp 221 6
imp 222 6
all 223
imp 224 6
imp 225 6
all 226
imp 227 6
imp 228 6
all 229
imp 230 6
imp 28 231
imp 232 6
imp 24 233
imp 234 6
s 12
+ 236 2
= 237 4
imp 238 6
all 239
imp 240 6
= 2 0
imp 241 242
s 31
= 30 244
s 53
= 52 246
imp 247 6
all 248
imp 249 6
imp 250 94
all 251
all 252
s 102
* 254 22
s 255
= 100 256
imp 257 6
all 258
imp 259 6
* 2 256
+ 261 98
= 41 262
imp 263 6
all 264
imp 265 6
imp 266 6
imp 260 267
imp 268 6
imp 269 6
imp 253 270
imp 271 6
imp 272 6
imp 50 273
imp 274 6
imp 275 6
all 276
imp 277 6
imp 278 6
all 279
imp 280 6
* 205 11
= 282 41
imp 283 6
imp 204 284
imp 285 6
imp 286 6
imp 166 287
imp 288 6
imp 289 6
imp 281 290
imp 291 6
imp 292 6
imp 245 293
imp 294 6
imp 295 6
all 296
imp 297 6
imp 298 6
all 299
imp 300 6
imp 301 6
all 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 16 307
imp 308 6
imp 243 309
imp 310 6
= 52 22
imp 312 6
all 313
imp 314 6
imp 311 315
imp 235 316
imp 16 317
imp 9 318
all 319
all 320
all 321
all 322"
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
s 133
+ 2043 1
= 2044 135
imp 2045 89
all 2046
imp 2047 89
imp 108 2048
imp 1765 2049
all 2050
all 2051
all 2052
all 2053
imp 1756 235
imp 598 2055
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
= 112 193
imp 2101 89
all 2102
hyp
spec 236 17 2104
mp 716 2105 2104
+ 383 1
= 2107 17
imp 2108 89
all 2109
imp 2110 89
imp 2111 191
= 25 382
imp 2113 89
all 2114
imp 2115 89
= 1033 334
= 304 1159
imp 2118 89
all 2119
imp 2120 89
+ 1164 241
= 17 2122
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
imp 2121 2127
imp 2128 89
imp 2129 89
imp 1155 2130
imp 2131 89
imp 2132 89
imp 259 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 1735
imp 2142 89
imp 2143 89
imp 2117 2144
imp 2145 89
imp 2146 89
all 2147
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
imp 2116 2158
imp 2159 89
imp 2112 2160
imp 2161 89
imp 2162 89
all 2163
= 1097 17
imp 2165 89
all 2166
imp 2167 89
imp 2168 191
= 25 344
imp 2170 89
all 2171
imp 2172 89
= 1033 260
imp 1147 1735
imp 2175 89
imp 2176 89
imp 2174 2177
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
imp 2173 2191
imp 2192 89
imp 2169 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
spec 2041 127 2104
spec 2198 1 2199
+ 0 127
s 2201
+ 2202 1
= 2203 112
imp 2204 89
all 2205
imp 2206 89
= 343 2202
imp 2208 89
all 2209
imp 2210 89
+ 0 241
s 2212
= 304 2213
imp 2214 89
all 2215
imp 2216 89
+ 2213 1
= 2218 5
imp 2219 89
all 2220
imp 2221 89
= 304 5
imp 2223 89
all 2224
imp 2225 89
imp 2222 2226
imp 2217 2227
= 2107 5
imp 2229 89
all 2230
imp 2231 89
imp 108 2232
imp 2111 2233
all 2234
s 1233
spec 125 380 2104
spec 2235 2236 2237
spec 2228 17 2238
= 380 2236
= 342 1
imp 2241 2226
spec 110 380 2104
spec 2242 2236 2243
+ 51 112
= 1 2202
= 2202 1
+ 112 51
+ 1 127
= 128 2249
spec 15 112 2104
spec 2250 51 2251
+ 127 51
= 1 2253
= 2253 1
+ 112 0
s 2256
+ 127 0
s 2258
= 2259 193
add0 112
law 2261
refl 2257
law 2263
subst 2260 2256 112 2262 2264
addS 112 0
law 2266
subst 2255 2257 380 2265 2267
refl 2248
law 2269
subst 2254 2248 380 2268 2270
= 2202 193
spec 3 112 2104
refl 2236
law 2274
subst 2272 1233 112 2273 2275
subst 2247 380 2248 2271 2276
subst 2247 2248 2245 2252 2277
subst 2246 2236 2245 2278 2275
subst 2241 2248 2245 2252 2271
subst 2241 2245 2236 2279 2280
mp 2240 2244 2281
mp 2211 2239 2282
+ 5 127
+ 2284 1
= 2285 112
imp 2286 89
all 2287
imp 2288 89
= 2203 2284
imp 2290 89
all 2291
imp 2292 89
+ 17 241
= 2218 2294
imp 2295 89
all 2296
imp 2297 89
+ 2294 1
= 2299 5
imp 2300 89
all 2301
imp 2302 89
imp 2303 2222
imp 2298 2304
+ 0 382
s 2306
+ 2307 1
= 2308 17
imp 2309 89
all 2310
imp 2311 89
= 2308 5
imp 2313 89
all 2314
imp 2315 89
imp 108 2316
imp 2312 2317
all 2318
+ 1 112
spec 125 2236 2104
spec 2319 2320 2321
spec 2305 17 2322
= 128 127
imp 2324 89
all 2325
imp 2326 89
+ 241 1
= 2328 5
imp 2329 89
all 2330
imp 2331 89
= 2218 18
imp 2333 89
all 2334
imp 2335 89
imp 2332 2336
imp 471 2337
+ 0 17
s 2339
+ 2340 1
= 2341 135
imp 2342 89
all 2343
imp 2344 89
imp 108 2345
imp 716 2346
all 2347
all 2348
spec 2053 0 2104
spec 2349 1 2350
spec 2348 112 2351
spec 2338 112 2352
= 113 344
imp 2354 89
all 2355
imp 2356 89
= 1097 112
imp 2358 89
all 2359
imp 2360 89
imp 2361 191
= 1771 260
imp 1147 1848
imp 2364 89
imp 2365 89
imp 2363 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2357 2380
imp 2381 89
imp 2362 2382
imp 2383 89
imp 2384 235
imp 2357 2385
= 25 305
imp 2387 89
all 2388
imp 2389 89
+ 306 1
= 2391 17
imp 2392 89
all 2393
imp 2394 89
imp 2395 191
= 1033 1035
v n16
= 169 2398
imp 2399 89
all 2400
imp 2401 89
imp 2402 299
all 2403
all 2404
s 1148
* 2406 5
s 2407
= 304 2408
imp 2409 89
all 2410
imp 2411 89
* 1 2408
+ 2413 241
= 17 2414
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
imp 2412 2419
imp 2420 89
imp 2421 89
imp 2405 2422
imp 2423 89
imp 2424 89
imp 259 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 1735
imp 2434 89
imp 2435 89
imp 2397 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2390 2450
imp 2451 89
imp 2396 2452
imp 2453 89
imp 2454 235
imp 2390 2455
all 2456
spec 2058 241 2104
spec 2457 5 2458
spec 2386 1 2459
= 381 6
imp 2461 89
all 2462
imp 2463 89
imp 2464 121
spec 494 5 2104
spec 2465 241 2466
= 8 345
imp 2468 89
all 2469
imp 2470 89
subst 2471 127 6 2104 2104
mp 991 2467 2472
mp 2116 2460 2473
mp 2162 2474 2104
mp 235 2353 2475
spec 92 112 2104
mp 2327 2476 2477
mp 2293 2323 2478
= 2320 17
= 2284 1
imp 2481 2303
spec 110 2320 2104
spec 2482 17 2483
= 1 112
= 2107 168
imp 2486 89
all 2487
imp 2488 89
= 112 0
imp 2489 2490
+ 303 112
= 2492 334
= 169 1511
imp 2494 89
all 2495
imp 2496 89
imp 2497 299
all 2498
all 2499
s 306
* 2501 5
s 2502
= 343 2503
imp 2504 89
all 2505
imp 2506 89
* 1 2503
+ 2508 127
= 17 2509
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 2507 2514
imp 2515 89
imp 2516 89
imp 2500 2517
imp 2518 89
imp 2519 89
imp 259 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
* 59 344
= 2529 17
imp 2530 89
imp 410 2531
imp 2532 89
imp 2533 89
imp 2528 2534
imp 2535 89
imp 2536 89
imp 2141 2537
imp 2538 89
imp 2539 89
imp 2493 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 900 2554
imp 2555 89
imp 2491 2556
imp 2557 89
s 383
+ 2559 1
= 2560 168
imp 2561 89
all 2562
imp 2563 89
imp 2564 2060
= 2492 1043
= 169 2406
imp 2567 89
all 2568
imp 2569 89
imp 2570 299
all 2571
all 2572
s 1157
* 2574 5
s 2575
= 304 2576
imp 2577 89
all 2578
imp 2579 89
* 1 2576
+ 2581 241
= 17 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2580 2587
imp 2588 89
imp 2589 89
imp 2573 2590
imp 2591 89
imp 2592 89
imp 259 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2528 2067
imp 2602 89
imp 2603 89
imp 2601 2604
imp 2605 89
imp 2606 89
imp 2566 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 991 2621
imp 2622 89
imp 2565 2623
imp 2624 89
s 345
+ 2626 1
= 2627 380
imp 2628 89
all 2629
imp 2630 89
imp 2631 2490
= 381 345
imp 2633 89
all 2634
imp 2635 89
= 1912 1511
s 1111
= 169 2638
imp 2639 89
all 2640
imp 2641 89
imp 2642 299
all 2643
all 2644
s 1120
* 2646 5
s 2647
= 304 2648
imp 2649 89
all 2650
imp 2651 89
* 1 2648
+ 2653 241
= 17 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 2652 2659
imp 2660 89
imp 2661 89
imp 2645 2662
imp 2663 89
imp 2664 89
imp 259 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 1948 2534
imp 2674 89
imp 2675 89
imp 2673 2676
imp 2677 89
imp 2678 89
imp 2637 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2636 2693
imp 2694 89
imp 2632 2695
imp 2696 89
imp 2361 1461
imp 1147 1823
imp 2699 89
imp 2700 89
imp 2363 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2357 2715
imp 2716 89
imp 2698 2717
imp 2718 89
= 1097 380
imp 2720 89
all 2721
imp 2722 89
imp 2723 191
= 381 344
imp 2725 89
all 2726
imp 2727 89
= 1912 260
imp 1147 1951
imp 2730 89
imp 2731 89
imp 2729 2732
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
imp 2743 89
all 2744
imp 2745 89
imp 2728 2746
imp 2747 89
imp 2724 2748
imp 2749 89
= 112 8
imp 2750 2751
imp 2719 2752
imp 2697 2753
+ 2501 1
= 2755 342
imp 2756 89
all 2757
imp 2758 89
imp 2759 1102
= 343 306
imp 2761 89
all 2762
imp 2763 89
= 1578 1476
s 2398
= 169 2766
imp 2767 89
all 2768
imp 2769 89
imp 2770 299
all 2771
all 2772
s 2406
* 2774 5
s 2775
= 304 2776
imp 2777 89
all 2778
imp 2779 89
* 1 2776
+ 2781 241
= 17 2782
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
imp 2780 2787
imp 2788 89
imp 2789 89
imp 2773 2790
imp 2791 89
imp 2792 89
imp 259 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 1614 1190
imp 2802 89
imp 2803 89
imp 2801 2804
imp 2805 89
imp 2806 89
imp 2765 2807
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
imp 2764 2821
imp 2822 89
imp 2760 2823
imp 2824 89
= 2391 127
imp 2826 89
all 2827
imp 2828 89
imp 2829 1461
= 128 305
imp 2831 89
all 2832
imp 2833 89
= 1467 1035
imp 2433 1547
imp 2836 89
imp 2837 89
imp 2835 2838
imp 2839 89
imp 2840 89
all 2841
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
imp 2834 2852
imp 2853 89
imp 2830 2854
imp 2855 89
= 2391 342
imp 2857 89
all 2858
imp 2859 89
imp 2860 191
= 343 305
imp 2862 89
all 2863
imp 2864 89
= 1578 1035
imp 2433 1621
imp 2867 89
imp 2868 89
imp 2866 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2865 2883
imp 2884 89
imp 2861 2885
imp 2886 89
= 127 8
imp 2887 2888
imp 2856 2889
imp 2825 2890
all 2891
+ 1921 1
= 2893 303
imp 2894 89
all 2895
imp 2896 89
imp 2897 2060
= 304 1043
imp 2899 89
all 2900
imp 2901 89
+ 306 112
= 2903 1157
v n17
s 2905
= 169 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 299
all 2911
all 2912
s 2638
* 2914 5
s 2915
= 304 2916
imp 2917 89
all 2918
imp 2919 89
* 1 2916
+ 2921 241
= 17 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
imp 2920 2927
imp 2928 89
imp 2929 89
imp 2913 2930
imp 2931 89
imp 2932 89
imp 259 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
= 343 1660
imp 2942 89
all 2943
imp 2944 89
+ 1665 127
= 17 2946
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
imp 2945 2951
imp 2952 89
imp 2953 89
imp 1657 2954
imp 2955 89
imp 2956 89
imp 259 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2965 2067
imp 2966 89
imp 2967 89
imp 2941 2968
imp 2969 89
imp 2970 89
imp 2904 2971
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
imp 2982 89
all 2983
imp 2984 89
imp 2902 2985
imp 2986 89
imp 2898 2987
imp 2988 89
+ 1043 1
= 2990 241
imp 2991 89
all 2992
imp 2993 89
imp 2994 1461
= 2328 334
imp 2996 89
all 2997
imp 2998 89
+ 305 112
= 3000 1156
= 169 2905
imp 3002 89
all 3003
imp 3004 89
imp 3005 299
all 3006
all 3007
* 2638 5
s 3009
= 304 3010
imp 3011 89
all 3012
imp 3013 89
* 1 3010
+ 3015 241
= 17 3016
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
imp 3014 3021
imp 3022 89
imp 3023 89
imp 3008 3024
imp 3025 89
imp 3026 89
imp 259 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
= 343 1478
imp 3036 89
all 3037
imp 3038 89
+ 1483 127
= 17 3040
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
imp 3039 3045
imp 3046 89
imp 3047 89
imp 1475 3048
imp 3049 89
imp 3050 89
imp 259 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 1544
imp 3060 89
imp 3061 89
imp 3035 3062
imp 3063 89
imp 3064 89
imp 3001 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 2999 3079
imp 3080 89
imp 2995 3081
imp 3082 89
= 2990 303
imp 3084 89
all 3085
imp 3086 89
imp 3087 191
= 304 334
imp 3089 89
all 3090
imp 3091 89
= 2903 1156
imp 2965 1618
imp 3094 89
imp 3095 89
imp 3035 3096
imp 3097 89
imp 3098 89
imp 3093 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3092 3113
imp 3114 89
imp 3088 3115
imp 3116 89
imp 3117 2092
imp 3083 3118
imp 2989 3119
all 3120
all 3121
+ 1587 1
= 3123 342
imp 3124 89
all 3125
imp 3126 89
imp 3127 2060
= 343 1511
imp 3129 89
all 3130
imp 3131 89
= 1578 1120
v n18
s 3134
= 169 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 299
all 3140
all 3141
s 2766
* 3143 5
s 3144
= 304 3145
imp 3146 89
all 3147
imp 3148 89
* 1 3145
+ 3150 241
= 17 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3149 3156
imp 3157 89
imp 3158 89
imp 3142 3159
imp 3160 89
imp 3161 89
imp 259 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 2070
imp 3171 89
imp 3172 89
imp 3133 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3132 3187
imp 3188 89
imp 3128 3189
imp 3190 89
+ 1511 1
= 3192 127
imp 3193 89
all 3194
imp 3195 89
imp 3196 1461
= 128 260
imp 3198 89
all 3199
imp 3200 89
= 1467 1119
= 169 3134
imp 3203 89
all 3204
imp 3205 89
imp 3206 299
all 3207
all 3208
* 2766 5
s 3210
= 304 3211
imp 3212 89
all 3213
imp 3214 89
* 1 3211
+ 3216 241
= 17 3217
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 3215 3222
imp 3223 89
imp 3224 89
imp 3209 3225
imp 3226 89
imp 3227 89
imp 259 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 1547
imp 3237 89
imp 3238 89
imp 3202 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3201 3253
imp 3254 89
imp 3197 3255
imp 3256 89
= 3192 342
imp 3258 89
all 3259
imp 3260 89
imp 3261 191
= 343 260
imp 3263 89
all 3264
imp 3265 89
= 1578 1119
imp 3236 1621
imp 3268 89
imp 3269 89
imp 3267 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3266 3284
imp 3285 89
imp 3262 3286
imp 3287 89
imp 3288 2092
imp 3257 3289
imp 3191 3290
all 3291
all 3292
all 3293
spec 2099 241 2104
spec 3294 5 3295
spec 3122 17 3296
spec 2892 1 3297
spec 2754 112 3298
= 2627 5
imp 3300 89
all 3301
imp 3302 89
imp 3303 2490
= 240 1511
imp 372 2534
imp 3306 89
imp 3307 89
imp 2673 3308
imp 3309 89
imp 3310 89
imp 3305 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 2471 3325
imp 3326 89
imp 3304 3327
imp 3328 89
subst 3329 127 6 2104 2104
mp 2625 3299 3330
mp 2162 3331 2104
= 1097 5
imp 3333 89
all 3334
imp 3335 89
imp 3336 1102
= 8 344
imp 3338 89
all 3339
imp 3340 89
= 240 260
imp 372 1190
imp 3343 89
imp 3344 89
imp 1147 3345
imp 3346 89
imp 3347 89
imp 3342 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3341 3362
imp 3363 89
imp 3337 3364
imp 3365 89
subst 3366 127 6 2104 2104
mp 2558 3332 3367
refl 17
law 3369
subst 2485 17 2320 3368 3370
mp 2480 2484 3371
mp 2289 2479 3372
mp 2207 2283 3373
mp 1765 2104 3374
intro 3375
gen 3376
mp 2164 2200 3377
intro 3378
dne 3379
mp 1731 2104 3380
intro 3381
gen 3382
mp 2103 2106 3383
intro 3384
dne 3385
intro 3386
intro 3387
intro 3388
intro 3389
gen 3390
gen 3391
gen 3392
gen 3393
intro 3394
= 2560 303
imp 3396 89
all 3397
imp 3398 89
imp 3399 2490
= 304 383
imp 3401 89
all 3402
imp 3403 89
= 2903 1043
imp 2965 2534
imp 3406 89
imp 3407 89
imp 2601 3408
imp 3409 89
imp 3410 89
imp 3405 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3404 3425
imp 3426 89
imp 3400 3427
imp 3428 89
imp 3399 191
imp 2601 3096
imp 3431 89
imp 3432 89
imp 3405 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3404 3447
imp 3448 89
imp 3430 3449
imp 3450 89
= 112 1
imp 3451 3452
imp 3429 3453
= 2627 383
imp 3455 89
all 3456
imp 3457 89
imp 3458 1461
= 2107 345
imp 3460 89
all 3461
imp 3462 89
+ 1043 112
= 3464 1511
= 343 2576
imp 3466 89
all 3467
imp 3468 89
+ 2581 127
= 17 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 3469 3475
imp 3476 89
imp 3477 89
imp 2573 3478
imp 3479 89
imp 3480 89
imp 259 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 1544
imp 3490 89
imp 3491 89
imp 2673 3492
imp 3493 89
imp 3494 89
imp 3465 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3463 3509
imp 3510 89
imp 3459 3511
imp 3512 89
imp 3458 191
imp 3489 1618
imp 3515 89
imp 3516 89
imp 2673 3517
imp 3518 89
imp 3519 89
imp 3465 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3463 3534
imp 3535 89
imp 3514 3536
imp 3537 89
imp 3538 104
imp 3513 3539
all 3540
= 2755 112
imp 3542 89
all 3543
imp 3544 89
imp 3545 1461
= 113 306
imp 3547 89
all 3548
imp 3549 89
= 1771 1476
imp 2801 1823
imp 3552 89
imp 3553 89
imp 3551 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3550 3568
imp 3569 89
imp 3546 3570
imp 3571 89
imp 3545 191
imp 2801 1848
imp 3574 89
imp 3575 89
imp 3551 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3550 3590
imp 3591 89
imp 3573 3592
imp 3593 89
imp 3594 104
imp 3572 3595
all 3596
all 3597
spec 1874 342 2104
spec 3598 380 3599
spec 3541 17 3600
spec 3454 8 3601
mp 2091 3602 2104
= 2107 241
imp 3604 89
all 3605
imp 3606 89
imp 3607 2060
= 2328 382
imp 3609 89
all 3610
imp 3611 89
= 3000 334
imp 3059 2067
imp 3614 89
imp 3615 89
imp 2141 3616
imp 3617 89
imp 3618 89
imp 3613 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3612 3633
imp 3634 89
imp 3608 3635
imp 3636 89
= 2107 303
imp 3638 89
all 3639
imp 3640 89
imp 3641 191
= 304 382
imp 3643 89
all 3644
imp 3645 89
= 2903 334
imp 2141 3096
imp 3648 89
imp 3649 89
imp 3647 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3646 3664
imp 3665 89
imp 3642 3666
imp 3667 89
= 25 0
imp 3399 3669
+ 382 127
* 59 3671
= 3672 17
imp 3673 89
imp 410 3674
imp 3675 89
imp 3676 89
imp 2965 3677
imp 3678 89
imp 3679 89
imp 2601 3680
imp 3681 89
imp 3682 89
imp 3405 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3404 3697
imp 3698 89
imp 3670 3699
imp 3700 89
imp 3668 3701
imp 3637 3702
imp 1101 1461
imp 1184 1544
imp 3705 89
imp 3706 89
imp 1147 3707
imp 3708 89
imp 3709 89
imp 1110 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 1108 3724
imp 3725 89
imp 3704 3726
imp 3727 89
= 1097 383
imp 3729 89
all 3730
imp 3731 89
imp 3732 191
= 2107 344
imp 3734 89
all 3735
imp 3736 89
= 3464 260
imp 1147 3517
imp 3739 89
imp 3740 89
imp 3738 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3737 3755
imp 3756 89
imp 3733 3757
imp 3758 89
imp 3458 216
imp 3489 1692
imp 3761 89
imp 3762 89
imp 2673 3763
imp 3764 89
imp 3765 89
imp 3465 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3463 3780
imp 3781 89
imp 3760 3782
imp 3783 89
imp 3759 3784
imp 3728 3785
all 3786
= 2391 112
imp 3788 89
all 3789
imp 3790 89
imp 3791 1461
= 113 305
imp 3793 89
all 3794
imp 3795 89
= 1771 1035
imp 2433 1823
imp 3798 89
imp 3799 89
imp 3797 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3796 3814
imp 3815 89
imp 3792 3816
imp 3817 89
= 2391 380
imp 3819 89
all 3820
imp 3821 89
imp 3822 191
= 381 305
imp 3824 89
all 3825
imp 3826 89
= 1912 1035
imp 2433 1951
imp 3829 89
imp 3830 89
imp 3828 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3827 3845
imp 3846 89
imp 3823 3847
imp 3848 89
= 2755 380
imp 3850 89
all 3851
imp 3852 89
imp 3853 216
= 381 306
imp 3855 89
all 3856
imp 3857 89
= 1912 1476
imp 2801 2010
imp 3860 89
imp 3861 89
imp 3859 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3858 3876
imp 3877 89
imp 3854 3878
imp 3879 89
imp 3849 3880
imp 3818 3881
all 3882
all 3883
spec 2036 127 2104
spec 3884 112 3885
spec 3787 5 3886
spec 3703 1 3887
mp 1568 3888 2104
mp 1642 3889 2104
mp 1716 3603 3890
intro 3891
intro 3892
intro 3893
gen 3894
gen 3895
gen 3896
gen 3897
gen 3898
mp 2100 3395 3899
intro 3900
= 381 347
imp 3902 89
all 3903
imp 3904 89
+ 352 112
= 17 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3905 3911
imp 3912 89
imp 3913 89
imp 341 3914
imp 3915 89
imp 3916 89
imp 259 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
spec 1031 112 2104
imp 410 89
all 3929
spec 1031 17 2104
= 231 241
imp 3932 89
all 3933
imp 3934 89
= 0 127
imp 3936 89
= 2 241
imp 3938 89
all 3939
imp 3940 89
= 0 1
imp 3942 89
imp 3943 235
imp 97 3944
spec 210 0 2104
spec 3945 127 3946
spec 97 127 2104
mp 3941 3947 3948
= 0 17
imp 235 3943
spec 189 0 2104
spec 3951 17 3952
= 381 1513
imp 3954 89
all 3955
imp 3956 89
+ 1518 112
= 17 3958
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
imp 3957 3963
imp 3964 89
imp 3965 89
imp 1510 3966
imp 3967 89
imp 3968 89
imp 259 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 235
spec 1726 382 2104
spec 3978 17 3979
mp 1070 3980 2104
mp 716 3953 3981
subst 2485 17 0 2104 3370
mp 3950 3982 3983
intro 3984
= 82 0
= 1 241
refl 127
law 3988
subst 3987 127 0 2104 3989
* 69 0
= 3991 1
* 64 0
mul0 64
law 3994
* 1 0
= 3991 3996
* 1 17
= 70 3998
spec 66 5 2104
spec 3999 1 4000
refl 411
law 4002
subst 3997 59 64 4001 4003
subst 3992 3993 0 3995 4004
subst 3986 0 127 3990 4005
* 69 241
= 1 4007
= 2391 344
imp 4009 89
all 4010
imp 4011 89
= 241 0
imp 4012 4013
+ 344 1
= 4015 305
imp 4016 89
all 4017
imp 4018 89
+ 260 112
= 4020 1035
= 343 1122
imp 4022 89
all 4023
imp 4024 89
+ 1127 127
= 17 4026
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
imp 4025 4031
imp 4032 89
imp 4033 89
imp 1118 4034
imp 4035 89
imp 4036 89
imp 259 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
* 59 334
= 4046 17
imp 4047 89
imp 410 4048
imp 4049 89
imp 4050 89
imp 4045 4051
imp 4052 89
imp 4053 89
imp 2433 4054
imp 4055 89
imp 4056 89
imp 4021 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4019 4071
imp 4072 89
imp 4014 4073
imp 4074 89
= 3671 344
= 2107 1513
imp 4077 89
all 4078
imp 4079 89
+ 1518 382
= 17 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4080 4086
imp 4087 89
imp 4088 89
imp 1510 4089
imp 4090 89
imp 4091 89
imp 259 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
* 70 241
= 4101 112
imp 3925 4102
imp 1070 4103
imp 4100 4104
imp 4076 4105
imp 4075 4106
= 2990 305
imp 4108 89
all 4109
imp 4110 89
= 382 0
imp 4111 4112
+ 305 1
= 4114 334
imp 4115 89
all 4116
imp 4117 89
+ 1035 112
= 4119 1156
= 343 2408
imp 4121 89
all 4122
imp 4123 89
+ 2413 127
= 17 4125
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 4124 4130
imp 4131 89
imp 4132 89
imp 2405 4133
imp 4134 89
imp 4135 89
imp 259 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
* 59 260
= 4145 17
imp 4146 89
imp 410 4147
imp 4148 89
imp 4149 89
imp 4144 4150
imp 4151 89
imp 4152 89
imp 3035 4153
imp 4154 89
imp 4155 89
imp 4120 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4118 4170
imp 4171 89
imp 4113 4172
imp 4173 89
+ 344 241
= 4175 305
= 1097 1478
imp 4177 89
all 4178
imp 4179 89
+ 1483 344
= 17 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
imp 4180 4186
imp 4187 89
imp 4188 89
imp 1475 4189
imp 4190 89
imp 4191 89
imp 259 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
= 381 308
imp 4201 89
all 4202
imp 4203 89
+ 313 112
= 17 4205
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
imp 4204 4210
imp 4211 89
imp 4212 89
imp 302 4213
imp 4214 89
imp 4215 89
imp 259 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
= 2062 127
imp 4224 4225
imp 1538 4226
imp 4200 4227
imp 4176 4228
imp 4174 4229
all 4230
= 3192 334
imp 4232 89
all 4233
imp 4234 89
= 344 0
imp 4235 4236
+ 334 1
= 4238 260
imp 4239 89
all 4240
imp 4241 89
+ 1156 112
= 4243 1119
= 343 3010
imp 4245 89
all 4246
imp 4247 89
+ 3015 127
= 17 4249
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
imp 4248 4254
imp 4255 89
imp 4256 89
imp 3008 4257
imp 4258 89
imp 4259 89
imp 259 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
* 59 1035
= 4269 17
imp 4270 89
imp 410 4271
imp 4272 89
imp 4273 89
imp 4268 4274
imp 4275 89
imp 4276 89
imp 3236 4277
imp 4278 89
imp 4279 89
imp 4244 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4242 4294
imp 4295 89
imp 4237 4296
imp 4297 89
+ 305 382
= 4299 334
= 381 1045
imp 4301 89
all 4302
imp 4303 89
+ 1050 112
= 17 4305
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
imp 4304 4310
imp 4311 89
imp 4312 89
imp 1042 4313
imp 4314 89
imp 4315 89
imp 259 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 2530
imp 3059 4325
imp 2141 4326
imp 4300 4327
imp 4298 4328
all 4329
all 4330
+ 1476 1
= 4332 260
imp 4333 89
all 4334
imp 4335 89
= 305 0
imp 4336 4337
+ 260 1
= 4339 1035
imp 4340 89
all 4341
imp 4342 89
+ 1119 112
= 4344 1148
v n19
= 169 4346
imp 4347 89
all 4348
imp 4349 89
imp 4350 299
all 4351
all 4352
* 2906 5
s 4354
= 304 4355
imp 4356 89
all 4357
imp 4358 89
* 1 4355
+ 4360 241
= 17 4361
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
imp 4359 4366
imp 4367 89
imp 4368 89
imp 4353 4369
imp 4370 89
imp 4371 89
imp 259 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
= 343 3211
imp 4381 89
all 4382
imp 4383 89
+ 3216 127
= 17 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 4384 4390
imp 4391 89
imp 4392 89
imp 3209 4393
imp 4394 89
imp 4395 89
imp 259 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
* 59 1156
= 4405 17
imp 4406 89
imp 410 4407
imp 4408 89
imp 4409 89
imp 4404 4410
imp 4411 89
imp 4412 89
imp 4380 4413
imp 4414 89
imp 4415 89
imp 4345 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4343 4430
imp 4431 89
imp 4338 4432
imp 4433 89
imp 410 1186
imp 1184 4435
imp 1147 4436
imp 1110 4437
imp 4434 4438
all 4439
all 4440
all 4441
+ 1157 1
= 4443 1035
imp 4444 89
all 4445
imp 4446 89
imp 4447 1102
+ 1035 1
= 4449 1156
imp 4450 89
all 4451
imp 4452 89
+ 1148 112
= 4454 1111
v n20
= 169 4456
imp 4457 89
all 4458
imp 4459 89
imp 4460 299
all 4461
all 4462
* 3135 5
s 4464
= 304 4465
imp 4466 89
all 4467
imp 4468 89
* 1 4465
+ 4470 241
= 17 4471
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 4469 4476
imp 4477 89
imp 4478 89
imp 4463 4479
imp 4480 89
imp 4481 89
imp 259 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
= 343 4355
imp 4491 89
all 4492
imp 4493 89
+ 4360 127
= 17 4495
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
imp 4494 4500
imp 4501 89
imp 4502 89
imp 4353 4503
imp 4504 89
imp 4505 89
imp 259 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 1190
imp 4515 89
imp 4516 89
imp 4490 4517
imp 4518 89
imp 4519 89
imp 4455 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4453 4534
imp 4535 89
imp 4448 4536
imp 4537 89
imp 4045 1443
imp 2433 4539
imp 4021 4540
imp 4538 4541
all 4542
all 4543
all 4544
all 4545
+ 1120 1
= 4547 382
imp 4548 89
all 4549
imp 4550 89
imp 4551 1102
= 1104 1119
imp 4553 89
all 4554
imp 4555 89
= 1109 2398
v n21
= 169 4558
imp 4559 89
all 4560
imp 4561 89
imp 4562 299
all 4563
all 4564
s 4346
* 4566 5
s 4567
= 304 4568
imp 4569 89
all 4570
imp 4571 89
* 1 4568
+ 4573 241
= 17 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 4572 4579
imp 4580 89
imp 4581 89
imp 4565 4582
imp 4583 89
imp 4584 89
imp 259 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 1193
imp 4594 89
imp 4595 89
imp 4557 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4556 4610
imp 4611 89
imp 4552 4612
imp 4613 89
= 1033 1156
imp 3035 1444
imp 4615 4616
imp 4614 4617
all 4618
all 4619
all 4620
all 4621
all 4622
spec 1453 382 2104
spec 4623 241 4624
spec 4546 127 4625
spec 4442 112 4626
spec 4331 17 4627
spec 4231 5 4628
spec 4107 1 4629
mp 1214 4630 2104
mp 1034 4631 2104
mp 1070 4632 2104
mp 1094 4633 2104
mp 410 4634 2104
refl 1095
law 4636
subst 4008 1095 17 4635 4637
subst 3452 1095 0 4006 4638
mp 2060 3985 4639
intro 4640
refl 0
law 4642
subst 191 0 127 2104 4643
mp 1102 4641 4644
intro 4645
mp 3937 3949 4646
mp 3935 2104 4647
intro 4648
gen 4649
mp 3930 3931 4650
intro 4651
dne 4652
mp 583 2104 4653
intro 4654
gen 4655
mp 3927 3928 4656
intro 4657
dne 4658
mp 716 2104 4659
intro 4660
gen 4661
mp 3927 3928 4662
intro 4663
dne 4664
mp 471 2104 4665
intro 4666
gen 4667
mp 597 2104 4668
intro 4669
dne 4670
intro 4671
intro 4672
gen 4673
gen 4674
gen 4675
mp 2059 3901 4676
intro 4677
+ 342 17
+ 4679 1
= 4680 135
imp 4681 89
all 4682
imp 4683 89
= 2044 4679
imp 4685 89
all 4686
imp 4687 89
s 1033
+ 4689 1
= 4690 2492
imp 4691 89
all 4692
imp 4693 89
+ 2492 1
= 4695 5
imp 4696 89
all 4697
imp 4698 89
= 4690 5
imp 4700 89
all 4701
imp 4702 89
imp 4699 4703
imp 4694 4704
s 3671
+ 4706 1
= 4707 17
imp 4708 89
all 4709
imp 4710 89
= 4707 5
imp 4712 89
all 4713
imp 4714 89
imp 108 4715
imp 4711 4716
all 4717
+ 380 5
s 135
spec 125 4720 2104
spec 4718 4719 4721
spec 4705 25 4722
= 4720 4719
= 2043 1
imp 4725 4703
spec 110 4720 2104
spec 4726 4719 4727
= 1 4679
s 128
= 343 4730
spec 11 112 2104
spec 4731 5 4732
refl 4719
law 4734
subst 4729 4719 4720 4733 4735
mp 4724 4728 4736
mp 4688 4723 4737
+ 127 5
= 4695 4739
imp 4740 89
all 4741
imp 4742 89
imp 121 4743
imp 1460 4744
+ 383 17
+ 4746 1
= 4747 698
imp 4748 89
all 4749
imp 4750 89
imp 108 4751
imp 3607 4752
all 4753
+ 345 17
+ 4755 1
= 4756 135
imp 4757 89
all 4758
imp 4759 89
imp 108 4760
imp 2361 4761
all 4762
all 4763
spec 144 380 2104
spec 4764 17 4765
spec 4754 5 4766
spec 4745 1 4767
mp 1765 4768 2104
mp 108 4769 2104
mp 4684 4738 4770
intro 4771
intro 4772
gen 4773
gen 4774
gen 4775
gen 4776
mp 2054 4678 4777
intro 4778
s 380
+ 4780 1
= 4781 17
imp 4782 89
all 4783
imp 4784 89
imp 4785 191
= 25 380
imp 4787 89
all 4788
imp 4789 89
= 1033 383
= 304 1923
imp 4792 89
all 4793
imp 4794 89
+ 1928 241
= 17 4796
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
imp 4795 4801
imp 4802 89
imp 4803 89
imp 1920 4804
imp 4805 89
imp 4806 89
imp 259 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 1735
imp 4816 89
imp 4817 89
imp 4791 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4790 4832
imp 4833 89
imp 4786 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
all 4839
imp 2041 4840
all 4841
imp 471 191
imp 3669 89
all 4844
imp 4845 89
= 1033 0
= 304 246
imp 4848 89
all 4849
imp 4850 89
+ 251 241
= 17 4852
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
imp 4851 4857
imp 4858 89
imp 4859 89
imp 450 4860
imp 4861 89
imp 4862 89
imp 259 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 1735
imp 4872 89
imp 4873 89
imp 4847 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4846 4888
imp 4889 89
imp 4843 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
all 4895
ind 2041
imp 235 238
imp 216 89
all 4899
imp 4900 89
= 240 0
imp 4871 419
imp 4903 89
imp 4904 89
imp 4902 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 4901 4919
imp 4920 89
imp 4898 4921
imp 4922 89
spec 4893 0 2104
imp 235 4923
spec 442 0 2104
spec 4925 1 4926
spec 3945 1 3946
spec 97 1 2104
mp 97 4928 4929
subst 191 0 1 2104 4643
mp 191 2104 4931
intro 4932
mp 3943 4930 4933
mp 235 4927 4934
mp 4923 4924 4935
intro 4936
mp 4895 2104 4937
intro 4938
imp 235 1231
imp 4871 1880
imp 4941 89
imp 4942 89
imp 4902 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4901 4957
imp 4958 89
imp 4940 4959
imp 4960 89
spec 4893 51 2104
= 1 5
refl 1
law 4964
subst 4963 1 0 2104 4965
spec 1312 0 2104
subst 4961 0 1 4966 4967
mp 4961 4962 4968
intro 4969
mp 4895 2104 4970
intro 4971
mp 192 4939 4972
intro 4973
dne 4974
gen 4975
mp 4896 4897 4976
spec 198 1 2104
mp 192 4978 2104
= 1973 112
imp 4980 89
all 4981
imp 4982 89
imp 4983 191
= 113 342
imp 4985 89
all 4986
imp 4987 89
= 1771 345
imp 2007 1848
imp 4990 89
imp 4991 89
imp 4989 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 4988 5006
imp 5007 89
imp 4984 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
= 343 17
imp 5014 89
all 5015
imp 5016 89
imp 5017 191
= 25 127
imp 5019 89
all 5020
imp 5021 89
= 1033 344
imp 1796 1735
imp 5024 89
imp 5025 89
imp 5023 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5022 5040
imp 5041 89
imp 5018 5042
imp 5043 89
imp 5044 89
all 5045
= 304 17
imp 5047 89
all 5048
imp 5049 89
imp 5050 191
= 25 241
imp 5052 89
all 5053
imp 5054 89
= 1033 305
imp 1503 1735
imp 5057 89
imp 5058 89
imp 5056 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5055 5073
imp 5074 89
imp 5051 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
spec 5080 1 2104
= 1644 127
imp 5082 89
all 5083
imp 5084 89
imp 5085 191
= 128 303
imp 5087 89
all 5088
imp 5089 89
= 1467 306
imp 1538 1618
imp 5092 89
imp 5093 89
imp 1685 5094
imp 5095 89
imp 5096 89
imp 5091 5097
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
imp 5090 5111
imp 5112 89
imp 5086 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
= 304 380
imp 5119 89
all 5120
imp 5121 89
imp 5122 191
= 381 241
imp 5124 89
all 5125
imp 5126 89
= 1912 305
imp 1503 1951
imp 5129 89
imp 5130 89
imp 5128 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5127 5145
imp 5146 89
imp 5123 5147
imp 5148 89
imp 5149 89
all 5150
imp 2164 89
spec 5152 6 2104
= 2560 241
imp 5154 89
all 5155
imp 5156 89
imp 5157 191
= 2328 383
imp 5159 89
all 5160
imp 5161 89
= 3000 1043
imp 3059 1618
imp 5164 89
imp 5165 89
imp 2601 5166
imp 5167 89
imp 5168 89
imp 5163 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5162 5183
imp 5184 89
imp 5158 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5085 216
imp 1538 1692
imp 5192 89
imp 5193 89
imp 1685 5194
imp 5195 89
imp 5196 89
imp 5091 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 5090 5211
imp 5212 89
imp 5191 5213
imp 5214 89
spec 5188 8 2104
= 2560 5
imp 5217 89
all 5218
imp 5219 89
= 18 0
imp 5220 5221
= 8 383
imp 5223 89
all 5224
imp 5225 89
= 240 1043
+ 382 241
* 59 5228
= 5229 17
imp 5230 89
imp 410 5231
imp 5232 89
imp 5233 89
imp 372 5234
imp 5235 89
imp 5236 89
imp 2601 5237
imp 5238 89
imp 5239 89
imp 5227 5240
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
imp 5251 89
all 5252
imp 5253 89
imp 5226 5254
imp 5255 89
imp 5222 5256
imp 5257 89
= 1 127
refl 112
law 5260
subst 5259 112 168 2104 5261
= 304 112
imp 5263 89
all 5264
imp 5265 89
imp 5266 1461
= 113 241
imp 5268 89
all 5269
imp 5270 89
= 1771 305
imp 1503 1823
imp 5273 89
imp 5274 89
imp 5272 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 5271 5289
imp 5290 89
imp 5267 5291
imp 5292 89
= 2107 127
imp 5294 89
all 5295
imp 5296 89
imp 5297 2060
= 128 382
imp 5299 89
all 5300
imp 5301 89
= 1467 334
imp 1538 2067
imp 5304 89
imp 5305 89
imp 2141 5306
imp 5307 89
imp 5308 89
imp 5303 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5302 5323
imp 5324 89
imp 5298 5325
imp 5326 89
= 2107 342
imp 5328 89
all 5329
imp 5330 89
imp 5331 191
= 343 382
imp 5333 89
all 5334
imp 5335 89
= 1578 334
imp 2141 1621
imp 5338 89
imp 5339 89
imp 5337 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 5336 5354
imp 5355 89
imp 5332 5356
imp 5357 89
= 2560 342
imp 5359 89
all 5360
imp 5361 89
imp 5362 3669
= 343 383
imp 5364 89
all 5365
imp 5366 89
= 1578 1043
imp 1614 3677
imp 5369 89
imp 5370 89
imp 2601 5371
imp 5372 89
imp 5373 89
imp 5368 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5367 5388
imp 5389 89
imp 5363 5390
imp 5391 89
imp 5358 5392
imp 5327 5393
= 1097 241
imp 5395 89
all 5396
imp 5397 89
imp 5398 1461
= 2328 344
imp 5400 89
all 5401
imp 5402 89
= 3000 260
imp 1147 3062
imp 5405 89
imp 5406 89
imp 5404 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5403 5421
imp 5422 89
imp 5399 5423
imp 5424 89
= 1097 303
imp 5426 89
all 5427
imp 5428 89
imp 5429 191
= 304 344
imp 5431 89
all 5432
imp 5433 89
= 2903 260
imp 1147 3096
imp 5436 89
imp 5437 89
imp 5435 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 5434 5452
imp 5453 89
imp 5430 5454
imp 5455 89
= 2627 303
imp 5457 89
all 5458
imp 5459 89
imp 5460 216
= 304 345
imp 5462 89
all 5463
imp 5464 89
= 2903 1511
imp 2965 1692
imp 5467 89
imp 5468 89
imp 2673 5469
imp 5470 89
imp 5471 89
imp 5466 5472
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
imp 5465 5486
imp 5487 89
imp 5461 5488
imp 5489 89
imp 5456 5490
imp 5425 5491
all 5492
spec 3884 17 3885
spec 5493 5 5494
spec 5394 1 5495
mp 5293 5496 2104
mp 5149 5497 2104
subst 5258 168 112 5262 5498
mp 5215 5216 5499
intro 5500
mp 5190 2104 5501
intro 5502
gen 5503
mp 5151 5153 5504
intro 5505
dne 5506
mp 5118 2104 5507
intro 5508
gen 5509
mp 5046 5081 5510
intro 5511
dne 5512
mp 5013 2104 5513
intro 5514
gen 5515
mp 196 4979 5516
intro 5517
dne 5518
mp 4839 2104 5519
intro 5520
+ 283 1
= 5522 5
imp 5523 89
all 5524
imp 5525 89
imp 5526 1231
= 8 168
imp 5528 89
all 5529
imp 5530 89
= 240 303
= 304 2503
imp 5533 89
all 5534
imp 5535 89
+ 2508 241
= 17 5537
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 5536 5542
imp 5543 89
imp 5544 89
imp 2500 5545
imp 5546 89
imp 5547 89
imp 259 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 1880
imp 5557 89
imp 5558 89
imp 5532 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
imp 5531 5573
imp 5574 89
imp 5527 5575
imp 5576 89
spec 4837 51 2104
= 4781 5
imp 5579 89
all 5580
imp 5581 89
imp 5582 1231
= 8 380
imp 5584 89
all 5585
imp 5586 89
= 240 383
imp 4815 1880
imp 5589 89
imp 5590 89
imp 5588 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5587 5605
imp 5606 89
imp 5583 5607
imp 5608 89
spec 1312 6 2104
subst 5609 0 1 4966 5610
mp 5577 5578 5611
intro 5612
mp 4839 2104 5613
intro 5614
mp 192 5521 5615
intro 5616
dne 5617
gen 5618
intro 5619
gen 5620
mp 4842 4977 5621
mp 2042 4779 5622
intro 5623
imp 1765 89
= 112 17
imp 5626 89
= 17 112
imp 5628 89
imp 3452 89
= 343 5
imp 5631 89
all 5632
imp 5633 89
imp 5630 5634
imp 853 5635
spec 210 17 2104
spec 5636 112 5637
imp 2226 89
= 8 241
imp 5640 89
all 5641
imp 5642 89
imp 5639 5643
spec 1316 112 2104
spec 5644 17 5645
mp 5625 5646 2104
mp 1770 5638 5647
subst 2485 17 112 2104 3370
mp 5626 2104 5649
intro 5650
mp 5629 5648 5651
imp 1648 5221
imp 1614 5234
imp 5654 89
imp 5655 89
imp 1685 5656
imp 5657 89
imp 5658 89
imp 1650 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 785 5673
imp 5674 89
imp 5653 5675
imp 5676 89
imp 1572 1461
imp 1614 1544
imp 5679 89
imp 5680 89
imp 1503 5681
imp 5682 89
imp 5683 89
imp 1579 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 1577 5698
imp 5699 89
imp 5678 5700
imp 5701 89
imp 1460 2060
imp 1503 5306
imp 5704 89
imp 5705 89
imp 1468 5706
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
imp 1466 5720
imp 5721 89
imp 5703 5722
imp 5723 89
+ 342 5
= 5725 241
imp 3607 2490
imp 3059 2534
imp 5728 89
imp 5729 89
imp 2141 5730
imp 5731 89
imp 5732 89
imp 3613 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 3612 5747
imp 5748 89
imp 5727 5749
imp 5750 89
= 113 0
imp 3399 5752
+ 344 127
* 59 5754
= 5755 17
imp 5756 89
imp 410 5757
imp 5758 89
imp 5759 89
imp 2965 5760
imp 5761 89
imp 5762 89
imp 2601 5763
imp 5764 89
imp 5765 89
imp 3405 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 3404 5780
imp 5781 89
imp 5753 5782
imp 5783 89
imp 3668 5784
imp 5751 5785
imp 5726 5786
+ 303 17
= 5788 382
imp 5789 3786
all 5790
= 4746 344
imp 4012 1461
imp 4045 1544
imp 5794 89
imp 5795 89
imp 2433 5796
imp 5797 89
imp 5798 89
imp 4021 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 4019 5813
imp 5814 89
imp 5793 5815
imp 5816 89
= 2391 345
imp 5818 89
all 5819
imp 5820 89
imp 5821 191
= 1097 305
imp 5823 89
all 5824
imp 5825 89
+ 1511 112
= 5827 1035
= 343 2648
imp 5829 89
all 5830
imp 5831 89
+ 2653 127
= 17 5833
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 5832 5838
imp 5839 89
imp 5840 89
imp 2645 5841
imp 5842 89
imp 5843 89
imp 259 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 5852 1618
imp 5853 89
imp 5854 89
imp 2433 5855
imp 5856 89
imp 5857 89
imp 5828 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 5826 5872
imp 5873 89
imp 5822 5874
imp 5875 89
= 2755 345
imp 5877 89
all 5878
imp 5879 89
imp 5880 216
= 1097 306
imp 5882 89
all 5883
imp 5884 89
= 5827 1476
imp 5852 1692
imp 5887 89
imp 5888 89
imp 2801 5889
imp 5890 89
imp 5891 89
imp 5886 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 5885 5906
imp 5907 89
imp 5881 5908
imp 5909 89
imp 5876 5910
imp 5817 5911
imp 5792 5912
all 5913
all 5914
= 1455 305
= 2990 127
imp 5917 89
all 5918
imp 5919 89
imp 5920 1461
= 128 334
imp 5922 89
all 5923
imp 5924 89
= 1467 1156
imp 3035 1547
imp 5927 89
imp 5928 89
imp 5926 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5925 5943
imp 5944 89
imp 5921 5945
imp 5946 89
= 2990 342
imp 5948 89
all 5949
imp 5950 89
imp 5951 191
= 343 334
imp 5953 89
all 5954
imp 5955 89
= 1578 1156
imp 3035 1621
imp 5958 89
imp 5959 89
imp 5957 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5956 5974
imp 5975 89
imp 5952 5976
imp 5977 89
= 2893 342
imp 5979 89
all 5980
imp 5981 89
imp 5982 216
= 343 1043
imp 5984 89
all 5985
imp 5986 89
= 1578 1157
imp 2941 1695
imp 5989 89
imp 5990 89
imp 5988 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
imp 5987 6005
imp 6006 89
imp 5983 6007
imp 6008 89
imp 5978 6009
imp 5947 6010
imp 5916 6011
all 6012
all 6013
all 6014
spec 1723 127 2104
spec 6015 112 6016
spec 5915 1 6017
spec 5791 17 6018
spec 5787 5 6019
mp 1908 6020 2104
mp 5724 6021 2104
mp 5702 6022 2104
mp 5677 2104 6023
intro 6024
gen 6025
mp 1910 5652 6026
intro 6027
dne 6028
mp 2031 2104 6029
intro 6030
imp 1648 191
imp 1685 1621
imp 6033 89
imp 6034 89
imp 1650 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 785 6049
imp 6050 89
imp 6032 6051
imp 6052 89
= 1 18
= 13 51
= 1 17
= 381 112
imp 6057 89
all 6058
imp 6059 89
imp 6060 1231
= 113 112
imp 6062 89
all 6063
imp 6064 89
= 1771 382
imp 1820 1288
imp 6067 89
imp 6068 89
imp 1070 6069
imp 6070 89
imp 6071 89
imp 6066 6072
imp 6073 89
imp 6074 89
all 6075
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
imp 6065 6086
imp 6087 89
imp 6061 6088
imp 6089 89
imp 6060 1461
imp 1070 1823
imp 6092 89
imp 6093 89
imp 6066 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6065 6108
imp 6109 89
imp 6091 6110
imp 6111 89
= 343 127
imp 6113 89
all 6114
imp 6115 89
imp 6116 2060
= 1467 344
imp 1796 5306
imp 6119 89
imp 6120 89
imp 6118 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 2327 6135
imp 6136 89
imp 6117 6137
imp 6138 89
imp 6116 191
imp 1796 5094
imp 6141 89
imp 6142 89
imp 6118 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 2327 6157
imp 6158 89
imp 6140 6159
imp 6160 89
= 17 1
imp 6161 6162
imp 6139 6163
= 304 241
imp 6165 89
all 6166
imp 6167 89
imp 6168 1461
= 2328 241
imp 6170 89
all 6171
imp 6172 89
= 3000 305
imp 1503 3062
imp 6175 89
imp 6176 89
imp 6174 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 6173 6191
imp 6192 89
imp 6169 6193
imp 6194 89
imp 6168 191
imp 1503 5166
imp 6197 89
imp 6198 89
imp 6174 6199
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
imp 6210 89
all 6211
imp 6212 89
imp 6173 6213
imp 6214 89
imp 6196 6215
imp 6216 89
imp 6217 104
imp 6195 6218
all 6219
= 2107 112
imp 6221 89
all 6222
imp 6223 89
imp 6224 1461
= 113 382
imp 6226 89
all 6227
imp 6228 89
= 1771 334
imp 2141 1823
imp 6231 89
imp 6232 89
imp 6230 6233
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
imp 6244 89
all 6245
imp 6246 89
imp 6229 6247
imp 6248 89
imp 6225 6249
imp 6250 89
imp 6224 191
imp 2141 1848
imp 6253 89
imp 6254 89
imp 6230 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 6229 6269
imp 6270 89
imp 6252 6271
imp 6272 89
imp 6273 104
imp 6251 6274
all 6275
all 6276
spec 1874 17 2104
spec 6277 17 6278
spec 6220 5 6279
spec 6164 51 6280
= 7 127
imp 6282 89
all 6283
imp 6284 89
imp 6285 2060
= 1467 127
imp 1258 5306
imp 6288 89
imp 6289 89
imp 6287 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 853 6304
imp 6305 89
imp 6286 6306
imp 6307 89
subst 6308 112 17 2104 2104
mp 6112 6281 6309
spec 1901 17 2104
mp 6090 6310 6311
refl 5
law 6313
subst 6056 5 51 6312 6314
= 231 51
imp 1642 191
imp 1572 6317
imp 2162 191
imp 2111 6319
all 6320
spec 1760 112 2104
spec 6321 168 6322
spec 6318 1 6323
= 7 342
imp 6325 89
all 6326
imp 6327 89
subst 5259 112 17 2104 5261
spec 92 168 2104
subst 6328 17 112 6329 6330
mp 1906 6324 6331
mp 1972 6332 2104
subst 4963 1 0 6333 4965
add0 51
law 6335
subst 6316 0 1 6334 6336
subst 6055 51 5 6315 6337
refl 8
law 6339
subst 6054 8 51 6338 6340
imp 6328 1231
= 1578 127
imp 1614 1288
imp 6344 89
imp 6345 89
imp 1258 6346
imp 6347 89
imp 6348 89
imp 6343 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 5634 6363
imp 6364 89
imp 6342 6365
imp 6366 89
= 380 193
refl 168
law 6369
subst 6368 17 112 6329 6370
spec 1901 168 2104
subst 6367 168 380 6371 6372
subst 6053 51 8 6341 6373
mp 2031 2104 6374
intro 6375
mp 5627 6031 6376
intro 6377
dne 6378
mp 2031 2104 6379
intro 6380
= 13 0
imp 1460 191
imp 1503 5094
imp 6384 89
imp 6385 89
imp 1468 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
imp 1466 6400
imp 6401 89
imp 6383 6402
imp 6403 89
imp 6404 191
imp 1460 6405
spec 6321 17 6322
spec 6406 5 6407
mp 1765 6408 2104
mp 1844 6409 2104
subst 6056 5 0 6410 6314
= 2 0
= 113 380
imp 6413 89
all 6414
imp 6415 89
imp 853 2226
imp 1460 6417
spec 2235 17 2237
spec 6418 168 6419
mp 1765 6420 2104
spec 102 17 2104
mp 6416 6421 6422
mp 1906 6324 6423
mp 1972 6424 2104
subst 4963 1 0 6425 4965
add0 0
law 6427
subst 6412 0 1 6426 6428
subst 6382 0 5 6411 6429
subst 6054 8 0 6430 6340
= 1644 5
imp 6432 89
all 6433
imp 6434 89
imp 6435 238
= 8 303
imp 6437 89
all 6438
imp 6439 89
= 240 306
imp 1685 419
imp 6442 89
imp 6443 89
imp 6441 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6440 6458
imp 6459 89
imp 6436 6460
imp 6461 89
imp 6435 6462
spec 442 380 2104
spec 6463 168 6464
= 1644 6
imp 6466 89
all 6467
imp 6468 89
imp 2226 6469
spec 175 380 2104
spec 6470 17 6471
mp 1765 6472 2104
mp 1977 6465 6473
subst 6053 0 8 6431 6474
mp 2031 2104 6475
intro 6476
mp 5625 6381 6477
intro 6478
dne 6479
intro 6480
intro 6481
gen 6482
gen 6483
gen 6484
gen 6485
mp 2037 5624 6486
intro 6487
spec 1031 1 2104
= 169 17
imp 6490 89
all 6491
imp 6492 89
imp 6493 1231
= 25 17
imp 6495 89
all 6496
imp 6497 89
= 1033 241
imp 1094 1288
imp 6500 89
imp 6501 89
imp 333 6502
imp 6503 89
imp 6504 89
imp 6499 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 6498 6519
imp 6520 89
imp 6494 6521
imp 6522 89
* 52 51
= 6524 1
+ 5 0
= 6526 5
+ 17 0
= 6528 17
= 1283 5
imp 6530 6090
imp 1341 6531
imp 1437 6532
imp 1437 6533
imp 6529 6534
= 2256 112
= 304 385
imp 6537 89
all 6538
imp 6539 89
+ 390 241
= 17 6541
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 6540 6546
imp 6547 89
imp 6548 89
imp 379 6549
imp 6550 89
imp 6551 89
imp 259 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
= 343 385
imp 6561 89
all 6562
imp 6563 89
+ 390 127
= 17 6565
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
imp 6564 6570
imp 6571 89
imp 6572 89
imp 379 6573
imp 6574 89
imp 6575 89
imp 259 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 6116 1231
imp 1538 1288
imp 6586 89
imp 6587 89
imp 1796 6588
imp 6589 89
imp 6590 89
imp 6118 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 2327 6605
imp 6606 89
imp 6585 6607
imp 6608 89
imp 1284 6609
imp 1341 6610
imp 6584 6611
imp 6560 6612
imp 6536 6613
all 6614
= 2258 127
imp 6168 1231
imp 3059 1288
imp 6618 89
imp 6619 89
imp 1503 6620
imp 6621 89
imp 6622 89
imp 6174 6623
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
imp 6634 89
all 6635
imp 6636 89
imp 6173 6637
imp 6638 89
imp 6617 6639
imp 6640 89
imp 1284 6641
imp 1341 6642
imp 372 6643
imp 1258 6644
imp 6616 6645
all 6646
all 6647
= 2107 382
imp 6649 89
all 6650
imp 6651 89
imp 6652 1231
= 1104 382
imp 6654 89
all 6655
imp 6656 89
= 1109 334
imp 1184 1288
imp 6659 89
imp 6660 89
imp 2141 6661
imp 6662 89
imp 6663 89
imp 6658 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 6657 6678
imp 6679 89
imp 6653 6680
imp 6681 89
imp 1284 6682
imp 410 6683
imp 1094 6684
imp 333 6685
imp 6499 6686
all 6687
all 6688
all 6689
= 1097 344
imp 6691 89
all 6692
imp 6693 89
imp 6694 1102
= 4015 344
imp 6696 89
all 6697
imp 6698 89
= 4020 260
imp 4045 1190
imp 6701 89
imp 6702 89
imp 1147 6703
imp 6704 89
imp 6705 89
imp 6700 6706
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
imp 6699 6720
imp 6721 89
imp 6695 6722
imp 6723 89
imp 1096 6724
imp 410 6725
imp 1820 6726
imp 1070 6727
imp 6066 6728
all 6729
all 6730
all 6731
all 6732
= 2391 382
imp 6734 89
all 6735
imp 6736 89
imp 6737 1102
= 1104 305
imp 6739 89
all 6740
imp 6741 89
= 1109 1035
imp 2433 1193
imp 6744 89
imp 6745 89
imp 6743 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 6742 6760
imp 6761 89
imp 6738 6762
imp 6763 89
imp 1096 6764
imp 410 6765
imp 1094 6766
imp 1796 6767
imp 5023 6768
all 6769
all 6770
all 6771
all 6772
all 6773
spec 1225 5 2104
spec 6774 5 6775
spec 6733 51 6776
spec 6690 0 6777
spec 6648 1 6778
spec 6615 1 6779
spec 6535 51 6780
add0 5
law 6782
mp 6527 6781 6783
mp 987 6784 2104
mp 987 6785 2104
mp 462 6786 2104
* 5 51
* 6788 51
= 6789 1
spec 53 1 2104
= 6789 52
refl 6524
law 6793
subst 6792 52 1 6791 6794
subst 6790 52 1 6791 6795
mp 6525 6787 6796
mp 6523 2104 6797
intro 6798
gen 6799
mp 1030 6489 6800
intro 6801
dne 6802
gen 6803
mp 1902 6488 6804
intro 6805
imp 4224 89
all 6807
spec 1031 127 2104
= 127 112
= 241 127
= 69 193
imp 6812 89
all 6813
= 59 0
imp 6815 89
spec 198 59 2104
= 0 59
spec 3951 59 3952
= 231 148
imp 6820 89
all 6821
imp 6822 89
imp 235 6823
imp 716 6824
spec 478 5 2104
spec 6825 1 6826
spec 3978 5 3979
mp 1820 6828 2104
mp 471 6827 6829
imp 3925 235
spec 1726 112 2104
spec 6831 1 6832
mp 410 6833 2104
mp 235 6830 6834
mp 475 6819 6835
= 1 69
refl 59
law 6838
subst 6837 59 0 2104 6839
mp 6818 6836 6840
intro 6841
mp 6816 6817 6842
= 382 241
* 382 193
* 241 193
= 6845 6846
* 344 193
= 6848 6845
= 344 382
imp 6849 6850
* 305 193
= 6852 221
= 305 5
imp 6853 6854
all 6855
spec 229 382 2104
spec 6856 241 6857
spec 6851 1 6858
* 344 1
* 382 1
= 6860 6861
* 344 572
= 6863 1
* 69 382
* 241 69
* 572 344
= 6867 1
= 127 1
* 572 382
= 6870 1
* 17 241
* 5 6872
* 382 572
= 1 6874
= 6874 1
* 5 17
* 241 6877
* 17 112
* 382 6879
= 6880 1
* 241 17
* 5 6882
* 382 112
* 17 6884
= 6885 70
* 1 382
= 6861 6887
spec 66 241 2104
spec 6888 17 6889
refl 6883
law 6891
subst 6886 6882 6872 6890 6892
* 5 241
* 6894 17
* 17 382
* 6896 1
* 17 6861
= 6897 6898
* 148 1
* 112 59
= 6900 6901
all 6902
spec 86 5 2104
spec 6903 241 6904
spec 6899 17 6905
* 241 5
* 6907 17
* 382 17
* 6909 112
* 1 112
= 6910 6911
spec 6888 5 6889
refl 6908
law 6914
subst 6912 6907 6894 6913 6915
= 1 6910
* 6909 1
* 382 70
= 6918 6919
* 344 5
* 6921 1
* 344 59
= 6922 6923
all 6924
spec 86 241 2104
spec 6925 5 6926
spec 6920 17 6927
subst 6917 6908 6878 6928 6915
subst 6881 6908 6895 6916 6929
subst 6881 6895 6883 6906 6930
subst 6881 6883 6873 6893 6931
= 6874 6861
= 480 6911
spec 66 17 2104
spec 6934 5 6935
refl 6866
law 6937
subst 6933 69 6877 6936 6938
subst 6876 6878 6873 6932 6939
subst 6875 6866 6873 6940 6938
* 6877 241
* 6879 1
* 17 480
= 6943 6944
spec 6903 17 6904
spec 6945 241 6946
= 6870 6887
refl 4007
law 6949
subst 6948 69 6877 6936 6950
subst 6871 6942 6873 6947 6951
subst 6871 6873 6866 6941 6952
= 1 6870
= 2107 1478
imp 6955 89
all 6956
imp 6957 89
+ 1483 382
= 17 6959
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
imp 6958 6964
imp 6965 89
imp 6966 89
imp 1475 6967
imp 6968 89
imp 6969 89
imp 259 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
= 5754 305
imp 4111 4013
imp 4144 4051
imp 6981 89
imp 6982 89
imp 3035 6983
imp 6984 89
imp 6985 89
imp 4120 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
imp 4118 7000
imp 7001 89
imp 6980 7002
imp 7003 89
imp 4235 4112
imp 4268 4150
imp 7006 89
imp 7007 89
imp 3236 7008
imp 7009 89
imp 7010 89
imp 4244 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 4242 7025
imp 7026 89
imp 7005 7027
imp 7028 89
+ 305 241
= 7030 334
= 1097 1159
imp 7032 89
all 7033
imp 7034 89
+ 1164 344
= 17 7036
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
imp 7035 7041
imp 7042 89
imp 7043 89
imp 1155 7044
imp 7045 89
imp 7046 89
imp 259 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
* 480 382
= 7056 127
imp 4224 7057
imp 6978 7058
imp 7055 7059
imp 7031 7060
imp 7029 7061
imp 4336 4236
imp 4404 4274
imp 7064 89
imp 7065 89
imp 4380 7066
imp 7067 89
imp 7068 89
imp 4345 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 4343 7083
imp 7084 89
imp 7063 7085
imp 7086 89
+ 334 382
= 7088 260
= 2391 1122
imp 7090 89
all 7091
imp 7092 89
+ 1127 305
= 17 7094
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 7093 7099
imp 7100 89
imp 7101 89
imp 1118 7102
imp 7103 89
imp 7104 89
imp 259 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
= 2529 241
imp 4324 7114
imp 1184 7115
imp 7113 7116
imp 7089 7117
imp 7087 7118
all 7119
imp 4447 4337
imp 4514 4410
imp 7122 89
imp 7123 89
imp 4490 7124
imp 7125 89
imp 7126 89
imp 4455 7127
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
imp 4453 7141
imp 7142 89
imp 7121 7143
imp 7144 89
+ 260 344
= 7146 1035
imp 3977 1186
imp 4045 7148
imp 2433 7149
imp 7147 7150
imp 7145 7151
all 7152
all 7153
= 4547 1156
imp 7155 89
all 7156
imp 7157 89
= 334 0
imp 7158 7159
+ 1156 1
= 7161 1119
imp 7162 89
all 7163
imp 7164 89
+ 1111 112
= 7166 2398
= 343 4465
imp 7168 89
all 7169
imp 7170 89
+ 4470 127
= 17 7172
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
imp 7171 7177
imp 7178 89
imp 7179 89
imp 4463 7180
imp 7181 89
imp 7182 89
imp 259 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
* 59 1119
= 7192 17
imp 7193 89
imp 410 7194
imp 7195 89
imp 7196 89
imp 7191 7197
imp 7198 89
imp 7199 89
imp 4593 7200
imp 7201 89
imp 7202 89
imp 7167 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 7165 7217
imp 7218 89
imp 7160 7219
imp 7220 89
imp 410 4047
imp 4144 7222
imp 3035 7223
imp 4120 7224
imp 7221 7225
all 7226
all 7227
all 7228
+ 2406 1
= 7230 1119
imp 7231 89
all 7232
imp 7233 89
imp 7234 1102
+ 1119 1
= 7236 1148
imp 7237 89
all 7238
imp 7239 89
+ 2398 112
= 7241 2905
v n22
= 169 7243
imp 7244 89
all 7245
imp 7246 89
imp 7247 299
all 7248
all 7249
s 4456
* 7251 5
s 7252
= 304 7253
imp 7254 89
all 7255
imp 7256 89
* 1 7253
+ 7258 241
= 17 7259
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 7257 7264
imp 7265 89
imp 7266 89
imp 7250 7267
imp 7268 89
imp 7269 89
imp 259 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
= 343 4568
imp 7279 89
all 7280
imp 7281 89
+ 4573 127
= 17 7283
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
imp 7282 7288
imp 7289 89
imp 7290 89
imp 4565 7291
imp 7292 89
imp 7293 89
imp 259 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 7302 1190
imp 7303 89
imp 7304 89
imp 7278 7305
imp 7306 89
imp 7307 89
imp 7242 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 7240 7322
imp 7323 89
imp 7235 7324
imp 7325 89
imp 4268 1443
imp 3236 7327
imp 4244 7328
imp 7326 7329
all 7330
all 7331
all 7332
all 7333
+ 2638 1
= 7335 382
imp 7336 89
all 7337
imp 7338 89
imp 7339 1102
= 1104 1111
imp 7341 89
all 7342
imp 7343 89
= 1109 3134
v n23
= 169 7346
imp 7347 89
all 7348
imp 7349 89
imp 7350 299
all 7351
all 7352
s 4558
* 7354 5
s 7355
= 304 7356
imp 7357 89
all 7358
imp 7359 89
* 1 7356
+ 7361 241
= 17 7362
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
imp 7360 7367
imp 7368 89
imp 7369 89
imp 7353 7370
imp 7371 89
imp 7372 89
imp 259 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 7381 1193
imp 7382 89
imp 7383 89
imp 7345 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7344 7398
imp 7399 89
imp 7340 7400
imp 7401 89
= 1033 1148
imp 4380 1444
imp 7403 7404
imp 7402 7405
all 7406
all 7407
all 7408
all 7409
all 7410
spec 1453 305 2104
spec 7411 344 7412
spec 7334 241 7413
spec 7229 127 7414
spec 7154 112 7415
spec 7120 17 7416
spec 7062 5 7417
mp 7004 7418 2104
mp 6979 7419 2104
mp 6978 7420 2104
mp 1796 7421 2104
mp 372 7422 2104
subst 6954 4007 112 7423 6950
subst 6869 4007 6866 6953 7424
* 480 344
= 7426 127
imp 4224 7427
imp 6978 7428
imp 7055 7429
imp 7031 7430
imp 4298 7431
= 1185 241
imp 4324 7433
imp 1184 7434
imp 7113 7435
imp 7089 7436
imp 4434 7437
all 7438
imp 4447 7159
imp 4514 7197
imp 7441 89
imp 7442 89
imp 4490 7443
imp 7444 89
imp 7445 89
imp 4455 7446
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
imp 4453 7460
imp 7461 89
imp 7440 7462
imp 7463 89
imp 3977 4047
imp 4045 7465
imp 2433 7466
imp 7147 7467
imp 7464 7468
all 7469
all 7470
= 260 0
imp 7158 7472
* 59 1148
= 7474 17
imp 7475 89
imp 410 7476
imp 7477 89
imp 7478 89
imp 7191 7479
imp 7480 89
imp 7481 89
imp 4593 7482
imp 7483 89
imp 7484 89
imp 7167 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
imp 7165 7499
imp 7500 89
imp 7473 7501
imp 7502 89
imp 410 4146
imp 4144 7504
imp 3035 7505
imp 4120 7506
imp 7503 7507
all 7508
all 7509
all 7510
spec 7334 382 7413
spec 7511 127 7512
spec 7471 112 7513
spec 7439 17 7514
spec 7432 5 7515
mp 4174 7516 2104
mp 6979 7517 2104
mp 6978 7518 2104
mp 1796 7519 2104
mp 372 7520 2104
subst 6868 112 6866 7425 7521
* 5 6896
= 1 6867
* 6877 382
spec 6945 382 6946
* 1 344
= 6867 7527
refl 6865
law 7529
subst 7528 69 6877 6936 7530
subst 6868 7525 7523 7526 7531
subst 7524 6865 7523 7532 7530
* 382 6877
* 344 6879
= 7535 1
* 5 6909
* 344 112
* 17 7538
= 7539 70
= 6860 7527
spec 66 382 2104
spec 7541 17 7542
refl 7537
law 7544
subst 7540 6909 6896 7543 7545
* 5 382
* 7547 17
* 17 344
* 7549 1
* 17 6860
= 7550 7551
spec 6903 382 6904
spec 7552 17 7553
* 382 5
* 7555 17
* 344 17
* 7557 112
= 7558 6911
spec 7541 5 7542
refl 7556
law 7561
subst 7559 7555 7547 7560 7562
= 1 7558
* 7557 1
* 344 70
= 7565 7566
* 305 5
* 7568 1
* 305 59
= 7569 7570
all 7571
spec 86 382 2104
spec 7572 5 7573
spec 7567 17 7574
subst 7564 7556 7534 7575 7562
subst 7536 7556 7548 7563 7576
subst 7536 7548 7537 7554 7577
subst 7536 7537 7523 7546 7578
= 6863 6860
* 382 69
refl 7581
law 7582
subst 7580 69 6877 6936 7583
subst 6864 7534 7523 7579 7584
subst 6864 7523 6865 7533 7585
subst 6864 6865 6866 7522 7586
subst 6862 69 193 2104 7587
mp 6847 6859 7588
mp 6844 2104 7589
intro 7590
gen 7591
mp 6814 6843 7592
intro 7593
dne 7594
mp 6811 2104 7595
intro 7596
gen 7597
mp 3930 3931 7598
intro 7599
dne 7600
mp 6810 2104 7601
intro 7602
gen 7603
mp 6808 6809 7604
intro 7605
dne 7606
mp 5626 2104 7607
intro 7608
gen 7609
mp 6808 6809 7610
intro 7611
dne 7612
mp 37 2104 7613
intro 7614
gen 7615
mp 1769 5647 7616
intro 7617
dne 7618
mp 104 2104 7619
intro 7620
spec 6406 1 6407
mp 1765 7622 2104
mp 1869 7623 2104
subst 4963 1 0 7624 4965
subst 6162 0 1 7625 6410
mp 104 2104 7626
intro 7627
mp 5625 7621 7628
intro 7629
dne 7630
intro 7631
intro 7632
gen 7633
gen 7634
gen 7635
gen 7636
mp 1875 6806 7637
intro 7638
mp 1732 2104 2104
intro 7640
intro 7641
mp 1755 2104 7642
intro 7643
dne 7644
mp 1731 7645 2104
intro 7646
intro 7647
gen 7648
gen 7649
gen 7650
mp 1761 7639 7651
intro 7652
imp 1368 235
all 7654
imp 1726 7655
all 7656
imp 1341 235
all 7658
ind 1726
spec 1343 1 2104
mp 1341 7661 2104
subst 4963 1 51 7662 4965
spec 466 0 2104
subst 235 51 1 7663 7664
intro 7665
gen 7666
mp 7659 7660 7667
= 169 345
imp 7669 89
all 7670
imp 7671 89
imp 7672 299
all 7673
all 7674
* 1643 5
s 7676
= 381 7677
imp 7678 89
all 7679
imp 7680 89
* 1 7677
+ 7682 112
= 17 7683
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
imp 7681 7688
imp 7689 89
imp 7690 89
imp 7675 7691
imp 7692 89
imp 7693 89
imp 259 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
= 5 529
imp 7703 89
imp 410 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
imp 7702 7709
spec 1412 5 2104
spec 7710 1 7711
mp 1368 7712 2104
subst 6056 5 1403 2104 6314
= 231 380
imp 7715 89
all 7716
imp 7717 89
= 231 342
imp 7719 89
all 7720
imp 7721 89
= 231 786
imp 7723 89
all 7724
imp 7725 89
imp 235 7726
imp 7722 7727
spec 478 168 2104
spec 7728 1 7729
spec 466 17 2104
mp 7718 7730 7731
imp 410 235
spec 7733 1 2104
mp 1402 7734 2104
mp 235 7732 7735
subst 235 1403 5 7714 7736
intro 7737
mp 1404 2104 2104
intro 7739
intro 7740
mp 1406 2104 7741
intro 7742
dne 7743
mp 1404 7738 7744
intro 7745
mp 1402 2104 2104
intro 7747
intro 7748
mp 1406 2104 7749
intro 7750
dne 7751
mp 1402 7746 7752
intro 7753
mp 1407 7754 2104
mp 471 2104 7755
intro 7756
gen 7757
mp 1409 7713 7758
intro 7759
dne 7760
intro 7761
gen 7762
intro 7763
gen 7764
mp 7657 7668 7765
mp 1727 7653 7766
intro 7767
imp 3399 5221
imp 2965 5234
imp 7770 89
imp 7771 89
imp 2601 7772
imp 7773 89
imp 7774 89
imp 3405 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 3404 7789
imp 7790 89
imp 7769 7791
imp 7792 89
+ 112 17
= 7794 0
imp 3458 7795
+ 344 382
* 59 7797
= 7798 17
imp 7799 89
imp 410 7800
imp 7801 89
imp 7802 89
imp 3489 7803
imp 7804 89
imp 7805 89
imp 2673 7806
imp 7807 89
imp 7808 89
imp 3465 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
all 7821
imp 7822 89
imp 3463 7823
imp 7824 89
imp 7796 7825
imp 7826 89
imp 5880 4902
+ 305 344
* 59 7829
= 7830 17
imp 7831 89
imp 410 7832
imp 7833 89
imp 7834 89
imp 5852 7835
imp 7836 89
imp 7837 89
imp 2801 7838
imp 7839 89
imp 7840 89
imp 5886 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 5885 7855
imp 7856 89
imp 7828 7857
imp 7858 89
* 303 1
* 384 7860
* 7861 240
* 345 17
= 7862 7863
* 306 112
s 7865
+ 7866 1
= 7867 2503
imp 7868 89
all 7869
imp 7870 89
+ 2508 7865
= 17 7872
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 7871 7877
imp 7878 89
imp 7879 89
imp 2500 7880
imp 7881 89
imp 7882 89
imp 259 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
* 1043 127
s 7892
+ 7893 1
= 7894 1923
imp 7895 89
all 7896
imp 7897 89
+ 1928 7892
= 17 7899
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
imp 7898 7904
imp 7905 89
imp 7906 89
imp 1920 7907
imp 7908 89
imp 7909 89
imp 259 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
* 1511 241
s 7919
+ 7920 1
= 7921 1589
imp 7922 89
all 7923
imp 7924 89
+ 1594 7919
= 17 7926
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
imp 7925 7931
imp 7932 89
imp 7933 89
imp 1586 7934
imp 7935 89
imp 7936 89
imp 259 7937
imp 7938 89
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
all 7943
imp 7944 89
+ 383 303
= 7946 345
+ 345 383
= 7948 306
* 1476 382
s 7950
+ 7951 1
= 7952 1660
imp 7953 89
all 7954
imp 7955 89
+ 1665 7950
= 17 7957
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
imp 7956 7962
imp 7963 89
imp 7964 89
imp 1657 7965
imp 7966 89
imp 7967 89
imp 259 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
= 381 1923
imp 7977 89
all 7978
imp 7979 89
+ 1928 112
= 17 7981
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
imp 7980 7986
imp 7987 89
imp 7988 89
imp 1920 7989
imp 7990 89
imp 7991 89
imp 259 7992
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
* 7863 1
* 8001 1686
= 8002 7865
= 2893 306
imp 8004 89
all 8005
imp 8006 89
= 1686 0
imp 8007 8008
= 2391 1043
imp 8010 89
all 8011
imp 8012 89
+ 1476 112
= 8014 1157
= 343 2776
imp 8016 89
all 8017
imp 8018 89
+ 2781 127
= 17 8020
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 8019 8025
imp 8026 89
imp 8027 89
imp 2773 8028
imp 8029 89
imp 8030 89
imp 259 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
+ 334 305
* 59 8040
= 8041 17
imp 8042 89
imp 410 8043
imp 8044 89
imp 8045 89
imp 8039 8046
imp 8047 89
imp 8048 89
imp 2941 8049
imp 8050 89
imp 8051 89
imp 8015 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 8013 8066
imp 8067 89
imp 8009 8068
imp 8069 89
imp 8003 8070
imp 8000 8071
imp 7945 8072
imp 7976 8073
imp 7949 8074
+ 306 345
= 8076 1043
* 1157 344
s 8078
+ 8079 1
= 8080 2576
imp 8081 89
all 8082
imp 8083 89
+ 2581 8078
= 17 8085
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
imp 8084 8090
imp 8091 89
imp 8092 89
imp 2573 8093
imp 8094 89
imp 8095 89
imp 259 8096
imp 8097 89
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
= 381 1589
imp 8105 89
all 8106
imp 8107 89
+ 1594 112
= 17 8109
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
imp 8108 8114
imp 8115 89
imp 8116 89
imp 1586 8117
imp 8118 89
imp 8119 89
imp 259 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
= 5229 7892
= 3123 1043
imp 8130 89
all 8131
imp 8132 89
= 5228 0
imp 8133 8134
= 2990 1511
imp 8136 89
all 8137
imp 8138 89
+ 1157 112
= 8140 1120
= 343 2916
imp 8142 89
all 8143
imp 8144 89
+ 2921 127
= 17 8146
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
imp 8145 8151
imp 8152 89
imp 8153 89
imp 2913 8154
imp 8155 89
imp 8156 89
imp 259 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
+ 260 334
* 59 8166
= 8167 17
imp 8168 89
imp 410 8169
imp 8170 89
imp 8171 89
imp 8165 8172
imp 8173 89
imp 8174 89
imp 3170 8175
imp 8176 89
imp 8177 89
imp 8141 8178
imp 8179 89
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
all 8190
imp 8191 89
imp 8139 8192
imp 8193 89
imp 8135 8194
imp 8195 89
imp 8129 8196
imp 8128 8197
imp 2965 8198
imp 8104 8199
imp 8077 8200
all 8201
+ 1043 306
= 8203 1511
= 381 1660
imp 8205 89
all 8206
imp 8207 89
+ 1665 112
= 17 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 8208 8214
imp 8215 89
imp 8216 89
imp 1657 8217
imp 8218 89
imp 8219 89
imp 259 8220
imp 8221 89
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
+ 1658 1
= 8229 1511
imp 8230 89
all 8231
imp 8232 89
= 7797 0
imp 8233 8234
= 3192 1476
imp 8236 89
all 8237
imp 8238 89
+ 1120 112
= 8240 2406
= 169 4566
imp 8242 89
all 8243
imp 8244 89
imp 8245 299
all 8246
all 8247
s 2906
* 8249 5
s 8250
= 304 8251
imp 8252 89
all 8253
imp 8254 89
* 1 8251
+ 8256 241
= 17 8257
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
imp 8255 8262
imp 8263 89
imp 8264 89
imp 8248 8265
imp 8266 89
imp 8267 89
imp 259 8268
imp 8269 89
imp 8270 89
all 8271
imp 8272 89
imp 8273 89
all 8274
imp 8275 89
= 343 3145
imp 8277 89
all 8278
imp 8279 89
+ 3150 127
= 17 8281
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
imp 8280 8286
imp 8287 89
imp 8288 89
imp 3142 8289
imp 8290 89
imp 8291 89
imp 259 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
+ 1035 260
* 59 8301
= 8302 17
imp 8303 89
imp 410 8304
imp 8305 89
imp 8306 89
imp 8300 8307
imp 8308 89
imp 8309 89
imp 8276 8310
imp 8311 89
imp 8312 89
imp 8241 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 8239 8327
imp 8328 89
imp 8235 8329
imp 8330 89
imp 7799 8331
imp 8228 8332
imp 3489 8333
imp 2673 8334
imp 8204 8335
all 8336
all 8337
+ 2574 1
= 8339 1476
imp 8340 89
all 8341
imp 8342 89
= 7829 0
imp 8343 8344
= 4332 1157
imp 8346 89
all 8347
imp 8348 89
+ 2406 112
= 8350 2638
= 169 7251
imp 8352 89
all 8353
imp 8354 89
imp 8355 299
all 8356
all 8357
s 3135
* 8359 5
s 8360
= 304 8361
imp 8362 89
all 8363
imp 8364 89
* 1 8361
+ 8366 241
= 17 8367
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
imp 8365 8372
imp 8373 89
imp 8374 89
imp 8358 8375
imp 8376 89
imp 8377 89
imp 259 8378
imp 8379 89
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
all 8384
imp 8385 89
= 343 8251
imp 8387 89
all 8388
imp 8389 89
+ 8256 127
= 17 8391
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
imp 8390 8396
imp 8397 89
imp 8398 89
imp 8248 8399
imp 8400 89
imp 8401 89
imp 259 8402
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
all 8408
imp 8409 89
+ 1156 1035
* 59 8411
= 8412 17
imp 8413 89
imp 410 8414
imp 8415 89
imp 8416 89
imp 8410 8417
imp 8418 89
imp 8419 89
imp 8386 8420
imp 8421 89
imp 8422 89
imp 8351 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
all 8435
imp 8436 89
imp 8349 8437
imp 8438 89
imp 8345 8439
imp 8440 89
imp 7831 8441
imp 410 8442
imp 5852 8443
imp 2801 8444
imp 5886 8445
all 8446
all 8447
all 8448
+ 2646 1
= 8450 1157
imp 8451 89
all 8452
imp 8453 89
imp 8454 1102
= 4443 1120
imp 8456 89
all 8457
imp 8458 89
+ 2638 112
= 8460 2766
= 169 7354
imp 8462 89
all 8463
imp 8464 89
imp 8465 299
all 8466
all 8467
s 4566
* 8469 5
s 8470
= 304 8471
imp 8472 89
all 8473
imp 8474 89
* 1 8471
+ 8476 241
= 17 8477
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 8475 8482
imp 8483 89
imp 8484 89
imp 8468 8485
imp 8486 89
imp 8487 89
imp 259 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
= 343 8361
imp 8497 89
all 8498
imp 8499 89
+ 8366 127
= 17 8501
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
imp 8500 8506
imp 8507 89
imp 8508 89
imp 8358 8509
imp 8510 89
imp 8511 89
imp 259 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
imp 8517 89
all 8518
imp 8519 89
imp 8520 1190
imp 8521 89
imp 8522 89
imp 8496 8523
imp 8524 89
imp 8525 89
imp 8461 8526
imp 8527 89
imp 8528 89
all 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
imp 8459 8540
imp 8541 89
imp 8455 8542
imp 8543 89
imp 1096 8544
imp 410 8545
imp 8039 8546
imp 2941 8547
imp 8015 8548
all 8549
all 8550
all 8551
all 8552
= 1033 1120
+ 2774 1
= 8555 382
imp 8556 89
all 8557
imp 8558 89
imp 8559 1102
= 1104 2406
imp 8561 89
all 8562
imp 8563 89
= 1109 2906
s 7243
= 169 8566
imp 8567 89
all 8568
imp 8569 89
imp 8570 299
all 8571
all 8572
s 7251
* 8574 5
s 8575
= 304 8576
imp 8577 89
all 8578
imp 8579 89
* 1 8576
+ 8581 241
= 17 8582
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
imp 8580 8587
imp 8588 89
imp 8589 89
imp 8573 8590
imp 8591 89
imp 8592 89
imp 259 8593
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
all 8599
imp 8600 89
imp 8601 1193
imp 8602 89
imp 8603 89
imp 8565 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
all 8610
imp 8611 89
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
imp 8564 8618
imp 8619 89
imp 8560 8620
imp 8621 89
imp 1096 8622
imp 410 8623
imp 1094 8624
imp 3170 8625
imp 8554 8626
all 8627
all 8628
all 8629
all 8630
all 8631
spec 1225 345 2104
spec 8632 383 8633
spec 8553 240 8634
spec 8449 303 8635
spec 8338 7863 8636
spec 8202 384 8637
spec 8075 7860 8638
= 7948 1
+ 383 241
s 8641
+ 345 382
s 8643
= 8644 193
refl 8642
law 8646
subst 8645 8641 344 2104 8647
+ 241 382
+ 51 8649
+ 51 8650
= 1 8644
= 8644 1
+ 8650 51
+ 382 344
+ 51 8655
+ 8656 51
= 8657 1
+ 8649 51
+ 51 8659
+ 8655 51
+ 51 8661
= 8662 231
= 8661 1
+ 51 382
+ 241 8665
+ 382 231
+ 51 1104
= 8667 8668
+ 344 8
+ 5 4015
= 8670 8671
all 8672
spec 34 241 2104
spec 8673 51 8674
spec 8669 382 8675
+ 382 51
+ 241 8677
+ 344 51
+ 382 8679
= 8680 1104
+ 1 344
= 4015 8682
spec 15 382 2104
spec 8683 51 8684
refl 8678
law 8686
subst 8681 8677 8665 8685 8687
+ 8655 1
+ 382 4015
= 8689 8690
+ 344 5
+ 8692 1
= 8693 8670
all 8694
spec 23 241 2104
spec 8695 382 8696
spec 8691 51 8697
subst 8664 8678 8666 8688 8698
subst 8664 8666 8650 8676 8699
refl 8660
law 8701
subst 8663 8659 8650 8700 8702
+ 8656 1
+ 51 8689
= 8704 8705
+ 51 5
+ 8707 1
+ 51 8
= 8708 8709
all 8710
spec 23 51 2104
spec 8711 8649 8712
spec 8706 51 8713
subst 8658 8660 8651 8703 8714
s 8650
= 1 8657
+ 8650 0
s 8718
+ 8656 0
s 8720
= 8721 193
add0 8650
law 8723
refl 8719
law 8725
subst 8722 8718 8650 8724 8726
addS 8650 0
law 8728
subst 8658 8719 8716 8727 8729
refl 8654
law 8731
subst 8717 8654 8716 8730 8732
= 8643 1
+ 8665 241
+ 51 344
+ 8736 382
= 8737 1
+ 51 5228
+ 51 7797
= 8740 231
spec 8683 241 8684
refl 8739
law 8743
subst 8741 5228 8649 8742 8744
+ 8736 1
+ 51 4015
= 8746 8747
spec 8711 382 8712
spec 8748 241 8749
subst 8738 8739 8650 8745 8750
+ 1 382
= 8643 8752
= 345 1
= 1 8679
= 8679 1
+ 382 0
s 8757
+ 344 0
s 8759
= 8760 193
add0 382
law 8762
refl 8758
law 8764
subst 8761 8757 382 8763 8765
addS 382 0
law 8767
subst 8756 8758 383 8766 8768
refl 8677
law 8770
subst 8755 8677 383 8769 8771
subst 8754 8677 8665 8685 8772
refl 8641
law 8774
subst 8753 383 8665 8773 8775
subst 8734 8735 8650 8751 8776
subst 8645 8641 8650 8777 8647
subst 8653 8716 8654 8733 8778
subst 8653 8654 8651 8715 8779
subst 8652 8642 8651 8780 8647
+ 51 241
+ 8665 8782
+ 8736 8665
= 8784 1
+ 382 8782
+ 51 8786
+ 344 8665
+ 51 8788
= 8789 231
= 8788 1
+ 344 231
= 8792 8747
+ 305 8
+ 5 4114
= 8794 8795
all 8796
spec 34 382 2104
spec 8797 51 8798
spec 8793 241 8799
subst 8791 8739 8650 8745 8800
refl 8787
law 8802
subst 8790 8786 8650 8801 8803
spec 8748 8782 8749
subst 8785 8787 8651 8804 8805
+ 8665 303
+ 8736 383
= 8808 8746
= 383 1
+ 241 51
= 1104 8752
spec 15 241 2104
spec 8812 51 8813
= 1 8677
= 8677 1
+ 241 0
s 8817
= 8758 193
add0 241
law 8820
refl 8818
law 8822
subst 8819 8817 241 8821 8823
addS 241 0
law 8825
subst 8816 8818 303 8824 8826
refl 8811
law 8828
subst 8815 8811 303 8827 8829
subst 8810 8811 8782 8814 8830
refl 8807
law 8832
subst 8809 303 8782 8831 8833
+ 1 383
= 7948 8835
refl 7946
law 8837
subst 8836 383 8665 8773 8838
subst 8640 8807 8783 8834 8839
subst 8640 8783 8651 8806 8840
subst 8640 8651 8642 8781 8841
subst 8640 8642 345 8648 8842
mp 7947 8639 8843
= 381 1478
imp 8845 89
all 8846
imp 8847 89
+ 1483 112
= 17 8849
imp 8850 89
all 8851
imp 8852 89
imp 8853 89
imp 8848 8854
imp 8855 89
imp 8856 89
imp 1475 8857
imp 8858 89
imp 8859 89
imp 259 8860
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
* 1476 112
s 8869
+ 8870 1
= 8871 1660
imp 8872 89
all 8873
imp 8874 89
+ 1665 8869
= 17 8876
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
imp 8875 8881
imp 8882 89
imp 8883 89
imp 1657 8884
imp 8885 89
imp 8886 89
imp 259 8887
imp 8888 89
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
imp 8868 8895
spec 1027 344 2104
spec 8896 17 8897
mp 1796 8898 2104
mp 7945 8844 8899
* 1511 112
s 8901
+ 8902 1
= 8903 1589
imp 8904 89
all 8905
imp 8906 89
+ 1594 8901
= 17 8908
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
imp 8907 8913
imp 8914 89
imp 8915 89
imp 1586 8916
imp 8917 89
imp 8918 89
imp 259 8919
imp 8920 89
imp 8921 89
all 8922
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
imp 3977 8927
spec 1027 382 2104
spec 8928 5 8929
mp 1820 8930 2104
mp 7918 8900 8931
* 1043 112
s 8933
+ 8934 1
= 8935 1923
imp 8936 89
all 8937
imp 8938 89
+ 1928 8933
= 17 8940
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
imp 8939 8945
imp 8946 89
imp 8947 89
imp 1920 8948
imp 8949 89
imp 8950 89
imp 259 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
imp 4324 8959
spec 1027 241 2104
spec 8960 1 8961
mp 4224 8962 2104
mp 7891 8932 8963
* 7863 384
* 8965 1686
= 8966 1
* 5 7860
* 8968 127
* 383 8969
* 384 1
* 8971 112
* 303 8972
+ 8970 8973
* 17 384
* 8975 241
* 345 8976
* 7863 5
* 8978 127
* 383 8979
+ 8977 8980
= 8981 1
* 383 17
* 303 17
+ 8983 8984
* 345 112
* 383 112
+ 8986 8987
* 193 112
= 8988 8989
= 1 305
= 1 8643
subst 8992 8641 344 2104 8775
refl 344
law 8994
subst 8991 344 8641 8993 8995
= 8988 1
+ 6872 6896
+ 17 8998
+ 17 8999
* 8642 17
* 8644 112
= 1 9002
= 9002 1
* 8651 17
+ 51 8656
* 9006 112
= 9007 1
* 51 17
* 8650 17
+ 9009 9010
* 51 112
* 8656 112
+ 9012 9013
= 9014 1
+ 17 9010
+ 112 9013
= 9017 113
= 9013 1
* 8649 17
+ 9009 9020
* 8655 112
+ 9012 9022
= 9023 1
+ 17 9020
+ 112 9022
= 9026 113
= 9022 1
+ 6882 6909
+ 6884 7538
= 9030 1
+ 6872 6909
* 112 382
+ 9033 7538
+ 9033 1
= 9034 9035
refl 9032
law 9037
subst 9036 6909 6896 7543 9038
+ 1 7538
= 9030 9040
refl 9029
law 9042
subst 9041 6882 6872 6890 9043
subst 9031 9032 8998 9039 9044
* 8655 1
+ 6861 6860
= 9046 9047
* 8692 1
+ 6860 59
= 9049 9050
all 9051
spec 80 241 2104
spec 9052 382 9053
spec 9048 17 9054
subst 9028 9029 8998 9045 9055
refl 9025
law 9057
subst 9027 9020 8998 9056 9058
+ 1 9022
= 9023 9060
spec 56 17 2104
refl 9021
law 9063
subst 9061 9009 17 9062 9064
subst 9024 9025 8999 9059 9065
* 8656 1
+ 55 9046
= 9067 9068
* 8707 1
+ 55 59
= 9070 9071
all 9072
spec 80 51 2104
spec 9073 8649 9074
spec 9069 17 9075
subst 9019 9021 8999 9066 9076
refl 9016
law 9078
subst 9018 9010 8999 9077 9079
+ 1 9013
= 9014 9081
refl 9011
law 9083
subst 9082 9009 17 9062 9084
subst 9015 9016 9000 9080 9085
* 9006 1
+ 55 9067
= 9087 9088
spec 9073 8650 9074
spec 9089 17 9090
subst 9008 9011 9000 9086 9091
= 9002 6911
refl 9001
law 9094
subst 9093 8642 8651 8780 9095
subst 9004 9005 9000 9092 9096
subst 9003 9001 9000 9097 9095
+ 17 6896
+ 17 6872
+ 9099 9100
* 112 344
+ 112 9102
+ 112 9033
+ 9103 9104
= 9105 1
+ 6896 9100
+ 17 9107
+ 9102 9104
+ 112 9109
= 9110 113
= 9109 1
+ 6896 6872
+ 17 9113
+ 9102 9033
+ 112 9115
= 9116 113
+ 9102 1
+ 1 9102
= 9118 9119
spec 15 6896 2104
spec 9120 6872 9121
refl 9114
law 9123
subst 9117 9113 8998 9122 9124
+ 9102 113
+ 112 9118
= 9126 9127
* 127 305
+ 9129 8
+ 9129 1
+ 5 9131
= 9130 9132
all 9133
spec 34 6896 2104
spec 9134 17 9135
spec 9128 6872 9136
subst 9112 9114 8999 9125 9137
refl 9108
law 9139
subst 9111 9107 8999 9138 9140
+ 9103 1
= 9142 9127
+ 4739 1
+ 127 8
= 9144 9145
all 9146
spec 23 17 2104
spec 9147 6896 9148
spec 9143 9100 9149
subst 9106 9108 9000 9141 9150
+ 9099 8984
+ 9103 8987
= 9153 9142
= 8987 1
* 8782 17
* 8665 112
= 9157 1
+ 9009 6882
+ 9012 6884
= 9160 1
+ 17 6882
+ 112 6884
= 9163 113
refl 9162
law 9165
subst 9164 6882 6872 6890 9166
+ 1 6884
= 9160 9168
refl 9159
law 9170
subst 9169 9009 17 9062 9171
subst 9161 9162 9100 9167 9172
* 8665 1
+ 55 6861
= 9174 9175
spec 9073 241 9074
spec 9176 17 9177
subst 9158 9159 9100 9173 9178
= 8987 6911
refl 8984
law 9181
subst 9180 303 8782 8831 9182
subst 9155 9156 9100 9179 9183
refl 9152
law 9185
subst 9154 8984 9100 9184 9186
+ 1 8987
= 8988 9188
= 8986 1
* 8665 17
* 8736 112
= 9192 1
+ 9009 6909
+ 9012 7538
= 9195 1
+ 17 6909
+ 112 7538
= 9198 113
refl 9197
law 9200
subst 9199 6909 6896 7543 9201
= 9195 9040
refl 9194
law 9204
subst 9203 9009 17 9062 9205
subst 9196 9197 9099 9202 9206
* 8736 1
+ 55 6860
= 9208 9209
spec 9073 382 9074
spec 9210 17 9211
subst 9193 9194 9099 9207 9212
= 8986 6911
refl 8983
law 9215
subst 9214 383 8665 8773 9216
subst 9190 9191 9099 9213 9217
refl 8985
law 9219
subst 9189 8983 9099 9218 9220
subst 8997 9152 9101 9187 9221
subst 8997 9101 9000 9151 9222
subst 8997 9000 9001 9098 9223
subst 8990 8641 344 8996 9224
* 345 1
+ 9226 8980
= 9227 8988
= 1 8976
+ 382 303
= 9230 344
imp 4012 1102
imp 2433 6703
imp 9233 89
imp 9234 89
imp 4021 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
all 9247
imp 9248 89
imp 4019 9249
imp 9250 89
imp 9232 9251
imp 9252 89
+ 344 383
= 9254 305
imp 8000 4102
imp 1796 9256
imp 6978 9257
imp 9255 9258
imp 7004 9259
+ 305 345
= 9261 334
imp 8128 4225
imp 3059 9263
imp 7055 9264
imp 9262 9265
imp 7029 9266
all 9267
+ 334 306
= 9269 260
imp 8228 2530
imp 1184 9271
imp 1147 9272
imp 9270 9273
imp 7087 9274
all 9275
all 9276
imp 4045 4435
imp 2433 9278
imp 4021 9279
imp 7145 9280
all 9281
all 9282
all 9283
imp 7158 1102
imp 7191 1190
imp 9286 89
imp 9287 89
imp 4593 9288
imp 9289 89
imp 9290 89
imp 7167 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
imp 7165 9305
imp 9306 89
imp 9285 9307
imp 9308 89
imp 4144 1443
imp 3035 9310
imp 4120 9311
imp 9309 9312
all 9313
all 9314
all 9315
all 9316
= 7230 382
imp 9318 89
all 9319
imp 9320 89
imp 9321 1102
= 1104 1148
imp 9323 89
all 9324
imp 9325 89
= 1109 2905
imp 7278 1193
imp 9328 89
imp 9329 89
imp 9327 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
all 9342
imp 9343 89
imp 9326 9344
imp 9345 89
imp 9322 9346
imp 9347 89
= 1033 1119
imp 3236 1444
imp 9349 9350
imp 9348 9351
all 9352
all 9353
all 9354
all 9355
all 9356
spec 1453 344 2104
spec 9357 382 9358
spec 9317 127 9359
spec 9284 303 9360
spec 9277 17 9361
spec 9268 5 9362
spec 9260 7860 9363
mp 9253 9364 2104
= 9254 1
subst 8992 8641 8650 8777 8775
= 9254 4015
refl 9230
law 9369
subst 9368 303 8782 8831 9370
subst 9366 8786 8650 8801 9371
subst 9366 8650 8641 9367 9372
subst 9366 8641 344 2104 9373
mp 9231 9365 9374
mp 1796 9375 2104
mp 1820 9376 2104
mp 7891 9377 8963
refl 8969
law 9379
subst 9229 8969 17 9378 9380
* 383 1
+ 8986 9382
= 9383 8988
= 1 8979
= 8641 344
imp 5821 2490
imp 5852 2534
imp 9388 89
imp 9389 89
imp 2433 9390
imp 9391 89
imp 9392 89
imp 5828 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
all 9405
imp 9406 89
imp 5826 9407
imp 9408 89
imp 9387 9409
imp 9410 89
= 2990 306
imp 9412 89
all 9413
imp 9414 89
imp 9415 1102
= 2391 334
imp 9417 89
all 9418
imp 9419 89
= 8014 1156
imp 8039 1190
imp 9422 89
imp 9423 89
imp 3035 9424
imp 9425 89
imp 9426 89
imp 9421 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
imp 9438 89
all 9439
imp 9440 89
imp 9420 9441
imp 9442 89
imp 9416 9443
imp 9444 89
= 8643 305
* 8001 127
= 9447 112
imp 4324 9448
imp 7945 9449
imp 6978 9450
imp 9446 9451
imp 9445 9452
= 3192 1043
imp 9454 89
all 9455
imp 9456 89
imp 9457 4013
= 2990 260
imp 9459 89
all 9460
imp 9461 89
= 8140 1119
imp 8165 4051
imp 9464 89
imp 9465 89
imp 3236 9466
imp 9467 89
imp 9468 89
imp 9463 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 9462 9483
imp 9484 89
imp 9458 9485
imp 9486 89
+ 306 344
= 9488 334
= 1539 127
imp 3977 9490
imp 2965 9491
imp 7055 9492
imp 9489 9493
imp 9487 9494
all 9495
= 4332 1511
imp 9497 89
all 9498
imp 9499 89
imp 9500 4112
= 3192 1035
imp 9502 89
all 9503
imp 9504 89
= 8240 1148
imp 8300 4150
imp 9507 89
imp 9508 89
imp 4380 9509
imp 9510 89
imp 9511 89
imp 9506 9512
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
all 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 9505 9526
imp 9527 89
imp 9501 9528
imp 9529 89
+ 1043 305
= 9531 260
imp 8868 2063
imp 3489 9533
imp 1147 9534
imp 9532 9535
imp 9530 9536
all 9537
all 9538
= 4443 1476
imp 9540 89
all 9541
imp 9542 89
imp 9543 4236
= 4332 1156
imp 9545 89
all 9546
imp 9547 89
= 8350 1111
imp 8410 4274
imp 9550 89
imp 9551 89
imp 4490 9552
imp 9553 89
imp 9554 89
imp 9549 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
all 9567
imp 9568 89
imp 9548 9569
imp 9570 89
imp 9544 9571
imp 9572 89
imp 410 2530
imp 5852 9574
imp 2433 9575
imp 5828 9576
imp 9573 9577
all 9578
all 9579
all 9580
= 4547 1157
imp 9582 89
all 9583
imp 9584 89
imp 9585 1102
= 4443 1119
imp 9587 89
all 9588
imp 9589 89
= 8460 2398
imp 4593 8523
imp 9592 89
imp 9593 89
imp 9591 9594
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
imp 9590 9608
imp 9609 89
imp 9586 9610
imp 9611 89
imp 8039 1443
imp 3035 9613
imp 9421 9614
imp 9612 9615
all 9616
all 9617
all 9618
all 9619
spec 9357 383 9358
spec 9620 112 9621
spec 9581 241 9622
spec 9539 17 9623
spec 9496 384 9624
spec 9453 1 9625
mp 9411 9626 2104
mp 9386 9627 2104
mp 1796 9628 2104
mp 7918 9629 8931
mp 4224 9630 2104
refl 8972
law 9632
subst 9385 8972 17 9631 9633
subst 9384 17 8972 9634 9220
subst 9228 17 8969 9381 9635
subst 8982 8985 7863 9225 9636
* 5 112
* 1 9638
* 112 241
* 5 9640
* 1 9641
* 241 382
* 112 9643
* 5 9644
* 1 9645
* 5 9033
* 1 9647
* 5 127
* 1 9649
* 127 241
* 5 9651
* 1 9652
* 127 9643
* 5 9654
* 1 9655
* 127 382
* 5 9657
* 1 9658
+ 9656 9659
+ 9653 9660
+ 9650 9661
+ 9648 9662
+ 9646 9663
+ 9642 9664
+ 9639 9665
= 1 8981
+ 9646 9648
+ 9642 9668
+ 9639 9669
+ 9662 9670
* 17 9643
* 5 9672
* 382 344
* 241 9674
* 17 9675
* 5 9676
* 241 344
* 17 9678
* 5 9679
+ 9677 9680
+ 9673 9681
+ 6873 9682
* 17 127
* 5 9684
* 17 9657
* 5 9686
* 127 9674
* 17 9688
* 5 9689
* 127 344
* 17 9691
* 5 9692
+ 9690 9693
+ 9687 9694
+ 9685 9695
+ 9683 9696
= 9697 1
+ 9648 9661
+ 9646 9699
+ 9642 9700
+ 9639 9701
+ 9650 9702
+ 9693 9682
+ 9690 9704
+ 9687 9705
+ 9685 9706
+ 6873 9707
= 9708 1
+ 9650 9701
+ 9639 9710
+ 6873 9706
+ 9685 9712
+ 9685 1
= 9713 9714
= 9712 1
+ 9650 9700
+ 9642 9717
+ 6873 9705
+ 9687 9719
+ 9687 1
= 9720 9721
= 9719 1
+ 9650 9699
+ 9646 9724
+ 6873 9704
+ 9690 9726
+ 9690 1
= 9727 9728
+ 9693 1
+ 6873 9730
+ 6873 1
+ 9693 9732
= 9731 9733
* 17 9033
+ 9735 8
+ 9735 1
+ 5 9737
= 9736 9738
all 9739
spec 34 9650 2104
spec 9740 9648 9741
spec 9734 9661 9742
refl 9725
law 9744
subst 9729 9724 9663 9743 9745
+ 6873 9728
+ 9690 9732
= 9747 9748
spec 9740 9646 9741
spec 9749 9699 9750
subst 9723 9725 9664 9746 9751
refl 9718
law 9753
subst 9722 9717 9664 9752 9754
+ 6873 9721
+ 9687 9732
= 9756 9757
spec 9740 9642 9741
spec 9758 9700 9759
subst 9716 9718 9665 9755 9760
refl 9711
law 9762
subst 9715 9710 9665 9761 9763
+ 6873 9714
+ 9685 9732
= 9765 9766
spec 9740 9639 9741
spec 9767 9701 9768
subst 9709 9711 9666 9764 9769
+ 9661 9670
+ 9650 9771
+ 9682 9696
+ 6873 9773
= 9774 9732
= 9773 1
+ 9648 9660
+ 9646 9777
+ 9642 9778
+ 9639 9779
+ 9653 9780
+ 9693 9681
+ 9690 9782
+ 9687 9783
+ 9685 9784
+ 9673 9785
= 9786 1
+ 9653 9779
+ 9639 9788
+ 9673 9784
+ 9685 9790
= 9791 9714
= 9790 1
+ 9653 9778
+ 9642 9794
+ 9673 9783
+ 9687 9796
= 9797 9721
= 9796 1
+ 9653 9777
+ 9646 9800
+ 9673 9782
+ 9690 9802
= 9803 9728
+ 9673 9730
+ 9673 1
+ 9693 9806
= 9805 9807
* 112 9674
* 17 9809
+ 9810 8
+ 9810 1
+ 5 9812
= 9811 9813
all 9814
spec 34 9653 2104
spec 9815 9648 9816
spec 9808 9660 9817
refl 9801
law 9819
subst 9804 9800 9699 9818 9820
+ 9673 9728
+ 9690 9806
= 9822 9823
spec 9815 9646 9816
spec 9824 9777 9825
subst 9799 9801 9700 9821 9826
refl 9795
law 9828
subst 9798 9794 9700 9827 9829
+ 9673 9721
+ 9687 9806
= 9831 9832
spec 9815 9642 9816
spec 9833 9778 9834
subst 9793 9795 9701 9830 9835
refl 9789
law 9837
subst 9792 9788 9701 9836 9838
+ 9673 9714
+ 9685 9806
= 9840 9841
spec 9815 9639 9816
spec 9842 9779 9843
subst 9787 9789 9702 9839 9844
+ 9660 9670
+ 9653 9846
+ 9681 9696
+ 9673 9848
= 9849 9806
= 9848 1
+ 9648 9659
+ 9646 9852
+ 9642 9853
+ 9639 9854
+ 9656 9855
+ 9693 9680
+ 9690 9857
+ 9687 9858
+ 9685 9859
+ 9677 9860
= 9861 1
+ 9656 9854
+ 9639 9863
+ 9677 9859
+ 9685 9865
= 9866 9714
= 9865 1
+ 9656 9853
+ 9642 9869
+ 9677 9858
+ 9687 9871
= 9872 9721
= 9871 1
+ 9656 9852
+ 9646 9875
+ 9677 9857
+ 9690 9877
= 9878 9728
+ 9677 9730
+ 9677 1
+ 9693 9881
= 9880 9882
* 344 305
* 382 9884
* 112 9885
* 17 9886
+ 9887 8
+ 9887 1
+ 5 9889
= 9888 9890
all 9891
spec 34 9656 2104
spec 9892 9648 9893
spec 9883 9659 9894
refl 9876
law 9896
subst 9879 9875 9777 9895 9897
+ 9677 9728
+ 9690 9881
= 9899 9900
spec 9892 9646 9893
spec 9901 9852 9902
subst 9874 9876 9778 9898 9903
refl 9870
law 9905
subst 9873 9869 9778 9904 9906
+ 9677 9721
+ 9687 9881
= 9908 9909
spec 9892 9642 9893
spec 9910 9853 9911
subst 9868 9870 9779 9907 9912
refl 9864
law 9914
subst 9867 9863 9779 9913 9915
+ 9677 9714
+ 9685 9881
= 9917 9918
spec 9892 9639 9893
spec 9919 9854 9920
subst 9862 9864 9780 9916 9921
+ 9659 9670
+ 9656 9923
+ 9680 9696
+ 9677 9925
= 9926 9881
= 9925 1
+ 9659 9669
+ 9639 9929
+ 9680 9695
+ 9685 9931
= 9932 9714
= 9931 1
+ 9659 9668
+ 9642 9935
+ 9680 9694
+ 9687 9937
= 9938 9721
= 9937 1
+ 9659 9648
+ 9646 9941
+ 9680 9693
+ 9690 9943
= 9944 9728
+ 9680 1
+ 1 9680
= 9946 9947
spec 15 9659 2104
spec 9948 9648 9949
refl 9942
law 9951
subst 9945 9941 9852 9950 9952
+ 9680 9728
+ 9690 9946
= 9954 9955
* 382 305
* 112 9957
* 17 9958
+ 9959 8
+ 9959 1
+ 5 9961
= 9960 9962
all 9963
spec 34 9659 2104
spec 9964 9646 9965
spec 9956 9648 9966
subst 9940 9942 9853 9953 9967
refl 9936
law 9969
subst 9939 9935 9853 9968 9970
+ 9680 9721
+ 9687 9946
= 9972 9973
spec 9964 9642 9965
spec 9974 9668 9975
subst 9934 9936 9854 9971 9976
refl 9930
law 9978
subst 9933 9929 9854 9977 9979
+ 9680 9714
+ 9685 9946
= 9981 9982
spec 9964 9639 9965
spec 9983 9669 9984
subst 9928 9930 9855 9980 9985
refl 9924
law 9987
subst 9927 9923 9855 9986 9988
+ 9681 1
+ 9677 9946
= 9990 9991
+ 9887 5
+ 9993 1
= 9994 9888
all 9995
spec 23 9656 2104
spec 9996 9659 9997
spec 9992 9670 9998
subst 9851 9924 9856 9989 9999
subst 9851 9856 9780 9922 10000
refl 9847
law 10002
subst 9850 9846 9780 10001 10003
+ 9682 1
+ 9673 9990
= 10005 10006
+ 9810 5
+ 10008 1
= 10009 9811
all 10010
spec 23 9653 2104
spec 10011 9660 10012
spec 10007 9670 10013
subst 9776 9847 9781 10004 10014
subst 9776 9781 9702 9845 10015
refl 9772
law 10017
subst 9775 9771 9702 10016 10018
+ 9683 1
+ 6873 10005
= 10020 10021
+ 9735 5
+ 10023 1
= 10024 9736
all 10025
spec 23 9650 2104
spec 10026 9661 10027
spec 10022 9670 10028
subst 9698 9772 9703 10019 10029
subst 9698 9703 9666 9770 10030
+ 9662 8973
+ 9683 8980
= 10033 10020
= 8980 1
+ 9639 9648
* 8782 10036
+ 9685 9693
* 8665 10038
= 10039 1
+ 9642 9646
+ 10036 10041
+ 9687 9690
+ 10038 10043
= 10044 1
+ 9648 10041
+ 9639 10046
+ 9693 10043
+ 9685 10048
= 10049 9714
= 10048 1
+ 9648 9646
+ 9642 10052
+ 9693 9690
+ 9687 10054
= 10055 9721
+ 1 9693
= 9730 10057
spec 15 9648 2104
spec 10058 9646 10059
refl 10053
law 10061
subst 10056 10052 9668 10060 10062
+ 9693 9721
+ 9687 9730
= 10064 10065
* 241 305
* 112 10067
* 17 10068
+ 10069 8
+ 10069 1
+ 5 10071
= 10070 10072
all 10073
spec 34 9648 2104
spec 10074 9642 10075
spec 10066 9646 10076
subst 10051 10053 9669 10063 10077
refl 10047
law 10079
subst 10050 10046 9669 10078 10080
+ 10038 1
+ 9685 9730
= 10082 10083
* 17 9640
+ 10085 5
+ 10086 1
+ 10085 8
= 10087 10088
all 10089
spec 23 9639 2104
spec 10090 9648 10091
spec 10084 10041 10092
subst 10045 10047 9670 10081 10093
* 51 10036
* 241 10036
+ 10095 10096
* 51 10038
* 382 10038
+ 10098 10099
= 10100 1
+ 10036 10096
+ 10038 10099
= 10103 10082
= 10099 1
* 241 9639
* 241 9648
+ 10106 10107
* 382 9685
* 382 9693
+ 10109 10110
= 10111 1
+ 9642 10107
+ 9687 10110
= 10114 9721
= 10110 1
* 241 9647
* 1 10117
* 382 9692
* 5 10119
= 10120 59
= 10119 1
* 241 9033
* 5 10123
* 382 9691
* 17 10125
= 10126 70
= 10125 1
* 9640 382
* 9657 1
* 127 6861
= 10130 10131
* 6907 1
* 241 59
= 10133 10134
all 10135
spec 86 112 2104
spec 10136 241 10137
spec 10132 382 10138
* 241 112
* 10140 382
* 382 127
* 10142 344
= 10143 7527
spec 6888 112 6889
refl 10141
law 10146
subst 10144 10140 9640 10145 10147
= 1 10143
* 10142 1
* 127 1
* 382 10151
= 10150 10152
spec 6925 112 6926
spec 10153 382 10154
subst 10149 10141 10123 10155 10147
subst 10128 10141 10129 10148 10156
subst 10128 10129 9644 10139 10157
refl 10124
law 10159
subst 10127 10123 9644 10158 10160
* 6894 9033
spec 6899 9033 6905
* 6907 9033
* 6909 9691
* 1 9691
= 10165 10166
refl 10164
law 10168
subst 10167 6907 6894 6913 10169
= 1 10165
spec 6920 9033 6927
subst 10171 10164 10117 10172 10169
subst 10122 10164 10162 10170 10173
subst 10122 10162 10124 10163 10174
subst 10122 10124 9645 10161 10175
refl 10118
law 10177
subst 10121 10117 9645 10176 10178
* 1 241
* 10180 9647
* 7547 1
* 5 6861
= 10182 10183
spec 86 1 2104
spec 85 241 10185
spec 10184 9647 10186
* 241 1
* 10188 9647
* 7555 9692
* 1 9692
= 10190 10191
spec 6888 1 6889
refl 10189
law 10194
subst 10192 10188 10180 10193 10195
= 1 10190
* 7555 1
* 382 59
= 10198 10199
spec 6925 1 6926
spec 10200 9647 10201
subst 10197 10189 10107 10202 10195
subst 10116 10189 10181 10196 10203
subst 10116 10181 10118 10187 10204
subst 10116 10118 9646 10179 10205
refl 10113
law 10207
subst 10115 10107 9646 10206 10208
+ 1 10110
= 10111 10210
= 10109 1
* 241 9638
* 1 10213
* 382 9684
* 5 10215
= 10216 59
= 10215 1
* 5 10140
* 17 10142
= 10220 70
refl 10219
law 10222
subst 10221 10140 9640 10145 10223
* 6894 112
spec 6899 112 6905
* 6907 112
* 6909 127
* 1 127
= 10228 10229
refl 10227
law 10231
subst 10230 6907 6894 6913 10232
= 1 10228
spec 6920 112 6927
subst 10234 10227 10213 10235 10232
subst 10218 10227 10225 10233 10236
subst 10218 10225 10219 10226 10237
subst 10218 10219 9641 10224 10238
refl 10214
law 10240
subst 10217 10213 9641 10239 10241
* 10180 9638
spec 10184 9638 10186
* 10188 9638
* 7555 9684
* 1 9684
= 10246 10247
refl 10245
law 10249
subst 10248 10188 10180 10193 10250
= 1 10246
spec 10200 9638 10201
subst 10252 10245 10106 10253 10250
subst 10212 10245 10243 10251 10254
subst 10212 10243 10214 10244 10255
subst 10212 10214 9642 10242 10256
refl 10108
law 10258
subst 10211 10106 9642 10257 10259
subst 10112 10113 10041 10209 10260
* 382 9714
+ 10109 6861
= 10262 10263
* 344 8
+ 6921 6860
= 10265 10266
all 10267
spec 74 241 2104
spec 10268 9639 10269
spec 10264 9648 10270
subst 10105 10108 10041 10261 10271
refl 10102
law 10273
subst 10104 10096 10041 10272 10274
+ 1 10099
= 10100 10276
= 10098 1
* 51 9639
* 51 9648
+ 10279 10280
* 51 9685
* 51 9693
+ 10282 10283
= 10284 1
+ 9639 10280
+ 9685 10283
= 10287 9714
spec 56 9648 2104
refl 10286
law 10290
subst 10288 10280 9648 10289 10291
+ 1 10283
= 10284 10293
spec 56 9639 2104
refl 10281
law 10296
subst 10294 10279 9639 10295 10297
subst 10285 10286 10036 10292 10298
* 51 9714
+ 10282 55
= 10300 10301
* 51 8
+ 245 55
= 10303 10304
all 10305
spec 74 51 2104
spec 10306 9639 10307
spec 10302 9648 10308
subst 10278 10281 10036 10299 10309
refl 10097
law 10311
subst 10277 10095 10036 10310 10312
subst 10101 10102 10042 10275 10313
spec 9176 10036 9177
subst 10040 10097 10042 10314 10315
subst 10040 10042 9670 10094 10316
* 8782 8972
* 8665 8979
= 10319 9174
= 8979 1
* 1 7547
+ 64 10322
* 10323 112
* 5 7549
+ 6877 10325
* 10326 127
= 10327 1
* 64 112
* 10322 112
+ 10329 10330
* 6877 127
* 10325 127
+ 10332 10333
= 10334 1
+ 9639 10330
+ 9685 10333
= 10337 9714
= 10333 1
* 7547 112
* 1 10340
* 7549 127
* 5 10342
= 10343 59
= 10342 1
* 5 6884
* 344 127
* 17 10347
= 10348 70
spec 7541 112 7542
refl 10346
law 10351
subst 10349 6884 9033 10350 10352
spec 7552 112 7553
subst 10345 10346 9647 10353 10354
refl 10341
law 10356
subst 10344 10340 9647 10355 10357
* 10325 1
* 5 7550
= 10359 10360
spec 85 7547 10185
spec 10361 112 10362
subst 10339 10341 9648 10358 10363
refl 10336
law 10365
subst 10338 10330 9648 10364 10366
+ 1 10333
= 10334 10368
* 6877 1
* 5 70
= 10370 10371
spec 85 5 10185
spec 10372 112 10373
refl 10331
law 10375
subst 10369 10329 9639 10374 10376
subst 10335 10336 10036 10367 10377
* 10326 1
+ 10370 10359
= 10379 10380
+ 6879 5
* 10382 1
+ 6943 59
= 10383 10384
all 10385
spec 80 64 2104
spec 10386 10322 10387
spec 10381 112 10388
subst 10328 10331 10036 10378 10389
= 8979 10229
= 8978 1
+ 5 7547
* 10393 1
+ 17 7549
* 10395 5
= 10396 1
+ 59 10182
* 7549 5
+ 69 10399
= 10400 1
+ 64 10182
+ 6877 10399
+ 6877 1
= 10403 10404
= 10399 1
* 5 6887
* 5 344
* 17 10408
= 10409 1
* 64 382
spec 10372 382 10373
* 69 344
= 10413 7527
refl 2062
law 10415
subst 10414 59 64 4001 10416
= 1 10413
spec 6903 1 6904
spec 84 382 10419
subst 10418 2062 10407 10420 10416
subst 10410 2062 10411 10417 10421
subst 10410 10411 10322 10412 10422
* 17 6921
= 10424 70
spec 7541 1 7542
refl 10183
law 10427
subst 10425 6861 6887 10426 10428
spec 7552 1 7553
subst 10406 10183 10407 10429 10430
subst 10406 10407 10322 10423 10431
refl 10402
law 10433
subst 10405 10182 10322 10432 10434
+ 1 10399
= 10400 10436
refl 10398
law 10438
subst 10437 59 64 4001 10439
subst 10401 10402 10323 10435 10440
* 10395 1
+ 70 7550
= 10442 10443
* 135 1
+ 480 59
= 10445 10446
all 10447
spec 80 5 2104
spec 10448 7547 10449
spec 10444 1 10450
subst 10397 10398 10323 10441 10451
= 8978 64
= 7863 1
* 8665 5
* 8736 17
= 10456 1
+ 245 7555
+ 9009 7557
= 10459 1
+ 5 7555
+ 17 7557
= 10462 25
refl 10461
law 10464
subst 10463 7555 7547 7560 10465
+ 1 7557
= 10459 10467
spec 56 5 2104
refl 10458
law 10470
subst 10468 245 5 10469 10471
subst 10460 10461 10393 10466 10472
spec 9210 5 9211
subst 10457 10458 10393 10473 10474
= 7863 3998
refl 384
law 10477
subst 10476 383 8665 8773 10478
subst 10454 10455 10393 10475 10479
refl 8971
law 10481
subst 10453 384 10393 10480 10482
subst 10392 10394 10323 10452 10483
subst 10391 8971 10323 10484 9633
subst 10321 10324 10036 10390 10485
refl 10318
law 10487
subst 10320 8972 10036 10486 10488
* 1 8979
= 8980 10490
refl 8973
law 10492
subst 10491 303 8782 8831 10493
subst 10035 10318 10037 10489 10494
subst 10035 10037 9670 10317 10495
refl 10032
law 10497
subst 10034 8973 9670 10496 10498
+ 1 8980
= 8981 10500
= 8977 1
+ 9650 9653
* 8665 10503
+ 6873 9673
* 8736 10505
= 10506 1
+ 10503 9660
+ 10505 1
+ 6873 9806
= 10509 10510
spec 10026 9653 10027
spec 10511 9660 10512
* 51 10503
* 382 10503
+ 10514 10515
* 51 10505
* 344 10505
+ 10517 10518
= 10519 1
+ 10503 10515
+ 10505 10518
= 10522 10509
= 10518 1
+ 9659 9656
spec 9948 9656 9949
* 382 9650
* 382 9653
+ 10527 10528
* 344 6873
* 344 9673
+ 10530 10531
= 10532 1
+ 9659 10528
+ 9680 10531
= 10535 9946
= 10531 1
* 382 9652
* 1 10538
* 344 9672
* 5 10540
= 10541 59
= 10540 1
* 382 9651
* 5 10544
* 344 9643
* 17 10546
= 10547 70
= 10546 1
* 382 241
* 127 10550
* 344 382
* 241 10552
= 10553 10188
spec 7541 241 7542
refl 10551
law 10556
subst 10554 10550 9643 10555 10557
* 9657 241
* 9678 1
* 241 6860
= 10560 10561
all 10200
spec 86 127 2104
spec 10563 382 10564
spec 10562 241 10565
* 10142 241
* 344 241
* 10568 382
= 10569 6887
spec 7541 127 7542
refl 10567
law 10572
subst 10570 10142 9657 10571 10573
= 1 10569
* 10568 1
* 344 10188
= 10576 10577
spec 7572 127 7573
spec 10578 241 10579
subst 10575 10567 10544 10580 10573
subst 10549 10567 10559 10574 10581
subst 10549 10559 10551 10566 10582
subst 10549 10551 9654 10558 10583
refl 10545
law 10585
subst 10548 10544 9654 10584 10586
* 7547 9651
spec 7552 9651 7553
* 7555 9651
* 7557 9643
* 1 9643
= 10591 10592
refl 10590
law 10594
subst 10593 7555 7547 7560 10595
= 1 10591
spec 7567 9651 7574
subst 10597 10590 10538 10598 10595
subst 10543 10590 10588 10596 10599
subst 10543 10588 10545 10589 10600
subst 10543 10545 9655 10587 10601
refl 10539
law 10603
subst 10542 10538 9655 10602 10604
* 6887 9652
* 10408 1
* 5 6860
= 10607 10608
spec 85 382 10185
spec 10609 9652 10610
* 6861 9652
* 6921 9672
* 1 9672
= 10613 10614
refl 10612
law 10616
subst 10615 6861 6887 10426 10617
= 1 10613
spec 7572 1 7573
spec 6924 9652 10620
subst 10619 10612 10528 10621 10617
subst 10537 10612 10606 10618 10622
subst 10537 10606 10539 10611 10623
subst 10537 10539 9656 10605 10624
refl 10534
law 10626
subst 10536 10528 9656 10625 10627
+ 1 10531
= 10532 10629
= 10530 1
* 382 9649
* 1 10632
* 344 6872
* 5 10634
= 10635 59
= 10634 1
* 5 10142
* 17 10568
= 10639 70
refl 10638
law 10641
subst 10640 10142 9657 10571 10642
* 7547 127
spec 7552 127 7553
* 7555 127
* 7557 241
= 10647 10180
refl 10646
law 10649
subst 10648 7555 7547 7560 10650
= 1 10647
spec 7567 127 7574
subst 10652 10646 10632 10653 10650
subst 10637 10646 10644 10651 10654
subst 10637 10644 10638 10645 10655
subst 10637 10638 9658 10643 10656
refl 10633
law 10658
subst 10636 10632 9658 10657 10659
* 6887 9649
spec 10609 9649 10610
* 6861 9649
* 6921 6872
* 1 6872
= 10664 10665
refl 10663
law 10667
subst 10666 6861 6887 10426 10668
= 1 10664
spec 6924 9649 10620
subst 10670 10663 10527 10671 10668
subst 10631 10663 10661 10669 10672
subst 10631 10661 10633 10662 10673
subst 10631 10633 9659 10660 10674
refl 10529
law 10676
subst 10630 10527 9659 10675 10677
subst 10533 10534 10525 10628 10678
* 344 9732
+ 10530 6860
= 10680 10681
* 305 8
* 305 1
+ 7568 10684
= 10683 10685
all 10686
spec 74 382 2104
spec 10687 9650 10688
spec 10682 9653 10689
subst 10524 10529 10525 10679 10690
subst 10524 10525 9660 10526 10691
refl 10521
law 10693
subst 10523 10515 9660 10692 10694
+ 1 10518
= 10519 10696
= 10517 1
* 51 9650
* 51 9653
+ 10699 10700
* 51 6873
* 51 9673
+ 10702 10703
= 10704 1
+ 9650 10700
+ 6873 10703
= 10707 9732
spec 56 9653 2104
refl 10706
law 10710
subst 10708 10700 9653 10709 10711
+ 1 10703
= 10704 10713
spec 56 9650 2104
refl 10701
law 10716
subst 10714 10699 9650 10715 10717
subst 10705 10706 10503 10712 10718
* 51 9732
+ 10702 55
= 10720 10721
spec 10306 9650 10307
spec 10722 9653 10723
subst 10698 10701 10503 10719 10724
refl 10516
law 10726
subst 10697 10514 10503 10725 10727
subst 10520 10521 10508 10695 10728
spec 9210 10503 9211
subst 10507 10516 10508 10729 10730
subst 10507 10508 9662 10513 10731
* 8665 8969
* 8736 8976
= 10734 9208
= 8976 1
* 1 6894
+ 64 10737
* 10738 127
+ 6877 7523
* 10740 241
= 10741 1
* 64 127
* 10737 127
+ 10743 10744
* 7523 241
+ 6942 10746
= 10747 1
+ 9650 10744
+ 6873 10746
= 10750 9732
= 10746 1
* 6894 127
* 1 10753
* 6896 241
* 5 10755
= 10756 59
= 10755 1
* 241 127
* 5 10759
* 17 10550
= 10761 70
spec 6888 127 6889
refl 10760
law 10764
subst 10762 10759 9651 10763 10765
spec 6899 127 6905
subst 10758 10760 9652 10766 10767
refl 10754
law 10769
subst 10757 10753 9652 10768 10770
* 7523 1
* 5 6897
= 10772 10773
spec 85 6894 10185
spec 10774 127 10775
subst 10752 10754 9653 10771 10776
refl 10749
law 10778
subst 10751 10744 9653 10777 10779
+ 1 10746
= 10747 10781
spec 10372 127 10373
refl 10745
law 10784
subst 10782 10743 9650 10783 10785
subst 10748 10749 10503 10780 10786
* 10740 1
+ 10370 10772
= 10788 10789
spec 10386 10737 10387
spec 10790 127 10791
subst 10742 10745 10503 10787 10792
= 8976 10180
= 8975 1
+ 1 10180
* 5 10796
* 17 10393
= 10798 1
* 5 10180
+ 59 10800
* 17 7547
+ 69 10802
= 10803 1
+ 64 10800
+ 6877 10802
= 10806 10404
= 10802 1
* 64 241
spec 10372 241 10373
= 6865 6887
refl 1539
law 10812
subst 10811 59 64 4001 10813
= 1 6865
spec 84 241 10419
subst 10815 1539 10800 10816 10813
subst 10808 1539 10809 10814 10817
subst 10808 10809 10737 10810 10818
refl 10805
law 10820
subst 10807 10800 10737 10819 10821
+ 1 10802
= 10803 10823
refl 10801
law 10825
subst 10824 59 64 4001 10826
subst 10804 10805 10738 10822 10827
* 112 8
+ 148 480
= 10829 10830
all 10831
spec 74 5 2104
spec 10832 1 10833
spec 72 10180 10834
subst 10799 10801 10738 10828 10835
= 8975 70
= 384 1
* 8782 1
= 10455 1
+ 55 10188
= 10458 1
+ 1 10188
= 10461 8
refl 10843
law 10845
subst 10844 10188 10180 10193 10846
+ 1 7555
= 10458 10848
spec 56 1 2104
refl 10841
law 10851
subst 10849 55 1 10850 10852
subst 10842 10843 10796 10847 10853
spec 9176 1 9177
subst 10840 10841 10796 10854 10855
= 384 64
refl 7860
law 10858
subst 10857 303 8782 8831 10859
subst 10838 10839 10796 10856 10860
refl 8968
law 10862
subst 10837 7860 10796 10861 10863
subst 10795 10797 10738 10836 10864
subst 10794 8968 10738 10865 9380
subst 10736 10739 10503 10793 10866
refl 10733
law 10868
subst 10735 8969 10503 10867 10869
* 1 8976
= 8977 10871
refl 8970
law 10873
subst 10872 383 8665 8773 10874
subst 10502 10733 10504 10870 10875
subst 10502 10504 9662 10732 10876
refl 8974
law 10878
subst 10501 8970 9662 10877 10879
subst 8982 10032 9671 10499 10880
subst 8982 9671 9666 10031 10881
subst 9667 8974 9666 10882 10879
* 5 9643
* 1 10884
+ 10885 10322
+ 10737 10886
+ 64 10887
+ 112 127
* 10888 10889
* 17 9674
* 5 10891
+ 10892 10325
+ 7523 10893
+ 6877 10894
+ 127 241
* 10895 10896
= 10897 1
+ 9639 9650
+ 10899 9701
+ 9685 6873
+ 10901 9706
= 10902 1
+ 10901 1
= 10904 9766
spec 10090 9650 10091
spec 10905 9701 10906
subst 10903 9711 9666 9764 10907
* 64 10889
* 10887 10889
+ 10909 10910
* 6877 10896
* 10894 10896
+ 10912 10913
= 10914 1
+ 10899 10910
+ 10901 10913
= 10917 10904
= 10913 1
+ 9642 9653
+ 10920 9778
+ 9687 9673
+ 10922 9783
= 10923 1
+ 10922 1
= 10925 9832
* 112 9678
* 17 10927
+ 10928 5
+ 10929 1
+ 10928 8
= 10930 10931
all 10932
spec 23 9642 2104
spec 10933 9653 10934
spec 10926 9778 10935
subst 10924 9795 9701 9830 10936
* 10737 10889
* 10886 10889
+ 10938 10939
* 7523 10896
* 10893 10896
+ 10941 10942
= 10943 1
+ 10920 10939
+ 10922 10942
= 10946 10925
= 10942 1
+ 9646 9656
+ 10949 9852
+ 9690 9677
+ 10951 9857
= 10952 1
+ 10951 1
= 10954 9900
* 241 9884
* 112 10956
* 17 10957
+ 10958 5
+ 10959 1
+ 10958 8
= 10960 10961
all 10962
spec 23 9646 2104
spec 10963 9656 10964
spec 10955 9852 10965
subst 10953 9876 9778 9898 10966
* 10885 10889
* 10322 10889
+ 10968 10969
* 10892 10896
* 10325 10896
+ 10971 10972
= 10973 1
+ 10949 10969
+ 10951 10972
= 10976 10954
= 10972 1
* 10322 127
+ 10330 10979
* 10325 241
+ 10333 10981
= 10982 1
+ 9648 10979
+ 9693 10981
= 10985 9730
= 10981 1
* 1 10644
* 7549 241
* 5 10989
= 10990 59
= 10989 1
subst 10992 10638 9658 10643 10645
refl 10988
law 10994
subst 10991 10644 9658 10993 10995
spec 10361 127 10362
subst 10987 10988 9659 10996 10997
refl 10984
law 10999
subst 10986 10979 9659 10998 11000
+ 1 10981
= 10982 11002
refl 10980
law 11004
subst 11003 10330 9648 10364 11005
subst 10983 10984 9852 11001 11006
* 10325 128
+ 10333 10359
= 11008 11009
* 112 305
* 17 11011
* 11012 8
* 11012 5
* 11012 1
+ 11014 11015
= 11013 11016
all 11017
spec 74 10322 2104
spec 11018 112 11019
spec 11010 127 11020
subst 10978 10980 9852 11007 11021
refl 10975
law 11023
subst 10977 10969 9852 11022 11024
+ 1 10972
= 10973 11026
= 10971 1
* 10885 112
* 10885 127
+ 11029 11030
* 10892 127
* 10892 241
+ 11032 11033
= 11034 1
+ 9646 11030
+ 9690 11033
= 11037 9728
= 11033 1
* 10884 127
* 1 11040
* 10891 241
* 5 11042
= 11043 59
= 11042 1
* 9643 127
* 5 11046
* 9674 241
* 17 11048
= 11049 70
= 11048 1
* 241 9657
* 382 9678
= 11053 1
* 9651 382
* 9643 1
* 241 6861
= 11056 11057
spec 10563 241 10564
spec 11058 382 11059
* 10759 382
* 10550 344
= 11062 7527
refl 11061
law 11064
subst 11063 10759 9651 10763 11065
= 1 11062
* 10550 1
* 382 10188
= 11068 11069
spec 6925 127 6926
spec 11070 382 11071
subst 11067 11061 11052 11072 11065
subst 11054 11061 11055 11066 11073
subst 11054 11055 9654 11060 11074
* 241 10142
* 382 10568
= 11077 6861
refl 11076
law 11079
subst 11078 10142 9657 10571 11080
* 9674 1
* 382 6860
= 11082 11083
spec 6925 382 6926
spec 11084 127 11085
subst 11051 11076 11052 11081 11086
subst 11051 11052 9654 11075 11087
refl 11047
law 11089
subst 11050 11046 9654 11088 11090
* 10891 1
* 17 11082
= 11092 11093
spec 6903 9643 6904
spec 11094 127 11095
subst 11045 11047 9655 11091 11096
refl 11041
law 11098
subst 11044 11040 9655 11097 11099
* 10892 1
* 5 11092
= 11101 11102
spec 85 10884 10185
spec 11103 127 11104
subst 11039 11041 9656 11100 11105
refl 11036
law 11107
subst 11038 11030 9656 11106 11108
+ 1 11033
= 11034 11110
= 11032 1
* 10884 112
* 1 11113
* 10891 127
* 5 11115
= 11116 59
= 11115 1
* 9643 112
* 5 11119
* 9674 127
* 17 11121
= 11122 70
= 11121 1
* 241 6884
* 382 10347
= 11126 6861
refl 11125
law 11128
subst 11127 6884 9033 10350 11129
spec 11084 112 11085
subst 11124 11125 10123 11130 11131
subst 11124 10123 9644 10158 11132
refl 11120
law 11134
subst 11123 11119 9644 11133 11135
spec 11094 112 11095
subst 11118 11120 9645 11136 11137
refl 11114
law 11139
subst 11117 11113 9645 11138 11140
spec 11103 112 11104
subst 11112 11114 9646 11141 11142
refl 11031
law 11144
subst 11111 11029 9646 11143 11145
subst 11035 11036 10949 11109 11146
* 10892 128
+ 11032 11101
= 11148 11149
* 112 9884
* 17 11151
* 11152 8
* 11152 5
* 11152 1
+ 11154 11155
= 11153 11156
all 11157
spec 74 10885 2104
spec 11158 112 11159
spec 11150 127 11160
subst 11028 11031 10949 11147 11161
refl 10970
law 11163
subst 11027 10968 10949 11162 11164
subst 10974 10975 10950 11025 11165
* 10893 1
+ 11101 10359
= 11167 11168
+ 11152 5
* 11170 1
+ 11155 59
= 11171 11172
all 11173
spec 80 10885 2104
spec 11174 10322 11175
spec 11169 10889 11176
subst 10948 10970 10950 11166 11177
subst 10948 10950 9778 10967 11178
refl 10945
law 11180
subst 10947 10939 9778 11179 11181
+ 1 10942
= 10943 11183
= 10941 1
* 10737 112
+ 11186 10744
* 7523 127
+ 11188 10746
= 11189 1
+ 9642 10744
+ 9687 10746
= 11192 9721
refl 11191
law 11194
subst 11193 10744 9653 10777 11195
= 11189 10781
= 11188 1
* 1 10225
* 6896 127
* 5 11200
= 11201 59
= 11200 1
subst 11203 10219 9641 10224 10226
refl 11199
law 11205
subst 11202 10225 9641 11204 11206
spec 10774 112 10775
subst 11198 11199 9642 11207 11208
refl 11187
law 11210
subst 11197 11186 9642 11209 11211
subst 11190 11191 10920 11196 11212
* 7523 128
+ 11188 10772
= 11214 11215
* 17 9102
* 11217 8
* 11217 5
* 11217 1
+ 11219 11220
= 11218 11221
all 11222
spec 74 10737 2104
spec 11223 112 11224
spec 11216 127 11225
subst 11185 11187 10920 11213 11226
refl 10940
law 11228
subst 11184 10938 10920 11227 11229
subst 10944 10945 10921 11182 11230
* 10894 1
+ 10772 11167
= 11232 11233
+ 11217 5
* 11235 1
+ 11220 59
= 11236 11237
all 11238
spec 80 10737 2104
spec 11239 10886 11240
spec 11234 10889 11241
subst 10919 10940 10921 11231 11242
subst 10919 10921 9701 10937 11243
refl 10916
law 11245
subst 10918 10910 9701 11244 11246
+ 1 10913
= 10914 11248
= 10912 1
+ 10329 10743
+ 10332 6942
= 11252 1
+ 9639 10743
+ 9685 6942
= 11255 9714
refl 11254
law 11257
subst 11256 10743 9650 10783 11258
+ 1 6942
= 11252 11260
refl 11251
law 11262
subst 11261 10329 9639 10374 11263
subst 11253 11254 10899 11259 11264
* 6877 128
+ 10332 10370
= 11266 11267
* 6879 8
* 6879 5
+ 11270 6943
= 11269 11271
all 11272
spec 74 64 2104
spec 11273 112 11274
spec 11268 127 11275
subst 11250 11251 10899 11265 11276
refl 10911
law 11278
subst 11249 10909 10899 11277 11279
subst 10915 10916 10900 11247 11280
* 10895 1
+ 10370 11232
= 11282 11283
spec 10386 10887 10387
spec 11284 10889 11285
subst 10898 10911 10900 11281 11286
subst 10898 10900 9666 10908 11287
* 10888 240
* 10895 1686
= 11290 11282
+ 1 241
= 2328 11292
spec 15 127 2104
spec 11293 112 11294
refl 11289
law 11296
subst 11291 240 10889 11295 11297
* 1 1686
= 8966 11299
= 8965 1
* 10393 10796
* 10395 10393
= 11303 1
+ 10738 10886
+ 10740 1
+ 7523 1
+ 6877 11307
= 11306 11308
+ 10382 1
+ 6879 8
= 11310 11311
all 11312
spec 23 64 2104
spec 11313 10737 11314
spec 11309 10886 11315
* 7547 10796
+ 10797 11317
* 7549 10393
+ 10798 11319
= 11320 1
+ 10738 11317
+ 10740 11319
= 11323 11306
= 11319 1
+ 10322 10885
+ 10325 1
+ 1 10325
= 11327 11328
spec 15 10322 2104
spec 11329 10885 11330
* 7547 10180
+ 10182 11332
* 7549 7547
+ 10399 11334
= 11335 1
+ 10322 11332
+ 10325 11334
= 11338 11327
= 11334 1
* 5 10592
* 5 9674
* 17 11342
= 11343 1
* 64 9643
spec 10372 9643 10373
* 59 9643
* 69 9674
* 1 9674
= 11348 11349
refl 11347
law 11351
subst 11350 59 64 4001 11352
= 1 11348
spec 84 9643 10419
subst 11354 11347 11341 11355 11352
subst 11344 11347 11345 11353 11356
subst 11344 11345 10885 11346 11357
* 382 10180
* 5 11359
* 344 7547
* 17 11361
= 11362 70
= 11361 1
* 1 10550
* 5 10552
= 11366 59
refl 11365
law 11368
subst 11367 10550 9643 10555 11369
* 6887 241
spec 10609 241 10610
* 6861 241
* 6921 382
= 11374 6887
refl 11373
law 11376
subst 11375 6861 6887 10426 11377
= 1 11374
spec 6924 241 10620
subst 11379 11373 11359 11380 11377
subst 11364 11373 11371 11378 11381
subst 11364 11371 11365 11372 11382
subst 11364 11365 10592 11370 11383
refl 11360
law 11385
subst 11363 11359 10592 11384 11386
spec 7552 10180 7553
subst 11340 11360 11341 11387 11388
subst 11340 11341 10885 11358 11389
refl 11337
law 11391
subst 11339 11332 10885 11390 11392
+ 1 11334
= 11335 11394
refl 11333
law 11396
subst 11395 10182 10322 10432 11397
subst 11336 11337 11326 11393 11398
* 7549 8
+ 10399 7550
= 11400 11401
* 11011 8
* 11011 5
* 11011 1
+ 11404 11405
= 11403 11406
all 11407
spec 74 7547 2104
spec 11408 1 11409
spec 11402 10180 11410
subst 11325 11333 11326 11399 11411
subst 11325 11326 10886 11331 11412
refl 11322
law 11414
subst 11324 11317 10886 11413 11415
+ 1 11319
= 11320 11417
refl 11318
law 11419
subst 11418 10797 10738 10836 11420
subst 11321 11322 11305 11416 11421
spec 10444 10796 10450
subst 11304 11318 11305 11422 11423
subst 11304 11305 10888 11316 11424
* 10393 7860
* 10395 384
= 11427 10442
refl 11426
law 11429
subst 11428 7860 10796 10861 11430
* 1 384
= 8965 11432
refl 7861
law 11434
subst 11433 384 10393 10480 11435
subst 11301 11426 11302 11431 11436
subst 11301 11302 10888 11425 11437
refl 7862
law 11439
subst 11300 7861 10888 11438 11440
subst 8967 11289 10890 11298 11441
subst 8967 10890 9666 11288 11442
subst 8967 9666 8974 10883 11443
subst 8967 8974 7863 9637 11444
mp 7864 8964 11445
mp 7859 2104 11446
intro 11447
gen 11448
mp 6808 6809 11449
intro 11450
dne 11451
mp 7827 2104 11452
intro 11453
gen 11454
mp 6808 6809 11455
intro 11456
dne 11457
mp 7793 2104 11458
intro 11459
gen 11460
mp 6808 6809 11461
intro 11462
dne 11463
intro 11464
intro 11465
intro 11466
gen 11467
gen 11468
gen 11469
gen 11470
gen 11471
mp 1724 7768 11472
intro 11473
mp 1211 2104 2104
intro 11475
intro 11476
mp 1213 2104 11477
intro 11478
dne 11479
spec 1106 112 2104
mp 1034 11481 2104
intro 11482
mp 1108 11480 11483
= 4007 112
= 6870 127
* 127 112
* 11487 344
= 11488 241
* 10759 305
= 11490 382
* 10550 334
= 11492 1
= 1 344
= 2990 1122
imp 11495 89
all 11496
imp 11497 89
+ 1127 334
= 17 11499
imp 11500 89
all 11501
imp 11502 89
imp 11503 89
imp 11498 11504
imp 11505 89
imp 11506 89
imp 1118 11507
imp 11508 89
imp 11509 89
imp 259 11510
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
all 11516
imp 11517 89
= 3192 2408
imp 11519 89
all 11520
imp 11521 89
+ 2413 260
= 17 11523
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
imp 11522 11528
imp 11529 89
imp 11530 89
imp 2405 11531
imp 11532 89
imp 11533 89
imp 259 11534
imp 11535 89
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
= 381 2408
imp 11543 89
all 11544
imp 11545 89
+ 2413 112
= 17 11547
imp 11548 89
all 11549
imp 11550 89
imp 11551 89
imp 11546 11552
imp 11553 89
imp 11554 89
imp 2405 11555
imp 11556 89
imp 11557 89
imp 259 11558
imp 11559 89
imp 11560 89
all 11561
imp 11562 89
imp 11563 89
all 11564
imp 11565 89
= 344 1
imp 11566 11567
imp 11542 11568
= 381 3010
imp 11570 89
all 11571
imp 11572 89
+ 3015 112
= 17 11574
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
imp 11573 11579
imp 11580 89
imp 11581 89
imp 3008 11582
imp 11583 89
imp 11584 89
imp 259 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
all 11591
imp 11592 89
imp 11593 104
imp 4268 11594
all 11595
spec 1441 260 2104
spec 11596 382 11597
spec 11569 17 11598
mp 11518 11599 2104
mp 1147 11600 2104
refl 382
law 11602
subst 11494 382 17 11601 11603
* 10180 334
= 11605 112
= 1 382
= 2391 1159
imp 11608 89
all 11609
imp 11610 89
+ 1164 305
= 17 11612
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
imp 11611 11617
imp 11618 89
imp 11619 89
imp 1155 11620
imp 11621 89
imp 11622 89
imp 259 11623
imp 11624 89
imp 11625 89
all 11626
imp 11627 89
imp 11628 89
all 11629
imp 11630 89
= 381 1122
imp 11632 89
all 11633
imp 11634 89
+ 1127 112
= 17 11636
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
imp 11635 11641
imp 11642 89
imp 11643 89
imp 1118 11644
imp 11645 89
imp 11646 89
imp 259 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
= 382 1
imp 11655 11656
imp 11518 11657
imp 11566 104
imp 4144 11659
all 11660
spec 1441 334 2104
spec 11661 241 11662
spec 11658 5 11663
mp 11631 11664 2104
mp 1184 11665 2104
refl 241
law 11667
subst 11607 241 5 11666 11668
* 70 334
= 11670 112
= 1097 1513
imp 11672 89
all 11673
imp 11674 89
+ 1518 344
= 17 11676
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
imp 11675 11681
imp 11682 89
imp 11683 89
imp 1510 11684
imp 11685 89
imp 11686 89
imp 259 11687
imp 11688 89
imp 11689 89
all 11690
imp 11691 89
imp 11692 89
all 11693
imp 11694 89
= 2391 1478
imp 11696 89
all 11697
imp 11698 89
+ 1483 305
= 17 11700
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
imp 11699 11705
imp 11706 89
imp 11707 89
imp 1475 11708
imp 11709 89
imp 11710 89
imp 259 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
imp 11716 89
all 11717
imp 11718 89
= 241 1
imp 8868 11720
imp 11719 11721
= 381 1159
imp 11723 89
all 11724
imp 11725 89
+ 1164 112
= 17 11727
imp 11728 89
all 11729
imp 11730 89
imp 11731 89
imp 11726 11732
imp 11733 89
imp 11734 89
imp 1155 11735
imp 11736 89
imp 11737 89
imp 259 11738
imp 11739 89
imp 11740 89
all 11741
imp 11742 89
imp 11743 89
all 11744
imp 11745 89
imp 11746 104
imp 1184 11747
all 11748
spec 1441 344 2104
spec 11749 127 11750
spec 11722 1 11751
mp 11695 11752 2104
imp 734 299
all 11754
all 11755
* 380 5
s 11757
= 343 11758
imp 11759 89
all 11760
imp 11761 89
* 1 11758
+ 11763 127
= 17 11764
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
imp 11762 11769
imp 11770 89
imp 11771 89
imp 11756 11772
imp 11773 89
imp 11774 89
imp 259 11775
imp 11776 89
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
all 11781
imp 11782 89
+ 334 344
= 1109 11784
+ 1 305
= 2249 11786
= 127 305
imp 11787 11788
= 11292 13
= 241 5
imp 11790 11791
all 11792
spec 46 112 2104
spec 11793 344 11794
spec 11789 334 11795
+ 260 127
= 11797 1
+ 260 305
= 1 11799
refl 11784
law 11801
subst 11800 11784 260 2104 11802
subst 11798 260 11784 11803 2104
mp 11785 11796 11804
subst 11783 112 344 11805 2104
mp 3977 11753 11806
subst 3987 127 1 11807 3989
subst 11671 1 127 11808 2104
subst 11606 5 241 11669 11809
subst 11493 17 382 11604 11810
intro 11811
mp 1186 2104 2104
intro 11813
intro 11814
mp 1188 2104 11815
intro 11816
dne 11817
mp 1186 11812 11818
intro 11819
mp 410 2104 2104
intro 11821
intro 11822
mp 1188 2104 11823
intro 11824
dne 11825
mp 410 11820 11826
intro 11827
mp 1189 2104 2104
intro 11829
intro 11830
mp 1191 2104 11831
intro 11832
dne 11833
mp 1189 11828 11834
intro 11835
mp 1184 2104 2104
intro 11837
intro 11838
mp 1191 2104 11839
intro 11840
dne 11841
mp 1184 11836 11842
intro 11843
mp 1192 2104 2104
intro 11845
intro 11846
mp 1194 2104 11847
intro 11848
dne 11849
mp 1192 11844 11850
intro 11851
mp 1147 2104 2104
intro 11853
intro 11854
mp 1194 2104 11855
intro 11856
dne 11857
mp 1147 11852 11858
intro 11859
mp 1195 2104 2104
intro 11861
intro 11862
mp 1197 2104 11863
intro 11864
dne 11865
mp 1195 11860 11866
intro 11867
mp 1110 2104 2104
intro 11869
intro 11870
mp 1197 2104 11871
intro 11872
dne 11873
mp 1110 11868 11874
intro 11875
mp 1198 11876 2104
mp 11491 2104 11877
intro 11878
gen 11879
mp 1200 2104 11880
intro 11881
dne 11882
mp 11489 2104 11883
intro 11884
gen 11885
mp 1203 2104 11886
intro 11887
dne 11888
mp 11486 2104 11889
intro 11890
gen 11891
mp 1206 2104 11892
intro 11893
dne 11894
mp 11485 2104 11895
intro 11896
gen 11897
mp 1209 11484 11898
intro 11899
dne 11900
intro 11901
intro 11902
intro 11903
intro 11904
intro 11905
gen 11906
gen 11907
gen 11908
gen 11909
gen 11910
gen 11911
gen 11912
mp 1454 11474 11913
intro 11914
= 343 7677
imp 11916 89
all 11917
imp 11918 89
+ 7682 127
= 17 11920
imp 11921 89
all 11922
imp 11923 89
imp 11924 89
imp 11919 11925
imp 11926 89
imp 11927 89
imp 7675 11928
imp 11929 89
imp 11930 89
imp 259 11931
imp 11932 89
imp 11933 89
all 11934
imp 11935 89
imp 11936 89
all 11937
imp 11938 89
imp 7702 104
imp 11939 11940
all 11941
all 11942
imp 1441 11943
all 11944
imp 1341 104
imp 1282 11946
all 11947
all 11948
ind 1441
spec 1343 5 2104
mp 1282 11951 2104
subst 6162 51 1 7663 11952
intro 11953
intro 11954
gen 11955
gen 11956
mp 11949 11950 11957
= 17 529
imp 11959 89
imp 410 11960
imp 11961 89
imp 11962 89
all 11963
= 169 306
imp 11965 89
all 11966
imp 11967 89
imp 11968 299
all 11969
all 11970
* 2559 5
s 11972
= 381 11973
imp 11974 89
all 11975
imp 11976 89
* 1 11973
+ 11978 112
= 17 11979
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
imp 11977 11984
imp 11985 89
imp 11986 89
imp 11971 11987
imp 11988 89
imp 11989 89
imp 259 11990
imp 11991 89
imp 11992 89
all 11993
imp 11994 89
imp 11995 89
all 11996
imp 11997 89
= 5 789
imp 11999 89
imp 3925 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
imp 11998 12005
spec 1412 17 2104
spec 12006 5 12007
mp 11939 12008 2104
= 17 789
imp 12010 89
imp 3925 12011
imp 12012 89
imp 12013 89
all 12014
= 343 11973
imp 12016 89
all 12017
imp 12018 89
+ 11978 127
= 17 12020
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
imp 12019 12025
imp 12026 89
imp 12027 89
imp 11971 12028
imp 12029 89
imp 12030 89
imp 259 12031
imp 12032 89
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
all 12037
imp 12038 89
= 169 1043
imp 12040 89
all 12041
imp 12042 89
imp 12043 299
all 12044
all 12045
* 2626 5
s 12047
= 381 12048
imp 12049 89
all 12050
imp 12051 89
* 1 12048
+ 12053 112
= 17 12054
imp 12055 89
all 12056
imp 12057 89
imp 12058 89
imp 12052 12059
imp 12060 89
imp 12061 89
imp 12046 12062
imp 12063 89
imp 12064 89
imp 259 12065
imp 12066 89
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
= 5 7860
imp 12074 89
imp 4224 12075
imp 12076 89
imp 12077 89
all 12078
imp 12079 89
imp 12073 12080
spec 1412 112 2104
spec 12081 5 12082
mp 12039 12083 2104
= 8984 1
mp 12010 2104 2104
intro 12086
intro 12087
mp 12012 2104 12088
intro 12089
dne 12090
subst 2485 17 789 12091 3370
= 8984 7860
imp 4224 6162
imp 333 12094
imp 4324 104
imp 1820 12096
all 12097
spec 12098 5 2104
spec 12095 1 12099
= 112 786
imp 12101 89
imp 372 12102
mp 372 2104 2104
intro 12104
intro 12105
mp 12103 2104 12106
intro 12107
dne 12108
mp 372 12100 12109
mp 3925 2104 2104
intro 12111
intro 12112
mp 12012 2104 12113
intro 12114
dne 12115
mp 3925 12110 12116
refl 786
law 12118
subst 12093 5 1 12117 12119
subst 12085 789 17 12092 12120
mp 12101 2104 2104
intro 12122
intro 12123
mp 12103 2104 12124
intro 12125
dne 12126
subst 6869 786 17 12121 12127
mp 5626 2104 12128
intro 12129
gen 12130
mp 12015 12084 12131
intro 12132
dne 12133
mp 37 2104 12134
intro 12135
gen 12136
mp 11964 12009 12137
intro 12138
dne 12139
intro 12140
intro 12141
gen 12142
gen 12143
intro 12144
gen 12145
mp 11945 11958 12146
mp 1442 11915 12147
intro 12148
imp 11964 89
= 112 789
imp 12151 89
imp 3925 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
s 8984
= 7 12158
imp 12159 89
all 12160
imp 12161 89
* 1 12158
+ 12163 5
= 112 12164
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
imp 12162 12169
imp 12170 89
imp 12171 89
all 12172
= 241 272
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
imp 270 12178
imp 12179 89
imp 12180 89
all 12181
imp 12182 89
all 12183
spec 561 5 2104
spec 12184 1 12185
spec 559 112 12186
= 127 7860
imp 12188 89
imp 4224 12189
imp 12190 89
imp 12191 89
all 12192
imp 12193 89
spec 12192 1 2104
= 127 252
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
imp 250 12200
imp 12201 89
= 382 272
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
imp 270 12207
imp 12208 89
= 382 291
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
imp 289 12214
imp 12215 89
imp 12209 12216
imp 376 12217
all 12218
all 12219
= 169 385
imp 12221 89
all 12222
imp 12223 89
+ 390 17
= 127 12225
imp 12226 89
all 12227
imp 12228 89
imp 12229 89
imp 12224 12230
imp 12231 89
imp 12232 89
imp 12220 12233
imp 12234 89
imp 12235 89
imp 12202 12236
imp 12237 89
imp 12238 89
all 12239
imp 12240 89
spec 3923 17 2104
s 9009
= 244 12243
imp 12244 89
all 12245
imp 12246 89
* 1 12243
+ 12248 51
= 112 12249
imp 12250 89
all 12251
imp 12252 89
imp 12253 89
imp 12247 12254
imp 12255 89
* 283 127
s 12257
= 282 12258
imp 12259 89
all 12260
imp 12261 89
* 1 12258
+ 12263 280
= 241 12264
imp 12265 89
all 12266
imp 12267 89
imp 12268 89
imp 12262 12269
imp 12270 89
imp 962 12271
imp 1372 12272
all 12273
all 12274
imp 12275 12172
imp 12276 89
imp 12277 89
imp 12256 12278
imp 12279 89
spec 12239 5 2104
mp 12256 2104 2104
= 7 607
imp 12283 89
all 12284
imp 12285 89
* 1 607
+ 12287 5
= 382 12288
imp 12289 89
all 12290
imp 12291 89
imp 12292 89
imp 12286 12293
imp 12294 89
+ 11758 1
* 4780 241
s 12297
= 12296 12298
imp 12299 89
all 12300
imp 12301 89
* 1 12298
+ 12303 11757
= 382 12304
imp 12305 89
all 12306
imp 12307 89
imp 12308 89
imp 12302 12309
imp 12310 89
imp 12295 12311
imp 3858 12312
* 283 382
s 12314
= 282 12315
imp 12316 89
all 12317
imp 12318 89
* 1 12315
+ 12320 280
= 344 12321
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
imp 12319 12326
imp 12327 89
imp 749 12328
imp 12043 12329
all 12330
spec 12331 5 2104
spec 12313 1 12332
= 4015 345
imp 12334 89
all 12335
imp 12336 89
= 4114 5
imp 12338 89
all 12339
imp 12340 89
= 381 5
imp 12342 89
all 12343
imp 12344 89
imp 12341 12345
imp 3827 12346
imp 108 5634
imp 5017 12348
all 12349
spec 125 6 2104
spec 12350 382 12351
spec 12347 383 12352
mp 1372 12353 2104
spec 102 382 2104
mp 12337 12354 12355
mp 7672 12333 12356
mp 962 12357 2104
intro 12358
intro 12359
gen 12360
gen 12361
mp 12275 2104 12362
mp 12171 12363 2104
intro 12364
mp 12277 12282 12365
intro 12366
mp 12280 12281 12367
intro 12368
mp 12241 12242 12369
intro 12370
mp 3925 2104 12371
+ 1377 1
* 1643 17
s 12374
= 12373 12375
imp 12376 89
all 12377
imp 12378 89
* 1 12375
+ 12380 1376
= 112 12381
imp 12382 89
all 12383
imp 12384 89
imp 12385 89
imp 12379 12386
imp 12387 89
= 343 12375
imp 12389 89
all 12390
imp 12391 89
+ 12380 127
= 112 12393
imp 12394 89
all 12395
imp 12396 89
imp 12397 89
imp 12392 12398
imp 12399 89
* 2559 112
s 12401
= 304 12402
imp 12403 89
all 12404
imp 12405 89
* 1 12402
+ 12407 241
= 127 12408
imp 12409 89
all 12410
imp 12411 89
imp 12412 89
imp 12406 12413
imp 12414 89
= 7 12402
imp 12416 89
all 12417
imp 12418 89
+ 12407 5
= 127 12420
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
imp 12419 12425
imp 12426 89
imp 12427 6869
imp 12415 12428
* 2626 127
s 12430
= 169 12431
imp 12432 89
all 12433
imp 12434 89
* 1 12431
+ 12436 17
= 241 12437
imp 12438 89
all 12439
imp 12440 89
imp 12441 89
imp 12435 12442
imp 12443 89
= 7 12431
imp 12445 89
all 12446
imp 12447 89
+ 12436 5
= 241 12449
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
imp 12448 12454
imp 12455 89
imp 12456 104
imp 12444 12457
all 12458
= 169 607
imp 12460 89
all 12461
imp 12462 89
+ 12287 17
= 382 12464
imp 12465 89
all 12466
imp 12467 89
imp 12468 89
imp 12463 12469
imp 12470 89
imp 12295 104
imp 12471 12472
all 12473
all 12474
= 344 685
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
imp 683 12480
imp 12481 89
= 344 835
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
imp 834 12487
imp 12488 89
imp 12489 104
imp 12482 12490
all 12491
all 12492
all 12493
spec 848 17 2104
spec 12494 5 12495
spec 12475 342 12496
spec 12459 112 12497
spec 12429 789 12498
mp 12400 12499 2104
= 304 303
imp 12501 89
all 12502
imp 12503 89
= 2107 383
imp 12505 89
all 12506
imp 12507 89
s 8987
= 7 12509
imp 12510 89
all 12511
imp 12512 89
* 1 12509
+ 12514 5
= 127 12515
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
imp 12513 12520
imp 12521 89
+ 385 1
= 12523 12402
imp 12524 89
all 12525
imp 12526 89
+ 12407 384
= 127 12528
imp 12529 89
all 12530
imp 12531 89
imp 12532 89
imp 12527 12533
imp 12534 89
imp 12522 12535
imp 12508 12536
imp 7672 12272
all 12538
spec 12539 127 2104
spec 12537 1 12540
spec 92 342 2104
mp 12504 12541 12542
mp 12171 12543 2104
mp 12388 12500 12544
mp 12151 12372 12545
intro 12546
mp 12154 12195 12547
intro 12548
mp 12194 2104 12549
intro 12550
gen 12551
mp 12173 12187 12552
intro 12553
dne 12554
intro 12555
mp 1356 2104 2104
intro 12557
intro 12558
mp 1358 2104 12559
intro 12560
dne 12561
mp 1356 12556 12562
intro 12563
mp 994 2104 2104
intro 12565
intro 12566
mp 1358 2104 12567
intro 12568
dne 12569
mp 994 12564 12570
intro 12571
mp 1359 2104 2104
intro 12573
intro 12574
mp 1361 2104 12575
intro 12576
dne 12577
mp 1359 12572 12578
intro 12579
mp 259 2104 2104
intro 12581
intro 12582
mp 1361 2104 12583
intro 12584
dne 12585
mp 259 12580 12586
intro 12587
mp 1362 12588 2104
mp 12157 2104 12589
intro 12590
gen 12591
mp 1364 2104 12592
intro 12593
dne 12594
mp 12150 2104 12595
intro 12596
gen 12597
mp 1367 2104 12598
intro 12599
dne 12600
intro 12601
gen 12602
gen 12603
mp 1413 12149 12604
intro 12605
= 5 51
= 17 51
= 343 12243
imp 12609 89
all 12610
imp 12611 89
+ 12248 127
= 112 12613
imp 12614 89
all 12615
imp 12616 89
imp 12617 89
imp 12612 12618
imp 12619 89
= 7 12243
imp 12621 89
all 12622
imp 12623 89
+ 12248 5
= 112 12625
imp 12626 89
all 12627
imp 12628 89
imp 12629 89
imp 12624 12630
imp 12631 89
imp 12632 3452
imp 12620 12633
s 9012
= 169 12635
imp 12636 89
all 12637
imp 12638 89
* 1 12635
+ 12640 17
= 127 12641
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
imp 12639 12646
imp 12647 89
= 7 12635
imp 12649 89
all 12650
imp 12651 89
+ 12640 5
= 127 12653
imp 12654 89
all 12655
imp 12656 89
imp 12657 89
imp 12652 12658
imp 12659 89
imp 12660 104
imp 12648 12661
all 12662
= 382 685
imp 12664 89
all 12665
imp 12666 89
imp 12667 89
imp 683 12668
imp 12669 89
= 382 835
imp 12671 89
all 12672
imp 12673 89
imp 12674 89
imp 834 12675
imp 12676 89
imp 12677 104
imp 12670 12678
all 12679
all 12680
all 12681
spec 848 5 2104
spec 12682 1 12683
spec 846 0 12684
spec 12663 17 12685
spec 12634 51 12686
mp 1329 12687 2104
mp 259 12688 2104
intro 12689
mp 1329 2104 2104
intro 12691
intro 12692
mp 1331 2104 12693
intro 12694
dne 12695
mp 1329 12690 12696
intro 12697
mp 450 2104 2104
intro 12699
intro 12700
mp 1331 2104 12701
intro 12702
dne 12703
mp 450 12698 12704
intro 12705
mp 1332 2104 2104
intro 12707
intro 12708
mp 1334 2104 12709
intro 12710
dne 12711
mp 1332 12706 12712
intro 12713
mp 1334 2104 12583
intro 12715
dne 12716
mp 259 12714 12717
intro 12718
mp 1335 12719 2104
mp 12608 2104 12720
intro 12721
gen 12722
mp 1337 2104 12723
intro 12724
dne 12725
mp 12607 2104 12726
intro 12727
gen 12728
mp 1340 2104 12729
intro 12730
dne 12731
intro 12732
gen 12733
mp 1344 12606 12734
intro 12735
imp 204 89
spec 780 1 2104
spec 779 5 12738
mp 12737 12739 2104
mp 186 2104 12740
intro 12741
dne 12742
intro 12743
gen 12744
gen 12745
mp 1317 12736 12746
intro 12747
imp 447 1231
= 2 17
imp 12750 89
all 12751
imp 12752 89
= 1233 241
imp 333 1291
imp 12755 89
imp 12756 89
imp 12754 12757
imp 12758 89
imp 12759 89
all 12760
imp 12761 89
imp 12762 89
all 12763
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
all 12769
imp 12770 89
imp 12753 12771
imp 12772 89
imp 12749 12773
imp 12774 89
* 55 51
= 12776 1
+ 0 5
= 12778 5
= 2339 17
= 12776 5
= 381 0
imp 12782 89
all 12783
imp 12784 89
imp 12785 1231
= 2 112
imp 12787 89
all 12788
imp 12789 89
= 1233 382
imp 1070 1291
imp 12792 89
imp 12793 89
imp 12791 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
all 12803
imp 12804 89
imp 12805 89
all 12806
imp 12807 89
imp 12790 12808
imp 12809 89
imp 12786 12810
imp 12811 89
imp 12781 12812
imp 1402 12813
imp 462 12814
imp 1437 12815
imp 12780 12816
= 1233 112
= 343 0
imp 12819 89
all 12820
imp 12821 89
imp 12822 1231
= 2 127
imp 12824 89
all 12825
imp 12826 89
= 1233 344
imp 1796 1291
imp 12829 89
imp 12830 89
imp 12828 12831
imp 12832 89
imp 12833 89
all 12834
imp 12835 89
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
all 12840
imp 12841 89
imp 12842 89
all 12843
imp 12844 89
imp 12827 12845
imp 12846 89
imp 12823 12847
imp 12848 89
imp 1284 12849
imp 410 12850
imp 1282 12851
imp 6560 12852
imp 12818 12853
all 12854
= 2201 127
= 304 0
imp 12857 89
all 12858
imp 12859 89
imp 12860 1231
= 1233 305
imp 1503 1291
imp 12863 89
imp 12864 89
imp 12862 12865
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
imp 12870 89
all 12871
imp 12872 89
imp 12873 89
all 12874
imp 12875 89
imp 12876 89
all 12877
imp 12878 89
imp 3941 12879
imp 12880 89
imp 12861 12881
imp 12882 89
imp 1284 12883
imp 3925 12884
imp 1282 12885
imp 1258 12886
imp 12856 12887
all 12888
all 12889
= 2107 0
imp 12891 89
all 12892
imp 12893 89
imp 12894 1231
= 2 382
imp 12896 89
all 12897
imp 12898 89
= 1233 334
imp 2141 1291
imp 12901 89
imp 12902 89
imp 12900 12903
imp 12904 89
imp 12905 89
all 12906
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
all 12915
imp 12916 89
imp 12899 12917
imp 12918 89
imp 12895 12919
imp 12920 89
imp 1284 12921
imp 410 12922
imp 1282 12923
imp 333 12924
imp 12754 12925
all 12926
all 12927
all 12928
= 1097 0
imp 12930 89
all 12931
imp 12932 89
imp 12933 1102
= 2 344
imp 12935 89
all 12936
imp 12937 89
= 1233 260
imp 1282 1190
imp 12940 89
imp 12941 89
imp 1147 12942
imp 12943 89
imp 12944 89
imp 12939 12945
imp 12946 89
imp 12947 89
all 12948
imp 12949 89
imp 12950 89
all 12951
imp 12952 89
imp 12953 89
all 12954
imp 12955 89
imp 12956 89
all 12957
imp 12958 89
imp 12938 12959
imp 12960 89
imp 12934 12961
imp 12962 89
imp 1096 12963
imp 410 12964
imp 1282 12965
imp 1070 12966
imp 12791 12967
all 12968
all 12969
all 12970
all 12971
spec 6774 0 6775
spec 12972 51 12973
spec 12929 5 12974
spec 12890 1 12975
spec 12855 51 12976
spec 12817 1 12977
spec 3 5 2104
mp 12779 12978 12979
mp 987 12980 2104
mp 462 12981 2104
mp 987 12982 2104
* 245 51
= 12984 1
= 12984 52
refl 12776
law 12987
subst 12986 55 1 10850 12988
subst 12985 52 1 6791 12989
mp 12777 12983 12990
mp 12775 2104 12991
intro 12992
gen 12993
mp 1030 6489 12994
intro 12995
dne 12996
gen 12997
mp 1313 12748 12998
intro 12999
spec 181 382 2104
= 4015 5
imp 13002 89
all 13003
imp 13004 89
= 2391 5
imp 13006 89
all 13007
imp 13008 89
imp 13005 13009
imp 4012 13010
= 2990 17
imp 13012 89
all 13013
imp 13014 89
= 2990 5
imp 13016 89
all 13017
imp 13018 89
imp 108 13019
imp 13015 13020
all 13021
spec 125 383 2104
spec 13022 241 13023
spec 13011 382 13024
mp 1101 13025 2104
mp 1108 13026 11483
mp 6694 13001 13027
intro 13028
dne 13029
intro 13030
mp 1103 2104 13031
imp 4324 2531
imp 13033 89
imp 13034 89
imp 3059 13035
imp 13036 89
imp 13037 89
imp 2141 13038
imp 13039 89
imp 13040 89
imp 4300 13041
imp 13042 89
imp 13043 89
all 13044
imp 13045 89
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
spec 1208 112 2104
imp 4225 89
imp 4224 13054
imp 13055 89
imp 13056 89
imp 1538 13057
imp 13058 89
imp 13059 89
imp 4200 13060
imp 13061 89
imp 13062 89
imp 4176 13063
imp 13064 89
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
all 13069
imp 13070 89
spec 13050 17 2104
imp 4102 89
imp 3925 13073
imp 13074 89
imp 13075 89
imp 1070 13076
imp 13077 89
imp 13078 89
imp 4100 13079
imp 13080 89
imp 13081 89
imp 4076 13082
imp 13083 89
imp 13084 89
all 13085
imp 13086 89
spec 13069 5 2104
spec 13085 1 2104
mp 1034 2104 2104
mp 1070 2104 2104
mp 1094 2104 2104
mp 1096 11821 2104
intro 13093
mp 1617 13092 13094
intro 13095
mp 1734 13091 13096
intro 13097
mp 1737 13090 13098
intro 13099
mp 1740 13089 13100
intro 13101
mp 13087 13088 13102
intro 13103
mp 13071 13072 13104
intro 13105
mp 13052 13053 13106
intro 13107
intro 13108
mp 1211 13032 13109
intro 13110
intro 13111
intro 13112
intro 13113
intro 13114
intro 13115
gen 13116
gen 13117
gen 13118
gen 13119
gen 13120
gen 13121
gen 13122
mp 1226 13000 13123
intro 13124
imp 1368 89
all 13126
imp 13127 89
imp 1031 13128
all 13129
imp 1341 89
all 13131
imp 13132 89
ind 1031
spec 13131 51 2104
mp 462 13135 2104
intro 13136
mp 13133 13134 13137
imp 7702 89
all 13139
imp 13140 89
spec 13139 58 2104
* 303 112
s 13143
+ 13144 1
= 13145 7677
imp 13146 89
all 13147
imp 13148 89
+ 7682 13143
= 17 13150
imp 13151 89
all 13152
imp 13153 89
imp 13154 89
imp 13149 13155
imp 13156 89
imp 13157 89
imp 7675 13158
imp 13159 89
imp 13160 89
imp 259 13161
imp 13162 89
imp 13163 89
all 13164
imp 13165 89
imp 13166 89
all 13167
imp 13168 89
imp 1402 13169
spec 1027 5 2104
spec 13170 1 13171
mp 987 13172 2104
mp 1025 13142 13173
intro 13174
mp 13141 2104 13175
intro 13176
gen 13177
mp 1030 2104 13178
intro 13179
dne 13180
intro 13181
gen 13182
mp 13130 13138 13183
mp 1032 13125 13184
intro 13185
* 303 127
s 13187
+ 13188 1
= 13189 7677
imp 13190 89
all 13191
imp 13192 89
+ 7682 13187
= 17 13194
imp 13195 89
all 13196
imp 13197 89
imp 13198 89
imp 13193 13199
imp 13200 89
imp 13201 89
imp 7675 13202
imp 13203 89
imp 13204 89
imp 259 13205
imp 13206 89
imp 13207 89
all 13208
imp 13209 89
imp 13210 89
all 13211
imp 13212 89
* 383 241
s 13214
+ 13215 1
= 13216 11973
imp 13217 89
all 13218
imp 13219 89
+ 11978 13214
= 17 13221
imp 13222 89
all 13223
imp 13224 89
imp 13225 89
imp 13220 13226
imp 13227 89
imp 13228 89
imp 11971 13229
imp 13230 89
imp 13231 89
imp 259 13232
imp 13233 89
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
all 13238
imp 13239 89
= 7 604
imp 13241 89
all 13242
imp 13243 89
* 1 604
+ 13245 5
= 382 13246
imp 13247 89
all 13248
imp 13249 89
imp 13250 89
imp 13244 13251
imp 13252 89
imp 13253 279
imp 11968 13254
all 13255
all 13256
imp 13257 89
imp 13228 13258
imp 13259 89
imp 13260 89
all 13261
imp 13262 89
imp 13263 89
all 13264
imp 749 279
imp 12043 13266
all 13267
all 13268
imp 13269 89
imp 12061 13270
imp 13271 89
imp 13272 89
all 13273
imp 13274 89
imp 13275 89
all 13276
imp 13277 89
* 380 17
= 334 908
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
imp 906 13284
imp 13285 89
imp 13286 279
imp 900 13287
all 13288
all 13289
imp 13290 89
imp 896 13291
imp 13292 89
imp 13293 89
all 13294
imp 13295 89
imp 13296 89
all 13297
imp 13298 89
all 13299
all 13300
spec 931 5 2104
spec 13301 1 13302
spec 929 380 13303
spec 13278 13279 13304
* 345 382
s 13306
+ 13307 1
= 13308 12048
imp 13309 89
all 13310
imp 13311 89
+ 12053 13306
= 17 13313
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
imp 13312 13318
imp 13319 89
imp 13320 89
imp 12046 13321
imp 13322 89
imp 13323 89
imp 259 13324
imp 13325 89
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
all 13330
imp 13331 89
* 306 344
s 13333
+ 13334 1
= 13335 2503
imp 13336 89
all 13337
imp 13338 89
+ 2508 13333
= 17 13340
imp 13341 89
all 13342
imp 13343 89
imp 13344 89
imp 13339 13345
imp 13346 89
imp 13347 89
imp 2500 13348
imp 13349 89
imp 13350 89
imp 259 13351
imp 13352 89
imp 13353 89
all 13354
imp 13355 89
imp 13356 89
all 13357
imp 13358 89
= 112 252
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
imp 250 13364
imp 13365 89
= 241 291
imp 13367 89
all 13368
imp 13369 89
imp 13370 89
imp 289 13371
imp 13372 89
imp 12180 13373
imp 12043 13374
all 13375
all 13376
= 112 13313
imp 13378 89
all 13379
imp 13380 89
imp 13381 89
imp 13312 13382
imp 13383 89
imp 13384 89
imp 13377 13385
imp 13386 89
imp 13387 89
imp 13366 13388
imp 13389 89
imp 13390 89
all 13391
imp 13392 89
spec 13357 5 2104
spec 13391 1 2104
= 244 12635
imp 13396 89
all 13397
imp 13398 89
+ 12640 51
= 127 13400
imp 13401 89
all 13402
imp 13403 89
imp 13404 89
imp 13399 13405
imp 13406 89
= 231 383
imp 13408 89
all 13409
imp 13410 89
= 231 345
imp 13412 89
all 13413
imp 13414 89
* 51 127
s 13416
= 7 13417
imp 13418 89
all 13419
imp 13420 89
* 1 13417
+ 13422 5
= 241 13423
imp 13424 89
all 13425
imp 13426 89
imp 13427 89
imp 13421 13428
imp 13429 89
imp 13430 12632
imp 13415 13431
spec 13256 0 2104
spec 13432 51 13433
spec 466 241 2104
mp 13411 13434 13435
mp 13407 13436 2104
mp 259 2104 13437
= 5 344
imp 13439 89
* 283 241
s 13441
= 282 13442
imp 13443 89
all 13444
imp 13445 89
* 1 13442
+ 13447 280
= 382 13448
imp 13449 89
all 13450
imp 13451 89
imp 13452 89
imp 13446 13453
imp 13454 89
= 5522 306
imp 13456 89
all 13457
imp 13458 89
= 4781 1043
imp 13460 89
all 13461
imp 13462 89
* 4780 382
s 13464
= 7 13465
imp 13466 89
all 13467
imp 13468 89
* 1 13465
+ 13470 5
= 344 13471
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
imp 13469 13476
imp 13477 89
* 4780 127
s 13479
= 7 13480
imp 13481 89
all 13482
imp 13483 89
* 1 13480
+ 13485 5
= 241 13486
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
imp 13484 13491
imp 13492 89
imp 13478 13493
imp 13463 13494
imp 915 13253
imp 2497 13496
all 13497
spec 13498 6 2104
spec 13495 58 13499
= 4781 6
imp 13501 89
all 13502
imp 13503 89
imp 12345 13504
spec 175 6 2104
spec 13505 344 13506
mp 376 13507 2104
mp 13459 13500 13508
= 381 334
imp 13510 89
all 13511
imp 13512 89
* 380 382
s 13514
= 7 13515
imp 13516 89
all 13517
imp 13518 89
* 1 13515
+ 13520 5
= 344 13521
imp 13522 89
all 13523
imp 13524 89
imp 13525 89
imp 13519 13526
imp 13527 89
= 12296 13465
imp 13529 89
all 13530
imp 13531 89
+ 13470 11757
= 344 13533
imp 13534 89
all 13535
imp 13536 89
imp 13537 89
imp 13532 13538
imp 13539 89
imp 13528 13540
imp 13513 13541
* 283 344
s 13543
= 282 13544
imp 13545 89
all 13546
imp 13547 89
* 1 13544
+ 13549 280
= 305 13550
imp 13551 89
all 13552
imp 13553 89
imp 13554 89
imp 13548 13555
imp 13556 89
imp 915 13557
imp 264 13558
all 13559
spec 13560 5 2104
spec 13542 1 13561
mp 376 13562 2104
all 13498
imp 1917 948
all 13565
all 13566
= 381 1043
imp 13568 89
all 13569
imp 13570 89
imp 842 13528
imp 13571 13572
imp 13567 13573
* 168 334
s 13575
= 7 13576
imp 13577 89
all 13578
imp 13579 89
* 1 13576
+ 13581 5
= 260 13582
imp 13583 89
all 13584
imp 13585 89
imp 13586 89
imp 13580 13587
imp 13588 89
imp 13589 915
imp 1583 13590
all 13591
all 13592
imp 13253 915
imp 2497 13594
imp 13593 13595
all 13596
* 168 260
s 13598
= 7 13599
imp 13600 89
all 13601
imp 13602 89
* 1 13599
+ 13604 5
= 1035 13605
imp 13606 89
all 13607
imp 13608 89
imp 13609 89
imp 13603 13610
imp 13611 89
imp 13612 947
imp 734 13613
all 13614
all 13615
imp 749 947
imp 955 13617
imp 13616 13618
all 13619
all 13620
* 168 1035
s 13622
= 7 13623
imp 13624 89
all 13625
imp 13626 89
* 1 13623
+ 13628 5
= 1156 13629
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
imp 13627 13634
imp 13635 89
= 260 742
imp 13637 89
all 13638
imp 13639 89
imp 13640 89
imp 740 13641
imp 13642 89
imp 13636 13643
imp 734 13644
all 13645
all 13646
= 305 861
imp 13648 89
all 13649
imp 13650 89
imp 13651 89
imp 859 13652
imp 13653 89
imp 13654 13589
imp 955 13655
imp 13647 13656
all 13657
all 13658
all 13659
* 168 1156
s 13661
= 7 13662
imp 13663 89
all 13664
imp 13665 89
* 1 13662
+ 13667 5
= 1119 13668
imp 13669 89
all 13670
imp 13671 89
imp 13672 89
imp 13666 13673
imp 13674 89
imp 13675 749
imp 734 13676
all 13677
all 13678
imp 962 13612
imp 955 13680
imp 13679 13681
all 13682
all 13683
all 13684
all 13685
= 1148 940
imp 13687 89
all 13688
imp 13689 89
imp 13690 89
imp 938 13691
imp 13692 89
imp 13693 749
imp 734 13694
all 13695
all 13696
= 1156 742
imp 13698 89
all 13699
imp 13700 89
imp 13701 89
imp 740 13702
imp 13703 89
imp 962 13704
imp 955 13705
imp 13697 13706
all 13707
all 13708
all 13709
all 13710
all 13711
spec 971 241 2104
spec 13712 127 13713
spec 13686 112 13714
spec 13660 17 13715
spec 13621 345 13716
spec 13597 5 13717
spec 13574 1 13718
mp 13564 13719 2104
mp 11968 13720 2104
mp 279 13721 2104
mp 13253 13563 13722
mp 13455 13509 13723
intro 13724
imp 6162 89
imp 13726 12345
imp 121 13727
spec 210 5 2104
spec 13728 344 13729
spec 2465 344 2466
mp 11968 13731 2104
mp 2390 13730 13732
mp 13440 13733 2104
mp 376 13725 13734
mp 298 2104 13735
intro 13736
* 6 17
s 13738
+ 13739 1
s 6
* 13741 127
s 13742
= 13740 13743
imp 13744 89
all 13745
imp 13746 89
* 1 13743
+ 13748 13738
= 241 13749
imp 13750 89
all 13751
imp 13752 89
imp 13753 89
imp 13747 13754
imp 13755 89
subst 6056 5 344 2104 6314
+ 1045 1
* 1921 127
s 13759
= 13758 13760
imp 13761 89
all 13762
imp 13763 89
* 1 13760
+ 13765 1044
= 241 13766
imp 13767 89
all 13768
imp 13769 89
imp 13770 89
imp 13764 13771
imp 13772 89
= 7 7866
imp 13774 89
all 13775
imp 13776 89
* 1 7866
+ 13778 5
= 127 13779
imp 13780 89
all 13781
imp 13782 89
imp 13783 89
imp 13777 13784
imp 13785 89
= 1097 7866
imp 13787 89
all 13788
imp 13789 89
+ 13778 344
= 127 13791
imp 13792 89
all 13793
imp 13794 89
imp 13795 89
imp 13790 13796
imp 13797 89
= 2391 7893
imp 13799 89
all 13800
imp 13801 89
* 1 7893
+ 13803 305
= 241 13804
imp 13805 89
all 13806
imp 13807 89
imp 13808 89
imp 13802 13809
imp 13810 89
= 7 7893
imp 13812 89
all 13813
imp 13814 89
+ 13803 5
= 241 13816
imp 13817 89
all 13818
imp 13819 89
imp 13820 89
imp 13815 13821
imp 13822 89
imp 13823 11567
imp 13811 13824
= 169 7920
imp 13826 89
all 13827
imp 13828 89
* 1 7920
+ 13830 17
= 382 13831
imp 13832 89
all 13833
imp 13834 89
imp 13835 89
imp 13829 13836
imp 13837 89
= 7 7920
imp 13839 89
all 13840
imp 13841 89
+ 13830 5
= 382 13843
imp 13844 89
all 13845
imp 13846 89
imp 13847 89
imp 13842 13848
imp 13849 89
imp 13850 104
imp 13838 13851
all 13852
= 169 13515
imp 13854 89
all 13855
imp 13856 89
+ 13520 17
= 344 13858
imp 13859 89
all 13860
imp 13861 89
imp 13862 89
imp 13857 13863
imp 13864 89
imp 13528 104
imp 13865 13866
all 13867
all 13868
= 305 685
imp 13870 89
all 13871
imp 13872 89
imp 13873 89
imp 683 13874
imp 13875 89
= 305 835
imp 13877 89
all 13878
imp 13879 89
imp 13880 89
imp 834 13881
imp 13882 89
imp 13883 104
imp 13876 13884
all 13885
all 13886
all 13887
spec 848 112 2104
spec 13888 17 13889
spec 13869 344 13890
spec 13853 382 13891
spec 13825 1 13892
* 306 241
s 13894
= 1097 13895
imp 13896 89
all 13897
imp 13898 89
* 1 13895
+ 13900 344
= 382 13901
imp 13902 89
all 13903
imp 13904 89
imp 13905 89
imp 13899 13906
imp 13907 89
= 2391 306
imp 13909 89
all 13910
imp 13911 89
= 2990 1043
imp 13913 89
all 13914
imp 13915 89
* 1043 382
s 13917
= 7 13918
imp 13919 89
all 13920
imp 13921 89
* 1 13918
+ 13923 5
= 344 13924
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
imp 13922 13929
imp 13930 89
imp 13931 13823
imp 13916 13932
spec 13498 344 2104
spec 13933 382 13934
spec 92 345 2104
mp 13912 13935 13936
mp 13908 13937 2104
mp 13798 13893 13938
= 169 648
imp 13940 89
all 13941
imp 13942 89
* 1 648
+ 13944 17
= 241 13945
imp 13946 89
all 13947
imp 13948 89
imp 13949 89
imp 13943 13950
imp 13951 89
subst 13952 5 344 2104 2104
mp 13786 13939 13953
subst 13773 382 1 13954 2104
subst 13756 344 5 13757 13955
mp 298 2104 13956
intro 13957
mp 13440 13737 13958
intro 13959
dne 13960
intro 13961
intro 13962
gen 13963
gen 13964
mp 11971 2104 13965
mp 13228 13966 2104
intro 13967
mp 13231 13438 13968
intro 13969
mp 13234 13395 13970
intro 13971
mp 13393 13394 13972
intro 13973
intro 13974
mp 13257 2104 2104
intro 13976
intro 13977
mp 13259 2104 13978
intro 13979
dne 13980
mp 13257 13975 13981
intro 13982
mp 13228 2104 2104
intro 13984
intro 13985
mp 13259 2104 13986
intro 13987
dne 13988
mp 13228 13983 13989
intro 13990
mp 13260 13991 2104
mp 13359 2104 13992
intro 13993
gen 13994
mp 13262 2104 13995
intro 13996
dne 13997
mp 13332 2104 13998
intro 13999
gen 14000
mp 13265 13305 14001
intro 14002
dne 14003
intro 14004
mp 896 2104 2104
intro 14006
intro 14007
mp 977 2104 14008
intro 14009
dne 14010
mp 896 14005 14011
intro 14012
mp 975 2104 2104
intro 14014
intro 14015
mp 977 2104 14016
intro 14017
dne 14018
mp 975 14013 14019
intro 14020
mp 978 2104 2104
intro 14022
intro 14023
mp 980 2104 14024
intro 14025
dne 14026
mp 978 14021 14027
intro 14028
mp 980 2104 12583
intro 14030
dne 14031
mp 259 14029 14032
intro 14033
mp 981 14034 2104
mp 13240 2104 14035
intro 14036
gen 14037
mp 983 2104 14038
intro 14039
dne 14040
mp 13213 2104 14041
intro 14042
gen 14043
mp 986 2104 14044
intro 14045
dne 14046
intro 14047
gen 14048
gen 14049
mp 1028 13186 14050
intro 14051
* 380 344
s 14053
= 7 14054
imp 14055 89
all 14056
imp 14057 89
* 1 14054
+ 14059 5
= 305 14060
imp 14061 89
all 14062
imp 14063 89
imp 14064 89
imp 14058 14065
imp 14066 89
imp 14067 89
all 14068
imp 947 89
all 14070
imp 14071 89
= 260 272
imp 14073 89
all 14074
imp 14075 89
imp 14076 89
imp 270 14077
imp 14078 89
imp 14079 89
all 14080
imp 14081 89
all 14082
spec 561 382 2104
spec 14083 241 14084
spec 14072 5 14085
= 169 14054
imp 14087 89
all 14088
imp 14089 89
+ 14059 17
= 305 14091
imp 14092 89
all 14093
imp 14094 89
imp 14095 89
imp 14090 14096
imp 14097 89
* 342 305
s 14099
= 7 14100
imp 14101 89
all 14102
imp 14103 89
* 1 14100
+ 14105 5
= 334 14106
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
imp 14104 14111
imp 14112 89
* 342 382
s 14114
= 169 14115
imp 14116 89
all 14117
imp 14118 89
* 1 14115
+ 14120 17
= 344 14121
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
imp 14119 14126
imp 14127 89
= 7 14115
imp 14129 89
all 14130
imp 14131 89
+ 14120 5
= 344 14133
imp 14134 89
all 14135
imp 14136 89
imp 14137 89
imp 14132 14138
imp 14139 89
imp 14140 104
imp 14128 14141
* 303 344
s 14143
= 169 14144
imp 14145 89
all 14146
imp 14147 89
* 1 14144
+ 14149 17
= 305 14150
imp 14151 89
all 14152
imp 14153 89
imp 14154 89
imp 14148 14155
imp 14156 89
= 7 14144
imp 14158 89
all 14159
imp 14160 89
+ 14149 5
= 305 14162
imp 14163 89
all 14164
imp 14165 89
imp 14166 89
imp 14161 14167
imp 14168 89
imp 14169 104
imp 14157 14170
all 14171
* 380 305
s 14173
= 169 14174
imp 14175 89
all 14176
imp 14177 89
* 1 14174
+ 14179 17
= 334 14180
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
imp 14178 14185
imp 14186 89
= 7 14174
imp 14188 89
all 14189
imp 14190 89
+ 14179 5
= 334 14192
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
imp 14191 14197
imp 14198 89
imp 14199 104
imp 14187 14200
all 14201
all 14202
= 260 685
imp 14204 89
all 14205
imp 14206 89
imp 14207 89
imp 683 14208
imp 14209 89
= 260 835
imp 14211 89
all 14212
imp 14213 89
imp 14214 89
imp 834 14215
imp 14216 89
imp 14217 104
imp 14210 14218
all 14219
all 14220
all 14221
spec 848 241 2104
spec 14222 127 14223
spec 14203 17 14224
spec 14172 1 14225
spec 14142 5 14226
imp 14113 14140
imp 1577 14228
imp 900 13590
all 14230
spec 14231 17 2104
spec 14229 1 14232
mp 1911 14233 2104
mp 14067 14234 2104
mp 12295 14227 14235
mp 12471 14236 2104
subst 14113 1 5 14237 2104
mp 14098 2104 14238
intro 14239
gen 14240
mp 14069 14086 14241
intro 14242
dne 14243
intro 14244
intro 14245
intro 14246
gen 14247
gen 14248
gen 14249
gen 14250
gen 14251
gen 14252
gen 14253
mp 972 14052 14254
intro 14255
imp 587 510
imp 235 14257
all 14258
+ 241 17
+ 14260 1
= 14261 5
imp 14262 89
all 14263
imp 14264 89
imp 14265 89
imp 14259 14266
imp 14267 89
imp 14268 89
imp 235 14269
imp 14270 89
imp 14271 89
all 14272
+ 1771 1
= 14274 5
imp 14275 89
all 14276
imp 14277 89
imp 14278 89
imp 513 14279
imp 14280 89
imp 14281 89
imp 235 14282
imp 14283 89
imp 14284 89
all 14285
imp 14286 89
spec 523 113 2104
spec 14287 5 14288
imp 947 279
imp 1372 14290
all 14291
all 14292
imp 14293 89
imp 1425 14294
imp 14295 89
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
all 14300
imp 14301 89
imp 915 868
imp 900 14303
all 14304
all 14305
imp 14306 89
all 14307
imp 5643 510
imp 235 14309
all 14310
= 1104 5
imp 14312 89
all 14313
imp 14314 89
imp 947 868
imp 1372 14316
all 14317
all 14318
imp 14319 89
all 14320
imp 14321 89
imp 14315 14322
imp 14311 14323
imp 235 14324
imp 13589 868
imp 734 14326
all 14327
all 14328
imp 14329 89
all 14330
imp 14331 89
imp 13005 14332
imp 513 14333
imp 235 14334
all 14335
= 1035 742
imp 14337 89
all 14338
imp 14339 89
imp 14340 89
imp 740 14341
imp 14342 89
imp 14343 868
imp 734 14344
all 14345
all 14346
imp 14347 89
all 14348
imp 14349 89
imp 12341 14350
imp 513 14351
imp 235 14352
all 14353
all 14354
spec 881 127 2104
spec 14355 112 14356
spec 14336 17 14357
spec 14325 1 14358
mp 235 14359 2104
mp 14259 14360 2104
= 2328 14260
imp 14362 89
all 14363
imp 14364 89
= 1104 1771
imp 14366 89
all 14367
imp 14368 89
imp 14278 14315
imp 14369 14370
= 4015 17
imp 14372 89
all 14373
imp 14374 89
imp 108 13005
imp 14375 14376
all 14377
spec 125 127 2104
spec 14378 4739 14379
spec 14371 1 14380
= 4739 4739
spec 14363 5 2104
refl 4739
law 14384
mp 14382 14383 14385
intro 14386
mp 14365 14381 14387
mp 14265 14388 2104
mp 2332 14361 14389
imp 13589 279
imp 376 14391
all 14392
all 14393
imp 14394 89
imp 6548 14395
imp 14396 89
imp 14397 89
all 14398
imp 14399 89
imp 14400 89
all 14401
imp 14402 89
= 343 13144
imp 14404 89
all 14405
imp 14406 89
* 1 13144
+ 14408 127
= 5 14409
imp 14410 89
all 14411
imp 14412 89
imp 14413 89
imp 14407 14414
imp 14415 89
= 127 13246
imp 14417 89
all 14418
imp 14419 89
imp 14420 89
imp 13244 14421
imp 14422 89
= 112 13246
imp 14424 89
all 14425
imp 14426 89
imp 14427 89
imp 13244 14428
imp 14429 89
imp 14423 14430
imp 1372 14431
all 14432
all 14433
imp 14434 89
imp 14416 14435
imp 14436 89
imp 14437 89
all 14438
imp 5643 639
imp 235 14440
all 14441
= 8 382
imp 14443 89
all 14444
imp 14445 89
imp 14446 720
imp 235 14447
all 14448
* 383 127
s 14450
= 169 14451
imp 14452 89
all 14453
imp 14454 89
* 1 14451
+ 14456 17
= 5 14457
imp 14458 89
all 14459
imp 14460 89
imp 14461 89
imp 14455 14462
imp 14463 89
= 241 742
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
imp 740 14469
imp 14470 89
imp 14471 756
imp 376 14472
all 14473
all 14474
imp 14475 89
imp 14464 14476
imp 14477 89
imp 14478 89
all 14479
imp 14480 89
imp 506 14481
imp 14449 14482
imp 716 14483
imp 506 591
imp 235 14485
all 14486
= 5 12464
imp 14488 89
all 14489
imp 14490 89
imp 14491 89
imp 12463 14492
imp 14493 89
= 382 908
imp 14495 89
all 14496
imp 14497 89
imp 14498 89
imp 906 14499
imp 14500 89
= 112 908
imp 14502 89
all 14503
imp 14504 89
imp 14505 89
imp 906 14506
imp 14507 89
imp 14501 14508
imp 734 14509
all 14510
all 14511
imp 14512 89
imp 14494 14513
imp 14514 89
imp 14515 89
all 14516
imp 14517 89
imp 587 14518
imp 14487 14519
imp 583 14520
all 14521
spec 772 1 2104
spec 771 5 14523
spec 14522 112 14524
spec 14484 17 14525
mp 471 14526 2104
mp 14442 14527 2104
= 14274 17
imp 14529 89
all 14530
imp 14531 89
= 113 1771
imp 14533 89
all 14534
imp 14535 89
= 128 5754
imp 14537 89
all 14538
imp 14539 89
+ 5754 1
= 14541 5
imp 14542 89
all 14543
imp 14544 89
imp 14545 853
imp 14540 14546
= 2328 17
imp 14548 89
all 14549
imp 14550 89
imp 108 2332
imp 14551 14552
all 14553
spec 125 17 2104
spec 14554 14260 14555
spec 14547 5 14556
= 2294 14260
spec 14534 241 2104
= 113 2320
spec 15 17 2104
spec 14560 241 14561
mp 14558 14559 14562
intro 14563
mp 14536 14557 14564
mp 14532 14565 2104
mp 117 14528 14566
= 2107 347
imp 14568 89
all 14569
imp 14570 89
+ 352 382
= 17 14572
imp 14573 89
all 14574
imp 14575 89
imp 14576 89
imp 14571 14577
imp 14578 89
imp 13612 279
imp 338 14580
all 14581
all 14582
imp 14583 89
imp 14579 14584
imp 14585 89
imp 14586 89
all 14587
imp 14588 89
imp 14589 89
all 14590
imp 14591 89
spec 14590 1 2104
imp 947 14430
imp 1372 14594
all 14595
all 14596
imp 14597 89
imp 14416 14598
imp 14599 89
spec 14398 17 2104
mp 14416 2104 2104
= 241 13521
imp 14603 89
all 14604
imp 14605 89
imp 14606 89
imp 13519 14607
imp 14608 89
= 127 13521
imp 14610 89
all 14611
imp 14612 89
imp 14613 89
imp 13519 14614
imp 14615 89
imp 14609 14616
imp 3827 14617
= 241 908
imp 14619 89
all 14620
imp 14621 89
imp 14622 89
imp 906 14623
imp 14624 89
imp 14501 14625
imp 338 14626
all 14627
spec 14628 5 2104
spec 14618 1 14629
mp 1372 14630 2104
* 380 334
s 14632
= 7 14633
imp 14634 89
all 14635
imp 14636 89
* 1 14633
+ 14638 5
= 260 14639
imp 14640 89
all 14641
imp 14642 89
imp 14643 89
imp 14637 14644
imp 14645 89
imp 14646 14609
imp 3827 14647
imp 13612 14501
imp 338 14649
all 14650
spec 14651 5 2104
spec 14648 1 14652
mp 1372 14653 2104
mp 947 14654 2104
mp 14423 14631 14655
intro 14656
intro 14657
gen 14658
gen 14659
mp 14597 14602 14660
intro 14661
mp 14600 14601 14662
intro 14663
mp 14400 14593 14664
intro 14665
intro 14666
mp 14434 2104 2104
intro 14668
intro 14669
mp 14436 2104 14670
intro 14671
dne 14672
mp 14434 14667 14673
intro 14674
intro 14602
intro 14676
mp 14436 2104 14677
intro 14678
dne 14679
mp 14416 14675 14680
intro 14681
mp 14437 14682 2104
mp 14592 2104 14683
intro 14684
gen 14685
mp 14439 14567 14686
intro 14687
dne 14688
mp 14403 2104 14689
intro 14690
gen 14691
mp 14308 14390 14692
intro 14693
dne 14694
intro 14695
mp 14265 2104 2104
intro 14697
intro 14698
mp 14267 2104 14699
intro 14700
dne 14701
mp 14265 14696 14702
intro 14703
mp 14259 2104 2104
intro 14705
intro 14706
mp 14267 2104 14707
intro 14708
dne 14709
mp 14259 14704 14710
intro 14711
mp 14268 2104 2104
intro 14713
intro 14714
mp 14270 2104 14715
intro 14716
dne 14717
mp 14268 14712 14718
intro 14719
mp 235 2104 2104
intro 14721
intro 14722
mp 14270 2104 14723
intro 14724
dne 14725
mp 235 14720 14726
intro 14727
mp 14271 14728 2104
mp 14302 2104 14729
intro 14730
gen 14731
mp 14273 14289 14732
intro 14733
dne 14734
gen 14735
gen 14736
gen 14737
gen 14738
mp 932 14256 14739
intro 14740
= 169 127
imp 14742 89
all 14743
imp 14744 89
imp 915 14430
imp 14745 14746
all 14747
all 14748
imp 14749 89
all 14750
imp 14751 89
imp 506 14752
all 14753
spec 14753 5 2104
spec 92 5 2104
mp 6498 14755 14756
intro 14757
= 169 342
imp 14759 89
all 14760
imp 14761 89
imp 14762 14746
all 14763
all 14764
imp 14765 89
all 14766
imp 14767 89
imp 646 14768
imp 14753 14769
all 14770
imp 447 869
all 14772
all 14773
imp 14774 89
all 14775
imp 14776 89
imp 12753 14777
ind 14753
= 0 272
imp 14780 89
all 14781
imp 14782 89
imp 14783 89
imp 270 14784
imp 14785 89
imp 13253 14786
imp 447 14787
all 14788
all 14789
spec 14775 0 2104
spec 181 5 2104
imp 97 12345
imp 12785 14793
spec 12350 0 12351
spec 14794 5 14795
mp 447 14796 2104
spec 97 5 2104
mp 12753 14797 14798
mp 6493 14792 14799
intro 14800
dne 14801
intro 14802
intro 14803
gen 14804
gen 14805
mp 14790 14791 14806
intro 14807
intro 14808
mp 14778 14779 14809
mp 506 2104 2104
= 169 303
imp 14812 89
all 14813
imp 14814 89
imp 947 756
imp 14815 14816
all 14817
all 14818
imp 14819 89
all 14820
imp 14821 89
imp 13528 89
all 14823
imp 915 89
all 14825
imp 14826 89
= 334 272
imp 14828 89
all 14829
imp 14830 89
imp 14831 89
imp 270 14832
imp 14833 89
imp 14834 89
all 14835
imp 14836 89
all 14837
spec 561 241 2104
spec 14838 127 14839
spec 14827 5 14840
imp 13589 14508
imp 991 14842
all 14843
all 14844
imp 14845 89
all 14846
imp 14847 89
* 342 241
s 14849
= 169 14850
imp 14851 89
all 14852
imp 14853 89
* 1 14850
+ 14855 17
= 5 14856
imp 14857 89
all 14858
imp 14859 89
imp 14860 89
imp 14854 14861
imp 14862 89
imp 14625 14508
imp 900 14864
all 14865
all 14866
imp 14867 89
imp 14863 14868
imp 14869 89
imp 14870 89
all 14871
= 59 382
imp 14873 89
all 14874
imp 14875 89
imp 5643 14876
imp 235 14877
all 14878
* 303 382
s 14880
= 169 14881
imp 14882 89
all 14883
imp 14884 89
* 1 14881
+ 14886 17
= 5 14887
imp 14888 89
all 14889
imp 14890 89
imp 14891 89
imp 14885 14892
imp 14893 89
= 382 940
imp 14895 89
all 14896
imp 14897 89
imp 14898 89
imp 938 14899
imp 14900 89
= 112 940
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
imp 938 14906
imp 14907 89
imp 14901 14908
imp 1372 14909
all 14910
all 14911
imp 14912 89
imp 14894 14913
imp 14914 89
imp 14915 89
all 14916
imp 14917 89
imp 5643 14918
imp 14879 14919
imp 3935 14920
= 231 382
imp 14922 89
all 14923
imp 14924 89
= 59 344
imp 14926 89
all 14927
imp 14928 89
imp 506 14929
imp 235 14930
all 14931
= 5 14091
imp 14933 89
all 14934
imp 14935 89
imp 14936 89
imp 14090 14937
imp 14938 89
= 344 13582
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
imp 13580 14944
imp 14945 89
= 112 13582
imp 14947 89
all 14948
imp 14949 89
imp 14950 89
imp 13580 14951
imp 14952 89
imp 14946 14953
imp 734 14954
all 14955
all 14956
imp 14957 89
imp 14939 14958
imp 14959 89
imp 14960 89
all 14961
imp 14962 89
imp 14446 14963
imp 14932 14964
imp 14925 14965
all 14966
= 305 742
imp 14968 89
all 14969
imp 14970 89
imp 14971 89
imp 740 14972
imp 14973 89
imp 14974 756
imp 734 14975
all 14976
all 14977
imp 14978 89
imp 730 14979
imp 14980 89
imp 14981 89
all 14982
imp 14983 89
imp 506 14984
imp 723 14985
imp 716 14986
all 14987
all 14988
spec 772 5 2104
spec 14989 112 14990
spec 14967 17 14991
spec 14921 1 14992
mp 583 14993 2104
imp 3341 14876
imp 235 14995
spec 14996 1 2104
mp 235 14997 2104
imp 2332 108
imp 5055 14999
spec 125 1 2104
spec 124 112 15001
spec 15000 241 15002
mp 587 15003 2104
mp 5302 15004 2104
mp 14446 14998 15005
intro 15006
intro 15007
gen 15008
mp 594 14994 15009
= 4015 127
imp 15011 89
all 15012
imp 15013 89
imp 12341 108
imp 2390 15015
spec 124 382 15001
spec 15016 112 15017
* 342 344
s 15019
= 7 15020
imp 15021 89
all 15022
imp 15023 89
* 1 15020
+ 15025 5
= 305 15026
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
imp 15024 15031
imp 15032 89
= 8 305
imp 15034 89
all 15035
imp 15036 89
imp 15033 15037
= 8 334
imp 15039 89
all 15040
imp 15041 89
imp 947 15042
all 15043
= 8 260
imp 15045 89
all 15046
imp 15047 89
imp 14079 15048
all 15049
all 15050
spec 777 382 2104
spec 15051 241 15052
spec 15044 17 15053
spec 15038 1 15054
mp 13528 15055 2104
mp 3341 15018 15056
mp 15014 15057 2104
mp 587 15010 15058
imp 13612 14908
imp 7672 15060
all 15061
all 15062
imp 15063 89
all 15064
imp 15065 89
spec 15064 1 2104
= 5 241
imp 15068 89
= 382 14192
imp 15070 89
all 15071
imp 15072 89
imp 15073 89
imp 14191 15074
imp 15075 89
= 127 14192
imp 15077 89
all 15078
imp 15079 89
imp 15080 89
imp 14191 15081
imp 15082 89
imp 15076 15083
imp 2728 15084
= 241 13582
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
imp 13580 15090
imp 15091 89
imp 14946 15092
imp 376 15093
all 15094
spec 15095 5 2104
spec 15085 1 15096
mp 900 15097 2104
* 380 260
s 15099
= 7 15100
imp 15101 89
all 15102
imp 15103 89
* 1 15100
+ 15105 5
= 1035 15106
imp 15107 89
all 15108
imp 15109 89
imp 15110 89
imp 15104 15111
imp 15112 89
imp 15113 15076
imp 2728 15114
imp 13636 14946
imp 376 15116
all 15117
spec 15118 5 2104
spec 15115 1 15119
mp 900 15120 2104
mp 13589 15121 2104
mp 14625 15098 15122
intro 15123
spec 13728 241 13729
mp 991 2467 2104
mp 2116 15125 15126
mp 15069 15127 2104
mp 900 15124 15128
mp 14508 2104 15129
intro 15130
* 6 305
s 15132
= 169 15133
imp 15134 89
all 15135
imp 15136 89
* 1 15133
+ 15138 17
= 127 15139
imp 15140 89
all 15141
imp 15142 89
imp 15143 89
imp 15137 15144
imp 15145 89
subst 6056 5 241 2104 6314
* 383 334
s 15148
= 7 15149
imp 15150 89
all 15151
imp 15152 89
* 1 15149
+ 15154 5
= 260 15155
imp 15156 89
all 15157
imp 15158 89
imp 15159 89
imp 15153 15160
imp 15161 89
* 345 305
s 15163
= 7 15164
imp 15165 89
all 15166
imp 15167 89
* 1 15164
+ 15169 5
= 127 15170
imp 15171 89
all 15172
imp 15173 89
imp 15174 89
imp 15168 15175
imp 15176 89
= 343 15149
imp 15178 89
all 15179
imp 15180 89
+ 15154 127
= 260 15182
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
imp 15181 15187
imp 15188 89
* 345 260
s 15190
= 304 15191
imp 15192 89
all 15193
imp 15194 89
* 1 15191
+ 15196 241
= 1035 15197
imp 15198 89
all 15199
imp 15200 89
imp 15201 89
imp 15195 15202
imp 15203 89
= 7 15191
imp 15205 89
all 15206
imp 15207 89
+ 15196 5
= 1035 15209
imp 15210 89
all 15211
imp 15212 89
imp 15213 89
imp 15208 15214
imp 15215 89
imp 15216 6869
imp 15204 15217
* 306 1035
s 15219
= 169 15220
imp 15221 89
all 15222
imp 15223 89
* 1 15220
+ 15225 17
= 1156 15226
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
imp 15224 15231
imp 15232 89
= 7 15220
imp 15234 89
all 15235
imp 15236 89
+ 15225 5
= 1156 15238
imp 15239 89
all 15240
imp 15241 89
imp 15242 89
imp 15237 15243
imp 15244 89
imp 15245 104
imp 15233 15246
all 15247
* 380 1156
s 15249
= 169 15250
imp 15251 89
all 15252
imp 15253 89
* 1 15250
+ 15255 17
= 1119 15256
imp 15257 89
all 15258
imp 15259 89
imp 15260 89
imp 15254 15261
imp 15262 89
= 7 15250
imp 15264 89
all 15265
imp 15266 89
+ 15255 5
= 1119 15268
imp 15269 89
all 15270
imp 15271 89
imp 15272 89
imp 15267 15273
imp 15274 89
imp 15275 104
imp 15263 15276
all 15277
all 15278
= 1148 685
imp 15280 89
all 15281
imp 15282 89
imp 15283 89
imp 683 15284
imp 15285 89
= 1148 835
imp 15287 89
all 15288
imp 15289 89
imp 15290 89
imp 834 15291
imp 15292 89
imp 15293 104
imp 15286 15294
all 15295
all 15296
all 15297
spec 848 334 2104
spec 15298 305 15299
spec 15279 241 15300
spec 15248 112 15301
spec 15218 1 15302
mp 15189 15303 2104
mp 15162 15304 2104
subst 15177 112 1 15305 2104
intro 15306
* 6 260
s 15308
= 169 15309
imp 15310 89
all 15311
imp 15312 89
* 1 15309
+ 15314 17
= 1035 15315
imp 15316 89
all 15317
imp 15318 89
imp 15319 89
imp 15313 15320
imp 15321 89
subst 11607 241 5 15147 11668
subst 15322 5 241 15323 2104
mp 15162 15307 15324
subst 15146 241 5 15147 15325
mp 14508 2104 15326
intro 15327
mp 15069 15131 15328
intro 15329
dne 15330
intro 15331
intro 15332
gen 15333
gen 15334
mp 14845 15067 15335
intro 15336
intro 15337
mp 14867 2104 2104
intro 15339
intro 15340
mp 14869 2104 15341
intro 15342
dne 15343
mp 14867 15338 15344
intro 15345
mp 14863 2104 2104
intro 15347
intro 15348
mp 14869 2104 15349
intro 15350
dne 15351
mp 14863 15346 15352
intro 15353
mp 14870 15354 2104
mp 15066 2104 15355
intro 15356
gen 15357
mp 14872 15059 15358
intro 15359
dne 15360
mp 14848 2104 15361
intro 15362
gen 15363
mp 14824 14841 15364
intro 15365
dne 15366
mp 14822 2104 15367
intro 15368
gen 15369
mp 14751 14811 15370
intro 15371
dne 15372
intro 15373
= 25 168
imp 15375 89
all 15376
imp 15377 89
imp 186 108
imp 15378 15379
spec 124 193 15001
spec 15380 17 15381
spec 102 1 2104
mp 102 15382 15383
mp 646 15384 2104
mp 506 15374 15385
intro 15386
intro 15387
gen 15388
mp 14771 14810 15389
mp 14754 14758 15390
intro 15391
intro 15392
intro 15393
gen 15394
gen 15395
gen 15396
gen 15397
mp 882 14741 15398
intro 15399
+ 693 5
= 15401 241
imp 15402 89
all 15403
imp 15404 89
imp 15405 89
imp 834 15406
imp 15407 89
+ 693 17
= 15409 241
imp 15410 89
all 15411
imp 15412 89
imp 15413 89
imp 683 15414
imp 15415 89
= 381 14850
imp 15417 89
all 15418
imp 15419 89
* 14850 1
+ 15421 112
= 15422 382
imp 15423 89
all 15424
imp 15425 89
imp 15426 89
imp 15420 15427
imp 15428 89
= 7 14850
imp 15430 89
all 15431
imp 15432 89
+ 15421 5
= 15434 382
imp 15435 89
all 15436
imp 15437 89
imp 15438 89
imp 15433 15439
imp 15440 89
imp 15441 6162
imp 15429 15442
* 14881 1
+ 15444 17
= 15445 344
imp 15446 89
all 15447
imp 15448 89
imp 15449 89
imp 14885 15450
imp 15451 89
= 7 14881
imp 15453 89
all 15454
imp 15455 89
+ 15444 5
= 15457 344
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
imp 15456 15462
imp 15463 89
imp 15464 104
imp 15452 15465
all 15466
= 805 305
imp 15468 89
all 15469
imp 15470 89
imp 15471 89
imp 804 15472
imp 15473 89
= 530 305
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
imp 528 15479
imp 15480 89
imp 15481 104
imp 15474 15482
all 15483
all 15484
spec 824 127 2104
spec 15485 265 15486
spec 15467 5 15487
spec 15443 1 15488
+ 14855 5
= 382 15490
imp 15491 89
all 15492
imp 15493 89
imp 15494 89
imp 15433 15495
imp 15496 89
imp 15497 15441
* 736 1
+ 15499 5
= 15500 344
imp 15501 89
all 15502
imp 15503 89
imp 15504 89
imp 740 15505
imp 15506 89
imp 749 15507
all 15508
= 305 272
imp 15510 89
all 15511
imp 15512 89
imp 15513 89
imp 270 15514
imp 15515 89
= 544 305
imp 15517 89
all 15518
imp 15519 89
imp 15520 89
imp 270 15521
imp 15522 89
imp 15516 15523
all 15524
all 15525
spec 829 127 2104
spec 15526 112 15527
spec 15509 17 15528
spec 15498 5 15529
mp 692 15530 2104
mp 15416 15489 15531
spec 15498 1 15529
mp 842 15533 2104
mp 15408 15532 15534
intro 15535
intro 15536
gen 15537
gen 15538
gen 15539
gen 15540
gen 15541
mp 849 15400 15542
intro 15543
mp 270 2104 2104
intro 15545
intro 15546
mp 278 2104 15547
intro 15548
dne 15549
mp 270 2104 15550
mp 276 2104 2104
intro 15552
intro 15553
mp 278 2104 15554
intro 15555
dne 15556
spec 15411 1 2104
* 651 5
+ 15559 17
= 15560 1
subst 3987 127 272 2104 3989
= 15560 42
= 693 684
spec 66 266 2104
spec 15564 1 15565
refl 544
law 15567
subst 15563 543 271 15566 15568
subst 15561 272 127 15562 15569
mp 545 15558 15570
intro 15571
mp 15413 2104 15572
intro 15573
gen 15574
mp 275 15557 15575
intro 15576
dne 15577
mp 548 15551 15578
intro 15579
intro 15580
gen 15581
gen 15582
gen 15583
gen 15584
mp 830 15544 15585
intro 15586
imp 791 89
all 15588
+ 786 17
= 787 15590
= 2249 2320
imp 15592 6810
spec 11793 17 11794
spec 15593 786 15594
+ 8984 127
= 15596 1
+ 7860 112
+ 8984 112
= 15598 15599
imp 506 6162
imp 121 15601
spec 214 5 2104
spec 15602 1 15603
= 381 303
imp 15605 89
all 15606
imp 15607 89
+ 1376 112
= 15609 382
+ 7860 127
= 15611 382
imp 15612 204
imp 15610 15613
imp 5367 15614
+ 384 127
= 15616 344
+ 9382 241
= 15618 344
imp 15619 204
imp 15617 15620
imp 5465 15621
all 15622
= 2107 306
imp 15624 89
all 15625
imp 15626 89
+ 346 241
= 15628 305
+ 9226 17
= 15630 305
imp 15631 204
imp 15629 15632
imp 15627 15633
all 15634
all 15635
+ 307 112
= 15637 334
* 306 1
+ 15639 17
= 15640 334
imp 15641 204
imp 15638 15642
imp 5987 15643
all 15644
all 15645
all 15646
= 787 260
= 790 260
imp 15649 204
imp 15648 15650
imp 785 15651
all 15652
all 15653
all 15654
all 15655
spec 799 241 2104
spec 15656 127 15657
spec 15647 17 15658
spec 15636 112 15659
spec 15623 1 15660
spec 15615 5 15661
mp 15608 15662 2104
mp 791 15663 2104
mp 788 15664 2104
mp 108 15604 15665
= 15596 382
= 15598 382
imp 15668 506
imp 15667 15669
imp 3404 15670
+ 384 241
= 15672 344
+ 9382 127
= 15674 344
imp 15675 204
imp 15673 15676
imp 3463 15677
all 15678
+ 346 382
= 15680 305
imp 15681 15632
imp 5885 15682
all 15683
all 15684
spec 15647 112 15658
spec 15685 17 15686
spec 15679 5 15687
spec 15671 1 15688
mp 785 15689 2104
mp 788 15690 2104
mp 791 15691 2104
mp 204 15666 15692
subst 6056 5 1 15693 6314
subst 4963 1 5 15694 4965
refl 15590
law 15696
subst 15600 5 1 15695 15697
= 1 15609
refl 790
law 15700
subst 15699 790 241 2104 15701
subst 11656 790 15590 15698 15702
subst 15597 241 15590 15703 2104
mp 15591 15595 15704
mp 5626 2104 15705
intro 15706
gen 15707
mp 15589 2104 15708
intro 15709
dne 15710
mp 37 2104 15711
intro 15712
gen 15713
mp 808 2104 15714
intro 15715
dne 15716
intro 15717
mp 816 2104 2104
intro 15719
intro 15720
mp 818 2104 15721
intro 15722
dne 15723
mp 816 15718 15724
intro 15725
mp 528 2104 2104
intro 15727
intro 15728
mp 818 2104 15729
intro 15730
dne 15731
mp 528 15726 15732
intro 15733
mp 819 15734 2104
intro 15735
mp 809 2104 2104
intro 15737
intro 15738
mp 811 2104 15739
intro 15740
dne 15741
mp 809 15736 15742
intro 15743
mp 804 2104 2104
intro 15745
intro 15746
mp 811 2104 15747
intro 15748
dne 15749
mp 804 15744 15750
intro 15751
mp 812 15752 2104
intro 15753
intro 15754
gen 15755
gen 15756
gen 15757
gen 15758
mp 825 15587 15759
intro 15760
s 15596
+ 15762 1
= 15763 15596
imp 15764 89
all 15765
imp 15766 89
spec 181 787 2104
+ 15609 1
= 15769 15596
imp 15770 89
all 15771
imp 15772 89
= 15763 15609
imp 15774 89
all 15775
imp 15776 89
+ 8987 241
s 15778
+ 15779 1
+ 8983 127
= 15780 15781
imp 15782 89
all 15783
imp 15784 89
+ 15781 1
= 15786 5
imp 15787 89
all 15788
imp 15789 89
= 15780 5
imp 15791 89
all 15792
imp 15793 89
imp 15790 15794
imp 15785 15795
* 345 127
+ 15797 382
s 15798
+ 15799 1
= 15800 17
imp 15801 89
all 15802
imp 15803 89
= 15800 5
imp 15805 89
all 15806
imp 15807 89
imp 108 15808
imp 15804 15809
all 15810
s 787
spec 125 15812 2104
spec 15811 790 15813
spec 15796 787 15814
+ 8984 303
+ 15816 1
= 15817 15609
imp 15818 89
all 15819
imp 15820 89
= 15763 15816
imp 15822 89
all 15823
imp 15824 89
+ 8987 383
= 15780 15826
imp 15827 89
all 15828
imp 15829 89
+ 15826 1
= 15831 5
imp 15832 89
all 15833
imp 15834 89
imp 15835 15794
imp 15830 15836
+ 786 342
spec 15811 15838 15813
spec 15837 790 15839
+ 8984 342
+ 15841 1
= 15842 15816
imp 15843 89
all 15844
imp 15845 89
= 15763 15841
imp 15847 89
all 15848
imp 15849 89
+ 8987 303
= 15780 15851
imp 15852 89
all 15853
imp 15854 89
+ 15851 1
= 15856 5
imp 15857 89
all 15858
imp 15859 89
imp 15860 15794
imp 15855 15861
+ 786 380
spec 15811 15863 15813
spec 15862 15838 15864
= 15812 15863
= 15762 1
imp 15867 15794
spec 110 15812 2104
spec 15868 15863 15869
= 1 15841
addS 786 112
law 15872
refl 15863
law 15874
subst 15871 15863 15812 15873 15875
mp 15866 15870 15876
mp 15850 15865 15877
+ 8984 1
= 15879 8984
imp 15880 89
all 15881
imp 15882 89
+ 8987 1
= 15884 8987
imp 15885 89
all 15886
imp 15887 89
+ 8987 5
= 15856 15889
imp 15890 89
all 15891
imp 15892 89
imp 2226 15893
imp 15888 15894
+ 15797 1
= 15896 15797
imp 15897 89
all 15898
imp 15899 89
+ 15797 17
+ 15901 1
+ 15797 5
= 15902 15903
imp 15904 89
all 15905
imp 15906 89
imp 108 15907
imp 15900 15908
all 15909
+ 13894 1
= 15911 112
imp 15912 89
all 15913
imp 15914 89
+ 13894 17
+ 15916 1
= 15917 135
imp 15918 89
all 15919
imp 15920 89
imp 108 15921
imp 15915 15922
all 15923
all 15924
spec 144 786 2104
spec 15925 786 15926
spec 15910 380 15927
spec 15895 342 15928
spec 92 786 2104
mp 15883 15929 15930
mp 785 15931 2104
mp 15846 15878 15932
mp 15825 15840 15933
+ 1376 1
= 15935 15609
imp 15936 89
all 15937
imp 15938 89
= 15817 1376
imp 15940 89
all 15941
imp 15942 89
= 15831 8983
imp 15944 89
all 15945
imp 15946 89
+ 8983 1
= 15948 5
imp 15949 89
all 15950
imp 15951 89
imp 15952 15835
imp 15947 15953
+ 15797 345
+ 15955 1
= 15956 17
imp 15957 89
all 15958
imp 15959 89
= 15956 5
imp 15961 89
all 15962
imp 15963 89
imp 108 15964
imp 15960 15965
all 15966
spec 125 15838 2104
spec 15967 789 15968
spec 15954 790 15969
* 303 168
+ 15971 1
= 15972 1376
imp 15973 89
all 15974
imp 15975 89
= 15817 15971
imp 15977 89
all 15978
imp 15979 89
* 383 380
= 15831 15981
imp 15982 89
all 15983
imp 15984 89
+ 15981 1
= 15986 5
imp 15987 89
all 15988
imp 15989 89
imp 15990 15835
imp 15985 15991
* 342 6
spec 15967 15993 15968
spec 15992 789 15994
= 15838 15993
= 15816 1
imp 15997 15835
spec 110 15838 2104
spec 15998 15993 15999
= 1 15971
mulS 342 5
law 16002
refl 15993
law 16004
subst 16001 15993 15838 16003 16005
mp 15996 16000 16006
mp 15980 15995 16007
= 15986 384
imp 16009 89
all 16010
imp 16011 89
imp 12345 16012
imp 12508 16013
= 1097 345
imp 16015 89
all 16016
imp 16017 89
+ 7863 1
= 16019 346
imp 16020 89
all 16021
imp 16022 89
imp 108 16023
imp 16018 16024
all 16025
* 306 17
+ 16027 1
= 16028 148
imp 16029 89
all 16030
imp 16031 89
imp 108 16032
imp 3791 16033
all 16034
all 16035
spec 157 342 2104
spec 16036 342 16037
spec 16026 6 16038
spec 16014 1 16039
mp 12504 16040 12542
mp 186 16041 2104
mp 15976 16008 16042
mp 15943 15970 16043
= 790 790
spec 15937 17 2104
mp 16045 16046 15701
intro 16047
mp 15939 16044 16048
mp 15821 15934 16049
mp 15777 15815 16050
= 790 787
= 15609 1
imp 16053 15790
spec 110 790 2104
spec 16054 787 16055
= 1 15596
refl 787
law 16058
subst 16057 787 241 2104 16059
subst 16053 241 787 16060 2104
mp 16052 16056 16061
mp 15773 16051 16062
mp 15767 15768 16063
intro 16064
mp 186 16065 12740
intro 16066
dne 16067
intro 16068
intro 16069
intro 16070
gen 16071
gen 16072
gen 16073
gen 16074
gen 16075
gen 16076
mp 800 15761 16077
intro 16078
imp 4963 89
spec 210 1 2104
spec 209 5 16081
imp 514 506
spec 206 5 2104
spec 16083 1 16084
mp 200 16085 2104
mp 204 16082 16086
imp 6162 121
spec 110 5 2104
spec 16088 1 16089
subst 4963 1 5 2104 4965
mp 104 16090 16091
mp 108 2104 16092
intro 16093
mp 16080 16087 16094
intro 16095
gen 16096
gen 16097
mp 781 16079 16098
intro 16099
+ 5 271
= 16101 127
spec 5053 271 2104
* 5 651
+ 17 16104
= 16105 1
= 25 42
spec 15 5 2104
spec 16107 271 16108
subst 16106 272 127 15562 16109
mp 16102 16103 16110
intro 16111
mp 5055 2104 16112
intro 16113
gen 16114
mp 275 15557 16115
intro 16116
dne 16117
intro 16118
gen 16119
gen 16120
gen 16121
gen 16122
mp 778 16100 16123
intro 16124
* 6 241
s 16126
* 16127 1
* 14850 17
s 16129
= 16128 16130
imp 16131 89
all 16132
imp 16133 89
imp 6285 16134
all 16135
imp 16136 89
all 16137
imp 204 591
imp 235 16139
all 16140
* 6 382
s 16142
* 16143 1
* 13515 17
s 16145
= 16144 16146
imp 16147 89
all 16148
imp 16149 89
imp 646 16150
all 16151
imp 16152 89
all 16153
imp 16154 89
imp 16141 16155
imp 583 16156
spec 665 17 2104
spec 16157 5 16158
mp 716 16159 2104
mp 723 16160 2104
+ 14855 112
= 5 16162
imp 16163 89
all 16164
imp 16165 89
imp 16166 89
imp 15420 16167
imp 16168 89
imp 915 14508
imp 900 16170
all 16171
all 16172
imp 16173 89
imp 16169 16174
imp 16175 89
imp 16176 89
all 16177
imp 16178 89
s 15559
* 650 241
+ 16181 17
* 16180 16182
+ 241 16183
= 16184 685
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
imp 683 16189
imp 16190 89
* 14881 112
s 16192
* 14880 344
+ 16194 127
* 16193 16195
+ 344 16196
= 16197 742
imp 16198 89
all 16199
imp 16200 89
imp 16201 89
imp 740 16202
imp 16203 89
imp 749 16204
imp 734 16205
all 16206
all 16207
imp 16208 89
imp 16191 16209
imp 16210 89
s 543
* 265 127
+ 16213 5
* 16212 16214
+ 127 16215
spec 16177 16216 2104
= 25 650
imp 16218 89
all 16219
imp 16220 89
imp 121 2464
spec 175 5 2104
spec 16222 265 16223
= 128 650
imp 16225 89
all 16226
imp 16227 89
imp 2332 121
imp 5271 16229
= 128 17
imp 16231 89
all 16232
imp 16233 89
imp 108 853
imp 16234 16235
all 16236
spec 125 5 2104
spec 16237 112 16238
spec 16230 265 16239
mp 5022 16240 2104
+ 13416 1
= 16242 650
imp 16243 89
all 16244
imp 16245 89
= 128 13416
imp 16247 89
all 16248
imp 16249 89
* 51 241
= 2328 16251
imp 16252 89
all 16253
imp 16254 89
+ 16251 1
= 16256 5
imp 16257 89
all 16258
imp 16259 89
imp 16260 2332
imp 16255 16261
= 1104 17
imp 16263 89
all 16264
imp 16265 89
imp 108 14315
imp 16266 16267
all 16268
spec 125 112 2104
spec 16269 9012 16270
spec 16262 265 16271
= 112 9012
imp 6869 2332
spec 110 112 2104
spec 16274 9012 16275
= 1 13416
spec 56 112 2104
refl 9012
law 16279
subst 16277 9012 112 16278 16280
mp 16273 16276 16281
mp 16250 16272 16282
= 16256 786
imp 16284 89
all 16285
imp 16286 89
imp 2332 16287
imp 7722 16288
= 231 303
imp 16290 89
all 16291
imp 16292 89
+ 9009 1
= 16294 1376
imp 16295 89
all 16296
imp 16297 89
imp 108 16298
imp 16293 16299
all 16300
= 16294 148
imp 16302 89
all 16303
imp 16304 89
imp 108 16305
imp 716 16306
all 16307
all 16308
spec 157 51 2104
spec 16309 168 16310
spec 16301 112 16311
spec 16289 112 16312
mp 7718 16313 7731
mp 2327 16314 2477
mp 16246 16283 16315
mp 16228 16241 16316
mp 16221 16224 16317
mp 683 2104 16318
* 1 16214
+ 16320 127
* 16321 266
+ 16322 5
= 16216 16323
spec 16186 16321 2104
s 693
* 16326 16182
+ 241 16327
* 1 16182
+ 16329 241
* 16330 651
+ 16331 17
= 16328 16332
s 15421
* 14849 382
+ 16335 5
* 16334 16336
+ 382 16337
* 1 16336
+ 16339 382
* 16340 14850
+ 16341 5
= 16338 16342
all 16343
s 15444
* 14880 17
+ 16346 5
* 16345 16347
+ 17 16348
* 1 16347
+ 16350 17
* 16351 14881
+ 16352 5
= 16349 16353
all 16354
all 16355
spec 678 265 2104
spec 16356 127 16357
spec 16344 5 16358
spec 16333 1 16359
mp 16324 16325 16360
intro 16361
mp 16188 16319 16362
intro 16363
mp 16191 2104 16364
= 15499 16196
imp 16366 89
all 16367
imp 16368 89
* 14054 1
= 16370 5
imp 16371 89
all 16372
imp 16373 89
+ 305 5
= 16375 14091
imp 16376 89
all 16377
imp 16378 89
imp 16379 89
imp 14090 16380
imp 16381 89
imp 16374 16382
imp 14098 16383
+ 16335 112
* 16130 16385
= 169 14100
imp 16387 89
all 16388
imp 16389 89
+ 14105 17
= 334 16391
imp 16392 89
all 16393
imp 16394 89
imp 16395 89
imp 16390 16396
imp 16397 89
* 14100 1
= 16399 5
imp 16400 89
all 16401
imp 16402 89
+ 334 5
= 16404 16391
imp 16405 89
all 16406
imp 16407 89
imp 16408 89
imp 16390 16409
imp 16410 89
imp 16403 16411
imp 16398 16412
all 16413
= 169 14633
imp 16415 89
all 16416
imp 16417 89
+ 14638 17
= 260 16419
imp 16420 89
all 16421
imp 16422 89
imp 16423 89
imp 16418 16424
imp 16425 89
* 14633 1
= 16427 5
imp 16428 89
all 16429
imp 16430 89
+ 260 5
= 16432 16419
imp 16433 89
all 16434
imp 16435 89
imp 16436 89
imp 16418 16437
imp 16438 89
imp 16431 16439
imp 16426 16440
all 16441
all 16442
= 1035 685
imp 16444 89
all 16445
imp 16446 89
imp 16447 89
imp 683 16448
imp 16449 89
+ 1035 5
= 16451 685
imp 16452 89
all 16453
imp 16454 89
imp 16455 89
imp 683 16456
imp 16457 89
imp 697 16458
imp 16450 16459
all 16460
all 16461
all 16462
spec 711 382 2104
spec 16463 241 16464
spec 16443 5 16465
spec 16414 1 16466
spec 16384 16386 16467
mp 749 16468 2104
= 15499 16193
imp 16470 89
all 16471
imp 16472 89
* 383 344
s 16474
* 16475 127
s 16476
= 16370 16477
imp 16478 89
all 16479
imp 16480 89
* 16477 5
= 16370 16482
imp 16483 89
all 16484
imp 16485 89
imp 16481 16486
= 16399 17
imp 16488 89
all 16489
imp 16490 89
= 16399 69
imp 16492 89
all 16493
imp 16494 89
imp 16491 16495
all 16496
spec 491 16127 2104
spec 16497 16130 16498
spec 16487 16385 16499
= 7 382
imp 16501 89
all 16502
imp 16503 89
* 6 344
s 16505
* 16506 1
= 16507 16477
imp 16508 89
all 16509
imp 16510 89
imp 16504 16511
spec 16512 5 2104
mp 734 16513 2104
mp 16473 16500 16514
mp 16369 16469 16515
intro 16516
intro 16517
gen 16518
gen 16519
mp 16208 16365 16520
intro 16521
mp 16211 16217 16522
intro 16523
mp 16179 2104 16524
intro 16525
gen 16526
mp 16138 16161 16527
intro 16528
dne 16529
intro 16530
intro 16531
intro 16532
gen 16533
gen 16534
gen 16535
gen 16536
mp 773 16125 16537
intro 16538
mp 683 2104 2104
intro 16540
intro 16541
mp 691 2104 16542
intro 16543
dne 16544
mp 683 2104 16545
mp 689 2104 2104
intro 16547
intro 16548
mp 691 2104 16549
intro 16550
dne 16551
+ 382 17
= 16553 16162
imp 16554 89
all 16555
imp 16556 89
= 15421 17
imp 16558 89
all 16559
+ 14886 127
= 1467 16561
imp 16562 89
all 16563
imp 16564 89
* 8 14850
+ 16566 112
= 16553 16567
spec 16563 8 2104
* 18 14881
+ 16570 127
= 2320 16571
* 5 14850
+ 16573 112
subst 11494 382 16574 2104 11603
* 17 14881
+ 16576 127
+ 16577 1
= 16578 16571
* 14881 5
= 1 16580
refl 15421
law 16582
subst 16581 15421 17 2104 16583
subst 2485 17 15421 16584 3370
+ 16577 16580
= 16586 1
* 1 9651
+ 6894 112
+ 9652 16589
+ 5 16590
+ 10180 16591
+ 16588 16592
+ 1 16593
= 1 16571
= 16571 1
+ 9652 6894
+ 5 16597
+ 10180 16598
+ 16588 16599
+ 1 16600
+ 16601 112
+ 9672 6896
+ 17 16603
+ 7547 16604
+ 10884 16605
+ 5 16606
+ 16607 127
= 16608 1
+ 16600 112
+ 1 16610
+ 16606 127
+ 5 16612
= 16613 8
= 16612 1
+ 16599 112
+ 16588 16616
+ 16605 127
+ 10884 16618
+ 10884 1
= 16619 16620
= 16618 1
+ 16598 112
+ 10180 16623
+ 16604 127
+ 7547 16625
+ 7547 1
= 16626 16627
= 16625 1
+ 16597 112
+ 5 16630
+ 16603 127
+ 17 16632
= 16633 25
+ 16603 1
+ 6896 1
+ 9672 16636
= 16635 16637
+ 9809 5
+ 16639 1
+ 9809 8
= 16640 16641
all 16642
spec 23 9652 2104
spec 16643 6894 16644
spec 16638 112 16645
refl 16631
law 16647
subst 16634 16630 16590 16646 16648
+ 16604 1
+ 17 16635
= 16650 16651
+ 112 8
= 159 16653
all 16654
spec 23 5 2104
spec 16655 16597 16656
spec 16652 112 16657
subst 16629 16631 16591 16649 16658
refl 16624
law 16660
subst 16628 16623 16591 16659 16661
+ 16605 1
+ 7547 16650
= 16663 16664
+ 7549 5
+ 16666 1
+ 7549 8
= 16667 16668
all 16669
spec 23 10180 2104
spec 16670 16598 16671
spec 16665 112 16672
subst 16622 16624 16592 16662 16673
refl 16617
law 16675
subst 16621 16616 16592 16674 16676
+ 16606 1
+ 10884 16663
= 16678 16679
+ 10891 5
+ 16681 1
+ 10891 8
= 16682 16683
all 16684
spec 23 16588 2104
spec 16685 16599 16686
spec 16680 112 16687
subst 16615 16617 16593 16677 16688
refl 16611
law 16690
subst 16614 16610 16593 16689 16691
+ 16607 1
+ 5 16678
= 16693 16694
spec 23 1 2104
spec 22 16600 16696
spec 16695 112 16697
subst 16609 16611 16594 16692 16698
= 16571 2249
= 16570 1
+ 9651 241
+ 51 16702
* 13 16703
+ 5 17
+ 9643 382
+ 51 16706
* 16705 16707
= 16708 1
+ 16588 10180
+ 1 16710
+ 16711 16598
+ 10884 7547
+ 5 16713
+ 16714 16604
= 16715 1
+ 16710 16598
+ 1 16717
+ 16713 16604
+ 5 16719
= 16720 8
+ 16713 1
+ 10884 16627
= 16722 16723
spec 16685 10180 16686
spec 16724 16598 16725
refl 16718
law 16727
subst 16721 16717 16600 16726 16728
+ 16714 1
+ 5 16722
= 16730 16731
spec 22 16710 16696
spec 16732 16598 16733
subst 16716 16718 16601 16729 16734
* 1 16703
* 5 16703
+ 16736 16737
* 5 16707
* 17 16707
+ 16739 16740
= 16741 1
+ 16711 16737
+ 16714 16740
= 16744 16730
= 16740 1
* 5 16702
+ 6788 16747
* 17 51
* 17 16706
+ 16749 16750
= 16751 1
+ 5 16747
+ 17 16750
= 16754 25
+ 9643 1
* 17 16756
+ 9672 70
= 16757 16758
spec 10832 9651 10833
spec 16759 241 16760
refl 16753
law 16762
subst 16755 16747 16597 16761 16763
+ 1 16750
= 16751 16765
spec 53 5 2104
refl 16748
law 16768
subst 16766 6788 5 16767 16769
subst 16752 16753 16598 16764 16770
* 17 231
+ 16749 70
= 16772 16773
spec 10832 51 10833
spec 16774 16702 16775
subst 16746 16748 16598 16771 16776
refl 16743
law 16778
subst 16745 16737 16598 16777 16779
+ 1 16740
= 16741 16781
= 16739 1
* 1 16702
+ 52 16784
* 5 16706
+ 6788 16786
= 16787 1
+ 1 16784
+ 5 16786
= 16790 8
* 5 16756
+ 10884 59
= 16792 16793
spec 74 1 2104
spec 73 9651 16795
spec 16794 241 16796
refl 16789
law 16798
subst 16791 16784 16710 16797 16799
+ 1 16786
= 16787 16801
refl 16785
law 16803
subst 16802 52 1 6791 16804
subst 16788 16789 16711 16800 16805
* 5 231
+ 6788 59
= 16807 16808
spec 73 51 16795
spec 16809 16702 16810
subst 16783 16785 16711 16806 16811
refl 16738
law 16813
subst 16782 16736 16711 16812 16814
subst 16742 16743 16712 16780 16815
* 16705 1
+ 59 70
= 16817 16818
spec 80 1 2104
spec 79 5 16820
spec 16819 16703 16821
subst 16709 16738 16712 16816 16822
subst 16709 16712 16601 16735 16823
* 13 14850
* 16705 14881
= 16826 16817
= 14881 1
+ 16702 51
+ 16706 51
= 16830 1
+ 9651 8782
+ 9643 231
+ 51 16756
= 16833 16834
+ 9674 8
+ 9674 1
+ 5 16837
= 16836 16838
all 16839
spec 34 9651 2104
spec 16840 51 16841
spec 16835 241 16842
+ 9651 8811
+ 9643 8677
= 16845 16756
refl 16844
law 16847
subst 16846 8811 8782 8814 16848
+ 16706 1
+ 9643 1104
= 16850 16851
+ 9674 5
+ 16853 1
= 16854 16836
all 16855
spec 23 9651 2104
spec 16856 241 16857
spec 16852 51 16858
subst 16831 16844 16832 16849 16859
subst 16831 16832 16703 16843 16860
s 16702
= 1 16830
+ 16702 0
s 16864
+ 16706 0
s 16866
= 16867 193
add0 16702
law 16869
refl 16865
law 16871
subst 16868 16864 16702 16870 16872
addS 16702 0
law 16874
subst 16831 16865 16862 16873 16875
refl 16829
law 16877
subst 16863 16829 16862 16876 16878
= 14881 193
= 14880 1
+ 51 127
* 16882 241
* 8782 382
= 16884 1
+ 241 9651
spec 8812 9651 8813
+ 16251 9651
* 51 382
+ 16889 9643
+ 1 9643
= 16890 16891
spec 56 241 2104
refl 16888
law 16894
subst 16892 16251 241 16893 16895
= 10839 10841
spec 9073 127 9074
spec 16897 241 16898
subst 16885 16888 16886 16896 16899
subst 16885 16886 16702 16887 16900
= 14880 6887
= 303 1
spec 11293 51 11294
= 1 8811
= 8811 1
= 8818 193
add0 127
law 16908
refl 2259
law 16910
subst 16907 2258 127 16909 16911
addS 127 0
law 16913
subst 16906 2259 342 16912 16914
refl 2253
law 16916
subst 16905 2253 342 16915 16917
subst 16903 2253 16882 16904 16918
refl 14849
law 16920
subst 16902 342 16882 16919 16921
subst 16881 16883 16702 16901 16922
refl 14850
law 16924
subst 16880 14849 16702 16923 16925
subst 16828 16862 16829 16879 16926
subst 16828 16829 16703 16861 16927
refl 16825
law 16929
subst 16827 14850 16703 16928 16930
= 16570 14886
spec 16107 1 16108
refl 16566
law 16934
subst 16932 8 13 16933 16935
subst 16701 16825 16704 16931 16936
subst 16701 16704 16601 16824 16937
refl 16567
law 16939
subst 16700 16566 16601 16938 16940
subst 16596 16602 16594 16699 16941
subst 16595 16567 16594 16942 16940
+ 16591 16711
+ 6896 127
+ 9672 16945
+ 17 16946
+ 16947 16714
= 16948 1
+ 10180 16590
+ 16588 16950
+ 1 16951
+ 5 16952
+ 7547 16946
+ 10884 16954
+ 5 16955
+ 17 16956
= 16957 1
+ 5 16951
+ 1 16959
+ 17 16955
+ 5 16961
= 16962 8
= 16961 1
+ 5 16950
+ 16588 16965
+ 17 16954
+ 10884 16967
= 16968 16620
+ 17 16627
+ 7547 25
= 16970 16971
+ 5 113
= 16653 16973
all 16974
spec 34 5 2104
spec 16975 10180 16976
spec 16972 16590 16977
refl 16966
law 16979
subst 16969 16965 16592 16978 16980
+ 17 16620
+ 10884 25
= 16982 16983
spec 16975 16588 16976
spec 16984 16950 16985
subst 16964 16966 16593 16981 16986
refl 16960
law 16988
subst 16963 16959 16593 16987 16989
spec 16975 1 16976
spec 32 16951 16991
subst 16958 16960 16594 16990 16992
+ 16590 16711
+ 5 16994
+ 16946 16714
+ 17 16996
= 16997 25
= 16996 1
+ 10180 16589
+ 16588 17000
+ 1 17001
+ 9652 17002
+ 7547 16945
+ 10884 17004
+ 5 17005
+ 9672 17006
= 17007 1
+ 9652 17001
+ 1 17009
+ 9672 17005
+ 5 17011
= 17012 8
= 17011 1
+ 9652 17000
+ 16588 17015
+ 9672 17004
+ 10884 17017
= 17018 16620
+ 9672 16627
+ 9672 1
+ 7547 17021
= 17020 17022
+ 9809 1
+ 5 17024
= 16641 17025
all 17026
spec 34 9652 2104
spec 17027 10180 17028
spec 17023 16589 17029
refl 17016
law 17031
subst 17019 17015 16950 17030 17032
+ 9672 16620
+ 10884 17021
= 17034 17035
spec 17027 16588 17028
spec 17036 17000 17037
subst 17014 17016 16951 17033 17038
refl 17010
law 17040
subst 17013 17009 16951 17039 17041
+ 9672 8
+ 5 17021
= 17043 17044
spec 17027 1 17028
spec 17045 17001 17046
subst 17008 17010 16952 17042 17047
+ 16589 16711
+ 9652 17049
+ 16945 16714
+ 9672 17051
= 17052 17021
= 17051 1
+ 10180 112
+ 16588 17055
+ 1 17056
+ 6894 17057
+ 7547 127
+ 10884 17059
+ 5 17060
+ 6896 17061
= 17062 1
+ 6894 17056
+ 1 17064
+ 6896 17060
+ 5 17066
= 17067 8
= 17066 1
+ 6894 17055
+ 16588 17070
+ 6896 17059
+ 10884 17072
= 17073 16620
+ 6896 16627
+ 7547 16636
= 17075 17076
+ 9102 8
+ 5 9118
= 17078 17079
all 17080
spec 34 6894 2104
spec 17081 10180 17082
spec 17077 112 17083
refl 17071
law 17085
subst 17074 17070 17000 17084 17086
+ 6896 16620
+ 10884 16636
= 17088 17089
spec 17081 16588 17082
spec 17090 17055 17091
subst 17069 17071 17001 17087 17092
refl 17065
law 17094
subst 17068 17064 17001 17093 17095
+ 6896 8
+ 5 16636
= 17097 17098
spec 17081 1 17082
spec 17099 17056 17100
subst 17063 17065 17002 17096 17101
+ 112 16711
+ 6894 17103
+ 127 16714
+ 6896 17105
= 17106 16636
= 17105 1
+ 112 16710
+ 1 17109
+ 127 16713
+ 5 17111
= 17112 8
= 17111 1
+ 112 10180
+ 16588 17115
+ 127 7547
+ 10884 17117
= 17118 16620
spec 2250 10180 2251
refl 17116
law 17121
subst 17119 17115 17055 17120 17122
+ 127 16620
+ 10884 128
= 17124 17125
+ 241 8
+ 5 2328
= 17127 17128
all 17129
spec 34 112 2104
spec 17130 16588 17131
spec 17126 10180 17132
subst 17114 17116 17056 17123 17133
refl 17110
law 17135
subst 17113 17109 17056 17134 17136
+ 5 128
= 9145 17138
spec 17130 1 17131
spec 17139 16710 17140
subst 17108 17110 17057 17137 17141
refl 17104
law 17143
subst 17107 17103 17057 17142 17144
+ 16945 1
+ 6896 128
= 17146 17147
+ 9102 5
+ 17149 1
= 17150 17078
all 17151
spec 23 6894 2104
spec 17152 112 17153
spec 17148 16711 17154
subst 17054 17104 17058 17145 17155
subst 17054 17058 17002 17102 17156
refl 17050
law 17158
subst 17053 17049 17002 17157 17159
+ 16946 1
+ 9672 17146
= 17161 17162
spec 16643 16589 16644
spec 17163 16711 17164
subst 16999 17050 17003 17160 17165
subst 16999 17003 16952 17048 17166
refl 16995
law 17168
subst 16998 16994 16952 17167 17169
+ 16947 1
+ 17 17161
= 17171 17172
spec 16655 16590 16656
spec 17173 16711 17174
subst 16949 16995 16953 17170 17175
subst 16949 16953 16594 16993 17176
+ 16591 15421
+ 16947 16580
= 17179 17171
= 16580 1
* 16703 1
* 16707 5
= 17183 1
* 16702 1
+ 55 17185
* 16706 5
+ 245 17187
= 17188 1
+ 1 17185
+ 5 17187
= 17191 8
= 17187 1
* 9651 1
+ 17194 10188
* 9643 5
+ 17196 7555
= 17197 1
+ 16588 10188
+ 10884 7555
= 17200 16620
refl 17199
law 17202
subst 17201 10188 10180 10193 17203
= 17197 10848
= 17196 1
* 127 10180
* 241 7547
= 17208 1
* 10229 241
* 6894 1
* 5 10188
= 17211 17212
spec 85 127 10185
spec 17213 241 17214
* 10151 241
* 6907 382
= 17217 6887
= 10188 10180
spec 66 127 2104
spec 17219 1 17220
refl 17216
law 17222
subst 17218 10151 10229 17221 17223
= 1 17217
spec 10563 1 10564
spec 10135 241 17226
subst 17225 17216 17207 17227 17223
subst 17209 17216 17210 17224 17228
subst 17209 17210 16588 17215 17229
* 127 10188
* 241 7555
= 17232 10188
refl 17231
law 17234
subst 17233 10188 10180 10193 17235
spec 11058 1 11059
subst 17206 17231 17207 17236 17237
subst 17206 17207 16588 17230 17238
refl 17195
law 17240
subst 17205 17194 16588 17239 17241
subst 17198 17199 16710 17204 17242
* 16706 1
+ 11056 6861
= 17244 17245
* 16853 1
+ 11082 59
= 17247 17248
all 17249
spec 80 9651 2104
spec 17250 241 17251
spec 17246 1 17252
subst 17193 17195 16710 17243 17253
refl 17190
law 17255
subst 17192 17185 16710 17254 17256
+ 1 17187
= 17188 17258
refl 17186
law 17260
subst 17259 55 1 10850 17261
subst 17189 17190 16711 17257 17262
* 16707 1
+ 55 17244
= 17264 17265
spec 9073 16702 9074
spec 17266 1 17267
subst 17184 17186 16711 17263 17268
= 16580 64
subst 17270 14850 16703 16928 16583
subst 17181 17182 16711 17269 17271
refl 17178
law 17273
subst 17180 15421 16711 17272 17274
+ 1 16580
= 16586 17276
= 16577 1
= 16577 2249
= 16576 1
= 16576 70
refl 16573
law 17282
subst 17281 14850 16703 16928 17283
subst 17280 16737 16598 16777 17284
refl 16574
law 17286
subst 17279 16573 16598 17285 17287
subst 17278 16623 16591 16659 17288
+ 16574 15421
refl 17290
law 17291
subst 17277 16574 16591 17289 17292
subst 16587 17178 16944 17275 17293
subst 16587 16944 16594 17177 17294
subst 16587 16594 16567 16943 17295
subst 16579 15421 17 16585 17296
subst 16572 16574 382 16575 17297
mp 16568 16569 17298
intro 17299
mp 16565 2104 17300
intro 17301
gen 17302
mp 16560 2104 17303
intro 17304
dne 17305
mp 16557 2104 17306
intro 17307
gen 17308
mp 688 16552 17309
intro 17310
dne 17311
mp 702 16546 17312
intro 17313
intro 17314
intro 17315
gen 17316
gen 17317
gen 17318
gen 17319
gen 17320
mp 712 16539 17321
intro 17322
+ 11487 17
* 883 17324
+ 112 17325
= 17326 1
* 1 6879
* 112 112
* 17 17329
* 1 17330
+ 17 6879
+ 5 17332
+ 17331 17333
+ 17328 17334
+ 9639 17335
+ 64 17336
* 5 17324
+ 17338 112
* 17339 342
+ 17340 17
= 1 17341
= 17341 1
+ 17331 17332
+ 17328 17344
+ 9639 17345
+ 64 17346
+ 17347 5
* 112 127
* 5 17349
* 127 127
* 112 17351
* 5 17352
+ 112 17349
+ 17353 17354
+ 17350 17355
+ 9685 17356
+ 6877 17357
+ 17358 17
= 17359 1
+ 17346 5
+ 64 17361
+ 17357 17
+ 6877 17363
= 17364 10404
= 17363 1
+ 17345 5
+ 9639 17367
+ 17356 17
+ 9685 17369
= 17370 9714
= 17369 1
+ 17344 5
+ 17328 17373
+ 17355 17
+ 17350 17375
+ 17350 1
= 17376 17377
= 17375 1
+ 17332 5
+ 17331 17380
+ 17354 17
+ 17353 17382
+ 17353 1
= 17383 17384
= 17382 1
+ 5 6879
+ 17 17387
+ 112 25
+ 17 113
= 17389 17390
all 17139
spec 34 17 2104
spec 17392 5 17393
spec 17391 6879 17394
+ 17 10382
+ 17349 17
+ 112 17397
= 17398 113
+ 17349 1
+ 1 17349
= 17400 17401
spec 15 6879 2104
spec 17402 5 17403
refl 17396
law 17405
subst 17399 10382 17387 17404 17406
+ 17354 1
+ 112 17400
= 17408 17409
spec 9147 6879 9148
spec 17410 5 17411
subst 17386 17396 17388 17407 17412
subst 17386 17388 17333 17395 17413
refl 17381
law 17415
subst 17385 17380 17333 17414 17416
+ 17355 1
+ 17353 17408
= 17418 17419
* 241 241
* 127 17421
* 17 17422
+ 17423 5
+ 17424 1
+ 17423 8
= 17425 17426
all 17427
spec 23 17331 2104
spec 17428 17332 17429
spec 17420 5 17430
subst 17379 17381 17334 17417 17431
refl 17374
law 17433
subst 17378 17373 17334 17432 17434
+ 17356 1
+ 17350 17418
= 17436 17437
* 17 9651
+ 17439 5
+ 17440 1
+ 17439 8
= 17441 17442
all 17443
spec 23 17328 2104
spec 17444 17344 17445
spec 17438 5 17446
subst 17372 17374 17335 17435 17447
refl 17368
law 17449
subst 17371 17367 17335 17448 17450
+ 17357 1
+ 9685 17436
= 17452 17453
spec 10090 17345 10091
spec 17454 5 17455
subst 17366 17368 17336 17451 17456
refl 17362
law 17458
subst 17365 17361 17336 17457 17459
+ 17358 1
+ 6877 17452
= 17461 17462
spec 11313 17346 11314
spec 17463 5 17464
subst 17360 17362 17337 17460 17465
= 17341 42
= 17340 1
+ 17328 17
+ 64 17469
* 17470 2245
+ 17350 112
+ 6877 17472
* 17473 16882
= 17474 1
+ 64 9639
+ 17476 17345
+ 6877 9685
+ 17478 1
+ 6877 9714
= 17479 17480
spec 11313 9639 11314
spec 17481 17345 17482
* 64 2245
* 17469 2245
+ 17484 17485
* 6877 16882
* 17472 16882
+ 17487 17488
= 17489 1
+ 17476 17485
+ 17478 17488
= 17492 17479
= 17488 1
+ 17328 17331
+ 17495 17332
+ 17350 17353
+ 17497 1
+ 17350 17384
= 17498 17499
spec 17444 17331 17445
spec 17500 17332 17501
* 17328 2245
* 17 2245
+ 17503 17504
* 17350 16882
* 112 16882
+ 17506 17507
= 17508 1
+ 17495 17504
+ 17497 17507
= 17511 17498
= 17507 1
+ 16749 6879
* 112 51
+ 17515 17349
= 17516 17401
spec 53 17 2104
refl 17514
law 17519
subst 17517 16749 17 17518 17520
* 112 231
+ 17515 480
= 17522 17523
* 127 8
* 127 5
+ 17526 10151
= 17525 17527
all 17528
spec 74 17 2104
spec 17529 51 17530
spec 17524 112 17531
subst 17513 17514 17332 17521 17532
refl 17510
law 17534
subst 17512 17504 17332 17533 17535
+ 1 17507
= 17508 17537
= 17506 1
* 17328 51
* 17328 112
+ 17540 17541
* 17350 51
* 17350 127
+ 17543 17544
= 17545 1
+ 17328 17541
+ 17350 17544
= 17548 17377
= 17544 1
* 6879 112
* 1 17551
* 17349 127
* 5 17553
= 17554 59
* 17349 1
* 112 10151
= 17556 17557
* 17526 1
* 127 59
= 17559 17560
all 17561
spec 86 17 2104
spec 17562 112 17563
spec 17558 112 17564
refl 17552
law 17566
subst 17555 17551 17330 17565 17567
* 17350 1
* 5 17556
= 17569 17570
spec 85 6879 10185
spec 17571 112 17572
subst 17550 17552 17331 17568 17573
refl 17547
law 17575
subst 17549 17541 17331 17574 17576
+ 1 17544
= 17545 17578
spec 53 17328 2104
refl 17542
law 17581
subst 17579 17540 17328 17580 17582
subst 17546 17547 17495 17577 17583
* 17350 231
+ 17543 17569
= 17585 17586
* 17439 8
* 17439 5
* 17439 1
+ 17589 17590
= 17588 17591
all 17592
spec 74 17328 2104
spec 17593 51 17594
spec 17587 112 17595
subst 17539 17542 17495 17584 17596
refl 17505
law 17598
subst 17538 17503 17495 17597 17599
subst 17509 17510 17496 17536 17600
* 17472 1
+ 17569 480
= 17602 17603
* 17440 1
+ 17590 59
= 17605 17606
all 17607
spec 80 17328 2104
spec 17608 17 17609
spec 17604 2245 17610
subst 17494 17505 17496 17601 17611
subst 17494 17496 17345 17502 17612
refl 17491
law 17614
subst 17493 17485 17345 17613 17615
+ 1 17488
= 17489 17617
= 17487 1
* 64 51
+ 17620 10329
* 6877 51
+ 17622 10332
= 17623 1
+ 64 10329
+ 6877 10332
= 17626 10404
refl 17625
law 17628
subst 17627 10329 9639 10374 17629
+ 1 10332
= 17623 17631
spec 53 64 2104
refl 17621
law 17634
subst 17632 17620 64 17633 17635
subst 17624 17625 17476 17630 17636
* 6877 231
+ 17622 10370
= 17638 17639
spec 11273 51 11274
spec 17640 112 17641
subst 17619 17621 17476 17637 17642
refl 17486
law 17644
subst 17618 17484 17476 17643 17645
subst 17490 17491 17477 17616 17646
* 17473 1
+ 10370 17602
= 17648 17649
spec 10386 17469 10387
spec 17650 2245 17651
subst 17475 17486 17477 17647 17652
subst 17475 17477 17347 17483 17653
* 17470 380
* 17473 342
= 17656 17648
refl 17655
law 17658
subst 17657 380 2245 2280 17659
* 1 342
= 17340 17661
= 17339 1
+ 64 17328
+ 17664 17
+ 6877 17350
+ 17666 1
+ 6877 17377
= 17667 17668
spec 11313 17328 11314
spec 17669 17 17670
= 17339 2320
= 17338 1
* 1 17387
* 5 25
+ 6877 59
= 17675 17676
spec 73 5 16795
spec 17677 6879 17678
= 17338 59
= 17324 1
= 17324 42
= 10151 10229
spec 66 112 2104
spec 17683 17 17684
refl 668
law 17686
subst 17682 572 6879 17685 17687
subst 17681 10382 17387 17404 17688
refl 671
law 17690
subst 17680 668 17387 17689 17691
subst 17673 17674 17664 17679 17692
refl 672
law 17694
subst 17672 671 17664 17693 17695
subst 17663 17665 17470 17671 17696
refl 673
law 17698
subst 17662 672 17470 17697 17699
subst 17468 17655 17471 17660 17700
subst 17468 17471 17347 17654 17701
refl 674
law 17703
subst 17467 673 17347 17702 17704
subst 17343 17348 17337 17466 17705
subst 17342 674 17337 17706 17704
+ 17331 17387
+ 17328 17708
+ 9639 17709
+ 64 17710
+ 17 17711
+ 17 17349
+ 17353 17713
+ 17350 17714
+ 9685 17715
+ 6877 17716
+ 112 17717
= 17718 1
+ 17 17710
+ 64 17720
+ 112 17716
+ 6877 17722
= 17723 10404
= 17722 1
+ 17 17709
+ 9639 17726
+ 112 17715
+ 9685 17728
= 17729 9714
= 17728 1
+ 17 17708
+ 17328 17732
+ 112 17714
+ 17350 17734
= 17735 17377
= 17734 1
+ 17331 17388
+ 112 17713
+ 17353 17739
= 17740 17384
refl 17738
law 17742
subst 17741 17388 17333 17395 17743
+ 112 17384
+ 17353 113
= 17745 17746
spec 17392 17331 17393
spec 17747 17387 17748
subst 17737 17738 17334 17744 17749
refl 17733
law 17751
subst 17736 17732 17334 17750 17752
+ 112 17377
+ 17350 113
= 17754 17755
spec 17392 17328 17393
spec 17756 17708 17757
subst 17731 17733 17335 17753 17758
refl 17727
law 17760
subst 17730 17726 17335 17759 17761
+ 112 9714
+ 9685 113
= 17763 17764
spec 17392 9639 17393
spec 17765 17709 17766
subst 17725 17727 17336 17762 17767
refl 17721
law 17769
subst 17724 17720 17336 17768 17770
+ 112 10404
+ 6877 113
= 17772 17773
spec 17392 64 17393
spec 17774 17710 17775
subst 17719 17721 17337 17771 17776
= 17326 113
= 17325 1
+ 1 6911
+ 51 17780
* 17781 17387
+ 5 9649
+ 51 17783
* 17784 17713
= 17785 1
+ 9639 17495
+ 64 17787
+ 17387 17788
+ 9685 17497
+ 6877 17790
+ 17713 17791
= 17792 1
+ 17331 6879
+ 17328 17794
+ 9639 17795
+ 64 17796
+ 5 17797
+ 17353 17349
+ 17350 17799
+ 9685 17800
+ 6877 17801
+ 17 17802
= 17803 1
+ 5 17796
+ 64 17805
+ 17 17801
+ 6877 17807
= 17808 10404
= 17807 1
+ 5 17795
+ 9639 17811
+ 17 17800
+ 9685 17813
= 17814 9714
= 17813 1
+ 5 17794
+ 17328 17817
+ 17 17799
+ 17350 17819
= 17820 17377
+ 17 17384
+ 17353 25
= 17822 17823
spec 16975 17331 16976
spec 17824 6879 17825
refl 17818
law 17827
subst 17821 17817 17708 17826 17828
+ 17 17377
+ 17350 25
= 17830 17831
spec 16975 17328 16976
spec 17832 17794 17833
subst 17816 17818 17709 17829 17834
refl 17812
law 17836
subst 17815 17811 17709 17835 17837
+ 17 9714
+ 9685 25
= 17839 17840
spec 16975 9639 16976
spec 17841 17795 17842
subst 17810 17812 17710 17838 17843
refl 17806
law 17845
subst 17809 17805 17710 17844 17846
+ 17 10404
+ 6877 25
= 17848 17849
spec 16975 64 16976
spec 17850 17796 17851
subst 17804 17806 17711 17847 17852
+ 6879 17788
+ 5 17854
+ 17349 17791
+ 17 17856
= 17857 25
= 17856 1
+ 6879 17787
+ 64 17860
+ 17349 17790
+ 6877 17862
= 17863 10404
= 17862 1
+ 6879 17495
+ 9639 17866
+ 17349 17497
+ 9685 17868
= 17869 9714
= 17868 1
+ 6879 17331
+ 17328 17872
+ 17349 17353
+ 17350 17874
= 17875 17377
spec 17402 17331 17403
refl 17873
law 17878
subst 17876 17872 17794 17877 17879
+ 17349 17377
+ 17350 17400
= 17881 17882
+ 9651 8
+ 9651 1
+ 5 17885
= 17884 17886
all 17887
spec 34 6879 2104
spec 17888 17328 17889
spec 17883 17331 17890
subst 17871 17873 17795 17880 17891
refl 17867
law 17893
subst 17870 17866 17795 17892 17894
+ 17349 9714
+ 9685 17400
= 17896 17897
spec 17888 9639 17889
spec 17898 17495 17899
subst 17865 17867 17796 17895 17900
refl 17861
law 17902
subst 17864 17860 17796 17901 17903
+ 17349 10404
+ 6877 17400
= 17905 17906
spec 17888 64 17889
spec 17907 17787 17908
subst 17859 17861 17797 17904 17909
refl 17855
law 17911
subst 17858 17854 17797 17910 17912
+ 17713 1
+ 17 17400
= 17914 17915
spec 16655 6879 16656
spec 17916 17788 17917
subst 17793 17855 17798 17913 17918
subst 17793 17798 17711 17853 17919
* 51 17387
* 17780 17387
+ 17921 17922
* 51 17713
* 17783 17713
+ 17924 17925
= 17926 1
+ 17387 17922
+ 17713 17925
= 17929 17914
= 17925 1
+ 9639 17331
+ 17664 17932
+ 9685 17353
+ 17666 17934
= 17935 1
+ 17328 17932
+ 64 17937
+ 17350 17934
+ 6877 17939
= 17940 10404
+ 17350 9714
+ 9685 17377
= 17942 17943
+ 17439 1
+ 5 17945
= 17442 17946
all 17947
spec 34 17328 2104
spec 17948 9639 17949
spec 17944 17331 17950
refl 17938
law 17952
subst 17941 17937 17787 17951 17953
spec 17669 17932 17670
subst 17936 17938 17788 17954 17955
* 6911 17387
+ 17674 17957
* 5 17713
* 9649 17713
+ 17959 17960
= 17961 1
+ 17664 17957
+ 17666 17960
= 17964 17667
= 17960 1
* 6911 5
* 6911 6879
+ 17967 17968
* 9649 17
* 9649 17349
+ 17970 17971
= 17972 1
+ 9639 17968
+ 9685 17971
= 17975 9714
= 17971 1
* 112 6879
* 1 17978
* 127 17349
* 5 17980
= 17981 59
= 17980 1
* 572 112
* 11487 127
= 17985 10229
refl 17984
law 17987
subst 17986 572 6879 17685 17988
= 1 17985
* 11487 1
* 127 480
= 17991 17992
spec 10136 17 10137
spec 17993 112 17994
subst 17990 17984 17978 17995 17988
subst 17983 17984 17551 17989 17996
subst 17983 17551 17330 17565 17997
refl 17979
law 17999
subst 17982 17978 17330 17998 18000
* 9649 1
* 5 10151
= 18002 18003
spec 85 112 10185
spec 18004 6879 18005
subst 17977 17979 17331 18001 18006
refl 17974
law 18008
subst 17976 17968 17331 18007 18009
+ 1 17971
= 17972 18011
= 17970 1
* 1 148
* 5 146
= 18015 59
spec 17683 5 17684
refl 18014
law 18018
subst 18016 148 9638 18017 18019
spec 18004 5 18005
subst 18013 18014 9639 18020 18021
refl 17969
law 18023
subst 18012 17967 9639 18022 18024
subst 17973 17974 17932 18010 18025
* 9649 25
+ 17970 18002
= 18027 18028
* 6872 8
* 6872 5
* 6872 1
+ 18031 18032
= 18030 18033
all 18034
spec 74 6911 2104
spec 18035 5 18036
spec 18029 6879 18037
subst 17966 17969 17932 18026 18038
refl 17963
law 18040
subst 17965 17957 17932 18039 18041
+ 1 17960
= 17961 18043
refl 17958
law 18045
subst 18044 17674 17664 17679 18046
subst 17962 17963 17933 18042 18047
* 17783 1
+ 59 18002
= 18049 18050
spec 79 6911 16820
spec 18051 17387 18052
subst 17931 17958 17933 18048 18053
subst 17931 17933 17788 17956 18054
refl 17928
law 18056
subst 17930 17922 17788 18055 18057
+ 1 17925
= 17926 18059
= 17924 1
* 51 6879
+ 245 18062
* 51 17349
+ 9009 18064
= 18065 1
+ 5 18062
+ 17 18064
= 18068 25
spec 56 6879 2104
refl 18067
law 18071
subst 18069 18062 6879 18070 18072
+ 1 18064
= 18065 18074
refl 18063
law 18076
subst 18075 245 5 10469 18077
subst 18066 18067 17387 18073 18078
* 51 25
+ 9009 55
= 18080 18081
spec 10306 5 10307
spec 18082 6879 18083
subst 18061 18063 17387 18079 18084
refl 17923
law 18086
subst 18060 17921 17387 18085 18087
subst 17927 17928 17789 18058 18088
* 17784 1
+ 55 18049
= 18090 18091
spec 9073 17780 9074
spec 18092 17387 18093
subst 17786 17923 17789 18089 18094
subst 17786 17789 17711 17920 18095
* 17781 668
* 17784 17324
= 18098 18090
refl 18097
law 18100
subst 18099 668 17387 17689 18101
* 1 17324
= 17325 18103
= 883 1
+ 17780 51
+ 17783 51
= 18107 1
+ 51 6911
+ 1 18109
+ 5 231
= 18111 8709
spec 34 1 2104
spec 33 51 18113
spec 18112 6911 18114
+ 6911 51
+ 1 18116
+ 9649 51
+ 5 18118
= 18119 8
+ 9649 1
+ 1 9649
= 18121 18122
spec 15 6911 2104
spec 18123 51 18124
refl 18117
law 18126
subst 18120 18116 18109 18125 18127
+ 17783 1
+ 5 18121
= 18129 18130
spec 22 6911 16696
spec 18131 51 18132
subst 18108 18117 18110 18128 18133
subst 18108 18110 17781 18115 18134
s 17780
= 1 18107
+ 17780 0
s 18138
+ 17783 0
s 18140
= 18141 193
add0 17780
law 18143
refl 18139
law 18145
subst 18142 18138 17780 18144 18146
addS 17780 0
law 18148
subst 18108 18139 18136 18147 18149
refl 18106
law 18151
subst 18137 18106 18136 18150 18152
= 883 193
= 786 1
* 2245 1
* 16882 5
= 18157 1
+ 55 480
+ 245 17526
= 18160 1
+ 1 480
+ 5 17526
= 18163 8
spec 17683 1 17684
refl 18162
law 18166
subst 18164 480 6911 18165 18167
+ 1 17526
= 18160 18169
refl 18159
law 18171
subst 18170 55 1 10850 18172
subst 18161 18162 17780 18168 18173
* 16882 1
+ 55 10151
= 18175 18176
spec 9073 112 9074
spec 18177 1 18178
subst 18158 18159 17780 18174 18179
= 786 64
refl 529
law 18182
subst 18181 380 2245 2280 18183
subst 18155 18156 17780 18180 18184
refl 667
law 18186
subst 18154 529 17780 18185 18187
subst 18105 18136 18106 18153 18188
subst 18105 18106 17781 18135 18189
refl 669
law 18191
subst 18104 667 17781 18190 18192
subst 17779 18097 17782 18102 18193
subst 17779 17782 17711 18096 18194
refl 670
law 18196
subst 17778 669 17711 18195 18197
subst 17327 17712 17337 17777 18198
subst 17327 17337 674 17707 18199
gen 18200
gen 18201
gen 18202
gen 18203
mp 679 17323 18204
intro 18205
imp 646 16134
all 18207
imp 18208 89
all 18209
imp 18210 89
imp 204 18211
all 18212
spec 18212 1 2104
spec 92 1 2104
mp 92 18214 18215
intro 18216
imp 528 16134
all 18218
imp 18219 89
all 18220
imp 18221 89
imp 602 18222
imp 18212 18223
all 18224
imp 1230 657
all 18226
imp 18227 89
all 18228
imp 18229 89
imp 97 18230
ind 18212
* 6 112
s 18233
* 18234 1
* 266 0
s 18236
= 18235 18237
imp 18238 89
all 18239
imp 18240 89
imp 1230 18241
all 18242
spec 18228 0 2104
spec 181 1 2104
imp 97 186
imp 447 18246
imp 108 12345
imp 1731 18248
all 18249
spec 125 193 2104
spec 18250 0 18251
spec 18247 1 18252
mp 1230 18253 2104
mp 97 18254 4929
mp 180 18245 18255
intro 18256
dne 18257
intro 18258
gen 18259
mp 18243 18244 18260
intro 18261
intro 18262
mp 18231 18232 18263
spec 15380 5 15381
mp 102 18265 15383
mp 602 18266 2104
mp 204 2104 18267
* 14881 17
s 18269
= 16144 18270
imp 18271 89
all 18272
imp 18273 89
imp 6328 18274
all 18275
imp 18276 89
all 18277
imp 18278 89
* 607 5
= 18280 16334
imp 18281 89
all 18282
imp 18283 89
imp 18284 89
all 18285
* 736 5
= 18287 16345
imp 18288 89
all 18289
imp 18290 89
imp 18291 89
all 18292
imp 18293 89
imp 6285 18294
imp 2327 18295
imp 14879 18296
imp 3935 18297
imp 14446 14929
imp 235 18299
all 18300
* 902 5
s 16370
= 18302 18303
imp 18304 89
all 18305
imp 18306 89
imp 18307 89
all 18308
imp 18309 89
imp 602 18310
imp 5055 18311
imp 18301 18312
imp 14925 18313
all 18314
= 231 344
imp 18316 89
all 18317
imp 18318 89
= 59 305
imp 18320 89
all 18321
imp 18322 89
imp 587 18323
imp 235 18324
all 18325
* 934 5
* 14174 1
s 18328
= 18327 18329
imp 18330 89
all 18331
imp 18332 89
imp 18333 89
all 18334
imp 18335 89
imp 602 18336
imp 598 18337
imp 18326 18338
imp 18319 18339
all 18340
all 18341
spec 623 112 2104
spec 18342 17 18343
spec 18315 17 18344
spec 18298 5 18345
mp 583 18346 2104
mp 594 18347 2104
spec 92 17 2104
mp 6065 18348 18349
mp 955 18350 2104
= 7 303
imp 18352 89
all 18353
imp 18354 89
* 16475 17
s 18356
= 16507 18357
imp 18358 89
all 18359
imp 18360 89
imp 18355 18361
all 18362
imp 18363 89
all 18364
imp 18365 89
= 7 383
imp 18367 89
all 18368
imp 18369 89
* 15133 1
* 15164 17
s 18372
= 18371 18373
imp 18374 89
all 18375
imp 18376 89
imp 18370 18377
all 18378
imp 18379 89
all 18380
imp 18381 89
* 127 18357
+ 18383 17
* 16475 18384
s 18385
= 16507 18386
imp 18387 89
all 18388
imp 18389 89
imp 18355 18390
all 18391
* 17 16334
+ 18393 1
spec 18380 18394 2104
* 934 1
= 18396 5
imp 18397 89
all 18398
imp 18399 89
s 16580
* 16193 18401
* 112 18401
+ 18403 5
* 14881 18404
s 18405
= 1 18386
* 16475 1
s 18408
* 127 18409
+ 18410 1
* 16475 18411
s 18412
* 16477 18409
= 18413 18414
* 15164 1
s 18416
* 5 18417
+ 18418 1
* 15164 18419
s 18420
* 15164 5
s 18422
* 18423 18417
= 18421 18424
all 18425
spec 634 14881 2104
spec 18426 112 18427
spec 18415 5 18428
refl 18406
law 18430
subst 18407 18406 18402 18429 18431
imp 5259 89
* 16477 18357
= 16507 18434
imp 18435 89
all 18436
imp 18437 89
* 15164 241
s 18439
= 18396 18440
imp 18441 89
all 18442
imp 18443 89
* 18440 5
= 18396 18445
imp 18446 89
all 18447
imp 18448 89
imp 18444 18449
= 16427 17
imp 18451 89
all 18452
imp 18453 89
= 16427 69
imp 18455 89
all 18456
imp 18457 89
imp 18454 18458
all 18459
* 193 382
s 18461
spec 491 18462 2104
spec 18460 16193 18463
spec 18450 18401 18464
= 7 241
imp 18466 89
all 18467
imp 18468 89
= 18371 18440
imp 18470 89
all 18471
imp 18472 89
imp 16504 18473
spec 18474 1 2104
spec 209 127 16081
spec 494 1 2104
spec 493 127 18477
mp 18355 18478 2104
mp 5643 18476 18479
mp 18433 18480 2104
mp 18469 18475 18481
mp 16511 18465 18482
mp 18438 2104 18483
intro 18484
* 15164 112
s 18486
* 18440 18487
= 18371 18488
imp 18489 89
all 18490
imp 18491 89
subst 4963 1 127 2104 4965
* 383 305
s 18494
* 18495 1
= 18496 5
imp 18497 89
all 18498
imp 18499 89
* 18401 16193
= 1 18434
* 16477 1
* 1 16477
= 18503 18504
spec 66 16193 2104
spec 18505 18401 18506
refl 18402
law 18508
subst 18502 18402 18501 18507 18509
* 14144 1
= 18511 18357
imp 18512 89
all 18513
imp 18514 89
= 18496 18487
imp 18516 89
all 18517
imp 18518 89
* 18487 5
= 18496 18520
imp 18521 89
all 18522
imp 18523 89
imp 18519 18524
* 345 334
s 18526
* 18527 1
= 18528 17
imp 18529 89
all 18530
imp 18531 89
= 18528 69
imp 18533 89
all 18534
imp 18535 89
imp 18532 18536
all 18537
spec 491 14115 2104
spec 18538 18401 18539
spec 18525 16193 18540
* 14115 17
= 18542 18401
spec 18513 17 2104
mp 18543 18544 2104
intro 18545
mp 18515 18541 18546
subst 18500 18501 18402 18510 18547
subst 18492 127 1 18493 18548
mp 18438 2104 18549
intro 18550
mp 18433 18485 18551
intro 18552
dne 18553
subst 18400 18402 18406 18432 18554
intro 18555
gen 18556
mp 18392 18395 18557
intro 18558
mp 18382 2104 18559
intro 18560
gen 18561
mp 18283 2104 18562
intro 18563
dne 18564
mp 18366 2104 18565
intro 18566
gen 18567
mp 18286 18351 18568
intro 18569
dne 18570
mp 18279 2104 18571
intro 18572
gen 18573
mp 18210 18268 18574
intro 18575
dne 18576
intro 18577
intro 18578
gen 18579
mp 18225 18264 18580
mp 18213 18217 18581
intro 18582
intro 18583
gen 18584
gen 18585
mp 666 18206 18586
intro 18587
s 148
* 17 18589
+ 18590 5
* 112 18591
s 18592
= 18593 1
* 17 17
* 5 18595
* 1 18596
+ 3998 6877
+ 18597 18598
+ 51 18599
s 572
* 18601 18589
= 1 18602
= 18602 1
+ 51 6877
+ 51 3998
* 18605 18606
+ 51 6879
+ 51 9638
* 18608 18609
= 18610 1
+ 18597 6877
+ 18606 18612
* 5 17330
+ 18614 6879
+ 18609 18615
= 18616 1
+ 3998 18612
+ 51 18618
+ 9638 18615
+ 51 18620
= 18621 231
+ 18614 1
+ 9638 18623
+ 9638 1
+ 18614 18625
= 18624 18626
+ 9684 8
+ 9684 1
+ 5 18629
= 18628 18630
all 18631
spec 34 3998 2104
spec 18632 18597 18633
spec 18627 6877 18634
refl 18619
law 18636
subst 18622 18618 18599 18635 18637
+ 18609 1
+ 51 18625
= 18639 18640
spec 8711 3998 8712
spec 18641 18612 18642
subst 18617 18619 18600 18638 18643
* 51 18606
* 6877 18606
+ 18645 18646
* 51 18609
* 6879 18609
+ 18648 18649
= 18650 1
+ 18606 18646
+ 18609 18649
= 18653 18639
= 18649 1
+ 6877 18597
+ 6879 1
+ 1 6879
= 18657 18658
spec 15 6877 2104
spec 18659 18597 18660
* 6877 3998
+ 17622 18662
* 6879 51
* 6879 9638
+ 18664 18665
= 18666 1
+ 6877 18662
+ 6879 18665
= 18669 18657
= 18665 1
* 1 18595
* 5 18672
* 5 17329
* 17 18674
= 18675 1
* 64 18595
spec 10372 18595 10373
* 59 18595
* 69 17329
* 1 17329
= 18680 18681
refl 18679
law 18683
subst 18682 59 64 4001 18684
= 1 18680
spec 84 18595 10419
subst 18686 18679 18673 18687 18684
subst 18676 18679 18677 18685 18688
subst 18676 18677 18597 18678 18689
* 17 3998
* 5 18691
* 112 9638
* 17 18693
= 18694 70
= 18693 1
* 3998 17
* 9638 1
* 5 480
= 18698 18699
spec 85 17 10185
spec 18700 17 18701
* 70 17
* 148 112
= 18704 6911
spec 6934 1 6935
refl 18703
law 18707
subst 18705 70 3998 18706 18708
= 1 18704
spec 17562 1 17563
spec 6902 17 18711
subst 18710 18703 18691 18712 18708
subst 18696 18703 18697 18709 18713
subst 18696 18697 18672 18702 18714
refl 18692
law 18716
subst 18695 18691 18672 18715 18717
spec 6945 3998 6946
subst 18671 18692 18673 18718 18719
subst 18671 18673 18597 18690 18720
refl 18668
law 18722
subst 18670 18662 18597 18721 18723
+ 1 18665
= 18666 18725
spec 53 6877 2104
refl 18663
law 18728
subst 18726 17622 6877 18727 18729
subst 18667 18668 18656 18724 18730
* 6879 231
+ 18664 6943
= 18732 18733
* 17349 8
* 17349 5
+ 18736 17556
= 18735 18737
all 18738
spec 74 6877 2104
spec 18739 51 18740
spec 18734 3998 18741
subst 18655 18663 18656 18731 18742
subst 18655 18656 18612 18661 18743
refl 18652
law 18745
subst 18654 18646 18612 18744 18746
+ 1 18649
= 18650 18748
= 18648 1
* 51 51
* 51 3998
+ 18751 18752
* 51 9638
+ 18751 18754
= 18755 1
+ 51 18752
+ 51 18754
= 18758 231
spec 56 3998 2104
refl 18757
law 18761
subst 18759 18752 3998 18760 18762
+ 1 18754
= 18755 18764
spec 56 51 2104
refl 18753
law 18767
subst 18765 18751 51 18766 18768
subst 18756 18757 18606 18763 18769
* 51 231
+ 18751 55
= 18771 18772
spec 10306 51 10307
spec 18773 3998 18774
subst 18750 18753 18606 18770 18775
refl 18647
law 18777
subst 18749 18645 18606 18776 18778
subst 18651 18652 18613 18747 18779
* 18608 1
+ 55 6943
= 18781 18782
spec 9073 6877 9074
spec 18783 18606 18784
subst 18611 18647 18613 18780 18785
subst 18611 18613 18600 18644 18786
* 18605 625
* 18608 18589
= 18789 18781
= 18589 1
+ 3998 51
+ 1 9638
= 18625 18793
spec 15 3998 2104
spec 18794 51 18795
s 3998
+ 9638 51
= 1 18798
= 18798 1
+ 3998 0
s 18801
+ 9638 0
s 18803
= 18804 193
add0 3998
law 18806
refl 18802
law 18808
subst 18805 18801 3998 18807 18809
addS 3998 0
law 18811
subst 18800 18802 18797 18810 18812
refl 18792
law 18814
subst 18799 18792 18797 18813 18815
= 18589 193
refl 625
law 18818
subst 18817 70 3998 18706 18819
subst 18791 18797 18792 18816 18820
subst 18791 18792 18606 18796 18821
refl 18788
law 18823
subst 18790 625 18606 18822 18824
* 1 18589
= 18602 18826
= 18601 1
+ 6877 51
spec 18659 51 18660
s 6877
+ 6879 51
= 1 18832
= 18832 1
+ 6877 0
s 18835
+ 6879 0
s 18837
= 18838 193
add0 6877
law 18840
refl 18836
law 18842
subst 18839 18835 6877 18841 18843
addS 6877 0
law 18845
subst 18834 18836 18831 18844 18846
refl 18829
law 18848
subst 18833 18829 18831 18847 18849
= 18601 193
refl 630
law 18852
subst 18851 69 6877 6936 18853
subst 18828 18831 18829 18850 18854
subst 18828 18829 18605 18830 18855
refl 631
law 18857
subst 18827 630 18605 18856 18858
subst 18604 18788 18607 18825 18859
subst 18604 18607 18600 18787 18860
subst 18603 631 18600 18861 18858
+ 18599 51
+ 9638 6879
+ 18614 18864
+ 18865 51
= 18866 1
+ 51 18598
+ 18597 18868
+ 18614 231
+ 51 18623
= 18870 18871
* 17 17352
+ 18873 8
+ 18873 1
+ 5 18875
= 18874 18876
all 18877
spec 34 18597 2104
spec 18878 51 18879
spec 18872 18598 18880
+ 18598 51
+ 18597 18882
+ 18864 51
+ 18614 18884
= 18885 18623
= 18884 1
+ 3998 18605
+ 9638 231
= 18889 18640
spec 18632 51 18633
spec 18890 6877 18891
+ 3998 18829
+ 9638 18832
= 18894 18625
refl 18893
law 18896
subst 18895 18829 18605 18830 18897
+ 18864 1
+ 9638 18657
= 18899 18900
+ 9684 5
+ 18902 1
= 18903 18628
all 18904
spec 23 3998 2104
spec 18905 6877 18906
spec 18901 51 18907
subst 18887 18893 18888 18898 18908
subst 18887 18888 18868 18892 18909
refl 18883
law 18911
subst 18886 18882 18868 18910 18912
+ 18865 1
+ 18614 18899
= 18914 18915
+ 18873 5
+ 18917 1
= 18918 18874
all 18919
spec 23 18597 2104
spec 18920 18598 18921
spec 18916 51 18922
subst 18867 18883 18869 18913 18923
subst 18867 18869 18600 18881 18924
s 18599
= 1 18866
+ 18599 0
s 18928
+ 18865 0
s 18930
= 18931 193
add0 18599
law 18933
refl 18929
law 18935
subst 18932 18928 18599 18934 18936
addS 18599 0
law 18938
subst 18867 18929 18926 18937 18939
refl 18863
law 18941
subst 18927 18863 18926 18940 18942
= 18593 193
= 18592 1
* 1 6877
+ 18946 5
+ 1 18947
* 17 18948
* 5 6879
+ 18950 17
+ 5 18951
* 112 18952
= 18953 1
* 17 18947
+ 70 18955
* 112 18951
+ 148 18957
= 18958 1
+ 3998 18955
+ 9638 18957
= 18961 18625
= 18957 1
* 17 18946
+ 18964 69
* 112 18950
+ 18966 572
= 18967 1
+ 18597 69
+ 18614 572
= 18970 18623
refl 18969
law 18972
subst 18971 69 6877 6936 18973
+ 1 572
= 18967 18975
= 18966 1
* 17 6877
* 1 18978
* 5 17978
= 18980 59
= 17978 1
* 6877 17
spec 6945 17 6946
* 69 17
= 17984 6911
refl 18985
law 18987
subst 18986 69 6877 6936 18988
= 1 17984
* 572 1
* 112 70
= 18991 18992
spec 17562 5 17563
spec 18993 17 18994
subst 18990 18985 18978 18995 18988
subst 18982 18985 18983 18989 18996
subst 18982 18983 18596 18984 18997
refl 18979
law 18999
subst 18981 18978 18596 18998 19000
* 3998 6877
spec 18700 6877 18701
* 70 6877
* 148 6879
= 19005 17328
refl 19004
law 19007
subst 19006 70 3998 18706 19008
= 1 19005
spec 6902 6877 18711
subst 19010 19004 18964 19011 19008
subst 18977 19004 19002 19009 19012
subst 18977 19002 18979 19003 19013
subst 18977 18979 18597 19001 19014
refl 18965
law 19016
subst 18976 18964 18597 19015 19017
subst 18968 18969 18612 18974 19018
+ 18950 1
* 112 19020
+ 18966 480
= 19021 19022
spec 17529 18946 17530
spec 19023 5 19024
subst 18963 18965 18612 19019 19025
refl 18960
law 19027
subst 18962 18955 18612 19026 19028
+ 1 18957
= 18958 19030
refl 18956
law 19032
subst 19031 70 3998 18706 19033
subst 18959 18960 18618 19029 19034
spec 17529 1 17530
spec 10831 18947 19036
subst 18954 18956 18618 19035 19037
subst 18954 18618 18599 18635 19038
= 18592 480
= 18591 1
+ 18947 1
+ 18951 5
= 19043 1
+ 18946 13
+ 18950 8
+ 5 19020
= 19046 19047
* 17 17349
+ 19049 8
+ 19049 1
+ 5 19051
= 19050 19052
all 19053
spec 34 18946 2104
spec 19054 1 19055
spec 19048 5 19056
+ 18946 8
+ 18950 18
= 19059 19020
refl 19058
law 19061
subst 19060 8 13 16933 19062
+ 18951 1
+ 18950 25
= 19064 19065
+ 19049 5
+ 19067 1
= 19068 19050
all 19069
spec 23 18946 2104
spec 19070 5 19071
spec 19066 1 19072
subst 19044 19058 19045 19063 19073
subst 19044 19045 18948 19057 19074
= 18591 13
= 18590 1
* 5 18606
* 17 18609
= 19079 1
+ 5 18946
spec 16107 18946 16108
* 5 3998
+ 6788 19083
* 17 9638
+ 16749 19085
= 19086 1
+ 5 19083
+ 17 19085
= 19089 25
= 19085 1
* 64 17
spec 10372 17 10373
* 59 17
* 69 112
= 19095 6911
refl 19094
law 19097
subst 19096 59 64 4001 19098
= 1 19095
spec 84 17 10419
subst 19100 19094 19083 19101 19098
subst 19091 19094 19092 19099 19102
subst 19091 19092 18946 19093 19103
refl 19088
law 19105
subst 19090 19083 18946 19104 19106
+ 1 19085
= 19086 19108
refl 19084
law 19110
subst 19109 6788 5 16767 19111
subst 19087 19088 19081 19107 19112
spec 16774 3998 16775
subst 19080 19084 19081 19113 19114
subst 19080 19081 18947 19082 19115
= 18590 70
refl 626
law 19118
subst 19117 625 18606 18822 19119
subst 19077 19078 18947 19116 19120
refl 627
law 19122
subst 19076 626 18947 19121 19123
subst 19041 19042 18948 19075 19124
refl 628
law 19126
subst 19040 627 18948 19125 19127
subst 18945 18949 18599 19039 19128
refl 629
law 19130
subst 18944 628 18599 19129 19131
subst 18594 18926 18863 18943 19132
subst 18594 18863 18600 18925 19133
subst 18594 18600 631 18862 19134
gen 19135
gen 19136
gen 19137
mp 635 18588 19138
intro 19139
* 13515 5
* 14115 1
s 19142
= 19141 19143
imp 19144 89
all 19145
imp 19146 89
imp 19147 89
all 19148
imp 19149 89
= 58 241
imp 19151 89
all 19152
spec 14878 193 2104
spec 466 1 2104
mp 466 19154 19155
imp 853 186
imp 14745 19157
spec 18250 17 18251
spec 19158 112 19159
+ 193 5
= 19161 17
spec 644 5 2104
+ 6 17
= 19164 1
+ 51 13
+ 168 5
= 1 19167
= 19167 1
+ 51 17
+ 19170 5
= 19171 1
+ 51 18
= 19173 231
refl 8709
law 19175
subst 19174 8 13 16933 19176
+ 19170 1
+ 51 25
= 19178 19179
spec 8711 5 8712
spec 19180 1 19181
subst 19172 8709 19166 19177 19182
= 19167 13
= 168 1
+ 5 51
spec 16107 51 16108
+ 17 51
= 1 19188
= 19188 1
s 6526
s 6528
= 19192 193
refl 19191
law 19194
subst 19193 6526 5 6783 19195
addS 5 0
law 19197
subst 19190 19191 6 19196 19198
refl 19186
law 19200
subst 19189 19186 6 19199 19201
subst 19185 19186 8707 19187 19202
refl 7
law 19204
subst 19184 6 8707 19203 19205
subst 19169 8708 19166 19183 19206
subst 19168 7 19166 19207 19205
+ 231 5
spec 8711 1 8712
spec 8710 5 19210
= 19164 42
= 6 1
+ 1 51
spec 15 1 2104
spec 14 51 19215
= 1 19186
= 19186 1
+ 1 0
s 19219
= 19191 193
add0 1
law 19222
refl 19220
law 19224
subst 19221 19219 1 19223 19225
addS 1 0
law 19227
subst 19218 19220 193 19226 19228
refl 19214
law 19230
subst 19217 19214 193 19229 19231
subst 19213 19214 231 19216 19232
refl 19161
law 19234
subst 19212 193 231 19233 19235
subst 19165 19209 19166 19211 19236
subst 19165 19166 7 19208 19237
subst 19165 7 17 2104 19238
mp 19162 19163 19239
intro 19240
mp 646 19160 19241
mp 1770 19242 2104
mp 6285 19156 19243
* 15020 5
s 18511
= 19245 19246
imp 19247 89
all 19248
imp 19249 89
imp 19250 89
all 19251
imp 19252 89
* 13515 1
* 13514 13514
* 13514 19255
s 19256
= 19254 19257
imp 19258 89
all 19259
= 231 13514
imp 19261 89
all 19262
imp 19263 89
spec 570 603 2104
spec 7728 241 7729
mp 7718 19266 7731
mp 14925 19267 2104
mp 19264 19265 19268
* 303 305
s 19270
* 19271 5
s 18496
= 19272 19273
imp 19274 89
all 19275
imp 19276 89
imp 19277 89
all 19278
imp 19279 89
* 342 17
* 342 15019
* 19281 19282
+ 19283 5
* 15020 19284
= 19285 19246
imp 19286 89
all 19287
imp 19288 89
* 380 13514
* 11757 19290
+ 19291 1
spec 19278 19292 2104
* 13515 19292
* 14115 19291
s 19295
= 19294 19296
spec 19287 19291 2104
= 19285 1
* 13515 19291
+ 19300 19254
* 15020 19283
+ 19302 19245
= 19303 1
+ 19300 19257
* 15019 15019
* 15019 19306
s 19307
+ 19302 19308
= 19309 1
* 735 19291
s 19311
+ 19300 19312
* 14053 19283
s 19314
+ 19302 19315
= 19316 1
+ 13515 735
* 19318 19291
s 19319
+ 15020 14053
* 19321 19283
s 19322
* 1 19283
s 19324
= 19323 19325
= 1 14144
= 14144 1
+ 380 168
* 19329 382
s 19330
+ 342 380
* 19332 344
s 19333
= 19334 1
+ 13514 735
s 19336
= 1 19321
+ 15020 1
+ 15019 1
s 19340
= 19339 19341
spec 11 13514 2104
spec 19342 735 19343
refl 19318
law 19345
subst 19338 19318 19337 19344 19346
= 19334 193
* 19332 1
+ 789 529
= 19349 19350
+ 303 5
* 19352 1
+ 7860 59
= 19353 19354
all 19355
spec 80 380 2104
spec 19356 168 19357
spec 19351 382 19358
refl 19331
law 19360
subst 19348 19330 19336 19359 19361
subst 19335 19337 19318 19347 19362
s 7527
= 14144 19364
s 1455
= 1 19332
addS 380 17
law 19368
refl 19329
law 19370
subst 19367 19329 19366 19369 19371
= 303 193
+ 342 112
= 1 19374
refl 1455
law 19376
subst 19375 1455 127 2104 19377
refl 342
law 19379
subst 19373 127 1455 19378 19380
subst 16903 19366 19329 19372 19381
refl 14115
law 19383
subst 19365 342 19329 19382 19384
subst 19328 19331 19318 19363 19385
subst 19327 14115 19318 19386 19384
refl 19320
law 19388
subst 19326 19318 14115 19387 19389
+ 19300 19311
s 19391
+ 19302 19314
s 19393
= 19394 193
= 1 19322
* 19321 1
* 15020 1
* 14053 1
+ 19398 19399
= 19397 19400
+ 19271 5
* 19402 1
* 19271 1
+ 19404 59
= 19403 19405
all 19406
spec 80 13515 2104
spec 19407 735 19408
spec 19401 19291 19409
refl 19319
law 19411
subst 19396 19319 19391 19410 19412
refl 19392
law 19414
subst 19395 19391 19319 19413 19415
addS 19300 19311
law 19417
subst 19317 19392 19320 19416 19418
subst 19317 19320 19296 19390 19419
+ 19302 193
= 19309 19421
= 1 19314
= 19314 1
* 168 11757
* 382 19290
* 19425 19426
* 344 19282
* 1 19428
= 19429 19307
* 380 19281
= 1 19431
= 19431 1
* 380 280
* 342 13279
= 19435 789
refl 19434
law 19437
subst 19436 280 382 2104 19438
+ 18950 9638
+ 6877 19440
+ 5 19441
= 1 19435
= 19435 1
+ 5 6877
* 2245 19445
* 16882 17332
= 19447 1
+ 19445 19440
+ 17332 1
+ 17 18657
= 19450 19451
spec 16655 6877 16656
spec 19452 19440 19453
* 51 19445
* 112 19445
+ 19455 19456
* 51 17332
* 127 17332
+ 19458 19459
= 19460 1
+ 19445 19456
+ 17332 19459
= 19463 19450
= 19459 1
+ 9638 18950
+ 1 9684
= 18629 19467
spec 15 9638 2104
spec 19468 18950 19469
* 112 6877
+ 148 19471
* 127 6879
+ 146 19473
= 19474 1
+ 9638 19471
+ 9684 19473
= 19477 18629
= 19473 1
* 5 572
* 17 11487
= 19481 70
refl 19480
law 19483
subst 19482 572 6879 17685 19484
* 9638 17
* 9684 1
* 17 10151
= 19487 19488
spec 6903 112 6904
spec 19489 17 19490
* 148 17
* 146 112
= 19493 6911
refl 19492
law 19495
subst 19494 148 9638 18017 19496
= 1 19493
* 146 1
* 127 70
= 19499 19500
spec 10136 5 10137
spec 19501 17 19502
subst 19498 19492 19471 19503 19496
subst 19479 19492 19486 19497 19504
subst 19479 19486 19480 19491 19505
subst 19479 19480 18950 19485 19506
refl 19476
law 19508
subst 19478 19471 18950 19507 19509
+ 1 19473
= 19474 19511
refl 19472
law 19513
subst 19512 148 9638 18017 19514
subst 19475 19476 19466 19510 19515
* 127 25
+ 146 10151
= 19517 19518
* 241 8
+ 6907 10188
= 19520 19521
all 19522
spec 74 112 2104
spec 19523 5 19524
spec 19519 6877 19525
subst 19465 19472 19466 19516 19526
subst 19465 19466 19440 19470 19527
refl 19462
law 19529
subst 19464 19456 19440 19528 19530
+ 1 19459
= 19460 19532
= 19458 1
* 51 6877
+ 245 19535
+ 9009 18062
= 19537 1
+ 5 19535
+ 17 18062
= 19540 25
spec 56 6877 2104
refl 19539
law 19543
subst 19541 19535 6877 19542 19544
+ 1 18062
= 19537 19546
refl 19536
law 19548
subst 19547 245 5 10469 19549
subst 19538 19539 19445 19545 19550
spec 18082 6877 18083
subst 19534 19536 19445 19551 19552
refl 19457
law 19554
subst 19533 19455 19445 19553 19555
subst 19461 19462 19449 19531 19556
spec 18177 19445 18178
subst 19448 19457 19449 19557 19558
subst 19448 19449 19442 19454 19559
* 2245 280
* 16882 13279
= 19562 18175
= 13279 1
* 19170 5
* 2245 17
= 19566 1
+ 245 69
+ 9009 572
= 19569 1
+ 5 69
+ 17 572
= 19572 25
refl 19571
law 19574
subst 19573 69 6877 6936 19575
= 19569 18975
refl 19568
law 19578
subst 19577 245 5 10469 19579
subst 19570 19571 19445 19576 19580
= 18156 18159
spec 9073 17 9074
spec 19582 5 19583
subst 19567 19568 19445 19581 19584
= 13279 3998
= 380 1
spec 14560 51 14561
= 1 2248
= 2248 1
= 2257 193
add0 17
law 19592
refl 19192
law 19594
subst 19591 6528 17 19593 19595
addS 17 0
law 19597
subst 19590 19192 168 19596 19598
refl 19188
law 19600
subst 19589 19188 168 19599 19601
subst 19587 19188 19170 19588 19602
refl 280
law 19604
subst 19586 168 19170 19603 19605
subst 19564 19565 19445 19585 19606
refl 19561
law 19608
subst 19563 280 19445 19607 19609
* 1 13279
= 19435 19611
subst 19612 380 2245 2280 19438
subst 19444 19561 19446 19610 19613
subst 19444 19446 19442 19560 19614
subst 19443 19434 19442 19615 19438
+ 5 9638
* 19170 19617
+ 17 9684
* 2245 19619
= 19620 1
+ 6877 18950
+ 19617 19622
+ 6879 19049
+ 19619 19624
= 19625 1
+ 9638 19622
+ 5 19627
+ 9684 19624
+ 17 19629
= 19630 25
= 19629 1
+ 6877 19466
+ 9684 19049
+ 6879 19634
= 19635 18657
refl 19633
law 19637
subst 19636 19466 19440 19470 19638
+ 9684 18657
+ 6879 18629
= 19640 19641
+ 9640 8
+ 9640 1
+ 5 19644
= 19643 19645
all 19646
spec 34 9638 2104
spec 19647 6877 19648
spec 19642 18950 19649
subst 19632 19633 19441 19639 19650
refl 19628
law 19652
subst 19631 19627 19441 19651 19653
+ 19619 1
+ 17 18629
= 19655 19656
spec 16655 9638 16656
spec 19657 19622 19658
subst 19626 19628 19442 19654 19659
* 51 19617
* 17 19617
+ 19661 19662
* 51 19619
* 112 19619
+ 19664 19665
= 19666 1
+ 19617 19662
+ 19619 19665
= 19669 19655
= 19665 1
+ 69 19085
* 112 9684
+ 572 19673
= 19674 1
+ 6877 19085
+ 6879 19673
= 19677 18657
= 19673 1
* 6877 112
spec 6945 112 6946
* 572 127
= 19682 10229
refl 19095
law 19684
subst 19683 69 6877 6936 19685
= 1 19682
spec 18993 112 18994
subst 19687 19095 19085 19688 19685
subst 19679 19095 19680 19686 19689
subst 19679 19680 18950 19681 19690
refl 19676
law 19692
subst 19678 19085 18950 19691 19693
+ 1 19673
= 19674 19695
refl 19672
law 19697
subst 19696 69 6877 6936 19698
subst 19675 19676 19622 19694 19699
* 112 25
+ 572 480
= 19701 19702
spec 17529 5 17530
spec 19703 9638 19704
subst 19671 19672 19622 19700 19705
refl 19668
law 19707
subst 19670 19662 19622 19706 19708
+ 1 19665
= 19666 19710
= 19664 1
+ 245 18754
* 51 9684
+ 9009 19714
= 19715 1
+ 5 18754
+ 17 19714
= 19718 25
spec 56 9638 2104
refl 19717
law 19721
subst 19719 18754 9638 19720 19722
+ 1 19714
= 19715 19724
refl 19713
law 19726
subst 19725 245 5 10469 19727
subst 19716 19717 19617 19723 19728
spec 18082 9638 18083
subst 19712 19713 19617 19729 19730
refl 19663
law 19732
subst 19711 19661 19617 19731 19733
subst 19667 19668 19623 19709 19734
spec 19582 19617 19583
subst 19621 19663 19623 19735 19736
subst 19621 19623 19442 19660 19737
* 19170 11757
* 2245 19281
= 19740 18156
= 19281 1
* 2245 5
* 16882 17
= 19744 1
+ 245 148
+ 9009 146
= 19747 1
+ 5 148
+ 17 146
= 19750 25
refl 19749
law 19752
subst 19751 148 9638 18017 19753
+ 1 146
= 19747 19755
refl 19746
law 19757
subst 19756 245 5 10469 19758
subst 19748 19749 19617 19754 19759
spec 18177 5 18178
subst 19745 19746 19617 19760 19761
= 19281 3998
refl 11757
law 19764
subst 19763 380 2245 2280 19765
subst 19742 19743 19617 19762 19766
refl 19739
law 19768
subst 19741 11757 19617 19767 19769
* 1 19281
= 19431 19771
refl 19425
law 19773
subst 19772 168 19170 19603 19774
subst 19433 19739 19618 19770 19775
subst 19433 19618 19442 19738 19776
subst 19433 19442 19434 19616 19777
subst 19433 19434 13514 19439 19778
subst 19432 19425 13514 19779 19774
* 15019 1
= 19781 19307
= 1 19428
= 19428 1
* 382 380
* 19785 13514
* 344 342
* 19787 15019
* 1 15019
= 19788 19789
spec 7541 380 7542
refl 19786
law 19792
subst 19790 19785 13514 19791 19793
= 1 19788
* 19787 1
* 344 789
= 19796 19797
spec 7572 380 7573
spec 19798 13514 19799
subst 19795 19786 19426 19800 19793
subst 19784 19786 19255 19794 19801
refl 19426
law 19803
subst 19783 19426 19255 19802 19804
refl 19256
law 19806
subst 19782 19255 19426 19805 19807
subst 19430 13514 19425 19780 19808
* 19281 1
* 14053 19810
* 19431 6860
= 19811 19812
* 14099 59
* 786 10684
= 19814 19815
all 19816
* 8984 59
* 1376 70
= 19818 19819
all 19820
all 19821
spec 578 168 2104
spec 19822 382 19823
spec 19817 11757 19824
spec 19813 19290 19825
subst 19424 19427 19256 19809 19826
refl 19311
law 19828
subst 19423 19311 19256 19827 19829
refl 19305
law 19831
subst 19422 19256 19311 19830 19832
subst 19310 19313 19296 19420 19833
+ 19302 1
= 19303 19835
refl 19301
law 19837
subst 19836 19254 19257 2104 19838
subst 19304 19305 19296 19834 19839
+ 19283 1
* 15020 19841
+ 19302 19398
= 19842 19843
* 19271 8
+ 19272 19404
= 19845 19846
all 19847
spec 74 13515 2104
spec 19848 19291 19849
spec 19844 1 19850
subst 19299 19301 19296 19840 19851
mp 19297 19298 19852
intro 19853
mp 19289 19293 19854
intro 19855
mp 19280 2104 19856
intro 19857
gen 19858
mp 19260 19269 19859
intro 19860
dne 19861
mp 19253 2104 19862
intro 19863
gen 19864
mp 19153 19244 19865
intro 19866
dne 19867
mp 19150 2104 19868
intro 19869
gen 19870
mp 601 2104 19871
intro 19872
dne 19873
intro 19874
intro 19875
intro 19876
intro 19877
gen 19878
gen 19879
gen 19880
gen 19881
mp 624 19140 19882
intro 19883
* 11487 69
= 19885 1
* 112 83
* 112 69
* 127 19888
= 19889 1
* 112 10371
* 146 148
= 1 19892
spec 19501 70 19502
refl 574
law 19895
subst 19893 574 19891 19894 19896
= 19889 10151
= 19888 1
* 17 148
= 1 19900
= 19900 1
= 19900 70
refl 10371
law 19904
subst 19903 70 3998 18706 19905
subst 19902 19083 18946 19104 19906
subst 19901 10371 18946 19907 19905
* 17 64
= 19471 1
* 1 69
= 19480 59
refl 19911
law 19913
subst 19912 69 6877 6936 19914
* 3998 5
spec 18700 5 18701
* 70 5
= 19492 3998
refl 19918
law 19920
subst 19919 70 3998 18706 19921
= 1 19492
spec 6902 5 18711
subst 19923 19918 19909 19924 19921
subst 19910 19918 19916 19922 19925
subst 19910 19916 19911 19917 19926
subst 19910 19911 18946 19915 19927
= 19888 480
refl 83
law 19930
subst 19929 59 64 4001 19931
subst 19899 19909 18946 19928 19932
subst 19899 18946 10371 19908 19933
refl 19887
law 19935
subst 19898 83 10371 19934 19936
subst 19890 19891 574 19897 19937
spec 17993 59 17994
subst 19886 19887 574 19938 19939
gen 19940
gen 19941
gen 19942
gen 19943
mp 579 19884 19944
intro 19945
spec 236 1 2104
mp 235 19947 2104
* 17 18595
s 19949
= 1403 19950
imp 19951 89
all 19952
imp 19953 89
s 59
* 6 19955
= 19956 565
spec 19952 19955 2104
s 64
* 193 19959
* 1 1
* 1 19961
s 19962
= 19960 19963
subst 6056 5 193 2104 6314
* 6 5
s 19966
* 13741 19967
= 19968 1
+ 19961 19962
+ 19961 19970
+ 19961 19971
+ 1 19972
+ 1 19973
+ 1 19974
+ 51 19975
+ 51 19976
* 193 193
* 193 19978
s 19979
* 6 6
* 6 19981
s 19982
= 1 19983
= 19983 1
+ 19976 51
+ 563 564
+ 563 19987
+ 563 19988
+ 5 19989
+ 5 19990
+ 5 19991
+ 51 19992
+ 19993 51
= 19994 1
+ 19975 51
+ 51 19996
+ 19992 51
+ 51 19998
= 19999 231
= 19998 1
+ 51 19974
+ 1 20002
spec 18112 19974 18114
+ 19974 51
+ 1 20005
+ 19991 51
+ 5 20007
= 20008 8
= 20007 1
+ 51 19973
+ 1 20011
spec 18112 19973 18114
+ 19973 51
+ 1 20014
+ 19990 51
+ 5 20016
= 20017 8
= 20016 1
+ 51 19972
+ 1 20020
spec 18112 19972 18114
+ 19972 51
+ 1 20023
+ 19989 51
+ 5 20025
= 20026 8
= 20025 1
+ 51 19971
+ 19961 20029
+ 563 231
+ 563 1
+ 51 20032
= 20031 20033
+ 18595 8
+ 18595 1
+ 5 20036
= 20035 20037
all 20038
spec 34 19961 2104
spec 20039 51 20040
spec 20034 19971 20041
+ 19971 51
+ 19961 20043
+ 19988 51
+ 563 20045
= 20046 20032
= 20045 1
+ 51 19970
+ 19961 20049
spec 20034 19970 20041
+ 19970 51
+ 19961 20052
+ 19987 51
+ 563 20054
= 20055 20032
= 20054 1
+ 51 19962
+ 19961 20058
spec 20034 19962 20041
+ 19962 51
+ 19961 20061
+ 564 51
+ 563 20063
= 20064 20032
+ 564 1
+ 1 564
= 20066 20067
spec 15 19962 2104
spec 20068 51 20069
refl 20062
law 20071
subst 20065 20061 20058 20070 20072
+ 19987 1
+ 563 20066
= 20074 20075
+ 18595 5
+ 20077 1
= 20078 20035
all 20079
spec 23 19961 2104
spec 20080 19962 20081
spec 20076 51 20082
subst 20057 20062 20059 20073 20083
subst 20057 20059 20049 20060 20084
refl 20053
law 20086
subst 20056 20052 20049 20085 20087
+ 19988 1
+ 563 20074
= 20089 20090
spec 20080 19970 20081
spec 20091 51 20092
subst 20048 20053 20050 20088 20093
subst 20048 20050 20029 20051 20094
refl 20044
law 20096
subst 20047 20043 20029 20095 20097
+ 19989 1
+ 563 20089
= 20099 20100
spec 20080 19971 20081
spec 20101 51 20102
subst 20028 20044 20030 20098 20103
subst 20028 20030 20020 20042 20104
refl 20024
law 20106
subst 20027 20023 20020 20105 20107
+ 19990 1
+ 5 20099
= 20109 20110
spec 22 19972 16696
spec 20111 51 20112
subst 20019 20024 20021 20108 20113
subst 20019 20021 20011 20022 20114
refl 20015
law 20116
subst 20018 20014 20011 20115 20117
+ 19991 1
+ 5 20109
= 20119 20120
spec 22 19973 16696
spec 20121 51 20122
subst 20010 20015 20012 20118 20123
subst 20010 20012 20002 20013 20124
refl 20006
law 20126
subst 20009 20005 20002 20125 20127
+ 19992 1
+ 5 20119
= 20129 20130
spec 22 19974 16696
spec 20131 51 20132
subst 20001 20006 20003 20128 20133
subst 20001 20003 19976 20004 20134
refl 19997
law 20136
subst 20000 19996 19976 20135 20137
+ 19993 1
+ 51 20129
= 20139 20140
spec 8711 19975 8712
spec 20141 51 20142
subst 19995 19997 19977 20138 20143
s 19976
= 1 19994
+ 19976 0
s 20147
+ 19993 0
s 20149
= 20150 193
add0 19976
law 20152
refl 20148
law 20154
subst 20151 20147 19976 20153 20155
addS 19976 0
law 20157
subst 19995 20148 20145 20156 20158
refl 19986
law 20160
subst 20146 19986 20145 20159 20161
= 19983 193
= 19982 1
+ 1 19961
+ 1 20165
+ 51 20166
* 231 20167
+ 5 563
+ 5 20169
+ 51 20170
* 8707 20171
= 20172 1
+ 1 19971
+ 20167 20174
+ 5 19988
+ 20171 20176
= 20177 1
+ 20166 20174
+ 51 20179
+ 20170 20176
+ 51 20181
= 20182 231
= 20181 1
+ 20165 20174
+ 1 20185
+ 20169 20176
+ 5 20187
= 20188 8
= 20187 1
+ 19961 20174
+ 1 20191
+ 563 20176
+ 5 20193
= 20194 8
+ 563 8
+ 5 20032
= 20196 20197
spec 20039 1 20040
spec 20198 19971 20199
refl 20192
law 20201
subst 20195 20191 19973 20200 20202
+ 20169 1
= 20204 20197
spec 22 19961 16696
spec 20205 20174 20206
subst 20190 20192 19974 20203 20207
refl 20186
law 20209
subst 20189 20185 19974 20208 20210
+ 20170 1
+ 5 20204
= 20212 20213
spec 22 20165 16696
spec 20214 20174 20215
subst 20184 20186 19975 20211 20216
refl 20180
law 20218
subst 20183 20179 19975 20217 20219
+ 20171 1
+ 51 20212
= 20221 20222
spec 8711 20166 8712
spec 20223 20174 20224
subst 20178 20180 19976 20220 20225
* 51 20167
* 1 20167
+ 20227 20228
* 51 20171
* 5 20171
+ 20230 20231
= 20232 1
+ 20167 20228
+ 20171 20231
= 20235 20221
= 20231 1
* 1 20166
+ 52 20238
* 5 20170
+ 6788 20240
= 20241 1
+ 1 20238
+ 5 20240
= 20244 8
= 20240 1
* 1 20165
+ 19961 20247
* 5 20169
+ 563 20249
= 20250 20032
* 5 8
+ 563 59
= 20252 20253
spec 73 1 16795
spec 20254 19961 20255
refl 20248
law 20257
subst 20251 20247 19970 20256 20258
spec 20254 20165 20255
subst 20246 20248 19971 20259 20260
refl 20243
law 20262
subst 20245 20238 19971 20261 20263
+ 1 20240
= 20241 20265
refl 20239
law 20267
subst 20266 52 1 6791 20268
subst 20242 20243 20174 20264 20269
spec 16809 20166 16810
subst 20237 20239 20174 20270 20271
refl 20234
law 20273
subst 20236 20228 20174 20272 20274
+ 1 20231
= 20232 20276
= 20230 1
* 51 20166
+ 18751 20279
* 51 20170
+ 18751 20281
= 20282 1
+ 51 20279
+ 51 20281
= 20285 231
= 20281 1
* 51 20165
+ 55 20288
* 51 20169
+ 245 20290
= 20291 1
+ 1 20288
+ 5 20290
= 20294 8
= 20290 1
* 51 19961
+ 55 20297
* 51 563
+ 245 20299
= 20300 1
+ 1 20297
+ 5 20299
= 20303 8
spec 56 19961 2104
refl 20302
law 20306
subst 20304 20297 19961 20305 20307
+ 1 20299
= 20300 20309
refl 20298
law 20311
subst 20310 55 1 10850 20312
subst 20301 20302 20165 20308 20313
spec 10306 1 10307
spec 10305 19961 20315
subst 20296 20298 20165 20314 20316
refl 20293
law 20318
subst 20295 20288 20165 20317 20319
+ 1 20290
= 20291 20321
refl 20289
law 20323
subst 20322 55 1 10850 20324
subst 20292 20293 20166 20320 20325
spec 10305 20165 20315
subst 20287 20289 20166 20326 20327
refl 20284
law 20329
subst 20286 20279 20166 20328 20330
+ 1 20281
= 20282 20332
refl 20280
law 20334
subst 20333 18751 51 18766 20335
subst 20283 20284 20167 20331 20336
spec 18773 20166 18774
subst 20278 20280 20167 20337 20338
refl 20229
law 20340
subst 20277 20227 20167 20339 20341
subst 20233 20234 20175 20275 20342
spec 9073 1 9074
spec 9072 20167 20344
subst 20173 20229 20175 20343 20345
subst 20173 20175 19976 20226 20346
* 231 19978
* 8707 19981
= 20349 9070
= 19981 1
* 231 231
* 8707 8707
= 20353 1
+ 231 20165
spec 8710 20165 19210
* 1 231
+ 18771 20357
* 51 8707
* 5 8707
+ 20359 20360
= 20361 1
+ 231 20357
+ 8707 20360
= 20364 8708
= 20360 1
+ 52 19961
+ 6788 563
+ 1 563
= 20368 20369
refl 20367
law 20371
subst 20370 52 1 6791 20372
spec 16809 1 16810
subst 20366 20367 20165 20373 20374
refl 20363
law 20376
subst 20365 20357 20165 20375 20377
+ 1 20360
= 20361 20379
= 20359 1
+ 18751 245
= 20382 1
+ 51 55
+ 51 245
= 20385 231
refl 20384
law 20387
subst 20386 55 1 10850 20388
+ 1 245
= 20382 20390
refl 18772
law 20392
subst 20391 18751 51 18766 20393
subst 20383 20384 231 20389 20394
spec 18773 1 18774
subst 20381 18772 231 20395 20396
refl 20358
law 20398
subst 20380 18771 231 20397 20399
subst 20362 20363 20355 20378 20400
spec 9072 231 20344
subst 20354 20358 20355 20401 20402
subst 20354 20355 20167 20356 20403
* 231 193
* 8707 6
= 20406 9070
refl 20405
law 20408
subst 20407 193 231 19233 20409
* 1 6
= 19981 20411
refl 19978
law 20413
subst 20412 193 231 19233 20414
subst 20351 20405 20352 20410 20415
subst 20351 20352 20167 20404 20416
refl 20348
law 20418
subst 20350 19978 20167 20417 20419
* 1 19981
= 19982 20421
refl 19979
law 20423
subst 20422 193 231 19233 20424
subst 20164 20348 20168 20420 20425
subst 20164 20168 19976 20347 20426
refl 19980
law 20428
subst 20163 19979 19976 20427 20429
subst 19985 20145 19986 20162 20430
subst 19985 19986 19977 20144 20431
subst 19984 19980 19977 20432 20429
+ 51 231
+ 51 20165
* 20434 20435
+ 51 8707
+ 51 20169
* 20437 20438
= 20439 1
+ 1 20174
+ 51 20441
+ 20435 20442
+ 5 20176
+ 51 20444
+ 20438 20445
= 20446 1
+ 20165 20442
+ 51 20448
+ 20169 20445
+ 51 20450
= 20451 231
= 20450 1
+ 19961 20442
+ 1 20454
+ 563 20445
+ 5 20456
= 20457 8
= 20456 1
+ 19961 20441
+ 51 20460
+ 563 20444
+ 51 20462
= 20463 231
= 20462 1
spec 20198 20174 20199
subst 20465 20192 19974 20203 20466
refl 20461
law 20468
subst 20464 20460 19974 20467 20469
spec 20034 20441 20041
subst 20459 20461 20002 20470 20471
refl 20455
law 20473
subst 20458 20454 20002 20472 20474
spec 20205 20442 20206
subst 20453 20455 20003 20475 20476
subst 20453 20003 19976 20004 20477
refl 20449
law 20479
subst 20452 20448 19976 20478 20480
+ 20438 1
+ 51 20204
= 20482 20483
spec 8711 20165 8712
spec 20484 20442 20485
subst 20447 20449 19977 20481 20486
* 51 20435
* 231 20435
+ 20488 20489
* 51 20438
* 8707 20438
+ 20491 20492
= 20493 1
+ 20435 20489
+ 20438 20492
= 20496 20482
= 20492 1
+ 1 19970
+ 20435 20499
+ 5 19987
+ 20438 20501
= 20502 1
+ 20165 20499
+ 51 20504
+ 20169 20501
+ 51 20506
= 20507 231
= 20506 1
+ 19961 20499
+ 1 20510
+ 563 20501
+ 5 20512
= 20513 8
spec 20198 19970 20199
refl 20511
law 20516
subst 20514 20510 20174 20515 20517
spec 20205 20499 20206
subst 20509 20511 20441 20518 20519
refl 20505
law 20521
subst 20508 20504 20441 20520 20522
spec 20484 20499 20485
subst 20503 20505 20442 20523 20524
* 1 20435
+ 20488 20526
* 5 20438
+ 20491 20528
= 20529 1
+ 20435 20526
+ 20438 20528
= 20532 20482
= 20528 1
+ 52 20247
+ 6788 20249
= 20536 1
+ 1 20247
+ 5 20249
= 20539 8
refl 20538
law 20541
subst 20540 20247 19970 20256 20542
+ 1 20249
= 20536 20544
refl 20535
law 20546
subst 20545 52 1 6791 20547
subst 20537 20538 20499 20543 20548
spec 16809 20165 16810
subst 20534 20535 20499 20549 20550
refl 20531
law 20552
subst 20533 20526 20499 20551 20553
+ 1 20528
= 20529 20555
= 20491 1
+ 18751 20288
+ 18751 20290
= 20559 1
+ 51 20288
+ 51 20290
= 20562 231
refl 20561
law 20564
subst 20563 20288 20165 20317 20565
= 20559 20321
refl 20558
law 20568
subst 20567 18751 51 18766 20569
subst 20560 20561 20435 20566 20570
spec 18773 20165 18774
subst 20557 20558 20435 20571 20572
refl 20527
law 20574
subst 20556 20488 20435 20573 20575
subst 20530 20531 20500 20554 20576
spec 9072 20435 20344
subst 20498 20527 20500 20577 20578
subst 20498 20500 20442 20525 20579
refl 20495
law 20581
subst 20497 20489 20442 20580 20582
+ 1 20492
= 20493 20584
refl 20490
law 20586
subst 20585 20488 20435 20573 20587
subst 20494 20495 20443 20583 20588
* 20437 1
+ 55 9070
= 20590 20591
spec 9073 231 9074
spec 20592 20435 20593
subst 20440 20490 20443 20589 20594
subst 20440 20443 19977 20487 20595
* 193 1
s 20597
* 20434 20598
* 20437 19967
= 20600 20590
= 19967 1
+ 20165 51
+ 20169 51
= 20604 1
+ 51 19961
+ 1 20606
spec 18112 19961 18114
+ 19961 51
+ 1 20609
+ 563 51
+ 5 20611
= 20612 8
= 20032 20369
spec 15 19961 2104
spec 20614 51 20615
refl 20610
law 20617
subst 20613 20609 20606 20616 20618
spec 20205 51 20206
subst 20605 20610 20607 20619 20620
subst 20605 20607 20435 20608 20621
s 20165
= 1 20604
+ 20165 0
s 20625
+ 20169 0
s 20627
= 20628 193
add0 20165
law 20630
refl 20626
law 20632
subst 20629 20625 20165 20631 20633
addS 20165 0
law 20635
subst 20605 20626 20623 20634 20636
refl 20603
law 20638
subst 20624 20603 20623 20637 20639
= 19967 193
= 19966 1
* 231 1
* 8707 5
= 20644 1
+ 55 19961
+ 245 563
= 20647 20369
refl 20646
law 20649
subst 20648 55 1 10850 20650
spec 9072 1 20344
subst 20645 20646 20165 20651 20652
= 19966 64
refl 20597
law 20655
subst 20654 193 231 19233 20656
subst 20642 20643 20165 20653 20657
refl 20598
law 20659
subst 20641 20597 20165 20658 20660
subst 20602 20623 20603 20640 20661
subst 20602 20603 20435 20622 20662
refl 20599
law 20664
subst 20601 20598 20435 20663 20665
* 1 19967
= 19968 20667
s 193
= 13741 1
+ 231 51
+ 8707 51
= 20672 1
+ 51 19214
+ 51 19186
= 20675 231
refl 20674
law 20677
subst 20676 19214 231 19216 20678
spec 8710 51 19210
subst 20673 20674 20434 20679 20680
s 231
= 1 20672
+ 231 0
s 20684
+ 8707 0
s 20686
= 20687 193
add0 231
law 20689
refl 20685
law 20691
subst 20688 20684 231 20690 20692
addS 231 0
law 20694
subst 20673 20685 20682 20693 20695
refl 20671
law 20697
subst 20683 20671 20682 20696 20698
= 13741 193
refl 20669
law 20701
subst 20700 193 231 19233 20702
subst 20670 20682 20671 20699 20703
subst 20670 20671 20434 20681 20704
* 20669 20598
refl 20706
law 20707
subst 20668 20669 20434 20705 20708
subst 19969 20599 20436 20666 20709
subst 19969 20436 19977 20596 20710
subst 19969 19977 19980 20433 20711
subst 19964 193 5 19965 20712
mp 19957 19958 20713
intro 20714
mp 19954 2104 20715
intro 20716
gen 20717
mp 196 19948 20718
intro 20719
dne 20720
intro 20721
gen 20722
mp 571 19946 20723
intro 20724
imp 551 89
all 20726
= 15401 17
imp 20728 89
all 20729
imp 20730 89
imp 20731 89
imp 834 20732
imp 20733 89
imp 20734 89
all 20735
imp 20736 89
* 193 5
spec 541 20738 2104
spec 20737 17 20739
imp 842 89
all 20741
imp 20742 89
spec 20741 1 2104
imp 15408 842
* 604 1
+ 20746 5
= 20747 382
imp 20748 89
all 20749
imp 20750 89
imp 20751 89
imp 13244 20752
imp 20753 89
imp 20754 13253
all 20755
= 544 344
imp 20757 89
all 20758
imp 20759 89
imp 20760 89
imp 270 20761
imp 20762 89
= 344 272
imp 20764 89
all 20765
imp 20766 89
imp 20767 89
imp 270 20768
imp 20769 89
imp 20763 20770
all 20771
all 20772
spec 555 112 2104
spec 20773 17 20774
spec 20756 5 20775
spec 20745 1 20776
mp 551 20777 2104
mp 279 20744 20778
intro 20779
mp 20743 2104 20780
intro 20781
gen 20782
mp 20727 20740 20783
intro 20784
dne 20785
gen 20786
gen 20787
gen 20788
mp 562 20725 20789
intro 20790
mp 550 2104 15547
intro 20792
dne 20793
mp 270 2104 20794
mp 548 2104 2104
intro 20796
intro 20797
mp 550 2104 20798
intro 20799
dne 20800
spec 687 1 2104
= 1 15560
subst 20803 544 127 2104 15568
subst 11720 544 272 15569 20804
mp 273 20802 20805
intro 20806
mp 689 2104 20807
intro 20808
gen 20809
mp 547 20801 20810
intro 20811
dne 20812
mp 276 20795 20813
intro 20814
intro 20815
gen 20816
gen 20817
gen 20818
gen 20819
mp 556 20791 20820
intro 20821
= 530 168
imp 20823 89
all 20824
imp 20825 89
imp 20826 89
imp 528 20827
imp 20828 89
imp 20829 89
all 20830
imp 20831 89
imp 540 20832
all 20833
= 7 168
imp 20835 89
all 20836
imp 20837 89
+ 1403 5
= 20839 0
imp 20840 89
all 20841
imp 20842 89
imp 20843 89
imp 20838 20844
imp 20845 89
imp 20846 89
all 20847
imp 20848 89
ind 540
+ 58 0
= 20851 0
imp 20852 89
all 20853
imp 20854 89
imp 20855 89
imp 466 20856
imp 20857 89
spec 20847 0 2104
mp 466 2104 19155
* 193 0
+ 20861 0
= 20862 0
spec 20853 0 2104
* 6 0
+ 20865 0
= 20866 1
mul0 193
law 20868
add0 20861
law 20870
subst 20867 20861 0 20869 20871
mp 20863 20864 20872
intro 20873
mp 20855 20860 20874
intro 20875
mp 20858 20859 20876
intro 20877
mp 20849 20850 20878
+ 789 5
= 20880 380
imp 20881 89
all 20882
imp 20883 89
imp 20884 89
imp 6328 20885
imp 20886 89
imp 20887 89
all 20888
imp 20889 89
mp 534 2104 2104
intro 20891
intro 20892
mp 536 2104 20893
intro 20894
dne 20895
+ 7860 5
= 20897 342
imp 20898 89
all 20899
imp 20900 89
imp 20901 89
imp 18355 20902
imp 20903 89
imp 20904 89
all 20905
imp 20906 89
= 6 380
imp 20908 89
= 5522 342
imp 20910 89
all 20911
imp 20912 89
+ 789 168
= 20914 380
imp 20915 89
all 20916
imp 20917 89
imp 20918 89
imp 20913 20919
imp 20920 89
spec 20905 6 2104
imp 19185 89
imp 20923 5582
imp 12345 20924
spec 210 6 2104
spec 20925 380 20926
mp 14762 20927 2104
mp 20909 20928 2104
mp 20913 2104 20929
+ 529 6
= 20931 168
spec 20916 1 2104
+ 786 168
= 20934 1
s 530
s 15590
= 20937 193
refl 20936
law 20939
subst 20938 530 17 2104 20940
addS 529 5
law 20942
subst 20935 20936 168 20941 20943
mp 20932 20933 20944
intro 20945
mp 20918 20930 20946
intro 20947
mp 20921 20922 20948
intro 20949
mp 20907 2104 20950
intro 20951
+ 789 0
= 20953 380
imp 20954 89
all 20955
imp 20956 89
imp 20957 89
imp 7722 20958
imp 20959 89
spec 20905 0 2104
spec 466 112 2104
mp 7722 2104 20962
* 380 193
+ 20964 0
= 20965 168
spec 20955 193 2104
+ 15993 0
= 20968 1
+ 529 380
= 15838 1
+ 64 1
+ 64 168
= 20972 20973
= 1 342
= 1 168
refl 6
law 20977
subst 20976 6 380 2104 20978
refl 380
law 20980
subst 20975 380 6 20979 20981
+ 58 6
refl 20983
law 20984
subst 20974 6 380 20982 20985
subst 20971 20931 168 20944 20986
mulS 380 1
law 20988
add0 20964
law 20990
subst 20969 20964 20970 20989 20991
subst 20969 20970 168 20987 20992
mp 20966 20967 20993
intro 20994
mp 20957 20963 20995
intro 20996
mp 20960 20961 20997
intro 20998
mp 20907 2104 20999
intro 21000
mp 20909 20952 21001
intro 21002
dne 21003
mp 20907 2104 21004
intro 21005
gen 21006
mp 533 20896 21007
intro 21008
dne 21009
intro 21010
mp 536 2104 15729
intro 21012
dne 21013
mp 528 21011 21014
mp 20890 2104 21015
intro 21016
gen 21017
mp 539 2104 21018
intro 21019
dne 21020
intro 21021
gen 21022
mp 20834 20879 21023
gen 21024
mp 542 20822 21025
intro 21026
imp 5587 510
imp 235 21028
all 21029
imp 21030 514
imp 21031 89
imp 21032 89
imp 235 21033
imp 21034 89
imp 21035 89
all 21036
imp 21037 89
imp 522 21038
all 21039
imp 4901 510
imp 235 21041
all 21042
imp 21043 200
imp 21044 89
imp 21045 89
imp 235 21046
imp 21047 89
imp 21048 89
all 21049
imp 21050 89
ind 522
= 59 168
imp 21053 89
all 21054
imp 21055 89
imp 4901 21056
imp 235 21057
all 21058
imp 102 89
imp 21059 21060
imp 21061 89
imp 21062 89
imp 466 21063
imp 21064 89
spec 21049 193 2104
= 231 0
imp 21067 89
all 21068
imp 21069 89
spec 181 0 2104
imp 108 235
imp 471 21072
all 21073
spec 125 51 2104
spec 21074 1 21075
spec 21073 0 21076
mp 235 21077 2104
mp 4901 21078 2104
mp 21070 21071 21079
intro 21080
dne 21081
intro 21082
intro 21083
gen 21084
mp 21059 2104 21085
mp 102 21086 15383
intro 21087
mp 21062 20860 21088
intro 21089
mp 21065 21066 21090
intro 21091
mp 21051 21052 21092
= 8 342
imp 21094 89
all 21095
imp 21096 89
imp 21097 510
imp 235 21098
all 21099
imp 853 89
imp 21100 21101
imp 21102 89
imp 21103 89
imp 235 21104
imp 21105 89
imp 21106 89
all 21107
imp 21108 89
* 5 168
= 231 21110
imp 21111 89
all 21112
imp 21113 89
* 17 380
= 59 21115
imp 21116 89
all 21117
imp 21118 89
imp 5587 21119
imp 235 21120
all 21121
= 113 21110
imp 21123 89
all 21124
imp 21125 89
imp 21126 89
imp 21122 21127
imp 21128 89
imp 21129 89
imp 21114 21130
imp 21131 89
spec 21107 20411 2104
= 231 168
imp 21134 89
all 21135
imp 21136 89
spec 478 1 2104
spec 477 6 21138
mp 235 21139 2104
spec 466 5 2104
mp 21137 21140 21141
mp 21114 2104 21142
imp 20976 89
= 70 112
imp 21145 89
all 21146
imp 21147 89
= 70 148
imp 21149 89
all 21150
imp 21151 89
imp 21148 21152
spec 491 1 2104
spec 490 5 21154
spec 21153 168 21155
imp 587 639
imp 235 21157
spec 21158 1 2104
mp 235 21159 2104
spec 493 17 18477
spec 209 168 16081
mp 5587 21162 2104
mp 21144 21163 2104
mp 528 21161 21164
mp 506 21160 21165
mp 510 21156 21166
mp 21119 2104 21167
intro 21168
= 64 21110
spec 21117 5 2104
= 3998 21115
subst 4963 1 168 2104 4965
* 1 380
= 529 21174
spec 66 168 2104
spec 21175 5 21176
subst 21172 168 1 21173 21177
mp 21170 21171 21178
intro 21179
mp 21119 2104 21180
intro 21181
mp 21144 21169 21182
intro 21183
dne 21184
intro 21185
intro 21186
gen 21187
mp 21122 2104 21188
= 8 21110
imp 21190 89
all 21191
imp 21192 89
spec 14554 1 14555
spec 16236 20411 21194
mp 121 21195 2104
spec 501 1 2104
spec 500 6 21197
mp 21137 21198 21141
mp 21193 21196 21199
mp 21126 21189 21200
intro 21201
mp 21129 21143 21202
intro 21203
mp 21132 21133 21204
intro 21205
intro 21206
mp 121 2104 2104
intro 21208
intro 21209
mp 515 2104 21210
intro 21211
dne 21212
mp 121 21207 21213
intro 21214
mp 513 2104 2104
intro 21216
intro 21217
mp 515 2104 21218
intro 21219
dne 21220
mp 513 21215 21221
intro 21222
mp 516 2104 2104
intro 21224
intro 21225
mp 518 2104 21226
intro 21227
dne 21228
mp 516 21223 21229
intro 21230
mp 518 2104 14723
intro 21232
dne 21233
mp 235 21231 21234
intro 21235
mp 519 21236 2104
mp 21109 2104 21237
intro 21238
gen 21239
mp 521 2104 21240
intro 21241
dne 21242
intro 21243
gen 21244
mp 21040 21093 21245
gen 21246
mp 524 21027 21247
intro 21248
+ 16749 1
= 21250 69
imp 21251 89
all 21252
imp 21253 89
= 25 16749
imp 21255 89
all 21256
imp 21257 89
= 113 17515
imp 21259 89
all 21260
imp 21261 89
+ 17515 1
= 21263 5
imp 21264 89
all 21265
imp 21266 89
imp 21267 121
imp 21262 21268
spec 16237 6788 16238
spec 21269 59 21270
= 5 6788
spec 16088 6788 16089
= 1 16749
refl 6788
law 21275
subst 21274 6788 5 16767 21276
mp 21272 21273 21277
mp 21258 21271 21278
= 21263 148
imp 21280 89
all 21281
imp 21282 89
imp 235 21283
imp 6065 21284
= 147 17526
imp 21286 89
all 21287
imp 21288 89
imp 108 21289
imp 2327 21290
all 21291
= 2328 112
imp 21293 89
all 21294
imp 21295 89
+ 6882 1
= 21297 148
imp 21298 89
all 21299
imp 21300 89
imp 108 21301
imp 21296 21302
all 21303
all 21304
spec 157 5 2104
spec 21305 5 21306
spec 21292 51 21307
spec 21285 1 21308
mp 6498 21309 14756
mp 235 21310 2104
mp 21254 21279 21311
intro 21312
gen 21313
gen 21314
mp 502 21249 21315
intro 21316
+ 19188 1
= 21318 19186
imp 21319 89
all 21320
imp 21321 89
= 9144 18
imp 21323 89
all 21324
imp 21325 89
imp 21326 16234
all 21327
spec 166 5 2104
spec 21328 1 21329
spec 164 51 21330
= 169 19186
imp 21332 89
all 21333
imp 21334 89
= 21318 168
imp 21336 89
all 21337
imp 21338 89
+ 2248 1
= 21340 380
imp 21341 89
all 21342
imp 21343 89
= 21340 5
imp 21345 89
all 21346
imp 21347 89
imp 12345 21348
imp 21344 21349
+ 2253 1
= 21351 17
imp 21352 89
all 21353
imp 21354 89
= 21351 5
imp 21356 89
all 21357
imp 21358 89
imp 108 21359
imp 21355 21360
all 21361
spec 125 19186 2104
spec 21362 6 21363
spec 21350 19214 21364
= 19186 6
imp 19190 21348
spec 110 19186 2104
spec 21367 6 21368
subst 20976 6 8707 19203 20978
subst 19190 8707 6 21370 19187
mp 21366 21369 21371
mp 21339 21365 21372
= 7 19186
imp 21374 89
all 21375
imp 21376 89
= 381 168
imp 21378 89
all 21379
imp 21380 89
imp 186 12345
imp 21381 21382
spec 12350 193 12351
spec 21383 19214 21384
mp 173 21385 2104
= 193 19214
imp 19213 186
spec 110 193 2104
spec 21388 19214 21389
subst 19217 19214 231 19216 19231
subst 19213 231 19214 21391 19233
mp 21387 21390 21392
mp 21377 21386 21393
mp 21335 21373 21394
mp 21322 21331 21395
intro 21396
gen 21397
gen 21398
mp 495 21317 21399
intro 21400
= 10151 572
imp 21402 89
all 21403
imp 21404 89
* 112 64
= 21406 69
spec 21403 64 2104
* 127 6877
= 21409 1
* 480 5
* 17526 17
= 21412 3998
refl 21411
law 21414
subst 21413 480 17 2104 21415
= 1 21412
spec 10136 1 10137
spec 17561 5 21418
subst 21417 21411 21406 21419 21415
subst 21410 21411 69 21416 21420
mp 21407 21408 21421
intro 21422
mp 21405 2104 21423
intro 21424
gen 21425
mp 483 2104 21426
intro 21427
dne 21428
intro 21429
gen 21430
gen 21431
gen 21432
mp 492 21401 21433
intro 21434
+ 18751 1
= 21436 69
imp 21437 89
all 21438
imp 21439 89
= 231 18751
imp 21441 89
all 21442
imp 21443 89
= 21436 5
imp 21445 89
all 21446
imp 21447 89
imp 21448 235
imp 21444 21449
spec 21074 18751 21075
spec 21450 59 21451
= 51 18751
= 51 1
imp 21454 235
spec 110 51 2104
spec 21455 18751 21456
= 1 18751
refl 18751
law 21459
subst 21458 18751 51 18766 21460
mp 21453 21457 21461
mp 21444 21452 21462
= 21436 148
imp 21464 89
all 21465
imp 21466 89
imp 235 21467
imp 716 21468
= 16294 17526
imp 21470 89
all 21471
imp 21472 89
imp 108 21473
imp 583 21474
all 21475
spec 16309 5 16310
spec 21476 51 21477
spec 21469 1 21478
mp 471 21479 2104
mp 235 21480 2104
mp 21440 21463 21481
intro 21482
intro 21483
gen 21484
gen 21485
mp 479 21435 21486
intro 21487
imp 97 466
spec 175 0 2104
spec 21489 1 21490
mp 97 21491 4929
gen 21492
mp 467 21488 21493
intro 21494
= 51 252
imp 21496 89
all 21497
imp 21498 89
imp 21499 89
imp 250 21500
imp 21501 89
= 51 272
imp 21503 89
all 21504
imp 21505 89
imp 21506 89
imp 270 21507
imp 21508 89
= 51 291
imp 21510 89
all 21511
imp 21512 89
imp 21513 89
imp 289 21514
imp 21515 89
imp 21509 21516
imp 447 21517
all 21518
all 21519
imp 21502 89
imp 21520 21521
imp 21522 89
imp 21523 89
imp 21502 21524
imp 21525 89
imp 21526 89
all 21527
imp 21528 89
spec 460 51 2104
s 18751
= 244 21531
imp 21532 89
all 21533
imp 21534 89
* 1 21531
+ 21536 51
= 51 21537
imp 21538 89
all 21539
imp 21540 89
imp 21541 89
imp 21535 21542
imp 21543 89
* 168 51
s 21545
= 7 21546
imp 21547 89
all 21548
imp 21549 89
* 1 21546
+ 21551 5
= 51 21552
imp 21553 89
all 21554
imp 21555 89
imp 21556 89
imp 21550 21557
imp 21558 89
* 283 51
s 21560
= 282 21561
imp 21562 89
all 21563
imp 21564 89
* 1 21561
+ 21566 280
= 51 21567
imp 21568 89
all 21569
imp 21570 89
imp 21571 89
imp 21565 21572
imp 21573 89
imp 21559 21574
imp 447 21575
all 21576
all 21577
imp 21544 89
imp 21578 21579
imp 21580 89
imp 21581 89
imp 21544 21582
imp 21583 89
spec 21527 51 2104
+ 243 0
= 21586 21531
spec 21533 0 2104
= 21586 1
+ 51 51
= 1 21531
= 21531 1
= 1 21590
= 21590 1
+ 51 0
s 21595
= 21596 193
refl 21596
law 21598
subst 21597 21595 51 6336 21599
addS 51 0
law 21601
subst 21594 21596 243 21600 21602
refl 21590
law 21604
subst 21593 21590 243 21603 21605
= 21531 193
refl 21531
law 21608
subst 21607 18751 51 18766 21609
subst 21592 243 21590 21606 21610
subst 21591 21531 21590 21611 21609
+ 21590 0
add0 21590
law 21614
= 21586 19219
refl 21586
law 21617
subst 21616 243 21590 21606 21618
subst 21589 21613 21590 21615 21619
subst 21589 21590 21531 21612 21620
mp 21587 21588 21621
intro 21622
mp 21535 2104 21623
* 0 21531
+ 21625 51
= 51 21626
spec 21539 0 2104
= 1 21626
= 21626 1
+ 0 51
spec 3 51 2104
= 21626 19214
= 21625 1
* 0 21590
spec 49 21590 2104
= 21625 48
refl 21625
law 21638
subst 21637 21531 21590 21611 21639
subst 21634 21635 0 21636 21640
refl 21626
law 21642
subst 21633 21625 0 21641 21643
subst 21630 21631 51 21632 21644
subst 21629 21626 51 21645 21643
mp 21627 21628 21646
intro 21647
mp 21541 21624 21648
intro 21649
mp 21544 2104 21650
mp 21578 2104 14806
mp 21544 21652 21650
intro 21653
mp 21581 21651 21654
intro 21655
mp 21584 21585 21656
intro 21657
mp 21529 21530 21658
intro 21659
mp 462 21495 21660
intro 21661
intro 4643
mp 239 2104 21663
spec 12350 1 12351
spec 18249 5 21665
mp 186 21666 2104
mp 204 21667 2104
mp 6493 14792 21668
intro 21669
dne 21670
intro 21671
mp 437 21664 21672
intro 21673
intro 21674
gen 21675
gen 21676
mp 443 21662 21677
intro 21678
spec 3951 1 3952
mp 235 21680 2104
mp 3942 21681 4966
intro 21682
mp 192 4978 21683
intro 21684
gen 21685
mp 237 21679 21686
intro 21687
imp 117 89
= 221 220
* 112 193
= 220 21691
imp 21692 5628
imp 1770 21693
= 21691 221
= 112 5
imp 21695 21696
imp 16234 21697
all 21698
spec 226 5 2104
spec 21699 17 21700
spec 21694 1 21701
imp 21101 587
spec 206 17 2104
spec 21703 5 21704
mp 21689 21705 2104
mp 598 21702 21706
* 112 6
= 1 21708
refl 220
law 21710
subst 21709 220 221 2104 21711
mp 21690 21707 21712
subst 6056 5 17 21713 6314
mp 37 2104 21714
intro 21715
= 21691 220
imp 21717 5626
imp 132 21718
* 127 193
= 21720 221
= 127 5
imp 21721 21722
imp 14551 21723
all 21724
spec 226 17 2104
spec 21725 5 21726
spec 21719 1 21727
mp 117 21728 2104
mp 222 21729 2104
mp 37 2104 21730
intro 21731
mp 21689 21716 21732
intro 21733
dne 21734
intro 21735
gen 21736
gen 21737
gen 21738
mp 230 21688 21739
intro 21740
= 20411 0
= 127 128
= 1 2258
refl 2256
law 21745
subst 21744 2256 112 2262 21746
subst 21743 0 1 4966 21747
subst 6869 113 17 2104 21748
intro 21749
= 20972 0
= 10404 0
imp 21752 191
spec 218 64 2104
spec 21753 1 21754
+ 6877 5
= 21756 1
= 1 21110
mulS 1 5
law 21759
refl 20411
law 21761
subst 21758 20411 20972 21760 21762
subst 21757 20411 0 2104 21763
mp 21751 21755 21764
mp 191 21750 21765
intro 21766
+ 21708 20411
+ 21708 0
= 21768 21769
+ 1 21110
= 21771 19219
= 21110 0
imp 21772 21773
+ 1 21115
= 21775 13
= 21115 5
imp 21776 21777
all 21778
spec 46 20411 2104
spec 21779 0 21780
spec 21774 21708 21781
* 127 168
+ 21783 21110
= 21784 1
* 113 6
* 4739 168
= 21787 1
* 17 6
* 112 168
= 21790 1
+ 21783 0
= 1 21792
add0 21708
law 21794
refl 21769
law 21796
subst 21793 21769 21708 21795 21797
= 1 21783
refl 21708
law 21800
subst 21799 21708 21789 2104 21801
subst 21791 21708 21769 21798 21802
* 1 168
= 21787 21804
refl 21786
law 21806
subst 21805 113 17 2104 21807
subst 21788 21789 21769 21803 21808
+ 9638 112
+ 64 21810
+ 1 21811
= 1 21787
* 2320 8707
* 2284 19170
= 21815 1
+ 1 64
+ 21817 21810
+ 19445 1
+ 5 10404
= 21819 21820
spec 22 64 16696
spec 21821 21810 21822
* 1 8707
* 112 8707
+ 21824 21825
* 5 19170
* 127 19170
+ 21827 21828
= 21829 1
+ 21817 21825
+ 19445 21828
= 21832 21819
= 21828 1
+ 112 9638
spec 2250 9638 2251
+ 17515 148
* 127 51
+ 21838 146
= 21839 1
+ 112 148
+ 127 146
= 21842 128
refl 21841
law 21844
subst 21843 148 9638 18017 21845
= 21839 19755
spec 53 112 2104
refl 21837
law 21849
subst 21847 17515 112 21848 21850
subst 21840 21841 21835 21846 21851
* 127 231
+ 21838 10151
= 21853 21854
spec 19523 51 19524
spec 21855 5 21856
subst 21834 21837 21835 21852 21857
subst 21834 21835 21810 21836 21858
refl 21831
law 21860
subst 21833 21825 21810 21859 21861
+ 1 21828
= 21829 21863
= 21827 1
+ 52 64
+ 6788 6877
+ 1 6877
= 21867 21868
refl 21866
law 21870
subst 21869 52 1 6791 21871
spec 16809 5 16810
subst 21865 21866 21817 21872 21873
refl 21826
law 21875
subst 21864 21824 21817 21874 21876
subst 21830 21831 21818 21862 21877
* 2284 1
+ 59 10151
= 21879 21880
spec 79 112 16820
spec 21881 8707 21882
subst 21816 21826 21818 21878 21883
subst 21816 21818 21812 21823 21884
* 2320 6
* 2284 168
= 21887 21879
refl 21886
law 21889
subst 21888 6 8707 19203 21890
spec 2250 1 2251
subst 21805 113 2320 21892 21807
subst 21788 21886 21814 21891 21893
subst 21788 21814 21812 21885 21894
subst 21813 21786 21812 21895 21807
+ 21810 21817
+ 9684 127
+ 21898 19445
= 21899 1
+ 64 112
+ 1 21901
+ 9638 21902
+ 6877 127
+ 5 21904
+ 9684 21905
= 21906 1
+ 9638 21901
+ 1 21908
+ 9684 21904
+ 5 21910
= 21911 8
+ 9684 10404
+ 6877 18629
= 21913 21914
spec 19647 64 19648
spec 21915 112 21916
refl 21909
law 21918
subst 21912 21908 21811 21917 21919
spec 19647 1 19648
spec 18631 21901 21921
subst 21907 21909 21812 21920 21922
+ 112 21817
+ 9638 21924
+ 127 19445
+ 9684 21926
= 21927 18629
= 21926 1
+ 112 64
+ 1 21930
+ 127 6877
+ 5 21932
= 21933 8
spec 2250 64 2251
refl 21931
law 21936
subst 21934 21930 21901 21935 21937
spec 17139 64 17140
subst 21929 21931 21902 21938 21939
refl 21925
law 21941
subst 21928 21924 21902 21940 21942
+ 21898 1
+ 9684 128
= 21944 21945
+ 9640 5
+ 21947 1
= 21948 19643
all 21949
spec 23 9638 2104
spec 21950 112 21951
spec 21946 21817 21952
subst 21900 21925 21903 21943 21953
subst 21900 21903 21812 21923 21954
+ 21810 20411
+ 21898 21110
= 21957 21944
= 21110 1
= 21110 59
subst 21960 6 8707 19203 21762
subst 21959 21824 21817 21874 21961
refl 21956
law 21963
subst 21958 20411 21817 21962 21964
= 21784 21771
= 21783 1
= 21783 10151
subst 21968 6 8707 19203 21801
subst 21967 21825 21810 21859 21969
refl 21768
law 21971
subst 21966 21708 21810 21970 21972
subst 21785 21956 21897 21965 21973
subst 21785 21897 21812 21955 21974
subst 21785 21812 21786 21896 21975
subst 21785 21786 21769 21809 21976
mp 21770 21782 21977
mp 21742 21767 21978
mp 5626 2104 21979
intro 21980
gen 21981
mp 116 2104 21982
intro 21983
dne 21984
intro 21985
intro 21986
gen 21987
gen 21988
gen 21989
mp 227 21741 21990
intro 21991
+ 5 193
= 21993 0
= 193 0
imp 21994 21995
imp 217 21996
all 21997
= 19219 0
imp 21999 238
ind 217
mp 22000 22001 21663
= 9 0
nz 8
law 22004
s 18
= 22006 1
+ 17 6
= 1 22008
addS 5 1
law 22010
refl 21993
law 22012
subst 22009 21993 9 22011 22013
subst 22007 21993 0 2104 22014
mp 22003 22005 22015
intro 22016
dne 22017
intro 22018
intro 22019
gen 22020
mp 21998 22002 22021
gen 22022
mp 219 21992 22023
intro 22024
spec 13728 1 13729
mp 108 22026 2104
mp 187 22027 2104
mp 186 21666 22028
mp 204 22029 2104
mp 6493 14792 22030
intro 22031
dne 22032
intro 22033
intro 22034
gen 22035
gen 22036
mp 215 22025 22037
intro 22038
spec 1763 1 2104
= 5725 1
= 1 133
refl 135
law 22043
subst 22042 135 17 2104 22044
subst 2485 17 135 22045 3370
= 5725 128
+ 51 2320
+ 112 193
+ 127 6
= 1 22050
= 22050 1
+ 112 231
+ 127 8707
= 22054 1
+ 51 113
+ 51 4739
= 22057 231
refl 22056
law 22059
subst 22058 113 2320 21892 22060
+ 127 231
+ 51 128
= 22062 22063
spec 17130 51 17131
spec 22064 1 22065
subst 22055 22056 22048 22061 22066
= 22050 128
refl 22049
law 22069
subst 22068 193 231 19233 22070
subst 22052 22053 22048 22067 22071
subst 22051 22049 22048 22072 22070
+ 2245 1
+ 16882 5
= 22075 1
+ 16882 1
= 22077 22063
spec 8711 112 8712
spec 22078 1 22079
subst 22076 22056 22048 22061 22080
= 5725 13
refl 381
law 22083
subst 22082 380 2245 2280 22084
subst 22041 22074 22048 22081 22085
subst 22041 22048 22049 22073 22086
subst 22047 193 5 19965 22087
subst 22041 135 17 22046 22088
mp 1728 22040 22089
intro 22090
mp 1765 2104 22091
intro 22092
gen 22093
mp 196 4979 22094
intro 22095
dne 22096
mp 1731 2104 22097
intro 22098
= 112 113
= 1 2256
refl 6528
law 22102
subst 22101 6528 17 19593 22103
subst 22100 0 1 4966 22104
subst 3452 25 5 2104 22105
mp 37 2104 22106
intro 22107
dne 22108
mp 1731 2104 22109
intro 22110
mp 192 22099 22111
intro 22112
dne 22113
mp 1731 2104 22114
intro 22115
gen 22116
mp 107 2104 22117
intro 22118
dne 22119
intro 22120
intro 22121
gen 22122
gen 22123
mp 211 22039 22124
intro 22125
imp 1314 5531
all 22127
imp 206 22128
all 22129
imp 97 89
imp 22131 4901
all 22132
ind 206
mp 97 2104 4929
intro 22135
dne 22136
intro 22137
gen 22138
mp 22133 22134 22139
spec 175 1 2104
spec 174 17 22141
spec 21703 1 2104
= 343 6
imp 22144 89
all 22145
imp 22146 89
imp 853 22147
spec 175 17 2104
spec 22148 1 22149
mp 121 22150 2104
subst 5634 193 5 19965 22151
mp 1731 2104 22152
intro 22153
mp 514 22143 22154
mp 506 22142 22155
subst 21097 193 5 19965 22156
mp 4790 2104 22157
intro 22158
gen 22159
mp 196 4979 22160
intro 22161
dne 22162
mp 5531 2104 22163
intro 22164
spec 97 6 2104
subst 5587 0 1 4966 22166
mp 5531 2104 22167
intro 22168
mp 192 22165 22169
intro 22170
dne 22171
intro 22172
gen 22173
intro 22174
gen 22175
mp 22130 22140 22176
mp 207 22126 22177
intro 22178
imp 21995 89
= 6 193
imp 22181 89
all 22182
imp 22183 89
imp 22180 22184
imp 198 22185
all 22186
imp 238 89
= 0 193
imp 22189 89
all 22190
imp 22191 89
imp 22188 22192
ind 198
mp 238 2104 4643
intro 22195
dne 22196
intro 22197
mp 22193 22194 22198
= 193 193
spec 22182 1 2104
refl 193
law 22202
mp 22200 22201 22203
intro 22204
intro 22205
intro 22206
gen 22207
mp 22187 22199 22208
mp 199 22179 22209
intro 22210
spec 110 1 2104
spec 109 5 22212
subst 6056 5 1 2104 6314
mp 4963 22213 22214
mp 204 21667 22215
mp 6493 14792 22216
intro 22217
intro 22218
gen 22219
gen 22220
mp 190 22211 22221
intro 22222
nz 1
law 22224
= 21993 6526
+ 1 6
= 22227 19219
= 6 0
imp 22228 22229
+ 1 168
= 22231 13
= 168 5
imp 22232 22233
all 22234
spec 46 193 2104
spec 22235 0 22236
spec 22230 5 22237
= 22008 1
= 1 6528
refl 6526
law 22241
subst 22240 6526 5 6783 22242
subst 19169 5 6526 22243 2104
+ 17 8707
= 22245 1
+ 17 231
= 22247 19179
spec 16975 51 16976
spec 22248 1 22249
subst 22246 8709 19166 19177 22250
= 22008 25
subst 22252 193 231 19233 22013
subst 22239 18111 19166 22251 22253
subst 22239 19166 7 19208 22254
subst 22239 7 6526 22244 22255
mp 22226 22238 22256
mp 21995 22225 22257
mp 89 2104 22258
intro 22259
gen 22260
mp 179 2104 22261
intro 22262
dne 22263
intro 22264
gen 22265
mp 182 22223 22266
intro 22267
spec 21379 1 2104
= 4719 193
= 1 135
refl 25
law 22272
subst 22271 25 5 2104 22273
subst 6056 5 25 22274 6314
= 4719 1
+ 51 42
s 25
= 1 4720
= 4720 1
+ 42 51
+ 5 112
+ 22282 51
= 22283 1
+ 1 19170
spec 18112 17 18114
+ 1 19188
+ 5 2248
= 22288 8
refl 22287
law 22290
subst 22289 19188 19170 19588 22291
+ 22282 1
= 22293 16973
spec 22 17 16696
spec 22294 51 22295
subst 22284 22287 22285 22292 22296
subst 22284 22285 22277 22286 22297
s 42
= 1 22283
+ 42 0
s 22301
+ 22282 0
s 22303
= 22304 193
add0 42
law 22306
refl 22302
law 22308
subst 22305 22301 42 22307 22309
addS 42 0
law 22311
subst 22284 22302 22299 22310 22312
refl 22281
law 22314
subst 22300 22281 22299 22313 22315
= 4720 193
spec 14560 1 14561
refl 22278
law 22319
subst 22317 25 42 22318 22320
subst 22280 22299 22281 22316 22321
subst 22280 22281 22277 22298 22322
subst 22279 22278 22277 22323 22320
+ 2245 5
= 22325 1
+ 51 135
= 22327 231
refl 19179
law 22329
subst 22328 25 42 22318 22330
= 22074 22056
spec 8711 17 8712
spec 22332 1 22333
subst 22326 19179 22277 22331 22334
= 4719 13
refl 169
law 22337
subst 22336 168 19170 19603 22338
subst 22276 19178 22277 22335 22339
subst 22276 22277 22278 22324 22340
subst 22270 25 5 22275 22341
mp 170 22269 22342
intro 22343
mp 21381 2104 22344
intro 22345
gen 22346
mp 107 2104 22347
intro 22348
dne 22349
intro 22350
gen 22351
gen 22352
mp 176 22268 22353
intro 22354
spec 130 1 2104
+ 113 5
= 22357 18
= 9144 113
= 4739 112
imp 22359 22360
= 14261 8
= 14260 5
imp 22362 22363
all 22364
spec 40 113 2104
spec 22365 17 22366
spec 22361 5 22367
+ 4739 17
= 22369 1
+ 1 22282
+ 133 5
= 1 22372
= 22372 1
+ 17 127
+ 22375 5
= 22376 1
+ 5 2320
spec 32 112 16991
+ 17 4739
= 22380 25
refl 16973
law 22382
subst 22381 113 2320 21892 22383
+ 22375 1
+ 17 128
= 22385 22386
spec 16655 112 16656
spec 22387 1 22388
subst 22377 16973 22378 22384 22389
subst 22377 22378 22371 22379 22390
= 22372 13
spec 2250 5 2251
refl 159
law 22394
subst 22392 135 22282 22393 22395
subst 22374 22293 22371 22391 22396
subst 22373 159 22371 22397 22395
+ 2320 5
+ 2284 17
= 22400 1
+ 1 135
+ 5 133
= 22403 8
refl 22402
law 22405
subst 22404 135 22282 22393 22406
= 2285 17138
spec 22 112 16696
spec 22408 5 22409
subst 22401 22402 22371 22407 22410
= 22369 42
refl 22357
law 22413
subst 22412 113 2320 21892 22414
subst 22370 22399 22371 22411 22415
subst 22370 22371 159 22398 22416
subst 22370 159 18 2104 22417
mp 22358 22368 22418
mp 114 22356 22419
intro 22420
mp 132 2104 22421
intro 22422
gen 22423
mp 162 2104 22424
intro 22425
dne 22426
intro 22427
gen 22428
gen 22429
gen 22430
mp 167 22355 22431
intro 22432
+ 10140 1
= 22434 146
imp 22435 89
all 22436
imp 22437 89
+ 10142 1
= 22439 10140
imp 22440 89
all 22441
imp 22442 89
+ 9638 10151
+ 10140 22444
= 22445 146
spec 22441 22444 2104
+ 9684 64
+ 10142 22448
= 22449 6911
= 1 16553
refl 698
law 22452
subst 22451 698 127 2104 22453
subst 3987 127 698 22454 3989
* 16553 5
+ 9684 22456
+ 10142 22457
* 16553 1
= 22458 22459
= 1 4739
refl 113
law 22462
subst 22461 113 17 2104 22463
subst 2485 17 113 22464 3370
= 22458 1
+ 9638 9640
+ 10180 22467
+ 64 22468
* 698 113
* 16553 4739
= 1 22471
= 22471 1
+ 5 241
* 22474 2320
+ 17 382
* 22476 2284
= 22477 1
+ 64 9638
+ 10180 9640
+ 22479 22480
+ 6877 9684
+ 7547 9657
+ 22482 22483
= 22484 1
+ 9638 22480
+ 64 22486
+ 9684 22483
+ 6877 22488
= 22489 10404
+ 9684 16627
+ 7547 18629
= 22491 22492
spec 19647 10180 19648
spec 22493 9640 22494
refl 22487
law 22496
subst 22490 22486 22468 22495 22497
+ 22482 1
= 22499 21914
spec 11313 9638 11314
spec 22500 22480 22501
subst 22485 22487 22469 22498 22502
* 5 2320
* 241 2320
+ 22504 22505
* 17 2284
* 382 2284
+ 22507 22508
= 22509 1
+ 22479 22505
+ 22482 22508
= 22512 22499
= 22508 1
+ 10188 10140
+ 7555 10142
= 22516 1
+ 10180 10140
+ 7547 10142
= 22519 16627
refl 22518
law 22521
subst 22520 10140 9640 10145 22522
+ 1 10142
= 22516 22524
refl 22515
law 22526
subst 22525 10188 10180 10193 22527
subst 22517 22518 22480 22523 22528
* 382 8
+ 7555 6861
= 22530 22531
spec 10268 1 10269
spec 22532 112 22533
subst 22514 22515 22480 22529 22534
refl 22511
law 22536
subst 22513 22505 22480 22535 22537
+ 1 22508
= 22509 22539
= 22507 1
+ 59 9638
+ 69 9684
= 22543 19467
refl 22542
law 22545
subst 22544 59 64 4001 22546
spec 72 112 10834
subst 22541 22542 22479 22547 22548
refl 22506
law 22550
subst 22540 22504 22479 22549 22551
subst 22510 22511 22481 22538 22552
* 22476 1
+ 70 6861
= 22554 22555
spec 10448 241 10449
spec 22556 2320 22557
subst 22478 22506 22481 22553 22558
subst 22478 22481 22469 22503 22559
* 22474 113
* 22476 4739
= 22562 22554
refl 22561
law 22564
subst 22563 113 2320 21892 22565
* 1 4739
= 22471 22567
spec 8812 5 8813
refl 22470
law 22570
subst 22568 698 22474 22569 22571
subst 22473 22561 22475 22566 22572
subst 22473 22475 22469 22560 22573
subst 22472 22470 22469 22574 22571
+ 10180 9638
+ 64 22576
+ 9640 22577
+ 7547 9684
+ 6877 22579
+ 9657 22580
= 22581 1
+ 9640 22576
+ 64 22583
+ 9657 22579
+ 6877 22585
= 22586 10404
= 22585 1
+ 9640 9638
+ 10180 22589
+ 9657 9684
+ 7547 22591
= 22592 16627
+ 9657 1
+ 1 9657
= 22594 22595
spec 15 9640 2104
spec 22596 9638 22597
refl 22590
law 22599
subst 22593 22589 22467 22598 22600
+ 9657 16627
+ 7547 22594
= 22602 22603
+ 9678 8
+ 9678 1
+ 5 22606
= 22605 22607
all 22608
spec 34 9640 2104
spec 22609 10180 22610
spec 22604 9638 22611
subst 22588 22590 22468 22601 22612
refl 22584
law 22614
subst 22587 22583 22468 22613 22615
+ 9657 10404
+ 6877 22594
= 22617 22618
spec 22609 64 22610
spec 22619 22576 22620
subst 22582 22584 22469 22616 22621
* 698 1
+ 9638 22623
+ 9640 22624
+ 9657 22457
= 22626 22594
= 22457 1
+ 64 10180
+ 9638 22629
+ 6877 7547
+ 9684 22631
= 22632 1
+ 9638 10180
+ 64 22634
+ 9684 7547
+ 6877 22636
= 22637 10404
spec 19468 10180 19469
refl 22635
law 22640
subst 22638 22634 22576 22639 22641
spec 21915 10180 21916
subst 22633 22635 22577 22642 22643
= 22457 18629
= 22456 1
* 22474 1
* 22476 5
= 22648 1
+ 59 10188
+ 69 7555
= 22651 1
+ 64 10188
+ 6877 7555
= 22654 10404
refl 22653
law 22656
subst 22655 10188 10180 10193 22657
= 22651 10848
refl 22650
law 22660
subst 22659 59 64 4001 22661
subst 22652 22653 22629 22658 22662
spec 22556 1 22557
subst 22649 22650 22629 22663 22664
= 22456 64
refl 22623
law 22667
subst 22666 698 22474 22569 22668
subst 22646 22647 22629 22665 22669
refl 22624
law 22671
subst 22645 22623 22629 22670 22672
subst 22628 22630 22577 22644 22673
refl 22625
law 22675
subst 22627 22624 22577 22674 22676
+ 1 22457
= 22458 22678
+ 10140 22624
refl 22680
law 22681
subst 22679 10140 9640 10145 22682
subst 22466 22625 22578 22677 22683
subst 22466 22578 22469 22622 22684
subst 22466 22469 22470 22575 22685
subst 22460 113 17 22465 22686
subst 22450 698 127 22455 22687
mp 22446 22447 22688
intro 22689
mp 22443 2104 22690
intro 22691
gen 22692
mp 116 2104 22693
intro 22694
dne 22695
mp 22438 2104 22696
intro 22697
gen 22698
mp 131 2104 22699
intro 22700
dne 22701
intro 22702
intro 22703
gen 22704
gen 22705
gen 22706
gen 22707
mp 158 22433 22708
intro 22709
+ 1033 1
= 22711 133
imp 22712 89
all 22713
imp 22714 89
+ 3671 1
= 22716 1033
imp 22717 89
all 22718
imp 22719 89
+ 1033 8
= 22721 133
spec 22718 8 2104
+ 3671 18
= 22724 2320
+ 16553 1
= 22724 22726
= 22724 1
+ 112 241
+ 5 22729
+ 1 22730
+ 698 113
+ 16553 4739
= 1 22733
= 22733 1
+ 22474 2320
+ 22476 2284
= 22737 1
+ 1 22729
+ 5 22739
spec 32 22729 16991
+ 241 2320
+ 5 22742
+ 382 2284
+ 17 22744
= 22745 25
= 22744 1
+ 1 1033
+ 5 3671
= 22749 8
spec 8812 112 8813
refl 22748
law 22752
subst 22750 1033 22729 22751 22753
+ 382 8
+ 5 1104
= 22755 22756
spec 8673 1 8674
spec 22757 112 22758
subst 22747 22748 22739 22754 22759
refl 22743
law 22761
subst 22746 22742 22739 22760 22762
+ 22476 1
+ 17 1104
= 22764 22765
spec 16655 241 16656
spec 22766 2320 22767
subst 22738 22743 22740 22763 22768
subst 22738 22740 22731 22741 22769
+ 22474 113
+ 22476 4739
= 22772 22764
refl 22771
law 22774
subst 22773 113 2320 21892 22775
+ 1 4739
= 22733 22777
refl 22732
law 22779
subst 22778 698 22474 22569 22780
subst 22735 22771 22736 22776 22781
subst 22735 22736 22731 22770 22782
subst 22734 22732 22731 22783 22780
+ 22729 13
+ 127 382
+ 22786 16705
= 22787 1
+ 1 22474
+ 112 22789
+ 5 22476
+ 127 22791
= 22792 1
+ 112 22474
+ 1 22794
+ 127 22476
+ 5 22796
= 22797 8
+ 127 25
= 22799 22386
spec 17130 5 17131
spec 22800 241 22801
refl 22795
law 22803
subst 22798 22794 22730 22802 22804
spec 17139 22474 17140
subst 22793 22795 22731 22805 22806
+ 241 13
+ 112 22808
+ 382 16705
+ 127 22810
= 22811 128
= 22810 1
+ 1 698
+ 5 16553
= 22815 8
refl 22814
law 22817
subst 22816 698 22474 22569 22818
spec 22757 5 22758
subst 22813 22814 22789 22819 22820
refl 22809
law 22822
subst 22812 22808 22789 22821 22823
+ 22786 1
+ 127 1104
= 22825 22826
+ 698 1
= 22828 17127
all 22829
spec 23 112 2104
spec 22830 241 22831
spec 22827 13 22832
subst 22788 22809 22790 22824 22833
subst 22788 22790 22731 22807 22834
+ 22729 8
+ 22786 18
= 22837 22825
refl 22836
law 22839
subst 22838 8 13 16933 22840
+ 1 18
= 22724 22842
refl 22721
law 22844
subst 22843 1033 22729 22751 22845
subst 22728 22836 22785 22841 22846
subst 22728 22785 22731 22835 22847
subst 22728 22731 22732 22784 22848
subst 22727 113 17 22465 22849
subst 22725 698 127 22455 22850
mp 22722 22723 22851
intro 22852
mp 22720 2104 22853
intro 22854
gen 22855
mp 116 2104 22856
intro 22857
dne 22858
mp 22715 2104 22859
intro 22860
gen 22861
mp 131 2104 22862
intro 22863
dne 22864
intro 22865
intro 22866
gen 22867
gen 22868
gen 22869
gen 22870
mp 145 22710 22871
intro 22872
= 9145 17
spec 21294 8 2104
+ 241 18
= 22876 1
= 22876 13
= 1 14260
subst 22879 4739 112 2104 14385
subst 5259 112 4739 22880 5261
+ 1 2284
+ 14260 5
= 1 22883
= 22883 1
+ 2294 5
= 22886 1
+ 5 2249
spec 32 127 16991
+ 17 698
= 22890 25
spec 11293 1 11294
refl 17138
law 22893
subst 22891 128 2249 22892 22894
+ 17 2328
= 2299 22896
spec 16655 127 16656
spec 22897 1 22898
subst 22887 17138 22888 22895 22899
subst 22887 22888 22882 22889 22900
= 22883 13
spec 11293 5 11294
refl 9144
law 22904
subst 22902 4739 2284 22903 22905
subst 22885 2285 22882 22901 22906
subst 22884 9144 22882 22907 22905
+ 127 13
+ 241 16705
= 22910 1
+ 5 14260
= 22912 8
refl 22777
law 22914
subst 22913 4739 2284 22903 22915
all 22757
spec 34 127 2104
spec 22917 1 22918
spec 17129 5 22919
subst 22911 22777 22882 22916 22920
= 22876 2328
refl 9145
law 22923
subst 22922 8 13 16933 22924
subst 22877 22909 22882 22921 22925
subst 22877 22882 9144 22908 22926
subst 22878 4739 112 22881 22927
subst 22877 113 17 22465 22928
mp 22874 22875 22929
intro 22930
mp 21296 2104 22931
intro 22932
gen 22933
mp 116 2104 22934
intro 22935
dne 22936
mp 16234 2104 22937
intro 22938
gen 22939
mp 116 2104 22940
intro 22941
dne 22942
intro 22943
intro 22944
gen 22945
gen 22946
gen 22947
mp 126 22873 22948
intro 22949
= 6526 1
spec 106 0 2104
= 6528 1
subst 22953 5 1 2104 6783
mp 22951 22952 22954
intro 22955
intro 22956
gen 22957
gen 22958
mp 111 22950 22959
intro 22960
= 19214 193
spec 100 51 2104
= 1 6
subst 22964 193 231 19233 22203
subst 19218 231 193 22965 19216
mp 22962 22963 22966
intro 22967
gen 22968
mp 103 22961 22969
intro 22970
spec 95 1 2104
spec 3 1 2104
mp 3 22972 22973
intro 22974
gen 22975
mp 98 22971 22976
intro 22977
= 19219 1
spec 90 0 2104
mp 22979 22980 19223
intro 22981
gen 22982
mp 93 22978 22983
intro 22984
* 69 193
* 17 221
= 22986 22987
imp 84 22988
all 22989
* 5 3996
= 411 22991
ind 84
* 5 0
* 17 0
= 22995 70
= 1 22994
mul0 1
law 22998
refl 3996
law 23000
subst 22997 3996 0 22999 23001
refl 22994
law 23003
subst 22996 0 3996 23002 23004
= 1 22995
mul0 5
law 23007
subst 23006 22994 0 23008 23004
subst 3942 22994 22991 23005 23009
mul0 59
law 23011
subst 3992 0 22991 23010 23012
mp 22992 22993 23013
* 572 6
= 23015 1
+ 82 69
* 572 5
+ 23018 572
= 23019 1
+ 83 69
+ 19888 572
= 23022 1
+ 59 5
* 17 23024
+ 69 17
* 112 23026
= 23027 480
= 1 21789
mulS 5 1
law 23030
refl 221
law 23032
subst 23029 221 23024 23031 23033
refl 23025
law 23035
subst 23028 23024 221 23034 23036
= 1 23027
+ 69 1
* 112 23039
+ 19888 480
= 23040 23041
spec 17529 59 17530
spec 23042 5 23043
subst 23038 23025 23021 23044 23036
subst 23023 23025 22987 23037 23045
= 23019 18975
refl 23017
law 23048
subst 23047 82 83 2104 23049
subst 23020 23021 22987 23046 23050
mulS 69 1
law 23052
subst 23016 23017 22987 23051 23053
intro 23054
gen 23055
mp 22990 23014 23056
gen 23057
gen 23058
mp 87 22985 23059
intro 23060
* 7794 5
= 23062 1
* 1 18
* 5 7794
= 23065 1
+ 3998 64
+ 9638 6877
= 23068 1
+ 70 64
+ 148 6877
+ 148 1
= 23071 23072
spec 66 1 2104
spec 65 5 23074
refl 23070
law 23076
subst 23073 64 59 23075 23077
= 23068 21868
spec 65 17 23074
refl 23067
law 23081
subst 23079 3998 70 23080 23082
subst 23069 23070 77 23078 23083
* 5 113
+ 9638 59
= 23085 23086
spec 73 17 16795
spec 23087 5 23088
subst 23066 23067 77 23084 23089
* 7794 1
* 1 7794
= 23091 23092
spec 66 18 2104
spec 23093 1 23094
subst 23063 23064 77 23090 23095
gen 23096
gen 23097
gen 23098
mp 81 23061 23099
intro 23100
* 17 21993
+ 69 220
= 23102 23103
imp 72 23104
all 23105
* 5 19219
+ 59 22994
= 23107 23108
ind 72
* 17 6526
= 23111 1
= 69 1
+ 59 0
+ 69 0
= 23115 23039
refl 23114
law 23117
subst 23116 0 22994 23009 23118
= 1 23115
add0 59
law 23121
subst 23120 23114 59 23122 23118
subst 23113 23114 23108 23119 23123
= 23111 70
refl 23107
law 23126
subst 23125 19219 1 19223 23127
subst 23112 59 23108 23124 23128
mp 23109 23110 23129
* 112 22008
= 23131 1
* 17 9
* 112 22006
= 23134 1
+ 68 17
* 112 18
+ 23137 112
= 23138 1
+ 71 17
+ 572 148
+ 23141 112
= 23142 1
+ 70 17
+ 69 23144
+ 148 112
+ 572 23146
+ 572 1
= 23147 23148
mulS 17 1
law 23150
subst 21709 220 23144 23151 21711
refl 23145
law 23153
subst 23149 23144 220 23152 23154
+ 23141 1
+ 572 23072
= 23156 23157
+ 11487 5
+ 23159 1
+ 11487 8
= 23160 23161
all 23162
spec 23 69 2104
spec 23163 70 23164
spec 23158 17 23165
subst 23143 23145 23103 23155 23166
= 23138 2320
refl 23136
law 23169
subst 23168 68 71 2104 23170
subst 23139 23140 23103 23167 23171
mulS 17 8
law 23173
subst 23135 23136 23103 23172 23174
= 23131 480
refl 23102
law 23177
subst 23176 21993 9 22011 23178
subst 23132 23133 23103 23175 23179
intro 23180
gen 23181
mp 23106 23130 23182
gen 23183
gen 23184
mp 75 23101 23185
intro 23186
= 221 20738
imp 65 23188
all 23189
= 3996 48
ind 65
= 22994 1
* 0 5
= 1 23194
spec 49 1 2104
refl 48
law 23197
subst 23195 48 0 23196 23198
subst 23193 0 48 23199 22999
mp 23191 23192 23200
= 21789 1
= 23026 1
+ 64 5
= 1 13738
spec 62 1 2104
spec 61 5 23206
refl 20738
law 23208
subst 23205 20738 23204 23207 23209
= 23026 42
refl 23024
law 23212
subst 23211 59 64 2104 23213
subst 23203 23204 20738 23210 23214
subst 23202 23024 20738 23215 23031
intro 23216
gen 23217
mp 23190 23201 23218
gen 23219
mp 67 23187 23220
intro 23221
* 6 193
+ 221 193
= 23223 23224
imp 61 23225
all 23226
+ 3996 0
= 20861 23228
ind 61
= 20865 1
+ 22994 0
= 1 23232
add0 3996
law 23234
refl 23228
law 23236
subst 23233 23228 3996 23235 23237
subst 3942 3996 23228 23238 23002
subst 23231 0 23228 23239 20869
mp 23229 23230 23240
* 168 6
= 23242 1
+ 280 168
= 23244 1
+ 60 6
+ 69 5
+ 23247 168
= 23248 1
+ 60 5
s 23250
+ 23247 17
s 23252
= 23253 1
+ 23024 1
s 23255
+ 23026 5
s 23257
= 23258 1
+ 23024 193
+ 23026 6
= 23261 22227
refl 23260
law 23263
subst 23262 23024 221 23034 23264
= 1 23261
addS 23024 1
law 23267
subst 23266 23260 23256 23268 23264
subst 23259 23260 23224 23265 23269
= 23253 193
+ 23247 1
+ 23039 5
= 23272 23273
+ 668 1
+ 23148 5
= 23275 23276
all 23277
spec 29 59 2104
spec 23278 1 23279
spec 23274 5 23280
refl 23251
law 23282
subst 23271 23250 23255 23281 23283
subst 23254 23256 23224 23270 23284
addS 60 5
law 23286
subst 23249 23251 23224 23285 23287
= 23244 22231
subst 23289 58 60 2104 20985
subst 23245 23246 23224 23288 23290
mulS 6 1
law 23292
subst 23243 20983 23224 23291 23293
intro 23294
gen 23295
mp 23227 23241 23296
gen 23297
mp 63 23222 23298
intro 23299
* 51 193
= 23301 193
imp 56 23302
all 23303
* 51 0
= 23305 0
ind 56
mul0 51
law 23308
mp 23306 23307 23309
* 51 6
= 23311 1
+ 55 51
+ 245 51
= 23314 1
+ 55 0
s 23316
+ 245 0
s 23318
= 23319 1
s 55
= 246 193
refl 23321
law 23323
subst 23322 55 1 2104 23324
= 23319 193
add0 55
law 23327
refl 23317
law 23329
subst 23326 23316 55 23328 23330
subst 23320 23321 193 23325 23331
addS 55 0
law 23333
subst 23315 23317 193 23332 23334
mulS 51 1
law 23336
subst 23312 23313 193 23335 23337
intro 23338
gen 23339
mp 23304 23310 23340
mp 57 23300 23341
intro 23342
= 6788 1
+ 3996 1
+ 22994 5
= 23346 1
= 23346 13
refl 23345
law 23349
subst 23348 3996 0 22999 23350
subst 23347 2 1 22973 23351
mulS 1 0
law 23353
subst 23344 23345 1 23352 23354
gen 23355
mp 54 23343 23356
intro 23357
* 0 193
= 23359 0
imp 49 23360
all 23361
* 0 0
= 23363 0
ind 49
mul0 0
law 23366
mp 23364 23365 23367
* 0 6
= 23369 1
+ 48 0
+ 23194 0
= 23372 1
add0 48
law 23374
subst 23373 48 0 2104 23375
mulS 0 1
law 23377
subst 23370 23371 0 23376 23378
intro 23379
gen 23380
mp 23362 23368 23381
mp 50 23358 23382
intro 23383
= 113 25
imp 23385 5626
= 128 8
imp 23387 21722
all 23388
spec 40 17 2104
spec 23389 5 23390
spec 23386 1 23391
= 135 1
= 22282 1
spec 14 5 19215
subst 23394 13 8 23395 2104
subst 23393 42 8 23396 22318
mp 36 23392 23397
intro 23398
gen 23399
gen 23400
gen 23401
mp 47 23384 23402
intro 23403
+ 17 193
= 23405 21993
imp 23406 37
imp 38 23407
all 23408
= 6526 19219
imp 23410 104
ind 38
subst 22953 19219 1 19223 2104
subst 6162 6526 1 23413 22243
intro 23414
mp 23411 23412 23415
= 22278 9
inj 25 8
law 23418
+ 112 6
= 23420 1
subst 23421 21993 9 22011 2104
= 1 23420
addS 17 1
law 23424
refl 23405
law 23426
subst 23423 23405 22278 23425 23427
subst 22280 23405 9 23422 23428
mp 23417 23419 23429
mp 36 2104 23430
intro 23431
intro 23432
gen 23433
mp 23409 23416 23434
gen 23435
gen 23436
mp 41 23404 23437
intro 23438
+ 112 18
= 23440 1
+ 7794 5
= 23442 1
+ 16705 1
+ 17 112
+ 23445 1
= 23446 17390
spec 16655 17 16656
spec 23447 1 23448
= 23442 13
spec 14560 5 14561
refl 19
law 23452
subst 23450 18 16705 23451 23453
subst 23443 23444 31 23449 23454
= 1 23442
+ 7794 1
= 23457 17389
spec 9147 5 9148
spec 23458 1 23459
subst 23456 19 20 23460 23453
subst 23441 19 31 23455 23461
gen 23462
gen 23463
gen 23464
mp 35 23439 23465
intro 23466
+ 17 13
+ 135 17
= 1 23469
spec 9147 1 9148
spec 16654 5 23471
refl 26
law 23473
subst 23470 26 23468 23472 23474
= 23440 113
refl 20
law 23477
subst 23476 8 13 16933 23478
subst 23441 23468 26 23475 23479
subst 23443 20 26 23480 23460
gen 23481
gen 23482
gen 23483
mp 30 23467 23484
intro 23485
+ 18 193
+ 17 21993
= 23487 23488
imp 21 23489
all 23490
+ 8 0
+ 5 19219
= 23492 23493
ind 21
+ 18 0
= 23496 1
= 18 25
= 1 6526
refl 19219
law 23500
subst 23499 19219 1 19223 23501
subst 23498 1 19219 23502 6340
add0 8
law 23504
subst 23497 8 23493 23503 23505
mp 23494 23495 23506
+ 7794 6
= 23508 1
s 19
s 23442
= 23511 1
s 20
s 23440
= 23514 1
+ 17 9
+ 112 22006
= 23517 113
refl 23516
law 23519
subst 23518 9 21993 22014 23520
= 1 23517
addS 17 8
law 23523
subst 23522 23516 23513 23524 23520
subst 23515 23516 23488 23521 23525
= 23511 193
refl 23510
law 23528
subst 23527 19 20 2104 23529
subst 23512 23513 23488 23526 23530
addS 18 1
law 23532
subst 23509 23510 23488 23531 23533
intro 23534
gen 23535
mp 23491 23507 23536
gen 23537
gen 23538
mp 24 23486 23539
intro 23540
= 21993 19161
imp 14 23542
all 23543
= 19219 2
ind 14
= 1 12778
refl 2
law 23548
subst 23547 2 1 22973 23549
subst 22951 1 2 23550 19223
mp 23545 23546 23551
s 13
= 1 19164
spec 11 1 2104
spec 10 5 23555
subst 23554 19161 23553 23556 19235
= 22006 193
refl 9
law 23559
subst 23558 8 13 2104 23560
subst 22007 23553 19161 23557 23561
subst 22239 9 19161 23562 22011
intro 23563
gen 23564
mp 23544 23552 23565
gen 23566
mp 16 23541 23567
intro 23568
+ 6 193
s 21993
= 23570 23571
imp 10 23572
all 23573
+ 193 0
= 23575 19220
ind 10
+ 6 0
= 23578 1
subst 22181 1 19219 23502 22203
add0 193
law 23581
subst 23579 193 19220 23580 23582
mp 23576 23577 23583
+ 168 6
= 23585 1
s 7
s 19167
= 23588 1
s 9
s 22006
= 23591 193
refl 23590
law 23593
subst 23592 9 21993 22014 23594
= 23588 193
refl 23587
law 23597
subst 23596 7 9 2104 23598
subst 23589 23590 23571 23595 23599
addS 6 1
law 23601
subst 23586 23587 23571 23600 23602
intro 23603
gen 23604
mp 23574 23584 23605
gen 23606
mp 12 23569 23607
intro 23608
+ 0 193
= 23610 193
imp 3 23611
all 23612
+ 0 0
= 23614 0
ind 3
mp 23615 23616 6428
+ 0 6
= 23618 1
s 2
s 12778
= 23621 193
refl 23620
law 23623
subst 23622 2 1 2104 23624
addS 0 1
law 23626
subst 23619 23620 193 23625 23627
intro 23628
gen 23629
mp 23613 23617 23630
mp 4 23609 23631"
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
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part10.rest 9 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n1 + n4) = (Nat.succ n0)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n0)) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = (Nat.succ n0)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, ((n1 + n4) = (Nat.succ n0))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ (Nat.succ n0)) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = (Nat.succ n0))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = (Nat.succ n0)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n0))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))))))))) :=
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
