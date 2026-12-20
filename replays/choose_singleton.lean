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
z
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
= 2 4
imp 10 11
+ 5 2
= 13 0
imp 14 7
all 15
imp 16 7
v n3
+ 5 18
v n4
= 19 20
s 5
+ 22 2
* 5 0
s 24
= 23 25
imp 26 7
all 27
imp 28 7
v n2
* 2 25
+ 31 5
= 30 32
imp 33 7
all 34
imp 35 7
imp 36 7
imp 29 37
imp 38 7
s 30
+ 40 2
v n9
= 41 42
imp 43 7
all 44
imp 45 7
* 40 18
s 47
= 3 48
imp 49 7
all 50
imp 51 7
* 2 48
+ 53 0
= 20 54
imp 55 7
all 56
imp 57 7
imp 58 7
imp 52 59
imp 60 7
* 40 0
s 62
+ 63 2
s 40
* 65 18
s 66
= 64 67
imp 68 7
all 69
imp 70 7
* 2 67
+ 72 62
= 20 73
imp 74 7
all 75
imp 76 7
imp 77 7
imp 71 78
imp 79 7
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
imp 92 7
all 93
imp 94 7
* 2 91
+ 96 85
= 30 97
imp 98 7
all 99
imp 100 7
imp 101 7
imp 95 102
imp 103 7
imp 104 7
imp 84 105
imp 106 7
imp 107 7
imp 39 108
imp 109 7
imp 110 7
all 111
imp 112 7
imp 113 7
all 114
imp 115 7
= 41 5
imp 117 7
all 118
imp 119 7
imp 120 81
all 121
all 122
s 20
+ 124 2
* 22 0
s 126
= 125 127
imp 128 7
all 129
imp 130 7
* 2 127
+ 132 20
= 30 133
imp 134 7
all 135
imp 136 7
imp 137 7
imp 131 138
imp 139 7
imp 140 7
imp 123 141
imp 142 7
imp 143 7
imp 39 144
imp 145 7
imp 146 7
all 147
imp 148 7
imp 149 7
all 150
imp 151 7
v n8
= 41 153
imp 154 7
all 155
imp 156 7
imp 157 81
all 158
all 159
s 18
+ 161 2
v n6
s 163
* 164 0
s 165
= 162 166
imp 167 7
all 168
imp 169 7
* 2 166
+ 171 18
= 30 172
imp 173 7
all 174
imp 175 7
imp 176 7
imp 170 177
imp 178 7
imp 179 7
imp 160 180
imp 181 7
imp 182 7
imp 39 183
imp 184 7
imp 185 7
all 186
imp 187 7
imp 188 7
all 189
imp 190 7
* 0 2
* 192 20
= 193 30
imp 194 7
imp 191 195
imp 196 7
imp 197 7
imp 152 198
imp 199 7
imp 200 7
imp 116 201
imp 202 7
imp 203 7
imp 21 204
imp 205 7
imp 206 7
all 207
imp 208 7
imp 209 7
all 210
imp 211 7
imp 212 7
all 213
imp 214 7
imp 215 7
all 216
imp 217 7
imp 17 218
imp 219 7
imp 12 220
imp 221 7
all 222"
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
= 0 0
imp 186 231
+ 127 112
v n5
= 233 234
s 51
+ 236 1
* 51 5
s 238
= 237 239
imp 240 89
all 241
imp 242 89
* 1 239
+ 244 51
= 17 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 243 250
imp 251 89
v n10
= 169 253
imp 254 89
all 255
imp 256 89
* 168 112
s 258
= 7 259
imp 260 89
all 261
imp 262 89
* 1 259
+ 264 5
= 127 265
imp 266 89
all 267
imp 268 89
imp 269 89
imp 263 270
imp 271 89
* 168 5
s 273
+ 274 1
s 168
* 276 112
s 277
= 275 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 273
= 127 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 272 291
imp 257 292
all 293
all 294
s 234
+ 296 1
v n8
s 298
* 299 5
s 300
= 297 301
imp 302 89
all 303
imp 304 89
* 1 301
+ 306 234
= 17 307
imp 308 89
all 309
imp 310 89
imp 311 89
imp 305 312
imp 313 89
imp 314 89
imp 295 315
imp 316 89
imp 317 89
imp 252 318
imp 319 89
imp 320 89
all 321
imp 322 89
imp 323 89
all 324
imp 325 89
v n9
= 169 327
imp 328 89
all 329
imp 330 89
imp 331 292
all 332
all 333
s 127
+ 335 1
v n7
s 337
* 338 5
s 339
= 336 340
imp 341 89
all 342
imp 343 89
* 1 340
+ 345 127
= 17 346
imp 347 89
all 348
imp 349 89
imp 350 89
imp 344 351
imp 352 89
imp 353 89
imp 334 354
imp 355 89
imp 356 89
imp 252 357
imp 358 89
imp 359 89
all 360
imp 361 89
imp 362 89
all 363
imp 364 89
= 169 298
imp 366 89
all 367
imp 368 89
imp 369 292
all 370
all 371
s 112
+ 373 1
v n6
s 375
* 376 5
s 377
= 374 378
imp 379 89
all 380
imp 381 89
* 1 378
+ 383 112
= 17 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 382 389
imp 390 89
imp 391 89
imp 372 392
imp 393 89
imp 394 89
imp 252 395
imp 396 89
imp 397 89
all 398
imp 399 89
imp 400 89
all 401
imp 402 89
* 59 0
= 404 17
imp 405 89
imp 403 406
imp 407 89
imp 408 89
imp 365 409
imp 410 89
imp 411 89
imp 326 412
imp 413 89
imp 414 89
imp 235 415
imp 416 89
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 423 89
all 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 204 429
imp 430 89
imp 232 431
imp 432 89
imp 186 433
all 434
all 435
= 7 17
imp 437 89
all 438
imp 439 89
imp 200 440
all 441
all 442
imp 186 89
imp 444 204
all 445
all 446
= 169 0
imp 448 89
all 449
imp 450 89
imp 451 292
all 452
all 453
imp 252 89
imp 454 455
imp 456 89
imp 457 89
imp 252 458
imp 459 89
imp 460 89
all 461
imp 462 89
imp 463 89
all 464
imp 465 89
+ 51 1
= 467 6
imp 468 89
all 469
imp 470 89
all 471
= 467 17
imp 473 89
all 474
imp 475 89
= 467 5
imp 477 89
all 478
imp 479 89
= 467 69
imp 481 89
all 482
imp 483 89
imp 480 484
imp 476 485
all 486
all 487
* 112 1
= 489 17
imp 490 89
all 491
imp 492 89
= 489 69
imp 494 89
all 495
imp 496 89
imp 493 497
all 498
all 499
all 500
imp 173 108
all 502
all 503
= 25 69
imp 505 89
all 506
imp 507 89
imp 480 508
all 509
all 510
= 8 112
imp 512 89
all 513
imp 514 89
= 59 17
imp 516 89
all 517
imp 518 89
imp 515 519
imp 480 520
all 521
imp 121 89
imp 522 523
imp 524 89
imp 525 89
imp 480 526
imp 527 89
imp 528 89
all 529
imp 530 89
all 531
all 532
= 7 373
imp 534 89
all 535
imp 536 89
* 373 1
+ 538 5
= 539 17
imp 540 89
all 541
imp 542 89
imp 543 89
imp 537 544
imp 545 89
imp 546 89
all 547
imp 548 89
all 549
all 550
* 259 1
+ 552 5
= 553 127
imp 554 89
all 555
imp 556 89
imp 557 89
imp 263 558
imp 559 89
imp 560 272
all 561
all 562
all 563
all 564
imp 272 89
all 566
imp 567 89
all 568
all 569
all 570
imp 480 197
all 572
* 5 5
* 5 574
s 575
= 58 576
imp 577 89
all 578
imp 579 89
imp 480 580
all 581
* 112 17
* 583 59
* 148 70
= 584 585
all 586
all 587
all 588
all 589
= 467 127
imp 591 89
all 592
imp 593 89
= 8 127
imp 595 89
all 596
imp 597 89
= 59 234
imp 599 89
all 600
imp 601 89
imp 598 602
imp 480 603
all 604
= 25 112
imp 606 89
all 607
imp 608 89
* 168 234
s 610
* 611 5
* 373 234
s 613
* 614 1
s 615
= 612 616
imp 617 89
all 618
imp 619 89
imp 620 89
all 621
imp 622 89
imp 440 623
imp 609 624
imp 605 625
imp 594 626
all 627
all 628
all 629
all 630
s 70
* 5 632
+ 633 1
* 17 634
s 635
s 69
* 637 632
= 636 638
all 639
all 640
all 641
= 59 112
imp 643 89
all 644
imp 645 89
imp 204 646
imp 480 647
all 648
= 7 112
imp 650 89
all 651
imp 652 89
* 6 127
s 654
* 655 1
* 373 127
s 657
* 658 17
s 659
= 656 660
imp 661 89
all 662
imp 663 89
imp 653 664
all 665
imp 666 89
all 667
imp 668 89
imp 649 669
imp 476 670
all 671
all 672
s 538
+ 583 5
* 674 675
+ 17 676
* 1 675
+ 678 17
* 679 373
+ 680 5
= 677 681
all 682
all 683
all 684
all 685
= 169 658
imp 687 89
all 688
imp 689 89
* 1 658
+ 691 17
= 234 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 690 697
imp 698 89
* 658 1
= 700 5
imp 701 89
all 702
imp 703 89
+ 234 5
= 705 692
imp 706 89
all 707
imp 708 89
imp 709 89
imp 690 710
imp 711 89
imp 704 712
imp 699 713
all 714
all 715
all 716
all 717
all 718
= 467 112
imp 720 89
all 721
imp 722 89
= 59 127
imp 724 89
all 725
imp 726 89
imp 515 727
imp 480 728
all 729
= 5 692
imp 731 89
all 732
imp 733 89
imp 734 89
imp 690 735
imp 736 89
= 169 234
imp 738 89
all 739
imp 740 89
* 168 375
s 742
= 7 743
imp 744 89
all 745
imp 746 89
* 1 743
+ 748 5
= 337 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 747 754
imp 755 89
= 112 749
imp 757 89
all 758
imp 759 89
imp 760 89
imp 747 761
imp 762 89
imp 756 763
imp 741 764
all 765
all 766
imp 767 89
imp 737 768
imp 769 89
imp 770 89
all 771
imp 772 89
imp 515 773
imp 730 774
imp 723 775
all 776
all 777
all 778
all 779
imp 272 598
all 781
all 782
all 783
all 784
= 336 296
imp 786 89
all 787
imp 788 89
* 335 5
+ 790 112
= 791 234
* 335 1
+ 793 17
= 794 234
imp 795 204
imp 792 796
imp 789 797
all 798
all 799
all 800
all 801
all 802
all 803
= 169 373
imp 805 89
all 806
imp 807 89
+ 538 17
= 809 127
imp 810 89
all 811
imp 812 89
imp 813 89
imp 808 814
imp 815 89
= 539 127
imp 817 89
all 818
imp 819 89
imp 820 89
imp 537 821
imp 822 89
imp 823 104
imp 816 824
all 825
all 826
all 827
all 828
imp 272 560
all 830
all 831
all 832
all 833
= 7 658
imp 835 89
all 836
imp 837 89
+ 691 5
= 234 839
imp 840 89
all 841
imp 842 89
imp 843 89
imp 838 844
imp 845 89
imp 846 104
imp 699 847
all 848
all 849
all 850
all 851
all 852
= 128 5
imp 854 89
all 855
imp 856 89
* 168 127
s 858
= 7 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 5
= 112 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 756 872
imp 741 873
all 874
all 875
imp 876 89
all 877
imp 878 89
imp 857 879
imp 522 880
imp 480 881
all 882
all 883
all 884
all 885
s 790
= 374 887
imp 888 89
all 889
imp 890 89
* 1 887
+ 892 112
= 17 893
imp 894 89
all 895
imp 896 89
imp 897 89
imp 891 898
imp 899 89
= 169 375
imp 901 89
all 902
imp 903 89
* 168 337
s 905
= 7 906
imp 907 89
all 908
imp 909 89
* 1 906
+ 911 5
= 298 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 910 917
imp 918 89
imp 919 272
imp 904 920
all 921
all 922
imp 923 89
imp 900 924
imp 925 89
imp 926 89
all 927
imp 928 89
imp 929 89
all 930
imp 931 89
all 932
all 933
all 934
all 935
* 168 298
s 937
= 7 938
imp 939 89
all 940
imp 941 89
* 1 938
+ 943 5
= 327 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 942 949
imp 950 89
imp 951 756
imp 741 952
all 953
all 954
= 169 112
imp 956 89
all 957
imp 958 89
= 234 865
imp 960 89
all 961
imp 962 89
imp 963 89
imp 863 964
imp 965 89
imp 966 756
imp 959 967
imp 955 968
all 969
all 970
all 971
all 972
all 973
all 974
all 975
imp 904 292
all 977
all 978
imp 900 89
imp 979 980
imp 981 89
imp 982 89
imp 252 983
imp 984 89
imp 985 89
all 986
imp 987 89
imp 988 89
all 989
imp 990 89
= 169 376
imp 992 89
all 993
imp 994 89
imp 995 292
all 996
all 997
* 335 112
s 999
+ 1000 1
s 335
* 1002 5
s 1003
= 1001 1004
imp 1005 89
all 1006
imp 1007 89
* 1 1004
+ 1009 999
= 17 1010
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 1008 1015
imp 1016 89
imp 1017 89
imp 998 1018
imp 1019 89
imp 1020 89
imp 252 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 991 1029
all 1030
all 1031
imp 991 89
all 1033
imp 1034 89
all 1035
+ 234 112
= 1037 375
v n11
= 169 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 292
all 1044
all 1045
s 327
* 1047 5
s 1048
= 297 1049
imp 1050 89
all 1051
imp 1052 89
* 1 1049
+ 1054 234
= 17 1055
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
imp 1053 1060
imp 1061 89
imp 1062 89
imp 1046 1063
imp 1064 89
imp 1065 89
imp 252 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
= 336 301
imp 1075 89
all 1076
imp 1077 89
+ 306 127
= 17 1079
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 1078 1084
imp 1085 89
imp 1086 89
imp 295 1087
imp 1088 89
imp 1089 89
imp 252 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
* 59 127
= 1099 17
+ 338 1
= 1101 375
imp 1102 89
all 1103
imp 1104 89
= 127 0
imp 1105 1106
+ 375 1
= 1108 337
imp 1109 89
all 1110
imp 1111 89
+ 327 112
= 1113 253
v n15
= 169 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 292
all 1120
all 1121
v n13
s 1123
* 1124 5
s 1125
= 297 1126
imp 1127 89
all 1128
imp 1129 89
* 1 1126
+ 1131 234
= 17 1132
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
imp 1130 1137
imp 1138 89
imp 1139 89
imp 1122 1140
imp 1141 89
imp 1142 89
imp 252 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
v n14
= 169 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 292
all 1157
all 1158
v n12
s 1160
* 1161 5
s 1162
= 336 1163
imp 1164 89
all 1165
imp 1166 89
* 1 1163
+ 1168 127
= 17 1169
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
imp 1167 1174
imp 1175 89
imp 1176 89
imp 1159 1177
imp 1178 89
imp 1179 89
imp 252 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
* 59 298
= 1189 17
imp 1190 89
imp 403 1191
imp 1192 89
imp 1193 89
imp 1188 1194
imp 1195 89
imp 1196 89
imp 1151 1197
imp 1198 89
imp 1199 89
imp 1114 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1112 1214
imp 1215 89
imp 1107 1216
imp 1217 89
imp 1100 1218
imp 403 1219
imp 1098 1220
imp 1074 1221
imp 1038 1222
all 1223
all 1224
all 1225
all 1226
all 1227
all 1228
all 1229
= 374 239
imp 1231 89
all 1232
imp 1233 89
+ 244 112
= 17 1235
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
imp 1234 1240
imp 1241 89
imp 1242 89
imp 454 1243
imp 1244 89
imp 1245 89
imp 252 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
= 1 51
imp 1254 1255
all 1256
= 374 1004
imp 1258 89
all 1259
imp 1260 89
+ 1009 112
= 17 1262
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
imp 1261 1267
imp 1268 89
imp 1269 89
imp 998 1270
imp 1271 89
imp 1272 89
imp 252 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
= 169 337
imp 1282 89
all 1283
imp 1284 89
imp 1285 292
all 1286
all 1287
* 296 5
s 1289
= 374 1290
imp 1291 89
all 1292
imp 1293 89
* 1 1290
+ 1295 112
= 17 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1294 1301
imp 1302 89
imp 1303 89
imp 1288 1304
imp 1305 89
imp 1306 89
imp 252 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
* 168 1
= 5 1316
imp 1317 89
imp 1315 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1281 1323
all 1324
all 1325
= 336 1290
imp 1327 89
all 1328
imp 1329 89
+ 1295 127
= 17 1331
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
imp 1330 1336
imp 1337 89
imp 1338 89
imp 1288 1339
imp 1340 89
imp 1341 89
imp 252 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
imp 1315 104
imp 1350 1351
all 1352
all 1353
all 1354
imp 403 1100
imp 1098 1356
imp 1074 1357
imp 1038 1358
imp 1218 1359
all 1360
all 1361
all 1362
all 1363
all 1364
all 1365
all 1366
+ 373 17
= 1368 127
= 297 127
imp 1370 89
all 1371
imp 1372 89
= 5 0
imp 1373 1374
= 128 234
imp 1376 89
all 1377
imp 1378 89
+ 337 112
= 1380 298
= 169 1123
imp 1382 89
all 1383
imp 1384 89
imp 1385 292
all 1386
all 1387
s 1039
* 1389 5
s 1390
= 297 1391
imp 1392 89
all 1393
imp 1394 89
* 1 1391
+ 1396 234
= 17 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1395 1402
imp 1403 89
imp 1404 89
imp 1388 1405
imp 1406 89
imp 1407 89
imp 252 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
= 169 1160
imp 1417 89
all 1418
imp 1419 89
imp 1420 292
all 1421
all 1422
s 253
* 1424 5
s 1425
= 336 1426
imp 1427 89
all 1428
imp 1429 89
* 1 1426
+ 1431 127
= 17 1432
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 1430 1437
imp 1438 89
imp 1439 89
imp 1423 1440
imp 1441 89
imp 1442 89
imp 252 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
* 59 234
= 1452 17
imp 1453 89
imp 403 1454
imp 1455 89
imp 1456 89
imp 1451 1457
imp 1458 89
imp 1459 89
imp 1416 1460
imp 1461 89
imp 1462 89
imp 1381 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1379 1477
imp 1478 89
imp 1375 1479
imp 1480 89
= 297 335
imp 1482 89
all 1483
imp 1484 89
imp 1485 191
= 336 234
imp 1487 89
all 1488
imp 1489 89
+ 338 112
= 1491 298
= 169 1161
imp 1493 89
all 1494
imp 1495 89
imp 1496 292
all 1497
all 1498
s 1424
* 1500 5
s 1501
= 336 1502
imp 1503 89
all 1504
imp 1505 89
* 1 1502
+ 1507 127
= 17 1508
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
imp 1506 1513
imp 1514 89
imp 1515 89
imp 1499 1516
imp 1517 89
imp 1518 89
imp 252 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1100 89
imp 403 1528
imp 1529 89
imp 1530 89
imp 1527 1531
imp 1532 89
imp 1533 89
imp 1416 1534
imp 1535 89
imp 1536 89
imp 1492 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1490 1551
imp 1552 89
imp 1486 1553
imp 1554 89
s 296
+ 1556 1
= 1557 335
imp 1558 89
all 1559
imp 1560 89
imp 1561 216
= 1491 299
= 169 1124
imp 1564 89
all 1565
imp 1566 89
imp 1567 292
all 1568
all 1569
s 1389
* 1571 5
s 1572
= 297 1573
imp 1574 89
all 1575
imp 1576 89
* 1 1573
+ 1578 234
= 17 1579
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 1577 1584
imp 1585 89
imp 1586 89
imp 1570 1587
imp 1588 89
imp 1589 89
imp 252 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
+ 234 127
* 59 1599
= 1600 17
imp 1601 89
imp 403 1602
imp 1603 89
imp 1604 89
imp 1527 1605
imp 1606 89
imp 1607 89
imp 1598 1608
imp 1609 89
imp 1610 89
imp 1563 1611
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
imp 1622 89
all 1623
imp 1624 89
imp 789 1625
imp 1626 89
imp 1562 1627
imp 1628 89
imp 1555 1629
imp 1481 1630
imp 1369 1631
all 1632
all 1633
all 1634
all 1635
all 1636
imp 991 480
all 1638
all 1639
= 374 17
imp 1641 89
all 1642
imp 1643 89
imp 1644 191
imp 1098 1531
imp 1646 89
imp 1647 89
imp 1074 1648
imp 1649 89
imp 1650 89
imp 1038 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 609 1665
imp 1666 89
imp 1645 1667
imp 1668 89
imp 1669 191
imp 1644 1670
all 1671
all 1672
all 1673
= 336 112
imp 1675 89
all 1676
imp 1677 89
imp 1678 1374
= 113 127
imp 1680 89
all 1681
imp 1682 89
+ 375 112
= 1684 337
= 297 1426
imp 1686 89
all 1687
imp 1688 89
+ 1431 234
= 17 1690
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
imp 1689 1695
imp 1696 89
imp 1697 89
imp 1423 1698
imp 1699 89
imp 1700 89
imp 252 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
= 336 1049
imp 1710 89
all 1711
imp 1712 89
+ 1054 127
= 17 1714
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 1713 1719
imp 1720 89
imp 1721 89
imp 1046 1722
imp 1723 89
imp 1724 89
imp 252 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 1457
imp 1734 89
imp 1735 89
imp 1709 1736
imp 1737 89
imp 1738 89
imp 1685 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1683 1753
imp 1754 89
imp 1679 1755
imp 1756 89
imp 1678 191
imp 1733 1531
imp 1759 89
imp 1760 89
imp 1709 1761
imp 1762 89
imp 1763 89
imp 1685 1764
imp 1765 89
imp 1766 89
all 1767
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
imp 1683 1778
imp 1779 89
imp 1758 1780
imp 1781 89
imp 1782 104
imp 1757 1783
all 1784
all 1785
all 1786
all 1787
= 51 0
imp 180 1789
= 233 127
= 297 340
imp 1792 89
all 1793
imp 1794 89
+ 345 234
= 17 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 1795 1801
imp 1802 89
imp 1803 89
imp 334 1804
imp 1805 89
imp 1806 89
imp 252 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
* 59 51
= 1816 17
imp 1817 89
imp 403 1818
imp 1819 89
imp 1820 89
imp 365 1821
imp 1822 89
imp 1823 89
imp 1815 1824
imp 1825 89
imp 1826 89
imp 1791 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 92 1841
imp 1842 89
imp 1790 1843
imp 1844 89
all 1845
= 336 373
imp 1847 89
all 1848
imp 1849 89
imp 1850 191
= 374 127
imp 1852 89
all 1853
imp 1854 89
+ 376 112
= 1856 337
= 169 1389
imp 1858 89
all 1859
imp 1860 89
imp 1861 292
all 1862
all 1863
s 1047
* 1865 5
s 1866
= 336 1867
imp 1868 89
all 1869
imp 1870 89
* 1 1867
+ 1872 127
= 17 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1871 1878
imp 1879 89
imp 1880 89
imp 1864 1881
imp 1882 89
imp 1883 89
imp 252 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 1531
imp 1893 89
imp 1894 89
imp 1709 1895
imp 1896 89
imp 1897 89
imp 1857 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1855 1912
imp 1913 89
imp 1851 1914
imp 1915 89
+ 1002 1
= 1917 373
imp 1918 89
all 1919
imp 1920 89
imp 1921 216
= 374 335
imp 1923 89
all 1924
imp 1925 89
= 1856 338
= 297 1502
imp 1928 89
all 1929
imp 1930 89
+ 1507 234
= 17 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1931 1937
imp 1938 89
imp 1939 89
imp 1499 1940
imp 1941 89
imp 1942 89
imp 252 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1892 1605
imp 1952 89
imp 1953 89
imp 1951 1954
imp 1955 89
imp 1956 89
imp 1927 1957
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
imp 1968 89
all 1969
imp 1970 89
imp 1926 1971
imp 1972 89
imp 1922 1973
imp 1974 89
imp 1916 1975
imp 1757 1976
all 1977
all 1978
all 1979
all 1980
= 7 0
imp 1982 89
all 1983
imp 1984 89
imp 1985 1789
+ 0 112
= 1987 127
= 336 239
imp 1989 89
all 1990
imp 1991 89
+ 244 127
= 17 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1992 1998
imp 1999 89
imp 2000 89
imp 454 2001
imp 2002 89
imp 2003 89
imp 252 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 1821
imp 2013 89
imp 2014 89
imp 1815 2015
imp 2016 89
imp 2017 89
imp 1988 2018
imp 2019 89
imp 2020 89
all 2021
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
imp 97 2032
imp 2033 89
imp 1986 2034
imp 2035 89
all 2036
= 7 51
imp 2038 89
all 2039
imp 2040 89
imp 2041 191
+ 51 112
= 2043 127
= 169 51
imp 2045 89
all 2046
imp 2047 89
imp 2048 292
all 2049
all 2050
* 236 5
s 2052
= 336 2053
imp 2054 89
all 2055
imp 2056 89
* 1 2053
+ 2058 127
= 17 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2057 2064
imp 2065 89
imp 2066 89
imp 2051 2067
imp 2068 89
imp 2069 89
imp 252 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 1531
imp 2079 89
imp 2080 89
imp 1815 2081
imp 2082 89
imp 2083 89
imp 2044 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 480 2098
imp 2099 89
imp 2042 2100
imp 2101 89
s 6
+ 2103 1
= 2104 51
imp 2105 89
all 2106
imp 2107 89
= 193 0
imp 2108 2109
= 2043 335
= 169 1047
imp 2112 89
all 2113
imp 2114 89
imp 2115 292
all 2116
all 2117
s 338
* 2119 5
s 2120
= 297 2121
imp 2122 89
all 2123
imp 2124 89
* 1 2121
+ 2126 234
= 17 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2125 2132
imp 2133 89
imp 2134 89
imp 2118 2135
imp 2136 89
imp 2137 89
imp 252 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
* 59 335
= 2147 17
imp 2148 89
imp 403 2149
imp 2150 89
imp 2151 89
imp 2078 2152
imp 2153 89
imp 2154 89
imp 2146 2155
imp 2156 89
imp 2157 89
imp 2111 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 471 2172
imp 2173 89
imp 2110 2174
imp 2175 89
imp 2102 2176
all 2177
= 467 51
imp 2179 89
all 2180
imp 2181 89
imp 2182 231
= 467 0
imp 2184 89
all 2185
imp 2186 89
= 2043 0
= 297 239
imp 2189 89
all 2190
imp 2191 89
+ 244 234
= 17 2193
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2192 2198
imp 2199 89
imp 2200 89
imp 454 2201
imp 2202 89
imp 2203 89
imp 252 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2078 409
imp 2213 89
imp 2214 89
imp 2212 2215
imp 2216 89
imp 2217 89
imp 2188 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2187 2232
imp 2233 89
imp 2183 2234
imp 2235 89
ind 2102
imp 480 231
imp 216 89
all 2239
imp 2240 89
= 233 0
imp 2212 412
imp 2243 89
imp 2244 89
imp 2242 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2241 2259
imp 2260 89
imp 2238 2261
imp 2262 89
imp 480 2263
hyp
spec 435 0 2265
spec 2264 51 2266
spec 92 51 2265
mp 2182 2267 2268
mp 2236 2237 2269
+ 276 1
= 2271 51
imp 2272 89
all 2273
imp 2274 89
imp 2275 191
= 467 168
imp 2277 89
all 2278
imp 2279 89
= 2043 296
= 169 1424
imp 2282 89
all 2283
imp 2284 89
imp 2285 292
all 2286
all 2287
s 299
* 2289 5
s 2290
= 297 2291
imp 2292 89
all 2293
imp 2294 89
* 1 2291
+ 2296 234
= 17 2297
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 2295 2302
imp 2303 89
imp 2304 89
imp 2288 2305
imp 2306 89
imp 2307 89
imp 252 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 2081
imp 2317 89
imp 2318 89
imp 2281 2319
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
imp 2280 2333
imp 2334 89
imp 2276 2335
imp 2336 89
= 1 6
= 6 1
+ 1 51
spec 15 1 2265
spec 14 51 2341
+ 5 51
= 1 2343
= 2343 1
+ 1 0
s 2346
+ 5 0
s 2348
= 2349 193
add0 1
law 2351
refl 2347
law 2353
subst 2350 2346 1 2352 2354
addS 1 0
law 2356
subst 2345 2347 193 2355 2357
refl 2340
law 2359
subst 2344 2340 193 2358 2360
subst 2339 2340 467 2342 2361
refl 193
law 2363
subst 2338 193 467 2362 2364
imp 451 1789
= 2 17
imp 2367 89
all 2368
imp 2369 89
= 1987 234
imp 326 2015
imp 2372 89
imp 2373 89
imp 2371 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2370 2388
imp 2389 89
imp 2366 2390
imp 2391 89
imp 2048 191
= 2043 234
imp 326 2081
imp 2395 89
imp 2396 89
imp 2394 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 476 2411
imp 2412 89
imp 2393 2413
imp 2414 89
imp 2275 2184
+ 51 127
* 59 2417
= 2418 17
imp 2419 89
imp 403 2420
imp 2421 89
imp 2422 89
imp 2078 2423
imp 2424 89
imp 2425 89
imp 2316 2426
imp 2427 89
imp 2428 89
imp 2281 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2280 2443
imp 2444 89
imp 2416 2445
imp 2446 89
imp 2415 2447
imp 2392 2448
= 374 0
imp 2450 89
all 2451
imp 2452 89
imp 2453 1374
= 2 112
imp 2455 89
all 2456
imp 2457 89
= 1987 375
imp 2012 1457
imp 2460 89
imp 2461 89
imp 1074 2462
imp 2463 89
imp 2464 89
imp 2459 2465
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
imp 2458 2479
imp 2480 89
imp 2454 2481
imp 2482 89
= 374 51
imp 2484 89
all 2485
imp 2486 89
imp 2487 191
= 2043 375
imp 1074 2081
imp 2490 89
imp 2491 89
imp 2489 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 723 2506
imp 2507 89
imp 2488 2508
imp 2509 89
s 373
+ 2511 1
= 2512 51
imp 2513 89
all 2514
imp 2515 89
imp 2516 216
= 467 373
imp 2518 89
all 2519
imp 2520 89
= 2043 376
= 297 1867
imp 2523 89
all 2524
imp 2525 89
+ 1872 234
= 17 2527
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
imp 2526 2532
imp 2533 89
imp 2534 89
imp 1864 2535
imp 2536 89
imp 2537 89
imp 252 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2078 1605
imp 2547 89
imp 2548 89
imp 2546 2549
imp 2550 89
imp 2551 89
imp 2522 2552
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
imp 2521 2566
imp 2567 89
imp 2517 2568
imp 2569 89
imp 2510 2570
imp 2483 2571
all 2572
spec 1980 1 2265
spec 1979 0 2574
spec 2573 51 2575
spec 2449 1 2576
spec 2036 1 2265
mp 2036 2577 2578
mp 2102 2579 2265
subst 2337 467 193 2365 2580
intro 2581
gen 2582
mp 2178 2270 2583
intro 2584
spec 1035 1 2265
* 55 51
= 2587 1
+ 0 5
= 2589 5
+ 0 17
= 2591 17
= 2587 5
imp 2453 1789
imp 1074 2015
imp 2595 89
imp 2596 89
imp 2459 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2458 2611
imp 2612 89
imp 2594 2613
imp 2614 89
imp 2593 2615
imp 1315 2616
imp 466 2617
imp 1350 2618
imp 2592 2619
= 1987 112
= 297 378
imp 2622 89
all 2623
imp 2624 89
+ 383 234
= 17 2626
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
imp 2625 2631
imp 2632 89
imp 2633 89
imp 372 2634
imp 2635 89
imp 2636 89
imp 252 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
= 336 0
imp 2646 89
all 2647
imp 2648 89
imp 2649 1789
= 2 127
imp 2651 89
all 2652
imp 2653 89
= 1987 337
imp 1709 2015
imp 2656 89
imp 2657 89
imp 2655 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2654 2672
imp 2673 89
imp 2650 2674
imp 2675 89
imp 1817 2676
imp 403 2677
imp 2012 2678
imp 2645 2679
imp 2621 2680
all 2681
+ 0 127
= 2683 127
= 374 340
imp 2685 89
all 2686
imp 2687 89
+ 345 112
= 17 2689
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
imp 2688 2694
imp 2695 89
imp 2696 89
imp 334 2697
imp 2698 89
imp 2699 89
imp 252 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
= 297 0
imp 2709 89
all 2710
imp 2711 89
imp 2712 1789
= 2 234
imp 2714 89
all 2715
imp 2716 89
= 1987 298
imp 1416 2015
imp 2719 89
imp 2720 89
imp 2718 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2717 2735
imp 2736 89
imp 2713 2737
imp 2738 89
imp 1817 2739
imp 2708 2740
imp 2012 2741
imp 1815 2742
imp 2684 2743
all 2744
all 2745
+ 376 1
= 2747 0
imp 2748 89
all 2749
imp 2750 89
imp 2751 1789
= 2 375
imp 2753 89
all 2754
imp 2755 89
= 1987 327
= 297 1163
imp 2758 89
all 2759
imp 2760 89
+ 1168 234
= 17 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2761 2767
imp 2768 89
imp 2769 89
imp 1159 2770
imp 2771 89
imp 2772 89
imp 252 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 2015
imp 2782 89
imp 2783 89
imp 2757 2784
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
imp 2756 2798
imp 2799 89
imp 2752 2800
imp 2801 89
imp 1817 2802
imp 403 2803
imp 2012 2804
imp 326 2805
imp 2371 2806
all 2807
all 2808
all 2809
= 1101 0
imp 2811 89
all 2812
imp 2813 89
imp 2814 1106
= 2 337
imp 2816 89
all 2817
imp 2818 89
= 1987 253
imp 2012 1194
imp 2821 89
imp 2822 89
imp 1151 2823
imp 2824 89
imp 2825 89
imp 2820 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2819 2840
imp 2841 89
imp 2815 2842
imp 2843 89
imp 1100 2844
imp 403 2845
imp 2012 2846
imp 1074 2847
imp 2459 2848
all 2849
all 2850
all 2851
all 2852
= 1037 337
+ 299 1
= 2855 375
imp 2856 89
all 2857
imp 2858 89
imp 2859 1106
= 1108 298
imp 2861 89
all 2862
imp 2863 89
= 1113 1039
v n16
= 169 2866
imp 2867 89
all 2868
imp 2869 89
imp 2870 292
all 2871
all 2872
s 1152
* 2874 5
s 2875
= 297 2876
imp 2877 89
all 2878
imp 2879 89
* 1 2876
+ 2881 234
= 17 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2880 2887
imp 2888 89
imp 2889 89
imp 2873 2890
imp 2891 89
imp 2892 89
imp 252 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 1197
imp 2902 89
imp 2903 89
imp 2865 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2864 2918
imp 2919 89
imp 2860 2920
imp 2921 89
imp 1100 2922
imp 403 2923
imp 1098 2924
imp 1709 2925
imp 2854 2926
all 2927
all 2928
all 2929
all 2930
all 2931
spec 1229 5 2265
spec 2932 0 2933
spec 2853 51 2934
spec 2810 5 2935
spec 2746 1 2936
spec 2682 51 2937
spec 2620 1 2938
spec 3 5 2265
mp 2590 2939 2940
mp 991 2941 2265
mp 466 2942 2265
mp 991 2943 2265
* 238 51
= 2945 1
spec 53 1 2265
= 2945 52
spec 56 1 2265
refl 2587
law 2950
subst 2948 55 1 2949 2951
subst 2946 52 1 2947 2952
mp 2588 2944 2953
mp 2392 2265 2954
intro 2955
gen 2956
mp 1034 2586 2957
intro 2958
dne 2959
gen 2960
mp 2037 2585 2961
intro 2962
imp 1678 89
= 112 17
imp 2965 89
= 17 112
imp 2967 89
= 112 1
imp 2969 89
= 336 5
imp 2971 89
all 2972
imp 2973 89
imp 2970 2974
imp 857 2975
spec 210 17 2265
spec 2976 112 2977
= 297 5
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
= 8 234
imp 2984 89
all 2985
imp 2986 89
imp 2983 2987
spec 446 112 2265
spec 2988 17 2989
mp 2964 2990 2265
mp 1683 2978 2991
= 1 112
refl 17
law 2994
subst 2993 17 112 2265 2995
mp 2965 2265 2996
intro 2997
mp 2968 2992 2998
= 18 0
imp 1561 3000
+ 375 234
* 59 3002
= 3003 17
imp 3004 89
imp 403 3005
imp 3006 89
imp 3007 89
imp 1527 3008
imp 3009 89
imp 3010 89
imp 1598 3011
imp 3012 89
imp 3013 89
imp 1563 3014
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
imp 3025 89
all 3026
imp 3027 89
imp 789 3028
imp 3029 89
imp 3001 3030
imp 3031 89
imp 1485 1374
imp 1527 1457
imp 3034 89
imp 3035 89
imp 1416 3036
imp 3037 89
imp 3038 89
imp 1492 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 1490 3053
imp 3054 89
imp 3033 3055
imp 3056 89
= 17 0
imp 1373 3058
* 59 375
= 3060 17
imp 3061 89
imp 403 3062
imp 3063 89
imp 3064 89
imp 1451 3065
imp 3066 89
imp 3067 89
imp 1416 3068
imp 3069 89
imp 3070 89
imp 1381 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 1379 3085
imp 3086 89
imp 3059 3087
imp 3088 89
+ 335 5
= 3090 234
= 2747 234
imp 3092 89
all 3093
imp 3094 89
= 112 0
imp 3095 3096
+ 234 1
= 3098 375
imp 3099 89
all 3100
imp 3101 89
+ 298 112
= 3103 327
= 336 1391
imp 3105 89
all 3106
imp 3107 89
+ 1396 127
= 17 3109
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
imp 3108 3114
imp 3115 89
imp 3116 89
imp 1388 3117
imp 3118 89
imp 3119 89
imp 252 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
* 59 337
= 3129 17
imp 3130 89
imp 403 3131
imp 3132 89
imp 3133 89
imp 3128 3134
imp 3135 89
imp 3136 89
imp 2781 3137
imp 3138 89
imp 3139 89
imp 3104 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3102 3154
imp 3155 89
imp 3097 3156
imp 3157 89
= 2747 296
imp 3159 89
all 3160
imp 3161 89
imp 3162 191
= 297 375
imp 3164 89
all 3165
imp 3166 89
+ 299 112
= 3168 327
= 336 1573
imp 3170 89
all 3171
imp 3172 89
+ 1578 127
= 17 3174
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
imp 3173 3179
imp 3180 89
imp 3181 89
imp 1570 3182
imp 3183 89
imp 3184 89
imp 252 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 1531
imp 3194 89
imp 3195 89
imp 2781 3196
imp 3197 89
imp 3198 89
imp 3169 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3167 3213
imp 3214 89
imp 3163 3215
imp 3216 89
s 376
+ 3218 1
= 3219 296
imp 3220 89
all 3221
imp 3222 89
= 113 0
imp 3223 3224
= 297 376
imp 3226 89
all 3227
imp 3228 89
= 3168 1047
= 169 2874
imp 3231 89
all 3232
imp 3233 89
imp 3234 292
all 3235
all 3236
s 1161
* 3238 5
s 3239
= 297 3240
imp 3241 89
all 3242
imp 3243 89
* 1 3240
+ 3245 234
= 17 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 3244 3251
imp 3252 89
imp 3253 89
imp 3237 3254
imp 3255 89
imp 3256 89
imp 252 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
+ 337 127
* 59 3266
= 3267 17
imp 3268 89
imp 403 3269
imp 3270 89
imp 3271 89
imp 3193 3272
imp 3273 89
imp 3274 89
imp 3265 3275
imp 3276 89
imp 3277 89
imp 3230 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3229 3292
imp 3293 89
imp 3225 3294
imp 3295 89
imp 3217 3296
imp 3158 3297
imp 3091 3298
+ 296 17
= 3300 375
imp 1105 1374
imp 1188 1457
imp 3303 89
imp 3304 89
imp 1151 3305
imp 3306 89
imp 3307 89
imp 1114 3308
imp 3309 89
imp 3310 89
all 3311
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
imp 1112 3322
imp 3323 89
imp 3302 3324
imp 3325 89
= 1101 376
imp 3327 89
all 3328
imp 3329 89
imp 3330 191
= 2747 337
imp 3332 89
all 3333
imp 3334 89
+ 1047 112
= 3336 253
= 336 3240
imp 3338 89
all 3339
imp 3340 89
+ 3245 127
= 17 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3341 3347
imp 3348 89
imp 3349 89
imp 3237 3350
imp 3351 89
imp 3352 89
imp 252 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 1531
imp 3362 89
imp 3363 89
imp 1151 3364
imp 3365 89
imp 3366 89
imp 3337 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3335 3381
imp 3382 89
imp 3331 3383
imp 3384 89
+ 2119 1
= 3386 376
imp 3387 89
all 3388
imp 3389 89
imp 3390 216
= 2747 338
imp 3392 89
all 3393
imp 3394 89
= 3336 1424
s 1115
= 169 3397
imp 3398 89
all 3399
imp 3400 89
imp 3401 292
all 3402
all 3403
s 1124
* 3405 5
s 3406
= 297 3407
imp 3408 89
all 3409
imp 3410 89
* 1 3407
+ 3412 234
= 17 3413
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
imp 3411 3418
imp 3419 89
imp 3420 89
imp 3404 3421
imp 3422 89
imp 3423 89
imp 252 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3361 1605
imp 3433 89
imp 3434 89
imp 3432 3435
imp 3436 89
imp 3437 89
imp 3396 3438
imp 3439 89
imp 3440 89
all 3441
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
imp 3395 3452
imp 3453 89
imp 3391 3454
imp 3455 89
imp 3385 3456
imp 3326 3457
imp 3301 3458
all 3459
+ 376 17
= 3461 337
= 2855 337
imp 3463 89
all 3464
imp 3465 89
imp 3466 1374
+ 337 1
= 3468 298
imp 3469 89
all 3470
imp 3471 89
+ 253 112
= 3473 1039
= 336 1126
imp 3475 89
all 3476
imp 3477 89
+ 1131 127
= 17 3479
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
imp 3478 3484
imp 3485 89
imp 3486 89
imp 1122 3487
imp 3488 89
imp 3489 89
imp 252 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 1457
imp 3499 89
imp 3500 89
imp 2901 3501
imp 3502 89
imp 3503 89
imp 3474 3504
imp 3505 89
imp 3506 89
all 3507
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
imp 3472 3518
imp 3519 89
imp 3467 3520
imp 3521 89
= 2855 338
imp 3523 89
all 3524
imp 3525 89
imp 3526 191
= 1101 298
imp 3528 89
all 3529
imp 3530 89
+ 1424 112
= 3532 1039
= 336 3407
imp 3534 89
all 3535
imp 3536 89
+ 3412 127
= 17 3538
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 3537 3543
imp 3544 89
imp 3545 89
imp 3404 3546
imp 3547 89
imp 3548 89
imp 252 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 1531
imp 3558 89
imp 3559 89
imp 2901 3560
imp 3561 89
imp 3562 89
imp 3533 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3531 3577
imp 3578 89
imp 3527 3579
imp 3580 89
+ 2289 1
= 3582 338
imp 3583 89
all 3584
imp 3585 89
imp 3586 216
= 1101 299
imp 3588 89
all 3589
imp 3590 89
= 3532 1389
s 2866
= 169 3593
imp 3594 89
all 3595
imp 3596 89
imp 3597 292
all 3598
all 3599
s 2874
* 3601 5
s 3602
= 297 3603
imp 3604 89
all 3605
imp 3606 89
* 1 3603
+ 3608 234
= 17 3609
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
imp 3607 3614
imp 3615 89
imp 3616 89
imp 3600 3617
imp 3618 89
imp 3619 89
imp 252 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3557 1605
imp 3629 89
imp 3630 89
imp 3628 3631
imp 3632 89
imp 3633 89
imp 3592 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3591 3648
imp 3649 89
imp 3587 3650
imp 3651 89
imp 3581 3652
imp 3522 3653
imp 3462 3654
all 3655
all 3656
= 1368 298
+ 1047 1
= 3659 127
imp 3660 89
all 3661
imp 3662 89
imp 3663 1374
= 128 327
imp 3665 89
all 3666
imp 3667 89
= 1380 1160
v n17
= 169 3670
imp 3671 89
all 3672
imp 3673 89
imp 3674 292
all 3675
all 3676
* 3397 5
s 3678
= 297 3679
imp 3680 89
all 3681
imp 3682 89
* 1 3679
+ 3684 234
= 17 3685
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
imp 3683 3690
imp 3691 89
imp 3692 89
imp 3677 3693
imp 3694 89
imp 3695 89
imp 252 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 1460
imp 3705 89
imp 3706 89
imp 3669 3707
imp 3708 89
imp 3709 89
all 3710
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
imp 3668 3721
imp 3722 89
imp 3664 3723
imp 3724 89
= 3659 335
imp 3726 89
all 3727
imp 3728 89
imp 3729 191
= 336 327
imp 3731 89
all 3732
imp 3733 89
= 1491 1160
imp 3704 1534
imp 3736 89
imp 3737 89
imp 3735 3738
imp 3739 89
imp 3740 89
all 3741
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
imp 3734 3752
imp 3753 89
imp 3730 3754
imp 3755 89
+ 1865 1
= 3757 335
imp 3758 89
all 3759
imp 3760 89
imp 3761 216
= 336 1047
imp 3763 89
all 3764
imp 3765 89
= 1491 1161
s 3670
= 169 3768
imp 3769 89
all 3770
imp 3771 89
imp 3772 292
all 3773
all 3774
s 3397
* 3776 5
s 3777
= 297 3778
imp 3779 89
all 3780
imp 3781 89
* 1 3778
+ 3783 234
= 17 3784
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
imp 3782 3789
imp 3790 89
imp 3791 89
imp 3775 3792
imp 3793 89
imp 3794 89
imp 252 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 1608
imp 3804 89
imp 3805 89
imp 3767 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3766 3820
imp 3821 89
imp 3762 3822
imp 3823 89
imp 3756 3824
imp 3725 3825
imp 3658 3826
all 3827
all 3828
all 3829
spec 1636 127 2265
spec 3830 112 3831
spec 3657 1 3832
spec 3460 17 3833
spec 3299 5 3834
mp 1852 3835 2265
mp 3089 3836 2265
mp 3057 3837 2265
mp 3032 2265 3838
intro 3839
gen 3840
mp 1854 2999 3841
intro 3842
dne 3843
mp 1975 2265 3844
intro 3845
imp 1561 191
imp 1598 1534
imp 3848 89
imp 3849 89
imp 1563 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 789 3864
imp 3865 89
imp 3847 3866
imp 3867 89
= 1 18
= 13 51
= 1 17
= 374 112
imp 3872 89
all 3873
imp 3874 89
imp 3875 1789
= 113 112
imp 3877 89
all 3878
imp 3879 89
= 1684 375
imp 1733 1821
imp 3882 89
imp 3883 89
imp 1074 3884
imp 3885 89
imp 3886 89
imp 3881 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3880 3901
imp 3902 89
imp 3876 3903
imp 3904 89
imp 3875 1374
imp 1074 1736
imp 3907 89
imp 3908 89
imp 3881 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3880 3923
imp 3924 89
imp 3906 3925
imp 3926 89
= 336 127
imp 3928 89
all 3929
imp 3930 89
imp 3931 3058
= 128 127
imp 3933 89
all 3934
imp 3935 89
= 1380 337
imp 1709 3068
imp 3938 89
imp 3939 89
imp 3937 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3936 3954
imp 3955 89
imp 3932 3956
imp 3957 89
imp 3931 191
imp 1451 1531
imp 3960 89
imp 3961 89
imp 1709 3962
imp 3963 89
imp 3964 89
imp 3937 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3936 3979
imp 3980 89
imp 3959 3981
imp 3982 89
= 17 1
imp 3983 3984
imp 3958 3985
= 297 234
imp 3987 89
all 3988
imp 3989 89
imp 3990 1374
= 3098 234
imp 3992 89
all 3993
imp 3994 89
= 3103 298
imp 3128 1457
imp 3997 89
imp 3998 89
imp 1416 3999
imp 4000 89
imp 4001 89
imp 3996 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 3995 4016
imp 4017 89
imp 3991 4018
imp 4019 89
imp 3990 191
imp 3128 1531
imp 4022 89
imp 4023 89
imp 1416 4024
imp 4025 89
imp 4026 89
imp 3996 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 3995 4041
imp 4042 89
imp 4021 4043
imp 4044 89
imp 4045 104
imp 4020 4046
all 4047
= 2747 112
imp 4049 89
all 4050
imp 4051 89
imp 4052 1374
= 113 375
imp 4054 89
all 4055
imp 4056 89
= 1684 327
imp 2781 1736
imp 4059 89
imp 4060 89
imp 4058 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4057 4075
imp 4076 89
imp 4053 4077
imp 4078 89
imp 4052 191
imp 2781 1761
imp 4081 89
imp 4082 89
imp 4058 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4057 4097
imp 4098 89
imp 4080 4099
imp 4100 89
imp 4101 104
imp 4079 4102
all 4103
all 4104
spec 1787 17 2265
spec 4105 17 4106
spec 4048 5 4107
spec 3986 51 4108
= 7 127
imp 4110 89
all 4111
imp 4112 89
imp 4113 3058
= 1380 127
imp 1815 3068
imp 4116 89
imp 4117 89
imp 4115 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
imp 857 4132
imp 4133 89
imp 4114 4134
imp 4135 89
subst 4136 112 17 2265 2265
mp 3927 4109 4137
spec 1845 17 2265
mp 3905 4138 4139
refl 5
law 4141
subst 3871 5 51 4140 4142
= 1 5
imp 1555 191
imp 1485 4145
= 2747 17
imp 4147 89
all 4148
imp 4149 89
imp 4150 191
= 25 375
imp 4152 89
all 4153
imp 4154 89
= 1037 327
imp 2781 1648
imp 4157 89
imp 4158 89
imp 4156 4159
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
imp 4170 89
all 4171
imp 4172 89
imp 4155 4173
imp 4174 89
imp 4151 4175
imp 4176 89
imp 4177 191
imp 4150 4178
all 4179
spec 1673 112 2265
spec 4180 168 4181
spec 4146 1 4182
= 7 335
imp 4184 89
all 4185
imp 4186 89
= 1 127
refl 112
law 4189
subst 4188 112 17 2265 4190
spec 92 168 2265
subst 4187 17 112 4191 4192
mp 1850 4183 4193
mp 1916 4194 2265
refl 1
law 4196
subst 4144 1 0 4195 4197
add0 51
law 4199
subst 2179 0 1 4198 4200
subst 3870 51 5 4143 4201
refl 8
law 4203
subst 3869 8 51 4202 4204
imp 4187 1789
= 1491 127
imp 1527 1821
imp 4208 89
imp 4209 89
imp 1815 4210
imp 4211 89
imp 4212 89
imp 4207 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 2974 4227
imp 4228 89
imp 4206 4229
imp 4230 89
= 373 193
refl 168
law 4233
subst 4232 17 112 4191 4234
spec 1845 168 2265
subst 4231 168 373 4235 4236
subst 3868 51 8 4205 4237
mp 1975 2265 4238
intro 4239
mp 2966 3846 4240
intro 4241
dne 4242
mp 1975 2265 4243
intro 4244
= 13 0
imp 1373 191
imp 1416 3962
imp 4248 89
imp 4249 89
imp 1381 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 1379 4264
imp 4265 89
imp 4247 4266
imp 4267 89
imp 4268 191
imp 1373 4269
spec 4180 17 4181
spec 4270 5 4271
mp 1678 4272 2265
mp 1757 4273 2265
subst 3871 5 0 4274 4142
= 2 0
= 113 373
imp 4277 89
all 4278
imp 4279 89
imp 857 2982
imp 1373 4281
= 2747 5
imp 4283 89
all 4284
imp 4285 89
imp 108 4286
imp 4150 4287
all 4288
spec 125 373 2265
spec 4289 17 4290
spec 4282 168 4291
mp 1678 4292 2265
spec 102 17 2265
mp 4280 4293 4294
mp 1850 4183 4295
mp 1916 4296 2265
subst 4144 1 0 4297 4197
add0 0
law 4299
subst 4276 0 1 4298 4300
subst 4246 0 5 4275 4301
subst 3869 8 0 4302 4204
= 1557 5
imp 4304 89
all 4305
imp 4306 89
imp 4307 231
= 8 296
imp 4309 89
all 4310
imp 4311 89
= 233 299
imp 1598 412
imp 4314 89
imp 4315 89
imp 4313 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4312 4330
imp 4331 89
imp 4308 4332
imp 4333 89
imp 4307 4334
spec 435 373 2265
spec 4335 168 4336
= 1557 6
imp 4338 89
all 4339
imp 4340 89
imp 2982 4341
spec 175 373 2265
spec 4342 17 4343
mp 1678 4344 2265
mp 1921 4337 4345
subst 3868 0 8 4303 4346
mp 1975 2265 4347
intro 4348
mp 2964 4245 4349
intro 4350
dne 4351
intro 4352
intro 4353
gen 4354
gen 4355
gen 4356
gen 4357
mp 1981 2963 4358
intro 4359
= 169 17
imp 4361 89
all 4362
imp 4363 89
imp 4364 1789
= 25 17
imp 4366 89
all 4367
imp 4368 89
= 1037 234
imp 1098 1821
imp 4371 89
imp 4372 89
imp 326 4373
imp 4374 89
imp 4375 89
imp 4370 4376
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
imp 4387 89
all 4388
imp 4389 89
imp 4369 4390
imp 4391 89
imp 4365 4392
imp 4393 89
* 52 51
= 4395 1
= 2348 5
+ 17 0
= 4398 17
= 1816 5
imp 4400 3905
imp 1254 4401
imp 1350 4402
imp 1350 4403
imp 4399 4404
+ 112 0
= 4406 112
= 336 378
imp 4408 89
all 4409
imp 4410 89
+ 383 127
= 17 4412
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
imp 4411 4417
imp 4418 89
imp 4419 89
imp 372 4420
imp 4421 89
imp 4422 89
imp 252 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 3931 1789
imp 1451 1821
imp 4433 89
imp 4434 89
imp 1709 4435
imp 4436 89
imp 4437 89
imp 3937 4438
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
imp 3936 4452
imp 4453 89
imp 4432 4454
imp 4455 89
imp 1817 4456
imp 1254 4457
imp 4431 4458
imp 2645 4459
imp 4407 4460
all 4461
+ 127 0
= 4463 127
imp 3990 1789
imp 3128 1821
imp 4466 89
imp 4467 89
imp 1416 4468
imp 4469 89
imp 4470 89
imp 3996 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 3995 4485
imp 4486 89
imp 4465 4487
imp 4488 89
imp 1817 4489
imp 1254 4490
imp 365 4491
imp 1815 4492
imp 4464 4493
all 4494
all 4495
= 2747 375
imp 4497 89
all 4498
imp 4499 89
imp 4500 1789
= 1108 375
imp 4502 89
all 4503
imp 4504 89
= 1113 327
imp 1188 1821
imp 4507 89
imp 4508 89
imp 2781 4509
imp 4510 89
imp 4511 89
imp 4506 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4505 4526
imp 4527 89
imp 4501 4528
imp 4529 89
imp 1817 4530
imp 403 4531
imp 1098 4532
imp 326 4533
imp 4370 4534
all 4535
all 4536
all 4537
= 1101 337
imp 4539 89
all 4540
imp 4541 89
imp 4542 1106
= 3468 337
imp 4544 89
all 4545
imp 4546 89
= 3473 253
imp 3498 1194
imp 4549 89
imp 4550 89
imp 1151 4551
imp 4552 89
imp 4553 89
imp 4548 4554
imp 4555 89
imp 4556 89
all 4557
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
imp 4547 4568
imp 4569 89
imp 4543 4570
imp 4571 89
imp 1100 4572
imp 403 4573
imp 1733 4574
imp 1074 4575
imp 3881 4576
all 4577
all 4578
all 4579
all 4580
spec 2932 5 2933
spec 4581 51 4582
spec 4538 0 4583
spec 4496 1 4584
spec 4462 1 4585
spec 4405 51 4586
add0 5
law 4588
mp 4397 4587 4589
mp 991 4590 2265
mp 991 4591 2265
mp 466 4592 2265
* 5 51
* 4594 51
= 4595 1
= 4595 52
refl 4395
law 4598
subst 4597 52 1 2947 4599
subst 4596 52 1 2947 4600
mp 4396 4593 4601
mp 4394 2265 4602
intro 4603
gen 4604
mp 1034 2586 4605
intro 4606
dne 4607
gen 4608
mp 1846 4360 4609
intro 4610
= 374 301
imp 4612 89
all 4613
imp 4614 89
+ 306 112
= 17 4616
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
imp 4615 4621
imp 4622 89
imp 4623 89
imp 295 4624
imp 4625 89
imp 4626 89
imp 252 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
spec 1035 127 2265
= 127 112
imp 403 89
all 4640
spec 1035 17 2265
= 234 127
= 69 193
imp 4644 89
all 4645
= 59 0
imp 4647 89
spec 198 59 2265
= 0 59
= 0 1
imp 4651 89
imp 480 4652
spec 189 0 2265
spec 4653 59 4654
= 467 148
imp 4656 89
all 4657
imp 4658 89
imp 480 4659
imp 723 4660
spec 487 5 2265
spec 4661 1 4662
= 374 1426
imp 4664 89
all 4665
imp 4666 89
+ 1431 112
= 17 4668
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
imp 4667 4673
imp 4674 89
imp 4675 89
imp 1423 4676
imp 4677 89
imp 4678 89
imp 252 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 4687 480
spec 1639 375 2265
spec 4688 5 4689
mp 1733 4690 2265
mp 476 4663 4691
imp 2708 480
spec 1639 112 2265
spec 4693 1 4694
mp 403 4695 2265
mp 480 4692 4696
mp 484 4655 4697
= 1 69
refl 59
law 4700
subst 4699 59 0 2265 4701
mp 4650 4698 4702
intro 4703
mp 4648 4649 4704
= 375 234
* 375 193
* 234 193
= 4707 4708
* 337 193
= 4710 4707
= 337 375
imp 4711 4712
* 298 193
= 4714 221
= 298 5
imp 4715 4716
all 4717
spec 229 375 2265
spec 4718 234 4719
spec 4713 1 4720
* 337 1
* 375 1
= 4722 4723
* 337 583
= 4725 1
* 69 375
* 234 69
* 583 337
= 4729 1
= 127 1
* 69 234
* 583 375
= 4733 1
* 17 234
* 5 4735
* 375 583
= 1 4737
= 4737 1
* 5 17
* 234 4740
* 17 112
* 375 4742
= 4743 1
* 234 17
* 5 4745
* 375 112
* 17 4747
= 4748 70
* 1 375
= 4723 4750
spec 66 234 2265
spec 4751 17 4752
refl 4746
law 4754
subst 4749 4745 4735 4753 4755
* 5 234
* 4757 17
* 17 375
* 4759 1
* 17 4723
= 4760 4761
* 148 1
* 112 59
= 4763 4764
all 4765
spec 86 5 2265
spec 4766 234 4767
spec 4762 17 4768
* 234 5
* 4770 17
* 375 17
* 4772 112
* 1 112
= 4773 4774
spec 4751 5 4752
refl 4771
law 4777
subst 4775 4770 4757 4776 4778
= 1 4773
* 4772 1
* 375 70
= 4781 4782
* 337 5
* 4784 1
* 337 59
= 4785 4786
all 4787
spec 86 234 2265
spec 4788 5 4789
spec 4783 17 4790
subst 4780 4771 4741 4791 4778
subst 4744 4771 4758 4779 4792
subst 4744 4758 4746 4769 4793
subst 4744 4746 4736 4756 4794
= 4737 4723
= 489 4774
spec 66 17 2265
spec 4797 5 4798
refl 4728
law 4800
subst 4796 69 4740 4799 4801
subst 4739 4741 4736 4795 4802
subst 4738 4728 4736 4803 4801
* 4740 234
* 4742 1
* 17 489
= 4806 4807
spec 4766 17 4767
spec 4808 234 4809
= 4733 4750
refl 4732
law 4812
subst 4811 69 4740 4799 4813
subst 4734 4805 4736 4810 4814
subst 4734 4736 4728 4804 4815
= 1 4733
= 2747 1391
imp 4818 89
all 4819
imp 4820 89
+ 1396 375
= 17 4822
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
imp 4821 4827
imp 4828 89
imp 4829 89
imp 1388 4830
imp 4831 89
imp 4832 89
imp 252 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
= 3266 298
= 3659 298
imp 4843 89
all 4844
imp 4845 89
= 234 0
imp 4846 4847
+ 298 1
= 4849 327
imp 4850 89
all 4851
imp 4852 89
+ 1039 112
= 4854 1160
= 336 2876
imp 4856 89
all 4857
imp 4858 89
+ 2881 127
= 17 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4859 4865
imp 4866 89
imp 4867 89
imp 2873 4868
imp 4869 89
imp 4870 89
imp 252 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
* 59 327
= 4880 17
imp 4881 89
imp 403 4882
imp 4883 89
imp 4884 89
imp 4879 4885
imp 4886 89
imp 4887 89
imp 3704 4888
imp 4889 89
imp 4890 89
imp 4855 4891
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
imp 4853 4905
imp 4906 89
imp 4848 4907
imp 4908 89
+ 1424 1
= 4910 327
imp 4911 89
all 4912
imp 4913 89
= 375 0
imp 4914 4915
+ 327 1
= 4917 253
imp 4918 89
all 4919
imp 4920 89
+ 1160 112
= 4922 1123
v n18
= 169 4924
imp 4925 89
all 4926
imp 4927 89
imp 4928 292
all 4929
all 4930
* 3593 5
s 4932
= 297 4933
imp 4934 89
all 4935
imp 4936 89
* 1 4933
+ 4938 234
= 17 4939
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
imp 4937 4944
imp 4945 89
imp 4946 89
imp 4931 4947
imp 4948 89
imp 4949 89
imp 252 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
= 336 3679
imp 4959 89
all 4960
imp 4961 89
+ 3684 127
= 17 4963
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
imp 4962 4968
imp 4969 89
imp 4970 89
imp 3677 4971
imp 4972 89
imp 4973 89
imp 252 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
* 59 253
= 4983 17
imp 4984 89
imp 403 4985
imp 4986 89
imp 4987 89
imp 4982 4988
imp 4989 89
imp 4990 89
imp 4958 4991
imp 4992 89
imp 4993 89
imp 4923 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 4921 5008
imp 5009 89
imp 4916 5010
imp 5011 89
+ 298 234
= 5013 327
= 1101 1163
imp 5015 89
all 5016
imp 5017 89
+ 1168 337
= 17 5019
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
imp 5018 5024
imp 5025 89
imp 5026 89
imp 1159 5027
imp 5028 89
imp 5029 89
imp 252 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
* 489 375
= 5039 127
imp 4635 5040
imp 4841 5041
imp 5038 5042
imp 5014 5043
imp 5012 5044
+ 1389 1
= 5046 253
imp 5047 89
all 5048
imp 5049 89
= 337 0
imp 5050 5051
+ 253 1
= 5053 1039
imp 5054 89
all 5055
imp 5056 89
+ 1123 112
= 5058 1152
v n19
= 169 5060
imp 5061 89
all 5062
imp 5063 89
imp 5064 292
all 5065
all 5066
* 3768 5
s 5068
= 297 5069
imp 5070 89
all 5071
imp 5072 89
* 1 5069
+ 5074 234
= 17 5075
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
imp 5073 5080
imp 5081 89
imp 5082 89
imp 5067 5083
imp 5084 89
imp 5085 89
imp 252 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
= 336 4933
imp 5095 89
all 5096
imp 5097 89
+ 4938 127
= 17 5099
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5098 5104
imp 5105 89
imp 5106 89
imp 4931 5107
imp 5108 89
imp 5109 89
imp 252 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
* 59 1039
= 5119 17
imp 5120 89
imp 403 5121
imp 5122 89
imp 5123 89
imp 5118 5124
imp 5125 89
imp 5126 89
imp 5094 5127
imp 5128 89
imp 5129 89
imp 5059 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5057 5144
imp 5145 89
imp 5052 5146
imp 5147 89
+ 327 375
= 5149 253
= 2855 1126
imp 5151 89
all 5152
imp 5153 89
+ 1131 298
= 17 5155
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 5154 5160
imp 5161 89
imp 5162 89
imp 1122 5163
imp 5164 89
imp 5165 89
imp 252 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
= 374 1049
imp 5175 89
all 5176
imp 5177 89
+ 1054 112
= 17 5179
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 5178 5184
imp 5185 89
imp 5186 89
imp 1046 5187
imp 5188 89
imp 5189 89
imp 252 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
= 3129 234
imp 5198 5199
imp 1188 5200
imp 5174 5201
imp 5150 5202
imp 5148 5203
all 5204
+ 1161 1
= 5206 1039
imp 5207 89
all 5208
imp 5209 89
= 298 0
imp 5210 5211
+ 1039 1
= 5213 1160
imp 5214 89
all 5215
imp 5216 89
+ 1152 112
= 5218 1115
v n20
= 169 5220
imp 5221 89
all 5222
imp 5223 89
imp 5224 292
all 5225
all 5226
s 4924
* 5228 5
s 5229
= 297 5230
imp 5231 89
all 5232
imp 5233 89
* 1 5230
+ 5235 234
= 17 5236
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
imp 5234 5241
imp 5242 89
imp 5243 89
imp 5227 5244
imp 5245 89
imp 5246 89
imp 252 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
= 336 5069
imp 5256 89
all 5257
imp 5258 89
+ 5074 127
= 17 5260
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
imp 5259 5265
imp 5266 89
imp 5267 89
imp 5067 5268
imp 5269 89
imp 5270 89
imp 252 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
* 59 1160
= 5280 17
imp 5281 89
imp 403 5282
imp 5283 89
imp 5284 89
imp 5279 5285
imp 5286 89
imp 5287 89
imp 5255 5288
imp 5289 89
imp 5290 89
imp 5219 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5217 5305
imp 5306 89
imp 5212 5307
imp 5308 89
+ 253 337
= 5310 1039
imp 4687 1190
imp 3498 5312
imp 2901 5313
imp 5311 5314
imp 5309 5315
all 5316
all 5317
+ 1124 1
= 5319 1160
imp 5320 89
all 5321
imp 5322 89
= 327 0
imp 5323 5324
+ 1160 1
= 5326 1123
imp 5327 89
all 5328
imp 5329 89
+ 1115 112
= 5331 2866
v n21
= 169 5333
imp 5334 89
all 5335
imp 5336 89
imp 5337 292
all 5338
all 5339
s 5060
* 5341 5
s 5342
= 297 5343
imp 5344 89
all 5345
imp 5346 89
* 1 5343
+ 5348 234
= 17 5349
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
imp 5347 5354
imp 5355 89
imp 5356 89
imp 5340 5357
imp 5358 89
imp 5359 89
imp 252 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
= 336 5230
imp 5369 89
all 5370
imp 5371 89
+ 5235 127
= 17 5373
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
imp 5372 5378
imp 5379 89
imp 5380 89
imp 5227 5381
imp 5382 89
imp 5383 89
imp 252 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
* 59 1123
= 5393 17
imp 5394 89
imp 403 5395
imp 5396 89
imp 5397 89
imp 5392 5398
imp 5399 89
imp 5400 89
imp 5368 5401
imp 5402 89
imp 5403 89
imp 5332 5404
imp 5405 89
imp 5406 89
all 5407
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
imp 5330 5418
imp 5419 89
imp 5325 5420
imp 5421 89
imp 403 4881
imp 4879 5423
imp 3704 5424
imp 4855 5425
imp 5422 5426
all 5427
all 5428
all 5429
+ 2874 1
= 5431 1123
imp 5432 89
all 5433
imp 5434 89
imp 5435 1106
+ 1123 1
= 5437 1152
imp 5438 89
all 5439
imp 5440 89
+ 2866 112
= 5442 3670
v n22
= 169 5444
imp 5445 89
all 5446
imp 5447 89
imp 5448 292
all 5449
all 5450
s 5220
* 5452 5
s 5453
= 297 5454
imp 5455 89
all 5456
imp 5457 89
* 1 5454
+ 5459 234
= 17 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 5458 5465
imp 5466 89
imp 5467 89
imp 5451 5468
imp 5469 89
imp 5470 89
imp 252 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
= 336 5343
imp 5480 89
all 5481
imp 5482 89
+ 5348 127
= 17 5484
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
imp 5483 5489
imp 5490 89
imp 5491 89
imp 5340 5492
imp 5493 89
imp 5494 89
imp 252 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5503 1194
imp 5504 89
imp 5505 89
imp 5479 5506
imp 5507 89
imp 5508 89
imp 5443 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5441 5523
imp 5524 89
imp 5436 5525
imp 5526 89
imp 4982 1356
imp 4958 5528
imp 4923 5529
imp 5527 5530
all 5531
all 5532
all 5533
all 5534
+ 3397 1
= 5536 375
imp 5537 89
all 5538
imp 5539 89
imp 5540 1106
= 1108 1115
imp 5542 89
all 5543
imp 5544 89
= 1113 4924
v n23
= 169 5547
imp 5548 89
all 5549
imp 5550 89
imp 5551 292
all 5552
all 5553
s 5333
* 5555 5
s 5556
= 297 5557
imp 5558 89
all 5559
imp 5560 89
* 1 5557
+ 5562 234
= 17 5563
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
imp 5561 5568
imp 5569 89
imp 5570 89
imp 5554 5571
imp 5572 89
imp 5573 89
imp 252 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 5582 1197
imp 5583 89
imp 5584 89
imp 5546 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5545 5599
imp 5600 89
imp 5541 5601
imp 5602 89
= 1037 1152
imp 5094 1357
imp 5604 5605
imp 5603 5606
all 5607
all 5608
all 5609
all 5610
all 5611
spec 1366 298 2265
spec 5612 337 5613
spec 5535 234 5614
spec 5430 127 5615
spec 5318 112 5616
spec 5205 17 5617
spec 5045 5 5618
mp 4909 5619 2265
mp 4842 5620 2265
mp 4841 5621 2265
mp 1709 5622 2265
mp 365 5623 2265
subst 4817 4732 112 5624 4813
subst 4731 4732 4728 4816 5625
imp 4846 4915
imp 4879 4988
imp 5628 89
imp 5629 89
imp 3704 5630
imp 5631 89
imp 5632 89
imp 4855 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 4853 5647
imp 5648 89
imp 5627 5649
imp 5650 89
imp 4914 5051
imp 4982 5124
imp 5653 89
imp 5654 89
imp 4958 5655
imp 5656 89
imp 5657 89
imp 4923 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 4921 5672
imp 5673 89
imp 5652 5674
imp 5675 89
* 489 337
= 5677 127
imp 4635 5678
imp 4841 5679
imp 5038 5680
imp 5014 5681
imp 5676 5682
imp 5050 5211
imp 5118 5285
imp 5685 89
imp 5686 89
imp 5094 5687
imp 5688 89
imp 5689 89
imp 5059 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5057 5704
imp 5705 89
imp 5684 5706
imp 5707 89
= 1189 234
imp 5198 5709
imp 1188 5710
imp 5174 5711
imp 5150 5712
imp 5708 5713
all 5714
imp 5210 5324
imp 5279 5398
imp 5717 89
imp 5718 89
imp 5255 5719
imp 5720 89
imp 5721 89
imp 5219 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5217 5736
imp 5737 89
imp 5716 5738
imp 5739 89
imp 4687 4881
imp 3498 5741
imp 2901 5742
imp 5311 5743
imp 5740 5744
all 5745
all 5746
= 253 0
imp 5323 5748
* 59 1152
= 5750 17
imp 5751 89
imp 403 5752
imp 5753 89
imp 5754 89
imp 5392 5755
imp 5756 89
imp 5757 89
imp 5368 5758
imp 5759 89
imp 5760 89
imp 5332 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5330 5775
imp 5776 89
imp 5749 5777
imp 5778 89
imp 403 4984
imp 4879 5780
imp 3704 5781
imp 4855 5782
imp 5779 5783
all 5784
all 5785
all 5786
spec 5535 375 5614
spec 5787 127 5788
spec 5747 112 5789
spec 5715 17 5790
spec 5683 5 5791
mp 5651 5792 2265
mp 4842 5793 2265
mp 4841 5794 2265
mp 1709 5795 2265
mp 365 5796 2265
subst 4730 112 4728 5626 5797
* 5 4759
= 1 4729
* 4740 375
spec 4808 375 4809
* 1 337
= 4729 5803
refl 4727
law 5805
subst 5804 69 4740 4799 5806
subst 4730 5801 5799 5802 5807
subst 5800 4727 5799 5808 5806
* 375 4740
* 337 4742
= 5811 1
* 5 4772
* 337 112
* 17 5814
= 5815 70
= 4722 5803
spec 66 375 2265
spec 5817 17 5818
refl 5813
law 5820
subst 5816 4772 4759 5819 5821
* 5 375
* 5823 17
* 17 337
* 5825 1
* 17 4722
= 5826 5827
spec 4766 375 4767
spec 5828 17 5829
* 375 5
* 5831 17
* 337 17
* 5833 112
= 5834 4774
spec 5817 5 5818
refl 5832
law 5837
subst 5835 5831 5823 5836 5838
= 1 5834
* 5833 1
* 337 70
= 5841 5842
* 298 5
* 5844 1
* 298 59
= 5845 5846
all 5847
spec 86 375 2265
spec 5848 5 5849
spec 5843 17 5850
subst 5840 5832 5810 5851 5838
subst 5812 5832 5824 5839 5852
subst 5812 5824 5813 5830 5853
subst 5812 5813 5799 5822 5854
= 4725 4722
* 375 69
refl 5857
law 5858
subst 5856 69 4740 4799 5859
subst 4726 5810 5799 5855 5860
subst 4726 5799 4727 5809 5861
subst 4726 4727 4728 5798 5862
subst 4724 69 193 2265 5863
mp 4709 4721 5864
mp 4706 2265 5865
intro 5866
gen 5867
mp 4646 4705 5868
intro 5869
dne 5870
mp 4643 2265 5871
intro 5872
gen 5873
mp 4641 4642 5874
intro 5875
dne 5876
mp 4639 2265 5877
intro 5878
gen 5879
mp 4637 4638 5880
intro 5881
dne 5882
mp 2965 2265 5883
intro 5884
gen 5885
mp 4637 4638 5886
intro 5887
dne 5888
mp 37 2265 5889
intro 5890
gen 5891
mp 1682 2991 5892
intro 5893
dne 5894
mp 104 2265 5895
intro 5896
spec 4270 1 4271
mp 1678 5898 2265
mp 1782 5899 2265
subst 4144 1 0 5900 4197
subst 3984 0 1 5901 4274
mp 104 2265 5902
intro 5903
mp 2964 5897 5904
intro 5905
dne 5906
intro 5907
intro 5908
gen 5909
gen 5910
gen 5911
gen 5912
mp 1788 4611 5913
intro 5914
mp 1645 2265 2265
intro 5916
intro 5917
mp 1668 2265 5918
intro 5919
dne 5920
mp 1644 5921 2265
intro 5922
intro 5923
gen 5924
gen 5925
gen 5926
mp 1674 5915 5927
intro 5928
imp 1281 480
all 5930
imp 1639 5931
all 5932
imp 1254 480
all 5934
ind 1639
spec 1256 1 2265
mp 1254 5937 2265
subst 4144 1 51 5938 4197
spec 471 0 2265
subst 480 51 1 5939 5940
intro 5941
gen 5942
mp 5935 5936 5943
= 169 338
imp 5945 89
all 5946
imp 5947 89
imp 5948 292
all 5949
all 5950
* 1556 5
s 5952
= 374 5953
imp 5954 89
all 5955
imp 5956 89
* 1 5953
+ 5958 112
= 17 5959
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
imp 5957 5964
imp 5965 89
imp 5966 89
imp 5951 5967
imp 5968 89
imp 5969 89
imp 252 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
= 5 538
imp 5979 89
imp 403 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
imp 5978 5985
spec 1325 5 2265
spec 5986 1 5987
mp 1281 5988 2265
subst 3871 5 1316 2265 4142
= 467 335
imp 5991 89
all 5992
imp 5993 89
= 467 790
imp 5995 89
all 5996
imp 5997 89
imp 480 5998
imp 5994 5999
spec 487 168 2265
spec 6000 1 6001
spec 471 17 2265
mp 2521 6002 6003
imp 403 480
spec 6005 1 2265
mp 1315 6006 2265
mp 480 6004 6007
subst 480 1316 5 5990 6008
intro 6009
mp 1317 2265 2265
intro 6011
intro 6012
mp 1319 2265 6013
intro 6014
dne 6015
mp 1317 6010 6016
intro 6017
mp 1315 2265 2265
intro 6019
intro 6020
mp 1319 2265 6021
intro 6022
dne 6023
mp 1315 6018 6024
intro 6025
mp 1320 6026 2265
mp 476 2265 6027
intro 6028
gen 6029
mp 1322 5989 6030
intro 6031
dne 6032
intro 6033
gen 6034
intro 6035
gen 6036
mp 5933 5944 6037
mp 1640 5929 6038
intro 6039
imp 3223 3000
imp 3193 3008
imp 6042 89
imp 6043 89
imp 3265 6044
imp 6045 89
imp 6046 89
imp 3230 6047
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
imp 6058 89
all 6059
imp 6060 89
imp 3229 6061
imp 6062 89
imp 6041 6063
imp 6064 89
+ 112 17
= 6066 0
imp 3390 6067
+ 337 375
* 59 6069
= 6070 17
imp 6071 89
imp 403 6072
imp 6073 89
imp 6074 89
imp 3361 6075
imp 6076 89
imp 6077 89
imp 3432 6078
imp 6079 89
imp 6080 89
imp 3396 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
imp 3395 6095
imp 6096 89
imp 6068 6097
imp 6098 89
imp 3586 2242
+ 298 337
* 59 6101
= 6102 17
imp 6103 89
imp 403 6104
imp 6105 89
imp 6106 89
imp 3557 6107
imp 6108 89
imp 6109 89
imp 3628 6110
imp 6111 89
imp 6112 89
imp 3592 6113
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
imp 3591 6127
imp 6128 89
imp 6100 6129
imp 6130 89
* 296 1
* 377 6132
* 6133 233
* 338 17
= 6134 6135
* 299 112
s 6137
+ 6138 1
= 6139 2291
imp 6140 89
all 6141
imp 6142 89
+ 2296 6137
= 17 6144
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
imp 6143 6149
imp 6150 89
imp 6151 89
imp 2288 6152
imp 6153 89
imp 6154 89
imp 252 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
* 1047 127
s 6164
+ 6165 1
= 6166 1867
imp 6167 89
all 6168
imp 6169 89
+ 1872 6164
= 17 6171
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
imp 6170 6176
imp 6177 89
imp 6178 89
imp 1864 6179
imp 6180 89
imp 6181 89
imp 252 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
* 1424 234
s 6191
+ 6192 1
= 6193 1502
imp 6194 89
all 6195
imp 6196 89
+ 1507 6191
= 17 6198
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
imp 6197 6203
imp 6204 89
imp 6205 89
imp 1499 6206
imp 6207 89
imp 6208 89
imp 252 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
+ 376 296
= 6218 338
+ 338 376
= 6220 299
* 1389 375
s 6222
+ 6223 1
= 6224 1573
imp 6225 89
all 6226
imp 6227 89
+ 1578 6222
= 17 6229
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
imp 6228 6234
imp 6235 89
imp 6236 89
imp 1570 6237
imp 6238 89
imp 6239 89
imp 252 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
= 374 1867
imp 6249 89
all 6250
imp 6251 89
+ 1872 112
= 17 6253
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
imp 6252 6258
imp 6259 89
imp 6260 89
imp 1864 6261
imp 6262 89
imp 6263 89
imp 252 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
* 6135 1
* 6273 1599
= 6274 6137
= 3757 299
imp 6276 89
all 6277
imp 6278 89
= 1599 0
imp 6279 6280
= 2855 1047
imp 6282 89
all 6283
imp 6284 89
+ 1389 112
= 6286 1161
= 336 3603
imp 6288 89
all 6289
imp 6290 89
+ 3608 127
= 17 6292
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
imp 6291 6297
imp 6298 89
imp 6299 89
imp 3600 6300
imp 6301 89
imp 6302 89
imp 252 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
+ 327 298
* 59 6312
= 6313 17
imp 6314 89
imp 403 6315
imp 6316 89
imp 6317 89
imp 6311 6318
imp 6319 89
imp 6320 89
imp 3803 6321
imp 6322 89
imp 6323 89
imp 6287 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 6285 6338
imp 6339 89
imp 6281 6340
imp 6341 89
imp 6275 6342
imp 6272 6343
imp 6217 6344
imp 6248 6345
imp 6221 6346
+ 299 338
= 6348 1047
* 1161 337
s 6350
+ 6351 1
= 6352 3240
imp 6353 89
all 6354
imp 6355 89
+ 3245 6350
= 17 6357
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
imp 6356 6362
imp 6363 89
imp 6364 89
imp 3237 6365
imp 6366 89
imp 6367 89
imp 252 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
= 374 1502
imp 6377 89
all 6378
imp 6379 89
+ 1507 112
= 17 6381
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
imp 6380 6386
imp 6387 89
imp 6388 89
imp 1499 6389
imp 6390 89
imp 6391 89
imp 252 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
= 3003 6164
+ 1500 1
= 6402 1047
imp 6403 89
all 6404
imp 6405 89
= 3002 0
imp 6406 6407
= 3659 1424
imp 6409 89
all 6410
imp 6411 89
+ 1161 112
= 6413 1124
= 169 5228
imp 6415 89
all 6416
imp 6417 89
imp 6418 292
all 6419
all 6420
s 3593
* 6422 5
s 6423
= 297 6424
imp 6425 89
all 6426
imp 6427 89
* 1 6424
+ 6429 234
= 17 6430
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
imp 6428 6435
imp 6436 89
imp 6437 89
imp 6421 6438
imp 6439 89
imp 6440 89
imp 252 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
= 336 3778
imp 6450 89
all 6451
imp 6452 89
+ 3783 127
= 17 6454
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
imp 6453 6459
imp 6460 89
imp 6461 89
imp 3775 6462
imp 6463 89
imp 6464 89
imp 252 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
+ 253 327
* 59 6474
= 6475 17
imp 6476 89
imp 403 6477
imp 6478 89
imp 6479 89
imp 6473 6480
imp 6481 89
imp 6482 89
imp 6449 6483
imp 6484 89
imp 6485 89
imp 6414 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 6412 6500
imp 6501 89
imp 6408 6502
imp 6503 89
imp 6401 6504
imp 6400 6505
imp 3193 6506
imp 6376 6507
imp 6349 6508
all 6509
+ 1047 299
= 6511 1424
= 374 1573
imp 6513 89
all 6514
imp 6515 89
+ 1578 112
= 17 6517
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
imp 6516 6522
imp 6523 89
imp 6524 89
imp 1570 6525
imp 6526 89
imp 6527 89
imp 252 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
+ 1571 1
= 6537 1424
imp 6538 89
all 6539
imp 6540 89
= 6069 0
imp 6541 6542
= 4910 1389
imp 6544 89
all 6545
imp 6546 89
+ 1124 112
= 6548 2874
= 169 5341
imp 6550 89
all 6551
imp 6552 89
imp 6553 292
all 6554
all 6555
s 3768
* 6557 5
s 6558
= 297 6559
imp 6560 89
all 6561
imp 6562 89
* 1 6559
+ 6564 234
= 17 6565
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
imp 6563 6570
imp 6571 89
imp 6572 89
imp 6556 6573
imp 6574 89
imp 6575 89
imp 252 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
= 336 6424
imp 6585 89
all 6586
imp 6587 89
+ 6429 127
= 17 6589
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 6588 6594
imp 6595 89
imp 6596 89
imp 6421 6597
imp 6598 89
imp 6599 89
imp 252 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
+ 1039 253
* 59 6609
= 6610 17
imp 6611 89
imp 403 6612
imp 6613 89
imp 6614 89
imp 6608 6615
imp 6616 89
imp 6617 89
imp 6584 6618
imp 6619 89
imp 6620 89
imp 6549 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6547 6635
imp 6636 89
imp 6543 6637
imp 6638 89
imp 6071 6639
imp 6536 6640
imp 3361 6641
imp 3432 6642
imp 6512 6643
all 6644
all 6645
+ 3238 1
= 6647 1389
imp 6648 89
all 6649
imp 6650 89
= 6101 0
imp 6651 6652
= 5046 1161
imp 6654 89
all 6655
imp 6656 89
+ 2874 112
= 6658 3397
= 169 5452
imp 6660 89
all 6661
imp 6662 89
imp 6663 292
all 6664
all 6665
s 5228
* 6667 5
s 6668
= 297 6669
imp 6670 89
all 6671
imp 6672 89
* 1 6669
+ 6674 234
= 17 6675
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
imp 6673 6680
imp 6681 89
imp 6682 89
imp 6666 6683
imp 6684 89
imp 6685 89
imp 252 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
= 336 6559
imp 6695 89
all 6696
imp 6697 89
+ 6564 127
= 17 6699
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
imp 6698 6704
imp 6705 89
imp 6706 89
imp 6556 6707
imp 6708 89
imp 6709 89
imp 252 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
+ 1160 1039
* 59 6719
= 6720 17
imp 6721 89
imp 403 6722
imp 6723 89
imp 6724 89
imp 6718 6725
imp 6726 89
imp 6727 89
imp 6694 6728
imp 6729 89
imp 6730 89
imp 6659 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 6657 6745
imp 6746 89
imp 6653 6747
imp 6748 89
imp 6103 6749
imp 403 6750
imp 3557 6751
imp 3628 6752
imp 3592 6753
all 6754
all 6755
all 6756
+ 3405 1
= 6758 1161
imp 6759 89
all 6760
imp 6761 89
imp 6762 1106
= 5206 1124
imp 6764 89
all 6765
imp 6766 89
+ 3397 112
= 6768 3593
= 169 5555
imp 6770 89
all 6771
imp 6772 89
imp 6773 292
all 6774
all 6775
s 5341
* 6777 5
s 6778
= 297 6779
imp 6780 89
all 6781
imp 6782 89
* 1 6779
+ 6784 234
= 17 6785
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 6783 6790
imp 6791 89
imp 6792 89
imp 6776 6793
imp 6794 89
imp 6795 89
imp 252 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
= 336 6669
imp 6805 89
all 6806
imp 6807 89
+ 6674 127
= 17 6809
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
imp 6808 6814
imp 6815 89
imp 6816 89
imp 6666 6817
imp 6818 89
imp 6819 89
imp 252 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 1194
imp 6829 89
imp 6830 89
imp 6804 6831
imp 6832 89
imp 6833 89
imp 6769 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6767 6848
imp 6849 89
imp 6763 6850
imp 6851 89
imp 1100 6852
imp 403 6853
imp 6311 6854
imp 3803 6855
imp 6287 6856
all 6857
all 6858
all 6859
all 6860
= 1037 1124
+ 3601 1
= 6863 375
imp 6864 89
all 6865
imp 6866 89
imp 6867 1106
= 1108 2874
imp 6869 89
all 6870
imp 6871 89
= 1113 3768
s 5444
= 169 6874
imp 6875 89
all 6876
imp 6877 89
imp 6878 292
all 6879
all 6880
s 5452
* 6882 5
s 6883
= 297 6884
imp 6885 89
all 6886
imp 6887 89
* 1 6884
+ 6889 234
= 17 6890
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
imp 6888 6895
imp 6896 89
imp 6897 89
imp 6881 6898
imp 6899 89
imp 6900 89
imp 252 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6909 1197
imp 6910 89
imp 6911 89
imp 6873 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 6872 6926
imp 6927 89
imp 6868 6928
imp 6929 89
imp 1100 6930
imp 403 6931
imp 1098 6932
imp 6449 6933
imp 6862 6934
all 6935
all 6936
all 6937
all 6938
all 6939
spec 1229 338 2265
spec 6940 376 6941
spec 6861 233 6942
spec 6757 296 6943
spec 6646 6135 6944
spec 6510 377 6945
spec 6347 6132 6946
= 6220 1
+ 376 234
s 6949
+ 338 375
s 6951
= 6952 193
refl 6950
law 6954
subst 6953 6949 337 2265 6955
+ 234 375
+ 51 6957
+ 51 6958
= 1 6952
= 6952 1
+ 6958 51
+ 375 337
+ 51 6963
+ 6964 51
= 6965 1
+ 6957 51
+ 51 6967
+ 6963 51
+ 51 6969
= 6970 467
= 6969 1
+ 51 375
+ 234 6973
+ 375 467
+ 51 1108
= 6975 6976
+ 337 8
+ 5 3468
= 6978 6979
all 6980
spec 34 234 2265
spec 6981 51 6982
spec 6977 375 6983
+ 375 51
+ 234 6985
+ 337 51
+ 375 6987
= 6988 1108
+ 1 337
= 3468 6990
spec 15 375 2265
spec 6991 51 6992
refl 6986
law 6994
subst 6989 6985 6973 6993 6995
+ 6963 1
+ 375 3468
= 6997 6998
+ 337 5
+ 7000 1
= 7001 6978
all 7002
spec 23 234 2265
spec 7003 375 7004
spec 6999 51 7005
subst 6972 6986 6974 6996 7006
subst 6972 6974 6958 6984 7007
refl 6968
law 7009
subst 6971 6967 6958 7008 7010
+ 6964 1
+ 51 6997
= 7012 7013
+ 51 5
+ 7015 1
+ 51 8
= 7016 7017
all 7018
spec 23 51 2265
spec 7019 6957 7020
spec 7014 51 7021
subst 6966 6968 6959 7011 7022
s 6958
= 1 6965
+ 6958 0
s 7026
+ 6964 0
s 7028
= 7029 193
add0 6958
law 7031
refl 7027
law 7033
subst 7030 7026 6958 7032 7034
addS 6958 0
law 7036
subst 6966 7027 7024 7035 7037
refl 6962
law 7039
subst 7025 6962 7024 7038 7040
= 6951 1
+ 6973 234
+ 51 337
+ 7044 375
= 7045 1
+ 51 3002
+ 51 6069
= 7048 467
spec 6991 234 6992
refl 7047
law 7051
subst 7049 3002 6957 7050 7052
+ 7044 1
+ 51 3468
= 7054 7055
spec 7019 375 7020
spec 7056 234 7057
subst 7046 7047 6958 7053 7058
+ 1 375
= 6951 7060
= 338 1
= 1 6987
= 6987 1
+ 375 0
s 7065
+ 337 0
s 7067
= 7068 193
add0 375
law 7070
refl 7066
law 7072
subst 7069 7065 375 7071 7073
addS 375 0
law 7075
subst 7064 7066 376 7074 7076
refl 6985
law 7078
subst 7063 6985 376 7077 7079
subst 7062 6985 6973 6993 7080
refl 6949
law 7082
subst 7061 376 6973 7081 7083
subst 7042 7043 6958 7059 7084
subst 6953 6949 6958 7085 6955
subst 6961 7024 6962 7041 7086
subst 6961 6962 6959 7023 7087
subst 6960 6950 6959 7088 6955
+ 51 234
+ 6973 7090
+ 7044 6973
= 7092 1
+ 375 7090
+ 51 7094
+ 337 6973
+ 51 7096
= 7097 467
= 7096 1
+ 337 467
= 7100 7055
+ 298 8
+ 5 4849
= 7102 7103
all 7104
spec 34 375 2265
spec 7105 51 7106
spec 7101 234 7107
subst 7099 7047 6958 7053 7108
refl 7095
law 7110
subst 7098 7094 6958 7109 7111
spec 7056 7090 7057
subst 7093 7095 6959 7112 7113
+ 6973 296
+ 7044 376
= 7116 7054
= 376 1
+ 234 51
= 1108 7060
spec 15 234 2265
spec 7120 51 7121
= 1 6985
= 6985 1
+ 234 0
s 7125
= 7066 193
add0 234
law 7128
refl 7126
law 7130
subst 7127 7125 234 7129 7131
addS 234 0
law 7133
subst 7124 7126 296 7132 7134
refl 7119
law 7136
subst 7123 7119 296 7135 7137
subst 7118 7119 7090 7122 7138
refl 7115
law 7140
subst 7117 296 7090 7139 7141
+ 1 376
= 6220 7143
refl 6218
law 7145
subst 7144 376 6973 7081 7146
subst 6948 7115 7091 7142 7147
subst 6948 7091 6959 7114 7148
subst 6948 6959 6950 7089 7149
subst 6948 6950 338 6956 7150
mp 6219 6947 7151
= 374 1391
imp 7153 89
all 7154
imp 7155 89
+ 1396 112
= 17 7157
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
imp 7156 7162
imp 7163 89
imp 7164 89
imp 1388 7165
imp 7166 89
imp 7167 89
imp 252 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
* 1389 112
s 7177
+ 7178 1
= 7179 1573
imp 7180 89
all 7181
imp 7182 89
+ 1578 7177
= 17 7184
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
imp 7183 7189
imp 7190 89
imp 7191 89
imp 1570 7192
imp 7193 89
imp 7194 89
imp 252 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 7176 7203
spec 1031 337 2265
spec 7204 17 7205
mp 1709 7206 2265
mp 6217 7152 7207
* 1424 112
s 7209
+ 7210 1
= 7211 1502
imp 7212 89
all 7213
imp 7214 89
+ 1507 7209
= 17 7216
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
imp 7215 7221
imp 7222 89
imp 7223 89
imp 1499 7224
imp 7225 89
imp 7226 89
imp 252 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 4687 7235
spec 1031 375 2265
spec 7236 5 7237
mp 1733 7238 2265
mp 6190 7208 7239
* 1047 112
s 7241
+ 7242 1
= 7243 1867
imp 7244 89
all 7245
imp 7246 89
+ 1872 7241
= 17 7248
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
imp 7247 7253
imp 7254 89
imp 7255 89
imp 1864 7256
imp 7257 89
imp 7258 89
imp 252 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 5198 7267
spec 1031 234 2265
spec 7268 1 7269
mp 4635 7270 2265
mp 6163 7240 7271
* 6135 377
* 7273 1599
= 7274 1
* 5 6132
* 7276 127
* 376 7277
* 377 1
* 7279 112
* 296 7280
+ 7278 7281
* 17 377
* 7283 234
* 338 7284
* 6135 5
* 7286 127
* 376 7287
+ 7285 7288
= 7289 1
* 376 17
* 296 17
+ 7291 7292
* 338 112
* 376 112
+ 7294 7295
* 193 112
= 7296 7297
= 1 298
= 1 6951
subst 7300 6949 337 2265 7083
refl 337
law 7302
subst 7299 337 6949 7301 7303
= 7296 1
+ 4735 4759
+ 17 7306
+ 17 7307
* 6950 17
* 6952 112
= 1 7310
= 7310 1
* 6959 17
+ 51 6964
* 7314 112
= 7315 1
* 51 17
* 6958 17
+ 7317 7318
* 51 112
* 6964 112
+ 7320 7321
= 7322 1
+ 17 7318
+ 112 7321
= 7325 113
= 7321 1
* 6957 17
+ 7317 7328
* 6963 112
+ 7320 7330
= 7331 1
+ 17 7328
+ 112 7330
= 7334 113
= 7330 1
+ 4745 4772
+ 4747 5814
= 7338 1
+ 4735 4772
* 112 375
+ 7341 5814
+ 7341 1
= 7342 7343
refl 7340
law 7345
subst 7344 4772 4759 5819 7346
+ 1 5814
= 7338 7348
refl 7337
law 7350
subst 7349 4745 4735 4753 7351
subst 7339 7340 7306 7347 7352
* 6963 1
+ 4723 4722
= 7354 7355
* 7000 1
+ 4722 59
= 7357 7358
all 7359
spec 80 234 2265
spec 7360 375 7361
spec 7356 17 7362
subst 7336 7337 7306 7353 7363
refl 7333
law 7365
subst 7335 7328 7306 7364 7366
+ 1 7330
= 7331 7368
spec 56 17 2265
refl 7329
law 7371
subst 7369 7317 17 7370 7372
subst 7332 7333 7307 7367 7373
* 6964 1
+ 55 7354
= 7375 7376
* 7015 1
+ 55 59
= 7378 7379
all 7380
spec 80 51 2265
spec 7381 6957 7382
spec 7377 17 7383
subst 7327 7329 7307 7374 7384
refl 7324
law 7386
subst 7326 7318 7307 7385 7387
+ 1 7321
= 7322 7389
refl 7319
law 7391
subst 7390 7317 17 7370 7392
subst 7323 7324 7308 7388 7393
* 7314 1
+ 55 7375
= 7395 7396
spec 7381 6958 7382
spec 7397 17 7398
subst 7316 7319 7308 7394 7399
= 7310 4774
refl 7309
law 7402
subst 7401 6950 6959 7088 7403
subst 7312 7313 7308 7400 7404
subst 7311 7309 7308 7405 7403
+ 17 4759
+ 17 4735
+ 7407 7408
* 112 337
+ 112 7410
+ 112 7341
+ 7411 7412
= 7413 1
+ 4759 7408
+ 17 7415
+ 7410 7412
+ 112 7417
= 7418 113
= 7417 1
+ 4759 4735
+ 17 7421
+ 7410 7341
+ 112 7423
= 7424 113
+ 7410 1
+ 1 7410
= 7426 7427
spec 15 4759 2265
spec 7428 4735 7429
refl 7422
law 7431
subst 7425 7421 7306 7430 7432
+ 7410 113
+ 112 7426
= 7434 7435
* 127 298
+ 7437 8
+ 7437 1
+ 5 7439
= 7438 7440
all 7441
spec 34 4759 2265
spec 7442 17 7443
spec 7436 4735 7444
subst 7420 7422 7307 7433 7445
refl 7416
law 7447
subst 7419 7415 7307 7446 7448
+ 7411 1
= 7450 7435
+ 127 5
+ 7452 1
+ 127 8
= 7453 7454
all 7455
spec 23 17 2265
spec 7456 4759 7457
spec 7451 7408 7458
subst 7414 7416 7308 7449 7459
+ 7407 7292
+ 7411 7295
= 7462 7450
= 7295 1
* 7090 17
* 6973 112
= 7466 1
+ 7317 4745
+ 7320 4747
= 7469 1
+ 17 4745
+ 112 4747
= 7472 113
refl 7471
law 7474
subst 7473 4745 4735 4753 7475
+ 1 4747
= 7469 7477
refl 7468
law 7479
subst 7478 7317 17 7370 7480
subst 7470 7471 7408 7476 7481
* 6973 1
+ 55 4723
= 7483 7484
spec 7381 234 7382
spec 7485 17 7486
subst 7467 7468 7408 7482 7487
= 7295 4774
refl 7292
law 7490
subst 7489 296 7090 7139 7491
subst 7464 7465 7408 7488 7492
refl 7461
law 7494
subst 7463 7292 7408 7493 7495
+ 1 7295
= 7296 7497
= 7294 1
* 6973 17
* 7044 112
= 7501 1
+ 7317 4772
+ 7320 5814
= 7504 1
+ 17 4772
+ 112 5814
= 7507 113
refl 7506
law 7509
subst 7508 4772 4759 5819 7510
= 7504 7348
refl 7503
law 7513
subst 7512 7317 17 7370 7514
subst 7505 7506 7407 7511 7515
* 7044 1
+ 55 4722
= 7517 7518
spec 7381 375 7382
spec 7519 17 7520
subst 7502 7503 7407 7516 7521
= 7294 4774
refl 7291
law 7524
subst 7523 376 6973 7081 7525
subst 7499 7500 7407 7522 7526
refl 7293
law 7528
subst 7498 7291 7407 7527 7529
subst 7305 7461 7409 7496 7530
subst 7305 7409 7308 7460 7531
subst 7305 7308 7309 7406 7532
subst 7298 6949 337 7304 7533
* 338 1
+ 7535 7288
= 7536 7296
= 1 7284
+ 375 296
= 7539 337
imp 3466 1106
imp 2901 4551
imp 7542 89
imp 7543 89
imp 3474 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 3472 7558
imp 7559 89
imp 7541 7560
imp 7561 89
+ 337 376
= 7563 298
* 70 234
= 7565 112
imp 6272 7566
imp 1709 7567
imp 4841 7568
imp 7564 7569
imp 4909 7570
+ 298 338
= 7572 327
= 3060 127
imp 6400 7574
imp 3128 7575
imp 5038 7576
imp 7573 7577
imp 5012 7578
all 7579
+ 327 299
= 7581 253
imp 6536 3130
imp 1188 7583
imp 1151 7584
imp 7582 7585
imp 5148 7586
all 7587
all 7588
imp 403 1190
imp 3498 7590
imp 2901 7591
imp 3474 7592
imp 5309 7593
all 7594
all 7595
all 7596
imp 5323 1106
imp 5392 1194
imp 7599 89
imp 7600 89
imp 5368 7601
imp 7602 89
imp 7603 89
imp 5332 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
all 7616
imp 7617 89
imp 5330 7618
imp 7619 89
imp 7598 7620
imp 7621 89
imp 4879 1356
imp 3704 7623
imp 4855 7624
imp 7622 7625
all 7626
all 7627
all 7628
all 7629
= 5431 375
imp 7631 89
all 7632
imp 7633 89
imp 7634 1106
= 1108 1152
imp 7636 89
all 7637
imp 7638 89
= 1113 3670
imp 5479 1197
imp 7641 89
imp 7642 89
imp 7640 7643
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
imp 7654 89
all 7655
imp 7656 89
imp 7639 7657
imp 7658 89
imp 7635 7659
imp 7660 89
= 1037 1123
imp 4958 1357
imp 7662 7663
imp 7661 7664
all 7665
all 7666
all 7667
all 7668
all 7669
spec 1366 337 2265
spec 7670 375 7671
spec 7630 127 7672
spec 7597 296 7673
spec 7589 17 7674
spec 7580 5 7675
spec 7571 6132 7676
mp 7562 7677 2265
= 7563 1
subst 7300 6949 6958 7085 7083
= 7563 3468
refl 7539
law 7682
subst 7681 296 7090 7139 7683
subst 7679 7094 6958 7109 7684
subst 7679 6958 6949 7680 7685
subst 7679 6949 337 2265 7686
mp 7540 7678 7687
mp 1709 7688 2265
mp 1733 7689 2265
mp 6163 7690 7271
refl 7277
law 7692
subst 7538 7277 17 7691 7693
* 376 1
+ 7294 7695
= 7696 7296
= 1 7287
= 6949 337
imp 3526 3096
imp 3557 3134
imp 7701 89
imp 7702 89
imp 2901 7703
imp 7704 89
imp 7705 89
imp 3533 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 3531 7720
imp 7721 89
imp 7700 7722
imp 7723 89
= 3659 299
imp 7725 89
all 7726
imp 7727 89
imp 7728 1106
= 2855 327
imp 7730 89
all 7731
imp 7732 89
= 6286 1160
imp 6311 1194
imp 7735 89
imp 7736 89
imp 3704 7737
imp 7738 89
imp 7739 89
imp 7734 7740
imp 7741 89
imp 7742 89
all 7743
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
imp 7733 7754
imp 7755 89
imp 7729 7756
imp 7757 89
= 6951 298
* 6273 127
= 7760 112
imp 5198 7761
imp 6217 7762
imp 4841 7763
imp 7759 7764
imp 7758 7765
= 4910 1047
imp 7767 89
all 7768
imp 7769 89
imp 7770 4847
= 3659 253
imp 7772 89
all 7773
imp 7774 89
= 6413 1123
imp 6473 4885
imp 7777 89
imp 7778 89
imp 4958 7779
imp 7780 89
imp 7781 89
imp 7776 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
imp 7775 7796
imp 7797 89
imp 7771 7798
imp 7799 89
+ 299 337
= 7801 327
= 1452 127
imp 4687 7803
imp 3193 7804
imp 5038 7805
imp 7802 7806
imp 7800 7807
all 7808
= 5046 1424
imp 7810 89
all 7811
imp 7812 89
imp 7813 4915
= 4910 1039
imp 7815 89
all 7816
imp 7817 89
= 6548 1152
imp 6608 4988
imp 7820 89
imp 7821 89
imp 5094 7822
imp 7823 89
imp 7824 89
imp 7819 7825
imp 7826 89
imp 7827 89
all 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 7818 7839
imp 7840 89
imp 7814 7841
imp 7842 89
+ 1047 298
= 7844 253
imp 7176 3061
imp 3361 7846
imp 1151 7847
imp 7845 7848
imp 7843 7849
all 7850
all 7851
= 5206 1389
imp 7853 89
all 7854
imp 7855 89
imp 7856 5051
= 5046 1160
imp 7858 89
all 7859
imp 7860 89
= 6658 1115
imp 6718 5124
imp 7863 89
imp 7864 89
imp 5255 7865
imp 7866 89
imp 7867 89
imp 7862 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
imp 7861 7882
imp 7883 89
imp 7857 7884
imp 7885 89
imp 403 3130
imp 3557 7887
imp 2901 7888
imp 3533 7889
imp 7886 7890
all 7891
all 7892
all 7893
= 5319 1161
imp 7895 89
all 7896
imp 7897 89
imp 7898 1106
= 5206 1123
imp 7900 89
all 7901
imp 7902 89
= 6768 2866
imp 5368 6831
imp 7905 89
imp 7906 89
imp 7904 7907
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 7903 7921
imp 7922 89
imp 7899 7923
imp 7924 89
imp 6311 1356
imp 3704 7926
imp 7734 7927
imp 7925 7928
all 7929
all 7930
all 7931
all 7932
spec 7670 376 7671
spec 7933 112 7934
spec 7894 234 7935
spec 7852 17 7936
spec 7809 377 7937
spec 7766 1 7938
mp 7724 7939 2265
mp 7699 7940 2265
mp 1709 7941 2265
mp 6190 7942 7239
mp 4635 7943 2265
refl 7280
law 7945
subst 7698 7280 17 7944 7946
subst 7697 17 7280 7947 7529
subst 7537 17 7277 7694 7948
subst 7290 7293 6135 7534 7949
* 5 112
* 1 7951
* 112 234
* 5 7953
* 1 7954
* 234 375
* 112 7956
* 5 7957
* 1 7958
* 5 7341
* 1 7960
* 5 127
* 1 7962
* 127 234
* 5 7964
* 1 7965
* 127 7956
* 5 7967
* 1 7968
* 127 375
* 5 7970
* 1 7971
+ 7969 7972
+ 7966 7973
+ 7963 7974
+ 7961 7975
+ 7959 7976
+ 7955 7977
+ 7952 7978
= 1 7289
+ 7959 7961
+ 7955 7981
+ 7952 7982
+ 7975 7983
* 17 7956
* 5 7985
* 375 337
* 234 7987
* 17 7988
* 5 7989
* 234 337
* 17 7991
* 5 7992
+ 7990 7993
+ 7986 7994
+ 4736 7995
* 17 127
* 5 7997
* 17 7970
* 5 7999
* 127 7987
* 17 8001
* 5 8002
* 127 337
* 17 8004
* 5 8005
+ 8003 8006
+ 8000 8007
+ 7998 8008
+ 7996 8009
= 8010 1
+ 7961 7974
+ 7959 8012
+ 7955 8013
+ 7952 8014
+ 7963 8015
+ 8006 7995
+ 8003 8017
+ 8000 8018
+ 7998 8019
+ 4736 8020
= 8021 1
+ 7963 8014
+ 7952 8023
+ 4736 8019
+ 7998 8025
+ 7998 1
= 8026 8027
= 8025 1
+ 7963 8013
+ 7955 8030
+ 4736 8018
+ 8000 8032
+ 8000 1
= 8033 8034
= 8032 1
+ 7963 8012
+ 7959 8037
+ 4736 8017
+ 8003 8039
+ 8003 1
= 8040 8041
+ 8006 1
+ 4736 8043
+ 4736 1
+ 8006 8045
= 8044 8046
* 17 7341
+ 8048 8
+ 8048 1
+ 5 8050
= 8049 8051
all 8052
spec 34 7963 2265
spec 8053 7961 8054
spec 8047 7974 8055
refl 8038
law 8057
subst 8042 8037 7976 8056 8058
+ 4736 8041
+ 8003 8045
= 8060 8061
spec 8053 7959 8054
spec 8062 8012 8063
subst 8036 8038 7977 8059 8064
refl 8031
law 8066
subst 8035 8030 7977 8065 8067
+ 4736 8034
+ 8000 8045
= 8069 8070
spec 8053 7955 8054
spec 8071 8013 8072
subst 8029 8031 7978 8068 8073
refl 8024
law 8075
subst 8028 8023 7978 8074 8076
+ 4736 8027
+ 7998 8045
= 8078 8079
spec 8053 7952 8054
spec 8080 8014 8081
subst 8022 8024 7979 8077 8082
+ 7974 7983
+ 7963 8084
+ 7995 8009
+ 4736 8086
= 8087 8045
= 8086 1
+ 7961 7973
+ 7959 8090
+ 7955 8091
+ 7952 8092
+ 7966 8093
+ 8006 7994
+ 8003 8095
+ 8000 8096
+ 7998 8097
+ 7986 8098
= 8099 1
+ 7966 8092
+ 7952 8101
+ 7986 8097
+ 7998 8103
= 8104 8027
= 8103 1
+ 7966 8091
+ 7955 8107
+ 7986 8096
+ 8000 8109
= 8110 8034
= 8109 1
+ 7966 8090
+ 7959 8113
+ 7986 8095
+ 8003 8115
= 8116 8041
+ 7986 8043
+ 7986 1
+ 8006 8119
= 8118 8120
* 112 7987
* 17 8122
+ 8123 8
+ 8123 1
+ 5 8125
= 8124 8126
all 8127
spec 34 7966 2265
spec 8128 7961 8129
spec 8121 7973 8130
refl 8114
law 8132
subst 8117 8113 8012 8131 8133
+ 7986 8041
+ 8003 8119
= 8135 8136
spec 8128 7959 8129
spec 8137 8090 8138
subst 8112 8114 8013 8134 8139
refl 8108
law 8141
subst 8111 8107 8013 8140 8142
+ 7986 8034
+ 8000 8119
= 8144 8145
spec 8128 7955 8129
spec 8146 8091 8147
subst 8106 8108 8014 8143 8148
refl 8102
law 8150
subst 8105 8101 8014 8149 8151
+ 7986 8027
+ 7998 8119
= 8153 8154
spec 8128 7952 8129
spec 8155 8092 8156
subst 8100 8102 8015 8152 8157
+ 7973 7983
+ 7966 8159
+ 7994 8009
+ 7986 8161
= 8162 8119
= 8161 1
+ 7961 7972
+ 7959 8165
+ 7955 8166
+ 7952 8167
+ 7969 8168
+ 8006 7993
+ 8003 8170
+ 8000 8171
+ 7998 8172
+ 7990 8173
= 8174 1
+ 7969 8167
+ 7952 8176
+ 7990 8172
+ 7998 8178
= 8179 8027
= 8178 1
+ 7969 8166
+ 7955 8182
+ 7990 8171
+ 8000 8184
= 8185 8034
= 8184 1
+ 7969 8165
+ 7959 8188
+ 7990 8170
+ 8003 8190
= 8191 8041
+ 7990 8043
+ 7990 1
+ 8006 8194
= 8193 8195
* 337 298
* 375 8197
* 112 8198
* 17 8199
+ 8200 8
+ 8200 1
+ 5 8202
= 8201 8203
all 8204
spec 34 7969 2265
spec 8205 7961 8206
spec 8196 7972 8207
refl 8189
law 8209
subst 8192 8188 8090 8208 8210
+ 7990 8041
+ 8003 8194
= 8212 8213
spec 8205 7959 8206
spec 8214 8165 8215
subst 8187 8189 8091 8211 8216
refl 8183
law 8218
subst 8186 8182 8091 8217 8219
+ 7990 8034
+ 8000 8194
= 8221 8222
spec 8205 7955 8206
spec 8223 8166 8224
subst 8181 8183 8092 8220 8225
refl 8177
law 8227
subst 8180 8176 8092 8226 8228
+ 7990 8027
+ 7998 8194
= 8230 8231
spec 8205 7952 8206
spec 8232 8167 8233
subst 8175 8177 8093 8229 8234
+ 7972 7983
+ 7969 8236
+ 7993 8009
+ 7990 8238
= 8239 8194
= 8238 1
+ 7972 7982
+ 7952 8242
+ 7993 8008
+ 7998 8244
= 8245 8027
= 8244 1
+ 7972 7981
+ 7955 8248
+ 7993 8007
+ 8000 8250
= 8251 8034
= 8250 1
+ 7972 7961
+ 7959 8254
+ 7993 8006
+ 8003 8256
= 8257 8041
+ 7993 1
+ 1 7993
= 8259 8260
spec 15 7972 2265
spec 8261 7961 8262
refl 8255
law 8264
subst 8258 8254 8165 8263 8265
+ 7993 8041
+ 8003 8259
= 8267 8268
* 375 298
* 112 8270
* 17 8271
+ 8272 8
+ 8272 1
+ 5 8274
= 8273 8275
all 8276
spec 34 7972 2265
spec 8277 7959 8278
spec 8269 7961 8279
subst 8253 8255 8166 8266 8280
refl 8249
law 8282
subst 8252 8248 8166 8281 8283
+ 7993 8034
+ 8000 8259
= 8285 8286
spec 8277 7955 8278
spec 8287 7981 8288
subst 8247 8249 8167 8284 8289
refl 8243
law 8291
subst 8246 8242 8167 8290 8292
+ 7993 8027
+ 7998 8259
= 8294 8295
spec 8277 7952 8278
spec 8296 7982 8297
subst 8241 8243 8168 8293 8298
refl 8237
law 8300
subst 8240 8236 8168 8299 8301
+ 7994 1
+ 7990 8259
= 8303 8304
+ 8200 5
+ 8306 1
= 8307 8201
all 8308
spec 23 7969 2265
spec 8309 7972 8310
spec 8305 7983 8311
subst 8164 8237 8169 8302 8312
subst 8164 8169 8093 8235 8313
refl 8160
law 8315
subst 8163 8159 8093 8314 8316
+ 7995 1
+ 7986 8303
= 8318 8319
+ 8123 5
+ 8321 1
= 8322 8124
all 8323
spec 23 7966 2265
spec 8324 7973 8325
spec 8320 7983 8326
subst 8089 8160 8094 8317 8327
subst 8089 8094 8015 8158 8328
refl 8085
law 8330
subst 8088 8084 8015 8329 8331
+ 7996 1
+ 4736 8318
= 8333 8334
+ 8048 5
+ 8336 1
= 8337 8049
all 8338
spec 23 7963 2265
spec 8339 7974 8340
spec 8335 7983 8341
subst 8011 8085 8016 8332 8342
subst 8011 8016 7979 8083 8343
+ 7975 7281
+ 7996 7288
= 8346 8333
= 7288 1
+ 7952 7961
* 7090 8349
+ 7998 8006
* 6973 8351
= 8352 1
+ 7955 7959
+ 8349 8354
+ 8000 8003
+ 8351 8356
= 8357 1
+ 7961 8354
+ 7952 8359
+ 8006 8356
+ 7998 8361
= 8362 8027
= 8361 1
+ 7961 7959
+ 7955 8365
+ 8006 8003
+ 8000 8367
= 8368 8034
+ 1 8006
= 8043 8370
spec 15 7961 2265
spec 8371 7959 8372
refl 8366
law 8374
subst 8369 8365 7981 8373 8375
+ 8006 8034
+ 8000 8043
= 8377 8378
* 234 298
* 112 8380
* 17 8381
+ 8382 8
+ 8382 1
+ 5 8384
= 8383 8385
all 8386
spec 34 7961 2265
spec 8387 7955 8388
spec 8379 7959 8389
subst 8364 8366 7982 8376 8390
refl 8360
law 8392
subst 8363 8359 7982 8391 8393
+ 8351 1
+ 7998 8043
= 8395 8396
* 17 7953
+ 8398 5
+ 8399 1
+ 8398 8
= 8400 8401
all 8402
spec 23 7952 2265
spec 8403 7961 8404
spec 8397 8354 8405
subst 8358 8360 7983 8394 8406
* 51 8349
* 234 8349
+ 8408 8409
* 51 8351
* 375 8351
+ 8411 8412
= 8413 1
+ 8349 8409
+ 8351 8412
= 8416 8395
= 8412 1
* 234 7952
* 234 7961
+ 8419 8420
* 375 7998
* 375 8006
+ 8422 8423
= 8424 1
+ 7955 8420
+ 8000 8423
= 8427 8034
= 8423 1
* 234 7960
* 1 8430
* 375 8005
* 5 8432
= 8433 59
= 8432 1
* 234 7341
* 5 8436
* 375 8004
* 17 8438
= 8439 70
= 8438 1
* 7953 375
* 7970 1
* 127 4723
= 8443 8444
* 4770 1
* 234 59
= 8446 8447
all 8448
spec 86 112 2265
spec 8449 234 8450
spec 8445 375 8451
* 234 112
* 8453 375
* 375 127
* 8455 337
= 8456 5803
spec 4751 112 4752
refl 8454
law 8459
subst 8457 8453 7953 8458 8460
= 1 8456
* 8455 1
* 127 1
* 375 8464
= 8463 8465
spec 4788 112 4789
spec 8466 375 8467
subst 8462 8454 8436 8468 8460
subst 8441 8454 8442 8461 8469
subst 8441 8442 7957 8452 8470
refl 8437
law 8472
subst 8440 8436 7957 8471 8473
* 4757 7341
spec 4762 7341 4768
* 4770 7341
* 4772 8004
* 1 8004
= 8478 8479
refl 8477
law 8481
subst 8480 4770 4757 4776 8482
= 1 8478
spec 4783 7341 4790
subst 8484 8477 8430 8485 8482
subst 8435 8477 8475 8483 8486
subst 8435 8475 8437 8476 8487
subst 8435 8437 7958 8474 8488
refl 8431
law 8490
subst 8434 8430 7958 8489 8491
* 1 234
* 8493 7960
* 5823 1
* 5 4723
= 8495 8496
spec 86 1 2265
spec 85 234 8498
spec 8497 7960 8499
* 234 1
* 8501 7960
* 5831 8005
* 1 8005
= 8503 8504
spec 4751 1 4752
refl 8502
law 8507
subst 8505 8501 8493 8506 8508
= 1 8503
* 5831 1
* 375 59
= 8511 8512
spec 4788 1 4789
spec 8513 7960 8514
subst 8510 8502 8420 8515 8508
subst 8429 8502 8494 8509 8516
subst 8429 8494 8431 8500 8517
subst 8429 8431 7959 8492 8518
refl 8426
law 8520
subst 8428 8420 7959 8519 8521
+ 1 8423
= 8424 8523
= 8422 1
* 234 7951
* 1 8526
* 375 7997
* 5 8528
= 8529 59
= 8528 1
* 5 8453
* 17 8455
= 8533 70
refl 8532
law 8535
subst 8534 8453 7953 8458 8536
* 4757 112
spec 4762 112 4768
* 4770 112
* 4772 127
* 1 127
= 8541 8542
refl 8540
law 8544
subst 8543 4770 4757 4776 8545
= 1 8541
spec 4783 112 4790
subst 8547 8540 8526 8548 8545
subst 8531 8540 8538 8546 8549
subst 8531 8538 8532 8539 8550
subst 8531 8532 7954 8537 8551
refl 8527
law 8553
subst 8530 8526 7954 8552 8554
* 8493 7951
spec 8497 7951 8499
* 8501 7951
* 5831 7997
* 1 7997
= 8559 8560
refl 8558
law 8562
subst 8561 8501 8493 8506 8563
= 1 8559
spec 8513 7951 8514
subst 8565 8558 8419 8566 8563
subst 8525 8558 8556 8564 8567
subst 8525 8556 8527 8557 8568
subst 8525 8527 7955 8555 8569
refl 8421
law 8571
subst 8524 8419 7955 8570 8572
subst 8425 8426 8354 8522 8573
* 375 8027
+ 8422 4723
= 8575 8576
* 337 8
+ 4784 4722
= 8578 8579
all 8580
spec 74 234 2265
spec 8581 7952 8582
spec 8577 7961 8583
subst 8418 8421 8354 8574 8584
refl 8415
law 8586
subst 8417 8409 8354 8585 8587
+ 1 8412
= 8413 8589
= 8411 1
* 51 7952
* 51 7961
+ 8592 8593
* 51 7998
* 51 8006
+ 8595 8596
= 8597 1
+ 7952 8593
+ 7998 8596
= 8600 8027
spec 56 7961 2265
refl 8599
law 8603
subst 8601 8593 7961 8602 8604
+ 1 8596
= 8597 8606
spec 56 7952 2265
refl 8594
law 8609
subst 8607 8592 7952 8608 8610
subst 8598 8599 8349 8605 8611
* 51 8027
+ 8595 55
= 8613 8614
* 51 8
+ 238 55
= 8616 8617
all 8618
spec 74 51 2265
spec 8619 7952 8620
spec 8615 7961 8621
subst 8591 8594 8349 8612 8622
refl 8410
law 8624
subst 8590 8408 8349 8623 8625
subst 8414 8415 8355 8588 8626
spec 7485 8349 7486
subst 8353 8410 8355 8627 8628
subst 8353 8355 7983 8407 8629
* 7090 7280
* 6973 7287
= 8632 7483
= 7287 1
* 1 5823
+ 64 8635
* 8636 112
* 5 5825
+ 4740 8638
* 8639 127
= 8640 1
* 64 112
* 8635 112
+ 8642 8643
* 4740 127
* 8638 127
+ 8645 8646
= 8647 1
+ 7952 8643
+ 7998 8646
= 8650 8027
= 8646 1
* 5823 112
* 1 8653
* 5825 127
* 5 8655
= 8656 59
= 8655 1
* 5 4747
* 337 127
* 17 8660
= 8661 70
spec 5817 112 5818
refl 8659
law 8664
subst 8662 4747 7341 8663 8665
spec 5828 112 5829
subst 8658 8659 7960 8666 8667
refl 8654
law 8669
subst 8657 8653 7960 8668 8670
* 8638 1
* 5 5826
= 8672 8673
spec 85 5823 8498
spec 8674 112 8675
subst 8652 8654 7961 8671 8676
refl 8649
law 8678
subst 8651 8643 7961 8677 8679
+ 1 8646
= 8647 8681
* 4740 1
* 5 70
= 8683 8684
spec 85 5 8498
spec 8685 112 8686
refl 8644
law 8688
subst 8682 8642 7952 8687 8689
subst 8648 8649 8349 8680 8690
* 8639 1
+ 8683 8672
= 8692 8693
+ 4742 5
* 8695 1
+ 4806 59
= 8696 8697
all 8698
spec 80 64 2265
spec 8699 8635 8700
spec 8694 112 8701
subst 8641 8644 8349 8691 8702
= 7287 8542
= 7286 1
+ 5 5823
* 8706 1
+ 17 5825
* 8708 5
= 8709 1
+ 59 8495
* 5825 5
+ 69 8712
= 8713 1
+ 64 8495
+ 4740 8712
+ 4740 1
= 8716 8717
= 8712 1
* 5 4750
* 5 337
* 17 8721
= 8722 1
* 64 375
spec 8685 375 8686
* 69 337
= 8726 5803
* 1 17
= 70 8728
spec 66 5 2265
spec 8729 1 8730
refl 3060
law 8732
subst 8727 59 64 8731 8733
= 1 8726
spec 4766 1 4767
spec 84 375 8736
subst 8735 3060 8720 8737 8733
subst 8723 3060 8724 8734 8738
subst 8723 8724 8635 8725 8739
* 17 4784
= 8741 70
spec 5817 1 5818
refl 8496
law 8744
subst 8742 4723 4750 8743 8745
spec 5828 1 5829
subst 8719 8496 8720 8746 8747
subst 8719 8720 8635 8740 8748
refl 8715
law 8750
subst 8718 8495 8635 8749 8751
+ 1 8712
= 8713 8753
refl 8711
law 8755
subst 8754 59 64 8731 8756
subst 8714 8715 8636 8752 8757
* 8708 1
+ 70 5826
= 8759 8760
* 135 1
+ 489 59
= 8762 8763
all 8764
spec 80 5 2265
spec 8765 5823 8766
spec 8761 1 8767
subst 8710 8711 8636 8758 8768
= 7286 64
= 6135 1
* 6973 5
* 7044 17
= 8773 1
+ 238 5831
+ 7317 5833
= 8776 1
+ 5 5831
+ 17 5833
= 8779 25
refl 8778
law 8781
subst 8780 5831 5823 5836 8782
+ 1 5833
= 8776 8784
spec 56 5 2265
refl 8775
law 8787
subst 8785 238 5 8786 8788
subst 8777 8778 8706 8783 8789
spec 7519 5 7520
subst 8774 8775 8706 8790 8791
= 6135 8728
refl 377
law 8794
subst 8793 376 6973 7081 8795
subst 8771 8772 8706 8792 8796
refl 7279
law 8798
subst 8770 377 8706 8797 8799
subst 8705 8707 8636 8769 8800
subst 8704 7279 8636 8801 7946
subst 8634 8637 8349 8703 8802
refl 8631
law 8804
subst 8633 7280 8349 8803 8805
* 1 7287
= 7288 8807
refl 7281
law 8809
subst 8808 296 7090 7139 8810
subst 8348 8631 8350 8806 8811
subst 8348 8350 7983 8630 8812
refl 8345
law 8814
subst 8347 7281 7983 8813 8815
+ 1 7288
= 7289 8817
= 7285 1
+ 7963 7966
* 6973 8820
+ 4736 7986
* 7044 8822
= 8823 1
+ 8820 7973
+ 8822 1
+ 4736 8119
= 8826 8827
spec 8339 7966 8340
spec 8828 7973 8829
* 51 8820
* 375 8820
+ 8831 8832
* 51 8822
* 337 8822
+ 8834 8835
= 8836 1
+ 8820 8832
+ 8822 8835
= 8839 8826
= 8835 1
+ 7972 7969
spec 8261 7969 8262
* 375 7963
* 375 7966
+ 8844 8845
* 337 4736
* 337 7986
+ 8847 8848
= 8849 1
+ 7972 8845
+ 7993 8848
= 8852 8259
= 8848 1
* 375 7965
* 1 8855
* 337 7985
* 5 8857
= 8858 59
= 8857 1
* 375 7964
* 5 8861
* 337 7956
* 17 8863
= 8864 70
= 8863 1
* 375 234
* 127 8867
* 337 375
* 234 8869
= 8870 8501
spec 5817 234 5818
refl 8868
law 8873
subst 8871 8867 7956 8872 8874
* 7970 234
* 7991 1
* 234 4722
= 8877 8878
all 8513
spec 86 127 2265
spec 8880 375 8881
spec 8879 234 8882
* 8455 234
* 337 234
* 8885 375
= 8886 4750
spec 5817 127 5818
refl 8884
law 8889
subst 8887 8455 7970 8888 8890
= 1 8886
* 8885 1
* 337 8501
= 8893 8894
spec 5848 127 5849
spec 8895 234 8896
subst 8892 8884 8861 8897 8890
subst 8866 8884 8876 8891 8898
subst 8866 8876 8868 8883 8899
subst 8866 8868 7967 8875 8900
refl 8862
law 8902
subst 8865 8861 7967 8901 8903
* 5823 7964
spec 5828 7964 5829
* 5831 7964
* 5833 7956
* 1 7956
= 8908 8909
refl 8907
law 8911
subst 8910 5831 5823 5836 8912
= 1 8908
spec 5843 7964 5850
subst 8914 8907 8855 8915 8912
subst 8860 8907 8905 8913 8916
subst 8860 8905 8862 8906 8917
subst 8860 8862 7968 8904 8918
refl 8856
law 8920
subst 8859 8855 7968 8919 8921
* 4750 7965
* 8721 1
* 5 4722
= 8924 8925
spec 85 375 8498
spec 8926 7965 8927
* 4723 7965
* 4784 7985
* 1 7985
= 8930 8931
refl 8929
law 8933
subst 8932 4723 4750 8743 8934
= 1 8930
spec 5848 1 5849
spec 4787 7965 8937
subst 8936 8929 8845 8938 8934
subst 8854 8929 8923 8935 8939
subst 8854 8923 8856 8928 8940
subst 8854 8856 7969 8922 8941
refl 8851
law 8943
subst 8853 8845 7969 8942 8944
+ 1 8848
= 8849 8946
= 8847 1
* 375 7962
* 1 8949
* 337 4735
* 5 8951
= 8952 59
= 8951 1
* 5 8455
* 17 8885
= 8956 70
refl 8955
law 8958
subst 8957 8455 7970 8888 8959
* 5823 127
spec 5828 127 5829
* 5831 127
* 5833 234
= 8964 8493
refl 8963
law 8966
subst 8965 5831 5823 5836 8967
= 1 8964
spec 5843 127 5850
subst 8969 8963 8949 8970 8967
subst 8954 8963 8961 8968 8971
subst 8954 8961 8955 8962 8972
subst 8954 8955 7971 8960 8973
refl 8950
law 8975
subst 8953 8949 7971 8974 8976
* 4750 7962
spec 8926 7962 8927
* 4723 7962
* 4784 4735
* 1 4735
= 8981 8982
refl 8980
law 8984
subst 8983 4723 4750 8743 8985
= 1 8981
spec 4787 7962 8937
subst 8987 8980 8844 8988 8985
subst 8948 8980 8978 8986 8989
subst 8948 8978 8950 8979 8990
subst 8948 8950 7972 8977 8991
refl 8846
law 8993
subst 8947 8844 7972 8992 8994
subst 8850 8851 8842 8945 8995
* 337 8045
+ 8847 4722
= 8997 8998
* 298 8
* 298 1
+ 5844 9001
= 9000 9002
all 9003
spec 74 375 2265
spec 9004 7963 9005
spec 8999 7966 9006
subst 8841 8846 8842 8996 9007
subst 8841 8842 7973 8843 9008
refl 8838
law 9010
subst 8840 8832 7973 9009 9011
+ 1 8835
= 8836 9013
= 8834 1
* 51 7963
* 51 7966
+ 9016 9017
* 51 4736
* 51 7986
+ 9019 9020
= 9021 1
+ 7963 9017
+ 4736 9020
= 9024 8045
spec 56 7966 2265
refl 9023
law 9027
subst 9025 9017 7966 9026 9028
+ 1 9020
= 9021 9030
spec 56 7963 2265
refl 9018
law 9033
subst 9031 9016 7963 9032 9034
subst 9022 9023 8820 9029 9035
* 51 8045
+ 9019 55
= 9037 9038
spec 8619 7963 8620
spec 9039 7966 9040
subst 9015 9018 8820 9036 9041
refl 8833
law 9043
subst 9014 8831 8820 9042 9044
subst 8837 8838 8825 9012 9045
spec 7519 8820 7520
subst 8824 8833 8825 9046 9047
subst 8824 8825 7975 8830 9048
* 6973 7277
* 7044 7284
= 9051 7517
= 7284 1
* 1 4757
+ 64 9054
* 9055 127
+ 4740 5799
* 9057 234
= 9058 1
* 64 127
* 9054 127
+ 9060 9061
* 5799 234
+ 4805 9063
= 9064 1
+ 7963 9061
+ 4736 9063
= 9067 8045
= 9063 1
* 4757 127
* 1 9070
* 4759 234
* 5 9072
= 9073 59
= 9072 1
* 234 127
* 5 9076
* 17 8867
= 9078 70
spec 4751 127 4752
refl 9077
law 9081
subst 9079 9076 7964 9080 9082
spec 4762 127 4768
subst 9075 9077 7965 9083 9084
refl 9071
law 9086
subst 9074 9070 7965 9085 9087
* 5799 1
* 5 4760
= 9089 9090
spec 85 4757 8498
spec 9091 127 9092
subst 9069 9071 7966 9088 9093
refl 9066
law 9095
subst 9068 9061 7966 9094 9096
+ 1 9063
= 9064 9098
spec 8685 127 8686
refl 9062
law 9101
subst 9099 9060 7963 9100 9102
subst 9065 9066 8820 9097 9103
* 9057 1
+ 8683 9089
= 9105 9106
spec 8699 9054 8700
spec 9107 127 9108
subst 9059 9062 8820 9104 9109
= 7284 8493
= 7283 1
+ 1 8493
* 5 9113
* 17 8706
= 9115 1
* 5 8493
+ 59 9117
* 17 5823
+ 69 9119
= 9120 1
+ 64 9117
+ 4740 9119
= 9123 8717
= 9119 1
* 64 234
spec 8685 234 8686
= 4727 4750
refl 1452
law 9129
subst 9128 59 64 8731 9130
= 1 4727
spec 84 234 8736
subst 9132 1452 9117 9133 9130
subst 9125 1452 9126 9131 9134
subst 9125 9126 9054 9127 9135
refl 9122
law 9137
subst 9124 9117 9054 9136 9138
+ 1 9119
= 9120 9140
refl 9118
law 9142
subst 9141 59 64 8731 9143
subst 9121 9122 9055 9139 9144
* 112 8
+ 148 489
= 9146 9147
all 9148
spec 74 5 2265
spec 9149 1 9150
spec 72 8493 9151
subst 9116 9118 9055 9145 9152
= 7283 70
= 377 1
* 7090 1
= 8772 1
+ 55 8501
= 8775 1
+ 1 8501
= 8778 8
refl 9160
law 9162
subst 9161 8501 8493 8506 9163
+ 1 5831
= 8775 9165
refl 9158
law 9167
subst 9166 55 1 2949 9168
subst 9159 9160 9113 9164 9169
spec 7485 1 7486
subst 9157 9158 9113 9170 9171
= 377 64
refl 6132
law 9174
subst 9173 296 7090 7139 9175
subst 9155 9156 9113 9172 9176
refl 7276
law 9178
subst 9154 6132 9113 9177 9179
subst 9112 9114 9055 9153 9180
subst 9111 7276 9055 9181 7693
subst 9053 9056 8820 9110 9182
refl 9050
law 9184
subst 9052 7277 8820 9183 9185
* 1 7284
= 7285 9187
refl 7278
law 9189
subst 9188 376 6973 7081 9190
subst 8819 9050 8821 9186 9191
subst 8819 8821 7975 9049 9192
refl 7282
law 9194
subst 8818 7278 7975 9193 9195
subst 7290 8345 7984 8816 9196
subst 7290 7984 7979 8344 9197
subst 7980 7282 7979 9198 9195
* 5 7956
* 1 9200
+ 9201 8635
+ 9054 9202
+ 64 9203
+ 112 127
* 9204 9205
* 17 7987
* 5 9207
+ 9208 8638
+ 5799 9209
+ 4740 9210
+ 127 234
* 9211 9212
= 9213 1
+ 7952 7963
+ 9215 8014
+ 7998 4736
+ 9217 8019
= 9218 1
+ 9217 1
= 9220 8079
spec 8403 7963 8404
spec 9221 8014 9222
subst 9219 8024 7979 8077 9223
* 64 9205
* 9203 9205
+ 9225 9226
* 4740 9212
* 9210 9212
+ 9228 9229
= 9230 1
+ 9215 9226
+ 9217 9229
= 9233 9220
= 9229 1
+ 7955 7966
+ 9236 8091
+ 8000 7986
+ 9238 8096
= 9239 1
+ 9238 1
= 9241 8145
* 112 7991
* 17 9243
+ 9244 5
+ 9245 1
+ 9244 8
= 9246 9247
all 9248
spec 23 7955 2265
spec 9249 7966 9250
spec 9242 8091 9251
subst 9240 8108 8014 8143 9252
* 9054 9205
* 9202 9205
+ 9254 9255
* 5799 9212
* 9209 9212
+ 9257 9258
= 9259 1
+ 9236 9255
+ 9238 9258
= 9262 9241
= 9258 1
+ 7959 7969
+ 9265 8165
+ 8003 7990
+ 9267 8170
= 9268 1
+ 9267 1
= 9270 8213
* 234 8197
* 112 9272
* 17 9273
+ 9274 5
+ 9275 1
+ 9274 8
= 9276 9277
all 9278
spec 23 7959 2265
spec 9279 7969 9280
spec 9271 8165 9281
subst 9269 8189 8091 8211 9282
* 9201 9205
* 8635 9205
+ 9284 9285
* 9208 9212
* 8638 9212
+ 9287 9288
= 9289 1
+ 9265 9285
+ 9267 9288
= 9292 9270
= 9288 1
* 8635 127
+ 8643 9295
* 8638 234
+ 8646 9297
= 9298 1
+ 7961 9295
+ 8006 9297
= 9301 8043
= 9297 1
* 1 8961
* 5825 234
* 5 9305
= 9306 59
= 9305 1
subst 9308 8955 7971 8960 8962
refl 9304
law 9310
subst 9307 8961 7971 9309 9311
spec 8674 127 8675
subst 9303 9304 7972 9312 9313
refl 9300
law 9315
subst 9302 9295 7972 9314 9316
+ 1 9297
= 9298 9318
refl 9296
law 9320
subst 9319 8643 7961 8677 9321
subst 9299 9300 8165 9317 9322
* 8638 128
+ 8646 8672
= 9324 9325
* 112 298
* 17 9327
* 9328 8
* 9328 5
* 9328 1
+ 9330 9331
= 9329 9332
all 9333
spec 74 8635 2265
spec 9334 112 9335
spec 9326 127 9336
subst 9294 9296 8165 9323 9337
refl 9291
law 9339
subst 9293 9285 8165 9338 9340
+ 1 9288
= 9289 9342
= 9287 1
* 9201 112
* 9201 127
+ 9345 9346
* 9208 127
* 9208 234
+ 9348 9349
= 9350 1
+ 7959 9346
+ 8003 9349
= 9353 8041
= 9349 1
* 9200 127
* 1 9356
* 9207 234
* 5 9358
= 9359 59
= 9358 1
* 7956 127
* 5 9362
* 7987 234
* 17 9364
= 9365 70
= 9364 1
* 234 7970
* 375 7991
= 9369 1
* 7964 375
* 7956 1
* 234 4723
= 9372 9373
spec 8880 234 8881
spec 9374 375 9375
* 9076 375
* 8867 337
= 9378 5803
refl 9377
law 9380
subst 9379 9076 7964 9080 9381
= 1 9378
* 8867 1
* 375 8501
= 9384 9385
spec 4788 127 4789
spec 9386 375 9387
subst 9383 9377 9368 9388 9381
subst 9370 9377 9371 9382 9389
subst 9370 9371 7967 9376 9390
* 234 8455
* 375 8885
= 9393 4723
refl 9392
law 9395
subst 9394 8455 7970 8888 9396
* 7987 1
* 375 4722
= 9398 9399
spec 4788 375 4789
spec 9400 127 9401
subst 9367 9392 9368 9397 9402
subst 9367 9368 7967 9391 9403
refl 9363
law 9405
subst 9366 9362 7967 9404 9406
* 9207 1
* 17 9398
= 9408 9409
spec 4766 7956 4767
spec 9410 127 9411
subst 9361 9363 7968 9407 9412
refl 9357
law 9414
subst 9360 9356 7968 9413 9415
* 9208 1
* 5 9408
= 9417 9418
spec 85 9200 8498
spec 9419 127 9420
subst 9355 9357 7969 9416 9421
refl 9352
law 9423
subst 9354 9346 7969 9422 9424
+ 1 9349
= 9350 9426
= 9348 1
* 9200 112
* 1 9429
* 9207 127
* 5 9431
= 9432 59
= 9431 1
* 7956 112
* 5 9435
* 7987 127
* 17 9437
= 9438 70
= 9437 1
* 234 4747
* 375 8660
= 9442 4723
refl 9441
law 9444
subst 9443 4747 7341 8663 9445
spec 9400 112 9401
subst 9440 9441 8436 9446 9447
subst 9440 8436 7957 8471 9448
refl 9436
law 9450
subst 9439 9435 7957 9449 9451
spec 9410 112 9411
subst 9434 9436 7958 9452 9453
refl 9430
law 9455
subst 9433 9429 7958 9454 9456
spec 9419 112 9420
subst 9428 9430 7959 9457 9458
refl 9347
law 9460
subst 9427 9345 7959 9459 9461
subst 9351 9352 9265 9425 9462
* 9208 128
+ 9348 9417
= 9464 9465
* 112 8197
* 17 9467
* 9468 8
* 9468 5
* 9468 1
+ 9470 9471
= 9469 9472
all 9473
spec 74 9201 2265
spec 9474 112 9475
spec 9466 127 9476
subst 9344 9347 9265 9463 9477
refl 9286
law 9479
subst 9343 9284 9265 9478 9480
subst 9290 9291 9266 9341 9481
* 9209 1
+ 9417 8672
= 9483 9484
+ 9468 5
* 9486 1
+ 9471 59
= 9487 9488
all 9489
spec 80 9201 2265
spec 9490 8635 9491
spec 9485 9205 9492
subst 9264 9286 9266 9482 9493
subst 9264 9266 8091 9283 9494
refl 9261
law 9496
subst 9263 9255 8091 9495 9497
+ 1 9258
= 9259 9499
= 9257 1
* 9054 112
+ 9502 9061
* 5799 127
+ 9504 9063
= 9505 1
+ 7955 9061
+ 8000 9063
= 9508 8034
refl 9507
law 9510
subst 9509 9061 7966 9094 9511
= 9505 9098
= 9504 1
* 1 8538
* 4759 127
* 5 9516
= 9517 59
= 9516 1
subst 9519 8532 7954 8537 8539
refl 9515
law 9521
subst 9518 8538 7954 9520 9522
spec 9091 112 9092
subst 9514 9515 7955 9523 9524
refl 9503
law 9526
subst 9513 9502 7955 9525 9527
subst 9506 9507 9236 9512 9528
* 5799 128
+ 9504 9089
= 9530 9531
* 17 7410
* 9533 8
* 9533 5
* 9533 1
+ 9535 9536
= 9534 9537
all 9538
spec 74 9054 2265
spec 9539 112 9540
spec 9532 127 9541
subst 9501 9503 9236 9529 9542
refl 9256
law 9544
subst 9500 9254 9236 9543 9545
subst 9260 9261 9237 9498 9546
* 9210 1
+ 9089 9483
= 9548 9549
+ 9533 5
* 9551 1
+ 9536 59
= 9552 9553
all 9554
spec 80 9054 2265
spec 9555 9202 9556
spec 9550 9205 9557
subst 9235 9256 9237 9547 9558
subst 9235 9237 8014 9253 9559
refl 9232
law 9561
subst 9234 9226 8014 9560 9562
+ 1 9229
= 9230 9564
= 9228 1
+ 8642 9060
+ 8645 4805
= 9568 1
+ 7952 9060
+ 7998 4805
= 9571 8027
refl 9570
law 9573
subst 9572 9060 7963 9100 9574
+ 1 4805
= 9568 9576
refl 9567
law 9578
subst 9577 8642 7952 8687 9579
subst 9569 9570 9215 9575 9580
* 4740 128
+ 8645 8683
= 9582 9583
* 4742 8
* 4742 5
+ 9586 4806
= 9585 9587
all 9588
spec 74 64 2265
spec 9589 112 9590
spec 9584 127 9591
subst 9566 9567 9215 9581 9592
refl 9227
law 9594
subst 9565 9225 9215 9593 9595
subst 9231 9232 9216 9563 9596
* 9211 1
+ 8683 9548
= 9598 9599
spec 8699 9203 8700
spec 9600 9205 9601
subst 9214 9227 9216 9597 9602
subst 9214 9216 7979 9224 9603
* 9204 233
* 9211 1599
= 9606 9598
+ 1 234
= 3098 9608
spec 15 127 2265
spec 9609 112 9610
refl 9605
law 9612
subst 9607 233 9205 9611 9613
* 1 1599
= 7274 9615
= 7273 1
* 8706 9113
* 8708 8706
= 9619 1
+ 9055 9202
+ 9057 1
+ 5799 1
+ 4740 9623
= 9622 9624
+ 8695 1
+ 4742 8
= 9626 9627
all 9628
spec 23 64 2265
spec 9629 9054 9630
spec 9625 9202 9631
* 5823 9113
+ 9114 9633
* 5825 8706
+ 9115 9635
= 9636 1
+ 9055 9633
+ 9057 9635
= 9639 9622
= 9635 1
+ 8635 9201
+ 8638 1
+ 1 8638
= 9643 9644
spec 15 8635 2265
spec 9645 9201 9646
* 5823 8493
+ 8495 9648
* 5825 5823
+ 8712 9650
= 9651 1
+ 8635 9648
+ 8638 9650
= 9654 9643
= 9650 1
* 5 8909
* 5 7987
* 17 9658
= 9659 1
* 64 7956
spec 8685 7956 8686
* 59 7956
* 69 7987
* 1 7987
= 9664 9665
refl 9663
law 9667
subst 9666 59 64 8731 9668
= 1 9664
spec 84 7956 8736
subst 9670 9663 9657 9671 9668
subst 9660 9663 9661 9669 9672
subst 9660 9661 9201 9662 9673
* 375 8493
* 5 9675
* 337 5823
* 17 9677
= 9678 70
= 9677 1
* 1 8867
* 5 8869
= 9682 59
refl 9681
law 9684
subst 9683 8867 7956 8872 9685
* 4750 234
spec 8926 234 8927
* 4723 234
* 4784 375
= 9690 4750
refl 9689
law 9692
subst 9691 4723 4750 8743 9693
= 1 9690
spec 4787 234 8937
subst 9695 9689 9675 9696 9693
subst 9680 9689 9687 9694 9697
subst 9680 9687 9681 9688 9698
subst 9680 9681 8909 9686 9699
refl 9676
law 9701
subst 9679 9675 8909 9700 9702
spec 5828 8493 5829
subst 9656 9676 9657 9703 9704
subst 9656 9657 9201 9674 9705
refl 9653
law 9707
subst 9655 9648 9201 9706 9708
+ 1 9650
= 9651 9710
refl 9649
law 9712
subst 9711 8495 8635 8749 9713
subst 9652 9653 9642 9709 9714
* 5825 8
+ 8712 5826
= 9716 9717
* 9327 8
* 9327 5
* 9327 1
+ 9720 9721
= 9719 9722
all 9723
spec 74 5823 2265
spec 9724 1 9725
spec 9718 8493 9726
subst 9641 9649 9642 9715 9727
subst 9641 9642 9202 9647 9728
refl 9638
law 9730
subst 9640 9633 9202 9729 9731
+ 1 9635
= 9636 9733
refl 9634
law 9735
subst 9734 9114 9055 9153 9736
subst 9637 9638 9621 9732 9737
spec 8761 9113 8767
subst 9620 9634 9621 9738 9739
subst 9620 9621 9204 9632 9740
* 8706 6132
* 8708 377
= 9743 8759
refl 9742
law 9745
subst 9744 6132 9113 9177 9746
* 1 377
= 7273 9748
refl 6133
law 9750
subst 9749 377 8706 8797 9751
subst 9617 9742 9618 9747 9752
subst 9617 9618 9204 9741 9753
refl 6134
law 9755
subst 9616 6133 9204 9754 9756
subst 7275 9605 9206 9614 9757
subst 7275 9206 7979 9604 9758
subst 7275 7979 7282 9199 9759
subst 7275 7282 6135 7950 9760
mp 6136 7272 9761
mp 6131 2265 9762
intro 9763
gen 9764
mp 4637 4638 9765
intro 9766
dne 9767
mp 6099 2265 9768
intro 9769
gen 9770
mp 4637 4638 9771
intro 9772
dne 9773
mp 6065 2265 9774
intro 9775
gen 9776
mp 4637 4638 9777
intro 9778
dne 9779
intro 9780
intro 9781
intro 9782
gen 9783
gen 9784
gen 9785
gen 9786
gen 9787
mp 1637 6040 9788
intro 9789
mp 1215 2265 2265
intro 9791
intro 9792
mp 1217 2265 9793
intro 9794
dne 9795
spec 1110 112 2265
mp 1038 9797 2265
intro 9798
mp 1112 9796 9799
= 4732 112
= 4733 127
* 127 112
* 9803 337
= 9804 234
* 9076 298
= 9806 375
* 8867 327
= 9808 1
= 1 337
= 3659 1126
imp 9811 89
all 9812
imp 9813 89
+ 1131 327
= 17 9815
imp 9816 89
all 9817
imp 9818 89
imp 9819 89
imp 9814 9820
imp 9821 89
imp 9822 89
imp 1122 9823
imp 9824 89
imp 9825 89
imp 252 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
= 4910 2876
imp 9835 89
all 9836
imp 9837 89
+ 2881 253
= 17 9839
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
imp 9838 9844
imp 9845 89
imp 9846 89
imp 2873 9847
imp 9848 89
imp 9849 89
imp 252 9850
imp 9851 89
imp 9852 89
all 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
= 374 2876
imp 9859 89
all 9860
imp 9861 89
+ 2881 112
= 17 9863
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
imp 9862 9868
imp 9869 89
imp 9870 89
imp 2873 9871
imp 9872 89
imp 9873 89
imp 252 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
= 337 1
imp 9882 9883
imp 9858 9884
= 374 3679
imp 9886 89
all 9887
imp 9888 89
+ 3684 112
= 17 9890
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
imp 9889 9895
imp 9896 89
imp 9897 89
imp 3677 9898
imp 9899 89
imp 9900 89
imp 252 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
all 9907
imp 9908 89
imp 9909 104
imp 4982 9910
all 9911
spec 1354 253 2265
spec 9912 375 9913
spec 9885 17 9914
mp 9834 9915 2265
mp 1151 9916 2265
refl 375
law 9918
subst 9810 375 17 9917 9919
* 8493 327
= 9921 112
= 1 375
= 2855 1163
imp 9924 89
all 9925
imp 9926 89
+ 1168 298
= 17 9928
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
imp 9927 9933
imp 9934 89
imp 9935 89
imp 1159 9936
imp 9937 89
imp 9938 89
imp 252 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
= 374 1126
imp 9948 89
all 9949
imp 9950 89
+ 1131 112
= 17 9952
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
imp 9951 9957
imp 9958 89
imp 9959 89
imp 1122 9960
imp 9961 89
imp 9962 89
imp 252 9963
imp 9964 89
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
= 375 1
imp 9971 9972
imp 9834 9973
imp 9882 104
imp 4879 9975
all 9976
spec 1354 327 2265
spec 9977 234 9978
spec 9974 5 9979
mp 9947 9980 2265
mp 1188 9981 2265
refl 234
law 9983
subst 9923 234 5 9982 9984
* 70 327
= 9986 112
= 1 234
= 1101 1426
imp 9989 89
all 9990
imp 9991 89
+ 1431 337
= 17 9993
imp 9994 89
all 9995
imp 9996 89
imp 9997 89
imp 9992 9998
imp 9999 89
imp 10000 89
imp 1423 10001
imp 10002 89
imp 10003 89
imp 252 10004
imp 10005 89
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
all 10010
imp 10011 89
= 2855 1391
imp 10013 89
all 10014
imp 10015 89
+ 1396 298
= 17 10017
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
imp 10016 10022
imp 10023 89
imp 10024 89
imp 1388 10025
imp 10026 89
imp 10027 89
imp 252 10028
imp 10029 89
imp 10030 89
all 10031
imp 10032 89
imp 10033 89
all 10034
imp 10035 89
= 234 1
imp 7176 10037
imp 10036 10038
= 374 1163
imp 10040 89
all 10041
imp 10042 89
+ 1168 112
= 17 10044
imp 10045 89
all 10046
imp 10047 89
imp 10048 89
imp 10043 10049
imp 10050 89
imp 10051 89
imp 1159 10052
imp 10053 89
imp 10054 89
imp 252 10055
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
all 10061
imp 10062 89
imp 10063 104
imp 1188 10064
all 10065
spec 1354 337 2265
spec 10066 127 10067
spec 10039 1 10068
mp 10012 10069 2265
imp 741 292
all 10071
all 10072
* 373 5
s 10074
= 336 10075
imp 10076 89
all 10077
imp 10078 89
* 1 10075
+ 10080 127
= 17 10081
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
imp 10079 10086
imp 10087 89
imp 10088 89
imp 10073 10089
imp 10090 89
imp 10091 89
imp 252 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
+ 327 337
= 1113 10101
+ 1 127
+ 1 298
= 10103 10104
= 127 298
imp 10105 10106
= 9608 13
= 234 5
imp 10108 10109
all 10110
spec 46 112 2265
spec 10111 337 10112
spec 10107 327 10113
+ 253 127
= 10115 1
+ 253 298
= 1 10117
refl 10101
law 10119
subst 10118 10101 253 2265 10120
subst 10116 253 10101 10121 2265
mp 10102 10114 10122
subst 10100 112 337 10123 2265
mp 4687 10070 10124
refl 127
law 10126
subst 9988 127 1 10125 10127
subst 9987 1 127 10128 2265
subst 9922 5 234 9985 10129
subst 9809 17 375 9920 10130
intro 10131
mp 1190 2265 2265
intro 10133
intro 10134
mp 1192 2265 10135
intro 10136
dne 10137
mp 1190 10132 10138
intro 10139
mp 403 2265 2265
intro 10141
intro 10142
mp 1192 2265 10143
intro 10144
dne 10145
mp 403 10140 10146
intro 10147
mp 1193 2265 2265
intro 10149
intro 10150
mp 1195 2265 10151
intro 10152
dne 10153
mp 1193 10148 10154
intro 10155
mp 1188 2265 2265
intro 10157
intro 10158
mp 1195 2265 10159
intro 10160
dne 10161
mp 1188 10156 10162
intro 10163
mp 1196 2265 2265
intro 10165
intro 10166
mp 1198 2265 10167
intro 10168
dne 10169
mp 1196 10164 10170
intro 10171
mp 1151 2265 2265
intro 10173
intro 10174
mp 1198 2265 10175
intro 10176
dne 10177
mp 1151 10172 10178
intro 10179
mp 1199 2265 2265
intro 10181
intro 10182
mp 1201 2265 10183
intro 10184
dne 10185
mp 1199 10180 10186
intro 10187
mp 1114 2265 2265
intro 10189
intro 10190
mp 1201 2265 10191
intro 10192
dne 10193
mp 1114 10188 10194
intro 10195
mp 1202 10196 2265
mp 9807 2265 10197
intro 10198
gen 10199
mp 1204 2265 10200
intro 10201
dne 10202
mp 9805 2265 10203
intro 10204
gen 10205
mp 1207 2265 10206
intro 10207
dne 10208
mp 9802 2265 10209
intro 10210
gen 10211
mp 1210 2265 10212
intro 10213
dne 10214
mp 9801 2265 10215
intro 10216
gen 10217
mp 1213 9800 10218
intro 10219
dne 10220
intro 10221
intro 10222
intro 10223
intro 10224
intro 10225
gen 10226
gen 10227
gen 10228
gen 10229
gen 10230
gen 10231
gen 10232
mp 1367 9790 10233
intro 10234
= 336 5953
imp 10236 89
all 10237
imp 10238 89
+ 5958 127
= 17 10240
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
imp 10239 10245
imp 10246 89
imp 10247 89
imp 5951 10248
imp 10249 89
imp 10250 89
imp 252 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 5978 104
imp 10259 10260
all 10261
all 10262
imp 1354 10263
all 10264
imp 1254 104
imp 2012 10266
all 10267
all 10268
ind 1354
spec 1256 5 2265
mp 2012 10271 2265
subst 3984 51 1 5939 10272
intro 10273
intro 10274
gen 10275
gen 10276
mp 10269 10270 10277
= 17 538
imp 10279 89
imp 403 10280
imp 10281 89
imp 10282 89
all 10283
= 169 299
imp 10285 89
all 10286
imp 10287 89
imp 10288 292
all 10289
all 10290
* 3218 5
s 10292
= 374 10293
imp 10294 89
all 10295
imp 10296 89
* 1 10293
+ 10298 112
= 17 10299
imp 10300 89
all 10301
imp 10302 89
imp 10303 89
imp 10297 10304
imp 10305 89
imp 10306 89
imp 10291 10307
imp 10308 89
imp 10309 89
imp 252 10310
imp 10311 89
imp 10312 89
all 10313
imp 10314 89
imp 10315 89
all 10316
imp 10317 89
= 5 793
imp 10319 89
imp 2708 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10318 10325
spec 1325 17 2265
spec 10326 5 10327
mp 10259 10328 2265
= 17 793
imp 10330 89
imp 2708 10331
imp 10332 89
imp 10333 89
all 10334
= 336 10293
imp 10336 89
all 10337
imp 10338 89
+ 10298 127
= 17 10340
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
imp 10339 10345
imp 10346 89
imp 10347 89
imp 10291 10348
imp 10349 89
imp 10350 89
imp 252 10351
imp 10352 89
imp 10353 89
all 10354
imp 10355 89
imp 10356 89
all 10357
imp 10358 89
= 374 2121
imp 10360 89
all 10361
imp 10362 89
+ 2126 112
= 17 10364
imp 10365 89
all 10366
imp 10367 89
imp 10368 89
imp 10363 10369
imp 10370 89
imp 10371 89
imp 2118 10372
imp 10373 89
imp 10374 89
imp 252 10375
imp 10376 89
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
= 5 6132
imp 10384 89
imp 4635 10385
imp 10386 89
imp 10387 89
all 10388
imp 10389 89
imp 10383 10390
spec 1325 112 2265
spec 10391 5 10392
mp 10359 10393 2265
= 7292 1
mp 10330 2265 2265
intro 10396
intro 10397
mp 10332 2265 10398
intro 10399
dne 10400
subst 2993 17 793 10401 2995
= 7292 6132
imp 4635 3984
imp 326 10404
imp 5198 104
imp 1733 10406
all 10407
spec 10408 5 2265
spec 10405 1 10409
= 112 790
imp 10411 89
imp 365 10412
mp 365 2265 2265
intro 10414
intro 10415
mp 10413 2265 10416
intro 10417
dne 10418
mp 365 10410 10419
mp 2708 2265 2265
intro 10421
intro 10422
mp 10332 2265 10423
intro 10424
dne 10425
mp 2708 10420 10426
refl 790
law 10428
subst 10403 5 1 10427 10429
subst 10395 793 17 10402 10430
mp 10411 2265 2265
intro 10432
intro 10433
mp 10413 2265 10434
intro 10435
dne 10436
subst 4731 790 17 10431 10437
mp 2965 2265 10438
intro 10439
gen 10440
mp 10335 10394 10441
intro 10442
dne 10443
mp 37 2265 10444
intro 10445
gen 10446
mp 10284 10329 10447
intro 10448
dne 10449
intro 10450
intro 10451
gen 10452
gen 10453
intro 10454
gen 10455
mp 10265 10278 10456
mp 1355 10235 10457
intro 10458
imp 10284 89
= 112 793
imp 10461 89
imp 2708 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
s 7292
= 7 10468
imp 10469 89
all 10470
imp 10471 89
* 1 10468
+ 10473 5
= 112 10474
imp 10475 89
all 10476
imp 10477 89
imp 10478 89
imp 10472 10479
imp 10480 89
imp 10481 89
all 10482
= 234 265
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
imp 263 10488
imp 10489 89
imp 10490 89
all 10491
imp 10492 89
all 10493
spec 570 5 2265
spec 10494 1 10495
spec 568 112 10496
= 127 6132
imp 10498 89
imp 4635 10499
imp 10500 89
imp 10501 89
all 10502
imp 10503 89
spec 10502 1 2265
= 127 245
imp 10506 89
all 10507
imp 10508 89
imp 10509 89
imp 243 10510
imp 10511 89
= 375 265
imp 10513 89
all 10514
imp 10515 89
imp 10516 89
imp 263 10517
imp 10518 89
= 375 284
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
imp 282 10524
imp 10525 89
imp 10519 10526
imp 369 10527
all 10528
all 10529
= 169 378
imp 10531 89
all 10532
imp 10533 89
+ 383 17
= 127 10535
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
imp 10534 10540
imp 10541 89
imp 10542 89
imp 10530 10543
imp 10544 89
imp 10545 89
imp 10512 10546
imp 10547 89
imp 10548 89
all 10549
imp 10550 89
spec 2706 17 2265
s 7317
= 237 10553
imp 10554 89
all 10555
imp 10556 89
* 1 10553
+ 10558 51
= 112 10559
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
imp 10557 10564
imp 10565 89
* 276 127
s 10567
= 275 10568
imp 10569 89
all 10570
imp 10571 89
* 1 10568
+ 10573 273
= 234 10574
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
imp 10572 10579
imp 10580 89
imp 966 10581
imp 1285 10582
all 10583
all 10584
imp 10585 10482
imp 10586 89
imp 10587 89
imp 10566 10588
imp 10589 89
spec 10549 5 2265
mp 10566 2265 2265
= 374 299
imp 10593 89
all 10594
imp 10595 89
= 7 614
imp 10597 89
all 10598
imp 10599 89
* 1 614
+ 10601 5
= 375 10602
imp 10603 89
all 10604
imp 10605 89
imp 10606 89
imp 10600 10607
imp 10608 89
+ 10075 1
* 2511 234
s 10611
= 10610 10612
imp 10613 89
all 10614
imp 10615 89
* 1 10612
+ 10617 10074
= 375 10618
imp 10619 89
all 10620
imp 10621 89
imp 10622 89
imp 10616 10623
imp 10624 89
imp 10609 10625
imp 10596 10626
* 276 375
s 10628
= 275 10629
imp 10630 89
all 10631
imp 10632 89
* 1 10629
+ 10634 273
= 337 10635
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
imp 10633 10640
imp 10641 89
imp 756 10642
imp 2115 10643
all 10644
spec 10645 5 2265
spec 10627 1 10646
= 3468 338
imp 10648 89
all 10649
imp 10650 89
= 374 298
imp 10652 89
all 10653
imp 10654 89
= 4849 5
imp 10656 89
all 10657
imp 10658 89
= 374 5
imp 10660 89
all 10661
imp 10662 89
imp 10659 10663
imp 10655 10664
= 336 17
imp 10666 89
all 10667
imp 10668 89
imp 108 2974
imp 10669 10670
all 10671
spec 125 6 2265
spec 10672 375 10673
spec 10665 376 10674
mp 1285 10675 2265
spec 102 375 2265
mp 10651 10676 10677
mp 5948 10647 10678
mp 966 10679 2265
intro 10680
intro 10681
gen 10682
gen 10683
mp 10585 2265 10684
mp 10481 10685 2265
intro 10686
mp 10587 10592 10687
intro 10688
mp 10590 10591 10689
intro 10690
mp 10551 10552 10691
intro 10692
mp 2708 2265 10693
+ 1290 1
* 1556 17
s 10696
= 10695 10697
imp 10698 89
all 10699
imp 10700 89
* 1 10697
+ 10702 1289
= 112 10703
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
imp 10701 10708
imp 10709 89
= 336 10697
imp 10711 89
all 10712
imp 10713 89
+ 10702 127
= 112 10715
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
imp 10714 10720
imp 10721 89
* 3218 112
s 10723
= 297 10724
imp 10725 89
all 10726
imp 10727 89
* 1 10724
+ 10729 234
= 127 10730
imp 10731 89
all 10732
imp 10733 89
imp 10734 89
imp 10728 10735
imp 10736 89
= 7 10724
imp 10738 89
all 10739
imp 10740 89
+ 10729 5
= 127 10742
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
imp 10741 10747
imp 10748 89
imp 10749 4731
imp 10737 10750
* 2119 127
s 10752
= 169 10753
imp 10754 89
all 10755
imp 10756 89
* 1 10753
+ 10758 17
= 234 10759
imp 10760 89
all 10761
imp 10762 89
imp 10763 89
imp 10757 10764
imp 10765 89
= 7 10753
imp 10767 89
all 10768
imp 10769 89
+ 10758 5
= 234 10771
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
imp 10770 10776
imp 10777 89
imp 10778 104
imp 10766 10779
all 10780
= 169 614
imp 10782 89
all 10783
imp 10784 89
+ 10601 17
= 375 10786
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
imp 10785 10791
imp 10792 89
imp 10609 104
imp 10793 10794
all 10795
all 10796
= 337 692
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
imp 690 10802
imp 10803 89
= 337 839
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
imp 838 10809
imp 10810 89
imp 10811 104
imp 10804 10812
all 10813
all 10814
all 10815
spec 852 17 2265
spec 10816 5 10817
spec 10797 335 10818
spec 10781 112 10819
spec 10751 793 10820
mp 10722 10821 2265
= 297 296
imp 10823 89
all 10824
imp 10825 89
= 2747 376
imp 10827 89
all 10828
imp 10829 89
s 7295
= 7 10831
imp 10832 89
all 10833
imp 10834 89
* 1 10831
+ 10836 5
= 127 10837
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
imp 10835 10842
imp 10843 89
+ 378 1
= 10845 10724
imp 10846 89
all 10847
imp 10848 89
+ 10729 377
= 127 10850
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
imp 10849 10855
imp 10856 89
imp 10844 10857
imp 10830 10858
imp 5948 10582
all 10860
spec 10861 127 2265
spec 10859 1 10862
spec 92 335 2265
mp 10826 10863 10864
mp 10481 10865 2265
mp 10710 10822 10866
mp 10461 10694 10867
intro 10868
mp 10464 10505 10869
intro 10870
mp 10504 2265 10871
intro 10872
gen 10873
mp 10483 10497 10874
intro 10875
dne 10876
intro 10877
mp 1269 2265 2265
intro 10879
intro 10880
mp 1271 2265 10881
intro 10882
dne 10883
mp 1269 10878 10884
intro 10885
mp 998 2265 2265
intro 10887
intro 10888
mp 1271 2265 10889
intro 10890
dne 10891
mp 998 10886 10892
intro 10893
mp 1272 2265 2265
intro 10895
intro 10896
mp 1274 2265 10897
intro 10898
dne 10899
mp 1272 10894 10900
intro 10901
mp 252 2265 2265
intro 10903
intro 10904
mp 1274 2265 10905
intro 10906
dne 10907
mp 252 10902 10908
intro 10909
mp 1275 10910 2265
mp 10467 2265 10911
intro 10912
gen 10913
mp 1277 2265 10914
intro 10915
dne 10916
mp 10460 2265 10917
intro 10918
gen 10919
mp 1280 2265 10920
intro 10921
dne 10922
intro 10923
gen 10924
gen 10925
mp 1326 10459 10926
intro 10927
= 5 51
= 17 51
= 336 10553
imp 10931 89
all 10932
imp 10933 89
+ 10558 127
= 112 10935
imp 10936 89
all 10937
imp 10938 89
imp 10939 89
imp 10934 10940
imp 10941 89
= 7 10553
imp 10943 89
all 10944
imp 10945 89
+ 10558 5
= 112 10947
imp 10948 89
all 10949
imp 10950 89
imp 10951 89
imp 10946 10952
imp 10953 89
imp 10954 2969
imp 10942 10955
s 7320
= 169 10957
imp 10958 89
all 10959
imp 10960 89
* 1 10957
+ 10962 17
= 127 10963
imp 10964 89
all 10965
imp 10966 89
imp 10967 89
imp 10961 10968
imp 10969 89
= 7 10957
imp 10971 89
all 10972
imp 10973 89
+ 10962 5
= 127 10975
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
imp 10974 10980
imp 10981 89
imp 10982 104
imp 10970 10983
all 10984
= 375 692
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
imp 690 10990
imp 10991 89
= 375 839
imp 10993 89
all 10994
imp 10995 89
imp 10996 89
imp 838 10997
imp 10998 89
imp 10999 104
imp 10992 11000
all 11001
all 11002
all 11003
spec 852 5 2265
spec 11004 1 11005
spec 850 0 11006
spec 10985 17 11007
spec 10956 51 11008
mp 1242 11009 2265
mp 252 11010 2265
intro 11011
mp 1242 2265 2265
intro 11013
intro 11014
mp 1244 2265 11015
intro 11016
dne 11017
mp 1242 11012 11018
intro 11019
mp 454 2265 2265
intro 11021
intro 11022
mp 1244 2265 11023
intro 11024
dne 11025
mp 454 11020 11026
intro 11027
mp 1245 2265 2265
intro 11029
intro 11030
mp 1247 2265 11031
intro 11032
dne 11033
mp 1245 11028 11034
intro 11035
mp 1247 2265 10905
intro 11037
dne 11038
mp 252 11036 11039
intro 11040
mp 1248 11041 2265
mp 10930 2265 11042
intro 11043
gen 11044
mp 1250 2265 11045
intro 11046
dne 11047
mp 10929 2265 11048
intro 11049
gen 11050
mp 1253 2265 11051
intro 11052
dne 11053
intro 11054
gen 11055
mp 1257 10928 11056
intro 11057
spec 181 375 2265
= 3468 5
imp 11060 89
all 11061
imp 11062 89
= 2855 5
imp 11064 89
all 11065
imp 11066 89
imp 11063 11067
imp 3466 11068
= 3659 17
imp 11070 89
all 11071
imp 11072 89
= 3659 5
imp 11074 89
all 11075
imp 11076 89
imp 108 11077
imp 11073 11078
all 11079
spec 125 376 2265
spec 11080 234 11081
spec 11069 375 11082
mp 1105 11083 2265
mp 1112 11084 9799
mp 4542 11059 11085
intro 11086
dne 11087
intro 11088
mp 1107 2265 11089
+ 298 375
= 11091 327
imp 5198 3131
imp 11093 89
imp 11094 89
imp 3128 11095
imp 11096 89
imp 11097 89
imp 2781 11098
imp 11099 89
imp 11100 89
imp 11092 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
spec 1212 112 2265
+ 337 234
= 11114 298
= 1101 1391
imp 11116 89
all 11117
imp 11118 89
+ 1396 337
= 17 11120
imp 11121 89
all 11122
imp 11123 89
imp 11124 89
imp 11119 11125
imp 11126 89
imp 11127 89
imp 1388 11128
imp 11129 89
imp 11130 89
imp 252 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
all 11137
imp 11138 89
imp 7574 89
imp 4635 11140
imp 11141 89
imp 11142 89
imp 1451 11143
imp 11144 89
imp 11145 89
imp 11139 11146
imp 11147 89
imp 11148 89
imp 11115 11149
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
spec 11110 17 2265
+ 375 127
= 11159 337
= 2747 1426
imp 11161 89
all 11162
imp 11163 89
+ 1431 375
= 17 11165
imp 11166 89
all 11167
imp 11168 89
imp 11169 89
imp 11164 11170
imp 11171 89
imp 11172 89
imp 1423 11173
imp 11174 89
imp 11175 89
imp 252 11176
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
all 11182
imp 11183 89
imp 7566 89
imp 2708 11185
imp 11186 89
imp 11187 89
imp 1074 11188
imp 11189 89
imp 11190 89
imp 11184 11191
imp 11192 89
imp 11193 89
imp 11160 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
spec 11155 5 2265
spec 11197 1 2265
mp 1038 2265 2265
mp 1074 2265 2265
mp 1098 2265 2265
mp 1100 10141 2265
intro 11205
mp 1530 11204 11206
intro 11207
mp 1647 11203 11208
intro 11209
mp 1650 11202 11210
intro 11211
mp 1653 11201 11212
intro 11213
mp 11199 11200 11214
intro 11215
mp 11157 11158 11216
intro 11217
mp 11112 11113 11218
intro 11219
intro 11220
mp 1215 11090 11221
intro 11222
intro 11223
intro 11224
intro 11225
intro 11226
intro 11227
gen 11228
gen 11229
gen 11230
gen 11231
gen 11232
gen 11233
gen 11234
mp 1230 11058 11235
intro 11236
imp 1281 89
all 11238
imp 11239 89
imp 1035 11240
all 11241
imp 1254 89
all 11243
imp 11244 89
ind 1035
spec 11243 51 2265
mp 466 11247 2265
intro 11248
mp 11245 11246 11249
imp 5978 89
all 11251
imp 11252 89
spec 11251 58 2265
* 296 112
s 11255
+ 11256 1
= 11257 5953
imp 11258 89
all 11259
imp 11260 89
+ 5958 11255
= 17 11262
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
imp 11261 11267
imp 11268 89
imp 11269 89
imp 5951 11270
imp 11271 89
imp 11272 89
imp 252 11273
imp 11274 89
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
imp 1315 11281
spec 1031 5 2265
spec 11282 1 11283
mp 991 11284 2265
mp 1029 11254 11285
intro 11286
mp 11253 2265 11287
intro 11288
gen 11289
mp 1034 2265 11290
intro 11291
dne 11292
intro 11293
gen 11294
mp 11242 11250 11295
mp 1036 11237 11296
intro 11297
* 296 127
s 11299
+ 11300 1
= 11301 5953
imp 11302 89
all 11303
imp 11304 89
+ 5958 11299
= 17 11306
imp 11307 89
all 11308
imp 11309 89
imp 11310 89
imp 11305 11311
imp 11312 89
imp 11313 89
imp 5951 11314
imp 11315 89
imp 11316 89
imp 252 11317
imp 11318 89
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
all 11323
imp 11324 89
* 376 234
s 11326
+ 11327 1
= 11328 10293
imp 11329 89
all 11330
imp 11331 89
+ 10298 11326
= 17 11333
imp 11334 89
all 11335
imp 11336 89
imp 11337 89
imp 11332 11338
imp 11339 89
imp 11340 89
imp 10291 11341
imp 11342 89
imp 11343 89
imp 252 11344
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
imp 11349 89
all 11350
imp 11351 89
= 7 611
imp 11353 89
all 11354
imp 11355 89
* 1 611
+ 11357 5
= 375 11358
imp 11359 89
all 11360
imp 11361 89
imp 11362 89
imp 11356 11363
imp 11364 89
imp 11365 272
imp 10288 11366
all 11367
all 11368
imp 11369 89
imp 11340 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
imp 11375 89
all 11376
imp 756 272
imp 2115 11378
all 11379
all 11380
imp 11381 89
imp 10371 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
* 373 17
= 327 912
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
imp 910 11396
imp 11397 89
imp 11398 272
imp 904 11399
all 11400
all 11401
imp 11402 89
imp 900 11403
imp 11404 89
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
all 11409
imp 11410 89
all 11411
all 11412
spec 935 5 2265
spec 11413 1 11414
spec 933 373 11415
spec 11390 11391 11416
* 338 375
s 11418
+ 11419 1
= 11420 2121
imp 11421 89
all 11422
imp 11423 89
+ 2126 11418
= 17 11425
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
imp 11424 11430
imp 11431 89
imp 11432 89
imp 2118 11433
imp 11434 89
imp 11435 89
imp 252 11436
imp 11437 89
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
* 299 337
s 11445
+ 11446 1
= 11447 2291
imp 11448 89
all 11449
imp 11450 89
+ 2296 11445
= 17 11452
imp 11453 89
all 11454
imp 11455 89
imp 11456 89
imp 11451 11457
imp 11458 89
imp 11459 89
imp 2288 11460
imp 11461 89
imp 11462 89
imp 252 11463
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
= 112 245
imp 11472 89
all 11473
imp 11474 89
imp 11475 89
imp 243 11476
imp 11477 89
= 234 284
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
imp 282 11483
imp 11484 89
imp 10490 11485
imp 2115 11486
all 11487
all 11488
= 112 11425
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
imp 11424 11494
imp 11495 89
imp 11496 89
imp 11489 11497
imp 11498 89
imp 11499 89
imp 11478 11500
imp 11501 89
imp 11502 89
all 11503
imp 11504 89
spec 11469 5 2265
spec 11503 1 2265
= 237 10957
imp 11508 89
all 11509
imp 11510 89
+ 10962 51
= 127 11512
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
imp 11511 11517
imp 11518 89
= 467 376
imp 11520 89
all 11521
imp 11522 89
= 467 338
imp 11524 89
all 11525
imp 11526 89
* 51 127
s 11528
= 7 11529
imp 11530 89
all 11531
imp 11532 89
* 1 11529
+ 11534 5
= 234 11535
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
imp 11533 11540
imp 11541 89
imp 11542 10954
imp 11527 11543
spec 11368 0 2265
spec 11544 51 11545
spec 471 234 2265
mp 11523 11546 11547
mp 11519 11548 2265
mp 252 2265 11549
= 5 337
imp 11551 89
* 276 234
s 11553
= 275 11554
imp 11555 89
all 11556
imp 11557 89
* 1 11554
+ 11559 273
= 375 11560
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
imp 11558 11565
imp 11566 89
= 2271 299
imp 11568 89
all 11569
imp 11570 89
= 2512 1047
imp 11572 89
all 11573
imp 11574 89
* 2511 375
s 11576
= 7 11577
imp 11578 89
all 11579
imp 11580 89
* 1 11577
+ 11582 5
= 337 11583
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
imp 11581 11588
imp 11589 89
* 2511 127
s 11591
= 7 11592
imp 11593 89
all 11594
imp 11595 89
* 1 11592
+ 11597 5
= 234 11598
imp 11599 89
all 11600
imp 11601 89
imp 11602 89
imp 11596 11603
imp 11604 89
imp 11590 11605
imp 11575 11606
imp 919 11365
imp 2285 11608
all 11609
spec 11610 6 2265
spec 11607 58 11611
= 2512 6
imp 11613 89
all 11614
imp 11615 89
imp 10663 11616
spec 175 6 2265
spec 11617 337 11618
mp 369 11619 2265
mp 11571 11612 11620
= 374 327
imp 11622 89
all 11623
imp 11624 89
* 373 375
s 11626
= 7 11627
imp 11628 89
all 11629
imp 11630 89
* 1 11627
+ 11632 5
= 337 11633
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
imp 11631 11638
imp 11639 89
= 10610 11577
imp 11641 89
all 11642
imp 11643 89
+ 11582 10074
= 337 11645
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
imp 11644 11650
imp 11651 89
imp 11640 11652
imp 11625 11653
* 276 337
s 11655
= 275 11656
imp 11657 89
all 11658
imp 11659 89
* 1 11656
+ 11661 273
= 298 11662
imp 11663 89
all 11664
imp 11665 89
imp 11666 89
imp 11660 11667
imp 11668 89
imp 919 11669
imp 257 11670
all 11671
spec 11672 5 2265
spec 11654 1 11673
mp 369 11674 2265
all 11610
imp 1861 952
all 11677
all 11678
= 374 1047
imp 11680 89
all 11681
imp 11682 89
imp 846 11640
imp 11683 11684
imp 11679 11685
* 168 327
s 11687
= 7 11688
imp 11689 89
all 11690
imp 11691 89
* 1 11688
+ 11693 5
= 253 11694
imp 11695 89
all 11696
imp 11697 89
imp 11698 89
imp 11692 11699
imp 11700 89
imp 11701 919
imp 1496 11702
all 11703
all 11704
imp 11365 919
imp 2285 11706
imp 11705 11707
all 11708
* 168 253
s 11710
= 7 11711
imp 11712 89
all 11713
imp 11714 89
* 1 11711
+ 11716 5
= 1039 11717
imp 11718 89
all 11719
imp 11720 89
imp 11721 89
imp 11715 11722
imp 11723 89
imp 11724 951
imp 741 11725
all 11726
all 11727
imp 756 951
imp 959 11729
imp 11728 11730
all 11731
all 11732
* 168 1039
s 11734
= 7 11735
imp 11736 89
all 11737
imp 11738 89
* 1 11735
+ 11740 5
= 1160 11741
imp 11742 89
all 11743
imp 11744 89
imp 11745 89
imp 11739 11746
imp 11747 89
= 253 749
imp 11749 89
all 11750
imp 11751 89
imp 11752 89
imp 747 11753
imp 11754 89
imp 11748 11755
imp 741 11756
all 11757
all 11758
= 298 865
imp 11760 89
all 11761
imp 11762 89
imp 11763 89
imp 863 11764
imp 11765 89
imp 11766 11701
imp 959 11767
imp 11759 11768
all 11769
all 11770
all 11771
* 168 1160
s 11773
= 7 11774
imp 11775 89
all 11776
imp 11777 89
* 1 11774
+ 11779 5
= 1123 11780
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
imp 11778 11785
imp 11786 89
imp 11787 756
imp 741 11788
all 11789
all 11790
imp 966 11724
imp 959 11792
imp 11791 11793
all 11794
all 11795
all 11796
all 11797
= 1152 944
imp 11799 89
all 11800
imp 11801 89
imp 11802 89
imp 942 11803
imp 11804 89
imp 11805 756
imp 741 11806
all 11807
all 11808
= 1160 749
imp 11810 89
all 11811
imp 11812 89
imp 11813 89
imp 747 11814
imp 11815 89
imp 966 11816
imp 959 11817
imp 11809 11818
all 11819
all 11820
all 11821
all 11822
all 11823
spec 975 234 2265
spec 11824 127 11825
spec 11798 112 11826
spec 11772 17 11827
spec 11733 338 11828
spec 11709 5 11829
spec 11686 1 11830
mp 11676 11831 2265
mp 10288 11832 2265
mp 272 11833 2265
mp 11365 11675 11834
mp 11567 11621 11835
intro 11836
= 25 298
imp 11838 89
all 11839
imp 11840 89
imp 3984 89
imp 11842 10663
imp 121 11843
spec 210 5 2265
spec 11844 337 11845
= 374 6
imp 11847 89
all 11848
imp 11849 89
imp 11850 121
spec 503 5 2265
spec 11851 337 11852
mp 10288 11853 2265
mp 11841 11846 11854
mp 11552 11855 2265
mp 369 11837 11856
mp 291 2265 11857
intro 11858
* 6 17
s 11860
+ 11861 1
* 2103 127
s 11863
= 11862 11864
imp 11865 89
all 11866
imp 11867 89
* 1 11864
+ 11869 11860
= 234 11870
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
imp 11868 11875
imp 11876 89
subst 3871 5 337 2265 4142
+ 1049 1
* 1865 127
s 11880
= 11879 11881
imp 11882 89
all 11883
imp 11884 89
* 1 11881
+ 11886 1048
= 234 11887
imp 11888 89
all 11889
imp 11890 89
imp 11891 89
imp 11885 11892
imp 11893 89
= 7 6138
imp 11895 89
all 11896
imp 11897 89
* 1 6138
+ 11899 5
= 127 11900
imp 11901 89
all 11902
imp 11903 89
imp 11904 89
imp 11898 11905
imp 11906 89
= 1101 6138
imp 11908 89
all 11909
imp 11910 89
+ 11899 337
= 127 11912
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
imp 11911 11917
imp 11918 89
= 2855 6165
imp 11920 89
all 11921
imp 11922 89
* 1 6165
+ 11924 298
= 234 11925
imp 11926 89
all 11927
imp 11928 89
imp 11929 89
imp 11923 11930
imp 11931 89
= 7 6165
imp 11933 89
all 11934
imp 11935 89
+ 11924 5
= 234 11937
imp 11938 89
all 11939
imp 11940 89
imp 11941 89
imp 11936 11942
imp 11943 89
imp 11944 9883
imp 11932 11945
= 169 6192
imp 11947 89
all 11948
imp 11949 89
* 1 6192
+ 11951 17
= 375 11952
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
imp 11950 11957
imp 11958 89
= 7 6192
imp 11960 89
all 11961
imp 11962 89
+ 11951 5
= 375 11964
imp 11965 89
all 11966
imp 11967 89
imp 11968 89
imp 11963 11969
imp 11970 89
imp 11971 104
imp 11959 11972
all 11973
= 169 11627
imp 11975 89
all 11976
imp 11977 89
+ 11632 17
= 337 11979
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
imp 11978 11984
imp 11985 89
imp 11640 104
imp 11986 11987
all 11988
all 11989
= 298 692
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
imp 690 11995
imp 11996 89
= 298 839
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
imp 838 12002
imp 12003 89
imp 12004 104
imp 11997 12005
all 12006
all 12007
all 12008
spec 852 112 2265
spec 12009 17 12010
spec 11990 337 12011
spec 11974 375 12012
spec 11946 1 12013
* 299 234
s 12015
= 1101 12016
imp 12017 89
all 12018
imp 12019 89
* 1 12016
+ 12021 337
= 375 12022
imp 12023 89
all 12024
imp 12025 89
imp 12026 89
imp 12020 12027
imp 12028 89
= 2855 299
imp 12030 89
all 12031
imp 12032 89
= 3659 1047
imp 12034 89
all 12035
imp 12036 89
* 1047 375
s 12038
= 7 12039
imp 12040 89
all 12041
imp 12042 89
* 1 12039
+ 12044 5
= 337 12045
imp 12046 89
all 12047
imp 12048 89
imp 12049 89
imp 12043 12050
imp 12051 89
imp 12052 11944
imp 12037 12053
spec 11610 337 2265
spec 12054 375 12055
spec 92 338 2265
mp 12033 12056 12057
mp 12029 12058 2265
mp 11919 12014 12059
= 169 655
imp 12061 89
all 12062
imp 12063 89
* 1 655
+ 12065 17
= 234 12066
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
imp 12064 12071
imp 12072 89
subst 12073 5 337 2265 2265
mp 11907 12060 12074
subst 11894 375 1 12075 2265
subst 11877 337 5 11878 12076
mp 291 2265 12077
intro 12078
mp 11552 11859 12079
intro 12080
dne 12081
intro 12082
intro 12083
gen 12084
gen 12085
mp 10291 2265 12086
mp 11340 12087 2265
intro 12088
mp 11343 11550 12089
intro 12090
mp 11346 11507 12091
intro 12092
mp 11505 11506 12093
intro 12094
intro 12095
mp 11369 2265 2265
intro 12097
intro 12098
mp 11371 2265 12099
intro 12100
dne 12101
mp 11369 12096 12102
intro 12103
mp 11340 2265 2265
intro 12105
intro 12106
mp 11371 2265 12107
intro 12108
dne 12109
mp 11340 12104 12110
intro 12111
mp 11372 12112 2265
mp 11471 2265 12113
intro 12114
gen 12115
mp 11374 2265 12116
intro 12117
dne 12118
mp 11444 2265 12119
intro 12120
gen 12121
mp 11377 11417 12122
intro 12123
dne 12124
intro 12125
mp 900 2265 2265
intro 12127
intro 12128
mp 981 2265 12129
intro 12130
dne 12131
mp 900 12126 12132
intro 12133
mp 979 2265 2265
intro 12135
intro 12136
mp 981 2265 12137
intro 12138
dne 12139
mp 979 12134 12140
intro 12141
mp 982 2265 2265
intro 12143
intro 12144
mp 984 2265 12145
intro 12146
dne 12147
mp 982 12142 12148
intro 12149
mp 984 2265 10905
intro 12151
dne 12152
mp 252 12150 12153
intro 12154
mp 985 12155 2265
mp 11352 2265 12156
intro 12157
gen 12158
mp 987 2265 12159
intro 12160
dne 12161
mp 11325 2265 12162
intro 12163
gen 12164
mp 990 2265 12165
intro 12166
dne 12167
intro 12168
gen 12169
gen 12170
mp 1032 11298 12171
intro 12172
* 373 337
s 12174
= 7 12175
imp 12176 89
all 12177
imp 12178 89
* 1 12175
+ 12180 5
= 298 12181
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
imp 12179 12186
imp 12187 89
imp 12188 89
all 12189
imp 951 89
all 12191
imp 12192 89
= 253 265
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
imp 263 12198
imp 12199 89
imp 12200 89
all 12201
imp 12202 89
all 12203
spec 570 375 2265
spec 12204 234 12205
spec 12193 5 12206
= 169 12175
imp 12208 89
all 12209
imp 12210 89
+ 12180 17
= 298 12212
imp 12213 89
all 12214
imp 12215 89
imp 12216 89
imp 12211 12217
imp 12218 89
* 335 298
s 12220
= 7 12221
imp 12222 89
all 12223
imp 12224 89
* 1 12221
+ 12226 5
= 327 12227
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
imp 12225 12232
imp 12233 89
* 335 375
s 12235
= 169 12236
imp 12237 89
all 12238
imp 12239 89
* 1 12236
+ 12241 17
= 337 12242
imp 12243 89
all 12244
imp 12245 89
imp 12246 89
imp 12240 12247
imp 12248 89
= 7 12236
imp 12250 89
all 12251
imp 12252 89
+ 12241 5
= 337 12254
imp 12255 89
all 12256
imp 12257 89
imp 12258 89
imp 12253 12259
imp 12260 89
imp 12261 104
imp 12249 12262
* 296 337
s 12264
= 169 12265
imp 12266 89
all 12267
imp 12268 89
* 1 12265
+ 12270 17
= 298 12271
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
imp 12269 12276
imp 12277 89
= 7 12265
imp 12279 89
all 12280
imp 12281 89
+ 12270 5
= 298 12283
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
imp 12282 12288
imp 12289 89
imp 12290 104
imp 12278 12291
all 12292
* 373 298
s 12294
= 169 12295
imp 12296 89
all 12297
imp 12298 89
* 1 12295
+ 12300 17
= 327 12301
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
imp 12299 12306
imp 12307 89
= 7 12295
imp 12309 89
all 12310
imp 12311 89
+ 12300 5
= 327 12313
imp 12314 89
all 12315
imp 12316 89
imp 12317 89
imp 12312 12318
imp 12319 89
imp 12320 104
imp 12308 12321
all 12322
all 12323
= 253 692
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
imp 690 12329
imp 12330 89
= 253 839
imp 12332 89
all 12333
imp 12334 89
imp 12335 89
imp 838 12336
imp 12337 89
imp 12338 104
imp 12331 12339
all 12340
all 12341
all 12342
spec 852 234 2265
spec 12343 127 12344
spec 12324 17 12345
spec 12293 1 12346
spec 12263 5 12347
imp 12234 12261
imp 1490 12349
imp 904 11702
all 12351
spec 12352 17 2265
spec 12350 1 12353
mp 1855 12354 2265
mp 12188 12355 2265
mp 10609 12348 12356
mp 10793 12357 2265
subst 12234 1 5 12358 2265
mp 12219 2265 12359
intro 12360
gen 12361
mp 12190 12207 12362
intro 12363
dne 12364
intro 12365
intro 12366
intro 12367
gen 12368
gen 12369
gen 12370
gen 12371
gen 12372
gen 12373
gen 12374
mp 976 12173 12375
intro 12376
imp 598 519
imp 480 12378
all 12379
+ 234 17
+ 12381 1
= 12382 5
imp 12383 89
all 12384
imp 12385 89
imp 12386 89
imp 12380 12387
imp 12388 89
imp 12389 89
imp 480 12390
imp 12391 89
imp 12392 89
all 12393
+ 1684 1
= 12395 5
imp 12396 89
all 12397
imp 12398 89
imp 12399 89
imp 522 12400
imp 12401 89
imp 12402 89
imp 480 12403
imp 12404 89
imp 12405 89
all 12406
imp 12407 89
spec 532 113 2265
spec 12408 5 12409
imp 951 272
imp 1285 12411
all 12412
all 12413
imp 12414 89
imp 1338 12415
imp 12416 89
imp 12417 89
all 12418
imp 12419 89
imp 12420 89
all 12421
imp 12422 89
imp 919 872
imp 904 12424
all 12425
all 12426
imp 12427 89
all 12428
= 3098 5
imp 12430 89
all 12431
imp 12432 89
imp 2987 519
imp 480 12434
all 12435
= 1108 5
imp 12437 89
all 12438
imp 12439 89
imp 951 872
imp 1285 12441
all 12442
all 12443
imp 12444 89
all 12445
imp 12446 89
imp 12440 12447
imp 12436 12448
imp 480 12449
imp 11701 872
imp 741 12451
all 12452
all 12453
imp 12454 89
all 12455
imp 12456 89
imp 11063 12457
imp 522 12458
imp 480 12459
all 12460
= 1039 749
imp 12462 89
all 12463
imp 12464 89
imp 12465 89
imp 747 12466
imp 12467 89
imp 12468 872
imp 741 12469
all 12470
all 12471
imp 12472 89
all 12473
imp 12474 89
imp 10659 12475
imp 522 12476
imp 480 12477
all 12478
all 12479
spec 885 127 2265
spec 12480 112 12481
spec 12461 17 12482
spec 12450 1 12483
mp 480 12484 2265
mp 12380 12485 2265
= 3098 12381
imp 12487 89
all 12488
imp 12489 89
= 1108 1684
imp 12491 89
all 12492
imp 12493 89
imp 12399 12440
imp 12494 12495
= 3468 17
imp 12497 89
all 12498
imp 12499 89
imp 108 11063
imp 12500 12501
all 12502
spec 125 127 2265
spec 12503 7452 12504
spec 12496 1 12505
= 7452 7452
spec 12488 5 2265
refl 7452
law 12509
mp 12507 12508 12510
intro 12511
mp 12490 12506 12512
mp 12386 12513 2265
mp 12433 12486 12514
imp 11701 272
imp 369 12516
all 12517
all 12518
imp 12519 89
imp 2633 12520
imp 12521 89
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
= 336 11256
imp 12529 89
all 12530
imp 12531 89
* 1 11256
+ 12533 127
= 5 12534
imp 12535 89
all 12536
imp 12537 89
imp 12538 89
imp 12532 12539
imp 12540 89
= 127 11358
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
imp 11356 12546
imp 12547 89
= 112 11358
imp 12549 89
all 12550
imp 12551 89
imp 12552 89
imp 11356 12553
imp 12554 89
imp 12548 12555
imp 1285 12556
all 12557
all 12558
imp 12559 89
imp 12541 12560
imp 12561 89
imp 12562 89
all 12563
imp 2987 646
imp 480 12565
all 12566
= 8 375
imp 12568 89
all 12569
imp 12570 89
imp 12571 727
imp 480 12572
all 12573
* 376 127
s 12575
= 169 12576
imp 12577 89
all 12578
imp 12579 89
* 1 12576
+ 12581 17
= 5 12582
imp 12583 89
all 12584
imp 12585 89
imp 12586 89
imp 12580 12587
imp 12588 89
= 234 749
imp 12590 89
all 12591
imp 12592 89
imp 12593 89
imp 747 12594
imp 12595 89
imp 12596 763
imp 369 12597
all 12598
all 12599
imp 12600 89
imp 12589 12601
imp 12602 89
imp 12603 89
all 12604
imp 12605 89
imp 515 12606
imp 12574 12607
imp 723 12608
imp 515 602
imp 480 12610
all 12611
= 5 10786
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
imp 10785 12617
imp 12618 89
= 375 912
imp 12620 89
all 12621
imp 12622 89
imp 12623 89
imp 910 12624
imp 12625 89
= 112 912
imp 12627 89
all 12628
imp 12629 89
imp 12630 89
imp 910 12631
imp 12632 89
imp 12626 12633
imp 741 12634
all 12635
all 12636
imp 12637 89
imp 12619 12638
imp 12639 89
imp 12640 89
all 12641
imp 12642 89
imp 598 12643
imp 12612 12644
imp 594 12645
all 12646
spec 779 1 2265
spec 778 5 12648
spec 12647 112 12649
spec 12609 17 12650
mp 476 12651 2265
mp 12567 12652 2265
= 12395 17
imp 12654 89
all 12655
imp 12656 89
= 113 1684
imp 12658 89
all 12659
imp 12660 89
= 128 3266
imp 12662 89
all 12663
imp 12664 89
+ 3266 1
= 12666 5
imp 12667 89
all 12668
imp 12669 89
imp 12670 857
imp 12665 12671
= 3098 17
imp 12673 89
all 12674
imp 12675 89
imp 108 12433
imp 12676 12677
all 12678
spec 125 17 2265
spec 12679 12381 12680
spec 12672 5 12681
+ 17 234
= 12683 12381
spec 12659 234 2265
+ 1 112
= 113 12686
spec 15 17 2265
spec 12687 234 12688
mp 12684 12685 12689
intro 12690
mp 12661 12682 12691
mp 12657 12692 2265
mp 117 12653 12693
= 2747 340
imp 12695 89
all 12696
imp 12697 89
+ 345 375
= 17 12699
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
imp 12698 12704
imp 12705 89
imp 11724 272
imp 331 12707
all 12708
all 12709
imp 12710 89
imp 12706 12711
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
spec 12717 1 2265
imp 951 12555
imp 1285 12721
all 12722
all 12723
imp 12724 89
imp 12541 12725
imp 12726 89
spec 12523 17 2265
mp 12541 2265 2265
= 234 11633
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
imp 11631 12734
imp 12735 89
= 127 11633
imp 12737 89
all 12738
imp 12739 89
imp 12740 89
imp 11631 12741
imp 12742 89
imp 12736 12743
imp 10655 12744
= 234 912
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
imp 910 12750
imp 12751 89
imp 12626 12752
imp 331 12753
all 12754
spec 12755 5 2265
spec 12745 1 12756
mp 1285 12757 2265
* 373 327
s 12759
= 7 12760
imp 12761 89
all 12762
imp 12763 89
* 1 12760
+ 12765 5
= 253 12766
imp 12767 89
all 12768
imp 12769 89
imp 12770 89
imp 12764 12771
imp 12772 89
imp 12773 12736
imp 10655 12774
imp 11724 12626
imp 331 12776
all 12777
spec 12778 5 2265
spec 12775 1 12779
mp 1285 12780 2265
mp 951 12781 2265
mp 12548 12758 12782
intro 12783
intro 12784
gen 12785
gen 12786
mp 12724 12729 12787
intro 12788
mp 12727 12728 12789
intro 12790
mp 12525 12720 12791
intro 12792
intro 12793
mp 12559 2265 2265
intro 12795
intro 12796
mp 12561 2265 12797
intro 12798
dne 12799
mp 12559 12794 12800
intro 12801
intro 12729
intro 12803
mp 12561 2265 12804
intro 12805
dne 12806
mp 12541 12802 12807
intro 12808
mp 12562 12809 2265
mp 12719 2265 12810
intro 12811
gen 12812
mp 12564 12694 12813
intro 12814
dne 12815
mp 12528 2265 12816
intro 12817
gen 12818
mp 12429 12515 12819
intro 12820
dne 12821
intro 12822
mp 12386 2265 2265
intro 12824
intro 12825
mp 12388 2265 12826
intro 12827
dne 12828
mp 12386 12823 12829
intro 12830
mp 12380 2265 2265
intro 12832
intro 12833
mp 12388 2265 12834
intro 12835
dne 12836
mp 12380 12831 12837
intro 12838
mp 12389 2265 2265
intro 12840
intro 12841
mp 12391 2265 12842
intro 12843
dne 12844
mp 12389 12839 12845
intro 12846
mp 480 2265 2265
intro 12848
intro 12849
mp 12391 2265 12850
intro 12851
dne 12852
mp 480 12847 12853
intro 12854
mp 12392 12855 2265
mp 12423 2265 12856
intro 12857
gen 12858
mp 12394 12410 12859
intro 12860
dne 12861
gen 12862
gen 12863
gen 12864
gen 12865
mp 936 12377 12866
intro 12867
= 169 127
imp 12869 89
all 12870
imp 12871 89
imp 919 12555
imp 12872 12873
all 12874
all 12875
imp 12876 89
all 12877
imp 12878 89
imp 515 12879
all 12880
spec 12880 5 2265
spec 92 5 2265
mp 4369 12882 12883
intro 12884
= 169 335
imp 12886 89
all 12887
imp 12888 89
imp 12889 12873
all 12890
all 12891
imp 12892 89
all 12893
imp 12894 89
imp 653 12895
imp 12880 12896
all 12897
imp 451 873
all 12899
all 12900
imp 12901 89
all 12902
imp 12903 89
imp 2370 12904
ind 12880
= 0 265
imp 12907 89
all 12908
imp 12909 89
imp 12910 89
imp 263 12911
imp 12912 89
imp 11365 12913
imp 451 12914
all 12915
all 12916
spec 12902 0 2265
spec 181 5 2265
imp 97 10663
imp 2453 12920
spec 10672 0 10673
spec 12921 5 12922
mp 451 12923 2265
spec 97 5 2265
mp 2370 12924 12925
mp 4364 12919 12926
intro 12927
dne 12928
intro 12929
intro 12930
gen 12931
gen 12932
mp 12917 12918 12933
intro 12934
intro 12935
mp 12905 12906 12936
mp 515 2265 2265
= 169 296
imp 12939 89
all 12940
imp 12941 89
imp 951 763
imp 12942 12943
all 12944
all 12945
imp 12946 89
all 12947
imp 12948 89
imp 11640 89
all 12950
imp 919 89
all 12952
imp 12953 89
= 327 265
imp 12955 89
all 12956
imp 12957 89
imp 12958 89
imp 263 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
all 12964
spec 570 234 2265
spec 12965 127 12966
spec 12954 5 12967
imp 11701 12633
imp 995 12969
all 12970
all 12971
imp 12972 89
all 12973
imp 12974 89
* 335 234
s 12976
= 169 12977
imp 12978 89
all 12979
imp 12980 89
* 1 12977
+ 12982 17
= 5 12983
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
imp 12981 12988
imp 12989 89
imp 12752 12633
imp 904 12991
all 12992
all 12993
imp 12994 89
imp 12990 12995
imp 12996 89
imp 12997 89
all 12998
= 467 234
imp 13000 89
all 13001
imp 13002 89
= 59 375
imp 13004 89
all 13005
imp 13006 89
imp 2987 13007
imp 480 13008
all 13009
* 296 375
s 13011
= 169 13012
imp 13013 89
all 13014
imp 13015 89
* 1 13012
+ 13017 17
= 5 13018
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
imp 13016 13023
imp 13024 89
= 375 944
imp 13026 89
all 13027
imp 13028 89
imp 13029 89
imp 942 13030
imp 13031 89
= 112 944
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
imp 942 13037
imp 13038 89
imp 13032 13039
imp 1285 13040
all 13041
all 13042
imp 13043 89
imp 13025 13044
imp 13045 89
imp 13046 89
all 13047
imp 13048 89
imp 2987 13049
imp 13010 13050
imp 13003 13051
= 467 375
imp 13053 89
all 13054
imp 13055 89
= 59 337
imp 13057 89
all 13058
imp 13059 89
imp 515 13060
imp 480 13061
all 13062
= 5 12212
imp 13064 89
all 13065
imp 13066 89
imp 13067 89
imp 12211 13068
imp 13069 89
= 337 11694
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
imp 11692 13075
imp 13076 89
= 112 11694
imp 13078 89
all 13079
imp 13080 89
imp 13081 89
imp 11692 13082
imp 13083 89
imp 13077 13084
imp 741 13085
all 13086
all 13087
imp 13088 89
imp 13070 13089
imp 13090 89
imp 13091 89
all 13092
imp 13093 89
imp 12571 13094
imp 13063 13095
imp 13056 13096
all 13097
= 298 749
imp 13099 89
all 13100
imp 13101 89
imp 13102 89
imp 747 13103
imp 13104 89
imp 13105 763
imp 741 13106
all 13107
all 13108
imp 13109 89
imp 737 13110
imp 13111 89
imp 13112 89
all 13113
imp 13114 89
imp 515 13115
imp 730 13116
imp 723 13117
all 13118
all 13119
spec 779 5 2265
spec 13120 112 13121
spec 13098 17 13122
spec 13052 1 13123
mp 594 13124 2265
= 8 337
imp 13126 89
all 13127
imp 13128 89
imp 13129 13007
imp 480 13130
spec 13131 1 2265
mp 480 13132 2265
= 128 375
imp 13134 89
all 13135
imp 13136 89
= 25 234
imp 13138 89
all 13139
imp 13140 89
imp 12433 108
imp 13141 13142
spec 125 1 2265
spec 124 112 13144
spec 13143 234 13145
mp 598 13146 2265
mp 13137 13147 2265
mp 12571 13133 13148
intro 13149
intro 13150
gen 13151
mp 605 13125 13152
= 3468 127
imp 13154 89
all 13155
imp 13156 89
imp 10659 108
imp 11841 13158
spec 124 375 13144
spec 13159 112 13160
* 335 337
s 13162
= 7 13163
imp 13164 89
all 13165
imp 13166 89
* 1 13163
+ 13168 5
= 298 13169
imp 13170 89
all 13171
imp 13172 89
imp 13173 89
imp 13167 13174
imp 13175 89
= 8 298
imp 13177 89
all 13178
imp 13179 89
imp 13176 13180
= 8 327
imp 13182 89
all 13183
imp 13184 89
imp 951 13185
all 13186
= 8 253
imp 13188 89
all 13189
imp 13190 89
imp 12200 13191
all 13192
all 13193
spec 784 375 2265
spec 13194 234 13195
spec 13187 17 13196
spec 13181 1 13197
mp 11640 13198 2265
mp 13129 13161 13199
mp 13157 13200 2265
mp 598 13153 13201
imp 11724 13039
imp 5948 13203
all 13204
all 13205
imp 13206 89
all 13207
imp 13208 89
spec 13207 1 2265
= 5 234
imp 13211 89
= 374 337
imp 13213 89
all 13214
imp 13215 89
= 375 12313
imp 13217 89
all 13218
imp 13219 89
imp 13220 89
imp 12312 13221
imp 13222 89
= 127 12313
imp 13224 89
all 13225
imp 13226 89
imp 13227 89
imp 12312 13228
imp 13229 89
imp 13223 13230
imp 13216 13231
= 234 11694
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
imp 11692 13237
imp 13238 89
imp 13077 13239
imp 369 13240
all 13241
spec 13242 5 2265
spec 13232 1 13243
mp 904 13244 2265
* 373 253
s 13246
= 7 13247
imp 13248 89
all 13249
imp 13250 89
* 1 13247
+ 13252 5
= 1039 13253
imp 13254 89
all 13255
imp 13256 89
imp 13257 89
imp 13251 13258
imp 13259 89
imp 13260 13223
imp 13216 13261
imp 11748 13077
imp 369 13263
all 13264
spec 13265 5 2265
spec 13262 1 13266
mp 904 13267 2265
mp 11701 13268 2265
mp 12752 13245 13269
intro 13270
spec 11844 234 11845
spec 11851 234 11852
mp 995 13273 2265
mp 4155 13272 13274
mp 13212 13275 2265
mp 904 13271 13276
mp 12633 2265 13277
intro 13278
* 6 298
s 13280
= 169 13281
imp 13282 89
all 13283
imp 13284 89
* 1 13281
+ 13286 17
= 127 13287
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
imp 13285 13292
imp 13293 89
subst 3871 5 234 2265 4142
* 376 327
s 13296
= 7 13297
imp 13298 89
all 13299
imp 13300 89
* 1 13297
+ 13302 5
= 253 13303
imp 13304 89
all 13305
imp 13306 89
imp 13307 89
imp 13301 13308
imp 13309 89
* 338 298
s 13311
= 7 13312
imp 13313 89
all 13314
imp 13315 89
* 1 13312
+ 13317 5
= 127 13318
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
imp 13316 13323
imp 13324 89
= 336 13297
imp 13326 89
all 13327
imp 13328 89
+ 13302 127
= 253 13330
imp 13331 89
all 13332
imp 13333 89
imp 13334 89
imp 13329 13335
imp 13336 89
* 338 253
s 13338
= 297 13339
imp 13340 89
all 13341
imp 13342 89
* 1 13339
+ 13344 234
= 1039 13345
imp 13346 89
all 13347
imp 13348 89
imp 13349 89
imp 13343 13350
imp 13351 89
= 7 13339
imp 13353 89
all 13354
imp 13355 89
+ 13344 5
= 1039 13357
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
imp 13356 13362
imp 13363 89
imp 13364 4731
imp 13352 13365
* 299 1039
s 13367
= 169 13368
imp 13369 89
all 13370
imp 13371 89
* 1 13368
+ 13373 17
= 1160 13374
imp 13375 89
all 13376
imp 13377 89
imp 13378 89
imp 13372 13379
imp 13380 89
= 7 13368
imp 13382 89
all 13383
imp 13384 89
+ 13373 5
= 1160 13386
imp 13387 89
all 13388
imp 13389 89
imp 13390 89
imp 13385 13391
imp 13392 89
imp 13393 104
imp 13381 13394
all 13395
* 373 1160
s 13397
= 169 13398
imp 13399 89
all 13400
imp 13401 89
* 1 13398
+ 13403 17
= 1123 13404
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
imp 13402 13409
imp 13410 89
= 7 13398
imp 13412 89
all 13413
imp 13414 89
+ 13403 5
= 1123 13416
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
imp 13415 13421
imp 13422 89
imp 13423 104
imp 13411 13424
all 13425
all 13426
= 1152 692
imp 13428 89
all 13429
imp 13430 89
imp 13431 89
imp 690 13432
imp 13433 89
= 1152 839
imp 13435 89
all 13436
imp 13437 89
imp 13438 89
imp 838 13439
imp 13440 89
imp 13441 104
imp 13434 13442
all 13443
all 13444
all 13445
spec 852 327 2265
spec 13446 298 13447
spec 13427 234 13448
spec 13396 112 13449
spec 13366 1 13450
mp 13337 13451 2265
mp 13310 13452 2265
subst 13325 112 1 13453 2265
intro 13454
* 6 253
s 13456
= 169 13457
imp 13458 89
all 13459
imp 13460 89
* 1 13457
+ 13462 17
= 1039 13463
imp 13464 89
all 13465
imp 13466 89
imp 13467 89
imp 13461 13468
imp 13469 89
subst 9923 234 5 13295 9984
subst 13470 5 234 13471 2265
mp 13310 13455 13472
subst 13294 234 5 13295 13473
mp 12633 2265 13474
intro 13475
mp 13212 13279 13476
intro 13477
dne 13478
intro 13479
intro 13480
gen 13481
gen 13482
mp 12972 13210 13483
intro 13484
intro 13485
mp 12994 2265 2265
intro 13487
intro 13488
mp 12996 2265 13489
intro 13490
dne 13491
mp 12994 13486 13492
intro 13493
mp 12990 2265 2265
intro 13495
intro 13496
mp 12996 2265 13497
intro 13498
dne 13499
mp 12990 13494 13500
intro 13501
mp 12997 13502 2265
mp 13209 2265 13503
intro 13504
gen 13505
mp 12999 13202 13506
intro 13507
dne 13508
mp 12975 2265 13509
intro 13510
gen 13511
mp 12951 12968 13512
intro 13513
dne 13514
mp 12949 2265 13515
intro 13516
gen 13517
mp 12878 12938 13518
intro 13519
dne 13520
intro 13521
= 25 168
imp 13523 89
all 13524
imp 13525 89
imp 186 108
imp 13526 13527
spec 124 193 13144
spec 13528 17 13529
spec 102 1 2265
mp 102 13530 13531
mp 653 13532 2265
mp 515 13522 13533
intro 13534
intro 13535
gen 13536
mp 12898 12937 13537
mp 12881 12885 13538
intro 13539
intro 13540
intro 13541
gen 13542
gen 13543
gen 13544
gen 13545
mp 886 12868 13546
intro 13547
+ 700 5
= 13549 234
imp 13550 89
all 13551
imp 13552 89
imp 13553 89
imp 838 13554
imp 13555 89
+ 700 17
= 13557 234
imp 13558 89
all 13559
imp 13560 89
imp 13561 89
imp 690 13562
imp 13563 89
= 374 12977
imp 13565 89
all 13566
imp 13567 89
* 12977 1
+ 13569 112
= 13570 375
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
imp 13568 13575
imp 13576 89
= 7 12977
imp 13578 89
all 13579
imp 13580 89
+ 13569 5
= 13582 375
imp 13583 89
all 13584
imp 13585 89
imp 13586 89
imp 13581 13587
imp 13588 89
imp 13589 3984
imp 13577 13590
* 13012 1
+ 13592 17
= 13593 337
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
imp 13016 13598
imp 13599 89
= 7 13012
imp 13601 89
all 13602
imp 13603 89
+ 13592 5
= 13605 337
imp 13606 89
all 13607
imp 13608 89
imp 13609 89
imp 13604 13610
imp 13611 89
imp 13612 104
imp 13600 13613
all 13614
= 809 298
imp 13616 89
all 13617
imp 13618 89
imp 13619 89
imp 808 13620
imp 13621 89
= 539 298
imp 13623 89
all 13624
imp 13625 89
imp 13626 89
imp 537 13627
imp 13628 89
imp 13629 104
imp 13622 13630
all 13631
all 13632
spec 828 127 2265
spec 13633 258 13634
spec 13615 5 13635
spec 13591 1 13636
+ 12982 5
= 375 13638
imp 13639 89
all 13640
imp 13641 89
imp 13642 89
imp 13581 13643
imp 13644 89
imp 13645 13589
* 743 1
+ 13647 5
= 13648 337
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
imp 747 13653
imp 13654 89
imp 756 13655
all 13656
= 298 265
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
imp 263 13662
imp 13663 89
= 553 298
imp 13665 89
all 13666
imp 13667 89
imp 13668 89
imp 263 13669
imp 13670 89
imp 13664 13671
all 13672
all 13673
spec 833 127 2265
spec 13674 112 13675
spec 13657 17 13676
spec 13646 5 13677
mp 699 13678 2265
mp 13564 13637 13679
spec 13646 1 13677
mp 846 13681 2265
mp 13556 13680 13682
intro 13683
intro 13684
gen 13685
gen 13686
gen 13687
gen 13688
gen 13689
mp 853 13548 13690
intro 13691
mp 263 2265 2265
intro 13693
intro 13694
mp 271 2265 13695
intro 13696
dne 13697
mp 263 2265 13698
mp 269 2265 2265
intro 13700
intro 13701
mp 271 2265 13702
intro 13703
dne 13704
spec 13559 1 2265
* 658 5
+ 13707 17
= 13708 1
subst 9988 127 265 2265 10127
= 13708 42
= 700 691
spec 66 259 2265
spec 13712 1 13713
refl 553
law 13715
subst 13711 552 264 13714 13716
subst 13709 265 127 13710 13717
mp 554 13706 13718
intro 13719
mp 13561 2265 13720
intro 13721
gen 13722
mp 268 13705 13723
intro 13724
dne 13725
mp 557 13699 13726
intro 13727
intro 13728
gen 13729
gen 13730
gen 13731
gen 13732
mp 834 13692 13733
intro 13734
imp 795 89
all 13736
+ 790 17
= 791 13738
= 10103 12686
imp 13740 4639
spec 10111 17 10112
spec 13741 790 13742
+ 7292 127
= 13744 1
+ 6132 112
+ 7292 112
= 13746 13747
imp 515 3984
imp 121 13749
spec 214 5 2265
spec 13750 1 13751
= 374 296
imp 13753 89
all 13754
imp 13755 89
= 336 376
imp 13757 89
all 13758
imp 13759 89
+ 1289 112
= 13761 375
+ 6132 127
= 13763 375
imp 13764 204
imp 13762 13765
imp 13760 13766
= 297 338
imp 13768 89
all 13769
imp 13770 89
+ 377 127
= 13772 337
+ 7695 234
= 13774 337
imp 13775 204
imp 13773 13776
imp 13771 13777
all 13778
= 2747 299
imp 13780 89
all 13781
imp 13782 89
+ 339 234
= 13784 298
+ 7535 17
= 13786 298
imp 13787 204
imp 13785 13788
imp 13783 13789
all 13790
all 13791
+ 300 112
= 13793 327
* 299 1
+ 13795 17
= 13796 327
imp 13797 204
imp 13794 13798
imp 3766 13799
all 13800
all 13801
all 13802
= 791 253
= 794 253
imp 13805 204
imp 13804 13806
imp 789 13807
all 13808
all 13809
all 13810
all 13811
spec 803 234 2265
spec 13812 127 13813
spec 13803 17 13814
spec 13792 112 13815
spec 13779 1 13816
spec 13767 5 13817
mp 13756 13818 2265
mp 795 13819 2265
mp 792 13820 2265
mp 108 13752 13821
= 13744 375
= 13746 375
imp 13824 515
imp 13823 13825
imp 3229 13826
+ 377 234
= 13828 337
+ 7695 127
= 13830 337
imp 13831 204
imp 13829 13832
imp 3395 13833
all 13834
+ 339 375
= 13836 298
imp 13837 13788
imp 3591 13838
all 13839
all 13840
spec 13803 112 13814
spec 13841 17 13842
spec 13835 5 13843
spec 13827 1 13844
mp 789 13845 2265
mp 792 13846 2265
mp 795 13847 2265
mp 204 13822 13848
subst 3871 5 1 13849 4142
subst 4144 1 5 13850 4197
refl 13738
law 13852
subst 13748 5 1 13851 13853
= 1 13761
refl 794
law 13856
subst 13855 794 234 2265 13857
subst 9972 794 13738 13854 13858
subst 13745 234 13738 13859 2265
mp 13739 13743 13860
mp 2965 2265 13861
intro 13862
gen 13863
mp 13737 2265 13864
intro 13865
dne 13866
mp 37 2265 13867
intro 13868
gen 13869
mp 812 2265 13870
intro 13871
dne 13872
intro 13873
mp 820 2265 2265
intro 13875
intro 13876
mp 822 2265 13877
intro 13878
dne 13879
mp 820 13874 13880
intro 13881
mp 537 2265 2265
intro 13883
intro 13884
mp 822 2265 13885
intro 13886
dne 13887
mp 537 13882 13888
intro 13889
mp 823 13890 2265
intro 13891
mp 813 2265 2265
intro 13893
intro 13894
mp 815 2265 13895
intro 13896
dne 13897
mp 813 13892 13898
intro 13899
mp 808 2265 2265
intro 13901
intro 13902
mp 815 2265 13903
intro 13904
dne 13905
mp 808 13900 13906
intro 13907
mp 816 13908 2265
intro 13909
intro 13910
gen 13911
gen 13912
gen 13913
gen 13914
mp 829 13735 13915
intro 13916
s 13744
+ 13918 1
= 13919 13744
imp 13920 89
all 13921
imp 13922 89
spec 181 791 2265
+ 13761 1
= 13925 13744
imp 13926 89
all 13927
imp 13928 89
= 13919 13761
imp 13930 89
all 13931
imp 13932 89
+ 7295 234
s 13934
+ 13935 1
+ 7291 127
= 13936 13937
imp 13938 89
all 13939
imp 13940 89
+ 13937 1
= 13942 5
imp 13943 89
all 13944
imp 13945 89
= 13936 5
imp 13947 89
all 13948
imp 13949 89
imp 13946 13950
imp 13941 13951
* 338 127
+ 13953 375
s 13954
+ 13955 1
= 13956 17
imp 13957 89
all 13958
imp 13959 89
= 13956 5
imp 13961 89
all 13962
imp 13963 89
imp 108 13964
imp 13960 13965
all 13966
s 791
spec 125 13968 2265
spec 13967 794 13969
spec 13952 791 13970
+ 7292 296
+ 13972 1
= 13973 13761
imp 13974 89
all 13975
imp 13976 89
= 13919 13972
imp 13978 89
all 13979
imp 13980 89
+ 7295 376
= 13936 13982
imp 13983 89
all 13984
imp 13985 89
+ 13982 1
= 13987 5
imp 13988 89
all 13989
imp 13990 89
imp 13991 13950
imp 13986 13992
+ 790 335
spec 13967 13994 13969
spec 13993 794 13995
+ 7292 335
+ 13997 1
= 13998 13972
imp 13999 89
all 14000
imp 14001 89
= 13919 13997
imp 14003 89
all 14004
imp 14005 89
+ 7295 296
= 13936 14007
imp 14008 89
all 14009
imp 14010 89
+ 14007 1
= 14012 5
imp 14013 89
all 14014
imp 14015 89
imp 14016 13950
imp 14011 14017
+ 790 373
spec 13967 14019 13969
spec 14018 13994 14020
= 13968 14019
= 13918 1
imp 14023 13950
spec 110 13968 2265
spec 14024 14019 14025
= 1 13997
addS 790 112
law 14028
refl 14019
law 14030
subst 14027 14019 13968 14029 14031
mp 14022 14026 14032
mp 14006 14021 14033
+ 7292 1
= 14035 7292
imp 14036 89
all 14037
imp 14038 89
+ 7295 1
= 14040 7295
imp 14041 89
all 14042
imp 14043 89
+ 7295 5
= 14012 14045
imp 14046 89
all 14047
imp 14048 89
imp 2982 14049
imp 14044 14050
+ 13953 1
= 14052 13953
imp 14053 89
all 14054
imp 14055 89
+ 13953 17
+ 14057 1
+ 13953 5
= 14058 14059
imp 14060 89
all 14061
imp 14062 89
imp 108 14063
imp 14056 14064
all 14065
+ 12015 1
= 14067 112
imp 14068 89
all 14069
imp 14070 89
+ 12015 17
+ 14072 1
= 14073 135
imp 14074 89
all 14075
imp 14076 89
imp 108 14077
imp 14071 14078
all 14079
all 14080
spec 144 790 2265
spec 14081 790 14082
spec 14066 373 14083
spec 14051 335 14084
spec 92 790 2265
mp 14039 14085 14086
mp 789 14087 2265
mp 14002 14034 14088
mp 13981 13996 14089
+ 1289 1
= 14091 13761
imp 14092 89
all 14093
imp 14094 89
= 13973 1289
imp 14096 89
all 14097
imp 14098 89
= 13987 7291
imp 14100 89
all 14101
imp 14102 89
+ 7291 1
= 14104 5
imp 14105 89
all 14106
imp 14107 89
imp 14108 13991
imp 14103 14109
+ 13953 338
+ 14111 1
= 14112 17
imp 14113 89
all 14114
imp 14115 89
= 14112 5
imp 14117 89
all 14118
imp 14119 89
imp 108 14120
imp 14116 14121
all 14122
spec 125 13994 2265
spec 14123 793 14124
spec 14110 794 14125
* 296 168
+ 14127 1
= 14128 1289
imp 14129 89
all 14130
imp 14131 89
= 13973 14127
imp 14133 89
all 14134
imp 14135 89
* 376 373
= 13987 14137
imp 14138 89
all 14139
imp 14140 89
+ 14137 1
= 14142 5
imp 14143 89
all 14144
imp 14145 89
imp 14146 13991
imp 14141 14147
* 335 6
spec 14123 14149 14124
spec 14148 793 14150
= 13994 14149
= 13972 1
imp 14153 13991
spec 110 13994 2265
spec 14154 14149 14155
= 1 14127
mulS 335 5
law 14158
refl 14149
law 14160
subst 14157 14149 13994 14159 14161
mp 14152 14156 14162
mp 14136 14151 14163
= 14142 377
imp 14165 89
all 14166
imp 14167 89
imp 10663 14168
imp 10830 14169
= 1101 338
imp 14171 89
all 14172
imp 14173 89
+ 6135 1
= 14175 339
imp 14176 89
all 14177
imp 14178 89
imp 108 14179
imp 14174 14180
all 14181
= 2855 112
imp 14183 89
all 14184
imp 14185 89
* 299 17
+ 14187 1
= 14188 148
imp 14189 89
all 14190
imp 14191 89
imp 108 14192
imp 14186 14193
all 14194
all 14195
spec 157 335 2265
spec 14196 335 14197
spec 14182 6 14198
spec 14170 1 14199
mp 10826 14200 10864
mp 186 14201 2265
mp 14132 14164 14202
mp 14099 14126 14203
= 794 794
spec 14093 17 2265
mp 14205 14206 13857
intro 14207
mp 14095 14204 14208
mp 13977 14090 14209
mp 13933 13971 14210
= 794 791
= 13761 1
imp 14213 13946
spec 110 794 2265
spec 14214 791 14215
= 1 13744
refl 791
law 14218
subst 14217 791 234 2265 14219
subst 14213 234 791 14220 2265
mp 14212 14216 14221
mp 13929 14211 14222
mp 13923 13924 14223
intro 14224
imp 204 89
spec 442 1 2265
spec 441 5 14227
mp 14226 14228 2265
mp 186 14225 14229
intro 14230
dne 14231
intro 14232
intro 14233
intro 14234
gen 14235
gen 14236
gen 14237
gen 14238
gen 14239
gen 14240
mp 804 13917 14241
intro 14242
+ 5 264
= 14244 127
spec 13139 264 2265
* 5 658
+ 17 14247
= 14248 1
= 25 42
spec 15 5 2265
spec 14250 264 14251
subst 14249 265 127 13710 14252
mp 14245 14246 14253
intro 14254
mp 13141 2265 14255
intro 14256
gen 14257
mp 268 13705 14258
intro 14259
dne 14260
intro 14261
gen 14262
gen 14263
gen 14264
gen 14265
mp 785 14243 14266
intro 14267
* 6 234
s 14269
* 14270 1
* 12977 17
s 14272
= 14271 14273
imp 14274 89
all 14275
imp 14276 89
imp 4113 14277
all 14278
imp 14279 89
all 14280
imp 204 602
imp 480 14282
all 14283
* 6 375
s 14285
* 14286 1
* 11627 17
s 14288
= 14287 14289
imp 14290 89
all 14291
imp 14292 89
imp 653 14293
all 14294
imp 14295 89
all 14296
imp 14297 89
imp 14284 14298
imp 594 14299
spec 672 17 2265
spec 14300 5 14301
mp 723 14302 2265
mp 730 14303 2265
+ 12982 112
= 5 14305
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
imp 13568 14310
imp 14311 89
imp 919 12633
imp 904 14313
all 14314
all 14315
imp 14316 89
imp 14312 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
s 13707
* 657 234
+ 14324 17
* 14323 14325
+ 234 14326
= 14327 692
imp 14328 89
all 14329
imp 14330 89
imp 14331 89
imp 690 14332
imp 14333 89
* 13012 112
s 14335
* 13011 337
+ 14337 127
* 14336 14338
+ 337 14339
= 14340 749
imp 14341 89
all 14342
imp 14343 89
imp 14344 89
imp 747 14345
imp 14346 89
imp 756 14347
imp 741 14348
all 14349
all 14350
imp 14351 89
imp 14334 14352
imp 14353 89
s 552
* 258 127
+ 14356 5
* 14355 14357
+ 127 14358
spec 14320 14359 2265
= 25 657
imp 14361 89
all 14362
imp 14363 89
imp 121 11850
spec 175 5 2265
spec 14365 258 14366
= 128 657
imp 14368 89
all 14369
imp 14370 89
= 25 127
imp 14372 89
all 14373
imp 14374 89
= 113 234
imp 14376 89
all 14377
imp 14378 89
imp 12433 121
imp 14379 14380
= 128 17
imp 14382 89
all 14383
imp 14384 89
imp 108 857
imp 14385 14386
all 14387
spec 125 5 2265
spec 14388 112 14389
spec 14381 258 14390
mp 14375 14391 2265
+ 11528 1
= 14393 657
imp 14394 89
all 14395
imp 14396 89
= 128 11528
imp 14398 89
all 14399
imp 14400 89
* 51 234
= 3098 14402
imp 14403 89
all 14404
imp 14405 89
+ 14402 1
= 14407 5
imp 14408 89
all 14409
imp 14410 89
imp 14411 12433
imp 14406 14412
= 1108 17
imp 14414 89
all 14415
imp 14416 89
imp 108 12440
imp 14417 14418
all 14419
spec 125 112 2265
spec 14420 7320 14421
spec 14413 258 14422
= 112 7320
imp 4731 12433
spec 110 112 2265
spec 14425 7320 14426
= 1 11528
spec 56 112 2265
refl 7320
law 14430
subst 14428 7320 112 14429 14431
mp 14424 14427 14432
mp 14401 14423 14433
= 14407 790
imp 14435 89
all 14436
imp 14437 89
imp 12433 14438
imp 5994 14439
= 467 296
imp 14441 89
all 14442
imp 14443 89
+ 7317 1
= 14445 1289
imp 14446 89
all 14447
imp 14448 89
imp 108 14449
imp 14444 14450
all 14451
= 14445 148
imp 14453 89
all 14454
imp 14455 89
imp 108 14456
imp 723 14457
all 14458
all 14459
spec 157 51 2265
spec 14460 168 14461
spec 14452 112 14462
spec 14440 112 14463
mp 2521 14464 6003
spec 92 112 2265
mp 3936 14465 14466
mp 14397 14434 14467
mp 14371 14392 14468
mp 14364 14367 14469
mp 690 2265 14470
* 1 14357
+ 14472 127
* 14473 259
+ 14474 5
= 14359 14475
spec 14329 14473 2265
s 700
* 14478 14325
+ 234 14479
* 1 14325
+ 14481 234
* 14482 658
+ 14483 17
= 14480 14484
s 13569
* 12976 375
+ 14487 5
* 14486 14488
+ 375 14489
* 1 14488
+ 14491 375
* 14492 12977
+ 14493 5
= 14490 14494
all 14495
s 13592
* 13011 17
+ 14498 5
* 14497 14499
+ 17 14500
* 1 14499
+ 14502 17
* 14503 13012
+ 14504 5
= 14501 14505
all 14506
all 14507
spec 685 258 2265
spec 14508 127 14509
spec 14496 5 14510
spec 14485 1 14511
mp 14476 14477 14512
intro 14513
mp 14331 14471 14514
intro 14515
mp 14334 2265 14516
= 13647 14339
imp 14518 89
all 14519
imp 14520 89
* 12175 1
= 14522 5
imp 14523 89
all 14524
imp 14525 89
+ 298 5
= 14527 12212
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
imp 12211 14532
imp 14533 89
imp 14526 14534
imp 12219 14535
+ 14487 112
* 14273 14537
= 169 12221
imp 14539 89
all 14540
imp 14541 89
+ 12226 17
= 327 14543
imp 14544 89
all 14545
imp 14546 89
imp 14547 89
imp 14542 14548
imp 14549 89
* 12221 1
= 14551 5
imp 14552 89
all 14553
imp 14554 89
+ 327 5
= 14556 14543
imp 14557 89
all 14558
imp 14559 89
imp 14560 89
imp 14542 14561
imp 14562 89
imp 14555 14563
imp 14550 14564
all 14565
= 169 12760
imp 14567 89
all 14568
imp 14569 89
+ 12765 17
= 253 14571
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
imp 14570 14576
imp 14577 89
* 12760 1
= 14579 5
imp 14580 89
all 14581
imp 14582 89
+ 253 5
= 14584 14571
imp 14585 89
all 14586
imp 14587 89
imp 14588 89
imp 14570 14589
imp 14590 89
imp 14583 14591
imp 14578 14592
all 14593
all 14594
= 1039 692
imp 14596 89
all 14597
imp 14598 89
imp 14599 89
imp 690 14600
imp 14601 89
+ 1039 5
= 14603 692
imp 14604 89
all 14605
imp 14606 89
imp 14607 89
imp 690 14608
imp 14609 89
imp 704 14610
imp 14602 14611
all 14612
all 14613
all 14614
spec 718 375 2265
spec 14615 234 14616
spec 14595 5 14617
spec 14566 1 14618
spec 14536 14538 14619
mp 756 14620 2265
= 13647 14336
imp 14622 89
all 14623
imp 14624 89
* 376 337
s 14626
* 14627 127
s 14628
= 14522 14629
imp 14630 89
all 14631
imp 14632 89
* 14629 5
= 14522 14634
imp 14635 89
all 14636
imp 14637 89
imp 14633 14638
= 14551 17
imp 14640 89
all 14641
imp 14642 89
= 14551 69
imp 14644 89
all 14645
imp 14646 89
imp 14643 14647
all 14648
spec 500 14270 2265
spec 14649 14273 14650
spec 14639 14537 14651
= 7 375
imp 14653 89
all 14654
imp 14655 89
* 6 337
s 14657
* 14658 1
= 14659 14629
imp 14660 89
all 14661
imp 14662 89
imp 14656 14663
spec 14664 5 2265
mp 741 14665 2265
mp 14625 14652 14666
mp 14521 14621 14667
intro 14668
intro 14669
gen 14670
gen 14671
mp 14351 14517 14672
intro 14673
mp 14354 14360 14674
intro 14675
mp 14322 2265 14676
intro 14677
gen 14678
mp 14281 14304 14679
intro 14680
dne 14681
intro 14682
intro 14683
intro 14684
gen 14685
gen 14686
gen 14687
gen 14688
mp 780 14268 14689
intro 14690
mp 690 2265 2265
intro 14692
intro 14693
mp 698 2265 14694
intro 14695
dne 14696
mp 690 2265 14697
mp 696 2265 2265
intro 14699
intro 14700
mp 698 2265 14701
intro 14702
dne 14703
+ 375 17
= 14705 14305
imp 14706 89
all 14707
imp 14708 89
= 13569 17
imp 14710 89
all 14711
+ 13017 127
= 1380 14713
imp 14714 89
all 14715
imp 14716 89
* 8 12977
+ 14718 112
= 14705 14719
spec 14715 8 2265
* 18 13012
+ 14722 127
= 12686 14723
* 5 12977
+ 14725 112
subst 9810 375 14726 2265 9919
* 17 13012
+ 14728 127
+ 14729 1
= 14730 14723
* 13012 5
= 1 14732
refl 13569
law 14734
subst 14733 13569 17 2265 14735
subst 2993 17 13569 14736 2995
+ 14729 14732
= 14738 1
* 1 7964
+ 4757 112
+ 7965 14741
+ 5 14742
+ 8493 14743
+ 14740 14744
+ 1 14745
= 1 14723
= 14723 1
+ 7965 4757
+ 5 14749
+ 8493 14750
+ 14740 14751
+ 1 14752
+ 14753 112
+ 7985 4759
+ 17 14755
+ 5823 14756
+ 9200 14757
+ 5 14758
+ 14759 127
= 14760 1
+ 14752 112
+ 1 14762
+ 14758 127
+ 5 14764
= 14765 8
= 14764 1
+ 14751 112
+ 14740 14768
+ 14757 127
+ 9200 14770
+ 9200 1
= 14771 14772
= 14770 1
+ 14750 112
+ 8493 14775
+ 14756 127
+ 5823 14777
+ 5823 1
= 14778 14779
= 14777 1
+ 14749 112
+ 5 14782
+ 14755 127
+ 17 14784
= 14785 25
+ 14755 1
+ 4759 1
+ 7985 14788
= 14787 14789
+ 8122 5
+ 14791 1
+ 8122 8
= 14792 14793
all 14794
spec 23 7965 2265
spec 14795 4757 14796
spec 14790 112 14797
refl 14783
law 14799
subst 14786 14782 14742 14798 14800
+ 14756 1
+ 17 14787
= 14802 14803
+ 112 8
= 159 14805
all 14806
spec 23 5 2265
spec 14807 14749 14808
spec 14804 112 14809
subst 14781 14783 14743 14801 14810
refl 14776
law 14812
subst 14780 14775 14743 14811 14813
+ 14757 1
+ 5823 14802
= 14815 14816
+ 5825 5
+ 14818 1
+ 5825 8
= 14819 14820
all 14821
spec 23 8493 2265
spec 14822 14750 14823
spec 14817 112 14824
subst 14774 14776 14744 14814 14825
refl 14769
law 14827
subst 14773 14768 14744 14826 14828
+ 14758 1
+ 9200 14815
= 14830 14831
+ 9207 5
+ 14833 1
+ 9207 8
= 14834 14835
all 14836
spec 23 14740 2265
spec 14837 14751 14838
spec 14832 112 14839
subst 14767 14769 14745 14829 14840
refl 14763
law 14842
subst 14766 14762 14745 14841 14843
+ 14759 1
+ 5 14830
= 14845 14846
spec 23 1 2265
spec 22 14752 14848
spec 14847 112 14849
subst 14761 14763 14746 14844 14850
= 14723 10103
= 14722 1
+ 7964 234
+ 51 14854
* 13 14855
+ 5 17
+ 7956 375
+ 51 14858
* 14857 14859
= 14860 1
+ 14740 8493
+ 1 14862
+ 14863 14750
+ 9200 5823
+ 5 14865
+ 14866 14756
= 14867 1
+ 14862 14750
+ 1 14869
+ 14865 14756
+ 5 14871
= 14872 8
+ 14865 1
+ 9200 14779
= 14874 14875
spec 14837 8493 14838
spec 14876 14750 14877
refl 14870
law 14879
subst 14873 14869 14752 14878 14880
+ 14866 1
+ 5 14874
= 14882 14883
spec 22 14862 14848
spec 14884 14750 14885
subst 14868 14870 14753 14881 14886
* 1 14855
* 5 14855
+ 14888 14889
* 5 14859
* 17 14859
+ 14891 14892
= 14893 1
+ 14863 14889
+ 14866 14892
= 14896 14882
= 14892 1
* 5 14854
+ 4594 14899
* 17 51
* 17 14858
+ 14901 14902
= 14903 1
+ 5 14899
+ 17 14902
= 14906 25
+ 7956 1
* 17 14908
+ 7985 70
= 14909 14910
spec 9149 7964 9150
spec 14911 234 14912
refl 14905
law 14914
subst 14907 14899 14749 14913 14915
+ 1 14902
= 14903 14917
spec 53 5 2265
refl 14900
law 14920
subst 14918 4594 5 14919 14921
subst 14904 14905 14750 14916 14922
* 17 467
+ 14901 70
= 14924 14925
spec 9149 51 9150
spec 14926 14854 14927
subst 14898 14900 14750 14923 14928
refl 14895
law 14930
subst 14897 14889 14750 14929 14931
+ 1 14892
= 14893 14933
= 14891 1
* 1 14854
+ 52 14936
* 5 14858
+ 4594 14938
= 14939 1
+ 1 14936
+ 5 14938
= 14942 8
* 5 14908
+ 9200 59
= 14944 14945
spec 74 1 2265
spec 73 7964 14947
spec 14946 234 14948
refl 14941
law 14950
subst 14943 14936 14862 14949 14951
+ 1 14938
= 14939 14953
refl 14937
law 14955
subst 14954 52 1 2947 14956
subst 14940 14941 14863 14952 14957
* 5 467
+ 4594 59
= 14959 14960
spec 73 51 14947
spec 14961 14854 14962
subst 14935 14937 14863 14958 14963
refl 14890
law 14965
subst 14934 14888 14863 14964 14966
subst 14894 14895 14864 14932 14967
* 14857 1
+ 59 70
= 14969 14970
spec 80 1 2265
spec 79 5 14972
spec 14971 14855 14973
subst 14861 14890 14864 14968 14974
subst 14861 14864 14753 14887 14975
* 13 12977
* 14857 13012
= 14978 14969
= 13012 1
+ 14854 51
+ 14858 51
= 14982 1
+ 7964 7090
+ 7956 467
+ 51 14908
= 14985 14986
+ 7987 8
+ 7987 1
+ 5 14989
= 14988 14990
all 14991
spec 34 7964 2265
spec 14992 51 14993
spec 14987 234 14994
+ 7964 7119
+ 7956 6985
= 14997 14908
refl 14996
law 14999
subst 14998 7119 7090 7122 15000
+ 14858 1
+ 7956 1108
= 15002 15003
+ 7987 5
+ 15005 1
= 15006 14988
all 15007
spec 23 7964 2265
spec 15008 234 15009
spec 15004 51 15010
subst 14983 14996 14984 15001 15011
subst 14983 14984 14855 14995 15012
s 14854
= 1 14982
+ 14854 0
s 15016
+ 14858 0
s 15018
= 15019 193
add0 14854
law 15021
refl 15017
law 15023
subst 15020 15016 14854 15022 15024
addS 14854 0
law 15026
subst 14983 15017 15014 15025 15027
refl 14981
law 15029
subst 15015 14981 15014 15028 15030
= 13012 193
= 13011 1
* 2417 234
* 7090 375
= 15035 1
+ 234 7964
spec 7120 7964 7121
+ 14402 7964
* 51 375
+ 15040 7956
+ 1 7956
= 15041 15042
spec 56 234 2265
refl 15039
law 15045
subst 15043 14402 234 15044 15046
= 9156 9158
spec 7381 127 7382
spec 15048 234 15049
subst 15036 15039 15037 15047 15050
subst 15036 15037 14854 15038 15051
= 13011 4750
= 296 1
+ 127 51
spec 9609 51 9610
= 1 7119
= 7119 1
s 4463
= 7126 193
add0 127
law 15061
refl 15059
law 15063
subst 15060 4463 127 15062 15064
addS 127 0
law 15066
subst 15058 15059 335 15065 15067
refl 15055
law 15069
subst 15057 15055 335 15068 15070
subst 15054 15055 2417 15056 15071
refl 12976
law 15073
subst 15053 335 2417 15072 15074
subst 15033 15034 14854 15052 15075
refl 12977
law 15077
subst 15032 12976 14854 15076 15078
subst 14980 15014 14981 15031 15079
subst 14980 14981 14855 15013 15080
refl 14977
law 15082
subst 14979 12977 14855 15081 15083
= 14722 13017
spec 14250 1 14251
refl 14718
law 15087
subst 15085 8 13 15086 15088
subst 14853 14977 14856 15084 15089
subst 14853 14856 14753 14976 15090
refl 14719
law 15092
subst 14852 14718 14753 15091 15093
subst 14748 14754 14746 14851 15094
subst 14747 14719 14746 15095 15093
+ 14743 14863
+ 4759 127
+ 7985 15098
+ 17 15099
+ 15100 14866
= 15101 1
+ 8493 14742
+ 14740 15103
+ 1 15104
+ 5 15105
+ 5823 15099
+ 9200 15107
+ 5 15108
+ 17 15109
= 15110 1
+ 5 15104
+ 1 15112
+ 17 15108
+ 5 15114
= 15115 8
= 15114 1
+ 5 15103
+ 14740 15118
+ 17 15107
+ 9200 15120
= 15121 14772
+ 17 14779
+ 5823 25
= 15123 15124
+ 5 113
= 14805 15126
all 15127
spec 34 5 2265
spec 15128 8493 15129
spec 15125 14742 15130
refl 15119
law 15132
subst 15122 15118 14744 15131 15133
+ 17 14772
+ 9200 25
= 15135 15136
spec 15128 14740 15129
spec 15137 15103 15138
subst 15117 15119 14745 15134 15139
refl 15113
law 15141
subst 15116 15112 14745 15140 15142
spec 15128 1 15129
spec 32 15104 15144
subst 15111 15113 14746 15143 15145
+ 14742 14863
+ 5 15147
+ 15099 14866
+ 17 15149
= 15150 25
= 15149 1
+ 8493 14741
+ 14740 15153
+ 1 15154
+ 7965 15155
+ 5823 15098
+ 9200 15157
+ 5 15158
+ 7985 15159
= 15160 1
+ 7965 15154
+ 1 15162
+ 7985 15158
+ 5 15164
= 15165 8
= 15164 1
+ 7965 15153
+ 14740 15168
+ 7985 15157
+ 9200 15170
= 15171 14772
+ 7985 14779
+ 7985 1
+ 5823 15174
= 15173 15175
+ 8122 1
+ 5 15177
= 14793 15178
all 15179
spec 34 7965 2265
spec 15180 8493 15181
spec 15176 14741 15182
refl 15169
law 15184
subst 15172 15168 15103 15183 15185
+ 7985 14772
+ 9200 15174
= 15187 15188
spec 15180 14740 15181
spec 15189 15153 15190
subst 15167 15169 15104 15186 15191
refl 15163
law 15193
subst 15166 15162 15104 15192 15194
+ 7985 8
+ 5 15174
= 15196 15197
spec 15180 1 15181
spec 15198 15154 15199
subst 15161 15163 15105 15195 15200
+ 14741 14863
+ 7965 15202
+ 15098 14866
+ 7985 15204
= 15205 15174
= 15204 1
+ 8493 112
+ 14740 15208
+ 1 15209
+ 4757 15210
+ 5823 127
+ 9200 15212
+ 5 15213
+ 4759 15214
= 15215 1
+ 4757 15209
+ 1 15217
+ 4759 15213
+ 5 15219
= 15220 8
= 15219 1
+ 4757 15208
+ 14740 15223
+ 4759 15212
+ 9200 15225
= 15226 14772
+ 4759 14779
+ 5823 14788
= 15228 15229
+ 7410 8
+ 5 7426
= 15231 15232
all 15233
spec 34 4757 2265
spec 15234 8493 15235
spec 15230 112 15236
refl 15224
law 15238
subst 15227 15223 15153 15237 15239
+ 4759 14772
+ 9200 14788
= 15241 15242
spec 15234 14740 15235
spec 15243 15208 15244
subst 15222 15224 15154 15240 15245
refl 15218
law 15247
subst 15221 15217 15154 15246 15248
+ 4759 8
+ 5 14788
= 15250 15251
spec 15234 1 15235
spec 15252 15209 15253
subst 15216 15218 15155 15249 15254
+ 112 14863
+ 4757 15256
+ 127 14866
+ 4759 15258
= 15259 14788
= 15258 1
+ 112 14862
+ 1 15262
+ 127 14865
+ 5 15264
= 15265 8
= 15264 1
+ 112 8493
+ 14740 15268
+ 127 5823
+ 9200 15270
= 15271 14772
= 128 10103
spec 15 112 2265
spec 15273 8493 15274
refl 15269
law 15276
subst 15272 15268 15208 15275 15277
+ 127 14772
+ 9200 128
= 15279 15280
+ 234 8
+ 5 3098
= 15282 15283
all 15284
spec 34 112 2265
spec 15285 14740 15286
spec 15281 8493 15287
subst 15267 15269 15209 15278 15288
refl 15263
law 15290
subst 15266 15262 15209 15289 15291
+ 5 128
= 7454 15293
spec 15285 1 15286
spec 15294 14862 15295
subst 15261 15263 15210 15292 15296
refl 15257
law 15298
subst 15260 15256 15210 15297 15299
+ 15098 1
+ 4759 128
= 15301 15302
+ 7410 5
+ 15304 1
= 15305 15231
all 15306
spec 23 4757 2265
spec 15307 112 15308
spec 15303 14863 15309
subst 15207 15257 15211 15300 15310
subst 15207 15211 15155 15255 15311
refl 15203
law 15313
subst 15206 15202 15155 15312 15314
+ 15099 1
+ 7985 15301
= 15316 15317
spec 14795 14741 14796
spec 15318 14863 15319
subst 15152 15203 15156 15315 15320
subst 15152 15156 15105 15201 15321
refl 15148
law 15323
subst 15151 15147 15105 15322 15324
+ 15100 1
+ 17 15316
= 15326 15327
spec 14807 14742 14808
spec 15328 14863 15329
subst 15102 15148 15106 15325 15330
subst 15102 15106 14746 15146 15331
+ 14743 13569
+ 15100 14732
= 15334 15326
= 14732 1
* 14855 1
* 14859 5
= 15338 1
* 14854 1
+ 55 15340
* 14858 5
+ 238 15342
= 15343 1
+ 1 15340
+ 5 15342
= 15346 8
= 15342 1
* 7964 1
+ 15349 8501
* 7956 5
+ 15351 5831
= 15352 1
+ 14740 8501
+ 9200 5831
= 15355 14772
refl 15354
law 15357
subst 15356 8501 8493 8506 15358
= 15352 9165
= 15351 1
* 127 8493
* 234 5823
= 15363 1
* 8542 234
* 4757 1
* 5 8501
= 15366 15367
spec 85 127 8498
spec 15368 234 15369
* 8464 234
* 4770 375
= 15372 4750
= 8501 8493
spec 66 127 2265
spec 15374 1 15375
refl 15371
law 15377
subst 15373 8464 8542 15376 15378
= 1 15372
spec 8880 1 8881
spec 8448 234 15381
subst 15380 15371 15362 15382 15378
subst 15364 15371 15365 15379 15383
subst 15364 15365 14740 15370 15384
* 127 8501
* 234 5831
= 15387 8501
refl 15386
law 15389
subst 15388 8501 8493 8506 15390
spec 9374 1 9375
subst 15361 15386 15362 15391 15392
subst 15361 15362 14740 15385 15393
refl 15350
law 15395
subst 15360 15349 14740 15394 15396
subst 15353 15354 14862 15359 15397
* 14858 1
+ 9372 4723
= 15399 15400
* 15005 1
+ 9398 59
= 15402 15403
all 15404
spec 80 7964 2265
spec 15405 234 15406
spec 15401 1 15407
subst 15348 15350 14862 15398 15408
refl 15345
law 15410
subst 15347 15340 14862 15409 15411
+ 1 15342
= 15343 15413
refl 15341
law 15415
subst 15414 55 1 2949 15416
subst 15344 15345 14863 15412 15417
* 14859 1
+ 55 15399
= 15419 15420
spec 7381 14854 7382
spec 15421 1 15422
subst 15339 15341 14863 15418 15423
= 14732 64
subst 15425 12977 14855 15081 14735
subst 15336 15337 14863 15424 15426
refl 15333
law 15428
subst 15335 13569 14863 15427 15429
+ 1 14732
= 14738 15431
= 14729 1
= 14729 10103
= 14728 1
= 14728 70
refl 14725
law 15437
subst 15436 12977 14855 15081 15438
subst 15435 14889 14750 14929 15439
refl 14726
law 15441
subst 15434 14725 14750 15440 15442
subst 15433 14775 14743 14811 15443
+ 14726 13569
refl 15445
law 15446
subst 15432 14726 14743 15444 15447
subst 14739 15333 15097 15430 15448
subst 14739 15097 14746 15332 15449
subst 14739 14746 14719 15096 15450
subst 14731 13569 17 14737 15451
subst 14724 14726 375 14727 15452
mp 14720 14721 15453
intro 15454
mp 14717 2265 15455
intro 15456
gen 15457
mp 14712 2265 15458
intro 15459
dne 15460
mp 14709 2265 15461
intro 15462
gen 15463
mp 695 14704 15464
intro 15465
dne 15466
mp 709 14698 15467
intro 15468
intro 15469
intro 15470
gen 15471
gen 15472
gen 15473
gen 15474
gen 15475
mp 719 14691 15476
intro 15477
+ 9803 17
* 887 15479
+ 112 15480
= 15481 1
* 1 4742
* 112 112
* 17 15484
* 1 15485
+ 17 4742
+ 5 15487
+ 15486 15488
+ 15483 15489
+ 7952 15490
+ 64 15491
* 5 15479
+ 15493 112
* 15494 335
+ 15495 17
= 1 15496
= 15496 1
+ 15486 15487
+ 15483 15499
+ 7952 15500
+ 64 15501
+ 15502 5
* 112 127
* 5 15504
* 127 127
* 112 15506
* 5 15507
+ 112 15504
+ 15508 15509
+ 15505 15510
+ 7998 15511
+ 4740 15512
+ 15513 17
= 15514 1
+ 15501 5
+ 64 15516
+ 15512 17
+ 4740 15518
= 15519 8717
= 15518 1
+ 15500 5
+ 7952 15522
+ 15511 17
+ 7998 15524
= 15525 8027
= 15524 1
+ 15499 5
+ 15483 15528
+ 15510 17
+ 15505 15530
+ 15505 1
= 15531 15532
= 15530 1
+ 15487 5
+ 15486 15535
+ 15509 17
+ 15508 15537
+ 15508 1
= 15538 15539
= 15537 1
+ 5 4742
+ 17 15542
+ 112 25
+ 17 113
= 15544 15545
all 15294
spec 34 17 2265
spec 15547 5 15548
spec 15546 4742 15549
+ 17 8695
+ 15504 17
+ 112 15552
= 15553 113
+ 15504 1
+ 1 15504
= 15555 15556
spec 15 4742 2265
spec 15557 5 15558
refl 15551
law 15560
subst 15554 8695 15542 15559 15561
+ 15509 1
+ 112 15555
= 15563 15564
spec 7456 4742 7457
spec 15565 5 15566
subst 15541 15551 15543 15562 15567
subst 15541 15543 15488 15550 15568
refl 15536
law 15570
subst 15540 15535 15488 15569 15571
+ 15510 1
+ 15508 15563
= 15573 15574
* 234 234
* 127 15576
* 17 15577
+ 15578 5
+ 15579 1
+ 15578 8
= 15580 15581
all 15582
spec 23 15486 2265
spec 15583 15487 15584
spec 15575 5 15585
subst 15534 15536 15489 15572 15586
refl 15529
law 15588
subst 15533 15528 15489 15587 15589
+ 15511 1
+ 15505 15573
= 15591 15592
* 17 7964
+ 15594 5
+ 15595 1
+ 15594 8
= 15596 15597
all 15598
spec 23 15483 2265
spec 15599 15499 15600
spec 15593 5 15601
subst 15527 15529 15490 15590 15602
refl 15523
law 15604
subst 15526 15522 15490 15603 15605
+ 15512 1
+ 7998 15591
= 15607 15608
spec 8403 15500 8404
spec 15609 5 15610
subst 15521 15523 15491 15606 15611
refl 15517
law 15613
subst 15520 15516 15491 15612 15614
+ 15513 1
+ 4740 15607
= 15616 15617
spec 9629 15501 9630
spec 15618 5 15619
subst 15515 15517 15492 15615 15620
= 15496 42
= 15495 1
+ 15483 17
+ 64 15624
* 15625 2043
+ 15505 112
+ 4740 15627
* 15628 2417
= 15629 1
+ 64 7952
+ 15631 15500
+ 4740 7998
+ 15633 1
+ 4740 8027
= 15634 15635
spec 9629 7952 9630
spec 15636 15500 15637
* 64 2043
* 15624 2043
+ 15639 15640
* 4740 2417
* 15627 2417
+ 15642 15643
= 15644 1
+ 15631 15640
+ 15633 15643
= 15647 15634
= 15643 1
+ 15483 15486
+ 15650 15487
+ 15505 15508
+ 15652 1
+ 15505 15539
= 15653 15654
spec 15599 15486 15600
spec 15655 15487 15656
* 15483 2043
* 17 2043
+ 15658 15659
* 15505 2417
* 112 2417
+ 15661 15662
= 15663 1
+ 15650 15659
+ 15652 15662
= 15666 15653
= 15662 1
+ 14901 4742
* 112 51
+ 15670 15504
= 15671 15556
spec 53 17 2265
refl 15669
law 15674
subst 15672 14901 17 15673 15675
* 112 467
+ 15670 489
= 15677 15678
* 127 8
* 127 5
+ 15681 8464
= 15680 15682
all 15683
spec 74 17 2265
spec 15684 51 15685
spec 15679 112 15686
subst 15668 15669 15487 15676 15687
refl 15665
law 15689
subst 15667 15659 15487 15688 15690
+ 1 15662
= 15663 15692
= 15661 1
* 15483 51
* 15483 112
+ 15695 15696
* 15505 51
* 15505 127
+ 15698 15699
= 15700 1
+ 15483 15696
+ 15505 15699
= 15703 15532
= 15699 1
* 4742 112
* 1 15706
* 15504 127
* 5 15708
= 15709 59
* 15504 1
* 112 8464
= 15711 15712
* 15681 1
* 127 59
= 15714 15715
all 15716
spec 86 17 2265
spec 15717 112 15718
spec 15713 112 15719
refl 15707
law 15721
subst 15710 15706 15485 15720 15722
* 15505 1
* 5 15711
= 15724 15725
spec 85 4742 8498
spec 15726 112 15727
subst 15705 15707 15486 15723 15728
refl 15702
law 15730
subst 15704 15696 15486 15729 15731
+ 1 15699
= 15700 15733
spec 53 15483 2265
refl 15697
law 15736
subst 15734 15695 15483 15735 15737
subst 15701 15702 15650 15732 15738
* 15505 467
+ 15698 15724
= 15740 15741
* 15594 8
* 15594 5
* 15594 1
+ 15744 15745
= 15743 15746
all 15747
spec 74 15483 2265
spec 15748 51 15749
spec 15742 112 15750
subst 15694 15697 15650 15739 15751
refl 15660
law 15753
subst 15693 15658 15650 15752 15754
subst 15664 15665 15651 15691 15755
* 15627 1
+ 15724 489
= 15757 15758
* 15595 1
+ 15745 59
= 15760 15761
all 15762
spec 80 15483 2265
spec 15763 17 15764
spec 15759 2043 15765
subst 15649 15660 15651 15756 15766
subst 15649 15651 15500 15657 15767
refl 15646
law 15769
subst 15648 15640 15500 15768 15770
+ 1 15643
= 15644 15772
= 15642 1
* 64 51
+ 15775 8642
* 4740 51
+ 15777 8645
= 15778 1
+ 64 8642
+ 4740 8645
= 15781 8717
refl 15780
law 15783
subst 15782 8642 7952 8687 15784
+ 1 8645
= 15778 15786
spec 53 64 2265
refl 15776
law 15789
subst 15787 15775 64 15788 15790
subst 15779 15780 15631 15785 15791
* 4740 467
+ 15777 8683
= 15793 15794
spec 9589 51 9590
spec 15795 112 15796
subst 15774 15776 15631 15792 15797
refl 15641
law 15799
subst 15773 15639 15631 15798 15800
subst 15645 15646 15632 15771 15801
* 15628 1
+ 8683 15757
= 15803 15804
spec 8699 15624 8700
spec 15805 2043 15806
subst 15630 15641 15632 15802 15807
subst 15630 15632 15502 15638 15808
* 15625 373
* 15628 335
= 15811 15803
= 335 1
+ 112 51
spec 15273 51 15274
= 1 15055
= 15055 1
s 4406
= 15059 193
add0 112
law 15820
refl 15818
law 15822
subst 15819 4406 112 15821 15823
addS 112 0
law 15825
subst 15817 15818 373 15824 15826
refl 15814
law 15828
subst 15816 15814 373 15827 15829
subst 15813 15814 2043 15815 15830
refl 15810
law 15832
subst 15812 373 2043 15831 15833
* 1 335
= 15495 15835
= 15494 1
+ 64 15483
+ 15838 17
+ 4740 15505
+ 15840 1
+ 4740 15532
= 15841 15842
spec 9629 15483 9630
spec 15843 17 15844
= 15494 12686
= 15493 1
* 1 15542
* 5 25
+ 4740 59
= 15849 15850
spec 73 5 14947
spec 15851 4742 15852
= 15493 59
= 15479 1
= 15479 42
= 8464 8542
spec 66 112 2265
spec 15857 17 15858
refl 675
law 15860
subst 15856 583 4742 15859 15861
subst 15855 8695 15542 15559 15862
refl 678
law 15864
subst 15854 675 15542 15863 15865
subst 15847 15848 15838 15853 15866
refl 679
law 15868
subst 15846 678 15838 15867 15869
subst 15837 15839 15625 15845 15870
refl 680
law 15872
subst 15836 679 15625 15871 15873
subst 15623 15810 15626 15834 15874
subst 15623 15626 15502 15809 15875
refl 681
law 15877
subst 15622 680 15502 15876 15878
subst 15498 15503 15492 15621 15879
subst 15497 681 15492 15880 15878
+ 15486 15542
+ 15483 15882
+ 7952 15883
+ 64 15884
+ 17 15885
+ 17 15504
+ 15508 15887
+ 15505 15888
+ 7998 15889
+ 4740 15890
+ 112 15891
= 15892 1
+ 17 15884
+ 64 15894
+ 112 15890
+ 4740 15896
= 15897 8717
= 15896 1
+ 17 15883
+ 7952 15900
+ 112 15889
+ 7998 15902
= 15903 8027
= 15902 1
+ 17 15882
+ 15483 15906
+ 112 15888
+ 15505 15908
= 15909 15532
= 15908 1
+ 15486 15543
+ 112 15887
+ 15508 15913
= 15914 15539
refl 15912
law 15916
subst 15915 15543 15488 15550 15917
+ 112 15539
+ 15508 113
= 15919 15920
spec 15547 15486 15548
spec 15921 15542 15922
subst 15911 15912 15489 15918 15923
refl 15907
law 15925
subst 15910 15906 15489 15924 15926
+ 112 15532
+ 15505 113
= 15928 15929
spec 15547 15483 15548
spec 15930 15882 15931
subst 15905 15907 15490 15927 15932
refl 15901
law 15934
subst 15904 15900 15490 15933 15935
+ 112 8027
+ 7998 113
= 15937 15938
spec 15547 7952 15548
spec 15939 15883 15940
subst 15899 15901 15491 15936 15941
refl 15895
law 15943
subst 15898 15894 15491 15942 15944
+ 112 8717
+ 4740 113
= 15946 15947
spec 15547 64 15548
spec 15948 15884 15949
subst 15893 15895 15492 15945 15950
= 15481 113
= 15480 1
+ 1 4774
+ 51 15954
* 15955 15542
+ 5 7962
+ 51 15957
* 15958 15887
= 15959 1
+ 7952 15650
+ 64 15961
+ 15542 15962
+ 7998 15652
+ 4740 15964
+ 15887 15965
= 15966 1
+ 15486 4742
+ 15483 15968
+ 7952 15969
+ 64 15970
+ 5 15971
+ 15508 15504
+ 15505 15973
+ 7998 15974
+ 4740 15975
+ 17 15976
= 15977 1
+ 5 15970
+ 64 15979
+ 17 15975
+ 4740 15981
= 15982 8717
= 15981 1
+ 5 15969
+ 7952 15985
+ 17 15974
+ 7998 15987
= 15988 8027
= 15987 1
+ 5 15968
+ 15483 15991
+ 17 15973
+ 15505 15993
= 15994 15532
+ 17 15539
+ 15508 25
= 15996 15997
spec 15128 15486 15129
spec 15998 4742 15999
refl 15992
law 16001
subst 15995 15991 15882 16000 16002
+ 17 15532
+ 15505 25
= 16004 16005
spec 15128 15483 15129
spec 16006 15968 16007
subst 15990 15992 15883 16003 16008
refl 15986
law 16010
subst 15989 15985 15883 16009 16011
+ 17 8027
+ 7998 25
= 16013 16014
spec 15128 7952 15129
spec 16015 15969 16016
subst 15984 15986 15884 16012 16017
refl 15980
law 16019
subst 15983 15979 15884 16018 16020
+ 17 8717
+ 4740 25
= 16022 16023
spec 15128 64 15129
spec 16024 15970 16025
subst 15978 15980 15885 16021 16026
+ 4742 15962
+ 5 16028
+ 15504 15965
+ 17 16030
= 16031 25
= 16030 1
+ 4742 15961
+ 64 16034
+ 15504 15964
+ 4740 16036
= 16037 8717
= 16036 1
+ 4742 15650
+ 7952 16040
+ 15504 15652
+ 7998 16042
= 16043 8027
= 16042 1
+ 4742 15486
+ 15483 16046
+ 15504 15508
+ 15505 16048
= 16049 15532
spec 15557 15486 15558
refl 16047
law 16052
subst 16050 16046 15968 16051 16053
+ 15504 15532
+ 15505 15555
= 16055 16056
+ 7964 8
+ 7964 1
+ 5 16059
= 16058 16060
all 16061
spec 34 4742 2265
spec 16062 15483 16063
spec 16057 15486 16064
subst 16045 16047 15969 16054 16065
refl 16041
law 16067
subst 16044 16040 15969 16066 16068
+ 15504 8027
+ 7998 15555
= 16070 16071
spec 16062 7952 16063
spec 16072 15650 16073
subst 16039 16041 15970 16069 16074
refl 16035
law 16076
subst 16038 16034 15970 16075 16077
+ 15504 8717
+ 4740 15555
= 16079 16080
spec 16062 64 16063
spec 16081 15961 16082
subst 16033 16035 15971 16078 16083
refl 16029
law 16085
subst 16032 16028 15971 16084 16086
+ 15887 1
+ 17 15555
= 16088 16089
spec 14807 4742 14808
spec 16090 15962 16091
subst 15967 16029 15972 16087 16092
subst 15967 15972 15885 16027 16093
* 51 15542
* 15954 15542
+ 16095 16096
* 51 15887
* 15957 15887
+ 16098 16099
= 16100 1
+ 15542 16096
+ 15887 16099
= 16103 16088
= 16099 1
+ 7952 15486
+ 15838 16106
+ 7998 15508
+ 15840 16108
= 16109 1
+ 15483 16106
+ 64 16111
+ 15505 16108
+ 4740 16113
= 16114 8717
+ 15505 8027
+ 7998 15532
= 16116 16117
+ 15594 1
+ 5 16119
= 15597 16120
all 16121
spec 34 15483 2265
spec 16122 7952 16123
spec 16118 15486 16124
refl 16112
law 16126
subst 16115 16111 15961 16125 16127
spec 15843 16106 15844
subst 16110 16112 15962 16128 16129
* 4774 15542
+ 15848 16131
* 5 15887
* 7962 15887
+ 16133 16134
= 16135 1
+ 15838 16131
+ 15840 16134
= 16138 15841
= 16134 1
* 4774 5
* 4774 4742
+ 16141 16142
* 7962 17
* 7962 15504
+ 16144 16145
= 16146 1
+ 7952 16142
+ 7998 16145
= 16149 8027
= 16145 1
* 112 4742
* 1 16152
* 127 15504
* 5 16154
= 16155 59
= 16154 1
* 583 112
* 9803 127
= 16159 8542
refl 16158
law 16161
subst 16160 583 4742 15859 16162
= 1 16159
* 9803 1
* 127 489
= 16165 16166
spec 8449 17 8450
spec 16167 112 16168
subst 16164 16158 16152 16169 16162
subst 16157 16158 15706 16163 16170
subst 16157 15706 15485 15720 16171
refl 16153
law 16173
subst 16156 16152 15485 16172 16174
* 7962 1
* 5 8464
= 16176 16177
spec 85 112 8498
spec 16178 4742 16179
subst 16151 16153 15486 16175 16180
refl 16148
law 16182
subst 16150 16142 15486 16181 16183
+ 1 16145
= 16146 16185
= 16144 1
* 1 148
* 5 146
= 16189 59
spec 15857 5 15858
refl 16188
law 16192
subst 16190 148 7951 16191 16193
spec 16178 5 16179
subst 16187 16188 7952 16194 16195
refl 16143
law 16197
subst 16186 16141 7952 16196 16198
subst 16147 16148 16106 16184 16199
* 7962 25
+ 16144 16176
= 16201 16202
* 4735 8
* 4735 5
* 4735 1
+ 16205 16206
= 16204 16207
all 16208
spec 74 4774 2265
spec 16209 5 16210
spec 16203 4742 16211
subst 16140 16143 16106 16200 16212
refl 16137
law 16214
subst 16139 16131 16106 16213 16215
+ 1 16134
= 16135 16217
refl 16132
law 16219
subst 16218 15848 15838 15853 16220
subst 16136 16137 16107 16216 16221
* 15957 1
+ 59 16176
= 16223 16224
spec 79 4774 14972
spec 16225 15542 16226
subst 16105 16132 16107 16222 16227
subst 16105 16107 15962 16130 16228
refl 16102
law 16230
subst 16104 16096 15962 16229 16231
+ 1 16099
= 16100 16233
= 16098 1
* 51 4742
+ 238 16236
* 51 15504
+ 7317 16238
= 16239 1
+ 5 16236
+ 17 16238
= 16242 25
spec 56 4742 2265
refl 16241
law 16245
subst 16243 16236 4742 16244 16246
+ 1 16238
= 16239 16248
refl 16237
law 16250
subst 16249 238 5 8786 16251
subst 16240 16241 15542 16247 16252
* 51 25
+ 7317 55
= 16254 16255
spec 8619 5 8620
spec 16256 4742 16257
subst 16235 16237 15542 16253 16258
refl 16097
law 16260
subst 16234 16095 15542 16259 16261
subst 16101 16102 15963 16232 16262
* 15958 1
+ 55 16223
= 16264 16265
spec 7381 15954 7382
spec 16266 15542 16267
subst 15960 16097 15963 16263 16268
subst 15960 15963 15885 16094 16269
* 15955 675
* 15958 15479
= 16272 16264
refl 16271
law 16274
subst 16273 675 15542 15863 16275
* 1 15479
= 15480 16277
= 887 1
+ 15954 51
+ 15957 51
= 16281 1
+ 51 4774
+ 1 16283
+ 5 467
= 16285 7017
spec 34 1 2265
spec 33 51 16287
spec 16286 4774 16288
+ 4774 51
+ 1 16290
+ 7962 51
+ 5 16292
= 16293 8
+ 7962 1
+ 1 7962
= 16295 16296
spec 15 4774 2265
spec 16297 51 16298
refl 16291
law 16300
subst 16294 16290 16283 16299 16301
+ 15957 1
+ 5 16295
= 16303 16304
spec 22 4774 14848
spec 16305 51 16306
subst 16282 16291 16284 16302 16307
subst 16282 16284 15955 16289 16308
s 15954
= 1 16281
+ 15954 0
s 16312
+ 15957 0
s 16314
= 16315 193
add0 15954
law 16317
refl 16313
law 16319
subst 16316 16312 15954 16318 16320
addS 15954 0
law 16322
subst 16282 16313 16310 16321 16323
refl 16280
law 16325
subst 16311 16280 16310 16324 16326
= 887 193
= 790 1
* 2043 1
* 2417 5
= 16331 1
+ 55 489
+ 238 15681
= 16334 1
+ 1 489
+ 5 15681
= 16337 8
spec 15857 1 15858
refl 16336
law 16340
subst 16338 489 4774 16339 16341
+ 1 15681
= 16334 16343
refl 16333
law 16345
subst 16344 55 1 2949 16346
subst 16335 16336 15954 16342 16347
* 2417 1
+ 55 8464
= 16349 16350
spec 7381 112 7382
spec 16351 1 16352
subst 16332 16333 15954 16348 16353
= 790 64
refl 538
law 16356
subst 16355 373 2043 15831 16357
subst 16329 16330 15954 16354 16358
refl 674
law 16360
subst 16328 538 15954 16359 16361
subst 16279 16310 16280 16327 16362
subst 16279 16280 15955 16309 16363
refl 676
law 16365
subst 16278 674 15955 16364 16366
subst 15953 16271 15956 16276 16367
subst 15953 15956 15885 16270 16368
refl 677
law 16370
subst 15952 676 15885 16369 16371
subst 15482 15886 15492 15951 16372
subst 15482 15492 681 15881 16373
gen 16374
gen 16375
gen 16376
gen 16377
mp 686 15478 16378
intro 16379
imp 653 14277
all 16381
imp 16382 89
all 16383
imp 16384 89
imp 204 16385
all 16386
spec 16386 1 2265
spec 92 1 2265
mp 92 16388 16389
intro 16390
imp 537 14277
all 16392
imp 16393 89
all 16394
imp 16395 89
imp 440 16396
imp 16386 16397
all 16398
imp 1985 664
all 16400
imp 16401 89
all 16402
imp 16403 89
imp 97 16404
ind 16386
* 6 112
s 16407
* 16408 1
* 259 0
s 16410
= 16409 16411
imp 16412 89
all 16413
imp 16414 89
imp 1985 16415
all 16416
spec 16402 0 2265
spec 181 1 2265
imp 97 186
imp 451 16420
imp 108 10663
imp 1644 16422
all 16423
spec 125 193 2265
spec 16424 0 16425
spec 16421 1 16426
mp 1985 16427 2265
spec 97 1 2265
mp 97 16428 16429
mp 180 16419 16430
intro 16431
dne 16432
intro 16433
gen 16434
mp 16417 16418 16435
intro 16436
intro 16437
mp 16405 16406 16438
spec 13528 5 13529
mp 102 16440 13531
mp 440 16441 2265
mp 204 2265 16442
* 13012 17
s 16444
= 14287 16445
imp 16446 89
all 16447
imp 16448 89
imp 4187 16449
all 16450
imp 16451 89
all 16452
imp 16453 89
* 614 5
= 16455 14486
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
all 16460
* 743 5
= 16462 14497
imp 16463 89
all 16464
imp 16465 89
imp 16466 89
all 16467
imp 16468 89
imp 4113 16469
imp 3936 16470
imp 13010 16471
imp 13003 16472
imp 12571 13060
imp 480 16474
all 16475
* 906 5
s 14522
= 16477 16478
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
all 16483
imp 16484 89
imp 440 16485
imp 13141 16486
imp 16476 16487
imp 13056 16488
all 16489
= 467 337
imp 16491 89
all 16492
imp 16493 89
= 59 298
imp 16495 89
all 16496
imp 16497 89
imp 598 16498
imp 480 16499
all 16500
* 938 5
* 12295 1
s 16503
= 16502 16504
imp 16505 89
all 16506
imp 16507 89
imp 16508 89
all 16509
imp 16510 89
imp 440 16511
imp 609 16512
imp 16501 16513
imp 16494 16514
all 16515
all 16516
spec 630 112 2265
spec 16517 17 16518
spec 16490 17 16519
spec 16473 5 16520
mp 594 16521 2265
mp 605 16522 2265
spec 92 17 2265
mp 3880 16523 16524
mp 959 16525 2265
= 7 296
imp 16527 89
all 16528
imp 16529 89
* 14627 17
s 16531
= 14659 16532
imp 16533 89
all 16534
imp 16535 89
imp 16530 16536
all 16537
imp 16538 89
all 16539
imp 16540 89
= 7 376
imp 16542 89
all 16543
imp 16544 89
* 13281 1
* 13312 17
s 16547
= 16546 16548
imp 16549 89
all 16550
imp 16551 89
imp 16545 16552
all 16553
imp 16554 89
all 16555
imp 16556 89
* 127 16532
+ 16558 17
* 14627 16559
s 16560
= 14659 16561
imp 16562 89
all 16563
imp 16564 89
imp 16530 16565
all 16566
* 17 14486
+ 16568 1
spec 16555 16569 2265
* 938 1
= 16571 5
imp 16572 89
all 16573
imp 16574 89
s 14732
* 14336 16576
* 112 16576
+ 16578 5
* 13012 16579
s 16580
= 1 16561
* 14627 1
s 16583
* 127 16584
+ 16585 1
* 14627 16586
s 16587
* 14629 16584
= 16588 16589
* 13312 1
s 16591
* 5 16592
+ 16593 1
* 13312 16594
s 16595
* 13312 5
s 16597
* 16598 16592
= 16596 16599
all 16600
spec 641 13012 2265
spec 16601 112 16602
spec 16590 5 16603
refl 16581
law 16605
subst 16582 16581 16577 16604 16606
imp 4188 89
* 14629 16532
= 14659 16609
imp 16610 89
all 16611
imp 16612 89
* 13312 234
s 16614
= 16571 16615
imp 16616 89
all 16617
imp 16618 89
* 16615 5
= 16571 16620
imp 16621 89
all 16622
imp 16623 89
imp 16619 16624
= 14579 17
imp 16626 89
all 16627
imp 16628 89
= 14579 69
imp 16630 89
all 16631
imp 16632 89
imp 16629 16633
all 16634
* 193 375
s 16636
spec 500 16637 2265
spec 16635 14336 16638
spec 16625 16576 16639
= 7 234
imp 16641 89
all 16642
imp 16643 89
= 16546 16615
imp 16645 89
all 16646
imp 16647 89
imp 14656 16648
spec 16649 1 2265
spec 210 1 2265
spec 209 127 16651
spec 503 1 2265
spec 502 127 16653
mp 16530 16654 2265
mp 2987 16652 16655
mp 16608 16656 2265
mp 16644 16650 16657
mp 14663 16640 16658
mp 16613 2265 16659
intro 16660
* 13312 112
s 16662
* 16615 16663
= 16546 16664
imp 16665 89
all 16666
imp 16667 89
subst 4144 1 127 2265 4197
* 376 298
s 16670
* 16671 1
= 16672 5
imp 16673 89
all 16674
imp 16675 89
* 16576 14336
= 1 16609
* 14629 1
* 1 14629
= 16679 16680
spec 66 14336 2265
spec 16681 16576 16682
refl 16577
law 16684
subst 16678 16577 16677 16683 16685
* 12265 1
= 16687 16532
imp 16688 89
all 16689
imp 16690 89
= 16672 16663
imp 16692 89
all 16693
imp 16694 89
* 16663 5
= 16672 16696
imp 16697 89
all 16698
imp 16699 89
imp 16695 16700
* 338 327
s 16702
* 16703 1
= 16704 17
imp 16705 89
all 16706
imp 16707 89
= 16704 69
imp 16709 89
all 16710
imp 16711 89
imp 16708 16712
all 16713
spec 500 12236 2265
spec 16714 16576 16715
spec 16701 14336 16716
* 12236 17
= 16718 16576
spec 16689 17 2265
mp 16719 16720 2265
intro 16721
mp 16691 16717 16722
subst 16676 16677 16577 16686 16723
subst 16668 127 1 16669 16724
mp 16613 2265 16725
intro 16726
mp 16608 16661 16727
intro 16728
dne 16729
subst 16575 16577 16581 16607 16730
intro 16731
gen 16732
mp 16567 16570 16733
intro 16734
mp 16557 2265 16735
intro 16736
gen 16737
mp 16458 2265 16738
intro 16739
dne 16740
mp 16541 2265 16741
intro 16742
gen 16743
mp 16461 16526 16744
intro 16745
dne 16746
mp 16454 2265 16747
intro 16748
gen 16749
mp 16384 16443 16750
intro 16751
dne 16752
intro 16753
intro 16754
gen 16755
mp 16399 16439 16756
mp 16387 16391 16757
intro 16758
intro 16759
gen 16760
gen 16761
mp 673 16380 16762
intro 16763
s 148
* 17 16765
+ 16766 5
* 112 16767
s 16768
= 16769 1
* 17 17
* 5 16771
* 1 16772
+ 8728 4740
+ 16773 16774
+ 51 16775
s 583
* 16777 16765
= 1 16778
= 16778 1
+ 51 4740
+ 51 8728
* 16781 16782
+ 51 4742
+ 51 7951
* 16784 16785
= 16786 1
+ 16773 4740
+ 16782 16788
* 5 15485
+ 16790 4742
+ 16785 16791
= 16792 1
+ 8728 16788
+ 51 16794
+ 7951 16791
+ 51 16796
= 16797 467
+ 16790 1
+ 7951 16799
+ 7951 1
+ 16790 16801
= 16800 16802
+ 7997 8
+ 7997 1
+ 5 16805
= 16804 16806
all 16807
spec 34 8728 2265
spec 16808 16773 16809
spec 16803 4740 16810
refl 16795
law 16812
subst 16798 16794 16775 16811 16813
+ 16785 1
+ 51 16801
= 16815 16816
spec 7019 8728 7020
spec 16817 16788 16818
subst 16793 16795 16776 16814 16819
* 51 16782
* 4740 16782
+ 16821 16822
* 51 16785
* 4742 16785
+ 16824 16825
= 16826 1
+ 16782 16822
+ 16785 16825
= 16829 16815
= 16825 1
+ 4740 16773
+ 4742 1
+ 1 4742
= 16833 16834
spec 15 4740 2265
spec 16835 16773 16836
* 4740 8728
+ 15777 16838
* 4742 51
* 4742 7951
+ 16840 16841
= 16842 1
+ 4740 16838
+ 4742 16841
= 16845 16833
= 16841 1
* 1 16771
* 5 16848
* 5 15484
* 17 16850
= 16851 1
* 64 16771
spec 8685 16771 8686
* 59 16771
* 69 15484
* 1 15484
= 16856 16857
refl 16855
law 16859
subst 16858 59 64 8731 16860
= 1 16856
spec 84 16771 8736
subst 16862 16855 16849 16863 16860
subst 16852 16855 16853 16861 16864
subst 16852 16853 16773 16854 16865
* 17 8728
* 5 16867
* 112 7951
* 17 16869
= 16870 70
= 16869 1
* 8728 17
* 7951 1
* 5 489
= 16874 16875
spec 85 17 8498
spec 16876 17 16877
* 70 17
* 148 112
= 16880 4774
spec 4797 1 4798
refl 16879
law 16883
subst 16881 70 8728 16882 16884
= 1 16880
spec 15717 1 15718
spec 4765 17 16887
subst 16886 16879 16867 16888 16884
subst 16872 16879 16873 16885 16889
subst 16872 16873 16848 16878 16890
refl 16868
law 16892
subst 16871 16867 16848 16891 16893
spec 4808 8728 4809
subst 16847 16868 16849 16894 16895
subst 16847 16849 16773 16866 16896
refl 16844
law 16898
subst 16846 16838 16773 16897 16899
+ 1 16841
= 16842 16901
spec 53 4740 2265
refl 16839
law 16904
subst 16902 15777 4740 16903 16905
subst 16843 16844 16832 16900 16906
* 4742 467
+ 16840 4806
= 16908 16909
* 15504 8
* 15504 5
+ 16912 15711
= 16911 16913
all 16914
spec 74 4740 2265
spec 16915 51 16916
spec 16910 8728 16917
subst 16831 16839 16832 16907 16918
subst 16831 16832 16788 16837 16919
refl 16828
law 16921
subst 16830 16822 16788 16920 16922
+ 1 16825
= 16826 16924
= 16824 1
* 51 51
* 51 8728
+ 16927 16928
* 51 7951
+ 16927 16930
= 16931 1
+ 51 16928
+ 51 16930
= 16934 467
spec 56 8728 2265
refl 16933
law 16937
subst 16935 16928 8728 16936 16938
+ 1 16930
= 16931 16940
spec 56 51 2265
refl 16929
law 16943
subst 16941 16927 51 16942 16944
subst 16932 16933 16782 16939 16945
* 51 467
+ 16927 55
= 16947 16948
spec 8619 51 8620
spec 16949 8728 16950
subst 16926 16929 16782 16946 16951
refl 16823
law 16953
subst 16925 16821 16782 16952 16954
subst 16827 16828 16789 16923 16955
* 16784 1
+ 55 4806
= 16957 16958
spec 7381 4740 7382
spec 16959 16782 16960
subst 16787 16823 16789 16956 16961
subst 16787 16789 16776 16820 16962
* 16781 632
* 16784 16765
= 16965 16957
= 16765 1
+ 8728 51
+ 1 7951
= 16801 16969
spec 15 8728 2265
spec 16970 51 16971
s 8728
+ 7951 51
= 1 16974
= 16974 1
+ 8728 0
s 16977
+ 7951 0
s 16979
= 16980 193
add0 8728
law 16982
refl 16978
law 16984
subst 16981 16977 8728 16983 16985
addS 8728 0
law 16987
subst 16976 16978 16973 16986 16988
refl 16968
law 16990
subst 16975 16968 16973 16989 16991
= 16765 193
refl 632
law 16994
subst 16993 70 8728 16882 16995
subst 16967 16973 16968 16992 16996
subst 16967 16968 16782 16972 16997
refl 16964
law 16999
subst 16966 632 16782 16998 17000
* 1 16765
= 16778 17002
= 16777 1
+ 4740 51
spec 16835 51 16836
s 4740
+ 4742 51
= 1 17008
= 17008 1
+ 4740 0
s 17011
+ 4742 0
s 17013
= 17014 193
add0 4740
law 17016
refl 17012
law 17018
subst 17015 17011 4740 17017 17019
addS 4740 0
law 17021
subst 17010 17012 17007 17020 17022
refl 17005
law 17024
subst 17009 17005 17007 17023 17025
= 16777 193
refl 637
law 17028
subst 17027 69 4740 4799 17029
subst 17004 17007 17005 17026 17030
subst 17004 17005 16781 17006 17031
refl 638
law 17033
subst 17003 637 16781 17032 17034
subst 16780 16964 16783 17001 17035
subst 16780 16783 16776 16963 17036
subst 16779 638 16776 17037 17034
+ 16775 51
+ 7951 4742
+ 16790 17040
+ 17041 51
= 17042 1
+ 51 16774
+ 16773 17044
+ 16790 467
+ 51 16799
= 17046 17047
* 17 15507
+ 17049 8
+ 17049 1
+ 5 17051
= 17050 17052
all 17053
spec 34 16773 2265
spec 17054 51 17055
spec 17048 16774 17056
+ 16774 51
+ 16773 17058
+ 17040 51
+ 16790 17060
= 17061 16799
= 17060 1
+ 8728 16781
+ 7951 467
= 17065 16816
spec 16808 51 16809
spec 17066 4740 17067
+ 8728 17005
+ 7951 17008
= 17070 16801
refl 17069
law 17072
subst 17071 17005 16781 17006 17073
+ 17040 1
+ 7951 16833
= 17075 17076
+ 7997 5
+ 17078 1
= 17079 16804
all 17080
spec 23 8728 2265
spec 17081 4740 17082
spec 17077 51 17083
subst 17063 17069 17064 17074 17084
subst 17063 17064 17044 17068 17085
refl 17059
law 17087
subst 17062 17058 17044 17086 17088
+ 17041 1
+ 16790 17075
= 17090 17091
+ 17049 5
+ 17093 1
= 17094 17050
all 17095
spec 23 16773 2265
spec 17096 16774 17097
spec 17092 51 17098
subst 17043 17059 17045 17089 17099
subst 17043 17045 16776 17057 17100
s 16775
= 1 17042
+ 16775 0
s 17104
+ 17041 0
s 17106
= 17107 193
add0 16775
law 17109
refl 17105
law 17111
subst 17108 17104 16775 17110 17112
addS 16775 0
law 17114
subst 17043 17105 17102 17113 17115
refl 17039
law 17117
subst 17103 17039 17102 17116 17118
= 16769 193
= 16768 1
* 1 4740
+ 17122 5
+ 1 17123
* 17 17124
* 5 4742
+ 17126 17
+ 5 17127
* 112 17128
= 17129 1
* 17 17123
+ 70 17131
* 112 17127
+ 148 17133
= 17134 1
+ 8728 17131
+ 7951 17133
= 17137 16801
= 17133 1
* 17 17122
+ 17140 69
* 112 17126
+ 17142 583
= 17143 1
+ 16773 69
+ 16790 583
= 17146 16799
refl 17145
law 17148
subst 17147 69 4740 4799 17149
+ 1 583
= 17143 17151
= 17142 1
* 17 4740
* 1 17154
* 5 16152
= 17156 59
= 16152 1
* 4740 17
spec 4808 17 4809
* 69 17
= 16158 4774
refl 17161
law 17163
subst 17162 69 4740 4799 17164
= 1 16158
* 583 1
* 112 70
= 17167 17168
spec 15717 5 15718
spec 17169 17 17170
subst 17166 17161 17154 17171 17164
subst 17158 17161 17159 17165 17172
subst 17158 17159 16772 17160 17173
refl 17155
law 17175
subst 17157 17154 16772 17174 17176
* 8728 4740
spec 16876 4740 16877
* 70 4740
* 148 4742
= 17181 15483
refl 17180
law 17183
subst 17182 70 8728 16882 17184
= 1 17181
spec 4765 4740 16887
subst 17186 17180 17140 17187 17184
subst 17153 17180 17178 17185 17188
subst 17153 17178 17155 17179 17189
subst 17153 17155 16773 17177 17190
refl 17141
law 17192
subst 17152 17140 16773 17191 17193
subst 17144 17145 16788 17150 17194
+ 17126 1
* 112 17196
+ 17142 489
= 17197 17198
spec 15684 17122 15685
spec 17199 5 17200
subst 17139 17141 16788 17195 17201
refl 17136
law 17203
subst 17138 17131 16788 17202 17204
+ 1 17133
= 17134 17206
refl 17132
law 17208
subst 17207 70 8728 16882 17209
subst 17135 17136 16794 17205 17210
spec 15684 1 15685
spec 9148 17123 17212
subst 17130 17132 16794 17211 17213
subst 17130 16794 16775 16811 17214
= 16768 489
= 16767 1
+ 17123 1
+ 17127 5
= 17219 1
+ 17122 13
+ 17126 8
+ 5 17196
= 17222 17223
* 17 15504
+ 17225 8
+ 17225 1
+ 5 17227
= 17226 17228
all 17229
spec 34 17122 2265
spec 17230 1 17231
spec 17224 5 17232
+ 17122 8
+ 17126 18
= 17235 17196
refl 17234
law 17237
subst 17236 8 13 15086 17238
+ 17127 1
+ 17126 25
= 17240 17241
+ 17225 5
+ 17243 1
= 17244 17226
all 17245
spec 23 17122 2265
spec 17246 5 17247
spec 17242 1 17248
subst 17220 17234 17221 17239 17249
subst 17220 17221 17124 17233 17250
= 16767 13
= 16766 1
* 5 16782
* 17 16785
= 17255 1
+ 5 17122
spec 14250 17122 14251
* 5 8728
+ 4594 17259
* 17 7951
+ 14901 17261
= 17262 1
+ 5 17259
+ 17 17261
= 17265 25
= 17261 1
* 64 17
spec 8685 17 8686
* 59 17
* 69 112
= 17271 4774
refl 17270
law 17273
subst 17272 59 64 8731 17274
= 1 17271
spec 84 17 8736
subst 17276 17270 17259 17277 17274
subst 17267 17270 17268 17275 17278
subst 17267 17268 17122 17269 17279
refl 17264
law 17281
subst 17266 17259 17122 17280 17282
+ 1 17261
= 17262 17284
refl 17260
law 17286
subst 17285 4594 5 14919 17287
subst 17263 17264 17257 17283 17288
spec 14926 8728 14927
subst 17256 17260 17257 17289 17290
subst 17256 17257 17123 17258 17291
= 16766 70
refl 633
law 17294
subst 17293 632 16782 16998 17295
subst 17253 17254 17123 17292 17296
refl 634
law 17298
subst 17252 633 17123 17297 17299
subst 17217 17218 17124 17251 17300
refl 635
law 17302
subst 17216 634 17124 17301 17303
subst 17121 17125 16775 17215 17304
refl 636
law 17306
subst 17120 635 16775 17305 17307
subst 16770 17102 17039 17119 17308
subst 16770 17039 16776 17101 17309
subst 16770 16776 638 17038 17310
gen 17311
gen 17312
gen 17313
mp 642 16764 17314
intro 17315
* 11627 5
* 12236 1
s 17318
= 17317 17319
imp 17320 89
all 17321
imp 17322 89
imp 17323 89
all 17324
imp 17325 89
= 58 234
imp 17327 89
all 17328
spec 13009 193 2265
spec 471 1 2265
mp 471 17330 17331
imp 857 186
imp 12872 17333
spec 16424 17 16425
spec 17334 112 17335
+ 193 5
= 17337 17
spec 651 5 2265
+ 6 17
= 17340 1
+ 51 13
+ 168 5
= 1 17343
= 17343 1
+ 51 17
+ 17346 5
= 17347 1
+ 51 18
= 17349 467
refl 7017
law 17351
subst 17350 8 13 15086 17352
+ 17346 1
+ 51 25
= 17354 17355
spec 7019 5 7020
spec 17356 1 17357
subst 17348 7017 17342 17353 17358
= 17343 13
= 168 1
spec 14250 51 14251
+ 17 51
= 1 17363
= 17363 1
s 4398
= 17366 193
refl 2349
law 17368
subst 17367 2348 5 4589 17369
addS 5 0
law 17371
subst 17365 2349 6 17370 17372
refl 2343
law 17374
subst 17364 2343 6 17373 17375
subst 17361 2343 7015 17362 17376
refl 7
law 17378
subst 17360 6 7015 17377 17379
subst 17345 7016 17342 17359 17380
subst 17344 7 17342 17381 17379
+ 467 5
spec 7019 1 7020
spec 7018 5 17384
= 17340 42
refl 17337
law 17387
subst 17386 193 467 2362 17388
subst 17341 17383 17342 17385 17389
subst 17341 17342 7 17382 17390
subst 17341 7 17 2265 17391
mp 17338 17339 17392
intro 17393
mp 653 17336 17394
mp 1683 17395 2265
mp 4113 17332 17396
* 13163 5
s 16687
= 17398 17399
imp 17400 89
all 17401
imp 17402 89
imp 17403 89
all 17404
imp 17405 89
* 11627 1
* 11626 11626
* 11626 17408
s 17409
= 17407 17410
imp 17411 89
all 17412
= 467 11626
imp 17414 89
all 17415
imp 17416 89
spec 581 610 2265
spec 6000 234 6001
mp 2521 17419 6003
mp 13056 17420 2265
mp 17417 17418 17421
* 296 298
s 17423
* 17424 5
s 16672
= 17425 17426
imp 17427 89
all 17428
imp 17429 89
imp 17430 89
all 17431
imp 17432 89
* 335 17
* 335 13162
* 17434 17435
+ 17436 5
* 13163 17437
= 17438 17399
imp 17439 89
all 17440
imp 17441 89
* 373 11626
* 10074 17443
+ 17444 1
spec 17431 17445 2265
* 11627 17445
* 12236 17444
s 17448
= 17447 17449
spec 17440 17444 2265
= 17438 1
* 11627 17444
+ 17453 17407
* 13163 17436
+ 17455 17398
= 17456 1
+ 17453 17410
* 13162 13162
* 13162 17459
s 17460
+ 17455 17461
= 17462 1
* 742 17444
s 17464
+ 17453 17465
* 12174 17436
s 17467
+ 17455 17468
= 17469 1
+ 11627 742
* 17471 17444
s 17472
+ 13163 12174
* 17474 17436
s 17475
* 1 17436
s 17477
= 17476 17478
= 1 12265
= 12265 1
+ 373 168
* 17482 375
s 17483
+ 335 373
* 17485 337
s 17486
= 17487 1
+ 11626 742
s 17489
= 1 17474
+ 13163 1
+ 13162 1
s 17493
= 17492 17494
spec 11 11626 2265
spec 17495 742 17496
refl 17471
law 17498
subst 17491 17471 17490 17497 17499
= 17487 193
* 17485 1
+ 793 538
= 17502 17503
+ 296 5
* 17505 1
+ 6132 59
= 17506 17507
all 17508
spec 80 373 2265
spec 17509 168 17510
spec 17504 375 17511
refl 17484
law 17513
subst 17501 17483 17489 17512 17514
subst 17488 17490 17471 17500 17515
s 5803
= 12265 17517
s 1368
= 1 17485
addS 373 17
law 17521
refl 17482
law 17523
subst 17520 17482 17519 17522 17524
= 296 193
+ 335 112
= 1 17527
refl 1368
law 17529
subst 17528 1368 127 2265 17530
refl 335
law 17532
subst 17526 127 1368 17531 17533
subst 15054 17519 17482 17525 17534
refl 12236
law 17536
subst 17518 335 17482 17535 17537
subst 17481 17484 17471 17516 17538
subst 17480 12236 17471 17539 17537
refl 17473
law 17541
subst 17479 17471 12236 17540 17542
+ 17453 17464
s 17544
+ 17455 17467
s 17546
= 17547 193
= 1 17475
* 17474 1
* 13163 1
* 12174 1
+ 17551 17552
= 17550 17553
+ 17424 5
* 17555 1
* 17424 1
+ 17557 59
= 17556 17558
all 17559
spec 80 11627 2265
spec 17560 742 17561
spec 17554 17444 17562
refl 17472
law 17564
subst 17549 17472 17544 17563 17565
refl 17545
law 17567
subst 17548 17544 17472 17566 17568
addS 17453 17464
law 17570
subst 17470 17545 17473 17569 17571
subst 17470 17473 17449 17543 17572
+ 17455 193
= 17462 17574
= 1 17467
= 17467 1
* 168 10074
* 375 17443
* 17578 17579
* 337 17435
* 1 17581
= 17582 17460
* 373 17434
= 1 17584
= 17584 1
* 373 273
* 335 11391
= 17588 793
refl 17587
law 17590
subst 17589 273 375 2265 17591
+ 17126 7951
+ 4740 17593
+ 5 17594
= 1 17588
= 17588 1
+ 5 4740
* 2043 17598
* 2417 15487
= 17600 1
+ 17598 17593
+ 15487 1
+ 17 16833
= 17603 17604
spec 14807 4740 14808
spec 17605 17593 17606
* 51 17598
* 112 17598
+ 17608 17609
* 51 15487
* 127 15487
+ 17611 17612
= 17613 1
+ 17598 17609
+ 15487 17612
= 17616 17603
= 17612 1
+ 7951 17126
+ 1 7997
= 16805 17620
spec 15 7951 2265
spec 17621 17126 17622
* 112 4740
+ 148 17624
* 127 4742
+ 146 17626
= 17627 1
+ 7951 17624
+ 7997 17626
= 17630 16805
= 17626 1
* 5 583
* 17 9803
= 17634 70
refl 17633
law 17636
subst 17635 583 4742 15859 17637
* 7951 17
* 7997 1
* 17 8464
= 17640 17641
spec 4766 112 4767
spec 17642 17 17643
* 148 17
* 146 112
= 17646 4774
refl 17645
law 17648
subst 17647 148 7951 16191 17649
= 1 17646
* 146 1
* 127 70
= 17652 17653
spec 8449 5 8450
spec 17654 17 17655
subst 17651 17645 17624 17656 17649
subst 17632 17645 17639 17650 17657
subst 17632 17639 17633 17644 17658
subst 17632 17633 17126 17638 17659
refl 17629
law 17661
subst 17631 17624 17126 17660 17662
+ 1 17626
= 17627 17664
refl 17625
law 17666
subst 17665 148 7951 16191 17667
subst 17628 17629 17619 17663 17668
* 127 25
+ 146 8464
= 17670 17671
* 234 8
+ 4770 8501
= 17673 17674
all 17675
spec 74 112 2265
spec 17676 5 17677
spec 17672 4740 17678
subst 17618 17625 17619 17669 17679
subst 17618 17619 17593 17623 17680
refl 17615
law 17682
subst 17617 17609 17593 17681 17683
+ 1 17612
= 17613 17685
= 17611 1
* 51 4740
+ 238 17688
+ 7317 16236
= 17690 1
+ 5 17688
+ 17 16236
= 17693 25
spec 56 4740 2265
refl 17692
law 17696
subst 17694 17688 4740 17695 17697
+ 1 16236
= 17690 17699
refl 17689
law 17701
subst 17700 238 5 8786 17702
subst 17691 17692 17598 17698 17703
spec 16256 4740 16257
subst 17687 17689 17598 17704 17705
refl 17610
law 17707
subst 17686 17608 17598 17706 17708
subst 17614 17615 17602 17684 17709
spec 16351 17598 16352
subst 17601 17610 17602 17710 17711
subst 17601 17602 17595 17607 17712
* 2043 273
* 2417 11391
= 17715 16349
= 11391 1
* 17346 5
* 2043 17
= 17719 1
+ 238 69
+ 7317 583
= 17722 1
+ 5 69
+ 17 583
= 17725 25
refl 17724
law 17727
subst 17726 69 4740 4799 17728
= 17722 17151
refl 17721
law 17731
subst 17730 238 5 8786 17732
subst 17723 17724 17598 17729 17733
= 16330 16333
spec 7381 17 7382
spec 17735 5 17736
subst 17720 17721 17598 17734 17737
= 11391 8728
= 373 1
spec 12687 51 12688
= 1 15814
= 15814 1
= 15818 193
add0 17
law 17745
refl 17366
law 17747
subst 17744 4398 17 17746 17748
addS 17 0
law 17750
subst 17743 17366 168 17749 17751
refl 17363
law 17753
subst 17742 17363 168 17752 17754
subst 17740 17363 17346 17741 17755
refl 273
law 17757
subst 17739 168 17346 17756 17758
subst 17717 17718 17598 17738 17759
refl 17714
law 17761
subst 17716 273 17598 17760 17762
* 1 11391
= 17588 17764
subst 17765 373 2043 15831 17591
subst 17597 17714 17599 17763 17766
subst 17597 17599 17595 17713 17767
subst 17596 17587 17595 17768 17591
+ 5 7951
* 17346 17770
+ 17 7997
* 2043 17772
= 17773 1
+ 4740 17126
+ 17770 17775
+ 4742 17225
+ 17772 17777
= 17778 1
+ 7951 17775
+ 5 17780
+ 7997 17777
+ 17 17782
= 17783 25
= 17782 1
+ 4740 17619
+ 7997 17225
+ 4742 17787
= 17788 16833
refl 17786
law 17790
subst 17789 17619 17593 17623 17791
+ 7997 16833
+ 4742 16805
= 17793 17794
+ 7953 8
+ 7953 1
+ 5 17797
= 17796 17798
all 17799
spec 34 7951 2265
spec 17800 4740 17801
spec 17795 17126 17802
subst 17785 17786 17594 17792 17803
refl 17781
law 17805
subst 17784 17780 17594 17804 17806
+ 17772 1
+ 17 16805
= 17808 17809
spec 14807 7951 14808
spec 17810 17775 17811
subst 17779 17781 17595 17807 17812
* 51 17770
* 17 17770
+ 17814 17815
* 51 17772
* 112 17772
+ 17817 17818
= 17819 1
+ 17770 17815
+ 17772 17818
= 17822 17808
= 17818 1
+ 69 17261
* 112 7997
+ 583 17826
= 17827 1
+ 4740 17261
+ 4742 17826
= 17830 16833
= 17826 1
* 4740 112
spec 4808 112 4809
* 583 127
= 17835 8542
refl 17271
law 17837
subst 17836 69 4740 4799 17838
= 1 17835
spec 17169 112 17170
subst 17840 17271 17261 17841 17838
subst 17832 17271 17833 17839 17842
subst 17832 17833 17126 17834 17843
refl 17829
law 17845
subst 17831 17261 17126 17844 17846
+ 1 17826
= 17827 17848
refl 17825
law 17850
subst 17849 69 4740 4799 17851
subst 17828 17829 17775 17847 17852
* 112 25
+ 583 489
= 17854 17855
spec 15684 5 15685
spec 17856 7951 17857
subst 17824 17825 17775 17853 17858
refl 17821
law 17860
subst 17823 17815 17775 17859 17861
+ 1 17818
= 17819 17863
= 17817 1
+ 238 16930
* 51 7997
+ 7317 17867
= 17868 1
+ 5 16930
+ 17 17867
= 17871 25
spec 56 7951 2265
refl 17870
law 17874
subst 17872 16930 7951 17873 17875
+ 1 17867
= 17868 17877
refl 17866
law 17879
subst 17878 238 5 8786 17880
subst 17869 17870 17770 17876 17881
spec 16256 7951 16257
subst 17865 17866 17770 17882 17883
refl 17816
law 17885
subst 17864 17814 17770 17884 17886
subst 17820 17821 17776 17862 17887
spec 17735 17770 17736
subst 17774 17816 17776 17888 17889
subst 17774 17776 17595 17813 17890
* 17346 10074
* 2043 17434
= 17893 16330
= 17434 1
* 2043 5
* 2417 17
= 17897 1
+ 238 148
+ 7317 146
= 17900 1
+ 5 148
+ 17 146
= 17903 25
refl 17902
law 17905
subst 17904 148 7951 16191 17906
+ 1 146
= 17900 17908
refl 17899
law 17910
subst 17909 238 5 8786 17911
subst 17901 17902 17770 17907 17912
spec 16351 5 16352
subst 17898 17899 17770 17913 17914
= 17434 8728
refl 10074
law 17917
subst 17916 373 2043 15831 17918
subst 17895 17896 17770 17915 17919
refl 17892
law 17921
subst 17894 10074 17770 17920 17922
* 1 17434
= 17584 17924
refl 17578
law 17926
subst 17925 168 17346 17756 17927
subst 17586 17892 17771 17923 17928
subst 17586 17771 17595 17891 17929
subst 17586 17595 17587 17769 17930
subst 17586 17587 11626 17592 17931
subst 17585 17578 11626 17932 17927
* 13162 1
= 17934 17460
= 1 17581
= 17581 1
* 375 373
* 17938 11626
* 337 335
* 17940 13162
* 1 13162
= 17941 17942
spec 5817 373 5818
refl 17939
law 17945
subst 17943 17938 11626 17944 17946
= 1 17941
* 17940 1
* 337 793
= 17949 17950
spec 5848 373 5849
spec 17951 11626 17952
subst 17948 17939 17579 17953 17946
subst 17937 17939 17408 17947 17954
refl 17579
law 17956
subst 17936 17579 17408 17955 17957
refl 17409
law 17959
subst 17935 17408 17579 17958 17960
subst 17583 11626 17578 17933 17961
* 17434 1
* 12174 17963
* 17584 4722
= 17964 17965
* 12220 59
* 790 9001
= 17967 17968
all 17969
* 7292 59
* 1289 70
= 17971 17972
all 17973
all 17974
spec 589 168 2265
spec 17975 375 17976
spec 17970 10074 17977
spec 17966 17443 17978
subst 17577 17580 17409 17962 17979
refl 17464
law 17981
subst 17576 17464 17409 17980 17982
refl 17458
law 17984
subst 17575 17409 17464 17983 17985
subst 17463 17466 17449 17573 17986
+ 17455 1
= 17456 17988
refl 17454
law 17990
subst 17989 17407 17410 2265 17991
subst 17457 17458 17449 17987 17992
+ 17436 1
* 13163 17994
+ 17455 17551
= 17995 17996
* 17424 8
+ 17425 17557
= 17998 17999
all 18000
spec 74 11627 2265
spec 18001 17444 18002
spec 17997 1 18003
subst 17452 17454 17449 17993 18004
mp 17450 17451 18005
intro 18006
mp 17442 17446 18007
intro 18008
mp 17433 2265 18009
intro 18010
gen 18011
mp 17413 17422 18012
intro 18013
dne 18014
mp 17406 2265 18015
intro 18016
gen 18017
mp 17329 17397 18018
intro 18019
dne 18020
mp 17326 2265 18021
intro 18022
gen 18023
mp 439 2265 18024
intro 18025
dne 18026
intro 18027
intro 18028
intro 18029
intro 18030
gen 18031
gen 18032
gen 18033
gen 18034
mp 631 17316 18035
intro 18036
* 9803 69
= 18038 1
* 112 83
* 112 69
* 127 18041
= 18042 1
* 112 8684
* 146 148
= 1 18045
spec 17654 70 17655
refl 585
law 18048
subst 18046 585 18044 18047 18049
= 18042 8464
= 18041 1
* 17 148
= 1 18053
= 18053 1
= 18053 70
refl 8684
law 18057
subst 18056 70 8728 16882 18058
subst 18055 17259 17122 17280 18059
subst 18054 8684 17122 18060 18058
* 17 64
= 17624 1
* 1 69
= 17633 59
refl 18064
law 18066
subst 18065 69 4740 4799 18067
* 8728 5
spec 16876 5 16877
* 70 5
= 17645 8728
refl 18071
law 18073
subst 18072 70 8728 16882 18074
= 1 17645
spec 4765 5 16887
subst 18076 18071 18062 18077 18074
subst 18063 18071 18069 18075 18078
subst 18063 18069 18064 18070 18079
subst 18063 18064 17122 18068 18080
= 18041 489
refl 83
law 18083
subst 18082 59 64 8731 18084
subst 18052 18062 17122 18081 18085
subst 18052 17122 8684 18061 18086
refl 18040
law 18088
subst 18051 83 8684 18087 18089
subst 18043 18044 585 18050 18090
spec 16167 59 16168
subst 18039 18040 585 18091 18092
gen 18093
gen 18094
gen 18095
gen 18096
mp 590 18037 18097
intro 18098
spec 572 1 2265
mp 480 18100 2265
* 17 16771
s 18102
= 1316 18103
imp 18104 89
all 18105
imp 18106 89
s 59
* 6 18108
= 18109 576
spec 18105 18108 2265
s 64
* 193 18112
* 1 1
* 1 18114
s 18115
= 18113 18116
subst 3871 5 193 2265 4142
* 6 5
s 18119
* 2103 18120
= 18121 1
+ 18114 18115
+ 18114 18123
+ 18114 18124
+ 1 18125
+ 1 18126
+ 1 18127
+ 51 18128
+ 51 18129
* 193 193
* 193 18131
s 18132
* 6 6
* 6 18134
s 18135
= 1 18136
= 18136 1
+ 18129 51
+ 574 575
+ 574 18140
+ 574 18141
+ 5 18142
+ 5 18143
+ 5 18144
+ 51 18145
+ 18146 51
= 18147 1
+ 18128 51
+ 51 18149
+ 18145 51
+ 51 18151
= 18152 467
= 18151 1
+ 51 18127
+ 1 18155
spec 16286 18127 16288
+ 18127 51
+ 1 18158
+ 18144 51
+ 5 18160
= 18161 8
= 18160 1
+ 51 18126
+ 1 18164
spec 16286 18126 16288
+ 18126 51
+ 1 18167
+ 18143 51
+ 5 18169
= 18170 8
= 18169 1
+ 51 18125
+ 1 18173
spec 16286 18125 16288
+ 18125 51
+ 1 18176
+ 18142 51
+ 5 18178
= 18179 8
= 18178 1
+ 51 18124
+ 18114 18182
+ 574 467
+ 574 1
+ 51 18185
= 18184 18186
+ 16771 8
+ 16771 1
+ 5 18189
= 18188 18190
all 18191
spec 34 18114 2265
spec 18192 51 18193
spec 18187 18124 18194
+ 18124 51
+ 18114 18196
+ 18141 51
+ 574 18198
= 18199 18185
= 18198 1
+ 51 18123
+ 18114 18202
spec 18187 18123 18194
+ 18123 51
+ 18114 18205
+ 18140 51
+ 574 18207
= 18208 18185
= 18207 1
+ 51 18115
+ 18114 18211
spec 18187 18115 18194
+ 18115 51
+ 18114 18214
+ 575 51
+ 574 18216
= 18217 18185
+ 575 1
+ 1 575
= 18219 18220
spec 15 18115 2265
spec 18221 51 18222
refl 18215
law 18224
subst 18218 18214 18211 18223 18225
+ 18140 1
+ 574 18219
= 18227 18228
+ 16771 5
+ 18230 1
= 18231 18188
all 18232
spec 23 18114 2265
spec 18233 18115 18234
spec 18229 51 18235
subst 18210 18215 18212 18226 18236
subst 18210 18212 18202 18213 18237
refl 18206
law 18239
subst 18209 18205 18202 18238 18240
+ 18141 1
+ 574 18227
= 18242 18243
spec 18233 18123 18234
spec 18244 51 18245
subst 18201 18206 18203 18241 18246
subst 18201 18203 18182 18204 18247
refl 18197
law 18249
subst 18200 18196 18182 18248 18250
+ 18142 1
+ 574 18242
= 18252 18253
spec 18233 18124 18234
spec 18254 51 18255
subst 18181 18197 18183 18251 18256
subst 18181 18183 18173 18195 18257
refl 18177
law 18259
subst 18180 18176 18173 18258 18260
+ 18143 1
+ 5 18252
= 18262 18263
spec 22 18125 14848
spec 18264 51 18265
subst 18172 18177 18174 18261 18266
subst 18172 18174 18164 18175 18267
refl 18168
law 18269
subst 18171 18167 18164 18268 18270
+ 18144 1
+ 5 18262
= 18272 18273
spec 22 18126 14848
spec 18274 51 18275
subst 18163 18168 18165 18271 18276
subst 18163 18165 18155 18166 18277
refl 18159
law 18279
subst 18162 18158 18155 18278 18280
+ 18145 1
+ 5 18272
= 18282 18283
spec 22 18127 14848
spec 18284 51 18285
subst 18154 18159 18156 18281 18286
subst 18154 18156 18129 18157 18287
refl 18150
law 18289
subst 18153 18149 18129 18288 18290
+ 18146 1
+ 51 18282
= 18292 18293
spec 7019 18128 7020
spec 18294 51 18295
subst 18148 18150 18130 18291 18296
s 18129
= 1 18147
+ 18129 0
s 18300
+ 18146 0
s 18302
= 18303 193
add0 18129
law 18305
refl 18301
law 18307
subst 18304 18300 18129 18306 18308
addS 18129 0
law 18310
subst 18148 18301 18298 18309 18311
refl 18139
law 18313
subst 18299 18139 18298 18312 18314
= 18136 193
= 18135 1
+ 1 18114
+ 1 18318
+ 51 18319
* 467 18320
+ 5 574
+ 5 18322
+ 51 18323
* 7015 18324
= 18325 1
+ 1 18124
+ 18320 18327
+ 5 18141
+ 18324 18329
= 18330 1
+ 18319 18327
+ 51 18332
+ 18323 18329
+ 51 18334
= 18335 467
= 18334 1
+ 18318 18327
+ 1 18338
+ 18322 18329
+ 5 18340
= 18341 8
= 18340 1
+ 18114 18327
+ 1 18344
+ 574 18329
+ 5 18346
= 18347 8
+ 574 8
+ 5 18185
= 18349 18350
spec 18192 1 18193
spec 18351 18124 18352
refl 18345
law 18354
subst 18348 18344 18126 18353 18355
+ 18322 1
= 18357 18350
spec 22 18114 14848
spec 18358 18327 18359
subst 18343 18345 18127 18356 18360
refl 18339
law 18362
subst 18342 18338 18127 18361 18363
+ 18323 1
+ 5 18357
= 18365 18366
spec 22 18318 14848
spec 18367 18327 18368
subst 18337 18339 18128 18364 18369
refl 18333
law 18371
subst 18336 18332 18128 18370 18372
+ 18324 1
+ 51 18365
= 18374 18375
spec 7019 18319 7020
spec 18376 18327 18377
subst 18331 18333 18129 18373 18378
* 51 18320
* 1 18320
+ 18380 18381
* 51 18324
* 5 18324
+ 18383 18384
= 18385 1
+ 18320 18381
+ 18324 18384
= 18388 18374
= 18384 1
* 1 18319
+ 52 18391
* 5 18323
+ 4594 18393
= 18394 1
+ 1 18391
+ 5 18393
= 18397 8
= 18393 1
* 1 18318
+ 18114 18400
* 5 18322
+ 574 18402
= 18403 18185
* 5 8
+ 574 59
= 18405 18406
spec 73 1 14947
spec 18407 18114 18408
refl 18401
law 18410
subst 18404 18400 18123 18409 18411
spec 18407 18318 18408
subst 18399 18401 18124 18412 18413
refl 18396
law 18415
subst 18398 18391 18124 18414 18416
+ 1 18393
= 18394 18418
refl 18392
law 18420
subst 18419 52 1 2947 18421
subst 18395 18396 18327 18417 18422
spec 14961 18319 14962
subst 18390 18392 18327 18423 18424
refl 18387
law 18426
subst 18389 18381 18327 18425 18427
+ 1 18384
= 18385 18429
= 18383 1
* 51 18319
+ 16927 18432
* 51 18323
+ 16927 18434
= 18435 1
+ 51 18432
+ 51 18434
= 18438 467
= 18434 1
* 51 18318
+ 55 18441
* 51 18322
+ 238 18443
= 18444 1
+ 1 18441
+ 5 18443
= 18447 8
= 18443 1
* 51 18114
+ 55 18450
* 51 574
+ 238 18452
= 18453 1
+ 1 18450
+ 5 18452
= 18456 8
spec 56 18114 2265
refl 18455
law 18459
subst 18457 18450 18114 18458 18460
+ 1 18452
= 18453 18462
refl 18451
law 18464
subst 18463 55 1 2949 18465
subst 18454 18455 18318 18461 18466
spec 8619 1 8620
spec 8618 18114 18468
subst 18449 18451 18318 18467 18469
refl 18446
law 18471
subst 18448 18441 18318 18470 18472
+ 1 18443
= 18444 18474
refl 18442
law 18476
subst 18475 55 1 2949 18477
subst 18445 18446 18319 18473 18478
spec 8618 18318 18468
subst 18440 18442 18319 18479 18480
refl 18437
law 18482
subst 18439 18432 18319 18481 18483
+ 1 18434
= 18435 18485
refl 18433
law 18487
subst 18486 16927 51 16942 18488
subst 18436 18437 18320 18484 18489
spec 16949 18319 16950
subst 18431 18433 18320 18490 18491
refl 18382
law 18493
subst 18430 18380 18320 18492 18494
subst 18386 18387 18328 18428 18495
spec 7381 1 7382
spec 7380 18320 18497
subst 18326 18382 18328 18496 18498
subst 18326 18328 18129 18379 18499
* 467 18131
* 7015 18134
= 18502 7378
= 18134 1
* 467 467
* 7015 7015
= 18506 1
+ 467 18318
spec 7018 18318 17384
* 1 467
+ 16947 18510
* 51 7015
* 5 7015
+ 18512 18513
= 18514 1
+ 467 18510
+ 7015 18513
= 18517 7016
= 18513 1
+ 52 18114
+ 4594 574
+ 1 574
= 18521 18522
refl 18520
law 18524
subst 18523 52 1 2947 18525
spec 14961 1 14962
subst 18519 18520 18318 18526 18527
refl 18516
law 18529
subst 18518 18510 18318 18528 18530
+ 1 18513
= 18514 18532
= 18512 1
+ 16927 238
= 18535 1
+ 51 55
+ 51 238
= 18538 467
refl 18537
law 18540
subst 18539 55 1 2949 18541
+ 1 238
= 18535 18543
refl 16948
law 18545
subst 18544 16927 51 16942 18546
subst 18536 18537 467 18542 18547
spec 16949 1 16950
subst 18534 16948 467 18548 18549
refl 18511
law 18551
subst 18533 16947 467 18550 18552
subst 18515 18516 18508 18531 18553
spec 7380 467 18497
subst 18507 18511 18508 18554 18555
subst 18507 18508 18320 18509 18556
* 467 193
* 7015 6
= 18559 7378
refl 18558
law 18561
subst 18560 193 467 2362 18562
* 1 6
= 18134 18564
refl 18131
law 18566
subst 18565 193 467 2362 18567
subst 18504 18558 18505 18563 18568
subst 18504 18505 18320 18557 18569
refl 18501
law 18571
subst 18503 18131 18320 18570 18572
* 1 18134
= 18135 18574
refl 18132
law 18576
subst 18575 193 467 2362 18577
subst 18317 18501 18321 18573 18578
subst 18317 18321 18129 18500 18579
refl 18133
law 18581
subst 18316 18132 18129 18580 18582
subst 18138 18298 18139 18315 18583
subst 18138 18139 18130 18297 18584
subst 18137 18133 18130 18585 18582
+ 51 467
+ 51 18318
* 18587 18588
+ 51 7015
+ 51 18322
* 18590 18591
= 18592 1
+ 1 18327
+ 51 18594
+ 18588 18595
+ 5 18329
+ 51 18597
+ 18591 18598
= 18599 1
+ 18318 18595
+ 51 18601
+ 18322 18598
+ 51 18603
= 18604 467
= 18603 1
+ 18114 18595
+ 1 18607
+ 574 18598
+ 5 18609
= 18610 8
= 18609 1
+ 18114 18594
+ 51 18613
+ 574 18597
+ 51 18615
= 18616 467
= 18615 1
spec 18351 18327 18352
subst 18618 18345 18127 18356 18619
refl 18614
law 18621
subst 18617 18613 18127 18620 18622
spec 18187 18594 18194
subst 18612 18614 18155 18623 18624
refl 18608
law 18626
subst 18611 18607 18155 18625 18627
spec 18358 18595 18359
subst 18606 18608 18156 18628 18629
subst 18606 18156 18129 18157 18630
refl 18602
law 18632
subst 18605 18601 18129 18631 18633
+ 18591 1
+ 51 18357
= 18635 18636
spec 7019 18318 7020
spec 18637 18595 18638
subst 18600 18602 18130 18634 18639
* 51 18588
* 467 18588
+ 18641 18642
* 51 18591
* 7015 18591
+ 18644 18645
= 18646 1
+ 18588 18642
+ 18591 18645
= 18649 18635
= 18645 1
+ 1 18123
+ 18588 18652
+ 5 18140
+ 18591 18654
= 18655 1
+ 18318 18652
+ 51 18657
+ 18322 18654
+ 51 18659
= 18660 467
= 18659 1
+ 18114 18652
+ 1 18663
+ 574 18654
+ 5 18665
= 18666 8
spec 18351 18123 18352
refl 18664
law 18669
subst 18667 18663 18327 18668 18670
spec 18358 18652 18359
subst 18662 18664 18594 18671 18672
refl 18658
law 18674
subst 18661 18657 18594 18673 18675
spec 18637 18652 18638
subst 18656 18658 18595 18676 18677
* 1 18588
+ 18641 18679
* 5 18591
+ 18644 18681
= 18682 1
+ 18588 18679
+ 18591 18681
= 18685 18635
= 18681 1
+ 52 18400
+ 4594 18402
= 18689 1
+ 1 18400
+ 5 18402
= 18692 8
refl 18691
law 18694
subst 18693 18400 18123 18409 18695
+ 1 18402
= 18689 18697
refl 18688
law 18699
subst 18698 52 1 2947 18700
subst 18690 18691 18652 18696 18701
spec 14961 18318 14962
subst 18687 18688 18652 18702 18703
refl 18684
law 18705
subst 18686 18679 18652 18704 18706
+ 1 18681
= 18682 18708
= 18644 1
+ 16927 18441
+ 16927 18443
= 18712 1
+ 51 18441
+ 51 18443
= 18715 467
refl 18714
law 18717
subst 18716 18441 18318 18470 18718
= 18712 18474
refl 18711
law 18721
subst 18720 16927 51 16942 18722
subst 18713 18714 18588 18719 18723
spec 16949 18318 16950
subst 18710 18711 18588 18724 18725
refl 18680
law 18727
subst 18709 18641 18588 18726 18728
subst 18683 18684 18653 18707 18729
spec 7380 18588 18497
subst 18651 18680 18653 18730 18731
subst 18651 18653 18595 18678 18732
refl 18648
law 18734
subst 18650 18642 18595 18733 18735
+ 1 18645
= 18646 18737
refl 18643
law 18739
subst 18738 18641 18588 18726 18740
subst 18647 18648 18596 18736 18741
* 18590 1
+ 55 7378
= 18743 18744
spec 7381 467 7382
spec 18745 18588 18746
subst 18593 18643 18596 18742 18747
subst 18593 18596 18130 18640 18748
* 193 1
s 18750
* 18587 18751
* 18590 18120
= 18753 18743
= 18120 1
+ 18318 51
+ 18322 51
= 18757 1
+ 51 18114
+ 1 18759
spec 16286 18114 16288
+ 18114 51
+ 1 18762
+ 574 51
+ 5 18764
= 18765 8
= 18185 18522
spec 15 18114 2265
spec 18767 51 18768
refl 18763
law 18770
subst 18766 18762 18759 18769 18771
spec 18358 51 18359
subst 18758 18763 18760 18772 18773
subst 18758 18760 18588 18761 18774
s 18318
= 1 18757
+ 18318 0
s 18778
+ 18322 0
s 18780
= 18781 193
add0 18318
law 18783
refl 18779
law 18785
subst 18782 18778 18318 18784 18786
addS 18318 0
law 18788
subst 18758 18779 18776 18787 18789
refl 18756
law 18791
subst 18777 18756 18776 18790 18792
= 18120 193
= 18119 1
* 467 1
* 7015 5
= 18797 1
+ 55 18114
+ 238 574
= 18800 18522
refl 18799
law 18802
subst 18801 55 1 2949 18803
spec 7380 1 18497
subst 18798 18799 18318 18804 18805
= 18119 64
refl 18750
law 18808
subst 18807 193 467 2362 18809
subst 18795 18796 18318 18806 18810
refl 18751
law 18812
subst 18794 18750 18318 18811 18813
subst 18755 18776 18756 18793 18814
subst 18755 18756 18588 18775 18815
refl 18752
law 18817
subst 18754 18751 18588 18816 18818
* 1 18120
= 18121 18820
s 193
= 2103 1
+ 467 51
+ 7015 51
= 18825 1
+ 51 2340
+ 51 2343
= 18828 467
refl 18827
law 18830
subst 18829 2340 467 2342 18831
spec 7018 51 17384
subst 18826 18827 18587 18832 18833
s 467
= 1 18825
+ 467 0
s 18837
+ 7015 0
s 18839
= 18840 193
add0 467
law 18842
refl 18838
law 18844
subst 18841 18837 467 18843 18845
addS 467 0
law 18847
subst 18826 18838 18835 18846 18848
refl 18824
law 18850
subst 18836 18824 18835 18849 18851
= 2103 193
refl 18822
law 18854
subst 18853 193 467 2362 18855
subst 18823 18835 18824 18852 18856
subst 18823 18824 18587 18834 18857
* 18822 18751
refl 18859
law 18860
subst 18821 18822 18587 18858 18861
subst 18122 18752 18589 18819 18862
subst 18122 18589 18130 18749 18863
subst 18122 18130 18133 18586 18864
subst 18117 193 5 18118 18865
mp 18110 18111 18866
intro 18867
mp 18107 2265 18868
intro 18869
gen 18870
mp 196 18101 18871
intro 18872
dne 18873
intro 18874
gen 18875
mp 582 18099 18876
intro 18877
spec 198 1 2265
spec 4653 1 4654
mp 480 18880 2265
subst 4144 1 0 2265 4197
mp 4651 18881 18882
intro 18883
mp 192 18879 18884
intro 18885
gen 18886
mp 573 18878 18887
intro 18888
imp 560 89
all 18890
= 13549 17
imp 18892 89
all 18893
imp 18894 89
imp 18895 89
imp 838 18896
imp 18897 89
imp 18898 89
all 18899
imp 18900 89
* 193 5
spec 550 18902 2265
spec 18901 17 18903
imp 846 89
all 18905
imp 18906 89
spec 18905 1 2265
imp 13556 846
* 611 1
+ 18910 5
= 18911 375
imp 18912 89
all 18913
imp 18914 89
imp 18915 89
imp 11356 18916
imp 18917 89
imp 18918 11365
all 18919
= 553 337
imp 18921 89
all 18922
imp 18923 89
imp 18924 89
imp 263 18925
imp 18926 89
= 337 265
imp 18928 89
all 18929
imp 18930 89
imp 18931 89
imp 263 18932
imp 18933 89
imp 18927 18934
all 18935
all 18936
spec 564 112 2265
spec 18937 17 18938
spec 18920 5 18939
spec 18909 1 18940
mp 560 18941 2265
mp 272 18908 18942
intro 18943
mp 18907 2265 18944
intro 18945
gen 18946
mp 18891 18904 18947
intro 18948
dne 18949
gen 18950
gen 18951
gen 18952
mp 571 18889 18953
intro 18954
mp 559 2265 13695
intro 18956
dne 18957
mp 263 2265 18958
mp 557 2265 2265
intro 18960
intro 18961
mp 559 2265 18962
intro 18963
dne 18964
spec 694 1 2265
= 1 13708
subst 18967 553 127 2265 13716
subst 10037 553 265 13717 18968
mp 266 18966 18969
intro 18970
mp 696 2265 18971
intro 18972
gen 18973
mp 556 18965 18974
intro 18975
dne 18976
mp 269 18959 18977
intro 18978
intro 18979
gen 18980
gen 18981
gen 18982
gen 18983
mp 565 18955 18984
intro 18985
= 539 168
imp 18987 89
all 18988
imp 18989 89
imp 18990 89
imp 537 18991
imp 18992 89
imp 18993 89
all 18994
imp 18995 89
imp 549 18996
all 18997
= 7 168
imp 18999 89
all 19000
imp 19001 89
+ 1316 5
= 19003 0
imp 19004 89
all 19005
imp 19006 89
imp 19007 89
imp 19002 19008
imp 19009 89
imp 19010 89
all 19011
imp 19012 89
ind 549
+ 58 0
= 19015 0
imp 19016 89
all 19017
imp 19018 89
imp 19019 89
imp 471 19020
imp 19021 89
spec 19011 0 2265
mp 471 2265 17331
* 193 0
+ 19025 0
= 19026 0
spec 19017 0 2265
* 6 0
+ 19029 0
= 19030 1
mul0 193
law 19032
add0 19025
law 19034
subst 19031 19025 0 19033 19035
mp 19027 19028 19036
intro 19037
mp 19019 19024 19038
intro 19039
mp 19022 19023 19040
intro 19041
mp 19013 19014 19042
+ 793 5
= 19044 373
imp 19045 89
all 19046
imp 19047 89
imp 19048 89
imp 4187 19049
imp 19050 89
imp 19051 89
all 19052
imp 19053 89
mp 543 2265 2265
intro 19055
intro 19056
mp 545 2265 19057
intro 19058
dne 19059
+ 6132 5
= 19061 335
imp 19062 89
all 19063
imp 19064 89
imp 19065 89
imp 16530 19066
imp 19067 89
imp 19068 89
all 19069
imp 19070 89
= 6 373
imp 19072 89
= 2271 335
imp 19074 89
all 19075
imp 19076 89
+ 793 168
= 19078 373
imp 19079 89
all 19080
imp 19081 89
imp 19082 89
imp 19077 19083
imp 19084 89
spec 19069 6 2265
imp 17361 89
= 2512 5
imp 19088 89
all 19089
imp 19090 89
imp 19087 19091
imp 10663 19092
spec 210 6 2265
spec 19093 373 19094
mp 12889 19095 2265
mp 19073 19096 2265
mp 19077 2265 19097
+ 538 6
= 19099 168
spec 19080 1 2265
+ 790 168
= 19102 1
s 539
s 13738
= 19105 193
refl 19104
law 19107
subst 19106 539 17 2265 19108
addS 538 5
law 19110
subst 19103 19104 168 19109 19111
mp 19100 19101 19112
intro 19113
mp 19082 19098 19114
intro 19115
mp 19085 19086 19116
intro 19117
mp 19071 2265 19118
intro 19119
+ 793 0
= 19121 373
imp 19122 89
all 19123
imp 19124 89
imp 19125 89
imp 5994 19126
imp 19127 89
spec 19069 0 2265
spec 471 112 2265
mp 5994 2265 19130
* 373 193
+ 19132 0
= 19133 168
spec 19123 193 2265
+ 14149 0
= 19136 1
+ 538 373
= 13994 1
+ 64 1
+ 64 168
= 19140 19141
= 1 335
= 1 168
refl 6
law 19145
subst 19144 6 373 2265 19146
refl 373
law 19148
subst 19143 373 6 19147 19149
+ 58 6
refl 19151
law 19152
subst 19142 6 373 19150 19153
subst 19139 19099 168 19112 19154
mulS 373 1
law 19156
add0 19132
law 19158
subst 19137 19132 19138 19157 19159
subst 19137 19138 168 19155 19160
mp 19134 19135 19161
intro 19162
mp 19125 19131 19163
intro 19164
mp 19128 19129 19165
intro 19166
mp 19071 2265 19167
intro 19168
mp 19073 19120 19169
intro 19170
dne 19171
mp 19071 2265 19172
intro 19173
gen 19174
mp 542 19060 19175
intro 19176
dne 19177
intro 19178
mp 545 2265 13885
intro 19180
dne 19181
mp 537 19179 19182
mp 19054 2265 19183
intro 19184
gen 19185
mp 548 2265 19186
intro 19187
dne 19188
intro 19189
gen 19190
mp 18998 19043 19191
gen 19192
mp 551 18986 19193
intro 19194
= 8 373
imp 19196 89
all 19197
imp 19198 89
imp 19199 519
imp 480 19200
all 19201
imp 19202 523
imp 19203 89
imp 19204 89
imp 480 19205
imp 19206 89
imp 19207 89
all 19208
imp 19209 89
imp 531 19210
all 19211
imp 2241 519
imp 480 19213
all 19214
imp 19215 200
imp 19216 89
imp 19217 89
imp 480 19218
imp 19219 89
imp 19220 89
all 19221
imp 19222 89
ind 531
= 59 168
imp 19225 89
all 19226
imp 19227 89
imp 2241 19228
imp 480 19229
all 19230
imp 102 89
imp 19231 19232
imp 19233 89
imp 19234 89
imp 471 19235
imp 19236 89
spec 19221 193 2265
spec 181 0 2265
imp 108 480
imp 476 19240
all 19241
spec 125 51 2265
spec 19242 1 19243
spec 19241 0 19244
mp 480 19245 2265
mp 2241 19246 2265
mp 2187 19239 19247
intro 19248
dne 19249
intro 19250
intro 19251
gen 19252
mp 19231 2265 19253
mp 102 19254 13531
intro 19255
mp 19234 19024 19256
intro 19257
mp 19237 19238 19258
intro 19259
mp 19223 19224 19260
= 8 335
imp 19262 89
all 19263
imp 19264 89
imp 19265 519
imp 480 19266
all 19267
imp 857 89
imp 19268 19269
imp 19270 89
imp 19271 89
imp 480 19272
imp 19273 89
imp 19274 89
all 19275
imp 19276 89
* 5 168
= 467 19278
imp 19279 89
all 19280
imp 19281 89
* 17 373
= 59 19283
imp 19284 89
all 19285
imp 19286 89
imp 19199 19287
imp 480 19288
all 19289
= 113 19278
imp 19291 89
all 19292
imp 19293 89
imp 19294 89
imp 19290 19295
imp 19296 89
imp 19297 89
imp 19282 19298
imp 19299 89
spec 19275 18564 2265
spec 487 1 2265
spec 486 6 19302
mp 480 19303 2265
spec 471 5 2265
mp 2280 19304 19305
mp 19282 2265 19306
imp 19144 89
= 70 112
imp 19309 89
all 19310
imp 19311 89
= 70 148
imp 19313 89
all 19314
imp 19315 89
imp 19312 19316
spec 500 1 2265
spec 499 5 19318
spec 19317 168 19319
imp 598 646
imp 480 19321
spec 19322 1 2265
mp 480 19323 2265
spec 502 17 16653
spec 209 168 16651
mp 19199 19326 2265
mp 19308 19327 2265
mp 537 19325 19328
mp 515 19324 19329
mp 519 19320 19330
mp 19287 2265 19331
intro 19332
= 64 19278
spec 19285 5 2265
= 8728 19283
subst 4144 1 168 2265 4197
* 1 373
= 538 19338
spec 66 168 2265
spec 19339 5 19340
subst 19336 168 1 19337 19341
mp 19334 19335 19342
intro 19343
mp 19287 2265 19344
intro 19345
mp 19308 19333 19346
intro 19347
dne 19348
intro 19349
intro 19350
gen 19351
mp 19290 2265 19352
= 8 19278
imp 19354 89
all 19355
imp 19356 89
spec 12679 1 12680
spec 14387 18564 19358
mp 121 19359 2265
spec 510 1 2265
spec 509 6 19361
mp 2280 19362 19305
mp 19357 19360 19363
mp 19294 19353 19364
intro 19365
mp 19297 19307 19366
intro 19367
mp 19300 19301 19368
intro 19369
intro 19370
mp 121 2265 2265
intro 19372
intro 19373
mp 524 2265 19374
intro 19375
dne 19376
mp 121 19371 19377
intro 19378
mp 522 2265 2265
intro 19380
intro 19381
mp 524 2265 19382
intro 19383
dne 19384
mp 522 19379 19385
intro 19386
mp 525 2265 2265
intro 19388
intro 19389
mp 527 2265 19390
intro 19391
dne 19392
mp 525 19387 19393
intro 19394
mp 527 2265 12850
intro 19396
dne 19397
mp 480 19395 19398
intro 19399
mp 528 19400 2265
mp 19277 2265 19401
intro 19402
gen 19403
mp 530 2265 19404
intro 19405
dne 19406
intro 19407
gen 19408
mp 19212 19261 19409
gen 19410
mp 533 19195 19411
intro 19412
+ 14901 1
= 19414 69
imp 19415 89
all 19416
imp 19417 89
= 25 14901
imp 19419 89
all 19420
imp 19421 89
= 113 15670
imp 19423 89
all 19424
imp 19425 89
+ 15670 1
= 19427 5
imp 19428 89
all 19429
imp 19430 89
imp 19431 121
imp 19426 19432
spec 14388 4594 14389
spec 19433 59 19434
= 5 4594
imp 3984 121
spec 110 5 2265
spec 19437 4594 19438
= 1 14901
refl 4594
law 19441
subst 19440 4594 5 14919 19442
mp 19436 19439 19443
mp 19422 19435 19444
= 19427 148
imp 19446 89
all 19447
imp 19448 89
imp 480 19449
imp 3880 19450
= 147 15681
imp 19452 89
all 19453
imp 19454 89
imp 108 19455
imp 3936 19456
all 19457
= 3098 112
imp 19459 89
all 19460
imp 19461 89
+ 4745 1
= 19463 148
imp 19464 89
all 19465
imp 19466 89
imp 108 19467
imp 19462 19468
all 19469
all 19470
spec 157 5 2265
spec 19471 5 19472
spec 19458 51 19473
spec 19451 1 19474
mp 4369 19475 12883
mp 480 19476 2265
mp 19418 19445 19477
intro 19478
gen 19479
gen 19480
mp 511 19413 19481
intro 19482
+ 17363 1
= 19484 2343
imp 19485 89
all 19486
imp 19487 89
= 7453 18
imp 19489 89
all 19490
imp 19491 89
imp 19492 14385
all 19493
spec 166 5 2265
spec 19494 1 19495
spec 164 51 19496
= 169 2343
imp 19498 89
all 19499
imp 19500 89
= 19484 168
imp 19502 89
all 19503
imp 19504 89
+ 15814 1
= 19506 373
imp 19507 89
all 19508
imp 19509 89
= 19506 5
imp 19511 89
all 19512
imp 19513 89
imp 10663 19514
imp 19510 19515
+ 15055 1
= 19517 17
imp 19518 89
all 19519
imp 19520 89
= 19517 5
imp 19522 89
all 19523
imp 19524 89
imp 108 19525
imp 19521 19526
all 19527
spec 125 2343 2265
spec 19528 6 19529
spec 19516 2340 19530
= 2343 6
imp 17365 19514
spec 110 2343 2265
spec 19533 6 19534
subst 19144 6 7015 17377 19146
subst 17365 7015 6 19536 17362
mp 19532 19535 19537
mp 19505 19531 19538
= 7 2343
imp 19540 89
all 19541
imp 19542 89
= 374 168
imp 19544 89
all 19545
imp 19546 89
imp 186 10663
imp 19547 19548
spec 10672 193 10673
spec 19549 2340 19550
mp 173 19551 2265
= 193 2340
imp 2339 186
spec 110 193 2265
spec 19554 2340 19555
subst 2344 2340 467 2342 2360
subst 2339 467 2340 19557 2362
mp 19553 19556 19558
mp 19543 19552 19559
mp 19501 19539 19560
mp 19488 19497 19561
intro 19562
gen 19563
gen 19564
mp 504 19483 19565
intro 19566
= 8464 583
imp 19568 89
all 19569
imp 19570 89
* 112 64
= 19572 69
spec 19569 64 2265
* 127 4740
= 19575 1
* 489 5
* 15681 17
= 19578 8728
refl 19577
law 19580
subst 19579 489 17 2265 19581
= 1 19578
spec 8449 1 8450
spec 15716 5 19584
subst 19583 19577 19572 19585 19581
subst 19576 19577 69 19582 19586
mp 19573 19574 19587
intro 19588
mp 19571 2265 19589
intro 19590
gen 19591
mp 492 2265 19592
intro 19593
dne 19594
intro 19595
gen 19596
gen 19597
gen 19598
mp 501 19567 19599
intro 19600
+ 16927 1
= 19602 69
imp 19603 89
all 19604
imp 19605 89
= 467 16927
imp 19607 89
all 19608
imp 19609 89
= 19602 5
imp 19611 89
all 19612
imp 19613 89
imp 19614 480
imp 19610 19615
spec 19242 16927 19243
spec 19616 59 19617
= 51 16927
= 51 1
imp 19620 480
spec 110 51 2265
spec 19621 16927 19622
= 1 16927
refl 16927
law 19625
subst 19624 16927 51 16942 19626
mp 19619 19623 19627
mp 19610 19618 19628
= 19602 148
imp 19630 89
all 19631
imp 19632 89
imp 480 19633
imp 723 19634
= 14445 15681
imp 19636 89
all 19637
imp 19638 89
imp 108 19639
imp 594 19640
all 19641
spec 14460 5 14461
spec 19642 51 19643
spec 19635 1 19644
mp 476 19645 2265
mp 480 19646 2265
mp 19606 19629 19647
intro 19648
intro 19649
gen 19650
gen 19651
mp 488 19601 19652
intro 19653
imp 97 471
spec 175 0 2265
spec 19655 1 19656
mp 97 19657 16429
gen 19658
mp 472 19654 19659
intro 19660
= 51 245
imp 19662 89
all 19663
imp 19664 89
imp 19665 89
imp 243 19666
imp 19667 89
= 51 265
imp 19669 89
all 19670
imp 19671 89
imp 19672 89
imp 263 19673
imp 19674 89
= 51 284
imp 19676 89
all 19677
imp 19678 89
imp 19679 89
imp 282 19680
imp 19681 89
imp 19675 19682
imp 451 19683
all 19684
all 19685
imp 19668 89
imp 19686 19687
imp 19688 89
imp 19689 89
imp 19668 19690
imp 19691 89
imp 19692 89
all 19693
imp 19694 89
spec 464 51 2265
s 16927
= 237 19697
imp 19698 89
all 19699
imp 19700 89
* 1 19697
+ 19702 51
= 51 19703
imp 19704 89
all 19705
imp 19706 89
imp 19707 89
imp 19701 19708
imp 19709 89
* 168 51
s 19711
= 7 19712
imp 19713 89
all 19714
imp 19715 89
* 1 19712
+ 19717 5
= 51 19718
imp 19719 89
all 19720
imp 19721 89
imp 19722 89
imp 19716 19723
imp 19724 89
* 276 51
s 19726
= 275 19727
imp 19728 89
all 19729
imp 19730 89
* 1 19727
+ 19732 273
= 51 19733
imp 19734 89
all 19735
imp 19736 89
imp 19737 89
imp 19731 19738
imp 19739 89
imp 19725 19740
imp 451 19741
all 19742
all 19743
imp 19710 89
imp 19744 19745
imp 19746 89
imp 19747 89
imp 19710 19748
imp 19749 89
spec 19693 51 2265
+ 236 0
= 19752 19697
spec 19699 0 2265
= 19752 1
+ 51 51
= 1 19697
= 19697 1
= 1 19756
= 19756 1
+ 51 0
s 19761
= 19762 193
refl 19762
law 19764
subst 19763 19761 51 4200 19765
addS 51 0
law 19767
subst 19760 19762 236 19766 19768
refl 19756
law 19770
subst 19759 19756 236 19769 19771
= 19697 193
refl 19697
law 19774
subst 19773 16927 51 16942 19775
subst 19758 236 19756 19772 19776
subst 19757 19697 19756 19777 19775
+ 19756 0
add0 19756
law 19780
= 19752 2346
refl 19752
law 19783
subst 19782 236 19756 19772 19784
subst 19755 19779 19756 19781 19785
subst 19755 19756 19697 19778 19786
mp 19753 19754 19787
intro 19788
mp 19701 2265 19789
* 0 19697
+ 19791 51
= 51 19792
spec 19705 0 2265
= 1 19792
= 19792 1
+ 0 51
spec 3 51 2265
= 19792 2340
= 19791 1
* 0 19756
spec 49 19756 2265
= 19791 48
refl 19791
law 19804
subst 19803 19697 19756 19777 19805
subst 19800 19801 0 19802 19806
refl 19792
law 19808
subst 19799 19791 0 19807 19809
subst 19796 19797 51 19798 19810
subst 19795 19792 51 19811 19809
mp 19793 19794 19812
intro 19813
mp 19707 19790 19814
intro 19815
mp 19710 2265 19816
mp 19744 2265 12933
mp 19710 19818 19816
intro 19819
mp 19747 19817 19820
intro 19821
mp 19750 19751 19822
intro 19823
mp 19695 19696 19824
intro 19825
mp 466 19661 19826
intro 19827
mp 186 2265 14229
intro 19829
dne 19830
intro 19831
gen 19832
gen 19833
mp 447 19828 19834
intro 19835
imp 4144 89
spec 209 5 16651
imp 523 515
spec 206 5 2265
spec 19839 1 19840
mp 200 19841 2265
mp 204 19838 19842
spec 19437 1 19438
subst 4144 1 5 2265 4197
mp 104 19844 19845
mp 108 2265 19846
intro 19847
mp 19837 19843 19848
intro 19849
gen 19850
gen 19851
mp 443 19836 19852
intro 19853
refl 0
law 19855
intro 19856
mp 232 2265 19857
spec 10672 1 10673
spec 16423 5 19859
mp 186 19860 2265
mp 204 19861 2265
mp 4364 12919 19862
intro 19863
dne 19864
intro 19865
mp 430 19858 19866
intro 19867
intro 19868
gen 19869
gen 19870
mp 436 19854 19871
intro 19872
imp 117 89
= 221 220
* 112 193
= 220 19876
imp 19877 2967
imp 1683 19878
= 19876 221
= 112 5
imp 19880 19881
imp 14385 19882
all 19883
spec 226 5 2265
spec 19884 17 19885
spec 19879 1 19886
imp 19269 598
spec 206 17 2265
spec 19888 5 19889
mp 19874 19890 2265
mp 609 19887 19891
* 112 6
= 1 19893
refl 220
law 19895
subst 19894 220 221 2265 19896
mp 19875 19892 19897
subst 3871 5 17 19898 4142
mp 37 2265 19899
intro 19900
= 19876 220
imp 19902 2965
imp 132 19903
* 127 193
= 19905 221
= 127 5
imp 19906 19907
imp 12676 19908
all 19909
spec 226 17 2265
spec 19910 5 19911
spec 19904 1 19912
mp 117 19913 2265
mp 222 19914 2265
mp 37 2265 19915
intro 19916
mp 19874 19901 19917
intro 19918
dne 19919
intro 19920
gen 19921
gen 19922
gen 19923
mp 230 19873 19924
intro 19925
= 18564 0
= 127 128
= 1 4463
refl 4406
law 19930
subst 19929 4406 112 15821 19931
subst 19928 0 1 18882 19932
subst 4731 113 17 2265 19933
intro 19934
= 19140 0
= 8717 0
imp 19937 191
spec 218 64 2265
spec 19938 1 19939
+ 4740 5
= 19941 1
= 1 19278
mulS 1 5
law 19944
refl 18564
law 19946
subst 19943 18564 19140 19945 19947
subst 19942 18564 0 2265 19948
mp 19936 19940 19949
mp 191 19935 19950
intro 19951
+ 19893 18564
+ 19893 0
= 19953 19954
+ 1 19278
= 19956 2346
= 19278 0
imp 19957 19958
+ 1 19283
= 19960 13
= 19283 5
imp 19961 19962
all 19963
spec 46 18564 2265
spec 19964 0 19965
spec 19959 19893 19966
* 127 168
+ 19968 19278
= 19969 1
* 113 6
* 7452 168
= 19972 1
* 17 6
* 112 168
= 19975 1
+ 19968 0
= 1 19977
add0 19893
law 19979
refl 19954
law 19981
subst 19978 19954 19893 19980 19982
= 1 19968
refl 19893
law 19985
subst 19984 19893 19974 2265 19986
subst 19976 19893 19954 19983 19987
* 1 168
= 19972 19989
refl 19971
law 19991
subst 19990 113 17 2265 19992
subst 19973 19974 19954 19988 19993
+ 7951 112
+ 64 19995
+ 1 19996
= 1 19972
* 12686 7015
+ 5 127
* 20000 17346
= 20001 1
+ 1 64
+ 20003 19995
+ 17598 1
+ 5 8717
= 20005 20006
spec 22 64 14848
spec 20007 19995 20008
* 1 7015
* 112 7015
+ 20010 20011
* 5 17346
* 127 17346
+ 20013 20014
= 20015 1
+ 20003 20011
+ 17598 20014
= 20018 20005
= 20014 1
+ 112 7951
spec 15273 7951 15274
+ 15670 148
* 127 51
+ 20024 146
= 20025 1
+ 112 148
+ 127 146
= 20028 128
refl 20027
law 20030
subst 20029 148 7951 16191 20031
= 20025 17908
spec 53 112 2265
refl 20023
law 20035
subst 20033 15670 112 20034 20036
subst 20026 20027 20021 20032 20037
* 127 467
+ 20024 8464
= 20039 20040
spec 17676 51 17677
spec 20041 5 20042
subst 20020 20023 20021 20038 20043
subst 20020 20021 19995 20022 20044
refl 20017
law 20046
subst 20019 20011 19995 20045 20047
+ 1 20014
= 20015 20049
= 20013 1
+ 52 64
+ 4594 4740
+ 1 4740
= 20053 20054
refl 20052
law 20056
subst 20055 52 1 2947 20057
spec 14961 5 14962
subst 20051 20052 20003 20058 20059
refl 20012
law 20061
subst 20050 20010 20003 20060 20062
subst 20016 20017 20004 20048 20063
* 20000 1
+ 59 8464
= 20065 20066
spec 79 112 14972
spec 20067 7015 20068
subst 20002 20012 20004 20064 20069
subst 20002 20004 19997 20009 20070
* 12686 6
* 20000 168
= 20073 20065
refl 20072
law 20075
subst 20074 6 7015 17377 20076
spec 15273 1 15274
subst 19990 113 12686 20078 19992
subst 19973 20072 19999 20077 20079
subst 19973 19999 19997 20071 20080
subst 19998 19971 19997 20081 19992
+ 19995 20003
+ 7997 127
+ 20084 17598
= 20085 1
+ 64 112
+ 1 20087
+ 7951 20088
+ 4740 127
+ 5 20090
+ 7997 20091
= 20092 1
+ 7951 20087
+ 1 20094
+ 7997 20090
+ 5 20096
= 20097 8
+ 7997 8717
+ 4740 16805
= 20099 20100
spec 17800 64 17801
spec 20101 112 20102
refl 20095
law 20104
subst 20098 20094 19996 20103 20105
spec 17800 1 17801
spec 16807 20087 20107
subst 20093 20095 19997 20106 20108
+ 112 20003
+ 7951 20110
+ 127 17598
+ 7997 20112
= 20113 16805
= 20112 1
+ 112 64
+ 1 20116
+ 127 4740
+ 5 20118
= 20119 8
spec 15273 64 15274
refl 20117
law 20122
subst 20120 20116 20087 20121 20123
spec 15294 64 15295
subst 20115 20117 20088 20124 20125
refl 20111
law 20127
subst 20114 20110 20088 20126 20128
+ 20084 1
+ 7997 128
= 20130 20131
+ 7953 5
+ 20133 1
= 20134 17796
all 20135
spec 23 7951 2265
spec 20136 112 20137
spec 20132 20003 20138
subst 20086 20111 20089 20129 20139
subst 20086 20089 19997 20109 20140
+ 19995 18564
+ 20084 19278
= 20143 20130
= 19278 1
= 19278 59
subst 20146 6 7015 17377 19947
subst 20145 20010 20003 20060 20147
refl 20142
law 20149
subst 20144 18564 20003 20148 20150
= 19969 19956
= 19968 1
= 19968 8464
subst 20154 6 7015 17377 19986
subst 20153 20011 19995 20045 20155
refl 19953
law 20157
subst 20152 19893 19995 20156 20158
subst 19970 20142 20083 20151 20159
subst 19970 20083 19997 20141 20160
subst 19970 19997 19971 20082 20161
subst 19970 19971 19954 19994 20162
mp 19955 19967 20163
mp 19927 19952 20164
mp 2965 2265 20165
intro 20166
gen 20167
mp 116 2265 20168
intro 20169
dne 20170
intro 20171
intro 20172
gen 20173
gen 20174
gen 20175
mp 227 19926 20176
intro 20177
+ 5 193
= 20179 0
imp 20180 2109
imp 217 20181
all 20182
= 2346 0
imp 20184 231
ind 217
mp 20185 20186 19857
= 9 0
nz 8
law 20189
s 18
= 20191 1
+ 17 6
= 1 20193
addS 5 1
law 20195
refl 20179
law 20197
subst 20194 20179 9 20196 20198
subst 20192 20179 0 2265 20199
mp 20188 20190 20200
intro 20201
dne 20202
intro 20203
intro 20204
gen 20205
mp 20183 20187 20206
gen 20207
mp 219 20178 20208
intro 20209
spec 11844 1 11845
mp 108 20211 2265
mp 187 20212 2265
mp 186 19860 20213
mp 204 20214 2265
mp 4364 12919 20215
intro 20216
dne 20217
intro 20218
intro 20219
gen 20220
gen 20221
mp 215 20210 20222
intro 20223
mp 192 18879 2265
spec 1676 1 2265
= 3090 1
= 1 133
refl 135
law 20229
subst 20228 135 17 2265 20230
subst 2993 17 135 20231 2995
= 3090 128
+ 51 12686
+ 112 193
+ 127 6
= 1 20236
= 20236 1
+ 112 467
+ 127 7015
= 20240 1
+ 51 113
+ 51 7452
= 20243 467
refl 20242
law 20245
subst 20244 113 12686 20078 20246
+ 127 467
+ 51 128
= 20248 20249
spec 15285 51 15286
spec 20250 1 20251
subst 20241 20242 20234 20247 20252
= 20236 128
refl 20235
law 20255
subst 20254 193 467 2362 20256
subst 20238 20239 20234 20253 20257
subst 20237 20235 20234 20258 20256
+ 2043 1
+ 2417 5
= 20261 1
+ 2417 1
= 20263 20249
spec 7019 112 7020
spec 20264 1 20265
subst 20262 20242 20234 20247 20266
= 3090 13
refl 374
law 20269
subst 20268 373 2043 15831 20270
subst 20227 20260 20234 20267 20271
subst 20227 20234 20235 20259 20272
subst 20233 193 5 18118 20273
subst 20227 135 17 20232 20274
mp 1641 20226 20275
intro 20276
mp 1678 2265 20277
intro 20278
gen 20279
mp 196 20225 20280
intro 20281
dne 20282
mp 1644 2265 20283
intro 20284
= 112 113
= 1 4406
refl 4398
law 20288
subst 20287 4398 17 17746 20289
subst 20286 0 1 18882 20290
subst 2969 25 5 2265 20291
mp 37 2265 20292
intro 20293
dne 20294
mp 1644 2265 20295
intro 20296
mp 192 20285 20297
intro 20298
dne 20299
mp 1644 2265 20300
intro 20301
gen 20302
mp 107 2265 20303
intro 20304
dne 20305
intro 20306
intro 20307
gen 20308
gen 20309
mp 211 20224 20310
intro 20311
= 8 168
imp 20313 89
all 20314
imp 20315 89
imp 444 20316
all 20317
imp 206 20318
all 20319
imp 97 89
imp 20321 2241
all 20322
ind 206
mp 97 2265 16429
intro 20325
dne 20326
intro 20327
gen 20328
mp 20323 20324 20329
= 25 373
imp 20331 89
all 20332
imp 20333 89
spec 175 1 2265
spec 174 17 20335
spec 19888 1 2265
= 336 6
imp 20338 89
all 20339
imp 20340 89
imp 857 20341
spec 175 17 2265
spec 20342 1 20343
mp 121 20344 2265
subst 2974 193 5 18118 20345
mp 1644 2265 20346
intro 20347
mp 523 20337 20348
mp 515 20336 20349
subst 19265 193 5 18118 20350
mp 20334 2265 20351
intro 20352
gen 20353
mp 196 20225 20354
intro 20355
dne 20356
mp 20316 2265 20357
intro 20358
spec 97 6 2265
subst 19199 0 1 18882 20360
mp 20316 2265 20361
intro 20362
mp 192 20359 20363
intro 20364
dne 20365
intro 20366
gen 20367
intro 20368
gen 20369
mp 20320 20330 20370
mp 207 20312 20371
intro 20372
imp 2109 89
= 6 193
imp 20375 89
all 20376
imp 20377 89
imp 20374 20378
imp 198 20379
all 20380
imp 231 89
= 0 193
imp 20383 89
all 20384
imp 20385 89
imp 20382 20386
ind 198
mp 231 2265 19856
intro 20389
dne 20390
intro 20391
mp 20387 20388 20392
= 193 193
spec 20376 1 2265
mp 20394 20395 2364
intro 20396
intro 20397
intro 20398
gen 20399
mp 20381 20393 20400
mp 199 20373 20401
intro 20402
spec 110 1 2265
spec 109 5 20404
subst 3871 5 1 2265 4142
mp 4144 20405 20406
mp 204 19861 20407
mp 4364 12919 20408
intro 20409
intro 20410
gen 20411
gen 20412
mp 190 20403 20413
intro 20414
nz 1
law 20416
= 20179 2348
+ 1 6
= 20419 2346
= 6 0
imp 20420 20421
+ 1 168
= 20423 13
= 168 5
imp 20424 20425
all 20426
spec 46 193 2265
spec 20427 0 20428
spec 20422 5 20429
= 20193 1
= 1 4398
refl 2348
law 20433
subst 20432 2348 5 4589 20434
subst 17345 5 2348 20435 2265
+ 17 7015
= 20437 1
+ 17 467
= 20439 17355
spec 15128 51 15129
spec 20440 1 20441
subst 20438 7017 17342 17353 20442
= 20193 25
subst 20444 193 467 2362 20198
subst 20431 16285 17342 20443 20445
subst 20431 17342 7 17382 20446
subst 20431 7 2348 20436 20447
mp 20418 20430 20448
mp 2109 20417 20449
mp 89 2265 20450
intro 20451
gen 20452
mp 179 2265 20453
intro 20454
dne 20455
intro 20456
gen 20457
mp 182 20415 20458
intro 20459
spec 19545 1 2265
+ 373 5
= 20462 193
= 1 135
refl 25
law 20465
subst 20464 25 5 2265 20466
subst 3871 5 25 20467 4142
= 20462 1
+ 51 42
s 25
s 135
= 1 20472
= 20472 1
+ 42 51
+ 5 112
+ 20476 51
= 20477 1
+ 1 17346
spec 16286 17 16288
+ 1 17363
+ 5 15814
= 20482 8
refl 20481
law 20484
subst 20483 17363 17346 17741 20485
+ 20476 1
= 20487 15126
spec 22 17 14848
spec 20488 51 20489
subst 20478 20481 20479 20486 20490
subst 20478 20479 20470 20480 20491
s 42
= 1 20477
+ 42 0
s 20495
+ 20476 0
s 20497
= 20498 193
add0 42
law 20500
refl 20496
law 20502
subst 20499 20495 42 20501 20503
addS 42 0
law 20505
subst 20478 20496 20493 20504 20506
refl 20475
law 20508
subst 20494 20475 20493 20507 20509
= 20472 193
spec 12687 1 12688
refl 20471
law 20513
subst 20511 25 42 20512 20514
subst 20474 20493 20475 20510 20515
subst 20474 20475 20470 20492 20516
subst 20473 20471 20470 20517 20514
+ 2043 5
= 20519 1
+ 51 135
= 20521 467
refl 17355
law 20523
subst 20522 25 42 20512 20524
= 20260 20242
spec 7019 17 7020
spec 20526 1 20527
subst 20520 17355 20470 20525 20528
= 20462 13
refl 169
law 20531
subst 20530 168 17346 17756 20532
subst 20469 17354 20470 20529 20533
subst 20469 20470 20471 20518 20534
subst 20463 25 5 20468 20535
mp 170 20461 20536
intro 20537
mp 19547 2265 20538
intro 20539
gen 20540
mp 107 2265 20541
intro 20542
dne 20543
intro 20544
gen 20545
gen 20546
mp 176 20460 20547
intro 20548
spec 130 1 2265
+ 113 5
= 20551 18
= 7453 113
= 7452 112
imp 20553 20554
= 12382 8
= 12381 5
imp 20556 20557
all 20558
spec 40 113 2265
spec 20559 17 20560
spec 20555 5 20561
+ 7452 17
= 20563 1
+ 1 20476
+ 133 5
= 1 20566
= 20566 1
+ 17 127
+ 20569 5
= 20570 1
+ 5 12686
spec 32 112 15144
+ 17 7452
= 20574 25
refl 15126
law 20576
subst 20575 113 12686 20078 20577
+ 20569 1
+ 17 128
= 20579 20580
spec 14807 112 14808
spec 20581 1 20582
subst 20571 15126 20572 20578 20583
subst 20571 20572 20565 20573 20584
= 20566 13
spec 15273 5 15274
refl 159
law 20588
subst 20586 135 20476 20587 20589
subst 20568 20487 20565 20585 20590
subst 20567 159 20565 20591 20589
+ 12686 5
+ 20000 17
= 20594 1
+ 1 135
+ 5 133
= 20597 8
refl 20596
law 20599
subst 20598 135 20476 20587 20600
+ 20000 1
= 20602 15293
spec 22 112 14848
spec 20603 5 20604
subst 20595 20596 20565 20601 20605
= 20563 42
refl 20551
law 20608
subst 20607 113 12686 20078 20609
subst 20564 20593 20565 20606 20610
subst 20564 20565 159 20592 20611
subst 20564 159 18 2265 20612
mp 20552 20562 20613
mp 114 20550 20614
intro 20615
mp 132 2265 20616
intro 20617
gen 20618
mp 162 2265 20619
intro 20620
dne 20621
intro 20622
gen 20623
gen 20624
gen 20625
mp 167 20549 20626
intro 20627
+ 8453 1
= 20629 146
imp 20630 89
all 20631
imp 20632 89
+ 8455 1
= 20634 8453
imp 20635 89
all 20636
imp 20637 89
+ 7951 8464
+ 8453 20639
= 20640 146
spec 20636 20639 2265
+ 7997 64
+ 8455 20643
= 20644 4774
= 1 14705
refl 705
law 20647
subst 20646 705 127 2265 20648
subst 9988 127 705 20649 10127
* 14705 5
+ 7997 20651
+ 8455 20652
* 14705 1
= 20653 20654
= 1 7452
refl 113
law 20657
subst 20656 113 17 2265 20658
subst 2993 17 113 20659 2995
= 20653 1
+ 7951 7953
+ 8493 20662
+ 64 20663
* 705 113
* 14705 7452
= 1 20666
= 20666 1
+ 5 234
* 20669 12686
+ 17 375
* 20671 20000
= 20672 1
+ 64 7951
+ 8493 7953
+ 20674 20675
+ 4740 7997
+ 5823 7970
+ 20677 20678
= 20679 1
+ 7951 20675
+ 64 20681
+ 7997 20678
+ 4740 20683
= 20684 8717
+ 7997 14779
+ 5823 16805
= 20686 20687
spec 17800 8493 17801
spec 20688 7953 20689
refl 20682
law 20691
subst 20685 20681 20663 20690 20692
+ 20677 1
= 20694 20100
spec 9629 7951 9630
spec 20695 20675 20696
subst 20680 20682 20664 20693 20697
* 5 12686
* 234 12686
+ 20699 20700
* 17 20000
* 375 20000
+ 20702 20703
= 20704 1
+ 20674 20700
+ 20677 20703
= 20707 20694
= 20703 1
+ 8501 8453
+ 5831 8455
= 20711 1
+ 8493 8453
+ 5823 8455
= 20714 14779
refl 20713
law 20716
subst 20715 8453 7953 8458 20717
+ 1 8455
= 20711 20719
refl 20710
law 20721
subst 20720 8501 8493 8506 20722
subst 20712 20713 20675 20718 20723
* 375 8
+ 5831 4723
= 20725 20726
spec 8581 1 8582
spec 20727 112 20728
subst 20709 20710 20675 20724 20729
refl 20706
law 20731
subst 20708 20700 20675 20730 20732
+ 1 20703
= 20704 20734
= 20702 1
+ 59 7951
+ 69 7997
= 20738 17620
refl 20737
law 20740
subst 20739 59 64 8731 20741
spec 72 112 9151
subst 20736 20737 20674 20742 20743
refl 20701
law 20745
subst 20735 20699 20674 20744 20746
subst 20705 20706 20676 20733 20747
* 20671 1
+ 70 4723
= 20749 20750
spec 8765 234 8766
spec 20751 12686 20752
subst 20673 20701 20676 20748 20753
subst 20673 20676 20664 20698 20754
* 20669 113
* 20671 7452
= 20757 20749
refl 20756
law 20759
subst 20758 113 12686 20078 20760
* 1 7452
= 20666 20762
spec 7120 5 7121
refl 20665
law 20765
subst 20763 705 20669 20764 20766
subst 20668 20756 20670 20761 20767
subst 20668 20670 20664 20755 20768
subst 20667 20665 20664 20769 20766
+ 8493 7951
+ 64 20771
+ 7953 20772
+ 5823 7997
+ 4740 20774
+ 7970 20775
= 20776 1
+ 7953 20771
+ 64 20778
+ 7970 20774
+ 4740 20780
= 20781 8717
= 20780 1
+ 7953 7951
+ 8493 20784
+ 7970 7997
+ 5823 20786
= 20787 14779
+ 7970 1
+ 1 7970
= 20789 20790
spec 15 7953 2265
spec 20791 7951 20792
refl 20785
law 20794
subst 20788 20784 20662 20793 20795
+ 7970 14779
+ 5823 20789
= 20797 20798
+ 7991 8
+ 7991 1
+ 5 20801
= 20800 20802
all 20803
spec 34 7953 2265
spec 20804 8493 20805
spec 20799 7951 20806
subst 20783 20785 20663 20796 20807
refl 20779
law 20809
subst 20782 20778 20663 20808 20810
+ 7970 8717
+ 4740 20789
= 20812 20813
spec 20804 64 20805
spec 20814 20771 20815
subst 20777 20779 20664 20811 20816
* 705 1
+ 7951 20818
+ 7953 20819
+ 7970 20652
= 20821 20789
= 20652 1
+ 64 8493
+ 7951 20824
+ 4740 5823
+ 7997 20826
= 20827 1
+ 7951 8493
+ 64 20829
+ 7997 5823
+ 4740 20831
= 20832 8717
spec 17621 8493 17622
refl 20830
law 20835
subst 20833 20829 20771 20834 20836
spec 20101 8493 20102
subst 20828 20830 20772 20837 20838
= 20652 16805
= 20651 1
* 20669 1
* 20671 5
= 20843 1
+ 59 8501
+ 69 5831
= 20846 1
+ 64 8501
+ 4740 5831
= 20849 8717
refl 20848
law 20851
subst 20850 8501 8493 8506 20852
= 20846 9165
refl 20845
law 20855
subst 20854 59 64 8731 20856
subst 20847 20848 20824 20853 20857
spec 20751 1 20752
subst 20844 20845 20824 20858 20859
= 20651 64
refl 20818
law 20862
subst 20861 705 20669 20764 20863
subst 20841 20842 20824 20860 20864
refl 20819
law 20866
subst 20840 20818 20824 20865 20867
subst 20823 20825 20772 20839 20868
refl 20820
law 20870
subst 20822 20819 20772 20869 20871
+ 1 20652
= 20653 20873
+ 8453 20819
refl 20875
law 20876
subst 20874 8453 7953 8458 20877
subst 20661 20820 20773 20872 20878
subst 20661 20773 20664 20817 20879
subst 20661 20664 20665 20770 20880
subst 20655 113 17 20660 20881
subst 20645 705 127 20650 20882
mp 20641 20642 20883
intro 20884
mp 20638 2265 20885
intro 20886
gen 20887
mp 116 2265 20888
intro 20889
dne 20890
mp 20633 2265 20891
intro 20892
gen 20893
mp 131 2265 20894
intro 20895
dne 20896
intro 20897
intro 20898
gen 20899
gen 20900
gen 20901
gen 20902
mp 158 20628 20903
intro 20904
+ 1037 1
= 20906 133
imp 20907 89
all 20908
imp 20909 89
+ 11159 1
= 20911 1037
imp 20912 89
all 20913
imp 20914 89
+ 1037 8
= 20916 133
spec 20913 8 2265
+ 11159 18
= 20919 12686
+ 14705 1
= 20919 20921
= 20919 1
+ 112 234
+ 5 20924
+ 1 20925
+ 705 113
+ 14705 7452
= 1 20928
= 20928 1
+ 20669 12686
+ 20671 20000
= 20932 1
+ 1 20924
+ 5 20934
spec 32 20924 15144
+ 234 12686
+ 5 20937
+ 375 20000
+ 17 20939
= 20940 25
= 20939 1
+ 1 1037
+ 5 11159
= 20944 8
spec 7120 112 7121
refl 20943
law 20947
subst 20945 1037 20924 20946 20948
+ 375 8
+ 5 1108
= 20950 20951
spec 6981 1 6982
spec 20952 112 20953
subst 20942 20943 20934 20949 20954
refl 20938
law 20956
subst 20941 20937 20934 20955 20957
+ 20671 1
+ 17 1108
= 20959 20960
spec 14807 234 14808
spec 20961 12686 20962
subst 20933 20938 20935 20958 20963
subst 20933 20935 20926 20936 20964
+ 20669 113
+ 20671 7452
= 20967 20959
refl 20966
law 20969
subst 20968 113 12686 20078 20970
+ 1 7452
= 20928 20972
refl 20927
law 20974
subst 20973 705 20669 20764 20975
subst 20930 20966 20931 20971 20976
subst 20930 20931 20926 20965 20977
subst 20929 20927 20926 20978 20975
+ 20924 13
+ 127 375
+ 20981 14857
= 20982 1
+ 1 20669
+ 112 20984
+ 5 20671
+ 127 20986
= 20987 1
+ 112 20669
+ 1 20989
+ 127 20671
+ 5 20991
= 20992 8
+ 127 25
= 20994 20580
spec 15285 5 15286
spec 20995 234 20996
refl 20990
law 20998
subst 20993 20989 20925 20997 20999
spec 15294 20669 15295
subst 20988 20990 20926 21000 21001
+ 234 13
+ 112 21003
+ 375 14857
+ 127 21005
= 21006 128
= 21005 1
+ 1 705
+ 5 14705
= 21010 8
refl 21009
law 21012
subst 21011 705 20669 20764 21013
spec 20952 5 20953
subst 21008 21009 20984 21014 21015
refl 21004
law 21017
subst 21007 21003 20984 21016 21018
+ 20981 1
+ 127 1108
= 21020 21021
+ 705 1
= 21023 15282
all 21024
spec 23 112 2265
spec 21025 234 21026
spec 21022 13 21027
subst 20983 21004 20985 21019 21028
subst 20983 20985 20926 21002 21029
+ 20924 8
+ 20981 18
= 21032 21020
refl 21031
law 21034
subst 21033 8 13 15086 21035
+ 1 18
= 20919 21037
refl 20916
law 21039
subst 21038 1037 20924 20946 21040
subst 20923 21031 20980 21036 21041
subst 20923 20980 20926 21030 21042
subst 20923 20926 20927 20979 21043
subst 20922 113 17 20660 21044
subst 20920 705 127 20650 21045
mp 20917 20918 21046
intro 21047
mp 20915 2265 21048
intro 21049
gen 21050
mp 116 2265 21051
intro 21052
dne 21053
mp 20910 2265 21054
intro 21055
gen 21056
mp 131 2265 21057
intro 21058
dne 21059
intro 21060
intro 21061
gen 21062
gen 21063
gen 21064
gen 21065
mp 145 20905 21066
intro 21067
= 7454 17
spec 19460 8 2265
+ 234 18
= 21071 1
= 21071 13
= 1 12381
subst 21074 7452 112 2265 12510
subst 4188 112 7452 21075 4190
+ 1 20000
+ 12381 5
= 1 21078
= 21078 1
+ 12683 5
= 21081 1
+ 5 10103
spec 32 127 15144
+ 17 705
= 21085 25
spec 9609 1 9610
refl 15293
law 21088
subst 21086 128 10103 21087 21089
+ 12683 1
+ 17 3098
= 21091 21092
spec 14807 127 14808
spec 21093 1 21094
subst 21082 15293 21083 21090 21095
subst 21082 21083 21077 21084 21096
= 21078 13
spec 9609 5 9610
refl 7453
law 21100
subst 21098 7452 20000 21099 21101
subst 21080 20602 21077 21097 21102
subst 21079 7453 21077 21103 21101
+ 127 13
+ 234 14857
= 21106 1
+ 5 12381
= 21108 8
refl 20972
law 21110
subst 21109 7452 20000 21099 21111
all 20952
spec 34 127 2265
spec 21113 1 21114
spec 15284 5 21115
subst 21107 20972 21077 21112 21116
= 21071 3098
refl 7454
law 21119
subst 21118 8 13 15086 21120
subst 21072 21105 21077 21117 21121
subst 21072 21077 7453 21104 21122
subst 21073 7452 112 21076 21123
subst 21072 113 17 20660 21124
mp 21069 21070 21125
intro 21126
mp 19462 2265 21127
intro 21128
gen 21129
mp 116 2265 21130
intro 21131
dne 21132
mp 14385 2265 21133
intro 21134
gen 21135
mp 116 2265 21136
intro 21137
dne 21138
intro 21139
intro 21140
gen 21141
gen 21142
gen 21143
mp 126 21068 21144
intro 21145
= 2348 1
spec 106 0 2265
= 4398 1
subst 21149 5 1 2265 4589
mp 21147 21148 21150
intro 21151
intro 21152
gen 21153
gen 21154
mp 111 21146 21155
intro 21156
= 2340 193
spec 100 51 2265
subst 2345 467 193 2365 2342
mp 21158 21159 21160
intro 21161
gen 21162
mp 103 21157 21163
intro 21164
spec 95 1 2265
spec 3 1 2265
mp 3 21166 21167
intro 21168
gen 21169
mp 98 21165 21170
intro 21171
= 2346 1
spec 90 0 2265
mp 21173 21174 2352
intro 21175
gen 21176
mp 93 21172 21177
intro 21178
* 69 193
* 17 221
= 21180 21181
imp 84 21182
all 21183
* 1 0
* 5 21185
= 404 21186
ind 84
* 69 0
= 21189 1
* 5 0
* 17 0
= 21192 70
= 1 21191
mul0 1
law 21195
refl 21185
law 21197
subst 21194 21185 0 21196 21198
refl 21191
law 21200
subst 21193 0 21185 21199 21201
= 1 21192
mul0 5
law 21204
subst 21203 21191 0 21205 21201
subst 4651 21191 21186 21202 21206
mul0 59
law 21208
subst 21190 0 21186 21207 21209
mp 21187 21188 21210
* 583 6
= 21212 1
+ 82 69
* 583 5
+ 21215 583
= 21216 1
+ 83 69
+ 18041 583
= 21219 1
+ 59 5
* 17 21221
+ 69 17
* 112 21223
= 21224 489
= 1 19974
mulS 5 1
law 21227
refl 221
law 21229
subst 21226 221 21221 21228 21230
refl 21222
law 21232
subst 21225 21221 221 21231 21233
= 1 21224
+ 69 1
* 112 21236
+ 18041 489
= 21237 21238
spec 15684 59 15685
spec 21239 5 21240
subst 21235 21222 21218 21241 21233
subst 21220 21222 21181 21234 21242
= 21216 17151
refl 21214
law 21245
subst 21244 82 83 2265 21246
subst 21217 21218 21181 21243 21247
mulS 69 1
law 21249
subst 21213 21214 21181 21248 21250
intro 21251
gen 21252
mp 21184 21211 21253
gen 21254
gen 21255
mp 87 21179 21256
intro 21257
* 6066 5
= 21259 1
* 1 18
* 5 6066
= 21262 1
+ 8728 64
+ 7951 4740
= 21265 1
+ 70 64
+ 148 4740
+ 148 1
= 21268 21269
spec 66 1 2265
spec 65 5 21271
refl 21267
law 21273
subst 21270 64 59 21272 21274
= 21265 20054
spec 65 17 21271
refl 21264
law 21278
subst 21276 8728 70 21277 21279
subst 21266 21267 77 21275 21280
* 5 113
+ 7951 59
= 21282 21283
spec 73 17 14947
spec 21284 5 21285
subst 21263 21264 77 21281 21286
* 6066 1
* 1 6066
= 21288 21289
spec 66 18 2265
spec 21290 1 21291
subst 21260 21261 77 21287 21292
gen 21293
gen 21294
gen 21295
mp 81 21258 21296
intro 21297
* 17 20179
+ 69 220
= 21299 21300
imp 72 21301
all 21302
* 5 2346
+ 59 21191
= 21304 21305
ind 72
* 17 2348
= 21308 1
= 69 1
+ 59 0
+ 69 0
= 21312 21236
refl 21311
law 21314
subst 21313 0 21191 21206 21315
= 1 21312
add0 59
law 21318
subst 21317 21311 59 21319 21315
subst 21310 21311 21305 21316 21320
= 21308 70
refl 21304
law 21323
subst 21322 2346 1 2352 21324
subst 21309 59 21305 21321 21325
mp 21306 21307 21326
* 112 20193
= 21328 1
* 17 9
* 112 20191
= 21331 1
+ 68 17
* 112 18
+ 21334 112
= 21335 1
+ 71 17
+ 583 148
+ 21338 112
= 21339 1
+ 70 17
+ 69 21341
+ 148 112
+ 583 21343
+ 583 1
= 21344 21345
mulS 17 1
law 21347
subst 19894 220 21341 21348 19896
refl 21342
law 21350
subst 21346 21341 220 21349 21351
+ 21338 1
+ 583 21269
= 21353 21354
+ 9803 5
+ 21356 1
+ 9803 8
= 21357 21358
all 21359
spec 23 69 2265
spec 21360 70 21361
spec 21355 17 21362
subst 21340 21342 21300 21352 21363
= 21335 12686
refl 21333
law 21366
subst 21365 68 71 2265 21367
subst 21336 21337 21300 21364 21368
mulS 17 8
law 21370
subst 21332 21333 21300 21369 21371
= 21328 489
refl 21299
law 21374
subst 21373 20179 9 20196 21375
subst 21329 21330 21300 21372 21376
intro 21377
gen 21378
mp 21303 21327 21379
gen 21380
gen 21381
mp 75 21298 21382
intro 21383
= 221 18902
imp 65 21385
all 21386
= 21185 48
ind 65
= 21191 1
* 0 5
= 1 21391
spec 49 1 2265
refl 48
law 21394
subst 21392 48 0 21393 21395
subst 21390 0 48 21396 21196
mp 21388 21389 21397
= 19974 1
= 21223 1
+ 64 5
= 1 11860
spec 62 1 2265
spec 61 5 21403
refl 18902
law 21405
subst 21402 18902 21401 21404 21406
= 21223 42
refl 21221
law 21409
subst 21408 59 64 2265 21410
subst 21400 21401 18902 21407 21411
subst 21399 21221 18902 21412 21228
intro 21413
gen 21414
mp 21387 21398 21415
gen 21416
mp 67 21384 21417
intro 21418
* 6 193
+ 221 193
= 21420 21421
imp 61 21422
all 21423
+ 21185 0
= 19025 21425
ind 61
= 19029 1
+ 21191 0
= 1 21429
add0 21185
law 21431
refl 21425
law 21433
subst 21430 21425 21185 21432 21434
subst 4651 21185 21425 21435 21199
subst 21428 0 21425 21436 19033
mp 21426 21427 21437
* 168 6
= 21439 1
+ 273 168
= 21441 1
+ 60 6
+ 69 5
+ 21444 168
= 21445 1
+ 60 5
s 21447
+ 21444 17
s 21449
= 21450 1
+ 21221 1
s 21452
+ 21223 5
s 21454
= 21455 1
+ 21221 193
+ 21223 6
= 21458 20419
refl 21457
law 21460
subst 21459 21221 221 21231 21461
= 1 21458
addS 21221 1
law 21464
subst 21463 21457 21453 21465 21461
subst 21456 21457 21421 21462 21466
= 21450 193
+ 21444 1
+ 21236 5
= 21469 21470
+ 675 1
+ 21345 5
= 21472 21473
all 21474
spec 29 59 2265
spec 21475 1 21476
spec 21471 5 21477
refl 21448
law 21479
subst 21468 21447 21452 21478 21480
subst 21451 21453 21421 21467 21481
addS 60 5
law 21483
subst 21446 21448 21421 21482 21484
= 21441 20423
subst 21486 58 60 2265 19153
subst 21442 21443 21421 21485 21487
mulS 6 1
law 21489
subst 21440 19151 21421 21488 21490
intro 21491
gen 21492
mp 21424 21438 21493
gen 21494
mp 63 21419 21495
intro 21496
* 51 193
= 21498 193
imp 56 21499
all 21500
* 51 0
= 21502 0
ind 56
mul0 51
law 21505
mp 21503 21504 21506
* 51 6
= 21508 1
+ 55 51
+ 238 51
= 21511 1
+ 55 0
s 21513
+ 238 0
s 21515
= 21516 1
s 55
= 239 193
refl 21518
law 21520
subst 21519 55 1 2265 21521
= 21516 193
add0 55
law 21524
refl 21514
law 21526
subst 21523 21513 55 21525 21527
subst 21517 21518 193 21522 21528
addS 55 0
law 21530
subst 21512 21514 193 21529 21531
mulS 51 1
law 21533
subst 21509 21510 193 21532 21534
intro 21535
gen 21536
mp 21501 21507 21537
mp 57 21497 21538
intro 21539
= 4594 1
+ 21185 1
+ 21191 5
= 21543 1
= 21543 13
refl 21542
law 21546
subst 21545 21185 0 21196 21547
subst 21544 2 1 21167 21548
mulS 1 0
law 21550
subst 21541 21542 1 21549 21551
gen 21552
mp 54 21540 21553
intro 21554
* 0 193
= 21556 0
imp 49 21557
all 21558
* 0 0
= 21560 0
ind 49
mul0 0
law 21563
mp 21561 21562 21564
* 0 6
= 21566 1
+ 48 0
+ 21391 0
= 21569 1
add0 48
law 21571
subst 21570 48 0 2265 21572
mulS 0 1
law 21574
subst 21567 21568 0 21573 21575
intro 21576
gen 21577
mp 21559 21565 21578
mp 50 21555 21579
intro 21580
= 113 25
imp 21582 2965
= 128 8
imp 21584 19907
all 21585
spec 40 17 2265
spec 21586 5 21587
spec 21583 1 21588
= 135 1
= 20476 1
spec 14 5 2341
subst 21591 13 8 21592 2265
subst 21590 42 8 21593 20512
mp 36 21589 21594
intro 21595
gen 21596
gen 21597
gen 21598
mp 47 21581 21599
intro 21600
+ 17 193
= 21602 20179
imp 21603 37
imp 38 21604
all 21605
= 2348 2346
imp 21607 104
ind 38
subst 21149 2346 1 2352 2265
subst 3984 2348 1 21610 20435
intro 21611
mp 21608 21609 21612
= 20471 9
inj 25 8
law 21615
+ 112 6
= 21617 1
subst 21618 20179 9 20196 2265
= 1 21617
addS 17 1
law 21621
refl 21602
law 21623
subst 21620 21602 20471 21622 21624
subst 20474 21602 9 21619 21625
mp 21614 21616 21626
mp 36 2265 21627
intro 21628
intro 21629
gen 21630
mp 21606 21613 21631
gen 21632
gen 21633
mp 41 21601 21634
intro 21635
+ 112 18
= 21637 1
+ 6066 5
= 21639 1
+ 14857 1
+ 17 112
+ 21642 1
= 21643 15545
spec 14807 17 14808
spec 21644 1 21645
= 21639 13
spec 12687 5 12688
refl 19
law 21649
subst 21647 18 14857 21648 21650
subst 21640 21641 31 21646 21651
= 1 21639
+ 6066 1
= 21654 15544
spec 7456 5 7457
spec 21655 1 21656
subst 21653 19 20 21657 21650
subst 21638 19 31 21652 21658
gen 21659
gen 21660
gen 21661
mp 35 21636 21662
intro 21663
+ 17 13
+ 135 17
= 1 21666
spec 7456 1 7457
spec 14806 5 21668
refl 26
law 21670
subst 21667 26 21665 21669 21671
= 21637 113
refl 20
law 21674
subst 21673 8 13 15086 21675
subst 21638 21665 26 21672 21676
subst 21640 20 26 21677 21657
gen 21678
gen 21679
gen 21680
mp 30 21664 21681
intro 21682
+ 18 193
+ 17 20179
= 21684 21685
imp 21 21686
all 21687
+ 8 0
+ 5 2346
= 21689 21690
ind 21
+ 18 0
= 21693 1
= 18 25
= 1 2348
refl 2346
law 21697
subst 21696 2346 1 2352 21698
subst 21695 1 2346 21699 4204
add0 8
law 21701
subst 21694 8 21690 21700 21702
mp 21691 21692 21703
+ 6066 6
= 21705 1
s 19
s 21639
= 21708 1
s 20
s 21637
= 21711 1
+ 17 9
+ 112 20191
= 21714 113
refl 21713
law 21716
subst 21715 9 20179 20199 21717
= 1 21714
addS 17 8
law 21720
subst 21719 21713 21710 21721 21717
subst 21712 21713 21685 21718 21722
= 21708 193
refl 21707
law 21725
subst 21724 19 20 2265 21726
subst 21709 21710 21685 21723 21727
addS 18 1
law 21729
subst 21706 21707 21685 21728 21730
intro 21731
gen 21732
mp 21688 21704 21733
gen 21734
gen 21735
mp 24 21683 21736
intro 21737
= 20179 17337
imp 14 21739
all 21740
= 2346 2
ind 14
= 1 2589
refl 2
law 21745
subst 21744 2 1 21167 21746
subst 21147 1 2 21747 2352
mp 21742 21743 21748
s 13
= 1 17340
spec 11 1 2265
spec 10 5 21752
subst 21751 17337 21750 21753 17388
= 20191 193
refl 9
law 21756
subst 21755 8 13 2265 21757
subst 20192 21750 17337 21754 21758
subst 20431 9 17337 21759 20196
intro 21760
gen 21761
mp 21741 21749 21762
gen 21763
mp 16 21738 21764
intro 21765
+ 6 193
s 20179
= 21767 21768
imp 10 21769
all 21770
+ 193 0
= 21772 2347
ind 10
+ 6 0
= 21775 1
subst 20375 1 2346 21699 2364
add0 193
law 21778
subst 21776 193 2347 21777 21779
mp 21773 21774 21780
+ 168 6
= 21782 1
s 7
s 17343
= 21785 1
s 9
s 20191
= 21788 193
refl 21787
law 21790
subst 21789 9 20179 20199 21791
= 21785 193
refl 21784
law 21794
subst 21793 7 9 2265 21795
subst 21786 21787 21768 21792 21796
addS 6 1
law 21798
subst 21783 21784 21768 21797 21799
intro 21800
gen 21801
mp 21771 21781 21802
gen 21803
mp 12 21766 21804
intro 21805
+ 0 193
= 21807 193
imp 3 21808
all 21809
+ 0 0
= 21811 0
ind 3
mp 21812 21813 4300
+ 0 6
= 21815 1
s 2
s 2589
= 21818 193
refl 21817
law 21820
subst 21819 2 1 2265 21821
addS 0 1
law 21823
subst 21816 21817 193 21822 21824
intro 21825
gen 21826
mp 21810 21814 21827
mp 4 21806 21828"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 6 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ 0)) → False)) → False) → (n0 = 0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, ((((((Nat.succ 0) + n1) = n0) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ 0)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n3 * n4) * n0) = n2) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ 0))) → (n0 = 0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((((Nat.succ 0) + n1) = n0) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ 0))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + n3)))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) ∧ (((n3 * n4) * n0) = n2)))))))))))) :=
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
