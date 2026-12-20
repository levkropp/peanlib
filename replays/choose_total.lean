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
imp 224 6
all 225
imp 226 6
all 227
all 228"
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
= 169 0
imp 437 89
all 438
imp 439 89
imp 440 292
all 441
all 442
imp 252 89
imp 443 444
imp 445 89
imp 446 89
imp 252 447
imp 448 89
imp 449 89
all 450
imp 451 89
imp 452 89
all 453
imp 454 89
+ 51 1
= 456 6
imp 457 89
all 458
imp 459 89
all 460
= 456 17
imp 462 89
all 463
imp 464 89
= 456 5
imp 466 89
all 467
imp 468 89
= 456 69
imp 470 89
all 471
imp 472 89
imp 469 473
imp 465 474
all 475
all 476
* 112 1
= 478 17
imp 479 89
all 480
imp 481 89
= 478 69
imp 483 89
all 484
imp 485 89
imp 482 486
all 487
all 488
all 489
imp 173 108
all 491
all 492
= 25 69
imp 494 89
all 495
imp 496 89
imp 469 497
all 498
all 499
= 8 112
imp 501 89
all 502
imp 503 89
= 59 17
imp 505 89
all 506
imp 507 89
imp 504 508
imp 469 509
all 510
imp 121 89
imp 511 512
imp 513 89
imp 514 89
imp 469 515
imp 516 89
imp 517 89
all 518
imp 519 89
all 520
all 521
= 7 373
imp 523 89
all 524
imp 525 89
* 373 1
+ 527 5
= 528 17
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
all 536
imp 537 89
all 538
all 539
* 259 1
+ 541 5
= 542 127
imp 543 89
all 544
imp 545 89
imp 546 89
imp 263 547
imp 548 89
imp 549 272
all 550
all 551
all 552
all 553
imp 272 89
all 555
imp 556 89
all 557
all 558
all 559
imp 469 197
all 561
* 5 5
* 5 563
s 564
= 58 565
imp 566 89
all 567
imp 568 89
imp 469 569
all 570
* 112 17
* 572 59
* 148 70
= 573 574
all 575
all 576
all 577
all 578
= 456 127
imp 580 89
all 581
imp 582 89
= 8 127
imp 584 89
all 585
imp 586 89
= 59 234
imp 588 89
all 589
imp 590 89
imp 587 591
imp 469 592
all 593
= 25 112
imp 595 89
all 596
imp 597 89
= 7 17
imp 599 89
all 600
imp 601 89
* 168 234
s 603
* 604 5
* 373 234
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
imp 469 640
all 641
= 7 112
imp 643 89
all 644
imp 645 89
* 6 127
s 647
* 648 1
* 373 127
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
imp 465 663
all 664
all 665
s 527
+ 572 5
* 667 668
+ 17 669
* 1 668
+ 671 17
* 672 373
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
= 234 685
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
+ 234 5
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
= 456 112
imp 713 89
all 714
imp 715 89
= 59 127
imp 717 89
all 718
imp 719 89
imp 504 720
imp 469 721
all 722
= 5 685
imp 724 89
all 725
imp 726 89
imp 727 89
imp 683 728
imp 729 89
= 169 234
imp 731 89
all 732
imp 733 89
* 168 375
s 735
= 7 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 5
= 337 742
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
imp 504 766
imp 723 767
imp 716 768
all 769
all 770
all 771
all 772
imp 272 587
all 774
all 775
all 776
all 777
imp 200 602
all 779
all 780
= 336 296
imp 782 89
all 783
imp 784 89
* 335 5
+ 786 112
= 787 234
* 335 1
+ 789 17
= 790 234
imp 791 204
imp 788 792
imp 785 793
all 794
all 795
all 796
all 797
all 798
all 799
= 169 373
imp 801 89
all 802
imp 803 89
+ 527 17
= 805 127
imp 806 89
all 807
imp 808 89
imp 809 89
imp 804 810
imp 811 89
= 528 127
imp 813 89
all 814
imp 815 89
imp 816 89
imp 526 817
imp 818 89
imp 819 104
imp 812 820
all 821
all 822
all 823
all 824
imp 272 549
all 826
all 827
all 828
all 829
= 7 651
imp 831 89
all 832
imp 833 89
+ 684 5
= 234 835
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
imp 511 876
imp 469 877
all 878
all 879
all 880
all 881
s 786
= 374 883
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
= 169 375
imp 897 89
all 898
imp 899 89
* 168 337
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 298 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 272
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
* 168 298
s 933
= 7 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 5
= 327 940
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
= 234 861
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
imp 900 292
all 973
all 974
imp 896 89
imp 975 976
imp 977 89
imp 978 89
imp 252 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
= 169 376
imp 988 89
all 989
imp 990 89
imp 991 292
all 992
all 993
* 335 112
s 995
+ 996 1
s 335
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
imp 252 1017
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
+ 234 112
= 1033 375
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 292
all 1040
all 1041
s 327
* 1043 5
s 1044
= 297 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 234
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
imp 252 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 336 301
imp 1071 89
all 1072
imp 1073 89
+ 306 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 295 1083
imp 1084 89
imp 1085 89
imp 252 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 338 1
= 1097 375
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 375 1
= 1104 337
imp 1105 89
all 1106
imp 1107 89
+ 327 112
= 1109 253
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 292
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 297 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 234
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
imp 252 1139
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
imp 1152 292
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 336 1159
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
imp 252 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 298
= 1185 17
imp 1186 89
imp 403 1187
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
imp 403 1215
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
= 297 340
imp 1235 89
all 1236
imp 1237 89
+ 345 234
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 334 1247
imp 1248 89
imp 1249 89
imp 252 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 336 239
imp 1259 89
all 1260
imp 1261 89
+ 244 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 443 1271
imp 1272 89
imp 1273 89
imp 252 1274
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
imp 403 1285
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
= 374 239
imp 1318 89
all 1319
imp 1320 89
+ 244 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 443 1330
imp 1331 89
imp 1332 89
imp 252 1333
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
= 374 1000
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
imp 252 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 337
imp 1369 89
all 1370
imp 1371 89
imp 1372 292
all 1373
all 1374
* 296 5
s 1376
= 374 1377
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
imp 252 1394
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
= 336 1377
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
imp 252 1429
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
imp 403 1096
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
+ 373 17
= 1455 127
= 297 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 234
imp 1463 89
all 1464
imp 1465 89
+ 337 112
= 1467 298
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 292
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 297 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 234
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
imp 252 1495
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
imp 1507 292
all 1508
all 1509
s 253
* 1511 5
s 1512
= 336 1513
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
imp 252 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 234
= 1539 17
imp 1540 89
imp 403 1541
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
= 297 335
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 336 234
imp 1574 89
all 1575
imp 1576 89
+ 338 112
= 1578 298
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 292
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 336 1589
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
imp 252 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 403 1615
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
s 296
+ 1643 1
= 1644 335
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 299
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 292
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 297 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 234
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
imp 252 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 234 127
* 59 1686
= 1687 17
imp 1688 89
imp 403 1689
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
imp 987 469
all 1725
all 1726
= 374 17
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
= 336 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 375 112
= 1771 337
= 297 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 234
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
imp 252 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 336 1045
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
imp 252 1812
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
= 233 127
imp 365 1288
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
= 336 373
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 374 127
imp 1908 89
all 1909
imp 1910 89
+ 376 112
= 1912 337
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 292
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 336 1923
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
imp 252 1940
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
= 1973 373
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 374 335
imp 1979 89
all 1980
imp 1981 89
= 1912 338
= 297 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 234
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
imp 252 1999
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
s 373
+ 2042 1
= 2043 17
imp 2044 89
all 2045
imp 2046 89
imp 2047 191
= 25 373
imp 2049 89
all 2050
imp 2051 89
= 1033 376
= 297 1923
imp 2054 89
all 2055
imp 2056 89
+ 1928 234
= 17 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
imp 2057 2063
imp 2064 89
imp 2065 89
imp 1920 2066
imp 2067 89
imp 2068 89
imp 252 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 1735
imp 2078 89
imp 2079 89
imp 2053 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2052 2094
imp 2095 89
imp 2048 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
all 2101
imp 2041 2102
all 2103
imp 465 191
= 25 0
imp 2106 89
all 2107
imp 2108 89
= 1033 0
= 297 239
imp 2111 89
all 2112
imp 2113 89
+ 244 234
= 17 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 2114 2120
imp 2121 89
imp 2122 89
imp 443 2123
imp 2124 89
imp 2125 89
imp 252 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 1735
imp 2135 89
imp 2136 89
imp 2110 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2109 2151
imp 2152 89
imp 2105 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
all 2158
ind 2041
hyp
imp 469 231
imp 216 89
all 2163
imp 2164 89
= 233 0
imp 2134 412
imp 2167 89
imp 2168 89
imp 2166 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2165 2183
imp 2184 89
imp 2162 2185
imp 2186 89
spec 2156 0 2161
imp 469 2187
spec 435 0 2161
spec 2189 1 2190
= 0 1
imp 2192 89
imp 2193 469
imp 97 2194
spec 210 0 2161
spec 2195 1 2196
spec 97 1 2161
mp 97 2197 2198
refl 0
law 2200
subst 191 0 1 2161 2201
mp 191 2161 2202
intro 2203
mp 2193 2199 2204
mp 469 2191 2205
mp 2187 2188 2206
intro 2207
mp 2158 2161 2208
intro 2209
imp 469 1231
imp 2134 1880
imp 2212 89
imp 2213 89
imp 2166 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2165 2228
imp 2229 89
imp 2211 2230
imp 2231 89
spec 2156 51 2161
= 1 5
refl 1
law 2235
subst 2234 1 0 2161 2236
spec 1312 0 2161
subst 2232 0 1 2237 2238
mp 2232 2233 2239
intro 2240
mp 2158 2161 2241
intro 2242
mp 192 2210 2243
intro 2244
dne 2245
gen 2246
mp 2159 2160 2247
spec 198 1 2161
mp 192 2249 2161
= 1973 112
imp 2251 89
all 2252
imp 2253 89
imp 2254 191
= 113 335
imp 2256 89
all 2257
imp 2258 89
= 1771 338
imp 2007 1848
imp 2261 89
imp 2262 89
imp 2260 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2259 2277
imp 2278 89
imp 2255 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
= 336 17
imp 2285 89
all 2286
imp 2287 89
imp 2288 191
= 25 127
imp 2290 89
all 2291
imp 2292 89
= 1033 337
imp 1796 1735
imp 2295 89
imp 2296 89
imp 2294 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2293 2311
imp 2312 89
imp 2289 2313
imp 2314 89
imp 2315 89
all 2316
= 297 17
imp 2318 89
all 2319
imp 2320 89
imp 2321 191
= 25 234
imp 2323 89
all 2324
imp 2325 89
= 1033 298
imp 1503 1735
imp 2328 89
imp 2329 89
imp 2327 2330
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
imp 2341 89
all 2342
imp 2343 89
imp 2326 2344
imp 2345 89
imp 2322 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
spec 2351 1 2161
= 1644 127
imp 2353 89
all 2354
imp 2355 89
imp 2356 191
= 128 296
imp 2358 89
all 2359
imp 2360 89
= 1467 299
imp 1538 1618
imp 2363 89
imp 2364 89
imp 1685 2365
imp 2366 89
imp 2367 89
imp 2362 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2361 2382
imp 2383 89
imp 2357 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
= 297 373
imp 2390 89
all 2391
imp 2392 89
imp 2393 191
= 374 234
imp 2395 89
all 2396
imp 2397 89
= 1912 298
imp 1503 1951
imp 2400 89
imp 2401 89
imp 2399 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2398 2416
imp 2417 89
imp 2394 2418
imp 2419 89
imp 2420 89
all 2421
+ 376 1
= 2423 17
imp 2424 89
all 2425
imp 2426 89
imp 2427 191
= 25 375
imp 2429 89
all 2430
imp 2431 89
= 1033 327
= 297 1159
imp 2434 89
all 2435
imp 2436 89
+ 1164 234
= 17 2438
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
imp 2437 2443
imp 2444 89
imp 2445 89
imp 1155 2446
imp 2447 89
imp 2448 89
imp 252 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 1735
imp 2458 89
imp 2459 89
imp 2433 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2432 2474
imp 2475 89
imp 2428 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
spec 2481 6 2161
s 376
+ 2483 1
= 2484 234
imp 2485 89
all 2486
imp 2487 89
imp 2488 191
+ 234 1
= 2490 376
imp 2491 89
all 2492
imp 2493 89
+ 298 112
= 2495 1043
s 1148
= 169 2497
imp 2498 89
all 2499
imp 2500 89
imp 2501 292
all 2502
all 2503
s 1157
* 2505 5
s 2506
= 297 2507
imp 2508 89
all 2509
imp 2510 89
* 1 2507
+ 2512 234
= 17 2513
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
imp 2511 2518
imp 2519 89
imp 2520 89
imp 2504 2521
imp 2522 89
imp 2523 89
imp 252 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
= 336 1478
imp 2533 89
all 2534
imp 2535 89
+ 1483 127
= 17 2537
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
imp 2536 2542
imp 2543 89
imp 2544 89
imp 1475 2545
imp 2546 89
imp 2547 89
imp 252 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 1618
imp 2557 89
imp 2558 89
imp 2532 2559
imp 2560 89
imp 2561 89
imp 2496 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2494 2576
imp 2577 89
imp 2489 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2356 216
imp 1538 1692
imp 2585 89
imp 2586 89
imp 1685 2587
imp 2588 89
imp 2589 89
imp 2362 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2361 2604
imp 2605 89
imp 2584 2606
imp 2607 89
spec 2581 8 2161
= 2484 5
imp 2610 89
all 2611
imp 2612 89
= 18 0
imp 2613 2614
= 8 376
imp 2616 89
all 2617
imp 2618 89
= 233 1043
+ 375 234
* 59 2621
= 2622 17
imp 2623 89
imp 403 2624
imp 2625 89
imp 2626 89
imp 365 2627
imp 2628 89
imp 2629 89
imp 2532 2630
imp 2631 89
imp 2632 89
imp 2620 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2619 2647
imp 2648 89
imp 2615 2649
imp 2650 89
= 1 127
refl 112
law 2653
subst 2652 112 168 2161 2654
= 297 112
imp 2656 89
all 2657
imp 2658 89
imp 2659 1461
= 113 234
imp 2661 89
all 2662
imp 2663 89
= 1771 298
imp 1503 1823
imp 2666 89
imp 2667 89
imp 2665 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2664 2682
imp 2683 89
imp 2660 2684
imp 2685 89
= 2423 127
imp 2687 89
all 2688
imp 2689 89
= 17 0
imp 2690 2691
= 128 375
imp 2693 89
all 2694
imp 2695 89
= 1467 327
* 59 375
= 2698 17
imp 2699 89
imp 403 2700
imp 2701 89
imp 2702 89
imp 1538 2703
imp 2704 89
imp 2705 89
imp 2457 2706
imp 2707 89
imp 2708 89
imp 2697 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2696 2723
imp 2724 89
imp 2692 2725
imp 2726 89
= 2423 335
imp 2728 89
all 2729
imp 2730 89
imp 2731 191
= 336 375
imp 2733 89
all 2734
imp 2735 89
= 1578 327
imp 2457 1621
imp 2738 89
imp 2739 89
imp 2737 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2736 2754
imp 2755 89
imp 2732 2756
imp 2757 89
= 2484 335
imp 2759 89
all 2760
imp 2761 89
imp 2762 2106
= 336 376
imp 2764 89
all 2765
imp 2766 89
= 1578 1043
+ 375 127
* 59 2769
= 2770 17
imp 2771 89
imp 403 2772
imp 2773 89
imp 2774 89
imp 1614 2775
imp 2776 89
imp 2777 89
imp 2532 2778
imp 2779 89
imp 2780 89
imp 2768 2781
imp 2782 89
imp 2783 89
all 2784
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
imp 2767 2795
imp 2796 89
imp 2763 2797
imp 2798 89
imp 2758 2799
imp 2727 2800
= 1097 234
imp 2802 89
all 2803
imp 2804 89
imp 2805 1461
= 2490 337
imp 2807 89
all 2808
imp 2809 89
= 2495 253
imp 2556 1544
imp 2812 89
imp 2813 89
imp 1147 2814
imp 2815 89
imp 2816 89
imp 2811 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2810 2831
imp 2832 89
imp 2806 2833
imp 2834 89
= 1097 296
imp 2836 89
all 2837
imp 2838 89
imp 2839 191
= 297 337
imp 2841 89
all 2842
imp 2843 89
+ 299 112
= 2845 253
= 336 1660
imp 2847 89
all 2848
imp 2849 89
+ 1665 127
= 17 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2850 2856
imp 2857 89
imp 2858 89
imp 1657 2859
imp 2860 89
imp 2861 89
imp 252 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 1618
imp 2871 89
imp 2872 89
imp 1147 2873
imp 2874 89
imp 2875 89
imp 2846 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2844 2890
imp 2891 89
imp 2840 2892
imp 2893 89
s 338
+ 2895 1
= 2896 296
imp 2897 89
all 2898
imp 2899 89
imp 2900 216
= 297 338
imp 2902 89
all 2903
imp 2904 89
= 2845 1511
s 1111
= 169 2907
imp 2908 89
all 2909
imp 2910 89
imp 2911 292
all 2912
all 2913
s 1120
* 2915 5
s 2916
= 297 2917
imp 2918 89
all 2919
imp 2920 89
* 1 2917
+ 2922 234
= 17 2923
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
imp 2921 2928
imp 2929 89
imp 2930 89
imp 2914 2931
imp 2932 89
imp 2933 89
imp 252 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2870 1692
imp 2943 89
imp 2944 89
imp 2942 2945
imp 2946 89
imp 2947 89
imp 2906 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2905 2962
imp 2963 89
imp 2901 2964
imp 2965 89
imp 2894 2966
imp 2835 2967
all 2968
+ 299 1
= 2970 112
imp 2971 89
all 2972
imp 2973 89
imp 2974 1461
= 113 298
imp 2976 89
all 2977
imp 2978 89
= 1771 1035
v n16
= 169 2981
imp 2982 89
all 2983
imp 2984 89
imp 2985 292
all 2986
all 2987
* 2497 5
s 2989
= 297 2990
imp 2991 89
all 2992
imp 2993 89
* 1 2990
+ 2995 234
= 17 2996
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
imp 2994 3001
imp 3002 89
imp 3003 89
imp 2988 3004
imp 3005 89
imp 3006 89
imp 252 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 3015 1823
imp 3016 89
imp 3017 89
imp 2980 3018
imp 3019 89
imp 3020 89
all 3021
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
imp 2979 3032
imp 3033 89
imp 2975 3034
imp 3035 89
= 2970 373
imp 3037 89
all 3038
imp 3039 89
imp 3040 191
= 374 298
imp 3042 89
all 3043
imp 3044 89
= 1912 1035
imp 3015 1951
imp 3047 89
imp 3048 89
imp 3046 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3045 3063
imp 3064 89
imp 3041 3065
imp 3066 89
s 299
+ 3068 1
= 3069 373
imp 3070 89
all 3071
imp 3072 89
imp 3073 216
= 374 299
imp 3075 89
all 3076
imp 3077 89
= 1912 1476
s 2981
= 169 3080
imp 3081 89
all 3082
imp 3083 89
imp 3084 292
all 3085
all 3086
s 2497
* 3088 5
s 3089
= 297 3090
imp 3091 89
all 3092
imp 3093 89
* 1 3090
+ 3095 234
= 17 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3094 3101
imp 3102 89
imp 3103 89
imp 3087 3104
imp 3105 89
imp 3106 89
imp 252 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 2010
imp 3116 89
imp 3117 89
imp 3079 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3078 3132
imp 3133 89
imp 3074 3134
imp 3135 89
imp 3067 3136
imp 3036 3137
all 3138
all 3139
spec 2036 127 2161
spec 3140 17 3141
spec 2969 5 3142
spec 2801 1 3143
mp 2686 3144 2161
mp 2420 3145 2161
subst 2651 168 112 2655 3146
mp 2608 2609 3147
intro 3148
mp 2583 2161 3149
intro 3150
gen 3151
mp 2422 2482 3152
intro 3153
dne 3154
mp 2389 2161 3155
intro 3156
gen 3157
mp 2317 2352 3158
intro 3159
dne 3160
mp 2284 2161 3161
intro 3162
gen 3163
mp 196 2250 3164
intro 3165
dne 3166
mp 2101 2161 3167
intro 3168
+ 276 1
= 3170 5
imp 3171 89
all 3172
imp 3173 89
imp 3174 1231
= 8 168
imp 3176 89
all 3177
imp 3178 89
= 233 296
= 169 1511
imp 3181 89
all 3182
imp 3183 89
imp 3184 292
all 3185
all 3186
* 3068 5
s 3188
= 297 3189
imp 3190 89
all 3191
imp 3192 89
* 1 3189
+ 3194 234
= 17 3195
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
imp 3193 3200
imp 3201 89
imp 3202 89
imp 3187 3203
imp 3204 89
imp 3205 89
imp 252 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 1880
imp 3215 89
imp 3216 89
imp 3180 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3179 3231
imp 3232 89
imp 3175 3233
imp 3234 89
spec 2099 51 2161
= 2043 5
imp 3237 89
all 3238
imp 3239 89
imp 3240 1231
= 8 373
imp 3242 89
all 3243
imp 3244 89
= 233 376
imp 2077 1880
imp 3247 89
imp 3248 89
imp 3246 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3245 3263
imp 3264 89
imp 3241 3265
imp 3266 89
spec 1312 6 2161
subst 3267 0 1 2237 3268
mp 3235 3236 3269
intro 3270
mp 2101 2161 3271
intro 3272
mp 192 3169 3273
intro 3274
dne 3275
gen 3276
intro 3277
gen 3278
mp 2104 2248 3279
intro 3280
imp 1765 89
= 112 17
imp 3283 89
= 17 112
imp 3285 89
= 112 1
imp 3287 89
= 336 5
imp 3289 89
all 3290
imp 3291 89
imp 3288 3292
imp 853 3293
spec 210 17 2161
spec 3294 112 3295
= 297 5
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
= 8 234
imp 3302 89
all 3303
imp 3304 89
imp 3301 3305
spec 1316 112 2161
spec 3306 17 3307
mp 3282 3308 2161
mp 1770 3296 3309
= 1 112
refl 17
law 3312
subst 3311 17 112 2161 3313
mp 3283 2161 3314
intro 3315
mp 3286 3310 3316
imp 1648 2614
imp 1614 2627
imp 3319 89
imp 3320 89
imp 1685 3321
imp 3322 89
imp 3323 89
imp 1650 3324
imp 3325 89
imp 3326 89
all 3327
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
imp 785 3338
imp 3339 89
imp 3318 3340
imp 3341 89
imp 1572 1461
imp 1614 1544
imp 3344 89
imp 3345 89
imp 1503 3346
imp 3347 89
imp 3348 89
imp 1579 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 1577 3363
imp 3364 89
imp 3343 3365
imp 3366 89
imp 1460 2691
imp 1503 2706
imp 3369 89
imp 3370 89
imp 1468 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 1466 3385
imp 3386 89
imp 3368 3387
imp 3388 89
+ 335 5
= 3390 234
= 2423 234
imp 3392 89
all 3393
imp 3394 89
= 112 0
imp 3395 3396
= 2490 375
imp 3398 89
all 3399
imp 3400 89
= 2495 327
* 59 337
= 3403 17
imp 3404 89
imp 403 3405
imp 3406 89
imp 3407 89
imp 2556 3408
imp 3409 89
imp 3410 89
imp 2457 3411
imp 3412 89
imp 3413 89
imp 3402 3414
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
imp 3425 89
all 3426
imp 3427 89
imp 3401 3428
imp 3429 89
imp 3397 3430
imp 3431 89
= 2423 296
imp 3433 89
all 3434
imp 3435 89
imp 3436 191
= 297 375
imp 3438 89
all 3439
imp 3440 89
= 2845 327
imp 2457 2873
imp 3443 89
imp 3444 89
imp 3442 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 3441 3459
imp 3460 89
imp 3437 3461
imp 3462 89
= 2484 296
imp 3464 89
all 3465
imp 3466 89
= 113 0
imp 3467 3468
= 297 376
imp 3470 89
all 3471
imp 3472 89
= 2845 1043
+ 337 127
* 59 3475
= 3476 17
imp 3477 89
imp 403 3478
imp 3479 89
imp 3480 89
imp 2870 3481
imp 3482 89
imp 3483 89
imp 2532 3484
imp 3485 89
imp 3486 89
imp 3474 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3473 3501
imp 3502 89
imp 3469 3503
imp 3504 89
imp 3463 3505
imp 3432 3506
imp 3391 3507
+ 296 17
= 3509 375
imp 1101 1461
imp 1184 1544
imp 3512 89
imp 3513 89
imp 1147 3514
imp 3515 89
imp 3516 89
imp 1110 3517
imp 3518 89
imp 3519 89
all 3520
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
imp 1108 3531
imp 3532 89
imp 3511 3533
imp 3534 89
= 1097 376
imp 3536 89
all 3537
imp 3538 89
imp 3539 191
= 2423 337
imp 3541 89
all 3542
imp 3543 89
+ 1043 112
= 3545 253
= 336 2507
imp 3547 89
all 3548
imp 3549 89
+ 2512 127
= 17 3551
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
imp 3550 3556
imp 3557 89
imp 3558 89
imp 2504 3559
imp 3560 89
imp 3561 89
imp 252 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 1618
imp 3571 89
imp 3572 89
imp 1147 3573
imp 3574 89
imp 3575 89
imp 3546 3576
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
imp 3544 3590
imp 3591 89
imp 3540 3592
imp 3593 89
= 2896 376
imp 3595 89
all 3596
imp 3597 89
imp 3598 216
= 2423 338
imp 3600 89
all 3601
imp 3602 89
= 3545 1511
imp 3570 1692
imp 3605 89
imp 3606 89
imp 2942 3607
imp 3608 89
imp 3609 89
imp 3604 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3603 3624
imp 3625 89
imp 3599 3626
imp 3627 89
imp 3594 3628
imp 3535 3629
imp 3510 3630
all 3631
+ 376 17
= 3633 337
= 2970 337
imp 3635 89
all 3636
imp 3637 89
imp 3638 1461
+ 337 1
= 3640 298
imp 3641 89
all 3642
imp 3643 89
+ 253 112
= 3645 1035
= 336 1122
imp 3647 89
all 3648
imp 3649 89
+ 1127 127
= 17 3651
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
imp 3650 3656
imp 3657 89
imp 3658 89
imp 1118 3659
imp 3660 89
imp 3661 89
imp 252 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 1544
imp 3671 89
imp 3672 89
imp 3015 3673
imp 3674 89
imp 3675 89
imp 3646 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3644 3690
imp 3691 89
imp 3639 3692
imp 3693 89
= 2970 338
imp 3695 89
all 3696
imp 3697 89
imp 3698 191
= 1097 298
imp 3700 89
all 3701
imp 3702 89
+ 1511 112
= 3704 1035
= 336 2917
imp 3706 89
all 3707
imp 3708 89
+ 2922 127
= 17 3710
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
imp 3709 3715
imp 3716 89
imp 3717 89
imp 2914 3718
imp 3719 89
imp 3720 89
imp 252 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3729 1618
imp 3730 89
imp 3731 89
imp 3015 3732
imp 3733 89
imp 3734 89
imp 3705 3735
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
imp 3746 89
all 3747
imp 3748 89
imp 3703 3749
imp 3750 89
imp 3699 3751
imp 3752 89
= 3069 338
imp 3754 89
all 3755
imp 3756 89
imp 3757 216
= 1097 299
imp 3759 89
all 3760
imp 3761 89
= 3704 1476
imp 3729 1692
imp 3764 89
imp 3765 89
imp 3115 3766
imp 3767 89
imp 3768 89
imp 3763 3769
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
imp 3780 89
all 3781
imp 3782 89
imp 3762 3783
imp 3784 89
imp 3758 3785
imp 3786 89
imp 3753 3787
imp 3694 3788
imp 3634 3789
all 3790
all 3791
= 1455 298
+ 1043 1
= 3794 127
imp 3795 89
all 3796
imp 3797 89
imp 3798 1461
= 128 327
imp 3800 89
all 3801
imp 3802 89
= 1467 1156
v n17
= 169 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 292
all 3810
all 3811
* 2907 5
s 3813
= 297 3814
imp 3815 89
all 3816
imp 3817 89
* 1 3814
+ 3819 234
= 17 3820
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
imp 3818 3825
imp 3826 89
imp 3827 89
imp 3812 3828
imp 3829 89
imp 3830 89
imp 252 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 1547
imp 3840 89
imp 3841 89
imp 3804 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3803 3856
imp 3857 89
imp 3799 3858
imp 3859 89
= 3794 335
imp 3861 89
all 3862
imp 3863 89
imp 3864 191
= 336 327
imp 3866 89
all 3867
imp 3868 89
= 1578 1156
imp 3839 1621
imp 3871 89
imp 3872 89
imp 3870 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3869 3887
imp 3888 89
imp 3865 3889
imp 3890 89
+ 1921 1
= 3892 335
imp 3893 89
all 3894
imp 3895 89
imp 3896 216
= 336 1043
imp 3898 89
all 3899
imp 3900 89
= 1578 1157
s 3805
= 169 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 292
all 3908
all 3909
s 2907
* 3911 5
s 3912
= 297 3913
imp 3914 89
all 3915
imp 3916 89
* 1 3913
+ 3918 234
= 17 3919
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 3917 3924
imp 3925 89
imp 3926 89
imp 3910 3927
imp 3928 89
imp 3929 89
imp 252 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3938 1695
imp 3939 89
imp 3940 89
imp 3902 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3901 3955
imp 3956 89
imp 3897 3957
imp 3958 89
imp 3891 3959
imp 3860 3960
imp 3793 3961
all 3962
all 3963
all 3964
spec 1723 127 2161
spec 3965 112 3966
spec 3792 1 3967
spec 3632 17 3968
spec 3508 5 3969
mp 1908 3970 2161
mp 3389 3971 2161
mp 3367 3972 2161
mp 3342 2161 3973
intro 3974
gen 3975
mp 1910 3317 3976
intro 3977
dne 3978
mp 2031 2161 3979
intro 3980
imp 1648 191
imp 1685 1621
imp 3983 89
imp 3984 89
imp 1650 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 785 3999
imp 4000 89
imp 3982 4001
imp 4002 89
= 1 18
= 13 51
= 1 17
= 374 112
imp 4007 89
all 4008
imp 4009 89
imp 4010 1231
= 113 112
imp 4012 89
all 4013
imp 4014 89
= 1771 375
imp 1820 1288
imp 4017 89
imp 4018 89
imp 1070 4019
imp 4020 89
imp 4021 89
imp 4016 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 4015 4036
imp 4037 89
imp 4011 4038
imp 4039 89
imp 4010 1461
imp 1070 1823
imp 4042 89
imp 4043 89
imp 4016 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4015 4058
imp 4059 89
imp 4041 4060
imp 4061 89
= 336 127
imp 4063 89
all 4064
imp 4065 89
imp 4066 2691
= 128 127
imp 4068 89
all 4069
imp 4070 89
= 1467 337
imp 1796 2706
imp 4073 89
imp 4074 89
imp 4072 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4071 4089
imp 4090 89
imp 4067 4091
imp 4092 89
imp 4066 191
imp 1796 2365
imp 4095 89
imp 4096 89
imp 4072 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4071 4111
imp 4112 89
imp 4094 4113
imp 4114 89
= 17 1
imp 4115 4116
imp 4093 4117
= 297 234
imp 4119 89
all 4120
imp 4121 89
imp 4122 1461
= 2490 234
imp 4124 89
all 4125
imp 4126 89
= 2495 298
imp 1503 2814
imp 4129 89
imp 4130 89
imp 4128 4131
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
imp 4127 4145
imp 4146 89
imp 4123 4147
imp 4148 89
imp 4122 191
imp 1503 2559
imp 4151 89
imp 4152 89
imp 4128 4153
imp 4154 89
imp 4155 89
all 4156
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
imp 4127 4167
imp 4168 89
imp 4150 4169
imp 4170 89
imp 4171 104
imp 4149 4172
all 4173
= 2423 112
imp 4175 89
all 4176
imp 4177 89
imp 4178 1461
= 113 375
imp 4180 89
all 4181
imp 4182 89
= 1771 327
imp 2457 1823
imp 4185 89
imp 4186 89
imp 4184 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4183 4201
imp 4202 89
imp 4179 4203
imp 4204 89
imp 4178 191
imp 2457 1848
imp 4207 89
imp 4208 89
imp 4184 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4183 4223
imp 4224 89
imp 4206 4225
imp 4226 89
imp 4227 104
imp 4205 4228
all 4229
all 4230
spec 1874 17 2161
spec 4231 17 4232
spec 4174 5 4233
spec 4118 51 4234
= 7 127
imp 4236 89
all 4237
imp 4238 89
imp 4239 2691
= 1467 127
imp 1258 2706
imp 4242 89
imp 4243 89
imp 4241 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 853 4258
imp 4259 89
imp 4240 4260
imp 4261 89
subst 4262 112 17 2161 2161
mp 4062 4235 4263
spec 1901 17 2161
mp 4040 4264 4265
refl 5
law 4267
subst 4006 5 51 4266 4268
= 456 51
imp 1642 191
imp 1572 4271
imp 2478 191
imp 2427 4273
all 4274
spec 1760 112 2161
spec 4275 168 4276
spec 4272 1 4277
= 7 335
imp 4279 89
all 4280
imp 4281 89
subst 2652 112 17 2161 2654
spec 92 168 2161
subst 4282 17 112 4283 4284
mp 1906 4278 4285
mp 1972 4286 2161
subst 2234 1 0 4287 2236
add0 51
law 4289
subst 4270 0 1 4288 4290
subst 4005 51 5 4269 4291
refl 8
law 4293
subst 4004 8 51 4292 4294
imp 4282 1231
= 1578 127
imp 1614 1288
imp 4298 89
imp 4299 89
imp 1258 4300
imp 4301 89
imp 4302 89
imp 4297 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 3292 4317
imp 4318 89
imp 4296 4319
imp 4320 89
= 373 193
refl 168
law 4323
subst 4322 17 112 4283 4324
spec 1901 168 2161
subst 4321 168 373 4325 4326
subst 4003 51 8 4295 4327
mp 2031 2161 4328
intro 4329
mp 3284 3981 4330
intro 4331
dne 4332
mp 2031 2161 4333
intro 4334
= 13 0
imp 1460 191
imp 1503 2365
imp 4338 89
imp 4339 89
imp 1468 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
imp 1466 4354
imp 4355 89
imp 4337 4356
imp 4357 89
imp 4358 191
imp 1460 4359
spec 4275 17 4276
spec 4360 5 4361
mp 1765 4362 2161
mp 1844 4363 2161
subst 4006 5 0 4364 4268
= 2 0
= 113 373
imp 4367 89
all 4368
imp 4369 89
imp 853 3300
imp 1460 4371
= 2423 5
imp 4373 89
all 4374
imp 4375 89
imp 108 4376
imp 2427 4377
all 4378
spec 125 373 2161
spec 4379 17 4380
spec 4372 168 4381
mp 1765 4382 2161
spec 102 17 2161
mp 4370 4383 4384
mp 1906 4278 4385
mp 1972 4386 2161
subst 2234 1 0 4387 2236
add0 0
law 4389
subst 4366 0 1 4388 4390
subst 4336 0 5 4365 4391
subst 4004 8 0 4392 4294
= 1644 5
imp 4394 89
all 4395
imp 4396 89
imp 4397 231
= 8 296
imp 4399 89
all 4400
imp 4401 89
= 233 299
imp 1685 412
imp 4404 89
imp 4405 89
imp 4403 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4402 4420
imp 4421 89
imp 4398 4422
imp 4423 89
imp 4397 4424
spec 435 373 2161
spec 4425 168 4426
= 1644 6
imp 4428 89
all 4429
imp 4430 89
imp 3300 4431
spec 175 373 2161
spec 4432 17 4433
mp 1765 4434 2161
mp 1977 4427 4435
subst 4003 0 8 4393 4436
mp 2031 2161 4437
intro 4438
mp 3282 4335 4439
intro 4440
dne 4441
intro 4442
intro 4443
gen 4444
gen 4445
gen 4446
gen 4447
mp 2037 3281 4448
intro 4449
spec 1031 1 2161
= 169 17
imp 4452 89
all 4453
imp 4454 89
imp 4455 1231
= 25 17
imp 4457 89
all 4458
imp 4459 89
= 1033 234
imp 1094 1288
imp 4462 89
imp 4463 89
imp 326 4464
imp 4465 89
imp 4466 89
imp 4461 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4460 4481
imp 4482 89
imp 4456 4483
imp 4484 89
* 52 51
= 4486 1
+ 5 0
= 4488 5
+ 17 0
= 4490 17
= 1283 5
imp 4492 4040
imp 1341 4493
imp 1437 4494
imp 1437 4495
imp 4491 4496
+ 112 0
= 4498 112
= 297 378
imp 4500 89
all 4501
imp 4502 89
+ 383 234
= 17 4504
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
imp 4503 4509
imp 4510 89
imp 4511 89
imp 372 4512
imp 4513 89
imp 4514 89
imp 252 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
= 336 378
imp 4524 89
all 4525
imp 4526 89
+ 383 127
= 17 4528
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
imp 4527 4533
imp 4534 89
imp 4535 89
imp 372 4536
imp 4537 89
imp 4538 89
imp 252 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4066 1231
imp 1538 1288
imp 4549 89
imp 4550 89
imp 1796 4551
imp 4552 89
imp 4553 89
imp 4072 4554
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
imp 4071 4568
imp 4569 89
imp 4548 4570
imp 4571 89
imp 1284 4572
imp 1341 4573
imp 4547 4574
imp 4523 4575
imp 4499 4576
all 4577
+ 127 0
= 4579 127
imp 4122 1231
imp 2556 1288
imp 4582 89
imp 4583 89
imp 1503 4584
imp 4585 89
imp 4586 89
imp 4128 4587
imp 4588 89
imp 4589 89
all 4590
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
imp 4127 4601
imp 4602 89
imp 4581 4603
imp 4604 89
imp 1284 4605
imp 1341 4606
imp 365 4607
imp 1258 4608
imp 4580 4609
all 4610
all 4611
= 2423 375
imp 4613 89
all 4614
imp 4615 89
imp 4616 1231
= 1104 375
imp 4618 89
all 4619
imp 4620 89
= 1109 327
imp 1184 1288
imp 4623 89
imp 4624 89
imp 2457 4625
imp 4626 89
imp 4627 89
imp 4622 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4621 4642
imp 4643 89
imp 4617 4644
imp 4645 89
imp 1284 4646
imp 403 4647
imp 1094 4648
imp 326 4649
imp 4461 4650
all 4651
all 4652
all 4653
= 1097 337
imp 4655 89
all 4656
imp 4657 89
imp 4658 1102
= 3640 337
imp 4660 89
all 4661
imp 4662 89
= 3645 253
imp 3670 1190
imp 4665 89
imp 4666 89
imp 1147 4667
imp 4668 89
imp 4669 89
imp 4664 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4663 4684
imp 4685 89
imp 4659 4686
imp 4687 89
imp 1096 4688
imp 403 4689
imp 1820 4690
imp 1070 4691
imp 4016 4692
all 4693
all 4694
all 4695
all 4696
= 2970 375
imp 4698 89
all 4699
imp 4700 89
imp 4701 1102
= 1104 298
imp 4703 89
all 4704
imp 4705 89
= 1109 1035
imp 3015 1193
imp 4708 89
imp 4709 89
imp 4707 4710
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
imp 4706 4724
imp 4725 89
imp 4702 4726
imp 4727 89
imp 1096 4728
imp 403 4729
imp 1094 4730
imp 1796 4731
imp 2294 4732
all 4733
all 4734
all 4735
all 4736
all 4737
spec 1225 5 2161
spec 4738 5 4739
spec 4697 51 4740
spec 4654 0 4741
spec 4612 1 4742
spec 4578 1 4743
spec 4497 51 4744
add0 5
law 4746
mp 4489 4745 4747
mp 987 4748 2161
mp 987 4749 2161
mp 455 4750 2161
* 5 51
* 4752 51
= 4753 1
spec 53 1 2161
= 4753 52
refl 4486
law 4757
subst 4756 52 1 4755 4758
subst 4754 52 1 4755 4759
mp 4487 4751 4760
mp 4485 2161 4761
intro 4762
gen 4763
mp 1030 4451 4764
intro 4765
dne 4766
gen 4767
mp 1902 4450 4768
intro 4769
= 374 301
imp 4771 89
all 4772
imp 4773 89
+ 306 112
= 17 4775
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
imp 4774 4780
imp 4781 89
imp 4782 89
imp 295 4783
imp 4784 89
imp 4785 89
imp 252 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
all 4795
spec 1031 127 2161
= 127 112
imp 403 89
all 4799
spec 1031 17 2161
= 234 127
= 69 193
imp 4803 89
all 4804
= 59 0
imp 4806 89
spec 198 59 2161
= 0 59
imp 469 2193
spec 189 0 2161
spec 4810 59 4811
= 456 148
imp 4813 89
all 4814
imp 4815 89
imp 469 4816
imp 716 4817
spec 476 5 2161
spec 4818 1 4819
= 374 1513
imp 4821 89
all 4822
imp 4823 89
+ 1518 112
= 17 4825
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
imp 4824 4830
imp 4831 89
imp 4832 89
imp 1510 4833
imp 4834 89
imp 4835 89
imp 252 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 469
spec 1726 375 2161
spec 4845 5 4846
mp 1820 4847 2161
mp 465 4820 4848
= 374 340
imp 4850 89
all 4851
imp 4852 89
+ 345 112
= 17 4854
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
imp 4853 4859
imp 4860 89
imp 4861 89
imp 334 4862
imp 4863 89
imp 4864 89
imp 252 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 469
spec 1726 112 2161
spec 4874 1 4875
mp 403 4876 2161
mp 469 4849 4877
mp 473 4812 4878
= 1 69
refl 59
law 4881
subst 4880 59 0 2161 4882
mp 4809 4879 4883
intro 4884
mp 4807 4808 4885
= 375 234
* 375 193
* 234 193
= 4888 4889
* 337 193
= 4891 4888
= 337 375
imp 4892 4893
* 298 193
= 4895 221
= 298 5
imp 4896 4897
all 4898
spec 229 375 2161
spec 4899 234 4900
spec 4894 1 4901
* 337 1
* 375 1
= 4903 4904
* 337 572
= 4906 1
* 69 375
* 234 69
* 572 337
= 4910 1
= 127 1
* 69 234
* 572 375
= 4914 1
* 17 234
* 5 4916
* 375 572
= 1 4918
= 4918 1
* 5 17
* 234 4921
* 17 112
* 375 4923
= 4924 1
* 234 17
* 5 4926
* 375 112
* 17 4928
= 4929 70
* 1 375
= 4904 4931
spec 66 234 2161
spec 4932 17 4933
refl 4927
law 4935
subst 4930 4926 4916 4934 4936
* 5 234
* 4938 17
* 17 375
* 4940 1
* 17 4904
= 4941 4942
* 148 1
* 112 59
= 4944 4945
all 4946
spec 86 5 2161
spec 4947 234 4948
spec 4943 17 4949
* 234 5
* 4951 17
* 375 17
* 4953 112
* 1 112
= 4954 4955
spec 4932 5 4933
refl 4952
law 4958
subst 4956 4951 4938 4957 4959
= 1 4954
* 4953 1
* 375 70
= 4962 4963
* 337 5
* 4965 1
* 337 59
= 4966 4967
all 4968
spec 86 234 2161
spec 4969 5 4970
spec 4964 17 4971
subst 4961 4952 4922 4972 4959
subst 4925 4952 4939 4960 4973
subst 4925 4939 4927 4950 4974
subst 4925 4927 4917 4937 4975
= 4918 4904
= 478 4955
spec 66 17 2161
spec 4978 5 4979
refl 4909
law 4981
subst 4977 69 4921 4980 4982
subst 4920 4922 4917 4976 4983
subst 4919 4909 4917 4984 4982
* 4921 234
* 4923 1
* 17 478
= 4987 4988
spec 4947 17 4948
spec 4989 234 4990
= 4914 4931
refl 4913
law 4993
subst 4992 69 4921 4980 4994
subst 4915 4986 4917 4991 4995
subst 4915 4917 4909 4985 4996
= 1 4914
= 2423 1478
imp 4999 89
all 5000
imp 5001 89
+ 1483 375
= 17 5003
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
imp 5002 5008
imp 5009 89
imp 5010 89
imp 1475 5011
imp 5012 89
imp 5013 89
imp 252 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
= 3475 298
= 3794 298
imp 5024 89
all 5025
imp 5026 89
= 234 0
imp 5027 5028
+ 298 1
= 5030 327
imp 5031 89
all 5032
imp 5033 89
+ 1035 112
= 5035 1156
= 336 2990
imp 5037 89
all 5038
imp 5039 89
+ 2995 127
= 17 5041
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
imp 5040 5046
imp 5047 89
imp 5048 89
imp 2988 5049
imp 5050 89
imp 5051 89
imp 252 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
* 59 327
= 5061 17
imp 5062 89
imp 403 5063
imp 5064 89
imp 5065 89
imp 5060 5066
imp 5067 89
imp 5068 89
imp 3839 5069
imp 5070 89
imp 5071 89
imp 5036 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5034 5086
imp 5087 89
imp 5029 5088
imp 5089 89
+ 1511 1
= 5091 327
imp 5092 89
all 5093
imp 5094 89
= 375 0
imp 5095 5096
+ 327 1
= 5098 253
imp 5099 89
all 5100
imp 5101 89
+ 1156 112
= 5103 1119
v n18
= 169 5105
imp 5106 89
all 5107
imp 5108 89
imp 5109 292
all 5110
all 5111
* 3080 5
s 5113
= 297 5114
imp 5115 89
all 5116
imp 5117 89
* 1 5114
+ 5119 234
= 17 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
imp 5118 5125
imp 5126 89
imp 5127 89
imp 5112 5128
imp 5129 89
imp 5130 89
imp 252 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
= 336 3814
imp 5140 89
all 5141
imp 5142 89
+ 3819 127
= 17 5144
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
imp 5143 5149
imp 5150 89
imp 5151 89
imp 3812 5152
imp 5153 89
imp 5154 89
imp 252 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
* 59 253
= 5164 17
imp 5165 89
imp 403 5166
imp 5167 89
imp 5168 89
imp 5163 5169
imp 5170 89
imp 5171 89
imp 5139 5172
imp 5173 89
imp 5174 89
imp 5104 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5102 5189
imp 5190 89
imp 5097 5191
imp 5192 89
+ 298 234
= 5194 327
= 1097 1159
imp 5196 89
all 5197
imp 5198 89
+ 1164 337
= 17 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5199 5205
imp 5206 89
imp 5207 89
imp 1155 5208
imp 5209 89
imp 5210 89
imp 252 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
* 478 375
= 5220 127
imp 4794 5221
imp 5022 5222
imp 5219 5223
imp 5195 5224
imp 5193 5225
+ 1476 1
= 5227 253
imp 5228 89
all 5229
imp 5230 89
= 337 0
imp 5231 5232
+ 253 1
= 5234 1035
imp 5235 89
all 5236
imp 5237 89
+ 1119 112
= 5239 1148
v n19
= 169 5241
imp 5242 89
all 5243
imp 5244 89
imp 5245 292
all 5246
all 5247
* 3903 5
s 5249
= 297 5250
imp 5251 89
all 5252
imp 5253 89
* 1 5250
+ 5255 234
= 17 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5254 5261
imp 5262 89
imp 5263 89
imp 5248 5264
imp 5265 89
imp 5266 89
imp 252 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
= 336 5114
imp 5276 89
all 5277
imp 5278 89
+ 5119 127
= 17 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5279 5285
imp 5286 89
imp 5287 89
imp 5112 5288
imp 5289 89
imp 5290 89
imp 252 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
* 59 1035
= 5300 17
imp 5301 89
imp 403 5302
imp 5303 89
imp 5304 89
imp 5299 5305
imp 5306 89
imp 5307 89
imp 5275 5308
imp 5309 89
imp 5310 89
imp 5240 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5238 5325
imp 5326 89
imp 5233 5327
imp 5328 89
+ 327 375
= 5330 253
= 2970 1122
imp 5332 89
all 5333
imp 5334 89
+ 1127 298
= 17 5336
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
imp 5335 5341
imp 5342 89
imp 5343 89
imp 1118 5344
imp 5345 89
imp 5346 89
imp 252 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
= 374 1045
imp 5356 89
all 5357
imp 5358 89
+ 1050 112
= 17 5360
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 5359 5365
imp 5366 89
imp 5367 89
imp 1042 5368
imp 5369 89
imp 5370 89
imp 252 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
= 3403 234
imp 5379 5380
imp 1184 5381
imp 5355 5382
imp 5331 5383
imp 5329 5384
all 5385
+ 1157 1
= 5387 1035
imp 5388 89
all 5389
imp 5390 89
= 298 0
imp 5391 5392
+ 1035 1
= 5394 1156
imp 5395 89
all 5396
imp 5397 89
+ 1148 112
= 5399 1111
v n20
= 169 5401
imp 5402 89
all 5403
imp 5404 89
imp 5405 292
all 5406
all 5407
s 5105
* 5409 5
s 5410
= 297 5411
imp 5412 89
all 5413
imp 5414 89
* 1 5411
+ 5416 234
= 17 5417
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
imp 5415 5422
imp 5423 89
imp 5424 89
imp 5408 5425
imp 5426 89
imp 5427 89
imp 252 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
= 336 5250
imp 5437 89
all 5438
imp 5439 89
+ 5255 127
= 17 5441
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
imp 5440 5446
imp 5447 89
imp 5448 89
imp 5248 5449
imp 5450 89
imp 5451 89
imp 252 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
* 59 1156
= 5461 17
imp 5462 89
imp 403 5463
imp 5464 89
imp 5465 89
imp 5460 5466
imp 5467 89
imp 5468 89
imp 5436 5469
imp 5470 89
imp 5471 89
imp 5400 5472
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
imp 5398 5486
imp 5487 89
imp 5393 5488
imp 5489 89
+ 253 337
= 5491 1035
imp 4844 1186
imp 3670 5493
imp 3015 5494
imp 5492 5495
imp 5490 5496
all 5497
all 5498
+ 1120 1
= 5500 1156
imp 5501 89
all 5502
imp 5503 89
= 327 0
imp 5504 5505
+ 1156 1
= 5507 1119
imp 5508 89
all 5509
imp 5510 89
+ 1111 112
= 5512 2981
v n21
= 169 5514
imp 5515 89
all 5516
imp 5517 89
imp 5518 292
all 5519
all 5520
s 5241
* 5522 5
s 5523
= 297 5524
imp 5525 89
all 5526
imp 5527 89
* 1 5524
+ 5529 234
= 17 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
imp 5528 5535
imp 5536 89
imp 5537 89
imp 5521 5538
imp 5539 89
imp 5540 89
imp 252 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
= 336 5411
imp 5550 89
all 5551
imp 5552 89
+ 5416 127
= 17 5554
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 5553 5559
imp 5560 89
imp 5561 89
imp 5408 5562
imp 5563 89
imp 5564 89
imp 252 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
* 59 1119
= 5574 17
imp 5575 89
imp 403 5576
imp 5577 89
imp 5578 89
imp 5573 5579
imp 5580 89
imp 5581 89
imp 5549 5582
imp 5583 89
imp 5584 89
imp 5513 5585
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
imp 5511 5599
imp 5600 89
imp 5506 5601
imp 5602 89
imp 403 5062
imp 5060 5604
imp 3839 5605
imp 5036 5606
imp 5603 5607
all 5608
all 5609
all 5610
+ 2497 1
= 5612 1119
imp 5613 89
all 5614
imp 5615 89
imp 5616 1102
+ 1119 1
= 5618 1148
imp 5619 89
all 5620
imp 5621 89
+ 2981 112
= 5623 3805
v n22
= 169 5625
imp 5626 89
all 5627
imp 5628 89
imp 5629 292
all 5630
all 5631
s 5401
* 5633 5
s 5634
= 297 5635
imp 5636 89
all 5637
imp 5638 89
* 1 5635
+ 5640 234
= 17 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 5639 5646
imp 5647 89
imp 5648 89
imp 5632 5649
imp 5650 89
imp 5651 89
imp 252 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
= 336 5524
imp 5661 89
all 5662
imp 5663 89
+ 5529 127
= 17 5665
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
imp 5664 5670
imp 5671 89
imp 5672 89
imp 5521 5673
imp 5674 89
imp 5675 89
imp 252 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 1190
imp 5685 89
imp 5686 89
imp 5660 5687
imp 5688 89
imp 5689 89
imp 5624 5690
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
imp 5622 5704
imp 5705 89
imp 5617 5706
imp 5707 89
imp 5163 1443
imp 5139 5709
imp 5104 5710
imp 5708 5711
all 5712
all 5713
all 5714
all 5715
+ 2907 1
= 5717 375
imp 5718 89
all 5719
imp 5720 89
imp 5721 1102
= 1104 1111
imp 5723 89
all 5724
imp 5725 89
= 1109 5105
v n23
= 169 5728
imp 5729 89
all 5730
imp 5731 89
imp 5732 292
all 5733
all 5734
s 5514
* 5736 5
s 5737
= 297 5738
imp 5739 89
all 5740
imp 5741 89
* 1 5738
+ 5743 234
= 17 5744
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
imp 5742 5749
imp 5750 89
imp 5751 89
imp 5735 5752
imp 5753 89
imp 5754 89
imp 252 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 1193
imp 5764 89
imp 5765 89
imp 5727 5766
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
imp 5726 5780
imp 5781 89
imp 5722 5782
imp 5783 89
= 1033 1148
imp 5275 1444
imp 5785 5786
imp 5784 5787
all 5788
all 5789
all 5790
all 5791
all 5792
spec 1453 298 2161
spec 5793 337 5794
spec 5716 234 5795
spec 5611 127 5796
spec 5499 112 5797
spec 5386 17 5798
spec 5226 5 5799
mp 5090 5800 2161
mp 5023 5801 2161
mp 5022 5802 2161
mp 1796 5803 2161
mp 365 5804 2161
subst 4998 4913 112 5805 4994
subst 4912 4913 4909 4997 5806
imp 5027 5096
imp 5060 5169
imp 5809 89
imp 5810 89
imp 3839 5811
imp 5812 89
imp 5813 89
imp 5036 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5034 5828
imp 5829 89
imp 5808 5830
imp 5831 89
imp 5095 5232
imp 5163 5305
imp 5834 89
imp 5835 89
imp 5139 5836
imp 5837 89
imp 5838 89
imp 5104 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5102 5853
imp 5854 89
imp 5833 5855
imp 5856 89
* 478 337
= 5858 127
imp 4794 5859
imp 5022 5860
imp 5219 5861
imp 5195 5862
imp 5857 5863
imp 5231 5392
imp 5299 5466
imp 5866 89
imp 5867 89
imp 5275 5868
imp 5869 89
imp 5870 89
imp 5240 5871
imp 5872 89
imp 5873 89
all 5874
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
imp 5238 5885
imp 5886 89
imp 5865 5887
imp 5888 89
= 1185 234
imp 5379 5890
imp 1184 5891
imp 5355 5892
imp 5331 5893
imp 5889 5894
all 5895
imp 5391 5505
imp 5460 5579
imp 5898 89
imp 5899 89
imp 5436 5900
imp 5901 89
imp 5902 89
imp 5400 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5398 5917
imp 5918 89
imp 5897 5919
imp 5920 89
imp 4844 5062
imp 3670 5922
imp 3015 5923
imp 5492 5924
imp 5921 5925
all 5926
all 5927
= 253 0
imp 5504 5929
* 59 1148
= 5931 17
imp 5932 89
imp 403 5933
imp 5934 89
imp 5935 89
imp 5573 5936
imp 5937 89
imp 5938 89
imp 5549 5939
imp 5940 89
imp 5941 89
imp 5513 5942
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
imp 5953 89
all 5954
imp 5955 89
imp 5511 5956
imp 5957 89
imp 5930 5958
imp 5959 89
imp 403 5165
imp 5060 5961
imp 3839 5962
imp 5036 5963
imp 5960 5964
all 5965
all 5966
all 5967
spec 5716 375 5795
spec 5968 127 5969
spec 5928 112 5970
spec 5896 17 5971
spec 5864 5 5972
mp 5832 5973 2161
mp 5023 5974 2161
mp 5022 5975 2161
mp 1796 5976 2161
mp 365 5977 2161
subst 4911 112 4909 5807 5978
* 5 4940
= 1 4910
* 4921 375
spec 4989 375 4990
* 1 337
= 4910 5984
refl 4908
law 5986
subst 5985 69 4921 4980 5987
subst 4911 5982 5980 5983 5988
subst 5981 4908 5980 5989 5987
* 375 4921
* 337 4923
= 5992 1
* 5 4953
* 337 112
* 17 5995
= 5996 70
= 4903 5984
spec 66 375 2161
spec 5998 17 5999
refl 5994
law 6001
subst 5997 4953 4940 6000 6002
* 5 375
* 6004 17
* 17 337
* 6006 1
* 17 4903
= 6007 6008
spec 4947 375 4948
spec 6009 17 6010
* 375 5
* 6012 17
* 337 17
* 6014 112
= 6015 4955
spec 5998 5 5999
refl 6013
law 6018
subst 6016 6012 6004 6017 6019
= 1 6015
* 6014 1
* 337 70
= 6022 6023
* 298 5
* 6025 1
* 298 59
= 6026 6027
all 6028
spec 86 375 2161
spec 6029 5 6030
spec 6024 17 6031
subst 6021 6013 5991 6032 6019
subst 5993 6013 6005 6020 6033
subst 5993 6005 5994 6011 6034
subst 5993 5994 5980 6003 6035
= 4906 4903
* 375 69
refl 6038
law 6039
subst 6037 69 4921 4980 6040
subst 4907 5991 5980 6036 6041
subst 4907 5980 4908 5990 6042
subst 4907 4908 4909 5979 6043
subst 4905 69 193 2161 6044
mp 4890 4902 6045
mp 4887 2161 6046
intro 6047
gen 6048
mp 4805 4886 6049
intro 6050
dne 6051
mp 4802 2161 6052
intro 6053
gen 6054
mp 4800 4801 6055
intro 6056
dne 6057
mp 4798 2161 6058
intro 6059
gen 6060
mp 4796 4797 6061
intro 6062
dne 6063
mp 3283 2161 6064
intro 6065
gen 6066
mp 4796 4797 6067
intro 6068
dne 6069
mp 37 2161 6070
intro 6071
gen 6072
mp 1769 3309 6073
intro 6074
dne 6075
mp 104 2161 6076
intro 6077
spec 4360 1 4361
mp 1765 6079 2161
mp 1869 6080 2161
subst 2234 1 0 6081 2236
subst 4116 0 1 6082 4364
mp 104 2161 6083
intro 6084
mp 3282 6078 6085
intro 6086
dne 6087
intro 6088
intro 6089
gen 6090
gen 6091
gen 6092
gen 6093
mp 1875 4770 6094
intro 6095
mp 1732 2161 2161
intro 6097
intro 6098
mp 1755 2161 6099
intro 6100
dne 6101
mp 1731 6102 2161
intro 6103
intro 6104
gen 6105
gen 6106
gen 6107
mp 1761 6096 6108
intro 6109
imp 1368 469
all 6111
imp 1726 6112
all 6113
imp 1341 469
all 6115
ind 1726
spec 1343 1 2161
mp 1341 6118 2161
subst 2234 1 51 6119 2236
spec 460 0 2161
subst 469 51 1 6120 6121
intro 6122
gen 6123
mp 6116 6117 6124
= 169 338
imp 6126 89
all 6127
imp 6128 89
imp 6129 292
all 6130
all 6131
* 1643 5
s 6133
= 374 6134
imp 6135 89
all 6136
imp 6137 89
* 1 6134
+ 6139 112
= 17 6140
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
imp 6138 6145
imp 6146 89
imp 6147 89
imp 6132 6148
imp 6149 89
imp 6150 89
imp 252 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
= 5 527
imp 6160 89
imp 403 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6159 6166
spec 1412 5 2161
spec 6167 1 6168
mp 1368 6169 2161
subst 4006 5 1403 2161 4268
= 456 373
imp 6172 89
all 6173
imp 6174 89
= 456 335
imp 6176 89
all 6177
imp 6178 89
= 456 786
imp 6180 89
all 6181
imp 6182 89
imp 469 6183
imp 6179 6184
spec 476 168 2161
spec 6185 1 6186
spec 460 17 2161
mp 6175 6187 6188
imp 403 469
spec 6190 1 2161
mp 1402 6191 2161
mp 469 6189 6192
subst 469 1403 5 6171 6193
intro 6194
mp 1404 2161 2161
intro 6196
intro 6197
mp 1406 2161 6198
intro 6199
dne 6200
mp 1404 6195 6201
intro 6202
mp 1402 2161 2161
intro 6204
intro 6205
mp 1406 2161 6206
intro 6207
dne 6208
mp 1402 6203 6209
intro 6210
mp 1407 6211 2161
mp 465 2161 6212
intro 6213
gen 6214
mp 1409 6170 6215
intro 6216
dne 6217
intro 6218
gen 6219
intro 6220
gen 6221
mp 6114 6125 6222
mp 1727 6110 6223
intro 6224
imp 3467 2614
imp 2870 2627
imp 6227 89
imp 6228 89
imp 2532 6229
imp 6230 89
imp 6231 89
imp 3474 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 3473 6246
imp 6247 89
imp 6226 6248
imp 6249 89
+ 112 17
= 6251 0
imp 3598 6252
+ 337 375
* 59 6254
= 6255 17
imp 6256 89
imp 403 6257
imp 6258 89
imp 6259 89
imp 3570 6260
imp 6261 89
imp 6262 89
imp 2942 6263
imp 6264 89
imp 6265 89
imp 3604 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 3603 6280
imp 6281 89
imp 6253 6282
imp 6283 89
imp 3757 2166
+ 298 337
* 59 6286
= 6287 17
imp 6288 89
imp 403 6289
imp 6290 89
imp 6291 89
imp 3729 6292
imp 6293 89
imp 6294 89
imp 3115 6295
imp 6296 89
imp 6297 89
imp 3763 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 3762 6312
imp 6313 89
imp 6285 6314
imp 6315 89
* 296 1
* 377 6317
* 6318 233
* 338 17
= 6319 6320
* 299 112
s 6322
+ 6323 1
= 6324 3189
imp 6325 89
all 6326
imp 6327 89
+ 3194 6322
= 17 6329
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 6328 6334
imp 6335 89
imp 6336 89
imp 3187 6337
imp 6338 89
imp 6339 89
imp 252 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
* 1043 127
s 6349
+ 6350 1
= 6351 1923
imp 6352 89
all 6353
imp 6354 89
+ 1928 6349
= 17 6356
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
imp 6355 6361
imp 6362 89
imp 6363 89
imp 1920 6364
imp 6365 89
imp 6366 89
imp 252 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
* 1511 234
s 6376
+ 6377 1
= 6378 1589
imp 6379 89
all 6380
imp 6381 89
+ 1594 6376
= 17 6383
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
imp 6382 6388
imp 6389 89
imp 6390 89
imp 1586 6391
imp 6392 89
imp 6393 89
imp 252 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
+ 376 296
= 6403 338
+ 338 376
= 6405 299
* 1476 375
s 6407
+ 6408 1
= 6409 1660
imp 6410 89
all 6411
imp 6412 89
+ 1665 6407
= 17 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6413 6419
imp 6420 89
imp 6421 89
imp 1657 6422
imp 6423 89
imp 6424 89
imp 252 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
= 374 1923
imp 6434 89
all 6435
imp 6436 89
+ 1928 112
= 17 6438
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
imp 6437 6443
imp 6444 89
imp 6445 89
imp 1920 6446
imp 6447 89
imp 6448 89
imp 252 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
* 6320 1
* 6458 1686
= 6459 6322
= 3892 299
imp 6461 89
all 6462
imp 6463 89
= 1686 0
imp 6464 6465
= 2970 1043
imp 6467 89
all 6468
imp 6469 89
+ 1476 112
= 6471 1157
= 336 3090
imp 6473 89
all 6474
imp 6475 89
+ 3095 127
= 17 6477
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 6476 6482
imp 6483 89
imp 6484 89
imp 3087 6485
imp 6486 89
imp 6487 89
imp 252 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
+ 327 298
* 59 6497
= 6498 17
imp 6499 89
imp 403 6500
imp 6501 89
imp 6502 89
imp 6496 6503
imp 6504 89
imp 6505 89
imp 3938 6506
imp 6507 89
imp 6508 89
imp 6472 6509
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
imp 6470 6523
imp 6524 89
imp 6466 6525
imp 6526 89
imp 6460 6527
imp 6457 6528
imp 6402 6529
imp 6433 6530
imp 6406 6531
+ 299 338
= 6533 1043
* 1157 337
s 6535
+ 6536 1
= 6537 2507
imp 6538 89
all 6539
imp 6540 89
+ 2512 6535
= 17 6542
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
imp 6541 6547
imp 6548 89
imp 6549 89
imp 2504 6550
imp 6551 89
imp 6552 89
imp 252 6553
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
= 374 1589
imp 6562 89
all 6563
imp 6564 89
+ 1594 112
= 17 6566
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
imp 6565 6571
imp 6572 89
imp 6573 89
imp 1586 6574
imp 6575 89
imp 6576 89
imp 252 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
= 2622 6349
+ 1587 1
= 6587 1043
imp 6588 89
all 6589
imp 6590 89
= 2621 0
imp 6591 6592
= 3794 1511
imp 6594 89
all 6595
imp 6596 89
+ 1157 112
= 6598 1120
= 169 5409
imp 6600 89
all 6601
imp 6602 89
imp 6603 292
all 6604
all 6605
s 3080
* 6607 5
s 6608
= 297 6609
imp 6610 89
all 6611
imp 6612 89
* 1 6609
+ 6614 234
= 17 6615
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
imp 6613 6620
imp 6621 89
imp 6622 89
imp 6606 6623
imp 6624 89
imp 6625 89
imp 252 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
= 336 3913
imp 6635 89
all 6636
imp 6637 89
+ 3918 127
= 17 6639
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
imp 6638 6644
imp 6645 89
imp 6646 89
imp 3910 6647
imp 6648 89
imp 6649 89
imp 252 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
+ 253 327
* 59 6659
= 6660 17
imp 6661 89
imp 403 6662
imp 6663 89
imp 6664 89
imp 6658 6665
imp 6666 89
imp 6667 89
imp 6634 6668
imp 6669 89
imp 6670 89
imp 6599 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 6597 6685
imp 6686 89
imp 6593 6687
imp 6688 89
imp 6586 6689
imp 6585 6690
imp 2870 6691
imp 6561 6692
imp 6534 6693
all 6694
+ 1043 299
= 6696 1511
= 374 1660
imp 6698 89
all 6699
imp 6700 89
+ 1665 112
= 17 6702
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
imp 6701 6707
imp 6708 89
imp 6709 89
imp 1657 6710
imp 6711 89
imp 6712 89
imp 252 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
+ 1658 1
= 6722 1511
imp 6723 89
all 6724
imp 6725 89
= 6254 0
imp 6726 6727
= 5091 1476
imp 6729 89
all 6730
imp 6731 89
+ 1120 112
= 6733 2497
= 169 5522
imp 6735 89
all 6736
imp 6737 89
imp 6738 292
all 6739
all 6740
s 3903
* 6742 5
s 6743
= 297 6744
imp 6745 89
all 6746
imp 6747 89
* 1 6744
+ 6749 234
= 17 6750
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 6748 6755
imp 6756 89
imp 6757 89
imp 6741 6758
imp 6759 89
imp 6760 89
imp 252 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
= 336 6609
imp 6770 89
all 6771
imp 6772 89
+ 6614 127
= 17 6774
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
imp 6773 6779
imp 6780 89
imp 6781 89
imp 6606 6782
imp 6783 89
imp 6784 89
imp 252 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
+ 1035 253
* 59 6794
= 6795 17
imp 6796 89
imp 403 6797
imp 6798 89
imp 6799 89
imp 6793 6800
imp 6801 89
imp 6802 89
imp 6769 6803
imp 6804 89
imp 6805 89
imp 6734 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6732 6820
imp 6821 89
imp 6728 6822
imp 6823 89
imp 6256 6824
imp 6721 6825
imp 3570 6826
imp 2942 6827
imp 6697 6828
all 6829
all 6830
+ 2505 1
= 6832 1476
imp 6833 89
all 6834
imp 6835 89
= 6286 0
imp 6836 6837
= 5227 1157
imp 6839 89
all 6840
imp 6841 89
+ 2497 112
= 6843 2907
= 169 5633
imp 6845 89
all 6846
imp 6847 89
imp 6848 292
all 6849
all 6850
s 5409
* 6852 5
s 6853
= 297 6854
imp 6855 89
all 6856
imp 6857 89
* 1 6854
+ 6859 234
= 17 6860
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
imp 6858 6865
imp 6866 89
imp 6867 89
imp 6851 6868
imp 6869 89
imp 6870 89
imp 252 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
= 336 6744
imp 6880 89
all 6881
imp 6882 89
+ 6749 127
= 17 6884
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
imp 6883 6889
imp 6890 89
imp 6891 89
imp 6741 6892
imp 6893 89
imp 6894 89
imp 252 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
+ 1156 1035
* 59 6904
= 6905 17
imp 6906 89
imp 403 6907
imp 6908 89
imp 6909 89
imp 6903 6910
imp 6911 89
imp 6912 89
imp 6879 6913
imp 6914 89
imp 6915 89
imp 6844 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
imp 6842 6930
imp 6931 89
imp 6838 6932
imp 6933 89
imp 6288 6934
imp 403 6935
imp 3729 6936
imp 3115 6937
imp 3763 6938
all 6939
all 6940
all 6941
+ 2915 1
= 6943 1157
imp 6944 89
all 6945
imp 6946 89
imp 6947 1102
= 5387 1120
imp 6949 89
all 6950
imp 6951 89
+ 2907 112
= 6953 3080
= 169 5736
imp 6955 89
all 6956
imp 6957 89
imp 6958 292
all 6959
all 6960
s 5522
* 6962 5
s 6963
= 297 6964
imp 6965 89
all 6966
imp 6967 89
* 1 6964
+ 6969 234
= 17 6970
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
imp 6968 6975
imp 6976 89
imp 6977 89
imp 6961 6978
imp 6979 89
imp 6980 89
imp 252 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
= 336 6854
imp 6990 89
all 6991
imp 6992 89
+ 6859 127
= 17 6994
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
imp 6993 6999
imp 7000 89
imp 7001 89
imp 6851 7002
imp 7003 89
imp 7004 89
imp 252 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 1190
imp 7014 89
imp 7015 89
imp 6989 7016
imp 7017 89
imp 7018 89
imp 6954 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
imp 6952 7033
imp 7034 89
imp 6948 7035
imp 7036 89
imp 1096 7037
imp 403 7038
imp 6496 7039
imp 3938 7040
imp 6472 7041
all 7042
all 7043
all 7044
all 7045
= 1033 1120
+ 3088 1
= 7048 375
imp 7049 89
all 7050
imp 7051 89
imp 7052 1102
= 1104 2497
imp 7054 89
all 7055
imp 7056 89
= 1109 3903
s 5625
= 169 7059
imp 7060 89
all 7061
imp 7062 89
imp 7063 292
all 7064
all 7065
s 5633
* 7067 5
s 7068
= 297 7069
imp 7070 89
all 7071
imp 7072 89
* 1 7069
+ 7074 234
= 17 7075
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
imp 7073 7080
imp 7081 89
imp 7082 89
imp 7066 7083
imp 7084 89
imp 7085 89
imp 252 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7094 1193
imp 7095 89
imp 7096 89
imp 7058 7097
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
imp 7057 7111
imp 7112 89
imp 7053 7113
imp 7114 89
imp 1096 7115
imp 403 7116
imp 1094 7117
imp 6634 7118
imp 7047 7119
all 7120
all 7121
all 7122
all 7123
all 7124
spec 1225 338 2161
spec 7125 376 7126
spec 7046 233 7127
spec 6942 296 7128
spec 6831 6320 7129
spec 6695 377 7130
spec 6532 6317 7131
= 6405 1
+ 376 234
s 7134
+ 338 375
s 7136
= 7137 193
refl 7135
law 7139
subst 7138 7134 337 2161 7140
+ 234 375
+ 51 7142
+ 51 7143
= 1 7137
= 7137 1
+ 7143 51
+ 375 337
+ 51 7148
+ 7149 51
= 7150 1
+ 7142 51
+ 51 7152
+ 7148 51
+ 51 7154
= 7155 456
= 7154 1
+ 51 375
+ 234 7158
+ 375 456
+ 51 1104
= 7160 7161
+ 337 8
+ 5 3640
= 7163 7164
all 7165
spec 34 234 2161
spec 7166 51 7167
spec 7162 375 7168
+ 375 51
+ 234 7170
+ 337 51
+ 375 7172
= 7173 1104
+ 1 337
= 3640 7175
spec 15 375 2161
spec 7176 51 7177
refl 7171
law 7179
subst 7174 7170 7158 7178 7180
+ 7148 1
+ 375 3640
= 7182 7183
+ 337 5
+ 7185 1
= 7186 7163
all 7187
spec 23 234 2161
spec 7188 375 7189
spec 7184 51 7190
subst 7157 7171 7159 7181 7191
subst 7157 7159 7143 7169 7192
refl 7153
law 7194
subst 7156 7152 7143 7193 7195
+ 7149 1
+ 51 7182
= 7197 7198
+ 51 5
+ 7200 1
+ 51 8
= 7201 7202
all 7203
spec 23 51 2161
spec 7204 7142 7205
spec 7199 51 7206
subst 7151 7153 7144 7196 7207
s 7143
= 1 7150
+ 7143 0
s 7211
+ 7149 0
s 7213
= 7214 193
add0 7143
law 7216
refl 7212
law 7218
subst 7215 7211 7143 7217 7219
addS 7143 0
law 7221
subst 7151 7212 7209 7220 7222
refl 7147
law 7224
subst 7210 7147 7209 7223 7225
= 7136 1
+ 7158 234
+ 51 337
+ 7229 375
= 7230 1
+ 51 2621
+ 51 6254
= 7233 456
spec 7176 234 7177
refl 7232
law 7236
subst 7234 2621 7142 7235 7237
+ 7229 1
+ 51 3640
= 7239 7240
spec 7204 375 7205
spec 7241 234 7242
subst 7231 7232 7143 7238 7243
+ 1 375
= 7136 7245
= 338 1
= 1 7172
= 7172 1
+ 375 0
s 7250
+ 337 0
s 7252
= 7253 193
add0 375
law 7255
refl 7251
law 7257
subst 7254 7250 375 7256 7258
addS 375 0
law 7260
subst 7249 7251 376 7259 7261
refl 7170
law 7263
subst 7248 7170 376 7262 7264
subst 7247 7170 7158 7178 7265
refl 7134
law 7267
subst 7246 376 7158 7266 7268
subst 7227 7228 7143 7244 7269
subst 7138 7134 7143 7270 7140
subst 7146 7209 7147 7226 7271
subst 7146 7147 7144 7208 7272
subst 7145 7135 7144 7273 7140
+ 51 234
+ 7158 7275
+ 7229 7158
= 7277 1
+ 375 7275
+ 51 7279
+ 337 7158
+ 51 7281
= 7282 456
= 7281 1
+ 337 456
= 7285 7240
+ 298 8
+ 5 5030
= 7287 7288
all 7289
spec 34 375 2161
spec 7290 51 7291
spec 7286 234 7292
subst 7284 7232 7143 7238 7293
refl 7280
law 7295
subst 7283 7279 7143 7294 7296
spec 7241 7275 7242
subst 7278 7280 7144 7297 7298
+ 7158 296
+ 7229 376
= 7301 7239
= 376 1
+ 234 51
= 1104 7245
spec 15 234 2161
spec 7305 51 7306
= 1 7170
= 7170 1
+ 234 0
s 7310
= 7251 193
add0 234
law 7313
refl 7311
law 7315
subst 7312 7310 234 7314 7316
addS 234 0
law 7318
subst 7309 7311 296 7317 7319
refl 7304
law 7321
subst 7308 7304 296 7320 7322
subst 7303 7304 7275 7307 7323
refl 7300
law 7325
subst 7302 296 7275 7324 7326
+ 1 376
= 6405 7328
refl 6403
law 7330
subst 7329 376 7158 7266 7331
subst 7133 7300 7276 7327 7332
subst 7133 7276 7144 7299 7333
subst 7133 7144 7135 7274 7334
subst 7133 7135 338 7141 7335
mp 6404 7132 7336
= 374 1478
imp 7338 89
all 7339
imp 7340 89
+ 1483 112
= 17 7342
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
imp 7341 7347
imp 7348 89
imp 7349 89
imp 1475 7350
imp 7351 89
imp 7352 89
imp 252 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
* 1476 112
s 7362
+ 7363 1
= 7364 1660
imp 7365 89
all 7366
imp 7367 89
+ 1665 7362
= 17 7369
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
imp 7368 7374
imp 7375 89
imp 7376 89
imp 1657 7377
imp 7378 89
imp 7379 89
imp 252 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 7361 7388
spec 1027 337 2161
spec 7389 17 7390
mp 1796 7391 2161
mp 6402 7337 7392
* 1511 112
s 7394
+ 7395 1
= 7396 1589
imp 7397 89
all 7398
imp 7399 89
+ 1594 7394
= 17 7401
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
imp 7400 7406
imp 7407 89
imp 7408 89
imp 1586 7409
imp 7410 89
imp 7411 89
imp 252 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 4844 7420
spec 1027 375 2161
spec 7421 5 7422
mp 1820 7423 2161
mp 6375 7393 7424
* 1043 112
s 7426
+ 7427 1
= 7428 1923
imp 7429 89
all 7430
imp 7431 89
+ 1928 7426
= 17 7433
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
imp 7432 7438
imp 7439 89
imp 7440 89
imp 1920 7441
imp 7442 89
imp 7443 89
imp 252 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
imp 5379 7452
spec 1027 234 2161
spec 7453 1 7454
mp 4794 7455 2161
mp 6348 7425 7456
* 6320 377
* 7458 1686
= 7459 1
* 5 6317
* 7461 127
* 376 7462
* 377 1
* 7464 112
* 296 7465
+ 7463 7466
* 17 377
* 7468 234
* 338 7469
* 6320 5
* 7471 127
* 376 7472
+ 7470 7473
= 7474 1
* 376 17
* 296 17
+ 7476 7477
* 338 112
* 376 112
+ 7479 7480
* 193 112
= 7481 7482
= 1 298
= 1 7136
subst 7485 7134 337 2161 7268
refl 337
law 7487
subst 7484 337 7134 7486 7488
= 7481 1
+ 4916 4940
+ 17 7491
+ 17 7492
* 7135 17
* 7137 112
= 1 7495
= 7495 1
* 7144 17
+ 51 7149
* 7499 112
= 7500 1
* 51 17
* 7143 17
+ 7502 7503
* 51 112
* 7149 112
+ 7505 7506
= 7507 1
+ 17 7503
+ 112 7506
= 7510 113
= 7506 1
* 7142 17
+ 7502 7513
* 7148 112
+ 7505 7515
= 7516 1
+ 17 7513
+ 112 7515
= 7519 113
= 7515 1
+ 4926 4953
+ 4928 5995
= 7523 1
+ 4916 4953
* 112 375
+ 7526 5995
+ 7526 1
= 7527 7528
refl 7525
law 7530
subst 7529 4953 4940 6000 7531
+ 1 5995
= 7523 7533
refl 7522
law 7535
subst 7534 4926 4916 4934 7536
subst 7524 7525 7491 7532 7537
* 7148 1
+ 4904 4903
= 7539 7540
* 7185 1
+ 4903 59
= 7542 7543
all 7544
spec 80 234 2161
spec 7545 375 7546
spec 7541 17 7547
subst 7521 7522 7491 7538 7548
refl 7518
law 7550
subst 7520 7513 7491 7549 7551
+ 1 7515
= 7516 7553
spec 56 17 2161
refl 7514
law 7556
subst 7554 7502 17 7555 7557
subst 7517 7518 7492 7552 7558
* 7149 1
+ 55 7539
= 7560 7561
* 7200 1
+ 55 59
= 7563 7564
all 7565
spec 80 51 2161
spec 7566 7142 7567
spec 7562 17 7568
subst 7512 7514 7492 7559 7569
refl 7509
law 7571
subst 7511 7503 7492 7570 7572
+ 1 7506
= 7507 7574
refl 7504
law 7576
subst 7575 7502 17 7555 7577
subst 7508 7509 7493 7573 7578
* 7499 1
+ 55 7560
= 7580 7581
spec 7566 7143 7567
spec 7582 17 7583
subst 7501 7504 7493 7579 7584
= 7495 4955
refl 7494
law 7587
subst 7586 7135 7144 7273 7588
subst 7497 7498 7493 7585 7589
subst 7496 7494 7493 7590 7588
+ 17 4940
+ 17 4916
+ 7592 7593
* 112 337
+ 112 7595
+ 112 7526
+ 7596 7597
= 7598 1
+ 4940 7593
+ 17 7600
+ 7595 7597
+ 112 7602
= 7603 113
= 7602 1
+ 4940 4916
+ 17 7606
+ 7595 7526
+ 112 7608
= 7609 113
+ 7595 1
+ 1 7595
= 7611 7612
spec 15 4940 2161
spec 7613 4916 7614
refl 7607
law 7616
subst 7610 7606 7491 7615 7617
+ 7595 113
+ 112 7611
= 7619 7620
* 127 298
+ 7622 8
+ 7622 1
+ 5 7624
= 7623 7625
all 7626
spec 34 4940 2161
spec 7627 17 7628
spec 7621 4916 7629
subst 7605 7607 7492 7618 7630
refl 7601
law 7632
subst 7604 7600 7492 7631 7633
+ 7596 1
= 7635 7620
+ 127 5
+ 7637 1
+ 127 8
= 7638 7639
all 7640
spec 23 17 2161
spec 7641 4940 7642
spec 7636 7593 7643
subst 7599 7601 7493 7634 7644
+ 7592 7477
+ 7596 7480
= 7647 7635
= 7480 1
* 7275 17
* 7158 112
= 7651 1
+ 7502 4926
+ 7505 4928
= 7654 1
+ 17 4926
+ 112 4928
= 7657 113
refl 7656
law 7659
subst 7658 4926 4916 4934 7660
+ 1 4928
= 7654 7662
refl 7653
law 7664
subst 7663 7502 17 7555 7665
subst 7655 7656 7593 7661 7666
* 7158 1
+ 55 4904
= 7668 7669
spec 7566 234 7567
spec 7670 17 7671
subst 7652 7653 7593 7667 7672
= 7480 4955
refl 7477
law 7675
subst 7674 296 7275 7324 7676
subst 7649 7650 7593 7673 7677
refl 7646
law 7679
subst 7648 7477 7593 7678 7680
+ 1 7480
= 7481 7682
= 7479 1
* 7158 17
* 7229 112
= 7686 1
+ 7502 4953
+ 7505 5995
= 7689 1
+ 17 4953
+ 112 5995
= 7692 113
refl 7691
law 7694
subst 7693 4953 4940 6000 7695
= 7689 7533
refl 7688
law 7698
subst 7697 7502 17 7555 7699
subst 7690 7691 7592 7696 7700
* 7229 1
+ 55 4903
= 7702 7703
spec 7566 375 7567
spec 7704 17 7705
subst 7687 7688 7592 7701 7706
= 7479 4955
refl 7476
law 7709
subst 7708 376 7158 7266 7710
subst 7684 7685 7592 7707 7711
refl 7478
law 7713
subst 7683 7476 7592 7712 7714
subst 7490 7646 7594 7681 7715
subst 7490 7594 7493 7645 7716
subst 7490 7493 7494 7591 7717
subst 7483 7134 337 7489 7718
* 338 1
+ 7720 7473
= 7721 7481
= 1 7469
+ 375 296
= 7724 337
imp 3638 1102
imp 3015 4667
imp 7727 89
imp 7728 89
imp 3646 7729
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
imp 3644 7743
imp 7744 89
imp 7726 7745
imp 7746 89
+ 337 376
= 7748 298
* 70 234
= 7750 112
imp 6457 7751
imp 1796 7752
imp 5022 7753
imp 7749 7754
imp 5090 7755
+ 298 338
= 7757 327
= 2698 127
imp 6585 7759
imp 2556 7760
imp 5219 7761
imp 7758 7762
imp 5193 7763
all 7764
+ 327 299
= 7766 253
imp 6721 3404
imp 1184 7768
imp 1147 7769
imp 7767 7770
imp 5329 7771
all 7772
all 7773
imp 403 1186
imp 3670 7775
imp 3015 7776
imp 3646 7777
imp 5490 7778
all 7779
all 7780
all 7781
imp 5504 1102
imp 5573 1190
imp 7784 89
imp 7785 89
imp 5549 7786
imp 7787 89
imp 7788 89
imp 5513 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 5511 7803
imp 7804 89
imp 7783 7805
imp 7806 89
imp 5060 1443
imp 3839 7808
imp 5036 7809
imp 7807 7810
all 7811
all 7812
all 7813
all 7814
= 5612 375
imp 7816 89
all 7817
imp 7818 89
imp 7819 1102
= 1104 1148
imp 7821 89
all 7822
imp 7823 89
= 1109 3805
imp 5660 1193
imp 7826 89
imp 7827 89
imp 7825 7828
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
imp 7839 89
all 7840
imp 7841 89
imp 7824 7842
imp 7843 89
imp 7820 7844
imp 7845 89
= 1033 1119
imp 5139 1444
imp 7847 7848
imp 7846 7849
all 7850
all 7851
all 7852
all 7853
all 7854
spec 1453 337 2161
spec 7855 375 7856
spec 7815 127 7857
spec 7782 296 7858
spec 7774 17 7859
spec 7765 5 7860
spec 7756 6317 7861
mp 7747 7862 2161
= 7748 1
subst 7485 7134 7143 7270 7268
= 7748 3640
refl 7724
law 7867
subst 7866 296 7275 7324 7868
subst 7864 7279 7143 7294 7869
subst 7864 7143 7134 7865 7870
subst 7864 7134 337 2161 7871
mp 7725 7863 7872
mp 1796 7873 2161
mp 1820 7874 2161
mp 6348 7875 7456
refl 7462
law 7877
subst 7723 7462 17 7876 7878
* 376 1
+ 7479 7880
= 7881 7481
= 1 7472
= 7134 337
imp 3698 3396
imp 3729 3408
imp 7886 89
imp 7887 89
imp 3015 7888
imp 7889 89
imp 7890 89
imp 3705 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
imp 3703 7905
imp 7906 89
imp 7885 7907
imp 7908 89
= 3794 299
imp 7910 89
all 7911
imp 7912 89
imp 7913 1102
= 2970 327
imp 7915 89
all 7916
imp 7917 89
= 6471 1156
imp 6496 1190
imp 7920 89
imp 7921 89
imp 3839 7922
imp 7923 89
imp 7924 89
imp 7919 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
all 7937
imp 7938 89
imp 7918 7939
imp 7940 89
imp 7914 7941
imp 7942 89
= 7136 298
* 6458 127
= 7945 112
imp 5379 7946
imp 6402 7947
imp 5022 7948
imp 7944 7949
imp 7943 7950
= 5091 1043
imp 7952 89
all 7953
imp 7954 89
imp 7955 5028
= 3794 253
imp 7957 89
all 7958
imp 7959 89
= 6598 1119
imp 6658 5066
imp 7962 89
imp 7963 89
imp 5139 7964
imp 7965 89
imp 7966 89
imp 7961 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
imp 7960 7981
imp 7982 89
imp 7956 7983
imp 7984 89
+ 299 337
= 7986 327
= 1539 127
imp 4844 7988
imp 2870 7989
imp 5219 7990
imp 7987 7991
imp 7985 7992
all 7993
= 5227 1511
imp 7995 89
all 7996
imp 7997 89
imp 7998 5096
= 5091 1035
imp 8000 89
all 8001
imp 8002 89
= 6733 1148
imp 6793 5169
imp 8005 89
imp 8006 89
imp 5275 8007
imp 8008 89
imp 8009 89
imp 8004 8010
imp 8011 89
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
imp 8003 8024
imp 8025 89
imp 7999 8026
imp 8027 89
+ 1043 298
= 8029 253
imp 7361 2699
imp 3570 8031
imp 1147 8032
imp 8030 8033
imp 8028 8034
all 8035
all 8036
= 5387 1476
imp 8038 89
all 8039
imp 8040 89
imp 8041 5232
= 5227 1156
imp 8043 89
all 8044
imp 8045 89
= 6843 1111
imp 6903 5305
imp 8048 89
imp 8049 89
imp 5436 8050
imp 8051 89
imp 8052 89
imp 8047 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
imp 8046 8067
imp 8068 89
imp 8042 8069
imp 8070 89
imp 403 3404
imp 3729 8072
imp 3015 8073
imp 3705 8074
imp 8071 8075
all 8076
all 8077
all 8078
= 5500 1157
imp 8080 89
all 8081
imp 8082 89
imp 8083 1102
= 5387 1119
imp 8085 89
all 8086
imp 8087 89
= 6953 2981
imp 5549 7016
imp 8090 89
imp 8091 89
imp 8089 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
imp 8088 8106
imp 8107 89
imp 8084 8108
imp 8109 89
imp 6496 1443
imp 3839 8111
imp 7919 8112
imp 8110 8113
all 8114
all 8115
all 8116
all 8117
spec 7855 376 7856
spec 8118 112 8119
spec 8079 234 8120
spec 8037 17 8121
spec 7994 377 8122
spec 7951 1 8123
mp 7909 8124 2161
mp 7884 8125 2161
mp 1796 8126 2161
mp 6375 8127 7424
mp 4794 8128 2161
refl 7465
law 8130
subst 7883 7465 17 8129 8131
subst 7882 17 7465 8132 7714
subst 7722 17 7462 7879 8133
subst 7475 7478 6320 7719 8134
* 5 112
* 1 8136
* 112 234
* 5 8138
* 1 8139
* 234 375
* 112 8141
* 5 8142
* 1 8143
* 5 7526
* 1 8145
* 5 127
* 1 8147
* 127 234
* 5 8149
* 1 8150
* 127 8141
* 5 8152
* 1 8153
* 127 375
* 5 8155
* 1 8156
+ 8154 8157
+ 8151 8158
+ 8148 8159
+ 8146 8160
+ 8144 8161
+ 8140 8162
+ 8137 8163
= 1 7474
+ 8144 8146
+ 8140 8166
+ 8137 8167
+ 8160 8168
* 17 8141
* 5 8170
* 375 337
* 234 8172
* 17 8173
* 5 8174
* 234 337
* 17 8176
* 5 8177
+ 8175 8178
+ 8171 8179
+ 4917 8180
* 17 127
* 5 8182
* 17 8155
* 5 8184
* 127 8172
* 17 8186
* 5 8187
* 127 337
* 17 8189
* 5 8190
+ 8188 8191
+ 8185 8192
+ 8183 8193
+ 8181 8194
= 8195 1
+ 8146 8159
+ 8144 8197
+ 8140 8198
+ 8137 8199
+ 8148 8200
+ 8191 8180
+ 8188 8202
+ 8185 8203
+ 8183 8204
+ 4917 8205
= 8206 1
+ 8148 8199
+ 8137 8208
+ 4917 8204
+ 8183 8210
+ 8183 1
= 8211 8212
= 8210 1
+ 8148 8198
+ 8140 8215
+ 4917 8203
+ 8185 8217
+ 8185 1
= 8218 8219
= 8217 1
+ 8148 8197
+ 8144 8222
+ 4917 8202
+ 8188 8224
+ 8188 1
= 8225 8226
+ 8191 1
+ 4917 8228
+ 4917 1
+ 8191 8230
= 8229 8231
* 17 7526
+ 8233 8
+ 8233 1
+ 5 8235
= 8234 8236
all 8237
spec 34 8148 2161
spec 8238 8146 8239
spec 8232 8159 8240
refl 8223
law 8242
subst 8227 8222 8161 8241 8243
+ 4917 8226
+ 8188 8230
= 8245 8246
spec 8238 8144 8239
spec 8247 8197 8248
subst 8221 8223 8162 8244 8249
refl 8216
law 8251
subst 8220 8215 8162 8250 8252
+ 4917 8219
+ 8185 8230
= 8254 8255
spec 8238 8140 8239
spec 8256 8198 8257
subst 8214 8216 8163 8253 8258
refl 8209
law 8260
subst 8213 8208 8163 8259 8261
+ 4917 8212
+ 8183 8230
= 8263 8264
spec 8238 8137 8239
spec 8265 8199 8266
subst 8207 8209 8164 8262 8267
+ 8159 8168
+ 8148 8269
+ 8180 8194
+ 4917 8271
= 8272 8230
= 8271 1
+ 8146 8158
+ 8144 8275
+ 8140 8276
+ 8137 8277
+ 8151 8278
+ 8191 8179
+ 8188 8280
+ 8185 8281
+ 8183 8282
+ 8171 8283
= 8284 1
+ 8151 8277
+ 8137 8286
+ 8171 8282
+ 8183 8288
= 8289 8212
= 8288 1
+ 8151 8276
+ 8140 8292
+ 8171 8281
+ 8185 8294
= 8295 8219
= 8294 1
+ 8151 8275
+ 8144 8298
+ 8171 8280
+ 8188 8300
= 8301 8226
+ 8171 8228
+ 8171 1
+ 8191 8304
= 8303 8305
* 112 8172
* 17 8307
+ 8308 8
+ 8308 1
+ 5 8310
= 8309 8311
all 8312
spec 34 8151 2161
spec 8313 8146 8314
spec 8306 8158 8315
refl 8299
law 8317
subst 8302 8298 8197 8316 8318
+ 8171 8226
+ 8188 8304
= 8320 8321
spec 8313 8144 8314
spec 8322 8275 8323
subst 8297 8299 8198 8319 8324
refl 8293
law 8326
subst 8296 8292 8198 8325 8327
+ 8171 8219
+ 8185 8304
= 8329 8330
spec 8313 8140 8314
spec 8331 8276 8332
subst 8291 8293 8199 8328 8333
refl 8287
law 8335
subst 8290 8286 8199 8334 8336
+ 8171 8212
+ 8183 8304
= 8338 8339
spec 8313 8137 8314
spec 8340 8277 8341
subst 8285 8287 8200 8337 8342
+ 8158 8168
+ 8151 8344
+ 8179 8194
+ 8171 8346
= 8347 8304
= 8346 1
+ 8146 8157
+ 8144 8350
+ 8140 8351
+ 8137 8352
+ 8154 8353
+ 8191 8178
+ 8188 8355
+ 8185 8356
+ 8183 8357
+ 8175 8358
= 8359 1
+ 8154 8352
+ 8137 8361
+ 8175 8357
+ 8183 8363
= 8364 8212
= 8363 1
+ 8154 8351
+ 8140 8367
+ 8175 8356
+ 8185 8369
= 8370 8219
= 8369 1
+ 8154 8350
+ 8144 8373
+ 8175 8355
+ 8188 8375
= 8376 8226
+ 8175 8228
+ 8175 1
+ 8191 8379
= 8378 8380
* 337 298
* 375 8382
* 112 8383
* 17 8384
+ 8385 8
+ 8385 1
+ 5 8387
= 8386 8388
all 8389
spec 34 8154 2161
spec 8390 8146 8391
spec 8381 8157 8392
refl 8374
law 8394
subst 8377 8373 8275 8393 8395
+ 8175 8226
+ 8188 8379
= 8397 8398
spec 8390 8144 8391
spec 8399 8350 8400
subst 8372 8374 8276 8396 8401
refl 8368
law 8403
subst 8371 8367 8276 8402 8404
+ 8175 8219
+ 8185 8379
= 8406 8407
spec 8390 8140 8391
spec 8408 8351 8409
subst 8366 8368 8277 8405 8410
refl 8362
law 8412
subst 8365 8361 8277 8411 8413
+ 8175 8212
+ 8183 8379
= 8415 8416
spec 8390 8137 8391
spec 8417 8352 8418
subst 8360 8362 8278 8414 8419
+ 8157 8168
+ 8154 8421
+ 8178 8194
+ 8175 8423
= 8424 8379
= 8423 1
+ 8157 8167
+ 8137 8427
+ 8178 8193
+ 8183 8429
= 8430 8212
= 8429 1
+ 8157 8166
+ 8140 8433
+ 8178 8192
+ 8185 8435
= 8436 8219
= 8435 1
+ 8157 8146
+ 8144 8439
+ 8178 8191
+ 8188 8441
= 8442 8226
+ 8178 1
+ 1 8178
= 8444 8445
spec 15 8157 2161
spec 8446 8146 8447
refl 8440
law 8449
subst 8443 8439 8350 8448 8450
+ 8178 8226
+ 8188 8444
= 8452 8453
* 375 298
* 112 8455
* 17 8456
+ 8457 8
+ 8457 1
+ 5 8459
= 8458 8460
all 8461
spec 34 8157 2161
spec 8462 8144 8463
spec 8454 8146 8464
subst 8438 8440 8351 8451 8465
refl 8434
law 8467
subst 8437 8433 8351 8466 8468
+ 8178 8219
+ 8185 8444
= 8470 8471
spec 8462 8140 8463
spec 8472 8166 8473
subst 8432 8434 8352 8469 8474
refl 8428
law 8476
subst 8431 8427 8352 8475 8477
+ 8178 8212
+ 8183 8444
= 8479 8480
spec 8462 8137 8463
spec 8481 8167 8482
subst 8426 8428 8353 8478 8483
refl 8422
law 8485
subst 8425 8421 8353 8484 8486
+ 8179 1
+ 8175 8444
= 8488 8489
+ 8385 5
+ 8491 1
= 8492 8386
all 8493
spec 23 8154 2161
spec 8494 8157 8495
spec 8490 8168 8496
subst 8349 8422 8354 8487 8497
subst 8349 8354 8278 8420 8498
refl 8345
law 8500
subst 8348 8344 8278 8499 8501
+ 8180 1
+ 8171 8488
= 8503 8504
+ 8308 5
+ 8506 1
= 8507 8309
all 8508
spec 23 8151 2161
spec 8509 8158 8510
spec 8505 8168 8511
subst 8274 8345 8279 8502 8512
subst 8274 8279 8200 8343 8513
refl 8270
law 8515
subst 8273 8269 8200 8514 8516
+ 8181 1
+ 4917 8503
= 8518 8519
+ 8233 5
+ 8521 1
= 8522 8234
all 8523
spec 23 8148 2161
spec 8524 8159 8525
spec 8520 8168 8526
subst 8196 8270 8201 8517 8527
subst 8196 8201 8164 8268 8528
+ 8160 7466
+ 8181 7473
= 8531 8518
= 7473 1
+ 8137 8146
* 7275 8534
+ 8183 8191
* 7158 8536
= 8537 1
+ 8140 8144
+ 8534 8539
+ 8185 8188
+ 8536 8541
= 8542 1
+ 8146 8539
+ 8137 8544
+ 8191 8541
+ 8183 8546
= 8547 8212
= 8546 1
+ 8146 8144
+ 8140 8550
+ 8191 8188
+ 8185 8552
= 8553 8219
+ 1 8191
= 8228 8555
spec 15 8146 2161
spec 8556 8144 8557
refl 8551
law 8559
subst 8554 8550 8166 8558 8560
+ 8191 8219
+ 8185 8228
= 8562 8563
* 234 298
* 112 8565
* 17 8566
+ 8567 8
+ 8567 1
+ 5 8569
= 8568 8570
all 8571
spec 34 8146 2161
spec 8572 8140 8573
spec 8564 8144 8574
subst 8549 8551 8167 8561 8575
refl 8545
law 8577
subst 8548 8544 8167 8576 8578
+ 8536 1
+ 8183 8228
= 8580 8581
* 17 8138
+ 8583 5
+ 8584 1
+ 8583 8
= 8585 8586
all 8587
spec 23 8137 2161
spec 8588 8146 8589
spec 8582 8539 8590
subst 8543 8545 8168 8579 8591
* 51 8534
* 234 8534
+ 8593 8594
* 51 8536
* 375 8536
+ 8596 8597
= 8598 1
+ 8534 8594
+ 8536 8597
= 8601 8580
= 8597 1
* 234 8137
* 234 8146
+ 8604 8605
* 375 8183
* 375 8191
+ 8607 8608
= 8609 1
+ 8140 8605
+ 8185 8608
= 8612 8219
= 8608 1
* 234 8145
* 1 8615
* 375 8190
* 5 8617
= 8618 59
= 8617 1
* 234 7526
* 5 8621
* 375 8189
* 17 8623
= 8624 70
= 8623 1
* 8138 375
* 8155 1
* 127 4904
= 8628 8629
* 4951 1
* 234 59
= 8631 8632
all 8633
spec 86 112 2161
spec 8634 234 8635
spec 8630 375 8636
* 234 112
* 8638 375
* 375 127
* 8640 337
= 8641 5984
spec 4932 112 4933
refl 8639
law 8644
subst 8642 8638 8138 8643 8645
= 1 8641
* 8640 1
* 127 1
* 375 8649
= 8648 8650
spec 4969 112 4970
spec 8651 375 8652
subst 8647 8639 8621 8653 8645
subst 8626 8639 8627 8646 8654
subst 8626 8627 8142 8637 8655
refl 8622
law 8657
subst 8625 8621 8142 8656 8658
* 4938 7526
spec 4943 7526 4949
* 4951 7526
* 4953 8189
* 1 8189
= 8663 8664
refl 8662
law 8666
subst 8665 4951 4938 4957 8667
= 1 8663
spec 4964 7526 4971
subst 8669 8662 8615 8670 8667
subst 8620 8662 8660 8668 8671
subst 8620 8660 8622 8661 8672
subst 8620 8622 8143 8659 8673
refl 8616
law 8675
subst 8619 8615 8143 8674 8676
* 1 234
* 8678 8145
* 6004 1
* 5 4904
= 8680 8681
spec 86 1 2161
spec 85 234 8683
spec 8682 8145 8684
* 234 1
* 8686 8145
* 6012 8190
* 1 8190
= 8688 8689
spec 4932 1 4933
refl 8687
law 8692
subst 8690 8686 8678 8691 8693
= 1 8688
* 6012 1
* 375 59
= 8696 8697
spec 4969 1 4970
spec 8698 8145 8699
subst 8695 8687 8605 8700 8693
subst 8614 8687 8679 8694 8701
subst 8614 8679 8616 8685 8702
subst 8614 8616 8144 8677 8703
refl 8611
law 8705
subst 8613 8605 8144 8704 8706
+ 1 8608
= 8609 8708
= 8607 1
* 234 8136
* 1 8711
* 375 8182
* 5 8713
= 8714 59
= 8713 1
* 5 8638
* 17 8640
= 8718 70
refl 8717
law 8720
subst 8719 8638 8138 8643 8721
* 4938 112
spec 4943 112 4949
* 4951 112
* 4953 127
* 1 127
= 8726 8727
refl 8725
law 8729
subst 8728 4951 4938 4957 8730
= 1 8726
spec 4964 112 4971
subst 8732 8725 8711 8733 8730
subst 8716 8725 8723 8731 8734
subst 8716 8723 8717 8724 8735
subst 8716 8717 8139 8722 8736
refl 8712
law 8738
subst 8715 8711 8139 8737 8739
* 8678 8136
spec 8682 8136 8684
* 8686 8136
* 6012 8182
* 1 8182
= 8744 8745
refl 8743
law 8747
subst 8746 8686 8678 8691 8748
= 1 8744
spec 8698 8136 8699
subst 8750 8743 8604 8751 8748
subst 8710 8743 8741 8749 8752
subst 8710 8741 8712 8742 8753
subst 8710 8712 8140 8740 8754
refl 8606
law 8756
subst 8709 8604 8140 8755 8757
subst 8610 8611 8539 8707 8758
* 375 8212
+ 8607 4904
= 8760 8761
* 337 8
+ 4965 4903
= 8763 8764
all 8765
spec 74 234 2161
spec 8766 8137 8767
spec 8762 8146 8768
subst 8603 8606 8539 8759 8769
refl 8600
law 8771
subst 8602 8594 8539 8770 8772
+ 1 8597
= 8598 8774
= 8596 1
* 51 8137
* 51 8146
+ 8777 8778
* 51 8183
* 51 8191
+ 8780 8781
= 8782 1
+ 8137 8778
+ 8183 8781
= 8785 8212
spec 56 8146 2161
refl 8784
law 8788
subst 8786 8778 8146 8787 8789
+ 1 8781
= 8782 8791
spec 56 8137 2161
refl 8779
law 8794
subst 8792 8777 8137 8793 8795
subst 8783 8784 8534 8790 8796
* 51 8212
+ 8780 55
= 8798 8799
* 51 8
+ 238 55
= 8801 8802
all 8803
spec 74 51 2161
spec 8804 8137 8805
spec 8800 8146 8806
subst 8776 8779 8534 8797 8807
refl 8595
law 8809
subst 8775 8593 8534 8808 8810
subst 8599 8600 8540 8773 8811
spec 7670 8534 7671
subst 8538 8595 8540 8812 8813
subst 8538 8540 8168 8592 8814
* 7275 7465
* 7158 7472
= 8817 7668
= 7472 1
* 1 6004
+ 64 8820
* 8821 112
* 5 6006
+ 4921 8823
* 8824 127
= 8825 1
* 64 112
* 8820 112
+ 8827 8828
* 4921 127
* 8823 127
+ 8830 8831
= 8832 1
+ 8137 8828
+ 8183 8831
= 8835 8212
= 8831 1
* 6004 112
* 1 8838
* 6006 127
* 5 8840
= 8841 59
= 8840 1
* 5 4928
* 337 127
* 17 8845
= 8846 70
spec 5998 112 5999
refl 8844
law 8849
subst 8847 4928 7526 8848 8850
spec 6009 112 6010
subst 8843 8844 8145 8851 8852
refl 8839
law 8854
subst 8842 8838 8145 8853 8855
* 8823 1
* 5 6007
= 8857 8858
spec 85 6004 8683
spec 8859 112 8860
subst 8837 8839 8146 8856 8861
refl 8834
law 8863
subst 8836 8828 8146 8862 8864
+ 1 8831
= 8832 8866
* 4921 1
* 5 70
= 8868 8869
spec 85 5 8683
spec 8870 112 8871
refl 8829
law 8873
subst 8867 8827 8137 8872 8874
subst 8833 8834 8534 8865 8875
* 8824 1
+ 8868 8857
= 8877 8878
+ 4923 5
* 8880 1
+ 4987 59
= 8881 8882
all 8883
spec 80 64 2161
spec 8884 8820 8885
spec 8879 112 8886
subst 8826 8829 8534 8876 8887
= 7472 8727
= 7471 1
+ 5 6004
* 8891 1
+ 17 6006
* 8893 5
= 8894 1
+ 59 8680
* 6006 5
+ 69 8897
= 8898 1
+ 64 8680
+ 4921 8897
+ 4921 1
= 8901 8902
= 8897 1
* 5 4931
* 5 337
* 17 8906
= 8907 1
* 64 375
spec 8870 375 8871
* 69 337
= 8911 5984
* 1 17
= 70 8913
spec 66 5 2161
spec 8914 1 8915
refl 2698
law 8917
subst 8912 59 64 8916 8918
= 1 8911
spec 4947 1 4948
spec 84 375 8921
subst 8920 2698 8905 8922 8918
subst 8908 2698 8909 8919 8923
subst 8908 8909 8820 8910 8924
* 17 4965
= 8926 70
spec 5998 1 5999
refl 8681
law 8929
subst 8927 4904 4931 8928 8930
spec 6009 1 6010
subst 8904 8681 8905 8931 8932
subst 8904 8905 8820 8925 8933
refl 8900
law 8935
subst 8903 8680 8820 8934 8936
+ 1 8897
= 8898 8938
refl 8896
law 8940
subst 8939 59 64 8916 8941
subst 8899 8900 8821 8937 8942
* 8893 1
+ 70 6007
= 8944 8945
* 135 1
+ 478 59
= 8947 8948
all 8949
spec 80 5 2161
spec 8950 6004 8951
spec 8946 1 8952
subst 8895 8896 8821 8943 8953
= 7471 64
= 6320 1
* 7158 5
* 7229 17
= 8958 1
+ 238 6012
+ 7502 6014
= 8961 1
+ 5 6012
+ 17 6014
= 8964 25
refl 8963
law 8966
subst 8965 6012 6004 6017 8967
+ 1 6014
= 8961 8969
spec 56 5 2161
refl 8960
law 8972
subst 8970 238 5 8971 8973
subst 8962 8963 8891 8968 8974
spec 7704 5 7705
subst 8959 8960 8891 8975 8976
= 6320 8913
refl 377
law 8979
subst 8978 376 7158 7266 8980
subst 8956 8957 8891 8977 8981
refl 7464
law 8983
subst 8955 377 8891 8982 8984
subst 8890 8892 8821 8954 8985
subst 8889 7464 8821 8986 8131
subst 8819 8822 8534 8888 8987
refl 8816
law 8989
subst 8818 7465 8534 8988 8990
* 1 7472
= 7473 8992
refl 7466
law 8994
subst 8993 296 7275 7324 8995
subst 8533 8816 8535 8991 8996
subst 8533 8535 8168 8815 8997
refl 8530
law 8999
subst 8532 7466 8168 8998 9000
+ 1 7473
= 7474 9002
= 7470 1
+ 8148 8151
* 7158 9005
+ 4917 8171
* 7229 9007
= 9008 1
+ 9005 8158
+ 9007 1
+ 4917 8304
= 9011 9012
spec 8524 8151 8525
spec 9013 8158 9014
* 51 9005
* 375 9005
+ 9016 9017
* 51 9007
* 337 9007
+ 9019 9020
= 9021 1
+ 9005 9017
+ 9007 9020
= 9024 9011
= 9020 1
+ 8157 8154
spec 8446 8154 8447
* 375 8148
* 375 8151
+ 9029 9030
* 337 4917
* 337 8171
+ 9032 9033
= 9034 1
+ 8157 9030
+ 8178 9033
= 9037 8444
= 9033 1
* 375 8150
* 1 9040
* 337 8170
* 5 9042
= 9043 59
= 9042 1
* 375 8149
* 5 9046
* 337 8141
* 17 9048
= 9049 70
= 9048 1
* 375 234
* 127 9052
* 337 375
* 234 9054
= 9055 8686
spec 5998 234 5999
refl 9053
law 9058
subst 9056 9052 8141 9057 9059
* 8155 234
* 8176 1
* 234 4903
= 9062 9063
all 8698
spec 86 127 2161
spec 9065 375 9066
spec 9064 234 9067
* 8640 234
* 337 234
* 9070 375
= 9071 4931
spec 5998 127 5999
refl 9069
law 9074
subst 9072 8640 8155 9073 9075
= 1 9071
* 9070 1
* 337 8686
= 9078 9079
spec 6029 127 6030
spec 9080 234 9081
subst 9077 9069 9046 9082 9075
subst 9051 9069 9061 9076 9083
subst 9051 9061 9053 9068 9084
subst 9051 9053 8152 9060 9085
refl 9047
law 9087
subst 9050 9046 8152 9086 9088
* 6004 8149
spec 6009 8149 6010
* 6012 8149
* 6014 8141
* 1 8141
= 9093 9094
refl 9092
law 9096
subst 9095 6012 6004 6017 9097
= 1 9093
spec 6024 8149 6031
subst 9099 9092 9040 9100 9097
subst 9045 9092 9090 9098 9101
subst 9045 9090 9047 9091 9102
subst 9045 9047 8153 9089 9103
refl 9041
law 9105
subst 9044 9040 8153 9104 9106
* 4931 8150
* 8906 1
* 5 4903
= 9109 9110
spec 85 375 8683
spec 9111 8150 9112
* 4904 8150
* 4965 8170
* 1 8170
= 9115 9116
refl 9114
law 9118
subst 9117 4904 4931 8928 9119
= 1 9115
spec 6029 1 6030
spec 4968 8150 9122
subst 9121 9114 9030 9123 9119
subst 9039 9114 9108 9120 9124
subst 9039 9108 9041 9113 9125
subst 9039 9041 8154 9107 9126
refl 9036
law 9128
subst 9038 9030 8154 9127 9129
+ 1 9033
= 9034 9131
= 9032 1
* 375 8147
* 1 9134
* 337 4916
* 5 9136
= 9137 59
= 9136 1
* 5 8640
* 17 9070
= 9141 70
refl 9140
law 9143
subst 9142 8640 8155 9073 9144
* 6004 127
spec 6009 127 6010
* 6012 127
* 6014 234
= 9149 8678
refl 9148
law 9151
subst 9150 6012 6004 6017 9152
= 1 9149
spec 6024 127 6031
subst 9154 9148 9134 9155 9152
subst 9139 9148 9146 9153 9156
subst 9139 9146 9140 9147 9157
subst 9139 9140 8156 9145 9158
refl 9135
law 9160
subst 9138 9134 8156 9159 9161
* 4931 8147
spec 9111 8147 9112
* 4904 8147
* 4965 4916
* 1 4916
= 9166 9167
refl 9165
law 9169
subst 9168 4904 4931 8928 9170
= 1 9166
spec 4968 8147 9122
subst 9172 9165 9029 9173 9170
subst 9133 9165 9163 9171 9174
subst 9133 9163 9135 9164 9175
subst 9133 9135 8157 9162 9176
refl 9031
law 9178
subst 9132 9029 8157 9177 9179
subst 9035 9036 9027 9130 9180
* 337 8230
+ 9032 4903
= 9182 9183
* 298 8
* 298 1
+ 6025 9186
= 9185 9187
all 9188
spec 74 375 2161
spec 9189 8148 9190
spec 9184 8151 9191
subst 9026 9031 9027 9181 9192
subst 9026 9027 8158 9028 9193
refl 9023
law 9195
subst 9025 9017 8158 9194 9196
+ 1 9020
= 9021 9198
= 9019 1
* 51 8148
* 51 8151
+ 9201 9202
* 51 4917
* 51 8171
+ 9204 9205
= 9206 1
+ 8148 9202
+ 4917 9205
= 9209 8230
spec 56 8151 2161
refl 9208
law 9212
subst 9210 9202 8151 9211 9213
+ 1 9205
= 9206 9215
spec 56 8148 2161
refl 9203
law 9218
subst 9216 9201 8148 9217 9219
subst 9207 9208 9005 9214 9220
* 51 8230
+ 9204 55
= 9222 9223
spec 8804 8148 8805
spec 9224 8151 9225
subst 9200 9203 9005 9221 9226
refl 9018
law 9228
subst 9199 9016 9005 9227 9229
subst 9022 9023 9010 9197 9230
spec 7704 9005 7705
subst 9009 9018 9010 9231 9232
subst 9009 9010 8160 9015 9233
* 7158 7462
* 7229 7469
= 9236 7702
= 7469 1
* 1 4938
+ 64 9239
* 9240 127
+ 4921 5980
* 9242 234
= 9243 1
* 64 127
* 9239 127
+ 9245 9246
* 5980 234
+ 4986 9248
= 9249 1
+ 8148 9246
+ 4917 9248
= 9252 8230
= 9248 1
* 4938 127
* 1 9255
* 4940 234
* 5 9257
= 9258 59
= 9257 1
* 234 127
* 5 9261
* 17 9052
= 9263 70
spec 4932 127 4933
refl 9262
law 9266
subst 9264 9261 8149 9265 9267
spec 4943 127 4949
subst 9260 9262 8150 9268 9269
refl 9256
law 9271
subst 9259 9255 8150 9270 9272
* 5980 1
* 5 4941
= 9274 9275
spec 85 4938 8683
spec 9276 127 9277
subst 9254 9256 8151 9273 9278
refl 9251
law 9280
subst 9253 9246 8151 9279 9281
+ 1 9248
= 9249 9283
spec 8870 127 8871
refl 9247
law 9286
subst 9284 9245 8148 9285 9287
subst 9250 9251 9005 9282 9288
* 9242 1
+ 8868 9274
= 9290 9291
spec 8884 9239 8885
spec 9292 127 9293
subst 9244 9247 9005 9289 9294
= 7469 8678
= 7468 1
+ 1 8678
* 5 9298
* 17 8891
= 9300 1
* 5 8678
+ 59 9302
* 17 6004
+ 69 9304
= 9305 1
+ 64 9302
+ 4921 9304
= 9308 8902
= 9304 1
* 64 234
spec 8870 234 8871
= 4908 4931
refl 1539
law 9314
subst 9313 59 64 8916 9315
= 1 4908
spec 84 234 8921
subst 9317 1539 9302 9318 9315
subst 9310 1539 9311 9316 9319
subst 9310 9311 9239 9312 9320
refl 9307
law 9322
subst 9309 9302 9239 9321 9323
+ 1 9304
= 9305 9325
refl 9303
law 9327
subst 9326 59 64 8916 9328
subst 9306 9307 9240 9324 9329
* 112 8
+ 148 478
= 9331 9332
all 9333
spec 74 5 2161
spec 9334 1 9335
spec 72 8678 9336
subst 9301 9303 9240 9330 9337
= 7468 70
= 377 1
* 7275 1
= 8957 1
+ 55 8686
= 8960 1
+ 1 8686
= 8963 8
refl 9345
law 9347
subst 9346 8686 8678 8691 9348
+ 1 6012
= 8960 9350
spec 56 1 2161
refl 9343
law 9353
subst 9351 55 1 9352 9354
subst 9344 9345 9298 9349 9355
spec 7670 1 7671
subst 9342 9343 9298 9356 9357
= 377 64
refl 6317
law 9360
subst 9359 296 7275 7324 9361
subst 9340 9341 9298 9358 9362
refl 7461
law 9364
subst 9339 6317 9298 9363 9365
subst 9297 9299 9240 9338 9366
subst 9296 7461 9240 9367 7878
subst 9238 9241 9005 9295 9368
refl 9235
law 9370
subst 9237 7462 9005 9369 9371
* 1 7469
= 7470 9373
refl 7463
law 9375
subst 9374 376 7158 7266 9376
subst 9004 9235 9006 9372 9377
subst 9004 9006 8160 9234 9378
refl 7467
law 9380
subst 9003 7463 8160 9379 9381
subst 7475 8530 8169 9001 9382
subst 7475 8169 8164 8529 9383
subst 8165 7467 8164 9384 9381
* 5 8141
* 1 9386
+ 9387 8820
+ 9239 9388
+ 64 9389
+ 112 127
* 9390 9391
* 17 8172
* 5 9393
+ 9394 8823
+ 5980 9395
+ 4921 9396
+ 127 234
* 9397 9398
= 9399 1
+ 8137 8148
+ 9401 8199
+ 8183 4917
+ 9403 8204
= 9404 1
+ 9403 1
= 9406 8264
spec 8588 8148 8589
spec 9407 8199 9408
subst 9405 8209 8164 8262 9409
* 64 9391
* 9389 9391
+ 9411 9412
* 4921 9398
* 9396 9398
+ 9414 9415
= 9416 1
+ 9401 9412
+ 9403 9415
= 9419 9406
= 9415 1
+ 8140 8151
+ 9422 8276
+ 8185 8171
+ 9424 8281
= 9425 1
+ 9424 1
= 9427 8330
* 112 8176
* 17 9429
+ 9430 5
+ 9431 1
+ 9430 8
= 9432 9433
all 9434
spec 23 8140 2161
spec 9435 8151 9436
spec 9428 8276 9437
subst 9426 8293 8199 8328 9438
* 9239 9391
* 9388 9391
+ 9440 9441
* 5980 9398
* 9395 9398
+ 9443 9444
= 9445 1
+ 9422 9441
+ 9424 9444
= 9448 9427
= 9444 1
+ 8144 8154
+ 9451 8350
+ 8188 8175
+ 9453 8355
= 9454 1
+ 9453 1
= 9456 8398
* 234 8382
* 112 9458
* 17 9459
+ 9460 5
+ 9461 1
+ 9460 8
= 9462 9463
all 9464
spec 23 8144 2161
spec 9465 8154 9466
spec 9457 8350 9467
subst 9455 8374 8276 8396 9468
* 9387 9391
* 8820 9391
+ 9470 9471
* 9394 9398
* 8823 9398
+ 9473 9474
= 9475 1
+ 9451 9471
+ 9453 9474
= 9478 9456
= 9474 1
* 8820 127
+ 8828 9481
* 8823 234
+ 8831 9483
= 9484 1
+ 8146 9481
+ 8191 9483
= 9487 8228
= 9483 1
* 1 9146
* 6006 234
* 5 9491
= 9492 59
= 9491 1
subst 9494 9140 8156 9145 9147
refl 9490
law 9496
subst 9493 9146 8156 9495 9497
spec 8859 127 8860
subst 9489 9490 8157 9498 9499
refl 9486
law 9501
subst 9488 9481 8157 9500 9502
+ 1 9483
= 9484 9504
refl 9482
law 9506
subst 9505 8828 8146 8862 9507
subst 9485 9486 8350 9503 9508
* 8823 128
+ 8831 8857
= 9510 9511
* 112 298
* 17 9513
* 9514 8
* 9514 5
* 9514 1
+ 9516 9517
= 9515 9518
all 9519
spec 74 8820 2161
spec 9520 112 9521
spec 9512 127 9522
subst 9480 9482 8350 9509 9523
refl 9477
law 9525
subst 9479 9471 8350 9524 9526
+ 1 9474
= 9475 9528
= 9473 1
* 9387 112
* 9387 127
+ 9531 9532
* 9394 127
* 9394 234
+ 9534 9535
= 9536 1
+ 8144 9532
+ 8188 9535
= 9539 8226
= 9535 1
* 9386 127
* 1 9542
* 9393 234
* 5 9544
= 9545 59
= 9544 1
* 8141 127
* 5 9548
* 8172 234
* 17 9550
= 9551 70
= 9550 1
* 234 8155
* 375 8176
= 9555 1
* 8149 375
* 8141 1
* 234 4904
= 9558 9559
spec 9065 234 9066
spec 9560 375 9561
* 9261 375
* 9052 337
= 9564 5984
refl 9563
law 9566
subst 9565 9261 8149 9265 9567
= 1 9564
* 9052 1
* 375 8686
= 9570 9571
spec 4969 127 4970
spec 9572 375 9573
subst 9569 9563 9554 9574 9567
subst 9556 9563 9557 9568 9575
subst 9556 9557 8152 9562 9576
* 234 8640
* 375 9070
= 9579 4904
refl 9578
law 9581
subst 9580 8640 8155 9073 9582
* 8172 1
* 375 4903
= 9584 9585
spec 4969 375 4970
spec 9586 127 9587
subst 9553 9578 9554 9583 9588
subst 9553 9554 8152 9577 9589
refl 9549
law 9591
subst 9552 9548 8152 9590 9592
* 9393 1
* 17 9584
= 9594 9595
spec 4947 8141 4948
spec 9596 127 9597
subst 9547 9549 8153 9593 9598
refl 9543
law 9600
subst 9546 9542 8153 9599 9601
* 9394 1
* 5 9594
= 9603 9604
spec 85 9386 8683
spec 9605 127 9606
subst 9541 9543 8154 9602 9607
refl 9538
law 9609
subst 9540 9532 8154 9608 9610
+ 1 9535
= 9536 9612
= 9534 1
* 9386 112
* 1 9615
* 9393 127
* 5 9617
= 9618 59
= 9617 1
* 8141 112
* 5 9621
* 8172 127
* 17 9623
= 9624 70
= 9623 1
* 234 4928
* 375 8845
= 9628 4904
refl 9627
law 9630
subst 9629 4928 7526 8848 9631
spec 9586 112 9587
subst 9626 9627 8621 9632 9633
subst 9626 8621 8142 8656 9634
refl 9622
law 9636
subst 9625 9621 8142 9635 9637
spec 9596 112 9597
subst 9620 9622 8143 9638 9639
refl 9616
law 9641
subst 9619 9615 8143 9640 9642
spec 9605 112 9606
subst 9614 9616 8144 9643 9644
refl 9533
law 9646
subst 9613 9531 8144 9645 9647
subst 9537 9538 9451 9611 9648
* 9394 128
+ 9534 9603
= 9650 9651
* 112 8382
* 17 9653
* 9654 8
* 9654 5
* 9654 1
+ 9656 9657
= 9655 9658
all 9659
spec 74 9387 2161
spec 9660 112 9661
spec 9652 127 9662
subst 9530 9533 9451 9649 9663
refl 9472
law 9665
subst 9529 9470 9451 9664 9666
subst 9476 9477 9452 9527 9667
* 9395 1
+ 9603 8857
= 9669 9670
+ 9654 5
* 9672 1
+ 9657 59
= 9673 9674
all 9675
spec 80 9387 2161
spec 9676 8820 9677
spec 9671 9391 9678
subst 9450 9472 9452 9668 9679
subst 9450 9452 8276 9469 9680
refl 9447
law 9682
subst 9449 9441 8276 9681 9683
+ 1 9444
= 9445 9685
= 9443 1
* 9239 112
+ 9688 9246
* 5980 127
+ 9690 9248
= 9691 1
+ 8140 9246
+ 8185 9248
= 9694 8219
refl 9693
law 9696
subst 9695 9246 8151 9279 9697
= 9691 9283
= 9690 1
* 1 8723
* 4940 127
* 5 9702
= 9703 59
= 9702 1
subst 9705 8717 8139 8722 8724
refl 9701
law 9707
subst 9704 8723 8139 9706 9708
spec 9276 112 9277
subst 9700 9701 8140 9709 9710
refl 9689
law 9712
subst 9699 9688 8140 9711 9713
subst 9692 9693 9422 9698 9714
* 5980 128
+ 9690 9274
= 9716 9717
* 17 7595
* 9719 8
* 9719 5
* 9719 1
+ 9721 9722
= 9720 9723
all 9724
spec 74 9239 2161
spec 9725 112 9726
spec 9718 127 9727
subst 9687 9689 9422 9715 9728
refl 9442
law 9730
subst 9686 9440 9422 9729 9731
subst 9446 9447 9423 9684 9732
* 9396 1
+ 9274 9669
= 9734 9735
+ 9719 5
* 9737 1
+ 9722 59
= 9738 9739
all 9740
spec 80 9239 2161
spec 9741 9388 9742
spec 9736 9391 9743
subst 9421 9442 9423 9733 9744
subst 9421 9423 8199 9439 9745
refl 9418
law 9747
subst 9420 9412 8199 9746 9748
+ 1 9415
= 9416 9750
= 9414 1
+ 8827 9245
+ 8830 4986
= 9754 1
+ 8137 9245
+ 8183 4986
= 9757 8212
refl 9756
law 9759
subst 9758 9245 8148 9285 9760
+ 1 4986
= 9754 9762
refl 9753
law 9764
subst 9763 8827 8137 8872 9765
subst 9755 9756 9401 9761 9766
* 4921 128
+ 8830 8868
= 9768 9769
* 4923 8
* 4923 5
+ 9772 4987
= 9771 9773
all 9774
spec 74 64 2161
spec 9775 112 9776
spec 9770 127 9777
subst 9752 9753 9401 9767 9778
refl 9413
law 9780
subst 9751 9411 9401 9779 9781
subst 9417 9418 9402 9749 9782
* 9397 1
+ 8868 9734
= 9784 9785
spec 8884 9389 8885
spec 9786 9391 9787
subst 9400 9413 9402 9783 9788
subst 9400 9402 8164 9410 9789
* 9390 233
* 9397 1686
= 9792 9784
+ 1 234
= 2490 9794
spec 15 127 2161
spec 9795 112 9796
refl 9791
law 9798
subst 9793 233 9391 9797 9799
* 1 1686
= 7459 9801
= 7458 1
* 8891 9298
* 8893 8891
= 9805 1
+ 9240 9388
+ 9242 1
+ 5980 1
+ 4921 9809
= 9808 9810
+ 8880 1
+ 4923 8
= 9812 9813
all 9814
spec 23 64 2161
spec 9815 9239 9816
spec 9811 9388 9817
* 6004 9298
+ 9299 9819
* 6006 8891
+ 9300 9821
= 9822 1
+ 9240 9819
+ 9242 9821
= 9825 9808
= 9821 1
+ 8820 9387
+ 8823 1
+ 1 8823
= 9829 9830
spec 15 8820 2161
spec 9831 9387 9832
* 6004 8678
+ 8680 9834
* 6006 6004
+ 8897 9836
= 9837 1
+ 8820 9834
+ 8823 9836
= 9840 9829
= 9836 1
* 5 9094
* 5 8172
* 17 9844
= 9845 1
* 64 8141
spec 8870 8141 8871
* 59 8141
* 69 8172
* 1 8172
= 9850 9851
refl 9849
law 9853
subst 9852 59 64 8916 9854
= 1 9850
spec 84 8141 8921
subst 9856 9849 9843 9857 9854
subst 9846 9849 9847 9855 9858
subst 9846 9847 9387 9848 9859
* 375 8678
* 5 9861
* 337 6004
* 17 9863
= 9864 70
= 9863 1
* 1 9052
* 5 9054
= 9868 59
refl 9867
law 9870
subst 9869 9052 8141 9057 9871
* 4931 234
spec 9111 234 9112
* 4904 234
* 4965 375
= 9876 4931
refl 9875
law 9878
subst 9877 4904 4931 8928 9879
= 1 9876
spec 4968 234 9122
subst 9881 9875 9861 9882 9879
subst 9866 9875 9873 9880 9883
subst 9866 9873 9867 9874 9884
subst 9866 9867 9094 9872 9885
refl 9862
law 9887
subst 9865 9861 9094 9886 9888
spec 6009 8678 6010
subst 9842 9862 9843 9889 9890
subst 9842 9843 9387 9860 9891
refl 9839
law 9893
subst 9841 9834 9387 9892 9894
+ 1 9836
= 9837 9896
refl 9835
law 9898
subst 9897 8680 8820 8934 9899
subst 9838 9839 9828 9895 9900
* 6006 8
+ 8897 6007
= 9902 9903
* 9513 8
* 9513 5
* 9513 1
+ 9906 9907
= 9905 9908
all 9909
spec 74 6004 2161
spec 9910 1 9911
spec 9904 8678 9912
subst 9827 9835 9828 9901 9913
subst 9827 9828 9388 9833 9914
refl 9824
law 9916
subst 9826 9819 9388 9915 9917
+ 1 9821
= 9822 9919
refl 9820
law 9921
subst 9920 9299 9240 9338 9922
subst 9823 9824 9807 9918 9923
spec 8946 9298 8952
subst 9806 9820 9807 9924 9925
subst 9806 9807 9390 9818 9926
* 8891 6317
* 8893 377
= 9929 8944
refl 9928
law 9931
subst 9930 6317 9298 9363 9932
* 1 377
= 7458 9934
refl 6318
law 9936
subst 9935 377 8891 8982 9937
subst 9803 9928 9804 9933 9938
subst 9803 9804 9390 9927 9939
refl 6319
law 9941
subst 9802 6318 9390 9940 9942
subst 7460 9791 9392 9800 9943
subst 7460 9392 8164 9790 9944
subst 7460 8164 7467 9385 9945
subst 7460 7467 6320 8135 9946
mp 6321 7457 9947
mp 6316 2161 9948
intro 9949
gen 9950
mp 4796 4797 9951
intro 9952
dne 9953
mp 6284 2161 9954
intro 9955
gen 9956
mp 4796 4797 9957
intro 9958
dne 9959
mp 6250 2161 9960
intro 9961
gen 9962
mp 4796 4797 9963
intro 9964
dne 9965
intro 9966
intro 9967
intro 9968
gen 9969
gen 9970
gen 9971
gen 9972
gen 9973
mp 1724 6225 9974
intro 9975
mp 1211 2161 2161
intro 9977
intro 9978
mp 1213 2161 9979
intro 9980
dne 9981
spec 1106 112 2161
mp 1034 9983 2161
intro 9984
mp 1108 9982 9985
= 4913 112
= 4914 127
* 127 112
* 9989 337
= 9990 234
* 9261 298
= 9992 375
* 9052 327
= 9994 1
= 1 337
= 3794 1122
imp 9997 89
all 9998
imp 9999 89
+ 1127 327
= 17 10001
imp 10002 89
all 10003
imp 10004 89
imp 10005 89
imp 10000 10006
imp 10007 89
imp 10008 89
imp 1118 10009
imp 10010 89
imp 10011 89
imp 252 10012
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
= 5091 2990
imp 10021 89
all 10022
imp 10023 89
+ 2995 253
= 17 10025
imp 10026 89
all 10027
imp 10028 89
imp 10029 89
imp 10024 10030
imp 10031 89
imp 10032 89
imp 2988 10033
imp 10034 89
imp 10035 89
imp 252 10036
imp 10037 89
imp 10038 89
all 10039
imp 10040 89
imp 10041 89
all 10042
imp 10043 89
= 374 2990
imp 10045 89
all 10046
imp 10047 89
+ 2995 112
= 17 10049
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
imp 10048 10054
imp 10055 89
imp 10056 89
imp 2988 10057
imp 10058 89
imp 10059 89
imp 252 10060
imp 10061 89
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
all 10066
imp 10067 89
= 337 1
imp 10068 10069
imp 10044 10070
= 374 3814
imp 10072 89
all 10073
imp 10074 89
+ 3819 112
= 17 10076
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
imp 10075 10081
imp 10082 89
imp 10083 89
imp 3812 10084
imp 10085 89
imp 10086 89
imp 252 10087
imp 10088 89
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
imp 10095 104
imp 5163 10096
all 10097
spec 1441 253 2161
spec 10098 375 10099
spec 10071 17 10100
mp 10020 10101 2161
mp 1147 10102 2161
refl 375
law 10104
subst 9996 375 17 10103 10105
* 8678 327
= 10107 112
= 1 375
= 2970 1159
imp 10110 89
all 10111
imp 10112 89
+ 1164 298
= 17 10114
imp 10115 89
all 10116
imp 10117 89
imp 10118 89
imp 10113 10119
imp 10120 89
imp 10121 89
imp 1155 10122
imp 10123 89
imp 10124 89
imp 252 10125
imp 10126 89
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
all 10131
imp 10132 89
= 374 1122
imp 10134 89
all 10135
imp 10136 89
+ 1127 112
= 17 10138
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
imp 10137 10143
imp 10144 89
imp 10145 89
imp 1118 10146
imp 10147 89
imp 10148 89
imp 252 10149
imp 10150 89
imp 10151 89
all 10152
imp 10153 89
imp 10154 89
all 10155
imp 10156 89
= 375 1
imp 10157 10158
imp 10020 10159
imp 10068 104
imp 5060 10161
all 10162
spec 1441 327 2161
spec 10163 234 10164
spec 10160 5 10165
mp 10133 10166 2161
mp 1184 10167 2161
refl 234
law 10169
subst 10109 234 5 10168 10170
* 70 327
= 10172 112
= 1 234
= 1097 1513
imp 10175 89
all 10176
imp 10177 89
+ 1518 337
= 17 10179
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
imp 10178 10184
imp 10185 89
imp 10186 89
imp 1510 10187
imp 10188 89
imp 10189 89
imp 252 10190
imp 10191 89
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
= 2970 1478
imp 10199 89
all 10200
imp 10201 89
+ 1483 298
= 17 10203
imp 10204 89
all 10205
imp 10206 89
imp 10207 89
imp 10202 10208
imp 10209 89
imp 10210 89
imp 1475 10211
imp 10212 89
imp 10213 89
imp 252 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
= 234 1
imp 7361 10223
imp 10222 10224
= 374 1159
imp 10226 89
all 10227
imp 10228 89
+ 1164 112
= 17 10230
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
imp 10229 10235
imp 10236 89
imp 10237 89
imp 1155 10238
imp 10239 89
imp 10240 89
imp 252 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 10249 104
imp 1184 10250
all 10251
spec 1441 337 2161
spec 10252 127 10253
spec 10225 1 10254
mp 10198 10255 2161
imp 734 292
all 10257
all 10258
* 373 5
s 10260
= 336 10261
imp 10262 89
all 10263
imp 10264 89
* 1 10261
+ 10266 127
= 17 10267
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
imp 10265 10272
imp 10273 89
imp 10274 89
imp 10259 10275
imp 10276 89
imp 10277 89
imp 252 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
+ 327 337
= 1109 10287
+ 1 127
+ 1 298
= 10289 10290
= 127 298
imp 10291 10292
= 9794 13
= 234 5
imp 10294 10295
all 10296
spec 46 112 2161
spec 10297 337 10298
spec 10293 327 10299
+ 253 127
= 10301 1
+ 253 298
= 1 10303
refl 10287
law 10305
subst 10304 10287 253 2161 10306
subst 10302 253 10287 10307 2161
mp 10288 10300 10308
subst 10286 112 337 10309 2161
mp 4844 10256 10310
refl 127
law 10312
subst 10174 127 1 10311 10313
subst 10173 1 127 10314 2161
subst 10108 5 234 10171 10315
subst 9995 17 375 10106 10316
intro 10317
mp 1186 2161 2161
intro 10319
intro 10320
mp 1188 2161 10321
intro 10322
dne 10323
mp 1186 10318 10324
intro 10325
mp 403 2161 2161
intro 10327
intro 10328
mp 1188 2161 10329
intro 10330
dne 10331
mp 403 10326 10332
intro 10333
mp 1189 2161 2161
intro 10335
intro 10336
mp 1191 2161 10337
intro 10338
dne 10339
mp 1189 10334 10340
intro 10341
mp 1184 2161 2161
intro 10343
intro 10344
mp 1191 2161 10345
intro 10346
dne 10347
mp 1184 10342 10348
intro 10349
mp 1192 2161 2161
intro 10351
intro 10352
mp 1194 2161 10353
intro 10354
dne 10355
mp 1192 10350 10356
intro 10357
mp 1147 2161 2161
intro 10359
intro 10360
mp 1194 2161 10361
intro 10362
dne 10363
mp 1147 10358 10364
intro 10365
mp 1195 2161 2161
intro 10367
intro 10368
mp 1197 2161 10369
intro 10370
dne 10371
mp 1195 10366 10372
intro 10373
mp 1110 2161 2161
intro 10375
intro 10376
mp 1197 2161 10377
intro 10378
dne 10379
mp 1110 10374 10380
intro 10381
mp 1198 10382 2161
mp 9993 2161 10383
intro 10384
gen 10385
mp 1200 2161 10386
intro 10387
dne 10388
mp 9991 2161 10389
intro 10390
gen 10391
mp 1203 2161 10392
intro 10393
dne 10394
mp 9988 2161 10395
intro 10396
gen 10397
mp 1206 2161 10398
intro 10399
dne 10400
mp 9987 2161 10401
intro 10402
gen 10403
mp 1209 9986 10404
intro 10405
dne 10406
intro 10407
intro 10408
intro 10409
intro 10410
intro 10411
gen 10412
gen 10413
gen 10414
gen 10415
gen 10416
gen 10417
gen 10418
mp 1454 9976 10419
intro 10420
= 336 6134
imp 10422 89
all 10423
imp 10424 89
+ 6139 127
= 17 10426
imp 10427 89
all 10428
imp 10429 89
imp 10430 89
imp 10425 10431
imp 10432 89
imp 10433 89
imp 6132 10434
imp 10435 89
imp 10436 89
imp 252 10437
imp 10438 89
imp 10439 89
all 10440
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
imp 6159 104
imp 10445 10446
all 10447
all 10448
imp 1441 10449
all 10450
imp 1341 104
imp 1282 10452
all 10453
all 10454
ind 1441
spec 1343 5 2161
mp 1282 10457 2161
subst 4116 51 1 6120 10458
intro 10459
intro 10460
gen 10461
gen 10462
mp 10455 10456 10463
= 17 527
imp 10465 89
imp 403 10466
imp 10467 89
imp 10468 89
all 10469
= 169 299
imp 10471 89
all 10472
imp 10473 89
imp 10474 292
all 10475
all 10476
* 2483 5
s 10478
= 374 10479
imp 10480 89
all 10481
imp 10482 89
* 1 10479
+ 10484 112
= 17 10485
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
imp 10483 10490
imp 10491 89
imp 10492 89
imp 10477 10493
imp 10494 89
imp 10495 89
imp 252 10496
imp 10497 89
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
all 10502
imp 10503 89
= 5 789
imp 10505 89
imp 4873 10506
imp 10507 89
imp 10508 89
all 10509
imp 10510 89
imp 10504 10511
spec 1412 17 2161
spec 10512 5 10513
mp 10445 10514 2161
= 17 789
imp 10516 89
imp 4873 10517
imp 10518 89
imp 10519 89
all 10520
= 336 10479
imp 10522 89
all 10523
imp 10524 89
+ 10484 127
= 17 10526
imp 10527 89
all 10528
imp 10529 89
imp 10530 89
imp 10525 10531
imp 10532 89
imp 10533 89
imp 10477 10534
imp 10535 89
imp 10536 89
imp 252 10537
imp 10538 89
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
all 10543
imp 10544 89
= 169 1043
imp 10546 89
all 10547
imp 10548 89
imp 10549 292
all 10550
all 10551
* 2895 5
s 10553
= 374 10554
imp 10555 89
all 10556
imp 10557 89
* 1 10554
+ 10559 112
= 17 10560
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
imp 10558 10565
imp 10566 89
imp 10567 89
imp 10552 10568
imp 10569 89
imp 10570 89
imp 252 10571
imp 10572 89
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
= 5 6317
imp 10580 89
imp 4794 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
imp 10579 10586
spec 1412 112 2161
spec 10587 5 10588
mp 10545 10589 2161
= 7477 1
mp 10516 2161 2161
intro 10592
intro 10593
mp 10518 2161 10594
intro 10595
dne 10596
subst 3311 17 789 10597 3313
= 7477 6317
imp 4794 4116
imp 326 10600
imp 5379 104
imp 1820 10602
all 10603
spec 10604 5 2161
spec 10601 1 10605
= 112 786
imp 10607 89
imp 365 10608
mp 365 2161 2161
intro 10610
intro 10611
mp 10609 2161 10612
intro 10613
dne 10614
mp 365 10606 10615
mp 4873 2161 2161
intro 10617
intro 10618
mp 10518 2161 10619
intro 10620
dne 10621
mp 4873 10616 10622
refl 786
law 10624
subst 10599 5 1 10623 10625
subst 10591 789 17 10598 10626
mp 10607 2161 2161
intro 10628
intro 10629
mp 10609 2161 10630
intro 10631
dne 10632
subst 4912 786 17 10627 10633
mp 3283 2161 10634
intro 10635
gen 10636
mp 10521 10590 10637
intro 10638
dne 10639
mp 37 2161 10640
intro 10641
gen 10642
mp 10470 10515 10643
intro 10644
dne 10645
intro 10646
intro 10647
gen 10648
gen 10649
intro 10650
gen 10651
mp 10451 10464 10652
mp 1442 10421 10653
intro 10654
imp 10470 89
= 112 789
imp 10657 89
imp 4873 10658
imp 10659 89
imp 10660 89
all 10661
imp 10662 89
s 7477
= 7 10664
imp 10665 89
all 10666
imp 10667 89
* 1 10664
+ 10669 5
= 112 10670
imp 10671 89
all 10672
imp 10673 89
imp 10674 89
imp 10668 10675
imp 10676 89
imp 10677 89
all 10678
= 234 265
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
imp 263 10684
imp 10685 89
imp 10686 89
all 10687
imp 10688 89
all 10689
spec 559 5 2161
spec 10690 1 10691
spec 557 112 10692
= 127 6317
imp 10694 89
imp 4794 10695
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
spec 10698 1 2161
= 127 245
imp 10702 89
all 10703
imp 10704 89
imp 10705 89
imp 243 10706
imp 10707 89
= 375 265
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
imp 263 10713
imp 10714 89
= 375 284
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
imp 282 10720
imp 10721 89
imp 10715 10722
imp 369 10723
all 10724
all 10725
= 169 378
imp 10727 89
all 10728
imp 10729 89
+ 383 17
= 127 10731
imp 10732 89
all 10733
imp 10734 89
imp 10735 89
imp 10730 10736
imp 10737 89
imp 10738 89
imp 10726 10739
imp 10740 89
imp 10741 89
imp 10708 10742
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
spec 4871 17 2161
s 7502
= 237 10749
imp 10750 89
all 10751
imp 10752 89
* 1 10749
+ 10754 51
= 112 10755
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
imp 10753 10760
imp 10761 89
* 276 127
s 10763
= 275 10764
imp 10765 89
all 10766
imp 10767 89
* 1 10764
+ 10769 273
= 234 10770
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
imp 10768 10775
imp 10776 89
imp 962 10777
imp 1372 10778
all 10779
all 10780
imp 10781 10678
imp 10782 89
imp 10783 89
imp 10762 10784
imp 10785 89
spec 10745 5 2161
mp 10762 2161 2161
= 7 607
imp 10789 89
all 10790
imp 10791 89
* 1 607
+ 10793 5
= 375 10794
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
imp 10792 10799
imp 10800 89
+ 10261 1
* 2042 234
s 10803
= 10802 10804
imp 10805 89
all 10806
imp 10807 89
* 1 10804
+ 10809 10260
= 375 10810
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
imp 10808 10815
imp 10816 89
imp 10801 10817
imp 3078 10818
* 276 375
s 10820
= 275 10821
imp 10822 89
all 10823
imp 10824 89
* 1 10821
+ 10826 273
= 337 10827
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
imp 10825 10832
imp 10833 89
imp 749 10834
imp 10549 10835
all 10836
spec 10837 5 2161
spec 10819 1 10838
= 3640 338
imp 10840 89
all 10841
imp 10842 89
= 5030 5
imp 10844 89
all 10845
imp 10846 89
= 374 5
imp 10848 89
all 10849
imp 10850 89
imp 10847 10851
imp 3045 10852
imp 108 3292
imp 2288 10854
all 10855
spec 125 6 2161
spec 10856 375 10857
spec 10853 376 10858
mp 1372 10859 2161
spec 102 375 2161
mp 10843 10860 10861
mp 6129 10839 10862
mp 962 10863 2161
intro 10864
intro 10865
gen 10866
gen 10867
mp 10781 2161 10868
mp 10677 10869 2161
intro 10870
mp 10783 10788 10871
intro 10872
mp 10786 10787 10873
intro 10874
mp 10747 10748 10875
intro 10876
mp 4873 2161 10877
+ 1377 1
* 1643 17
s 10880
= 10879 10881
imp 10882 89
all 10883
imp 10884 89
* 1 10881
+ 10886 1376
= 112 10887
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
imp 10885 10892
imp 10893 89
= 336 10881
imp 10895 89
all 10896
imp 10897 89
+ 10886 127
= 112 10899
imp 10900 89
all 10901
imp 10902 89
imp 10903 89
imp 10898 10904
imp 10905 89
* 2483 112
s 10907
= 297 10908
imp 10909 89
all 10910
imp 10911 89
* 1 10908
+ 10913 234
= 127 10914
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
imp 10912 10919
imp 10920 89
= 7 10908
imp 10922 89
all 10923
imp 10924 89
+ 10913 5
= 127 10926
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
imp 10925 10931
imp 10932 89
imp 10933 4912
imp 10921 10934
* 2895 127
s 10936
= 169 10937
imp 10938 89
all 10939
imp 10940 89
* 1 10937
+ 10942 17
= 234 10943
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
imp 10941 10948
imp 10949 89
= 7 10937
imp 10951 89
all 10952
imp 10953 89
+ 10942 5
= 234 10955
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
imp 10954 10960
imp 10961 89
imp 10962 104
imp 10950 10963
all 10964
= 169 607
imp 10966 89
all 10967
imp 10968 89
+ 10793 17
= 375 10970
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
imp 10969 10975
imp 10976 89
imp 10801 104
imp 10977 10978
all 10979
all 10980
= 337 685
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
imp 683 10986
imp 10987 89
= 337 835
imp 10989 89
all 10990
imp 10991 89
imp 10992 89
imp 834 10993
imp 10994 89
imp 10995 104
imp 10988 10996
all 10997
all 10998
all 10999
spec 848 17 2161
spec 11000 5 11001
spec 10981 335 11002
spec 10965 112 11003
spec 10935 789 11004
mp 10906 11005 2161
= 297 296
imp 11007 89
all 11008
imp 11009 89
= 2423 376
imp 11011 89
all 11012
imp 11013 89
s 7480
= 7 11015
imp 11016 89
all 11017
imp 11018 89
* 1 11015
+ 11020 5
= 127 11021
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
imp 11019 11026
imp 11027 89
+ 378 1
= 11029 10908
imp 11030 89
all 11031
imp 11032 89
+ 10913 377
= 127 11034
imp 11035 89
all 11036
imp 11037 89
imp 11038 89
imp 11033 11039
imp 11040 89
imp 11028 11041
imp 11014 11042
imp 6129 10778
all 11044
spec 11045 127 2161
spec 11043 1 11046
spec 92 335 2161
mp 11010 11047 11048
mp 10677 11049 2161
mp 10894 11006 11050
mp 10657 10878 11051
intro 11052
mp 10660 10701 11053
intro 11054
mp 10700 2161 11055
intro 11056
gen 11057
mp 10679 10693 11058
intro 11059
dne 11060
intro 11061
mp 1356 2161 2161
intro 11063
intro 11064
mp 1358 2161 11065
intro 11066
dne 11067
mp 1356 11062 11068
intro 11069
mp 994 2161 2161
intro 11071
intro 11072
mp 1358 2161 11073
intro 11074
dne 11075
mp 994 11070 11076
intro 11077
mp 1359 2161 2161
intro 11079
intro 11080
mp 1361 2161 11081
intro 11082
dne 11083
mp 1359 11078 11084
intro 11085
mp 252 2161 2161
intro 11087
intro 11088
mp 1361 2161 11089
intro 11090
dne 11091
mp 252 11086 11092
intro 11093
mp 1362 11094 2161
mp 10663 2161 11095
intro 11096
gen 11097
mp 1364 2161 11098
intro 11099
dne 11100
mp 10656 2161 11101
intro 11102
gen 11103
mp 1367 2161 11104
intro 11105
dne 11106
intro 11107
gen 11108
gen 11109
mp 1413 10655 11110
intro 11111
= 5 51
= 17 51
= 336 10749
imp 11115 89
all 11116
imp 11117 89
+ 10754 127
= 112 11119
imp 11120 89
all 11121
imp 11122 89
imp 11123 89
imp 11118 11124
imp 11125 89
= 7 10749
imp 11127 89
all 11128
imp 11129 89
+ 10754 5
= 112 11131
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
imp 11130 11136
imp 11137 89
imp 11138 3287
imp 11126 11139
s 7505
= 169 11141
imp 11142 89
all 11143
imp 11144 89
* 1 11141
+ 11146 17
= 127 11147
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
imp 11145 11152
imp 11153 89
= 7 11141
imp 11155 89
all 11156
imp 11157 89
+ 11146 5
= 127 11159
imp 11160 89
all 11161
imp 11162 89
imp 11163 89
imp 11158 11164
imp 11165 89
imp 11166 104
imp 11154 11167
all 11168
= 375 685
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
imp 683 11174
imp 11175 89
= 375 835
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
imp 834 11181
imp 11182 89
imp 11183 104
imp 11176 11184
all 11185
all 11186
all 11187
spec 848 5 2161
spec 11188 1 11189
spec 846 0 11190
spec 11169 17 11191
spec 11140 51 11192
mp 1329 11193 2161
mp 252 11194 2161
intro 11195
mp 1329 2161 2161
intro 11197
intro 11198
mp 1331 2161 11199
intro 11200
dne 11201
mp 1329 11196 11202
intro 11203
mp 443 2161 2161
intro 11205
intro 11206
mp 1331 2161 11207
intro 11208
dne 11209
mp 443 11204 11210
intro 11211
mp 1332 2161 2161
intro 11213
intro 11214
mp 1334 2161 11215
intro 11216
dne 11217
mp 1332 11212 11218
intro 11219
mp 1334 2161 11089
intro 11221
dne 11222
mp 252 11220 11223
intro 11224
mp 1335 11225 2161
mp 11114 2161 11226
intro 11227
gen 11228
mp 1337 2161 11229
intro 11230
dne 11231
mp 11113 2161 11232
intro 11233
gen 11234
mp 1340 2161 11235
intro 11236
dne 11237
intro 11238
gen 11239
mp 1344 11112 11240
intro 11241
imp 204 89
spec 780 1 2161
spec 779 5 11244
mp 11243 11245 2161
mp 186 2161 11246
intro 11247
dne 11248
intro 11249
gen 11250
gen 11251
mp 1317 11242 11252
intro 11253
imp 440 1231
= 2 17
imp 11256 89
all 11257
imp 11258 89
= 1233 234
imp 326 1291
imp 11261 89
imp 11262 89
imp 11260 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
all 11269
imp 11270 89
imp 11271 89
all 11272
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
imp 11259 11277
imp 11278 89
imp 11255 11279
imp 11280 89
* 55 51
= 11282 1
+ 0 5
= 11284 5
+ 0 17
= 11286 17
= 11282 5
= 374 0
imp 11289 89
all 11290
imp 11291 89
imp 11292 1231
= 2 112
imp 11294 89
all 11295
imp 11296 89
= 1233 375
imp 1070 1291
imp 11299 89
imp 11300 89
imp 11298 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
all 11310
imp 11311 89
imp 11312 89
all 11313
imp 11314 89
imp 11297 11315
imp 11316 89
imp 11293 11317
imp 11318 89
imp 11288 11319
imp 1402 11320
imp 455 11321
imp 1437 11322
imp 11287 11323
= 1233 112
= 336 0
imp 11326 89
all 11327
imp 11328 89
imp 11329 1231
= 2 127
imp 11331 89
all 11332
imp 11333 89
= 1233 337
imp 1796 1291
imp 11336 89
imp 11337 89
imp 11335 11338
imp 11339 89
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
imp 11349 89
all 11350
imp 11351 89
imp 11334 11352
imp 11353 89
imp 11330 11354
imp 11355 89
imp 1284 11356
imp 403 11357
imp 1282 11358
imp 4523 11359
imp 11325 11360
all 11361
+ 0 127
= 11363 127
= 297 0
imp 11365 89
all 11366
imp 11367 89
imp 11368 1231
= 2 234
imp 11370 89
all 11371
imp 11372 89
= 1233 298
imp 1503 1291
imp 11375 89
imp 11376 89
imp 11374 11377
imp 11378 89
imp 11379 89
all 11380
imp 11381 89
imp 11382 89
all 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
all 11389
imp 11390 89
imp 11373 11391
imp 11392 89
imp 11369 11393
imp 11394 89
imp 1284 11395
imp 4873 11396
imp 1282 11397
imp 1258 11398
imp 11364 11399
all 11400
all 11401
= 2423 0
imp 11403 89
all 11404
imp 11405 89
imp 11406 1231
= 2 375
imp 11408 89
all 11409
imp 11410 89
= 1233 327
imp 2457 1291
imp 11413 89
imp 11414 89
imp 11412 11415
imp 11416 89
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
imp 11411 11429
imp 11430 89
imp 11407 11431
imp 11432 89
imp 1284 11433
imp 403 11434
imp 1282 11435
imp 326 11436
imp 11260 11437
all 11438
all 11439
all 11440
= 1097 0
imp 11442 89
all 11443
imp 11444 89
imp 11445 1102
= 2 337
imp 11447 89
all 11448
imp 11449 89
= 1233 253
imp 1282 1190
imp 11452 89
imp 11453 89
imp 1147 11454
imp 11455 89
imp 11456 89
imp 11451 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
imp 11450 11471
imp 11472 89
imp 11446 11473
imp 11474 89
imp 1096 11475
imp 403 11476
imp 1282 11477
imp 1070 11478
imp 11298 11479
all 11480
all 11481
all 11482
all 11483
spec 4738 0 4739
spec 11484 51 11485
spec 11441 5 11486
spec 11402 1 11487
spec 11362 51 11488
spec 11324 1 11489
spec 3 5 2161
mp 11285 11490 11491
mp 987 11492 2161
mp 455 11493 2161
mp 987 11494 2161
* 238 51
= 11496 1
= 11496 52
refl 11282
law 11499
subst 11498 55 1 9352 11500
subst 11497 52 1 4755 11501
mp 11283 11495 11502
mp 11281 2161 11503
intro 11504
gen 11505
mp 1030 4451 11506
intro 11507
dne 11508
gen 11509
mp 1313 11254 11510
intro 11511
spec 181 375 2161
= 3640 5
imp 11514 89
all 11515
imp 11516 89
= 2970 5
imp 11518 89
all 11519
imp 11520 89
imp 11517 11521
imp 3638 11522
= 3794 17
imp 11524 89
all 11525
imp 11526 89
= 3794 5
imp 11528 89
all 11529
imp 11530 89
imp 108 11531
imp 11527 11532
all 11533
spec 125 376 2161
spec 11534 234 11535
spec 11523 375 11536
mp 1101 11537 2161
mp 1108 11538 9985
mp 4658 11513 11539
intro 11540
dne 11541
intro 11542
mp 1103 2161 11543
+ 298 375
= 11545 327
imp 5379 3405
imp 11547 89
imp 11548 89
imp 2556 11549
imp 11550 89
imp 11551 89
imp 2457 11552
imp 11553 89
imp 11554 89
imp 11546 11555
imp 11556 89
imp 11557 89
all 11558
imp 11559 89
imp 11560 89
all 11561
imp 11562 89
imp 11563 89
all 11564
imp 11565 89
spec 1208 112 2161
+ 337 234
= 11568 298
= 1097 1478
imp 11570 89
all 11571
imp 11572 89
+ 1483 337
= 17 11574
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
imp 11573 11579
imp 11580 89
imp 11581 89
imp 1475 11582
imp 11583 89
imp 11584 89
imp 252 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
all 11591
imp 11592 89
imp 7759 89
imp 4794 11594
imp 11595 89
imp 11596 89
imp 1538 11597
imp 11598 89
imp 11599 89
imp 11593 11600
imp 11601 89
imp 11602 89
imp 11569 11603
imp 11604 89
imp 11605 89
all 11606
imp 11607 89
imp 11608 89
all 11609
imp 11610 89
spec 11564 17 2161
= 2769 337
= 2423 1513
imp 11614 89
all 11615
imp 11616 89
+ 1518 375
= 17 11618
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
imp 11617 11623
imp 11624 89
imp 11625 89
imp 1510 11626
imp 11627 89
imp 11628 89
imp 252 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
imp 7751 89
imp 4873 11638
imp 11639 89
imp 11640 89
imp 1070 11641
imp 11642 89
imp 11643 89
imp 11637 11644
imp 11645 89
imp 11646 89
imp 11613 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
spec 11609 5 2161
spec 11650 1 2161
mp 1034 2161 2161
mp 1070 2161 2161
mp 1094 2161 2161
mp 1096 10327 2161
intro 11658
mp 1617 11657 11659
intro 11660
mp 1734 11656 11661
intro 11662
mp 1737 11655 11663
intro 11664
mp 1740 11654 11665
intro 11666
mp 11652 11653 11667
intro 11668
mp 11611 11612 11669
intro 11670
mp 11566 11567 11671
intro 11672
intro 11673
mp 1211 11544 11674
intro 11675
intro 11676
intro 11677
intro 11678
intro 11679
intro 11680
gen 11681
gen 11682
gen 11683
gen 11684
gen 11685
gen 11686
gen 11687
mp 1226 11512 11688
intro 11689
imp 1368 89
all 11691
imp 11692 89
imp 1031 11693
all 11694
imp 1341 89
all 11696
imp 11697 89
ind 1031
spec 11696 51 2161
mp 455 11700 2161
intro 11701
mp 11698 11699 11702
imp 6159 89
all 11704
imp 11705 89
spec 11704 58 2161
* 296 112
s 11708
+ 11709 1
= 11710 6134
imp 11711 89
all 11712
imp 11713 89
+ 6139 11708
= 17 11715
imp 11716 89
all 11717
imp 11718 89
imp 11719 89
imp 11714 11720
imp 11721 89
imp 11722 89
imp 6132 11723
imp 11724 89
imp 11725 89
imp 252 11726
imp 11727 89
imp 11728 89
all 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 1402 11734
spec 1027 5 2161
spec 11735 1 11736
mp 987 11737 2161
mp 1025 11707 11738
intro 11739
mp 11706 2161 11740
intro 11741
gen 11742
mp 1030 2161 11743
intro 11744
dne 11745
intro 11746
gen 11747
mp 11695 11703 11748
mp 1032 11690 11749
intro 11750
* 296 127
s 11752
+ 11753 1
= 11754 6134
imp 11755 89
all 11756
imp 11757 89
+ 6139 11752
= 17 11759
imp 11760 89
all 11761
imp 11762 89
imp 11763 89
imp 11758 11764
imp 11765 89
imp 11766 89
imp 6132 11767
imp 11768 89
imp 11769 89
imp 252 11770
imp 11771 89
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
* 376 234
s 11779
+ 11780 1
= 11781 10479
imp 11782 89
all 11783
imp 11784 89
+ 10484 11779
= 17 11786
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
imp 11785 11791
imp 11792 89
imp 11793 89
imp 10477 11794
imp 11795 89
imp 11796 89
imp 252 11797
imp 11798 89
imp 11799 89
all 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
= 7 604
imp 11806 89
all 11807
imp 11808 89
* 1 604
+ 11810 5
= 375 11811
imp 11812 89
all 11813
imp 11814 89
imp 11815 89
imp 11809 11816
imp 11817 89
imp 11818 272
imp 10474 11819
all 11820
all 11821
imp 11822 89
imp 11793 11823
imp 11824 89
imp 11825 89
all 11826
imp 11827 89
imp 11828 89
all 11829
imp 749 272
imp 10549 11831
all 11832
all 11833
imp 11834 89
imp 10567 11835
imp 11836 89
imp 11837 89
all 11838
imp 11839 89
imp 11840 89
all 11841
imp 11842 89
* 373 17
= 327 908
imp 11845 89
all 11846
imp 11847 89
imp 11848 89
imp 906 11849
imp 11850 89
imp 11851 272
imp 900 11852
all 11853
all 11854
imp 11855 89
imp 896 11856
imp 11857 89
imp 11858 89
all 11859
imp 11860 89
imp 11861 89
all 11862
imp 11863 89
all 11864
all 11865
spec 931 5 2161
spec 11866 1 11867
spec 929 373 11868
spec 11843 11844 11869
* 338 375
s 11871
+ 11872 1
= 11873 10554
imp 11874 89
all 11875
imp 11876 89
+ 10559 11871
= 17 11878
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
imp 11877 11883
imp 11884 89
imp 11885 89
imp 10552 11886
imp 11887 89
imp 11888 89
imp 252 11889
imp 11890 89
imp 11891 89
all 11892
imp 11893 89
imp 11894 89
all 11895
imp 11896 89
* 299 337
s 11898
+ 11899 1
= 11900 3189
imp 11901 89
all 11902
imp 11903 89
+ 3194 11898
= 17 11905
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
imp 11904 11910
imp 11911 89
imp 11912 89
imp 3187 11913
imp 11914 89
imp 11915 89
imp 252 11916
imp 11917 89
imp 11918 89
all 11919
imp 11920 89
imp 11921 89
all 11922
imp 11923 89
= 112 245
imp 11925 89
all 11926
imp 11927 89
imp 11928 89
imp 243 11929
imp 11930 89
= 234 284
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
imp 282 11936
imp 11937 89
imp 10686 11938
imp 10549 11939
all 11940
all 11941
= 112 11878
imp 11943 89
all 11944
imp 11945 89
imp 11946 89
imp 11877 11947
imp 11948 89
imp 11949 89
imp 11942 11950
imp 11951 89
imp 11952 89
imp 11931 11953
imp 11954 89
imp 11955 89
all 11956
imp 11957 89
spec 11922 5 2161
spec 11956 1 2161
= 237 11141
imp 11961 89
all 11962
imp 11963 89
+ 11146 51
= 127 11965
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
imp 11964 11970
imp 11971 89
= 456 376
imp 11973 89
all 11974
imp 11975 89
= 456 338
imp 11977 89
all 11978
imp 11979 89
* 51 127
s 11981
= 7 11982
imp 11983 89
all 11984
imp 11985 89
* 1 11982
+ 11987 5
= 234 11988
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
imp 11986 11993
imp 11994 89
imp 11995 11138
imp 11980 11996
spec 11821 0 2161
spec 11997 51 11998
spec 460 234 2161
mp 11976 11999 12000
mp 11972 12001 2161
mp 252 2161 12002
= 5 337
imp 12004 89
* 276 234
s 12006
= 275 12007
imp 12008 89
all 12009
imp 12010 89
* 1 12007
+ 12012 273
= 375 12013
imp 12014 89
all 12015
imp 12016 89
imp 12017 89
imp 12011 12018
imp 12019 89
= 3170 299
imp 12021 89
all 12022
imp 12023 89
= 2043 1043
imp 12025 89
all 12026
imp 12027 89
* 2042 375
s 12029
= 7 12030
imp 12031 89
all 12032
imp 12033 89
* 1 12030
+ 12035 5
= 337 12036
imp 12037 89
all 12038
imp 12039 89
imp 12040 89
imp 12034 12041
imp 12042 89
* 2042 127
s 12044
= 7 12045
imp 12046 89
all 12047
imp 12048 89
* 1 12045
+ 12050 5
= 234 12051
imp 12052 89
all 12053
imp 12054 89
imp 12055 89
imp 12049 12056
imp 12057 89
imp 12043 12058
imp 12028 12059
imp 915 11818
imp 3184 12061
all 12062
spec 12063 6 2161
spec 12060 58 12064
= 2043 6
imp 12066 89
all 12067
imp 12068 89
imp 10851 12069
spec 175 6 2161
spec 12070 337 12071
mp 369 12072 2161
mp 12024 12065 12073
= 374 327
imp 12075 89
all 12076
imp 12077 89
* 373 375
s 12079
= 7 12080
imp 12081 89
all 12082
imp 12083 89
* 1 12080
+ 12085 5
= 337 12086
imp 12087 89
all 12088
imp 12089 89
imp 12090 89
imp 12084 12091
imp 12092 89
= 10802 12030
imp 12094 89
all 12095
imp 12096 89
+ 12035 10260
= 337 12098
imp 12099 89
all 12100
imp 12101 89
imp 12102 89
imp 12097 12103
imp 12104 89
imp 12093 12105
imp 12078 12106
* 276 337
s 12108
= 275 12109
imp 12110 89
all 12111
imp 12112 89
* 1 12109
+ 12114 273
= 298 12115
imp 12116 89
all 12117
imp 12118 89
imp 12119 89
imp 12113 12120
imp 12121 89
imp 915 12122
imp 257 12123
all 12124
spec 12125 5 2161
spec 12107 1 12126
mp 369 12127 2161
all 12063
imp 1917 948
all 12130
all 12131
= 374 1043
imp 12133 89
all 12134
imp 12135 89
imp 842 12093
imp 12136 12137
imp 12132 12138
* 168 327
s 12140
= 7 12141
imp 12142 89
all 12143
imp 12144 89
* 1 12141
+ 12146 5
= 253 12147
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
imp 12145 12152
imp 12153 89
imp 12154 915
imp 1583 12155
all 12156
all 12157
imp 11818 915
imp 3184 12159
imp 12158 12160
all 12161
* 168 253
s 12163
= 7 12164
imp 12165 89
all 12166
imp 12167 89
* 1 12164
+ 12169 5
= 1035 12170
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
imp 12168 12175
imp 12176 89
imp 12177 947
imp 734 12178
all 12179
all 12180
imp 749 947
imp 955 12182
imp 12181 12183
all 12184
all 12185
* 168 1035
s 12187
= 7 12188
imp 12189 89
all 12190
imp 12191 89
* 1 12188
+ 12193 5
= 1156 12194
imp 12195 89
all 12196
imp 12197 89
imp 12198 89
imp 12192 12199
imp 12200 89
= 253 742
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
imp 740 12206
imp 12207 89
imp 12201 12208
imp 734 12209
all 12210
all 12211
= 298 861
imp 12213 89
all 12214
imp 12215 89
imp 12216 89
imp 859 12217
imp 12218 89
imp 12219 12154
imp 955 12220
imp 12212 12221
all 12222
all 12223
all 12224
* 168 1156
s 12226
= 7 12227
imp 12228 89
all 12229
imp 12230 89
* 1 12227
+ 12232 5
= 1119 12233
imp 12234 89
all 12235
imp 12236 89
imp 12237 89
imp 12231 12238
imp 12239 89
imp 12240 749
imp 734 12241
all 12242
all 12243
imp 962 12177
imp 955 12245
imp 12244 12246
all 12247
all 12248
all 12249
all 12250
= 1148 940
imp 12252 89
all 12253
imp 12254 89
imp 12255 89
imp 938 12256
imp 12257 89
imp 12258 749
imp 734 12259
all 12260
all 12261
= 1156 742
imp 12263 89
all 12264
imp 12265 89
imp 12266 89
imp 740 12267
imp 12268 89
imp 962 12269
imp 955 12270
imp 12262 12271
all 12272
all 12273
all 12274
all 12275
all 12276
spec 971 234 2161
spec 12277 127 12278
spec 12251 112 12279
spec 12225 17 12280
spec 12186 338 12281
spec 12162 5 12282
spec 12139 1 12283
mp 12129 12284 2161
mp 10474 12285 2161
mp 272 12286 2161
mp 11818 12128 12287
mp 12020 12074 12288
intro 12289
= 25 298
imp 12291 89
all 12292
imp 12293 89
imp 4116 89
imp 12295 10851
imp 121 12296
spec 210 5 2161
spec 12297 337 12298
= 374 6
imp 12300 89
all 12301
imp 12302 89
imp 12303 121
spec 492 5 2161
spec 12304 337 12305
mp 10474 12306 2161
mp 12294 12299 12307
mp 12005 12308 2161
mp 369 12290 12309
mp 291 2161 12310
intro 12311
* 6 17
s 12313
+ 12314 1
s 6
* 12316 127
s 12317
= 12315 12318
imp 12319 89
all 12320
imp 12321 89
* 1 12318
+ 12323 12313
= 234 12324
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
imp 12322 12329
imp 12330 89
subst 4006 5 337 2161 4268
+ 1045 1
* 1921 127
s 12334
= 12333 12335
imp 12336 89
all 12337
imp 12338 89
* 1 12335
+ 12340 1044
= 234 12341
imp 12342 89
all 12343
imp 12344 89
imp 12345 89
imp 12339 12346
imp 12347 89
= 7 6323
imp 12349 89
all 12350
imp 12351 89
* 1 6323
+ 12353 5
= 127 12354
imp 12355 89
all 12356
imp 12357 89
imp 12358 89
imp 12352 12359
imp 12360 89
= 1097 6323
imp 12362 89
all 12363
imp 12364 89
+ 12353 337
= 127 12366
imp 12367 89
all 12368
imp 12369 89
imp 12370 89
imp 12365 12371
imp 12372 89
= 2970 6350
imp 12374 89
all 12375
imp 12376 89
* 1 6350
+ 12378 298
= 234 12379
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
imp 12377 12384
imp 12385 89
= 7 6350
imp 12387 89
all 12388
imp 12389 89
+ 12378 5
= 234 12391
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
imp 12390 12396
imp 12397 89
imp 12398 10069
imp 12386 12399
= 169 6377
imp 12401 89
all 12402
imp 12403 89
* 1 6377
+ 12405 17
= 375 12406
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
imp 12404 12411
imp 12412 89
= 7 6377
imp 12414 89
all 12415
imp 12416 89
+ 12405 5
= 375 12418
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
imp 12417 12423
imp 12424 89
imp 12425 104
imp 12413 12426
all 12427
= 169 12080
imp 12429 89
all 12430
imp 12431 89
+ 12085 17
= 337 12433
imp 12434 89
all 12435
imp 12436 89
imp 12437 89
imp 12432 12438
imp 12439 89
imp 12093 104
imp 12440 12441
all 12442
all 12443
= 298 685
imp 12445 89
all 12446
imp 12447 89
imp 12448 89
imp 683 12449
imp 12450 89
= 298 835
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
imp 834 12456
imp 12457 89
imp 12458 104
imp 12451 12459
all 12460
all 12461
all 12462
spec 848 112 2161
spec 12463 17 12464
spec 12444 337 12465
spec 12428 375 12466
spec 12400 1 12467
* 299 234
s 12469
= 1097 12470
imp 12471 89
all 12472
imp 12473 89
* 1 12470
+ 12475 337
= 375 12476
imp 12477 89
all 12478
imp 12479 89
imp 12480 89
imp 12474 12481
imp 12482 89
= 2970 299
imp 12484 89
all 12485
imp 12486 89
= 3794 1043
imp 12488 89
all 12489
imp 12490 89
* 1043 375
s 12492
= 7 12493
imp 12494 89
all 12495
imp 12496 89
* 1 12493
+ 12498 5
= 337 12499
imp 12500 89
all 12501
imp 12502 89
imp 12503 89
imp 12497 12504
imp 12505 89
imp 12506 12398
imp 12491 12507
spec 12063 337 2161
spec 12508 375 12509
spec 92 338 2161
mp 12487 12510 12511
mp 12483 12512 2161
mp 12373 12468 12513
= 169 648
imp 12515 89
all 12516
imp 12517 89
* 1 648
+ 12519 17
= 234 12520
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
imp 12518 12525
imp 12526 89
subst 12527 5 337 2161 2161
mp 12361 12514 12528
subst 12348 375 1 12529 2161
subst 12331 337 5 12332 12530
mp 291 2161 12531
intro 12532
mp 12005 12312 12533
intro 12534
dne 12535
intro 12536
intro 12537
gen 12538
gen 12539
mp 10477 2161 12540
mp 11793 12541 2161
intro 12542
mp 11796 12003 12543
intro 12544
mp 11799 11960 12545
intro 12546
mp 11958 11959 12547
intro 12548
intro 12549
mp 11822 2161 2161
intro 12551
intro 12552
mp 11824 2161 12553
intro 12554
dne 12555
mp 11822 12550 12556
intro 12557
mp 11793 2161 2161
intro 12559
intro 12560
mp 11824 2161 12561
intro 12562
dne 12563
mp 11793 12558 12564
intro 12565
mp 11825 12566 2161
mp 11924 2161 12567
intro 12568
gen 12569
mp 11827 2161 12570
intro 12571
dne 12572
mp 11897 2161 12573
intro 12574
gen 12575
mp 11830 11870 12576
intro 12577
dne 12578
intro 12579
mp 896 2161 2161
intro 12581
intro 12582
mp 977 2161 12583
intro 12584
dne 12585
mp 896 12580 12586
intro 12587
mp 975 2161 2161
intro 12589
intro 12590
mp 977 2161 12591
intro 12592
dne 12593
mp 975 12588 12594
intro 12595
mp 978 2161 2161
intro 12597
intro 12598
mp 980 2161 12599
intro 12600
dne 12601
mp 978 12596 12602
intro 12603
mp 980 2161 11089
intro 12605
dne 12606
mp 252 12604 12607
intro 12608
mp 981 12609 2161
mp 11805 2161 12610
intro 12611
gen 12612
mp 983 2161 12613
intro 12614
dne 12615
mp 11778 2161 12616
intro 12617
gen 12618
mp 986 2161 12619
intro 12620
dne 12621
intro 12622
gen 12623
gen 12624
mp 1028 11751 12625
intro 12626
* 373 337
s 12628
= 7 12629
imp 12630 89
all 12631
imp 12632 89
* 1 12629
+ 12634 5
= 298 12635
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
imp 12633 12640
imp 12641 89
imp 12642 89
all 12643
imp 947 89
all 12645
imp 12646 89
= 253 265
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
imp 263 12652
imp 12653 89
imp 12654 89
all 12655
imp 12656 89
all 12657
spec 559 375 2161
spec 12658 234 12659
spec 12647 5 12660
= 169 12629
imp 12662 89
all 12663
imp 12664 89
+ 12634 17
= 298 12666
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
imp 12665 12671
imp 12672 89
* 335 298
s 12674
= 7 12675
imp 12676 89
all 12677
imp 12678 89
* 1 12675
+ 12680 5
= 327 12681
imp 12682 89
all 12683
imp 12684 89
imp 12685 89
imp 12679 12686
imp 12687 89
* 335 375
s 12689
= 169 12690
imp 12691 89
all 12692
imp 12693 89
* 1 12690
+ 12695 17
= 337 12696
imp 12697 89
all 12698
imp 12699 89
imp 12700 89
imp 12694 12701
imp 12702 89
= 7 12690
imp 12704 89
all 12705
imp 12706 89
+ 12695 5
= 337 12708
imp 12709 89
all 12710
imp 12711 89
imp 12712 89
imp 12707 12713
imp 12714 89
imp 12715 104
imp 12703 12716
* 296 337
s 12718
= 169 12719
imp 12720 89
all 12721
imp 12722 89
* 1 12719
+ 12724 17
= 298 12725
imp 12726 89
all 12727
imp 12728 89
imp 12729 89
imp 12723 12730
imp 12731 89
= 7 12719
imp 12733 89
all 12734
imp 12735 89
+ 12724 5
= 298 12737
imp 12738 89
all 12739
imp 12740 89
imp 12741 89
imp 12736 12742
imp 12743 89
imp 12744 104
imp 12732 12745
all 12746
* 373 298
s 12748
= 169 12749
imp 12750 89
all 12751
imp 12752 89
* 1 12749
+ 12754 17
= 327 12755
imp 12756 89
all 12757
imp 12758 89
imp 12759 89
imp 12753 12760
imp 12761 89
= 7 12749
imp 12763 89
all 12764
imp 12765 89
+ 12754 5
= 327 12767
imp 12768 89
all 12769
imp 12770 89
imp 12771 89
imp 12766 12772
imp 12773 89
imp 12774 104
imp 12762 12775
all 12776
all 12777
= 253 685
imp 12779 89
all 12780
imp 12781 89
imp 12782 89
imp 683 12783
imp 12784 89
= 253 835
imp 12786 89
all 12787
imp 12788 89
imp 12789 89
imp 834 12790
imp 12791 89
imp 12792 104
imp 12785 12793
all 12794
all 12795
all 12796
spec 848 234 2161
spec 12797 127 12798
spec 12778 17 12799
spec 12747 1 12800
spec 12717 5 12801
imp 12688 12715
imp 1577 12803
imp 900 12155
all 12805
spec 12806 17 2161
spec 12804 1 12807
mp 1911 12808 2161
mp 12642 12809 2161
mp 10801 12802 12810
mp 10977 12811 2161
subst 12688 1 5 12812 2161
mp 12673 2161 12813
intro 12814
gen 12815
mp 12644 12661 12816
intro 12817
dne 12818
intro 12819
intro 12820
intro 12821
gen 12822
gen 12823
gen 12824
gen 12825
gen 12826
gen 12827
gen 12828
mp 972 12627 12829
intro 12830
imp 587 508
imp 469 12832
all 12833
+ 234 17
+ 12835 1
= 12836 5
imp 12837 89
all 12838
imp 12839 89
imp 12840 89
imp 12834 12841
imp 12842 89
imp 12843 89
imp 469 12844
imp 12845 89
imp 12846 89
all 12847
+ 1771 1
= 12849 5
imp 12850 89
all 12851
imp 12852 89
imp 12853 89
imp 511 12854
imp 12855 89
imp 12856 89
imp 469 12857
imp 12858 89
imp 12859 89
all 12860
imp 12861 89
spec 521 113 2161
spec 12862 5 12863
imp 947 272
imp 1372 12865
all 12866
all 12867
imp 12868 89
imp 1425 12869
imp 12870 89
imp 12871 89
all 12872
imp 12873 89
imp 12874 89
all 12875
imp 12876 89
imp 915 868
imp 900 12878
all 12879
all 12880
imp 12881 89
all 12882
= 2490 5
imp 12884 89
all 12885
imp 12886 89
imp 3305 508
imp 469 12888
all 12889
= 1104 5
imp 12891 89
all 12892
imp 12893 89
imp 947 868
imp 1372 12895
all 12896
all 12897
imp 12898 89
all 12899
imp 12900 89
imp 12894 12901
imp 12890 12902
imp 469 12903
imp 12154 868
imp 734 12905
all 12906
all 12907
imp 12908 89
all 12909
imp 12910 89
imp 11517 12911
imp 511 12912
imp 469 12913
all 12914
= 1035 742
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
imp 740 12920
imp 12921 89
imp 12922 868
imp 734 12923
all 12924
all 12925
imp 12926 89
all 12927
imp 12928 89
imp 10847 12929
imp 511 12930
imp 469 12931
all 12932
all 12933
spec 881 127 2161
spec 12934 112 12935
spec 12915 17 12936
spec 12904 1 12937
mp 469 12938 2161
mp 12834 12939 2161
= 2490 12835
imp 12941 89
all 12942
imp 12943 89
= 1104 1771
imp 12945 89
all 12946
imp 12947 89
imp 12853 12894
imp 12948 12949
= 3640 17
imp 12951 89
all 12952
imp 12953 89
imp 108 11517
imp 12954 12955
all 12956
spec 125 127 2161
spec 12957 7637 12958
spec 12950 1 12959
= 7637 7637
spec 12942 5 2161
refl 7637
law 12963
mp 12961 12962 12964
intro 12965
mp 12944 12960 12966
mp 12840 12967 2161
mp 12887 12940 12968
imp 12154 272
imp 369 12970
all 12971
all 12972
imp 12973 89
imp 4511 12974
imp 12975 89
imp 12976 89
all 12977
imp 12978 89
imp 12979 89
all 12980
imp 12981 89
= 336 11709
imp 12983 89
all 12984
imp 12985 89
* 1 11709
+ 12987 127
= 5 12988
imp 12989 89
all 12990
imp 12991 89
imp 12992 89
imp 12986 12993
imp 12994 89
= 127 11811
imp 12996 89
all 12997
imp 12998 89
imp 12999 89
imp 11809 13000
imp 13001 89
= 112 11811
imp 13003 89
all 13004
imp 13005 89
imp 13006 89
imp 11809 13007
imp 13008 89
imp 13002 13009
imp 1372 13010
all 13011
all 13012
imp 13013 89
imp 12995 13014
imp 13015 89
imp 13016 89
all 13017
imp 3305 639
imp 469 13019
all 13020
= 8 375
imp 13022 89
all 13023
imp 13024 89
imp 13025 720
imp 469 13026
all 13027
* 376 127
s 13029
= 169 13030
imp 13031 89
all 13032
imp 13033 89
* 1 13030
+ 13035 17
= 5 13036
imp 13037 89
all 13038
imp 13039 89
imp 13040 89
imp 13034 13041
imp 13042 89
= 234 742
imp 13044 89
all 13045
imp 13046 89
imp 13047 89
imp 740 13048
imp 13049 89
imp 13050 756
imp 369 13051
all 13052
all 13053
imp 13054 89
imp 13043 13055
imp 13056 89
imp 13057 89
all 13058
imp 13059 89
imp 504 13060
imp 13028 13061
imp 716 13062
imp 504 591
imp 469 13064
all 13065
= 5 10970
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
imp 10969 13071
imp 13072 89
= 375 908
imp 13074 89
all 13075
imp 13076 89
imp 13077 89
imp 906 13078
imp 13079 89
= 112 908
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
imp 906 13085
imp 13086 89
imp 13080 13087
imp 734 13088
all 13089
all 13090
imp 13091 89
imp 13073 13092
imp 13093 89
imp 13094 89
all 13095
imp 13096 89
imp 587 13097
imp 13066 13098
imp 583 13099
all 13100
spec 772 1 2161
spec 771 5 13102
spec 13101 112 13103
spec 13063 17 13104
mp 465 13105 2161
mp 13021 13106 2161
= 12849 17
imp 13108 89
all 13109
imp 13110 89
= 113 1771
imp 13112 89
all 13113
imp 13114 89
= 128 3475
imp 13116 89
all 13117
imp 13118 89
+ 3475 1
= 13120 5
imp 13121 89
all 13122
imp 13123 89
imp 13124 853
imp 13119 13125
= 2490 17
imp 13127 89
all 13128
imp 13129 89
imp 108 12887
imp 13130 13131
all 13132
spec 125 17 2161
spec 13133 12835 13134
spec 13126 5 13135
+ 17 234
= 13137 12835
spec 13113 234 2161
+ 1 112
= 113 13140
spec 15 17 2161
spec 13141 234 13142
mp 13138 13139 13143
intro 13144
mp 13115 13136 13145
mp 13111 13146 2161
mp 117 13107 13147
= 2423 340
imp 13149 89
all 13150
imp 13151 89
+ 345 375
= 17 13153
imp 13154 89
all 13155
imp 13156 89
imp 13157 89
imp 13152 13158
imp 13159 89
imp 12177 272
imp 331 13161
all 13162
all 13163
imp 13164 89
imp 13160 13165
imp 13166 89
imp 13167 89
all 13168
imp 13169 89
imp 13170 89
all 13171
imp 13172 89
spec 13171 1 2161
imp 947 13009
imp 1372 13175
all 13176
all 13177
imp 13178 89
imp 12995 13179
imp 13180 89
spec 12977 17 2161
mp 12995 2161 2161
= 234 12086
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
imp 12084 13188
imp 13189 89
= 127 12086
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
imp 12084 13195
imp 13196 89
imp 13190 13197
imp 3045 13198
= 234 908
imp 13200 89
all 13201
imp 13202 89
imp 13203 89
imp 906 13204
imp 13205 89
imp 13080 13206
imp 331 13207
all 13208
spec 13209 5 2161
spec 13199 1 13210
mp 1372 13211 2161
* 373 327
s 13213
= 7 13214
imp 13215 89
all 13216
imp 13217 89
* 1 13214
+ 13219 5
= 253 13220
imp 13221 89
all 13222
imp 13223 89
imp 13224 89
imp 13218 13225
imp 13226 89
imp 13227 13190
imp 3045 13228
imp 12177 13080
imp 331 13230
all 13231
spec 13232 5 2161
spec 13229 1 13233
mp 1372 13234 2161
mp 947 13235 2161
mp 13002 13212 13236
intro 13237
intro 13238
gen 13239
gen 13240
mp 13178 13183 13241
intro 13242
mp 13181 13182 13243
intro 13244
mp 12979 13174 13245
intro 13246
intro 13247
mp 13013 2161 2161
intro 13249
intro 13250
mp 13015 2161 13251
intro 13252
dne 13253
mp 13013 13248 13254
intro 13255
intro 13183
intro 13257
mp 13015 2161 13258
intro 13259
dne 13260
mp 12995 13256 13261
intro 13262
mp 13016 13263 2161
mp 13173 2161 13264
intro 13265
gen 13266
mp 13018 13148 13267
intro 13268
dne 13269
mp 12982 2161 13270
intro 13271
gen 13272
mp 12883 12969 13273
intro 13274
dne 13275
intro 13276
mp 12840 2161 2161
intro 13278
intro 13279
mp 12842 2161 13280
intro 13281
dne 13282
mp 12840 13277 13283
intro 13284
mp 12834 2161 2161
intro 13286
intro 13287
mp 12842 2161 13288
intro 13289
dne 13290
mp 12834 13285 13291
intro 13292
mp 12843 2161 2161
intro 13294
intro 13295
mp 12845 2161 13296
intro 13297
dne 13298
mp 12843 13293 13299
intro 13300
mp 469 2161 2161
intro 13302
intro 13303
mp 12845 2161 13304
intro 13305
dne 13306
mp 469 13301 13307
intro 13308
mp 12846 13309 2161
mp 12877 2161 13310
intro 13311
gen 13312
mp 12848 12864 13313
intro 13314
dne 13315
gen 13316
gen 13317
gen 13318
gen 13319
mp 932 12831 13320
intro 13321
= 169 127
imp 13323 89
all 13324
imp 13325 89
imp 915 13009
imp 13326 13327
all 13328
all 13329
imp 13330 89
all 13331
imp 13332 89
imp 504 13333
all 13334
spec 13334 5 2161
spec 92 5 2161
mp 4460 13336 13337
intro 13338
= 169 335
imp 13340 89
all 13341
imp 13342 89
imp 13343 13327
all 13344
all 13345
imp 13346 89
all 13347
imp 13348 89
imp 646 13349
imp 13334 13350
all 13351
imp 440 869
all 13353
all 13354
imp 13355 89
all 13356
imp 13357 89
imp 11259 13358
ind 13334
= 0 265
imp 13361 89
all 13362
imp 13363 89
imp 13364 89
imp 263 13365
imp 13366 89
imp 11818 13367
imp 440 13368
all 13369
all 13370
spec 13356 0 2161
spec 181 5 2161
imp 97 10851
imp 11292 13374
spec 10856 0 10857
spec 13375 5 13376
mp 440 13377 2161
spec 97 5 2161
mp 11259 13378 13379
mp 4455 13373 13380
intro 13381
dne 13382
intro 13383
intro 13384
gen 13385
gen 13386
mp 13371 13372 13387
intro 13388
intro 13389
mp 13359 13360 13390
mp 504 2161 2161
= 169 296
imp 13393 89
all 13394
imp 13395 89
imp 947 756
imp 13396 13397
all 13398
all 13399
imp 13400 89
all 13401
imp 13402 89
imp 12093 89
all 13404
imp 915 89
all 13406
imp 13407 89
= 327 265
imp 13409 89
all 13410
imp 13411 89
imp 13412 89
imp 263 13413
imp 13414 89
imp 13415 89
all 13416
imp 13417 89
all 13418
spec 559 234 2161
spec 13419 127 13420
spec 13408 5 13421
imp 12154 13087
imp 991 13423
all 13424
all 13425
imp 13426 89
all 13427
imp 13428 89
* 335 234
s 13430
= 169 13431
imp 13432 89
all 13433
imp 13434 89
* 1 13431
+ 13436 17
= 5 13437
imp 13438 89
all 13439
imp 13440 89
imp 13441 89
imp 13435 13442
imp 13443 89
imp 13206 13087
imp 900 13445
all 13446
all 13447
imp 13448 89
imp 13444 13449
imp 13450 89
imp 13451 89
all 13452
= 456 234
imp 13454 89
all 13455
imp 13456 89
= 59 375
imp 13458 89
all 13459
imp 13460 89
imp 3305 13461
imp 469 13462
all 13463
* 296 375
s 13465
= 169 13466
imp 13467 89
all 13468
imp 13469 89
* 1 13466
+ 13471 17
= 5 13472
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
imp 13470 13477
imp 13478 89
= 375 940
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
imp 938 13484
imp 13485 89
= 112 940
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
imp 938 13491
imp 13492 89
imp 13486 13493
imp 1372 13494
all 13495
all 13496
imp 13497 89
imp 13479 13498
imp 13499 89
imp 13500 89
all 13501
imp 13502 89
imp 3305 13503
imp 13464 13504
imp 13457 13505
= 456 375
imp 13507 89
all 13508
imp 13509 89
= 59 337
imp 13511 89
all 13512
imp 13513 89
imp 504 13514
imp 469 13515
all 13516
= 5 12666
imp 13518 89
all 13519
imp 13520 89
imp 13521 89
imp 12665 13522
imp 13523 89
= 337 12147
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
imp 12145 13529
imp 13530 89
= 112 12147
imp 13532 89
all 13533
imp 13534 89
imp 13535 89
imp 12145 13536
imp 13537 89
imp 13531 13538
imp 734 13539
all 13540
all 13541
imp 13542 89
imp 13524 13543
imp 13544 89
imp 13545 89
all 13546
imp 13547 89
imp 13025 13548
imp 13517 13549
imp 13510 13550
all 13551
= 298 742
imp 13553 89
all 13554
imp 13555 89
imp 13556 89
imp 740 13557
imp 13558 89
imp 13559 756
imp 734 13560
all 13561
all 13562
imp 13563 89
imp 730 13564
imp 13565 89
imp 13566 89
all 13567
imp 13568 89
imp 504 13569
imp 723 13570
imp 716 13571
all 13572
all 13573
spec 772 5 2161
spec 13574 112 13575
spec 13552 17 13576
spec 13506 1 13577
mp 583 13578 2161
= 8 337
imp 13580 89
all 13581
imp 13582 89
imp 13583 13461
imp 469 13584
spec 13585 1 2161
mp 469 13586 2161
imp 12887 108
imp 2326 13588
spec 125 1 2161
spec 124 112 13590
spec 13589 234 13591
mp 587 13592 2161
mp 2696 13593 2161
mp 13025 13587 13594
intro 13595
intro 13596
gen 13597
mp 594 13579 13598
= 3640 127
imp 13600 89
all 13601
imp 13602 89
imp 10847 108
imp 12294 13604
spec 124 375 13590
spec 13605 112 13606
* 335 337
s 13608
= 7 13609
imp 13610 89
all 13611
imp 13612 89
* 1 13609
+ 13614 5
= 298 13615
imp 13616 89
all 13617
imp 13618 89
imp 13619 89
imp 13613 13620
imp 13621 89
= 8 298
imp 13623 89
all 13624
imp 13625 89
imp 13622 13626
= 8 327
imp 13628 89
all 13629
imp 13630 89
imp 947 13631
all 13632
= 8 253
imp 13634 89
all 13635
imp 13636 89
imp 12654 13637
all 13638
all 13639
spec 777 375 2161
spec 13640 234 13641
spec 13633 17 13642
spec 13627 1 13643
mp 12093 13644 2161
mp 13583 13607 13645
mp 13603 13646 2161
mp 587 13599 13647
imp 12177 13493
imp 6129 13649
all 13650
all 13651
imp 13652 89
all 13653
imp 13654 89
spec 13653 1 2161
= 5 234
imp 13657 89
= 374 337
imp 13659 89
all 13660
imp 13661 89
= 375 12767
imp 13663 89
all 13664
imp 13665 89
imp 13666 89
imp 12766 13667
imp 13668 89
= 127 12767
imp 13670 89
all 13671
imp 13672 89
imp 13673 89
imp 12766 13674
imp 13675 89
imp 13669 13676
imp 13662 13677
= 234 12147
imp 13679 89
all 13680
imp 13681 89
imp 13682 89
imp 12145 13683
imp 13684 89
imp 13531 13685
imp 369 13686
all 13687
spec 13688 5 2161
spec 13678 1 13689
mp 900 13690 2161
* 373 253
s 13692
= 7 13693
imp 13694 89
all 13695
imp 13696 89
* 1 13693
+ 13698 5
= 1035 13699
imp 13700 89
all 13701
imp 13702 89
imp 13703 89
imp 13697 13704
imp 13705 89
imp 13706 13669
imp 13662 13707
imp 12201 13531
imp 369 13709
all 13710
spec 13711 5 2161
spec 13708 1 13712
mp 900 13713 2161
mp 12154 13714 2161
mp 13206 13691 13715
intro 13716
spec 12297 234 12298
spec 12304 234 12305
mp 991 13719 2161
mp 2432 13718 13720
mp 13658 13721 2161
mp 900 13717 13722
mp 13087 2161 13723
intro 13724
* 6 298
s 13726
= 169 13727
imp 13728 89
all 13729
imp 13730 89
* 1 13727
+ 13732 17
= 127 13733
imp 13734 89
all 13735
imp 13736 89
imp 13737 89
imp 13731 13738
imp 13739 89
subst 4006 5 234 2161 4268
* 376 327
s 13742
= 7 13743
imp 13744 89
all 13745
imp 13746 89
* 1 13743
+ 13748 5
= 253 13749
imp 13750 89
all 13751
imp 13752 89
imp 13753 89
imp 13747 13754
imp 13755 89
* 338 298
s 13757
= 7 13758
imp 13759 89
all 13760
imp 13761 89
* 1 13758
+ 13763 5
= 127 13764
imp 13765 89
all 13766
imp 13767 89
imp 13768 89
imp 13762 13769
imp 13770 89
= 336 13743
imp 13772 89
all 13773
imp 13774 89
+ 13748 127
= 253 13776
imp 13777 89
all 13778
imp 13779 89
imp 13780 89
imp 13775 13781
imp 13782 89
* 338 253
s 13784
= 297 13785
imp 13786 89
all 13787
imp 13788 89
* 1 13785
+ 13790 234
= 1035 13791
imp 13792 89
all 13793
imp 13794 89
imp 13795 89
imp 13789 13796
imp 13797 89
= 7 13785
imp 13799 89
all 13800
imp 13801 89
+ 13790 5
= 1035 13803
imp 13804 89
all 13805
imp 13806 89
imp 13807 89
imp 13802 13808
imp 13809 89
imp 13810 4912
imp 13798 13811
* 299 1035
s 13813
= 169 13814
imp 13815 89
all 13816
imp 13817 89
* 1 13814
+ 13819 17
= 1156 13820
imp 13821 89
all 13822
imp 13823 89
imp 13824 89
imp 13818 13825
imp 13826 89
= 7 13814
imp 13828 89
all 13829
imp 13830 89
+ 13819 5
= 1156 13832
imp 13833 89
all 13834
imp 13835 89
imp 13836 89
imp 13831 13837
imp 13838 89
imp 13839 104
imp 13827 13840
all 13841
* 373 1156
s 13843
= 169 13844
imp 13845 89
all 13846
imp 13847 89
* 1 13844
+ 13849 17
= 1119 13850
imp 13851 89
all 13852
imp 13853 89
imp 13854 89
imp 13848 13855
imp 13856 89
= 7 13844
imp 13858 89
all 13859
imp 13860 89
+ 13849 5
= 1119 13862
imp 13863 89
all 13864
imp 13865 89
imp 13866 89
imp 13861 13867
imp 13868 89
imp 13869 104
imp 13857 13870
all 13871
all 13872
= 1148 685
imp 13874 89
all 13875
imp 13876 89
imp 13877 89
imp 683 13878
imp 13879 89
= 1148 835
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
imp 834 13885
imp 13886 89
imp 13887 104
imp 13880 13888
all 13889
all 13890
all 13891
spec 848 327 2161
spec 13892 298 13893
spec 13873 234 13894
spec 13842 112 13895
spec 13812 1 13896
mp 13783 13897 2161
mp 13756 13898 2161
subst 13771 112 1 13899 2161
intro 13900
* 6 253
s 13902
= 169 13903
imp 13904 89
all 13905
imp 13906 89
* 1 13903
+ 13908 17
= 1035 13909
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
imp 13907 13914
imp 13915 89
subst 10109 234 5 13741 10170
subst 13916 5 234 13917 2161
mp 13756 13901 13918
subst 13740 234 5 13741 13919
mp 13087 2161 13920
intro 13921
mp 13658 13725 13922
intro 13923
dne 13924
intro 13925
intro 13926
gen 13927
gen 13928
mp 13426 13656 13929
intro 13930
intro 13931
mp 13448 2161 2161
intro 13933
intro 13934
mp 13450 2161 13935
intro 13936
dne 13937
mp 13448 13932 13938
intro 13939
mp 13444 2161 2161
intro 13941
intro 13942
mp 13450 2161 13943
intro 13944
dne 13945
mp 13444 13940 13946
intro 13947
mp 13451 13948 2161
mp 13655 2161 13949
intro 13950
gen 13951
mp 13453 13648 13952
intro 13953
dne 13954
mp 13429 2161 13955
intro 13956
gen 13957
mp 13405 13422 13958
intro 13959
dne 13960
mp 13403 2161 13961
intro 13962
gen 13963
mp 13332 13392 13964
intro 13965
dne 13966
intro 13967
= 25 168
imp 13969 89
all 13970
imp 13971 89
imp 186 108
imp 13972 13973
spec 124 193 13590
spec 13974 17 13975
spec 102 1 2161
mp 102 13976 13977
mp 646 13978 2161
mp 504 13968 13979
intro 13980
intro 13981
gen 13982
mp 13352 13391 13983
mp 13335 13339 13984
intro 13985
intro 13986
intro 13987
gen 13988
gen 13989
gen 13990
gen 13991
mp 882 13322 13992
intro 13993
+ 693 5
= 13995 234
imp 13996 89
all 13997
imp 13998 89
imp 13999 89
imp 834 14000
imp 14001 89
+ 693 17
= 14003 234
imp 14004 89
all 14005
imp 14006 89
imp 14007 89
imp 683 14008
imp 14009 89
= 374 13431
imp 14011 89
all 14012
imp 14013 89
* 13431 1
+ 14015 112
= 14016 375
imp 14017 89
all 14018
imp 14019 89
imp 14020 89
imp 14014 14021
imp 14022 89
= 7 13431
imp 14024 89
all 14025
imp 14026 89
+ 14015 5
= 14028 375
imp 14029 89
all 14030
imp 14031 89
imp 14032 89
imp 14027 14033
imp 14034 89
imp 14035 4116
imp 14023 14036
* 13466 1
+ 14038 17
= 14039 337
imp 14040 89
all 14041
imp 14042 89
imp 14043 89
imp 13470 14044
imp 14045 89
= 7 13466
imp 14047 89
all 14048
imp 14049 89
+ 14038 5
= 14051 337
imp 14052 89
all 14053
imp 14054 89
imp 14055 89
imp 14050 14056
imp 14057 89
imp 14058 104
imp 14046 14059
all 14060
= 805 298
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
imp 804 14066
imp 14067 89
= 528 298
imp 14069 89
all 14070
imp 14071 89
imp 14072 89
imp 526 14073
imp 14074 89
imp 14075 104
imp 14068 14076
all 14077
all 14078
spec 824 127 2161
spec 14079 258 14080
spec 14061 5 14081
spec 14037 1 14082
+ 13436 5
= 375 14084
imp 14085 89
all 14086
imp 14087 89
imp 14088 89
imp 14027 14089
imp 14090 89
imp 14091 14035
* 736 1
+ 14093 5
= 14094 337
imp 14095 89
all 14096
imp 14097 89
imp 14098 89
imp 740 14099
imp 14100 89
imp 749 14101
all 14102
= 298 265
imp 14104 89
all 14105
imp 14106 89
imp 14107 89
imp 263 14108
imp 14109 89
= 542 298
imp 14111 89
all 14112
imp 14113 89
imp 14114 89
imp 263 14115
imp 14116 89
imp 14110 14117
all 14118
all 14119
spec 829 127 2161
spec 14120 112 14121
spec 14103 17 14122
spec 14092 5 14123
mp 692 14124 2161
mp 14010 14083 14125
spec 14092 1 14123
mp 842 14127 2161
mp 14002 14126 14128
intro 14129
intro 14130
gen 14131
gen 14132
gen 14133
gen 14134
gen 14135
mp 849 13994 14136
intro 14137
mp 263 2161 2161
intro 14139
intro 14140
mp 271 2161 14141
intro 14142
dne 14143
mp 263 2161 14144
mp 269 2161 2161
intro 14146
intro 14147
mp 271 2161 14148
intro 14149
dne 14150
spec 14005 1 2161
* 651 5
+ 14153 17
= 14154 1
subst 10174 127 265 2161 10313
= 14154 42
= 693 684
spec 66 259 2161
spec 14158 1 14159
refl 542
law 14161
subst 14157 541 264 14160 14162
subst 14155 265 127 14156 14163
mp 543 14152 14164
intro 14165
mp 14007 2161 14166
intro 14167
gen 14168
mp 268 14151 14169
intro 14170
dne 14171
mp 546 14145 14172
intro 14173
intro 14174
gen 14175
gen 14176
gen 14177
gen 14178
mp 830 14138 14179
intro 14180
imp 791 89
all 14182
+ 786 17
= 787 14184
= 10289 13140
imp 14186 4798
spec 10297 17 10298
spec 14187 786 14188
+ 7477 127
= 14190 1
+ 6317 112
+ 7477 112
= 14192 14193
imp 504 4116
imp 121 14195
spec 214 5 2161
spec 14196 1 14197
= 374 296
imp 14199 89
all 14200
imp 14201 89
+ 1376 112
= 14203 375
+ 6317 127
= 14205 375
imp 14206 204
imp 14204 14207
imp 2767 14208
+ 377 127
= 14210 337
+ 7880 234
= 14212 337
imp 14213 204
imp 14211 14214
imp 2905 14215
all 14216
= 2423 299
imp 14218 89
all 14219
imp 14220 89
+ 339 234
= 14222 298
+ 7720 17
= 14224 298
imp 14225 204
imp 14223 14226
imp 14221 14227
all 14228
all 14229
+ 300 112
= 14231 327
* 299 1
+ 14233 17
= 14234 327
imp 14235 204
imp 14232 14236
imp 3901 14237
all 14238
all 14239
all 14240
= 787 253
= 790 253
imp 14243 204
imp 14242 14244
imp 785 14245
all 14246
all 14247
all 14248
all 14249
spec 799 234 2161
spec 14250 127 14251
spec 14241 17 14252
spec 14230 112 14253
spec 14217 1 14254
spec 14209 5 14255
mp 14202 14256 2161
mp 791 14257 2161
mp 788 14258 2161
mp 108 14198 14259
= 14190 375
= 14192 375
imp 14262 504
imp 14261 14263
imp 3473 14264
+ 377 234
= 14266 337
+ 7880 127
= 14268 337
imp 14269 204
imp 14267 14270
imp 3603 14271
all 14272
+ 339 375
= 14274 298
imp 14275 14226
imp 3762 14276
all 14277
all 14278
spec 14241 112 14252
spec 14279 17 14280
spec 14273 5 14281
spec 14265 1 14282
mp 785 14283 2161
mp 788 14284 2161
mp 791 14285 2161
mp 204 14260 14286
subst 4006 5 1 14287 4268
subst 2234 1 5 14288 2236
refl 14184
law 14290
subst 14194 5 1 14289 14291
= 1 14203
refl 790
law 14294
subst 14293 790 234 2161 14295
subst 10158 790 14184 14292 14296
subst 14191 234 14184 14297 2161
mp 14185 14189 14298
mp 3283 2161 14299
intro 14300
gen 14301
mp 14183 2161 14302
intro 14303
dne 14304
mp 37 2161 14305
intro 14306
gen 14307
mp 808 2161 14308
intro 14309
dne 14310
intro 14311
mp 816 2161 2161
intro 14313
intro 14314
mp 818 2161 14315
intro 14316
dne 14317
mp 816 14312 14318
intro 14319
mp 526 2161 2161
intro 14321
intro 14322
mp 818 2161 14323
intro 14324
dne 14325
mp 526 14320 14326
intro 14327
mp 819 14328 2161
intro 14329
mp 809 2161 2161
intro 14331
intro 14332
mp 811 2161 14333
intro 14334
dne 14335
mp 809 14330 14336
intro 14337
mp 804 2161 2161
intro 14339
intro 14340
mp 811 2161 14341
intro 14342
dne 14343
mp 804 14338 14344
intro 14345
mp 812 14346 2161
intro 14347
intro 14348
gen 14349
gen 14350
gen 14351
gen 14352
mp 825 14181 14353
intro 14354
s 14190
+ 14356 1
= 14357 14190
imp 14358 89
all 14359
imp 14360 89
spec 181 787 2161
+ 14203 1
= 14363 14190
imp 14364 89
all 14365
imp 14366 89
= 14357 14203
imp 14368 89
all 14369
imp 14370 89
+ 7480 234
s 14372
+ 14373 1
+ 7476 127
= 14374 14375
imp 14376 89
all 14377
imp 14378 89
+ 14375 1
= 14380 5
imp 14381 89
all 14382
imp 14383 89
= 14374 5
imp 14385 89
all 14386
imp 14387 89
imp 14384 14388
imp 14379 14389
* 338 127
+ 14391 375
s 14392
+ 14393 1
= 14394 17
imp 14395 89
all 14396
imp 14397 89
= 14394 5
imp 14399 89
all 14400
imp 14401 89
imp 108 14402
imp 14398 14403
all 14404
s 787
spec 125 14406 2161
spec 14405 790 14407
spec 14390 787 14408
+ 7477 296
+ 14410 1
= 14411 14203
imp 14412 89
all 14413
imp 14414 89
= 14357 14410
imp 14416 89
all 14417
imp 14418 89
+ 7480 376
= 14374 14420
imp 14421 89
all 14422
imp 14423 89
+ 14420 1
= 14425 5
imp 14426 89
all 14427
imp 14428 89
imp 14429 14388
imp 14424 14430
+ 786 335
spec 14405 14432 14407
spec 14431 790 14433
+ 7477 335
+ 14435 1
= 14436 14410
imp 14437 89
all 14438
imp 14439 89
= 14357 14435
imp 14441 89
all 14442
imp 14443 89
+ 7480 296
= 14374 14445
imp 14446 89
all 14447
imp 14448 89
+ 14445 1
= 14450 5
imp 14451 89
all 14452
imp 14453 89
imp 14454 14388
imp 14449 14455
+ 786 373
spec 14405 14457 14407
spec 14456 14432 14458
= 14406 14457
= 14356 1
imp 14461 14388
spec 110 14406 2161
spec 14462 14457 14463
= 1 14435
addS 786 112
law 14466
refl 14457
law 14468
subst 14465 14457 14406 14467 14469
mp 14460 14464 14470
mp 14444 14459 14471
+ 7477 1
= 14473 7477
imp 14474 89
all 14475
imp 14476 89
+ 7480 1
= 14478 7480
imp 14479 89
all 14480
imp 14481 89
+ 7480 5
= 14450 14483
imp 14484 89
all 14485
imp 14486 89
imp 3300 14487
imp 14482 14488
+ 14391 1
= 14490 14391
imp 14491 89
all 14492
imp 14493 89
+ 14391 17
+ 14495 1
+ 14391 5
= 14496 14497
imp 14498 89
all 14499
imp 14500 89
imp 108 14501
imp 14494 14502
all 14503
+ 12469 1
= 14505 112
imp 14506 89
all 14507
imp 14508 89
+ 12469 17
+ 14510 1
= 14511 135
imp 14512 89
all 14513
imp 14514 89
imp 108 14515
imp 14509 14516
all 14517
all 14518
spec 144 786 2161
spec 14519 786 14520
spec 14504 373 14521
spec 14489 335 14522
spec 92 786 2161
mp 14477 14523 14524
mp 785 14525 2161
mp 14440 14472 14526
mp 14419 14434 14527
+ 1376 1
= 14529 14203
imp 14530 89
all 14531
imp 14532 89
= 14411 1376
imp 14534 89
all 14535
imp 14536 89
= 14425 7476
imp 14538 89
all 14539
imp 14540 89
+ 7476 1
= 14542 5
imp 14543 89
all 14544
imp 14545 89
imp 14546 14429
imp 14541 14547
+ 14391 338
+ 14549 1
= 14550 17
imp 14551 89
all 14552
imp 14553 89
= 14550 5
imp 14555 89
all 14556
imp 14557 89
imp 108 14558
imp 14554 14559
all 14560
spec 125 14432 2161
spec 14561 789 14562
spec 14548 790 14563
* 296 168
+ 14565 1
= 14566 1376
imp 14567 89
all 14568
imp 14569 89
= 14411 14565
imp 14571 89
all 14572
imp 14573 89
* 376 373
= 14425 14575
imp 14576 89
all 14577
imp 14578 89
+ 14575 1
= 14580 5
imp 14581 89
all 14582
imp 14583 89
imp 14584 14429
imp 14579 14585
* 335 6
spec 14561 14587 14562
spec 14586 789 14588
= 14432 14587
= 14410 1
imp 14591 14429
spec 110 14432 2161
spec 14592 14587 14593
= 1 14565
mulS 335 5
law 14596
refl 14587
law 14598
subst 14595 14587 14432 14597 14599
mp 14590 14594 14600
mp 14574 14589 14601
= 14580 377
imp 14603 89
all 14604
imp 14605 89
imp 10851 14606
imp 11014 14607
= 1097 338
imp 14609 89
all 14610
imp 14611 89
+ 6320 1
= 14613 339
imp 14614 89
all 14615
imp 14616 89
imp 108 14617
imp 14612 14618
all 14619
* 299 17
+ 14621 1
= 14622 148
imp 14623 89
all 14624
imp 14625 89
imp 108 14626
imp 2974 14627
all 14628
all 14629
spec 157 335 2161
spec 14630 335 14631
spec 14620 6 14632
spec 14608 1 14633
mp 11010 14634 11048
mp 186 14635 2161
mp 14570 14602 14636
mp 14537 14564 14637
= 790 790
spec 14531 17 2161
mp 14639 14640 14295
intro 14641
mp 14533 14638 14642
mp 14415 14528 14643
mp 14371 14409 14644
= 790 787
= 14203 1
imp 14647 14384
spec 110 790 2161
spec 14648 787 14649
= 1 14190
refl 787
law 14652
subst 14651 787 234 2161 14653
subst 14647 234 787 14654 2161
mp 14646 14650 14655
mp 14367 14645 14656
mp 14361 14362 14657
intro 14658
mp 186 14659 11246
intro 14660
dne 14661
intro 14662
intro 14663
intro 14664
gen 14665
gen 14666
gen 14667
gen 14668
gen 14669
gen 14670
mp 800 14355 14671
intro 14672
imp 2234 89
spec 210 1 2161
spec 209 5 14675
imp 512 504
spec 206 5 2161
spec 14677 1 14678
mp 200 14679 2161
mp 204 14676 14680
imp 4116 121
spec 110 5 2161
spec 14682 1 14683
subst 2234 1 5 2161 2236
mp 104 14684 14685
mp 108 2161 14686
intro 14687
mp 14674 14681 14688
intro 14689
gen 14690
gen 14691
mp 781 14673 14692
intro 14693
+ 5 264
= 14695 127
spec 2324 264 2161
* 5 651
+ 17 14698
= 14699 1
= 25 42
spec 15 5 2161
spec 14701 264 14702
subst 14700 265 127 14156 14703
mp 14696 14697 14704
intro 14705
mp 2326 2161 14706
intro 14707
gen 14708
mp 268 14151 14709
intro 14710
dne 14711
intro 14712
gen 14713
gen 14714
gen 14715
gen 14716
mp 778 14694 14717
intro 14718
* 6 234
s 14720
* 14721 1
* 13431 17
s 14723
= 14722 14724
imp 14725 89
all 14726
imp 14727 89
imp 4239 14728
all 14729
imp 14730 89
all 14731
imp 204 591
imp 469 14733
all 14734
* 6 375
s 14736
* 14737 1
* 12080 17
s 14739
= 14738 14740
imp 14741 89
all 14742
imp 14743 89
imp 646 14744
all 14745
imp 14746 89
all 14747
imp 14748 89
imp 14735 14749
imp 583 14750
spec 665 17 2161
spec 14751 5 14752
mp 716 14753 2161
mp 723 14754 2161
+ 13436 112
= 5 14756
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
imp 14014 14761
imp 14762 89
imp 915 13087
imp 900 14764
all 14765
all 14766
imp 14767 89
imp 14763 14768
imp 14769 89
imp 14770 89
all 14771
imp 14772 89
s 14153
* 650 234
+ 14775 17
* 14774 14776
+ 234 14777
= 14778 685
imp 14779 89
all 14780
imp 14781 89
imp 14782 89
imp 683 14783
imp 14784 89
* 13466 112
s 14786
* 13465 337
+ 14788 127
* 14787 14789
+ 337 14790
= 14791 742
imp 14792 89
all 14793
imp 14794 89
imp 14795 89
imp 740 14796
imp 14797 89
imp 749 14798
imp 734 14799
all 14800
all 14801
imp 14802 89
imp 14785 14803
imp 14804 89
s 541
* 258 127
+ 14807 5
* 14806 14808
+ 127 14809
spec 14771 14810 2161
= 25 650
imp 14812 89
all 14813
imp 14814 89
imp 121 12303
spec 175 5 2161
spec 14816 258 14817
= 128 650
imp 14819 89
all 14820
imp 14821 89
imp 12887 121
imp 2664 14823
= 128 17
imp 14825 89
all 14826
imp 14827 89
imp 108 853
imp 14828 14829
all 14830
spec 125 5 2161
spec 14831 112 14832
spec 14824 258 14833
mp 2293 14834 2161
+ 11981 1
= 14836 650
imp 14837 89
all 14838
imp 14839 89
= 128 11981
imp 14841 89
all 14842
imp 14843 89
* 51 234
= 2490 14845
imp 14846 89
all 14847
imp 14848 89
+ 14845 1
= 14850 5
imp 14851 89
all 14852
imp 14853 89
imp 14854 12887
imp 14849 14855
= 1104 17
imp 14857 89
all 14858
imp 14859 89
imp 108 12894
imp 14860 14861
all 14862
spec 125 112 2161
spec 14863 7505 14864
spec 14856 258 14865
= 112 7505
imp 4912 12887
spec 110 112 2161
spec 14868 7505 14869
= 1 11981
spec 56 112 2161
refl 7505
law 14873
subst 14871 7505 112 14872 14874
mp 14867 14870 14875
mp 14844 14866 14876
= 14850 786
imp 14878 89
all 14879
imp 14880 89
imp 12887 14881
imp 6179 14882
= 456 296
imp 14884 89
all 14885
imp 14886 89
+ 7502 1
= 14888 1376
imp 14889 89
all 14890
imp 14891 89
imp 108 14892
imp 14887 14893
all 14894
= 14888 148
imp 14896 89
all 14897
imp 14898 89
imp 108 14899
imp 716 14900
all 14901
all 14902
spec 157 51 2161
spec 14903 168 14904
spec 14895 112 14905
spec 14883 112 14906
mp 6175 14907 6188
spec 92 112 2161
mp 4071 14908 14909
mp 14840 14877 14910
mp 14822 14835 14911
mp 14815 14818 14912
mp 683 2161 14913
* 1 14808
+ 14915 127
* 14916 259
+ 14917 5
= 14810 14918
spec 14780 14916 2161
s 693
* 14921 14776
+ 234 14922
* 1 14776
+ 14924 234
* 14925 651
+ 14926 17
= 14923 14927
s 14015
* 13430 375
+ 14930 5
* 14929 14931
+ 375 14932
* 1 14931
+ 14934 375
* 14935 13431
+ 14936 5
= 14933 14937
all 14938
s 14038
* 13465 17
+ 14941 5
* 14940 14942
+ 17 14943
* 1 14942
+ 14945 17
* 14946 13466
+ 14947 5
= 14944 14948
all 14949
all 14950
spec 678 258 2161
spec 14951 127 14952
spec 14939 5 14953
spec 14928 1 14954
mp 14919 14920 14955
intro 14956
mp 14782 14914 14957
intro 14958
mp 14785 2161 14959
= 14093 14790
imp 14961 89
all 14962
imp 14963 89
* 12629 1
= 14965 5
imp 14966 89
all 14967
imp 14968 89
+ 298 5
= 14970 12666
imp 14971 89
all 14972
imp 14973 89
imp 14974 89
imp 12665 14975
imp 14976 89
imp 14969 14977
imp 12673 14978
+ 14930 112
* 14724 14980
= 169 12675
imp 14982 89
all 14983
imp 14984 89
+ 12680 17
= 327 14986
imp 14987 89
all 14988
imp 14989 89
imp 14990 89
imp 14985 14991
imp 14992 89
* 12675 1
= 14994 5
imp 14995 89
all 14996
imp 14997 89
+ 327 5
= 14999 14986
imp 15000 89
all 15001
imp 15002 89
imp 15003 89
imp 14985 15004
imp 15005 89
imp 14998 15006
imp 14993 15007
all 15008
= 169 13214
imp 15010 89
all 15011
imp 15012 89
+ 13219 17
= 253 15014
imp 15015 89
all 15016
imp 15017 89
imp 15018 89
imp 15013 15019
imp 15020 89
* 13214 1
= 15022 5
imp 15023 89
all 15024
imp 15025 89
+ 253 5
= 15027 15014
imp 15028 89
all 15029
imp 15030 89
imp 15031 89
imp 15013 15032
imp 15033 89
imp 15026 15034
imp 15021 15035
all 15036
all 15037
= 1035 685
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
imp 683 15043
imp 15044 89
+ 1035 5
= 15046 685
imp 15047 89
all 15048
imp 15049 89
imp 15050 89
imp 683 15051
imp 15052 89
imp 697 15053
imp 15045 15054
all 15055
all 15056
all 15057
spec 711 375 2161
spec 15058 234 15059
spec 15038 5 15060
spec 15009 1 15061
spec 14979 14981 15062
mp 749 15063 2161
= 14093 14787
imp 15065 89
all 15066
imp 15067 89
* 376 337
s 15069
* 15070 127
s 15071
= 14965 15072
imp 15073 89
all 15074
imp 15075 89
* 15072 5
= 14965 15077
imp 15078 89
all 15079
imp 15080 89
imp 15076 15081
= 14994 17
imp 15083 89
all 15084
imp 15085 89
= 14994 69
imp 15087 89
all 15088
imp 15089 89
imp 15086 15090
all 15091
spec 489 14721 2161
spec 15092 14724 15093
spec 15082 14980 15094
= 7 375
imp 15096 89
all 15097
imp 15098 89
* 6 337
s 15100
* 15101 1
= 15102 15072
imp 15103 89
all 15104
imp 15105 89
imp 15099 15106
spec 15107 5 2161
mp 734 15108 2161
mp 15068 15095 15109
mp 14964 15064 15110
intro 15111
intro 15112
gen 15113
gen 15114
mp 14802 14960 15115
intro 15116
mp 14805 14811 15117
intro 15118
mp 14773 2161 15119
intro 15120
gen 15121
mp 14732 14755 15122
intro 15123
dne 15124
intro 15125
intro 15126
intro 15127
gen 15128
gen 15129
gen 15130
gen 15131
mp 773 14719 15132
intro 15133
mp 683 2161 2161
intro 15135
intro 15136
mp 691 2161 15137
intro 15138
dne 15139
mp 683 2161 15140
mp 689 2161 2161
intro 15142
intro 15143
mp 691 2161 15144
intro 15145
dne 15146
+ 375 17
= 15148 14756
imp 15149 89
all 15150
imp 15151 89
= 14015 17
imp 15153 89
all 15154
+ 13471 127
= 1467 15156
imp 15157 89
all 15158
imp 15159 89
* 8 13431
+ 15161 112
= 15148 15162
spec 15158 8 2161
* 18 13466
+ 15165 127
= 13140 15166
* 5 13431
+ 15168 112
subst 9996 375 15169 2161 10105
* 17 13466
+ 15171 127
+ 15172 1
= 15173 15166
* 13466 5
= 1 15175
refl 14015
law 15177
subst 15176 14015 17 2161 15178
subst 3311 17 14015 15179 3313
+ 15172 15175
= 15181 1
* 1 8149
+ 4938 112
+ 8150 15184
+ 5 15185
+ 8678 15186
+ 15183 15187
+ 1 15188
= 1 15166
= 15166 1
+ 8150 4938
+ 5 15192
+ 8678 15193
+ 15183 15194
+ 1 15195
+ 15196 112
+ 8170 4940
+ 17 15198
+ 6004 15199
+ 9386 15200
+ 5 15201
+ 15202 127
= 15203 1
+ 15195 112
+ 1 15205
+ 15201 127
+ 5 15207
= 15208 8
= 15207 1
+ 15194 112
+ 15183 15211
+ 15200 127
+ 9386 15213
+ 9386 1
= 15214 15215
= 15213 1
+ 15193 112
+ 8678 15218
+ 15199 127
+ 6004 15220
+ 6004 1
= 15221 15222
= 15220 1
+ 15192 112
+ 5 15225
+ 15198 127
+ 17 15227
= 15228 25
+ 15198 1
+ 4940 1
+ 8170 15231
= 15230 15232
+ 8307 5
+ 15234 1
+ 8307 8
= 15235 15236
all 15237
spec 23 8150 2161
spec 15238 4938 15239
spec 15233 112 15240
refl 15226
law 15242
subst 15229 15225 15185 15241 15243
+ 15199 1
+ 17 15230
= 15245 15246
+ 112 8
= 159 15248
all 15249
spec 23 5 2161
spec 15250 15192 15251
spec 15247 112 15252
subst 15224 15226 15186 15244 15253
refl 15219
law 15255
subst 15223 15218 15186 15254 15256
+ 15200 1
+ 6004 15245
= 15258 15259
+ 6006 5
+ 15261 1
+ 6006 8
= 15262 15263
all 15264
spec 23 8678 2161
spec 15265 15193 15266
spec 15260 112 15267
subst 15217 15219 15187 15257 15268
refl 15212
law 15270
subst 15216 15211 15187 15269 15271
+ 15201 1
+ 9386 15258
= 15273 15274
+ 9393 5
+ 15276 1
+ 9393 8
= 15277 15278
all 15279
spec 23 15183 2161
spec 15280 15194 15281
spec 15275 112 15282
subst 15210 15212 15188 15272 15283
refl 15206
law 15285
subst 15209 15205 15188 15284 15286
+ 15202 1
+ 5 15273
= 15288 15289
spec 23 1 2161
spec 22 15195 15291
spec 15290 112 15292
subst 15204 15206 15189 15287 15293
= 15166 10289
= 15165 1
+ 8149 234
+ 51 15297
* 13 15298
+ 5 17
+ 8141 375
+ 51 15301
* 15300 15302
= 15303 1
+ 15183 8678
+ 1 15305
+ 15306 15193
+ 9386 6004
+ 5 15308
+ 15309 15199
= 15310 1
+ 15305 15193
+ 1 15312
+ 15308 15199
+ 5 15314
= 15315 8
+ 15308 1
+ 9386 15222
= 15317 15318
spec 15280 8678 15281
spec 15319 15193 15320
refl 15313
law 15322
subst 15316 15312 15195 15321 15323
+ 15309 1
+ 5 15317
= 15325 15326
spec 22 15305 15291
spec 15327 15193 15328
subst 15311 15313 15196 15324 15329
* 1 15298
* 5 15298
+ 15331 15332
* 5 15302
* 17 15302
+ 15334 15335
= 15336 1
+ 15306 15332
+ 15309 15335
= 15339 15325
= 15335 1
* 5 15297
+ 4752 15342
* 17 51
* 17 15301
+ 15344 15345
= 15346 1
+ 5 15342
+ 17 15345
= 15349 25
+ 8141 1
* 17 15351
+ 8170 70
= 15352 15353
spec 9334 8149 9335
spec 15354 234 15355
refl 15348
law 15357
subst 15350 15342 15192 15356 15358
+ 1 15345
= 15346 15360
spec 53 5 2161
refl 15343
law 15363
subst 15361 4752 5 15362 15364
subst 15347 15348 15193 15359 15365
* 17 456
+ 15344 70
= 15367 15368
spec 9334 51 9335
spec 15369 15297 15370
subst 15341 15343 15193 15366 15371
refl 15338
law 15373
subst 15340 15332 15193 15372 15374
+ 1 15335
= 15336 15376
= 15334 1
* 1 15297
+ 52 15379
* 5 15301
+ 4752 15381
= 15382 1
+ 1 15379
+ 5 15381
= 15385 8
* 5 15351
+ 9386 59
= 15387 15388
spec 74 1 2161
spec 73 8149 15390
spec 15389 234 15391
refl 15384
law 15393
subst 15386 15379 15305 15392 15394
+ 1 15381
= 15382 15396
refl 15380
law 15398
subst 15397 52 1 4755 15399
subst 15383 15384 15306 15395 15400
* 5 456
+ 4752 59
= 15402 15403
spec 73 51 15390
spec 15404 15297 15405
subst 15378 15380 15306 15401 15406
refl 15333
law 15408
subst 15377 15331 15306 15407 15409
subst 15337 15338 15307 15375 15410
* 15300 1
+ 59 70
= 15412 15413
spec 80 1 2161
spec 79 5 15415
spec 15414 15298 15416
subst 15304 15333 15307 15411 15417
subst 15304 15307 15196 15330 15418
* 13 13431
* 15300 13466
= 15421 15412
= 13466 1
+ 15297 51
+ 15301 51
= 15425 1
+ 8149 7275
+ 8141 456
+ 51 15351
= 15428 15429
+ 8172 8
+ 8172 1
+ 5 15432
= 15431 15433
all 15434
spec 34 8149 2161
spec 15435 51 15436
spec 15430 234 15437
+ 8149 7304
+ 8141 7170
= 15440 15351
refl 15439
law 15442
subst 15441 7304 7275 7307 15443
+ 15301 1
+ 8141 1104
= 15445 15446
+ 8172 5
+ 15448 1
= 15449 15431
all 15450
spec 23 8149 2161
spec 15451 234 15452
spec 15447 51 15453
subst 15426 15439 15427 15444 15454
subst 15426 15427 15298 15438 15455
s 15297
= 1 15425
+ 15297 0
s 15459
+ 15301 0
s 15461
= 15462 193
add0 15297
law 15464
refl 15460
law 15466
subst 15463 15459 15297 15465 15467
addS 15297 0
law 15469
subst 15426 15460 15457 15468 15470
refl 15424
law 15472
subst 15458 15424 15457 15471 15473
= 13466 193
= 13465 1
+ 51 127
* 15477 234
* 7275 375
= 15479 1
+ 234 8149
spec 7305 8149 7306
+ 14845 8149
* 51 375
+ 15484 8141
+ 1 8141
= 15485 15486
spec 56 234 2161
refl 15483
law 15489
subst 15487 14845 234 15488 15490
= 9341 9343
spec 7566 127 7567
spec 15492 234 15493
subst 15480 15483 15481 15491 15494
subst 15480 15481 15297 15482 15495
= 13465 4931
= 296 1
+ 127 51
spec 9795 51 9796
= 1 7304
= 7304 1
s 4579
= 7311 193
add0 127
law 15505
refl 15503
law 15507
subst 15504 4579 127 15506 15508
addS 127 0
law 15510
subst 15502 15503 335 15509 15511
refl 15499
law 15513
subst 15501 15499 335 15512 15514
subst 15498 15499 15477 15500 15515
refl 13430
law 15517
subst 15497 335 15477 15516 15518
subst 15476 15478 15297 15496 15519
refl 13431
law 15521
subst 15475 13430 15297 15520 15522
subst 15423 15457 15424 15474 15523
subst 15423 15424 15298 15456 15524
refl 15420
law 15526
subst 15422 13431 15298 15525 15527
= 15165 13471
spec 14701 1 14702
refl 15161
law 15531
subst 15529 8 13 15530 15532
subst 15296 15420 15299 15528 15533
subst 15296 15299 15196 15419 15534
refl 15162
law 15536
subst 15295 15161 15196 15535 15537
subst 15191 15197 15189 15294 15538
subst 15190 15162 15189 15539 15537
+ 15186 15306
+ 4940 127
+ 8170 15542
+ 17 15543
+ 15544 15309
= 15545 1
+ 8678 15185
+ 15183 15547
+ 1 15548
+ 5 15549
+ 6004 15543
+ 9386 15551
+ 5 15552
+ 17 15553
= 15554 1
+ 5 15548
+ 1 15556
+ 17 15552
+ 5 15558
= 15559 8
= 15558 1
+ 5 15547
+ 15183 15562
+ 17 15551
+ 9386 15564
= 15565 15215
+ 17 15222
+ 6004 25
= 15567 15568
+ 5 113
= 15248 15570
all 15571
spec 34 5 2161
spec 15572 8678 15573
spec 15569 15185 15574
refl 15563
law 15576
subst 15566 15562 15187 15575 15577
+ 17 15215
+ 9386 25
= 15579 15580
spec 15572 15183 15573
spec 15581 15547 15582
subst 15561 15563 15188 15578 15583
refl 15557
law 15585
subst 15560 15556 15188 15584 15586
spec 15572 1 15573
spec 32 15548 15588
subst 15555 15557 15189 15587 15589
+ 15185 15306
+ 5 15591
+ 15543 15309
+ 17 15593
= 15594 25
= 15593 1
+ 8678 15184
+ 15183 15597
+ 1 15598
+ 8150 15599
+ 6004 15542
+ 9386 15601
+ 5 15602
+ 8170 15603
= 15604 1
+ 8150 15598
+ 1 15606
+ 8170 15602
+ 5 15608
= 15609 8
= 15608 1
+ 8150 15597
+ 15183 15612
+ 8170 15601
+ 9386 15614
= 15615 15215
+ 8170 15222
+ 8170 1
+ 6004 15618
= 15617 15619
+ 8307 1
+ 5 15621
= 15236 15622
all 15623
spec 34 8150 2161
spec 15624 8678 15625
spec 15620 15184 15626
refl 15613
law 15628
subst 15616 15612 15547 15627 15629
+ 8170 15215
+ 9386 15618
= 15631 15632
spec 15624 15183 15625
spec 15633 15597 15634
subst 15611 15613 15548 15630 15635
refl 15607
law 15637
subst 15610 15606 15548 15636 15638
+ 8170 8
+ 5 15618
= 15640 15641
spec 15624 1 15625
spec 15642 15598 15643
subst 15605 15607 15549 15639 15644
+ 15184 15306
+ 8150 15646
+ 15542 15309
+ 8170 15648
= 15649 15618
= 15648 1
+ 8678 112
+ 15183 15652
+ 1 15653
+ 4938 15654
+ 6004 127
+ 9386 15656
+ 5 15657
+ 4940 15658
= 15659 1
+ 4938 15653
+ 1 15661
+ 4940 15657
+ 5 15663
= 15664 8
= 15663 1
+ 4938 15652
+ 15183 15667
+ 4940 15656
+ 9386 15669
= 15670 15215
+ 4940 15222
+ 6004 15231
= 15672 15673
+ 7595 8
+ 5 7611
= 15675 15676
all 15677
spec 34 4938 2161
spec 15678 8678 15679
spec 15674 112 15680
refl 15668
law 15682
subst 15671 15667 15597 15681 15683
+ 4940 15215
+ 9386 15231
= 15685 15686
spec 15678 15183 15679
spec 15687 15652 15688
subst 15666 15668 15598 15684 15689
refl 15662
law 15691
subst 15665 15661 15598 15690 15692
+ 4940 8
+ 5 15231
= 15694 15695
spec 15678 1 15679
spec 15696 15653 15697
subst 15660 15662 15599 15693 15698
+ 112 15306
+ 4938 15700
+ 127 15309
+ 4940 15702
= 15703 15231
= 15702 1
+ 112 15305
+ 1 15706
+ 127 15308
+ 5 15708
= 15709 8
= 15708 1
+ 112 8678
+ 15183 15712
+ 127 6004
+ 9386 15714
= 15715 15215
= 128 10289
spec 15 112 2161
spec 15717 8678 15718
refl 15713
law 15720
subst 15716 15712 15652 15719 15721
+ 127 15215
+ 9386 128
= 15723 15724
+ 234 8
+ 5 2490
= 15726 15727
all 15728
spec 34 112 2161
spec 15729 15183 15730
spec 15725 8678 15731
subst 15711 15713 15653 15722 15732
refl 15707
law 15734
subst 15710 15706 15653 15733 15735
+ 5 128
= 7639 15737
spec 15729 1 15730
spec 15738 15305 15739
subst 15705 15707 15654 15736 15740
refl 15701
law 15742
subst 15704 15700 15654 15741 15743
+ 15542 1
+ 4940 128
= 15745 15746
+ 7595 5
+ 15748 1
= 15749 15675
all 15750
spec 23 4938 2161
spec 15751 112 15752
spec 15747 15306 15753
subst 15651 15701 15655 15744 15754
subst 15651 15655 15599 15699 15755
refl 15647
law 15757
subst 15650 15646 15599 15756 15758
+ 15543 1
+ 8170 15745
= 15760 15761
spec 15238 15184 15239
spec 15762 15306 15763
subst 15596 15647 15600 15759 15764
subst 15596 15600 15549 15645 15765
refl 15592
law 15767
subst 15595 15591 15549 15766 15768
+ 15544 1
+ 17 15760
= 15770 15771
spec 15250 15185 15251
spec 15772 15306 15773
subst 15546 15592 15550 15769 15774
subst 15546 15550 15189 15590 15775
+ 15186 14015
+ 15544 15175
= 15778 15770
= 15175 1
* 15298 1
* 15302 5
= 15782 1
* 15297 1
+ 55 15784
* 15301 5
+ 238 15786
= 15787 1
+ 1 15784
+ 5 15786
= 15790 8
= 15786 1
* 8149 1
+ 15793 8686
* 8141 5
+ 15795 6012
= 15796 1
+ 15183 8686
+ 9386 6012
= 15799 15215
refl 15798
law 15801
subst 15800 8686 8678 8691 15802
= 15796 9350
= 15795 1
* 127 8678
* 234 6004
= 15807 1
* 8727 234
* 4938 1
* 5 8686
= 15810 15811
spec 85 127 8683
spec 15812 234 15813
* 8649 234
* 4951 375
= 15816 4931
= 8686 8678
spec 66 127 2161
spec 15818 1 15819
refl 15815
law 15821
subst 15817 8649 8727 15820 15822
= 1 15816
spec 9065 1 9066
spec 8633 234 15825
subst 15824 15815 15806 15826 15822
subst 15808 15815 15809 15823 15827
subst 15808 15809 15183 15814 15828
* 127 8686
* 234 6012
= 15831 8686
refl 15830
law 15833
subst 15832 8686 8678 8691 15834
spec 9560 1 9561
subst 15805 15830 15806 15835 15836
subst 15805 15806 15183 15829 15837
refl 15794
law 15839
subst 15804 15793 15183 15838 15840
subst 15797 15798 15305 15803 15841
* 15301 1
+ 9558 4904
= 15843 15844
* 15448 1
+ 9584 59
= 15846 15847
all 15848
spec 80 8149 2161
spec 15849 234 15850
spec 15845 1 15851
subst 15792 15794 15305 15842 15852
refl 15789
law 15854
subst 15791 15784 15305 15853 15855
+ 1 15786
= 15787 15857
refl 15785
law 15859
subst 15858 55 1 9352 15860
subst 15788 15789 15306 15856 15861
* 15302 1
+ 55 15843
= 15863 15864
spec 7566 15297 7567
spec 15865 1 15866
subst 15783 15785 15306 15862 15867
= 15175 64
subst 15869 13431 15298 15525 15178
subst 15780 15781 15306 15868 15870
refl 15777
law 15872
subst 15779 14015 15306 15871 15873
+ 1 15175
= 15181 15875
= 15172 1
= 15172 10289
= 15171 1
= 15171 70
refl 15168
law 15881
subst 15880 13431 15298 15525 15882
subst 15879 15332 15193 15372 15883
refl 15169
law 15885
subst 15878 15168 15193 15884 15886
subst 15877 15218 15186 15254 15887
+ 15169 14015
refl 15889
law 15890
subst 15876 15169 15186 15888 15891
subst 15182 15777 15541 15874 15892
subst 15182 15541 15189 15776 15893
subst 15182 15189 15162 15540 15894
subst 15174 14015 17 15180 15895
subst 15167 15169 375 15170 15896
mp 15163 15164 15897
intro 15898
mp 15160 2161 15899
intro 15900
gen 15901
mp 15155 2161 15902
intro 15903
dne 15904
mp 15152 2161 15905
intro 15906
gen 15907
mp 688 15147 15908
intro 15909
dne 15910
mp 702 15141 15911
intro 15912
intro 15913
intro 15914
gen 15915
gen 15916
gen 15917
gen 15918
gen 15919
mp 712 15134 15920
intro 15921
+ 9989 17
* 883 15923
+ 112 15924
= 15925 1
* 1 4923
* 112 112
* 17 15928
* 1 15929
+ 17 4923
+ 5 15931
+ 15930 15932
+ 15927 15933
+ 8137 15934
+ 64 15935
* 5 15923
+ 15937 112
* 15938 335
+ 15939 17
= 1 15940
= 15940 1
+ 15930 15931
+ 15927 15943
+ 8137 15944
+ 64 15945
+ 15946 5
* 112 127
* 5 15948
* 127 127
* 112 15950
* 5 15951
+ 112 15948
+ 15952 15953
+ 15949 15954
+ 8183 15955
+ 4921 15956
+ 15957 17
= 15958 1
+ 15945 5
+ 64 15960
+ 15956 17
+ 4921 15962
= 15963 8902
= 15962 1
+ 15944 5
+ 8137 15966
+ 15955 17
+ 8183 15968
= 15969 8212
= 15968 1
+ 15943 5
+ 15927 15972
+ 15954 17
+ 15949 15974
+ 15949 1
= 15975 15976
= 15974 1
+ 15931 5
+ 15930 15979
+ 15953 17
+ 15952 15981
+ 15952 1
= 15982 15983
= 15981 1
+ 5 4923
+ 17 15986
+ 112 25
+ 17 113
= 15988 15989
all 15738
spec 34 17 2161
spec 15991 5 15992
spec 15990 4923 15993
+ 17 8880
+ 15948 17
+ 112 15996
= 15997 113
+ 15948 1
+ 1 15948
= 15999 16000
spec 15 4923 2161
spec 16001 5 16002
refl 15995
law 16004
subst 15998 8880 15986 16003 16005
+ 15953 1
+ 112 15999
= 16007 16008
spec 7641 4923 7642
spec 16009 5 16010
subst 15985 15995 15987 16006 16011
subst 15985 15987 15932 15994 16012
refl 15980
law 16014
subst 15984 15979 15932 16013 16015
+ 15954 1
+ 15952 16007
= 16017 16018
* 234 234
* 127 16020
* 17 16021
+ 16022 5
+ 16023 1
+ 16022 8
= 16024 16025
all 16026
spec 23 15930 2161
spec 16027 15931 16028
spec 16019 5 16029
subst 15978 15980 15933 16016 16030
refl 15973
law 16032
subst 15977 15972 15933 16031 16033
+ 15955 1
+ 15949 16017
= 16035 16036
* 17 8149
+ 16038 5
+ 16039 1
+ 16038 8
= 16040 16041
all 16042
spec 23 15927 2161
spec 16043 15943 16044
spec 16037 5 16045
subst 15971 15973 15934 16034 16046
refl 15967
law 16048
subst 15970 15966 15934 16047 16049
+ 15956 1
+ 8183 16035
= 16051 16052
spec 8588 15944 8589
spec 16053 5 16054
subst 15965 15967 15935 16050 16055
refl 15961
law 16057
subst 15964 15960 15935 16056 16058
+ 15957 1
+ 4921 16051
= 16060 16061
spec 9815 15945 9816
spec 16062 5 16063
subst 15959 15961 15936 16059 16064
= 15940 42
= 15939 1
+ 15927 17
+ 64 16068
+ 51 112
* 16069 16070
+ 15949 112
+ 4921 16072
* 16073 15477
= 16074 1
+ 64 8137
+ 16076 15944
+ 4921 8183
+ 16078 1
+ 4921 8212
= 16079 16080
spec 9815 8137 9816
spec 16081 15944 16082
* 64 16070
* 16068 16070
+ 16084 16085
* 4921 15477
* 16072 15477
+ 16087 16088
= 16089 1
+ 16076 16085
+ 16078 16088
= 16092 16079
= 16088 1
+ 15927 15930
+ 16095 15931
+ 15949 15952
+ 16097 1
+ 15949 15983
= 16098 16099
spec 16043 15930 16044
spec 16100 15931 16101
* 15927 16070
* 17 16070
+ 16103 16104
* 15949 15477
* 112 15477
+ 16106 16107
= 16108 1
+ 16095 16104
+ 16097 16107
= 16111 16098
= 16107 1
+ 15344 4923
* 112 51
+ 16115 15948
= 16116 16000
spec 53 17 2161
refl 16114
law 16119
subst 16117 15344 17 16118 16120
* 112 456
+ 16115 478
= 16122 16123
* 127 8
* 127 5
+ 16126 8649
= 16125 16127
all 16128
spec 74 17 2161
spec 16129 51 16130
spec 16124 112 16131
subst 16113 16114 15931 16121 16132
refl 16110
law 16134
subst 16112 16104 15931 16133 16135
+ 1 16107
= 16108 16137
= 16106 1
* 15927 51
* 15927 112
+ 16140 16141
* 15949 51
* 15949 127
+ 16143 16144
= 16145 1
+ 15927 16141
+ 15949 16144
= 16148 15976
= 16144 1
* 4923 112
* 1 16151
* 15948 127
* 5 16153
= 16154 59
* 15948 1
* 112 8649
= 16156 16157
* 16126 1
* 127 59
= 16159 16160
all 16161
spec 86 17 2161
spec 16162 112 16163
spec 16158 112 16164
refl 16152
law 16166
subst 16155 16151 15929 16165 16167
* 15949 1
* 5 16156
= 16169 16170
spec 85 4923 8683
spec 16171 112 16172
subst 16150 16152 15930 16168 16173
refl 16147
law 16175
subst 16149 16141 15930 16174 16176
+ 1 16144
= 16145 16178
spec 53 15927 2161
refl 16142
law 16181
subst 16179 16140 15927 16180 16182
subst 16146 16147 16095 16177 16183
* 15949 456
+ 16143 16169
= 16185 16186
* 16038 8
* 16038 5
* 16038 1
+ 16189 16190
= 16188 16191
all 16192
spec 74 15927 2161
spec 16193 51 16194
spec 16187 112 16195
subst 16139 16142 16095 16184 16196
refl 16105
law 16198
subst 16138 16103 16095 16197 16199
subst 16109 16110 16096 16136 16200
* 16072 1
+ 16169 478
= 16202 16203
* 16039 1
+ 16190 59
= 16205 16206
all 16207
spec 80 15927 2161
spec 16208 17 16209
spec 16204 16070 16210
subst 16094 16105 16096 16201 16211
subst 16094 16096 15944 16102 16212
refl 16091
law 16214
subst 16093 16085 15944 16213 16215
+ 1 16088
= 16089 16217
= 16087 1
* 64 51
+ 16220 8827
* 4921 51
+ 16222 8830
= 16223 1
+ 64 8827
+ 4921 8830
= 16226 8902
refl 16225
law 16228
subst 16227 8827 8137 8872 16229
+ 1 8830
= 16223 16231
spec 53 64 2161
refl 16221
law 16234
subst 16232 16220 64 16233 16235
subst 16224 16225 16076 16230 16236
* 4921 456
+ 16222 8868
= 16238 16239
spec 9775 51 9776
spec 16240 112 16241
subst 16219 16221 16076 16237 16242
refl 16086
law 16244
subst 16218 16084 16076 16243 16245
subst 16090 16091 16077 16216 16246
* 16073 1
+ 8868 16202
= 16248 16249
spec 8884 16068 8885
spec 16250 16070 16251
subst 16075 16086 16077 16247 16252
subst 16075 16077 15946 16083 16253
* 16069 373
* 16073 335
= 16256 16248
= 335 1
+ 112 51
spec 15717 51 15718
= 1 15499
= 15499 1
s 4498
= 15503 193
add0 112
law 16265
refl 16263
law 16267
subst 16264 4498 112 16266 16268
addS 112 0
law 16270
subst 16262 16263 373 16269 16271
refl 16259
law 16273
subst 16261 16259 373 16272 16274
subst 16258 16259 16070 16260 16275
refl 16255
law 16277
subst 16257 373 16070 16276 16278
* 1 335
= 15939 16280
= 15938 1
+ 64 15927
+ 16283 17
+ 4921 15949
+ 16285 1
+ 4921 15976
= 16286 16287
spec 9815 15927 9816
spec 16288 17 16289
= 15938 13140
= 15937 1
* 1 15986
* 5 25
+ 4921 59
= 16294 16295
spec 73 5 15390
spec 16296 4923 16297
= 15937 59
= 15923 1
= 15923 42
= 8649 8727
spec 66 112 2161
spec 16302 17 16303
refl 668
law 16305
subst 16301 572 4923 16304 16306
subst 16300 8880 15986 16003 16307
refl 671
law 16309
subst 16299 668 15986 16308 16310
subst 16292 16293 16283 16298 16311
refl 672
law 16313
subst 16291 671 16283 16312 16314
subst 16282 16284 16069 16290 16315
refl 673
law 16317
subst 16281 672 16069 16316 16318
subst 16067 16255 16071 16279 16319
subst 16067 16071 15946 16254 16320
refl 674
law 16322
subst 16066 673 15946 16321 16323
subst 15942 15947 15936 16065 16324
subst 15941 674 15936 16325 16323
+ 15930 15986
+ 15927 16327
+ 8137 16328
+ 64 16329
+ 17 16330
+ 17 15948
+ 15952 16332
+ 15949 16333
+ 8183 16334
+ 4921 16335
+ 112 16336
= 16337 1
+ 17 16329
+ 64 16339
+ 112 16335
+ 4921 16341
= 16342 8902
= 16341 1
+ 17 16328
+ 8137 16345
+ 112 16334
+ 8183 16347
= 16348 8212
= 16347 1
+ 17 16327
+ 15927 16351
+ 112 16333
+ 15949 16353
= 16354 15976
= 16353 1
+ 15930 15987
+ 112 16332
+ 15952 16358
= 16359 15983
refl 16357
law 16361
subst 16360 15987 15932 15994 16362
+ 112 15983
+ 15952 113
= 16364 16365
spec 15991 15930 15992
spec 16366 15986 16367
subst 16356 16357 15933 16363 16368
refl 16352
law 16370
subst 16355 16351 15933 16369 16371
+ 112 15976
+ 15949 113
= 16373 16374
spec 15991 15927 15992
spec 16375 16327 16376
subst 16350 16352 15934 16372 16377
refl 16346
law 16379
subst 16349 16345 15934 16378 16380
+ 112 8212
+ 8183 113
= 16382 16383
spec 15991 8137 15992
spec 16384 16328 16385
subst 16344 16346 15935 16381 16386
refl 16340
law 16388
subst 16343 16339 15935 16387 16389
+ 112 8902
+ 4921 113
= 16391 16392
spec 15991 64 15992
spec 16393 16329 16394
subst 16338 16340 15936 16390 16395
= 15925 113
= 15924 1
+ 1 4955
+ 51 16399
* 16400 15986
+ 5 8147
+ 51 16402
* 16403 16332
= 16404 1
+ 8137 16095
+ 64 16406
+ 15986 16407
+ 8183 16097
+ 4921 16409
+ 16332 16410
= 16411 1
+ 15930 4923
+ 15927 16413
+ 8137 16414
+ 64 16415
+ 5 16416
+ 15952 15948
+ 15949 16418
+ 8183 16419
+ 4921 16420
+ 17 16421
= 16422 1
+ 5 16415
+ 64 16424
+ 17 16420
+ 4921 16426
= 16427 8902
= 16426 1
+ 5 16414
+ 8137 16430
+ 17 16419
+ 8183 16432
= 16433 8212
= 16432 1
+ 5 16413
+ 15927 16436
+ 17 16418
+ 15949 16438
= 16439 15976
+ 17 15983
+ 15952 25
= 16441 16442
spec 15572 15930 15573
spec 16443 4923 16444
refl 16437
law 16446
subst 16440 16436 16327 16445 16447
+ 17 15976
+ 15949 25
= 16449 16450
spec 15572 15927 15573
spec 16451 16413 16452
subst 16435 16437 16328 16448 16453
refl 16431
law 16455
subst 16434 16430 16328 16454 16456
+ 17 8212
+ 8183 25
= 16458 16459
spec 15572 8137 15573
spec 16460 16414 16461
subst 16429 16431 16329 16457 16462
refl 16425
law 16464
subst 16428 16424 16329 16463 16465
+ 17 8902
+ 4921 25
= 16467 16468
spec 15572 64 15573
spec 16469 16415 16470
subst 16423 16425 16330 16466 16471
+ 4923 16407
+ 5 16473
+ 15948 16410
+ 17 16475
= 16476 25
= 16475 1
+ 4923 16406
+ 64 16479
+ 15948 16409
+ 4921 16481
= 16482 8902
= 16481 1
+ 4923 16095
+ 8137 16485
+ 15948 16097
+ 8183 16487
= 16488 8212
= 16487 1
+ 4923 15930
+ 15927 16491
+ 15948 15952
+ 15949 16493
= 16494 15976
spec 16001 15930 16002
refl 16492
law 16497
subst 16495 16491 16413 16496 16498
+ 15948 15976
+ 15949 15999
= 16500 16501
+ 8149 8
+ 8149 1
+ 5 16504
= 16503 16505
all 16506
spec 34 4923 2161
spec 16507 15927 16508
spec 16502 15930 16509
subst 16490 16492 16414 16499 16510
refl 16486
law 16512
subst 16489 16485 16414 16511 16513
+ 15948 8212
+ 8183 15999
= 16515 16516
spec 16507 8137 16508
spec 16517 16095 16518
subst 16484 16486 16415 16514 16519
refl 16480
law 16521
subst 16483 16479 16415 16520 16522
+ 15948 8902
+ 4921 15999
= 16524 16525
spec 16507 64 16508
spec 16526 16406 16527
subst 16478 16480 16416 16523 16528
refl 16474
law 16530
subst 16477 16473 16416 16529 16531
+ 16332 1
+ 17 15999
= 16533 16534
spec 15250 4923 15251
spec 16535 16407 16536
subst 16412 16474 16417 16532 16537
subst 16412 16417 16330 16472 16538
* 51 15986
* 16399 15986
+ 16540 16541
* 51 16332
* 16402 16332
+ 16543 16544
= 16545 1
+ 15986 16541
+ 16332 16544
= 16548 16533
= 16544 1
+ 8137 15930
+ 16283 16551
+ 8183 15952
+ 16285 16553
= 16554 1
+ 15927 16551
+ 64 16556
+ 15949 16553
+ 4921 16558
= 16559 8902
+ 15949 8212
+ 8183 15976
= 16561 16562
+ 16038 1
+ 5 16564
= 16041 16565
all 16566
spec 34 15927 2161
spec 16567 8137 16568
spec 16563 15930 16569
refl 16557
law 16571
subst 16560 16556 16406 16570 16572
spec 16288 16551 16289
subst 16555 16557 16407 16573 16574
* 4955 15986
+ 16293 16576
* 5 16332
* 8147 16332
+ 16578 16579
= 16580 1
+ 16283 16576
+ 16285 16579
= 16583 16286
= 16579 1
* 4955 5
* 4955 4923
+ 16586 16587
* 8147 17
* 8147 15948
+ 16589 16590
= 16591 1
+ 8137 16587
+ 8183 16590
= 16594 8212
= 16590 1
* 112 4923
* 1 16597
* 127 15948
* 5 16599
= 16600 59
= 16599 1
* 572 112
* 9989 127
= 16604 8727
refl 16603
law 16606
subst 16605 572 4923 16304 16607
= 1 16604
* 9989 1
* 127 478
= 16610 16611
spec 8634 17 8635
spec 16612 112 16613
subst 16609 16603 16597 16614 16607
subst 16602 16603 16151 16608 16615
subst 16602 16151 15929 16165 16616
refl 16598
law 16618
subst 16601 16597 15929 16617 16619
* 8147 1
* 5 8649
= 16621 16622
spec 85 112 8683
spec 16623 4923 16624
subst 16596 16598 15930 16620 16625
refl 16593
law 16627
subst 16595 16587 15930 16626 16628
+ 1 16590
= 16591 16630
= 16589 1
* 1 148
* 5 146
= 16634 59
spec 16302 5 16303
refl 16633
law 16637
subst 16635 148 8136 16636 16638
spec 16623 5 16624
subst 16632 16633 8137 16639 16640
refl 16588
law 16642
subst 16631 16586 8137 16641 16643
subst 16592 16593 16551 16629 16644
* 8147 25
+ 16589 16621
= 16646 16647
* 4916 8
* 4916 5
* 4916 1
+ 16650 16651
= 16649 16652
all 16653
spec 74 4955 2161
spec 16654 5 16655
spec 16648 4923 16656
subst 16585 16588 16551 16645 16657
refl 16582
law 16659
subst 16584 16576 16551 16658 16660
+ 1 16579
= 16580 16662
refl 16577
law 16664
subst 16663 16293 16283 16298 16665
subst 16581 16582 16552 16661 16666
* 16402 1
+ 59 16621
= 16668 16669
spec 79 4955 15415
spec 16670 15986 16671
subst 16550 16577 16552 16667 16672
subst 16550 16552 16407 16575 16673
refl 16547
law 16675
subst 16549 16541 16407 16674 16676
+ 1 16544
= 16545 16678
= 16543 1
* 51 4923
+ 238 16681
* 51 15948
+ 7502 16683
= 16684 1
+ 5 16681
+ 17 16683
= 16687 25
spec 56 4923 2161
refl 16686
law 16690
subst 16688 16681 4923 16689 16691
+ 1 16683
= 16684 16693
refl 16682
law 16695
subst 16694 238 5 8971 16696
subst 16685 16686 15986 16692 16697
* 51 25
+ 7502 55
= 16699 16700
spec 8804 5 8805
spec 16701 4923 16702
subst 16680 16682 15986 16698 16703
refl 16542
law 16705
subst 16679 16540 15986 16704 16706
subst 16546 16547 16408 16677 16707
* 16403 1
+ 55 16668
= 16709 16710
spec 7566 16399 7567
spec 16711 15986 16712
subst 16405 16542 16408 16708 16713
subst 16405 16408 16330 16539 16714
* 16400 668
* 16403 15923
= 16717 16709
refl 16716
law 16719
subst 16718 668 15986 16308 16720
* 1 15923
= 15924 16722
= 883 1
+ 16399 51
+ 16402 51
= 16726 1
+ 51 4955
+ 1 16728
+ 5 456
= 16730 7202
spec 34 1 2161
spec 33 51 16732
spec 16731 4955 16733
+ 4955 51
+ 1 16735
+ 8147 51
+ 5 16737
= 16738 8
+ 8147 1
+ 1 8147
= 16740 16741
spec 15 4955 2161
spec 16742 51 16743
refl 16736
law 16745
subst 16739 16735 16728 16744 16746
+ 16402 1
+ 5 16740
= 16748 16749
spec 22 4955 15291
spec 16750 51 16751
subst 16727 16736 16729 16747 16752
subst 16727 16729 16400 16734 16753
s 16399
= 1 16726
+ 16399 0
s 16757
+ 16402 0
s 16759
= 16760 193
add0 16399
law 16762
refl 16758
law 16764
subst 16761 16757 16399 16763 16765
addS 16399 0
law 16767
subst 16727 16758 16755 16766 16768
refl 16725
law 16770
subst 16756 16725 16755 16769 16771
= 883 193
= 786 1
* 16070 1
* 15477 5
= 16776 1
+ 55 478
+ 238 16126
= 16779 1
+ 1 478
+ 5 16126
= 16782 8
spec 16302 1 16303
refl 16781
law 16785
subst 16783 478 4955 16784 16786
+ 1 16126
= 16779 16788
refl 16778
law 16790
subst 16789 55 1 9352 16791
subst 16780 16781 16399 16787 16792
* 15477 1
+ 55 8649
= 16794 16795
spec 7566 112 7567
spec 16796 1 16797
subst 16777 16778 16399 16793 16798
= 786 64
refl 527
law 16801
subst 16800 373 16070 16276 16802
subst 16774 16775 16399 16799 16803
refl 667
law 16805
subst 16773 527 16399 16804 16806
subst 16724 16755 16725 16772 16807
subst 16724 16725 16400 16754 16808
refl 669
law 16810
subst 16723 667 16400 16809 16811
subst 16398 16716 16401 16721 16812
subst 16398 16401 16330 16715 16813
refl 670
law 16815
subst 16397 669 16330 16814 16816
subst 15926 16331 15936 16396 16817
subst 15926 15936 674 16326 16818
gen 16819
gen 16820
gen 16821
gen 16822
mp 679 15922 16823
intro 16824
imp 646 14728
all 16826
imp 16827 89
all 16828
imp 16829 89
imp 204 16830
all 16831
spec 16831 1 2161
spec 92 1 2161
mp 92 16833 16834
intro 16835
imp 526 14728
all 16837
imp 16838 89
all 16839
imp 16840 89
imp 602 16841
imp 16831 16842
all 16843
imp 1230 657
all 16845
imp 16846 89
all 16847
imp 16848 89
imp 97 16849
ind 16831
* 6 112
s 16852
* 16853 1
* 259 0
s 16855
= 16854 16856
imp 16857 89
all 16858
imp 16859 89
imp 1230 16860
all 16861
spec 16847 0 2161
spec 181 1 2161
imp 97 186
imp 440 16865
imp 108 10851
imp 1731 16867
all 16868
spec 125 193 2161
spec 16869 0 16870
spec 16866 1 16871
mp 1230 16872 2161
mp 97 16873 2198
mp 180 16864 16874
intro 16875
dne 16876
intro 16877
gen 16878
mp 16862 16863 16879
intro 16880
intro 16881
mp 16850 16851 16882
spec 13974 5 13975
mp 102 16884 13977
mp 602 16885 2161
mp 204 2161 16886
* 13466 17
s 16888
= 14738 16889
imp 16890 89
all 16891
imp 16892 89
imp 4282 16893
all 16894
imp 16895 89
all 16896
imp 16897 89
* 607 5
= 16899 14929
imp 16900 89
all 16901
imp 16902 89
imp 16903 89
all 16904
* 736 5
= 16906 14940
imp 16907 89
all 16908
imp 16909 89
imp 16910 89
all 16911
imp 16912 89
imp 4239 16913
imp 4071 16914
imp 13464 16915
imp 13457 16916
imp 13025 13514
imp 469 16918
all 16919
* 902 5
s 14965
= 16921 16922
imp 16923 89
all 16924
imp 16925 89
imp 16926 89
all 16927
imp 16928 89
imp 602 16929
imp 2326 16930
imp 16920 16931
imp 13510 16932
all 16933
= 456 337
imp 16935 89
all 16936
imp 16937 89
= 59 298
imp 16939 89
all 16940
imp 16941 89
imp 587 16942
imp 469 16943
all 16944
* 934 5
* 12749 1
s 16947
= 16946 16948
imp 16949 89
all 16950
imp 16951 89
imp 16952 89
all 16953
imp 16954 89
imp 602 16955
imp 598 16956
imp 16945 16957
imp 16938 16958
all 16959
all 16960
spec 623 112 2161
spec 16961 17 16962
spec 16934 17 16963
spec 16917 5 16964
mp 583 16965 2161
mp 594 16966 2161
spec 92 17 2161
mp 4015 16967 16968
mp 955 16969 2161
= 7 296
imp 16971 89
all 16972
imp 16973 89
* 15070 17
s 16975
= 15102 16976
imp 16977 89
all 16978
imp 16979 89
imp 16974 16980
all 16981
imp 16982 89
all 16983
imp 16984 89
= 7 376
imp 16986 89
all 16987
imp 16988 89
* 13727 1
* 13758 17
s 16991
= 16990 16992
imp 16993 89
all 16994
imp 16995 89
imp 16989 16996
all 16997
imp 16998 89
all 16999
imp 17000 89
* 127 16976
+ 17002 17
* 15070 17003
s 17004
= 15102 17005
imp 17006 89
all 17007
imp 17008 89
imp 16974 17009
all 17010
* 17 14929
+ 17012 1
spec 16999 17013 2161
* 934 1
= 17015 5
imp 17016 89
all 17017
imp 17018 89
s 15175
* 14787 17020
* 112 17020
+ 17022 5
* 13466 17023
s 17024
= 1 17005
* 15070 1
s 17027
* 127 17028
+ 17029 1
* 15070 17030
s 17031
* 15072 17028
= 17032 17033
* 13758 1
s 17035
* 5 17036
+ 17037 1
* 13758 17038
s 17039
* 13758 5
s 17041
* 17042 17036
= 17040 17043
all 17044
spec 634 13466 2161
spec 17045 112 17046
spec 17034 5 17047
refl 17025
law 17049
subst 17026 17025 17021 17048 17050
imp 2652 89
* 15072 16976
= 15102 17053
imp 17054 89
all 17055
imp 17056 89
* 13758 234
s 17058
= 17015 17059
imp 17060 89
all 17061
imp 17062 89
* 17059 5
= 17015 17064
imp 17065 89
all 17066
imp 17067 89
imp 17063 17068
= 15022 17
imp 17070 89
all 17071
imp 17072 89
= 15022 69
imp 17074 89
all 17075
imp 17076 89
imp 17073 17077
all 17078
* 193 375
s 17080
spec 489 17081 2161
spec 17079 14787 17082
spec 17069 17020 17083
= 7 234
imp 17085 89
all 17086
imp 17087 89
= 16990 17059
imp 17089 89
all 17090
imp 17091 89
imp 15099 17092
spec 17093 1 2161
spec 209 127 14675
spec 492 1 2161
spec 491 127 17096
mp 16974 17097 2161
mp 3305 17095 17098
mp 17052 17099 2161
mp 17088 17094 17100
mp 15106 17084 17101
mp 17057 2161 17102
intro 17103
* 13758 112
s 17105
* 17059 17106
= 16990 17107
imp 17108 89
all 17109
imp 17110 89
subst 2234 1 127 2161 2236
* 376 298
s 17113
* 17114 1
= 17115 5
imp 17116 89
all 17117
imp 17118 89
* 17020 14787
= 1 17053
* 15072 1
* 1 15072
= 17122 17123
spec 66 14787 2161
spec 17124 17020 17125
refl 17021
law 17127
subst 17121 17021 17120 17126 17128
* 12719 1
= 17130 16976
imp 17131 89
all 17132
imp 17133 89
= 17115 17106
imp 17135 89
all 17136
imp 17137 89
* 17106 5
= 17115 17139
imp 17140 89
all 17141
imp 17142 89
imp 17138 17143
* 338 327
s 17145
* 17146 1
= 17147 17
imp 17148 89
all 17149
imp 17150 89
= 17147 69
imp 17152 89
all 17153
imp 17154 89
imp 17151 17155
all 17156
spec 489 12690 2161
spec 17157 17020 17158
spec 17144 14787 17159
* 12690 17
= 17161 17020
spec 17132 17 2161
mp 17162 17163 2161
intro 17164
mp 17134 17160 17165
subst 17119 17120 17021 17129 17166
subst 17111 127 1 17112 17167
mp 17057 2161 17168
intro 17169
mp 17052 17104 17170
intro 17171
dne 17172
subst 17019 17021 17025 17051 17173
intro 17174
gen 17175
mp 17011 17014 17176
intro 17177
mp 17001 2161 17178
intro 17179
gen 17180
mp 16902 2161 17181
intro 17182
dne 17183
mp 16985 2161 17184
intro 17185
gen 17186
mp 16905 16970 17187
intro 17188
dne 17189
mp 16898 2161 17190
intro 17191
gen 17192
mp 16829 16887 17193
intro 17194
dne 17195
intro 17196
intro 17197
gen 17198
mp 16844 16883 17199
mp 16832 16836 17200
intro 17201
intro 17202
gen 17203
gen 17204
mp 666 16825 17205
intro 17206
s 148
* 17 17208
+ 17209 5
* 112 17210
s 17211
= 17212 1
* 17 17
* 5 17214
* 1 17215
+ 8913 4921
+ 17216 17217
+ 51 17218
s 572
* 17220 17208
= 1 17221
= 17221 1
+ 51 4921
+ 51 8913
* 17224 17225
+ 51 4923
+ 51 8136
* 17227 17228
= 17229 1
+ 17216 4921
+ 17225 17231
* 5 15929
+ 17233 4923
+ 17228 17234
= 17235 1
+ 8913 17231
+ 51 17237
+ 8136 17234
+ 51 17239
= 17240 456
+ 17233 1
+ 8136 17242
+ 8136 1
+ 17233 17244
= 17243 17245
+ 8182 8
+ 8182 1
+ 5 17248
= 17247 17249
all 17250
spec 34 8913 2161
spec 17251 17216 17252
spec 17246 4921 17253
refl 17238
law 17255
subst 17241 17237 17218 17254 17256
+ 17228 1
+ 51 17244
= 17258 17259
spec 7204 8913 7205
spec 17260 17231 17261
subst 17236 17238 17219 17257 17262
* 51 17225
* 4921 17225
+ 17264 17265
* 51 17228
* 4923 17228
+ 17267 17268
= 17269 1
+ 17225 17265
+ 17228 17268
= 17272 17258
= 17268 1
+ 4921 17216
+ 4923 1
+ 1 4923
= 17276 17277
spec 15 4921 2161
spec 17278 17216 17279
* 4921 8913
+ 16222 17281
* 4923 51
* 4923 8136
+ 17283 17284
= 17285 1
+ 4921 17281
+ 4923 17284
= 17288 17276
= 17284 1
* 1 17214
* 5 17291
* 5 15928
* 17 17293
= 17294 1
* 64 17214
spec 8870 17214 8871
* 59 17214
* 69 15928
* 1 15928
= 17299 17300
refl 17298
law 17302
subst 17301 59 64 8916 17303
= 1 17299
spec 84 17214 8921
subst 17305 17298 17292 17306 17303
subst 17295 17298 17296 17304 17307
subst 17295 17296 17216 17297 17308
* 17 8913
* 5 17310
* 112 8136
* 17 17312
= 17313 70
= 17312 1
* 8913 17
* 8136 1
* 5 478
= 17317 17318
spec 85 17 8683
spec 17319 17 17320
* 70 17
* 148 112
= 17323 4955
spec 4978 1 4979
refl 17322
law 17326
subst 17324 70 8913 17325 17327
= 1 17323
spec 16162 1 16163
spec 4946 17 17330
subst 17329 17322 17310 17331 17327
subst 17315 17322 17316 17328 17332
subst 17315 17316 17291 17321 17333
refl 17311
law 17335
subst 17314 17310 17291 17334 17336
spec 4989 8913 4990
subst 17290 17311 17292 17337 17338
subst 17290 17292 17216 17309 17339
refl 17287
law 17341
subst 17289 17281 17216 17340 17342
+ 1 17284
= 17285 17344
spec 53 4921 2161
refl 17282
law 17347
subst 17345 16222 4921 17346 17348
subst 17286 17287 17275 17343 17349
* 4923 456
+ 17283 4987
= 17351 17352
* 15948 8
* 15948 5
+ 17355 16156
= 17354 17356
all 17357
spec 74 4921 2161
spec 17358 51 17359
spec 17353 8913 17360
subst 17274 17282 17275 17350 17361
subst 17274 17275 17231 17280 17362
refl 17271
law 17364
subst 17273 17265 17231 17363 17365
+ 1 17268
= 17269 17367
= 17267 1
* 51 51
* 51 8913
+ 17370 17371
* 51 8136
+ 17370 17373
= 17374 1
+ 51 17371
+ 51 17373
= 17377 456
spec 56 8913 2161
refl 17376
law 17380
subst 17378 17371 8913 17379 17381
+ 1 17373
= 17374 17383
spec 56 51 2161
refl 17372
law 17386
subst 17384 17370 51 17385 17387
subst 17375 17376 17225 17382 17388
* 51 456
+ 17370 55
= 17390 17391
spec 8804 51 8805
spec 17392 8913 17393
subst 17369 17372 17225 17389 17394
refl 17266
law 17396
subst 17368 17264 17225 17395 17397
subst 17270 17271 17232 17366 17398
* 17227 1
+ 55 4987
= 17400 17401
spec 7566 4921 7567
spec 17402 17225 17403
subst 17230 17266 17232 17399 17404
subst 17230 17232 17219 17263 17405
* 17224 625
* 17227 17208
= 17408 17400
= 17208 1
+ 8913 51
+ 1 8136
= 17244 17412
spec 15 8913 2161
spec 17413 51 17414
s 8913
+ 8136 51
= 1 17417
= 17417 1
+ 8913 0
s 17420
+ 8136 0
s 17422
= 17423 193
add0 8913
law 17425
refl 17421
law 17427
subst 17424 17420 8913 17426 17428
addS 8913 0
law 17430
subst 17419 17421 17416 17429 17431
refl 17411
law 17433
subst 17418 17411 17416 17432 17434
= 17208 193
refl 625
law 17437
subst 17436 70 8913 17325 17438
subst 17410 17416 17411 17435 17439
subst 17410 17411 17225 17415 17440
refl 17407
law 17442
subst 17409 625 17225 17441 17443
* 1 17208
= 17221 17445
= 17220 1
+ 4921 51
spec 17278 51 17279
s 4921
+ 4923 51
= 1 17451
= 17451 1
+ 4921 0
s 17454
+ 4923 0
s 17456
= 17457 193
add0 4921
law 17459
refl 17455
law 17461
subst 17458 17454 4921 17460 17462
addS 4921 0
law 17464
subst 17453 17455 17450 17463 17465
refl 17448
law 17467
subst 17452 17448 17450 17466 17468
= 17220 193
refl 630
law 17471
subst 17470 69 4921 4980 17472
subst 17447 17450 17448 17469 17473
subst 17447 17448 17224 17449 17474
refl 631
law 17476
subst 17446 630 17224 17475 17477
subst 17223 17407 17226 17444 17478
subst 17223 17226 17219 17406 17479
subst 17222 631 17219 17480 17477
+ 17218 51
+ 8136 4923
+ 17233 17483
+ 17484 51
= 17485 1
+ 51 17217
+ 17216 17487
+ 17233 456
+ 51 17242
= 17489 17490
* 17 15951
+ 17492 8
+ 17492 1
+ 5 17494
= 17493 17495
all 17496
spec 34 17216 2161
spec 17497 51 17498
spec 17491 17217 17499
+ 17217 51
+ 17216 17501
+ 17483 51
+ 17233 17503
= 17504 17242
= 17503 1
+ 8913 17224
+ 8136 456
= 17508 17259
spec 17251 51 17252
spec 17509 4921 17510
+ 8913 17448
+ 8136 17451
= 17513 17244
refl 17512
law 17515
subst 17514 17448 17224 17449 17516
+ 17483 1
+ 8136 17276
= 17518 17519
+ 8182 5
+ 17521 1
= 17522 17247
all 17523
spec 23 8913 2161
spec 17524 4921 17525
spec 17520 51 17526
subst 17506 17512 17507 17517 17527
subst 17506 17507 17487 17511 17528
refl 17502
law 17530
subst 17505 17501 17487 17529 17531
+ 17484 1
+ 17233 17518
= 17533 17534
+ 17492 5
+ 17536 1
= 17537 17493
all 17538
spec 23 17216 2161
spec 17539 17217 17540
spec 17535 51 17541
subst 17486 17502 17488 17532 17542
subst 17486 17488 17219 17500 17543
s 17218
= 1 17485
+ 17218 0
s 17547
+ 17484 0
s 17549
= 17550 193
add0 17218
law 17552
refl 17548
law 17554
subst 17551 17547 17218 17553 17555
addS 17218 0
law 17557
subst 17486 17548 17545 17556 17558
refl 17482
law 17560
subst 17546 17482 17545 17559 17561
= 17212 193
= 17211 1
* 1 4921
+ 17565 5
+ 1 17566
* 17 17567
* 5 4923
+ 17569 17
+ 5 17570
* 112 17571
= 17572 1
* 17 17566
+ 70 17574
* 112 17570
+ 148 17576
= 17577 1
+ 8913 17574
+ 8136 17576
= 17580 17244
= 17576 1
* 17 17565
+ 17583 69
* 112 17569
+ 17585 572
= 17586 1
+ 17216 69
+ 17233 572
= 17589 17242
refl 17588
law 17591
subst 17590 69 4921 4980 17592
+ 1 572
= 17586 17594
= 17585 1
* 17 4921
* 1 17597
* 5 16597
= 17599 59
= 16597 1
* 4921 17
spec 4989 17 4990
* 69 17
= 16603 4955
refl 17604
law 17606
subst 17605 69 4921 4980 17607
= 1 16603
* 572 1
* 112 70
= 17610 17611
spec 16162 5 16163
spec 17612 17 17613
subst 17609 17604 17597 17614 17607
subst 17601 17604 17602 17608 17615
subst 17601 17602 17215 17603 17616
refl 17598
law 17618
subst 17600 17597 17215 17617 17619
* 8913 4921
spec 17319 4921 17320
* 70 4921
* 148 4923
= 17624 15927
refl 17623
law 17626
subst 17625 70 8913 17325 17627
= 1 17624
spec 4946 4921 17330
subst 17629 17623 17583 17630 17627
subst 17596 17623 17621 17628 17631
subst 17596 17621 17598 17622 17632
subst 17596 17598 17216 17620 17633
refl 17584
law 17635
subst 17595 17583 17216 17634 17636
subst 17587 17588 17231 17593 17637
+ 17569 1
* 112 17639
+ 17585 478
= 17640 17641
spec 16129 17565 16130
spec 17642 5 17643
subst 17582 17584 17231 17638 17644
refl 17579
law 17646
subst 17581 17574 17231 17645 17647
+ 1 17576
= 17577 17649
refl 17575
law 17651
subst 17650 70 8913 17325 17652
subst 17578 17579 17237 17648 17653
spec 16129 1 16130
spec 9333 17566 17655
subst 17573 17575 17237 17654 17656
subst 17573 17237 17218 17254 17657
= 17211 478
= 17210 1
+ 17566 1
+ 17570 5
= 17662 1
+ 17565 13
+ 17569 8
+ 5 17639
= 17665 17666
* 17 15948
+ 17668 8
+ 17668 1
+ 5 17670
= 17669 17671
all 17672
spec 34 17565 2161
spec 17673 1 17674
spec 17667 5 17675
+ 17565 8
+ 17569 18
= 17678 17639
refl 17677
law 17680
subst 17679 8 13 15530 17681
+ 17570 1
+ 17569 25
= 17683 17684
+ 17668 5
+ 17686 1
= 17687 17669
all 17688
spec 23 17565 2161
spec 17689 5 17690
spec 17685 1 17691
subst 17663 17677 17664 17682 17692
subst 17663 17664 17567 17676 17693
= 17210 13
= 17209 1
* 5 17225
* 17 17228
= 17698 1
+ 5 17565
spec 14701 17565 14702
* 5 8913
+ 4752 17702
* 17 8136
+ 15344 17704
= 17705 1
+ 5 17702
+ 17 17704
= 17708 25
= 17704 1
* 64 17
spec 8870 17 8871
* 59 17
* 69 112
= 17714 4955
refl 17713
law 17716
subst 17715 59 64 8916 17717
= 1 17714
spec 84 17 8921
subst 17719 17713 17702 17720 17717
subst 17710 17713 17711 17718 17721
subst 17710 17711 17565 17712 17722
refl 17707
law 17724
subst 17709 17702 17565 17723 17725
+ 1 17704
= 17705 17727
refl 17703
law 17729
subst 17728 4752 5 15362 17730
subst 17706 17707 17700 17726 17731
spec 15369 8913 15370
subst 17699 17703 17700 17732 17733
subst 17699 17700 17566 17701 17734
= 17209 70
refl 626
law 17737
subst 17736 625 17225 17441 17738
subst 17696 17697 17566 17735 17739
refl 627
law 17741
subst 17695 626 17566 17740 17742
subst 17660 17661 17567 17694 17743
refl 628
law 17745
subst 17659 627 17567 17744 17746
subst 17564 17568 17218 17658 17747
refl 629
law 17749
subst 17563 628 17218 17748 17750
subst 17213 17545 17482 17562 17751
subst 17213 17482 17219 17544 17752
subst 17213 17219 631 17481 17753
gen 17754
gen 17755
gen 17756
mp 635 17207 17757
intro 17758
* 12080 5
* 12690 1
s 17761
= 17760 17762
imp 17763 89
all 17764
imp 17765 89
imp 17766 89
all 17767
imp 17768 89
= 58 234
imp 17770 89
all 17771
spec 13463 193 2161
spec 460 1 2161
mp 460 17773 17774
imp 853 186
imp 13326 17776
spec 16869 17 16870
spec 17777 112 17778
+ 193 5
= 17780 17
spec 644 5 2161
+ 6 17
= 17783 1
+ 51 13
+ 168 5
= 1 17786
= 17786 1
+ 51 17
+ 17789 5
= 17790 1
+ 51 18
= 17792 456
refl 7202
law 17794
subst 17793 8 13 15530 17795
+ 17789 1
+ 51 25
= 17797 17798
spec 7204 5 7205
spec 17799 1 17800
subst 17791 7202 17785 17796 17801
= 17786 13
= 168 1
+ 5 51
spec 14701 51 14702
+ 17 51
= 1 17807
= 17807 1
s 4488
s 4490
= 17811 193
refl 17810
law 17813
subst 17812 4488 5 4747 17814
addS 5 0
law 17816
subst 17809 17810 6 17815 17817
refl 17805
law 17819
subst 17808 17805 6 17818 17820
subst 17804 17805 7200 17806 17821
refl 7
law 17823
subst 17803 6 7200 17822 17824
subst 17788 7201 17785 17802 17825
subst 17787 7 17785 17826 17824
+ 456 5
spec 7204 1 7205
spec 7203 5 17829
= 17783 42
= 6 1
+ 1 51
spec 15 1 2161
spec 14 51 17834
= 1 17805
= 17805 1
+ 1 0
s 17838
= 17810 193
add0 1
law 17841
refl 17839
law 17843
subst 17840 17838 1 17842 17844
addS 1 0
law 17846
subst 17837 17839 193 17845 17847
refl 17833
law 17849
subst 17836 17833 193 17848 17850
subst 17832 17833 456 17835 17851
refl 17780
law 17853
subst 17831 193 456 17852 17854
subst 17784 17828 17785 17830 17855
subst 17784 17785 7 17827 17856
subst 17784 7 17 2161 17857
mp 17781 17782 17858
intro 17859
mp 646 17779 17860
mp 1770 17861 2161
mp 4239 17775 17862
* 13609 5
s 17130
= 17864 17865
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
all 17870
imp 17871 89
* 12080 1
* 12079 12079
* 12079 17874
s 17875
= 17873 17876
imp 17877 89
all 17878
= 456 12079
imp 17880 89
all 17881
imp 17882 89
spec 570 603 2161
spec 6185 234 6186
mp 6175 17885 6188
mp 13510 17886 2161
mp 17883 17884 17887
* 296 298
s 17889
* 17890 5
s 17115
= 17891 17892
imp 17893 89
all 17894
imp 17895 89
imp 17896 89
all 17897
imp 17898 89
* 335 17
* 335 13608
* 17900 17901
+ 17902 5
* 13609 17903
= 17904 17865
imp 17905 89
all 17906
imp 17907 89
* 373 12079
* 10260 17909
+ 17910 1
spec 17897 17911 2161
* 12080 17911
* 12690 17910
s 17914
= 17913 17915
spec 17906 17910 2161
= 17904 1
* 12080 17910
+ 17919 17873
* 13609 17902
+ 17921 17864
= 17922 1
+ 17919 17876
* 13608 13608
* 13608 17925
s 17926
+ 17921 17927
= 17928 1
* 735 17910
s 17930
+ 17919 17931
* 12628 17902
s 17933
+ 17921 17934
= 17935 1
+ 12080 735
* 17937 17910
s 17938
+ 13609 12628
* 17940 17902
s 17941
* 1 17902
s 17943
= 17942 17944
= 1 12719
= 12719 1
+ 373 168
* 17948 375
s 17949
+ 335 373
* 17951 337
s 17952
= 17953 1
+ 12079 735
s 17955
= 1 17940
+ 13609 1
+ 13608 1
s 17959
= 17958 17960
spec 11 12079 2161
spec 17961 735 17962
refl 17937
law 17964
subst 17957 17937 17956 17963 17965
= 17953 193
* 17951 1
+ 789 527
= 17968 17969
+ 296 5
* 17971 1
+ 6317 59
= 17972 17973
all 17974
spec 80 373 2161
spec 17975 168 17976
spec 17970 375 17977
refl 17950
law 17979
subst 17967 17949 17955 17978 17980
subst 17954 17956 17937 17966 17981
s 5984
= 12719 17983
s 1455
= 1 17951
addS 373 17
law 17987
refl 17948
law 17989
subst 17986 17948 17985 17988 17990
= 296 193
+ 335 112
= 1 17993
refl 1455
law 17995
subst 17994 1455 127 2161 17996
refl 335
law 17998
subst 17992 127 1455 17997 17999
subst 15498 17985 17948 17991 18000
refl 12690
law 18002
subst 17984 335 17948 18001 18003
subst 17947 17950 17937 17982 18004
subst 17946 12690 17937 18005 18003
refl 17939
law 18007
subst 17945 17937 12690 18006 18008
+ 17919 17930
s 18010
+ 17921 17933
s 18012
= 18013 193
= 1 17941
* 17940 1
* 13609 1
* 12628 1
+ 18017 18018
= 18016 18019
+ 17890 5
* 18021 1
* 17890 1
+ 18023 59
= 18022 18024
all 18025
spec 80 12080 2161
spec 18026 735 18027
spec 18020 17910 18028
refl 17938
law 18030
subst 18015 17938 18010 18029 18031
refl 18011
law 18033
subst 18014 18010 17938 18032 18034
addS 17919 17930
law 18036
subst 17936 18011 17939 18035 18037
subst 17936 17939 17915 18009 18038
+ 17921 193
= 17928 18040
= 1 17933
= 17933 1
* 168 10260
* 375 17909
* 18044 18045
* 337 17901
* 1 18047
= 18048 17926
* 373 17900
= 1 18050
= 18050 1
* 373 273
* 335 11844
= 18054 789
refl 18053
law 18056
subst 18055 273 375 2161 18057
+ 17569 8136
+ 4921 18059
+ 5 18060
= 1 18054
= 18054 1
+ 5 4921
* 16070 18064
* 15477 15931
= 18066 1
+ 18064 18059
+ 15931 1
+ 17 17276
= 18069 18070
spec 15250 4921 15251
spec 18071 18059 18072
* 51 18064
* 112 18064
+ 18074 18075
* 51 15931
* 127 15931
+ 18077 18078
= 18079 1
+ 18064 18075
+ 15931 18078
= 18082 18069
= 18078 1
+ 8136 17569
+ 1 8182
= 17248 18086
spec 15 8136 2161
spec 18087 17569 18088
* 112 4921
+ 148 18090
* 127 4923
+ 146 18092
= 18093 1
+ 8136 18090
+ 8182 18092
= 18096 17248
= 18092 1
* 5 572
* 17 9989
= 18100 70
refl 18099
law 18102
subst 18101 572 4923 16304 18103
* 8136 17
* 8182 1
* 17 8649
= 18106 18107
spec 4947 112 4948
spec 18108 17 18109
* 148 17
* 146 112
= 18112 4955
refl 18111
law 18114
subst 18113 148 8136 16636 18115
= 1 18112
* 146 1
* 127 70
= 18118 18119
spec 8634 5 8635
spec 18120 17 18121
subst 18117 18111 18090 18122 18115
subst 18098 18111 18105 18116 18123
subst 18098 18105 18099 18110 18124
subst 18098 18099 17569 18104 18125
refl 18095
law 18127
subst 18097 18090 17569 18126 18128
+ 1 18092
= 18093 18130
refl 18091
law 18132
subst 18131 148 8136 16636 18133
subst 18094 18095 18085 18129 18134
* 127 25
+ 146 8649
= 18136 18137
* 234 8
+ 4951 8686
= 18139 18140
all 18141
spec 74 112 2161
spec 18142 5 18143
spec 18138 4921 18144
subst 18084 18091 18085 18135 18145
subst 18084 18085 18059 18089 18146
refl 18081
law 18148
subst 18083 18075 18059 18147 18149
+ 1 18078
= 18079 18151
= 18077 1
* 51 4921
+ 238 18154
+ 7502 16681
= 18156 1
+ 5 18154
+ 17 16681
= 18159 25
spec 56 4921 2161
refl 18158
law 18162
subst 18160 18154 4921 18161 18163
+ 1 16681
= 18156 18165
refl 18155
law 18167
subst 18166 238 5 8971 18168
subst 18157 18158 18064 18164 18169
spec 16701 4921 16702
subst 18153 18155 18064 18170 18171
refl 18076
law 18173
subst 18152 18074 18064 18172 18174
subst 18080 18081 18068 18150 18175
spec 16796 18064 16797
subst 18067 18076 18068 18176 18177
subst 18067 18068 18061 18073 18178
* 16070 273
* 15477 11844
= 18181 16794
= 11844 1
* 17789 5
* 16070 17
= 18185 1
+ 238 69
+ 7502 572
= 18188 1
+ 5 69
+ 17 572
= 18191 25
refl 18190
law 18193
subst 18192 69 4921 4980 18194
= 18188 17594
refl 18187
law 18197
subst 18196 238 5 8971 18198
subst 18189 18190 18064 18195 18199
= 16775 16778
spec 7566 17 7567
spec 18201 5 18202
subst 18186 18187 18064 18200 18203
= 11844 8913
= 373 1
spec 13141 51 13142
= 1 16259
= 16259 1
= 16263 193
add0 17
law 18211
refl 17811
law 18213
subst 18210 4490 17 18212 18214
addS 17 0
law 18216
subst 18209 17811 168 18215 18217
refl 17807
law 18219
subst 18208 17807 168 18218 18220
subst 18206 17807 17789 18207 18221
refl 273
law 18223
subst 18205 168 17789 18222 18224
subst 18183 18184 18064 18204 18225
refl 18180
law 18227
subst 18182 273 18064 18226 18228
* 1 11844
= 18054 18230
subst 18231 373 16070 16276 18057
subst 18063 18180 18065 18229 18232
subst 18063 18065 18061 18179 18233
subst 18062 18053 18061 18234 18057
+ 5 8136
* 17789 18236
+ 17 8182
* 16070 18238
= 18239 1
+ 4921 17569
+ 18236 18241
+ 4923 17668
+ 18238 18243
= 18244 1
+ 8136 18241
+ 5 18246
+ 8182 18243
+ 17 18248
= 18249 25
= 18248 1
+ 4921 18085
+ 8182 17668
+ 4923 18253
= 18254 17276
refl 18252
law 18256
subst 18255 18085 18059 18089 18257
+ 8182 17276
+ 4923 17248
= 18259 18260
+ 8138 8
+ 8138 1
+ 5 18263
= 18262 18264
all 18265
spec 34 8136 2161
spec 18266 4921 18267
spec 18261 17569 18268
subst 18251 18252 18060 18258 18269
refl 18247
law 18271
subst 18250 18246 18060 18270 18272
+ 18238 1
+ 17 17248
= 18274 18275
spec 15250 8136 15251
spec 18276 18241 18277
subst 18245 18247 18061 18273 18278
* 51 18236
* 17 18236
+ 18280 18281
* 51 18238
* 112 18238
+ 18283 18284
= 18285 1
+ 18236 18281
+ 18238 18284
= 18288 18274
= 18284 1
+ 69 17704
* 112 8182
+ 572 18292
= 18293 1
+ 4921 17704
+ 4923 18292
= 18296 17276
= 18292 1
* 4921 112
spec 4989 112 4990
* 572 127
= 18301 8727
refl 17714
law 18303
subst 18302 69 4921 4980 18304
= 1 18301
spec 17612 112 17613
subst 18306 17714 17704 18307 18304
subst 18298 17714 18299 18305 18308
subst 18298 18299 17569 18300 18309
refl 18295
law 18311
subst 18297 17704 17569 18310 18312
+ 1 18292
= 18293 18314
refl 18291
law 18316
subst 18315 69 4921 4980 18317
subst 18294 18295 18241 18313 18318
* 112 25
+ 572 478
= 18320 18321
spec 16129 5 16130
spec 18322 8136 18323
subst 18290 18291 18241 18319 18324
refl 18287
law 18326
subst 18289 18281 18241 18325 18327
+ 1 18284
= 18285 18329
= 18283 1
+ 238 17373
* 51 8182
+ 7502 18333
= 18334 1
+ 5 17373
+ 17 18333
= 18337 25
spec 56 8136 2161
refl 18336
law 18340
subst 18338 17373 8136 18339 18341
+ 1 18333
= 18334 18343
refl 18332
law 18345
subst 18344 238 5 8971 18346
subst 18335 18336 18236 18342 18347
spec 16701 8136 16702
subst 18331 18332 18236 18348 18349
refl 18282
law 18351
subst 18330 18280 18236 18350 18352
subst 18286 18287 18242 18328 18353
spec 18201 18236 18202
subst 18240 18282 18242 18354 18355
subst 18240 18242 18061 18279 18356
* 17789 10260
* 16070 17900
= 18359 16775
= 17900 1
* 16070 5
* 15477 17
= 18363 1
+ 238 148
+ 7502 146
= 18366 1
+ 5 148
+ 17 146
= 18369 25
refl 18368
law 18371
subst 18370 148 8136 16636 18372
+ 1 146
= 18366 18374
refl 18365
law 18376
subst 18375 238 5 8971 18377
subst 18367 18368 18236 18373 18378
spec 16796 5 16797
subst 18364 18365 18236 18379 18380
= 17900 8913
refl 10260
law 18383
subst 18382 373 16070 16276 18384
subst 18361 18362 18236 18381 18385
refl 18358
law 18387
subst 18360 10260 18236 18386 18388
* 1 17900
= 18050 18390
refl 18044
law 18392
subst 18391 168 17789 18222 18393
subst 18052 18358 18237 18389 18394
subst 18052 18237 18061 18357 18395
subst 18052 18061 18053 18235 18396
subst 18052 18053 12079 18058 18397
subst 18051 18044 12079 18398 18393
* 13608 1
= 18400 17926
= 1 18047
= 18047 1
* 375 373
* 18404 12079
* 337 335
* 18406 13608
* 1 13608
= 18407 18408
spec 5998 373 5999
refl 18405
law 18411
subst 18409 18404 12079 18410 18412
= 1 18407
* 18406 1
* 337 789
= 18415 18416
spec 6029 373 6030
spec 18417 12079 18418
subst 18414 18405 18045 18419 18412
subst 18403 18405 17874 18413 18420
refl 18045
law 18422
subst 18402 18045 17874 18421 18423
refl 17875
law 18425
subst 18401 17874 18045 18424 18426
subst 18049 12079 18044 18399 18427
* 17900 1
* 12628 18429
* 18050 4903
= 18430 18431
* 12674 59
* 786 9186
= 18433 18434
all 18435
* 7477 59
* 1376 70
= 18437 18438
all 18439
all 18440
spec 578 168 2161
spec 18441 375 18442
spec 18436 10260 18443
spec 18432 17909 18444
subst 18043 18046 17875 18428 18445
refl 17930
law 18447
subst 18042 17930 17875 18446 18448
refl 17924
law 18450
subst 18041 17875 17930 18449 18451
subst 17929 17932 17915 18039 18452
+ 17921 1
= 17922 18454
refl 17920
law 18456
subst 18455 17873 17876 2161 18457
subst 17923 17924 17915 18453 18458
+ 17902 1
* 13609 18460
+ 17921 18017
= 18461 18462
* 17890 8
+ 17891 18023
= 18464 18465
all 18466
spec 74 12080 2161
spec 18467 17910 18468
spec 18463 1 18469
subst 17918 17920 17915 18459 18470
mp 17916 17917 18471
intro 18472
mp 17908 17912 18473
intro 18474
mp 17899 2161 18475
intro 18476
gen 18477
mp 17879 17888 18478
intro 18479
dne 18480
mp 17872 2161 18481
intro 18482
gen 18483
mp 17772 17863 18484
intro 18485
dne 18486
mp 17769 2161 18487
intro 18488
gen 18489
mp 601 2161 18490
intro 18491
dne 18492
intro 18493
intro 18494
intro 18495
intro 18496
gen 18497
gen 18498
gen 18499
gen 18500
mp 624 17759 18501
intro 18502
* 9989 69
= 18504 1
* 112 83
* 112 69
* 127 18507
= 18508 1
* 112 8869
* 146 148
= 1 18511
spec 18120 70 18121
refl 574
law 18514
subst 18512 574 18510 18513 18515
= 18508 8649
= 18507 1
* 17 148
= 1 18519
= 18519 1
= 18519 70
refl 8869
law 18523
subst 18522 70 8913 17325 18524
subst 18521 17702 17565 17723 18525
subst 18520 8869 17565 18526 18524
* 17 64
= 18090 1
* 1 69
= 18099 59
refl 18530
law 18532
subst 18531 69 4921 4980 18533
* 8913 5
spec 17319 5 17320
* 70 5
= 18111 8913
refl 18537
law 18539
subst 18538 70 8913 17325 18540
= 1 18111
spec 4946 5 17330
subst 18542 18537 18528 18543 18540
subst 18529 18537 18535 18541 18544
subst 18529 18535 18530 18536 18545
subst 18529 18530 17565 18534 18546
= 18507 478
refl 83
law 18549
subst 18548 59 64 8916 18550
subst 18518 18528 17565 18547 18551
subst 18518 17565 8869 18527 18552
refl 18506
law 18554
subst 18517 83 8869 18553 18555
subst 18509 18510 574 18516 18556
spec 16612 59 16613
subst 18505 18506 574 18557 18558
gen 18559
gen 18560
gen 18561
gen 18562
mp 579 18503 18563
intro 18564
spec 561 1 2161
mp 469 18566 2161
* 17 17214
s 18568
= 1403 18569
imp 18570 89
all 18571
imp 18572 89
s 59
* 6 18574
= 18575 565
spec 18571 18574 2161
s 64
* 193 18578
* 1 1
* 1 18580
s 18581
= 18579 18582
subst 4006 5 193 2161 4268
* 6 5
s 18585
* 12316 18586
= 18587 1
+ 18580 18581
+ 18580 18589
+ 18580 18590
+ 1 18591
+ 1 18592
+ 1 18593
+ 51 18594
+ 51 18595
* 193 193
* 193 18597
s 18598
* 6 6
* 6 18600
s 18601
= 1 18602
= 18602 1
+ 18595 51
+ 563 564
+ 563 18606
+ 563 18607
+ 5 18608
+ 5 18609
+ 5 18610
+ 51 18611
+ 18612 51
= 18613 1
+ 18594 51
+ 51 18615
+ 18611 51
+ 51 18617
= 18618 456
= 18617 1
+ 51 18593
+ 1 18621
spec 16731 18593 16733
+ 18593 51
+ 1 18624
+ 18610 51
+ 5 18626
= 18627 8
= 18626 1
+ 51 18592
+ 1 18630
spec 16731 18592 16733
+ 18592 51
+ 1 18633
+ 18609 51
+ 5 18635
= 18636 8
= 18635 1
+ 51 18591
+ 1 18639
spec 16731 18591 16733
+ 18591 51
+ 1 18642
+ 18608 51
+ 5 18644
= 18645 8
= 18644 1
+ 51 18590
+ 18580 18648
+ 563 456
+ 563 1
+ 51 18651
= 18650 18652
+ 17214 8
+ 17214 1
+ 5 18655
= 18654 18656
all 18657
spec 34 18580 2161
spec 18658 51 18659
spec 18653 18590 18660
+ 18590 51
+ 18580 18662
+ 18607 51
+ 563 18664
= 18665 18651
= 18664 1
+ 51 18589
+ 18580 18668
spec 18653 18589 18660
+ 18589 51
+ 18580 18671
+ 18606 51
+ 563 18673
= 18674 18651
= 18673 1
+ 51 18581
+ 18580 18677
spec 18653 18581 18660
+ 18581 51
+ 18580 18680
+ 564 51
+ 563 18682
= 18683 18651
+ 564 1
+ 1 564
= 18685 18686
spec 15 18581 2161
spec 18687 51 18688
refl 18681
law 18690
subst 18684 18680 18677 18689 18691
+ 18606 1
+ 563 18685
= 18693 18694
+ 17214 5
+ 18696 1
= 18697 18654
all 18698
spec 23 18580 2161
spec 18699 18581 18700
spec 18695 51 18701
subst 18676 18681 18678 18692 18702
subst 18676 18678 18668 18679 18703
refl 18672
law 18705
subst 18675 18671 18668 18704 18706
+ 18607 1
+ 563 18693
= 18708 18709
spec 18699 18589 18700
spec 18710 51 18711
subst 18667 18672 18669 18707 18712
subst 18667 18669 18648 18670 18713
refl 18663
law 18715
subst 18666 18662 18648 18714 18716
+ 18608 1
+ 563 18708
= 18718 18719
spec 18699 18590 18700
spec 18720 51 18721
subst 18647 18663 18649 18717 18722
subst 18647 18649 18639 18661 18723
refl 18643
law 18725
subst 18646 18642 18639 18724 18726
+ 18609 1
+ 5 18718
= 18728 18729
spec 22 18591 15291
spec 18730 51 18731
subst 18638 18643 18640 18727 18732
subst 18638 18640 18630 18641 18733
refl 18634
law 18735
subst 18637 18633 18630 18734 18736
+ 18610 1
+ 5 18728
= 18738 18739
spec 22 18592 15291
spec 18740 51 18741
subst 18629 18634 18631 18737 18742
subst 18629 18631 18621 18632 18743
refl 18625
law 18745
subst 18628 18624 18621 18744 18746
+ 18611 1
+ 5 18738
= 18748 18749
spec 22 18593 15291
spec 18750 51 18751
subst 18620 18625 18622 18747 18752
subst 18620 18622 18595 18623 18753
refl 18616
law 18755
subst 18619 18615 18595 18754 18756
+ 18612 1
+ 51 18748
= 18758 18759
spec 7204 18594 7205
spec 18760 51 18761
subst 18614 18616 18596 18757 18762
s 18595
= 1 18613
+ 18595 0
s 18766
+ 18612 0
s 18768
= 18769 193
add0 18595
law 18771
refl 18767
law 18773
subst 18770 18766 18595 18772 18774
addS 18595 0
law 18776
subst 18614 18767 18764 18775 18777
refl 18605
law 18779
subst 18765 18605 18764 18778 18780
= 18602 193
= 18601 1
+ 1 18580
+ 1 18784
+ 51 18785
* 456 18786
+ 5 563
+ 5 18788
+ 51 18789
* 7200 18790
= 18791 1
+ 1 18590
+ 18786 18793
+ 5 18607
+ 18790 18795
= 18796 1
+ 18785 18793
+ 51 18798
+ 18789 18795
+ 51 18800
= 18801 456
= 18800 1
+ 18784 18793
+ 1 18804
+ 18788 18795
+ 5 18806
= 18807 8
= 18806 1
+ 18580 18793
+ 1 18810
+ 563 18795
+ 5 18812
= 18813 8
+ 563 8
+ 5 18651
= 18815 18816
spec 18658 1 18659
spec 18817 18590 18818
refl 18811
law 18820
subst 18814 18810 18592 18819 18821
+ 18788 1
= 18823 18816
spec 22 18580 15291
spec 18824 18793 18825
subst 18809 18811 18593 18822 18826
refl 18805
law 18828
subst 18808 18804 18593 18827 18829
+ 18789 1
+ 5 18823
= 18831 18832
spec 22 18784 15291
spec 18833 18793 18834
subst 18803 18805 18594 18830 18835
refl 18799
law 18837
subst 18802 18798 18594 18836 18838
+ 18790 1
+ 51 18831
= 18840 18841
spec 7204 18785 7205
spec 18842 18793 18843
subst 18797 18799 18595 18839 18844
* 51 18786
* 1 18786
+ 18846 18847
* 51 18790
* 5 18790
+ 18849 18850
= 18851 1
+ 18786 18847
+ 18790 18850
= 18854 18840
= 18850 1
* 1 18785
+ 52 18857
* 5 18789
+ 4752 18859
= 18860 1
+ 1 18857
+ 5 18859
= 18863 8
= 18859 1
* 1 18784
+ 18580 18866
* 5 18788
+ 563 18868
= 18869 18651
* 5 8
+ 563 59
= 18871 18872
spec 73 1 15390
spec 18873 18580 18874
refl 18867
law 18876
subst 18870 18866 18589 18875 18877
spec 18873 18784 18874
subst 18865 18867 18590 18878 18879
refl 18862
law 18881
subst 18864 18857 18590 18880 18882
+ 1 18859
= 18860 18884
refl 18858
law 18886
subst 18885 52 1 4755 18887
subst 18861 18862 18793 18883 18888
spec 15404 18785 15405
subst 18856 18858 18793 18889 18890
refl 18853
law 18892
subst 18855 18847 18793 18891 18893
+ 1 18850
= 18851 18895
= 18849 1
* 51 18785
+ 17370 18898
* 51 18789
+ 17370 18900
= 18901 1
+ 51 18898
+ 51 18900
= 18904 456
= 18900 1
* 51 18784
+ 55 18907
* 51 18788
+ 238 18909
= 18910 1
+ 1 18907
+ 5 18909
= 18913 8
= 18909 1
* 51 18580
+ 55 18916
* 51 563
+ 238 18918
= 18919 1
+ 1 18916
+ 5 18918
= 18922 8
spec 56 18580 2161
refl 18921
law 18925
subst 18923 18916 18580 18924 18926
+ 1 18918
= 18919 18928
refl 18917
law 18930
subst 18929 55 1 9352 18931
subst 18920 18921 18784 18927 18932
spec 8804 1 8805
spec 8803 18580 18934
subst 18915 18917 18784 18933 18935
refl 18912
law 18937
subst 18914 18907 18784 18936 18938
+ 1 18909
= 18910 18940
refl 18908
law 18942
subst 18941 55 1 9352 18943
subst 18911 18912 18785 18939 18944
spec 8803 18784 18934
subst 18906 18908 18785 18945 18946
refl 18903
law 18948
subst 18905 18898 18785 18947 18949
+ 1 18900
= 18901 18951
refl 18899
law 18953
subst 18952 17370 51 17385 18954
subst 18902 18903 18786 18950 18955
spec 17392 18785 17393
subst 18897 18899 18786 18956 18957
refl 18848
law 18959
subst 18896 18846 18786 18958 18960
subst 18852 18853 18794 18894 18961
spec 7566 1 7567
spec 7565 18786 18963
subst 18792 18848 18794 18962 18964
subst 18792 18794 18595 18845 18965
* 456 18597
* 7200 18600
= 18968 7563
= 18600 1
* 456 456
* 7200 7200
= 18972 1
+ 456 18784
spec 7203 18784 17829
* 1 456
+ 17390 18976
* 51 7200
* 5 7200
+ 18978 18979
= 18980 1
+ 456 18976
+ 7200 18979
= 18983 7201
= 18979 1
+ 52 18580
+ 4752 563
+ 1 563
= 18987 18988
refl 18986
law 18990
subst 18989 52 1 4755 18991
spec 15404 1 15405
subst 18985 18986 18784 18992 18993
refl 18982
law 18995
subst 18984 18976 18784 18994 18996
+ 1 18979
= 18980 18998
= 18978 1
+ 17370 238
= 19001 1
+ 51 55
+ 51 238
= 19004 456
refl 19003
law 19006
subst 19005 55 1 9352 19007
+ 1 238
= 19001 19009
refl 17391
law 19011
subst 19010 17370 51 17385 19012
subst 19002 19003 456 19008 19013
spec 17392 1 17393
subst 19000 17391 456 19014 19015
refl 18977
law 19017
subst 18999 17390 456 19016 19018
subst 18981 18982 18974 18997 19019
spec 7565 456 18963
subst 18973 18977 18974 19020 19021
subst 18973 18974 18786 18975 19022
* 456 193
* 7200 6
= 19025 7563
refl 19024
law 19027
subst 19026 193 456 17852 19028
* 1 6
= 18600 19030
refl 18597
law 19032
subst 19031 193 456 17852 19033
subst 18970 19024 18971 19029 19034
subst 18970 18971 18786 19023 19035
refl 18967
law 19037
subst 18969 18597 18786 19036 19038
* 1 18600
= 18601 19040
refl 18598
law 19042
subst 19041 193 456 17852 19043
subst 18783 18967 18787 19039 19044
subst 18783 18787 18595 18966 19045
refl 18599
law 19047
subst 18782 18598 18595 19046 19048
subst 18604 18764 18605 18781 19049
subst 18604 18605 18596 18763 19050
subst 18603 18599 18596 19051 19048
+ 51 456
+ 51 18784
* 19053 19054
+ 51 7200
+ 51 18788
* 19056 19057
= 19058 1
+ 1 18793
+ 51 19060
+ 19054 19061
+ 5 18795
+ 51 19063
+ 19057 19064
= 19065 1
+ 18784 19061
+ 51 19067
+ 18788 19064
+ 51 19069
= 19070 456
= 19069 1
+ 18580 19061
+ 1 19073
+ 563 19064
+ 5 19075
= 19076 8
= 19075 1
+ 18580 19060
+ 51 19079
+ 563 19063
+ 51 19081
= 19082 456
= 19081 1
spec 18817 18793 18818
subst 19084 18811 18593 18822 19085
refl 19080
law 19087
subst 19083 19079 18593 19086 19088
spec 18653 19060 18660
subst 19078 19080 18621 19089 19090
refl 19074
law 19092
subst 19077 19073 18621 19091 19093
spec 18824 19061 18825
subst 19072 19074 18622 19094 19095
subst 19072 18622 18595 18623 19096
refl 19068
law 19098
subst 19071 19067 18595 19097 19099
+ 19057 1
+ 51 18823
= 19101 19102
spec 7204 18784 7205
spec 19103 19061 19104
subst 19066 19068 18596 19100 19105
* 51 19054
* 456 19054
+ 19107 19108
* 51 19057
* 7200 19057
+ 19110 19111
= 19112 1
+ 19054 19108
+ 19057 19111
= 19115 19101
= 19111 1
+ 1 18589
+ 19054 19118
+ 5 18606
+ 19057 19120
= 19121 1
+ 18784 19118
+ 51 19123
+ 18788 19120
+ 51 19125
= 19126 456
= 19125 1
+ 18580 19118
+ 1 19129
+ 563 19120
+ 5 19131
= 19132 8
spec 18817 18589 18818
refl 19130
law 19135
subst 19133 19129 18793 19134 19136
spec 18824 19118 18825
subst 19128 19130 19060 19137 19138
refl 19124
law 19140
subst 19127 19123 19060 19139 19141
spec 19103 19118 19104
subst 19122 19124 19061 19142 19143
* 1 19054
+ 19107 19145
* 5 19057
+ 19110 19147
= 19148 1
+ 19054 19145
+ 19057 19147
= 19151 19101
= 19147 1
+ 52 18866
+ 4752 18868
= 19155 1
+ 1 18866
+ 5 18868
= 19158 8
refl 19157
law 19160
subst 19159 18866 18589 18875 19161
+ 1 18868
= 19155 19163
refl 19154
law 19165
subst 19164 52 1 4755 19166
subst 19156 19157 19118 19162 19167
spec 15404 18784 15405
subst 19153 19154 19118 19168 19169
refl 19150
law 19171
subst 19152 19145 19118 19170 19172
+ 1 19147
= 19148 19174
= 19110 1
+ 17370 18907
+ 17370 18909
= 19178 1
+ 51 18907
+ 51 18909
= 19181 456
refl 19180
law 19183
subst 19182 18907 18784 18936 19184
= 19178 18940
refl 19177
law 19187
subst 19186 17370 51 17385 19188
subst 19179 19180 19054 19185 19189
spec 17392 18784 17393
subst 19176 19177 19054 19190 19191
refl 19146
law 19193
subst 19175 19107 19054 19192 19194
subst 19149 19150 19119 19173 19195
spec 7565 19054 18963
subst 19117 19146 19119 19196 19197
subst 19117 19119 19061 19144 19198
refl 19114
law 19200
subst 19116 19108 19061 19199 19201
+ 1 19111
= 19112 19203
refl 19109
law 19205
subst 19204 19107 19054 19192 19206
subst 19113 19114 19062 19202 19207
* 19056 1
+ 55 7563
= 19209 19210
spec 7566 456 7567
spec 19211 19054 19212
subst 19059 19109 19062 19208 19213
subst 19059 19062 18596 19106 19214
* 193 1
s 19216
* 19053 19217
* 19056 18586
= 19219 19209
= 18586 1
+ 18784 51
+ 18788 51
= 19223 1
+ 51 18580
+ 1 19225
spec 16731 18580 16733
+ 18580 51
+ 1 19228
+ 563 51
+ 5 19230
= 19231 8
= 18651 18988
spec 15 18580 2161
spec 19233 51 19234
refl 19229
law 19236
subst 19232 19228 19225 19235 19237
spec 18824 51 18825
subst 19224 19229 19226 19238 19239
subst 19224 19226 19054 19227 19240
s 18784
= 1 19223
+ 18784 0
s 19244
+ 18788 0
s 19246
= 19247 193
add0 18784
law 19249
refl 19245
law 19251
subst 19248 19244 18784 19250 19252
addS 18784 0
law 19254
subst 19224 19245 19242 19253 19255
refl 19222
law 19257
subst 19243 19222 19242 19256 19258
= 18586 193
= 18585 1
* 456 1
* 7200 5
= 19263 1
+ 55 18580
+ 238 563
= 19266 18988
refl 19265
law 19268
subst 19267 55 1 9352 19269
spec 7565 1 18963
subst 19264 19265 18784 19270 19271
= 18585 64
refl 19216
law 19274
subst 19273 193 456 17852 19275
subst 19261 19262 18784 19272 19276
refl 19217
law 19278
subst 19260 19216 18784 19277 19279
subst 19221 19242 19222 19259 19280
subst 19221 19222 19054 19241 19281
refl 19218
law 19283
subst 19220 19217 19054 19282 19284
* 1 18586
= 18587 19286
s 193
= 12316 1
+ 456 51
+ 7200 51
= 19291 1
+ 51 17833
+ 51 17805
= 19294 456
refl 19293
law 19296
subst 19295 17833 456 17835 19297
spec 7203 51 17829
subst 19292 19293 19053 19298 19299
s 456
= 1 19291
+ 456 0
s 19303
+ 7200 0
s 19305
= 19306 193
add0 456
law 19308
refl 19304
law 19310
subst 19307 19303 456 19309 19311
addS 456 0
law 19313
subst 19292 19304 19301 19312 19314
refl 19290
law 19316
subst 19302 19290 19301 19315 19317
= 12316 193
refl 19288
law 19320
subst 19319 193 456 17852 19321
subst 19289 19301 19290 19318 19322
subst 19289 19290 19053 19300 19323
* 19288 19217
refl 19325
law 19326
subst 19287 19288 19053 19324 19327
subst 18588 19218 19055 19285 19328
subst 18588 19055 18596 19215 19329
subst 18588 18596 18599 19052 19330
subst 18583 193 5 18584 19331
mp 18576 18577 19332
intro 19333
mp 18573 2161 19334
intro 19335
gen 19336
mp 196 18567 19337
intro 19338
dne 19339
intro 19340
gen 19341
mp 571 18565 19342
intro 19343
spec 4810 1 4811
mp 469 19345 2161
mp 2192 19346 2237
intro 19347
mp 192 2249 19348
intro 19349
gen 19350
mp 562 19344 19351
intro 19352
imp 549 89
all 19354
= 13995 17
imp 19356 89
all 19357
imp 19358 89
imp 19359 89
imp 834 19360
imp 19361 89
imp 19362 89
all 19363
imp 19364 89
* 193 5
spec 539 19366 2161
spec 19365 17 19367
imp 842 89
all 19369
imp 19370 89
spec 19369 1 2161
imp 14002 842
* 604 1
+ 19374 5
= 19375 375
imp 19376 89
all 19377
imp 19378 89
imp 19379 89
imp 11809 19380
imp 19381 89
imp 19382 11818
all 19383
= 542 337
imp 19385 89
all 19386
imp 19387 89
imp 19388 89
imp 263 19389
imp 19390 89
= 337 265
imp 19392 89
all 19393
imp 19394 89
imp 19395 89
imp 263 19396
imp 19397 89
imp 19391 19398
all 19399
all 19400
spec 553 112 2161
spec 19401 17 19402
spec 19384 5 19403
spec 19373 1 19404
mp 549 19405 2161
mp 272 19372 19406
intro 19407
mp 19371 2161 19408
intro 19409
gen 19410
mp 19355 19368 19411
intro 19412
dne 19413
gen 19414
gen 19415
gen 19416
mp 560 19353 19417
intro 19418
mp 548 2161 14141
intro 19420
dne 19421
mp 263 2161 19422
mp 546 2161 2161
intro 19424
intro 19425
mp 548 2161 19426
intro 19427
dne 19428
spec 687 1 2161
= 1 14154
subst 19431 542 127 2161 14162
subst 10223 542 265 14163 19432
mp 266 19430 19433
intro 19434
mp 689 2161 19435
intro 19436
gen 19437
mp 545 19429 19438
intro 19439
dne 19440
mp 269 19423 19441
intro 19442
intro 19443
gen 19444
gen 19445
gen 19446
gen 19447
mp 554 19419 19448
intro 19449
= 528 168
imp 19451 89
all 19452
imp 19453 89
imp 19454 89
imp 526 19455
imp 19456 89
imp 19457 89
all 19458
imp 19459 89
imp 538 19460
all 19461
= 7 168
imp 19463 89
all 19464
imp 19465 89
+ 1403 5
= 19467 0
imp 19468 89
all 19469
imp 19470 89
imp 19471 89
imp 19466 19472
imp 19473 89
imp 19474 89
all 19475
imp 19476 89
ind 538
+ 58 0
= 19479 0
imp 19480 89
all 19481
imp 19482 89
imp 19483 89
imp 460 19484
imp 19485 89
spec 19475 0 2161
mp 460 2161 17774
* 193 0
+ 19489 0
= 19490 0
spec 19481 0 2161
* 6 0
+ 19493 0
= 19494 1
mul0 193
law 19496
add0 19489
law 19498
subst 19495 19489 0 19497 19499
mp 19491 19492 19500
intro 19501
mp 19483 19488 19502
intro 19503
mp 19486 19487 19504
intro 19505
mp 19477 19478 19506
+ 789 5
= 19508 373
imp 19509 89
all 19510
imp 19511 89
imp 19512 89
imp 4282 19513
imp 19514 89
imp 19515 89
all 19516
imp 19517 89
mp 532 2161 2161
intro 19519
intro 19520
mp 534 2161 19521
intro 19522
dne 19523
+ 6317 5
= 19525 335
imp 19526 89
all 19527
imp 19528 89
imp 19529 89
imp 16974 19530
imp 19531 89
imp 19532 89
all 19533
imp 19534 89
= 6 373
imp 19536 89
= 3170 335
imp 19538 89
all 19539
imp 19540 89
+ 789 168
= 19542 373
imp 19543 89
all 19544
imp 19545 89
imp 19546 89
imp 19541 19547
imp 19548 89
spec 19533 6 2161
imp 17804 89
imp 19551 3240
imp 10851 19552
spec 210 6 2161
spec 19553 373 19554
mp 13343 19555 2161
mp 19537 19556 2161
mp 19541 2161 19557
+ 527 6
= 19559 168
spec 19544 1 2161
+ 786 168
= 19562 1
s 528
s 14184
= 19565 193
refl 19564
law 19567
subst 19566 528 17 2161 19568
addS 527 5
law 19570
subst 19563 19564 168 19569 19571
mp 19560 19561 19572
intro 19573
mp 19546 19558 19574
intro 19575
mp 19549 19550 19576
intro 19577
mp 19535 2161 19578
intro 19579
+ 789 0
= 19581 373
imp 19582 89
all 19583
imp 19584 89
imp 19585 89
imp 6179 19586
imp 19587 89
spec 19533 0 2161
spec 460 112 2161
mp 6179 2161 19590
* 373 193
+ 19592 0
= 19593 168
spec 19583 193 2161
+ 14587 0
= 19596 1
+ 527 373
= 14432 1
+ 64 1
+ 64 168
= 19600 19601
= 1 335
= 1 168
refl 6
law 19605
subst 19604 6 373 2161 19606
refl 373
law 19608
subst 19603 373 6 19607 19609
+ 58 6
refl 19611
law 19612
subst 19602 6 373 19610 19613
subst 19599 19559 168 19572 19614
mulS 373 1
law 19616
add0 19592
law 19618
subst 19597 19592 19598 19617 19619
subst 19597 19598 168 19615 19620
mp 19594 19595 19621
intro 19622
mp 19585 19591 19623
intro 19624
mp 19588 19589 19625
intro 19626
mp 19535 2161 19627
intro 19628
mp 19537 19580 19629
intro 19630
dne 19631
mp 19535 2161 19632
intro 19633
gen 19634
mp 531 19524 19635
intro 19636
dne 19637
intro 19638
mp 534 2161 14323
intro 19640
dne 19641
mp 526 19639 19642
mp 19518 2161 19643
intro 19644
gen 19645
mp 537 2161 19646
intro 19647
dne 19648
intro 19649
gen 19650
mp 19462 19507 19651
gen 19652
mp 540 19450 19653
intro 19654
imp 3245 508
imp 469 19656
all 19657
imp 19658 512
imp 19659 89
imp 19660 89
imp 469 19661
imp 19662 89
imp 19663 89
all 19664
imp 19665 89
imp 520 19666
all 19667
imp 2165 508
imp 469 19669
all 19670
imp 19671 200
imp 19672 89
imp 19673 89
imp 469 19674
imp 19675 89
imp 19676 89
all 19677
imp 19678 89
ind 520
= 59 168
imp 19681 89
all 19682
imp 19683 89
imp 2165 19684
imp 469 19685
all 19686
imp 102 89
imp 19687 19688
imp 19689 89
imp 19690 89
imp 460 19691
imp 19692 89
spec 19677 193 2161
= 456 0
imp 19695 89
all 19696
imp 19697 89
spec 181 0 2161
imp 108 469
imp 465 19700
all 19701
spec 125 51 2161
spec 19702 1 19703
spec 19701 0 19704
mp 469 19705 2161
mp 2165 19706 2161
mp 19698 19699 19707
intro 19708
dne 19709
intro 19710
intro 19711
gen 19712
mp 19687 2161 19713
mp 102 19714 13977
intro 19715
mp 19690 19488 19716
intro 19717
mp 19693 19694 19718
intro 19719
mp 19679 19680 19720
= 8 335
imp 19722 89
all 19723
imp 19724 89
imp 19725 508
imp 469 19726
all 19727
imp 853 89
imp 19728 19729
imp 19730 89
imp 19731 89
imp 469 19732
imp 19733 89
imp 19734 89
all 19735
imp 19736 89
* 5 168
= 456 19738
imp 19739 89
all 19740
imp 19741 89
* 17 373
= 59 19743
imp 19744 89
all 19745
imp 19746 89
imp 3245 19747
imp 469 19748
all 19749
= 113 19738
imp 19751 89
all 19752
imp 19753 89
imp 19754 89
imp 19750 19755
imp 19756 89
imp 19757 89
imp 19742 19758
imp 19759 89
spec 19735 19030 2161
= 456 168
imp 19762 89
all 19763
imp 19764 89
spec 476 1 2161
spec 475 6 19766
mp 469 19767 2161
spec 460 5 2161
mp 19765 19768 19769
mp 19742 2161 19770
imp 19604 89
= 70 112
imp 19773 89
all 19774
imp 19775 89
= 70 148
imp 19777 89
all 19778
imp 19779 89
imp 19776 19780
spec 489 1 2161
spec 488 5 19782
spec 19781 168 19783
imp 587 639
imp 469 19785
spec 19786 1 2161
mp 469 19787 2161
spec 491 17 17096
spec 209 168 14675
mp 3245 19790 2161
mp 19772 19791 2161
mp 526 19789 19792
mp 504 19788 19793
mp 508 19784 19794
mp 19747 2161 19795
intro 19796
= 64 19738
spec 19745 5 2161
= 8913 19743
subst 2234 1 168 2161 2236
* 1 373
= 527 19802
spec 66 168 2161
spec 19803 5 19804
subst 19800 168 1 19801 19805
mp 19798 19799 19806
intro 19807
mp 19747 2161 19808
intro 19809
mp 19772 19797 19810
intro 19811
dne 19812
intro 19813
intro 19814
gen 19815
mp 19750 2161 19816
= 8 19738
imp 19818 89
all 19819
imp 19820 89
spec 13133 1 13134
spec 14830 19030 19822
mp 121 19823 2161
spec 499 1 2161
spec 498 6 19825
mp 19765 19826 19769
mp 19821 19824 19827
mp 19754 19817 19828
intro 19829
mp 19757 19771 19830
intro 19831
mp 19760 19761 19832
intro 19833
intro 19834
mp 121 2161 2161
intro 19836
intro 19837
mp 513 2161 19838
intro 19839
dne 19840
mp 121 19835 19841
intro 19842
mp 511 2161 2161
intro 19844
intro 19845
mp 513 2161 19846
intro 19847
dne 19848
mp 511 19843 19849
intro 19850
mp 514 2161 2161
intro 19852
intro 19853
mp 516 2161 19854
intro 19855
dne 19856
mp 514 19851 19857
intro 19858
mp 516 2161 13304
intro 19860
dne 19861
mp 469 19859 19862
intro 19863
mp 517 19864 2161
mp 19737 2161 19865
intro 19866
gen 19867
mp 519 2161 19868
intro 19869
dne 19870
intro 19871
gen 19872
mp 19668 19721 19873
gen 19874
mp 522 19655 19875
intro 19876
+ 15344 1
= 19878 69
imp 19879 89
all 19880
imp 19881 89
= 25 15344
imp 19883 89
all 19884
imp 19885 89
= 113 16115
imp 19887 89
all 19888
imp 19889 89
+ 16115 1
= 19891 5
imp 19892 89
all 19893
imp 19894 89
imp 19895 121
imp 19890 19896
spec 14831 4752 14832
spec 19897 59 19898
= 5 4752
spec 14682 4752 14683
= 1 15344
refl 4752
law 19903
subst 19902 4752 5 15362 19904
mp 19900 19901 19905
mp 19886 19899 19906
= 19891 148
imp 19908 89
all 19909
imp 19910 89
imp 469 19911
imp 4015 19912
= 147 16126
imp 19914 89
all 19915
imp 19916 89
imp 108 19917
imp 4071 19918
all 19919
= 2490 112
imp 19921 89
all 19922
imp 19923 89
+ 4926 1
= 19925 148
imp 19926 89
all 19927
imp 19928 89
imp 108 19929
imp 19924 19930
all 19931
all 19932
spec 157 5 2161
spec 19933 5 19934
spec 19920 51 19935
spec 19913 1 19936
mp 4460 19937 13337
mp 469 19938 2161
mp 19882 19907 19939
intro 19940
gen 19941
gen 19942
mp 500 19877 19943
intro 19944
+ 17807 1
= 19946 17805
imp 19947 89
all 19948
imp 19949 89
= 7638 18
imp 19951 89
all 19952
imp 19953 89
imp 19954 14828
all 19955
spec 166 5 2161
spec 19956 1 19957
spec 164 51 19958
= 169 17805
imp 19960 89
all 19961
imp 19962 89
= 19946 168
imp 19964 89
all 19965
imp 19966 89
+ 16259 1
= 19968 373
imp 19969 89
all 19970
imp 19971 89
= 19968 5
imp 19973 89
all 19974
imp 19975 89
imp 10851 19976
imp 19972 19977
+ 15499 1
= 19979 17
imp 19980 89
all 19981
imp 19982 89
= 19979 5
imp 19984 89
all 19985
imp 19986 89
imp 108 19987
imp 19983 19988
all 19989
spec 125 17805 2161
spec 19990 6 19991
spec 19978 17833 19992
= 17805 6
imp 17809 19976
spec 110 17805 2161
spec 19995 6 19996
subst 19604 6 7200 17822 19606
subst 17809 7200 6 19998 17806
mp 19994 19997 19999
mp 19967 19993 20000
= 7 17805
imp 20002 89
all 20003
imp 20004 89
= 374 168
imp 20006 89
all 20007
imp 20008 89
imp 186 10851
imp 20009 20010
spec 10856 193 10857
spec 20011 17833 20012
mp 173 20013 2161
= 193 17833
imp 17832 186
spec 110 193 2161
spec 20016 17833 20017
subst 17836 17833 456 17835 17850
subst 17832 456 17833 20019 17852
mp 20015 20018 20020
mp 20005 20014 20021
mp 19963 20001 20022
mp 19950 19959 20023
intro 20024
gen 20025
gen 20026
mp 493 19945 20027
intro 20028
= 8649 572
imp 20030 89
all 20031
imp 20032 89
* 112 64
= 20034 69
spec 20031 64 2161
* 127 4921
= 20037 1
* 478 5
* 16126 17
= 20040 8913
refl 20039
law 20042
subst 20041 478 17 2161 20043
= 1 20040
spec 8634 1 8635
spec 16161 5 20046
subst 20045 20039 20034 20047 20043
subst 20038 20039 69 20044 20048
mp 20035 20036 20049
intro 20050
mp 20033 2161 20051
intro 20052
gen 20053
mp 481 2161 20054
intro 20055
dne 20056
intro 20057
gen 20058
gen 20059
gen 20060
mp 490 20029 20061
intro 20062
+ 17370 1
= 20064 69
imp 20065 89
all 20066
imp 20067 89
= 456 17370
imp 20069 89
all 20070
imp 20071 89
= 20064 5
imp 20073 89
all 20074
imp 20075 89
imp 20076 469
imp 20072 20077
spec 19702 17370 19703
spec 20078 59 20079
= 51 17370
= 51 1
imp 20082 469
spec 110 51 2161
spec 20083 17370 20084
= 1 17370
refl 17370
law 20087
subst 20086 17370 51 17385 20088
mp 20081 20085 20089
mp 20072 20080 20090
= 20064 148
imp 20092 89
all 20093
imp 20094 89
imp 469 20095
imp 716 20096
= 14888 16126
imp 20098 89
all 20099
imp 20100 89
imp 108 20101
imp 583 20102
all 20103
spec 14903 5 14904
spec 20104 51 20105
spec 20097 1 20106
mp 465 20107 2161
mp 469 20108 2161
mp 20068 20091 20109
intro 20110
intro 20111
gen 20112
gen 20113
mp 477 20063 20114
intro 20115
imp 97 460
spec 175 0 2161
spec 20117 1 20118
mp 97 20119 2198
gen 20120
mp 461 20116 20121
intro 20122
= 51 245
imp 20124 89
all 20125
imp 20126 89
imp 20127 89
imp 243 20128
imp 20129 89
= 51 265
imp 20131 89
all 20132
imp 20133 89
imp 20134 89
imp 263 20135
imp 20136 89
= 51 284
imp 20138 89
all 20139
imp 20140 89
imp 20141 89
imp 282 20142
imp 20143 89
imp 20137 20144
imp 440 20145
all 20146
all 20147
imp 20130 89
imp 20148 20149
imp 20150 89
imp 20151 89
imp 20130 20152
imp 20153 89
imp 20154 89
all 20155
imp 20156 89
spec 453 51 2161
s 17370
= 237 20159
imp 20160 89
all 20161
imp 20162 89
* 1 20159
+ 20164 51
= 51 20165
imp 20166 89
all 20167
imp 20168 89
imp 20169 89
imp 20163 20170
imp 20171 89
* 168 51
s 20173
= 7 20174
imp 20175 89
all 20176
imp 20177 89
* 1 20174
+ 20179 5
= 51 20180
imp 20181 89
all 20182
imp 20183 89
imp 20184 89
imp 20178 20185
imp 20186 89
* 276 51
s 20188
= 275 20189
imp 20190 89
all 20191
imp 20192 89
* 1 20189
+ 20194 273
= 51 20195
imp 20196 89
all 20197
imp 20198 89
imp 20199 89
imp 20193 20200
imp 20201 89
imp 20187 20202
imp 440 20203
all 20204
all 20205
imp 20172 89
imp 20206 20207
imp 20208 89
imp 20209 89
imp 20172 20210
imp 20211 89
spec 20155 51 2161
+ 236 0
= 20214 20159
spec 20161 0 2161
= 20214 1
+ 51 51
= 1 20159
= 20159 1
= 1 20218
= 20218 1
+ 51 0
s 20223
= 20224 193
refl 20224
law 20226
subst 20225 20223 51 4290 20227
addS 51 0
law 20229
subst 20222 20224 236 20228 20230
refl 20218
law 20232
subst 20221 20218 236 20231 20233
= 20159 193
refl 20159
law 20236
subst 20235 17370 51 17385 20237
subst 20220 236 20218 20234 20238
subst 20219 20159 20218 20239 20237
+ 20218 0
add0 20218
law 20242
= 20214 17838
refl 20214
law 20245
subst 20244 236 20218 20234 20246
subst 20217 20241 20218 20243 20247
subst 20217 20218 20159 20240 20248
mp 20215 20216 20249
intro 20250
mp 20163 2161 20251
* 0 20159
+ 20253 51
= 51 20254
spec 20167 0 2161
= 1 20254
= 20254 1
+ 0 51
spec 3 51 2161
= 20254 17833
= 20253 1
* 0 20218
spec 49 20218 2161
= 20253 48
refl 20253
law 20266
subst 20265 20159 20218 20239 20267
subst 20262 20263 0 20264 20268
refl 20254
law 20270
subst 20261 20253 0 20269 20271
subst 20258 20259 51 20260 20272
subst 20257 20254 51 20273 20271
mp 20255 20256 20274
intro 20275
mp 20169 20252 20276
intro 20277
mp 20172 2161 20278
mp 20206 2161 13387
mp 20172 20280 20278
intro 20281
mp 20209 20279 20282
intro 20283
mp 20212 20213 20284
intro 20285
mp 20157 20158 20286
intro 20287
mp 455 20123 20288
intro 20289
intro 2201
mp 232 2161 20291
spec 10856 1 10857
spec 16868 5 20293
mp 186 20294 2161
mp 204 20295 2161
mp 4455 13373 20296
intro 20297
dne 20298
intro 20299
mp 430 20292 20300
intro 20301
intro 20302
gen 20303
gen 20304
mp 436 20290 20305
intro 20306
imp 117 89
= 221 220
* 112 193
= 220 20310
imp 20311 3285
imp 1770 20312
= 20310 221
= 112 5
imp 20314 20315
imp 14828 20316
all 20317
spec 226 5 2161
spec 20318 17 20319
spec 20313 1 20320
imp 19729 587
spec 206 17 2161
spec 20322 5 20323
mp 20308 20324 2161
mp 598 20321 20325
* 112 6
= 1 20327
refl 220
law 20329
subst 20328 220 221 2161 20330
mp 20309 20326 20331
subst 4006 5 17 20332 4268
mp 37 2161 20333
intro 20334
= 20310 220
imp 20336 3283
imp 132 20337
* 127 193
= 20339 221
= 127 5
imp 20340 20341
imp 13130 20342
all 20343
spec 226 17 2161
spec 20344 5 20345
spec 20338 1 20346
mp 117 20347 2161
mp 222 20348 2161
mp 37 2161 20349
intro 20350
mp 20308 20335 20351
intro 20352
dne 20353
intro 20354
gen 20355
gen 20356
gen 20357
mp 230 20307 20358
intro 20359
= 19030 0
= 127 128
= 1 4579
refl 4498
law 20364
subst 20363 4498 112 16266 20365
subst 20362 0 1 2237 20366
subst 4912 113 17 2161 20367
intro 20368
= 19600 0
= 8902 0
imp 20371 191
spec 218 64 2161
spec 20372 1 20373
+ 4921 5
= 20375 1
= 1 19738
mulS 1 5
law 20378
refl 19030
law 20380
subst 20377 19030 19600 20379 20381
subst 20376 19030 0 2161 20382
mp 20370 20374 20383
mp 191 20369 20384
intro 20385
+ 20327 19030
+ 20327 0
= 20387 20388
+ 1 19738
= 20390 17838
= 19738 0
imp 20391 20392
+ 1 19743
= 20394 13
= 19743 5
imp 20395 20396
all 20397
spec 46 19030 2161
spec 20398 0 20399
spec 20393 20327 20400
* 127 168
+ 20402 19738
= 20403 1
* 113 6
* 7637 168
= 20406 1
* 17 6
* 112 168
= 20409 1
+ 20402 0
= 1 20411
add0 20327
law 20413
refl 20388
law 20415
subst 20412 20388 20327 20414 20416
= 1 20402
refl 20327
law 20419
subst 20418 20327 20408 2161 20420
subst 20410 20327 20388 20417 20421
* 1 168
= 20406 20423
refl 20405
law 20425
subst 20424 113 17 2161 20426
subst 20407 20408 20388 20422 20427
+ 8136 112
+ 64 20429
+ 1 20430
= 1 20406
* 13140 7200
+ 5 127
* 20434 17789
= 20435 1
+ 1 64
+ 20437 20429
+ 18064 1
+ 5 8902
= 20439 20440
spec 22 64 15291
spec 20441 20429 20442
* 1 7200
* 112 7200
+ 20444 20445
* 5 17789
* 127 17789
+ 20447 20448
= 20449 1
+ 20437 20445
+ 18064 20448
= 20452 20439
= 20448 1
+ 112 8136
spec 15717 8136 15718
+ 16115 148
* 127 51
+ 20458 146
= 20459 1
+ 112 148
+ 127 146
= 20462 128
refl 20461
law 20464
subst 20463 148 8136 16636 20465
= 20459 18374
spec 53 112 2161
refl 20457
law 20469
subst 20467 16115 112 20468 20470
subst 20460 20461 20455 20466 20471
* 127 456
+ 20458 8649
= 20473 20474
spec 18142 51 18143
spec 20475 5 20476
subst 20454 20457 20455 20472 20477
subst 20454 20455 20429 20456 20478
refl 20451
law 20480
subst 20453 20445 20429 20479 20481
+ 1 20448
= 20449 20483
= 20447 1
+ 52 64
+ 4752 4921
+ 1 4921
= 20487 20488
refl 20486
law 20490
subst 20489 52 1 4755 20491
spec 15404 5 15405
subst 20485 20486 20437 20492 20493
refl 20446
law 20495
subst 20484 20444 20437 20494 20496
subst 20450 20451 20438 20482 20497
* 20434 1
+ 59 8649
= 20499 20500
spec 79 112 15415
spec 20501 7200 20502
subst 20436 20446 20438 20498 20503
subst 20436 20438 20431 20443 20504
* 13140 6
* 20434 168
= 20507 20499
refl 20506
law 20509
subst 20508 6 7200 17822 20510
spec 15717 1 15718
subst 20424 113 13140 20512 20426
subst 20407 20506 20433 20511 20513
subst 20407 20433 20431 20505 20514
subst 20432 20405 20431 20515 20426
+ 20429 20437
+ 8182 127
+ 20518 18064
= 20519 1
+ 64 112
+ 1 20521
+ 8136 20522
+ 4921 127
+ 5 20524
+ 8182 20525
= 20526 1
+ 8136 20521
+ 1 20528
+ 8182 20524
+ 5 20530
= 20531 8
+ 8182 8902
+ 4921 17248
= 20533 20534
spec 18266 64 18267
spec 20535 112 20536
refl 20529
law 20538
subst 20532 20528 20430 20537 20539
spec 18266 1 18267
spec 17250 20521 20541
subst 20527 20529 20431 20540 20542
+ 112 20437
+ 8136 20544
+ 127 18064
+ 8182 20546
= 20547 17248
= 20546 1
+ 112 64
+ 1 20550
+ 127 4921
+ 5 20552
= 20553 8
spec 15717 64 15718
refl 20551
law 20556
subst 20554 20550 20521 20555 20557
spec 15738 64 15739
subst 20549 20551 20522 20558 20559
refl 20545
law 20561
subst 20548 20544 20522 20560 20562
+ 20518 1
+ 8182 128
= 20564 20565
+ 8138 5
+ 20567 1
= 20568 18262
all 20569
spec 23 8136 2161
spec 20570 112 20571
spec 20566 20437 20572
subst 20520 20545 20523 20563 20573
subst 20520 20523 20431 20543 20574
+ 20429 19030
+ 20518 19738
= 20577 20564
= 19738 1
= 19738 59
subst 20580 6 7200 17822 20381
subst 20579 20444 20437 20494 20581
refl 20576
law 20583
subst 20578 19030 20437 20582 20584
= 20403 20390
= 20402 1
= 20402 8649
subst 20588 6 7200 17822 20420
subst 20587 20445 20429 20479 20589
refl 20387
law 20591
subst 20586 20327 20429 20590 20592
subst 20404 20576 20517 20585 20593
subst 20404 20517 20431 20575 20594
subst 20404 20431 20405 20516 20595
subst 20404 20405 20388 20428 20596
mp 20389 20401 20597
mp 20361 20386 20598
mp 3283 2161 20599
intro 20600
gen 20601
mp 116 2161 20602
intro 20603
dne 20604
intro 20605
intro 20606
gen 20607
gen 20608
gen 20609
mp 227 20360 20610
intro 20611
+ 5 193
= 20613 0
= 193 0
imp 20614 20615
imp 217 20616
all 20617
= 17838 0
imp 20619 231
ind 217
mp 20620 20621 20291
= 9 0
nz 8
law 20624
s 18
= 20626 1
+ 17 6
= 1 20628
addS 5 1
law 20630
refl 20613
law 20632
subst 20629 20613 9 20631 20633
subst 20627 20613 0 2161 20634
mp 20623 20625 20635
intro 20636
dne 20637
intro 20638
intro 20639
gen 20640
mp 20618 20622 20641
gen 20642
mp 219 20612 20643
intro 20644
spec 12297 1 12298
mp 108 20646 2161
mp 187 20647 2161
mp 186 20294 20648
mp 204 20649 2161
mp 4455 13373 20650
intro 20651
dne 20652
intro 20653
intro 20654
gen 20655
gen 20656
mp 215 20645 20657
intro 20658
spec 1763 1 2161
= 3390 1
= 1 133
refl 135
law 20663
subst 20662 135 17 2161 20664
subst 3311 17 135 20665 3313
= 3390 128
+ 51 13140
+ 112 193
+ 127 6
= 1 20670
= 20670 1
+ 112 456
+ 127 7200
= 20674 1
+ 51 113
+ 51 7637
= 20677 456
refl 20676
law 20679
subst 20678 113 13140 20512 20680
+ 127 456
+ 51 128
= 20682 20683
spec 15729 51 15730
spec 20684 1 20685
subst 20675 20676 20668 20681 20686
= 20670 128
refl 20669
law 20689
subst 20688 193 456 17852 20690
subst 20672 20673 20668 20687 20691
subst 20671 20669 20668 20692 20690
+ 16070 1
+ 15477 5
= 20695 1
+ 15477 1
= 20697 20683
spec 7204 112 7205
spec 20698 1 20699
subst 20696 20676 20668 20681 20700
= 3390 13
refl 374
law 20703
subst 20702 373 16070 16276 20704
subst 20661 20694 20668 20701 20705
subst 20661 20668 20669 20693 20706
subst 20667 193 5 18584 20707
subst 20661 135 17 20666 20708
mp 1728 20660 20709
intro 20710
mp 1765 2161 20711
intro 20712
gen 20713
mp 196 2250 20714
intro 20715
dne 20716
mp 1731 2161 20717
intro 20718
= 112 113
= 1 4498
refl 4490
law 20722
subst 20721 4490 17 18212 20723
subst 20720 0 1 2237 20724
subst 3287 25 5 2161 20725
mp 37 2161 20726
intro 20727
dne 20728
mp 1731 2161 20729
intro 20730
mp 192 20719 20731
intro 20732
dne 20733
mp 1731 2161 20734
intro 20735
gen 20736
mp 107 2161 20737
intro 20738
dne 20739
intro 20740
intro 20741
gen 20742
gen 20743
mp 211 20659 20744
intro 20745
imp 1314 3179
all 20747
imp 206 20748
all 20749
imp 97 89
imp 20751 2165
all 20752
ind 206
mp 97 2161 2198
intro 20755
dne 20756
intro 20757
gen 20758
mp 20753 20754 20759
spec 175 1 2161
spec 174 17 20761
spec 20322 1 2161
= 336 6
imp 20764 89
all 20765
imp 20766 89
imp 853 20767
spec 175 17 2161
spec 20768 1 20769
mp 121 20770 2161
subst 3292 193 5 18584 20771
mp 1731 2161 20772
intro 20773
mp 512 20763 20774
mp 504 20762 20775
subst 19725 193 5 18584 20776
mp 2052 2161 20777
intro 20778
gen 20779
mp 196 2250 20780
intro 20781
dne 20782
mp 3179 2161 20783
intro 20784
spec 97 6 2161
subst 3245 0 1 2237 20786
mp 3179 2161 20787
intro 20788
mp 192 20785 20789
intro 20790
dne 20791
intro 20792
gen 20793
intro 20794
gen 20795
mp 20750 20760 20796
mp 207 20746 20797
intro 20798
imp 20615 89
= 6 193
imp 20801 89
all 20802
imp 20803 89
imp 20800 20804
imp 198 20805
all 20806
imp 231 89
= 0 193
imp 20809 89
all 20810
imp 20811 89
imp 20808 20812
ind 198
mp 231 2161 2201
intro 20815
dne 20816
intro 20817
mp 20813 20814 20818
= 193 193
spec 20802 1 2161
refl 193
law 20822
mp 20820 20821 20823
intro 20824
intro 20825
intro 20826
gen 20827
mp 20807 20819 20828
mp 199 20799 20829
intro 20830
spec 110 1 2161
spec 109 5 20832
subst 4006 5 1 2161 4268
mp 2234 20833 20834
mp 204 20295 20835
mp 4455 13373 20836
intro 20837
intro 20838
gen 20839
gen 20840
mp 190 20831 20841
intro 20842
nz 1
law 20844
= 20613 4488
+ 1 6
= 20847 17838
= 6 0
imp 20848 20849
+ 1 168
= 20851 13
= 168 5
imp 20852 20853
all 20854
spec 46 193 2161
spec 20855 0 20856
spec 20850 5 20857
= 20628 1
= 1 4490
refl 4488
law 20861
subst 20860 4488 5 4747 20862
subst 17788 5 4488 20863 2161
+ 17 7200
= 20865 1
+ 17 456
= 20867 17798
spec 15572 51 15573
spec 20868 1 20869
subst 20866 7202 17785 17796 20870
= 20628 25
subst 20872 193 456 17852 20633
subst 20859 16730 17785 20871 20873
subst 20859 17785 7 17827 20874
subst 20859 7 4488 20864 20875
mp 20846 20858 20876
mp 20615 20845 20877
mp 89 2161 20878
intro 20879
gen 20880
mp 179 2161 20881
intro 20882
dne 20883
intro 20884
gen 20885
mp 182 20843 20886
intro 20887
spec 20007 1 2161
+ 373 5
= 20890 193
= 1 135
refl 25
law 20893
subst 20892 25 5 2161 20894
subst 4006 5 25 20895 4268
= 20890 1
+ 51 42
s 25
s 135
= 1 20900
= 20900 1
+ 42 51
+ 5 112
+ 20904 51
= 20905 1
+ 1 17789
spec 16731 17 16733
+ 1 17807
+ 5 16259
= 20910 8
refl 20909
law 20912
subst 20911 17807 17789 18207 20913
+ 20904 1
= 20915 15570
spec 22 17 15291
spec 20916 51 20917
subst 20906 20909 20907 20914 20918
subst 20906 20907 20898 20908 20919
s 42
= 1 20905
+ 42 0
s 20923
+ 20904 0
s 20925
= 20926 193
add0 42
law 20928
refl 20924
law 20930
subst 20927 20923 42 20929 20931
addS 42 0
law 20933
subst 20906 20924 20921 20932 20934
refl 20903
law 20936
subst 20922 20903 20921 20935 20937
= 20900 193
spec 13141 1 13142
refl 20899
law 20941
subst 20939 25 42 20940 20942
subst 20902 20921 20903 20938 20943
subst 20902 20903 20898 20920 20944
subst 20901 20899 20898 20945 20942
+ 16070 5
= 20947 1
+ 51 135
= 20949 456
refl 17798
law 20951
subst 20950 25 42 20940 20952
= 20694 20676
spec 7204 17 7205
spec 20954 1 20955
subst 20948 17798 20898 20953 20956
= 20890 13
refl 169
law 20959
subst 20958 168 17789 18222 20960
subst 20897 17797 20898 20957 20961
subst 20897 20898 20899 20946 20962
subst 20891 25 5 20896 20963
mp 170 20889 20964
intro 20965
mp 20009 2161 20966
intro 20967
gen 20968
mp 107 2161 20969
intro 20970
dne 20971
intro 20972
gen 20973
gen 20974
mp 176 20888 20975
intro 20976
spec 130 1 2161
+ 113 5
= 20979 18
= 7638 113
= 7637 112
imp 20981 20982
= 12836 8
= 12835 5
imp 20984 20985
all 20986
spec 40 113 2161
spec 20987 17 20988
spec 20983 5 20989
+ 7637 17
= 20991 1
+ 1 20904
+ 133 5
= 1 20994
= 20994 1
+ 17 127
+ 20997 5
= 20998 1
+ 5 13140
spec 32 112 15588
+ 17 7637
= 21002 25
refl 15570
law 21004
subst 21003 113 13140 20512 21005
+ 20997 1
+ 17 128
= 21007 21008
spec 15250 112 15251
spec 21009 1 21010
subst 20999 15570 21000 21006 21011
subst 20999 21000 20993 21001 21012
= 20994 13
spec 15717 5 15718
refl 159
law 21016
subst 21014 135 20904 21015 21017
subst 20996 20915 20993 21013 21018
subst 20995 159 20993 21019 21017
+ 13140 5
+ 20434 17
= 21022 1
+ 1 135
+ 5 133
= 21025 8
refl 21024
law 21027
subst 21026 135 20904 21015 21028
+ 20434 1
= 21030 15737
spec 22 112 15291
spec 21031 5 21032
subst 21023 21024 20993 21029 21033
= 20991 42
refl 20979
law 21036
subst 21035 113 13140 20512 21037
subst 20992 21021 20993 21034 21038
subst 20992 20993 159 21020 21039
subst 20992 159 18 2161 21040
mp 20980 20990 21041
mp 114 20978 21042
intro 21043
mp 132 2161 21044
intro 21045
gen 21046
mp 162 2161 21047
intro 21048
dne 21049
intro 21050
gen 21051
gen 21052
gen 21053
mp 167 20977 21054
intro 21055
+ 8638 1
= 21057 146
imp 21058 89
all 21059
imp 21060 89
+ 8640 1
= 21062 8638
imp 21063 89
all 21064
imp 21065 89
+ 8136 8649
+ 8638 21067
= 21068 146
spec 21064 21067 2161
+ 8182 64
+ 8640 21071
= 21072 4955
= 1 15148
refl 698
law 21075
subst 21074 698 127 2161 21076
subst 10174 127 698 21077 10313
* 15148 5
+ 8182 21079
+ 8640 21080
* 15148 1
= 21081 21082
= 1 7637
refl 113
law 21085
subst 21084 113 17 2161 21086
subst 3311 17 113 21087 3313
= 21081 1
+ 8136 8138
+ 8678 21090
+ 64 21091
* 698 113
* 15148 7637
= 1 21094
= 21094 1
+ 5 234
* 21097 13140
+ 17 375
* 21099 20434
= 21100 1
+ 64 8136
+ 8678 8138
+ 21102 21103
+ 4921 8182
+ 6004 8155
+ 21105 21106
= 21107 1
+ 8136 21103
+ 64 21109
+ 8182 21106
+ 4921 21111
= 21112 8902
+ 8182 15222
+ 6004 17248
= 21114 21115
spec 18266 8678 18267
spec 21116 8138 21117
refl 21110
law 21119
subst 21113 21109 21091 21118 21120
+ 21105 1
= 21122 20534
spec 9815 8136 9816
spec 21123 21103 21124
subst 21108 21110 21092 21121 21125
* 5 13140
* 234 13140
+ 21127 21128
* 17 20434
* 375 20434
+ 21130 21131
= 21132 1
+ 21102 21128
+ 21105 21131
= 21135 21122
= 21131 1
+ 8686 8638
+ 6012 8640
= 21139 1
+ 8678 8638
+ 6004 8640
= 21142 15222
refl 21141
law 21144
subst 21143 8638 8138 8643 21145
+ 1 8640
= 21139 21147
refl 21138
law 21149
subst 21148 8686 8678 8691 21150
subst 21140 21141 21103 21146 21151
* 375 8
+ 6012 4904
= 21153 21154
spec 8766 1 8767
spec 21155 112 21156
subst 21137 21138 21103 21152 21157
refl 21134
law 21159
subst 21136 21128 21103 21158 21160
+ 1 21131
= 21132 21162
= 21130 1
+ 59 8136
+ 69 8182
= 21166 18086
refl 21165
law 21168
subst 21167 59 64 8916 21169
spec 72 112 9336
subst 21164 21165 21102 21170 21171
refl 21129
law 21173
subst 21163 21127 21102 21172 21174
subst 21133 21134 21104 21161 21175
* 21099 1
+ 70 4904
= 21177 21178
spec 8950 234 8951
spec 21179 13140 21180
subst 21101 21129 21104 21176 21181
subst 21101 21104 21092 21126 21182
* 21097 113
* 21099 7637
= 21185 21177
refl 21184
law 21187
subst 21186 113 13140 20512 21188
* 1 7637
= 21094 21190
spec 7305 5 7306
refl 21093
law 21193
subst 21191 698 21097 21192 21194
subst 21096 21184 21098 21189 21195
subst 21096 21098 21092 21183 21196
subst 21095 21093 21092 21197 21194
+ 8678 8136
+ 64 21199
+ 8138 21200
+ 6004 8182
+ 4921 21202
+ 8155 21203
= 21204 1
+ 8138 21199
+ 64 21206
+ 8155 21202
+ 4921 21208
= 21209 8902
= 21208 1
+ 8138 8136
+ 8678 21212
+ 8155 8182
+ 6004 21214
= 21215 15222
+ 8155 1
+ 1 8155
= 21217 21218
spec 15 8138 2161
spec 21219 8136 21220
refl 21213
law 21222
subst 21216 21212 21090 21221 21223
+ 8155 15222
+ 6004 21217
= 21225 21226
+ 8176 8
+ 8176 1
+ 5 21229
= 21228 21230
all 21231
spec 34 8138 2161
spec 21232 8678 21233
spec 21227 8136 21234
subst 21211 21213 21091 21224 21235
refl 21207
law 21237
subst 21210 21206 21091 21236 21238
+ 8155 8902
+ 4921 21217
= 21240 21241
spec 21232 64 21233
spec 21242 21199 21243
subst 21205 21207 21092 21239 21244
* 698 1
+ 8136 21246
+ 8138 21247
+ 8155 21080
= 21249 21217
= 21080 1
+ 64 8678
+ 8136 21252
+ 4921 6004
+ 8182 21254
= 21255 1
+ 8136 8678
+ 64 21257
+ 8182 6004
+ 4921 21259
= 21260 8902
spec 18087 8678 18088
refl 21258
law 21263
subst 21261 21257 21199 21262 21264
spec 20535 8678 20536
subst 21256 21258 21200 21265 21266
= 21080 17248
= 21079 1
* 21097 1
* 21099 5
= 21271 1
+ 59 8686
+ 69 6012
= 21274 1
+ 64 8686
+ 4921 6012
= 21277 8902
refl 21276
law 21279
subst 21278 8686 8678 8691 21280
= 21274 9350
refl 21273
law 21283
subst 21282 59 64 8916 21284
subst 21275 21276 21252 21281 21285
spec 21179 1 21180
subst 21272 21273 21252 21286 21287
= 21079 64
refl 21246
law 21290
subst 21289 698 21097 21192 21291
subst 21269 21270 21252 21288 21292
refl 21247
law 21294
subst 21268 21246 21252 21293 21295
subst 21251 21253 21200 21267 21296
refl 21248
law 21298
subst 21250 21247 21200 21297 21299
+ 1 21080
= 21081 21301
+ 8638 21247
refl 21303
law 21304
subst 21302 8638 8138 8643 21305
subst 21089 21248 21201 21300 21306
subst 21089 21201 21092 21245 21307
subst 21089 21092 21093 21198 21308
subst 21083 113 17 21088 21309
subst 21073 698 127 21078 21310
mp 21069 21070 21311
intro 21312
mp 21066 2161 21313
intro 21314
gen 21315
mp 116 2161 21316
intro 21317
dne 21318
mp 21061 2161 21319
intro 21320
gen 21321
mp 131 2161 21322
intro 21323
dne 21324
intro 21325
intro 21326
gen 21327
gen 21328
gen 21329
gen 21330
mp 158 21056 21331
intro 21332
+ 1033 1
= 21334 133
imp 21335 89
all 21336
imp 21337 89
+ 2769 1
= 21339 1033
imp 21340 89
all 21341
imp 21342 89
+ 1033 8
= 21344 133
spec 21341 8 2161
+ 2769 18
= 21347 13140
+ 15148 1
= 21347 21349
= 21347 1
+ 112 234
+ 5 21352
+ 1 21353
+ 698 113
+ 15148 7637
= 1 21356
= 21356 1
+ 21097 13140
+ 21099 20434
= 21360 1
+ 1 21352
+ 5 21362
spec 32 21352 15588
+ 234 13140
+ 5 21365
+ 375 20434
+ 17 21367
= 21368 25
= 21367 1
+ 1 1033
+ 5 2769
= 21372 8
spec 7305 112 7306
refl 21371
law 21375
subst 21373 1033 21352 21374 21376
+ 375 8
+ 5 1104
= 21378 21379
spec 7166 1 7167
spec 21380 112 21381
subst 21370 21371 21362 21377 21382
refl 21366
law 21384
subst 21369 21365 21362 21383 21385
+ 21099 1
+ 17 1104
= 21387 21388
spec 15250 234 15251
spec 21389 13140 21390
subst 21361 21366 21363 21386 21391
subst 21361 21363 21354 21364 21392
+ 21097 113
+ 21099 7637
= 21395 21387
refl 21394
law 21397
subst 21396 113 13140 20512 21398
+ 1 7637
= 21356 21400
refl 21355
law 21402
subst 21401 698 21097 21192 21403
subst 21358 21394 21359 21399 21404
subst 21358 21359 21354 21393 21405
subst 21357 21355 21354 21406 21403
+ 21352 13
+ 127 375
+ 21409 15300
= 21410 1
+ 1 21097
+ 112 21412
+ 5 21099
+ 127 21414
= 21415 1
+ 112 21097
+ 1 21417
+ 127 21099
+ 5 21419
= 21420 8
+ 127 25
= 21422 21008
spec 15729 5 15730
spec 21423 234 21424
refl 21418
law 21426
subst 21421 21417 21353 21425 21427
spec 15738 21097 15739
subst 21416 21418 21354 21428 21429
+ 234 13
+ 112 21431
+ 375 15300
+ 127 21433
= 21434 128
= 21433 1
+ 1 698
+ 5 15148
= 21438 8
refl 21437
law 21440
subst 21439 698 21097 21192 21441
spec 21380 5 21381
subst 21436 21437 21412 21442 21443
refl 21432
law 21445
subst 21435 21431 21412 21444 21446
+ 21409 1
+ 127 1104
= 21448 21449
+ 698 1
= 21451 15726
all 21452
spec 23 112 2161
spec 21453 234 21454
spec 21450 13 21455
subst 21411 21432 21413 21447 21456
subst 21411 21413 21354 21430 21457
+ 21352 8
+ 21409 18
= 21460 21448
refl 21459
law 21462
subst 21461 8 13 15530 21463
+ 1 18
= 21347 21465
refl 21344
law 21467
subst 21466 1033 21352 21374 21468
subst 21351 21459 21408 21464 21469
subst 21351 21408 21354 21458 21470
subst 21351 21354 21355 21407 21471
subst 21350 113 17 21088 21472
subst 21348 698 127 21078 21473
mp 21345 21346 21474
intro 21475
mp 21343 2161 21476
intro 21477
gen 21478
mp 116 2161 21479
intro 21480
dne 21481
mp 21338 2161 21482
intro 21483
gen 21484
mp 131 2161 21485
intro 21486
dne 21487
intro 21488
intro 21489
gen 21490
gen 21491
gen 21492
gen 21493
mp 145 21333 21494
intro 21495
= 7639 17
spec 19922 8 2161
+ 234 18
= 21499 1
= 21499 13
= 1 12835
subst 21502 7637 112 2161 12964
subst 2652 112 7637 21503 2654
+ 1 20434
+ 12835 5
= 1 21506
= 21506 1
+ 13137 5
= 21509 1
+ 5 10289
spec 32 127 15588
+ 17 698
= 21513 25
spec 9795 1 9796
refl 15737
law 21516
subst 21514 128 10289 21515 21517
+ 13137 1
+ 17 2490
= 21519 21520
spec 15250 127 15251
spec 21521 1 21522
subst 21510 15737 21511 21518 21523
subst 21510 21511 21505 21512 21524
= 21506 13
spec 9795 5 9796
refl 7638
law 21528
subst 21526 7637 20434 21527 21529
subst 21508 21030 21505 21525 21530
subst 21507 7638 21505 21531 21529
+ 127 13
+ 234 15300
= 21534 1
+ 5 12835
= 21536 8
refl 21400
law 21538
subst 21537 7637 20434 21527 21539
all 21380
spec 34 127 2161
spec 21541 1 21542
spec 15728 5 21543
subst 21535 21400 21505 21540 21544
= 21499 2490
refl 7639
law 21547
subst 21546 8 13 15530 21548
subst 21500 21533 21505 21545 21549
subst 21500 21505 7638 21532 21550
subst 21501 7637 112 21504 21551
subst 21500 113 17 21088 21552
mp 21497 21498 21553
intro 21554
mp 19924 2161 21555
intro 21556
gen 21557
mp 116 2161 21558
intro 21559
dne 21560
mp 14828 2161 21561
intro 21562
gen 21563
mp 116 2161 21564
intro 21565
dne 21566
intro 21567
intro 21568
gen 21569
gen 21570
gen 21571
mp 126 21496 21572
intro 21573
= 4488 1
spec 106 0 2161
= 4490 1
subst 21577 5 1 2161 4747
mp 21575 21576 21578
intro 21579
intro 21580
gen 21581
gen 21582
mp 111 21574 21583
intro 21584
= 17833 193
spec 100 51 2161
= 1 6
subst 21588 193 456 17852 20823
subst 17837 456 193 21589 17835
mp 21586 21587 21590
intro 21591
gen 21592
mp 103 21585 21593
intro 21594
spec 95 1 2161
spec 3 1 2161
mp 3 21596 21597
intro 21598
gen 21599
mp 98 21595 21600
intro 21601
= 17838 1
spec 90 0 2161
mp 21603 21604 17842
intro 21605
gen 21606
mp 93 21602 21607
intro 21608
* 69 193
* 17 221
= 21610 21611
imp 84 21612
all 21613
* 1 0
* 5 21615
= 404 21616
ind 84
* 69 0
= 21619 1
* 5 0
* 17 0
= 21622 70
= 1 21621
mul0 1
law 21625
refl 21615
law 21627
subst 21624 21615 0 21626 21628
refl 21621
law 21630
subst 21623 0 21615 21629 21631
= 1 21622
mul0 5
law 21634
subst 21633 21621 0 21635 21631
subst 2192 21621 21616 21632 21636
mul0 59
law 21638
subst 21620 0 21616 21637 21639
mp 21617 21618 21640
* 572 6
= 21642 1
+ 82 69
* 572 5
+ 21645 572
= 21646 1
+ 83 69
+ 18507 572
= 21649 1
+ 59 5
* 17 21651
+ 69 17
* 112 21653
= 21654 478
= 1 20408
mulS 5 1
law 21657
refl 221
law 21659
subst 21656 221 21651 21658 21660
refl 21652
law 21662
subst 21655 21651 221 21661 21663
= 1 21654
+ 69 1
* 112 21666
+ 18507 478
= 21667 21668
spec 16129 59 16130
spec 21669 5 21670
subst 21665 21652 21648 21671 21663
subst 21650 21652 21611 21664 21672
= 21646 17594
refl 21644
law 21675
subst 21674 82 83 2161 21676
subst 21647 21648 21611 21673 21677
mulS 69 1
law 21679
subst 21643 21644 21611 21678 21680
intro 21681
gen 21682
mp 21614 21641 21683
gen 21684
gen 21685
mp 87 21609 21686
intro 21687
* 6251 5
= 21689 1
* 1 18
* 5 6251
= 21692 1
+ 8913 64
+ 8136 4921
= 21695 1
+ 70 64
+ 148 4921
+ 148 1
= 21698 21699
spec 66 1 2161
spec 65 5 21701
refl 21697
law 21703
subst 21700 64 59 21702 21704
= 21695 20488
spec 65 17 21701
refl 21694
law 21708
subst 21706 8913 70 21707 21709
subst 21696 21697 77 21705 21710
* 5 113
+ 8136 59
= 21712 21713
spec 73 17 15390
spec 21714 5 21715
subst 21693 21694 77 21711 21716
* 6251 1
* 1 6251
= 21718 21719
spec 66 18 2161
spec 21720 1 21721
subst 21690 21691 77 21717 21722
gen 21723
gen 21724
gen 21725
mp 81 21688 21726
intro 21727
* 17 20613
+ 69 220
= 21729 21730
imp 72 21731
all 21732
* 5 17838
+ 59 21621
= 21734 21735
ind 72
* 17 4488
= 21738 1
= 69 1
+ 59 0
+ 69 0
= 21742 21666
refl 21741
law 21744
subst 21743 0 21621 21636 21745
= 1 21742
add0 59
law 21748
subst 21747 21741 59 21749 21745
subst 21740 21741 21735 21746 21750
= 21738 70
refl 21734
law 21753
subst 21752 17838 1 17842 21754
subst 21739 59 21735 21751 21755
mp 21736 21737 21756
* 112 20628
= 21758 1
* 17 9
* 112 20626
= 21761 1
+ 68 17
* 112 18
+ 21764 112
= 21765 1
+ 71 17
+ 572 148
+ 21768 112
= 21769 1
+ 70 17
+ 69 21771
+ 148 112
+ 572 21773
+ 572 1
= 21774 21775
mulS 17 1
law 21777
subst 20328 220 21771 21778 20330
refl 21772
law 21780
subst 21776 21771 220 21779 21781
+ 21768 1
+ 572 21699
= 21783 21784
+ 9989 5
+ 21786 1
+ 9989 8
= 21787 21788
all 21789
spec 23 69 2161
spec 21790 70 21791
spec 21785 17 21792
subst 21770 21772 21730 21782 21793
= 21765 13140
refl 21763
law 21796
subst 21795 68 71 2161 21797
subst 21766 21767 21730 21794 21798
mulS 17 8
law 21800
subst 21762 21763 21730 21799 21801
= 21758 478
refl 21729
law 21804
subst 21803 20613 9 20631 21805
subst 21759 21760 21730 21802 21806
intro 21807
gen 21808
mp 21733 21757 21809
gen 21810
gen 21811
mp 75 21728 21812
intro 21813
= 221 19366
imp 65 21815
all 21816
= 21615 48
ind 65
= 21621 1
* 0 5
= 1 21821
spec 49 1 2161
refl 48
law 21824
subst 21822 48 0 21823 21825
subst 21820 0 48 21826 21626
mp 21818 21819 21827
= 20408 1
= 21653 1
+ 64 5
= 1 12313
spec 62 1 2161
spec 61 5 21833
refl 19366
law 21835
subst 21832 19366 21831 21834 21836
= 21653 42
refl 21651
law 21839
subst 21838 59 64 2161 21840
subst 21830 21831 19366 21837 21841
subst 21829 21651 19366 21842 21658
intro 21843
gen 21844
mp 21817 21828 21845
gen 21846
mp 67 21814 21847
intro 21848
* 6 193
+ 221 193
= 21850 21851
imp 61 21852
all 21853
+ 21615 0
= 19489 21855
ind 61
= 19493 1
+ 21621 0
= 1 21859
add0 21615
law 21861
refl 21855
law 21863
subst 21860 21855 21615 21862 21864
subst 2192 21615 21855 21865 21629
subst 21858 0 21855 21866 19497
mp 21856 21857 21867
* 168 6
= 21869 1
+ 273 168
= 21871 1
+ 60 6
+ 69 5
+ 21874 168
= 21875 1
+ 60 5
s 21877
+ 21874 17
s 21879
= 21880 1
+ 21651 1
s 21882
+ 21653 5
s 21884
= 21885 1
+ 21651 193
+ 21653 6
= 21888 20847
refl 21887
law 21890
subst 21889 21651 221 21661 21891
= 1 21888
addS 21651 1
law 21894
subst 21893 21887 21883 21895 21891
subst 21886 21887 21851 21892 21896
= 21880 193
+ 21874 1
+ 21666 5
= 21899 21900
+ 668 1
+ 21775 5
= 21902 21903
all 21904
spec 29 59 2161
spec 21905 1 21906
spec 21901 5 21907
refl 21878
law 21909
subst 21898 21877 21882 21908 21910
subst 21881 21883 21851 21897 21911
addS 60 5
law 21913
subst 21876 21878 21851 21912 21914
= 21871 20851
subst 21916 58 60 2161 19613
subst 21872 21873 21851 21915 21917
mulS 6 1
law 21919
subst 21870 19611 21851 21918 21920
intro 21921
gen 21922
mp 21854 21868 21923
gen 21924
mp 63 21849 21925
intro 21926
* 51 193
= 21928 193
imp 56 21929
all 21930
* 51 0
= 21932 0
ind 56
mul0 51
law 21935
mp 21933 21934 21936
* 51 6
= 21938 1
+ 55 51
+ 238 51
= 21941 1
+ 55 0
s 21943
+ 238 0
s 21945
= 21946 1
s 55
= 239 193
refl 21948
law 21950
subst 21949 55 1 2161 21951
= 21946 193
add0 55
law 21954
refl 21944
law 21956
subst 21953 21943 55 21955 21957
subst 21947 21948 193 21952 21958
addS 55 0
law 21960
subst 21942 21944 193 21959 21961
mulS 51 1
law 21963
subst 21939 21940 193 21962 21964
intro 21965
gen 21966
mp 21931 21937 21967
mp 57 21927 21968
intro 21969
= 4752 1
+ 21615 1
+ 21621 5
= 21973 1
= 21973 13
refl 21972
law 21976
subst 21975 21615 0 21626 21977
subst 21974 2 1 21597 21978
mulS 1 0
law 21980
subst 21971 21972 1 21979 21981
gen 21982
mp 54 21970 21983
intro 21984
* 0 193
= 21986 0
imp 49 21987
all 21988
* 0 0
= 21990 0
ind 49
mul0 0
law 21993
mp 21991 21992 21994
* 0 6
= 21996 1
+ 48 0
+ 21821 0
= 21999 1
add0 48
law 22001
subst 22000 48 0 2161 22002
mulS 0 1
law 22004
subst 21997 21998 0 22003 22005
intro 22006
gen 22007
mp 21989 21995 22008
mp 50 21985 22009
intro 22010
= 113 25
imp 22012 3283
= 128 8
imp 22014 20341
all 22015
spec 40 17 2161
spec 22016 5 22017
spec 22013 1 22018
= 135 1
= 20904 1
spec 14 5 17834
subst 22021 13 8 22022 2161
subst 22020 42 8 22023 20940
mp 36 22019 22024
intro 22025
gen 22026
gen 22027
gen 22028
mp 47 22011 22029
intro 22030
+ 17 193
= 22032 20613
imp 22033 37
imp 38 22034
all 22035
= 4488 17838
imp 22037 104
ind 38
subst 21577 17838 1 17842 2161
subst 4116 4488 1 22040 20863
intro 22041
mp 22038 22039 22042
= 20899 9
inj 25 8
law 22045
+ 112 6
= 22047 1
subst 22048 20613 9 20631 2161
= 1 22047
addS 17 1
law 22051
refl 22032
law 22053
subst 22050 22032 20899 22052 22054
subst 20902 22032 9 22049 22055
mp 22044 22046 22056
mp 36 2161 22057
intro 22058
intro 22059
gen 22060
mp 22036 22043 22061
gen 22062
gen 22063
mp 41 22031 22064
intro 22065
+ 112 18
= 22067 1
+ 6251 5
= 22069 1
+ 15300 1
+ 17 112
+ 22072 1
= 22073 15989
spec 15250 17 15251
spec 22074 1 22075
= 22069 13
spec 13141 5 13142
refl 19
law 22079
subst 22077 18 15300 22078 22080
subst 22070 22071 31 22076 22081
= 1 22069
+ 6251 1
= 22084 15988
spec 7641 5 7642
spec 22085 1 22086
subst 22083 19 20 22087 22080
subst 22068 19 31 22082 22088
gen 22089
gen 22090
gen 22091
mp 35 22066 22092
intro 22093
+ 17 13
+ 135 17
= 1 22096
spec 7641 1 7642
spec 15249 5 22098
refl 26
law 22100
subst 22097 26 22095 22099 22101
= 22067 113
refl 20
law 22104
subst 22103 8 13 15530 22105
subst 22068 22095 26 22102 22106
subst 22070 20 26 22107 22087
gen 22108
gen 22109
gen 22110
mp 30 22094 22111
intro 22112
+ 18 193
+ 17 20613
= 22114 22115
imp 21 22116
all 22117
+ 8 0
+ 5 17838
= 22119 22120
ind 21
+ 18 0
= 22123 1
= 18 25
= 1 4488
refl 17838
law 22127
subst 22126 17838 1 17842 22128
subst 22125 1 17838 22129 4294
add0 8
law 22131
subst 22124 8 22120 22130 22132
mp 22121 22122 22133
+ 6251 6
= 22135 1
s 19
s 22069
= 22138 1
s 20
s 22067
= 22141 1
+ 17 9
+ 112 20626
= 22144 113
refl 22143
law 22146
subst 22145 9 20613 20634 22147
= 1 22144
addS 17 8
law 22150
subst 22149 22143 22140 22151 22147
subst 22142 22143 22115 22148 22152
= 22138 193
refl 22137
law 22155
subst 22154 19 20 2161 22156
subst 22139 22140 22115 22153 22157
addS 18 1
law 22159
subst 22136 22137 22115 22158 22160
intro 22161
gen 22162
mp 22118 22134 22163
gen 22164
gen 22165
mp 24 22113 22166
intro 22167
= 20613 17780
imp 14 22169
all 22170
= 17838 2
ind 14
= 1 11284
refl 2
law 22175
subst 22174 2 1 21597 22176
subst 21575 1 2 22177 17842
mp 22172 22173 22178
s 13
= 1 17783
spec 11 1 2161
spec 10 5 22182
subst 22181 17780 22180 22183 17854
= 20626 193
refl 9
law 22186
subst 22185 8 13 2161 22187
subst 20627 22180 17780 22184 22188
subst 20859 9 17780 22189 20631
intro 22190
gen 22191
mp 22171 22179 22192
gen 22193
mp 16 22168 22194
intro 22195
+ 6 193
s 20613
= 22197 22198
imp 10 22199
all 22200
+ 193 0
= 22202 17839
ind 10
+ 6 0
= 22205 1
subst 20801 1 17838 22129 20823
add0 193
law 22208
subst 22206 193 17839 22207 22209
mp 22203 22204 22210
+ 168 6
= 22212 1
s 7
s 17786
= 22215 1
s 9
s 20626
= 22218 193
refl 22217
law 22220
subst 22219 9 20613 20634 22221
= 22215 193
refl 22214
law 22224
subst 22223 7 9 2161 22225
subst 22216 22217 22198 22222 22226
addS 6 1
law 22228
subst 22213 22214 22198 22227 22229
intro 22230
gen 22231
mp 22201 22211 22232
gen 22233
mp 12 22196 22234
intro 22235
+ 0 193
= 22237 193
imp 3 22238
all 22239
+ 0 0
= 22241 0
ind 3
mp 22242 22243 4390
+ 0 6
= 22245 1
s 2
s 11284
= 22248 193
refl 22247
law 22250
subst 22249 2 1 2161 22251
addS 0 1
law 22253
subst 22246 22247 193 22252 22254
intro 22255
gen 22256
mp 22240 22244 22257
mp 4 22236 22258"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 5 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n1 + n3) = n0) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n1 + n3) = n0) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n2) = n4)))))))))))))) :=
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
