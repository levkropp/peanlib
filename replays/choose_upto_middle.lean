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
s 1
= 2 0
v n1
= 4 0
imp 3 5
v n0
+ 1 7
= 8 2
bot
imp 9 10
all 11
imp 12 10
s 4
+ 14 7
= 15 2
imp 16 10
all 17
imp 18 10
v n2
* 2 20
+ 21 7
v n4
= 22 23
imp 24 10
imp 19 25
imp 26 10
imp 27 10
all 28
imp 29 10
imp 13 30
imp 31 10
imp 6 32
imp 33 10
s 23
+ 35 7
v n3
= 36 37
imp 38 10
all 39
imp 40 10
= 7 0
imp 41 42
+ 37 7
= 44 23
imp 45 10
all 46
imp 47 10
v n6
+ 49 37
v n7
= 50 51
+ 2 7
* 1 4
s 54
= 53 55
imp 56 10
all 57
imp 58 10
* 7 55
+ 60 1
= 20 61
imp 62 10
all 63
imp 64 10
imp 65 10
imp 59 66
imp 67 10
s 20
+ 69 7
v n12
= 70 71
imp 72 10
all 73
imp 74 10
* 69 37
s 76
= 15 77
imp 78 10
all 79
imp 80 10
* 7 77
+ 82 4
= 23 83
imp 84 10
all 85
imp 86 10
imp 87 10
imp 81 88
imp 89 10
* 69 4
s 91
+ 92 7
s 69
* 94 37
s 95
= 93 96
imp 97 10
all 98
imp 99 10
* 7 96
+ 101 91
= 23 102
imp 103 10
all 104
imp 105 10
imp 106 10
imp 100 107
imp 108 10
imp 90 109
imp 75 110
all 111
all 112
v n5
s 114
+ 115 7
v n10
s 117
* 118 4
s 119
= 116 120
imp 121 10
all 122
imp 123 10
* 7 120
+ 125 114
= 20 126
imp 127 10
all 128
imp 129 10
imp 130 10
imp 124 131
imp 132 10
imp 133 10
imp 113 134
imp 135 10
imp 136 10
imp 68 137
imp 138 10
imp 139 10
all 140
imp 141 10
imp 142 10
all 143
imp 144 10
v n11
= 70 146
imp 147 10
all 148
imp 149 10
imp 150 110
all 151
all 152
v n9
s 154
* 155 4
s 156
= 36 157
imp 158 10
all 159
imp 160 10
* 7 157
+ 162 23
= 20 163
imp 164 10
all 165
imp 166 10
imp 167 10
imp 161 168
imp 169 10
imp 170 10
imp 153 171
imp 172 10
imp 173 10
imp 68 174
imp 175 10
imp 176 10
all 177
imp 178 10
imp 179 10
all 180
imp 181 10
v n8
= 70 183
imp 184 10
all 185
imp 186 10
imp 187 110
all 188
all 189
s 37
+ 191 7
s 49
* 193 4
s 194
= 192 195
imp 196 10
all 197
imp 198 10
* 7 195
+ 200 37
= 20 201
imp 202 10
all 203
imp 204 10
imp 205 10
imp 199 206
imp 207 10
imp 208 10
imp 190 209
imp 210 10
imp 211 10
imp 68 212
imp 213 10
imp 214 10
all 215
imp 216 10
imp 217 10
all 218
imp 219 10
* 4 7
* 221 23
= 222 20
imp 223 10
imp 220 224
imp 225 10
imp 226 10
imp 182 227
imp 228 10
imp 229 10
imp 145 230
imp 231 10
imp 232 10
imp 52 233
imp 234 10
imp 235 10
all 236
imp 237 10
imp 238 10
all 239
imp 240 10
imp 241 10
all 242
imp 243 10
imp 244 10
all 245
imp 246 10
imp 48 247
imp 248 10
imp 43 249
imp 250 10
+ 114 20
+ 252 7
= 253 23
imp 254 10
all 255
imp 256 10
+ 193 7
= 258 252
imp 259 10
all 260
imp 261 10
imp 262 42
= 253 49
imp 264 10
all 265
imp 266 10
+ 183 114
+ 268 37
= 269 154
v n14
= 70 271
imp 272 10
all 273
imp 274 10
imp 275 110
all 276
all 277
s 71
* 279 4
s 280
= 116 281
imp 282 10
all 283
imp 284 10
* 7 281
+ 286 114
= 20 287
imp 288 10
all 289
imp 290 10
imp 291 10
imp 285 292
imp 293 10
imp 294 10
imp 278 295
imp 296 10
imp 297 10
imp 68 298
imp 299 10
imp 300 10
all 301
imp 302 10
imp 303 10
all 304
imp 305 10
v n13
+ 307 117
= 70 308
imp 309 10
all 310
imp 311 10
imp 312 110
all 313
all 314
+ 146 183
s 316
* 317 4
s 318
= 36 319
imp 320 10
all 321
imp 322 10
* 7 319
+ 324 23
= 20 325
imp 326 10
all 327
imp 328 10
imp 329 10
imp 323 330
imp 331 10
imp 332 10
imp 315 333
imp 334 10
imp 335 10
imp 68 336
imp 337 10
imp 338 10
all 339
imp 340 10
imp 341 10
all 342
imp 343 10
imp 344 227
imp 345 10
imp 346 10
imp 306 347
imp 348 10
imp 349 10
imp 270 350
imp 351 10
imp 352 10
all 353
imp 354 10
imp 355 10
all 356
imp 357 10
imp 358 10
all 359
imp 360 10
imp 361 10
all 362
imp 363 10
imp 267 364
imp 365 10
imp 263 366
imp 367 10
= 44 4
imp 369 10
all 370
imp 371 10
imp 368 372
imp 257 373
all 374
all 375
imp 251 376
imp 34 377
all 378
all 379
all 380
all 381"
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
imp 457 201
imp 117 191
imp 2044 89
imp 2043 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
all 2050
all 2051
s 146
+ 2053 1
= 2054 148
imp 2055 89
all 2056
imp 2057 89
imp 108 2058
imp 322 2059
imp 1305 2060
all 2061
all 2062
all 2063
all 2064
imp 1977 191
imp 2007 1951
imp 2067 89
imp 2068 89
imp 1983 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 1982 2083
imp 2084 89
imp 2066 2085
imp 2086 89
* 380 5
* 1 168
= 2088 2089
imp 2087 2090
imp 1402 2091
all 2092
all 2093
all 2094
all 2095
= 17 0
imp 1633 2097
* 59 590
= 2099 17
imp 2100 89
imp 1146 2101
imp 2102 89
imp 2103 89
imp 1699 2104
imp 2105 89
imp 2106 89
imp 1675 2107
imp 2108 89
imp 2109 89
imp 1640 2110
imp 2111 89
imp 2112 89
all 2113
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
imp 1638 2124
imp 2125 89
imp 2098 2126
imp 2127 89
imp 1727 1306
imp 1769 1378
imp 2130 89
imp 2131 89
imp 1675 2132
imp 2133 89
imp 2134 89
imp 1734 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 1732 2149
imp 2150 89
imp 2129 2151
imp 2152 89
imp 1638 1308
+ 446 1
= 2155 127
imp 2156 89
all 2157
imp 2158 89
imp 2159 191
imp 2160 89
imp 2154 2161
imp 2162 89
* 5 380
= 2164 70
imp 2163 2165
imp 2153 2166
imp 2128 2167
all 2168
all 2169
all 2170
all 2171
all 2172
+ 69 1
= 2174 112
imp 2175 89
imp 501 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 326 2184
all 2185
all 2186
= 1 112
imp 2097 2188
+ 335 5
= 2190 127
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 501 2195
imp 2196 89
imp 571 2197
imp 2198 89
imp 2189 2199
imp 2200 89
imp 2178 2201
all 2202
all 2203
all 2204
all 2205
= 1 17
imp 1306 2207
+ 70 5
= 2209 112
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 234 2214
imp 2215 89
imp 322 2216
imp 2217 89
imp 2208 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
all 2223
all 2224
= 740 446
imp 2226 89
all 2227
imp 2228 89
* 127 112
+ 2230 17
= 2231 446
imp 2232 89
imp 2229 2233
imp 2234 89
= 7 446
imp 2236 89
all 2237
imp 2238 89
* 127 5
+ 2240 1
= 2241 446
imp 2242 89
imp 2239 2243
imp 2244 89
= 112 5
= 17 1
imp 2247 89
imp 2246 2248
imp 2249 89
imp 2245 2250
imp 2235 2251
all 2252
all 2253
all 2254
all 2255
all 2256
all 2257
imp 2097 1306
= 7 127
imp 2260 89
all 2261
imp 2262 89
+ 430 1
= 2264 127
imp 2265 89
imp 2263 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 571 2271
imp 2272 89
imp 2259 2273
imp 2274 89
imp 2201 2178
imp 2275 2276
imp 571 2277
all 2278
all 2279
all 2280
all 2281
imp 2201 2175
imp 2275 2283
all 2284
all 2285
all 2286
all 2287
imp 1306 191
imp 322 2181
imp 2290 89
imp 2289 2291
imp 2292 89
all 2176
imp 2294 89
imp 2293 2295
all 2296
all 2297
all 2298
= 242 0
imp 2300 2097
= 313 242
imp 2302 89
all 2303
imp 2304 89
= 7 242
imp 2306 89
all 2307
imp 2308 89
* 242 112
+ 2310 1
= 2311 446
imp 2312 89
imp 2309 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2305 2318
imp 2319 89
imp 2301 2320
imp 2321 89
imp 1793 108
imp 1723 2323
imp 1305 2324
imp 2322 2325
all 2326
all 2327
all 2328
all 2329
all 2330
+ 446 17
+ 2332 1
= 2333 127
imp 2334 89
all 2335
imp 2336 89
+ 848 1
= 2338 2332
imp 2339 89
all 2340
imp 2341 89
imp 2342 191
= 2333 590
imp 2344 89
all 2345
imp 2346 89
+ 765 446
+ 2348 112
= 2349 798
= 1046 1087
imp 2351 89
all 2352
imp 2353 89
+ 1092 446
= 17 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 2354 2360
imp 2361 89
imp 2362 89
imp 1083 2363
imp 2364 89
imp 2365 89
imp 258 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
+ 1047 1036
= 169 2375
imp 2376 89
all 2377
imp 2378 89
imp 2379 297
all 2380
all 2381
+ 1179 765
s 2383
* 2384 5
s 2385
= 637 2386
imp 2387 89
all 2388
imp 2389 89
* 1 2386
+ 2391 127
= 17 2392
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
imp 2390 2397
imp 2398 89
imp 2399 89
imp 2382 2400
imp 2401 89
imp 2402 89
imp 258 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2411 1272
imp 2412 89
imp 2413 89
imp 2374 2414
imp 2415 89
imp 2416 89
imp 2350 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2347 2431
imp 2432 89
imp 2343 2433
imp 2434 89
imp 2435 121
imp 2337 2436
all 2437
+ 446 168
+ 2439 1
= 2440 127
imp 2441 89
all 2442
imp 2443 89
= 2338 2439
imp 2445 89
all 2446
imp 2447 89
imp 2448 191
= 2440 590
imp 2450 89
all 2451
imp 2452 89
+ 765 638
+ 2454 112
= 2455 798
+ 1047 1321
= 169 2457
imp 2458 89
all 2459
imp 2460 89
imp 2461 297
all 2462
all 2463
+ 1179 1222
s 2465
* 2466 5
s 2467
= 637 2468
imp 2469 89
all 2470
imp 2471 89
* 1 2468
+ 2473 127
= 17 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2472 2479
imp 2480 89
imp 2481 89
imp 2464 2482
imp 2483 89
imp 2484 89
imp 258 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 1272
imp 2494 89
imp 2495 89
imp 2374 2496
imp 2497 89
imp 2498 89
imp 2456 2499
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
imp 2453 2513
imp 2514 89
imp 2449 2515
imp 2516 89
imp 2517 121
imp 2444 2518
all 2519
imp 2438 2520
all 2521
+ 127 0
+ 2523 1
= 2524 112
imp 2525 89
all 2526
imp 2527 89
= 1046 2523
imp 2529 89
all 2530
imp 2531 89
imp 2532 191
= 2524 446
imp 2534 89
all 2535
imp 2536 89
+ 597 0
+ 2538 112
= 2539 765
+ 1084 0
= 169 2541
imp 2542 89
all 2543
imp 2544 89
imp 2545 297
all 2546
all 2547
+ 1036 0
s 2549
* 2550 5
s 2551
= 637 2552
imp 2553 89
all 2554
imp 2555 89
* 1 2552
+ 2557 127
= 17 2558
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
imp 2556 2563
imp 2564 89
imp 2565 89
imp 2548 2566
imp 2567 89
imp 2568 89
imp 258 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 1272
imp 2578 89
imp 2579 89
imp 1675 2580
imp 2581 89
imp 2582 89
imp 2540 2583
imp 2584 89
imp 2585 89
all 2586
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
imp 2537 2597
imp 2598 89
imp 2533 2599
imp 2600 89
imp 2601 108
imp 2528 2602
all 2603
ind 2438
imp 2247 121
hyp
spec 110 5 2607
spec 2606 1 2608
imp 1633 191
imp 1699 1272
imp 2611 89
imp 2612 89
imp 1675 2613
imp 2614 89
imp 2615 89
imp 1640 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 1638 2630
imp 2631 89
imp 2610 2632
imp 2633 89
= 2338 446
imp 2635 89
all 2636
imp 2637 89
imp 2638 2097
= 2155 590
imp 2640 89
all 2641
imp 2642 89
+ 765 112
= 2644 798
= 637 1650
imp 2646 89
all 2647
imp 2648 89
+ 1655 127
= 17 2650
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
imp 2649 2655
imp 2656 89
imp 2657 89
imp 1647 2658
imp 2659 89
imp 2660 89
imp 258 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 2104
imp 2670 89
imp 2671 89
imp 2374 2672
imp 2673 89
imp 2674 89
imp 2645 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2643 2689
imp 2690 89
imp 2639 2691
imp 2692 89
imp 2638 191
imp 2669 1272
imp 2695 89
imp 2696 89
imp 2374 2697
imp 2698 89
imp 2699 89
imp 2645 2700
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
imp 2643 2714
imp 2715 89
imp 2694 2716
imp 2717 89
imp 2718 2247
imp 2693 2719
imp 1027 1306
imp 1112 1378
imp 2722 89
imp 2723 89
imp 1075 2724
imp 2725 89
imp 2726 89
imp 1037 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 1034 2741
imp 2742 89
imp 2721 2743
imp 2744 89
imp 1027 191
imp 1112 1272
imp 2747 89
imp 2748 89
imp 1075 2749
imp 2750 89
imp 2751 89
imp 1037 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 1034 2766
imp 2767 89
imp 2746 2768
imp 2769 89
imp 2770 104
imp 2745 2771
all 2772
+ 1222 1
= 2774 112
imp 2775 89
all 2776
imp 2777 89
imp 2778 1306
= 113 765
imp 2780 89
all 2781
imp 2782 89
= 1312 1179
v n16
= 169 2785
imp 2786 89
all 2787
imp 2788 89
imp 2789 297
all 2790
all 2791
s 1076
* 2793 5
s 2794
= 1046 2795
imp 2796 89
all 2797
imp 2798 89
* 1 2795
+ 2800 446
= 17 2801
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
imp 2799 2806
imp 2807 89
imp 2808 89
imp 2792 2809
imp 2810 89
imp 2811 89
imp 258 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 1381
imp 2821 89
imp 2822 89
imp 2784 2823
imp 2824 89
imp 2825 89
all 2826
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
imp 2783 2837
imp 2838 89
imp 2779 2839
imp 2840 89
imp 2778 191
imp 2820 1406
imp 2843 89
imp 2844 89
imp 2784 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2783 2859
imp 2860 89
imp 2842 2861
imp 2862 89
imp 2863 104
imp 2841 2864
all 2865
all 2866
spec 1432 127 2607
spec 2867 112 2868
spec 2773 5 2869
spec 2720 1 2870
mp 1723 2871 2607
= 2338 5
imp 2873 89
all 2874
imp 2875 89
imp 2876 1306
= 8 590
imp 2878 89
all 2879
imp 2880 89
= 1436 798
imp 1495 1378
imp 2883 89
imp 2884 89
imp 2374 2885
imp 2886 89
imp 2887 89
imp 2882 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 2881 2902
imp 2903 89
imp 2877 2904
imp 2905 89
+ 112 0
add0 112
law 2908
subst 2906 2907 112 2909 2607
mp 2634 2872 2910
mp 104 2609 2911
intro 2912
intro 2913
gen 2914
mp 2604 2605 2915
= 1023 1312
imp 2917 89
all 2918
imp 2919 89
imp 2920 191
+ 1312 1
= 2922 597
imp 2923 89
all 2924
imp 2925 89
+ 798 590
+ 2927 112
= 2928 1036
+ 1076 1179
= 169 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 297
all 2935
all 2936
+ 1084 798
s 2938
* 2939 5
s 2940
= 637 2941
imp 2942 89
all 2943
imp 2944 89
* 1 2941
+ 2946 127
= 17 2947
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
imp 2945 2952
imp 2953 89
imp 2954 89
imp 2937 2955
imp 2956 89
imp 2957 89
imp 258 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 1272
imp 2967 89
imp 2968 89
imp 1075 2969
imp 2970 89
imp 2971 89
imp 2929 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2926 2986
imp 2987 89
imp 2921 2988
imp 2989 89
imp 2990 89
all 2991
= 2774 17
imp 2993 89
all 2994
imp 2995 89
imp 2996 191
= 25 765
imp 2998 89
all 2999
imp 3000 89
= 1177 1179
imp 2820 1275
imp 3003 89
imp 3004 89
imp 3002 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 3001 3019
imp 3020 89
imp 2997 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
+ 127 5
spec 2041 446 2607
spec 3026 3027 3028
= 128 17
imp 3030 89
all 3031
imp 3032 89
= 2155 17
imp 3034 89
all 3035
imp 3036 89
= 2155 5
imp 3038 89
all 3039
imp 3040 89
imp 108 3041
imp 3037 3042
= 1030 17
imp 3044 89
all 3045
imp 3046 89
= 1030 5
imp 3048 89
all 3049
imp 3050 89
imp 108 3051
imp 3047 3052
all 3053
spec 125 112 2607
spec 3054 1 3055
spec 3043 5 3056
= 2922 446
imp 3058 89
all 3059
imp 3060 89
+ 597 127
+ 3062 1
= 3063 590
imp 3064 89
all 3065
imp 3066 89
= 2774 3062
imp 3068 89
all 3069
imp 3070 89
imp 3071 191
= 3063 765
imp 3073 89
all 3074
imp 3075 89
+ 1036 597
+ 3077 112
= 3078 1179
+ 1038 1084
= 169 3080
imp 3081 89
all 3082
imp 3083 89
imp 3084 297
all 3085
all 3086
s 2375
* 3088 5
s 3089
= 637 3090
imp 3091 89
all 3092
imp 3093 89
* 1 3090
+ 3095 127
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
imp 258 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 1272
imp 3116 89
imp 3117 89
imp 2820 3118
imp 3119 89
imp 3120 89
imp 3079 3121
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
imp 3132 89
all 3133
imp 3134 89
imp 3076 3135
imp 3136 89
imp 3072 3137
imp 3138 89
imp 3139 3041
imp 3067 3140
spec 3141 1 2607
s 1312
+ 3143 1
= 3144 446
imp 3145 89
all 3146
imp 3147 89
= 2922 3143
imp 3149 89
all 3150
imp 3151 89
s 3062
= 3063 3153
imp 3154 89
all 3155
imp 3156 89
+ 3153 1
= 3158 5
imp 3159 89
all 3160
imp 3161 89
= 3063 5
imp 3163 89
all 3164
imp 3165 89
imp 3162 3166
imp 3157 3167
+ 2348 1
= 3169 17
imp 3170 89
all 3171
imp 3172 89
= 3169 5
imp 3174 89
all 3175
imp 3176 89
imp 108 3177
imp 3173 3178
all 3179
s 2332
spec 125 2332 2607
spec 3180 3181 3182
spec 3168 127 3183
spec 102 2332 2607
mp 3152 3184 3185
+ 590 380
= 3187 1
+ 17 446
+ 51 3189
= 1 3143
= 3143 1
+ 3189 51
+ 112 590
+ 3194 51
= 3195 1
+ 51 446
+ 17 3197
+ 112 313
+ 51 113
= 3199 3200
+ 127 8
+ 5 128
= 3202 3203
all 3204
spec 34 17 2607
spec 3205 51 3206
spec 3201 446 3207
+ 446 51
+ 17 3209
+ 590 51
+ 112 3211
= 3212 113
+ 1 590
= 1030 3214
spec 15 446 2607
spec 3215 51 3216
refl 3210
law 3218
subst 3213 3209 3197 3217 3219
+ 3194 1
+ 112 1030
= 3221 3222
+ 3027 1
= 3224 3202
all 3225
spec 23 17 2607
spec 3226 446 3227
spec 3223 51 3228
subst 3196 3210 3198 3220 3229
subst 3196 3198 3190 3208 3230
s 3189
= 1 3195
+ 3189 0
s 3234
+ 3194 0
s 3236
= 3237 193
add0 3189
law 3239
refl 3235
law 3241
subst 3238 3234 3189 3240 3242
addS 3189 0
law 3244
subst 3196 3235 3232 3243 3245
refl 3193
law 3247
subst 3233 3193 3232 3246 3248
= 3143 193
spec 3215 17 3216
refl 3181
law 3252
subst 3250 2332 3189 3251 3253
subst 3192 3232 3193 3249 3254
subst 3192 3193 3190 3231 3255
subst 3191 3181 3190 3256 3253
+ 51 17
+ 446 3258
+ 51 112
+ 590 3260
= 3261 1
+ 51 2332
+ 51 1312
= 3264 313
refl 3263
law 3266
subst 3265 2332 3189 3251 3267
+ 590 313
+ 51 1030
= 3269 3270
+ 597 8
+ 597 1
+ 5 3273
= 3272 3274
all 3275
spec 34 446 2607
spec 3276 51 3277
spec 3271 17 3278
subst 3262 3263 3190 3268 3279
= 3187 1030
= 380 1
+ 17 51
+ 1 112
= 113 3284
spec 15 17 2607
spec 3285 51 3286
+ 112 51
= 1 3288
= 3288 1
+ 17 0
s 3291
s 2907
= 3293 193
add0 17
law 3295
refl 3292
law 3297
subst 3294 3291 17 3296 3298
addS 17 0
law 3300
subst 3290 3292 168 3299 3301
refl 3283
law 3303
subst 3289 3283 168 3302 3304
subst 3282 3283 3258 3287 3305
refl 2439
law 3307
subst 3281 168 3258 3306 3308
subst 3188 3259 3190 3280 3309
subst 3188 3190 3181 3257 3310
subst 2881 2439 3181 3311 2607
mp 3148 3186 3312
mp 3061 3142 3313
mp 2990 3314 2607
mp 710 3057 3315
= 1023 3143
imp 3317 89
all 3318
imp 3319 89
imp 3320 1306
= 3144 597
imp 3322 89
all 3323
imp 3324 89
s 2927
+ 3326 112
= 3327 1036
s 2930
= 169 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 297
all 3334
all 3335
s 2939
* 3337 5
s 3338
= 637 3339
imp 3340 89
all 3341
imp 3342 89
* 1 3339
+ 3344 127
= 17 3345
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
imp 3343 3350
imp 3351 89
imp 3352 89
imp 3336 3353
imp 3354 89
imp 3355 89
imp 258 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 1378
imp 3365 89
imp 3366 89
imp 1075 3367
imp 3368 89
imp 3369 89
imp 3328 3370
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
imp 3381 89
all 3382
imp 3383 89
imp 3325 3384
imp 3385 89
imp 3321 3386
imp 3387 89
imp 2300 1028
* 242 446
+ 3390 1
= 3391 597
imp 3392 89
imp 2309 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 2305 3398
imp 3399 89
imp 3389 3400
imp 3401 89
= 446 0
imp 2300 3403
* 242 590
+ 3405 1
= 3406 765
imp 3407 89
imp 2309 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 2305 3413
imp 3414 89
imp 3404 3415
imp 3416 89
= 3158 590
imp 3418 89
all 3419
imp 3420 89
imp 3071 1306
imp 3115 1378
imp 3423 89
imp 3424 89
imp 2820 3425
imp 3426 89
imp 3427 89
imp 3079 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3076 3442
imp 3443 89
imp 3422 3444
imp 3445 89
= 2774 3153
imp 3447 89
all 3448
imp 3449 89
imp 3450 191
= 3158 765
imp 3452 89
all 3453
imp 3454 89
s 3077
+ 3456 112
= 3457 1179
s 3080
= 169 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 297
all 3464
all 3465
s 3088
* 3467 5
s 3468
= 637 3469
imp 3470 89
all 3471
imp 3472 89
* 1 3469
+ 3474 127
= 17 3475
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
imp 3473 3480
imp 3481 89
imp 3482 89
imp 3466 3483
imp 3484 89
imp 3485 89
imp 258 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 1272
imp 3495 89
imp 3496 89
imp 2820 3497
imp 3498 89
imp 3499 89
imp 3458 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3455 3514
imp 3515 89
imp 3451 3516
imp 3517 89
imp 3518 108
imp 3446 3519
imp 3421 3520
imp 3417 3521
= 590 0
imp 2300 3523
* 242 597
+ 3525 1
= 3526 798
imp 3527 89
imp 2309 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 2305 3533
imp 3534 89
imp 3524 3535
imp 3536 89
s 2348
+ 3538 1
= 3539 597
imp 3540 89
all 3541
imp 3542 89
+ 1187 1
= 3544 2348
imp 3545 89
all 3546
imp 3547 89
imp 3548 1306
= 3169 798
imp 3550 89
all 3551
imp 3552 89
+ 2383 112
= 3554 1084
v n17
= 169 3556
imp 3557 89
all 3558
imp 3559 89
imp 3560 297
all 3561
all 3562
s 1038
* 3564 5
s 3565
= 1046 3566
imp 3567 89
all 3568
imp 3569 89
* 1 3566
+ 3571 446
= 17 3572
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
imp 3570 3577
imp 3578 89
imp 3579 89
imp 3563 3580
imp 3581 89
imp 3582 89
imp 258 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
+ 2785 1047
= 169 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 297
all 3597
all 3598
* 3329 5
s 3600
= 637 3601
imp 3602 89
all 3603
imp 3604 89
* 1 3601
+ 3606 127
= 17 3607
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
imp 3605 3612
imp 3613 89
imp 3614 89
imp 3599 3615
imp 3616 89
imp 3617 89
imp 258 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 1378
imp 3627 89
imp 3628 89
imp 3591 3629
imp 3630 89
imp 3631 89
imp 3555 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3553 3646
imp 3647 89
imp 3549 3648
imp 3649 89
= 3544 3538
imp 3651 89
all 3652
imp 3653 89
imp 3654 191
= 3539 798
imp 3656 89
all 3657
imp 3658 89
+ 2384 112
= 3660 1084
s 3592
= 169 3662
imp 3663 89
all 3664
imp 3665 89
imp 3666 297
all 3667
all 3668
s 3329
* 3670 5
s 3671
= 637 3672
imp 3673 89
all 3674
imp 3675 89
* 1 3672
+ 3677 127
= 17 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 3676 3683
imp 3684 89
imp 3685 89
imp 3669 3686
imp 3687 89
imp 3688 89
imp 258 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 1272
imp 3698 89
imp 3699 89
imp 3591 3700
imp 3701 89
imp 3702 89
imp 3661 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3659 3717
imp 3718 89
imp 3655 3719
imp 3720 89
imp 3721 108
imp 3650 3722
imp 3543 3723
imp 3537 3724
all 3725
= 2311 1036
imp 3727 89
imp 2309 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 2305 3733
imp 3734 89
imp 2301 3735
imp 3736 89
+ 3326 1
= 3738 112
imp 3739 89
all 3740
imp 3741 89
+ 1321 1
= 3743 2927
imp 3744 89
all 3745
imp 3746 89
imp 3747 1306
+ 2927 1
= 3749 1036
imp 3750 89
all 3751
imp 3752 89
+ 2938 112
= 3754 1047
v n18
= 169 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 297
all 3761
all 3762
s 2785
* 3764 5
s 3765
= 1046 3766
imp 3767 89
all 3768
imp 3769 89
* 1 3766
+ 3771 446
= 17 3772
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
imp 3770 3777
imp 3778 89
imp 3779 89
imp 3763 3780
imp 3781 89
imp 3782 89
imp 258 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
+ 3556 1076
= 169 3792
imp 3793 89
all 3794
imp 3795 89
imp 3796 297
all 3797
all 3798
* 3459 5
s 3800
= 637 3801
imp 3802 89
all 3803
imp 3804 89
* 1 3801
+ 3806 127
= 17 3807
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
imp 3805 3812
imp 3813 89
imp 3814 89
imp 3799 3815
imp 3816 89
imp 3817 89
imp 258 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 1378
imp 3827 89
imp 3828 89
imp 3791 3829
imp 3830 89
imp 3831 89
imp 3755 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3753 3846
imp 3847 89
imp 3748 3848
imp 3849 89
= 3743 3326
imp 3851 89
all 3852
imp 3853 89
imp 3854 191
= 3738 1036
imp 3856 89
all 3857
imp 3858 89
+ 2939 112
= 3860 1047
s 3792
= 169 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 297
all 3867
all 3868
s 3459
* 3870 5
s 3871
= 637 3872
imp 3873 89
all 3874
imp 3875 89
* 1 3872
+ 3877 127
= 17 3878
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
imp 3876 3883
imp 3884 89
imp 3885 89
imp 3869 3886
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
imp 3897 1272
imp 3898 89
imp 3899 89
imp 3791 3900
imp 3901 89
imp 3902 89
imp 3861 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3859 3917
imp 3918 89
imp 3855 3919
imp 3920 89
imp 3921 108
imp 3850 3922
imp 3742 3923
imp 3737 3924
all 3925
all 3926
= 2311 1179
imp 3928 89
imp 2309 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 2305 3934
imp 3935 89
imp 2301 3936
imp 3937 89
+ 1648 1
= 3939 127
imp 3940 89
all 3941
imp 3942 89
imp 3943 1306
= 128 1179
imp 3945 89
all 3946
imp 3947 89
= 1639 1076
v n19
= 169 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 297
all 3955
all 3956
s 3556
* 3958 5
s 3959
= 1046 3960
imp 3961 89
all 3962
imp 3963 89
* 1 3960
+ 3965 446
= 17 3966
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
imp 3964 3971
imp 3972 89
imp 3973 89
imp 3957 3974
imp 3975 89
imp 3976 89
imp 258 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 1702
imp 3986 89
imp 3987 89
imp 3949 3988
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
imp 3999 89
all 4000
imp 4001 89
imp 3948 4002
imp 4003 89
imp 3944 4004
imp 4005 89
= 3939 636
imp 4007 89
all 4008
imp 4009 89
imp 4010 191
= 637 1179
imp 4012 89
all 4013
imp 4014 89
= 1733 1076
imp 3985 1772
imp 4017 89
imp 4018 89
imp 4016 4019
imp 4020 89
imp 4021 89
all 4022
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
imp 4015 4033
imp 4034 89
imp 4011 4035
imp 4036 89
imp 4037 108
imp 4006 4038
imp 1305 4039
imp 3938 4040
all 4041
all 4042
all 4043
spec 2330 590 2607
spec 4044 2332 4045
spec 3927 127 4046
spec 3726 1 4047
spec 3522 5 4048
mp 3402 4049 2607
mp 3148 4050 3312
mp 2990 4051 2607
= 2774 5
imp 4053 89
all 4054
imp 4055 89
imp 4056 2097
= 8 765
imp 4058 89
all 4059
imp 4060 89
= 1436 1179
imp 1495 2104
imp 4063 89
imp 4064 89
imp 2820 4065
imp 4066 89
imp 4067 89
imp 4062 4068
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
imp 4079 89
all 4080
imp 4081 89
imp 4061 4082
imp 4083 89
imp 4057 4084
imp 4085 89
subst 4086 2439 3181 3311 2607
mp 3388 4052 4087
mp 204 3316 4088
mp 3033 2607 4089
intro 4090
gen 4091
mp 2992 3029 4092
intro 4093
dne 4094
intro 4095
intro 4096
gen 4097
intro 4098
gen 4099
mp 2522 2916 4100
intro 4101
intro 4102
gen 4103
gen 4104
gen 4105
gen 4106
intro 4107
imp 2643 1635
= 1030 446
imp 4110 89
all 4111
imp 4112 89
imp 4113 191
imp 4114 89
imp 4109 4115
imp 4116 89
imp 4117 89
all 4118
= 25 597
imp 4120 89
all 4121
imp 4122 89
imp 4123 2878
= 3273 17
imp 4125 89
all 4126
imp 4127 89
imp 4128 191
imp 4129 89
imp 4124 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
spec 2051 127 2607
spec 4135 112 4136
imp 815 89
= 740 5
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
imp 4143 361
spec 240 5 2607
spec 4144 17 4145
* 17 638
s 4147
+ 4148 1
= 4149 4147
imp 4150 89
all 4151
imp 4152 89
* 5 636
spec 181 4154 2607
* 112 638
+ 4156 1
= 4157 4147
imp 4158 89
all 4159
imp 4160 89
= 4149 4156
imp 4162 89
all 4163
imp 4164 89
* 112 848
s 4166
+ 4167 1
* 127 848
= 4168 4169
imp 4170 89
all 4171
imp 4172 89
+ 4169 1
= 4174 5
imp 4175 89
all 4176
imp 4177 89
= 4168 5
imp 4179 89
all 4180
imp 4181 89
imp 4178 4182
imp 4173 4183
* 127 1022
s 4185
+ 4186 1
= 4187 17
imp 4188 89
all 4189
imp 4190 89
= 4187 5
imp 4192 89
all 4193
imp 4194 89
imp 108 4195
imp 4191 4196
all 4197
* 17 636
s 4154
spec 125 4200 2607
spec 4198 4199 4201
spec 4184 4154 4202
= 1046 638
imp 4204 89
all 4205
imp 4206 89
= 313 638
imp 4208 89
all 4209
imp 4210 89
= 313 848
imp 4212 89
all 4213
imp 4214 89
= 4168 2240
imp 4216 89
all 4217
imp 4218 89
imp 2876 4219
imp 4215 4220
imp 1911 4221
* 446 5
= 2054 4223
imp 4224 89
all 4225
imp 4226 89
imp 108 4227
imp 322 4228
imp 1732 4229
all 4230
= 1046 112
imp 4232 89
all 4233
imp 4234 89
* 446 17
s 4236
+ 4237 1
= 4238 148
imp 4239 89
all 4240
imp 4241 89
imp 108 4242
imp 322 4243
imp 4235 4244
all 4245
all 4246
spec 2064 5 2607
spec 4247 17 4248
spec 4231 636 4249
spec 4222 636 4250
mp 815 4251 2607
spec 317 127 2607
mp 4211 4252 4253
spec 92 636 2607
mp 4207 4254 4255
mp 4165 4203 4256
= 1 4147
= 2338 638
imp 4259 89
all 4260
imp 4261 89
imp 4262 1306
= 1046 590
imp 4264 89
all 4265
imp 4266 89
+ 1222 112
= 4268 798
= 637 1811
imp 4270 89
all 4271
imp 4272 89
+ 1816 127
= 17 4274
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
imp 4273 4279
imp 4280 89
imp 4281 89
imp 1808 4282
imp 4283 89
imp 4284 89
imp 258 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 4293 1378
imp 4294 89
imp 4295 89
imp 2374 4296
imp 4297 89
imp 4298 89
imp 4269 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4267 4313
imp 4314 89
imp 4263 4315
imp 4316 89
= 112 0
imp 1027 4318
* 59 597
= 4320 17
imp 4321 89
imp 1146 4322
imp 4323 89
imp 4324 89
imp 1112 4325
imp 4326 89
imp 4327 89
imp 1075 4328
imp 4329 89
imp 4330 89
imp 1037 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 1034 4345
imp 4346 89
imp 4319 4347
imp 4348 89
= 1023 848
imp 4350 89
all 4351
imp 4352 89
imp 4353 2097
= 2338 597
imp 4355 89
all 4356
imp 4357 89
+ 1187 112
= 4359 1036
= 169 2793
imp 4361 89
all 4362
imp 4363 89
imp 4364 297
all 4365
all 4366
s 1085
* 4368 5
s 4369
= 637 4370
imp 4371 89
all 4372
imp 4373 89
* 1 4370
+ 4375 127
= 17 4376
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
imp 4374 4381
imp 4382 89
imp 4383 89
imp 4367 4384
imp 4385 89
imp 4386 89
imp 258 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 2104
imp 4396 89
imp 4397 89
imp 1075 4398
imp 4399 89
imp 4400 89
imp 4360 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4358 4415
imp 4416 89
imp 4354 4417
imp 4418 89
imp 1034 2640
= 3273 590
imp 4421 89
all 4422
imp 4423 89
imp 4424 191
imp 4425 89
imp 4420 4426
imp 4427 89
= 4147 335
imp 4428 4429
imp 4419 4430
imp 4349 4431
= 2774 597
imp 4433 89
all 4434
imp 4435 89
imp 4436 1028
= 3273 765
imp 4438 89
all 4439
imp 4440 89
+ 1036 112
= 4442 1179
= 637 1050
imp 4444 89
all 4445
imp 4446 89
+ 1055 127
= 17 4448
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
imp 4447 4453
imp 4454 89
imp 4455 89
imp 1045 4456
imp 4457 89
imp 4458 89
imp 258 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4467 1152
imp 4468 89
imp 4469 89
imp 2820 4470
imp 4471 89
imp 4472 89
imp 4443 4473
imp 4474 89
imp 4475 89
all 4476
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
imp 4441 4487
imp 4488 89
imp 4437 4489
imp 4490 89
= 2774 1022
imp 4492 89
all 4493
imp 4494 89
imp 4495 1306
= 1023 765
imp 4497 89
all 4498
imp 4499 89
+ 1321 112
= 4501 1179
= 169 3564
imp 4503 89
all 4504
imp 4505 89
imp 4506 297
all 4507
all 4508
s 1048
* 4510 5
s 4511
= 637 4512
imp 4513 89
all 4514
imp 4515 89
* 1 4512
+ 4517 127
= 17 4518
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 4516 4523
imp 4524 89
imp 4525 89
imp 4509 4526
imp 4527 89
imp 4528 89
imp 258 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 1378
imp 4538 89
imp 4539 89
imp 2820 4540
imp 4541 89
imp 4542 89
imp 4502 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4500 4557
imp 4558 89
imp 4496 4559
imp 4560 89
imp 4441 1031
+ 765 1
= 4563 597
imp 4564 89
all 4565
imp 4566 89
imp 4567 191
imp 4568 89
imp 4562 4569
imp 4570 89
* 5 848
* 127 1
= 4572 4573
imp 4571 4574
imp 4561 4575
imp 4491 4576
all 4577
= 3544 765
imp 4579 89
all 4580
imp 4581 89
imp 4582 2097
= 4563 798
imp 4584 89
all 4585
imp 4586 89
+ 1179 112
= 4588 1084
= 637 2795
imp 4590 89
all 4591
imp 4592 89
+ 2800 127
= 17 4594
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 4593 4599
imp 4600 89
imp 4601 89
imp 2792 4602
imp 4603 89
imp 4604 89
imp 258 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 2104
imp 4614 89
imp 4615 89
imp 3591 4616
imp 4617 89
imp 4618 89
imp 4589 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4587 4633
imp 4634 89
imp 4583 4635
imp 4636 89
= 3544 1222
imp 4638 89
all 4639
imp 4640 89
imp 4641 1306
= 2774 798
imp 4643 89
all 4644
imp 4645 89
+ 1648 112
= 4647 1084
= 169 3764
imp 4649 89
all 4650
imp 4651 89
imp 4652 297
all 4653
all 4654
s 2793
* 4656 5
s 4657
= 637 4658
imp 4659 89
all 4660
imp 4661 89
* 1 4658
+ 4663 127
= 17 4664
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 4662 4669
imp 4670 89
imp 4671 89
imp 4655 4672
imp 4673 89
imp 4674 89
imp 258 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 1378
imp 4684 89
imp 4685 89
imp 3591 4686
imp 4687 89
imp 4688 89
imp 4648 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4646 4703
imp 4704 89
imp 4642 4705
imp 4706 89
imp 4587 4438
+ 798 1
= 4709 765
imp 4710 89
all 4711
imp 4712 89
imp 4713 191
imp 4714 89
imp 4708 4715
imp 4716 89
* 5 1022
= 4718 70
imp 4717 4719
imp 4707 4720
imp 4637 4721
all 4722
all 4723
= 3743 127
imp 4725 89
all 4726
imp 4727 89
imp 4728 2097
= 128 1036
imp 4730 89
all 4731
imp 4732 89
= 1639 1047
imp 3791 2107
imp 4735 89
imp 4736 89
imp 4734 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4733 4751
imp 4752 89
imp 4729 4753
imp 4754 89
= 3743 636
imp 4756 89
all 4757
imp 4758 89
imp 4759 1306
= 637 1036
imp 4761 89
all 4762
imp 4763 89
= 1733 1047
imp 3791 2132
imp 4766 89
imp 4767 89
imp 4765 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4764 4782
imp 4783 89
imp 4760 4784
imp 4785 89
= 113 798
imp 4733 4787
+ 1036 1
= 4789 127
imp 4790 89
all 4791
imp 4792 89
imp 4793 191
imp 4794 89
imp 4788 4795
imp 4796 89
imp 4797 2165
imp 4786 4798
imp 4755 4799
all 4800
all 4801
all 4802
spec 2172 446 2607
spec 4803 127 4804
spec 4724 17 4805
spec 4578 5 4806
spec 4432 1 4807
mp 2693 4808 2607
mp 4317 4809 2607
mp 4117 4810 2607
refl 4154
law 4812
subst 4258 4154 70 4811 4813
= 1046 5
imp 4815 89
all 4816
imp 4817 89
= 113 112
imp 4819 89
all 4820
imp 4821 89
= 128 127
imp 4823 89
all 4824
imp 4825 89
= 4174 2240
imp 4827 89
all 4828
imp 4829 89
imp 2876 4830
imp 4826 4831
= 2155 446
imp 4833 89
all 4834
imp 4835 89
+ 4236 1
= 4837 4223
imp 4838 89
all 4839
imp 4840 89
imp 108 4841
imp 4836 4842
all 4843
= 1030 112
imp 4845 89
all 4846
imp 4847 89
* 590 17
+ 4849 1
= 4850 148
imp 4851 89
all 4852
imp 4853 89
imp 108 4854
imp 4848 4855
all 4856
all 4857
spec 157 17 2607
spec 4858 17 4859
spec 4844 636 4860
spec 4832 1 4861
spec 92 17 2607
mp 4822 4862 4863
+ 638 446
+ 4865 1
+ 5 446
= 4866 4867
imp 4868 89
all 4869
imp 4870 89
+ 848 5
+ 4872 1
= 4873 18
imp 4874 89
all 4875
imp 4876 89
= 2338 17
imp 4878 89
all 4879
imp 4880 89
imp 4877 4881
+ 1022 5
+ 4883 1
= 4884 18
imp 4885 89
all 4886
imp 4887 89
= 1023 17
imp 4889 89
all 4890
imp 4891 89
imp 4888 4892
all 4893
spec 166 636 2607
spec 4894 1 4895
spec 4882 127 4896
+ 848 590
+ 4898 1
= 4899 5
imp 4900 89
all 4901
imp 4902 89
+ 1 127
= 590 1
+ 1 446
= 2155 4906
spec 15 127 2607
spec 4907 1 4908
= 1 553
mp 4109 2607 2607
intro 4911
intro 4912
mp 4116 2607 4913
intro 4914
dne 4915
= 4866 590
imp 4917 89
all 4918
imp 4919 89
= 2155 4865
imp 4921 89
all 4922
imp 4923 89
= 1030 4898
imp 4925 89
all 4926
imp 4927 89
imp 4903 3051
imp 4928 4929
= 3273 5
imp 4931 89
all 4932
imp 4933 89
imp 108 4934
imp 4128 4935
all 4936
+ 636 127
spec 125 127 2607
spec 4937 4938 4939
spec 4930 446 4940
+ 127 636
= 4942 4938
spec 4922 636 2607
+ 446 638
= 4945 1
+ 127 127
+ 51 4947
= 1 4865
= 4865 1
+ 51 127
+ 4951 127
+ 3197 1
+ 51 2155
= 4953 4954
+ 51 5
+ 4956 1
+ 51 8
= 4957 4958
all 4959
spec 23 51 2607
spec 4960 127 4961
spec 4955 127 4962
= 4865 4906
= 638 1
+ 127 51
spec 4907 51 4908
= 1 3209
= 3209 1
s 2523
+ 446 0
s 4971
= 4972 193
add0 127
law 4974
refl 4970
law 4976
subst 4973 2523 127 4975 4977
addS 127 0
law 4979
subst 4969 4970 636 4978 4980
refl 4966
law 4982
subst 4968 4966 636 4981 4983
subst 4965 4966 4951 4967 4984
refl 4938
law 4986
subst 4964 636 4951 4985 4987
subst 4950 4952 4948 4963 4988
subst 4949 4938 4948 4989 4987
+ 127 4951
+ 446 313
= 4992 4954
+ 590 8
+ 5 1030
= 4994 4995
all 4996
spec 34 127 2607
spec 4997 51 4998
spec 4993 127 4999
= 4945 2155
refl 4942
law 5002
subst 5001 636 4951 4985 5003
subst 4946 4991 4948 5000 5004
subst 4946 4948 4938 4990 5005
mp 4943 4944 5006
intro 5007
mp 4924 4941 5008
* 242 127
+ 5010 1
= 5011 590
imp 5012 89
all 5013
imp 5014 89
= 4866 5010
imp 5016 89
all 5017
imp 5018 89
= 4899 3390
imp 5020 89
all 5021
imp 5022 89
= 3391 5
imp 5024 89
all 5025
imp 5026 89
imp 5027 4903
imp 5023 5028
+ 1022 597
+ 5030 1
= 5031 17
imp 5032 89
all 5033
imp 5034 89
= 5031 5
imp 5036 89
all 5037
imp 5038 89
imp 108 5039
imp 5035 5040
all 5041
spec 125 4938 2607
spec 5042 2310 5043
spec 5029 446 5044
= 4866 4865
imp 5046 89
all 5047
imp 5048 89
= 4899 4898
imp 5050 89
all 5051
imp 5052 89
imp 4903 4903
imp 5053 5054
spec 5042 4938 5043
spec 5055 2310 5056
= 4938 4938
imp 4950 4903
spec 110 4938 2607
spec 5059 4938 5060
mp 5058 5061 4987
mp 5049 5057 5062
+ 4947 1
= 5064 5010
imp 5065 89
all 5066
imp 5067 89
= 4866 4947
imp 5069 89
all 5070
imp 5071 89
+ 446 446
= 4899 5073
imp 5074 89
all 5075
imp 5076 89
+ 5073 1
= 5078 5
imp 5079 89
all 5080
imp 5081 89
imp 5082 4903
imp 5077 5083
+ 112 112
spec 5042 5085 5043
spec 5084 2310 5086
= 4899 553
imp 5088 89
all 5089
imp 5090 89
imp 3051 5091
imp 2638 5092
+ 1022 17
+ 5094 1
+ 590 5
= 5095 5096
imp 5097 89
all 5098
imp 5099 89
imp 108 5100
imp 1027 5101
all 5102
+ 1222 17
+ 5104 1
= 5105 135
imp 5106 89
all 5107
imp 5108 89
imp 108 5109
imp 2778 5110
all 5111
all 5112
spec 144 636 2607
spec 5113 112 5114
spec 5103 127 5115
spec 5093 112 5116
mp 1633 5117 2607
= 2155 638
imp 5119 89
all 5120
imp 5121 89
= 1030 848
imp 5123 89
all 5124
imp 5125 89
imp 2876 3051
imp 5126 5127
spec 4937 636 4939
spec 5128 112 5129
spec 102 127 2607
mp 5122 5130 5131
mp 1633 5132 2607
mp 2159 5118 5133
mp 5072 5087 5134
= 5085 2310
= 4947 1
imp 5137 5082
spec 110 5085 2607
spec 5138 2310 5139
= 1 5010
= 5010 1
+ 51 51
* 5143 112
* 5143 127
= 5145 1
* 51 112
+ 5147 5147
* 51 127
+ 5149 5149
= 5150 1
+ 112 5147
+ 127 5149
= 5153 128
spec 56 112 2607
refl 5152
law 5156
subst 5154 5147 112 5155 5157
+ 1 5149
= 5150 5159
refl 5148
law 5161
subst 5160 5147 112 5155 5162
subst 5151 5152 5085 5158 5163
* 5143 1
+ 55 55
= 5165 5166
* 4956 1
+ 55 59
= 5168 5169
all 5170
spec 80 51 2607
spec 5171 51 5172
spec 5167 112 5173
subst 5146 5148 5085 5164 5174
* 1 127
= 5010 5176
= 1 5143
= 5143 1
+ 51 0
s 5180
= 5181 193
add0 51
law 5183
refl 5181
law 5185
subst 5182 5180 51 5184 5186
addS 51 0
law 5188
subst 5179 5181 242 5187 5189
refl 5143
law 5191
subst 5178 5143 242 5190 5192
refl 2310
law 5194
subst 5177 242 5143 5193 5195
subst 5142 5144 5085 5175 5196
subst 5141 2310 5085 5197 5195
mp 5136 5140 5198
mp 5068 5135 5199
mp 5019 5063 5200
mp 5019 5045 5201
imp 2300 4318
imp 2309 5013
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 2305 5208
imp 5209 89
imp 5203 5210
imp 5211 89
imp 2300 191
* 242 5
+ 5214 1
= 5215 597
imp 5216 89
imp 2309 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 2305 5222
imp 5223 89
imp 5213 5224
imp 5225 89
all 5217
imp 5227 89
imp 5226 5228
= 2174 765
imp 5230 89
imp 501 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 322 5236
imp 5237 89
imp 2289 5238
imp 5239 89
all 5231
imp 5241 89
imp 5240 5242
all 5243
spec 2298 446 2607
spec 5244 242 5245
spec 5229 112 5246
mp 5212 5247 2607
mp 5015 5202 5248
mp 4920 5009 5249
mp 2643 4916 5250
refl 128
law 5252
subst 4910 128 446 5251 5253
subst 4905 128 4904 4909 5254
subst 4903 446 4904 5255 5249
mp 4871 4897 5256
mp 4818 4864 5257
subst 4178 70 4154 4814 5258
mp 4161 4257 5259
mp 4153 4155 5260
intro 5261
mp 4138 4146 5262
mp 117 2607 5263
intro 5264
gen 5265
mp 4119 4137 5266
intro 5267
dne 5268
intro 5269
intro 5270
intro 5271
intro 5272
gen 5273
gen 5274
gen 5275
gen 5276
gen 5277
mp 2331 4108 5278
intro 5279
imp 2201 89
all 5281
= 1 127
imp 1306 5283
= 2209 446
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 234 5289
imp 5290 89
imp 322 5291
imp 5292 89
imp 5284 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
spec 2224 17 2607
spec 5298 5 5299
all 2266
imp 5301 89
spec 2266 1 2607
imp 4318 2097
+ 2230 1
= 5305 446
imp 5306 89
imp 2239 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 441 5312
imp 5313 89
imp 5304 5314
imp 5315 89
imp 4318 5283
+ 4573 5
= 5318 446
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 2263 5323
imp 5324 89
imp 441 5325
imp 5326 89
imp 5317 5327
imp 5328 89
imp 5329 2265
imp 5316 5330
imp 1028 1306
= 313 446
imp 5333 89
all 5334
imp 5335 89
= 7 590
imp 5337 89
all 5338
imp 5339 89
= 4837 590
imp 5341 89
imp 5340 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 5336 5347
imp 5348 89
imp 5332 5349
imp 5350 89
= 1 446
imp 1028 5352
* 446 1
+ 5354 5
= 5355 590
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
imp 2239 5360
imp 5361 89
imp 5336 5362
imp 5363 89
imp 5353 5364
imp 5365 89
imp 5366 2242
imp 5351 5367
all 5368
= 2264 597
imp 5370 89
imp 2263 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 571 5376
imp 5377 89
imp 2259 5378
imp 5379 89
= 1 590
imp 2097 5381
= 2190 597
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
imp 501 5387
imp 5388 89
imp 571 5389
imp 5390 89
imp 5382 5391
imp 5392 89
= 2174 590
imp 5393 5394
imp 5380 5395
all 5396
all 5397
spec 2287 112 2607
spec 5398 17 5399
spec 5369 5 5400
spec 5331 1 5401
mp 2275 5402 2607
mp 2201 5403 2607
mp 2175 5303 5404
intro 5405
mp 5302 2607 5406
intro 5407
gen 5408
mp 5282 5300 5409
intro 5410
dne 5411
intro 5412
gen 5413
gen 5414
gen 5415
mp 2299 5280 5416
intro 5417
imp 2097 89
imp 5329 2268
imp 5316 5420
imp 441 5421
imp 5366 2245
imp 5351 5423
imp 5336 5424
all 5425
imp 5394 89
imp 501 5427
imp 5428 89
imp 5393 5429
imp 5380 5430
imp 571 5431
all 5432
all 5433
spec 2281 112 2607
spec 5434 17 5435
spec 5426 5 5436
spec 5422 1 5437
= 0 17
imp 5439 89
= 2 112
imp 5441 89
all 5442
imp 5443 89
= 0 1
imp 5445 89
imp 5446 326
imp 97 5447
spec 210 0 2607
spec 5448 17 5449
spec 97 17 2607
mp 5444 5450 5451
refl 0
law 5453
subst 191 0 17 2607 5454
mp 2097 2607 5455
intro 5456
mp 5440 5452 5457
mp 571 5438 5458
mp 2275 5459 2607
mp 2201 5460 2607
mp 2175 2607 2607
intro 5462
intro 5463
mp 2177 5461 5464
intro 5465
dne 5466
mp 2175 2607 5467
intro 5468
= 523 1
mp 2189 2607 2607
intro 5471
intro 5472
mp 2200 2607 5473
intro 5474
dne 5475
mp 2097 5476 2607
spec 3 1 2607
= 523 13
= 430 1
* 0 5
spec 49 5 2607
* 1 17
= 430 5483
refl 69
law 5485
subst 5484 17 0 2607 5486
subst 5480 5481 0 5482 5487
refl 2174
law 5489
subst 5479 69 0 5488 5490
subst 5470 2 1 5478 5491
subst 5470 1 112 5477 5492
mp 2175 2607 5493
intro 5494
mp 5419 5469 5495
intro 5496
dne 5497
intro 5498
intro 5499
gen 5500
gen 5501
gen 5502
gen 5503
mp 2288 5418 5504
intro 5505
mp 2272 2607 2607
intro 5507
intro 5508
mp 2274 2607 5509
intro 5510
dne 5511
mp 571 5512 2607
= 169 127
imp 5514 89
all 5515
imp 5516 89
= 523 127
imp 5518 89
imp 5517 5519
imp 5520 89
+ 4573 17
= 5522 446
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
imp 5517 5527
imp 5528 89
imp 2229 5524
imp 5530 89
* 446 127
+ 5532 1
= 5533 590
imp 5534 89
imp 5340 5535
imp 5536 89
= 112 1
= 5 17
imp 5539 89
imp 5538 5540
+ 2230 5
= 5542 446
imp 5543 89
imp 589 5544
imp 5545 89
= 740 590
imp 5547 89
all 5548
imp 5549 89
+ 5532 17
= 5551 590
imp 5552 89
imp 5550 5553
imp 5554 89
+ 4223 1
= 5556 590
imp 5557 89
imp 5340 5558
imp 5559 89
= 127 5
imp 5561 2248
imp 5562 89
imp 5560 5563
imp 5555 5564
= 637 597
imp 5566 89
all 5567
imp 5568 89
* 590 446
+ 5570 112
= 5571 597
imp 5572 89
imp 5569 5573
imp 5574 89
= 7 597
imp 5576 89
all 5577
imp 5578 89
* 590 5
+ 5580 1
= 5581 597
imp 5582 89
imp 5579 5583
imp 5584 89
= 446 5
imp 5538 89
imp 5586 5587
imp 5588 89
imp 5585 5589
imp 5575 5590
all 5591
= 740 765
imp 5593 89
all 5594
imp 5595 89
* 597 590
+ 5597 17
= 5598 765
imp 5599 89
imp 5596 5600
imp 5601 89
= 7 765
imp 5603 89
all 5604
imp 5605 89
* 597 5
+ 5607 1
= 5608 765
imp 5609 89
imp 5606 5610
imp 5611 89
= 590 5
imp 5613 2248
imp 5614 89
imp 5612 5615
imp 5602 5616
all 5617
all 5618
= 740 798
imp 5620 89
all 5621
imp 5622 89
* 765 112
+ 5624 17
= 5625 798
imp 5626 89
imp 5623 5627
imp 5628 89
= 7 798
imp 5630 89
all 5631
imp 5632 89
* 765 5
+ 5634 1
= 5635 798
imp 5636 89
imp 5633 5637
imp 5638 89
imp 5639 2250
imp 5629 5640
all 5641
all 5642
all 5643
= 2231 1036
imp 5645 89
imp 2229 5646
imp 5647 89
= 2241 1036
imp 5649 89
imp 2239 5650
imp 5651 89
imp 5652 2250
imp 5648 5653
all 5654
all 5655
all 5656
all 5657
spec 2257 446 2607
spec 5658 127 5659
spec 5644 112 5660
spec 5619 5 5661
spec 5592 1 5662
spec 5565 17 5663
mp 5546 5664 2607
mp 5531 5665 2607
mp 5539 2607 2607
intro 5667
intro 5668
mp 5541 5666 5669
intro 5670
dne 5671
subst 5537 5 17 5672 2607
intro 5673
mp 2229 2607 2607
mp 5523 5675 2607
intro 5676
mp 5531 5674 5677
mp 2235 2607 5678
intro 5679
gen 5680
mp 5525 2607 5681
intro 5682
dne 5683
intro 5684
mp 5526 2607 2607
intro 5686
intro 5687
mp 5528 2607 5688
intro 5689
dne 5690
mp 5526 5685 5691
intro 5692
mp 5517 2607 2607
intro 5694
intro 5695
mp 5528 2607 5696
intro 5697
dne 5698
mp 5517 5693 5699
intro 5700
= 5 127
imp 4318 5702
imp 441 5529
imp 5704 89
imp 5703 5705
mp 5704 2607 2607
intro 5707
intro 5708
mp 5706 2607 5709
intro 5710
dne 5711
mp 441 5712 2607
mp 5529 5701 5713
intro 5714
mp 2265 2607 2607
intro 5716
intro 5717
mp 2267 2607 5718
intro 5719
dne 5720
mp 2265 5715 5721
intro 5722
mp 2263 2607 2607
intro 5724
intro 5725
mp 2267 2607 5726
intro 5727
dne 5728
mp 2263 5723 5729
intro 5730
mp 2268 5731 2607
mp 5521 2607 5732
intro 5733
gen 5734
mp 2270 5513 5735
intro 5736
dne 5737
intro 5738
intro 5739
intro 5740
gen 5741
gen 5742
gen 5743
gen 5744
mp 2282 5506 5745
intro 5746
= 446 193
imp 5748 89
all 5749
spec 419 127 2607
= 313 380
imp 5752 89
all 5753
imp 5754 89
= 313 636
imp 5756 89
all 5757
imp 5758 89
= 637 5
imp 5760 89
all 5761
imp 5762 89
imp 5763 326
imp 5759 5764
imp 108 326
imp 322 5766
all 5767
spec 125 51 2607
spec 5768 168 5769
spec 5765 127 5770
imp 97 317
spec 175 0 2607
spec 5772 17 5773
mp 5444 5774 5451
mp 5755 5771 5775
intro 5675
intro 5777
mp 2234 2607 5778
intro 5779
dne 5780
mp 2229 5776 5781
mp 5336 5751 5782
= 127 17
imp 2246 89
imp 5784 5785
imp 5786 89
= 637 6
imp 5788 89
all 5789
imp 5790 89
* 193 127
+ 5792 112
= 5793 590
imp 5794 89
imp 5791 5795
imp 5796 89
* 193 17
+ 5798 5
= 5799 590
imp 5800 89
imp 173 5801
imp 5802 89
= 113 446
imp 5804 89
all 5805
imp 5806 89
= 2155 112
imp 5808 89
all 5809
imp 5810 89
= 446 1
imp 2881 5812
imp 3051 5813
spec 214 127 2607
spec 5814 17 5815
= 740 168
imp 5817 89
all 5818
imp 5819 89
* 6 112
+ 5821 17
= 5822 597
+ 58 127
= 5824 597
imp 5825 445
imp 5823 5826
imp 5820 5827
+ 278 112
= 5829 765
+ 979 446
= 5831 765
imp 5832 204
imp 5830 5833
imp 1906 5834
all 5835
+ 2088 127
= 5837 798
= 662 798
imp 5839 204
imp 5838 5840
imp 1727 5841
all 5842
all 5843
= 644 1036
= 647 1036
imp 5846 204
imp 5845 5847
imp 642 5848
all 5849
all 5850
all 5851
= 644 1179
= 647 1179
imp 5854 204
imp 5853 5855
imp 642 5856
all 5857
all 5858
all 5859
all 5860
spec 656 590 2607
spec 5861 1 5862
spec 5852 5 5863
spec 5844 112 5864
spec 5836 17 5865
spec 5828 127 5866
mp 173 5867 2607
mp 5800 5868 2607
mp 5794 5869 2607
mp 5811 5816 5870
= 1046 168
imp 5872 89
all 5873
imp 5874 89
* 6 446
+ 5876 127
= 5877 597
+ 58 17
= 5879 597
imp 5880 2881
imp 5878 5881
imp 5875 5882
= 2338 380
imp 5884 89
all 5885
imp 5886 89
+ 278 446
= 5888 765
+ 979 112
= 5890 765
imp 5891 204
imp 5889 5892
imp 5887 5893
all 5894
= 1023 636
imp 5896 89
all 5897
imp 5898 89
+ 2088 590
= 5900 798
imp 5901 5840
imp 5899 5902
all 5903
all 5904
spec 5852 112 5863
spec 5905 5 5906
spec 5895 127 5907
spec 5883 17 5908
mp 5791 5909 2607
mp 5794 5910 2607
mp 5800 5911 2607
mp 5807 5871 5912
mp 5784 2607 5913
+ 5792 5
= 5793 5915
= 4904 42
imp 5917 5784
= 4906 13
imp 5919 5586
all 5920
spec 46 112 2607
spec 5921 5 5922
spec 5918 5792 5923
= 5877 1
= 597 1
= 5822 5879
refl 127
law 5928
subst 5352 127 17 5913 5929
refl 5799
law 5931
subst 5927 17 127 5930 5932
= 1 5822
subst 5934 5799 590 2607 5932
subst 5926 5799 5915 5933 5935
subst 5925 590 5915 5936 2607
mp 5916 5924 5937
mp 2246 5914 5938
intro 5939
intro 5940
mp 5800 2607 2607
intro 5942
intro 5943
mp 5802 2607 5944
intro 5945
dne 5946
mp 5800 5941 5947
intro 5948
mp 173 2607 2607
intro 5950
intro 5951
mp 5802 2607 5952
intro 5953
dne 5954
mp 173 5949 5955
intro 5956
* 1 112
+ 5958 17
= 5959 597
imp 5960 89
imp 4142 5961
imp 5962 89
subst 5963 446 193 2607 2607
mp 5803 5957 5964
intro 5965
mp 5794 2607 2607
intro 5967
intro 5968
mp 5796 2607 5969
intro 5970
dne 5971
mp 5794 5966 5972
intro 5973
mp 5791 2607 2607
intro 5975
intro 5976
mp 5796 2607 5977
intro 5978
dne 5979
mp 5791 5974 5980
intro 5981
* 1 446
+ 5983 127
= 5984 597
imp 5985 89
imp 4818 5986
imp 5987 89
subst 5988 446 193 2607 2607
mp 5797 5982 5989
mp 5787 2607 5990
intro 5991
gen 5992
mp 5750 5783 5993
intro 5994
dne 5995
intro 5996
intro 5997
gen 5998
gen 5999
gen 6000
gen 6001
gen 6002
gen 6003
mp 2258 5747 6004
intro 6005
= 2174 127
imp 6007 89
imp 501 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 326 6016
spec 2186 5 2607
spec 6017 1 6018
spec 5448 1 5449
spec 97 1 2607
mp 97 6020 6021
subst 191 0 1 2607 5454
mp 191 2607 6023
intro 6024
mp 5446 6022 6025
mp 326 6019 6026
imp 5282 89
imp 5329 89
all 6029
imp 6030 89
spec 6029 1 2607
imp 2268 5329
imp 2245 5366
all 6034
imp 5429 5393
all 6036
all 6037
spec 2205 112 2607
spec 6038 17 6039
spec 6035 5 6040
spec 6033 1 6041
mp 2178 6042 2607
mp 2201 6032 6043
intro 6044
mp 6031 2607 6045
intro 6046
gen 6047
mp 2180 2607 6048
intro 6049
dne 6050
mp 6028 2607 6051
intro 6052
gen 6053
mp 2183 6027 6054
intro 6055
dne 6056
mp 2223 2607 6057
intro 6058
= 5 5
imp 191 6060
+ 59 17
= 6062 17
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
imp 186 6067
imp 6068 89
imp 326 6069
imp 6070 89
imp 6061 6071
imp 6072 89
spec 2221 5 2607
refl 5
law 6075
intro 6076
mp 6061 2607 6077
imp 326 5446
spec 189 0 2607
spec 6079 1 6080
mp 326 6081 2607
= 1 5
refl 1
law 6084
subst 6083 1 0 2607 6085
mp 5445 6082 6086
intro 6087
dne 6088
intro 6089
mp 6070 6078 6090
intro 6091
mp 6073 6074 6092
intro 6093
mp 2223 2607 6094
intro 6095
mp 192 6059 6096
intro 6097
dne 6098
gen 6099
gen 6100
mp 2225 6006 6101
intro 6102
spec 6079 17 6080
= 313 168
imp 6105 89
all 6106
imp 6107 89
imp 186 326
imp 6108 6109
spec 5768 193 5769
spec 6110 17 6111
spec 5772 1 5773
mp 97 6113 6021
mp 317 6112 6114
mp 501 2607 2607
intro 6116
intro 6117
mp 2177 2607 6118
intro 6119
dne 6120
mp 501 6115 6121
mp 571 6104 6122
refl 17
law 6124
subst 2188 17 0 2607 6125
mp 5439 6123 6126
intro 6127
dne 6128
intro 6129
mp 2189 2607 6130
mp 501 2607 6121
spec 2192 5 2607
mp 2177 2607 5464
intro 6134
dne 6135
mp 2175 6133 6136
intro 6137
mp 2194 6132 6138
intro 6139
intro 6140
mp 2198 6131 6141
intro 6142
intro 6143
gen 6144
gen 6145
gen 6146
gen 6147
mp 2206 6103 6148
intro 6149
spec 419 1 2607
mp 326 6151 2607
+ 148 1
= 6153 127
imp 6154 89
imp 2263 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
= 2174 446
imp 6164 89
imp 501 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
subst 2207 5 193 2607 6076
= 7 168
imp 6175 89
all 6176
imp 6177 89
+ 979 5
= 6179 127
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 6178 6184
imp 6185 89
imp 6186 89
all 6187
spec 397 1 2607
spec 396 17 6189
= 7 636
imp 6191 89
all 6192
imp 6193 89
+ 2088 1
= 6195 446
imp 6196 89
imp 6194 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
= 7 638
imp 6206 89
all 6207
imp 6208 89
+ 643 1
= 6210 590
imp 6211 89
imp 6209 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
spec 6218 1 2607
imp 661 6181
imp 6222 89
spec 6200 5 2607
mp 661 2607 2607
mp 6180 6225 2607
intro 6226
mp 6223 6224 6227
intro 6228
mp 6202 6221 6229
intro 6230
mp 6220 2607 6231
intro 6232
gen 6233
mp 6182 2607 6234
intro 6235
dne 6236
intro 6237
mp 6183 2607 2607
intro 6239
intro 6240
mp 6185 2607 6241
intro 6242
dne 6243
mp 6183 6238 6244
intro 6245
mp 6178 2607 2607
intro 6247
intro 6248
mp 6185 2607 6249
intro 6250
dne 6251
mp 6178 6246 6252
intro 6253
mp 6186 6254 2607
mp 6205 2607 6255
intro 6256
gen 6257
mp 6188 6190 6258
intro 6259
dne 6260
subst 6173 193 5 6174 6261
mp 6163 2607 6262
intro 6263
gen 6264
mp 196 6152 6265
intro 6266
dne 6267
intro 6268
gen 6269
gen 6270
mp 2187 6150 6271
intro 6272
imp 1633 89
* 17 380
+ 2164 6275
+ 70 6275
= 6276 6277
+ 4199 1
= 6279 6153
= 4199 148
imp 6280 6281
= 4157 8
= 4156 5
imp 6283 6284
all 6285
spec 40 2164 2607
spec 6286 70 6287
spec 6282 6275 6288
* 112 636
+ 4199 6290
= 6291 1
* 18 380
+ 112 17
* 6294 636
= 6295 1
* 636 17
* 193 112
+ 148 6290
= 6298 6299
= 1 3027
mp 2154 2607 2607
intro 6302
intro 6303
mp 2162 2607 6304
intro 6305
dne 6306
imp 2876 89
imp 6308 2881
spec 240 127 2607
spec 6309 112 6310
mp 6274 6311 2607
mp 1638 6307 6312
refl 113
law 6314
subst 6301 113 127 6313 6315
subst 5352 127 113 6316 5929
s 3027
* 6318 112
= 6319 1
* 17 112
+ 17 6321
+ 5483 6322
= 1 6299
= 6299 1
+ 5483 6275
* 5 112
+ 6327 6290
+ 6327 1
= 6328 6329
= 6290 1
* 17 3260
* 112 4951
= 6333 1
* 17 51
+ 6335 6321
* 112 51
* 112 127
+ 6337 6338
+ 1 6338
= 6339 6340
spec 53 17 2607
refl 6336
law 6343
subst 6341 6335 17 6342 6344
* 112 313
+ 6337 335
= 6346 6347
* 127 8
+ 2240 4573
= 6349 6350
all 6351
spec 74 17 2607
spec 6352 51 6353
spec 6348 112 6354
subst 6334 6336 6322 6345 6355
= 6290 335
= 636 1
= 128 4904
spec 15 112 2607
spec 6359 51 6360
= 1 4966
= 4966 1
= 4970 193
refl 3293
law 6365
subst 6364 2907 112 2909 6366
addS 112 0
law 6368
subst 6363 3293 380 6367 6369
refl 3288
law 6371
subst 6362 3288 380 6370 6372
subst 6358 3288 3260 6361 6373
refl 6275
law 6375
subst 6357 380 3260 6374 6376
subst 6331 6332 6322 6356 6377
refl 6326
law 6379
subst 6330 6275 6322 6378 6380
+ 1 6290
= 6299 6382
= 335 5958
spec 66 17 2607
spec 6384 1 6385
refl 6277
law 6387
subst 6383 70 5483 6386 6388
subst 6325 6326 6323 6381 6389
subst 6324 6277 6323 6390 6388
+ 51 3284
* 6392 17
+ 5 127
+ 51 6394
* 6395 112
= 6396 1
+ 5483 6321
+ 17 6398
+ 112 6329
+ 6327 113
= 6400 6401
spec 3205 5483 3206
spec 6402 6321 6403
* 51 17
* 3284 17
+ 6405 6406
* 6394 112
+ 5147 6408
= 6409 1
+ 17 6406
+ 112 6408
= 6412 113
= 6408 1
+ 5483 430
+ 6327 2230
= 6416 6329
= 4573 5176
spec 66 112 2607
spec 6418 17 6419
refl 6415
law 6421
subst 6417 430 6321 6420 6422
* 6394 1
+ 59 4573
= 6424 6425
spec 80 1 2607
spec 79 112 6427
spec 6426 17 6428
subst 6414 6415 6398 6423 6429
refl 6411
law 6431
subst 6413 6406 6398 6430 6432
+ 1 6408
= 6409 6434
spec 56 17 2607
refl 6407
law 6437
subst 6435 6405 17 6436 6438
subst 6410 6411 6399 6433 6439
* 6395 1
+ 55 6424
= 6441 6442
spec 5171 3284 5172
spec 6443 17 6444
subst 6397 6407 6399 6440 6445
subst 6397 6399 6323 6404 6446
= 6319 5958
s 113
= 6318 1
+ 3284 51
+ 6394 51
= 6452 1
+ 1 3260
+ 5 313
= 6455 4958
spec 34 1 2607
spec 33 51 6457
spec 6456 112 6458
+ 1 3288
+ 5 4966
= 6461 8
refl 6460
law 6463
subst 6462 3288 3260 6361 6464
+ 6394 1
= 6466 3203
spec 23 1 2607
spec 22 112 6468
spec 6467 51 6469
subst 6453 6460 6454 6465 6470
subst 6453 6454 6392 6459 6471
s 3284
= 1 6452
+ 3284 0
s 6475
+ 6394 0
s 6477
= 6478 193
add0 3284
law 6480
refl 6476
law 6482
subst 6479 6475 3284 6481 6483
addS 3284 0
law 6485
subst 6453 6476 6473 6484 6486
refl 6451
law 6488
subst 6474 6451 6473 6487 6489
= 6318 193
spec 6359 1 6360
refl 6449
law 6493
subst 6491 113 3284 6492 6494
subst 6450 6473 6451 6490 6495
subst 6450 6451 6392 6472 6496
* 6449 17
refl 6498
law 6499
subst 6448 6449 6392 6497 6500
subst 6320 6393 6323 6447 6501
subst 6320 6323 6277 6391 6502
subst 6300 113 127 6317 6503
* 638 112
= 1 6505
= 18 0
imp 1799 6507
+ 590 446
* 59 6509
= 6510 17
imp 6511 89
imp 1146 6512
imp 6513 89
imp 6514 89
imp 1769 6515
imp 6516 89
imp 6517 89
imp 1836 6518
imp 6519 89
imp 6520 89
imp 1801 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 642 6535
imp 6536 89
imp 6508 6537
imp 6538 89
imp 2638 4318
imp 2669 4325
imp 6541 89
imp 6542 89
imp 2374 6543
imp 6544 89
imp 6545 89
imp 2645 6546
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
imp 2643 6560
imp 6561 89
imp 6540 6562
imp 6563 89
s 848
+ 6565 1
= 6566 638
imp 6567 89
all 6568
imp 6569 89
imp 6570 191
= 1046 848
imp 6572 89
all 6573
imp 6574 89
= 4268 1187
= 1046 4370
imp 6577 89
all 6578
imp 6579 89
+ 4375 446
= 17 6581
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
imp 6580 6586
imp 6587 89
imp 6588 89
imp 4367 6589
imp 6590 89
imp 6591 89
imp 258 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 4293 1272
imp 6601 89
imp 6602 89
imp 6600 6603
imp 6604 89
imp 6605 89
imp 6576 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 6575 6620
imp 6621 89
imp 6571 6622
imp 6623 89
* 1 636
= 6505 6625
imp 6624 6626
imp 6564 6627
s 1022
+ 6629 1
= 6630 848
imp 6631 89
all 6632
imp 6633 89
imp 6634 191
= 2338 1022
imp 6636 89
all 6637
imp 6638 89
= 4359 1321
= 1046 4512
imp 6641 89
all 6642
imp 6643 89
+ 4517 446
= 17 6645
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
imp 6644 6650
imp 6651 89
imp 6652 89
imp 4509 6653
imp 6654 89
imp 6655 89
imp 258 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
imp 4395 1272
imp 6665 89
imp 6666 89
imp 6664 6667
imp 6668 89
imp 6669 89
imp 6640 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 6639 6684
imp 6685 89
imp 6635 6686
imp 6687 89
* 1 638
= 1120 6689
imp 6688 6690
imp 2745 6691
all 6692
s 1222
+ 6694 1
= 6695 380
imp 6696 89
all 6697
imp 6698 89
imp 6699 191
= 740 1222
imp 6701 89
all 6702
imp 6703 89
= 1912 1648
= 1046 4658
imp 6706 89
all 6707
imp 6708 89
+ 4663 446
= 17 6710
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 6709 6715
imp 6716 89
imp 6717 89
imp 4655 6718
imp 6719 89
imp 6720 89
imp 258 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 6729 1951
imp 6730 89
imp 6731 89
imp 6705 6732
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
imp 6743 89
all 6744
imp 6745 89
imp 6704 6746
imp 6747 89
imp 6700 6748
imp 6749 89
= 1469 2089
imp 6750 6751
imp 2841 6752
all 6753
all 6754
spec 2095 127 2607
spec 6755 112 6756
spec 6693 17 6757
spec 6628 18 6758
mp 2128 6759 2607
imp 4262 191
imp 2374 6603
imp 6762 89
imp 6763 89
imp 4269 6764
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
imp 4267 6778
imp 6779 89
imp 6761 6780
imp 6781 89
= 113 0
imp 6570 6783
* 59 3062
= 6785 17
imp 6786 89
imp 1146 6787
imp 6788 89
imp 6789 89
imp 4293 6790
imp 6791 89
imp 6792 89
imp 6600 6793
imp 6794 89
imp 6795 89
imp 6576 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6575 6810
imp 6811 89
imp 6784 6812
imp 6813 89
imp 6782 6814
imp 6564 6815
imp 4353 191
imp 1075 6667
imp 6818 89
imp 6819 89
imp 4360 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 4358 6834
imp 6835 89
imp 6817 6836
imp 6837 89
imp 6634 216
imp 4395 1843
imp 6840 89
imp 6841 89
imp 6664 6842
imp 6843 89
imp 6844 89
imp 6640 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 6639 6859
imp 6860 89
imp 6839 6861
imp 6862 89
imp 6838 6863
imp 2745 6864
all 6865
= 2774 380
imp 6867 89
all 6868
imp 6869 89
imp 6870 191
= 1912 1179
imp 2820 1951
imp 6873 89
imp 6874 89
imp 6872 6875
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
imp 5596 6889
imp 6890 89
imp 6871 6891
imp 6892 89
imp 6699 216
imp 6729 2010
imp 6895 89
imp 6896 89
imp 6705 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
imp 6704 6911
imp 6912 89
imp 6894 6913
imp 6914 89
imp 6893 6915
imp 2841 6916
all 6917
all 6918
spec 2036 127 2607
spec 6919 112 6920
spec 6866 17 6921
spec 6816 5 6922
mp 2128 6923 2607
mp 2153 6924 2607
mp 6539 6760 6925
refl 6297
law 6927
subst 6506 6297 6293 6926 6928
subst 6296 6297 6277 6504 6929
+ 6327 6322
+ 5 6931
= 1 6295
+ 5 17
* 6934 3260
+ 17 112
* 6936 4951
= 6937 1
+ 5 6327
+ 6939 6322
* 17 127
+ 17 6941
+ 6942 1
+ 6941 1
+ 17 6944
= 6943 6945
+ 112 8
= 159 6947
all 6948
spec 23 5 2607
spec 6949 6327 6950
spec 6946 6322 6951
* 5 3260
+ 6953 6332
* 17 4951
+ 6955 6333
= 6956 1
+ 6939 6332
+ 6942 6333
= 6959 6943
refl 6958
law 6961
subst 6960 6332 6322 6356 6962
+ 1 6333
= 6956 6964
= 6955 1
* 5 51
+ 6967 6327
+ 6335 6941
+ 1 6941
= 6969 6970
spec 53 5 2607
refl 6968
law 6973
subst 6971 6967 5 6972 6974
* 17 313
+ 6335 70
= 6976 6977
* 112 8
+ 148 335
= 6979 6980
all 6981
spec 74 5 2607
spec 6982 51 6983
spec 6978 112 6984
subst 6966 6968 6939 6975 6985
refl 6954
law 6987
subst 6965 6953 6939 6986 6988
subst 6957 6958 6940 6963 6989
* 6936 1
+ 70 335
= 6991 6992
* 135 1
+ 335 59
= 6994 6995
all 6996
spec 80 5 2607
spec 6997 17 6998
spec 6993 3260 6999
subst 6938 6954 6940 6990 7000
subst 6938 6940 6932 6952 7001
* 6934 380
* 6936 636
= 7004 6991
refl 7003
law 7006
subst 7005 380 3260 6374 7007
= 6295 6625
spec 3285 5 3286
refl 6293
law 7011
subst 7009 18 6934 7010 7012
subst 6296 7003 6935 7008 7013
subst 6296 6935 6932 7002 7014
subst 6933 6293 6932 7015 7012
+ 6939 6275
+ 6942 6290
= 7018 6943
refl 7017
law 7020
subst 7019 6275 6322 6378 7021
= 6291 6382
= 4199 1
= 4199 70
refl 2164
law 7026
subst 7025 380 3260 6374 7027
subst 7024 6953 6939 6986 7028
refl 6276
law 7030
subst 7023 2164 6939 7029 7031
subst 6292 7017 6940 7022 7032
subst 6292 6940 6932 6952 7033
subst 6292 6932 6293 7016 7034
subst 6292 6293 6277 6930 7035
mp 6278 6289 7036
mp 2165 2607 7037
intro 7038
= 4199 64
imp 2718 191
imp 2638 7041
imp 4892 191
= 1177 1036
imp 1075 1275
imp 7045 89
imp 7046 89
imp 7044 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 4123 7061
imp 7062 89
imp 7043 7063
imp 7064 89
imp 7065 191
imp 4892 7066
all 7067
spec 1300 127 2607
spec 7068 112 7069
spec 7042 17 7070
mp 1633 7071 2607
mp 2128 7072 2607
subst 2188 17 0 7073 6125
= 6625 5481
imp 6782 191
imp 4262 7076
spec 7068 380 7069
spec 7077 5 7078
= 128 636
imp 7080 89
all 7081
imp 7082 89
imp 3041 2876
imp 2638 7084
= 1023 5
imp 7086 89
all 7087
imp 7088 89
imp 108 7089
imp 4892 7090
all 7091
spec 125 636 2607
spec 7092 112 7093
spec 7085 380 7094
mp 1633 7095 2607
spec 102 112 2607
mp 7083 7096 7097
mp 1727 7079 7098
mp 2153 7099 2607
subst 2207 5 0 7100 6076
* 0 636
= 7102 1
= 1 5481
spec 49 1 2607
refl 48
law 7106
subst 7104 48 0 7105 7107
* 0 3260
spec 49 3260 2607
= 7102 48
* 0 380
refl 7112
law 7113
subst 7111 380 3260 6374 7114
subst 7103 7109 0 7110 7115
subst 7103 0 48 7108 7116
subst 7075 0 5 7101 7117
subst 7040 0 17 7074 7118
mp 2165 2607 7119
intro 7120
mp 6274 7039 7121
intro 7122
dne 7123
intro 7124
intro 7125
intro 7126
gen 7127
gen 7128
gen 7129
gen 7130
gen 7131
mp 2173 6273 7132
intro 7133
imp 1305 89
imp 4818 89
= 8 446
imp 7137 89
all 7138
imp 7139 89
imp 7136 7140
spec 240 112 2607
spec 7141 17 7142
mp 7135 7143 2607
= 6297 2164
= 740 1224
imp 7146 89
all 7147
imp 7148 89
+ 1229 112
= 17 7150
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
imp 7149 7155
imp 7156 89
imp 7157 89
imp 1221 7158
imp 7159 89
imp 7160 89
imp 258 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
all 7170
spec 892 127 2607
= 6505 4199
* 848 127
= 7174 4156
imp 1146 89
all 7176
spec 892 17 2607
* 1022 446
= 7179 4169
= 69 193
imp 7181 89
all 7182
= 59 0
imp 7184 89
spec 198 59 2607
= 0 59
spec 6079 59 6080
= 313 148
imp 7189 89
all 7190
imp 7191 89
imp 326 7192
imp 571 7193
spec 333 5 2607
spec 7194 1 7195
= 740 1323
imp 7197 89
all 7198
imp 7199 89
+ 1328 112
= 17 7201
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
imp 7200 7206
imp 7207 89
imp 7208 89
imp 1320 7209
imp 7210 89
imp 7211 89
imp 258 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 326
spec 991 590 2607
spec 7221 5 7222
mp 1372 7223 2607
mp 322 7196 7224
= 740 1470
imp 7226 89
all 7227
imp 7228 89
+ 1475 112
= 17 7230
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
imp 7229 7235
imp 7236 89
imp 7237 89
imp 1468 7238
imp 7239 89
imp 7240 89
imp 258 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
imp 7249 326
spec 991 112 2607
spec 7250 1 7251
mp 1146 7252 2607
mp 326 7225 7253
mp 330 7188 7254
= 1 69
refl 59
law 7257
subst 7256 59 0 2607 7258
mp 7187 7255 7259
intro 7260
mp 7185 7186 7261
* 1222 590
* 446 1022
= 7263 7264
* 7263 193
* 7264 193
= 7266 7267
* 1187 597
* 7269 193
* 590 1222
* 7271 193
= 7270 7272
= 7269 7271
imp 7273 7274
* 1321 765
* 7276 193
= 7277 221
= 7276 5
imp 7278 7279
all 7280
spec 229 7263 2607
spec 7281 7264 7282
spec 7275 1 7283
* 7269 1
* 7271 1
= 7285 7286
* 7269 430
= 7288 1
* 69 590
* 1222 7290
* 7264 69
* 430 597
* 1187 7293
= 7294 1
* 1222 112
* 1187 127
= 7297 1
* 1022 17
* 7299 5
* 7300 446
* 7296 17
* 7302 590
= 7303 1
* 17 446
* 5 7305
* 446 597
* 17 7307
* 5 7308
+ 7306 7309
* 7271 430
= 1 7311
= 7311 1
+ 446 7307
* 5 17
* 7314 7315
* 590 765
+ 590 7317
* 7318 6321
= 7319 1
* 446 7315
* 7307 7315
+ 7321 7322
* 590 6321
* 7317 6321
+ 7324 7325
= 7326 1
+ 7306 7322
* 112 590
* 17 7329
+ 7330 7325
+ 7330 1
= 7331 7332
= 7325 1
* 17 597
* 5 7335
* 446 7336
* 112 765
* 17 7338
* 590 7339
= 7340 1
* 446 7335
* 5 7342
* 590 7338
* 17 7344
= 7345 70
= 7344 1
* 7305 597
* 7329 1
* 590 1
* 112 7350
= 7349 7351
* 2240 1
* 127 59
= 7353 7354
all 7355
spec 86 17 2607
spec 7356 446 7357
spec 7352 597 7358
* 4236 597
* 590 112
* 7361 765
* 1 765
= 7362 7363
* 1 590
= 7350 7365
spec 66 446 2607
spec 7366 17 7367
refl 7360
law 7369
subst 7364 4236 7305 7368 7370
= 1 7362
* 7361 1
* 590 335
= 7373 7374
* 5607 1
* 597 59
= 7376 7377
all 7378
spec 86 446 2607
spec 7379 17 7380
spec 7375 597 7381
subst 7372 7360 7342 7382 7370
subst 7347 7360 7348 7371 7383
subst 7347 7348 7308 7359 7384
refl 7343
law 7386
subst 7346 7342 7308 7385 7387
* 5 446
* 7389 7335
* 17 590
* 7391 1
* 17 7350
= 7392 7393
* 148 1
* 112 59
= 7395 7396
all 7397
spec 86 5 2607
spec 7398 446 7399
spec 7394 7335 7400
* 4223 7335
* 4849 7338
* 1 7338
= 7403 7404
spec 7366 5 7367
refl 7402
law 7407
subst 7405 4223 7389 7406 7408
= 1 7403
* 4849 1
* 590 70
= 7411 7412
spec 7379 5 7380
spec 7413 7335 7414
subst 7410 7402 7337 7415 7408
subst 7341 7402 7390 7409 7416
subst 7341 7390 7343 7401 7417
subst 7341 7343 7309 7388 7418
* 597 7315
* 446 7420
* 765 6321
* 590 7422
= 7423 7350
= 7422 1
* 597 17
* 5 7426
* 17 5624
= 7428 70
* 765 1
= 7430 7363
spec 66 597 2607
spec 7431 17 7432
refl 7427
law 7434
subst 7429 7426 7335 7433 7435
* 5 597
* 7437 17
* 17 765
* 7439 1
* 17 7430
= 7440 7441
spec 7398 597 7399
spec 7442 17 7443
* 5607 17
* 765 17
* 7446 112
= 7447 5958
spec 7431 5 7432
refl 7445
law 7450
subst 7448 5607 7437 7449 7451
= 1 7447
* 7446 1
* 765 70
= 7454 7455
* 798 5
* 7457 1
* 798 59
= 7458 7459
all 7460
spec 86 597 2607
spec 7461 5 7462
spec 7456 17 7463
subst 7453 7445 7420 7464 7451
subst 7425 7445 7438 7452 7465
subst 7425 7438 7427 7444 7466
subst 7425 7427 7336 7436 7467
refl 7421
law 7469
subst 7424 7420 7336 7468 7470
* 7317 1
* 590 7430
= 7472 7473
spec 7379 597 7380
spec 7474 7315 7475
subst 7334 7421 7337 7471 7476
subst 7334 7337 7309 7419 7477
refl 7328
law 7479
subst 7333 7322 7309 7478 7480
+ 1 7325
= 7326 7482
= 7324 1
* 5 4236
* 17 7361
= 7486 70
refl 7485
law 7488
subst 7487 4236 7305 7368 7489
* 7389 17
spec 7394 17 7400
* 4223 17
* 4849 112
= 7494 5958
refl 7493
law 7496
subst 7495 4223 7389 7406 7497
= 1 7494
spec 7413 17 7414
subst 7499 7493 7321 7500 7497
subst 7484 7493 7491 7498 7501
subst 7484 7491 7485 7492 7502
subst 7484 7485 7306 7490 7503
refl 7323
law 7505
subst 7483 7321 7306 7504 7506
subst 7327 7328 7310 7481 7507
* 7318 1
+ 7350 7472
= 7509 7510
+ 597 5
* 7512 1
* 597 1
+ 7514 59
= 7513 7515
all 7516
spec 80 446 2607
spec 7517 7307 7518
spec 7511 7315 7519
subst 7320 7323 7310 7508 7520
* 7314 69
* 7318 430
= 7523 7509
spec 6384 5 6385
refl 7522
law 7526
subst 7524 69 7315 7525 7527
* 1 430
= 7311 7529
= 7271 1
+ 51 597
* 446 7532
+ 51 765
* 590 7534
= 7535 1
* 446 51
+ 7537 7307
* 590 51
+ 7539 7317
+ 1 7317
= 7540 7541
spec 53 446 2607
refl 7538
law 7544
subst 7542 7537 446 7543 7545
* 590 313
+ 7539 7350
= 7547 7548
* 597 8
+ 5607 7514
= 7550 7551
all 7552
spec 74 446 2607
spec 7553 51 7554
spec 7549 597 7555
subst 7536 7538 7314 7546 7556
= 7271 7350
= 1222 1
+ 597 51
+ 1 765
= 4563 7561
spec 15 597 2607
spec 7562 51 7563
+ 765 51
= 1 7565
= 7565 1
s 2538
+ 765 0
s 7569
= 7570 193
add0 597
law 7572
refl 7568
law 7574
subst 7571 2538 597 7573 7575
addS 597 0
law 7577
subst 7567 7568 1022 7576 7578
refl 7560
law 7580
subst 7566 7560 1022 7579 7581
subst 7559 7560 7532 7564 7582
refl 7264
law 7584
subst 7558 1022 7532 7583 7585
subst 7531 7533 7314 7557 7586
refl 7292
law 7588
subst 7530 7264 7314 7587 7589
subst 7313 7522 7316 7528 7590
subst 7313 7316 7310 7521 7591
subst 7312 7292 7310 7592 7589
+ 7315 7336
* 7594 446
+ 6321 7339
* 7596 590
= 7597 1
* 7315 446
* 7336 446
+ 7599 7600
* 6321 590
* 7339 590
+ 7602 7603
= 7604 1
+ 7306 7600
+ 7330 7603
= 7607 7332
= 7603 1
* 7335 446
* 5 7610
* 7338 590
* 17 7612
= 7613 70
= 7612 1
* 597 446
* 17 7616
* 765 590
* 112 7618
= 7619 335
spec 7431 446 7432
refl 7617
law 7622
subst 7620 7616 7307 7621 7623
* 7338 1
* 112 7430
= 7625 7626
spec 7356 597 7357
spec 7627 446 7628
subst 7615 7617 7308 7624 7629
refl 7611
law 7631
subst 7614 7610 7308 7630 7632
* 7339 1
* 17 7625
= 7634 7635
spec 7398 7335 7399
spec 7636 446 7637
subst 7609 7611 7309 7633 7638
refl 7606
law 7640
subst 7608 7600 7309 7639 7641
+ 1 7603
= 7604 7643
* 6321 1
* 17 335
= 7645 7646
spec 7398 17 7399
spec 7647 446 7648
refl 7601
law 7650
subst 7644 7599 7306 7649 7651
subst 7605 7606 7310 7642 7652
* 7596 1
+ 7645 7634
= 7654 7655
+ 6338 5
* 7657 1
* 6338 1
+ 7659 59
= 7658 7660
all 7661
spec 80 7315 2607
spec 7662 7336 7663
spec 7656 446 7664
subst 7598 7601 7310 7653 7665
= 7303 7365
= 7302 1
+ 17 7335
* 7669 5
+ 112 7338
* 7671 17
= 7672 1
* 7335 5
+ 69 7674
* 7338 17
+ 430 7676
= 7677 1
+ 7315 7674
+ 6321 7676
+ 6321 1
= 7680 7681
= 7676 1
* 17 7437
* 112 7439
= 7685 1
* 7315 597
spec 7647 597 7648
* 69 597
* 430 765
= 7690 7363
refl 7689
law 7692
subst 7691 69 7315 7525 7693
= 1 7690
* 430 1
* 112 70
= 7696 7697
spec 7356 5 7357
spec 7698 597 7699
subst 7695 7689 7684 7700 7693
subst 7686 7689 7687 7694 7701
subst 7686 7687 7336 7688 7702
* 17 5607
* 112 7446
= 7705 335
refl 7704
law 7707
subst 7706 5607 7437 7449 7708
spec 7627 5 7628
subst 7683 7704 7684 7709 7710
subst 7683 7684 7336 7703 7711
refl 7679
law 7713
subst 7682 7674 7336 7712 7714
+ 1 7676
= 7677 7716
refl 7675
law 7718
subst 7717 69 7315 7525 7719
subst 7678 7679 7594 7715 7720
* 7671 1
+ 335 7625
= 7722 7723
* 3027 1
+ 4573 59
= 7725 7726
all 7727
spec 80 17 2607
spec 7728 7335 7729
spec 7724 5 7730
subst 7673 7675 7594 7721 7731
= 7302 5483
= 7296 1
* 7532 17
* 7534 112
= 7736 1
+ 6405 7426
+ 5147 5624
= 7739 1
+ 17 7426
+ 112 5624
= 7742 113
refl 7741
law 7744
subst 7743 7426 7335 7433 7745
+ 1 5624
= 7739 7747
refl 7738
law 7749
subst 7748 6405 17 6436 7750
subst 7740 7741 7669 7746 7751
* 7534 1
+ 55 7430
= 7753 7754
spec 5171 597 5172
spec 7755 17 7756
subst 7737 7738 7669 7752 7757
= 7296 5958
refl 7299
law 7760
subst 7759 1022 7532 7583 7761
subst 7734 7735 7669 7758 7762
refl 7300
law 7764
subst 7733 7299 7669 7763 7765
subst 7668 7670 7594 7732 7766
refl 7301
law 7768
subst 7667 7300 7594 7767 7769
subst 7304 7595 7310 7666 7770
subst 7304 7310 7292 7593 7771
= 1 7303
* 1321 446
s 7774
+ 7775 1
= 7776 1744
imp 7777 89
all 7778
imp 7779 89
+ 1749 7774
= 17 7781
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 7780 7786
imp 7787 89
imp 7788 89
imp 1741 7789
imp 7790 89
imp 7791 89
imp 258 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
* 1648 590
s 7801
+ 7802 1
= 7803 1811
imp 7804 89
all 7805
imp 7806 89
+ 1816 7801
= 17 7808
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
imp 7807 7813
imp 7814 89
imp 7815 89
imp 1808 7816
imp 7817 89
imp 7818 89
imp 258 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
all 7825
imp 7826 89
+ 1022 127
= 7828 1222
+ 1921 1
= 7830 1222
imp 7831 89
all 7832
imp 7833 89
imp 7834 3403
= 2774 1187
imp 7836 89
all 7837
imp 7838 89
= 4647 1085
= 169 3958
imp 7841 89
all 7842
imp 7843 89
imp 7844 297
all 7845
all 7846
s 3564
* 7848 5
s 7849
= 1046 7850
imp 7851 89
all 7852
imp 7853 89
* 1 7850
+ 7855 446
= 17 7856
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
imp 7854 7861
imp 7862 89
imp 7863 89
imp 7847 7864
imp 7865 89
imp 7866 89
imp 258 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
* 59 798
= 7876 17
imp 7877 89
imp 1146 7878
imp 7879 89
imp 7880 89
imp 4683 7881
imp 7882 89
imp 7883 89
imp 7875 7884
imp 7885 89
imp 7886 89
imp 7840 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7839 7901
imp 7902 89
imp 7835 7903
imp 7904 89
+ 1742 1
= 7906 1187
imp 7907 89
all 7908
imp 7909 89
imp 7910 3523
= 3544 1321
imp 7912 89
all 7913
imp 7914 89
+ 1085 112
= 7916 1048
s 3756
= 169 7918
imp 7919 89
all 7920
imp 7921 89
imp 7922 297
all 7923
all 7924
s 3764
* 7926 5
s 7927
= 1046 7928
imp 7929 89
all 7930
imp 7931 89
* 1 7928
+ 7933 446
= 17 7934
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
imp 7932 7939
imp 7940 89
imp 7941 89
imp 7925 7942
imp 7943 89
imp 7944 89
imp 258 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
= 637 7850
imp 7954 89
all 7955
imp 7956 89
+ 7855 127
= 17 7958
imp 7959 89
all 7960
imp 7961 89
imp 7962 89
imp 7957 7963
imp 7964 89
imp 7965 89
imp 7847 7966
imp 7967 89
imp 7968 89
imp 258 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
* 59 1036
= 7978 17
imp 7979 89
imp 1146 7980
imp 7981 89
imp 7982 89
imp 7977 7983
imp 7984 89
imp 7985 89
imp 7953 7986
imp 7987 89
imp 7988 89
imp 7917 7989
imp 7990 89
imp 7991 89
all 7992
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 7915 8003
imp 8004 89
imp 7911 8005
imp 8006 89
+ 1222 446
= 8008 1187
* 1085 597
s 8010
+ 8011 1
= 8012 4370
imp 8013 89
all 8014
imp 8015 89
+ 4375 8010
= 17 8017
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
imp 8016 8022
imp 8023 89
imp 8024 89
imp 4367 8025
imp 8026 89
imp 8027 89
imp 258 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
* 7296 1
* 8037 590
= 8038 7297
imp 7169 8039
imp 7827 8040
imp 8036 8041
imp 8009 8042
imp 8007 8043
+ 1809 1
= 8045 1321
imp 8046 89
all 8047
imp 8048 89
= 597 0
imp 8049 8050
= 3743 1648
imp 8052 89
all 8053
imp 8054 89
+ 1048 112
= 8056 2793
s 3950
= 169 8058
imp 8059 89
all 8060
imp 8061 89
imp 8062 297
all 8063
all 8064
s 3958
* 8066 5
s 8067
= 1046 8068
imp 8069 89
all 8070
imp 8071 89
* 1 8068
+ 8073 446
= 17 8074
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
imp 8072 8079
imp 8080 89
imp 8081 89
imp 8065 8082
imp 8083 89
imp 8084 89
imp 258 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
= 637 7928
imp 8094 89
all 8095
imp 8096 89
+ 7933 127
= 17 8098
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
imp 8097 8103
imp 8104 89
imp 8105 89
imp 7925 8106
imp 8107 89
imp 8108 89
imp 258 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
* 59 1179
= 8118 17
imp 8119 89
imp 1146 8120
imp 8121 89
imp 8122 89
imp 8117 8123
imp 8124 89
imp 8125 89
imp 8093 8126
imp 8127 89
imp 8128 89
imp 8057 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
imp 8055 8143
imp 8144 89
imp 8051 8145
imp 8146 89
+ 1187 590
= 8148 1321
* 1048 765
s 8150
+ 8151 1
= 8152 4512
imp 8153 89
all 8154
imp 8155 89
+ 4517 8150
= 17 8157
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
imp 8156 8162
imp 8163 89
imp 8164 89
imp 4509 8165
imp 8166 89
imp 8167 89
imp 258 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
= 740 1189
imp 8177 89
all 8178
imp 8179 89
+ 1194 112
= 17 8181
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
imp 8180 8186
imp 8187 89
imp 8188 89
imp 1186 8189
imp 8190 89
imp 8191 89
imp 258 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
= 4320 7774
imp 8200 8201
imp 4395 8202
imp 8176 8203
imp 8149 8204
imp 8147 8205
all 8206
+ 4368 1
= 8208 1648
imp 8209 89
all 8210
imp 8211 89
= 765 0
imp 8212 8213
= 3939 1085
imp 8215 89
all 8216
imp 8217 89
+ 2793 112
= 8219 3564
v n20
s 8221
= 169 8222
imp 8223 89
all 8224
imp 8225 89
imp 8226 297
all 8227
all 8228
s 7918
* 8230 5
s 8231
= 1046 8232
imp 8233 89
all 8234
imp 8235 89
* 1 8232
+ 8237 446
= 17 8238
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
imp 8236 8243
imp 8244 89
imp 8245 89
imp 8229 8246
imp 8247 89
imp 8248 89
imp 258 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
= 637 8068
imp 8258 89
all 8259
imp 8260 89
+ 8073 127
= 17 8262
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
imp 8261 8267
imp 8268 89
imp 8269 89
imp 8065 8270
imp 8271 89
imp 8272 89
imp 258 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
* 59 1084
= 8282 17
imp 8283 89
imp 1146 8284
imp 8285 89
imp 8286 89
imp 8281 8287
imp 8288 89
imp 8289 89
imp 8257 8290
imp 8291 89
imp 8292 89
imp 8220 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 8218 8307
imp 8308 89
imp 8214 8309
imp 8310 89
+ 1321 597
= 8312 1648
imp 7220 1148
imp 4537 8314
imp 6729 8315
imp 8313 8316
imp 8311 8317
all 8318
all 8319
+ 4510 1
= 8321 1085
imp 8322 89
all 8323
imp 8324 89
= 798 0
imp 8325 8326
+ 1085 1
= 8328 1048
imp 8329 89
all 8330
imp 8331 89
+ 3564 112
= 8333 3764
v n21
s 8335
= 169 8336
imp 8337 89
all 8338
imp 8339 89
imp 8340 297
all 8341
all 8342
s 8058
* 8344 5
s 8345
= 1046 8346
imp 8347 89
all 8348
imp 8349 89
* 1 8346
+ 8351 446
= 17 8352
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 8350 8357
imp 8358 89
imp 8359 89
imp 8343 8360
imp 8361 89
imp 8362 89
imp 258 8363
imp 8364 89
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
= 637 8232
imp 8372 89
all 8373
imp 8374 89
+ 8237 127
= 17 8376
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
imp 8375 8381
imp 8382 89
imp 8383 89
imp 8229 8384
imp 8385 89
imp 8386 89
imp 258 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
* 59 1047
= 8396 17
imp 8397 89
imp 1146 8398
imp 8399 89
imp 8400 89
imp 8395 8401
imp 8402 89
imp 8403 89
imp 8371 8404
imp 8405 89
imp 8406 89
imp 8334 8407
imp 8408 89
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
all 8419
imp 8420 89
imp 8332 8421
imp 8422 89
imp 8327 8423
imp 8424 89
imp 1146 7877
imp 4683 8426
imp 7875 8427
imp 7840 8428
imp 8425 8429
all 8430
all 8431
all 8432
+ 4656 1
= 8434 1048
imp 8435 89
all 8436
imp 8437 89
imp 8438 1028
+ 1048 1
= 8440 2793
imp 8441 89
all 8442
imp 8443 89
+ 3764 112
= 8445 3958
v n22
s 8447
= 169 8448
imp 8449 89
all 8450
imp 8451 89
imp 8452 297
all 8453
all 8454
s 8222
* 8456 5
s 8457
= 1046 8458
imp 8459 89
all 8460
imp 8461 89
* 1 8458
+ 8463 446
= 17 8464
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
imp 8462 8469
imp 8470 89
imp 8471 89
imp 8455 8472
imp 8473 89
imp 8474 89
imp 258 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
= 637 8346
imp 8484 89
all 8485
imp 8486 89
+ 8351 127
= 17 8488
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
imp 8487 8493
imp 8494 89
imp 8495 89
imp 8343 8496
imp 8497 89
imp 8498 89
imp 258 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
imp 8507 1152
imp 8508 89
imp 8509 89
imp 8483 8510
imp 8511 89
imp 8512 89
imp 8446 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
imp 8444 8527
imp 8528 89
imp 8439 8529
imp 8530 89
imp 7977 1252
imp 7953 8532
imp 7917 8533
imp 8531 8534
all 8535
all 8536
all 8537
all 8538
+ 7848 1
= 8540 590
imp 8541 89
all 8542
imp 8543 89
imp 8544 1028
= 1030 3564
imp 8546 89
all 8547
imp 8548 89
= 1035 7918
v n23
s 8551
= 169 8552
imp 8553 89
all 8554
imp 8555 89
imp 8556 297
all 8557
all 8558
s 8336
* 8560 5
s 8561
= 1046 8562
imp 8563 89
all 8564
imp 8565 89
* 1 8562
+ 8567 446
= 17 8568
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
imp 8566 8573
imp 8574 89
imp 8575 89
imp 8559 8576
imp 8577 89
imp 8578 89
imp 258 8579
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
imp 8587 1155
imp 8588 89
imp 8589 89
imp 8550 8590
imp 8591 89
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
all 8599
imp 8600 89
imp 8601 89
all 8602
imp 8603 89
imp 8549 8604
imp 8605 89
imp 8545 8606
imp 8607 89
= 1177 2793
imp 8093 1253
imp 8609 8610
imp 8608 8611
all 8612
all 8613
all 8614
all 8615
all 8616
spec 1262 1222 2607
spec 8617 1022 8618
spec 8539 446 8619
spec 8433 127 8620
spec 8320 7296 8621
spec 8207 7299 8622
spec 8044 5 8623
mp 7905 8624 2607
= 8008 1
= 3538 193
refl 3153
law 8628
subst 8627 3062 765 2607 8629
+ 127 597
+ 51 8631
= 1 3538
= 3538 1
+ 8631 51
+ 446 765
+ 8636 51
= 8637 1
+ 127 7532
spec 4993 597 4999
+ 127 7560
+ 446 7565
= 8642 2155
refl 8641
law 8644
subst 8643 7560 7532 7564 8645
+ 8636 1
+ 446 4563
= 8647 8648
+ 5096 1
= 8650 4994
all 8651
spec 23 127 2607
spec 8652 597 8653
spec 8649 51 8654
subst 8638 8641 8639 8646 8655
subst 8638 8639 8632 8640 8656
s 8631
= 1 8637
+ 8631 0
s 8660
+ 8636 0
s 8662
= 8663 193
add0 8631
law 8665
refl 8661
law 8667
subst 8664 8660 8631 8666 8668
addS 8631 0
law 8670
subst 8638 8661 8658 8669 8671
refl 8635
law 8673
subst 8659 8635 8658 8672 8674
spec 7562 127 7563
subst 8627 3062 8631 8676 8629
subst 8634 8658 8635 8675 8677
subst 8634 8635 8632 8657 8678
subst 8633 3153 8632 8679 8629
+ 7532 127
+ 7534 446
= 8682 1
+ 51 3062
+ 51 2348
= 8685 313
refl 8684
law 8687
subst 8686 3062 8631 8676 8688
+ 7534 1
+ 51 4563
= 8690 8691
spec 4960 597 4961
spec 8692 127 8693
subst 8683 8684 8632 8689 8694
= 8008 4906
refl 7828
law 8697
subst 8696 1022 7532 7583 8698
subst 8626 8681 8632 8695 8699
subst 8626 8632 3153 8680 8700
subst 8626 3153 1222 8630 8701
mp 7829 8625 8702
= 2338 1650
imp 8704 89
all 8705
imp 8706 89
+ 1655 590
= 17 8708
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
imp 8707 8713
imp 8714 89
imp 8715 89
imp 1647 8716
imp 8717 89
imp 8718 89
imp 258 8719
imp 8720 89
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
= 740 1087
imp 8728 89
all 8729
imp 8730 89
+ 1092 112
= 17 8732
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
imp 8731 8737
imp 8738 89
imp 8739 89
imp 1083 8740
imp 8741 89
imp 8742 89
imp 258 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
* 1085 112
s 8752
+ 8753 1
= 8754 4370
imp 8755 89
all 8756
imp 8757 89
+ 4375 8752
= 17 8759
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
imp 8758 8764
imp 8765 89
imp 8766 89
imp 4367 8767
imp 8768 89
imp 8769 89
imp 258 8770
imp 8771 89
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 8751 8778
spec 888 765 2607
spec 8779 112 8780
mp 8727 8781 2607
mp 7827 8703 8782
= 740 1650
imp 8784 89
all 8785
imp 8786 89
+ 1655 112
= 17 8788
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
imp 8787 8793
imp 8794 89
imp 8795 89
imp 1647 8796
imp 8797 89
imp 8798 89
imp 258 8799
imp 8800 89
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
all 8805
imp 8806 89
* 1648 112
s 8808
+ 8809 1
= 8810 1811
imp 8811 89
all 8812
imp 8813 89
+ 1816 8808
= 17 8815
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
imp 8814 8820
imp 8821 89
imp 8822 89
imp 1808 8823
imp 8824 89
imp 8825 89
imp 258 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
imp 8807 8834
spec 888 597 2607
spec 8835 17 8836
mp 1348 8837 2607
mp 7800 8783 8838
mp 1495 8839 2607
subst 7773 7301 7296 8840 7769
subst 7298 7301 7292 7772 8841
* 1187 1
= 7294 8843
= 3062 765
imp 4582 3523
imp 4613 7983
imp 8847 89
imp 8848 89
imp 3591 8849
imp 8850 89
imp 8851 89
imp 4589 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
all 8864
imp 8865 89
imp 4587 8866
imp 8867 89
imp 8846 8868
imp 8869 89
= 3743 798
imp 8871 89
all 8872
imp 8873 89
imp 8874 8050
= 4709 1036
imp 8876 89
all 8877
imp 8878 89
+ 1084 112
= 8880 1047
= 637 3566
imp 8882 89
all 8883
imp 8884 89
+ 3571 127
= 17 8886
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
imp 8885 8891
imp 8892 89
imp 8893 89
imp 3563 8894
imp 8895 89
imp 8896 89
imp 258 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
all 8903
imp 8904 89
imp 8905 8123
imp 8906 89
imp 8907 89
imp 3791 8908
imp 8909 89
imp 8910 89
imp 8881 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
imp 8879 8925
imp 8926 89
imp 8875 8927
imp 8928 89
= 2348 798
= 1023 1087
imp 8931 89
all 8932
imp 8933 89
+ 1092 597
= 17 8935
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
imp 8934 8940
imp 8941 89
imp 8942 89
imp 1083 8943
imp 8944 89
imp 8945 89
imp 258 8946
imp 8947 89
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
all 8952
imp 8953 89
* 335 597
= 8955 127
imp 7169 8956
imp 8727 8957
imp 8954 8958
imp 8930 8959
imp 8929 8960
= 3939 1036
imp 8962 89
all 8963
imp 8964 89
imp 8965 8213
= 4789 1179
imp 8967 89
all 8968
imp 8969 89
+ 1047 112
= 8971 1076
= 637 3766
imp 8973 89
all 8974
imp 8975 89
+ 3771 127
= 17 8977
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
imp 8976 8982
imp 8983 89
imp 8984 89
imp 3763 8985
imp 8986 89
imp 8987 89
imp 258 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
imp 8996 8287
imp 8997 89
imp 8998 89
imp 3985 8999
imp 9000 89
imp 9001 89
imp 8972 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
imp 8970 9016
imp 9017 89
imp 8966 9018
imp 9019 89
= 2927 1036
= 2774 1050
imp 9022 89
all 9023
imp 9024 89
+ 1055 765
= 17 9026
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
imp 9025 9031
imp 9032 89
imp 9033 89
imp 1045 9034
imp 9035 89
imp 9036 89
imp 258 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
all 9043
imp 9044 89
= 1147 446
imp 8200 9046
imp 1112 9047
imp 9045 9048
imp 9021 9049
imp 9020 9050
all 9051
= 8328 1179
imp 9053 89
all 9054
imp 9055 89
imp 9056 8326
+ 1179 1
= 9058 1084
imp 9059 89
all 9060
imp 9061 89
+ 1076 112
= 9063 1038
= 169 8221
imp 9065 89
all 9066
imp 9067 89
imp 9068 297
all 9069
all 9070
* 7918 5
s 9072
= 1046 9073
imp 9074 89
all 9075
imp 9076 89
* 1 9073
+ 9078 446
= 17 9079
imp 9080 89
all 9081
imp 9082 89
imp 9083 89
imp 9077 9084
imp 9085 89
imp 9086 89
imp 9071 9087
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
= 637 3960
imp 9099 89
all 9100
imp 9101 89
+ 3965 127
= 17 9103
imp 9104 89
all 9105
imp 9106 89
imp 9107 89
imp 9102 9108
imp 9109 89
imp 9110 89
imp 3957 9111
imp 9112 89
imp 9113 89
imp 258 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
imp 9122 8401
imp 9123 89
imp 9124 89
imp 9098 9125
imp 9126 89
imp 9127 89
imp 9064 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
all 9140
imp 9141 89
imp 9062 9142
imp 9143 89
imp 9057 9144
imp 9145 89
= 3077 1179
imp 7220 7877
imp 4467 9148
imp 2820 9149
imp 9147 9150
imp 9146 9151
all 9152
all 9153
= 8440 1084
imp 9155 89
all 9156
imp 9157 89
= 1036 0
imp 9158 9159
+ 1084 1
= 9161 1047
imp 9162 89
all 9163
imp 9164 89
+ 1038 112
= 9166 2785
= 169 8335
imp 9168 89
all 9169
imp 9170 89
imp 9171 297
all 9172
all 9173
* 8058 5
s 9175
= 1046 9176
imp 9177 89
all 9178
imp 9179 89
* 1 9176
+ 9181 446
= 17 9182
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
imp 9180 9187
imp 9188 89
imp 9189 89
imp 9174 9190
imp 9191 89
imp 9192 89
imp 258 9193
imp 9194 89
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
= 637 9073
imp 9202 89
all 9203
imp 9204 89
+ 9078 127
= 17 9206
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
imp 9205 9211
imp 9212 89
imp 9213 89
imp 9071 9214
imp 9215 89
imp 9216 89
imp 258 9217
imp 9218 89
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
all 9223
imp 9224 89
* 59 1076
= 9226 17
imp 9227 89
imp 1146 9228
imp 9229 89
imp 9230 89
imp 9225 9231
imp 9232 89
imp 9233 89
imp 9201 9234
imp 9235 89
imp 9236 89
imp 9167 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
imp 9165 9251
imp 9252 89
imp 9160 9253
imp 9254 89
imp 1146 7979
imp 4613 9256
imp 3591 9257
imp 4589 9258
imp 9255 9259
all 9260
all 9261
all 9262
+ 2793 1
= 9264 1047
imp 9265 89
all 9266
imp 9267 89
imp 9268 1028
+ 1047 1
= 9270 1076
imp 9271 89
all 9272
imp 9273 89
+ 2785 112
= 9275 3556
= 169 8447
imp 9277 89
all 9278
imp 9279 89
imp 9280 297
all 9281
all 9282
* 8222 5
s 9284
= 1046 9285
imp 9286 89
all 9287
imp 9288 89
* 1 9285
+ 9290 446
= 17 9291
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
imp 9289 9296
imp 9297 89
imp 9298 89
imp 9283 9299
imp 9300 89
imp 9301 89
imp 258 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
= 637 9176
imp 9311 89
all 9312
imp 9313 89
+ 9181 127
= 17 9315
imp 9316 89
all 9317
imp 9318 89
imp 9319 89
imp 9314 9320
imp 9321 89
imp 9322 89
imp 9174 9323
imp 9324 89
imp 9325 89
imp 258 9326
imp 9327 89
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
imp 9334 1152
imp 9335 89
imp 9336 89
imp 9310 9337
imp 9338 89
imp 9339 89
imp 9276 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
all 9352
imp 9353 89
imp 9274 9354
imp 9355 89
imp 9269 9356
imp 9357 89
imp 8905 1252
imp 3791 9359
imp 8881 9360
imp 9358 9361
all 9362
all 9363
all 9364
all 9365
+ 3564 1
= 9367 590
imp 9368 89
all 9369
imp 9370 89
imp 9371 1028
= 1030 1038
imp 9373 89
all 9374
imp 9375 89
= 1035 3756
= 169 8551
imp 9378 89
all 9379
imp 9380 89
imp 9381 297
all 9382
all 9383
* 8336 5
s 9385
= 1046 9386
imp 9387 89
all 9388
imp 9389 89
* 1 9386
+ 9391 446
= 17 9392
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
imp 9390 9397
imp 9398 89
imp 9399 89
imp 9384 9400
imp 9401 89
imp 9402 89
imp 258 9403
imp 9404 89
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
all 9409
imp 9410 89
imp 9411 1155
imp 9412 89
imp 9413 89
imp 9377 9414
imp 9415 89
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 9376 9428
imp 9429 89
imp 9372 9430
imp 9431 89
= 1177 1076
imp 3985 1253
imp 9433 9434
imp 9432 9435
all 9436
all 9437
all 9438
all 9439
all 9440
spec 1262 765 2607
spec 9441 597 9442
spec 9366 590 9443
spec 9263 127 9444
spec 9154 112 9445
spec 9052 17 9446
spec 8961 5 9447
mp 8870 9448 2607
mp 8845 9449 2607
mp 8727 9450 2607
mp 1348 9451 2607
mp 1495 9452 2607
refl 7291
law 9454
subst 8844 7290 112 9453 9455
subst 7295 7296 7292 8842 9456
* 5 7391
* 17 7317
* 5 9459
+ 9458 9460
= 1 7294
* 7534 9458
+ 51 798
* 112 597
* 17 9465
* 9464 9466
= 9467 1
* 51 9458
* 765 9458
+ 9469 9470
* 51 9466
* 798 9466
+ 9472 9473
= 9474 1
+ 9458 9470
+ 9466 9473
+ 9466 1
= 9477 9478
= 9473 1
* 765 7391
* 5 9481
* 798 9465
* 17 9483
= 9484 70
= 9483 1
* 17 7618
* 798 597
* 112 9488
= 9489 335
* 798 1
* 1 798
= 9491 9492
spec 66 765 2607
spec 9493 590 9494
refl 9487
law 9496
subst 9490 7618 7317 9495 9497
* 7439 590
* 112 798
* 9500 1
* 112 9491
= 9501 9502
spec 7356 765 7357
spec 9503 590 9504
* 7446 590
* 798 112
* 9507 597
* 1 597
= 9508 9509
spec 9493 17 9494
refl 9506
law 9512
subst 9510 7446 7439 9511 9513
= 1 9508
* 9507 1
* 798 335
= 9516 9517
* 1036 5
* 9519 1
* 1036 59
= 9520 9521
all 9522
spec 86 765 2607
spec 9523 17 9524
spec 9518 590 9525
subst 9515 9506 9481 9526 9513
subst 9486 9506 9499 9514 9527
subst 9486 9499 9487 9505 9528
subst 9486 9487 9459 9498 9529
refl 9482
law 9531
subst 9485 9481 9459 9530 9532
* 5 765
* 9534 7391
* 17 798
* 9536 1
* 17 9491
= 9537 9538
spec 7398 765 7399
spec 9539 7391 9540
* 5634 7391
* 798 17
* 9543 9465
* 1 9465
= 9544 9545
spec 9493 5 9494
refl 9542
law 9548
subst 9546 5634 9534 9547 9549
= 1 9544
* 9543 1
* 798 70
= 9552 9553
spec 9523 5 9524
spec 9554 7391 9555
subst 9551 9542 9470 9556 9549
subst 9480 9542 9535 9550 9557
subst 9480 9535 9482 9541 9558
subst 9480 9482 9460 9533 9559
refl 9476
law 9561
subst 9479 9470 9460 9560 9562
+ 1 9473
= 9474 9564
spec 56 9458 2607
refl 9471
law 9567
subst 9565 9469 9458 9566 9568
subst 9475 9476 9461 9563 9569
* 9464 1
+ 55 9491
= 9571 9572
spec 5171 765 5172
spec 9573 9458 9574
subst 9468 9471 9461 9570 9575
* 7534 7290
* 9464 7293
= 9578 9571
= 7293 1
* 7315 590
spec 7647 590 7648
= 7293 9509
refl 7290
law 9584
subst 9583 69 7315 7525 9585
subst 9580 9581 9458 9582 9586
refl 9577
law 9588
subst 9579 7290 9458 9587 9589
* 1 7293
= 7294 9591
= 1187 1
+ 1 798
= 4709 9594
spec 15 765 2607
spec 9595 51 9596
+ 798 51
= 1 9598
= 9598 1
+ 798 0
s 9601
= 9602 193
add0 765
law 9604
refl 7570
law 9606
subst 9603 7569 765 9605 9607
addS 765 0
law 9609
subst 9600 7570 1222 9608 9610
refl 7565
law 9612
subst 9599 7565 1222 9611 9613
subst 9593 7565 7534 9597 9614
subst 9592 1222 7534 9615 9455
subst 7295 9577 9463 9590 9616
subst 7295 9463 9461 9576 9617
subst 9462 7291 9461 9618 9455
* 7318 7315
* 597 798
+ 597 9621
* 9622 6321
= 9623 1
* 590 7315
* 7317 7315
+ 9625 9626
* 597 6321
* 9621 6321
+ 9628 9629
= 9630 1
+ 9458 9626
+ 9466 9629
= 9633 9478
= 9629 1
* 5 7439
* 590 9636
* 17 9500
* 597 9638
= 9639 1
* 590 7439
* 5 9641
* 597 9500
* 17 9643
= 9644 70
= 9643 1
* 7391 765
* 9465 1
* 112 7514
= 9648 9649
spec 7356 590 7357
spec 9650 765 9651
* 4849 765
* 597 112
* 9654 798
= 9655 9492
= 7514 9509
spec 66 590 2607
spec 9657 17 9658
refl 9653
law 9660
subst 9656 4849 7391 9659 9661
= 1 9655
* 9654 1
* 597 335
= 9664 9665
* 5634 1
* 765 59
= 9667 9668
all 9669
spec 86 590 2607
spec 9670 17 9671
spec 9666 765 9672
subst 9663 9653 9641 9673 9661
subst 9646 9653 9647 9662 9674
subst 9646 9647 9459 9652 9675
refl 9642
law 9677
subst 9645 9641 9459 9676 9678
* 5 590
* 9680 7439
* 7335 1
* 17 7514
= 9682 9683
spec 7398 590 7399
spec 9684 7439 9685
* 5580 7439
* 7426 9500
* 1 9500
= 9688 9689
spec 9657 5 9658
refl 9687
law 9692
subst 9690 5580 9680 9691 9693
= 1 9688
* 7426 1
* 597 70
= 9696 9697
spec 9670 5 9671
spec 9698 7439 9699
subst 9695 9687 9637 9700 9693
subst 9640 9687 9681 9694 9701
subst 9640 9681 9642 9686 9702
subst 9640 9642 9460 9679 9703
* 765 7315
* 590 9705
* 798 6321
* 597 9707
= 9708 7514
= 9707 1
* 5 7446
* 17 9507
= 9712 70
refl 9711
law 9714
subst 9713 7446 7439 9511 9715
* 9534 17
spec 9539 17 9540
* 5634 17
* 9543 112
= 9720 5958
refl 9719
law 9722
subst 9721 5634 9534 9547 9723
= 1 9720
spec 9554 17 9555
subst 9725 9719 9705 9726 9723
subst 9710 9719 9717 9724 9727
subst 9710 9717 9711 9718 9728
subst 9710 9711 9636 9716 9729
refl 9706
law 9731
subst 9709 9705 9636 9730 9732
* 9621 1
* 597 9491
= 9734 9735
spec 9670 765 9671
spec 9736 7315 9737
subst 9635 9706 9637 9733 9738
subst 9635 9637 9460 9704 9739
refl 9632
law 9741
subst 9634 9626 9460 9740 9742
+ 1 9629
= 9630 9744
= 9628 1
* 5 4849
* 17 9654
= 9748 70
refl 9747
law 9750
subst 9749 4849 7391 9659 9751
* 9680 17
spec 9684 17 9685
* 5580 17
* 7426 112
= 9756 5958
refl 9755
law 9758
subst 9757 5580 9680 9691 9759
= 1 9756
spec 9698 17 9699
subst 9761 9755 9625 9762 9759
subst 9746 9755 9753 9760 9763
subst 9746 9753 9747 9754 9764
subst 9746 9747 9458 9752 9765
refl 9627
law 9767
subst 9745 9625 9458 9766 9768
subst 9631 9632 9461 9743 9769
* 9622 1
+ 7514 9734
= 9771 9772
+ 765 5
* 9774 1
+ 7430 59
= 9775 9776
all 9777
spec 80 590 2607
spec 9778 7317 9779
spec 9773 7315 9780
subst 9624 9627 9461 9770 9781
* 7318 69
* 9622 430
= 9784 9771
refl 9783
law 9786
subst 9785 69 7315 7525 9787
= 7288 7529
= 7269 1
* 7534 590
* 9464 597
= 9792 1
* 51 590
+ 9794 7618
* 51 597
+ 9796 9488
= 9797 1
+ 590 7618
+ 597 9488
= 9800 3273
refl 9799
law 9802
subst 9801 7618 7317 9495 9803
+ 1 9488
= 9797 9805
spec 56 590 2607
refl 9795
law 9808
subst 9806 9794 590 9807 9809
subst 9798 9799 7318 9804 9810
spec 9573 590 9574
subst 9793 9795 7318 9811 9812
= 7269 9509
refl 7263
law 9815
subst 9814 1222 7534 9615 9816
subst 9790 9791 7318 9813 9817
* 7263 69
refl 9819
law 9820
subst 9789 7263 7318 9818 9821
subst 7289 9783 9620 9788 9822
subst 7289 9620 9461 9782 9823
subst 7289 9461 7291 9619 9824
subst 7289 7291 7292 9457 9825
subst 7287 69 193 2607 9826
mp 7268 7284 9827
mp 7265 2607 9828
intro 9829
gen 9830
mp 7183 7262 9831
intro 9832
dne 9833
mp 7180 2607 9834
intro 9835
gen 9836
mp 7177 7178 9837
intro 9838
dne 9839
mp 7175 2607 9840
intro 9841
gen 9842
mp 7171 7172 9843
intro 9844
dne 9845
mp 7173 2607 9846
intro 9847
gen 9848
mp 7171 7172 9849
intro 9850
dne 9851
mp 7145 2607 9852
intro 9853
gen 9854
mp 1310 7144 9855
intro 9856
dne 9857
mp 2090 2607 9858
intro 9859
= 646 2164
imp 2634 191
imp 1633 9862
imp 4881 191
= 25 590
imp 9865 89
all 9866
imp 9867 89
= 1177 798
imp 2374 1275
imp 9870 89
imp 9871 89
imp 9869 9872
imp 9873 89
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
imp 9868 9886
imp 9887 89
imp 9864 9888
imp 9889 89
imp 9890 191
imp 4881 9891
all 9892
spec 1300 112 2607
spec 9893 17 9894
spec 9863 5 9895
mp 1305 9896 2607
mp 1402 9897 2607
subst 2207 5 0 9898 6076
* 636 0
* 1 380
= 9900 9901
imp 1799 191
imp 1836 1772
imp 9904 89
imp 9905 89
imp 1801 9906
imp 9907 89
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
all 9918
imp 9919 89
imp 642 9920
imp 9921 89
imp 9903 9922
imp 9923 89
imp 9924 191
imp 1799 9925
= 6566 17
imp 9927 89
all 9928
imp 9929 89
imp 9930 191
= 25 848
imp 9932 89
all 9933
imp 9934 89
= 1177 1187
imp 6600 1275
imp 9937 89
imp 9938 89
imp 9936 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
imp 9935 9953
imp 9954 89
imp 9931 9955
imp 9956 89
imp 9957 191
imp 9930 9958
all 9959
spec 1300 380 2607
spec 9960 168 9961
spec 9926 1 9962
= 1795 6
imp 9964 89
all 9965
imp 9966 89
imp 4818 9967
spec 175 380 2607
spec 9968 17 9969
mp 1305 9970 2607
mp 1977 9963 9971
mp 2087 9972 2607
subst 6083 1 0 9973 6085
= 9900 1
* 0 168
= 1 7112
= 7112 1
* 0 3258
spec 49 3258 2607
= 7112 48
refl 9976
law 9982
subst 9981 168 3258 3306 9983
subst 9978 9979 0 9980 9984
subst 9977 9976 0 9985 9983
* 3260 0
mul0 3260
law 9988
* 1 0
= 9900 9990
* 380 0
refl 9992
law 9993
subst 9991 380 3260 6374 9994
subst 9975 9987 0 9989 9995
subst 9975 0 9976 9986 9996
subst 9902 0 1 9974 9997
subst 9861 0 5 9899 9998
mp 2090 2607 9999
intro 10000
mp 7135 9860 10001
intro 10002
dne 10003
intro 10004
intro 10005
gen 10006
gen 10007
gen 10008
gen 10009
mp 2096 7134 10010
intro 10011
+ 6297 1
= 10013 148
imp 10014 89
all 10015
imp 10016 89
= 2054 6297
imp 10018 89
all 10019
imp 10020 89
* 446 112
s 10022
+ 10023 1
= 10024 6505
imp 10025 89
all 10026
imp 10027 89
+ 6505 1
= 10029 5
imp 10030 89
all 10031
imp 10032 89
= 10024 5
imp 10034 89
all 10035
imp 10036 89
imp 10033 10037
imp 10028 10038
* 590 127
s 10040
+ 10041 1
= 10042 17
imp 10043 89
all 10044
imp 10045 89
= 10042 5
imp 10047 89
all 10048
imp 10049 89
imp 108 10050
imp 10046 10051
all 10052
s 148
spec 125 10054 2607
spec 10053 2088 10055
spec 10039 70 10056
+ 146 51
+ 10058 1
= 10059 6297
imp 10060 89
all 10061
imp 10062 89
= 2054 10058
imp 10064 89
all 10065
imp 10066 89
+ 10022 51
= 10024 10068
imp 10069 89
all 10070
imp 10071 89
+ 10068 1
= 10073 5
imp 10074 89
all 10075
imp 10076 89
imp 10077 10037
imp 10072 10078
+ 148 51
spec 10053 10080 10055
spec 10079 2088 10081
= 10054 10080
= 2053 1
imp 10084 10037
spec 110 10054 2607
spec 10085 10080 10086
+ 51 6327
= 1 10058
= 10058 1
+ 6327 51
= 6944 6970
spec 15 6327 2607
spec 10092 51 10093
+ 1 51
= 10058 10095
spec 6418 5 6419
refl 10080
law 10098
subst 10096 148 6327 10097 10099
subst 10090 10091 10088 10094 10100
subst 10089 10080 10088 10101 10099
s 6327
+ 6941 51
= 1 10104
= 10104 1
+ 6327 0
s 10107
+ 6941 0
s 10109
= 10110 193
add0 6327
law 10112
refl 10108
law 10114
subst 10111 10107 6327 10113 10115
addS 6327 0
law 10117
subst 10106 10108 10103 10116 10118
refl 10091
law 10120
subst 10105 10091 10103 10119 10121
= 2053 193
refl 10054
law 10124
subst 10123 148 6327 10097 10125
subst 10084 10103 10091 10122 10126
subst 10084 10091 10088 10094 10127
subst 10084 10088 10080 10102 10128
mp 10083 10087 10129
mp 10067 10082 10130
+ 146 17
+ 10132 1
= 10133 6297
imp 10134 89
all 10135
imp 10136 89
= 10059 10132
imp 10138 89
all 10139
imp 10140 89
+ 10022 112
= 10073 10142
imp 10143 89
all 10144
imp 10145 89
+ 10142 1
= 10147 5
imp 10148 89
all 10149
imp 10150 89
imp 10151 10077
imp 10146 10152
+ 10040 51
+ 10154 1
= 10155 17
imp 10156 89
all 10157
imp 10158 89
= 10155 5
imp 10160 89
all 10161
imp 10162 89
imp 108 10163
imp 10159 10164
all 10165
+ 148 5
spec 125 10080 2607
spec 10166 10167 10168
spec 10153 2088 10169
= 147 146
imp 10171 89
all 10172
imp 10173 89
+ 10022 1
= 10175 10022
imp 10176 89
all 10177
imp 10178 89
+ 10022 5
= 10073 10180
imp 10181 89
all 10182
imp 10183 89
imp 326 10184
imp 10179 10185
+ 10040 1
= 10187 10040
imp 10188 89
all 10189
imp 10190 89
+ 10040 17
+ 10192 1
+ 10040 5
= 10193 10194
imp 10195 89
all 10196
imp 10197 89
imp 108 10198
imp 10191 10199
all 10200
+ 7616 1
= 10202 112
imp 10203 89
all 10204
imp 10205 89
+ 7616 17
+ 10207 1
= 10208 135
imp 10209 89
all 10210
imp 10211 89
imp 108 10212
imp 10206 10213
all 10214
all 10215
spec 144 148 2607
spec 10216 148 10217
spec 10201 51 10218
spec 10186 5 10219
spec 92 148 2607
mp 10174 10220 10221
mp 322 10222 2607
mp 10141 10170 10223
= 10167 2088
= 10132 1
imp 10226 10151
spec 110 10167 2607
spec 10227 2088 10228
= 1 6297
= 6297 1
* 3260 5
* 4951 17
= 10233 1
+ 244 148
+ 6405 146
= 10236 1
+ 5 148
+ 17 146
= 10239 25
refl 10238
law 10241
subst 10240 148 6327 10097 10242
+ 1 146
= 10236 10244
spec 56 5 2607
refl 10235
law 10247
subst 10245 244 5 10246 10248
subst 10237 10238 6939 10243 10249
* 4951 1
+ 55 4573
= 10251 10252
spec 5171 112 5172
spec 10253 5 10254
subst 10234 10235 6939 10250 10255
= 6297 5483
refl 2088
law 10258
subst 10257 380 3260 6374 10259
subst 10231 10232 6939 10256 10260
subst 10230 2088 6939 10261 10259
+ 6327 5
spec 10092 5 10093
= 10132 42
refl 10167
law 10266
subst 10265 148 6327 10097 10267
subst 10226 10263 6939 10264 10268
subst 10226 6939 2088 10262 10269
mp 10225 10229 10270
mp 10137 10224 10271
mp 10063 10131 10272
mp 10021 10057 10273
= 10029 2240
imp 10275 89
all 10276
imp 10277 89
imp 121 10278
imp 1633 10279
* 848 17
+ 10281 1
= 10282 4223
imp 10283 89
all 10284
imp 10285 89
imp 108 10286
imp 2638 10287
all 10288
= 1023 112
imp 10290 89
all 10291
imp 10292 89
+ 7299 1
= 10294 148
imp 10295 89
all 10296
imp 10297 89
imp 108 10298
imp 10293 10299
all 10300
all 10301
spec 157 380 2607
spec 10302 17 10303
spec 10289 5 10304
spec 10280 1 10305
mp 1305 10306 2607
mp 108 10307 2607
mp 10017 10274 10308
intro 10309
intro 10310
intro 10311
gen 10312
gen 10313
gen 10314
gen 10315
mp 2065 10012 10316
intro 10317
imp 369 361
spec 206 5 2607
spec 10319 1 10320
mp 200 10321 2607
imp 1311 454
imp 132 191
imp 10324 89
imp 10323 10325
imp 10326 89
imp 10327 89
all 10328
imp 10329 89
spec 10328 1 2607
intro 2607
mp 2043 2607 10332
mp 117 2607 2607
intro 10334
dne 10335
intro 10336
mp 2044 10333 10337
intro 10338
mp 2047 10331 10339
intro 10340
mp 10330 2607 10341
intro 10342
gen 10343
mp 203 10322 10344
intro 10345
dne 10346
mp 2050 2607 10347
intro 10348
+ 1 0
= 10350 5
imp 204 10351
imp 108 1434
imp 10353 89
imp 10352 10354
imp 10355 89
spec 2048 0 2607
+ 5 0
= 10358 1
spec 214 1 2607
spec 213 5 10360
mp 204 10361 2607
mp 108 10362 2607
add0 1
law 10364
subst 10359 1 5 10363 10365
intro 10366
mp 10352 2607 10367
intro 5454
mp 10353 10368 10369
intro 10370
mp 10356 10357 10371
intro 10372
mp 2050 2607 10373
intro 10374
mp 200 10349 10375
intro 10376
dne 10377
gen 10378
gen 10379
mp 2052 10318 10380
intro 10381
s 380
+ 10383 1
= 10384 17
imp 10385 89
all 10386
imp 10387 89
imp 10388 191
= 25 380
imp 10390 89
all 10391
imp 10392 89
= 1177 848
= 1046 1923
imp 10395 89
all 10396
imp 10397 89
+ 1928 446
= 17 10399
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
imp 10398 10404
imp 10405 89
imp 10406 89
imp 1920 10407
imp 10408 89
imp 10409 89
imp 258 10410
imp 10411 89
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
all 10416
imp 10417 89
imp 10418 1275
imp 10419 89
imp 10420 89
imp 10394 10421
imp 10422 89
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
all 10430
imp 10431 89
imp 10432 89
all 10433
imp 10434 89
imp 10393 10435
imp 10436 89
imp 10389 10437
imp 10438 89
imp 10439 89
all 10440
imp 10441 89
all 10442
imp 2041 10443
all 10444
imp 322 191
= 25 0
imp 10447 89
all 10448
imp 10449 89
= 1177 0
= 1046 245
imp 10452 89
all 10453
imp 10454 89
+ 250 446
= 17 10456
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
imp 10455 10461
imp 10462 89
imp 10463 89
imp 300 10464
imp 10465 89
imp 10466 89
imp 258 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
imp 10472 89
all 10473
imp 10474 89
imp 10475 1275
imp 10476 89
imp 10477 89
imp 10451 10478
imp 10479 89
imp 10480 89
all 10481
imp 10482 89
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
all 10490
imp 10491 89
imp 10450 10492
imp 10493 89
imp 10446 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
all 10499
ind 2041
imp 326 1434
imp 216 89
all 10503
imp 10504 89
= 1436 0
imp 10475 1504
imp 10507 89
imp 10508 89
imp 10506 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
all 10515
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
all 10521
imp 10522 89
imp 10505 10523
imp 10524 89
imp 10502 10525
imp 10526 89
spec 10497 0 2607
imp 326 10527
spec 1527 0 2607
spec 10529 1 10530
mp 326 10531 6026
mp 10527 10528 10532
intro 10533
mp 10499 2607 10534
intro 10535
imp 326 1545
imp 10475 1880
imp 10538 89
imp 10539 89
imp 10506 10540
imp 10541 89
imp 10542 89
all 10543
imp 10544 89
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
imp 10505 10554
imp 10555 89
imp 10537 10556
imp 10557 89
spec 10497 51 2607
spec 1626 0 2607
subst 10558 0 1 6086 10560
mp 10558 10559 10561
intro 10562
mp 10499 2607 10563
intro 10564
mp 192 10536 10565
intro 10566
dne 10567
gen 10568
mp 10500 10501 10569
spec 198 1 2607
mp 192 10571 2607
= 1973 112
imp 10573 89
all 10574
imp 10575 89
imp 10576 191
= 113 636
imp 10578 89
all 10579
imp 10580 89
= 1312 1022
imp 2007 1406
imp 10583 89
imp 10584 89
imp 10582 10585
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
imp 10596 89
all 10597
imp 10598 89
imp 10581 10599
imp 10600 89
imp 10577 10601
imp 10602 89
imp 10603 89
all 10604
imp 10605 89
= 637 17
imp 10607 89
all 10608
imp 10609 89
imp 10610 191
= 25 127
imp 10612 89
all 10613
imp 10614 89
= 1177 597
imp 1348 1275
imp 10617 89
imp 10618 89
imp 10616 10619
imp 10620 89
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
all 10631
imp 10632 89
imp 10615 10633
imp 10634 89
imp 10611 10635
imp 10636 89
imp 10637 89
all 10638
= 1046 17
imp 10640 89
all 10641
imp 10642 89
imp 10643 191
= 25 446
imp 10645 89
all 10646
imp 10647 89
= 1177 765
imp 1675 1275
imp 10650 89
imp 10651 89
imp 10649 10652
imp 10653 89
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
all 10658
imp 10659 89
imp 10660 89
all 10661
imp 10662 89
imp 10663 89
all 10664
imp 10665 89
imp 10648 10666
imp 10667 89
imp 10644 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
spec 10673 1 2607
= 1795 127
imp 10675 89
all 10676
imp 10677 89
imp 10678 191
= 128 638
imp 10680 89
all 10681
imp 10682 89
= 1639 1222
imp 1836 2613
imp 10685 89
imp 10686 89
imp 10684 10687
imp 10688 89
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
all 10696
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
imp 10683 10701
imp 10702 89
imp 10679 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
= 1046 380
imp 10709 89
all 10710
imp 10711 89
imp 10712 191
= 1912 765
imp 1675 1951
imp 10715 89
imp 10716 89
imp 10714 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
imp 10722 89
all 10723
imp 10724 89
imp 10725 89
all 10726
imp 10727 89
imp 10728 89
all 10729
imp 10730 89
imp 2229 10731
imp 10732 89
imp 10713 10733
imp 10734 89
imp 10735 89
all 10736
imp 9890 89
all 10738
imp 10739 89
spec 10740 6 2607
= 6566 446
imp 10742 89
all 10743
imp 10744 89
imp 10745 191
= 2155 848
imp 10747 89
all 10748
imp 10749 89
= 2644 1187
imp 6600 2697
imp 10752 89
imp 10753 89
imp 10751 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
all 10760
imp 10761 89
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
imp 10750 10768
imp 10769 89
imp 10746 10770
imp 10771 89
imp 10772 89
all 10773
imp 10774 89
imp 10678 216
imp 1699 1843
imp 10777 89
imp 10778 89
imp 1836 10779
imp 10780 89
imp 10781 89
imp 10684 10782
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
all 10791
imp 10792 89
imp 10793 89
all 10794
imp 10795 89
imp 10683 10796
imp 10797 89
imp 10776 10798
imp 10799 89
spec 10773 8 2607
= 6566 5
imp 10802 89
all 10803
imp 10804 89
imp 10805 6507
= 8 848
imp 10807 89
all 10808
imp 10809 89
= 1436 1187
imp 1495 6515
imp 10812 89
imp 10813 89
imp 6600 10814
imp 10815 89
imp 10816 89
imp 10811 10817
imp 10818 89
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
imp 10828 89
all 10829
imp 10830 89
imp 10810 10831
imp 10832 89
imp 10806 10833
imp 10834 89
refl 112
law 10836
subst 5283 112 168 2607 10837
imp 4235 1306
= 1312 765
imp 1675 1381
imp 10841 89
imp 10842 89
imp 10840 10843
imp 10844 89
imp 10845 89
all 10846
imp 10847 89
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
imp 5807 10857
imp 10858 89
imp 10839 10859
imp 10860 89
= 2338 127
imp 10862 89
all 10863
imp 10864 89
imp 10865 2097
= 128 590
imp 10867 89
all 10868
imp 10869 89
= 1639 798
imp 2374 2107
imp 10872 89
imp 10873 89
imp 10871 10874
imp 10875 89
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
imp 10882 89
all 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
imp 10870 10888
imp 10889 89
imp 10866 10890
imp 10891 89
= 2338 636
imp 10893 89
all 10894
imp 10895 89
imp 10896 191
= 637 590
imp 10898 89
all 10899
imp 10900 89
= 1733 798
imp 2374 1772
imp 10903 89
imp 10904 89
imp 10902 10905
imp 10906 89
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
all 10917
imp 10918 89
imp 10901 10919
imp 10920 89
imp 10897 10921
imp 10922 89
= 6566 636
imp 10924 89
all 10925
imp 10926 89
imp 10927 10447
= 637 848
imp 10929 89
all 10930
imp 10931 89
= 1733 1187
+ 590 127
* 59 10934
= 10935 17
imp 10936 89
imp 1146 10937
imp 10938 89
imp 10939 89
imp 1769 10940
imp 10941 89
imp 10942 89
imp 6600 10943
imp 10944 89
imp 10945 89
imp 10933 10946
imp 10947 89
imp 10948 89
all 10949
imp 10950 89
imp 10951 89
all 10952
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
imp 10932 10960
imp 10961 89
imp 10928 10962
imp 10963 89
imp 10923 10964
imp 10892 10965
= 1023 446
imp 10967 89
all 10968
imp 10969 89
imp 10970 1306
= 2155 597
imp 10972 89
all 10973
imp 10974 89
= 2644 1036
imp 2669 1378
imp 10977 89
imp 10978 89
imp 1075 10979
imp 10980 89
imp 10981 89
imp 10976 10982
imp 10983 89
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
all 10994
imp 10995 89
imp 10975 10996
imp 10997 89
imp 10971 10998
imp 10999 89
= 1023 638
imp 11001 89
all 11002
imp 11003 89
imp 11004 191
= 1046 597
imp 11006 89
all 11007
imp 11008 89
= 4268 1036
imp 1075 6603
imp 11011 89
imp 11012 89
imp 11010 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
imp 11024 89
all 11025
imp 11026 89
imp 11009 11027
imp 11028 89
imp 11005 11029
imp 11030 89
= 6630 638
imp 11032 89
all 11033
imp 11034 89
imp 11035 216
= 1046 1022
imp 11037 89
all 11038
imp 11039 89
= 4268 1321
imp 4293 1843
imp 11042 89
imp 11043 89
imp 6664 11044
imp 11045 89
imp 11046 89
imp 11041 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
all 11053
imp 11054 89
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
imp 11040 11061
imp 11062 89
imp 11036 11063
imp 11064 89
imp 11031 11065
imp 11000 11066
all 11067
spec 6919 17 6920
spec 11068 5 11069
spec 10966 1 11070
mp 10861 11071 2607
mp 10735 11072 2607
subst 10835 168 112 10838 11073
mp 10800 10801 11074
intro 11075
mp 10775 2607 11076
intro 11077
gen 11078
mp 10737 10741 11079
intro 11080
dne 11081
mp 10708 2607 11082
intro 11083
gen 11084
mp 10639 10674 11085
intro 11086
dne 11087
mp 10606 2607 11088
intro 11089
gen 11090
mp 196 10572 11091
intro 11092
dne 11093
mp 10442 2607 11094
intro 11095
+ 281 1
= 11097 5
imp 11098 89
all 11099
imp 11100 89
imp 11101 1545
= 8 168
imp 11103 89
all 11104
imp 11105 89
= 1436 638
= 169 1321
imp 11108 89
all 11109
imp 11110 89
imp 11111 297
all 11112
all 11113
* 6694 5
s 11115
= 1046 11116
imp 11117 89
all 11118
imp 11119 89
* 1 11116
+ 11121 446
= 17 11122
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
imp 11120 11127
imp 11128 89
imp 11129 89
imp 11114 11130
imp 11131 89
imp 11132 89
imp 258 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
imp 11141 1880
imp 11142 89
imp 11143 89
imp 11107 11144
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
all 11150
imp 11151 89
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
all 11156
imp 11157 89
imp 11106 11158
imp 11159 89
imp 11102 11160
imp 11161 89
spec 10440 51 2607
= 10384 5
imp 11164 89
all 11165
imp 11166 89
imp 11167 1545
= 8 380
imp 11169 89
all 11170
imp 11171 89
= 1436 848
imp 10418 1880
imp 11174 89
imp 11175 89
imp 11173 11176
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
all 11182
imp 11183 89
imp 11184 89
all 11185
imp 11186 89
imp 11187 89
all 11188
imp 11189 89
imp 11172 11190
imp 11191 89
imp 11168 11192
imp 11193 89
spec 1626 6 2607
subst 11194 0 1 6086 11195
mp 11162 11163 11196
intro 11197
mp 10442 2607 11198
intro 11199
mp 192 11096 11200
intro 11201
dne 11202
gen 11203
intro 11204
gen 11205
mp 10445 10570 11206
mp 2042 10382 11207
intro 11208
= 112 17
imp 11210 89
= 17 112
imp 11212 89
imp 5587 5763
imp 710 11214
spec 210 17 2607
spec 11215 112 11216
mp 1311 11217 7144
subst 2188 17 112 2607 6125
mp 11210 2607 11219
intro 11220
mp 11213 11218 11221
+ 636 5
= 11223 446
imp 11224 6816
+ 638 17
= 11226 590
imp 11227 6865
all 11228
+ 848 17
= 11230 597
imp 4436 1306
imp 4467 1378
imp 11233 89
imp 11234 89
imp 2820 11235
imp 11236 89
imp 11237 89
imp 4443 11238
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
all 11247
imp 11248 89
imp 11249 89
all 11250
imp 11251 89
imp 4441 11252
imp 11253 89
imp 11232 11254
imp 11255 89
imp 4495 191
imp 4537 1272
imp 11258 89
imp 11259 89
imp 2820 11260
imp 11261 89
imp 11262 89
imp 4502 11263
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
imp 4500 11277
imp 11278 89
imp 11257 11279
imp 11280 89
= 6695 1022
imp 11282 89
all 11283
imp 11284 89
imp 11285 216
= 1023 1222
imp 11287 89
all 11288
imp 11289 89
= 4501 1648
imp 4537 1843
imp 11292 89
imp 11293 89
imp 6729 11294
imp 11295 89
imp 11296 89
imp 11291 11297
imp 11298 89
imp 11299 89
all 11300
imp 11301 89
imp 11302 89
all 11303
imp 11304 89
imp 11305 89
all 11306
imp 11307 89
imp 11308 89
all 11309
imp 11310 89
imp 11290 11311
imp 11312 89
imp 11286 11313
imp 11314 89
imp 11281 11315
imp 11256 11316
imp 11231 11317
all 11318
all 11319
= 1628 765
= 3544 127
imp 11322 89
all 11323
imp 11324 89
imp 11325 1306
= 128 798
imp 11327 89
all 11328
imp 11329 89
= 1639 1084
imp 3591 1702
imp 11332 89
imp 11333 89
imp 11331 11334
imp 11335 89
imp 11336 89
all 11337
imp 11338 89
imp 11339 89
all 11340
imp 11341 89
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
all 11346
imp 11347 89
imp 11330 11348
imp 11349 89
imp 11326 11350
imp 11351 89
= 3544 636
imp 11353 89
all 11354
imp 11355 89
imp 11356 191
= 637 798
imp 11358 89
all 11359
imp 11360 89
= 1733 1084
imp 3591 1772
imp 11363 89
imp 11364 89
imp 11362 11365
imp 11366 89
imp 11367 89
all 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
imp 11361 11379
imp 11380 89
imp 11357 11381
imp 11382 89
= 7830 636
imp 11384 89
all 11385
imp 11386 89
imp 11387 216
= 637 1187
imp 11389 89
all 11390
imp 11391 89
= 1733 1085
imp 7875 1846
imp 11394 89
imp 11395 89
imp 11393 11396
imp 11397 89
imp 11398 89
all 11399
imp 11400 89
imp 11401 89
all 11402
imp 11403 89
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
imp 11392 11410
imp 11411 89
imp 11388 11412
imp 11413 89
imp 11383 11414
imp 11352 11415
imp 11321 11416
all 11417
all 11418
all 11419
spec 1874 127 2607
spec 11420 112 11421
spec 11320 1 11422
spec 11229 17 11423
spec 11225 5 11424
mp 1908 11425 2607
mp 2128 11426 2607
mp 2153 11427 2607
mp 6539 2607 11428
intro 11429
gen 11430
mp 1910 11222 11431
intro 11432
dne 11433
mp 2031 2607 11434
intro 11435
= 1 18
= 13 51
= 740 112
imp 11439 89
all 11440
imp 11441 89
imp 11442 1545
= 1312 590
imp 1372 1602
imp 11445 89
imp 11446 89
imp 1214 11447
imp 11448 89
imp 11449 89
imp 11444 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
imp 4822 11464
imp 11465 89
imp 11443 11466
imp 11467 89
imp 11442 1306
imp 1214 1381
imp 11470 89
imp 11471 89
imp 11444 11472
imp 11473 89
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
imp 4822 11486
imp 11487 89
imp 11469 11488
imp 11489 89
= 637 127
imp 11491 89
all 11492
imp 11493 89
imp 11494 2097
= 1639 597
imp 1348 2107
imp 11497 89
imp 11498 89
imp 11496 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
imp 11504 89
all 11505
imp 11506 89
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
all 11511
imp 11512 89
imp 4826 11513
imp 11514 89
imp 11495 11515
imp 11516 89
imp 11494 191
imp 1348 2613
imp 11519 89
imp 11520 89
imp 11496 11521
imp 11522 89
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
all 11530
imp 11531 89
imp 11532 89
all 11533
imp 11534 89
imp 4826 11535
imp 11536 89
imp 11518 11537
imp 11538 89
imp 11539 2247
imp 11517 11540
= 1046 446
imp 11542 89
all 11543
imp 11544 89
imp 11545 1306
= 2644 765
imp 1675 10979
imp 11548 89
imp 11549 89
imp 11547 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
all 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 4836 11564
imp 11565 89
imp 11546 11566
imp 11567 89
imp 11545 191
imp 1675 2697
imp 11570 89
imp 11571 89
imp 11547 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
all 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
imp 4836 11586
imp 11587 89
imp 11569 11588
imp 11589 89
imp 11590 104
imp 11568 11591
all 11592
= 2338 112
imp 11594 89
all 11595
imp 11596 89
imp 11597 1306
= 113 590
imp 11599 89
all 11600
imp 11601 89
= 1312 798
imp 2374 1381
imp 11604 89
imp 11605 89
imp 11603 11606
imp 11607 89
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
all 11612
imp 11613 89
imp 11614 89
all 11615
imp 11616 89
imp 11617 89
all 11618
imp 11619 89
imp 11602 11620
imp 11621 89
imp 11598 11622
imp 11623 89
imp 11597 191
imp 2374 1406
imp 11626 89
imp 11627 89
imp 11603 11628
imp 11629 89
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
all 11637
imp 11638 89
imp 11639 89
all 11640
imp 11641 89
imp 11602 11642
imp 11643 89
imp 11625 11644
imp 11645 89
imp 11646 104
imp 11624 11647
all 11648
all 11649
spec 1432 17 2607
spec 11650 17 11651
spec 11593 5 11652
spec 11541 51 11653
imp 2263 2097
= 1639 127
imp 1572 2107
imp 11657 89
imp 11658 89
imp 11656 11659
imp 11660 89
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
all 11668
imp 11669 89
imp 11670 89
all 11671
imp 11672 89
imp 710 11673
imp 11674 89
imp 11655 11675
imp 11676 89
subst 11677 112 17 2607 2607
mp 11490 11654 11678
spec 1901 17 2607
mp 11468 11679 11680
subst 2207 5 51 11681 6076
= 313 51
imp 1793 191
imp 1727 11684
spec 9893 168 9894
spec 11685 1 11686
subst 5283 112 17 2607 10837
spec 92 168 2607
subst 6194 17 112 11688 11689
mp 1906 11687 11690
mp 1972 11691 2607
subst 6083 1 0 11692 6085
subst 11683 0 1 11693 5184
subst 11438 51 5 11682 11694
refl 8
law 11696
subst 11437 8 51 11695 11697
imp 6194 1545
= 1733 127
imp 1769 1602
imp 11701 89
imp 11702 89
imp 1572 11703
imp 11704 89
imp 11705 89
imp 11700 11706
imp 11707 89
imp 11708 89
all 11709
imp 11710 89
imp 11711 89
all 11712
imp 11713 89
imp 11714 89
all 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
imp 5763 11720
imp 11721 89
imp 11699 11722
imp 11723 89
= 380 193
refl 168
law 11726
subst 11725 17 112 11688 11727
spec 1901 168 2607
subst 11724 168 380 11728 11729
subst 9924 51 8 11698 11730
mp 2031 2607 11731
intro 11732
mp 11211 11436 11733
intro 11734
dne 11735
mp 2031 2607 11736
intro 11737
= 13 0
= 2 0
= 113 380
imp 11741 89
all 11742
imp 11743 89
imp 710 4818
imp 1633 11745
imp 108 2876
imp 4881 11747
all 11748
spec 125 380 2607
spec 11749 17 11750
spec 11746 168 11751
mp 1305 11752 2607
spec 102 17 2607
mp 11744 11753 11754
mp 1906 11687 11755
mp 1972 11756 2607
subst 6083 1 0 11757 6085
add0 0
law 11759
subst 11740 0 1 11758 11760
subst 11739 0 5 9899 11761
subst 11437 8 0 11762 11697
= 1795 5
imp 11764 89
all 11765
imp 11766 89
imp 11767 1434
= 8 638
imp 11769 89
all 11770
imp 11771 89
= 1436 1222
imp 1836 1504
imp 11774 89
imp 11775 89
imp 11773 11776
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
all 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
imp 11772 11790
imp 11791 89
imp 11768 11792
imp 11793 89
imp 11767 11794
spec 1527 380 2607
spec 11795 168 11796
mp 1977 11797 9971
subst 9924 0 8 11763 11798
mp 2031 2607 11799
intro 11800
mp 7135 11738 11801
intro 11802
dne 11803
intro 11804
intro 11805
gen 11806
gen 11807
gen 11808
gen 11809
mp 2037 11209 11810
intro 11811
spec 892 1 2607
= 169 17
imp 11814 89
all 11815
imp 11816 89
imp 11817 1545
= 25 17
imp 11819 89
all 11820
imp 11821 89
= 1177 446
imp 1249 1602
imp 11824 89
imp 11825 89
imp 1461 11826
imp 11827 89
imp 11828 89
imp 11823 11829
imp 11830 89
imp 11831 89
all 11832
imp 11833 89
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
all 11838
imp 11839 89
imp 11840 89
all 11841
imp 11842 89
imp 11822 11843
imp 11844 89
imp 11818 11845
imp 11846 89
* 52 51
= 11848 1
= 10358 5
= 3291 17
= 1597 5
imp 11852 11468
imp 917 11853
imp 1016 11854
imp 1016 11855
imp 11851 11856
= 2907 112
= 1046 1121
imp 11859 89
all 11860
imp 11861 89
+ 1126 446
= 17 11863
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
imp 11862 11868
imp 11869 89
imp 11870 89
imp 1119 11871
imp 11872 89
imp 11873 89
imp 258 11874
imp 11875 89
imp 11876 89
all 11877
imp 11878 89
imp 11879 89
all 11880
imp 11881 89
= 637 1121
imp 11883 89
all 11884
imp 11885 89
+ 1126 127
= 17 11887
imp 11888 89
all 11889
imp 11890 89
imp 11891 89
imp 11886 11892
imp 11893 89
imp 11894 89
imp 1119 11895
imp 11896 89
imp 11897 89
imp 258 11898
imp 11899 89
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
imp 11494 1545
imp 1699 1602
imp 11908 89
imp 11909 89
imp 1348 11910
imp 11911 89
imp 11912 89
imp 11496 11913
imp 11914 89
imp 11915 89
all 11916
imp 11917 89
imp 11918 89
all 11919
imp 11920 89
imp 11921 89
all 11922
imp 11923 89
imp 11924 89
all 11925
imp 11926 89
imp 4826 11927
imp 11928 89
imp 11907 11929
imp 11930 89
imp 1598 11931
imp 917 11932
imp 11906 11933
imp 11882 11934
imp 11858 11935
all 11936
= 2523 127
imp 11545 1545
imp 2669 1602
imp 11940 89
imp 11941 89
imp 1675 11942
imp 11943 89
imp 11944 89
imp 11547 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
all 11957
imp 11958 89
imp 4836 11959
imp 11960 89
imp 11939 11961
imp 11962 89
imp 1598 11963
imp 917 11964
imp 1495 11965
imp 1572 11966
imp 11938 11967
all 11968
all 11969
= 2338 590
imp 11971 89
all 11972
imp 11973 89
imp 11974 1545
= 1030 590
imp 11976 89
all 11977
imp 11978 89
= 1035 798
imp 1112 1602
imp 11981 89
imp 11982 89
imp 2374 11983
imp 11984 89
imp 11985 89
imp 11980 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
all 11995
imp 11996 89
imp 11997 89
all 11998
imp 11999 89
imp 11979 12000
imp 12001 89
imp 11975 12002
imp 12003 89
imp 1598 12004
imp 1146 12005
imp 1249 12006
imp 1461 12007
imp 11823 12008
all 12009
all 12010
all 12011
= 1023 597
imp 12013 89
all 12014
imp 12015 89
imp 12016 1028
= 3273 597
imp 12018 89
all 12019
imp 12020 89
= 4442 1036
imp 1075 4470
imp 12023 89
imp 12024 89
imp 12022 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
all 12037
imp 12038 89
imp 12021 12039
imp 12040 89
imp 12017 12041
imp 12042 89
imp 1251 12043
imp 1146 12044
imp 1372 12045
imp 1214 12046
imp 11444 12047
all 12048
all 12049
all 12050
all 12051
= 2774 590
imp 12053 89
all 12054
imp 12055 89
imp 12056 1028
= 1030 765
imp 12058 89
all 12059
imp 12060 89
= 1035 1179
imp 2820 1155
imp 12063 89
imp 12064 89
imp 12062 12065
imp 12066 89
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
imp 12061 12079
imp 12080 89
imp 12057 12081
imp 12082 89
imp 1251 12083
imp 1146 12084
imp 1249 12085
imp 1348 12086
imp 10616 12087
all 12088
all 12089
all 12090
all 12091
all 12092
spec 1539 5 2607
spec 12093 5 12094
spec 12052 51 12095
spec 12012 0 12096
spec 11970 1 12097
spec 11937 1 12098
spec 11857 51 12099
add0 5
law 12101
mp 11850 12100 12102
mp 847 12103 2607
mp 847 12104 2607
mp 312 12105 2607
* 6967 51
= 12107 1
spec 53 1 2607
= 12107 52
refl 11848
law 12111
subst 12110 52 1 12109 12112
subst 12108 52 1 12109 12113
mp 11849 12106 12114
mp 11847 2607 12115
intro 12116
gen 12117
mp 891 11813 12118
intro 12119
dne 12120
gen 12121
mp 1902 11812 12122
intro 12123
imp 6570 6507
imp 4293 6515
imp 12126 89
imp 12127 89
imp 6600 12128
imp 12129 89
imp 12130 89
imp 6576 12131
imp 12132 89
imp 12133 89
all 12134
imp 12135 89
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
all 12143
imp 12144 89
imp 6575 12145
imp 12146 89
imp 12125 12147
imp 12148 89
= 6294 0
imp 6634 12150
+ 597 590
* 59 12152
= 12153 17
imp 12154 89
imp 1146 12155
imp 12156 89
imp 12157 89
imp 4395 12158
imp 12159 89
imp 12160 89
imp 6664 12161
imp 12162 89
imp 12163 89
imp 6640 12164
imp 12165 89
imp 12166 89
all 12167
imp 12168 89
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
imp 6639 12178
imp 12179 89
imp 12151 12180
imp 12181 89
imp 11285 10506
+ 765 597
* 59 12184
= 12185 17
imp 12186 89
imp 1146 12187
imp 12188 89
imp 12189 89
imp 4537 12190
imp 12191 89
imp 12192 89
imp 6729 12193
imp 12194 89
imp 12195 89
imp 11291 12196
imp 12197 89
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
all 12205
imp 12206 89
imp 12207 89
all 12208
imp 12209 89
imp 11290 12210
imp 12211 89
imp 12183 12212
imp 12213 89
* 638 1
* 1120 12215
* 12216 1436
= 12217 7299
s 7296
+ 12219 1
= 12220 11116
imp 12221 89
all 12222
imp 12223 89
+ 11121 7296
= 17 12225
imp 12226 89
all 12227
imp 12228 89
imp 12229 89
imp 12224 12230
imp 12231 89
imp 12232 89
imp 11114 12233
imp 12234 89
imp 12235 89
imp 258 12236
imp 12237 89
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
all 12242
imp 12243 89
s 7297
+ 12245 1
= 12246 1923
imp 12247 89
all 12248
imp 12249 89
+ 1928 7297
= 17 12251
imp 12252 89
all 12253
imp 12254 89
imp 12255 89
imp 12250 12256
imp 12257 89
imp 12258 89
imp 1920 12259
imp 12260 89
imp 12261 89
imp 258 12262
imp 12263 89
imp 12264 89
all 12265
imp 12266 89
imp 12267 89
all 12268
imp 12269 89
+ 848 638
= 12271 1022
+ 1022 848
= 12273 1222
= 740 1923
imp 12275 89
all 12276
imp 12277 89
+ 1928 112
= 17 12279
imp 12280 89
all 12281
imp 12282 89
imp 12283 89
imp 12278 12284
imp 12285 89
imp 12286 89
imp 1920 12287
imp 12288 89
imp 12289 89
imp 258 12290
imp 12291 89
imp 12292 89
all 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
* 7299 1
* 12299 1837
= 12300 7296
= 1837 0
imp 7834 12302
+ 798 765
* 59 12304
= 12305 17
imp 12306 89
imp 1146 12307
imp 12308 89
imp 12309 89
imp 4683 12310
imp 12311 89
imp 12312 89
imp 7875 12313
imp 12314 89
imp 12315 89
imp 7840 12316
imp 12317 89
imp 12318 89
all 12319
imp 12320 89
imp 12321 89
all 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
imp 12327 89
all 12328
imp 12329 89
imp 7839 12330
imp 12331 89
imp 12303 12332
imp 12333 89
imp 12301 12334
imp 12298 12335
imp 7800 12336
imp 7827 12337
imp 12274 12338
+ 1222 1022
= 12340 1187
= 740 1744
imp 12342 89
all 12343
imp 12344 89
+ 1749 112
= 17 12346
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
imp 12345 12351
imp 12352 89
imp 12353 89
imp 1741 12354
imp 12355 89
imp 12356 89
imp 258 12357
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
imp 12362 89
all 12363
imp 12364 89
= 6510 7297
= 6509 0
imp 7910 12367
+ 1036 798
* 59 12369
= 12370 17
imp 12371 89
imp 1146 12372
imp 12373 89
imp 12374 89
imp 7977 12375
imp 12376 89
imp 12377 89
imp 7953 12378
imp 12379 89
imp 12380 89
imp 7917 12381
imp 12382 89
imp 12383 89
all 12384
imp 12385 89
imp 12386 89
all 12387
imp 12388 89
imp 12389 89
all 12390
imp 12391 89
imp 12392 89
all 12393
imp 12394 89
imp 7915 12395
imp 12396 89
imp 12368 12397
imp 12398 89
imp 12366 12399
imp 12365 12400
imp 4293 12401
imp 8036 12402
imp 12341 12403
all 12404
+ 1187 1222
= 12406 1321
= 740 1811
imp 12408 89
all 12409
imp 12410 89
+ 1816 112
= 17 12412
imp 12413 89
all 12414
imp 12415 89
imp 12416 89
imp 12411 12417
imp 12418 89
imp 12419 89
imp 1808 12420
imp 12421 89
imp 12422 89
imp 258 12423
imp 12424 89
imp 12425 89
all 12426
imp 12427 89
imp 12428 89
all 12429
imp 12430 89
= 12152 0
imp 8049 12432
+ 1179 1036
* 59 12434
= 12435 17
imp 12436 89
imp 1146 12437
imp 12438 89
imp 12439 89
imp 8117 12440
imp 12441 89
imp 12442 89
imp 8093 12443
imp 12444 89
imp 12445 89
imp 8057 12446
imp 12447 89
imp 12448 89
all 12449
imp 12450 89
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
all 12455
imp 12456 89
imp 12457 89
all 12458
imp 12459 89
imp 8055 12460
imp 12461 89
imp 12433 12462
imp 12463 89
imp 12154 12464
imp 12431 12465
imp 4395 12466
imp 6664 12467
imp 12407 12468
all 12469
all 12470
= 12184 0
imp 8212 12472
+ 1084 1179
* 59 12474
= 12475 17
imp 12476 89
imp 1146 12477
imp 12478 89
imp 12479 89
imp 8281 12480
imp 12481 89
imp 12482 89
imp 8257 12483
imp 12484 89
imp 12485 89
imp 8220 12486
imp 12487 89
imp 12488 89
all 12489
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
imp 8218 12500
imp 12501 89
imp 12473 12502
imp 12503 89
imp 12186 12504
imp 1146 12505
imp 4537 12506
imp 6729 12507
imp 11291 12508
all 12509
all 12510
all 12511
imp 8325 1028
imp 8395 1152
imp 12514 89
imp 12515 89
imp 8371 12516
imp 12517 89
imp 12518 89
imp 8334 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
all 12525
imp 12526 89
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
all 12531
imp 12532 89
imp 8332 12533
imp 12534 89
imp 12513 12535
imp 12536 89
imp 1251 12537
imp 1146 12538
imp 4683 12539
imp 7875 12540
imp 7840 12541
all 12542
all 12543
all 12544
all 12545
= 1177 1048
= 8434 590
imp 12548 89
all 12549
imp 12550 89
imp 12551 1028
= 1030 2793
imp 12553 89
all 12554
imp 12555 89
= 1035 3958
imp 8483 1155
imp 12558 89
imp 12559 89
imp 12557 12560
imp 12561 89
imp 12562 89
all 12563
imp 12564 89
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
all 12569
imp 12570 89
imp 12571 89
all 12572
imp 12573 89
imp 12556 12574
imp 12575 89
imp 12552 12576
imp 12577 89
imp 1251 12578
imp 1146 12579
imp 1249 12580
imp 7953 12581
imp 12547 12582
all 12583
all 12584
all 12585
all 12586
all 12587
spec 1539 1022 2607
spec 12588 848 12589
spec 12546 1436 12590
spec 12512 638 12591
spec 12471 7299 12592
spec 12405 1120 12593
spec 12339 12215 12594
= 12273 1
+ 848 446
s 12597
+ 1022 590
s 12599
= 12600 193
refl 12598
law 12602
subst 12601 12597 597 2607 12603
+ 446 590
+ 51 12605
+ 51 12606
= 1 12600
= 12600 1
+ 12606 51
+ 590 597
+ 51 12611
+ 12612 51
= 12613 1
+ 12605 51
+ 51 12615
+ 12611 51
+ 51 12617
= 12618 313
= 12617 1
+ 51 590
+ 446 12621
spec 3271 590 3278
+ 446 3211
+ 590 7560
= 12625 1030
+ 1 597
= 3273 12627
spec 15 590 2607
spec 12628 51 12629
refl 12624
law 12631
subst 12626 3211 12621 12630 12632
+ 12611 1
+ 590 3273
= 12634 12635
+ 7512 1
= 12637 3272
all 12638
spec 23 446 2607
spec 12639 590 12640
spec 12636 51 12641
subst 12620 12624 12622 12633 12642
subst 12620 12622 12606 12623 12643
refl 12616
law 12645
subst 12619 12615 12606 12644 12646
+ 12612 1
+ 51 12634
= 12648 12649
spec 4960 12605 4961
spec 12650 51 12651
subst 12614 12616 12607 12647 12652
s 12606
= 1 12613
+ 12606 0
s 12656
+ 12612 0
s 12658
= 12659 193
add0 12606
law 12661
refl 12657
law 12663
subst 12660 12656 12606 12662 12664
addS 12606 0
law 12666
subst 12614 12657 12654 12665 12667
refl 12610
law 12669
subst 12655 12610 12654 12668 12670
= 12599 1
+ 12621 446
+ 7532 590
= 12674 1
+ 51 6509
+ 51 12152
= 12677 313
spec 12628 446 12629
refl 12676
law 12680
subst 12678 6509 12605 12679 12681
+ 7532 1
+ 51 3273
= 12683 12684
spec 4960 590 4961
spec 12685 446 12686
subst 12675 12676 12606 12682 12687
= 12599 3214
= 1022 1
= 1 7560
= 7560 1
+ 590 0
s 12693
= 7568 193
add0 590
law 12696
refl 12694
law 12698
subst 12695 12693 590 12697 12699
addS 590 0
law 12701
subst 12692 12694 848 12700 12702
refl 3211
law 12704
subst 12691 3211 848 12703 12705
subst 12690 3211 12621 12630 12706
refl 12597
law 12708
subst 12689 848 12621 12707 12709
subst 12672 12673 12606 12688 12710
subst 12601 12597 12606 12711 12603
subst 12609 12654 12610 12671 12712
subst 12609 12610 12607 12653 12713
subst 12608 12598 12607 12714 12603
+ 12621 3197
+ 7532 12621
= 12717 1
+ 590 3197
+ 51 12719
+ 597 12621
+ 51 12721
= 12722 313
= 12721 1
+ 597 313
= 12725 12684
+ 765 8
+ 5 4563
= 12727 12728
all 12729
spec 34 590 2607
spec 12730 51 12731
spec 12726 446 12732
subst 12724 12676 12606 12682 12733
refl 12720
law 12735
subst 12723 12719 12606 12734 12736
spec 12685 3197 12686
subst 12718 12720 12607 12737 12738
+ 12621 638
+ 7532 848
= 12741 12683
= 848 1
= 1 3211
= 3211 1
= 12694 193
add0 446
law 12747
refl 4972
law 12749
subst 12746 4971 446 12748 12750
addS 446 0
law 12752
subst 12745 4972 638 12751 12753
refl 3209
law 12755
subst 12744 3209 638 12754 12756
subst 12743 3209 3197 3217 12757
refl 12740
law 12759
subst 12742 638 3197 12758 12760
+ 1 848
= 12273 12762
refl 12271
law 12764
subst 12763 848 12621 12707 12765
subst 12596 12740 12716 12761 12766
subst 12596 12716 12607 12739 12767
subst 12596 12607 12598 12715 12768
subst 12596 12598 1022 12604 12769
mp 12272 12595 12770
mp 7800 12771 8838
* 1321 112
s 12773
+ 12774 1
= 12775 1744
imp 12776 89
all 12777
imp 12778 89
+ 1749 12773
= 17 12780
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
imp 12779 12785
imp 12786 89
imp 12787 89
imp 1741 12788
imp 12789 89
imp 12790 89
imp 258 12791
imp 12792 89
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 7220 12799
spec 888 590 2607
spec 12800 5 12801
mp 1372 12802 2607
mp 12270 12772 12803
* 1187 112
s 12805
+ 12806 1
= 12807 1923
imp 12808 89
all 12809
imp 12810 89
+ 1928 12805
= 17 12812
imp 12813 89
all 12814
imp 12815 89
imp 12816 89
imp 12811 12817
imp 12818 89
imp 12819 89
imp 1920 12820
imp 12821 89
imp 12822 89
imp 258 12823
imp 12824 89
imp 12825 89
all 12826
imp 12827 89
imp 12828 89
all 12829
imp 12830 89
imp 8200 12831
spec 888 446 2607
spec 12832 1 12833
mp 7169 12834 2607
mp 12244 12804 12835
* 7299 1120
* 12837 1837
= 12838 1
* 5 12215
* 12840 127
* 848 12841
* 1120 1
* 12843 112
* 638 12844
+ 12842 12845
* 17 1120
* 12847 446
* 1022 12848
* 7300 127
* 848 12850
+ 12849 12851
= 12852 1
* 638 17
+ 10281 12854
* 1022 112
* 848 112
+ 12856 12857
= 12858 6298
= 1 765
= 1 12599
subst 12861 12597 597 2607 12709
refl 597
law 12863
subst 12860 597 12597 12862 12864
= 12858 1
+ 7305 7391
+ 17 12867
+ 17 12868
* 12598 17
* 12600 112
= 1 12871
= 12871 1
* 12607 17
+ 51 12612
* 12875 112
= 12876 1
* 12606 17
+ 6405 12878
* 12612 112
+ 5147 12880
= 12881 1
+ 17 12878
+ 112 12880
= 12884 113
= 12880 1
* 12605 17
+ 6405 12887
* 12611 112
+ 5147 12889
= 12890 1
+ 17 12887
+ 112 12889
= 12893 113
= 12889 1
+ 4236 4849
+ 7361 9654
= 12897 1
+ 7305 4849
+ 7329 9654
+ 7329 1
= 12900 12901
refl 12899
law 12903
subst 12902 4849 7391 9659 12904
+ 1 9654
= 12897 12906
refl 12896
law 12908
subst 12907 4236 7305 7368 12909
subst 12898 12899 12867 12905 12910
* 12611 1
+ 7350 7514
= 12912 12913
spec 7517 590 7518
spec 12914 17 12915
subst 12895 12896 12867 12911 12916
refl 12892
law 12918
subst 12894 12887 12867 12917 12919
+ 1 12889
= 12890 12921
refl 12888
law 12923
subst 12922 6405 17 6436 12924
subst 12891 12892 12868 12920 12925
* 12612 1
+ 55 12912
= 12927 12928
spec 5171 12605 5172
spec 12929 17 12930
subst 12886 12888 12868 12926 12931
refl 12883
law 12933
subst 12885 12878 12868 12932 12934
+ 1 12880
= 12881 12936
refl 12879
law 12938
subst 12937 6405 17 6436 12939
subst 12882 12883 12869 12935 12940
* 12875 1
+ 55 12927
= 12942 12943
spec 5171 12606 5172
spec 12944 17 12945
subst 12877 12879 12869 12941 12946
= 12871 5958
refl 12870
law 12949
subst 12948 12598 12607 12714 12950
subst 12873 12874 12869 12947 12951
subst 12872 12870 12869 12952 12950
+ 17 7391
+ 17 7305
+ 12954 12955
+ 112 9465
+ 112 7329
+ 12957 12958
= 12959 1
+ 7391 12955
+ 17 12961
+ 9465 12958
+ 112 12963
= 12964 113
= 12963 1
+ 7391 7305
+ 17 12967
+ 9465 7329
+ 112 12969
= 12970 113
+ 9465 1
+ 1 9465
= 12972 12973
spec 15 7391 2607
spec 12974 7305 12975
refl 12968
law 12977
subst 12971 12967 12867 12976 12978
+ 9465 113
+ 112 12972
= 12980 12981
* 127 765
+ 12983 8
+ 12983 1
+ 5 12985
= 12984 12986
all 12987
spec 34 7391 2607
spec 12988 17 12989
spec 12982 7305 12990
subst 12966 12968 12868 12979 12991
refl 12962
law 12993
subst 12965 12961 12868 12992 12994
+ 12957 1
= 12996 12981
spec 3226 7391 3227
spec 12997 12955 12998
subst 12960 12962 12869 12995 12999
+ 12954 12854
+ 12957 12857
= 13002 12996
= 12857 1
* 3197 17
* 12621 112
= 13006 1
+ 6405 4236
+ 5147 7361
= 13009 1
+ 17 4236
+ 112 7361
= 13012 113
refl 13011
law 13014
subst 13013 4236 7305 7368 13015
+ 1 7361
= 13009 13017
refl 13008
law 13019
subst 13018 6405 17 6436 13020
subst 13010 13011 12955 13016 13021
* 12621 1
+ 55 7350
= 13023 13024
spec 5171 446 5172
spec 13025 17 13026
subst 13007 13008 12955 13022 13027
= 12857 5958
refl 12854
law 13030
subst 13029 638 3197 12758 13031
subst 13004 13005 12955 13028 13032
refl 13001
law 13034
subst 13003 12854 12955 13033 13035
+ 1 12857
= 12858 13037
= 12856 1
* 12621 17
* 7532 112
= 13041 1
+ 6405 4849
+ 5147 9654
= 13044 1
+ 17 4849
+ 112 9654
= 13047 113
refl 13046
law 13049
subst 13048 4849 7391 9659 13050
= 13044 12906
refl 13043
law 13053
subst 13052 6405 17 6436 13054
subst 13045 13046 12954 13051 13055
* 7532 1
+ 55 7514
= 13057 13058
spec 5171 590 5172
spec 13059 17 13060
subst 13042 13043 12954 13056 13061
= 12856 5958
refl 10281
law 13064
subst 13063 848 12621 12707 13065
subst 13039 13040 12954 13062 13066
refl 12855
law 13068
subst 13038 10281 12954 13067 13069
subst 12866 13001 12956 13036 13070
subst 12866 12956 12869 13000 13071
subst 12866 12869 12870 12953 13072
subst 12859 12597 597 12865 13073
* 1022 1
+ 13075 12851
= 13076 12858
= 1 12848
+ 590 638
= 13079 597
imp 4582 3403
imp 4613 7881
imp 13082 89
imp 13083 89
imp 3591 13084
imp 13085 89
imp 13086 89
imp 4589 13087
imp 13088 89
imp 13089 89
all 13090
imp 13091 89
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
imp 4587 13101
imp 13102 89
imp 13081 13103
imp 13104 89
+ 597 848
= 13106 765
* 70 446
= 13108 112
imp 12298 13109
imp 1348 13110
imp 8727 13111
imp 13107 13112
imp 13105 13113
imp 8874 3523
imp 8905 7983
imp 13116 89
imp 13117 89
imp 3791 13118
imp 13119 89
imp 13120 89
imp 8881 13121
imp 13122 89
imp 13123 89
all 13124
imp 13125 89
imp 13126 89
all 13127
imp 13128 89
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
all 13133
imp 13134 89
imp 8879 13135
imp 13136 89
imp 13115 13137
imp 13138 89
+ 765 1022
= 13140 798
= 2099 127
imp 12365 13142
imp 2669 13143
imp 8954 13144
imp 13141 13145
imp 13139 13146
all 13147
imp 8965 8050
imp 8996 8123
imp 13150 89
imp 13151 89
imp 3985 13152
imp 13153 89
imp 13154 89
imp 8972 13155
imp 13156 89
imp 13157 89
all 13158
imp 13159 89
imp 13160 89
all 13161
imp 13162 89
imp 13163 89
all 13164
imp 13165 89
imp 13166 89
all 13167
imp 13168 89
imp 8970 13169
imp 13170 89
imp 13149 13171
imp 13172 89
+ 798 1222
= 13174 1036
imp 12431 4321
imp 1112 13176
imp 1075 13177
imp 13175 13178
imp 13173 13179
all 13180
all 13181
imp 9056 8213
imp 9122 8287
imp 13184 89
imp 13185 89
imp 9098 13186
imp 13187 89
imp 13188 89
imp 9064 13189
imp 13190 89
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
all 13195
imp 13196 89
imp 13197 89
all 13198
imp 13199 89
imp 13200 89
all 13201
imp 13202 89
imp 9062 13203
imp 13204 89
imp 13183 13205
imp 13206 89
imp 1146 1148
imp 4467 13208
imp 2820 13209
imp 4443 13210
imp 13207 13211
all 13212
all 13213
all 13214
imp 9158 1028
imp 9225 1152
imp 13217 89
imp 13218 89
imp 9201 13219
imp 13220 89
imp 13221 89
imp 9167 13222
imp 13223 89
imp 13224 89
all 13225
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
imp 9165 13236
imp 13237 89
imp 13216 13238
imp 13239 89
imp 4613 1252
imp 3591 13241
imp 4589 13242
imp 13240 13243
all 13244
all 13245
all 13246
all 13247
= 9264 590
imp 13249 89
all 13250
imp 13251 89
imp 13252 1028
= 1030 1076
imp 13254 89
all 13255
imp 13256 89
= 1035 3556
imp 9310 1155
imp 13259 89
imp 13260 89
imp 13258 13261
imp 13262 89
imp 13263 89
all 13264
imp 13265 89
imp 13266 89
all 13267
imp 13268 89
imp 13269 89
all 13270
imp 13271 89
imp 13272 89
all 13273
imp 13274 89
imp 13257 13275
imp 13276 89
imp 13253 13277
imp 13278 89
= 1177 1047
imp 3791 1253
imp 13280 13281
imp 13279 13282
all 13283
all 13284
all 13285
all 13286
all 13287
spec 1262 597 2607
spec 13288 590 13289
spec 13248 127 13290
spec 13215 638 13291
spec 13182 17 13292
spec 13148 5 13293
spec 13114 12215 13294
mp 4491 13295 2607
= 13106 1
subst 12861 12597 12606 12711 12709
= 13106 3273
refl 13079
law 13300
subst 13299 638 3197 12758 13301
subst 13297 12719 12606 12734 13302
subst 13297 12606 12597 13298 13303
subst 13297 12597 597 2607 13304
mp 13080 13296 13305
mp 1348 13306 2607
mp 1372 13307 2607
mp 12244 13308 12835
refl 12841
law 13310
subst 13078 12841 17 13309 13311
* 848 1
+ 12856 13313
= 13314 12858
= 1 12850
= 12597 597
imp 4495 4318
imp 4537 4325
imp 13319 89
imp 13320 89
imp 2820 13321
imp 13322 89
imp 13323 89
imp 4502 13324
imp 13325 89
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
all 13330
imp 13331 89
imp 13332 89
all 13333
imp 13334 89
imp 13335 89
all 13336
imp 13337 89
imp 4500 13338
imp 13339 89
imp 13318 13340
imp 13341 89
imp 4641 1028
imp 4683 1152
imp 13344 89
imp 13345 89
imp 3591 13346
imp 13347 89
imp 13348 89
imp 4648 13349
imp 13350 89
imp 13351 89
all 13352
imp 13353 89
imp 13354 89
all 13355
imp 13356 89
imp 13357 89
all 13358
imp 13359 89
imp 13360 89
all 13361
imp 13362 89
imp 4646 13363
imp 13364 89
imp 13343 13365
imp 13366 89
= 12599 765
* 12299 127
= 13369 112
imp 8200 13370
imp 7800 13371
imp 8727 13372
imp 13368 13373
imp 13367 13374
= 3743 1187
imp 13376 89
all 13377
imp 13378 89
imp 13379 3403
= 3544 1036
imp 13381 89
all 13382
imp 13383 89
= 7916 1047
imp 7977 7881
imp 13386 89
imp 13387 89
imp 3791 13388
imp 13389 89
imp 13390 89
imp 13385 13391
imp 13392 89
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
all 13397
imp 13398 89
imp 13399 89
all 13400
imp 13401 89
imp 13402 89
all 13403
imp 13404 89
imp 13384 13405
imp 13406 89
imp 13380 13407
imp 13408 89
+ 1222 597
= 13410 798
= 1373 127
imp 7220 13412
imp 4293 13413
imp 8954 13414
imp 13411 13415
imp 13409 13416
all 13417
= 3939 1321
imp 13419 89
all 13420
imp 13421 89
imp 13422 3523
= 3743 1179
imp 13424 89
all 13425
imp 13426 89
= 8056 1076
imp 8117 7983
imp 13429 89
imp 13430 89
imp 3985 13431
imp 13432 89
imp 13433 89
imp 13428 13434
imp 13435 89
imp 13436 89
all 13437
imp 13438 89
imp 13439 89
all 13440
imp 13441 89
imp 13442 89
all 13443
imp 13444 89
imp 13445 89
all 13446
imp 13447 89
imp 13427 13448
imp 13449 89
imp 13423 13450
imp 13451 89
+ 1187 765
= 13453 1036
imp 8807 2100
imp 4395 13455
imp 1075 13456
imp 13454 13457
imp 13452 13458
all 13459
all 13460
= 8328 1648
imp 13462 89
all 13463
imp 13464 89
imp 13465 8050
= 3939 1084
imp 13467 89
all 13468
imp 13469 89
= 8219 1038
imp 8281 8123
imp 13472 89
imp 13473 89
imp 9098 13474
imp 13475 89
imp 13476 89
imp 13471 13477
imp 13478 89
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
all 13483
imp 13484 89
imp 13485 89
all 13486
imp 13487 89
imp 13488 89
all 13489
imp 13490 89
imp 13470 13491
imp 13492 89
imp 13466 13493
imp 13494 89
imp 1146 4321
imp 4537 13496
imp 2820 13497
imp 4502 13498
imp 13495 13499
all 13500
all 13501
all 13502
= 8440 1085
imp 13504 89
all 13505
imp 13506 89
imp 13507 1028
= 8328 1047
imp 13509 89
all 13510
imp 13511 89
= 8333 2785
imp 9201 12516
imp 13514 89
imp 13515 89
imp 13513 13516
imp 13517 89
imp 13518 89
all 13519
imp 13520 89
imp 13521 89
all 13522
imp 13523 89
imp 13524 89
all 13525
imp 13526 89
imp 13527 89
all 13528
imp 13529 89
imp 13512 13530
imp 13531 89
imp 13508 13532
imp 13533 89
imp 4683 1252
imp 3591 13535
imp 4648 13536
imp 13534 13537
all 13538
all 13539
all 13540
all 13541
spec 13288 848 13289
spec 13542 112 13543
spec 13503 446 13544
spec 13461 17 13545
spec 13418 1120 13546
spec 13375 1 13547
mp 13342 13548 2607
mp 13317 13549 2607
mp 1348 13550 2607
mp 12270 13551 12803
mp 7169 13552 2607
refl 12844
law 13554
subst 13316 12844 17 13553 13555
subst 13315 17 12844 13556 13069
subst 13077 17 12841 13312 13557
subst 12853 12855 7299 13074 13558
* 1 6327
* 112 446
* 5 13561
* 1 13562
* 446 590
* 112 13564
* 5 13565
* 1 13566
* 5 7329
* 1 13568
* 5 127
* 1 13570
* 127 446
* 5 13572
* 1 13573
* 127 13564
* 5 13575
* 1 13576
* 127 590
* 5 13578
* 1 13579
+ 13577 13580
+ 13574 13581
+ 13571 13582
+ 13569 13583
+ 13567 13584
+ 13563 13585
+ 13560 13586
= 1 12852
+ 13567 13569
+ 13563 13589
+ 13560 13590
+ 13583 13591
* 17 13564
* 5 13593
* 590 597
* 446 13595
* 17 13596
* 5 13597
+ 13598 7309
+ 13594 13599
+ 7306 13600
* 5 6941
* 17 13578
* 5 13603
* 127 13595
* 17 13605
* 5 13606
* 127 597
* 17 13608
* 5 13609
+ 13607 13610
+ 13604 13611
+ 13602 13612
+ 13601 13613
= 13614 1
+ 13569 13582
+ 13567 13616
+ 13563 13617
+ 13560 13618
+ 13571 13619
+ 13610 13600
+ 13607 13621
+ 13604 13622
+ 13602 13623
+ 7306 13624
= 13625 1
+ 13571 13618
+ 13560 13627
+ 7306 13623
+ 13602 13629
+ 13602 1
= 13630 13631
= 13629 1
+ 13571 13617
+ 13563 13634
+ 7306 13622
+ 13604 13636
+ 13604 1
= 13637 13638
= 13636 1
+ 13571 13616
+ 13567 13641
+ 7306 13621
+ 13607 13643
+ 13607 1
= 13644 13645
+ 13610 1
+ 7306 13647
+ 7306 1
+ 13610 13649
= 13648 13650
+ 7330 8
+ 5 7332
= 13652 13653
all 13654
spec 34 13571 2607
spec 13655 13569 13656
spec 13651 13582 13657
refl 13642
law 13659
subst 13646 13641 13584 13658 13660
+ 7306 13645
+ 13607 13649
= 13662 13663
spec 13655 13567 13656
spec 13664 13616 13665
subst 13640 13642 13585 13661 13666
refl 13635
law 13668
subst 13639 13634 13585 13667 13669
+ 7306 13638
+ 13604 13649
= 13671 13672
spec 13655 13563 13656
spec 13673 13617 13674
subst 13633 13635 13586 13670 13675
refl 13628
law 13677
subst 13632 13627 13586 13676 13678
+ 7306 13631
+ 13602 13649
= 13680 13681
spec 13655 13560 13656
spec 13682 13618 13683
subst 13626 13628 13587 13679 13684
+ 13582 13591
+ 13571 13686
+ 13600 13613
+ 7306 13688
= 13689 13649
= 13688 1
+ 13569 13581
+ 13567 13692
+ 13563 13693
+ 13560 13694
+ 13574 13695
+ 13610 13599
+ 13607 13697
+ 13604 13698
+ 13602 13699
+ 13594 13700
= 13701 1
+ 13574 13694
+ 13560 13703
+ 13594 13699
+ 13602 13705
= 13706 13631
= 13705 1
+ 13574 13693
+ 13563 13709
+ 13594 13698
+ 13604 13711
= 13712 13638
= 13711 1
+ 13574 13692
+ 13567 13715
+ 13594 13697
+ 13607 13717
= 13718 13645
+ 13594 13647
+ 13594 1
+ 13610 13721
= 13720 13722
* 112 13595
* 17 13724
+ 13725 8
+ 13725 1
+ 5 13727
= 13726 13728
all 13729
spec 34 13574 2607
spec 13730 13569 13731
spec 13723 13581 13732
refl 13716
law 13734
subst 13719 13715 13616 13733 13735
+ 13594 13645
+ 13607 13721
= 13737 13738
spec 13730 13567 13731
spec 13739 13692 13740
subst 13714 13716 13617 13736 13741
refl 13710
law 13743
subst 13713 13709 13617 13742 13744
+ 13594 13638
+ 13604 13721
= 13746 13747
spec 13730 13563 13731
spec 13748 13693 13749
subst 13708 13710 13618 13745 13750
refl 13704
law 13752
subst 13707 13703 13618 13751 13753
+ 13594 13631
+ 13602 13721
= 13755 13756
spec 13730 13560 13731
spec 13757 13694 13758
subst 13702 13704 13619 13754 13759
+ 13581 13591
+ 13574 13761
+ 13599 13613
+ 13594 13763
= 13764 13721
= 13763 1
+ 13569 13580
+ 13567 13767
+ 13563 13768
+ 13560 13769
+ 13577 13770
+ 13610 7309
+ 13607 13772
+ 13604 13773
+ 13602 13774
+ 13598 13775
= 13776 1
+ 13577 13769
+ 13560 13778
+ 13598 13774
+ 13602 13780
= 13781 13631
= 13780 1
+ 13577 13768
+ 13563 13784
+ 13598 13773
+ 13604 13786
= 13787 13638
= 13786 1
+ 13577 13767
+ 13567 13790
+ 13598 13772
+ 13607 13792
= 13793 13645
+ 13598 13647
+ 13598 1
+ 13610 13796
= 13795 13797
* 597 765
* 590 13799
* 112 13800
* 17 13801
+ 13802 8
+ 13802 1
+ 5 13804
= 13803 13805
all 13806
spec 34 13577 2607
spec 13807 13569 13808
spec 13798 13580 13809
refl 13791
law 13811
subst 13794 13790 13692 13810 13812
+ 13598 13645
+ 13607 13796
= 13814 13815
spec 13807 13567 13808
spec 13816 13767 13817
subst 13789 13791 13693 13813 13818
refl 13785
law 13820
subst 13788 13784 13693 13819 13821
+ 13598 13638
+ 13604 13796
= 13823 13824
spec 13807 13563 13808
spec 13825 13768 13826
subst 13783 13785 13694 13822 13827
refl 13779
law 13829
subst 13782 13778 13694 13828 13830
+ 13598 13631
+ 13602 13796
= 13832 13833
spec 13807 13560 13808
spec 13834 13769 13835
subst 13777 13779 13695 13831 13836
+ 13580 13591
+ 13577 13838
+ 7309 13613
+ 13598 13840
= 13841 13796
= 13840 1
+ 13580 13590
+ 13560 13844
+ 7309 13612
+ 13602 13846
= 13847 13631
= 13846 1
+ 13580 13589
+ 13563 13850
+ 7309 13611
+ 13604 13852
= 13853 13638
= 13852 1
+ 13580 13569
+ 13567 13856
+ 7309 13610
+ 13607 13858
= 13859 13645
+ 7309 1
+ 1 7309
= 13861 13862
spec 15 13580 2607
spec 13863 13569 13864
refl 13857
law 13866
subst 13860 13856 13767 13865 13867
+ 7309 13645
+ 13607 13861
= 13869 13870
* 112 7317
* 17 13872
+ 13873 8
+ 13873 1
+ 5 13875
= 13874 13876
all 13877
spec 34 13580 2607
spec 13878 13567 13879
spec 13871 13569 13880
subst 13855 13857 13768 13868 13881
refl 13851
law 13883
subst 13854 13850 13768 13882 13884
+ 7309 13638
+ 13604 13861
= 13886 13887
spec 13878 13563 13879
spec 13888 13589 13889
subst 13849 13851 13769 13885 13890
refl 13845
law 13892
subst 13848 13844 13769 13891 13893
+ 7309 13631
+ 13602 13861
= 13895 13896
spec 13878 13560 13879
spec 13897 13590 13898
subst 13843 13845 13770 13894 13899
refl 13839
law 13901
subst 13842 13838 13770 13900 13902
+ 13599 1
+ 13598 13861
= 13904 13905
+ 13802 5
+ 13907 1
= 13908 13803
all 13909
spec 23 13577 2607
spec 13910 13580 13911
spec 13906 13591 13912
subst 13766 13839 13771 13903 13913
subst 13766 13771 13695 13837 13914
refl 13762
law 13916
subst 13765 13761 13695 13915 13917
+ 13600 1
+ 13594 13904
= 13919 13920
+ 13725 5
+ 13922 1
= 13923 13726
all 13924
spec 23 13574 2607
spec 13925 13581 13926
spec 13921 13591 13927
subst 13691 13762 13696 13918 13928
subst 13691 13696 13619 13760 13929
refl 13687
law 13931
subst 13690 13686 13619 13930 13932
+ 13601 1
+ 7306 13919
= 13934 13935
+ 7330 5
+ 13937 1
= 13938 13652
all 13939
spec 23 13571 2607
spec 13940 13582 13941
spec 13936 13591 13942
subst 13615 13687 13620 13933 13943
subst 13615 13620 13587 13685 13944
+ 13583 12845
+ 13601 12851
= 13947 13934
= 12851 1
+ 13560 13569
* 3197 13950
+ 13602 13610
* 12621 13952
= 13953 1
+ 13563 13567
+ 13950 13955
+ 13604 13607
+ 13952 13957
= 13958 1
+ 13569 13955
+ 13560 13960
+ 13610 13957
+ 13602 13962
= 13963 13631
= 13962 1
+ 13569 13567
+ 13563 13966
+ 13610 13607
+ 13604 13968
= 13969 13638
+ 1 13610
= 13647 13971
spec 15 13569 2607
spec 13972 13567 13973
refl 13967
law 13975
subst 13970 13966 13589 13974 13976
+ 13610 13638
+ 13604 13647
= 13978 13979
* 446 765
* 112 13981
* 17 13982
+ 13983 8
+ 13983 1
+ 5 13985
= 13984 13986
all 13987
spec 34 13569 2607
spec 13988 13563 13989
spec 13980 13567 13990
subst 13965 13967 13590 13977 13991
refl 13961
law 13993
subst 13964 13960 13590 13992 13994
+ 13952 1
+ 13602 13647
= 13996 13997
* 17 13561
+ 13999 5
+ 14000 1
+ 13999 8
= 14001 14002
all 14003
spec 23 13560 2607
spec 14004 13569 14005
spec 13998 13955 14006
subst 13959 13961 13591 13995 14007
* 51 13950
* 446 13950
+ 14009 14010
* 51 13952
* 590 13952
+ 14012 14013
= 14014 1
+ 13950 14010
+ 13952 14013
= 14017 13996
= 14013 1
* 446 13560
* 446 13569
+ 14020 14021
* 590 13602
* 590 13610
+ 14023 14024
= 14025 1
+ 13563 14021
+ 13604 14024
= 14028 13638
= 14024 1
* 446 13568
* 1 14031
* 590 13609
* 5 14033
= 14034 59
= 14033 1
* 446 7329
* 5 14037
* 590 13608
* 17 14039
= 14040 70
= 14039 1
* 13561 590
* 13578 1
* 127 7350
= 14044 14045
* 4223 1
* 446 59
= 14047 14048
all 14049
spec 86 112 2607
spec 14050 446 14051
spec 14046 590 14052
* 10022 590
* 10040 597
= 14055 9509
spec 7366 112 7367
refl 14054
law 14058
subst 14056 10022 13561 14057 14059
= 1 14055
* 10040 1
* 590 4573
= 14062 14063
spec 7379 112 7380
spec 14064 590 14065
subst 14061 14054 14037 14066 14059
subst 14042 14054 14043 14060 14067
subst 14042 14043 13565 14053 14068
refl 14038
law 14070
subst 14041 14037 13565 14069 14071
* 7389 7329
spec 7394 7329 7400
* 4223 7329
* 4849 13608
* 1 13608
= 14076 14077
refl 14075
law 14079
subst 14078 4223 7389 7406 14080
= 1 14076
spec 7413 7329 7414
subst 14082 14075 14031 14083 14080
subst 14036 14075 14073 14081 14084
subst 14036 14073 14038 14074 14085
subst 14036 14038 13566 14072 14086
refl 14032
law 14088
subst 14035 14031 13566 14087 14089
* 5983 13568
* 9680 1
* 5 7350
= 14092 14093
spec 86 1 2607
spec 85 446 14095
spec 14094 13568 14096
* 5354 13568
* 5580 13609
* 1 13609
= 14099 14100
spec 7366 1 7367
refl 14098
law 14103
subst 14101 5354 5983 14102 14104
= 1 14099
* 5580 1
* 590 59
= 14107 14108
spec 7379 1 7380
spec 14109 13568 14110
subst 14106 14098 14021 14111 14104
subst 14030 14098 14091 14105 14112
subst 14030 14091 14032 14097 14113
subst 14030 14032 13567 14090 14114
refl 14027
law 14116
subst 14029 14021 13567 14115 14117
+ 1 14024
= 14025 14119
= 14023 1
* 446 6327
* 1 14122
* 590 6941
* 5 14124
= 14125 59
= 14124 1
* 5 10022
* 17 10040
= 14129 70
refl 14128
law 14131
subst 14130 10022 13561 14057 14132
* 7389 112
spec 7394 112 7400
* 4223 112
* 4849 127
= 14137 5176
refl 14136
law 14139
subst 14138 4223 7389 7406 14140
= 1 14137
spec 7413 112 7414
subst 14142 14136 14122 14143 14140
subst 14127 14136 14134 14141 14144
subst 14127 14134 14128 14135 14145
subst 14127 14128 13562 14133 14146
refl 14123
law 14148
subst 14126 14122 13562 14147 14149
* 5983 6327
spec 14094 6327 14096
* 5354 6327
* 5580 6941
* 1 6941
= 14154 14155
refl 14153
law 14157
subst 14156 5354 5983 14102 14158
= 1 14154
spec 14109 6327 14110
subst 14160 14153 14020 14161 14158
subst 14121 14153 14151 14159 14162
subst 14121 14151 14123 14152 14163
subst 14121 14123 13563 14150 14164
refl 14022
law 14166
subst 14120 14020 13563 14165 14167
subst 14026 14027 13955 14118 14168
* 590 13631
+ 14023 7350
= 14170 14171
spec 7553 13560 7554
spec 14172 13569 14173
subst 14019 14022 13955 14169 14174
refl 14016
law 14176
subst 14018 14010 13955 14175 14177
+ 1 14013
= 14014 14179
= 14012 1
* 51 13560
* 51 13569
+ 14182 14183
* 51 13602
* 51 13610
+ 14185 14186
= 14187 1
+ 13560 14183
+ 13602 14186
= 14190 13631
spec 56 13569 2607
refl 14189
law 14193
subst 14191 14183 13569 14192 14194
+ 1 14186
= 14187 14196
spec 56 13560 2607
refl 14184
law 14199
subst 14197 14182 13560 14198 14200
subst 14188 14189 13950 14195 14201
* 51 13631
+ 14185 55
= 14203 14204
* 51 8
+ 244 55
= 14206 14207
all 14208
spec 74 51 2607
spec 14209 13560 14210
spec 14205 13569 14211
subst 14181 14184 13950 14202 14212
refl 14011
law 14214
subst 14180 14009 13950 14213 14215
subst 14015 14016 13956 14178 14216
spec 13025 13950 13026
subst 13954 14011 13956 14217 14218
subst 13954 13956 13591 14008 14219
* 3197 12844
* 12621 12850
= 14222 13023
= 12850 1
* 1 9680
+ 64 14225
* 14226 112
* 7594 127
= 14228 1
* 64 112
* 14225 112
+ 14230 14231
* 7315 127
* 7336 127
+ 14233 14234
= 14235 1
+ 13560 14231
+ 13602 14234
= 14238 13631
= 14234 1
* 9680 112
* 1 14241
* 7335 127
* 5 14243
= 14244 59
= 14243 1
* 5 7361
* 597 127
* 17 14248
= 14249 70
spec 9657 112 9658
refl 14247
law 14252
subst 14250 7361 7329 14251 14253
spec 9684 112 9685
subst 14246 14247 13568 14254 14255
refl 14242
law 14257
subst 14245 14241 13568 14256 14258
* 7336 1
* 5 9682
= 14260 14261
spec 85 9680 14095
spec 14262 112 14263
subst 14240 14242 13569 14259 14264
refl 14237
law 14266
subst 14239 14231 13569 14265 14267
+ 1 14234
= 14235 14269
* 7315 1
* 5 70
= 14271 14272
spec 85 5 14095
spec 14273 112 14274
refl 14232
law 14276
subst 14270 14230 13560 14275 14277
subst 14236 14237 13950 14268 14278
* 7594 1
+ 14271 14260
= 14280 14281
+ 6321 5
* 14283 1
+ 7645 59
= 14284 14285
all 14286
spec 80 64 2607
spec 14287 14225 14288
spec 14282 112 14289
subst 14229 14232 13950 14279 14290
= 12850 5176
= 7300 1
+ 5 9680
* 14294 1
= 7670 1
+ 59 14092
= 7675 1
+ 64 14092
+ 7315 1
= 7679 14300
= 7674 1
* 5 7365
= 7684 1
* 64 590
spec 14273 590 14274
= 7689 9509
= 70 5483
spec 66 5 2607
spec 14308 1 14309
refl 2099
law 14311
subst 14307 59 64 14310 14312
= 1 7689
spec 7398 1 7399
spec 84 590 14315
subst 14314 2099 14303 14316 14312
subst 14304 2099 14305 14313 14317
subst 14304 14305 14225 14306 14318
= 7704 70
spec 9657 1 9658
refl 14093
law 14322
subst 14320 7350 7365 14321 14323
spec 9684 1 9685
subst 14302 14093 14303 14324 14325
subst 14302 14303 14225 14319 14326
refl 14299
law 14328
subst 14301 14092 14225 14327 14329
+ 1 7674
= 7675 14331
refl 14297
law 14333
subst 14332 59 64 14310 14334
subst 14298 14299 14226 14330 14335
* 7669 1
+ 70 9682
= 14337 14338
spec 6997 9680 6998
spec 14339 1 14340
subst 14296 14297 14226 14336 14341
= 7300 64
= 7299 1
* 12621 5
= 7735 1
+ 244 5580
= 7738 1
+ 5 5580
= 7741 25
refl 14349
law 14351
subst 14350 5580 9680 9691 14352
+ 1 7426
= 7738 14354
refl 14347
law 14356
subst 14355 244 5 10246 14357
subst 14348 14349 14294 14353 14358
spec 13059 5 13060
subst 14346 14347 14294 14359 14360
= 7299 5483
refl 1120
law 14363
subst 14362 848 12621 12707 14364
subst 14344 14345 14294 14361 14365
refl 12843
law 14367
subst 14343 1120 14294 14366 14368
subst 14293 14295 14226 14342 14369
subst 14292 12843 14226 14370 13555
subst 14224 14227 13950 14291 14371
refl 14221
law 14373
subst 14223 12844 13950 14372 14374
* 1 12850
= 12851 14376
refl 12845
law 14378
subst 14377 638 3197 12758 14379
subst 13949 14221 13951 14375 14380
subst 13949 13951 13591 14220 14381
refl 13946
law 14383
subst 13948 12845 13591 14382 14384
+ 1 12851
= 12852 14386
= 12849 1
+ 13571 13574
* 12621 14389
+ 7306 13594
* 7532 14391
= 14392 1
+ 14389 13581
+ 14391 1
+ 7306 13721
= 14395 14396
spec 13940 13574 13941
spec 14397 13581 14398
* 51 14389
* 590 14389
+ 14400 14401
* 51 14391
* 597 14391
+ 14403 14404
= 14405 1
+ 14389 14401
+ 14391 14404
= 14408 14395
= 14404 1
+ 13580 13577
spec 13863 13577 13864
* 590 13571
* 590 13574
+ 14413 14414
* 597 7306
* 597 13594
+ 14416 14417
= 14418 1
+ 13580 14414
+ 7309 14417
= 14421 13861
= 14417 1
* 590 13573
* 1 14424
* 597 13593
* 5 14426
= 14427 59
= 14426 1
* 590 13572
* 5 14430
* 597 13564
* 17 14432
= 14433 70
= 14432 1
* 127 5570
* 446 5597
= 14437 5354
spec 9657 446 9658
refl 14436
law 14440
subst 14438 5570 13564 14439 14441
* 13578 446
* 7307 1
* 446 7514
= 14444 14445
all 14109
spec 86 127 2607
spec 14447 590 14448
spec 14446 446 14449
* 10040 446
* 7616 590
= 14452 7365
spec 9657 127 9658
refl 14451
law 14455
subst 14453 10040 13578 14454 14456
= 1 14452
* 7616 1
* 597 5354
= 14459 14460
spec 9670 127 9671
spec 14461 446 14462
subst 14458 14451 14430 14463 14456
subst 14435 14451 14443 14457 14464
subst 14435 14443 14436 14450 14465
subst 14435 14436 13575 14442 14466
refl 14431
law 14468
subst 14434 14430 13575 14467 14469
* 9680 13572
spec 9684 13572 9685
* 5580 13572
* 7426 13564
* 1 13564
= 14474 14475
refl 14473
law 14477
subst 14476 5580 9680 9691 14478
= 1 14474
spec 9698 13572 9699
subst 14480 14473 14424 14481 14478
subst 14429 14473 14471 14479 14482
subst 14429 14471 14431 14472 14483
subst 14429 14431 13576 14470 14484
refl 14425
law 14486
subst 14428 14424 13576 14485 14487
* 7365 13573
* 7437 1
* 5 7514
= 14490 14491
spec 85 590 14095
spec 14492 13573 14493
* 7350 13573
* 5607 13593
* 1 13593
= 14496 14497
refl 14495
law 14499
subst 14498 7350 7365 14321 14500
= 1 14496
spec 9670 1 9671
spec 7378 13573 14503
subst 14502 14495 14414 14504 14500
subst 14423 14495 14489 14501 14505
subst 14423 14489 14425 14494 14506
subst 14423 14425 13577 14488 14507
refl 14420
law 14509
subst 14422 14414 13577 14508 14510
+ 1 14417
= 14418 14512
= 14416 1
* 590 13570
* 1 14515
* 597 7305
* 5 14517
= 14518 59
= 14517 1
* 5 10040
= 7617 70
refl 14521
law 14523
subst 14522 10040 13578 14454 14524
* 9680 127
spec 9684 127 9685
* 5580 127
* 7426 446
= 14529 5983
refl 14528
law 14531
subst 14530 5580 9680 9691 14532
= 1 14529
spec 9698 127 9699
subst 14534 14528 14515 14535 14532
subst 14520 14528 14526 14533 14536
subst 14520 14526 14521 14527 14537
subst 14520 14521 13579 14525 14538
refl 14516
law 14540
subst 14519 14515 13579 14539 14541
* 7365 13570
spec 14492 13570 14493
* 7350 13570
* 5607 7305
* 1 7305
= 14546 14547
refl 14545
law 14549
subst 14548 7350 7365 14321 14550
= 1 14546
spec 7378 13570 14503
subst 14552 14545 14413 14553 14550
subst 14514 14545 14543 14551 14554
subst 14514 14543 14516 14544 14555
subst 14514 14516 13580 14542 14556
refl 14415
law 14558
subst 14513 14413 13580 14557 14559
subst 14419 14420 14411 14511 14560
* 597 13649
+ 14416 7514
= 14562 14563
* 765 8
+ 5634 7430
= 14565 14566
all 14567
spec 74 590 2607
spec 14568 13571 14569
spec 14564 13574 14570
subst 14410 14415 14411 14561 14571
subst 14410 14411 13581 14412 14572
refl 14407
law 14574
subst 14409 14401 13581 14573 14575
+ 1 14404
= 14405 14577
= 14403 1
* 51 13571
* 51 13574
+ 14580 14581
* 51 7306
* 51 13594
+ 14583 14584
= 14585 1
+ 13571 14581
+ 7306 14584
= 14588 13649
spec 56 13574 2607
refl 14587
law 14591
subst 14589 14581 13574 14590 14592
+ 1 14584
= 14585 14594
spec 56 13571 2607
refl 14582
law 14597
subst 14595 14580 13571 14596 14598
subst 14586 14587 14389 14593 14599
* 51 13649
+ 14583 55
= 14601 14602
spec 14209 13571 14210
spec 14603 13574 14604
subst 14579 14582 14389 14600 14605
refl 14402
law 14607
subst 14578 14400 14389 14606 14608
subst 14406 14407 14394 14576 14609
spec 13059 14389 13060
subst 14393 14402 14394 14610 14611
subst 14393 14394 13583 14399 14612
* 12621 12841
* 7532 12848
= 14615 13057
= 12848 1
* 1 7389
+ 64 14618
* 14619 127
+ 7315 9458
* 14621 446
= 14622 1
* 64 127
* 14618 127
+ 14624 14625
* 9458 446
+ 7599 14627
= 14628 1
+ 13571 14625
+ 7306 14627
= 14631 13649
= 14627 1
* 7389 127
* 1 14634
* 7391 446
* 5 14636
= 14637 59
= 14636 1
* 5 5532
* 17 5570
= 14641 70
spec 7366 127 7367
refl 14640
law 14644
subst 14642 5532 13572 14643 14645
spec 7394 127 7400
subst 14639 14640 13573 14646 14647
refl 14635
law 14649
subst 14638 14634 13573 14648 14650
* 9458 1
* 5 7392
= 14652 14653
spec 85 7389 14095
spec 14654 127 14655
subst 14633 14635 13574 14651 14656
refl 14630
law 14658
subst 14632 14625 13574 14657 14659
+ 1 14627
= 14628 14661
spec 14273 127 14274
refl 14626
law 14664
subst 14662 14624 13571 14663 14665
subst 14629 14630 14389 14660 14666
* 14621 1
+ 14271 14652
= 14668 14669
spec 14287 14618 14288
spec 14670 127 14671
subst 14623 14626 14389 14667 14672
= 12848 5983
= 12847 1
+ 1 5983
* 5 14676
* 17 14294
= 14678 1
* 5 5983
+ 59 14680
* 17 9680
+ 69 14682
= 14683 1
+ 64 14680
+ 7315 14682
= 14686 14300
= 14682 1
* 64 446
spec 14273 446 14274
= 7290 7365
refl 1373
law 14692
subst 14691 59 64 14310 14693
= 1 7290
spec 84 446 14315
subst 14695 1373 14680 14696 14693
subst 14688 1373 14689 14694 14697
subst 14688 14689 14618 14690 14698
refl 14685
law 14700
subst 14687 14680 14618 14699 14701
+ 1 14682
= 14683 14703
refl 14681
law 14705
subst 14704 59 64 14310 14706
subst 14684 14685 14619 14702 14707
spec 6982 1 6983
spec 72 5983 14709
subst 14679 14681 14619 14708 14710
= 12847 70
= 1120 1
* 3197 1
= 14345 1
+ 55 5354
= 14347 1
+ 1 5354
= 14349 8
refl 14718
law 14720
subst 14719 5354 5983 14102 14721
+ 1 5580
= 14347 14723
spec 56 1 2607
refl 14716
law 14726
subst 14724 55 1 14725 14727
subst 14717 14718 14676 14722 14728
spec 13025 1 13026
subst 14715 14716 14676 14729 14730
= 1120 64
refl 12215
law 14733
subst 14732 638 3197 12758 14734
subst 14713 14714 14676 14731 14735
refl 12840
law 14737
subst 14712 12215 14676 14736 14738
subst 14675 14677 14619 14711 14739
subst 14674 12840 14619 14740 13311
subst 14617 14620 14389 14673 14741
refl 14614
law 14743
subst 14616 12841 14389 14742 14744
* 1 12848
= 12849 14746
refl 12842
law 14748
subst 14747 848 12621 12707 14749
subst 14388 14614 14390 14745 14750
subst 14388 14390 13583 14613 14751
refl 12846
law 14753
subst 14387 12842 13583 14752 14754
subst 12853 13946 13592 14385 14755
subst 12853 13592 13587 13945 14756
subst 13588 12846 13587 14757 14754
* 5 13564
* 1 14759
+ 14760 14225
+ 14618 14761
+ 64 14762
+ 112 127
* 14763 14764
* 17 13595
* 5 14766
+ 14767 7336
+ 9458 14768
+ 7315 14769
+ 127 446
* 14770 14771
= 14772 1
+ 13560 13571
+ 14774 13618
+ 13602 7306
+ 14776 13623
= 14777 1
+ 14776 1
= 14779 13681
spec 14004 13571 14005
spec 14780 13618 14781
subst 14778 13628 13587 13679 14782
* 64 14764
* 14762 14764
+ 14784 14785
* 7315 14771
* 14769 14771
+ 14787 14788
= 14789 1
+ 14774 14785
+ 14776 14788
= 14792 14779
= 14788 1
+ 13563 13574
+ 14795 13693
+ 13604 13594
+ 14797 13698
= 14798 1
+ 14797 1
= 14800 13747
* 112 7307
* 17 14802
+ 14803 5
+ 14804 1
+ 14803 8
= 14805 14806
all 14807
spec 23 13563 2607
spec 14808 13574 14809
spec 14801 13693 14810
subst 14799 13710 13618 13745 14811
* 14618 14764
* 14761 14764
+ 14813 14814
* 9458 14771
* 14768 14771
+ 14816 14817
= 14818 1
+ 14795 14814
+ 14797 14817
= 14821 14800
= 14817 1
+ 13567 13577
+ 14824 13767
+ 13607 13598
+ 14826 13772
= 14827 1
+ 14826 1
= 14829 13815
* 446 13799
* 112 14831
* 17 14832
+ 14833 5
+ 14834 1
+ 14833 8
= 14835 14836
all 14837
spec 23 13567 2607
spec 14838 13577 14839
spec 14830 13767 14840
subst 14828 13791 13693 13813 14841
* 14760 14764
* 14225 14764
+ 14843 14844
* 14767 14771
* 7336 14771
+ 14846 14847
= 14848 1
+ 14824 14844
+ 14826 14847
= 14851 14829
= 14847 1
* 14225 127
+ 14231 14854
+ 14234 7600
= 14856 1
+ 13569 14854
+ 13610 7600
= 14859 13647
= 7600 1
* 1 14526
= 7611 59
= 7610 1
subst 14864 14521 13579 14525 14527
refl 14862
law 14866
subst 14863 14526 13579 14865 14867
spec 14262 127 14263
subst 14861 14862 13580 14868 14869
refl 14858
law 14871
subst 14860 14854 13580 14870 14872
+ 1 7600
= 14856 14874
refl 14855
law 14876
subst 14875 14231 13569 14265 14877
subst 14857 14858 13767 14873 14878
* 7336 128
+ 14234 14260
= 14880 14881
* 7339 8
* 7339 5
+ 14884 7634
= 14883 14885
all 14886
spec 74 14225 2607
spec 14887 112 14888
spec 14882 127 14889
subst 14853 14855 13767 14879 14890
refl 14850
law 14892
subst 14852 14844 13767 14891 14893
+ 1 14847
= 14848 14895
= 14846 1
* 14760 112
* 14760 127
+ 14898 14899
* 14767 127
* 14767 446
+ 14901 14902
= 14903 1
+ 13567 14899
+ 13607 14902
= 14906 13645
= 14902 1
* 14759 127
* 1 14909
* 14766 446
* 5 14911
= 14912 59
= 14911 1
* 13564 127
* 5 14915
* 13595 446
* 17 14917
= 14918 70
= 14917 1
* 446 13578
* 590 7307
= 14922 1
* 13572 590
* 13564 1
* 446 7350
= 14925 14926
spec 14447 446 14448
spec 14927 590 14928
* 5532 590
* 5570 597
= 14931 9509
refl 14930
law 14933
subst 14932 5532 13572 14643 14934
= 1 14931
* 5570 1
* 590 5354
= 14937 14938
spec 7379 127 7380
spec 14939 590 14940
subst 14936 14930 14921 14941 14934
subst 14923 14930 14924 14935 14942
subst 14923 14924 13575 14929 14943
* 446 10040
* 590 7616
= 14946 7350
refl 14945
law 14948
subst 14947 10040 13578 14454 14949
* 13595 1
* 590 7514
= 14951 14952
spec 7379 590 7380
spec 14953 127 14954
subst 14920 14945 14921 14950 14955
subst 14920 14921 13575 14944 14956
refl 14916
law 14958
subst 14919 14915 13575 14957 14959
* 14766 1
* 17 14951
= 14961 14962
spec 7398 13564 7399
spec 14963 127 14964
subst 14914 14916 13576 14960 14965
refl 14910
law 14967
subst 14913 14909 13576 14966 14968
* 14767 1
* 5 14961
= 14970 14971
spec 85 14759 14095
spec 14972 127 14973
subst 14908 14910 13577 14969 14974
refl 14905
law 14976
subst 14907 14899 13577 14975 14977
+ 1 14902
= 14903 14979
= 14901 1
* 14759 112
* 1 14982
* 14766 127
* 5 14984
= 14985 59
= 14984 1
* 13564 112
* 5 14988
* 13595 127
* 17 14990
= 14991 70
= 14990 1
* 446 7361
* 590 14248
= 14995 7350
refl 14994
law 14997
subst 14996 7361 7329 14251 14998
spec 14953 112 14954
subst 14993 14994 14037 14999 15000
subst 14993 14037 13565 14069 15001
refl 14989
law 15003
subst 14992 14988 13565 15002 15004
spec 14963 112 14964
subst 14987 14989 13566 15005 15006
refl 14983
law 15008
subst 14986 14982 13566 15007 15009
spec 14972 112 14973
subst 14981 14983 13567 15010 15011
refl 14900
law 15013
subst 14980 14898 13567 15012 15014
subst 14904 14905 14824 14978 15015
* 14767 128
+ 14901 14970
= 15017 15018
* 112 13799
* 17 15020
* 15021 8
* 15021 5
* 15021 1
+ 15023 15024
= 15022 15025
all 15026
spec 74 14760 2607
spec 15027 112 15028
spec 15019 127 15029
subst 14897 14900 14824 15016 15030
refl 14845
law 15032
subst 14896 14843 14824 15031 15033
subst 14849 14850 14825 14894 15034
* 14768 1
+ 14970 14260
= 15036 15037
+ 15021 5
* 15039 1
+ 15024 59
= 15040 15041
all 15042
spec 80 14760 2607
spec 15043 14225 15044
spec 15038 14764 15045
subst 14823 14845 14825 15035 15046
subst 14823 14825 13693 14842 15047
refl 14820
law 15049
subst 14822 14814 13693 15048 15050
+ 1 14817
= 14818 15052
= 14816 1
* 14618 112
+ 15055 14625
* 9458 127
+ 15057 14627
= 15058 1
+ 13563 14625
+ 13604 14627
= 15061 13638
refl 15060
law 15063
subst 15062 14625 13574 14657 15064
= 15058 14661
= 15057 1
* 1 14134
* 7391 127
* 5 15069
= 15070 59
= 15069 1
subst 15072 14128 13562 14133 14135
refl 15068
law 15074
subst 15071 14134 13562 15073 15075
spec 14654 112 14655
subst 15067 15068 13563 15076 15077
refl 15056
law 15079
subst 15066 15055 13563 15078 15080
subst 15059 15060 14795 15065 15081
* 9458 128
+ 15057 14652
= 15083 15084
* 9466 8
* 9466 5
* 9466 1
+ 15087 15088
= 15086 15089
all 15090
spec 74 14618 2607
spec 15091 112 15092
spec 15085 127 15093
subst 15054 15056 14795 15082 15094
refl 14815
law 15096
subst 15053 14813 14795 15095 15097
subst 14819 14820 14796 15051 15098
* 14769 1
+ 14652 15036
= 15100 15101
+ 9466 5
* 15103 1
+ 15088 59
= 15104 15105
all 15106
spec 80 14618 2607
spec 15107 14761 15108
spec 15102 14764 15109
subst 14794 14815 14796 15099 15110
subst 14794 14796 13618 14812 15111
refl 14791
law 15113
subst 14793 14785 13618 15112 15114
+ 1 14788
= 14789 15116
= 14787 1
+ 14230 14624
+ 14233 7599
= 15120 1
+ 13560 14624
+ 13602 7599
= 15123 13631
refl 15122
law 15125
subst 15124 14624 13571 14663 15126
+ 1 7599
= 15120 15128
refl 15119
law 15130
subst 15129 14230 13560 14275 15131
subst 15121 15122 14774 15127 15132
* 7315 128
+ 14233 14271
= 15134 15135
* 6321 8
* 6321 5
+ 15138 7645
= 15137 15139
all 15140
spec 74 64 2607
spec 15141 112 15142
spec 15136 127 15143
subst 15118 15119 14774 15133 15144
refl 14786
law 15146
subst 15117 14784 14774 15145 15147
subst 14790 14791 14775 15115 15148
* 14770 1
+ 14271 15100
= 15150 15151
spec 14287 14762 14288
spec 15152 14764 15153
subst 14773 14786 14775 15149 15154
subst 14773 14775 13587 14783 15155
* 14763 1436
* 14770 1837
= 15158 15150
spec 4907 112 4908
refl 15157
law 15161
subst 15159 1436 14764 15160 15162
* 1 1837
= 12838 15164
= 12837 1
* 14294 14676
* 7669 14294
= 15168 1
+ 14619 14761
+ 14621 1
+ 9458 1
+ 7315 15172
= 15171 15173
+ 14283 1
+ 6321 8
= 15175 15176
all 15177
spec 23 64 2607
spec 15178 14618 15179
spec 15174 14761 15180
* 9680 14676
+ 14677 15182
* 7335 14294
+ 14678 15184
= 15185 1
+ 14619 15182
+ 14621 15184
= 15188 15171
= 15184 1
+ 14225 14760
+ 7336 1
+ 1 7336
= 15192 15193
spec 15 14225 2607
spec 15194 14760 15195
* 9680 5983
+ 14092 15197
* 7335 9680
+ 7674 15199
= 15200 1
+ 14225 15197
+ 7336 15199
= 15203 15192
= 15199 1
* 5 14475
* 5 13595
* 17 15207
= 15208 1
* 64 13564
spec 14273 13564 14274
* 59 13564
* 69 13595
* 1 13595
= 15213 15214
refl 15212
law 15216
subst 15215 59 64 14310 15217
= 1 15213
spec 84 13564 14315
subst 15219 15212 15206 15220 15217
subst 15209 15212 15210 15218 15221
subst 15209 15210 14760 15211 15222
* 590 5983
* 5 15224
* 597 9680
* 17 15226
= 15227 70
= 15226 1
* 1 5570
* 5 5597
= 15231 59
refl 15230
law 15233
subst 15232 5570 13564 14439 15234
* 7365 446
spec 14492 446 14493
* 7350 446
* 5607 590
= 15239 7365
refl 15238
law 15241
subst 15240 7350 7365 14321 15242
= 1 15239
spec 7378 446 14503
subst 15244 15238 15224 15245 15242
subst 15229 15238 15236 15243 15246
subst 15229 15236 15230 15237 15247
subst 15229 15230 14475 15235 15248
refl 15225
law 15250
subst 15228 15224 14475 15249 15251
spec 9684 5983 9685
subst 15205 15225 15206 15252 15253
subst 15205 15206 14760 15223 15254
refl 15202
law 15256
subst 15204 15197 14760 15255 15257
+ 1 15199
= 15200 15259
refl 15198
law 15261
subst 15260 14092 14225 14327 15262
subst 15201 15202 15191 15258 15263
* 7335 8
+ 7674 9682
= 15265 15266
* 7338 8
* 7338 5
+ 15269 7625
= 15268 15270
all 15271
spec 74 9680 2607
spec 15272 1 15273
spec 15267 5983 15274
subst 15190 15198 15191 15264 15275
subst 15190 15191 14761 15196 15276
refl 15187
law 15278
subst 15189 15182 14761 15277 15279
+ 1 15184
= 15185 15281
refl 15183
law 15283
subst 15282 14677 14619 14711 15284
subst 15186 15187 15170 15280 15285
spec 14339 14676 14340
subst 15169 15183 15170 15286 15287
subst 15169 15170 14763 15181 15288
* 14294 12215
* 7669 1120
= 15291 14337
refl 15290
law 15293
subst 15292 12215 14676 14736 15294
* 1 1120
= 12837 15296
refl 12216
law 15298
subst 15297 1120 14294 14366 15299
subst 15166 15290 15167 15295 15300
subst 15166 15167 14763 15289 15301
refl 12217
law 15303
subst 15165 12216 14763 15302 15304
subst 12839 15157 14765 15163 15305
subst 12839 14765 13587 15156 15306
subst 12839 13587 12846 14758 15307
subst 12839 12846 7299 13559 15308
mp 12218 12836 15309
mp 12214 2607 15310
intro 15311
gen 15312
mp 7171 7172 15313
intro 15314
dne 15315
mp 12182 2607 15316
intro 15317
gen 15318
mp 7171 7172 15319
intro 15320
dne 15321
mp 12149 2607 15322
intro 15323
gen 15324
mp 7171 7172 15325
intro 15326
dne 15327
intro 15328
intro 15329
intro 15330
gen 15331
gen 15332
gen 15333
gen 15334
gen 15335
mp 1875 12124 15336
intro 15337
imp 262 1545
= 2 17
imp 15340 89
all 15341
imp 15342 89
= 1547 446
imp 1461 1605
imp 15345 89
imp 15346 89
imp 15344 15347
imp 15348 89
imp 15349 89
all 15350
imp 15351 89
imp 15352 89
all 15353
imp 15354 89
imp 15355 89
all 15356
imp 15357 89
imp 15358 89
all 15359
imp 15360 89
imp 15343 15361
imp 15362 89
imp 15339 15363
imp 15364 89
* 55 51
= 15366 1
+ 0 5
= 15368 5
+ 0 17
= 15370 17
= 15366 5
= 740 0
imp 15373 89
all 15374
imp 15375 89
imp 15376 1545
= 1547 590
imp 1214 1605
imp 15379 89
imp 15380 89
imp 15378 15381
imp 15382 89
imp 15383 89
all 15384
imp 15385 89
imp 15386 89
all 15387
imp 15388 89
imp 15389 89
all 15390
imp 15391 89
imp 15392 89
all 15393
imp 15394 89
imp 5444 15395
imp 15396 89
imp 15377 15397
imp 15398 89
imp 15372 15399
imp 978 15400
imp 312 15401
imp 1016 15402
imp 15371 15403
= 1547 112
= 637 0
imp 15406 89
all 15407
imp 15408 89
imp 15409 1545
= 2 127
imp 15411 89
all 15412
imp 15413 89
= 1547 597
imp 1348 1605
imp 15416 89
imp 15417 89
imp 15415 15418
imp 15419 89
imp 15420 89
all 15421
imp 15422 89
imp 15423 89
all 15424
imp 15425 89
imp 15426 89
all 15427
imp 15428 89
imp 15429 89
all 15430
imp 15431 89
imp 15414 15432
imp 15433 89
imp 15410 15434
imp 15435 89
imp 1598 15436
imp 1146 15437
imp 1596 15438
imp 11882 15439
imp 15405 15440
all 15441
+ 0 127
= 15443 127
= 1046 0
imp 15445 89
all 15446
imp 15447 89
imp 15448 1545
= 2 446
imp 15450 89
all 15451
imp 15452 89
= 1547 765
imp 1675 1605
imp 15455 89
imp 15456 89
imp 15454 15457
imp 15458 89
imp 15459 89
all 15460
imp 15461 89
imp 15462 89
all 15463
imp 15464 89
imp 15465 89
all 15466
imp 15467 89
imp 15468 89
all 15469
imp 15470 89
imp 15453 15471
imp 15472 89
imp 15449 15473
imp 15474 89
imp 1598 15475
imp 7249 15476
imp 1596 15477
imp 1572 15478
imp 15444 15479
all 15480
all 15481
= 2338 0
imp 15483 89
all 15484
imp 15485 89
imp 15486 1545
= 2 590
imp 15488 89
all 15489
imp 15490 89
= 1547 798
imp 2374 1605
imp 15493 89
imp 15494 89
imp 15492 15495
imp 15496 89
imp 15497 89
all 15498
imp 15499 89
imp 15500 89
all 15501
imp 15502 89
imp 15503 89
all 15504
imp 15505 89
imp 15506 89
all 15507
imp 15508 89
imp 15491 15509
imp 15510 89
imp 15487 15511
imp 15512 89
imp 1598 15513
imp 1146 15514
imp 1596 15515
imp 1461 15516
imp 15344 15517
all 15518
all 15519
all 15520
= 1023 0
imp 15522 89
all 15523
imp 15524 89
imp 15525 1028
= 2 597
imp 15527 89
all 15528
imp 15529 89
= 1547 1036
imp 1596 1152
imp 15532 89
imp 15533 89
imp 1075 15534
imp 15535 89
imp 15536 89
imp 15531 15537
imp 15538 89
imp 15539 89
all 15540
imp 15541 89
imp 15542 89
all 15543
imp 15544 89
imp 15545 89
all 15546
imp 15547 89
imp 15548 89
all 15549
imp 15550 89
imp 15530 15551
imp 15552 89
imp 15526 15553
imp 15554 89
imp 1251 15555
imp 1146 15556
imp 1596 15557
imp 1214 15558
imp 15378 15559
all 15560
all 15561
all 15562
all 15563
spec 12093 0 12094
spec 15564 51 15565
spec 15521 5 15566
spec 15482 1 15567
spec 15442 51 15568
spec 15404 1 15569
spec 3 5 2607
mp 15369 15570 15571
mp 847 15572 2607
mp 312 15573 2607
mp 847 15574 2607
* 244 51
= 15576 1
= 15576 52
refl 15366
law 15579
subst 15578 55 1 14725 15580
subst 15577 52 1 12109 15581
mp 15367 15575 15582
mp 15365 2607 15583
intro 15584
gen 15585
mp 891 11813 15586
intro 15587
dne 15588
gen 15589
mp 1627 15338 15590
intro 15591
spec 181 590 2607
imp 4934 4056
imp 4436 15594
= 3544 17
imp 15596 89
all 15597
imp 15598 89
= 3544 5
imp 15600 89
all 15601
imp 15602 89
imp 108 15603
imp 15599 15604
all 15605
spec 125 848 2607
spec 15606 446 15607
spec 15595 590 15608
mp 1027 15609 2607
spec 1032 112 2607
mp 1178 15611 2607
intro 15612
mp 1034 15610 15613
mp 12016 15593 15614
intro 15615
dne 15616
intro 15617
mp 1029 2607 15618
+ 765 590
= 15620 798
imp 8200 4322
imp 15622 89
imp 15623 89
imp 2669 15624
imp 15625 89
imp 15626 89
imp 2374 15627
imp 15628 89
imp 15629 89
imp 15621 15630
imp 15631 89
imp 15632 89
all 15633
imp 15634 89
imp 15635 89
all 15636
imp 15637 89
imp 15638 89
all 15639
imp 15640 89
spec 1170 112 2607
+ 597 446
= 15643 765
= 1023 1650
imp 15645 89
all 15646
imp 15647 89
+ 1655 597
= 17 15649
imp 15650 89
all 15651
imp 15652 89
imp 15653 89
imp 15648 15654
imp 15655 89
imp 15656 89
imp 1647 15657
imp 15658 89
imp 15659 89
imp 258 15660
imp 15661 89
imp 15662 89
all 15663
imp 15664 89
imp 15665 89
all 15666
imp 15667 89
imp 13142 89
imp 7169 15669
imp 15670 89
imp 15671 89
imp 1699 15672
imp 15673 89
imp 15674 89
imp 15668 15675
imp 15676 89
imp 15677 89
imp 15644 15678
imp 15679 89
imp 15680 89
all 15681
imp 15682 89
imp 15683 89
all 15684
imp 15685 89
spec 15639 17 2607
= 10934 597
= 2338 1323
imp 15689 89
all 15690
imp 15691 89
+ 1328 590
= 17 15693
imp 15694 89
all 15695
imp 15696 89
imp 15697 89
imp 15692 15698
imp 15699 89
imp 15700 89
imp 1320 15701
imp 15702 89
imp 15703 89
imp 258 15704
imp 15705 89
imp 15706 89
all 15707
imp 15708 89
imp 15709 89
all 15710
imp 15711 89
imp 13109 89
imp 7249 15713
imp 15714 89
imp 15715 89
imp 1214 15716
imp 15717 89
imp 15718 89
imp 15712 15719
imp 15720 89
imp 15721 89
imp 15688 15722
imp 15723 89
imp 15724 89
all 15725
imp 15726 89
spec 15684 5 2607
spec 15725 1 2607
mp 1178 2607 2607
mp 1214 2607 2607
mp 1249 2607 2607
mp 1146 2607 2607
mp 1251 15733 2607
intro 15734
mp 1271 15732 15735
intro 15736
mp 1274 15731 15737
intro 15738
mp 1277 15730 15739
intro 15740
mp 1280 15729 15741
intro 15742
mp 15727 15728 15743
intro 15744
mp 15686 15687 15745
intro 15746
mp 15641 15642 15747
intro 15748
intro 15749
mp 1173 15619 15750
intro 15751
intro 15752
intro 15753
intro 15754
intro 15755
intro 15756
gen 15757
gen 15758
gen 15759
gen 15760
gen 15761
gen 15762
gen 15763
mp 1540 15592 15764
intro 15765
mp 1435 2607 10369
spec 181 5 2607
imp 108 4142
imp 1267 15769
imp 108 5763
imp 10610 15771
all 15772
spec 125 6 2607
spec 15773 1 15774
spec 15770 5 15775
mp 186 15776 2607
mp 204 15777 2607
mp 11817 15768 15778
intro 15779
dne 15780
intro 15781
mp 1522 15767 15782
intro 15783
intro 15784
gen 15785
gen 15786
mp 1528 15766 15787
intro 15788
= 127 112
= 446 127
= 590 446
* 590 193
* 446 193
= 15793 15794
* 597 193
= 15796 15793
= 597 590
imp 15797 15798
* 765 193
= 15800 221
= 765 5
imp 15801 15802
all 15803
spec 229 590 2607
spec 15804 446 15805
spec 15799 1 15806
= 7514 7350
* 597 430
= 15809 1
* 446 69
= 127 1
* 69 446
* 430 590
= 15814 1
* 590 430
= 1 15816
= 15816 1
= 15816 7350
refl 15811
law 15820
subst 15819 69 7315 7525 15821
subst 15818 7321 7306 7504 15822
subst 15817 15811 7306 15823 15821
= 15814 7365
refl 15813
law 15826
subst 15825 69 7315 7525 15827
subst 15815 7599 7306 7649 15828
subst 15815 7306 15811 15824 15829
= 1 15814
* 335 590
= 15832 127
imp 7169 15833
imp 8727 15834
imp 8954 15835
imp 8930 15836
imp 13139 15837
= 4320 446
imp 8200 15839
imp 1112 15840
imp 9045 15841
imp 9021 15842
imp 13173 15843
all 15844
imp 4467 8314
imp 2820 15846
imp 9147 15847
imp 13207 15848
all 15849
all 15850
imp 9158 8326
imp 9225 8401
imp 15853 89
imp 15854 89
imp 9201 15855
imp 15856 89
imp 15857 89
imp 9167 15858
imp 15859 89
imp 15860 89
all 15861
imp 15862 89
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
all 15867
imp 15868 89
imp 15869 89
all 15870
imp 15871 89
imp 9165 15872
imp 15873 89
imp 15852 15874
imp 15875 89
imp 4613 8426
imp 3591 15877
imp 4589 15878
imp 15876 15879
all 15880
all 15881
all 15882
spec 9366 446 9443
spec 15883 127 15884
spec 15851 112 15885
spec 15845 17 15886
spec 15838 5 15887
mp 13105 15888 2607
mp 8845 15889 2607
mp 8727 15890 2607
mp 1348 15891 2607
mp 1495 15892 2607
subst 15831 15813 112 15893 15827
subst 15812 15813 15811 15830 15894
subst 9580 112 15811 15895 9453
= 1 7293
subst 15897 7290 9458 9587 9585
= 15809 7514
* 590 69
refl 15900
law 15901
subst 15899 69 7315 7525 15902
subst 15810 9625 9458 9766 15903
subst 15810 9458 7290 15898 15904
subst 15810 7290 15811 15896 15905
subst 15808 69 193 2607 15906
mp 15795 15807 15907
mp 15792 2607 15908
intro 15909
gen 15910
mp 7183 7262 15911
intro 15912
dne 15913
mp 15791 2607 15914
intro 15915
gen 15916
mp 7177 7178 15917
intro 15918
dne 15919
mp 15790 2607 15920
intro 15921
gen 15922
mp 7171 7172 15923
intro 15924
dne 15925
mp 11210 2607 15926
intro 15927
gen 15928
mp 7171 7172 15929
intro 15930
dne 15931
mp 37 2607 15932
intro 15933
gen 15934
mp 1310 7144 15935
intro 15936
dne 15937
mp 104 2607 15938
intro 15939
spec 9863 1 9895
mp 1305 15941 2607
mp 1427 15942 2607
subst 6083 1 0 15943 6085
subst 2247 0 1 15944 9898
mp 104 2607 15945
intro 15946
mp 7135 15940 15947
intro 15948
dne 15949
intro 15950
intro 15951
gen 15952
gen 15953
gen 15954
gen 15955
mp 1433 15789 15956
intro 15957
mp 1268 2607 2607
intro 15959
intro 15960
mp 1295 2607 15961
intro 15962
dne 15963
mp 1267 15964 2607
intro 15965
intro 15966
gen 15967
gen 15968
gen 15969
mp 1301 15958 15970
intro 15971
mp 1173 2607 2607
intro 15973
intro 15974
mp 1175 2607 15975
intro 15976
dne 15977
mp 1034 15978 15613
= 15813 112
= 15814 127
* 2230 597
= 15982 446
* 5532 765
= 15984 590
* 5570 798
= 15986 1
= 1 597
= 3544 1050
imp 15989 89
all 15990
imp 15991 89
+ 1055 798
= 17 15993
imp 15994 89
all 15995
imp 15996 89
imp 15997 89
imp 15992 15998
imp 15999 89
imp 16000 89
imp 1045 16001
imp 16002 89
imp 16003 89
imp 258 16004
imp 16005 89
imp 16006 89
all 16007
imp 16008 89
imp 16009 89
all 16010
imp 16011 89
= 3743 2795
imp 16013 89
all 16014
imp 16015 89
+ 2800 1036
= 17 16017
imp 16018 89
all 16019
imp 16020 89
imp 16021 89
imp 16016 16022
imp 16023 89
imp 16024 89
imp 2792 16025
imp 16026 89
imp 16027 89
imp 258 16028
imp 16029 89
imp 16030 89
all 16031
imp 16032 89
imp 16033 89
all 16034
imp 16035 89
= 740 2795
imp 16037 89
all 16038
imp 16039 89
+ 2800 112
= 17 16041
imp 16042 89
all 16043
imp 16044 89
imp 16045 89
imp 16040 16046
imp 16047 89
imp 16048 89
imp 2792 16049
imp 16050 89
imp 16051 89
imp 258 16052
imp 16053 89
imp 16054 89
all 16055
imp 16056 89
imp 16057 89
all 16058
imp 16059 89
imp 16060 5926
imp 16036 16061
= 740 3566
imp 16063 89
all 16064
imp 16065 89
+ 3571 112
= 17 16067
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
imp 16066 16072
imp 16073 89
imp 16074 89
imp 3563 16075
imp 16076 89
imp 16077 89
imp 258 16078
imp 16079 89
imp 16080 89
all 16081
imp 16082 89
imp 16083 89
all 16084
imp 16085 89
imp 16086 104
imp 8905 16087
all 16088
spec 1020 1036 2607
spec 16089 590 16090
spec 16062 17 16091
mp 16012 16092 2607
mp 1075 16093 2607
refl 590
law 16095
subst 15988 590 17 16094 16096
* 5983 798
= 16098 112
= 2774 1087
imp 16100 89
all 16101
imp 16102 89
+ 1092 765
= 17 16104
imp 16105 89
all 16106
imp 16107 89
imp 16108 89
imp 16103 16109
imp 16110 89
imp 16111 89
imp 1083 16112
imp 16113 89
imp 16114 89
imp 258 16115
imp 16116 89
imp 16117 89
all 16118
imp 16119 89
imp 16120 89
all 16121
imp 16122 89
= 740 1050
imp 16124 89
all 16125
imp 16126 89
+ 1055 112
= 17 16128
imp 16129 89
all 16130
imp 16131 89
imp 16132 89
imp 16127 16133
imp 16134 89
imp 16135 89
imp 1045 16136
imp 16137 89
imp 16138 89
imp 258 16139
imp 16140 89
imp 16141 89
all 16142
imp 16143 89
imp 16144 89
all 16145
imp 16146 89
imp 16147 4905
imp 16012 16148
imp 16060 104
imp 4613 16150
all 16151
spec 1020 798 2607
spec 16152 446 16153
spec 16149 5 16154
mp 16123 16155 2607
mp 1112 16156 2607
refl 446
law 16158
subst 5381 446 5 16157 16159
* 70 798
= 16161 112
= 1023 1323
imp 16163 89
all 16164
imp 16165 89
+ 1328 597
= 17 16167
imp 16168 89
all 16169
imp 16170 89
imp 16171 89
imp 16166 16172
imp 16173 89
imp 16174 89
imp 1320 16175
imp 16176 89
imp 16177 89
imp 258 16178
imp 16179 89
imp 16180 89
all 16181
imp 16182 89
imp 16183 89
all 16184
imp 16185 89
= 2774 1650
imp 16187 89
all 16188
imp 16189 89
+ 1655 765
= 17 16191
imp 16192 89
all 16193
imp 16194 89
imp 16195 89
imp 16190 16196
imp 16197 89
imp 16198 89
imp 1647 16199
imp 16200 89
imp 16201 89
imp 258 16202
imp 16203 89
imp 16204 89
all 16205
imp 16206 89
imp 16207 89
all 16208
imp 16209 89
imp 8807 5812
imp 16210 16211
imp 8751 104
imp 1112 16213
all 16214
spec 1020 597 2607
spec 16215 127 16216
spec 16212 1 16217
mp 16186 16218 2607
imp 589 297
all 16220
all 16221
s 2088
= 637 16223
imp 16224 89
all 16225
imp 16226 89
* 1 16223
+ 16228 127
= 17 16229
imp 16230 89
all 16231
imp 16232 89
imp 16233 89
imp 16227 16234
imp 16235 89
imp 16236 89
imp 16222 16237
imp 16238 89
imp 16239 89
imp 258 16240
imp 16241 89
imp 16242 89
all 16243
imp 16244 89
imp 16245 89
all 16246
imp 16247 89
+ 798 597
= 1035 16249
= 4904 7561
= 127 765
imp 16251 16252
spec 5921 597 5922
spec 16253 798 16254
+ 1036 127
= 16256 1
+ 1036 765
= 1 16258
refl 16249
law 16260
subst 16259 16249 1036 2607 16261
subst 16257 1036 16249 16262 2607
mp 16250 16255 16263
subst 16248 112 597 16264 2607
mp 7220 16219 16265
subst 5352 127 1 16266 5929
subst 16162 1 127 16267 2607
subst 16099 5 446 16160 16268
subst 15987 17 590 16097 16269
intro 16270
mp 1148 2607 2607
intro 16272
intro 16273
mp 1150 2607 16274
intro 16275
dne 16276
mp 1148 16271 16277
intro 16278
intro 15733
intro 16280
mp 1150 2607 16281
intro 16282
dne 16283
mp 1146 16279 16284
intro 16285
mp 1151 2607 2607
intro 16287
intro 16288
mp 1153 2607 16289
intro 16290
dne 16291
mp 1151 16286 16292
intro 16293
mp 1112 2607 2607
intro 16295
intro 16296
mp 1153 2607 16297
intro 16298
dne 16299
mp 1112 16294 16300
intro 16301
mp 1154 2607 2607
intro 16303
intro 16304
mp 1156 2607 16305
intro 16306
dne 16307
mp 1154 16302 16308
intro 16309
mp 1075 2607 2607
intro 16311
intro 16312
mp 1156 2607 16313
intro 16314
dne 16315
mp 1075 16310 16316
intro 16317
mp 1157 2607 2607
intro 16319
intro 16320
mp 1159 2607 16321
intro 16322
dne 16323
mp 1157 16318 16324
intro 16325
mp 1037 2607 2607
intro 16327
intro 16328
mp 1159 2607 16329
intro 16330
dne 16331
mp 1037 16326 16332
intro 16333
mp 1160 16334 2607
mp 15985 2607 16335
intro 16336
gen 16337
mp 1162 2607 16338
intro 16339
dne 16340
mp 15983 2607 16341
intro 16342
gen 16343
mp 1165 2607 16344
intro 16345
dne 16346
mp 15981 2607 16347
intro 16348
gen 16349
mp 1168 2607 16350
intro 16351
dne 16352
mp 15980 2607 16353
intro 16354
gen 16355
mp 1171 15979 16356
intro 16357
dne 16358
intro 16359
intro 16360
intro 16361
intro 16362
intro 16363
gen 16364
gen 16365
gen 16366
gen 16367
gen 16368
gen 16369
gen 16370
mp 1263 15972 16371
intro 16372
= 169 1022
imp 16374 89
all 16375
imp 16376 89
imp 16377 297
all 16378
all 16379
* 1794 5
s 16381
= 637 16382
imp 16383 89
all 16384
imp 16385 89
* 1 16382
+ 16387 127
= 17 16388
imp 16389 89
all 16390
imp 16391 89
imp 16392 89
imp 16386 16393
imp 16394 89
imp 16395 89
imp 16380 16396
imp 16397 89
imp 16398 89
imp 258 16399
imp 16400 89
imp 16401 89
all 16402
imp 16403 89
imp 16404 89
all 16405
imp 16406 89
= 740 16382
imp 16408 89
all 16409
imp 16410 89
+ 16387 112
= 17 16412
imp 16413 89
all 16414
imp 16415 89
imp 16416 89
imp 16411 16417
imp 16418 89
imp 16419 89
imp 16380 16420
imp 16421 89
imp 16422 89
imp 258 16423
imp 16424 89
imp 16425 89
all 16426
imp 16427 89
imp 16428 89
all 16429
imp 16430 89
imp 16431 104
imp 16407 16432
all 16433
all 16434
imp 1020 16435
all 16436
imp 917 104
imp 1596 16438
all 16439
all 16440
ind 1020
spec 919 1 2607
mp 917 16443 2607
subst 6083 1 51 16444 6085
spec 919 5 2607
mp 1596 16446 2607
subst 2247 51 1 16445 16447
intro 16448
intro 16449
gen 16450
gen 16451
mp 16441 16442 16452
= 17 385
imp 16454 89
imp 1146 16455
imp 16456 89
imp 16457 89
all 16458
= 169 1222
imp 16460 89
all 16461
imp 16462 89
imp 16463 297
all 16464
all 16465
* 6565 5
s 16467
= 740 16468
imp 16469 89
all 16470
imp 16471 89
* 1 16468
+ 16473 112
= 17 16474
imp 16475 89
all 16476
imp 16477 89
imp 16478 89
imp 16472 16479
imp 16480 89
imp 16481 89
imp 16466 16482
imp 16483 89
imp 16484 89
imp 258 16485
imp 16486 89
imp 16487 89
all 16488
imp 16489 89
imp 16490 89
all 16491
imp 16492 89
= 5 646
imp 16494 89
imp 7249 16495
imp 16496 89
imp 16497 89
all 16498
imp 16499 89
imp 16493 16500
spec 988 17 2607
spec 16501 5 16502
mp 16407 16503 2607
= 17 646
imp 16505 89
imp 7249 16506
imp 16507 89
imp 16508 89
all 16509
= 637 16468
imp 16511 89
all 16512
imp 16513 89
+ 16473 127
= 17 16515
imp 16516 89
all 16517
imp 16518 89
imp 16519 89
imp 16514 16520
imp 16521 89
imp 16522 89
imp 16466 16523
imp 16524 89
imp 16525 89
imp 258 16526
imp 16527 89
imp 16528 89
all 16529
imp 16530 89
imp 16531 89
all 16532
imp 16533 89
= 169 1187
imp 16535 89
all 16536
imp 16537 89
imp 16538 297
all 16539
all 16540
* 6629 5
s 16542
= 740 16543
imp 16544 89
all 16545
imp 16546 89
* 1 16543
+ 16548 112
= 17 16549
imp 16550 89
all 16551
imp 16552 89
imp 16553 89
imp 16547 16554
imp 16555 89
imp 16556 89
imp 16541 16557
imp 16558 89
imp 16559 89
imp 258 16560
imp 16561 89
imp 16562 89
all 16563
imp 16564 89
imp 16565 89
all 16566
imp 16567 89
= 5 12215
imp 16569 89
imp 7169 16570
imp 16571 89
imp 16572 89
all 16573
imp 16574 89
imp 16568 16575
spec 988 112 2607
spec 16576 5 16577
mp 16534 16578 2607
= 12854 1
mp 16505 2607 2607
intro 16581
intro 16582
mp 16507 2607 16583
intro 16584
dne 16585
subst 2188 17 646 16586 6125
= 12854 12215
imp 7169 2247
imp 1461 16589
imp 8200 104
imp 1372 16591
all 16592
spec 16593 5 2607
spec 16590 1 16594
= 112 643
imp 16596 89
imp 1495 16597
mp 1495 2607 2607
intro 16599
intro 16600
mp 16598 2607 16601
intro 16602
dne 16603
mp 1495 16595 16604
mp 7249 2607 2607
intro 16606
intro 16607
mp 16507 2607 16608
intro 16609
dne 16610
mp 7249 16605 16611
refl 643
law 16613
subst 16588 5 1 16612 16614
subst 16580 646 17 16587 16615
mp 16596 2607 2607
intro 16617
intro 16618
mp 16598 2607 16619
intro 16620
dne 16621
subst 15812 643 17 16616 16622
mp 11210 2607 16623
intro 16624
gen 16625
mp 16510 16579 16626
intro 16627
dne 16628
mp 37 2607 16629
intro 16630
gen 16631
mp 16459 16504 16632
intro 16633
dne 16634
intro 16635
intro 16636
gen 16637
gen 16638
intro 16639
gen 16640
mp 16437 16453 16641
mp 1021 16373 16642
intro 16643
imp 944 326
all 16645
imp 991 16646
all 16647
imp 917 326
all 16649
ind 991
spec 317 0 2607
subst 326 51 1 16445 16652
intro 16653
gen 16654
mp 16650 16651 16655
= 5 385
imp 16657 89
imp 1146 16658
imp 16659 89
imp 16660 89
all 16661
imp 16662 89
imp 16431 16663
spec 988 5 2607
spec 16664 1 16665
mp 944 16666 2607
subst 2207 5 979 2607 6076
= 313 643
imp 16669 89
all 16670
imp 16671 89
imp 326 16672
imp 5759 16673
spec 333 168 2607
spec 16674 1 16675
spec 317 17 2607
mp 5755 16676 16677
imp 1146 326
spec 16679 1 2607
mp 978 16680 2607
mp 326 16678 16681
subst 326 979 5 16668 16682
intro 16683
mp 980 2607 2607
intro 16685
intro 16686
mp 982 2607 16687
intro 16688
dne 16689
mp 980 16684 16690
intro 16691
mp 978 2607 2607
intro 16693
intro 16694
mp 982 2607 16695
intro 16696
dne 16697
mp 978 16692 16698
intro 16699
mp 983 16700 2607
mp 322 2607 16701
intro 16702
gen 16703
mp 985 16667 16704
intro 16705
dne 16706
intro 16707
gen 16708
intro 16709
gen 16710
mp 16648 16656 16711
mp 992 16644 16712
intro 16713
imp 16459 89
= 112 646
imp 16716 89
imp 7249 16717
imp 16718 89
imp 16719 89
all 16720
imp 16721 89
s 12854
= 7 16723
imp 16724 89
all 16725
imp 16726 89
* 1 16723
+ 16728 5
= 112 16729
imp 16730 89
all 16731
imp 16732 89
imp 16733 89
imp 16727 16734
imp 16735 89
imp 16736 89
all 16737
= 446 270
imp 16739 89
all 16740
imp 16741 89
imp 16742 89
imp 268 16743
imp 16744 89
imp 16745 89
all 16746
imp 16747 89
all 16748
spec 417 5 2607
spec 16749 1 16750
spec 415 112 16751
= 127 12215
imp 16753 89
imp 7169 16754
imp 16755 89
imp 16756 89
all 16757
imp 16758 89
spec 16757 1 2607
= 127 251
imp 16761 89
all 16762
imp 16763 89
imp 16764 89
imp 249 16765
imp 16766 89
= 590 270
imp 16768 89
all 16769
imp 16770 89
imp 16771 89
imp 268 16772
imp 16773 89
= 590 289
imp 16775 89
all 16776
imp 16777 89
imp 16778 89
imp 287 16779
imp 16780 89
imp 16774 16781
imp 1116 16782
all 16783
all 16784
= 169 1121
imp 16786 89
all 16787
imp 16788 89
+ 1126 17
= 127 16790
imp 16791 89
all 16792
imp 16793 89
imp 16794 89
imp 16789 16795
imp 16796 89
imp 16797 89
imp 16785 16798
imp 16799 89
imp 16800 89
imp 16767 16801
imp 16802 89
imp 16803 89
all 16804
imp 16805 89
spec 7247 17 2607
s 6405
= 243 16808
imp 16809 89
all 16810
imp 16811 89
* 1 16808
+ 16813 51
= 112 16814
imp 16815 89
all 16816
imp 16817 89
imp 16818 89
imp 16812 16819
imp 16820 89
* 281 127
s 16822
= 280 16823
imp 16824 89
all 16825
imp 16826 89
* 1 16823
+ 16828 278
= 446 16829
imp 16830 89
all 16831
imp 16832 89
imp 16833 89
imp 16827 16834
imp 16835 89
imp 822 16836
imp 948 16837
all 16838
all 16839
imp 16840 16737
imp 16841 89
imp 16842 89
imp 16821 16843
imp 16844 89
spec 16804 5 2607
mp 16821 2607 2607
= 7 462
imp 16848 89
all 16849
imp 16850 89
* 1 462
+ 16852 5
= 590 16853
imp 16854 89
all 16855
imp 16856 89
imp 16857 89
imp 16851 16858
imp 16859 89
+ 16223 1
* 10383 446
s 16862
= 16861 16863
imp 16864 89
all 16865
imp 16866 89
* 1 16863
+ 16868 2088
= 590 16869
imp 16870 89
all 16871
imp 16872 89
imp 16873 89
imp 16867 16874
imp 16875 89
imp 16860 16876
imp 6704 16877
* 281 590
s 16879
= 280 16880
imp 16881 89
all 16882
imp 16883 89
* 1 16880
+ 16885 278
= 597 16886
imp 16887 89
all 16888
imp 16889 89
imp 16890 89
imp 16884 16891
imp 16892 89
imp 606 16893
imp 16538 16894
all 16895
spec 16896 5 2607
spec 16878 1 16897
= 3273 1022
imp 16899 89
all 16900
imp 16901 89
= 4563 5
imp 16903 89
all 16904
imp 16905 89
imp 16906 4142
imp 5596 16907
spec 15773 590 15774
spec 16908 848 16909
mp 948 16910 2607
spec 102 590 2607
mp 16902 16911 16912
mp 16377 16898 16913
mp 822 16914 2607
intro 16915
intro 16916
gen 16917
gen 16918
mp 16840 2607 16919
mp 16736 16920 2607
intro 16921
mp 16842 16847 16922
intro 16923
mp 16845 16846 16924
intro 16925
mp 16806 16807 16926
intro 16927
mp 7249 2607 16928
+ 953 1
* 1794 17
s 16931
= 16930 16932
imp 16933 89
all 16934
imp 16935 89
* 1 16932
+ 16937 952
= 112 16938
imp 16939 89
all 16940
imp 16941 89
imp 16942 89
imp 16936 16943
imp 16944 89
= 637 16932
imp 16946 89
all 16947
imp 16948 89
+ 16937 127
= 112 16950
imp 16951 89
all 16952
imp 16953 89
imp 16954 89
imp 16949 16955
imp 16956 89
* 6565 112
s 16958
= 1046 16959
imp 16960 89
all 16961
imp 16962 89
* 1 16959
+ 16964 446
= 127 16965
imp 16966 89
all 16967
imp 16968 89
imp 16969 89
imp 16963 16970
imp 16971 89
= 7 16959
imp 16973 89
all 16974
imp 16975 89
+ 16964 5
= 127 16977
imp 16978 89
all 16979
imp 16980 89
imp 16981 89
imp 16976 16982
imp 16983 89
imp 16984 15812
imp 16972 16985
* 6629 127
s 16987
= 169 16988
imp 16989 89
all 16990
imp 16991 89
* 1 16988
+ 16993 17
= 446 16994
imp 16995 89
all 16996
imp 16997 89
imp 16998 89
imp 16992 16999
imp 17000 89
= 7 16988
imp 17002 89
all 17003
imp 17004 89
+ 16993 5
= 446 17006
imp 17007 89
all 17008
imp 17009 89
imp 17010 89
imp 17005 17011
imp 17012 89
imp 17013 104
imp 17001 17014
all 17015
= 169 462
imp 17017 89
all 17018
imp 17019 89
+ 16852 17
= 590 17021
imp 17022 89
all 17023
imp 17024 89
imp 17025 89
imp 17020 17026
imp 17027 89
imp 16860 104
imp 17028 17029
all 17030
all 17031
= 597 540
imp 17033 89
all 17034
imp 17035 89
imp 17036 89
imp 538 17037
imp 17038 89
= 597 692
imp 17040 89
all 17041
imp 17042 89
imp 17043 89
imp 691 17044
imp 17045 89
imp 17046 104
imp 17039 17047
all 17048
all 17049
all 17050
spec 705 17 2607
spec 17051 5 17052
spec 17032 636 17053
spec 17016 112 17054
spec 16986 646 17055
mp 16957 17056 2607
= 2338 848
imp 17058 89
all 17059
imp 17060 89
s 12857
= 7 17062
imp 17063 89
all 17064
imp 17065 89
* 1 17062
+ 17067 5
= 127 17068
imp 17069 89
all 17070
imp 17071 89
imp 17072 89
imp 17066 17073
imp 17074 89
+ 1121 1
= 17076 16959
imp 17077 89
all 17078
imp 17079 89
+ 16964 1120
= 127 17081
imp 17082 89
all 17083
imp 17084 89
imp 17085 89
imp 17080 17086
imp 17087 89
imp 17075 17088
imp 17061 17089
imp 16377 16837
all 17091
spec 17092 127 2607
spec 17090 1 17093
mp 4207 17094 4255
mp 16736 17095 2607
mp 16945 17057 17096
mp 16716 16929 17097
intro 17098
mp 16719 16760 17099
intro 17100
mp 16759 2607 17101
intro 17102
gen 17103
mp 16738 16752 17104
intro 17105
dne 17106
intro 17107
mp 932 2607 2607
intro 17109
intro 17110
mp 934 2607 17111
intro 17112
dne 17113
mp 932 17108 17114
intro 17115
mp 855 2607 2607
intro 17117
intro 17118
mp 934 2607 17119
intro 17120
dne 17121
mp 855 17116 17122
intro 17123
mp 935 2607 2607
intro 17125
intro 17126
mp 937 2607 17127
intro 17128
dne 17129
mp 935 17124 17130
intro 17131
mp 258 2607 2607
intro 17133
intro 17134
mp 937 2607 17135
intro 17136
dne 17137
mp 258 17132 17138
intro 17139
mp 938 17140 2607
mp 16722 2607 17141
intro 17142
gen 17143
mp 940 2607 17144
intro 17145
dne 17146
mp 16715 2607 17147
intro 17148
gen 17149
mp 943 2607 17150
intro 17151
dne 17152
intro 17153
gen 17154
gen 17155
mp 989 16714 17156
intro 17157
= 5 51
= 17 51
= 637 16808
imp 17161 89
all 17162
imp 17163 89
+ 16813 127
= 112 17165
imp 17166 89
all 17167
imp 17168 89
imp 17169 89
imp 17164 17170
imp 17171 89
= 7 16808
imp 17173 89
all 17174
imp 17175 89
+ 16813 5
= 112 17177
imp 17178 89
all 17179
imp 17180 89
imp 17181 89
imp 17176 17182
imp 17183 89
imp 17184 5538
imp 17172 17185
s 5147
= 169 17187
imp 17188 89
all 17189
imp 17190 89
* 1 17187
+ 17192 17
= 127 17193
imp 17194 89
all 17195
imp 17196 89
imp 17197 89
imp 17191 17198
imp 17199 89
= 7 17187
imp 17201 89
all 17202
imp 17203 89
+ 17192 5
= 127 17205
imp 17206 89
all 17207
imp 17208 89
imp 17209 89
imp 17204 17210
imp 17211 89
imp 17212 104
imp 17200 17213
all 17214
= 590 540
imp 17216 89
all 17217
imp 17218 89
imp 17219 89
imp 538 17220
imp 17221 89
= 590 692
imp 17223 89
all 17224
imp 17225 89
imp 17226 89
imp 691 17227
imp 17228 89
imp 17229 104
imp 17222 17230
all 17231
all 17232
all 17233
spec 705 5 2607
spec 17234 1 17235
spec 703 0 17236
spec 17215 17 17237
spec 17186 51 17238
mp 905 17239 2607
mp 258 17240 2607
intro 17241
mp 905 2607 2607
intro 17243
intro 17244
mp 907 2607 17245
intro 17246
dne 17247
mp 905 17242 17248
intro 17249
mp 300 2607 2607
intro 17251
intro 17252
mp 907 2607 17253
intro 17254
dne 17255
mp 300 17250 17256
intro 17257
mp 908 2607 2607
intro 17259
intro 17260
mp 910 2607 17261
intro 17262
dne 17263
mp 908 17258 17264
intro 17265
mp 910 2607 17135
intro 17267
dne 17268
mp 258 17266 17269
intro 17270
mp 911 17271 2607
mp 17160 2607 17272
intro 17273
gen 17274
mp 913 2607 17275
intro 17276
dne 17277
mp 17159 2607 17278
intro 17279
gen 17280
mp 916 2607 17281
intro 17282
dne 17283
intro 17284
gen 17285
mp 920 17158 17286
intro 17287
imp 944 89
all 17289
imp 17290 89
imp 892 17291
all 17292
imp 917 89
all 17294
imp 17295 89
ind 892
spec 17294 51 2607
mp 312 17298 2607
intro 17299
mp 17296 17297 17300
imp 16431 89
all 17302
imp 17303 89
spec 17302 58 2607
s 6505
+ 17306 1
= 17307 16382
imp 17308 89
all 17309
imp 17310 89
+ 16387 6505
= 17 17312
imp 17313 89
all 17314
imp 17315 89
imp 17316 89
imp 17311 17317
imp 17318 89
imp 17319 89
imp 16380 17320
imp 17321 89
imp 17322 89
imp 258 17323
imp 17324 89
imp 17325 89
all 17326
imp 17327 89
imp 17328 89
all 17329
imp 17330 89
imp 978 17331
spec 888 5 2607
spec 17332 1 17333
mp 847 17334 2607
mp 886 17305 17335
intro 17336
mp 17304 2607 17337
intro 17338
gen 17339
mp 891 2607 17340
intro 17341
dne 17342
intro 17343
gen 17344
mp 17293 17301 17345
mp 893 17288 17346
intro 17347
* 638 127
s 17349
+ 17350 1
= 17351 16382
imp 17352 89
all 17353
imp 17354 89
+ 16387 17349
= 17 17356
imp 17357 89
all 17358
imp 17359 89
imp 17360 89
imp 17355 17361
imp 17362 89
imp 17363 89
imp 16380 17364
imp 17365 89
imp 17366 89
imp 258 17367
imp 17368 89
imp 17369 89
all 17370
imp 17371 89
imp 17372 89
all 17373
imp 17374 89
* 848 446
s 17376
+ 17377 1
= 17378 16468
imp 17379 89
all 17380
imp 17381 89
+ 16473 17376
= 17 17383
imp 17384 89
all 17385
imp 17386 89
imp 17387 89
imp 17382 17388
imp 17389 89
imp 17390 89
imp 16466 17391
imp 17392 89
imp 17393 89
imp 258 17394
imp 17395 89
imp 17396 89
all 17397
imp 17398 89
imp 17399 89
all 17400
imp 17401 89
= 7 459
imp 17403 89
all 17404
imp 17405 89
* 1 459
+ 17407 5
= 590 17408
imp 17409 89
all 17410
imp 17411 89
imp 17412 89
imp 17406 17413
imp 17414 89
imp 17415 277
imp 16463 17416
all 17417
all 17418
imp 17419 89
imp 17390 17420
imp 17421 89
imp 17422 89
all 17423
imp 17424 89
imp 17425 89
all 17426
imp 606 277
imp 16538 17428
all 17429
all 17430
imp 17431 89
imp 16556 17432
imp 17433 89
imp 17434 89
all 17435
imp 17436 89
imp 17437 89
all 17438
imp 17439 89
* 380 17
= 798 767
imp 17442 89
all 17443
imp 17444 89
imp 17445 89
imp 764 17446
imp 17447 89
imp 17448 277
imp 758 17449
all 17450
all 17451
imp 17452 89
imp 754 17453
imp 17454 89
imp 17455 89
all 17456
imp 17457 89
imp 17458 89
all 17459
imp 17460 89
all 17461
all 17462
spec 790 5 2607
spec 17463 1 17464
spec 788 380 17465
spec 17440 17441 17466
* 1022 590
s 17468
+ 17469 1
= 17470 16543
imp 17471 89
all 17472
imp 17473 89
+ 16548 17468
= 17 17475
imp 17476 89
all 17477
imp 17478 89
imp 17479 89
imp 17474 17480
imp 17481 89
imp 17482 89
imp 16541 17483
imp 17484 89
imp 17485 89
imp 258 17486
imp 17487 89
imp 17488 89
all 17489
imp 17490 89
imp 17491 89
all 17492
imp 17493 89
* 1222 597
s 17495
+ 17496 1
= 17497 11116
imp 17498 89
all 17499
imp 17500 89
+ 11121 17495
= 17 17502
imp 17503 89
all 17504
imp 17505 89
imp 17506 89
imp 17501 17507
imp 17508 89
imp 17509 89
imp 11114 17510
imp 17511 89
imp 17512 89
imp 258 17513
imp 17514 89
imp 17515 89
all 17516
imp 17517 89
imp 17518 89
all 17519
imp 17520 89
= 112 251
imp 17522 89
all 17523
imp 17524 89
imp 17525 89
imp 249 17526
imp 17527 89
= 446 289
imp 17529 89
all 17530
imp 17531 89
imp 17532 89
imp 287 17533
imp 17534 89
imp 16745 17535
imp 16538 17536
all 17537
all 17538
= 112 17475
imp 17540 89
all 17541
imp 17542 89
imp 17543 89
imp 17474 17544
imp 17545 89
imp 17546 89
imp 17539 17547
imp 17548 89
imp 17549 89
imp 17528 17550
imp 17551 89
imp 17552 89
all 17553
imp 17554 89
spec 17519 5 2607
spec 17553 1 2607
= 243 17187
imp 17558 89
all 17559
imp 17560 89
+ 17192 51
= 127 17562
imp 17563 89
all 17564
imp 17565 89
imp 17566 89
imp 17561 17567
imp 17568 89
= 313 1022
imp 17570 89
all 17571
imp 17572 89
s 5149
= 7 17574
imp 17575 89
all 17576
imp 17577 89
* 1 17574
+ 17579 5
= 446 17580
imp 17581 89
all 17582
imp 17583 89
imp 17584 89
imp 17578 17585
imp 17586 89
imp 17587 17184
imp 17573 17588
spec 17418 0 2607
spec 17589 51 17590
spec 317 446 2607
mp 4215 17591 17592
mp 17569 17593 2607
mp 258 2607 17594
= 5 597
imp 17596 89
* 281 446
s 17598
= 280 17599
imp 17600 89
all 17601
imp 17602 89
* 1 17599
+ 17604 278
= 590 17605
imp 17606 89
all 17607
imp 17608 89
imp 17609 89
imp 17603 17610
imp 17611 89
= 11097 1222
imp 17613 89
all 17614
imp 17615 89
= 10384 1187
imp 17617 89
all 17618
imp 17619 89
* 10383 590
s 17621
= 7 17622
imp 17623 89
all 17624
imp 17625 89
* 1 17622
+ 17627 5
= 597 17628
imp 17629 89
all 17630
imp 17631 89
imp 17632 89
imp 17626 17633
imp 17634 89
* 10383 127
s 17636
= 7 17637
imp 17638 89
all 17639
imp 17640 89
* 1 17637
+ 17642 5
= 446 17643
imp 17644 89
all 17645
imp 17646 89
imp 17647 89
imp 17641 17648
imp 17649 89
imp 17635 17650
imp 17620 17651
imp 774 17415
imp 11111 17653
all 17654
spec 17655 6 2607
spec 17652 58 17656
= 10384 6
imp 17658 89
all 17659
imp 17660 89
imp 4142 17661
spec 175 6 2607
spec 17662 597 17663
mp 1116 17664 2607
mp 17616 17657 17665
* 380 590
s 17667
= 7 17668
imp 17669 89
all 17670
imp 17671 89
* 1 17668
+ 17673 5
= 597 17674
imp 17675 89
all 17676
imp 17677 89
imp 17678 89
imp 17672 17679
imp 17680 89
= 16861 17622
imp 17682 89
all 17683
imp 17684 89
+ 17627 2088
= 597 17686
imp 17687 89
all 17688
imp 17689 89
imp 17690 89
imp 17685 17691
imp 17692 89
imp 17681 17693
imp 5623 17694
* 281 597
s 17696
= 280 17697
imp 17698 89
all 17699
imp 17700 89
* 1 17697
+ 17702 278
= 765 17703
imp 17704 89
all 17705
imp 17706 89
imp 17707 89
imp 17701 17708
imp 17709 89
imp 774 17710
imp 1218 17711
all 17712
spec 17713 5 2607
spec 17695 1 17714
mp 1116 17715 2607
all 17655
imp 1917 808
all 17718
all 17719
= 740 1187
imp 17721 89
all 17722
imp 17723 89
imp 699 17681
imp 17724 17725
imp 17720 17726
* 168 798
s 17728
= 7 17729
imp 17730 89
all 17731
imp 17732 89
* 1 17729
+ 17734 5
= 1036 17735
imp 17736 89
all 17737
imp 17738 89
imp 17739 89
imp 17733 17740
imp 17741 89
imp 17742 774
imp 1738 17743
all 17744
all 17745
imp 17415 774
imp 11111 17747
imp 17746 17748
all 17749
* 168 1036
s 17751
= 7 17752
imp 17753 89
all 17754
imp 17755 89
* 1 17752
+ 17757 5
= 1179 17758
imp 17759 89
all 17760
imp 17761 89
imp 17762 89
imp 17756 17763
imp 17764 89
imp 17765 807
imp 589 17766
all 17767
all 17768
imp 606 807
imp 815 17770
imp 17769 17771
all 17772
all 17773
* 168 1179
s 17775
= 7 17776
imp 17777 89
all 17778
imp 17779 89
* 1 17776
+ 17781 5
= 1084 17782
imp 17783 89
all 17784
imp 17785 89
imp 17786 89
imp 17780 17787
imp 17788 89
= 1036 599
imp 17790 89
all 17791
imp 17792 89
imp 17793 89
imp 596 17794
imp 17795 89
imp 17789 17796
imp 589 17797
all 17798
all 17799
= 765 718
imp 17801 89
all 17802
imp 17803 89
imp 17804 89
imp 716 17805
imp 17806 89
imp 17807 17742
imp 815 17808
imp 17800 17809
all 17810
all 17811
all 17812
* 168 1084
s 17814
= 7 17815
imp 17816 89
all 17817
imp 17818 89
* 1 17815
+ 17820 5
= 1047 17821
imp 17822 89
all 17823
imp 17824 89
imp 17825 89
imp 17819 17826
imp 17827 89
imp 17828 606
imp 589 17829
all 17830
all 17831
imp 822 17765
imp 815 17833
imp 17832 17834
all 17835
all 17836
all 17837
all 17838
= 1076 800
imp 17840 89
all 17841
imp 17842 89
imp 17843 89
imp 797 17844
imp 17845 89
imp 17846 606
imp 589 17847
all 17848
all 17849
= 1084 599
imp 17851 89
all 17852
imp 17853 89
imp 17854 89
imp 596 17855
imp 17856 89
imp 822 17857
imp 815 17858
imp 17850 17859
all 17860
all 17861
all 17862
all 17863
all 17864
spec 831 446 2607
spec 17865 127 17866
spec 17839 112 17867
spec 17813 17 17868
spec 17774 1022 17869
spec 17750 5 17870
spec 17727 1 17871
mp 17717 17872 2607
mp 16463 17873 2607
mp 277 17874 2607
mp 17415 17716 17875
mp 17612 17666 17876
intro 17877
imp 2248 4142
imp 121 17879
spec 210 5 2607
spec 17880 597 17881
= 740 6
imp 17883 89
all 17884
imp 17885 89
imp 17886 121
spec 349 5 2607
spec 17887 597 17888
mp 16463 17889 2607
mp 3001 17882 17890
mp 17597 17891 2607
mp 1116 17878 17892
mp 296 2607 17893
intro 17894
* 6 17
s 17896
+ 17897 1
s 6
* 17899 127
s 17900
= 17898 17901
imp 17902 89
all 17903
imp 17904 89
* 1 17901
+ 17906 17896
= 446 17907
imp 17908 89
all 17909
imp 17910 89
imp 17911 89
imp 17905 17912
imp 17913 89
subst 2207 5 597 2607 6076
+ 1189 1
* 1921 127
s 17917
= 17916 17918
imp 17919 89
all 17920
imp 17921 89
* 1 17918
+ 17923 1188
= 446 17924
imp 17925 89
all 17926
imp 17927 89
imp 17928 89
imp 17922 17929
imp 17930 89
= 7 12219
imp 17932 89
all 17933
imp 17934 89
* 1 12219
+ 17936 5
= 127 17937
imp 17938 89
all 17939
imp 17940 89
imp 17941 89
imp 17935 17942
imp 17943 89
= 1023 12219
imp 17945 89
all 17946
imp 17947 89
+ 17936 597
= 127 17949
imp 17950 89
all 17951
imp 17952 89
imp 17953 89
imp 17948 17954
imp 17955 89
= 2774 12245
imp 17957 89
all 17958
imp 17959 89
* 1 12245
+ 17961 765
= 446 17962
imp 17963 89
all 17964
imp 17965 89
imp 17966 89
imp 17960 17967
imp 17968 89
= 7 12245
imp 17970 89
all 17971
imp 17972 89
+ 17961 5
= 446 17974
imp 17975 89
all 17976
imp 17977 89
imp 17978 89
imp 17973 17979
imp 17980 89
imp 17981 5926
imp 17969 17982
= 169 7775
imp 17984 89
all 17985
imp 17986 89
* 1 7775
+ 17988 17
= 590 17989
imp 17990 89
all 17991
imp 17992 89
imp 17993 89
imp 17987 17994
imp 17995 89
= 7 7775
imp 17997 89
all 17998
imp 17999 89
+ 17988 5
= 590 18001
imp 18002 89
all 18003
imp 18004 89
imp 18005 89
imp 18000 18006
imp 18007 89
imp 18008 104
imp 17996 18009
all 18010
= 169 17668
imp 18012 89
all 18013
imp 18014 89
+ 17673 17
= 597 18016
imp 18017 89
all 18018
imp 18019 89
imp 18020 89
imp 18015 18021
imp 18022 89
imp 17681 104
imp 18023 18024
all 18025
all 18026
= 765 540
imp 18028 89
all 18029
imp 18030 89
imp 18031 89
imp 538 18032
imp 18033 89
= 765 692
imp 18035 89
all 18036
imp 18037 89
imp 18038 89
imp 691 18039
imp 18040 89
imp 18041 104
imp 18034 18042
all 18043
all 18044
all 18045
spec 705 112 2607
spec 18046 17 18047
spec 18027 597 18048
spec 18011 590 18049
spec 17983 1 18050
* 1222 446
s 18052
= 1023 18053
imp 18054 89
all 18055
imp 18056 89
* 1 18053
+ 18058 597
= 590 18059
imp 18060 89
all 18061
imp 18062 89
imp 18063 89
imp 18057 18064
imp 18065 89
= 2774 1222
imp 18067 89
all 18068
imp 18069 89
= 3544 1187
imp 18071 89
all 18072
imp 18073 89
* 1187 590
s 18075
= 7 18076
imp 18077 89
all 18078
imp 18079 89
* 1 18076
+ 18081 5
= 597 18082
imp 18083 89
all 18084
imp 18085 89
imp 18086 89
imp 18080 18087
imp 18088 89
imp 18089 17981
imp 18074 18090
spec 17655 597 2607
spec 18091 590 18092
spec 92 1022 2607
mp 18070 18093 18094
mp 18066 18095 2607
mp 17956 18051 18096
= 169 503
imp 18098 89
all 18099
imp 18100 89
* 1 503
+ 18102 17
= 446 18103
imp 18104 89
all 18105
imp 18106 89
imp 18107 89
imp 18101 18108
imp 18109 89
subst 18110 5 597 2607 2607
mp 17944 18097 18111
subst 17931 590 1 18112 2607
subst 17914 597 5 17915 18113
mp 296 2607 18114
intro 18115
mp 17597 17895 18116
intro 18117
dne 18118
intro 18119
intro 18120
gen 18121
gen 18122
mp 16466 2607 18123
mp 17390 18124 2607
intro 18125
mp 17393 17595 18126
intro 18127
mp 17396 17557 18128
intro 18129
mp 17555 17556 18130
intro 18131
intro 18132
mp 17419 2607 2607
intro 18134
intro 18135
mp 17421 2607 18136
intro 18137
dne 18138
mp 17419 18133 18139
intro 18140
mp 17390 2607 2607
intro 18142
intro 18143
mp 17421 2607 18144
intro 18145
dne 18146
mp 17390 18141 18147
intro 18148
mp 17422 18149 2607
mp 17521 2607 18150
intro 18151
gen 18152
mp 17424 2607 18153
intro 18154
dne 18155
mp 17494 2607 18156
intro 18157
gen 18158
mp 17427 17467 18159
intro 18160
dne 18161
intro 18162
mp 754 2607 2607
intro 18164
intro 18165
mp 837 2607 18166
intro 18167
dne 18168
mp 754 18163 18169
intro 18170
mp 835 2607 2607
intro 18172
intro 18173
mp 837 2607 18174
intro 18175
dne 18176
mp 835 18171 18177
intro 18178
mp 838 2607 2607
intro 18180
intro 18181
mp 840 2607 18182
intro 18183
dne 18184
mp 838 18179 18185
intro 18186
mp 840 2607 17135
intro 18188
dne 18189
mp 258 18187 18190
intro 18191
mp 841 18192 2607
mp 17402 2607 18193
intro 18194
gen 18195
mp 843 2607 18196
intro 18197
dne 18198
mp 17375 2607 18199
intro 18200
gen 18201
mp 846 2607 18202
intro 18203
dne 18204
intro 18205
gen 18206
gen 18207
mp 889 17348 18208
intro 18209
* 380 597
s 18211
= 7 18212
imp 18213 89
all 18214
imp 18215 89
* 1 18212
+ 18217 5
= 765 18218
imp 18219 89
all 18220
imp 18221 89
imp 18222 89
imp 18216 18223
imp 18224 89
imp 18225 89
all 18226
imp 807 89
all 18228
imp 18229 89
= 1036 270
imp 18231 89
all 18232
imp 18233 89
imp 18234 89
imp 268 18235
imp 18236 89
imp 18237 89
all 18238
imp 18239 89
all 18240
spec 417 590 2607
spec 18241 446 18242
spec 18230 5 18243
= 169 18212
imp 18245 89
all 18246
imp 18247 89
+ 18217 17
= 765 18249
imp 18250 89
all 18251
imp 18252 89
imp 18253 89
imp 18248 18254
imp 18255 89
* 636 765
s 18257
= 7 18258
imp 18259 89
all 18260
imp 18261 89
* 1 18258
+ 18263 5
= 798 18264
imp 18265 89
all 18266
imp 18267 89
imp 18268 89
imp 18262 18269
imp 18270 89
* 636 590
s 18272
= 169 18273
imp 18274 89
all 18275
imp 18276 89
* 1 18273
+ 18278 17
= 597 18279
imp 18280 89
all 18281
imp 18282 89
imp 18283 89
imp 18277 18284
imp 18285 89
= 7 18273
imp 18287 89
all 18288
imp 18289 89
+ 18278 5
= 597 18291
imp 18292 89
all 18293
imp 18294 89
imp 18295 89
imp 18290 18296
imp 18297 89
imp 18298 104
imp 18286 18299
* 638 597
s 18301
= 169 18302
imp 18303 89
all 18304
imp 18305 89
* 1 18302
+ 18307 17
= 765 18308
imp 18309 89
all 18310
imp 18311 89
imp 18312 89
imp 18306 18313
imp 18314 89
= 7 18302
imp 18316 89
all 18317
imp 18318 89
+ 18307 5
= 765 18320
imp 18321 89
all 18322
imp 18323 89
imp 18324 89
imp 18319 18325
imp 18326 89
imp 18327 104
imp 18315 18328
all 18329
* 380 765
s 18331
= 169 18332
imp 18333 89
all 18334
imp 18335 89
* 1 18332
+ 18337 17
= 798 18338
imp 18339 89
all 18340
imp 18341 89
imp 18342 89
imp 18336 18343
imp 18344 89
= 7 18332
imp 18346 89
all 18347
imp 18348 89
+ 18337 5
= 798 18350
imp 18351 89
all 18352
imp 18353 89
imp 18354 89
imp 18349 18355
imp 18356 89
imp 18357 104
imp 18345 18358
all 18359
all 18360
= 1036 540
imp 18362 89
all 18363
imp 18364 89
imp 18365 89
imp 538 18366
imp 18367 89
= 1036 692
imp 18369 89
all 18370
imp 18371 89
imp 18372 89
imp 691 18373
imp 18374 89
imp 18375 104
imp 18368 18376
all 18377
all 18378
all 18379
spec 705 446 2607
spec 18380 127 18381
spec 18361 17 18382
spec 18330 1 18383
spec 18300 5 18384
imp 18271 18298
imp 1732 18386
imp 758 17743
all 18388
spec 18389 17 2607
spec 18387 1 18390
mp 1911 18391 2607
mp 18225 18392 2607
mp 16860 18385 18393
mp 17028 18394 2607
subst 18271 1 5 18395 2607
mp 18256 2607 18396
intro 18397
gen 18398
mp 18227 18244 18399
intro 18400
dne 18401
intro 18402
intro 18403
intro 18404
gen 18405
gen 18406
gen 18407
gen 18408
gen 18409
gen 18410
gen 18411
mp 832 18210 18412
intro 18413
imp 445 365
imp 326 18415
all 18416
= 2333 5
imp 18418 89
all 18419
imp 18420 89
imp 18421 89
imp 18417 18422
imp 18423 89
imp 18424 89
imp 326 18425
imp 18426 89
imp 18427 89
all 18428
= 2922 5
imp 18430 89
all 18431
imp 18432 89
imp 18433 89
imp 368 18434
imp 18435 89
imp 18436 89
imp 326 18437
imp 18438 89
imp 18439 89
all 18440
imp 18441 89
spec 378 113 2607
spec 18442 5 18443
imp 807 277
imp 948 18445
all 18446
all 18447
imp 18448 89
imp 1004 18449
imp 18450 89
imp 18451 89
all 18452
imp 18453 89
imp 18454 89
all 18455
imp 18456 89
imp 774 725
imp 758 18458
all 18459
all 18460
imp 18461 89
all 18462
imp 7140 365
imp 326 18464
all 18465
imp 807 725
imp 948 18467
all 18468
all 18469
imp 18470 89
all 18471
imp 18472 89
imp 3051 18473
imp 18466 18474
imp 326 18475
imp 17742 725
imp 589 18477
all 18478
all 18479
imp 18480 89
all 18481
imp 18482 89
imp 4934 18483
imp 368 18484
imp 326 18485
all 18486
= 1179 599
imp 18488 89
all 18489
imp 18490 89
imp 18491 89
imp 596 18492
imp 18493 89
imp 18494 725
imp 589 18495
all 18496
all 18497
imp 18498 89
all 18499
imp 18500 89
imp 16906 18501
imp 368 18502
imp 326 18503
all 18504
all 18505
spec 738 127 2607
spec 18506 112 18507
spec 18487 17 18508
spec 18476 1 18509
mp 326 18510 2607
mp 18417 18511 2607
= 2155 2332
imp 18513 89
all 18514
imp 18515 89
= 1030 1312
imp 18517 89
all 18518
imp 18519 89
imp 18433 3051
imp 18520 18521
spec 4937 3027 4939
spec 18522 1 18523
= 3027 3027
spec 18514 5 2607
refl 3027
law 18527
mp 18525 18526 18528
intro 18529
mp 18516 18524 18530
mp 18421 18531 2607
mp 3041 18512 18532
imp 17742 277
imp 1116 18534
all 18535
all 18536
imp 18537 89
imp 11870 18538
imp 18539 89
imp 18540 89
all 18541
imp 18542 89
imp 18543 89
all 18544
imp 18545 89
= 637 17306
imp 18547 89
all 18548
imp 18549 89
* 1 17306
+ 18551 127
= 5 18552
imp 18553 89
all 18554
imp 18555 89
imp 18556 89
imp 18550 18557
imp 18558 89
= 127 17408
imp 18560 89
all 18561
imp 18562 89
imp 18563 89
imp 17406 18564
imp 18565 89
= 112 17408
imp 18567 89
all 18568
imp 18569 89
imp 18570 89
imp 17406 18571
imp 18572 89
imp 18566 18573
imp 948 18574
all 18575
all 18576
imp 18577 89
imp 18559 18578
imp 18579 89
imp 18580 89
all 18581
imp 7140 494
imp 326 18583
all 18584
imp 2881 575
imp 326 18586
all 18587
s 7174
= 169 18589
imp 18590 89
all 18591
imp 18592 89
* 1 18589
+ 18594 17
= 5 18595
imp 18596 89
all 18597
imp 18598 89
imp 18599 89
imp 18593 18600
imp 18601 89
= 446 599
imp 18603 89
all 18604
imp 18605 89
imp 18606 89
imp 596 18607
imp 18608 89
imp 18609 613
imp 1116 18610
all 18611
all 18612
imp 18613 89
imp 18602 18614
imp 18615 89
imp 18616 89
all 18617
imp 18618 89
imp 361 18619
imp 18588 18620
imp 571 18621
imp 361 450
imp 326 18623
all 18624
= 5 17021
imp 18626 89
all 18627
imp 18628 89
imp 18629 89
imp 17020 18630
imp 18631 89
= 590 767
imp 18633 89
all 18634
imp 18635 89
imp 18636 89
imp 764 18637
imp 18638 89
= 112 767
imp 18640 89
all 18641
imp 18642 89
imp 18643 89
imp 764 18644
imp 18645 89
imp 18639 18646
imp 589 18647
all 18648
all 18649
imp 18650 89
imp 18632 18651
imp 18652 89
imp 18653 89
all 18654
imp 18655 89
imp 445 18656
imp 18625 18657
imp 441 18658
all 18659
spec 629 1 2607
spec 628 5 18661
spec 18660 112 18662
spec 18622 17 18663
mp 322 18664 2607
mp 18585 18665 2607
= 2922 17
imp 18667 89
all 18668
imp 18669 89
= 113 1312
imp 18671 89
all 18672
imp 18673 89
= 128 3062
imp 18675 89
all 18676
imp 18677 89
imp 3166 710
imp 18678 18679
all 3043
spec 125 17 2607
spec 18681 2332 18682
spec 18680 5 18683
= 3189 2332
spec 18672 446 2607
spec 3285 446 3286
mp 18685 18686 18687
intro 18688
mp 18674 18684 18689
mp 18670 18690 2607
mp 117 18666 18691
= 2338 1470
imp 18693 89
all 18694
imp 18695 89
+ 1475 590
= 17 18697
imp 18698 89
all 18699
imp 18700 89
imp 18701 89
imp 18696 18702
imp 18703 89
imp 17765 277
imp 1465 18705
all 18706
all 18707
imp 18708 89
imp 18704 18709
imp 18710 89
imp 18711 89
all 18712
imp 18713 89
imp 18714 89
all 18715
imp 18716 89
spec 18715 1 2607
imp 807 18573
imp 948 18719
all 18720
all 18721
imp 18722 89
imp 18559 18723
imp 18724 89
spec 18541 17 2607
mp 18559 2607 2607
= 446 17674
imp 18728 89
all 18729
imp 18730 89
imp 18731 89
imp 17672 18732
imp 18733 89
= 127 17674
imp 18735 89
all 18736
imp 18737 89
imp 18738 89
imp 17672 18739
imp 18740 89
imp 18734 18741
imp 5596 18742
= 446 767
imp 18744 89
all 18745
imp 18746 89
imp 18747 89
imp 764 18748
imp 18749 89
imp 18639 18750
imp 1465 18751
all 18752
spec 18753 5 2607
spec 18743 1 18754
mp 948 18755 2607
* 380 798
s 18757
= 7 18758
imp 18759 89
all 18760
imp 18761 89
* 1 18758
+ 18763 5
= 1036 18764
imp 18765 89
all 18766
imp 18767 89
imp 18768 89
imp 18762 18769
imp 18770 89
imp 18771 18734
imp 5596 18772
imp 17765 18639
imp 1465 18774
all 18775
spec 18776 5 2607
spec 18773 1 18777
mp 948 18778 2607
mp 807 18779 2607
mp 18566 18756 18780
intro 18781
intro 18782
gen 18783
gen 18784
mp 18722 18727 18785
intro 18786
mp 18725 18726 18787
intro 18788
mp 18543 18718 18789
intro 18790
intro 18791
mp 18577 2607 2607
intro 18793
intro 18794
mp 18579 2607 18795
intro 18796
dne 18797
mp 18577 18792 18798
intro 18799
intro 18727
intro 18801
mp 18579 2607 18802
intro 18803
dne 18804
mp 18559 18800 18805
intro 18806
mp 18580 18807 2607
mp 18717 2607 18808
intro 18809
gen 18810
mp 18582 18692 18811
intro 18812
dne 18813
mp 18546 2607 18814
intro 18815
gen 18816
mp 18463 18533 18817
intro 18818
dne 18819
intro 18820
mp 18421 2607 2607
intro 18822
intro 18823
mp 18423 2607 18824
intro 18825
dne 18826
mp 18421 18821 18827
intro 18828
mp 18417 2607 2607
intro 18830
intro 18831
mp 18423 2607 18832
intro 18833
dne 18834
mp 18417 18829 18835
intro 18836
mp 18424 2607 2607
intro 18838
intro 18839
mp 18426 2607 18840
intro 18841
dne 18842
mp 18424 18837 18843
intro 18844
mp 326 2607 2607
intro 18846
intro 18847
mp 18426 2607 18848
intro 18849
dne 18850
mp 326 18845 18851
intro 18852
mp 18427 18853 2607
mp 18457 2607 18854
intro 18855
gen 18856
mp 18429 18444 18857
intro 18858
dne 18859
gen 18860
gen 18861
gen 18862
gen 18863
mp 791 18414 18864
intro 18865
imp 774 18573
imp 5517 18867
all 18868
all 18869
imp 18870 89
all 18871
imp 18872 89
imp 361 18873
all 18874
spec 18874 5 2607
spec 92 5 2607
mp 11822 18876 18877
intro 18878
= 169 636
imp 18880 89
all 18881
imp 18882 89
imp 18883 18867
all 18884
all 18885
imp 18886 89
all 18887
imp 18888 89
imp 501 18889
imp 18874 18890
all 18891
imp 262 726
all 18893
all 18894
imp 18895 89
all 18896
imp 18897 89
imp 15343 18898
ind 18874
= 0 270
imp 18901 89
all 18902
imp 18903 89
imp 18904 89
imp 268 18905
imp 18906 89
imp 17415 18907
imp 262 18908
all 18909
all 18910
spec 18896 0 2607
imp 97 4142
imp 15376 18913
spec 15773 0 15774
spec 18914 5 18915
mp 262 18916 2607
spec 97 5 2607
mp 15343 18917 18918
mp 11817 15768 18919
intro 18920
dne 18921
intro 18922
intro 18923
gen 18924
gen 18925
mp 18911 18912 18926
intro 18927
intro 18928
mp 18899 18900 18929
mp 361 2607 2607
= 169 638
imp 18932 89
all 18933
imp 18934 89
imp 807 613
imp 18935 18936
all 18937
all 18938
imp 18939 89
all 18940
imp 18941 89
imp 17681 89
all 18943
imp 774 89
all 18945
imp 18946 89
= 798 270
imp 18948 89
all 18949
imp 18950 89
imp 18951 89
imp 268 18952
imp 18953 89
imp 18954 89
all 18955
imp 18956 89
all 18957
spec 417 446 2607
spec 18958 127 18959
spec 18947 5 18960
imp 17742 18646
imp 852 18962
all 18963
all 18964
imp 18965 89
all 18966
imp 18967 89
* 636 446
s 18969
= 169 18970
imp 18971 89
all 18972
imp 18973 89
* 1 18970
+ 18975 17
= 5 18976
imp 18977 89
all 18978
imp 18979 89
imp 18980 89
imp 18974 18981
imp 18982 89
imp 18750 18646
imp 758 18984
all 18985
all 18986
imp 18987 89
imp 18983 18988
imp 18989 89
imp 18990 89
all 18991
= 59 590
imp 18993 89
all 18994
imp 18995 89
imp 7140 18996
imp 326 18997
all 18998
* 638 590
s 19000
= 169 19001
imp 19002 89
all 19003
imp 19004 89
* 1 19001
+ 19006 17
= 5 19007
imp 19008 89
all 19009
imp 19010 89
imp 19011 89
imp 19005 19012
imp 19013 89
= 590 800
imp 19015 89
all 19016
imp 19017 89
imp 19018 89
imp 797 19019
imp 19020 89
= 112 800
imp 19022 89
all 19023
imp 19024 89
imp 19025 89
imp 797 19026
imp 19027 89
imp 19021 19028
imp 948 19029
all 19030
all 19031
imp 19032 89
imp 19014 19033
imp 19034 89
imp 19035 89
all 19036
imp 19037 89
imp 7140 19038
imp 18999 19039
imp 5336 19040
= 313 590
imp 19042 89
all 19043
imp 19044 89
= 59 597
imp 19046 89
all 19047
imp 19048 89
imp 361 19049
imp 326 19050
all 19051
= 5 18249
imp 19053 89
all 19054
imp 19055 89
imp 19056 89
imp 18248 19057
imp 19058 89
= 597 17735
imp 19060 89
all 19061
imp 19062 89
imp 19063 89
imp 17733 19064
imp 19065 89
= 112 17735
imp 19067 89
all 19068
imp 19069 89
imp 19070 89
imp 17733 19071
imp 19072 89
imp 19066 19073
imp 589 19074
all 19075
all 19076
imp 19077 89
imp 19059 19078
imp 19079 89
imp 19080 89
all 19081
imp 19082 89
imp 2881 19083
imp 19052 19084
imp 19045 19085
all 19086
= 765 599
imp 19088 89
all 19089
imp 19090 89
imp 19091 89
imp 596 19092
imp 19093 89
imp 19094 613
imp 589 19095
all 19096
all 19097
imp 19098 89
imp 585 19099
imp 19100 89
imp 19101 89
all 19102
imp 19103 89
imp 361 19104
imp 578 19105
imp 571 19106
all 19107
all 19108
spec 629 5 2607
spec 19109 112 19110
spec 19087 17 19111
spec 19041 1 19112
mp 441 19113 2607
= 8 597
imp 19115 89
all 19116
imp 19117 89
imp 19118 18996
imp 326 19119
spec 19120 1 2607
mp 326 19121 2607
imp 3041 108
imp 10648 19123
spec 125 1 2607
spec 124 112 19125
spec 19124 446 19126
mp 445 19127 2607
mp 10870 19128 2607
mp 2881 19122 19129
intro 19130
intro 19131
gen 19132
mp 453 19114 19133
= 3273 127
imp 19135 89
all 19136
imp 19137 89
imp 16906 108
imp 3001 19139
spec 124 590 19125
spec 19140 112 19141
* 636 597
s 19143
= 7 19144
imp 19145 89
all 19146
imp 19147 89
* 1 19144
+ 19149 5
= 765 19150
imp 19151 89
all 19152
imp 19153 89
imp 19154 89
imp 19148 19155
imp 19156 89
imp 19157 4061
= 8 798
imp 19159 89
all 19160
imp 19161 89
imp 807 19162
all 19163
= 8 1036
imp 19165 89
all 19166
imp 19167 89
imp 18237 19168
all 19169
all 19170
spec 634 590 2607
spec 19171 446 19172
spec 19164 17 19173
spec 19158 1 19174
mp 17681 19175 2607
mp 19118 19142 19176
mp 19138 19177 2607
mp 445 19134 19178
imp 17765 19028
imp 16377 19180
all 19181
all 19182
imp 19183 89
all 19184
imp 19185 89
spec 19184 1 2607
= 5 446
imp 19188 89
= 740 597
imp 19190 89
all 19191
imp 19192 89
= 590 18350
imp 19194 89
all 19195
imp 19196 89
imp 19197 89
imp 18349 19198
imp 19199 89
= 127 18350
imp 19201 89
all 19202
imp 19203 89
imp 19204 89
imp 18349 19205
imp 19206 89
imp 19200 19207
imp 19193 19208
= 446 17735
imp 19210 89
all 19211
imp 19212 89
imp 19213 89
imp 17733 19214
imp 19215 89
imp 19066 19216
imp 1116 19217
all 19218
spec 19219 5 2607
spec 19209 1 19220
mp 758 19221 2607
* 380 1036
s 19223
= 7 19224
imp 19225 89
all 19226
imp 19227 89
* 1 19224
+ 19229 5
= 1179 19230
imp 19231 89
all 19232
imp 19233 89
imp 19234 89
imp 19228 19235
imp 19236 89
imp 19237 19200
imp 19193 19238
imp 17789 19066
imp 1116 19240
all 19241
spec 19242 5 2607
spec 19239 1 19243
mp 758 19244 2607
mp 17742 19245 2607
mp 18750 19222 19246
intro 19247
spec 17880 446 17881
spec 17887 446 17888
mp 852 19250 2607
mp 9868 19249 19251
mp 19189 19252 2607
mp 758 19248 19253
mp 18646 2607 19254
intro 19255
* 6 765
s 19257
= 169 19258
imp 19259 89
all 19260
imp 19261 89
* 1 19258
+ 19263 17
= 127 19264
imp 19265 89
all 19266
imp 19267 89
imp 19268 89
imp 19262 19269
imp 19270 89
subst 2207 5 446 2607 6076
* 848 798
s 19273
= 7 19274
imp 19275 89
all 19276
imp 19277 89
* 1 19274
+ 19279 5
= 1036 19280
imp 19281 89
all 19282
imp 19283 89
imp 19284 89
imp 19278 19285
imp 19286 89
* 1022 765
s 19288
= 7 19289
imp 19290 89
all 19291
imp 19292 89
* 1 19289
+ 19294 5
= 127 19295
imp 19296 89
all 19297
imp 19298 89
imp 19299 89
imp 19293 19300
imp 19301 89
= 637 19274
imp 19303 89
all 19304
imp 19305 89
+ 19279 127
= 1036 19307
imp 19308 89
all 19309
imp 19310 89
imp 19311 89
imp 19306 19312
imp 19313 89
* 1022 1036
s 19315
= 1046 19316
imp 19317 89
all 19318
imp 19319 89
* 1 19316
+ 19321 446
= 1179 19322
imp 19323 89
all 19324
imp 19325 89
imp 19326 89
imp 19320 19327
imp 19328 89
= 7 19316
imp 19330 89
all 19331
imp 19332 89
+ 19321 5
= 1179 19334
imp 19335 89
all 19336
imp 19337 89
imp 19338 89
imp 19333 19339
imp 19340 89
imp 19341 15812
imp 19329 19342
* 1222 1179
s 19344
= 169 19345
imp 19346 89
all 19347
imp 19348 89
* 1 19345
+ 19350 17
= 1084 19351
imp 19352 89
all 19353
imp 19354 89
imp 19355 89
imp 19349 19356
imp 19357 89
= 7 19345
imp 19359 89
all 19360
imp 19361 89
+ 19350 5
= 1084 19363
imp 19364 89
all 19365
imp 19366 89
imp 19367 89
imp 19362 19368
imp 19369 89
imp 19370 104
imp 19358 19371
all 19372
* 380 1084
s 19374
= 169 19375
imp 19376 89
all 19377
imp 19378 89
* 1 19375
+ 19380 17
= 1047 19381
imp 19382 89
all 19383
imp 19384 89
imp 19385 89
imp 19379 19386
imp 19387 89
= 7 19375
imp 19389 89
all 19390
imp 19391 89
+ 19380 5
= 1047 19393
imp 19394 89
all 19395
imp 19396 89
imp 19397 89
imp 19392 19398
imp 19399 89
imp 19400 104
imp 19388 19401
all 19402
all 19403
= 1076 540
imp 19405 89
all 19406
imp 19407 89
imp 19408 89
imp 538 19409
imp 19410 89
= 1076 692
imp 19412 89
all 19413
imp 19414 89
imp 19415 89
imp 691 19416
imp 19417 89
imp 19418 104
imp 19411 19419
all 19420
all 19421
all 19422
spec 705 798 2607
spec 19423 765 19424
spec 19404 446 19425
spec 19373 112 19426
spec 19343 1 19427
mp 19314 19428 2607
mp 19287 19429 2607
subst 19302 112 1 19430 2607
intro 19431
* 6 1036
s 19433
= 169 19434
imp 19435 89
all 19436
imp 19437 89
* 1 19434
+ 19439 17
= 1179 19440
imp 19441 89
all 19442
imp 19443 89
imp 19444 89
imp 19438 19445
imp 19446 89
subst 5381 446 5 19272 16159
subst 19447 5 446 19448 2607
mp 19287 19432 19449
subst 19271 446 5 19272 19450
mp 18646 2607 19451
intro 19452
mp 19189 19256 19453
intro 19454
dne 19455
intro 19456
intro 19457
gen 19458
gen 19459
mp 18965 19187 19460
intro 19461
intro 19462
mp 18987 2607 2607
intro 19464
intro 19465
mp 18989 2607 19466
intro 19467
dne 19468
mp 18987 19463 19469
intro 19470
mp 18983 2607 2607
intro 19472
intro 19473
mp 18989 2607 19474
intro 19475
dne 19476
mp 18983 19471 19477
intro 19478
mp 18990 19479 2607
mp 19186 2607 19480
intro 19481
gen 19482
mp 18992 19179 19483
intro 19484
dne 19485
mp 18968 2607 19486
intro 19487
gen 19488
mp 18944 18961 19489
intro 19490
dne 19491
mp 18942 2607 19492
intro 19493
gen 19494
mp 18872 18931 19495
intro 19496
dne 19497
intro 19498
= 25 168
imp 19500 89
all 19501
imp 19502 89
imp 186 108
imp 19503 19504
spec 124 193 19125
spec 19505 17 19506
spec 102 1 2607
mp 102 19507 19508
mp 501 19509 2607
mp 361 19499 19510
intro 19511
intro 19512
gen 19513
mp 18892 18930 19514
mp 18875 18879 19515
intro 19516
intro 19517
intro 19518
gen 19519
gen 19520
gen 19521
gen 19522
mp 739 18866 19523
intro 19524
+ 548 5
= 19526 446
imp 19527 89
all 19528
imp 19529 89
imp 19530 89
imp 691 19531
imp 19532 89
+ 548 17
= 19534 446
imp 19535 89
all 19536
imp 19537 89
imp 19538 89
imp 538 19539
imp 19540 89
= 740 18970
imp 19542 89
all 19543
imp 19544 89
* 18970 1
+ 19546 112
= 19547 590
imp 19548 89
all 19549
imp 19550 89
imp 19551 89
imp 19545 19552
imp 19553 89
= 7 18970
imp 19555 89
all 19556
imp 19557 89
+ 19546 5
= 19559 590
imp 19560 89
all 19561
imp 19562 89
imp 19563 89
imp 19558 19564
imp 19565 89
imp 19566 2247
imp 19554 19567
* 19001 1
+ 19569 17
= 19570 597
imp 19571 89
all 19572
imp 19573 89
imp 19574 89
imp 19005 19575
imp 19576 89
= 7 19001
imp 19578 89
all 19579
imp 19580 89
+ 19569 5
= 19582 597
imp 19583 89
all 19584
imp 19585 89
imp 19586 89
imp 19581 19587
imp 19588 89
imp 19589 104
imp 19577 19590
all 19591
= 662 765
imp 19593 89
all 19594
imp 19595 89
imp 19596 89
imp 661 19597
imp 19598 89
= 386 765
imp 19600 89
all 19601
imp 19602 89
imp 19603 89
imp 384 19604
imp 19605 89
imp 19606 104
imp 19599 19607
all 19608
all 19609
spec 681 127 2607
spec 19610 263 19611
spec 19592 5 19612
spec 19568 1 19613
+ 18975 5
= 590 19615
imp 19616 89
all 19617
imp 19618 89
imp 19619 89
imp 19558 19620
imp 19621 89
imp 19622 19566
* 592 1
+ 19624 5
= 19625 597
imp 19626 89
all 19627
imp 19628 89
imp 19629 89
imp 596 19630
imp 19631 89
imp 606 19632
all 19633
= 765 270
imp 19635 89
all 19636
imp 19637 89
imp 19638 89
imp 268 19639
imp 19640 89
= 400 765
imp 19642 89
all 19643
imp 19644 89
imp 19645 89
imp 268 19646
imp 19647 89
imp 19641 19648
all 19649
all 19650
spec 686 127 2607
spec 19651 112 19652
spec 19634 17 19653
spec 19623 5 19654
mp 547 19655 2607
mp 19541 19614 19656
spec 19623 1 19654
mp 699 19658 2607
mp 19533 19657 19659
intro 19660
intro 19661
gen 19662
gen 19663
gen 19664
gen 19665
gen 19666
mp 706 19525 19667
intro 19668
mp 268 2607 2607
intro 19670
intro 19671
mp 276 2607 19672
intro 19673
dne 19674
mp 268 2607 19675
mp 274 2607 2607
intro 19677
intro 19678
mp 276 2607 19679
intro 19680
dne 19681
spec 19536 1 2607
* 506 5
+ 19684 17
= 19685 1
subst 5352 127 270 2607 5929
= 19685 42
= 548 539
spec 66 264 2607
spec 19689 1 19690
refl 400
law 19692
subst 19688 399 269 19691 19693
subst 19686 270 127 19687 19694
mp 401 19683 19695
intro 19696
mp 19538 2607 19697
intro 19698
gen 19699
mp 273 19682 19700
intro 19701
dne 19702
mp 404 19676 19703
intro 19704
intro 19705
gen 19706
gen 19707
gen 19708
gen 19709
mp 687 19669 19710
intro 19711
imp 648 89
all 19713
+ 643 17
= 644 19715
= 4904 3284
imp 19717 15790
spec 5921 17 5922
spec 19718 643 19719
+ 12854 127
= 19721 1
+ 12215 112
+ 12854 112
= 19723 19724
imp 361 2247
imp 121 19726
spec 214 5 2607
spec 19727 1 19728
= 740 638
imp 19730 89
all 19731
imp 19732 89
+ 952 112
= 19734 590
+ 12215 127
= 19736 590
imp 19737 204
imp 19735 19738
imp 10932 19739
+ 1120 127
= 19741 597
+ 13313 446
= 19743 597
imp 19744 204
imp 19742 19745
imp 11040 19746
all 19747
= 2338 1222
imp 19749 89
all 19750
imp 19751 89
+ 1469 446
= 19753 765
+ 13075 17
= 19755 765
imp 19756 204
imp 19754 19757
imp 19752 19758
all 19759
all 19760
+ 1223 112
= 19762 798
* 1222 1
+ 19764 17
= 19765 798
imp 19766 204
imp 19763 19767
imp 11392 19768
all 19769
all 19770
all 19771
all 5852
spec 656 446 2607
spec 19773 127 19774
spec 19772 17 19775
spec 19761 112 19776
spec 19748 1 19777
spec 19740 5 19778
mp 19733 19779 2607
mp 648 19780 2607
mp 645 19781 2607
mp 108 19729 19782
= 19721 590
= 19723 590
imp 19785 361
imp 19784 19786
imp 6575 19787
+ 1120 446
= 19789 597
+ 13313 127
= 19791 597
imp 19792 204
imp 19790 19793
imp 6639 19794
all 19795
+ 1469 590
= 19797 765
imp 19798 19757
imp 11290 19799
all 19800
all 19801
spec 19772 112 19775
spec 19802 17 19803
spec 19796 5 19804
spec 19788 1 19805
mp 642 19806 2607
mp 645 19807 2607
mp 648 19808 2607
mp 204 19783 19809
subst 2207 5 1 19810 6076
subst 6083 1 5 19811 6085
refl 19715
law 19813
subst 19725 5 1 19812 19814
= 1 19734
refl 647
law 19817
subst 19816 647 446 2607 19818
subst 4905 647 19715 19815 19819
subst 19722 446 19715 19820 2607
mp 19716 19720 19821
mp 11210 2607 19822
intro 19823
gen 19824
mp 19714 2607 19825
intro 19826
dne 19827
mp 37 2607 19828
intro 19829
gen 19830
mp 665 2607 19831
intro 19832
dne 19833
intro 19834
mp 673 2607 2607
intro 19836
intro 19837
mp 675 2607 19838
intro 19839
dne 19840
mp 673 19835 19841
intro 19842
mp 384 2607 2607
intro 19844
intro 19845
mp 675 2607 19846
intro 19847
dne 19848
mp 384 19843 19849
intro 19850
mp 676 19851 2607
intro 19852
mp 666 2607 2607
intro 19854
intro 19855
mp 668 2607 19856
intro 19857
dne 19858
mp 666 19853 19859
intro 19860
intro 6225
intro 19862
mp 668 2607 19863
intro 19864
dne 19865
mp 661 19861 19866
intro 19867
mp 669 19868 2607
intro 19869
intro 19870
gen 19871
gen 19872
gen 19873
gen 19874
mp 682 19712 19875
intro 19876
s 19721
+ 19878 1
= 19879 19721
imp 19880 89
all 19881
imp 19882 89
spec 181 644 2607
+ 19734 1
= 19885 19721
imp 19886 89
all 19887
imp 19888 89
= 19879 19734
imp 19890 89
all 19891
imp 19892 89
+ 12857 446
s 19894
+ 19895 1
+ 10281 127
= 19896 19897
imp 19898 89
all 19899
imp 19900 89
+ 19897 1
= 19902 5
imp 19903 89
all 19904
imp 19905 89
= 19896 5
imp 19907 89
all 19908
imp 19909 89
imp 19906 19910
imp 19901 19911
* 1022 127
+ 19913 590
s 19914
+ 19915 1
= 19916 17
imp 19917 89
all 19918
imp 19919 89
= 19916 5
imp 19921 89
all 19922
imp 19923 89
imp 108 19924
imp 19920 19925
all 19926
s 644
spec 125 19928 2607
spec 19927 647 19929
spec 19912 644 19930
+ 12854 638
+ 19932 1
= 19933 19734
imp 19934 89
all 19935
imp 19936 89
= 19879 19932
imp 19938 89
all 19939
imp 19940 89
+ 12857 848
= 19896 19942
imp 19943 89
all 19944
imp 19945 89
+ 19942 1
= 19947 5
imp 19948 89
all 19949
imp 19950 89
imp 19951 19910
imp 19946 19952
+ 643 636
spec 19927 19954 19929
spec 19953 647 19955
+ 12854 636
+ 19957 1
= 19958 19932
imp 19959 89
all 19960
imp 19961 89
= 19879 19957
imp 19963 89
all 19964
imp 19965 89
+ 12857 638
= 19896 19967
imp 19968 89
all 19969
imp 19970 89
+ 19967 1
= 19972 5
imp 19973 89
all 19974
imp 19975 89
imp 19976 19910
imp 19971 19977
+ 643 380
spec 19927 19979 19929
spec 19978 19954 19980
= 19928 19979
= 19878 1
imp 19983 19910
spec 110 19928 2607
spec 19984 19979 19985
= 1 19957
addS 643 112
law 19988
refl 19979
law 19990
subst 19987 19979 19928 19989 19991
mp 19982 19986 19992
mp 19966 19981 19993
+ 12854 1
= 19995 12854
imp 19996 89
all 19997
imp 19998 89
+ 12857 1
= 20000 12857
imp 20001 89
all 20002
imp 20003 89
+ 12857 5
= 19972 20005
imp 20006 89
all 20007
imp 20008 89
imp 4818 20009
imp 20004 20010
+ 19913 1
= 20012 19913
imp 20013 89
all 20014
imp 20015 89
+ 19913 17
+ 20017 1
+ 19913 5
= 20018 20019
imp 20020 89
all 20021
imp 20022 89
imp 108 20023
imp 20016 20024
all 20025
+ 18052 1
= 20027 112
imp 20028 89
all 20029
imp 20030 89
+ 18052 17
+ 20032 1
= 20033 135
imp 20034 89
all 20035
imp 20036 89
imp 108 20037
imp 20031 20038
all 20039
all 20040
spec 144 643 2607
spec 20041 643 20042
spec 20026 380 20043
spec 20011 636 20044
spec 92 643 2607
mp 19999 20045 20046
mp 642 20047 2607
mp 19962 19994 20048
mp 19941 19956 20049
+ 952 1
= 20051 19734
imp 20052 89
all 20053
imp 20054 89
= 19933 952
imp 20056 89
all 20057
imp 20058 89
= 19947 10281
imp 20060 89
all 20061
imp 20062 89
= 10282 5
imp 20064 89
all 20065
imp 20066 89
imp 20067 19951
imp 20063 20068
+ 19913 1022
+ 20070 1
= 20071 17
imp 20072 89
all 20073
imp 20074 89
= 20071 5
imp 20076 89
all 20077
imp 20078 89
imp 108 20079
imp 20075 20080
all 20081
spec 125 19954 2607
spec 20082 646 20083
spec 20069 647 20084
* 638 168
+ 20086 1
= 20087 952
imp 20088 89
all 20089
imp 20090 89
= 19933 20086
imp 20092 89
all 20093
imp 20094 89
* 848 380
= 19947 20096
imp 20097 89
all 20098
imp 20099 89
+ 20096 1
= 20101 5
imp 20102 89
all 20103
imp 20104 89
imp 20105 19951
imp 20100 20106
* 636 6
spec 20082 20108 20083
spec 20107 646 20109
= 19954 20108
= 19932 1
imp 20112 19951
spec 110 19954 2607
spec 20113 20108 20114
= 1 20086
mulS 636 5
law 20117
refl 20108
law 20119
subst 20116 20108 19954 20118 20120
mp 20111 20115 20121
mp 20095 20110 20122
= 20101 1120
imp 20124 89
all 20125
imp 20126 89
imp 4142 20127
imp 17061 20128
= 1023 1022
imp 20130 89
all 20131
imp 20132 89
= 10294 1469
imp 20134 89
all 20135
imp 20136 89
imp 108 20137
imp 20133 20138
all 20139
* 1222 17
+ 20141 1
= 20142 148
imp 20143 89
all 20144
imp 20145 89
imp 108 20146
imp 2778 20147
all 20148
all 20149
spec 157 636 2607
spec 20150 636 20151
spec 20140 6 20152
spec 20129 1 20153
mp 4207 20154 4255
mp 186 20155 2607
mp 20091 20123 20156
mp 20059 20085 20157
= 647 647
spec 20053 17 2607
mp 20159 20160 19818
intro 20161
mp 20055 20158 20162
mp 19937 20050 20163
mp 19893 19931 20164
= 647 644
= 19734 1
imp 20167 19906
spec 110 647 2607
spec 20168 644 20169
= 1 19721
refl 644
law 20172
subst 20171 644 446 2607 20173
subst 20167 446 644 20174 2607
mp 20166 20170 20175
mp 19889 20165 20176
mp 19883 19884 20177
intro 20178
imp 204 89
spec 236 1 2607
spec 235 5 20181
mp 20180 20182 2607
mp 186 20179 20183
intro 20184
dne 20185
intro 20186
intro 20187
intro 20188
gen 20189
gen 20190
gen 20191
gen 20192
gen 20193
gen 20194
mp 657 19877 20195
intro 20196
+ 5 269
= 20198 127
spec 10646 269 2607
* 5 506
+ 17 20201
= 20202 1
= 25 42
spec 15 5 2607
spec 20204 269 20205
subst 20203 270 127 19687 20206
mp 20199 20200 20207
intro 20208
mp 10648 2607 20209
intro 20210
gen 20211
mp 273 19682 20212
intro 20213
dne 20214
intro 20215
gen 20216
gen 20217
gen 20218
gen 20219
mp 635 20197 20220
intro 20221
s 5876
* 20223 1
* 18970 17
s 20225
= 20224 20226
imp 20227 89
all 20228
imp 20229 89
imp 2263 20230
all 20231
imp 20232 89
all 20233
imp 204 450
imp 326 20235
all 20236
* 6 590
s 20238
* 20239 1
* 17668 17
s 20241
= 20240 20242
imp 20243 89
all 20244
imp 20245 89
imp 501 20246
all 20247
imp 20248 89
all 20249
imp 20250 89
imp 20237 20251
imp 441 20252
spec 520 17 2607
spec 20253 5 20254
mp 571 20255 2607
mp 578 20256 2607
+ 18975 112
= 5 20258
imp 20259 89
all 20260
imp 20261 89
imp 20262 89
imp 19545 20263
imp 20264 89
imp 774 18646
imp 758 20266
all 20267
all 20268
imp 20269 89
imp 20265 20270
imp 20271 89
imp 20272 89
all 20273
imp 20274 89
s 19684
* 505 446
+ 20277 17
* 20276 20278
+ 446 20279
= 20280 540
imp 20281 89
all 20282
imp 20283 89
imp 20284 89
imp 538 20285
imp 20286 89
* 19001 112
s 20288
* 19000 597
+ 20290 127
* 20289 20291
+ 597 20292
= 20293 599
imp 20294 89
all 20295
imp 20296 89
imp 20297 89
imp 596 20298
imp 20299 89
imp 606 20300
imp 589 20301
all 20302
all 20303
imp 20304 89
imp 20287 20305
imp 20306 89
s 399
* 263 127
+ 20309 5
* 20308 20310
+ 127 20311
spec 20273 20312 2607
= 25 505
imp 20314 89
all 20315
imp 20316 89
imp 121 17886
spec 175 5 2607
spec 20318 263 20319
= 128 505
imp 20321 89
all 20322
imp 20323 89
imp 3041 121
imp 5807 20325
imp 108 710
imp 3033 20327
all 20328
spec 125 5 2607
spec 20329 112 20330
spec 20326 263 20331
mp 10615 20332 2607
+ 5149 1
= 20334 505
imp 20335 89
all 20336
imp 20337 89
= 128 5149
imp 20339 89
all 20340
imp 20341 89
* 51 446
= 2155 20343
imp 20344 89
all 20345
imp 20346 89
+ 20343 1
= 20348 5
imp 20349 89
all 20350
imp 20351 89
imp 20352 3041
imp 20347 20353
spec 3054 5147 3055
spec 20354 263 20355
= 112 5147
imp 15812 3041
spec 110 112 2607
spec 20358 5147 20359
= 1 5149
refl 5147
law 20362
subst 20361 5147 112 5155 20363
mp 20357 20360 20364
mp 20342 20356 20365
= 20348 643
imp 20367 89
all 20368
imp 20369 89
imp 3041 20370
imp 5759 20371
+ 6405 1
= 20373 952
imp 20374 89
all 20375
imp 20376 89
imp 108 20377
imp 4211 20378
all 20379
= 20373 148
imp 20381 89
all 20382
imp 20383 89
imp 108 20384
imp 571 20385
all 20386
all 20387
spec 157 51 2607
spec 20388 168 20389
spec 20380 112 20390
spec 20372 112 20391
mp 5755 20392 16677
spec 92 112 2607
mp 4826 20393 20394
mp 20338 20366 20395
mp 20324 20333 20396
mp 20317 20320 20397
mp 538 2607 20398
* 1 20310
+ 20400 127
* 20401 264
+ 20402 5
= 20312 20403
spec 20282 20401 2607
s 548
* 20406 20278
+ 446 20407
* 1 20278
+ 20409 446
* 20410 506
+ 20411 17
= 20408 20412
s 19546
* 18969 590
+ 20415 5
* 20414 20416
+ 590 20417
* 1 20416
+ 20419 590
* 20420 18970
+ 20421 5
= 20418 20422
all 20423
s 19569
* 19000 17
+ 20426 5
* 20425 20427
+ 17 20428
* 1 20427
+ 20430 17
* 20431 19001
+ 20432 5
= 20429 20433
all 20434
all 20435
spec 533 263 2607
spec 20436 127 20437
spec 20424 5 20438
spec 20413 1 20439
mp 20404 20405 20440
intro 20441
mp 20284 20399 20442
intro 20443
mp 20287 2607 20444
= 19624 20292
imp 20446 89
all 20447
imp 20448 89
* 18212 1
= 20450 5
imp 20451 89
all 20452
imp 20453 89
= 9774 18249
imp 20455 89
all 20456
imp 20457 89
imp 20458 89
imp 18248 20459
imp 20460 89
imp 20454 20461
imp 18256 20462
+ 20415 112
* 20226 20464
= 169 18258
imp 20466 89
all 20467
imp 20468 89
+ 18263 17
= 798 20470
imp 20471 89
all 20472
imp 20473 89
imp 20474 89
imp 20469 20475
imp 20476 89
* 18258 1
= 20478 5
imp 20479 89
all 20480
imp 20481 89
+ 798 5
= 20483 20470
imp 20484 89
all 20485
imp 20486 89
imp 20487 89
imp 20469 20488
imp 20489 89
imp 20482 20490
imp 20477 20491
all 20492
= 169 18758
imp 20494 89
all 20495
imp 20496 89
+ 18763 17
= 1036 20498
imp 20499 89
all 20500
imp 20501 89
imp 20502 89
imp 20497 20503
imp 20504 89
* 18758 1
= 20506 5
imp 20507 89
all 20508
imp 20509 89
+ 1036 5
= 20511 20498
imp 20512 89
all 20513
imp 20514 89
imp 20515 89
imp 20497 20516
imp 20517 89
imp 20510 20518
imp 20505 20519
all 20520
all 20521
= 1179 540
imp 20523 89
all 20524
imp 20525 89
imp 20526 89
imp 538 20527
imp 20528 89
+ 1179 5
= 20530 540
imp 20531 89
all 20532
imp 20533 89
imp 20534 89
imp 538 20535
imp 20536 89
imp 552 20537
imp 20529 20538
all 20539
all 20540
all 20541
spec 566 590 2607
spec 20542 446 20543
spec 20522 5 20544
spec 20493 1 20545
spec 20463 20465 20546
mp 606 20547 2607
= 19624 20289
imp 20549 89
all 20550
imp 20551 89
* 848 597
s 20553
* 20554 127
s 20555
= 20450 20556
imp 20557 89
all 20558
imp 20559 89
* 20556 5
= 20450 20561
imp 20562 89
all 20563
imp 20564 89
imp 20560 20565
= 20478 17
imp 20567 89
all 20568
imp 20569 89
= 20478 69
imp 20571 89
all 20572
imp 20573 89
imp 20570 20574
all 20575
spec 346 20223 2607
spec 20576 20226 20577
spec 20566 20464 20578
* 6 597
s 20580
* 20581 1
= 20582 20556
imp 20583 89
all 20584
imp 20585 89
imp 5340 20586
spec 20587 5 2607
mp 589 20588 2607
mp 20552 20579 20589
mp 20449 20548 20590
intro 20591
intro 20592
gen 20593
gen 20594
mp 20304 20445 20595
intro 20596
mp 20307 20313 20597
intro 20598
mp 20275 2607 20599
intro 20600
gen 20601
mp 20234 20257 20602
intro 20603
dne 20604
intro 20605
intro 20606
intro 20607
gen 20608
gen 20609
gen 20610
gen 20611
mp 630 20222 20612
intro 20613
mp 538 2607 2607
intro 20615
intro 20616
mp 546 2607 20617
intro 20618
dne 20619
mp 538 2607 20620
mp 544 2607 2607
intro 20622
intro 20623
mp 546 2607 20624
intro 20625
dne 20626
+ 590 17
= 20628 20258
imp 20629 89
all 20630
imp 20631 89
= 19546 17
imp 20633 89
all 20634
+ 19006 127
= 1639 20636
imp 20637 89
all 20638
imp 20639 89
* 8 18970
+ 20641 112
= 20628 20642
spec 20638 8 2607
* 18 19001
+ 20645 127
= 3284 20646
* 5 18970
+ 20648 112
subst 15988 590 20649 2607 16096
* 17 19001
+ 20651 127
+ 20652 1
= 20653 20646
* 19001 5
= 1 20655
refl 19546
law 20657
subst 20656 19546 17 2607 20658
subst 2188 17 19546 20659 6125
+ 20652 20655
= 20661 1
* 1 13572
+ 7389 112
+ 13573 20664
+ 5 20665
+ 5983 20666
+ 20663 20667
+ 1 20668
= 1 20646
= 20646 1
+ 13573 7389
+ 5 20672
+ 5983 20673
+ 20663 20674
+ 1 20675
+ 20676 112
+ 13593 7391
+ 17 20678
+ 9680 20679
+ 14759 20680
+ 5 20681
+ 20682 127
= 20683 1
+ 20675 112
+ 1 20685
+ 20681 127
+ 5 20687
= 20688 8
= 20687 1
+ 20674 112
+ 20663 20691
+ 20680 127
+ 14759 20693
+ 14759 1
= 20694 20695
= 20693 1
+ 20673 112
+ 5983 20698
+ 20679 127
+ 9680 20700
+ 9680 1
= 20701 20702
= 20700 1
+ 20672 112
+ 5 20705
+ 20678 127
+ 17 20707
= 20708 25
+ 20678 1
+ 7391 1
+ 13593 20711
= 20710 20712
+ 13724 5
+ 20714 1
+ 13724 8
= 20715 20716
all 20717
spec 23 13573 2607
spec 20718 7389 20719
spec 20713 112 20720
refl 20706
law 20722
subst 20709 20705 20665 20721 20723
+ 20679 1
+ 17 20710
= 20725 20726
spec 6949 20672 6950
spec 20727 112 20728
subst 20704 20706 20666 20724 20729
refl 20699
law 20731
subst 20703 20698 20666 20730 20732
+ 20680 1
+ 9680 20725
= 20734 20735
+ 7335 5
+ 20737 1
+ 7335 8
= 20738 20739
all 20740
spec 23 5983 2607
spec 20741 20673 20742
spec 20736 112 20743
subst 20697 20699 20667 20733 20744
refl 20692
law 20746
subst 20696 20691 20667 20745 20747
+ 20681 1
+ 14759 20734
= 20749 20750
+ 14766 5
+ 20752 1
+ 14766 8
= 20753 20754
all 20755
spec 23 20663 2607
spec 20756 20674 20757
spec 20751 112 20758
subst 20690 20692 20668 20748 20759
refl 20686
law 20761
subst 20689 20685 20668 20760 20762
+ 20682 1
+ 5 20749
= 20764 20765
spec 22 20675 6468
spec 20766 112 20767
subst 20684 20686 20669 20763 20768
= 20646 4904
= 20645 1
+ 13572 446
+ 51 20772
* 13 20773
+ 13564 590
+ 51 20775
* 6934 20776
= 20777 1
+ 20663 5983
+ 1 20779
+ 20780 20673
+ 14759 9680
+ 5 20782
+ 20783 20679
= 20784 1
+ 20779 20673
+ 1 20786
+ 20782 20679
+ 5 20788
= 20789 8
+ 20782 1
+ 14759 20702
= 20791 20792
spec 20756 5983 20757
spec 20793 20673 20794
refl 20787
law 20796
subst 20790 20786 20675 20795 20797
+ 20783 1
+ 5 20791
= 20799 20800
spec 22 20779 6468
spec 20801 20673 20802
subst 20785 20787 20676 20798 20803
* 1 20773
* 5 20773
+ 20805 20806
* 5 20776
* 17 20776
+ 20808 20809
= 20810 1
+ 20780 20806
+ 20783 20809
= 20813 20799
= 20809 1
* 5 20772
+ 6967 20816
* 17 20775
+ 6335 20818
= 20819 1
+ 5 20816
+ 17 20818
= 20822 25
+ 13564 1
* 17 20824
+ 13593 70
= 20825 20826
spec 6982 13572 6983
spec 20827 446 20828
refl 20821
law 20830
subst 20823 20816 20672 20829 20831
+ 1 20818
= 20819 20833
refl 20817
law 20835
subst 20834 6967 5 6972 20836
subst 20820 20821 20673 20832 20837
spec 6978 20772 6984
subst 20815 20817 20673 20838 20839
refl 20812
law 20841
subst 20814 20806 20673 20840 20842
+ 1 20809
= 20810 20844
= 20808 1
* 1 20772
+ 52 20847
* 5 20775
+ 6967 20849
= 20850 1
+ 1 20847
+ 5 20849
= 20853 8
* 5 20824
+ 14759 59
= 20855 20856
spec 74 1 2607
spec 73 13572 20858
spec 20857 446 20859
refl 20852
law 20861
subst 20854 20847 20779 20860 20862
+ 1 20849
= 20850 20864
refl 20848
law 20866
subst 20865 52 1 12109 20867
subst 20851 20852 20780 20863 20868
* 5 313
+ 6967 59
= 20870 20871
spec 73 51 20858
spec 20872 20772 20873
subst 20846 20848 20780 20869 20874
refl 20807
law 20876
subst 20845 20805 20780 20875 20877
subst 20811 20812 20781 20843 20878
* 6934 1
+ 59 70
= 20880 20881
spec 79 5 6427
spec 20882 20773 20883
subst 20778 20807 20781 20879 20884
subst 20778 20781 20676 20804 20885
* 13 18970
* 6934 19001
= 20888 20880
= 19001 1
+ 20772 51
+ 20775 51
= 20892 1
+ 13572 3197
+ 13564 313
+ 51 20824
= 20895 20896
+ 13595 8
+ 13595 1
+ 5 20899
= 20898 20900
all 20901
spec 34 13572 2607
spec 20902 51 20903
spec 20897 446 20904
+ 13572 3209
+ 13564 3211
= 20907 20824
refl 20906
law 20909
subst 20908 3209 3197 3217 20910
+ 20775 1
+ 13564 1030
= 20912 20913
+ 13595 5
+ 20915 1
= 20916 20898
all 20917
spec 23 13572 2607
spec 20918 446 20919
spec 20914 51 20920
subst 20893 20906 20894 20911 20921
subst 20893 20894 20773 20905 20922
s 20772
= 1 20892
+ 20772 0
s 20926
+ 20775 0
s 20928
= 20929 193
add0 20772
law 20931
refl 20927
law 20933
subst 20930 20926 20772 20932 20934
addS 20772 0
law 20936
subst 20893 20927 20924 20935 20937
refl 20891
law 20939
subst 20925 20891 20924 20938 20940
= 19001 193
= 19000 1
* 4951 446
* 3197 590
= 20945 1
+ 446 13572
spec 3215 13572 3216
+ 20343 13572
+ 9794 13564
+ 1 13564
= 20950 20951
spec 56 446 2607
refl 20949
law 20954
subst 20952 20343 446 20953 20955
= 14714 14716
spec 5171 127 5172
spec 20957 446 20958
subst 20946 20949 20947 20956 20959
subst 20946 20947 20772 20948 20960
= 19000 7365
refl 18969
law 20963
subst 20962 636 4951 4985 20964
subst 20943 20944 20772 20961 20965
refl 18970
law 20967
subst 20942 18969 20772 20966 20968
subst 20890 20924 20891 20941 20969
subst 20890 20891 20773 20923 20970
refl 20887
law 20972
subst 20889 18970 20773 20971 20973
= 20645 19006
spec 20204 1 20205
refl 20641
law 20977
subst 20975 8 13 20976 20978
subst 20771 20887 20774 20974 20979
subst 20771 20774 20676 20886 20980
refl 20642
law 20982
subst 20770 20641 20676 20981 20983
subst 20671 20677 20669 20769 20984
subst 20670 20642 20669 20985 20983
+ 20666 20780
+ 7391 127
+ 13593 20988
+ 17 20989
+ 20990 20783
= 20991 1
+ 5983 20665
+ 20663 20993
+ 1 20994
+ 5 20995
+ 9680 20989
+ 14759 20997
+ 5 20998
+ 17 20999
= 21000 1
+ 5 20994
+ 1 21002
+ 17 20998
+ 5 21004
= 21005 8
= 21004 1
+ 5 20993
+ 20663 21008
+ 17 20997
+ 14759 21010
= 21011 20695
+ 17 20702
+ 9680 25
= 21013 21014
+ 5 113
= 6947 21016
all 21017
spec 34 5 2607
spec 21018 5983 21019
spec 21015 20665 21020
refl 21009
law 21022
subst 21012 21008 20667 21021 21023
+ 17 20695
+ 14759 25
= 21025 21026
spec 21018 20663 21019
spec 21027 20993 21028
subst 21007 21009 20668 21024 21029
refl 21003
law 21031
subst 21006 21002 20668 21030 21032
spec 21018 1 21019
spec 32 20994 21034
subst 21001 21003 20669 21033 21035
+ 20665 20780
+ 5 21037
+ 20989 20783
+ 17 21039
= 21040 25
= 21039 1
+ 5983 20664
+ 20663 21043
+ 1 21044
+ 13573 21045
+ 9680 20988
+ 14759 21047
+ 5 21048
+ 13593 21049
= 21050 1
+ 13573 21044
+ 1 21052
+ 13593 21048
+ 5 21054
= 21055 8
= 21054 1
+ 13573 21043
+ 20663 21058
+ 13593 21047
+ 14759 21060
= 21061 20695
+ 13593 20702
+ 13593 1
+ 9680 21064
= 21063 21065
+ 13724 1
+ 5 21067
= 20716 21068
all 21069
spec 34 13573 2607
spec 21070 5983 21071
spec 21066 20664 21072
refl 21059
law 21074
subst 21062 21058 20993 21073 21075
+ 13593 20695
+ 14759 21064
= 21077 21078
spec 21070 20663 21071
spec 21079 21043 21080
subst 21057 21059 20994 21076 21081
refl 21053
law 21083
subst 21056 21052 20994 21082 21084
+ 13593 8
+ 5 21064
= 21086 21087
spec 21070 1 21071
spec 21088 21044 21089
subst 21051 21053 20995 21085 21090
+ 20664 20780
+ 13573 21092
+ 20988 20783
+ 13593 21094
= 21095 21064
= 21094 1
+ 5983 112
+ 20663 21098
+ 1 21099
+ 7389 21100
+ 9680 127
+ 14759 21102
+ 5 21103
+ 7391 21104
= 21105 1
+ 7389 21099
+ 1 21107
+ 7391 21103
+ 5 21109
= 21110 8
= 21109 1
+ 7389 21098
+ 20663 21113
+ 7391 21102
+ 14759 21115
= 21116 20695
+ 7391 20702
+ 9680 20711
= 21118 21119
+ 9465 8
+ 5 12972
= 21121 21122
all 21123
spec 34 7389 2607
spec 21124 5983 21125
spec 21120 112 21126
refl 21114
law 21128
subst 21117 21113 21043 21127 21129
+ 7391 20695
+ 14759 20711
= 21131 21132
spec 21124 20663 21125
spec 21133 21098 21134
subst 21112 21114 21044 21130 21135
refl 21108
law 21137
subst 21111 21107 21044 21136 21138
+ 7391 8
+ 5 20711
= 21140 21141
spec 21124 1 21125
spec 21142 21099 21143
subst 21106 21108 21045 21139 21144
+ 112 20780
+ 7389 21146
+ 127 20783
+ 7391 21148
= 21149 20711
= 21148 1
+ 112 20779
+ 1 21152
+ 127 20782
+ 5 21154
= 21155 8
= 21154 1
+ 112 5983
+ 20663 21158
+ 127 9680
+ 14759 21160
= 21161 20695
spec 6359 5983 6360
refl 21159
law 21164
subst 21162 21158 21098 21163 21165
+ 127 20695
+ 14759 128
= 21167 21168
+ 446 8
+ 5 2155
= 21170 21171
all 21172
spec 34 112 2607
spec 21173 20663 21174
spec 21169 5983 21175
subst 21157 21159 21099 21166 21176
refl 21153
law 21178
subst 21156 21152 21099 21177 21179
spec 21173 1 21174
spec 3204 20779 21181
subst 21151 21153 21100 21180 21182
refl 21147
law 21184
subst 21150 21146 21100 21183 21185
+ 20988 1
+ 7391 128
= 21187 21188
+ 9465 5
+ 21190 1
= 21191 21121
all 21192
spec 23 7389 2607
spec 21193 112 21194
spec 21189 20780 21195
subst 21097 21147 21101 21186 21196
subst 21097 21101 21045 21145 21197
refl 21093
law 21199
subst 21096 21092 21045 21198 21200
+ 20989 1
+ 13593 21187
= 21202 21203
spec 20718 20664 20719
spec 21204 20780 21205
subst 21042 21093 21046 21201 21206
subst 21042 21046 20995 21091 21207
refl 21038
law 21209
subst 21041 21037 20995 21208 21210
+ 20990 1
+ 17 21202
= 21212 21213
spec 6949 20665 6950
spec 21214 20780 21215
subst 20992 21038 20996 21211 21216
subst 20992 20996 20669 21036 21217
+ 20666 19546
+ 20990 20655
= 21220 21212
= 20655 1
* 20773 1
* 20776 5
= 21224 1
* 20772 1
+ 55 21226
* 20775 5
+ 244 21228
= 21229 1
+ 1 21226
+ 5 21228
= 21232 8
= 21228 1
* 13572 1
+ 21235 5354
* 13564 5
+ 21237 5580
= 21238 1
+ 20663 5354
+ 14759 5580
= 21241 20695
refl 21240
law 21243
subst 21242 5354 5983 14102 21244
= 21238 14723
= 21237 1
* 127 5983
* 446 9680
= 21249 1
* 5176 446
* 7389 1
* 5 5354
= 21252 21253
spec 85 127 14095
spec 21254 446 21255
* 4573 446
* 4223 590
= 21258 7365
= 5354 5983
spec 66 127 2607
spec 21260 1 21261
refl 21257
law 21263
subst 21259 4573 5176 21262 21264
= 1 21258
spec 14447 1 14448
spec 14049 446 21267
subst 21266 21257 21248 21268 21264
subst 21250 21257 21251 21265 21269
subst 21250 21251 20663 21256 21270
* 127 5354
* 446 5580
= 21273 5354
refl 21272
law 21275
subst 21274 5354 5983 14102 21276
spec 14927 1 14928
subst 21247 21272 21248 21277 21278
subst 21247 21248 20663 21271 21279
refl 21236
law 21281
subst 21246 21235 20663 21280 21282
subst 21239 21240 20779 21245 21283
* 20775 1
+ 14925 7350
= 21285 21286
* 20915 1
+ 14951 59
= 21288 21289
all 21290
spec 80 13572 2607
spec 21291 446 21292
spec 21287 1 21293
subst 21234 21236 20779 21284 21294
refl 21231
law 21296
subst 21233 21226 20779 21295 21297
+ 1 21228
= 21229 21299
refl 21227
law 21301
subst 21300 55 1 14725 21302
subst 21230 21231 20780 21298 21303
* 20776 1
+ 55 21285
= 21305 21306
spec 5171 20772 5172
spec 21307 1 21308
subst 21225 21227 20780 21304 21309
= 20655 64
subst 21311 18970 20773 20971 20658
subst 21222 21223 20780 21310 21312
refl 21219
law 21314
subst 21221 19546 20780 21313 21315
+ 1 20655
= 20661 21317
= 20652 1
= 20652 4904
= 20651 1
= 20651 70
refl 20648
law 21323
subst 21322 18970 20773 20971 21324
subst 21321 20806 20673 20840 21325
refl 20649
law 21327
subst 21320 20648 20673 21326 21328
subst 21319 20698 20666 20730 21329
+ 20649 19546
refl 21331
law 21332
subst 21318 20649 20666 21330 21333
subst 20662 21219 20987 21316 21334
subst 20662 20987 20669 21218 21335
subst 20662 20669 20642 20986 21336
subst 20654 19546 17 20660 21337
subst 20647 20649 590 20650 21338
mp 20643 20644 21339
intro 21340
mp 20640 2607 21341
intro 21342
gen 21343
mp 20635 2607 21344
intro 21345
dne 21346
mp 20632 2607 21347
intro 21348
gen 21349
mp 543 20627 21350
intro 21351
dne 21352
mp 557 20621 21353
intro 21354
intro 21355
intro 21356
gen 21357
gen 21358
gen 21359
gen 21360
gen 21361
mp 567 20614 21362
intro 21363
* 741 2231
+ 112 21365
= 21366 1
* 1 6321
* 112 112
* 17 21369
* 1 21370
+ 5 6322
+ 21371 21372
+ 21368 21373
+ 13560 21374
+ 64 21375
* 5 2231
+ 21377 112
* 21378 636
+ 21379 17
= 1 21380
= 21380 1
+ 21371 6322
+ 21368 21383
+ 13560 21384
+ 64 21385
+ 21386 5
* 5 6338
* 127 127
* 112 21389
* 5 21390
+ 112 6338
+ 21391 21392
+ 21388 21393
+ 13602 21394
+ 7315 21395
+ 21396 17
= 21397 1
+ 21385 5
+ 64 21399
+ 21395 17
+ 7315 21401
= 21402 14300
= 21401 1
+ 21384 5
+ 13560 21405
+ 21394 17
+ 13602 21407
= 21408 13631
= 21407 1
+ 21383 5
+ 21368 21411
+ 21393 17
+ 21388 21413
+ 21388 1
= 21414 21415
= 21413 1
+ 6322 5
+ 21371 21418
+ 21392 17
+ 21391 21420
+ 21391 1
= 21421 21422
= 21420 1
+ 5 6321
+ 17 21425
+ 112 25
+ 17 113
= 21427 21428
spec 3205 5 3206
spec 21429 6321 21430
+ 17 14283
+ 6338 17
+ 112 21433
= 21434 113
+ 6338 1
= 21436 6340
spec 15 6321 2607
spec 21437 5 21438
refl 21432
law 21440
subst 21435 14283 21425 21439 21441
+ 21392 1
+ 112 21436
= 21443 21444
spec 3226 6321 3227
spec 21445 5 21446
subst 21424 21432 21426 21442 21447
subst 21424 21426 21372 21431 21448
refl 21419
law 21450
subst 21423 21418 21372 21449 21451
+ 21393 1
+ 21391 21443
= 21453 21454
* 446 446
* 127 21456
* 17 21457
+ 21458 5
+ 21459 1
+ 21458 8
= 21460 21461
all 21462
spec 23 21371 2607
spec 21463 6322 21464
spec 21455 5 21465
subst 21417 21419 21373 21452 21466
refl 21412
law 21468
subst 21416 21411 21373 21467 21469
+ 21394 1
+ 21388 21453
= 21471 21472
* 17 13572
+ 21474 5
+ 21475 1
+ 21474 8
= 21476 21477
all 21478
spec 23 21368 2607
spec 21479 21383 21480
spec 21473 5 21481
subst 21410 21412 21374 21470 21482
refl 21406
law 21484
subst 21409 21405 21374 21483 21485
+ 21395 1
+ 13602 21471
= 21487 21488
spec 14004 21384 14005
spec 21489 5 21490
subst 21404 21406 21375 21486 21491
refl 21400
law 21493
subst 21403 21399 21375 21492 21494
+ 21396 1
+ 7315 21487
= 21496 21497
spec 15178 21385 15179
spec 21498 5 21499
subst 21398 21400 21376 21495 21500
= 21380 42
= 21379 1
+ 21368 17
+ 64 21504
* 21505 3260
+ 21388 112
+ 7315 21507
* 21508 4951
= 21509 1
+ 64 13560
+ 21511 21384
+ 7315 13602
+ 21513 1
+ 7315 13631
= 21514 21515
spec 15178 13560 15179
spec 21516 21384 21517
* 64 3260
* 21504 3260
+ 21519 21520
* 7315 4951
* 21507 4951
+ 21522 21523
= 21524 1
+ 21511 21520
+ 21513 21523
= 21527 21514
= 21523 1
+ 21368 21371
+ 21530 6322
+ 21388 21391
+ 21532 1
+ 21388 21422
= 21533 21534
spec 21479 21371 21480
spec 21535 6322 21536
* 21368 3260
+ 21538 6332
* 21388 4951
+ 21540 6333
= 21541 1
+ 21530 6332
+ 21532 6333
= 21544 21533
refl 21543
law 21546
subst 21545 6332 6322 6356 21547
= 21541 6964
= 21540 1
* 21368 51
* 21368 112
+ 21551 21552
* 21388 51
* 21388 127
+ 21554 21555
= 21556 1
+ 21368 21552
+ 21388 21555
= 21559 21415
= 21555 1
* 6321 112
* 1 21562
* 6338 127
* 5 21564
= 21565 59
* 112 4573
= 7659 21567
spec 7356 112 7357
spec 21568 112 21569
refl 21563
law 21571
subst 21566 21562 21370 21570 21572
* 21388 1
* 5 7659
= 21574 21575
spec 85 6321 14095
spec 21576 112 21577
subst 21561 21563 21371 21573 21578
refl 21558
law 21580
subst 21560 21552 21371 21579 21581
+ 1 21555
= 21556 21583
spec 53 21368 2607
refl 21553
law 21586
subst 21584 21551 21368 21585 21587
subst 21557 21558 21530 21582 21588
* 21388 313
+ 21554 21574
= 21590 21591
* 21474 8
* 21474 5
* 21474 1
+ 21594 21595
= 21593 21596
all 21597
spec 74 21368 2607
spec 21598 51 21599
spec 21592 112 21600
subst 21550 21553 21530 21589 21601
refl 21539
law 21603
subst 21549 21538 21530 21602 21604
subst 21542 21543 21531 21548 21605
* 21507 1
+ 21574 335
= 21607 21608
* 21475 1
+ 21595 59
= 21610 21611
all 21612
spec 80 21368 2607
spec 21613 17 21614
spec 21609 3260 21615
subst 21529 21539 21531 21606 21616
subst 21529 21531 21384 21537 21617
refl 21526
law 21619
subst 21528 21520 21384 21618 21620
+ 1 21523
= 21524 21622
= 21522 1
* 64 51
+ 21625 14230
* 7315 51
+ 21627 14233
= 21628 1
+ 64 14230
+ 7315 14233
= 21631 14300
refl 21630
law 21633
subst 21632 14230 13560 14275 21634
+ 1 14233
= 21628 21636
spec 53 64 2607
refl 21626
law 21639
subst 21637 21625 64 21638 21640
subst 21629 21630 21511 21635 21641
* 7315 313
+ 21627 14271
= 21643 21644
spec 15141 51 15142
spec 21645 112 21646
subst 21624 21626 21511 21642 21647
refl 21521
law 21649
subst 21623 21519 21511 21648 21650
subst 21525 21526 21512 21621 21651
* 21508 1
+ 14271 21607
= 21653 21654
spec 14287 21504 14288
spec 21655 3260 21656
subst 21510 21521 21512 21652 21657
subst 21510 21512 21386 21518 21658
* 21505 380
* 21508 636
= 21661 21653
refl 21660
law 21663
subst 21662 380 3260 6374 21664
= 21379 6625
= 21378 1
+ 64 21368
+ 21668 17
+ 7315 21388
+ 21670 1
+ 7315 21415
= 21671 21672
spec 15178 21368 15179
spec 21673 17 21674
= 21378 3284
= 21377 1
* 1 21425
* 5 25
+ 7315 59
= 21679 21680
spec 73 5 20858
spec 21681 6321 21682
= 21377 59
= 2231 1
= 2231 42
refl 523
law 21687
subst 21686 430 6321 6420 21688
subst 21685 14283 21425 21439 21689
refl 526
law 21691
subst 21684 523 21425 21690 21692
subst 21677 21678 21668 21683 21693
refl 527
law 21695
subst 21676 526 21668 21694 21696
subst 21667 21669 21505 21675 21697
refl 528
law 21699
subst 21666 527 21505 21698 21700
subst 21503 21660 21506 21665 21701
subst 21503 21506 21386 21659 21702
refl 529
law 21704
subst 21502 528 21386 21703 21705
subst 21382 21387 21376 21501 21706
subst 21381 529 21376 21707 21705
+ 21371 21425
+ 21368 21709
+ 13560 21710
+ 64 21711
+ 17 21712
+ 17 6338
+ 21391 21714
+ 21388 21715
+ 13602 21716
+ 7315 21717
+ 112 21718
= 21719 1
+ 17 21711
+ 64 21721
+ 112 21717
+ 7315 21723
= 21724 14300
= 21723 1
+ 17 21710
+ 13560 21727
+ 112 21716
+ 13602 21729
= 21730 13631
= 21729 1
+ 17 21709
+ 21368 21733
+ 112 21715
+ 21388 21735
= 21736 21415
= 21735 1
+ 21371 21426
+ 112 21714
+ 21391 21740
= 21741 21422
refl 21739
law 21743
subst 21742 21426 21372 21431 21744
+ 112 21422
+ 21391 113
= 21746 21747
spec 3205 21371 3206
spec 21748 21425 21749
subst 21738 21739 21373 21745 21750
refl 21734
law 21752
subst 21737 21733 21373 21751 21753
+ 112 21415
+ 21388 113
= 21755 21756
spec 3205 21368 3206
spec 21757 21709 21758
subst 21732 21734 21374 21754 21759
refl 21728
law 21761
subst 21731 21727 21374 21760 21762
+ 112 13631
+ 13602 113
= 21764 21765
spec 3205 13560 3206
spec 21766 21710 21767
subst 21726 21728 21375 21763 21768
refl 21722
law 21770
subst 21725 21721 21375 21769 21771
+ 112 14300
+ 7315 113
= 21773 21774
spec 3205 64 3206
spec 21775 21711 21776
subst 21720 21722 21376 21772 21777
= 21366 113
= 21365 1
+ 1 5958
+ 51 21781
* 21782 21425
+ 5 13570
+ 51 21784
* 21785 21714
= 21786 1
+ 13560 21530
+ 64 21788
+ 21425 21789
+ 13602 21532
+ 7315 21791
+ 21714 21792
= 21793 1
+ 21371 6321
+ 21368 21795
+ 13560 21796
+ 64 21797
+ 5 21798
+ 21391 6338
+ 21388 21800
+ 13602 21801
+ 7315 21802
+ 17 21803
= 21804 1
+ 5 21797
+ 64 21806
+ 17 21802
+ 7315 21808
= 21809 14300
= 21808 1
+ 5 21796
+ 13560 21812
+ 17 21801
+ 13602 21814
= 21815 13631
= 21814 1
+ 5 21795
+ 21368 21818
+ 17 21800
+ 21388 21820
= 21821 21415
+ 17 21422
+ 21391 25
= 21823 21824
spec 21018 21371 21019
spec 21825 6321 21826
refl 21819
law 21828
subst 21822 21818 21709 21827 21829
+ 17 21415
+ 21388 25
= 21831 21832
spec 21018 21368 21019
spec 21833 21795 21834
subst 21817 21819 21710 21830 21835
refl 21813
law 21837
subst 21816 21812 21710 21836 21838
+ 17 13631
+ 13602 25
= 21840 21841
spec 21018 13560 21019
spec 21842 21796 21843
subst 21811 21813 21711 21839 21844
refl 21807
law 21846
subst 21810 21806 21711 21845 21847
+ 17 14300
+ 7315 25
= 21849 21850
spec 21018 64 21019
spec 21851 21797 21852
subst 21805 21807 21712 21848 21853
+ 6321 21789
+ 5 21855
+ 6338 21792
+ 17 21857
= 21858 25
= 21857 1
+ 6321 21788
+ 64 21861
+ 6338 21791
+ 7315 21863
= 21864 14300
= 21863 1
+ 6321 21530
+ 13560 21867
+ 6338 21532
+ 13602 21869
= 21870 13631
= 21869 1
+ 6321 21371
+ 21368 21873
+ 6338 21391
+ 21388 21875
= 21876 21415
spec 21437 21371 21438
refl 21874
law 21879
subst 21877 21873 21795 21878 21880
+ 6338 21415
+ 21388 21436
= 21882 21883
+ 13572 8
+ 13572 1
+ 5 21886
= 21885 21887
all 21888
spec 34 6321 2607
spec 21889 21368 21890
spec 21884 21371 21891
subst 21872 21874 21796 21881 21892
refl 21868
law 21894
subst 21871 21867 21796 21893 21895
+ 6338 13631
+ 13602 21436
= 21897 21898
spec 21889 13560 21890
spec 21899 21530 21900
subst 21866 21868 21797 21896 21901
refl 21862
law 21903
subst 21865 21861 21797 21902 21904
+ 6338 14300
+ 7315 21436
= 21906 21907
spec 21889 64 21890
spec 21908 21788 21909
subst 21860 21862 21798 21905 21910
refl 21856
law 21912
subst 21859 21855 21798 21911 21913
+ 21714 1
+ 17 21436
= 21915 21916
spec 6949 6321 6950
spec 21917 21789 21918
subst 21794 21856 21799 21914 21919
subst 21794 21799 21712 21854 21920
* 51 21425
* 21781 21425
+ 21922 21923
* 51 21714
* 21784 21714
+ 21925 21926
= 21927 1
+ 21425 21923
+ 21714 21926
= 21930 21915
= 21926 1
+ 13560 21371
+ 21668 21933
+ 13602 21391
+ 21670 21935
= 21936 1
+ 21368 21933
+ 64 21938
+ 21388 21935
+ 7315 21940
= 21941 14300
+ 21388 13631
+ 13602 21415
= 21943 21944
+ 21474 1
+ 5 21946
= 21477 21947
all 21948
spec 34 21368 2607
spec 21949 13560 21950
spec 21945 21371 21951
refl 21939
law 21953
subst 21942 21938 21788 21952 21954
spec 21673 21933 21674
subst 21937 21939 21789 21955 21956
* 5958 21425
+ 21678 21958
* 5 21714
* 13570 21714
+ 21960 21961
= 21962 1
+ 21668 21958
+ 21670 21961
= 21965 21671
= 21961 1
* 5958 5
* 5958 6321
+ 21968 21969
* 13570 17
* 13570 6338
+ 21971 21972
= 21973 1
+ 13560 21969
+ 13602 21972
= 21976 13631
= 21972 1
* 112 6321
* 1 21979
* 127 6338
* 5 21981
= 21982 59
= 21981 1
* 430 112
* 2230 127
= 21986 5176
refl 21985
law 21988
subst 21987 430 6321 6420 21989
= 1 21986
* 2230 1
* 127 335
= 21992 21993
spec 14050 17 14051
spec 21994 112 21995
subst 21991 21985 21979 21996 21989
subst 21984 21985 21562 21990 21997
subst 21984 21562 21370 21570 21998
refl 21980
law 22000
subst 21983 21979 21370 21999 22001
* 13570 1
* 5 4573
= 22003 22004
spec 85 112 14095
spec 22005 6321 22006
subst 21978 21980 21371 22002 22007
refl 21975
law 22009
subst 21977 21969 21371 22008 22010
+ 1 21972
= 21973 22012
= 21971 1
* 1 148
* 5 146
= 22016 59
refl 22015
law 22018
subst 22017 148 6327 10097 22019
spec 22005 5 22006
subst 22014 22015 13560 22020 22021
refl 21970
law 22023
subst 22013 21968 13560 22022 22024
subst 21974 21975 21933 22011 22025
* 13570 25
+ 21971 22003
= 22027 22028
* 7305 8
* 7305 5
* 7305 1
+ 22031 22032
= 22030 22033
all 22034
spec 74 5958 2607
spec 22035 5 22036
spec 22029 6321 22037
subst 21967 21970 21933 22026 22038
refl 21964
law 22040
subst 21966 21958 21933 22039 22041
+ 1 21961
= 21962 22043
refl 21959
law 22045
subst 22044 21678 21668 21683 22046
subst 21963 21964 21934 22042 22047
* 21784 1
+ 59 22003
= 22049 22050
spec 79 5958 6427
spec 22051 21425 22052
subst 21932 21959 21934 22048 22053
subst 21932 21934 21789 21957 22054
refl 21929
law 22056
subst 21931 21923 21789 22055 22057
+ 1 21926
= 21927 22059
= 21925 1
* 51 6321
+ 244 22062
* 51 6338
+ 6405 22064
= 22065 1
+ 5 22062
+ 17 22064
= 22068 25
spec 56 6321 2607
refl 22067
law 22071
subst 22069 22062 6321 22070 22072
+ 1 22064
= 22065 22074
refl 22063
law 22076
subst 22075 244 5 10246 22077
subst 22066 22067 21425 22073 22078
* 51 25
+ 6405 55
= 22080 22081
spec 14209 5 14210
spec 22082 6321 22083
subst 22061 22063 21425 22079 22084
refl 21924
law 22086
subst 22060 21922 21425 22085 22087
subst 21928 21929 21790 22058 22088
* 21785 1
+ 55 22049
= 22090 22091
spec 5171 21781 5172
spec 22092 21425 22093
subst 21787 21924 21790 22089 22094
subst 21787 21790 21712 21921 22095
* 21782 523
* 21785 2231
= 22098 22090
refl 22097
law 22100
subst 22099 523 21425 21690 22101
* 1 2231
= 21365 22103
= 741 1
+ 21781 51
+ 21784 51
= 22107 1
+ 51 5958
+ 1 22109
spec 6456 5958 6458
+ 5958 51
+ 1 22112
+ 13570 51
+ 5 22114
= 22115 8
+ 13570 1
+ 1 13570
= 22117 22118
spec 15 5958 2607
spec 22119 51 22120
refl 22113
law 22122
subst 22116 22112 22109 22121 22123
+ 21784 1
+ 5 22117
= 22125 22126
spec 22 5958 6468
spec 22127 51 22128
subst 22108 22113 22110 22124 22129
subst 22108 22110 21782 22111 22130
s 21781
= 1 22107
+ 21781 0
s 22134
+ 21784 0
s 22136
= 22137 193
add0 21781
law 22139
refl 22135
law 22141
subst 22138 22134 21781 22140 22142
addS 21781 0
law 22144
subst 22108 22135 22132 22143 22145
refl 22106
law 22147
subst 22133 22106 22132 22146 22148
= 741 193
= 643 1
* 3260 1
* 4951 5
= 22153 1
+ 55 335
+ 244 2240
= 22156 1
+ 1 335
+ 5 2240
= 22159 8
spec 6418 1 6419
refl 22158
law 22162
subst 22160 335 5958 22161 22163
+ 1 2240
= 22156 22165
refl 22155
law 22167
subst 22166 55 1 14725 22168
subst 22157 22158 21781 22164 22169
spec 10253 1 10254
subst 22154 22155 21781 22170 22171
= 643 64
refl 385
law 22174
subst 22173 380 3260 6374 22175
subst 22151 22152 21781 22172 22176
refl 522
law 22178
subst 22150 385 21781 22177 22179
subst 22105 22132 22106 22149 22180
subst 22105 22106 21782 22131 22181
refl 524
law 22183
subst 22104 522 21782 22182 22184
subst 21780 22097 21783 22102 22185
subst 21780 21783 21712 22096 22186
refl 525
law 22188
subst 21779 524 21712 22187 22189
subst 21367 21713 21376 21778 22190
subst 21367 21376 529 21708 22191
gen 22192
gen 22193
gen 22194
gen 22195
mp 534 21364 22196
intro 22197
imp 501 20230
all 22199
imp 22200 89
all 22201
imp 22202 89
imp 204 22203
all 22204
spec 22204 1 2607
spec 92 1 2607
mp 92 22206 22207
intro 22208
imp 384 20230
all 22210
imp 22211 89
all 22212
imp 22213 89
imp 234 22214
imp 22204 22215
all 22216
imp 1544 512
all 22218
imp 22219 89
all 22220
imp 22221 89
imp 97 22222
ind 22204
s 5821
* 22225 1
* 264 0
s 22227
= 22226 22228
imp 22229 89
all 22230
imp 22231 89
imp 1544 22232
all 22233
spec 22220 0 2607
spec 181 1 2607
imp 97 186
imp 262 22237
all 15770
spec 125 193 2607
spec 22239 0 22240
spec 22238 1 22241
mp 1544 22242 2607
mp 97 22243 6021
mp 180 22236 22244
intro 22245
dne 22246
intro 22247
gen 22248
mp 22234 22235 22249
intro 22250
intro 22251
mp 22223 22224 22252
spec 19505 5 19506
mp 102 22254 19508
mp 234 22255 2607
mp 204 2607 22256
* 19001 17
s 22258
= 20240 22259
imp 22260 89
all 22261
imp 22262 89
imp 6194 22263
all 22264
imp 22265 89
all 22266
imp 22267 89
* 462 5
= 22269 20414
imp 22270 89
all 22271
imp 22272 89
imp 22273 89
all 22274
* 592 5
= 22276 20425
imp 22277 89
all 22278
imp 22279 89
imp 22280 89
all 22281
imp 22282 89
imp 2263 22283
imp 4826 22284
imp 18999 22285
imp 5336 22286
imp 2881 19049
imp 326 22288
all 22289
* 760 5
s 20450
= 22291 22292
imp 22293 89
all 22294
imp 22295 89
imp 22296 89
all 22297
imp 22298 89
imp 234 22299
imp 10648 22300
imp 22290 22301
imp 19045 22302
all 22303
= 313 597
imp 22305 89
all 22306
imp 22307 89
= 59 765
imp 22309 89
all 22310
imp 22311 89
imp 445 22312
imp 326 22313
all 22314
* 793 5
* 18332 1
s 22317
= 22316 22318
imp 22319 89
all 22320
imp 22321 89
imp 22322 89
all 22323
imp 22324 89
imp 234 22325
imp 457 22326
imp 22315 22327
imp 22308 22328
all 22329
all 22330
spec 478 112 2607
spec 22331 17 22332
spec 22304 17 22333
spec 22287 5 22334
mp 441 22335 2607
mp 453 22336 2607
mp 4822 22337 4863
mp 815 22338 2607
* 20554 17
s 22340
= 20582 22341
imp 22342 89
all 22343
imp 22344 89
imp 6209 22345
all 22346
imp 22347 89
all 22348
imp 22349 89
= 7 848
imp 22351 89
all 22352
imp 22353 89
* 19258 1
* 19289 17
s 22356
= 22355 22357
imp 22358 89
all 22359
imp 22360 89
imp 22354 22361
all 22362
imp 22363 89
all 22364
imp 22365 89
* 127 22341
+ 22367 17
* 20554 22368
s 22369
= 20582 22370
imp 22371 89
all 22372
imp 22373 89
imp 6209 22374
all 22375
* 17 20414
+ 22377 1
spec 22364 22378 2607
* 793 1
= 22380 5
imp 22381 89
all 22382
imp 22383 89
s 20655
* 20289 22385
* 112 22385
+ 22387 5
* 19001 22388
s 22389
= 1 22370
* 20554 1
s 22392
* 127 22393
+ 22394 1
* 20554 22395
s 22396
* 20556 22393
= 22397 22398
* 19289 1
s 22400
* 5 22401
+ 22402 1
* 19289 22403
s 22404
* 19289 5
s 22406
* 22407 22401
= 22405 22408
all 22409
spec 489 19001 2607
spec 22410 112 22411
spec 22399 5 22412
refl 22390
law 22414
subst 22391 22390 22386 22413 22415
imp 5283 89
* 20556 22341
= 20582 22418
imp 22419 89
all 22420
imp 22421 89
* 19289 446
s 22423
= 22380 22424
imp 22425 89
all 22426
imp 22427 89
* 22424 5
= 22380 22429
imp 22430 89
all 22431
imp 22432 89
imp 22428 22433
= 20506 17
imp 22435 89
all 22436
imp 22437 89
= 20506 69
imp 22439 89
all 22440
imp 22441 89
imp 22438 22442
all 22443
* 193 590
s 22445
spec 346 22446 2607
spec 22444 20289 22447
spec 22434 22385 22448
= 22355 22424
imp 22450 89
all 22451
imp 22452 89
imp 5340 22453
spec 22454 1 2607
spec 210 1 2607
spec 209 127 22456
spec 349 1 2607
spec 348 127 22458
mp 6209 22459 2607
mp 7140 22457 22460
mp 22417 22461 2607
mp 2239 22455 22462
mp 20586 22449 22463
mp 22422 2607 22464
intro 22465
* 19289 112
s 22467
* 22424 22468
= 22355 22469
imp 22470 89
all 22471
imp 22472 89
subst 6083 1 127 2607 6085
* 848 765
s 22475
* 22476 1
= 22477 5
imp 22478 89
all 22479
imp 22480 89
* 22385 20289
= 1 22418
* 20556 1
* 1 20556
= 22484 22485
spec 66 20289 2607
spec 22486 22385 22487
refl 22386
law 22489
subst 22483 22386 22482 22488 22490
* 18302 1
= 22492 22341
imp 22493 89
all 22494
imp 22495 89
= 22477 22468
imp 22497 89
all 22498
imp 22499 89
* 22468 5
= 22477 22501
imp 22502 89
all 22503
imp 22504 89
imp 22500 22505
* 1022 798
s 22507
* 22508 1
= 22509 17
imp 22510 89
all 22511
imp 22512 89
= 22509 69
imp 22514 89
all 22515
imp 22516 89
imp 22513 22517
all 22518
spec 346 18273 2607
spec 22519 22385 22520
spec 22506 20289 22521
* 18273 17
= 22523 22385
spec 22494 17 2607
mp 22524 22525 2607
intro 22526
mp 22496 22522 22527
subst 22481 22482 22386 22491 22528
subst 22473 127 1 22474 22529
mp 22422 2607 22530
intro 22531
mp 22417 22466 22532
intro 22533
dne 22534
subst 22384 22386 22390 22416 22535
intro 22536
gen 22537
mp 22376 22379 22538
intro 22539
mp 22366 2607 22540
intro 22541
gen 22542
mp 22272 2607 22543
intro 22544
dne 22545
mp 22350 2607 22546
intro 22547
gen 22548
mp 22275 22339 22549
intro 22550
dne 22551
mp 22268 2607 22552
intro 22553
gen 22554
mp 22202 22257 22555
intro 22556
dne 22557
intro 22558
intro 22559
gen 22560
mp 22217 22253 22561
mp 22205 22209 22562
intro 22563
intro 22564
gen 22565
gen 22566
mp 521 22198 22567
intro 22568
* 17 10054
+ 22570 5
* 112 22571
s 22572
= 22573 1
* 17 17
* 5 22575
* 1 22576
+ 5483 7315
+ 22577 22578
+ 51 22579
s 430
* 22581 10054
= 1 22582
= 22582 1
+ 51 7315
+ 51 5483
* 22585 22586
+ 51 6321
* 22588 10088
= 22589 1
+ 22577 7315
+ 22586 22591
* 5 21370
+ 22593 6321
+ 10088 22594
= 22595 1
+ 5483 22591
+ 51 22597
+ 6327 22594
+ 51 22599
= 22600 313
+ 22593 1
+ 6327 22602
+ 22593 6329
= 22603 22604
+ 6941 8
+ 5 6944
= 22606 22607
all 22608
spec 34 5483 2607
spec 22609 22577 22610
spec 22605 7315 22611
refl 22598
law 22613
subst 22601 22597 22579 22612 22614
+ 10088 1
+ 51 6329
= 22616 22617
spec 4960 5483 4961
spec 22618 22591 22619
subst 22596 22598 22580 22615 22620
* 51 22586
* 7315 22586
+ 22622 22623
* 51 10088
* 6321 10088
+ 22625 22626
= 22627 1
+ 22586 22623
+ 10088 22626
= 22630 22616
= 22626 1
+ 7315 22577
+ 1 6321
= 7681 22634
spec 15 7315 2607
spec 22635 22577 22636
* 7315 5483
+ 21627 22638
* 6321 51
* 6321 6327
+ 22640 22641
= 22642 1
+ 7315 22638
+ 6321 22641
= 22645 7681
= 22641 1
* 1 22575
* 5 22648
* 5 21369
* 17 22650
= 22651 1
* 64 22575
spec 14273 22575 14274
* 59 22575
* 69 21369
* 1 21369
= 22656 22657
refl 22655
law 22659
subst 22658 59 64 14310 22660
= 1 22656
spec 84 22575 14315
subst 22662 22655 22649 22663 22660
subst 22652 22655 22653 22661 22664
subst 22652 22653 22577 22654 22665
* 17 5483
* 5 22667
* 112 6327
* 17 22669
= 22670 70
= 22669 1
* 5483 17
* 6327 1
* 5 335
= 22674 22675
spec 85 17 14095
spec 22676 17 22677
* 70 17
* 148 112
= 22680 5958
refl 22679
law 22682
subst 22681 70 5483 6386 22683
= 1 22680
spec 7356 1 7357
spec 7397 17 22686
subst 22685 22679 22667 22687 22683
subst 22672 22679 22673 22684 22688
subst 22672 22673 22648 22678 22689
refl 22668
law 22691
subst 22671 22667 22648 22690 22692
spec 7647 5483 7648
subst 22647 22668 22649 22693 22694
subst 22647 22649 22577 22666 22695
refl 22644
law 22697
subst 22646 22638 22577 22696 22698
+ 1 22641
= 22642 22700
spec 53 7315 2607
refl 22639
law 22703
subst 22701 21627 7315 22702 22704
subst 22643 22644 22633 22699 22705
* 6321 313
+ 22640 7645
= 22707 22708
* 6338 8
* 6338 5
+ 22711 7659
= 22710 22712
all 22713
spec 74 7315 2607
spec 22714 51 22715
spec 22709 5483 22716
subst 22632 22639 22633 22706 22717
subst 22632 22633 22591 22637 22718
refl 22629
law 22720
subst 22631 22623 22591 22719 22721
+ 1 22626
= 22627 22723
= 22625 1
* 51 51
* 51 5483
+ 22726 22727
* 51 6327
+ 22726 22729
= 22730 1
+ 51 22727
+ 51 22729
= 22733 313
spec 56 5483 2607
refl 22732
law 22736
subst 22734 22727 5483 22735 22737
+ 1 22729
= 22730 22739
spec 56 51 2607
refl 22728
law 22742
subst 22740 22726 51 22741 22743
subst 22731 22732 22586 22738 22744
* 51 313
+ 22726 55
= 22746 22747
spec 14209 51 14210
spec 22748 5483 22749
subst 22725 22728 22586 22745 22750
refl 22624
law 22752
subst 22724 22622 22586 22751 22753
subst 22628 22629 22592 22722 22754
* 22588 1
+ 55 7645
= 22756 22757
spec 5171 7315 5172
spec 22758 22586 22759
subst 22590 22624 22592 22755 22760
subst 22590 22592 22580 22621 22761
* 22585 480
* 22588 10054
= 22764 22756
= 10054 1
+ 5483 51
+ 1 6327
= 6329 22768
spec 15 5483 2607
spec 22769 51 22770
s 5483
= 1 10091
= 10091 1
+ 5483 0
s 22775
= 10108 193
add0 5483
law 22778
refl 22776
law 22780
subst 22777 22775 5483 22779 22781
addS 5483 0
law 22783
subst 22774 22776 22772 22782 22784
refl 22767
law 22786
subst 22773 22767 22772 22785 22787
= 10054 193
refl 480
law 22790
subst 22789 70 5483 6386 22791
subst 22766 22772 22767 22788 22792
subst 22766 22767 22586 22771 22793
refl 22763
law 22795
subst 22765 480 22586 22794 22796
* 1 10054
= 22582 22798
= 22581 1
+ 7315 51
spec 22635 51 22636
s 7315
+ 6321 51
= 1 22804
= 22804 1
+ 7315 0
s 22807
+ 6321 0
s 22809
= 22810 193
add0 7315
law 22812
refl 22808
law 22814
subst 22811 22807 7315 22813 22815
addS 7315 0
law 22817
subst 22806 22808 22803 22816 22818
refl 22801
law 22820
subst 22805 22801 22803 22819 22821
= 22581 193
refl 485
law 22824
subst 22823 69 7315 7525 22825
subst 22800 22803 22801 22822 22826
subst 22800 22801 22585 22802 22827
refl 486
law 22829
subst 22799 485 22585 22828 22830
subst 22584 22763 22587 22797 22831
subst 22584 22587 22580 22762 22832
subst 22583 486 22580 22833 22830
+ 22579 51
+ 6327 6321
+ 22593 22836
+ 22837 51
= 22838 1
+ 51 22578
+ 22577 22840
+ 22593 313
+ 51 22602
= 22842 22843
* 17 21390
+ 22845 8
+ 22845 1
+ 5 22847
= 22846 22848
all 22849
spec 34 22577 2607
spec 22850 51 22851
spec 22844 22578 22852
+ 22578 51
+ 22577 22854
+ 22836 51
+ 22593 22856
= 22857 22602
= 22856 1
+ 5483 22585
+ 6327 313
= 22861 22617
spec 22609 51 22610
spec 22862 7315 22863
+ 5483 22801
+ 6327 22804
= 22866 6329
refl 22865
law 22868
subst 22867 22801 22585 22802 22869
+ 22836 1
+ 6327 7681
= 22871 22872
+ 6941 5
+ 22874 1
= 22875 22606
all 22876
spec 23 5483 2607
spec 22877 7315 22878
spec 22873 51 22879
subst 22859 22865 22860 22870 22880
subst 22859 22860 22840 22864 22881
refl 22855
law 22883
subst 22858 22854 22840 22882 22884
+ 22837 1
+ 22593 22871
= 22886 22887
+ 22845 5
+ 22889 1
= 22890 22846
all 22891
spec 23 22577 2607
spec 22892 22578 22893
spec 22888 51 22894
subst 22839 22855 22841 22885 22895
subst 22839 22841 22580 22853 22896
s 22579
= 1 22838
+ 22579 0
s 22900
+ 22837 0
s 22902
= 22903 193
add0 22579
law 22905
refl 22901
law 22907
subst 22904 22900 22579 22906 22908
addS 22579 0
law 22910
subst 22839 22901 22898 22909 22911
refl 22835
law 22913
subst 22899 22835 22898 22912 22914
= 22573 193
= 22572 1
* 1 7315
+ 22918 5
+ 1 22919
* 17 22920
* 5 6321
+ 22922 17
+ 5 22923
* 112 22924
= 22925 1
* 17 22919
+ 70 22927
* 112 22923
+ 148 22929
= 22930 1
+ 5483 22927
+ 6327 22929
= 22933 6329
= 22929 1
* 17 22918
+ 22936 69
* 112 22922
+ 22938 430
= 22939 1
+ 22577 69
+ 22593 430
= 22942 22602
refl 22941
law 22944
subst 22943 69 7315 7525 22945
+ 1 430
= 22939 22947
= 22938 1
* 17 7315
* 1 22950
* 5 21979
= 22952 59
= 21979 1
* 7315 17
spec 7647 17 7648
* 69 17
= 21985 5958
refl 22957
law 22959
subst 22958 69 7315 7525 22960
= 1 21985
spec 7698 17 7699
subst 22962 22957 22950 22963 22960
subst 22954 22957 22955 22961 22964
subst 22954 22955 22576 22956 22965
refl 22951
law 22967
subst 22953 22950 22576 22966 22968
* 5483 7315
spec 22676 7315 22677
* 70 7315
* 148 6321
= 22973 21368
refl 22972
law 22975
subst 22974 70 5483 6386 22976
= 1 22973
spec 7397 7315 22686
subst 22978 22972 22936 22979 22976
subst 22949 22972 22970 22977 22980
subst 22949 22970 22951 22971 22981
subst 22949 22951 22577 22969 22982
refl 22937
law 22984
subst 22948 22936 22577 22983 22985
subst 22940 22941 22591 22946 22986
+ 22922 1
* 112 22988
+ 22938 335
= 22989 22990
spec 6352 22918 6353
spec 22991 5 22992
subst 22935 22937 22591 22987 22993
refl 22932
law 22995
subst 22934 22927 22591 22994 22996
+ 1 22929
= 22930 22998
refl 22928
law 23000
subst 22999 70 5483 6386 23001
subst 22931 22932 22597 22997 23002
spec 6352 1 6353
spec 6981 22919 23004
subst 22926 22928 22597 23003 23005
subst 22926 22597 22579 22612 23006
= 22572 335
= 22571 1
+ 22919 1
+ 22923 5
= 23011 1
+ 22918 13
+ 22922 8
+ 5 22988
= 23014 23015
* 17 6338
+ 23017 8
+ 23017 1
+ 5 23019
= 23018 23020
all 23021
spec 34 22918 2607
spec 23022 1 23023
spec 23016 5 23024
+ 22918 8
+ 22922 18
= 23027 22988
refl 23026
law 23029
subst 23028 8 13 20976 23030
+ 22923 1
+ 22922 25
= 23032 23033
+ 23017 5
+ 23035 1
= 23036 23018
all 23037
spec 23 22918 2607
spec 23038 5 23039
spec 23034 1 23040
subst 23012 23026 23013 23031 23041
subst 23012 23013 22920 23025 23042
= 22571 13
= 22570 1
* 5 22586
* 17 10088
= 23047 1
+ 5 22918
spec 20204 22918 20205
* 5 5483
+ 6967 23051
* 17 6327
+ 6335 23053
= 23054 1
+ 5 23051
+ 17 23053
= 23057 25
= 23053 1
* 64 17
spec 14273 17 14274
* 59 17
* 69 112
= 23063 5958
refl 23062
law 23065
subst 23064 59 64 14310 23066
= 1 23063
spec 84 17 14315
subst 23068 23062 23051 23069 23066
subst 23059 23062 23060 23067 23070
subst 23059 23060 22918 23061 23071
refl 23056
law 23073
subst 23058 23051 22918 23072 23074
+ 1 23053
= 23054 23076
refl 23052
law 23078
subst 23077 6967 5 6972 23079
subst 23055 23056 23049 23075 23080
spec 6978 5483 6984
subst 23048 23052 23049 23081 23082
subst 23048 23049 22919 23050 23083
= 22570 70
refl 481
law 23086
subst 23085 480 22586 22794 23087
subst 23045 23046 22919 23084 23088
refl 482
law 23090
subst 23044 481 22919 23089 23091
subst 23009 23010 22920 23043 23092
refl 483
law 23094
subst 23008 482 22920 23093 23095
subst 22917 22921 22579 23007 23096
refl 484
law 23098
subst 22916 483 22579 23097 23099
subst 22574 22898 22835 22915 23100
subst 22574 22835 22580 22897 23101
subst 22574 22580 486 22834 23102
gen 23103
gen 23104
gen 23105
mp 490 22569 23106
intro 23107
* 17668 5
* 18273 1
s 23110
= 23109 23111
imp 23112 89
all 23113
imp 23114 89
imp 23115 89
all 23116
imp 23117 89
= 58 446
imp 23119 89
all 23120
spec 18998 193 2607
spec 317 1 2607
mp 317 23122 23123
imp 710 186
imp 5517 23125
spec 22239 17 22240
spec 23126 112 23127
+ 193 5
= 23129 17
spec 499 5 2607
+ 6 17
= 23132 1
+ 51 13
+ 168 5
= 1 23135
= 23135 1
+ 3258 5
= 23138 1
+ 51 18
= 23140 313
refl 4958
law 23142
subst 23141 8 13 20976 23143
+ 3258 1
+ 51 25
= 23145 23146
spec 4960 5 4961
spec 23147 1 23148
subst 23139 4958 23134 23144 23149
= 23135 13
= 168 1
+ 5 51
spec 20204 51 20205
= 1 3283
= 3283 1
s 10358
= 3292 193
refl 23157
law 23159
subst 23158 10358 5 12102 23160
addS 5 0
law 23162
subst 23156 23157 6 23161 23163
refl 23153
law 23165
subst 23155 23153 6 23164 23166
subst 23152 23153 4956 23154 23167
refl 7
law 23169
subst 23151 6 4956 23168 23170
subst 23137 4957 23134 23150 23171
subst 23136 7 23134 23172 23170
+ 313 5
spec 4960 1 4961
spec 4959 5 23175
= 23132 42
= 6 1
spec 15 1 2607
spec 14 51 23179
= 1 23153
= 23153 1
s 10350
= 23157 193
refl 23183
law 23185
subst 23184 10350 1 10365 23186
addS 1 0
law 23188
subst 23182 23183 193 23187 23189
refl 10095
law 23191
subst 23181 10095 193 23190 23192
subst 23178 10095 313 23180 23193
refl 23129
law 23195
subst 23177 193 313 23194 23196
subst 23133 23174 23134 23176 23197
subst 23133 23134 7 23173 23198
subst 23133 7 17 2607 23199
mp 23130 23131 23200
intro 23201
mp 501 23128 23202
mp 1311 23203 2607
mp 2263 23124 23204
* 19144 5
s 22492
= 23206 23207
imp 23208 89
all 23209
imp 23210 89
imp 23211 89
all 23212
imp 23213 89
* 17668 1
* 17667 17667
* 17667 23216
s 23217
= 23215 23218
imp 23219 89
all 23220
= 313 17667
imp 23222 89
all 23223
imp 23224 89
spec 428 458 2607
spec 16674 446 16675
mp 5755 23227 16677
mp 19045 23228 2607
mp 23225 23226 23229
* 638 765
s 23231
* 23232 5
s 22477
= 23233 23234
imp 23235 89
all 23236
imp 23237 89
imp 23238 89
all 23239
imp 23240 89
* 636 19143
* 6297 23242
+ 23243 5
* 19144 23244
= 23245 23207
imp 23246 89
all 23247
imp 23248 89
* 380 17667
* 2088 23250
+ 23251 1
spec 23239 23252 2607
* 17668 23252
* 18273 23251
s 23255
= 23254 23256
spec 23247 23251 2607
= 23245 1
* 17668 23251
+ 23260 23215
* 19144 23243
+ 23262 23206
= 23263 1
+ 23260 23218
* 19143 19143
* 19143 23266
s 23267
+ 23262 23268
= 23269 1
* 591 23251
s 23271
+ 23260 23272
* 18211 23243
s 23274
+ 23262 23275
= 23276 1
+ 17668 591
* 23278 23251
s 23279
+ 19144 18211
* 23281 23243
s 23282
* 1 23243
s 23284
= 23283 23285
= 1 18302
= 18302 1
+ 380 168
* 23289 590
s 23290
+ 636 380
* 23292 597
s 23293
= 23294 1
+ 17667 591
s 23296
= 1 23281
+ 19144 1
+ 19143 1
s 23300
= 23299 23301
spec 11 17667 2607
spec 23302 591 23303
refl 23278
law 23305
subst 23298 23278 23297 23304 23306
= 23294 193
* 23292 1
+ 646 385
= 23309 23310
+ 638 5
* 23312 1
+ 12215 59
= 23313 23314
all 23315
spec 80 380 2607
spec 23316 168 23317
spec 23311 590 23318
refl 23291
law 23320
subst 23308 23290 23296 23319 23321
subst 23295 23297 23278 23307 23322
s 9509
= 18302 23324
s 1628
= 1 23292
addS 380 17
law 23328
refl 23289
law 23330
subst 23327 23289 23326 23329 23331
= 638 193
+ 636 112
= 1 23334
refl 1628
law 23336
subst 23335 1628 127 2607 23337
refl 636
law 23339
subst 23333 127 1628 23338 23340
subst 4965 23326 23289 23332 23341
refl 18273
law 23343
subst 23325 636 23289 23342 23344
subst 23288 23291 23278 23323 23345
subst 23287 18273 23278 23346 23344
refl 23280
law 23348
subst 23286 23278 18273 23347 23349
+ 23260 23271
s 23351
+ 23262 23274
s 23353
= 23354 193
= 1 23282
* 23281 1
* 19144 1
* 18211 1
+ 23358 23359
= 23357 23360
+ 23232 5
* 23362 1
* 23232 1
+ 23364 59
= 23363 23365
all 23366
spec 80 17668 2607
spec 23367 591 23368
spec 23361 23251 23369
refl 23279
law 23371
subst 23356 23279 23351 23370 23372
refl 23352
law 23374
subst 23355 23351 23279 23373 23375
addS 23260 23271
law 23377
subst 23277 23352 23280 23376 23378
subst 23277 23280 23256 23350 23379
+ 23262 193
= 23269 23381
= 1 23274
= 23274 1
* 168 2088
* 590 23250
* 23385 23386
* 597 23242
* 1 23388
= 23389 23267
* 380 6297
= 1 23391
= 23391 1
* 380 278
* 636 17441
= 23395 646
refl 23394
law 23397
subst 23396 278 590 2607 23398
+ 22922 6327
+ 7315 23400
+ 5 23401
= 1 23395
= 23395 1
+ 5 7315
* 3260 23405
* 4951 6322
= 23407 1
+ 23405 23400
+ 6322 1
+ 17 7681
= 23410 23411
spec 6949 7315 6950
spec 23412 23400 23413
* 51 23405
* 112 23405
+ 23415 23416
* 51 6322
* 127 6322
+ 23418 23419
= 23420 1
+ 23405 23416
+ 6322 23419
= 23423 23410
= 23419 1
+ 6327 22922
spec 10092 22922 10093
* 112 7315
+ 148 23428
* 127 6321
+ 146 23430
= 23431 1
+ 6327 23428
+ 6941 23430
= 23434 6944
= 23430 1
* 5 430
* 17 2230
= 23438 70
refl 23437
law 23440
subst 23439 430 6321 6420 23441
* 6327 17
* 6941 1
* 17 4573
= 23444 23445
spec 7398 112 7399
spec 23446 17 23447
* 148 17
* 146 112
= 23450 5958
refl 23449
law 23452
subst 23451 148 6327 10097 23453
= 1 23450
* 146 1
* 127 70
= 23456 23457
spec 14050 5 14051
spec 23458 17 23459
subst 23455 23449 23428 23460 23453
subst 23436 23449 23443 23454 23461
subst 23436 23443 23437 23448 23462
subst 23436 23437 22922 23442 23463
refl 23433
law 23465
subst 23435 23428 22922 23464 23466
+ 1 23430
= 23431 23468
refl 23429
law 23470
subst 23469 148 6327 10097 23471
subst 23432 23433 23426 23467 23472
* 127 25
+ 146 4573
= 23474 23475
* 446 8
+ 4223 5354
= 23477 23478
all 23479
spec 74 112 2607
spec 23480 5 23481
spec 23476 7315 23482
subst 23425 23429 23426 23473 23483
subst 23425 23426 23400 23427 23484
refl 23422
law 23486
subst 23424 23416 23400 23485 23487
+ 1 23419
= 23420 23489
= 23418 1
* 51 7315
+ 244 23492
+ 6405 22062
= 23494 1
+ 5 23492
+ 17 22062
= 23497 25
spec 56 7315 2607
refl 23496
law 23500
subst 23498 23492 7315 23499 23501
+ 1 22062
= 23494 23503
refl 23493
law 23505
subst 23504 244 5 10246 23506
subst 23495 23496 23405 23502 23507
spec 22082 7315 22083
subst 23491 23493 23405 23508 23509
refl 23417
law 23511
subst 23490 23415 23405 23510 23512
subst 23421 23422 23409 23488 23513
spec 10253 23405 10254
subst 23408 23417 23409 23514 23515
subst 23408 23409 23402 23414 23516
* 3260 278
* 4951 17441
= 23519 10251
= 17441 1
* 3258 5
* 3260 17
= 23523 1
+ 244 69
+ 6405 430
= 23526 1
+ 5 69
+ 17 430
= 23529 25
refl 23528
law 23531
subst 23530 69 7315 7525 23532
= 23526 22947
refl 23525
law 23535
subst 23534 244 5 10246 23536
subst 23527 23528 23405 23533 23537
= 22152 22155
spec 5171 17 5172
spec 23539 5 23540
subst 23524 23525 23405 23538 23541
= 17441 5483
refl 278
law 23544
subst 23543 168 3258 3306 23545
subst 23521 23522 23405 23542 23546
refl 23518
law 23548
subst 23520 278 23405 23547 23549
* 1 17441
= 23395 23551
subst 23552 380 3260 6374 23398
subst 23404 23518 23406 23550 23553
subst 23404 23406 23402 23517 23554
subst 23403 23394 23402 23555 23398
* 3258 6939
* 3260 6942
= 23558 1
+ 7315 22922
+ 6939 23560
+ 6321 23017
+ 6942 23562
= 23563 1
+ 6327 23560
+ 5 23565
+ 6941 23562
+ 17 23567
= 23568 25
= 23567 1
+ 7315 23426
+ 6941 23017
+ 6321 23572
= 23573 7681
refl 23571
law 23575
subst 23574 23426 23400 23427 23576
+ 6941 7681
+ 6321 6944
= 23578 23579
+ 13561 8
+ 13561 1
+ 5 23582
= 23581 23583
all 23584
spec 34 6327 2607
spec 23585 7315 23586
spec 23580 22922 23587
subst 23570 23571 23401 23577 23588
refl 23566
law 23590
subst 23569 23565 23401 23589 23591
spec 6946 23560 6951
subst 23564 23566 23402 23592 23593
* 51 6939
* 17 6939
+ 23595 23596
* 51 6942
* 112 6942
+ 23598 23599
= 23600 1
+ 6939 23596
+ 6942 23599
= 23603 6943
= 23599 1
+ 69 23053
* 112 6941
+ 430 23607
= 23608 1
+ 7315 23053
+ 6321 23607
= 23611 7681
= 23607 1
* 7315 112
spec 7647 112 7648
* 430 127
= 23616 5176
refl 23063
law 23618
subst 23617 69 7315 7525 23619
= 1 23616
spec 7698 112 7699
subst 23621 23063 23053 23622 23619
subst 23613 23063 23614 23620 23623
subst 23613 23614 22922 23615 23624
refl 23610
law 23626
subst 23612 23053 22922 23625 23627
+ 1 23607
= 23608 23629
refl 23606
law 23631
subst 23630 69 7315 7525 23632
subst 23609 23610 23560 23628 23633
* 112 25
+ 430 335
= 23635 23636
spec 6352 5 6353
spec 23637 6327 23638
subst 23605 23606 23560 23634 23639
refl 23602
law 23641
subst 23604 23596 23560 23640 23642
+ 1 23599
= 23600 23644
= 23598 1
+ 244 22729
* 51 6941
+ 6405 23648
= 23649 1
+ 5 22729
+ 17 23648
= 23652 25
spec 56 6327 2607
refl 23651
law 23655
subst 23653 22729 6327 23654 23656
+ 1 23648
= 23649 23658
refl 23647
law 23660
subst 23659 244 5 10246 23661
subst 23650 23651 6939 23657 23662
spec 22082 6327 22083
subst 23646 23647 6939 23663 23664
refl 23597
law 23666
subst 23645 23595 6939 23665 23667
subst 23601 23602 23561 23643 23668
spec 23539 6939 23540
subst 23559 23597 23561 23669 23670
subst 23559 23561 23402 23594 23671
* 3258 2088
* 3260 6297
= 23674 22152
refl 23673
law 23676
subst 23675 2088 6939 10261 23677
* 1 6297
= 23391 23679
refl 23385
law 23681
subst 23680 168 3258 3306 23682
subst 23393 23673 23557 23678 23683
subst 23393 23557 23402 23672 23684
subst 23393 23402 23394 23556 23685
subst 23393 23394 17667 23399 23686
subst 23392 23385 17667 23687 23682
* 19143 1
= 23689 23267
= 1 23388
= 23388 1
* 590 380
* 23693 17667
* 597 636
* 23695 19143
* 1 19143
= 23696 23697
spec 9657 380 9658
refl 23694
law 23700
subst 23698 23693 17667 23699 23701
= 1 23696
* 23695 1
* 597 646
= 23704 23705
spec 9670 380 9671
spec 23706 17667 23707
subst 23703 23694 23386 23708 23701
subst 23692 23694 23216 23702 23709
refl 23386
law 23711
subst 23691 23386 23216 23710 23712
refl 23217
law 23714
subst 23690 23216 23386 23713 23715
subst 23390 17667 23385 23688 23716
* 6297 1
* 18211 23718
* 23391 7514
= 23719 23720
* 18257 59
* 643 7430
= 23722 23723
all 23724
* 12854 59
* 952 70
= 23726 23727
all 23728
all 23729
spec 436 168 2607
spec 23730 590 23731
spec 23725 2088 23732
spec 23721 23250 23733
subst 23384 23387 23217 23717 23734
refl 23271
law 23736
subst 23383 23271 23217 23735 23737
refl 23265
law 23739
subst 23382 23217 23271 23738 23740
subst 23270 23273 23256 23380 23741
+ 23262 1
= 23263 23743
refl 23261
law 23745
subst 23744 23215 23218 2607 23746
subst 23264 23265 23256 23742 23747
+ 23243 1
* 19144 23749
+ 23262 23358
= 23750 23751
* 23232 8
+ 23233 23364
= 23753 23754
all 23755
spec 74 17668 2607
spec 23756 23251 23757
spec 23752 1 23758
subst 23259 23261 23256 23748 23759
mp 23257 23258 23760
intro 23761
mp 23249 23253 23762
intro 23763
mp 23241 2607 23764
intro 23765
gen 23766
mp 23221 23230 23767
intro 23768
dne 23769
mp 23214 2607 23770
intro 23771
gen 23772
mp 23121 23205 23773
intro 23774
dne 23775
mp 23118 2607 23776
intro 23777
gen 23778
mp 233 2607 23779
intro 23780
dne 23781
intro 23782
intro 23783
intro 23784
intro 23785
gen 23786
gen 23787
gen 23788
gen 23789
mp 479 23108 23790
intro 23791
* 2230 69
= 23793 1
* 112 83
* 112 69
* 127 23796
= 23797 1
* 112 14272
* 146 148
= 1 23800
spec 23458 70 23459
refl 432
law 23803
subst 23801 432 23799 23802 23804
= 23797 4573
= 23796 1
* 17 148
= 1 23808
= 23808 1
= 23808 70
refl 14272
law 23812
subst 23811 70 5483 6386 23813
subst 23810 23051 22918 23072 23814
subst 23809 14272 22918 23815 23813
* 17 64
= 23428 1
* 1 69
= 23437 59
refl 23819
law 23821
subst 23820 69 7315 7525 23822
* 5483 5
spec 22676 5 22677
* 70 5
= 23449 5483
refl 23826
law 23828
subst 23827 70 5483 6386 23829
= 1 23449
spec 7397 5 22686
subst 23831 23826 23817 23832 23829
subst 23818 23826 23824 23830 23833
subst 23818 23824 23819 23825 23834
subst 23818 23819 22918 23823 23835
= 23796 335
refl 83
law 23838
subst 23837 59 64 14310 23839
subst 23807 23817 22918 23836 23840
subst 23807 22918 14272 23816 23841
refl 23795
law 23843
subst 23806 83 14272 23842 23844
subst 23798 23799 432 23805 23845
spec 21994 59 21995
subst 23794 23795 432 23846 23847
gen 23848
gen 23849
gen 23850
gen 23851
mp 437 23792 23852
intro 23853
* 17 22575
s 23855
= 979 23856
imp 23857 89
all 23858
imp 23859 89
s 59
* 6 23861
= 23862 423
spec 23858 23861 2607
s 64
* 193 23865
* 1 1
* 1 23867
s 23868
= 23866 23869
* 6 5
s 23871
* 17899 23872
= 23873 1
+ 23867 23868
+ 23867 23875
+ 23867 23876
+ 1 23877
+ 1 23878
+ 1 23879
+ 51 23880
+ 51 23881
* 193 193
* 193 23883
s 23884
* 6 6
* 6 23886
s 23887
= 1 23888
= 23888 1
+ 23881 51
+ 421 422
+ 421 23892
+ 421 23893
+ 5 23894
+ 5 23895
+ 5 23896
+ 51 23897
+ 23898 51
= 23899 1
+ 23880 51
+ 51 23901
+ 23897 51
+ 51 23903
= 23904 313
= 23903 1
+ 51 23879
+ 1 23907
spec 6456 23879 6458
+ 23879 51
+ 1 23910
+ 23896 51
+ 5 23912
= 23913 8
= 23912 1
+ 51 23878
+ 1 23916
spec 6456 23878 6458
+ 23878 51
+ 1 23919
+ 23895 51
+ 5 23921
= 23922 8
= 23921 1
+ 51 23877
+ 1 23925
spec 6456 23877 6458
+ 23877 51
+ 1 23928
+ 23894 51
+ 5 23930
= 23931 8
= 23930 1
+ 51 23876
+ 23867 23934
+ 421 313
+ 421 1
+ 51 23937
= 23936 23938
+ 22575 8
+ 22575 1
+ 5 23941
= 23940 23942
all 23943
spec 34 23867 2607
spec 23944 51 23945
spec 23939 23876 23946
+ 23876 51
+ 23867 23948
+ 23893 51
+ 421 23950
= 23951 23937
= 23950 1
+ 51 23875
+ 23867 23954
spec 23939 23875 23946
+ 23875 51
+ 23867 23957
+ 23892 51
+ 421 23959
= 23960 23937
= 23959 1
+ 51 23868
+ 23867 23963
spec 23939 23868 23946
+ 23868 51
+ 23867 23966
+ 422 51
+ 421 23968
= 23969 23937
+ 422 1
+ 1 422
= 23971 23972
spec 15 23868 2607
spec 23973 51 23974
refl 23967
law 23976
subst 23970 23966 23963 23975 23977
+ 23892 1
+ 421 23971
= 23979 23980
+ 22575 5
+ 23982 1
= 23983 23940
all 23984
spec 23 23867 2607
spec 23985 23868 23986
spec 23981 51 23987
subst 23962 23967 23964 23978 23988
subst 23962 23964 23954 23965 23989
refl 23958
law 23991
subst 23961 23957 23954 23990 23992
+ 23893 1
+ 421 23979
= 23994 23995
spec 23985 23875 23986
spec 23996 51 23997
subst 23953 23958 23955 23993 23998
subst 23953 23955 23934 23956 23999
refl 23949
law 24001
subst 23952 23948 23934 24000 24002
+ 23894 1
+ 421 23994
= 24004 24005
spec 23985 23876 23986
spec 24006 51 24007
subst 23933 23949 23935 24003 24008
subst 23933 23935 23925 23947 24009
refl 23929
law 24011
subst 23932 23928 23925 24010 24012
+ 23895 1
+ 5 24004
= 24014 24015
spec 22 23877 6468
spec 24016 51 24017
subst 23924 23929 23926 24013 24018
subst 23924 23926 23916 23927 24019
refl 23920
law 24021
subst 23923 23919 23916 24020 24022
+ 23896 1
+ 5 24014
= 24024 24025
spec 22 23878 6468
spec 24026 51 24027
subst 23915 23920 23917 24023 24028
subst 23915 23917 23907 23918 24029
refl 23911
law 24031
subst 23914 23910 23907 24030 24032
+ 23897 1
+ 5 24024
= 24034 24035
spec 22 23879 6468
spec 24036 51 24037
subst 23906 23911 23908 24033 24038
subst 23906 23908 23881 23909 24039
refl 23902
law 24041
subst 23905 23901 23881 24040 24042
+ 23898 1
+ 51 24034
= 24044 24045
spec 4960 23880 4961
spec 24046 51 24047
subst 23900 23902 23882 24043 24048
s 23881
= 1 23899
+ 23881 0
s 24052
+ 23898 0
s 24054
= 24055 193
add0 23881
law 24057
refl 24053
law 24059
subst 24056 24052 23881 24058 24060
addS 23881 0
law 24062
subst 23900 24053 24050 24061 24063
refl 23891
law 24065
subst 24051 23891 24050 24064 24066
= 23888 193
= 23887 1
+ 1 23867
+ 1 24070
+ 51 24071
* 313 24072
+ 5 421
+ 5 24074
+ 51 24075
* 4956 24076
= 24077 1
+ 1 23876
+ 24072 24079
+ 5 23893
+ 24076 24081
= 24082 1
+ 24071 24079
+ 51 24084
+ 24075 24081
+ 51 24086
= 24087 313
= 24086 1
+ 24070 24079
+ 1 24090
+ 24074 24081
+ 5 24092
= 24093 8
= 24092 1
+ 23867 24079
+ 1 24096
+ 421 24081
+ 5 24098
= 24099 8
+ 421 8
+ 5 23937
= 24101 24102
spec 23944 1 23945
spec 24103 23876 24104
refl 24097
law 24106
subst 24100 24096 23878 24105 24107
+ 24074 1
= 24109 24102
spec 22 23867 6468
spec 24110 24079 24111
subst 24095 24097 23879 24108 24112
refl 24091
law 24114
subst 24094 24090 23879 24113 24115
+ 24075 1
+ 5 24109
= 24117 24118
spec 22 24070 6468
spec 24119 24079 24120
subst 24089 24091 23880 24116 24121
refl 24085
law 24123
subst 24088 24084 23880 24122 24124
+ 24076 1
+ 51 24117
= 24126 24127
spec 4960 24071 4961
spec 24128 24079 24129
subst 24083 24085 23881 24125 24130
* 51 24072
* 1 24072
+ 24132 24133
* 51 24076
* 5 24076
+ 24135 24136
= 24137 1
+ 24072 24133
+ 24076 24136
= 24140 24126
= 24136 1
* 1 24071
+ 52 24143
* 5 24075
+ 6967 24145
= 24146 1
+ 1 24143
+ 5 24145
= 24149 8
= 24145 1
* 1 24070
+ 23867 24152
* 5 24074
+ 421 24154
= 24155 23937
* 5 8
+ 421 59
= 24157 24158
spec 73 1 20858
spec 24159 23867 24160
refl 24153
law 24162
subst 24156 24152 23875 24161 24163
spec 24159 24070 24160
subst 24151 24153 23876 24164 24165
refl 24148
law 24167
subst 24150 24143 23876 24166 24168
+ 1 24145
= 24146 24170
refl 24144
law 24172
subst 24171 52 1 12109 24173
subst 24147 24148 24079 24169 24174
spec 20872 24071 20873
subst 24142 24144 24079 24175 24176
refl 24139
law 24178
subst 24141 24133 24079 24177 24179
+ 1 24136
= 24137 24181
= 24135 1
* 51 24071
+ 22726 24184
* 51 24075
+ 22726 24186
= 24187 1
+ 51 24184
+ 51 24186
= 24190 313
= 24186 1
* 51 24070
+ 55 24193
* 51 24074
+ 244 24195
= 24196 1
+ 1 24193
+ 5 24195
= 24199 8
= 24195 1
* 51 23867
+ 55 24202
* 51 421
+ 244 24204
= 24205 1
+ 1 24202
+ 5 24204
= 24208 8
spec 56 23867 2607
refl 24207
law 24211
subst 24209 24202 23867 24210 24212
+ 1 24204
= 24205 24214
refl 24203
law 24216
subst 24215 55 1 14725 24217
subst 24206 24207 24070 24213 24218
spec 14209 1 14210
spec 14208 23867 24220
subst 24201 24203 24070 24219 24221
refl 24198
law 24223
subst 24200 24193 24070 24222 24224
+ 1 24195
= 24196 24226
refl 24194
law 24228
subst 24227 55 1 14725 24229
subst 24197 24198 24071 24225 24230
spec 14208 24070 24220
subst 24192 24194 24071 24231 24232
refl 24189
law 24234
subst 24191 24184 24071 24233 24235
+ 1 24186
= 24187 24237
refl 24185
law 24239
subst 24238 22726 51 22741 24240
subst 24188 24189 24072 24236 24241
spec 22748 24071 22749
subst 24183 24185 24072 24242 24243
refl 24134
law 24245
subst 24182 24132 24072 24244 24246
subst 24138 24139 24080 24180 24247
spec 5171 1 5172
spec 5170 24072 24249
subst 24078 24134 24080 24248 24250
subst 24078 24080 23881 24131 24251
* 313 23883
* 4956 23886
= 24254 5168
= 23886 1
* 313 313
* 4956 4956
= 24258 1
+ 313 24070
spec 4959 24070 23175
* 1 313
+ 22746 24262
* 51 4956
* 5 4956
+ 24264 24265
= 24266 1
+ 313 24262
+ 4956 24265
= 24269 4957
= 24265 1
+ 52 23867
+ 6967 421
+ 1 421
= 24273 24274
refl 24272
law 24276
subst 24275 52 1 12109 24277
spec 20872 1 20873
subst 24271 24272 24070 24278 24279
refl 24268
law 24281
subst 24270 24262 24070 24280 24282
+ 1 24265
= 24266 24284
= 24264 1
+ 22726 244
= 24287 1
+ 51 55
+ 51 244
= 24290 313
refl 24289
law 24292
subst 24291 55 1 14725 24293
+ 1 244
= 24287 24295
refl 22747
law 24297
subst 24296 22726 51 22741 24298
subst 24288 24289 313 24294 24299
spec 22748 1 22749
subst 24286 22747 313 24300 24301
refl 24263
law 24303
subst 24285 22746 313 24302 24304
subst 24267 24268 24260 24283 24305
spec 5170 313 24249
subst 24259 24263 24260 24306 24307
subst 24259 24260 24072 24261 24308
* 313 193
* 4956 6
= 24311 5168
refl 24310
law 24313
subst 24312 193 313 23194 24314
* 1 6
= 23886 24316
refl 23883
law 24318
subst 24317 193 313 23194 24319
subst 24256 24310 24257 24315 24320
subst 24256 24257 24072 24309 24321
refl 24253
law 24323
subst 24255 23883 24072 24322 24324
* 1 23886
= 23887 24326
refl 23884
law 24328
subst 24327 193 313 23194 24329
subst 24069 24253 24073 24325 24330
subst 24069 24073 23881 24252 24331
refl 23885
law 24333
subst 24068 23884 23881 24332 24334
subst 23890 24050 23891 24067 24335
subst 23890 23891 23882 24049 24336
subst 23889 23885 23882 24337 24334
+ 51 313
+ 51 24070
* 24339 24340
+ 51 4956
+ 51 24074
* 24342 24343
= 24344 1
+ 1 24079
+ 51 24346
+ 24340 24347
+ 5 24081
+ 51 24349
+ 24343 24350
= 24351 1
+ 24070 24347
+ 51 24353
+ 24074 24350
+ 51 24355
= 24356 313
= 24355 1
+ 23867 24347
+ 1 24359
+ 421 24350
+ 5 24361
= 24362 8
= 24361 1
+ 23867 24346
+ 51 24365
+ 421 24349
+ 51 24367
= 24368 313
= 24367 1
spec 24103 24079 24104
subst 24370 24097 23879 24108 24371
refl 24366
law 24373
subst 24369 24365 23879 24372 24374
spec 23939 24346 23946
subst 24364 24366 23907 24375 24376
refl 24360
law 24378
subst 24363 24359 23907 24377 24379
spec 24110 24347 24111
subst 24358 24360 23908 24380 24381
subst 24358 23908 23881 23909 24382
refl 24354
law 24384
subst 24357 24353 23881 24383 24385
+ 24343 1
+ 51 24109
= 24387 24388
spec 4960 24070 4961
spec 24389 24347 24390
subst 24352 24354 23882 24386 24391
* 51 24340
* 313 24340
+ 24393 24394
* 51 24343
* 4956 24343
+ 24396 24397
= 24398 1
+ 24340 24394
+ 24343 24397
= 24401 24387
= 24397 1
+ 1 23875
+ 24340 24404
+ 5 23892
+ 24343 24406
= 24407 1
+ 24070 24404
+ 51 24409
+ 24074 24406
+ 51 24411
= 24412 313
= 24411 1
+ 23867 24404
+ 1 24415
+ 421 24406
+ 5 24417
= 24418 8
spec 24103 23875 24104
refl 24416
law 24421
subst 24419 24415 24079 24420 24422
spec 24110 24404 24111
subst 24414 24416 24346 24423 24424
refl 24410
law 24426
subst 24413 24409 24346 24425 24427
spec 24389 24404 24390
subst 24408 24410 24347 24428 24429
* 1 24340
+ 24393 24431
* 5 24343
+ 24396 24433
= 24434 1
+ 24340 24431
+ 24343 24433
= 24437 24387
= 24433 1
+ 52 24152
+ 6967 24154
= 24441 1
+ 1 24152
+ 5 24154
= 24444 8
refl 24443
law 24446
subst 24445 24152 23875 24161 24447
+ 1 24154
= 24441 24449
refl 24440
law 24451
subst 24450 52 1 12109 24452
subst 24442 24443 24404 24448 24453
spec 20872 24070 20873
subst 24439 24440 24404 24454 24455
refl 24436
law 24457
subst 24438 24431 24404 24456 24458
+ 1 24433
= 24434 24460
= 24396 1
+ 22726 24193
+ 22726 24195
= 24464 1
+ 51 24193
+ 51 24195
= 24467 313
refl 24466
law 24469
subst 24468 24193 24070 24222 24470
= 24464 24226
refl 24463
law 24473
subst 24472 22726 51 22741 24474
subst 24465 24466 24340 24471 24475
spec 22748 24070 22749
subst 24462 24463 24340 24476 24477
refl 24432
law 24479
subst 24461 24393 24340 24478 24480
subst 24435 24436 24405 24459 24481
spec 5170 24340 24249
subst 24403 24432 24405 24482 24483
subst 24403 24405 24347 24430 24484
refl 24400
law 24486
subst 24402 24394 24347 24485 24487
+ 1 24397
= 24398 24489
refl 24395
law 24491
subst 24490 24393 24340 24478 24492
subst 24399 24400 24348 24488 24493
* 24342 1
+ 55 5168
= 24495 24496
spec 5171 313 5172
spec 24497 24340 24498
subst 24345 24395 24348 24494 24499
subst 24345 24348 23882 24392 24500
* 193 1
s 24502
* 24339 24503
* 24342 23872
= 24505 24495
= 23872 1
+ 24070 51
+ 24074 51
= 24509 1
+ 51 23867
+ 1 24511
spec 6456 23867 6458
+ 23867 51
+ 1 24514
+ 421 51
+ 5 24516
= 24517 8
= 23937 24274
spec 15 23867 2607
spec 24519 51 24520
refl 24515
law 24522
subst 24518 24514 24511 24521 24523
spec 24110 51 24111
subst 24510 24515 24512 24524 24525
subst 24510 24512 24340 24513 24526
s 24070
= 1 24509
+ 24070 0
s 24530
+ 24074 0
s 24532
= 24533 193
add0 24070
law 24535
refl 24531
law 24537
subst 24534 24530 24070 24536 24538
addS 24070 0
law 24540
subst 24510 24531 24528 24539 24541
refl 24508
law 24543
subst 24529 24508 24528 24542 24544
= 23872 193
= 23871 1
* 313 1
* 4956 5
= 24549 1
+ 55 23867
+ 244 421
= 24552 24274
refl 24551
law 24554
subst 24553 55 1 14725 24555
spec 5170 1 24249
subst 24550 24551 24070 24556 24557
= 23871 64
refl 24502
law 24560
subst 24559 193 313 23194 24561
subst 24547 24548 24070 24558 24562
refl 24503
law 24564
subst 24546 24502 24070 24563 24565
subst 24507 24528 24508 24545 24566
subst 24507 24508 24340 24527 24567
refl 24504
law 24569
subst 24506 24503 24340 24568 24570
* 1 23872
= 23873 24572
s 193
= 17899 1
+ 313 51
+ 4956 51
= 24577 1
+ 51 10095
+ 51 23153
= 24580 313
refl 24579
law 24582
subst 24581 10095 313 23180 24583
spec 4959 51 23175
subst 24578 24579 24339 24584 24585
s 313
= 1 24577
+ 313 0
s 24589
+ 4956 0
s 24591
= 24592 193
add0 313
law 24594
refl 24590
law 24596
subst 24593 24589 313 24595 24597
addS 313 0
law 24599
subst 24578 24590 24587 24598 24600
refl 24576
law 24602
subst 24588 24576 24587 24601 24603
= 17899 193
refl 24574
law 24606
subst 24605 193 313 23194 24607
subst 24575 24587 24576 24604 24608
subst 24575 24576 24339 24586 24609
* 24574 24503
refl 24611
law 24612
subst 24573 24574 24339 24610 24613
subst 23874 24504 24341 24571 24614
subst 23874 24341 23882 24501 24615
subst 23874 23882 23885 24338 24616
subst 23870 193 5 6174 24617
mp 23863 23864 24618
intro 24619
mp 23860 2607 24620
intro 24621
gen 24622
mp 196 6152 24623
intro 24624
dne 24625
intro 24626
gen 24627
mp 429 23854 24628
intro 24629
mp 192 10571 6088
intro 24631
gen 24632
mp 420 24630 24633
intro 24634
imp 407 89
all 24636
= 19526 17
imp 24638 89
all 24639
imp 24640 89
imp 24641 89
imp 691 24642
imp 24643 89
imp 24644 89
all 24645
imp 24646 89
* 193 5
spec 397 24648 2607
spec 24647 17 24649
imp 699 89
all 24651
imp 24652 89
spec 24651 1 2607
imp 19533 699
* 459 1
+ 24656 5
= 24657 590
imp 24658 89
all 24659
imp 24660 89
imp 24661 89
imp 17406 24662
imp 24663 89
imp 24664 17415
all 24665
= 400 597
imp 24667 89
all 24668
imp 24669 89
imp 24670 89
imp 268 24671
imp 24672 89
= 597 270
imp 24674 89
all 24675
imp 24676 89
imp 24677 89
imp 268 24678
imp 24679 89
imp 24673 24680
all 24681
all 24682
spec 411 112 2607
spec 24683 17 24684
spec 24666 5 24685
spec 24655 1 24686
mp 407 24687 2607
mp 277 24654 24688
intro 24689
mp 24653 2607 24690
intro 24691
gen 24692
mp 24637 24650 24693
intro 24694
dne 24695
gen 24696
gen 24697
gen 24698
mp 418 24635 24699
intro 24700
mp 406 2607 19672
intro 24702
dne 24703
mp 268 2607 24704
mp 404 2607 2607
intro 24706
intro 24707
mp 406 2607 24708
intro 24709
dne 24710
spec 542 1 2607
= 1 19685
subst 24713 400 127 2607 19693
subst 5812 400 270 19694 24714
mp 271 24712 24715
intro 24716
mp 544 2607 24717
intro 24718
gen 24719
mp 403 24711 24720
intro 24721
dne 24722
mp 274 24705 24723
intro 24724
intro 24725
gen 24726
gen 24727
gen 24728
gen 24729
mp 412 24701 24730
intro 24731
= 386 168
imp 24733 89
all 24734
imp 24735 89
imp 24736 89
imp 384 24737
imp 24738 89
imp 24739 89
all 24740
imp 24741 89
imp 396 24742
all 24743
= 6179 0
imp 24745 89
all 24746
imp 24747 89
imp 24748 89
imp 6178 24749
imp 24750 89
imp 24751 89
all 24752
imp 24753 89
ind 396
+ 58 0
= 24756 0
imp 24757 89
all 24758
imp 24759 89
imp 24760 89
imp 317 24761
imp 24762 89
spec 24752 0 2607
mp 317 2607 23123
* 193 0
+ 24766 0
= 24767 0
spec 24758 0 2607
* 6 0
+ 24770 0
= 24771 1
mul0 193
law 24773
add0 24766
law 24775
subst 24772 24766 0 24774 24776
mp 24768 24769 24777
intro 24778
mp 24760 24765 24779
intro 24780
mp 24763 24764 24781
intro 24782
mp 24754 24755 24783
+ 646 5
= 24785 380
imp 24786 89
all 24787
imp 24788 89
imp 24789 89
imp 6194 24790
imp 24791 89
imp 24792 89
all 24793
imp 24794 89
mp 390 2607 2607
intro 24796
intro 24797
mp 392 2607 24798
intro 24799
dne 24800
+ 12215 5
= 24802 636
imp 24803 89
all 24804
imp 24805 89
imp 24806 89
imp 6209 24807
imp 24808 89
imp 24809 89
all 24810
imp 24811 89
= 6 380
imp 24813 89
= 11097 636
imp 24815 89
all 24816
imp 24817 89
+ 646 168
= 24819 380
imp 24820 89
all 24821
imp 24822 89
imp 24823 89
imp 24818 24824
imp 24825 89
spec 24810 6 2607
imp 23152 89
imp 24828 11167
imp 4142 24829
spec 210 6 2607
spec 24830 380 24831
mp 18883 24832 2607
mp 24814 24833 2607
mp 24818 2607 24834
+ 385 6
= 24836 168
spec 24821 1 2607
+ 643 168
= 24839 1
s 386
s 19715
= 24842 193
refl 24841
law 24844
subst 24843 386 17 2607 24845
addS 385 5
law 24847
subst 24840 24841 168 24846 24848
mp 24837 24838 24849
intro 24850
mp 24823 24835 24851
intro 24852
mp 24826 24827 24853
intro 24854
mp 24812 2607 24855
intro 24856
+ 646 0
= 24858 380
imp 24859 89
all 24860
imp 24861 89
imp 24862 89
imp 5759 24863
imp 24864 89
spec 24810 0 2607
spec 317 112 2607
mp 5759 2607 24867
* 380 193
+ 24869 0
= 24870 168
spec 24860 193 2607
+ 20108 0
= 24873 1
+ 385 380
= 19954 1
+ 64 1
+ 64 168
= 24877 24878
= 1 636
= 1 168
refl 6
law 24882
subst 24881 6 380 2607 24883
refl 380
law 24885
subst 24880 380 6 24884 24886
+ 58 6
refl 24888
law 24889
subst 24879 6 380 24887 24890
subst 24876 24836 168 24849 24891
mulS 380 1
law 24893
add0 24869
law 24895
subst 24874 24869 24875 24894 24896
subst 24874 24875 168 24892 24897
mp 24871 24872 24898
intro 24899
mp 24862 24868 24900
intro 24901
mp 24865 24866 24902
intro 24903
mp 24812 2607 24904
intro 24905
mp 24814 24857 24906
intro 24907
dne 24908
mp 24812 2607 24909
intro 24910
gen 24911
mp 389 24801 24912
intro 24913
dne 24914
intro 24915
mp 392 2607 19846
intro 24917
dne 24918
mp 384 24916 24919
mp 24795 2607 24920
intro 24921
gen 24922
mp 395 2607 24923
intro 24924
dne 24925
intro 24926
gen 24927
mp 24744 24784 24928
gen 24929
mp 398 24732 24930
intro 24931
imp 11172 365
imp 326 24933
all 24934
imp 24935 369
imp 24936 89
imp 24937 89
imp 326 24938
imp 24939 89
imp 24940 89
all 24941
imp 24942 89
imp 377 24943
all 24944
imp 10505 365
imp 326 24946
all 24947
imp 24948 200
imp 24949 89
imp 24950 89
imp 326 24951
imp 24952 89
imp 24953 89
all 24954
imp 24955 89
ind 377
= 59 168
imp 24958 89
all 24959
imp 24960 89
imp 10505 24961
imp 326 24962
all 24963
imp 102 89
imp 24964 24965
imp 24966 89
imp 24967 89
imp 317 24968
imp 24969 89
spec 24954 193 2607
= 313 0
imp 24972 89
all 24973
imp 24974 89
spec 181 0 2607
spec 5768 1 5769
spec 5767 0 24977
mp 326 24978 2607
mp 10505 24979 2607
mp 24975 24976 24980
intro 24981
dne 24982
intro 24983
intro 24984
gen 24985
mp 24964 2607 24986
mp 102 24987 19508
intro 24988
mp 24967 24765 24989
intro 24990
mp 24970 24971 24991
intro 24992
mp 24956 24957 24993
= 8 636
imp 24995 89
all 24996
imp 24997 89
imp 24998 365
imp 326 24999
all 25000
imp 710 89
imp 25001 25002
imp 25003 89
imp 25004 89
imp 326 25005
imp 25006 89
imp 25007 89
all 25008
imp 25009 89
* 5 168
= 313 25011
imp 25012 89
all 25013
imp 25014 89
= 59 6275
imp 25016 89
all 25017
imp 25018 89
imp 11172 25019
imp 326 25020
all 25021
= 113 25011
imp 25023 89
all 25024
imp 25025 89
imp 25026 89
imp 25022 25027
imp 25028 89
imp 25029 89
imp 25015 25030
imp 25031 89
spec 25008 24316 2607
spec 333 1 2607
spec 332 6 25034
mp 326 25035 2607
spec 317 5 2607
mp 6108 25036 25037
mp 25015 2607 25038
imp 24881 89
= 70 112
imp 25041 89
all 25042
imp 25043 89
= 70 148
imp 25045 89
all 25046
imp 25047 89
imp 25044 25048
spec 346 1 2607
spec 345 5 25050
spec 25049 168 25051
imp 445 494
imp 326 25053
spec 25054 1 2607
mp 326 25055 2607
spec 348 17 22458
spec 209 168 22456
mp 11172 25058 2607
mp 25040 25059 2607
mp 384 25057 25060
mp 361 25056 25061
mp 365 25052 25062
mp 25019 2607 25063
intro 25064
= 64 25011
spec 25017 5 2607
= 5483 6275
subst 6083 1 168 2607 6085
= 385 9901
spec 66 168 2607
spec 25070 5 25071
subst 25068 168 1 25069 25072
mp 25066 25067 25073
intro 25074
mp 25019 2607 25075
intro 25076
mp 25040 25065 25077
intro 25078
dne 25079
intro 25080
intro 25081
gen 25082
mp 25022 2607 25083
= 8 25011
imp 25085 89
all 25086
imp 25087 89
spec 18681 1 18682
spec 20328 24316 25089
mp 121 25090 2607
spec 356 1 2607
spec 355 6 25092
mp 6108 25093 25037
mp 25088 25091 25094
mp 25026 25084 25095
intro 25096
mp 25029 25039 25097
intro 25098
mp 25032 25033 25099
intro 25100
intro 25101
mp 121 2607 2607
intro 25103
intro 25104
mp 370 2607 25105
intro 25106
dne 25107
mp 121 25102 25108
intro 25109
mp 368 2607 2607
intro 25111
intro 25112
mp 370 2607 25113
intro 25114
dne 25115
mp 368 25110 25116
intro 25117
mp 371 2607 2607
intro 25119
intro 25120
mp 373 2607 25121
intro 25122
dne 25123
mp 371 25118 25124
intro 25125
mp 373 2607 18848
intro 25127
dne 25128
mp 326 25126 25129
intro 25130
mp 374 25131 2607
mp 25010 2607 25132
intro 25133
gen 25134
mp 376 2607 25135
intro 25136
dne 25137
intro 25138
gen 25139
mp 24945 24994 25140
gen 25141
mp 379 24932 25142
intro 25143
+ 6335 1
= 25145 69
imp 25146 89
all 25147
imp 25148 89
= 25 6335
imp 25150 89
all 25151
imp 25152 89
= 113 6337
imp 25154 89
all 25155
imp 25156 89
+ 6337 1
= 25158 5
imp 25159 89
all 25160
imp 25161 89
imp 25162 121
imp 25157 25163
spec 20329 6967 20330
spec 25164 59 25165
= 5 6967
spec 2606 6967 2608
= 1 6335
refl 6967
law 25170
subst 25169 6967 5 6972 25171
mp 25167 25168 25172
mp 25153 25166 25173
= 25158 148
imp 25175 89
all 25176
imp 25177 89
imp 326 25178
imp 4822 25179
= 147 2240
imp 25181 89
all 25182
imp 25183 89
imp 108 25184
imp 4826 25185
all 25186
= 4837 148
imp 25188 89
all 25189
imp 25190 89
imp 108 25191
imp 5811 25192
all 25193
all 25194
spec 157 5 2607
spec 25195 5 25196
spec 25187 51 25197
spec 25180 1 25198
mp 11822 25199 18877
mp 326 25200 2607
mp 25149 25174 25201
intro 25202
gen 25203
gen 25204
mp 357 25144 25205
intro 25206
+ 3283 1
= 25208 23153
imp 25209 89
all 25210
imp 25211 89
= 3224 18
imp 25213 89
all 25214
imp 25215 89
imp 25216 3033
all 25217
spec 166 5 2607
spec 25218 1 25219
spec 164 51 25220
= 169 23153
imp 25222 89
all 25223
imp 25224 89
= 25208 168
imp 25226 89
all 25227
imp 25228 89
+ 3288 1
= 25230 380
imp 25231 89
all 25232
imp 25233 89
= 25230 5
imp 25235 89
all 25236
imp 25237 89
imp 4142 25238
imp 25234 25239
+ 4966 1
= 25241 17
imp 25242 89
all 25243
imp 25244 89
= 25241 5
imp 25246 89
all 25247
imp 25248 89
imp 108 25249
imp 25245 25250
all 25251
spec 125 23153 2607
spec 25252 6 25253
spec 25240 10095 25254
= 23153 6
imp 23156 25238
spec 110 23153 2607
spec 25257 6 25258
subst 24881 6 4956 23168 24883
subst 23156 4956 6 25260 23154
mp 25256 25259 25261
mp 25229 25255 25262
= 7 23153
imp 25264 89
all 25265
imp 25266 89
imp 186 4142
imp 5820 25268
spec 15773 193 15774
spec 25269 10095 25270
mp 173 25271 2607
= 193 10095
imp 23178 186
spec 110 193 2607
spec 25274 10095 25275
subst 23181 10095 313 23180 23192
subst 23178 313 10095 25277 23194
mp 25273 25276 25278
mp 25267 25272 25279
mp 25225 25263 25280
mp 25212 25221 25281
intro 25282
gen 25283
gen 25284
mp 350 25207 25285
intro 25286
= 4573 430
imp 25288 89
all 25289
imp 25290 89
* 112 64
= 25292 69
spec 25289 64 2607
* 127 7315
= 25295 1
* 335 5
* 2240 17
= 25298 5483
refl 25297
law 25300
subst 25299 335 17 2607 25301
= 1 25298
spec 14050 1 14051
spec 7355 5 25304
subst 25303 25297 25292 25305 25301
subst 25296 25297 69 25302 25306
mp 25293 25294 25307
intro 25308
mp 25291 2607 25309
intro 25310
gen 25311
mp 338 2607 25312
intro 25313
dne 25314
intro 25315
gen 25316
gen 25317
gen 25318
mp 347 25287 25319
intro 25320
+ 22726 1
= 25322 69
imp 25323 89
all 25324
imp 25325 89
= 313 22726
imp 25327 89
all 25328
imp 25329 89
= 25322 5
imp 25331 89
all 25332
imp 25333 89
imp 25334 326
imp 25330 25335
spec 5768 22726 5769
spec 25336 59 25337
= 51 22726
= 51 1
imp 25340 326
spec 110 51 2607
spec 25341 22726 25342
= 1 22726
refl 22726
law 25345
subst 25344 22726 51 22741 25346
mp 25339 25343 25347
mp 25330 25338 25348
= 25322 148
imp 25350 89
all 25351
imp 25352 89
imp 326 25353
imp 571 25354
= 20373 2240
imp 25356 89
all 25357
imp 25358 89
imp 108 25359
imp 441 25360
all 25361
spec 20388 5 20389
spec 25362 51 25363
spec 25355 1 25364
mp 322 25365 2607
mp 326 25366 2607
mp 25326 25349 25367
intro 25368
intro 25369
gen 25370
gen 25371
mp 334 25321 25372
intro 25373
gen 6114
mp 318 25374 25375
intro 25376
= 51 251
imp 25378 89
all 25379
imp 25380 89
imp 25381 89
imp 249 25382
imp 25383 89
= 51 270
imp 25385 89
all 25386
imp 25387 89
imp 25388 89
imp 268 25389
imp 25390 89
= 51 289
imp 25392 89
all 25393
imp 25394 89
imp 25395 89
imp 287 25396
imp 25397 89
imp 25391 25398
imp 262 25399
all 25400
all 25401
imp 25384 89
imp 25402 25403
imp 25404 89
imp 25405 89
imp 25384 25406
imp 25407 89
imp 25408 89
all 25409
imp 25410 89
spec 310 51 2607
s 22726
= 243 25413
imp 25414 89
all 25415
imp 25416 89
* 1 25413
+ 25418 51
= 51 25419
imp 25420 89
all 25421
imp 25422 89
imp 25423 89
imp 25417 25424
imp 25425 89
* 168 51
s 25427
= 7 25428
imp 25429 89
all 25430
imp 25431 89
* 1 25428
+ 25433 5
= 51 25434
imp 25435 89
all 25436
imp 25437 89
imp 25438 89
imp 25432 25439
imp 25440 89
* 281 51
s 25442
= 280 25443
imp 25444 89
all 25445
imp 25446 89
* 1 25443
+ 25448 278
= 51 25449
imp 25450 89
all 25451
imp 25452 89
imp 25453 89
imp 25447 25454
imp 25455 89
imp 25441 25456
imp 262 25457
all 25458
all 25459
imp 25426 89
imp 25460 25461
imp 25462 89
imp 25463 89
imp 25426 25464
imp 25465 89
spec 25409 51 2607
+ 242 0
= 25468 25413
spec 25415 0 2607
= 25468 1
= 1 25413
= 25413 1
= 25413 193
refl 25413
law 25475
subst 25474 22726 51 22741 25476
subst 25473 242 5143 5193 25477
subst 25472 25413 5143 25478 25476
+ 5143 0
add0 5143
law 25481
= 25468 10350
refl 25468
law 25484
subst 25483 242 5143 5193 25485
subst 25471 25480 5143 25482 25486
subst 25471 5143 25413 25479 25487
mp 25469 25470 25488
intro 25489
mp 25417 2607 25490
* 0 25413
+ 25492 51
= 51 25493
spec 25421 0 2607
= 1 25493
= 25493 1
+ 0 51
spec 3 51 2607
= 25493 10095
= 25492 1
* 0 5143
spec 49 5143 2607
= 25492 48
refl 25492
law 25505
subst 25504 25413 5143 25478 25506
subst 25501 25502 0 25503 25507
refl 25493
law 25509
subst 25500 25492 0 25508 25510
subst 25497 25498 51 25499 25511
subst 25496 25493 51 25512 25510
mp 25494 25495 25513
intro 25514
mp 25423 25491 25515
intro 25516
mp 25426 2607 25517
mp 25460 2607 18926
mp 25426 25519 25517
intro 25520
mp 25463 25518 25521
intro 25522
mp 25466 25467 25523
intro 25524
mp 25411 25412 25525
intro 25526
mp 312 25377 25527
intro 25528
mp 186 2607 20183
intro 25530
dne 25531
intro 25532
gen 25533
gen 25534
mp 241 25529 25535
intro 25536
imp 6083 89
spec 209 5 22456
mp 204 25539 10322
subst 6083 1 5 2607 6085
mp 104 2609 25541
mp 108 2607 25542
intro 25543
mp 25538 25540 25544
intro 25545
gen 25546
gen 25547
mp 237 25537 25548
intro 25549
imp 117 89
= 221 220
* 112 193
= 220 25553
imp 25554 11212
imp 1311 25555
= 25553 221
imp 25557 2246
imp 3033 25558
all 25559
spec 226 5 2607
spec 25560 17 25561
spec 25556 1 25562
imp 25002 445
spec 206 17 2607
spec 25564 5 25565
mp 25551 25566 2607
mp 457 25563 25567
* 112 6
= 1 25569
refl 220
law 25571
subst 25570 220 221 2607 25572
mp 25552 25568 25573
subst 2207 5 17 25574 6076
mp 37 2607 25575
intro 25576
= 25553 220
imp 25578 11210
imp 132 25579
* 127 193
= 25581 221
imp 25582 5561
imp 3037 25583
all 25584
spec 226 17 2607
spec 25585 5 25586
spec 25580 1 25587
mp 117 25588 2607
mp 222 25589 2607
mp 37 2607 25590
intro 25591
mp 25551 25577 25592
intro 25593
dne 25594
intro 25595
gen 25596
gen 25597
gen 25598
mp 230 25550 25599
intro 25600
= 24316 0
= 127 128
= 1 2523
refl 2907
law 25605
subst 25604 2907 112 2909 25606
subst 25603 0 1 6086 25607
subst 15812 113 17 2607 25608
intro 25609
= 24877 0
= 14300 0
imp 25612 191
spec 218 64 2607
spec 25613 1 25614
+ 7315 5
= 25616 1
= 1 25011
mulS 1 5
law 25619
refl 24316
law 25621
subst 25618 24316 24877 25620 25622
subst 25617 24316 0 2607 25623
mp 25611 25615 25624
mp 191 25610 25625
intro 25626
+ 25569 24316
+ 25569 0
= 25628 25629
+ 1 25011
= 25631 10350
= 25011 0
imp 25632 25633
+ 1 6275
= 25635 13
= 6275 5
imp 25636 25637
all 25638
spec 46 24316 2607
spec 25639 0 25640
spec 25634 25569 25641
* 127 168
+ 25643 25011
= 25644 1
* 113 6
* 3027 168
= 25647 1
* 17 6
* 112 168
= 25650 1
+ 25643 0
= 1 25652
add0 25569
law 25654
refl 25629
law 25656
subst 25653 25629 25569 25655 25657
= 1 25643
refl 25569
law 25660
subst 25659 25569 25649 2607 25661
subst 25651 25569 25629 25658 25662
= 25647 2089
refl 25646
law 25665
subst 25664 113 17 2607 25666
subst 25648 25649 25629 25663 25667
+ 6327 112
+ 64 25669
+ 1 25670
= 1 25647
* 3284 4956
* 6394 3258
= 25674 1
+ 1 64
+ 25676 25669
+ 23405 1
+ 5 14300
= 25678 25679
spec 22 64 6468
spec 25680 25669 25681
* 1 4956
* 112 4956
+ 25683 25684
* 5 3258
* 127 3258
+ 25686 25687
= 25688 1
+ 25676 25684
+ 23405 25687
= 25691 25678
= 25687 1
+ 112 6327
spec 6359 6327 6360
+ 6337 148
* 127 51
+ 25697 146
= 25698 1
+ 112 148
+ 127 146
= 25701 128
refl 25700
law 25703
subst 25702 148 6327 10097 25704
= 25698 10244
spec 53 112 2607
refl 25696
law 25708
subst 25706 6337 112 25707 25709
subst 25699 25700 25694 25705 25710
* 127 313
+ 25697 4573
= 25712 25713
spec 23480 51 23481
spec 25714 5 25715
subst 25693 25696 25694 25711 25716
subst 25693 25694 25669 25695 25717
refl 25690
law 25719
subst 25692 25684 25669 25718 25720
+ 1 25687
= 25688 25722
= 25686 1
+ 52 64
+ 6967 7315
+ 1 7315
= 25726 25727
refl 25725
law 25729
subst 25728 52 1 12109 25730
spec 20872 5 20873
subst 25724 25725 25676 25731 25732
refl 25685
law 25734
subst 25723 25683 25676 25733 25735
subst 25689 25690 25677 25721 25736
spec 6426 4956 6428
subst 25675 25685 25677 25737 25738
subst 25675 25677 25671 25682 25739
* 3284 6
* 6394 168
= 25742 6424
refl 25741
law 25744
subst 25743 6 4956 23168 25745
subst 25664 113 3284 6492 25666
subst 25648 25741 25673 25746 25747
subst 25648 25673 25671 25740 25748
subst 25672 25646 25671 25749 25666
+ 25669 25676
+ 6941 127
+ 25752 23405
= 25753 1
+ 64 112
+ 1 25755
+ 6327 25756
+ 7315 127
+ 5 25758
+ 6941 25759
= 25760 1
+ 6327 25755
+ 1 25762
+ 6941 25758
+ 5 25764
= 25765 8
+ 6941 14300
+ 7315 6944
= 25767 25768
spec 23585 64 23586
spec 25769 112 25770
refl 25763
law 25772
subst 25766 25762 25670 25771 25773
spec 23585 1 23586
spec 22608 25755 25775
subst 25761 25763 25671 25774 25776
+ 112 25676
+ 6327 25778
+ 127 23405
+ 6941 25780
= 25781 6944
= 25780 1
+ 112 64
+ 1 25784
+ 127 7315
+ 5 25786
= 25787 8
spec 6359 64 6360
refl 25785
law 25790
subst 25788 25784 25755 25789 25791
spec 3204 64 21181
subst 25783 25785 25756 25792 25793
refl 25779
law 25795
subst 25782 25778 25756 25794 25796
+ 25752 1
+ 6941 128
= 25798 25799
+ 13561 5
+ 25801 1
= 25802 23581
all 25803
spec 23 6327 2607
spec 25804 112 25805
spec 25800 25676 25806
subst 25754 25779 25757 25797 25807
subst 25754 25757 25671 25777 25808
+ 25669 24316
+ 25752 25011
= 25811 25798
= 25011 1
= 25011 59
subst 25814 6 4956 23168 25622
subst 25813 25683 25676 25733 25815
refl 25810
law 25817
subst 25812 24316 25676 25816 25818
= 25644 25631
= 25643 1
= 25643 4573
subst 25822 6 4956 23168 25661
subst 25821 25684 25669 25718 25823
refl 25628
law 25825
subst 25820 25569 25669 25824 25826
subst 25645 25810 25751 25819 25827
subst 25645 25751 25671 25809 25828
subst 25645 25671 25646 25750 25829
subst 25645 25646 25629 25668 25830
mp 25630 25642 25831
mp 25602 25627 25832
mp 11210 2607 25833
intro 25834
gen 25835
mp 116 2607 25836
intro 25837
dne 25838
intro 25839
intro 25840
gen 25841
gen 25842
gen 25843
mp 227 25601 25844
intro 25845
+ 5 193
= 25847 0
= 193 0
imp 25848 25849
imp 217 25850
all 25851
= 10350 0
imp 25853 1434
ind 217
mp 25854 25855 10369
= 9 0
nz 8
law 25858
s 18
= 25860 1
+ 17 6
= 1 25862
addS 5 1
law 25864
refl 25847
law 25866
subst 25863 25847 9 25865 25867
subst 25861 25847 0 2607 25868
mp 25857 25859 25869
intro 25870
dne 25871
intro 25872
intro 25873
gen 25874
mp 25852 25856 25875
gen 25876
mp 219 25846 25877
intro 25878
spec 17880 1 17881
mp 108 25880 2607
mp 187 25881 2607
mp 186 15776 25882
mp 204 25883 2607
mp 11817 15768 25884
intro 25885
dne 25886
intro 25887
intro 25888
gen 25889
gen 25890
mp 215 25879 25891
intro 25892
spec 1303 1 2607
= 11223 1
= 1 133
refl 135
law 25897
subst 25896 135 17 2607 25898
subst 2188 17 135 25899 6125
= 11223 128
+ 112 193
+ 127 6
= 1 25903
= 25903 1
+ 127 4956
= 25906 1
+ 51 3027
= 25908 313
refl 3200
law 25910
subst 25909 113 3284 6492 25911
+ 127 313
+ 51 128
= 25913 25914
spec 21173 51 21174
spec 25915 1 25916
subst 25907 3200 6392 25912 25917
= 25903 128
refl 25902
law 25920
subst 25919 193 313 23194 25921
subst 25905 3199 6392 25918 25922
subst 25904 25902 6392 25923 25921
+ 3260 1
+ 4951 5
= 25926 1
+ 4951 1
= 25928 25914
spec 4960 112 4961
spec 25929 1 25930
subst 25927 3200 6392 25912 25931
= 11223 13
refl 740
law 25934
subst 25933 380 3260 6374 25935
subst 25895 25925 6392 25932 25936
subst 25895 6392 25902 25924 25937
subst 25901 193 5 6174 25938
subst 25895 135 17 25900 25939
mp 1264 25894 25940
intro 25941
mp 1305 2607 25942
intro 25943
gen 25944
mp 196 10572 25945
intro 25946
dne 25947
mp 1267 2607 25948
intro 25949
= 112 113
= 1 2907
refl 3291
law 25953
subst 25952 3291 17 3296 25954
subst 25951 0 1 6086 25955
subst 5538 25 5 2607 25956
mp 37 2607 25957
intro 25958
dne 25959
mp 1267 2607 25960
intro 25961
mp 192 25950 25962
intro 25963
dne 25964
mp 1267 2607 25965
intro 25966
gen 25967
mp 107 2607 25968
intro 25969
dne 25970
intro 25971
intro 25972
gen 25973
gen 25974
mp 211 25893 25975
intro 25976
imp 238 11106
all 25978
imp 206 25979
all 25980
imp 97 89
imp 25982 10505
all 25983
ind 206
mp 97 2607 6021
intro 25986
dne 25987
intro 25988
gen 25989
mp 25984 25985 25990
spec 175 1 2607
spec 174 17 25992
spec 25564 1 2607
imp 710 5791
spec 175 17 2607
spec 25995 1 25996
mp 121 25997 2607
subst 5763 193 5 6174 25998
mp 1267 2607 25999
intro 26000
mp 369 25994 26001
mp 361 25993 26002
subst 24998 193 5 6174 26003
mp 10393 2607 26004
intro 26005
gen 26006
mp 196 10572 26007
intro 26008
dne 26009
mp 11106 2607 26010
intro 26011
spec 97 6 2607
subst 11172 0 1 6086 26013
mp 11106 2607 26014
intro 26015
mp 192 26012 26016
intro 26017
dne 26018
intro 26019
gen 26020
intro 26021
gen 26022
mp 25981 25991 26023
mp 207 25977 26024
intro 26025
imp 25849 89
= 6 193
imp 26028 89
all 26029
imp 26030 89
imp 26027 26031
imp 198 26032
all 26033
imp 1434 89
= 0 193
imp 26036 89
all 26037
imp 26038 89
imp 26035 26039
ind 198
mp 1434 2607 5454
intro 26042
dne 26043
intro 26044
mp 26040 26041 26045
= 193 193
spec 26029 1 2607
refl 193
law 26049
mp 26047 26048 26050
intro 26051
intro 26052
intro 26053
gen 26054
mp 26034 26046 26055
mp 199 26026 26056
intro 26057
spec 110 1 2607
spec 109 5 26059
subst 2207 5 1 2607 6076
mp 6083 26060 26061
mp 204 15777 26062
mp 11817 15768 26063
intro 26064
intro 26065
gen 26066
gen 26067
mp 190 26058 26068
intro 26069
nz 1
law 26071
= 25847 10358
+ 1 6
= 26074 10350
= 6 0
imp 26075 26076
+ 1 168
= 26078 13
= 168 5
imp 26079 26080
all 26081
spec 46 193 2607
spec 26082 0 26083
spec 26077 5 26084
= 25862 1
= 1 3291
refl 10358
law 26088
subst 26087 10358 5 12102 26089
subst 23137 5 10358 26090 2607
+ 17 4956
= 26092 1
+ 17 313
= 26094 23146
spec 21018 51 21019
spec 26095 1 26096
subst 26093 4958 23134 23144 26097
= 25862 25
subst 26099 193 313 23194 25867
subst 26086 6455 23134 26098 26100
subst 26086 23134 7 23173 26101
subst 26086 7 10358 26091 26102
mp 26073 26085 26103
mp 25849 26072 26104
mp 89 2607 26105
intro 26106
gen 26107
mp 179 2607 26108
intro 26109
dne 26110
intro 26111
gen 26112
mp 182 26070 26113
intro 26114
spec 5818 1 2607
+ 380 5
= 26117 193
= 1 135
refl 25
law 26120
subst 26119 25 5 2607 26121
subst 2207 5 25 26122 6076
= 26117 1
+ 51 42
s 25
s 135
= 1 26127
= 26127 1
+ 42 51
+ 5 112
+ 26131 51
= 26132 1
+ 1 3258
spec 6456 17 6458
+ 1 3283
+ 5 3288
= 26137 8
refl 26136
law 26139
subst 26138 3283 3258 3287 26140
+ 26131 1
= 26142 21016
spec 22 17 6468
spec 26143 51 26144
subst 26133 26136 26134 26141 26145
subst 26133 26134 26125 26135 26146
s 42
= 1 26132
+ 42 0
s 26150
+ 26131 0
s 26152
= 26153 193
add0 42
law 26155
refl 26151
law 26157
subst 26154 26150 42 26156 26158
addS 42 0
law 26160
subst 26133 26151 26148 26159 26161
refl 26130
law 26163
subst 26149 26130 26148 26162 26164
= 26127 193
spec 3285 1 3286
refl 26126
law 26168
subst 26166 25 42 26167 26169
subst 26129 26148 26130 26165 26170
subst 26129 26130 26125 26147 26171
subst 26128 26126 26125 26172 26169
+ 3260 5
= 26174 1
+ 51 135
= 26176 313
refl 23146
law 26178
subst 26177 25 42 26167 26179
= 25925 3200
spec 4960 17 4961
spec 26181 1 26182
subst 26175 23146 26125 26180 26183
= 26117 13
refl 169
law 26186
subst 26185 168 3258 3306 26187
subst 26124 23145 26125 26184 26188
subst 26124 26125 26126 26173 26189
subst 26118 25 5 26123 26190
mp 170 26116 26191
intro 26192
mp 5820 2607 26193
intro 26194
gen 26195
mp 107 2607 26196
intro 26197
dne 26198
intro 26199
gen 26200
gen 26201
mp 176 26115 26202
intro 26203
spec 130 1 2607
+ 113 5
= 26206 18
= 3224 113
= 3027 112
imp 26208 26209
= 2333 8
= 2332 5
imp 26211 26212
all 26213
spec 40 113 2607
spec 26214 17 26215
spec 26210 5 26216
+ 3027 17
= 26218 1
+ 1 26131
+ 133 5
= 1 26221
= 26221 1
+ 17 127
+ 26224 5
= 26225 1
+ 5 3284
spec 32 112 21034
+ 17 3027
= 26229 25
refl 21016
law 26231
subst 26230 113 3284 6492 26232
+ 26224 1
+ 17 128
= 26234 26235
spec 6949 112 6950
spec 26236 1 26237
subst 26226 21016 26227 26233 26238
subst 26226 26227 26220 26228 26239
= 26221 13
spec 6359 5 6360
refl 159
law 26243
subst 26241 135 26131 26242 26244
subst 26223 26142 26220 26240 26245
subst 26222 159 26220 26246 26244
+ 3284 5
+ 6394 17
= 26249 1
+ 1 135
+ 5 133
= 26252 8
refl 26251
law 26254
subst 26253 135 26131 26242 26255
spec 6467 5 6469
subst 26250 26251 26220 26256 26257
= 26218 42
refl 26206
law 26260
subst 26259 113 3284 6492 26261
subst 26219 26248 26220 26258 26262
subst 26219 26220 159 26247 26263
subst 26219 159 18 2607 26264
mp 26207 26217 26265
mp 114 26205 26266
intro 26267
mp 132 2607 26268
intro 26269
gen 26270
mp 162 2607 26271
intro 26272
dne 26273
intro 26274
gen 26275
gen 26276
gen 26277
mp 167 26204 26278
intro 26279
= 10175 146
imp 26281 89
all 26282
imp 26283 89
= 10187 10022
imp 26285 89
all 26286
imp 26287 89
+ 6327 4573
+ 10022 26289
= 26290 146
spec 26286 26289 2607
+ 6941 64
+ 10040 26293
= 26294 5958
= 1 20628
refl 553
law 26297
subst 26296 553 127 2607 26298
subst 5352 127 553 26299 5929
* 20628 5
+ 6941 26301
+ 10040 26302
* 20628 1
= 26303 26304
subst 6301 113 17 2607 6315
subst 2188 17 113 26306 6125
= 26303 1
+ 6327 13561
+ 5983 26309
+ 64 26310
* 553 113
* 20628 3027
= 1 26313
= 26313 1
* 4867 3284
+ 17 590
* 26317 6394
= 26318 1
+ 64 6327
+ 5983 13561
+ 26320 26321
+ 7315 6941
+ 9680 13578
+ 26323 26324
= 26325 1
+ 6327 26321
+ 64 26327
+ 6941 26324
+ 7315 26329
= 26330 14300
+ 6941 20702
+ 9680 6944
= 26332 26333
spec 23585 5983 23586
spec 26334 13561 26335
refl 26328
law 26337
subst 26331 26327 26310 26336 26338
+ 26323 1
= 26340 25768
spec 15178 6327 15179
spec 26341 26321 26342
subst 26326 26328 26311 26339 26343
* 5 3284
* 446 3284
+ 26345 26346
* 17 6394
* 590 6394
+ 26348 26349
= 26350 1
+ 26320 26346
+ 26323 26349
= 26353 26340
= 26349 1
+ 5354 10022
+ 5580 10040
= 26357 1
+ 5983 10022
+ 9680 10040
= 26360 20702
refl 26359
law 26362
subst 26361 10022 13561 14057 26363
+ 1 10040
= 26357 26365
refl 26356
law 26367
subst 26366 5354 5983 14102 26368
subst 26358 26359 26321 26364 26369
* 590 8
+ 5580 7350
= 26371 26372
spec 7553 1 7554
spec 26373 112 26374
subst 26355 26356 26321 26370 26375
refl 26352
law 26377
subst 26354 26346 26321 26376 26378
+ 1 26349
= 26350 26380
= 26348 1
+ 59 6327
+ 69 6941
= 26384 6970
refl 26383
law 26386
subst 26385 59 64 14310 26387
spec 72 112 14709
subst 26382 26383 26320 26388 26389
refl 26347
law 26391
subst 26381 26345 26320 26390 26392
subst 26351 26352 26322 26379 26393
* 26317 1
+ 70 7350
= 26395 26396
spec 6997 446 6998
spec 26397 3284 26398
subst 26319 26347 26322 26394 26399
subst 26319 26322 26311 26344 26400
* 4867 113
* 26317 3027
= 26403 26395
refl 26402
law 26405
subst 26404 113 3284 6492 26406
* 1 3027
= 26313 26408
spec 3215 5 3216
refl 26312
law 26411
subst 26409 553 4867 26410 26412
subst 26315 26402 26316 26407 26413
subst 26315 26316 26311 26401 26414
subst 26314 26312 26311 26415 26412
+ 5983 6327
+ 64 26417
+ 13561 26418
+ 9680 6941
+ 7315 26420
+ 13578 26421
= 26422 1
+ 13561 26417
+ 64 26424
+ 13578 26420
+ 7315 26426
= 26427 14300
= 26426 1
+ 13561 6327
+ 5983 26430
+ 13578 6941
+ 9680 26432
= 26433 20702
+ 13578 1
+ 1 13578
= 26435 26436
spec 15 13561 2607
spec 26437 6327 26438
refl 26431
law 26440
subst 26434 26430 26309 26439 26441
+ 13578 20702
+ 9680 26435
= 26443 26444
+ 7307 8
+ 7307 1
+ 5 26447
= 26446 26448
all 26449
spec 34 13561 2607
spec 26450 5983 26451
spec 26445 6327 26452
subst 26429 26431 26310 26442 26453
refl 26425
law 26455
subst 26428 26424 26310 26454 26456
+ 13578 14300
+ 7315 26435
= 26458 26459
spec 26450 64 26451
spec 26460 26417 26461
subst 26423 26425 26311 26457 26462
* 553 1
+ 6327 26464
+ 13561 26465
+ 13578 26302
= 26467 26435
= 26302 1
+ 64 5983
+ 6327 26470
+ 7315 9680
+ 6941 26472
= 26473 1
+ 6327 5983
+ 64 26475
+ 6941 9680
+ 7315 26477
= 26478 14300
spec 10092 5983 10093
refl 26476
law 26481
subst 26479 26475 26417 26480 26482
spec 25769 5983 25770
subst 26474 26476 26418 26483 26484
= 26302 6944
= 26301 1
* 4867 1
* 26317 5
= 26489 1
+ 59 5354
+ 69 5580
= 26492 1
+ 64 5354
+ 7315 5580
= 26495 14300
refl 26494
law 26497
subst 26496 5354 5983 14102 26498
= 26492 14723
refl 26491
law 26501
subst 26500 59 64 14310 26502
subst 26493 26494 26470 26499 26503
spec 26397 1 26398
subst 26490 26491 26470 26504 26505
= 26301 64
refl 26464
law 26508
subst 26507 553 4867 26410 26509
subst 26487 26488 26470 26506 26510
refl 26465
law 26512
subst 26486 26464 26470 26511 26513
subst 26469 26471 26418 26485 26514
refl 26466
law 26516
subst 26468 26465 26418 26515 26517
+ 1 26302
= 26303 26519
+ 10022 26465
refl 26521
law 26522
subst 26520 10022 13561 14057 26523
subst 26308 26466 26419 26518 26524
subst 26308 26419 26311 26463 26525
subst 26308 26311 26312 26416 26526
subst 26305 113 17 26307 26527
subst 26295 553 127 26300 26528
mp 26291 26292 26529
intro 26530
mp 26288 2607 26531
intro 26532
gen 26533
mp 116 2607 26534
intro 26535
dne 26536
mp 26284 2607 26537
intro 26538
gen 26539
mp 131 2607 26540
intro 26541
dne 26542
intro 26543
intro 26544
gen 26545
gen 26546
gen 26547
gen 26548
mp 158 26280 26549
intro 26550
+ 1177 1
= 26552 133
imp 26553 89
all 26554
imp 26555 89
+ 10934 1
= 26557 1177
imp 26558 89
all 26559
imp 26560 89
+ 1177 8
= 26562 133
spec 26559 8 2607
+ 10934 18
= 26565 3284
+ 20628 1
= 26565 26567
= 26565 1
+ 112 446
+ 5 26570
+ 1 26571
+ 553 113
+ 20628 3027
= 1 26574
= 26574 1
+ 4867 3284
+ 26317 6394
= 26578 1
+ 1 26570
+ 5 26580
spec 32 26570 21034
+ 446 3284
+ 5 26583
+ 590 6394
+ 17 26585
= 26586 25
= 26585 1
+ 1 1177
+ 5 10934
= 26590 8
spec 3215 112 3216
refl 26589
law 26593
subst 26591 1177 26570 26592 26594
spec 3276 1 3277
spec 4996 112 26596
subst 26588 26589 26580 26595 26597
refl 26584
law 26599
subst 26587 26583 26580 26598 26600
+ 26317 1
+ 17 1030
= 26602 26603
spec 6949 446 6950
spec 26604 3284 26605
subst 26579 26584 26581 26601 26606
subst 26579 26581 26572 26582 26607
+ 4867 113
+ 26317 3027
= 26610 26602
refl 26609
law 26612
subst 26611 113 3284 6492 26613
+ 1 3027
= 26574 26615
refl 26573
law 26617
subst 26616 553 4867 26410 26618
subst 26576 26609 26577 26614 26619
subst 26576 26577 26572 26608 26620
subst 26575 26573 26572 26621 26618
+ 26570 13
+ 127 590
+ 26624 6934
= 26625 1
+ 1 4867
+ 112 26627
+ 5 26317
+ 127 26629
= 26630 1
+ 112 4867
+ 1 26632
+ 127 26317
+ 5 26634
= 26635 8
+ 127 25
= 26637 26235
spec 21173 5 21174
spec 26638 446 26639
refl 26633
law 26641
subst 26636 26632 26571 26640 26642
spec 3204 4867 21181
subst 26631 26633 26572 26643 26644
+ 446 13
+ 112 26646
+ 590 6934
+ 127 26648
= 26649 128
= 26648 1
+ 1 553
+ 5 20628
= 26653 8
refl 26652
law 26655
subst 26654 553 4867 26410 26656
spec 4996 5 26596
subst 26651 26652 26627 26657 26658
refl 26647
law 26660
subst 26650 26646 26627 26659 26661
+ 26624 1
+ 127 1030
= 26663 26664
+ 553 1
= 26666 21170
all 26667
spec 23 112 2607
spec 26668 446 26669
spec 26665 13 26670
subst 26626 26647 26628 26662 26671
subst 26626 26628 26572 26645 26672
+ 26570 8
+ 26624 18
= 26675 26663
refl 26674
law 26677
subst 26676 8 13 20976 26678
+ 1 18
= 26565 26680
refl 26562
law 26682
subst 26681 1177 26570 26592 26683
subst 26569 26674 26623 26679 26684
subst 26569 26623 26572 26673 26685
subst 26569 26572 26573 26622 26686
subst 26568 113 17 26307 26687
subst 26566 553 127 26300 26688
mp 26563 26564 26689
intro 26690
mp 26561 2607 26691
intro 26692
gen 26693
mp 116 2607 26694
intro 26695
dne 26696
mp 26556 2607 26697
intro 26698
gen 26699
mp 131 2607 26700
intro 26701
dne 26702
intro 26703
intro 26704
gen 26705
gen 26706
gen 26707
gen 26708
mp 145 26551 26709
intro 26710
= 3202 17
spec 5809 8 2607
+ 446 18
= 26714 1
= 26714 13
= 1 2332
subst 26717 3027 112 2607 18528
subst 5283 112 3027 26718 10837
+ 1 6394
+ 2332 5
= 1 26721
= 26721 1
+ 3189 5
= 26724 1
+ 5 4904
spec 32 127 21034
+ 17 553
= 26728 25
refl 3203
law 26730
subst 26729 128 4904 4909 26731
+ 3189 1
+ 17 2155
= 26733 26734
spec 6949 127 6950
spec 26735 1 26736
subst 26725 3203 26726 26732 26737
subst 26725 26726 26720 26727 26738
= 26721 13
spec 4907 5 4908
refl 3224
law 26742
subst 26740 3027 6394 26741 26743
subst 26723 6466 26720 26739 26744
subst 26722 3224 26720 26745 26743
+ 127 13
+ 446 6934
= 26748 1
+ 5 2332
= 26750 8
refl 26615
law 26752
subst 26751 3027 6394 26741 26753
spec 4997 1 4998
spec 21172 5 26755
subst 26749 26615 26720 26754 26756
= 26714 2155
refl 3202
law 26759
subst 26758 8 13 20976 26760
subst 26715 26747 26720 26757 26761
subst 26715 26720 3224 26746 26762
subst 26716 3027 112 26719 26763
subst 26715 113 17 26307 26764
mp 26712 26713 26765
intro 26766
mp 5811 2607 26767
intro 26768
gen 26769
mp 116 2607 26770
intro 26771
dne 26772
mp 3033 2607 26773
intro 26774
gen 26775
mp 116 2607 26776
intro 26777
dne 26778
intro 26779
intro 26780
gen 26781
gen 26782
gen 26783
mp 126 26711 26784
intro 26785
spec 106 0 2607
= 3291 1
subst 26788 5 1 2607 12102
mp 10359 26787 26789
intro 26790
intro 26791
gen 26792
gen 26793
mp 111 26786 26794
intro 26795
= 10095 193
spec 100 51 2607
= 1 6
subst 26799 193 313 23194 26050
subst 23182 313 193 26800 23180
mp 26797 26798 26801
intro 26802
gen 26803
mp 103 26796 26804
intro 26805
spec 95 1 2607
mp 3 26807 5478
intro 26808
gen 26809
mp 98 26806 26810
intro 26811
= 10350 1
spec 90 0 2607
mp 26813 26814 10365
intro 26815
gen 26816
mp 93 26812 26817
intro 26818
* 69 193
* 17 221
= 26820 26821
imp 84 26822
all 26823
* 5 9990
= 1496 26825
ind 84
* 69 0
= 26828 1
* 5 0
* 17 0
= 26831 70
= 1 26830
mul0 1
law 26834
refl 9990
law 26836
subst 26833 9990 0 26835 26837
refl 26830
law 26839
subst 26832 0 9990 26838 26840
= 1 26831
mul0 5
law 26843
subst 26842 26830 0 26844 26840
subst 5445 26830 26825 26841 26845
mul0 59
law 26847
subst 26829 0 26825 26846 26848
mp 26826 26827 26849
* 430 6
= 26851 1
+ 82 69
* 430 5
+ 26854 430
= 26855 1
+ 83 69
+ 23796 430
= 26858 1
+ 59 5
* 17 26860
+ 69 17
* 112 26862
= 26863 335
= 1 25649
mulS 5 1
law 26866
refl 221
law 26868
subst 26865 221 26860 26867 26869
refl 26861
law 26871
subst 26864 26860 221 26870 26872
= 1 26863
* 112 2174
+ 23796 335
= 26875 26876
spec 6352 59 6353
spec 26877 5 26878
subst 26874 26861 26857 26879 26872
subst 26859 26861 26821 26873 26880
= 26855 22947
refl 26853
law 26883
subst 26882 82 83 2607 26884
subst 26856 26857 26821 26881 26885
mulS 69 1
law 26887
subst 26852 26853 26821 26886 26888
intro 26889
gen 26890
mp 26824 26850 26891
gen 26892
gen 26893
mp 87 26819 26894
intro 26895
* 6294 5
= 26897 1
* 1 18
* 5 6294
= 26900 1
+ 5483 64
+ 6327 7315
= 26903 1
+ 70 64
+ 148 7315
= 26906 6153
spec 66 1 2607
spec 65 5 26908
refl 26905
law 26910
subst 26907 64 59 26909 26911
= 26903 25727
spec 65 17 26908
refl 26902
law 26915
subst 26913 5483 70 26914 26916
subst 26904 26905 77 26912 26917
* 5 113
+ 6327 59
= 26919 26920
spec 73 17 20858
spec 26921 5 26922
subst 26901 26902 77 26918 26923
* 6294 1
* 1 6294
= 26925 26926
spec 66 18 2607
spec 26927 1 26928
subst 26898 26899 77 26924 26929
gen 26930
gen 26931
gen 26932
mp 81 26896 26933
intro 26934
* 17 25847
+ 69 220
= 26936 26937
imp 72 26938
all 26939
* 5 10350
+ 59 26830
= 26941 26942
ind 72
* 17 10358
= 26945 1
= 69 1
+ 59 0
+ 69 0
= 26949 2174
refl 26948
law 26951
subst 26950 0 26830 26845 26952
= 1 26949
add0 59
law 26955
subst 26954 26948 59 26956 26952
subst 26947 26948 26942 26953 26957
= 26945 70
refl 26941
law 26960
subst 26959 10350 1 10365 26961
subst 26946 59 26942 26958 26962
mp 26943 26944 26963
* 112 25862
= 26965 1
* 17 9
* 112 25860
= 26968 1
+ 68 17
* 112 18
+ 26971 112
= 26972 1
+ 71 17
+ 430 148
+ 26975 112
= 26976 1
+ 70 17
+ 69 26978
+ 148 112
+ 430 26980
= 26981 2264
mulS 17 1
law 26983
subst 25570 220 26978 26984 25572
refl 26979
law 26986
subst 26982 26978 220 26985 26987
+ 26975 1
+ 430 6153
= 26989 26990
+ 5542 1
+ 2230 8
= 26992 26993
all 26994
spec 23 69 2607
spec 26995 70 26996
spec 26991 17 26997
subst 26977 26979 26937 26988 26998
= 26972 3284
refl 26970
law 27001
subst 27000 68 71 2607 27002
subst 26973 26974 26937 26999 27003
mulS 17 8
law 27005
subst 26969 26970 26937 27004 27006
= 26965 335
refl 26936
law 27009
subst 27008 25847 9 25865 27010
subst 26966 26967 26937 27007 27011
intro 27012
gen 27013
mp 26940 26964 27014
gen 27015
gen 27016
mp 75 26935 27017
intro 27018
= 221 24648
imp 65 27020
all 27021
= 9990 48
ind 65
= 26830 1
subst 27025 0 48 7108 26835
mp 27023 27024 27026
= 25649 1
= 26862 1
+ 64 5
= 1 17896
spec 62 1 2607
spec 61 5 27032
refl 24648
law 27034
subst 27031 24648 27030 27033 27035
= 26862 42
refl 26860
law 27038
subst 27037 59 64 2607 27039
subst 27029 27030 24648 27036 27040
subst 27028 26860 24648 27041 26867
intro 27042
gen 27043
mp 27022 27027 27044
gen 27045
mp 67 27019 27046
intro 27047
* 6 193
+ 221 193
= 27049 27050
imp 61 27051
all 27052
+ 9990 0
= 24766 27054
ind 61
= 24770 1
+ 26830 0
= 1 27058
add0 9990
law 27060
refl 27054
law 27062
subst 27059 27054 9990 27061 27063
subst 5445 9990 27054 27064 26838
subst 27057 0 27054 27065 24774
mp 27055 27056 27066
* 168 6
= 27068 1
+ 278 168
= 27070 1
+ 60 6
+ 69 5
+ 27073 168
= 27074 1
+ 60 5
s 27076
+ 27073 17
s 27078
= 27079 1
+ 26860 1
s 27081
+ 26862 5
s 27083
= 27084 1
+ 26860 193
+ 26862 6
= 27087 26074
refl 27086
law 27089
subst 27088 26860 221 26870 27090
= 1 27087
addS 26860 1
law 27093
subst 27092 27086 27082 27094 27090
subst 27085 27086 27050 27091 27095
= 27079 193
+ 27073 1
+ 2174 5
= 27098 27099
+ 523 1
+ 2264 5
= 27101 27102
all 27103
spec 29 59 2607
spec 27104 1 27105
spec 27100 5 27106
refl 27077
law 27108
subst 27097 27076 27081 27107 27109
subst 27080 27082 27050 27096 27110
addS 60 5
law 27112
subst 27075 27077 27050 27111 27113
= 27070 26078
subst 27115 58 60 2607 24890
subst 27071 27072 27050 27114 27116
mulS 6 1
law 27118
subst 27069 24888 27050 27117 27119
intro 27120
gen 27121
mp 27053 27067 27122
gen 27123
mp 63 27048 27124
intro 27125
* 51 193
= 27127 193
imp 56 27128
all 27129
* 51 0
= 27131 0
ind 56
mul0 51
law 27134
mp 27132 27133 27135
* 51 6
= 27137 1
+ 55 51
+ 244 51
= 27140 1
+ 55 0
s 27142
+ 244 0
s 27144
= 27145 1
s 55
= 245 193
refl 27147
law 27149
subst 27148 55 1 2607 27150
= 27145 193
add0 55
law 27153
refl 27143
law 27155
subst 27152 27142 55 27154 27156
subst 27146 27147 193 27151 27157
addS 55 0
law 27159
subst 27141 27143 193 27158 27160
mulS 51 1
law 27162
subst 27138 27139 193 27161 27163
intro 27164
gen 27165
mp 27130 27136 27166
mp 57 27126 27167
intro 27168
= 6967 1
+ 9990 1
+ 26830 5
= 27172 1
= 27172 13
refl 27171
law 27175
subst 27174 9990 0 26835 27176
subst 27173 2 1 5478 27177
mulS 1 0
law 27179
subst 27170 27171 1 27178 27180
gen 27181
mp 54 27169 27182
intro 27183
* 0 193
= 27185 0
imp 49 27186
all 27187
* 0 0
= 27189 0
ind 49
mul0 0
law 27192
mp 27190 27191 27193
* 0 6
= 27195 1
+ 48 0
+ 5481 0
= 27198 1
add0 48
law 27200
subst 27199 48 0 2607 27201
mulS 0 1
law 27203
subst 27196 27197 0 27202 27204
intro 27205
gen 27206
mp 27188 27194 27207
mp 50 27184 27208
intro 27209
= 113 25
imp 27211 11210
= 128 8
imp 27213 5561
all 27214
spec 40 17 2607
spec 27215 5 27216
spec 27212 1 27217
= 135 1
= 26131 1
spec 14 5 23179
subst 27220 13 8 27221 2607
subst 27219 42 8 27222 26167
mp 36 27218 27223
intro 27224
gen 27225
gen 27226
gen 27227
mp 47 27210 27228
intro 27229
+ 17 193
= 27231 25847
imp 27232 37
imp 38 27233
all 27234
= 10358 10350
imp 27236 104
ind 38
subst 26788 10350 1 10365 2607
subst 2247 10358 1 27239 26090
intro 27240
mp 27237 27238 27241
= 26126 9
inj 25 8
law 27244
+ 112 6
= 27246 1
subst 27247 25847 9 25865 2607
= 1 27246
addS 17 1
law 27250
refl 27231
law 27252
subst 27249 27231 26126 27251 27253
subst 26129 27231 9 27248 27254
mp 27243 27245 27255
mp 36 2607 27256
intro 27257
intro 27258
gen 27259
mp 27235 27242 27260
gen 27261
gen 27262
mp 41 27230 27263
intro 27264
+ 112 18
= 27266 1
+ 6294 5
= 27268 1
+ 6934 1
+ 6936 1
= 27271 21428
spec 6949 17 6950
spec 27272 1 27273
= 27268 13
refl 19
law 27276
subst 27275 18 6934 7010 27277
subst 27269 27270 31 27274 27278
= 1 27268
+ 6294 1
= 27281 21427
spec 3226 5 3227
spec 27282 1 27283
subst 27280 19 20 27284 27277
subst 27267 19 31 27279 27285
gen 27286
gen 27287
gen 27288
mp 35 27265 27289
intro 27290
+ 17 13
+ 135 17
= 1 27293
spec 3226 1 3227
spec 6948 5 27295
refl 26
law 27297
subst 27294 26 27292 27296 27298
= 27266 113
refl 20
law 27301
subst 27300 8 13 20976 27302
subst 27267 27292 26 27299 27303
subst 27269 20 26 27304 27284
gen 27305
gen 27306
gen 27307
mp 30 27291 27308
intro 27309
+ 18 193
+ 17 25847
= 27311 27312
imp 21 27313
all 27314
+ 8 0
+ 5 10350
= 27316 27317
ind 21
+ 18 0
= 27320 1
= 18 25
= 1 10358
refl 10350
law 27324
subst 27323 10350 1 10365 27325
subst 27322 1 10350 27326 11697
add0 8
law 27328
subst 27321 8 27317 27327 27329
mp 27318 27319 27330
+ 6294 6
= 27332 1
s 19
s 27268
= 27335 1
s 20
s 27266
= 27338 1
+ 17 9
+ 112 25860
= 27341 113
refl 27340
law 27343
subst 27342 9 25847 25868 27344
= 1 27341
addS 17 8
law 27347
subst 27346 27340 27337 27348 27344
subst 27339 27340 27312 27345 27349
= 27335 193
refl 27334
law 27352
subst 27351 19 20 2607 27353
subst 27336 27337 27312 27350 27354
addS 18 1
law 27356
subst 27333 27334 27312 27355 27357
intro 27358
gen 27359
mp 27315 27331 27360
gen 27361
gen 27362
mp 24 27310 27363
intro 27364
= 25847 23129
imp 14 27366
all 27367
= 10350 2
ind 14
= 1 15368
refl 2
law 27372
subst 27371 2 1 5478 27373
subst 10359 1 2 27374 10365
mp 27369 27370 27375
s 13
= 1 23132
spec 11 1 2607
spec 10 5 27379
subst 27378 23129 27377 27380 23196
= 25860 193
refl 9
law 27383
subst 27382 8 13 2607 27384
subst 25861 27377 23129 27381 27385
subst 26086 9 23129 27386 25865
intro 27387
gen 27388
mp 27368 27376 27389
gen 27390
mp 16 27365 27391
intro 27392
+ 6 193
s 25847
= 27394 27395
imp 10 27396
all 27397
+ 193 0
= 27399 23183
ind 10
+ 6 0
= 27402 1
subst 26028 1 10350 27326 26050
add0 193
law 27405
subst 27403 193 23183 27404 27406
mp 27400 27401 27407
+ 168 6
= 27409 1
s 7
s 23135
= 27412 1
s 9
s 25860
= 27415 193
refl 27414
law 27417
subst 27416 9 25847 25868 27418
= 27412 193
refl 27411
law 27421
subst 27420 7 9 2607 27422
subst 27413 27414 27395 27419 27423
addS 6 1
law 27425
subst 27410 27411 27395 27424 27426
intro 27427
gen 27428
mp 27398 27408 27429
gen 27430
mp 12 27393 27431
intro 27432
+ 0 193
= 27434 193
imp 3 27435
all 27436
+ 0 0
= 27438 0
ind 3
mp 27439 27440 11760
+ 0 6
= 27442 1
s 2
s 15368
= 27445 193
refl 27444
law 27447
subst 27446 2 1 2607 27448
addS 0 1
law 27450
subst 27443 27444 193 27449 27451
intro 27452
gen 27453
mp 27437 27441 27454
mp 4 27433 27455"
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
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 5
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 4
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part10.rest 5 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 5 result13
    (link Peanis.Theory.pa target part13.rest 4 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((n1 + n4) + n6) = n2) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = (n1 + n4)) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, ((((n1 + n4) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, ((((((n1 + n4) + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (n1 + n4)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (n1 + n4)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (n1 + n4)) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n6 : Nat, (((n3 + n6) = n5) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n0))))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((n1 + n4) + n6) = n2)) → ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = (n1 + n4))) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((n1 + n4) + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, ((((n1 + n4) + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (n1 + n4))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (n1 + n4)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (n1 + n4)) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) → (∃ n6 : Nat, ((n3 + n6) = n5)))))))))))) :=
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
