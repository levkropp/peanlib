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
v n0
+ 2 3
v n4
= 4 5
bot
imp 6 7
all 8
imp 9 7
+ 5 3
v n5
= 11 12
imp 13 7
all 14
imp 15 7
+ 12 3
= 17 1
imp 18 7
all 19
imp 20 7
v n1
= 22 0
imp 21 23
v n3
+ 25 3
= 26 1
imp 27 7
all 28
imp 29 7
imp 30 23
= 4 12
imp 32 7
all 33
imp 34 7
= 4 25
imp 36 7
all 37
imp 38 7
s 22
= 40 25
* 1 22
s 42
= 4 43
imp 44 7
all 45
imp 46 7
v n2
* 3 43
+ 49 1
= 48 50
imp 51 7
all 52
imp 53 7
imp 54 7
imp 47 55
imp 56 7
s 48
+ 58 3
v n6
= 59 60
imp 61 7
all 62
imp 63 7
+ 40 3
* 58 25
s 66
= 65 67
imp 68 7
all 69
imp 70 7
* 3 67
+ 72 22
= 5 73
imp 74 7
all 75
imp 76 7
imp 77 7
imp 71 78
imp 79 7
v n11
* 22 81
s 82
+ 83 3
s 58
* 85 25
s 86
= 84 87
imp 88 7
all 89
imp 90 7
* 3 87
+ 92 82
= 5 93
imp 94 7
all 95
imp 96 7
imp 97 7
imp 91 98
imp 99 7
imp 80 100
imp 64 101
all 102
all 103
s 25
+ 105 3
s 5
* 107 22
s 108
= 106 109
imp 110 7
all 111
imp 112 7
* 3 109
+ 114 25
= 48 115
imp 116 7
all 117
imp 118 7
imp 119 7
imp 113 120
imp 121 7
imp 122 7
imp 104 123
imp 124 7
imp 125 7
imp 57 126
imp 127 7
imp 128 7
all 129
imp 130 7
imp 131 7
all 132
imp 133 7
= 65 12
imp 135 7
all 136
imp 137 7
v n7
* 22 139
= 17 140
imp 141 7
all 142
imp 143 7
imp 144 7
imp 138 145
imp 146 7
imp 147 7
imp 134 148
imp 149 7
imp 150 7
imp 41 151
imp 152 7
imp 153 7
all 154
imp 155 7
imp 156 7
all 157
imp 158 7
imp 39 159
imp 35 160
imp 161 7
imp 31 162
imp 163 7
imp 164 7
imp 24 165
imp 166 7
= 11 1
imp 168 7
all 169
imp 170 7
= 3 0
imp 171 172
imp 30 172
= 40 48
v n10
* 22 176
s 177
+ 178 3
= 179 87
imp 180 7
all 181
imp 182 7
+ 92 177
= 5 184
imp 185 7
all 186
imp 187 7
imp 188 7
imp 183 189
imp 190 7
imp 80 191
imp 64 192
all 193
all 194
imp 195 123
imp 196 7
imp 197 7
imp 57 198
imp 199 7
imp 200 7
all 201
imp 202 7
imp 203 7
all 204
imp 205 7
* 22 60
= 17 207
imp 208 7
all 209
imp 210 7
imp 211 7
imp 138 212
imp 213 7
imp 214 7
imp 206 215
imp 216 7
imp 217 7
imp 175 218
imp 219 7
imp 220 7
all 221
imp 222 7
imp 223 7
all 224
imp 225 7
imp 39 226
imp 10 227
imp 228 7
imp 174 229
imp 230 7
imp 231 7
imp 173 232
imp 233 7
+ 48 3
= 235 22
imp 236 7
all 237
imp 238 7
imp 234 239
imp 167 240
imp 16 241
imp 10 242
all 243
all 244
all 245
all 246
all 247"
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
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
imp 186 89
imp 894 204
all 895
all 896
= 217 112
imp 898 89
all 899
imp 900 89
= 217 17
imp 902 89
all 903
imp 904 89
= 113 51
imp 906 89
all 907
imp 908 89
imp 909 191
= 25 51
imp 911 89
all 912
imp 913 89
imp 914 191
= 6 17
* 5 780
s 917
+ 918 1
= 919 258
imp 920 89
all 921
imp 922 89
+ 263 917
= 127 924
imp 925 89
all 926
imp 927 89
imp 928 89
imp 923 929
imp 930 89
imp 251 931
imp 740 932
all 933
all 934
imp 935 834
imp 936 89
imp 937 89
imp 232 938
imp 939 89
imp 940 89
all 941
imp 942 89
imp 943 89
all 944
imp 945 89
= 7 127
imp 947 89
all 948
imp 949 89
= 128 253
imp 951 89
all 952
imp 953 89
imp 954 89
imp 950 955
imp 956 89
imp 957 89
imp 946 958
imp 959 89
imp 960 89
imp 916 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 905 969
imp 901 970
imp 971 89
imp 915 972
imp 973 89
imp 974 89
imp 910 975
imp 976 89
imp 977 969
imp 905 978
imp 901 979
all 980
all 981
all 982
= 70 5
imp 984 89
all 985
imp 986 89
imp 192 108
imp 987 988
all 989
all 990
* 5 569
s 992
+ 993 1
= 994 258
imp 995 89
all 996
imp 997 89
+ 263 992
= 127 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 998 1004
imp 1005 89
imp 251 1006
imp 236 1007
all 1008
all 1009
= 722 219
imp 1011 89
all 1012
imp 1013 89
+ 224 112
= 17 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 1014 1020
imp 1021 89
imp 1022 89
imp 1010 1023
imp 1024 89
imp 1025 89
imp 232 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
= 1 51
imp 1034 1035
all 1036
all 1037
= 722 859
imp 1039 89
all 1040
imp 1041 89
+ 864 112
= 17 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1042 1048
imp 1049 89
imp 1050 89
imp 853 1051
imp 1052 89
imp 1053 89
imp 232 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
= 169 576
imp 1063 89
all 1064
imp 1065 89
* 5 747
s 1067
+ 1068 1
= 1069 258
imp 1070 89
all 1071
imp 1072 89
+ 263 1067
= 127 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1073 1079
imp 1080 89
imp 251 1081
imp 1066 1082
all 1083
all 1084
* 620 5
s 1086
= 722 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 112
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1085 1101
imp 1102 89
imp 1103 89
imp 232 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
* 1 112
= 5 1113
imp 1114 89
imp 1112 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 1062 1120
all 1121
all 1122
all 1123
= 619 1087
imp 1125 89
all 1126
imp 1127 89
+ 1092 127
= 17 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1128 1134
imp 1135 89
imp 1136 89
imp 1085 1137
imp 1138 89
imp 1139 89
imp 232 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1112 104
imp 1148 1149
all 1150
all 1151
all 1152
all 1153
+ 747 569
= 169 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 932
all 1160
all 1161
* 252 112
s 1163
+ 1164 1
+ 569 127
s 1166
* 1167 5
s 1168
= 1165 1169
imp 1170 89
all 1171
imp 1172 89
* 1 1169
+ 1174 1163
= 17 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1173 1180
imp 1181 89
imp 1182 89
imp 1162 1183
imp 1184 89
imp 1185 89
imp 232 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 946 1194
all 1195
all 1196
imp 845 1197
all 1198
all 1199
all 1200
= 169 747
imp 1202 89
all 1203
imp 1204 89
imp 1205 932
all 1206
all 1207
* 846 5
s 1209
= 619 1210
imp 1211 89
all 1212
imp 1213 89
* 1 1210
+ 1215 127
= 17 1216
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
imp 1214 1221
imp 1222 89
imp 1223 89
imp 1208 1224
imp 1225 89
imp 1226 89
imp 232 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1066 932
all 1236
all 1237
imp 1238 1101
imp 1239 89
imp 1240 89
imp 232 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 987
imp 1235 1250
imp 132 1251
all 1252
all 1253
all 1254
all 1255
all 1256
imp 845 302
all 1258
all 1259
imp 302 1260
all 1261
= 289 252
imp 1263 89
all 1264
imp 1265 89
imp 1249 108
imp 1235 1267
imp 132 1268
imp 1266 1269
all 1270
all 1271
all 1272
all 1273
all 1274
imp 977 191
imp 914 1276
all 1277
all 1278
all 1279
imp 909 1276
all 1281
all 1282
all 1283
+ 252 1
= 1285 51
imp 1286 89
all 1287
imp 1288 89
= 17 0
imp 1289 1290
= 128 51
imp 1292 89
all 1293
imp 1294 89
imp 1295 1290
= 217 252
imp 1297 89
all 1298
imp 1299 89
= 217 127
imp 1301 89
all 1302
imp 1303 89
= 6 127
v n11
* 5 1306
s 1307
+ 1308 1
= 1309 258
imp 1310 89
all 1311
imp 1312 89
+ 263 1307
= 127 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1313 1319
imp 1320 89
imp 251 1321
imp 740 1322
all 1323
all 1324
imp 1325 834
imp 1326 89
imp 1327 89
imp 232 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
= 7 569
imp 1337 89
all 1338
imp 1339 89
+ 569 1
= 1341 815
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1340 1346
imp 1347 89
imp 1348 89
imp 1336 1349
imp 1350 89
imp 1351 89
imp 1305 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1304 1360
imp 1300 1361
imp 1362 89
imp 1296 1363
imp 1364 89
imp 1365 89
imp 1291 1366
imp 1367 89
imp 946 950
imp 797 1369
imp 1368 1370
all 1371
all 1372
all 1373
all 1374
all 1375
imp 692 117
imp 946 1377
imp 1368 1378
all 1379
all 1380
all 1381
all 1382
all 1383
imp 946 692
imp 117 1385
imp 1368 1386
imp 1300 1387
all 1388
all 1389
all 1390
all 1391
all 1392
imp 1238 1137
imp 1394 89
imp 1395 89
imp 232 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 1112 108
imp 1404 1405
all 1406
all 1407
all 1408
imp 108 1409
all 1410
all 1411
v n10
* 5 1413
s 1414
+ 1415 1
= 1416 258
imp 1417 89
all 1418
imp 1419 89
+ 263 1414
= 127 1421
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 1420 1426
imp 1427 89
imp 251 1428
imp 740 1429
all 1430
all 1431
imp 1432 834
imp 1433 89
imp 1434 89
imp 232 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
all 1444
imp 1336 89
all 1446
imp 1447 89
hyp
spec 892 127 1449
spec 1448 1 1450
imp 1066 1429
all 1452
all 1453
imp 1454 1101
imp 1455 89
imp 1456 89
imp 232 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
spec 1448 5 1450
= 1285 17
imp 1469 89
all 1470
imp 1471 89
imp 1066 1322
all 1473
all 1474
imp 1475 1137
imp 1476 89
imp 1477 89
imp 232 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
+ 576 1
= 1487 51
imp 1488 89
all 1489
imp 1490 89
= 112 0
imp 1491 1492
imp 1289 1492
= 217 576
imp 1495 89
all 1496
imp 1497 89
= 6 252
v n13
* 5 1500
s 1501
+ 1502 1
= 1503 258
imp 1504 89
all 1505
imp 1506 89
+ 263 1501
= 127 1508
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
imp 1507 1513
imp 1514 89
imp 251 1515
imp 740 1516
all 1517
all 1518
imp 1519 834
imp 1520 89
imp 1521 89
imp 232 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
= 7 576
imp 1531 89
all 1532
imp 1533 89
= 1487 917
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 1534 1539
imp 1540 89
imp 1541 89
imp 1530 1542
imp 1543 89
imp 1544 89
imp 1499 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1300 1553
imp 1498 1554
imp 1555 89
imp 1494 1556
imp 1557 89
imp 1558 89
imp 1493 1559
imp 1560 89
+ 747 1
= 1562 51
imp 1563 89
all 1564
imp 1565 89
= 127 0
imp 1566 1567
= 1341 51
imp 1569 89
all 1570
imp 1571 89
imp 1572 1567
= 217 747
imp 1574 89
all 1575
imp 1576 89
= 217 569
imp 1578 89
all 1579
imp 1580 89
= 6 569
v n14
* 5 1583
s 1584
+ 1585 1
= 1586 258
imp 1587 89
all 1588
imp 1589 89
+ 263 1584
= 127 1591
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 1590 1596
imp 1597 89
imp 251 1598
imp 740 1599
all 1600
all 1601
imp 1602 834
imp 1603 89
imp 1604 89
imp 232 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
= 7 747
imp 1614 89
all 1615
imp 1616 89
= 1562 1414
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
imp 1617 1622
imp 1623 89
imp 1624 89
imp 1613 1625
imp 1626 89
imp 1627 89
imp 1582 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 1581 1636
imp 1577 1637
imp 1638 89
imp 1573 1639
imp 1640 89
imp 1641 89
imp 1568 1642
imp 1643 89
v n12
* 5 1645
s 1646
+ 1647 1
= 1648 258
imp 1649 89
all 1650
imp 1651 89
+ 263 1646
= 127 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1652 1658
imp 1659 89
imp 251 1660
imp 1205 1661
all 1662
all 1663
= 722 1210
imp 1665 89
all 1666
imp 1667 89
+ 1215 112
= 17 1669
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
imp 1668 1674
imp 1675 89
imp 1676 89
imp 1664 1677
imp 1678 89
imp 1679 89
imp 232 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
= 1341 5
imp 1689 89
all 1690
imp 1691 89
= 1285 127
imp 1693 89
all 1694
imp 1695 89
imp 1692 1696
imp 1688 1697
imp 1644 1698
+ 780 1
= 1700 51
imp 1701 89
all 1702
imp 1703 89
= 252 0
imp 1704 1705
imp 1491 1705
= 217 780
imp 1708 89
all 1709
imp 1710 89
= 6 576
v n15
* 5 1713
s 1714
+ 1715 1
= 1716 258
imp 1717 89
all 1718
imp 1719 89
+ 263 1714
= 127 1721
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 1720 1726
imp 1727 89
imp 251 1728
imp 740 1729
all 1730
all 1731
imp 1732 834
imp 1733 89
imp 1734 89
imp 232 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
= 7 780
imp 1744 89
all 1745
imp 1746 89
= 1700 1307
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
imp 1747 1752
imp 1753 89
imp 1754 89
imp 1743 1755
imp 1756 89
imp 1757 89
imp 1712 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1498 1766
imp 1711 1767
imp 1768 89
imp 1707 1769
imp 1770 89
imp 1771 89
imp 1706 1772
imp 1773 89
= 1487 5
imp 1775 89
all 1776
imp 1777 89
= 1341 17
imp 1779 89
all 1780
imp 1781 89
imp 1778 1782
imp 1530 1783
imp 1774 1784
all 1785
+ 1413 1
= 1787 51
imp 1788 89
all 1789
imp 1790 89
imp 1791 1290
imp 1566 1290
= 217 1413
imp 1794 89
all 1795
imp 1796 89
v n16
* 5 1798
s 1799
+ 1800 1
= 1801 258
imp 1802 89
all 1803
imp 1804 89
+ 263 1799
= 127 1806
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 1805 1811
imp 1812 89
imp 251 1813
imp 740 1814
all 1815
all 1816
imp 1817 834
imp 1818 89
imp 1819 89
imp 232 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
= 7 1413
imp 1829 89
all 1830
imp 1831 89
= 1787 1646
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
imp 1832 1837
imp 1838 89
imp 1839 89
imp 1828 1840
imp 1841 89
imp 1842 89
imp 1305 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1577 1851
imp 1797 1852
imp 1853 89
imp 1793 1854
imp 1855 89
imp 1856 89
imp 1792 1857
imp 1858 89
= 1562 5
imp 1860 89
all 1861
imp 1862 89
imp 1863 117
imp 1613 1864
imp 1859 1865
all 1866
all 1867
+ 1306 1
= 1869 51
imp 1870 89
all 1871
imp 1872 89
imp 1873 1290
= 217 1306
imp 1875 89
all 1876
imp 1877 89
v n17
* 5 1879
s 1880
+ 1881 1
= 1882 258
imp 1883 89
all 1884
imp 1885 89
+ 263 1880
= 127 1887
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
imp 1886 1892
imp 1893 89
imp 251 1894
imp 740 1895
all 1896
all 1897
imp 1898 834
imp 1899 89
imp 1900 89
imp 232 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
= 1341 1501
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
imp 1340 1914
imp 1915 89
imp 1916 89
imp 1909 1917
imp 1918 89
imp 1919 89
imp 1305 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
imp 1304 1928
imp 1878 1929
imp 1930 89
imp 1296 1931
imp 1932 89
imp 1933 89
imp 1874 1934
imp 1935 89
imp 1743 1377
imp 1936 1937
all 1938
all 1939
all 1940
spec 1383 569 1449
spec 1941 127 1942
spec 1868 112 1943
spec 1786 17 1944
spec 1699 5 1945
mp 1561 1946 1449
mp 1486 1947 1449
= 1285 5
imp 1949 89
all 1950
imp 1951 89
imp 108 1692
imp 1782 1953
= 1487 17
imp 1955 89
all 1956
imp 1957 89
imp 108 1778
imp 1958 1959
all 1960
spec 125 127 1449
spec 1961 1 1962
spec 1954 5 1963
= 113 112
imp 1965 89
all 1966
imp 1967 89
imp 1572 1290
imp 740 1661
all 1970
all 1971
imp 1972 834
imp 1973 89
imp 1974 89
imp 232 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
= 1487 1067
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
imp 1534 1988
imp 1989 89
imp 1990 89
imp 1983 1991
imp 1992 89
imp 1993 89
imp 1305 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 1300 2002
imp 1581 2003
imp 2004 89
imp 1291 2005
imp 2006 89
imp 2007 89
imp 1969 2008
imp 2009 89
imp 1572 1492
= 1562 917
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 1617 2016
imp 2017 89
imp 2018 89
imp 1530 2019
imp 2020 89
imp 2021 89
imp 1499 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 1581 2030
imp 1498 2031
imp 2032 89
imp 2011 2033
imp 2034 89
imp 2035 89
imp 1493 2036
imp 2037 89
= 128 127
imp 2039 89
all 2040
imp 2041 89
imp 1205 1322
all 2043
all 2044
imp 2045 1677
imp 2046 89
imp 2047 89
imp 232 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2056 1692
imp 2042 2057
imp 2038 2058
imp 1498 2059
imp 1491 1567
= 1700 1414
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
imp 1747 2066
imp 2067 89
imp 2068 89
imp 1613 2069
imp 2070 89
imp 2071 89
imp 1582 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 1498 2080
imp 1577 2081
imp 2082 89
imp 2061 2083
imp 2084 89
imp 2085 89
imp 1568 2086
imp 2087 89
imp 1983 1778
imp 1472 2089
imp 2088 2090
imp 1577 2091
all 2092
imp 1704 1290
= 1787 1307
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 1832 2099
imp 2100 89
imp 2101 89
imp 1743 2102
imp 2103 89
imp 2104 89
imp 1305 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 1577 2113
imp 1711 2114
imp 2115 89
imp 1793 2116
imp 2117 89
imp 2118 89
imp 2094 2119
imp 2120 89
imp 1530 1863
imp 117 2122
imp 2121 2123
imp 1711 2124
all 2125
all 2126
= 1341 1646
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 1340 2132
imp 2133 89
imp 2134 89
imp 1828 2135
imp 2136 89
imp 2137 89
imp 1305 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 1304 2146
imp 1797 2147
imp 2148 89
imp 1296 2149
imp 2150 89
imp 2151 89
imp 1792 2152
imp 2153 89
imp 1613 692
imp 117 2155
imp 2154 2156
imp 1797 2157
all 2158
all 2159
all 2160
spec 1392 252 1449
spec 2161 127 2162
spec 2127 17 2163
spec 2093 17 2164
spec 2060 1 2165
mp 1581 2166 1449
mp 2010 2167 1449
spec 92 17 1449
mp 1968 2168 2169
mp 1465 2170 1449
mp 1952 1964 2171
imp 2045 1224
imp 2173 89
imp 2174 89
imp 232 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 1688 108
imp 2183 2184
= 169 780
imp 2186 89
all 2187
imp 2188 89
imp 2189 1661
all 2190
all 2191
s 576
* 2193 5
s 2194
= 619 2195
imp 2196 89
all 2197
imp 2198 89
* 1 2195
+ 2200 127
= 17 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2199 2206
imp 2207 89
imp 2208 89
imp 2192 2209
imp 2210 89
imp 2211 89
imp 232 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2189 1516
all 2221
all 2222
= 722 2195
imp 2224 89
all 2225
imp 2226 89
+ 2200 112
= 17 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 2227 2233
imp 2234 89
imp 2235 89
imp 2223 2236
imp 2237 89
imp 2238 89
imp 232 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 108
imp 2220 2248
all 2249
imp 1066 1516
all 2251
all 2252
imp 2253 1137
imp 2254 89
imp 2255 89
imp 232 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 1066 1599
all 2265
all 2266
imp 2267 1101
imp 2268 89
imp 2269 89
imp 232 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 108
imp 2264 2279
all 2280
all 2281
= 1341 576
imp 2283 89
all 2284
imp 2285 89
imp 2267 1137
imp 2287 89
imp 2288 89
imp 232 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 1405
all 2298
all 2299
all 2300
imp 1778 2301
spec 1411 252 1449
spec 2302 569 2303
mp 2286 2304 1449
spec 2282 17 2305
spec 2250 1 2306
spec 2185 5 2307
mp 1465 2308 1449
mp 1486 2309 1449
mp 204 2172 2310
mp 1472 1948 2311
mp 132 1449 2312
intro 2313
gen 2314
mp 1467 1468 2315
intro 2316
dne 2317
mp 117 1449 2318
intro 2319
gen 2320
mp 1445 1451 2321
intro 2322
dne 2323
intro 2324
intro 2325
intro 2326
intro 2327
gen 2328
gen 2329
gen 2330
gen 2331
gen 2332
intro 2333
= 169 2193
imp 2335 89
all 2336
imp 2337 89
imp 2338 932
all 2339
all 2340
s 620
* 2342 5
s 2343
= 619 2344
imp 2345 89
all 2346
imp 2347 89
* 1 2344
+ 2349 127
= 17 2350
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
imp 2348 2355
imp 2356 89
imp 2357 89
imp 2341 2358
imp 2359 89
imp 2360 89
imp 232 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2338 1082
all 2370
all 2371
= 722 2344
imp 2373 89
all 2374
imp 2375 89
+ 2349 112
= 17 2377
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 2376 2382
imp 2383 89
imp 2384 89
imp 2372 2385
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
imp 2396 108
imp 2369 2397
all 2398
all 2399
imp 1408 2400
all 2401
imp 236 1082
all 2403
all 2404
= 619 219
imp 2406 89
all 2407
imp 2408 89
+ 224 127
= 17 2410
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 2409 2415
imp 2416 89
imp 2417 89
imp 2405 2418
imp 2419 89
imp 2420 89
imp 232 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 236 830
all 2430
all 2431
imp 2432 1023
imp 2433 89
imp 2434 89
imp 232 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 108
imp 2429 2444
all 2445
all 2446
ind 1408
= 17 1
imp 2449 121
spec 110 5 1449
spec 2450 1 2451
= 1 5
= 1 17
imp 236 932
all 2455
all 2456
imp 2457 1023
imp 2458 89
imp 2459 89
imp 232 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 1035
spec 1037 112 1449
spec 2469 5 2470
mp 2429 2471 1449
refl 5
law 2473
subst 2454 5 51 2472 2474
= 51 1
imp 2405 1023
imp 2477 89
imp 2478 89
imp 232 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 1035
spec 1037 17 1449
spec 2488 1 2489
mp 2443 2490 1449
refl 1
law 2492
subst 2453 1 51 2491 2493
refl 51
law 2495
subst 2476 51 1 2494 2496
subst 2453 51 5 2475 2497
mp 104 2452 2498
intro 2499
intro 2500
gen 2501
gen 2502
mp 2447 2448 2503
imp 1205 1429
all 2505
all 2506
imp 2507 1677
imp 2508 89
imp 2509 89
imp 232 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
* 1 252
= 17 2519
imp 2520 89
imp 2518 2521
imp 2522 89
imp 2523 89
all 2524
s 747
= 169 2526
imp 2527 89
all 2528
imp 2529 89
imp 2530 1429
all 2531
all 2532
s 846
* 2534 5
s 2535
= 722 2536
imp 2537 89
all 2538
imp 2539 89
* 1 2536
+ 2541 112
= 17 2542
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
imp 2540 2547
imp 2548 89
imp 2549 89
imp 2533 2550
imp 2551 89
imp 2552 89
imp 232 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2189 1322
all 2562
all 2563
imp 2564 2236
imp 2565 89
imp 2566 89
imp 232 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
* 1 569
= 5 2576
imp 2577 89
imp 2575 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2561 2583
imp 850 1322
all 2585
all 2586
imp 2587 1051
imp 2588 89
imp 2589 89
imp 232 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 1066 1661
all 2599
all 2600
imp 2601 1101
imp 2602 89
imp 2603 89
imp 232 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
* 1 576
= 5 2613
imp 2614 89
imp 2612 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2598 2620
all 2621
spec 1123 127 1449
spec 2622 17 2623
spec 2584 5 2624
mp 2369 2625 1449
imp 2189 1429
all 2627
all 2628
imp 2629 2236
imp 2630 89
imp 2631 89
imp 232 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 2521
imp 2641 89
imp 2642 89
all 2643
imp 2530 932
all 2645
all 2646
= 619 2536
imp 2648 89
all 2649
imp 2650 89
+ 2541 127
= 17 2652
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
imp 2651 2657
imp 2658 89
imp 2659 89
imp 2647 2660
imp 2661 89
imp 2662 89
imp 232 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
s 780
= 169 2672
imp 2673 89
all 2674
imp 2675 89
imp 2676 1429
all 2677
all 2678
s 2193
* 2680 5
s 2681
= 722 2682
imp 2683 89
all 2684
imp 2685 89
* 1 2682
+ 2687 112
= 17 2688
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 2686 2693
imp 2694 89
imp 2695 89
imp 2679 2696
imp 2697 89
imp 2698 89
imp 232 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
= 169 1413
imp 2708 89
all 2709
imp 2710 89
imp 2711 1322
all 2712
all 2713
* 2526 5
s 2715
= 722 2716
imp 2717 89
all 2718
imp 2719 89
* 1 2716
+ 2721 112
= 17 2722
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2720 2727
imp 2728 89
imp 2729 89
imp 2714 2730
imp 2731 89
imp 2732 89
imp 232 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 2578
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2707 2746
spec 2622 112 2623
spec 2747 5 2748
mp 2671 2749 1449
* 17 576
+ 2751 1
= 2752 112
imp 2753 89
all 2754
imp 2755 89
= 128 2751
imp 2757 89
all 2758
imp 2759 89
* 112 747
= 1285 2761
imp 2762 89
all 2763
imp 2764 89
+ 2761 1
= 2766 5
imp 2767 89
all 2768
imp 2769 89
imp 2770 1952
imp 2765 2771
all 1954
spec 125 112 1449
spec 2773 992 2774
spec 2772 17 2775
= 112 992
= 127 1
imp 2778 1952
spec 110 112 1449
spec 2779 992 2780
mp 2777 2781 1449
mp 2760 2776 2782
+ 992 1
= 2784 112
imp 2785 89
all 2786
imp 2787 89
= 2752 992
imp 2789 89
all 2790
imp 2791 89
= 2766 2751
imp 2793 89
all 2794
imp 2795 89
= 2752 5
imp 2797 89
all 2798
imp 2799 89
imp 2800 2770
imp 2796 2801
* 127 780
+ 2803 1
= 2804 17
imp 2805 89
all 2806
imp 2807 89
= 2804 5
imp 2809 89
all 2810
imp 2811 89
imp 108 2812
imp 2808 2813
all 2814
spec 125 992 1449
spec 2815 2519 2816
spec 2802 17 2817
= 1487 569
imp 2819 89
all 2820
imp 2821 89
= 2766 69
imp 2823 89
all 2824
imp 2825 89
imp 1863 2826
imp 117 2827
= 1285 112
imp 2829 89
all 2830
imp 2831 89
* 252 17
+ 2833 1
= 2834 148
imp 2835 89
all 2836
imp 2837 89
imp 108 2838
imp 2832 2839
all 2840
all 2841
spec 157 5 1449
spec 2842 1 2843
spec 155 569 2844
spec 2828 252 2845
imp 2564 2209
imp 2847 89
imp 2848 89
imp 232 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2711 1661
all 2858
all 2859
+ 620 1
= 2861 2716
imp 2862 89
all 2863
imp 2864 89
+ 2721 252
= 17 2866
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
imp 2865 2871
imp 2872 89
imp 2873 89
imp 2860 2874
imp 2875 89
imp 2876 89
imp 232 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2741 121
imp 2885 2886
= 169 1306
imp 2888 89
all 2889
imp 2890 89
imp 2891 1516
all 2892
all 2893
* 2672 5
s 2895
= 619 2896
imp 2897 89
all 2898
imp 2899 89
* 1 2896
+ 2901 127
= 17 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 2900 2907
imp 2908 89
imp 2909 89
imp 2894 2910
imp 2911 89
imp 2912 89
imp 232 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2891 1661
all 2922
all 2923
= 722 2896
imp 2925 89
all 2926
imp 2927 89
+ 2901 112
= 17 2929
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2928 2934
imp 2935 89
imp 2936 89
imp 2924 2937
imp 2938 89
imp 2939 89
imp 232 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 108
imp 2921 2949
all 2950
spec 2951 5 1449
spec 2887 1 2952
mp 2857 2953 1449
mp 2640 2954 1449
mp 108 2846 2955
mp 2822 2956 1449
mp 2792 2818 2957
= 2519 17
= 992 1
imp 2960 2800
spec 110 2519 1449
spec 2961 17 2962
= 1 112
refl 17
law 2965
subst 2964 17 2519 1449 2966
mp 2959 2963 2967
mp 2788 2958 2968
mp 2756 2783 2969
intro 2970
mp 2520 1449 1449
intro 2972
intro 2973
mp 2641 1449 2974
intro 2975
dne 2976
mp 2520 2971 2977
intro 2978
mp 2640 1449 1449
intro 2980
intro 2981
mp 2641 1449 2982
intro 2983
dne 2984
mp 2640 2979 2985
intro 2986
mp 2642 2987 1449
mp 132 1449 2988
intro 2989
gen 2990
mp 2644 2750 2991
intro 2992
dne 2993
intro 2994
mp 2522 1449 2974
intro 2996
dne 2997
mp 2520 2995 2998
intro 2999
mp 2518 1449 1449
intro 3001
intro 3002
mp 2522 1449 3003
intro 3004
dne 3005
mp 2518 3000 3006
intro 3007
mp 2523 3008 1449
mp 117 1449 3009
intro 3010
gen 3011
mp 2525 2626 3012
intro 3013
dne 3014
intro 3015
intro 3016
gen 3017
gen 3018
intro 3019
gen 3020
mp 2402 2504 3021
intro 3022
gen 3023
gen 3024
mp 1412 2334 3025
intro 3026
imp 1295 89
imp 1572 191
imp 1289 191
imp 916 1994
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 1300 3038
imp 1581 3039
imp 3040 89
imp 3030 3041
imp 3042 89
imp 3043 89
imp 3029 3044
imp 3045 89
imp 3046 3038
imp 1300 3047
imp 1581 3048
imp 1491 191
= 128 917
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
imp 950 3055
imp 3056 89
imp 3057 89
imp 1530 3058
imp 3059 89
imp 3060 89
imp 916 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 905 3069
imp 1498 3070
imp 3071 89
imp 915 3072
imp 3073 89
imp 3074 89
imp 3050 3075
imp 3076 89
imp 3077 3069
imp 905 3078
imp 1498 3079
all 3080
spec 982 127 1449
spec 3081 112 3082
spec 3049 17 3083
mp 1300 3084 1449
imp 1952 89
= 7 252
imp 3087 89
all 3088
imp 3089 89
imp 3086 3090
spec 616 112 1449
spec 3091 51 3092
mp 3028 3093 1449
mp 1304 3085 3094
mp 1368 3095 1449
= 1341 112
imp 3097 89
all 3098
imp 3099 89
+ 815 1
= 3101 112
imp 3102 89
all 3103
imp 3104 89
* 17 747
= 1487 3106
imp 3107 89
all 3108
imp 3109 89
+ 3106 1
= 3111 5
imp 3112 89
all 3113
imp 3114 89
imp 3115 1778
imp 3110 3116
= 1562 17
imp 3118 89
all 3119
imp 3120 89
imp 108 1863
imp 3121 3122
all 3123
spec 125 252 1449
spec 3124 2576 3125
spec 3117 17 3126
mp 1345 3127 1449
= 2861 1210
imp 3129 89
all 3130
imp 3131 89
+ 1215 252
= 17 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3132 3138
imp 3139 89
imp 3140 89
imp 2045 3141
imp 3142 89
imp 3143 89
imp 232 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
* 112 780
s 3153
+ 3154 1
= 3155 859
imp 3156 89
all 3157
imp 3158 89
+ 864 3153
= 17 3160
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
imp 3159 3165
imp 3166 89
imp 3167 89
imp 2587 3168
imp 3169 89
imp 3170 89
imp 232 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
= 169 127
imp 3180 89
all 3181
imp 3182 89
= 289 576
imp 3184 89
all 3185
imp 3186 89
= 289 747
imp 3188 89
all 3189
imp 3190 89
= 722 252
imp 3192 89
all 3193
imp 3194 89
imp 2338 1661
all 3196
all 3197
* 127 1413
s 3199
+ 3200 1
= 3201 2344
imp 3202 89
all 3203
imp 3204 89
+ 2349 3199
= 17 3206
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 3205 3211
imp 3212 89
imp 3213 89
imp 3198 3214
imp 3215 89
imp 3216 89
imp 232 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 2192 2236
imp 3226 89
imp 3227 89
imp 232 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 3115
imp 3225 3237
imp 3195 3238
imp 3191 3239
= 289 780
imp 3241 89
all 3242
imp 3243 89
= 619 569
imp 3245 89
all 3246
imp 3247 89
imp 2530 1516
all 3249
all 3250
imp 3251 2660
imp 3252 89
imp 3253 89
imp 232 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 2711 1516
all 3263
all 3264
imp 3265 2730
imp 3266 89
imp 3267 89
imp 232 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 108
imp 3262 3277
imp 3248 3278
imp 3244 3279
all 3280
= 289 1413
imp 3282 89
all 3283
imp 3284 89
= 2861 112
imp 3286 89
all 3287
imp 3288 89
imp 2676 1599
all 3290
all 3291
= 619 2682
imp 3293 89
all 3294
imp 3295 89
+ 2687 127
= 17 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3296 3302
imp 3303 89
imp 3304 89
imp 3292 3305
imp 3306 89
imp 3307 89
imp 232 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3316 2279
imp 3289 3317
imp 3285 3318
all 3319
all 3320
= 289 1306
imp 3322 89
all 3323
imp 3324 89
imp 1205 1729
all 3326
all 3327
imp 3328 1224
imp 3329 89
imp 3330 89
imp 232 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 1066 1729
all 3340
all 3341
imp 3342 1101
imp 3343 89
imp 3344 89
imp 232 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 108
imp 3339 3354
imp 132 3355
imp 3325 3356
all 3357
all 3358
all 3359
spec 1274 569 1449
spec 3360 6 3361
spec 3321 112 3362
spec 3281 2576 3363
spec 3240 17 3364
= 289 216
imp 3366 89
all 3367
imp 3368 89
= 217 5
imp 3370 89
all 3371
imp 3372 89
imp 3373 302
imp 3369 3374
imp 108 302
imp 298 3376
all 3377
spec 125 51 1449
spec 3378 216 3379
spec 3375 569 3380
spec 102 51 1449
mp 3369 3381 3382
mp 1498 3383 1449
mp 3187 3365 3384
= 8 252
imp 3386 89
all 3387
imp 3388 89
= 1 168
refl 6
law 3391
subst 3390 6 127 1449 3392
subst 3389 127 6 3393 1449
mp 3183 3385 3394
* 112 1413
s 3396
+ 3397 1
= 3398 2344
imp 3399 89
all 3400
imp 3401 89
+ 2349 3396
= 17 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 3402 3408
imp 3409 89
imp 3410 89
imp 3198 3411
imp 3412 89
imp 3413 89
imp 232 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 2612 3422
imp 850 1516
all 3424
all 3425
* 112 1306
s 3427
+ 3428 1
= 3429 859
imp 3430 89
all 3431
imp 3432 89
+ 864 3427
= 17 3434
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 3433 3439
imp 3440 89
imp 3441 89
imp 3426 3442
imp 3443 89
imp 3444 89
imp 232 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 1530 3453
all 3454
spec 887 569 1449
spec 3455 5 3456
spec 3423 1 3457
mp 1336 3458 1449
mp 3179 3395 3459
mp 3152 3460 1449
mp 3105 3128 3461
intro 3462
mp 1345 1449 1449
intro 3464
intro 3465
mp 1347 1449 3466
intro 3467
dne 3468
mp 1345 3463 3469
intro 3470
mp 1340 1449 1449
intro 3472
intro 3473
mp 1347 1449 3474
intro 3475
dne 3476
mp 1340 3471 3477
intro 3478
mp 1348 1449 1449
intro 3480
intro 3481
mp 1350 1449 3482
intro 3483
dne 3484
mp 1348 3479 3485
intro 3486
mp 1336 1449 1449
intro 3488
intro 3489
mp 1350 1449 3490
intro 3491
dne 3492
mp 1336 3487 3493
intro 3494
mp 1351 1449 1449
intro 3496
intro 3497
mp 1353 1449 3498
intro 3499
dne 3500
mp 1351 3495 3501
intro 3502
mp 1305 1449 1449
intro 3504
intro 3505
mp 1353 1449 3506
intro 3507
dne 3508
mp 1305 3503 3509
intro 3510
mp 1354 3511 1449
mp 3100 1449 3512
intro 3513
gen 3514
mp 1356 1449 3515
intro 3516
dne 3517
mp 1472 1449 3518
intro 3519
gen 3520
mp 1359 3096 3521
intro 3522
dne 3523
mp 692 1449 3524
intro 3525
imp 302 1952
imp 1289 3527
spec 2773 51 2774
spec 3528 1 3529
mp 1295 3530 1449
imp 1465 302
imp 1336 302
all 3533
spec 1261 127 1449
spec 3375 127 3380
mp 3369 3536 3382
mp 1300 3537 1449
mp 1266 3535 3538
spec 3534 5 3539
spec 3532 1 3540
mp 946 3541 1449
mp 302 3531 3542
mp 692 1449 3543
intro 3544
mp 3028 3526 3545
intro 3546
dne 3547
intro 3548
intro 3549
intro 3550
intro 3551
gen 3552
gen 3553
gen 3554
gen 3555
gen 3556
mp 1393 3027 3557
intro 3558
imp 797 89
= 722 5
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
imp 3565 337
spec 896 5 1449
spec 3566 17 3567
spec 181 1 1449
imp 1952 186
imp 568 3570
= 722 17
imp 3572 89
all 3573
imp 3574 89
imp 108 3564
imp 3575 3576
all 3577
spec 125 193 1449
spec 3578 112 3579
spec 3571 1 3580
imp 1499 1994
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 1300 3589
imp 1581 3590
imp 3591 89
imp 1494 3592
imp 3593 89
imp 3594 89
imp 2011 3595
imp 3596 89
= 722 127
imp 3598 89
all 3599
imp 3600 89
imp 1465 3090
imp 3601 3602
imp 3597 3603
imp 1582 2022
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 1581 3612
imp 1498 3613
imp 3614 89
imp 1573 3615
imp 3616 89
imp 3617 89
imp 2061 3618
imp 3619 89
imp 1336 1340
imp 568 3621
imp 3620 3622
all 3623
imp 1491 1290
imp 1305 2072
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 1498 3633
imp 1577 3634
imp 3635 89
imp 3625 3636
imp 3637 89
imp 3638 89
imp 1793 3639
imp 3640 89
imp 1983 1534
imp 797 3642
imp 3641 3643
all 3644
all 3645
= 1341 1307
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
imp 1340 3651
imp 3652 89
imp 3653 89
imp 1743 3654
imp 3655 89
imp 3656 89
imp 1305 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 1304 3665
imp 1711 3666
imp 3667 89
imp 1296 3668
imp 3669 89
imp 3670 89
imp 2094 3671
imp 3672 89
imp 1530 950
imp 797 3674
imp 3673 3675
all 3676
all 3677
all 3678
spec 1375 127 1449
spec 3679 112 3680
spec 3646 17 3681
spec 3624 5 3682
spec 3604 1 3683
mp 1368 3684 1449
mp 797 3685 1449
mp 946 3686 1449
mp 950 3581 3687
mp 692 3688 1449
mp 180 3569 3689
intro 3690
mp 3560 3568 3691
intro 3692
intro 3693
intro 3694
gen 3695
gen 3696
gen 3697
gen 3698
gen 3699
mp 1384 3559 3700
intro 3701
imp 1289 89
= 722 569
imp 3704 89
all 3705
imp 3706 89
= 722 6
imp 3708 89
all 3709
imp 3710 89
= 619 168
imp 3712 89
all 3713
imp 3714 89
= 619 5
imp 3716 89
all 3717
imp 3718 89
imp 186 3719
imp 3715 3720
= 2861 17
imp 3722 89
all 3723
imp 3724 89
= 2861 5
imp 3726 89
all 3727
imp 3728 89
imp 108 3729
imp 3725 3730
all 3731
spec 125 168 1449
spec 3732 193 3733
spec 3721 252 3734
= 619 6
imp 3736 89
all 3737
imp 3738 89
imp 692 3739
spec 175 17 1449
spec 3740 1 3741
= 128 17
imp 3743 89
all 3744
imp 3745 89
+ 846 1
= 3747 2195
imp 3748 89
all 3749
imp 3750 89
+ 2200 569
= 17 3752
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
imp 3751 3757
imp 3758 89
imp 3759 89
imp 2192 3760
imp 3761 89
imp 3762 89
imp 232 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 2612 692
imp 3771 3772
imp 2832 3773
imp 3191 3774
= 1341 127
imp 3776 89
all 3777
imp 3778 89
= 619 2716
imp 3780 89
all 3781
imp 3782 89
+ 2721 127
= 17 3784
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
imp 3783 3789
imp 3790 89
imp 3791 89
imp 3265 3792
imp 3793 89
imp 3794 89
imp 232 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 1205 1516
all 3804
all 3805
imp 3806 1677
imp 3807 89
imp 3808 89
imp 232 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 108
imp 3803 3818
imp 3779 3819
imp 3244 3820
all 3821
= 1487 112
imp 3823 89
all 3824
imp 3825 89
imp 2891 1599
all 3827
all 3828
imp 3829 2910
imp 3830 89
imp 3831 89
imp 232 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3840 2279
imp 3826 3841
imp 3285 3842
all 3843
all 3844
spec 3360 112 3361
spec 3845 5 3846
spec 3822 17 3847
spec 3775 1 3848
mp 3187 3849 3384
= 2861 6
imp 3851 89
all 3852
imp 3853 89
imp 3854 1952
spec 325 112 1449
spec 3855 5 3856
subst 3729 127 6 3393 1449
mp 3715 3857 3858
mp 3746 3850 3859
mp 3152 3860 1449
mp 1336 3861 1449
mp 121 3742 3862
mp 3711 3735 3863
mp 1340 3864 1449
intro 3865
mp 1345 3866 3469
intro 3867
mp 1340 3868 3477
intro 3869
mp 1348 3870 3485
intro 3871
mp 1336 3872 3493
intro 3873
mp 1351 3874 3501
intro 3875
mp 1305 3876 3509
intro 3877
mp 1354 3878 1449
mp 3707 1449 3879
intro 3880
gen 3881
mp 1356 1449 3882
intro 3883
dne 3884
mp 568 1449 3885
intro 3886
gen 3887
mp 1359 3096 3888
intro 3889
dne 3890
intro 3891
imp 1692 89
imp 3893 1340
spec 616 127 1449
spec 3894 51 3895
mp 3703 3896 1449
mp 1300 3892 3897
mp 950 1449 3898
intro 3899
= 169 17
imp 3901 89
all 3902
imp 3903 89
spec 181 5 1449
imp 692 3564
imp 3601 3906
= 619 17
imp 3908 89
all 3909
imp 3910 89
imp 108 3719
imp 3911 3912
all 3913
spec 125 6 1449
spec 3914 17 3915
spec 3907 5 3916
mp 797 3917 1449
imp 3046 191
imp 1289 3919
imp 3077 191
imp 914 3921
all 3922
spec 1279 127 1449
spec 3923 112 3924
spec 3920 17 3925
mp 1295 3926 1449
mp 1368 3927 1449
subst 2964 17 0 3928 2966
spec 97 5 1449
subst 337 0 17 3929 3930
mp 117 3918 3931
mp 3904 3905 3932
intro 3933
dne 3934
mp 950 1449 3935
intro 3936
mp 3028 3900 3937
intro 3938
dne 3939
mp 950 1449 3940
intro 3941
imp 1572 3919
imp 1491 3921
all 3944
spec 1283 127 1449
spec 3945 112 3946
spec 3943 17 3947
mp 1289 3948 1449
mp 1368 3949 1449
subst 2964 17 0 3950 2966
subst 337 0 17 3951 3930
mp 117 3918 3952
mp 3904 3905 3953
intro 3954
dne 3955
mp 950 1449 3956
intro 3957
mp 3703 3942 3958
intro 3959
dne 3960
intro 3961
intro 3962
intro 3963
gen 3964
gen 3965
gen 3966
gen 3967
gen 3968
mp 1376 3702 3969
intro 3970
mp 910 1449 1449
intro 3972
intro 3973
mp 976 1449 3974
intro 3975
dne 3976
mp 909 3977 1449
intro 3978
intro 3979
gen 3980
gen 3981
gen 3982
mp 1284 3971 3983
intro 3984
mp 974 1449 1449
intro 3986
intro 3987
mp 976 1449 3988
intro 3989
dne 3990
mp 915 1449 1449
intro 3992
intro 3993
mp 973 3991 3994
intro 3995
dne 3996
mp 914 3997 1449
intro 3998
intro 3999
gen 4000
gen 4001
gen 4002
mp 1280 3985 4003
intro 4004
= 311 5
imp 4006 89
all 4007
imp 4008 89
imp 192 121
imp 4009 4010
spec 990 5 1449
spec 4011 1 4012
= 2861 2195
imp 4014 89
all 4015
imp 4016 89
+ 2200 252
= 17 4018
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
imp 4017 4023
imp 4024 89
imp 4025 89
imp 2629 4026
imp 4027 89
imp 4028 89
imp 232 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 2518 4009
imp 4037 4038
imp 1696 4039
= 1341 252
imp 4041 89
all 4042
imp 4043 89
imp 2714 3792
imp 4045 89
imp 4046 89
imp 232 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 2575 987
imp 4055 4056
imp 4044 4057
all 4058
imp 2924 2910
imp 4060 89
imp 4061 89
imp 232 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 2612 987
imp 4070 4071
imp 3826 4072
all 4073
all 4074
imp 3806 1224
imp 4076 89
imp 4077 89
imp 232 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 2253 1101
imp 4087 89
imp 4088 89
imp 232 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 987
imp 4086 4098
imp 132 4099
all 4100
all 4101
all 4102
spec 1256 127 1449
spec 4103 112 4104
spec 4075 17 4105
spec 4059 5 4106
spec 4040 1 4107
mp 132 4108 1449
mp 1235 4109 1449
mp 1249 4110 1449
mp 987 4013 4111
= 0 1
imp 4113 89
imp 302 4114
spec 189 0 1449
spec 4115 1 4116
imp 2518 302
mp 1266 3535 1449
spec 3534 17 4119
spec 4118 1 4120
mp 1249 4121 1449
mp 302 4117 4122
subst 2453 1 0 1449 2493
mp 4113 4123 4124
intro 4125
mp 192 4112 4126
intro 4127
intro 4128
intro 4129
intro 4130
gen 4131
gen 4132
gen 4133
gen 4134
gen 4135
mp 1275 4005 4136
intro 4137
imp 1062 302
all 4139
imp 1259 4140
all 4141
imp 1034 302
all 4143
ind 1259
imp 2443 1035
spec 1037 5 1449
spec 4146 1 4147
mp 1034 4148 1449
subst 2453 1 51 4149 2493
spec 92 51 1449
subst 302 51 1 4150 4151
intro 4152
gen 4153
mp 4144 4145 4154
imp 1208 1677
imp 4156 89
imp 4157 89
imp 232 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
* 1 127
= 5 4167
imp 4168 89
imp 4166 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 2396 4174
imp 850 932
all 4176
all 4177
imp 4178 1051
imp 4179 89
imp 4180 89
imp 232 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
= 5 2519
imp 4190 89
imp 1465 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4189 4196
all 4197
spec 1123 17 1449
spec 4198 5 4199
spec 4175 1 4200
mp 1062 4201 1449
mp 1114 1449 1449
intro 4203
intro 4204
mp 1116 1449 4205
intro 4206
dne 4207
subst 2454 5 1113 4208 2474
spec 309 1 1449
spec 308 112 4210
imp 4166 302
spec 4212 1 1449
mp 1112 1449 1449
intro 4214
intro 4215
mp 1116 1449 4216
intro 4217
dne 4218
mp 1112 4213 4219
mp 302 4211 4220
mp 417 4221 1449
subst 302 1113 5 4209 4222
mp 298 1449 4223
intro 4224
gen 4225
mp 1119 4202 4226
intro 4227
dne 4228
intro 4229
gen 4230
intro 4231
gen 4232
mp 4142 4155 4233
intro 4234
gen 4235
mp 1262 4138 4236
intro 4237
imp 1983 89
all 4239
imp 4240 89
spec 892 252 1449
spec 4241 1 4242
* 127 1
= 4244 112
imp 4245 89
all 4246
imp 4247 89
* 252 1
= 4249 5
imp 4250 89
all 4251
imp 4252 89
imp 2564 4026
imp 4254 89
imp 4255 89
imp 232 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
* 569 112
s 4265
+ 4266 1
= 4267 2195
imp 4268 89
all 4269
imp 4270 89
+ 2200 4265
= 17 4272
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 4271 4277
imp 4278 89
imp 4279 89
imp 2564 4280
imp 4281 89
imp 4282 89
imp 232 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
* 576 127
s 4292
+ 4293 1
= 4294 2716
imp 4295 89
all 4296
imp 4297 89
+ 2721 4292
= 17 4299
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
imp 4298 4304
imp 4305 89
imp 4306 89
imp 2860 4307
imp 4308 89
imp 4309 89
imp 232 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 2860 2730
imp 4319 89
imp 4320 89
imp 232 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
* 127 5
= 4330 1
imp 4329 4331
imp 4318 4332
imp 2894 2937
imp 4334 89
imp 4335 89
imp 232 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 104
imp 2921 4345
all 4346
imp 2278 104
imp 2297 4348
all 4349
all 4350
spec 1153 569 1449
spec 4351 127 4352
spec 4347 311 4353
spec 4333 17 4354
imp 568 1661
all 4356
all 4357
* 356 5
s 4359
= 4294 4360
imp 4361 89
all 4362
imp 4363 89
* 1 4360
+ 4365 4292
= 17 4366
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
imp 4364 4371
imp 4372 89
imp 4373 89
imp 4358 4374
imp 4375 89
imp 4376 89
imp 232 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
+ 1306 576
= 169 4386
imp 4387 89
all 4388
imp 4389 89
imp 4390 1661
all 4391
all 4392
* 576 112
s 4394
+ 4395 1
+ 780 252
s 4397
* 4398 5
s 4399
= 4396 4400
imp 4401 89
all 4402
imp 4403 89
* 1 4400
+ 4405 4394
= 17 4406
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
imp 4404 4411
imp 4412 89
imp 4413 89
imp 4393 4414
imp 4415 89
imp 4416 89
imp 232 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 2612 4425
+ 1645 569
= 169 4427
imp 4428 89
all 4429
imp 4430 89
imp 4431 1516
all 4432
all 4433
* 747 112
s 4435
+ 4436 1
+ 1413 127
s 4438
* 4439 5
s 4440
= 4437 4441
imp 4442 89
all 4443
imp 4444 89
* 1 4441
+ 4446 4435
= 17 4447
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
imp 4445 4452
imp 4453 89
imp 4454 89
imp 4434 4455
imp 4456 89
imp 4457 89
imp 232 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 1530 4466
all 4467
= 3747 2716
imp 4469 89
all 4470
imp 4471 89
+ 2721 569
= 17 4473
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
imp 4472 4478
imp 4479 89
imp 4480 89
imp 2714 4481
imp 4482 89
imp 4483 89
imp 232 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
+ 1500 569
= 169 4493
imp 4494 89
all 4495
imp 4496 89
imp 4497 1599
all 4498
all 4499
+ 1306 127
s 4501
* 4502 5
s 4503
= 1165 4504
imp 4505 89
all 4506
imp 4507 89
* 1 4504
+ 4509 1163
= 17 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 4508 4515
imp 4516 89
imp 4517 89
imp 4500 4518
imp 4519 89
imp 4520 89
imp 232 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 1613 4529
all 4530
all 4531
imp 2948 4532
imp 1159 1729
all 4534
all 4535
imp 4536 1183
imp 4537 89
imp 4538 89
imp 232 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 1743 4547
all 4548
all 4549
imp 1530 4550
all 4551
spec 1200 569 1449
spec 4552 252 4553
spec 4533 112 4554
mp 4492 4555 1449
spec 4468 5 4556
spec 4426 1 4557
mp 1336 4558 1449
subst 4385 532 127 1449 4559
mp 4291 4355 4560
mp 4264 4561 1449
= 311 311
= 4244 4330
imp 4564 89
spec 4565 1 1449
refl 311
law 4567
mp 4563 4566 4568
intro 4569
subst 4253 311 17 4562 4570
mp 4248 1449 4571
intro 4572
gen 4573
mp 1447 4243 4574
intro 4575
dne 4576
mp 315 1449 4577
intro 4578
gen 4579
mp 131 1449 4580
intro 4581
dne 4582
intro 4583
intro 4584
intro 4585
gen 4586
gen 4587
gen 4588
gen 4589
gen 4590
mp 1257 4238 4591
intro 4592
+ 747 846
= 169 4594
imp 4595 89
all 4596
imp 4597 89
imp 4598 932
all 4599
all 4600
+ 569 618
s 4602
* 4603 5
s 4604
= 1165 4605
imp 4606 89
all 4607
imp 4608 89
* 1 4605
+ 4610 1163
= 17 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4609 4616
imp 4617 89
imp 4618 89
imp 4601 4619
imp 4620 89
imp 4621 89
imp 232 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4189 4630
all 4631
imp 1196 4632
all 4633
+ 576 0
= 169 4635
imp 4636 89
all 4637
imp 4638 89
imp 4639 1082
all 4640
all 4641
* 127 112
s 4643
+ 4644 1
+ 252 0
s 4646
* 4647 5
s 4648
= 4645 4649
imp 4650 89
all 4651
imp 4652 89
* 1 4649
+ 4654 4643
= 17 4655
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
imp 4653 4660
imp 4661 89
imp 4662 89
imp 4642 4663
imp 4664 89
imp 4665 89
imp 232 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 2487 4674
all 4675
ind 1196
+ 747 0
= 169 4678
imp 4679 89
all 4680
imp 4681 89
imp 4682 932
all 4683
all 4684
+ 569 0
s 4686
* 4687 5
s 4688
= 722 4689
imp 4690 89
all 4691
imp 4692 89
* 1 4689
+ 4694 112
= 17 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
imp 4693 4700
imp 4701 89
imp 4702 89
imp 4685 4703
imp 4704 89
imp 4705 89
imp 232 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
= 1 69
= 70 17
spec 2469 1 2470
mp 2487 4717 1449
subst 2453 1 51 4718 2493
spec 53 5 1449
subst 4716 51 1 4719 4720
refl 59
law 4722
subst 4715 59 5 4721 4723
imp 568 932
all 4725
all 4726
= 2861 4360
imp 4728 89
all 4729
imp 4730 89
+ 4365 252
= 17 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 4731 4737
imp 4738 89
imp 4739 89
imp 4727 4740
imp 4741 89
imp 4742 89
imp 232 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
+ 17 0
+ 112 0
= 1 4753
add0 17
law 4755
refl 4752
law 4757
subst 4754 4752 17 4756 4758
subst 4751 17 4752 4759 1449
subst 4714 5 59 4724 4760
intro 4761
gen 4762
mp 4676 4677 4763
imp 2338 1429
all 4765
all 4766
imp 4767 2385
imp 4768 89
imp 4769 89
imp 232 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 2056 2578
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4778 4783
spec 2622 5 2623
spec 4784 1 4785
mp 4189 4786 1449
+ 780 2193
= 169 4788
imp 4789 89
all 4790
imp 4791 89
imp 4792 1429
all 4793
all 4794
* 569 127
s 4796
+ 4797 1
+ 576 620
s 4799
* 4800 5
s 4801
= 4798 4802
imp 4803 89
all 4804
imp 4805 89
* 1 4802
+ 4807 4796
= 17 4808
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 4806 4813
imp 4814 89
imp 4815 89
imp 4795 4816
imp 4817 89
imp 4818 89
imp 232 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
+ 1413 2526
= 169 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 1322
all 4833
all 4834
s 4594
* 4836 5
s 4837
= 722 4838
imp 4839 89
all 4840
imp 4841 89
* 1 4838
+ 4843 112
= 17 4844
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
imp 4842 4849
imp 4850 89
imp 4851 89
imp 4835 4852
imp 4853 89
imp 4854 89
imp 232 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
* 311 252
* 4330 569
= 4865 1
* 112 2519
* 127 992
= 4868 4244
subst 2454 5 2519 1449 2474
refl 4867
law 4871
subst 4869 2519 5 4870 4872
* 1 854
= 1 4868
= 4868 1
* 1113 252
* 5 127
* 4878 1
* 5 4244
= 4879 4880
spec 86 1 1449
spec 85 112 4882
spec 4881 252 4883
= 4865 2576
= 4244 4167
spec 66 112 1449
spec 4886 1 4887
refl 4864
law 4889
subst 4885 311 1113 4888 4890
= 1 4865
* 4330 1
* 127 59
= 4893 4894
* 252 5
* 4896 1
* 252 59
= 4897 4898
all 4899
spec 86 112 1449
spec 4900 1 4901
spec 4895 252 4902
subst 4892 4864 4867 4903 4890
subst 4876 4864 4877 4891 4904
subst 4876 4877 4874 4884 4905
subst 4875 4867 4874 4906 4872
subst 4866 4877 4874 4884 4891
subst 4866 4874 4867 4907 4908
subst 4866 4867 148 4873 4909
imp 568 1322
all 4911
all 4912
* 4292 780
s 4914
+ 4915 1
= 4916 4360
imp 4917 89
all 4918
imp 4919 89
+ 4365 4914
= 17 4921
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
imp 4920 4926
imp 4927 89
imp 4928 89
imp 4913 4929
imp 4930 89
imp 4931 89
imp 232 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
s 133
+ 127 168
+ 252 112
s 4943
= 4944 1
+ 17 127
+ 51 4946
+ 252 356
= 1 4948
= 4948 1
+ 51 17
+ 127 4951
+ 51 112
+ 252 4953
= 4954 1
+ 51 133
+ 51 4943
= 4957 289
+ 1 252
= 1285 4959
spec 15 127 1449
spec 4960 17 4961
refl 4956
law 4963
subst 4958 133 4946 4962 4964
+ 252 289
+ 51 1285
= 4966 4967
+ 569 8
+ 5 1341
= 4969 4970
all 4971
spec 34 127 1449
spec 4972 51 4973
spec 4968 17 4974
subst 4955 4956 4947 4965 4975
= 4948 1285
= 356 1
+ 17 51
+ 1 112
= 113 4980
spec 15 17 1449
spec 4981 51 4982
+ 112 51
= 1 4984
= 4984 1
s 4752
s 4753
= 4988 193
refl 4987
law 4990
subst 4989 4752 17 4756 4991
addS 17 0
law 4993
subst 4986 4987 168 4992 4994
refl 4979
law 4996
subst 4985 4979 168 4995 4997
subst 4978 4979 4951 4983 4998
refl 4942
law 5000
subst 4977 168 4951 4999 5001
subst 4950 4952 4947 4976 5002
subst 4949 4942 4947 5003 5001
+ 4946 51
+ 112 252
+ 5006 51
= 5007 1
+ 51 127
+ 17 5009
+ 112 289
+ 51 113
= 5011 5012
+ 127 8
+ 5 128
= 5014 5015
all 5016
spec 34 17 1449
spec 5017 51 5018
spec 5013 127 5019
+ 127 51
+ 17 5021
+ 252 51
+ 112 5023
= 5024 113
spec 4960 51 4961
refl 5022
law 5027
subst 5025 5021 5009 5026 5028
+ 5006 1
+ 112 1285
= 5030 5031
+ 127 5
+ 5033 1
= 5034 5014
all 5035
spec 23 17 1449
spec 5036 127 5037
spec 5032 51 5038
subst 5008 5022 5010 5029 5039
subst 5008 5010 4947 5020 5040
s 4946
= 1 5007
+ 4946 0
s 5044
+ 5006 0
s 5046
= 5047 193
add0 4946
law 5049
refl 5045
law 5051
subst 5048 5044 4946 5050 5052
addS 4946 0
law 5054
subst 5008 5045 5042 5053 5055
refl 5005
law 5057
subst 5043 5005 5042 5056 5058
= 4944 193
refl 4941
law 5061
subst 5060 133 4946 4962 5062
subst 4945 5042 5005 5059 5063
subst 4945 5005 4947 5041 5064
subst 4945 4947 4942 5004 5065
+ 780 576
= 169 5067
imp 5068 89
all 5069
imp 5070 89
imp 5071 1429
all 5072
all 5073
+ 576 252
s 5075
* 5076 5
s 5077
= 4267 5078
imp 5079 89
all 5080
imp 5081 89
* 1 5078
+ 5083 4265
= 17 5084
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
imp 5082 5089
imp 5090 89
imp 5091 89
imp 5074 5092
imp 5093 89
imp 5094 89
imp 232 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
+ 1413 747
= 169 5104
imp 5105 89
all 5106
imp 5107 89
imp 5108 1322
all 5109
all 5110
s 1155
* 5112 5
s 5113
= 722 5114
imp 5115 89
all 5116
imp 5117 89
* 1 5114
+ 5119 112
= 17 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
imp 5118 5125
imp 5126 89
imp 5127 89
imp 5111 5128
imp 5129 89
imp 5130 89
imp 232 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
s 5104
= 169 5140
imp 5141 89
all 5142
imp 5143 89
imp 5144 1322
all 5145
all 5146
s 5112
* 5148 5
s 5149
= 3155 5150
imp 5151 89
all 5152
imp 5153 89
* 1 5150
+ 5155 3153
= 17 5156
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
imp 5154 5161
imp 5162 89
imp 5163 89
imp 5147 5164
imp 5165 89
imp 5166 89
imp 232 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 5139 5175
imp 850 1661
all 5177
all 5178
= 3398 859
imp 5180 89
all 5181
imp 5182 89
+ 864 3396
= 17 5184
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
imp 5183 5189
imp 5190 89
imp 5191 89
imp 5179 5192
imp 5193 89
imp 5194 89
imp 232 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 1983 5203
all 5204
spec 887 252 1449
spec 5205 133 5206
spec 5176 311 5207
= 4396 5114
imp 5209 89
all 5210
imp 5211 89
+ 5119 4394
= 17 5213
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
imp 5212 5218
imp 5219 89
imp 5220 89
imp 5111 5221
imp 5222 89
imp 5223 89
imp 232 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 2056 5232
spec 5233 1 1449
mp 1465 5234 1449
mp 5103 5208 5235
subst 4940 4941 4942 5066 5236
subst 4863 4864 148 4910 5237
intro 5238
mp 4190 1449 1449
intro 5240
intro 5241
mp 4192 1449 5242
intro 5243
dne 5244
mp 4190 5239 5245
intro 5246
mp 1465 1449 1449
intro 5248
intro 5249
mp 4192 1449 5250
intro 5251
dne 5252
mp 1465 5247 5253
intro 5254
mp 4193 5255 1449
mp 4827 1449 5256
intro 5257
gen 5258
mp 4195 4787 5259
intro 5260
dne 5261
intro 5262
gen 5263
intro 5264
gen 5265
mp 4634 4764 5266
intro 5267
gen 5268
gen 5269
gen 5270
mp 1201 4593 5271
intro 5272
imp 2372 2358
imp 5274 89
imp 5275 89
imp 232 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 2396 104
imp 5284 5285
all 5286
all 5287
imp 1152 5288
all 5289
imp 2432 2418
imp 5291 89
imp 5292 89
imp 232 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 2443 104
imp 5301 5302
all 5303
all 5304
ind 1152
spec 2488 5 2489
mp 5301 5307 1449
subst 2449 51 1 2494 5308
intro 5309
intro 5310
gen 5311
gen 5312
mp 5305 5306 5313
= 17 4167
imp 5315 89
imp 4166 5316
imp 5317 89
imp 5318 89
all 5319
imp 2647 2550
imp 5321 89
imp 5322 89
imp 232 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 2640 4191
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 5331 5336
imp 850 1429
all 5338
all 5339
imp 5340 1051
imp 5341 89
imp 5342 89
imp 232 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 1475 1101
imp 5352 89
imp 5353 89
imp 232 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 5362 2578
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5351 5367
all 5368
spec 1123 112 1449
spec 5369 17 5370
spec 5337 5 5371
mp 5284 5372 1449
= 112 17
* 17 569
= 5375 1
subst 2964 17 2519 2977 2966
= 5375 2576
imp 2629 2209
imp 5379 89
imp 5380 89
imp 232 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 2714 2874
imp 5390 89
imp 5391 89
imp 232 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 2741 2449
imp 5400 5401
imp 2948 104
imp 4070 5403
all 5404
spec 5405 5 1449
spec 5402 1 5406
= 112 253
imp 5408 89
imp 5389 5409
mp 5389 1449 1449
intro 5411
intro 5412
mp 5410 1449 5413
intro 5414
dne 5415
mp 5389 5407 5416
mp 2640 5417 2985
refl 253
law 5419
subst 5378 5 1 5418 5420
subst 5376 2519 17 5377 5421
mp 5408 1449 1449
intro 5423
intro 5424
mp 5410 1449 5425
intro 5426
dne 5427
subst 2778 253 17 5422 5428
mp 5374 1449 5429
intro 5430
gen 5431
mp 2644 2750 5432
intro 5433
dne 5434
mp 37 1449 5435
intro 5436
gen 5437
mp 5320 5373 5438
intro 5439
dne 5440
intro 5441
intro 5442
gen 5443
gen 5444
intro 5445
gen 5446
mp 5290 5314 5447
gen 5448
mp 1154 5273 5449
intro 5450
imp 5320 89
= 112 2519
imp 5453 89
imp 2640 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
* 620 17
s 5460
= 7 5461
imp 5462 89
all 5463
imp 5464 89
* 1 5461
+ 5466 5
= 112 5467
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 5465 5472
imp 5473 89
imp 5474 89
all 5475
= 252 244
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 242 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
all 5486
spec 393 5 1449
spec 5487 1 5488
spec 391 112 5489
= 127 2576
imp 5491 89
imp 2741 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
spec 5495 1 1449
= 127 225
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 223 5503
imp 5504 89
= 569 244
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
imp 242 5510
imp 5511 89
= 569 924
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
imp 923 5517
imp 5518 89
imp 5512 5519
imp 1205 5520
all 5521
all 5522
= 169 1210
imp 5524 89
all 5525
imp 5526 89
+ 1215 17
= 127 5528
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
imp 5527 5533
imp 5534 89
imp 5535 89
imp 5523 5536
imp 5537 89
imp 5538 89
imp 5505 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
spec 2638 17 1449
* 51 17
s 5546
= 217 5547
imp 5548 89
all 5549
imp 5550 89
* 1 5547
+ 5552 51
= 112 5553
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 5551 5558
imp 5559 89
* 256 127
s 5561
= 1069 5562
imp 5563 89
all 5564
imp 5565 89
* 1 5562
+ 5567 1067
= 252 5568
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 5566 5573
imp 5574 89
imp 804 5575
imp 1066 5576
all 5577
all 5578
imp 5579 5475
imp 5580 89
imp 5581 89
imp 5560 5582
imp 5583 89
spec 5542 5 1449
mp 5560 1449 1449
= 722 2526
imp 5587 89
all 5588
imp 5589 89
= 7 441
imp 5591 89
all 5592
imp 5593 89
* 1 441
+ 5595 5
= 569 5596
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
imp 5594 5601
imp 5602 89
s 356
* 5604 252
s 5605
= 919 5606
imp 5607 89
all 5608
imp 5609 89
* 1 5606
+ 5611 917
= 569 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 5610 5617
imp 5618 89
imp 5603 5619
imp 5590 5620
* 256 569
s 5622
= 1416 5623
imp 5624 89
all 5625
imp 5626 89
* 1 5623
+ 5628 1414
= 576 5629
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
imp 5627 5634
imp 5635 89
imp 585 5636
imp 2676 5637
all 5638
spec 5639 5 1449
spec 5621 1 5640
= 1487 2193
imp 5642 89
all 5643
imp 5644 89
= 722 747
imp 5646 89
all 5647
imp 5648 89
imp 1863 3564
imp 5649 5650
spec 3914 569 3915
spec 5651 846 5652
mp 1066 5653 1449
spec 102 569 1449
mp 5645 5654 5655
mp 2338 5641 5656
mp 804 5657 1449
intro 5658
intro 5659
gen 5660
gen 5661
mp 5579 1449 5662
mp 5474 5663 1449
intro 5664
mp 5581 5586 5665
intro 5666
mp 5584 5585 5667
intro 5668
mp 5544 5545 5669
intro 5670
mp 2640 1449 5671
* 2342 17
s 5673
= 994 5674
imp 5675 89
all 5676
imp 5677 89
* 1 5674
+ 5679 992
= 112 5680
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
imp 5678 5685
imp 5686 89
= 619 5674
imp 5688 89
all 5689
imp 5690 89
+ 5679 127
= 112 5692
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 5691 5697
imp 5698 89
* 2534 112
s 5700
= 2861 5701
imp 5702 89
all 5703
imp 5704 89
* 1 5701
+ 5706 252
= 127 5707
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
imp 5705 5712
imp 5713 89
= 7 5701
imp 5715 89
all 5716
imp 5717 89
+ 5706 5
= 127 5719
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
imp 5718 5724
imp 5725 89
imp 5726 2778
imp 5714 5727
* 2680 127
s 5729
= 169 5730
imp 5731 89
all 5732
imp 5733 89
* 1 5730
+ 5735 17
= 252 5736
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
imp 5734 5741
imp 5742 89
= 7 5730
imp 5744 89
all 5745
imp 5746 89
+ 5735 5
= 252 5748
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
imp 5747 5753
imp 5754 89
imp 5755 104
imp 5743 5756
all 5757
= 169 441
imp 5759 89
all 5760
imp 5761 89
+ 5595 17
= 569 5763
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
imp 5762 5768
imp 5769 89
imp 5603 104
imp 5770 5771
all 5772
all 5773
= 576 519
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
imp 517 5779
imp 5780 89
= 576 674
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
imp 673 5786
imp 5787 89
imp 5788 104
imp 5781 5789
all 5790
all 5791
all 5792
spec 687 17 1449
spec 5793 5 5794
spec 5774 618 5795
spec 5758 112 5796
spec 5728 2519 5797
mp 5699 5798 1449
= 2861 620
imp 5800 89
all 5801
imp 5802 89
= 3747 846
imp 5804 89
all 5805
imp 5806 89
* 846 112
s 5808
= 7 5809
imp 5810 89
all 5811
imp 5812 89
* 1 5809
+ 5814 5
= 127 5815
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
imp 5813 5820
imp 5821 89
= 817 5701
imp 5823 89
all 5824
imp 5825 89
+ 5706 815
= 127 5827
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
imp 5826 5832
imp 5833 89
imp 5822 5834
imp 5807 5835
imp 2338 5576
all 5837
spec 5838 127 1449
spec 5836 1 5839
spec 92 618 1449
mp 5803 5840 5841
mp 5474 5842 1449
mp 5687 5799 5843
mp 5453 5672 5844
intro 5845
mp 5456 5498 5846
intro 5847
mp 5497 1449 5848
intro 5849
gen 5850
mp 5476 5490 5851
intro 5852
dne 5853
intro 5854
mp 1050 1449 1449
intro 5856
intro 5857
mp 1052 1449 5858
intro 5859
dne 5860
mp 1050 5855 5861
intro 5862
mp 853 1449 1449
intro 5864
intro 5865
mp 1052 1449 5866
intro 5867
dne 5868
mp 853 5863 5869
intro 5870
mp 1053 1449 1449
intro 5872
intro 5873
mp 1055 1449 5874
intro 5875
dne 5876
mp 1053 5871 5877
intro 5878
mp 232 1449 1449
intro 5880
intro 5881
mp 1055 1449 5882
intro 5883
dne 5884
mp 232 5879 5885
intro 5886
mp 1056 5887 1449
mp 5459 1449 5888
intro 5889
gen 5890
mp 1058 1449 5891
intro 5892
dne 5893
mp 5452 1449 5894
intro 5895
gen 5896
mp 1061 1449 5897
intro 5898
dne 5899
intro 5900
gen 5901
gen 5902
gen 5903
mp 1124 5451 5904
intro 5905
= 5 51
= 17 51
= 619 5547
imp 5909 89
all 5910
imp 5911 89
+ 5552 127
= 112 5913
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
imp 5912 5918
imp 5919 89
= 7 5547
imp 5921 89
all 5922
imp 5923 89
+ 5552 5
= 112 5925
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 5924 5930
imp 5931 89
= 112 1
imp 5932 5933
imp 5920 5934
* 51 112
s 5936
= 169 5937
imp 5938 89
all 5939
imp 5940 89
* 1 5937
+ 5942 17
= 127 5943
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 5941 5948
imp 5949 89
= 7 5937
imp 5951 89
all 5952
imp 5953 89
+ 5942 5
= 127 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5954 5960
imp 5961 89
imp 5962 104
imp 5950 5963
all 5964
= 569 519
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
imp 517 5970
imp 5971 89
= 569 674
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
imp 673 5977
imp 5978 89
imp 5979 104
imp 5972 5980
all 5981
all 5982
all 5983
spec 687 5 1449
spec 5984 1 5985
spec 685 0 5986
spec 5965 17 5987
spec 5935 51 5988
mp 1022 5989 1449
mp 232 5990 1449
intro 5991
mp 1022 1449 1449
intro 5993
intro 5994
mp 1024 1449 5995
intro 5996
dne 5997
mp 1022 5992 5998
intro 5999
mp 1010 1449 1449
intro 6001
intro 6002
mp 1024 1449 6003
intro 6004
dne 6005
mp 1010 6000 6006
intro 6007
mp 1025 1449 1449
intro 6009
intro 6010
mp 1027 1449 6011
intro 6012
dne 6013
mp 1025 6008 6014
intro 6015
mp 1027 1449 5882
intro 6017
dne 6018
mp 232 6016 6019
intro 6020
mp 1028 6021 1449
mp 5908 1449 6022
intro 6023
gen 6024
mp 1030 1449 6025
intro 6026
dne 6027
mp 5907 1449 6028
intro 6029
gen 6030
mp 1033 1449 6031
intro 6032
dne 6033
intro 6034
gen 6035
gen 6036
mp 1038 5906 6037
intro 6038
+ 148 1
= 6040 17
imp 6041 89
all 6042
imp 6043 89
= 113 148
imp 6045 89
all 6046
imp 6047 89
= 128 146
imp 6049 89
all 6050
imp 6051 89
= 147 5
imp 6053 89
all 6054
imp 6055 89
imp 6056 692
imp 6052 6057
imp 108 1952
imp 1472 6059
all 6060
spec 125 17 1449
spec 6061 70 6062
spec 6058 5 6063
= 128 4330
imp 6065 89
all 6066
imp 6067 89
imp 302 6068
spec 332 17 1449
spec 6069 1 6070
imp 4114 302
imp 97 6072
spec 210 0 1449
spec 6073 1 6074
spec 97 1 1449
mp 97 6075 6076
refl 0
law 6078
subst 191 0 1 1449 6079
mp 191 1449 6080
intro 6081
mp 4114 6077 6082
mp 302 6071 6083
mp 6048 6064 6084
= 148 1
imp 6086 6056
spec 110 70 1449
spec 6087 5 6088
mp 984 6089 1449
mp 6044 6085 6090
intro 6091
= 5 0
* 17 0
mul0 17
law 6095
= 148 311
refl 70
law 6098
subst 6097 1 0 1449 6099
subst 6086 6094 0 6096 6100
= 1 148
subst 6102 70 5 1449 6099
subst 2449 70 0 6101 6103
mp 6093 1449 6104
intro 6105
mp 192 6092 6106
mp 117 1449 6107
intro 6108
gen 6109
mp 986 1449 6110
intro 6111
dne 6112
intro 6113
intro 6114
gen 6115
gen 6116
mp 991 6039 6117
intro 6118
mp 971 1449 1449
intro 6120
intro 6121
mp 973 3991 6122
intro 6123
dne 6124
mp 901 6125 1449
mp 905 6126 1449
intro 6127
intro 6128
intro 6129
gen 6130
gen 6131
gen 6132
mp 983 6119 6133
intro 6134
imp 204 89
spec 616 1 1449
spec 615 5 6137
mp 6136 6138 1449
mp 186 1449 6139
intro 6140
dne 6141
intro 6142
gen 6143
gen 6144
mp 897 6135 6145
intro 6146
imp 1062 89
all 6148
imp 6149 89
imp 891 6150
all 6151
imp 1034 89
all 6153
imp 6154 89
ind 891
spec 6153 51 1449
spec 287 1 1449
mp 287 6157 6158
intro 6159
mp 6155 6156 6160
imp 2396 89
all 6162
imp 6163 89
* 1 17
spec 6162 6165 1449
* 112 569
s 6167
+ 6168 1
= 6169 2344
imp 6170 89
all 6171
imp 6172 89
+ 2349 6167
= 17 6174
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
imp 6173 6179
imp 6180 89
imp 6181 89
imp 2372 6182
imp 6183 89
imp 6184 89
imp 232 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 1112 6193
* 112 576
s 6195
+ 6196 1
= 6197 859
imp 6198 89
all 6199
imp 6200 89
+ 864 6195
= 17 6202
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
imp 6201 6207
imp 6208 89
imp 6209 89
imp 4178 6210
imp 6211 89
imp 6212 89
imp 232 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 946 6221
all 6222
spec 887 17 1449
spec 6223 5 6224
spec 6194 1 6225
mp 845 6226 1449
mp 884 6166 6227
intro 6228
mp 6164 1449 6229
intro 6230
gen 6231
mp 890 1449 6232
intro 6233
dne 6234
intro 6235
gen 6236
mp 6152 6161 6237
gen 6238
mp 893 6147 6239
intro 6240
* 127 569
s 6242
+ 6243 1
= 6244 2344
imp 6245 89
all 6246
imp 6247 89
+ 2349 6242
= 17 6249
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
imp 6248 6254
imp 6255 89
imp 6256 89
imp 2372 6257
imp 6258 89
imp 6259 89
imp 232 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
* 252 576
s 6269
+ 6270 1
= 6271 2536
imp 6272 89
all 6273
imp 6274 89
+ 2541 6269
= 17 6276
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
imp 6275 6281
imp 6282 89
imp 6283 89
imp 2647 6284
imp 6285 89
imp 6286 89
imp 232 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
= 7 438
imp 6296 89
all 6297
imp 6298 89
* 1 438
+ 6300 5
= 569 6301
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
imp 6299 6306
imp 6307 89
imp 6308 251
imp 2530 6309
all 6310
all 6311
imp 6312 89
imp 6283 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
all 6319
imp 585 251
imp 2676 6321
all 6322
all 6323
imp 6324 89
imp 2695 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
* 17 127
= 780 749
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
imp 746 6339
imp 6340 89
imp 6341 251
imp 740 6342
all 6343
all 6344
imp 6345 89
imp 736 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
all 6354
all 6355
spec 772 5 1449
spec 6356 1 6357
spec 770 356 6358
spec 6333 6334 6359
* 569 747
s 6361
+ 6362 1
= 6363 2682
imp 6364 89
all 6365
imp 6366 89
+ 2687 6361
= 17 6368
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
imp 6367 6373
imp 6374 89
imp 6375 89
imp 2679 6376
imp 6377 89
imp 6378 89
imp 232 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
s 1413
= 169 6388
imp 6389 89
all 6390
imp 6391 89
imp 6392 1322
all 6393
all 6394
* 576 780
s 6396
+ 6397 1
s 2526
* 6399 5
s 6400
= 6398 6401
imp 6402 89
all 6403
imp 6404 89
* 1 6401
+ 6406 6396
= 17 6407
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
imp 6405 6412
imp 6413 89
imp 6414 89
imp 6395 6415
imp 6416 89
imp 6417 89
imp 232 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
= 112 225
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
imp 223 6431
imp 6432 89
= 252 1421
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 1420 6438
imp 6439 89
imp 5483 6440
imp 2676 6441
all 6442
all 6443
= 112 6368
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
imp 6367 6449
imp 6450 89
imp 6451 89
imp 6444 6452
imp 6453 89
imp 6454 89
imp 6433 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
spec 6424 5 1449
spec 6458 1 1449
= 217 5937
imp 6463 89
all 6464
imp 6465 89
+ 5942 51
= 127 6467
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
imp 6466 6472
imp 6473 89
= 289 846
imp 6475 89
all 6476
imp 6477 89
= 289 2193
imp 6479 89
all 6480
imp 6481 89
* 51 127
s 6483
= 7 6484
imp 6485 89
all 6486
imp 6487 89
* 1 6484
+ 6489 5
= 252 6490
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
imp 6488 6495
imp 6496 89
imp 6497 5932
imp 6482 6498
spec 6311 0 1449
spec 6499 51 6500
spec 293 252 1449
mp 6478 6501 6502
mp 6474 6503 1449
mp 232 1449 6504
= 5 576
imp 6506 89
* 256 252
s 6508
= 919 6509
imp 6510 89
all 6511
imp 6512 89
* 1 6509
+ 6514 917
= 569 6515
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
imp 6513 6520
imp 6521 89
+ 256 1
= 6523 2526
imp 6524 89
all 6525
imp 6526 89
+ 5604 1
= 6528 2672
imp 6529 89
all 6530
imp 6531 89
* 5604 569
s 6533
= 7 6534
imp 6535 89
all 6536
imp 6537 89
* 1 6534
+ 6539 5
= 576 6540
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
imp 6538 6545
imp 6546 89
* 5604 127
s 6548
= 7 6549
imp 6550 89
all 6551
imp 6552 89
* 1 6549
+ 6554 5
= 252 6555
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
imp 6553 6560
imp 6561 89
imp 6547 6562
imp 6532 6563
* 1 747
imp 756 6308
imp 6392 6566
all 6567
spec 6568 6 1449
spec 6564 6565 6569
= 6528 6
imp 6571 89
all 6572
imp 6573 89
imp 3564 6574
spec 175 6 1449
spec 6575 576 6576
mp 1205 6577 1449
mp 6527 6570 6578
= 722 780
imp 6580 89
all 6581
imp 6582 89
* 356 569
s 6584
= 7 6585
imp 6586 89
all 6587
imp 6588 89
* 1 6585
+ 6590 5
= 576 6591
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
imp 6589 6596
imp 6597 89
= 1416 6534
imp 6599 89
all 6600
imp 6601 89
+ 6539 1414
= 576 6603
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
imp 6602 6608
imp 6609 89
imp 6598 6610
imp 6583 6611
* 256 576
s 6613
= 1309 6614
imp 6615 89
all 6616
imp 6617 89
* 1 6614
+ 6619 1307
= 747 6620
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
imp 6618 6625
imp 6626 89
imp 756 6627
imp 2711 6628
all 6629
spec 6630 5 1449
spec 6612 1 6631
mp 1205 6632 1449
all 6568
s 1306
= 169 6635
imp 6636 89
all 6637
imp 6638 89
imp 6639 790
all 6640
all 6641
= 722 2672
imp 6643 89
all 6644
imp 6645 89
imp 681 6598
imp 6646 6647
imp 6642 6648
s 1645
= 169 6650
imp 6651 89
all 6652
imp 6653 89
* 168 780
s 6655
= 7 6656
imp 6657 89
all 6658
imp 6659 89
* 1 6656
+ 6661 5
= 1413 6662
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
imp 6660 6667
imp 6668 89
imp 6669 756
imp 6654 6670
all 6671
all 6672
imp 6308 756
imp 6392 6674
imp 6673 6675
all 6676
* 168 1413
s 6678
= 7 6679
imp 6680 89
all 6681
imp 6682 89
* 1 6679
+ 6684 5
= 1306 6685
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
imp 6683 6690
imp 6691 89
imp 6692 789
imp 568 6693
all 6694
all 6695
imp 585 789
imp 797 6697
imp 6696 6698
all 6699
all 6700
* 168 1306
s 6702
= 7 6703
imp 6704 89
all 6705
imp 6706 89
* 1 6703
+ 6708 5
= 1645 6709
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
imp 6707 6714
imp 6715 89
= 1413 578
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
imp 575 6721
imp 6722 89
imp 6716 6723
imp 568 6724
all 6725
all 6726
= 747 700
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
imp 698 6732
imp 6733 89
imp 6734 6669
imp 797 6735
imp 6727 6736
all 6737
all 6738
all 6739
* 168 1645
s 6741
= 7 6742
imp 6743 89
all 6744
imp 6745 89
* 1 6742
+ 6747 5
= 1500 6748
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
imp 6746 6753
imp 6754 89
imp 6755 585
imp 568 6756
all 6757
all 6758
imp 804 6692
imp 797 6760
imp 6759 6761
all 6762
all 6763
all 6764
all 6765
= 1583 782
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
imp 779 6771
imp 6772 89
imp 6773 585
imp 568 6774
all 6775
all 6776
= 1645 578
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
imp 575 6782
imp 6783 89
imp 804 6784
imp 797 6785
imp 6777 6786
all 6787
all 6788
all 6789
all 6790
all 6791
spec 813 252 1449
spec 6792 127 6793
spec 6766 112 6794
spec 6740 17 6795
spec 6701 2193 6796
spec 6677 5 6797
spec 6649 1 6798
mp 6634 6799 1449
mp 2530 6800 1449
mp 251 6801 1449
mp 6308 6633 6802
mp 6522 6579 6803
intro 6804
= 25 747
imp 6806 89
all 6807
imp 6808 89
imp 2449 89
imp 6810 3564
imp 121 6811
spec 210 5 1449
spec 6812 576 6813
imp 3711 121
spec 325 5 1449
spec 6815 576 6816
mp 2530 6817 1449
mp 6809 6814 6818
mp 6507 6819 1449
mp 1205 6805 6820
mp 931 1449 6821
intro 6822
* 17 1413
s 6824
+ 6825 1
s 6
* 6827 127
s 6828
= 6826 6829
imp 6830 89
all 6831
imp 6832 89
* 1 6829
+ 6834 6824
= 252 6835
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
imp 6833 6840
imp 6841 89
subst 2454 5 576 1449 2474
s 2672
* 6844 127
s 6845
= 1416 6846
imp 6847 89
all 6848
imp 6849 89
* 1 6846
+ 6851 1414
= 252 6852
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
imp 6850 6857
imp 6858 89
* 2526 112
s 6860
= 7 6861
imp 6862 89
all 6863
imp 6864 89
* 1 6861
+ 6866 5
= 127 6867
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
imp 6865 6872
imp 6873 89
+ 2193 1
= 6875 6861
imp 6876 89
all 6877
imp 6878 89
+ 6866 576
= 127 6880
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
imp 6879 6885
imp 6886 89
+ 2526 1
* 2672 127
s 6889
= 6888 6890
imp 6891 89
all 6892
imp 6893 89
* 1 6890
+ 6895 747
= 252 6896
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
imp 6894 6901
imp 6902 89
= 7 6890
imp 6904 89
all 6905
imp 6906 89
+ 6895 5
= 252 6908
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
imp 6907 6913
imp 6914 89
= 576 1
imp 6915 6916
imp 6903 6917
* 6388 252
s 6919
= 169 6920
imp 6921 89
all 6922
imp 6923 89
* 1 6920
+ 6925 17
= 569 6926
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 6924 6931
imp 6932 89
= 7 6920
imp 6934 89
all 6935
imp 6936 89
+ 6925 5
= 569 6938
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
imp 6937 6943
imp 6944 89
imp 6945 104
imp 6933 6946
all 6947
= 169 6585
imp 6949 89
all 6950
imp 6951 89
+ 6590 17
= 576 6953
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
imp 6952 6958
imp 6959 89
imp 6598 104
imp 6960 6961
all 6962
all 6963
= 747 519
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 517 6969
imp 6970 89
= 747 674
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
imp 673 6976
imp 6977 89
imp 6978 104
imp 6971 6979
all 6980
all 6981
all 6982
spec 687 112 1449
spec 6983 17 6984
spec 6964 576 6985
spec 6948 569 6986
spec 6918 1 6987
* 2526 252
s 6989
= 6875 6990
imp 6991 89
all 6992
imp 6993 89
* 1 6990
+ 6995 576
= 569 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 6994 7001
imp 7002 89
= 6888 2526
imp 7004 89
all 7005
imp 7006 89
+ 2672 1
= 7008 2672
imp 7009 89
all 7010
imp 7011 89
* 2672 569
s 7013
= 7 7014
imp 7015 89
all 7016
imp 7017 89
* 1 7014
+ 7019 5
= 576 7020
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
imp 7018 7025
imp 7026 89
imp 7027 6915
imp 7012 7028
spec 6568 576 1449
spec 7029 569 7030
spec 92 2193 1449
mp 7007 7031 7032
mp 7003 7033 1449
mp 6887 6988 7034
= 169 482
imp 7036 89
all 7037
imp 7038 89
* 1 482
+ 7040 17
= 252 7041
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
imp 7039 7046
imp 7047 89
subst 7048 5 576 1449 1449
mp 6874 7035 7049
subst 6859 569 1 7050 1449
subst 6842 576 5 6843 7051
mp 931 1449 7052
intro 7053
mp 6507 6823 7054
intro 7055
dne 7056
intro 7057
intro 7058
gen 7059
gen 7060
mp 2647 1449 7061
mp 6283 7062 1449
intro 7063
mp 6286 6505 7064
intro 7065
mp 6289 6462 7066
intro 7067
mp 6460 6461 7068
intro 7069
intro 7070
mp 6312 1449 1449
intro 7072
intro 7073
mp 6314 1449 7074
intro 7075
dne 7076
mp 6312 7071 7077
intro 7078
mp 6283 1449 1449
intro 7080
intro 7081
mp 6314 1449 7082
intro 7083
dne 7084
mp 6283 7079 7085
intro 7086
mp 6315 7087 1449
mp 6426 1449 7088
intro 7089
gen 7090
mp 6317 1449 7091
intro 7092
dne 7093
mp 6387 1449 7094
intro 7095
gen 7096
mp 6320 6360 7097
intro 7098
dne 7099
intro 7100
mp 736 1449 1449
intro 7102
intro 7103
mp 835 1449 7104
intro 7105
dne 7106
mp 736 7101 7107
intro 7108
mp 833 1449 1449
intro 7110
intro 7111
mp 835 1449 7112
intro 7113
dne 7114
mp 833 7109 7115
intro 7116
mp 836 1449 1449
intro 7118
intro 7119
mp 838 1449 7120
intro 7121
dne 7122
mp 836 7117 7123
intro 7124
mp 838 1449 5882
intro 7126
dne 7127
mp 232 7125 7128
intro 7129
mp 839 7130 1449
mp 6295 1449 7131
intro 7132
gen 7133
mp 841 1449 7134
intro 7135
dne 7136
mp 6268 1449 7137
intro 7138
gen 7139
mp 844 1449 7140
intro 7141
dne 7142
intro 7143
gen 7144
gen 7145
gen 7146
mp 888 6241 7147
intro 7148
* 356 576
s 7150
= 7 7151
imp 7152 89
all 7153
imp 7154 89
* 1 7151
+ 7156 5
= 747 7157
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
imp 7155 7162
imp 7163 89
imp 7164 89
all 7165
imp 789 89
all 7167
imp 7168 89
= 1413 244
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
imp 242 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
all 7179
spec 393 569 1449
spec 7180 252 7181
spec 7169 5 7182
= 169 7151
imp 7184 89
all 7185
imp 7186 89
+ 7156 17
= 747 7188
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
imp 7187 7193
imp 7194 89
* 618 747
s 7196
= 7 7197
imp 7198 89
all 7199
imp 7200 89
* 1 7197
+ 7202 5
= 780 7203
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 7201 7208
imp 7209 89
* 618 569
s 7211
= 169 7212
imp 7213 89
all 7214
imp 7215 89
* 1 7212
+ 7217 17
= 576 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7216 7223
imp 7224 89
= 7 7212
imp 7226 89
all 7227
imp 7228 89
+ 7217 5
= 576 7230
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
imp 7229 7235
imp 7236 89
imp 7237 104
imp 7225 7238
* 620 576
s 7240
= 169 7241
imp 7242 89
all 7243
imp 7244 89
* 1 7241
+ 7246 17
= 747 7247
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
imp 7245 7252
imp 7253 89
= 7 7241
imp 7255 89
all 7256
imp 7257 89
+ 7246 5
= 747 7259
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 7258 7264
imp 7265 89
imp 7266 104
imp 7254 7267
all 7268
* 356 747
s 7270
= 169 7271
imp 7272 89
all 7273
imp 7274 89
* 1 7271
+ 7276 17
= 780 7277
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
imp 7275 7282
imp 7283 89
= 7 7271
imp 7285 89
all 7286
imp 7287 89
+ 7276 5
= 780 7289
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
imp 7288 7294
imp 7295 89
imp 7296 104
imp 7284 7297
all 7298
all 7299
= 1413 519
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
imp 517 7305
imp 7306 89
= 1413 674
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
imp 673 7312
imp 7313 89
imp 7314 104
imp 7307 7315
all 7316
all 7317
all 7318
spec 687 252 1449
spec 7319 127 7320
spec 7300 17 7321
spec 7269 1 7322
spec 7239 5 7323
= 619 252
imp 7325 89
all 7326
imp 7327 89
imp 7210 7237
imp 7328 7329
imp 740 6670
all 7331
spec 7332 17 1449
spec 7330 1 7333
mp 3601 7334 1449
mp 7164 7335 1449
mp 5603 7324 7336
mp 5770 7337 1449
subst 7210 1 5 7338 1449
mp 7195 1449 7339
intro 7340
gen 7341
mp 7166 7183 7342
intro 7343
dne 7344
intro 7345
intro 7346
intro 7347
gen 7348
gen 7349
gen 7350
gen 7351
gen 7352
gen 7353
gen 7354
mp 814 7149 7355
intro 7356
imp 421 341
imp 302 7358
all 7359
+ 252 17
+ 7361 1
= 7362 5
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
imp 7360 7367
imp 7368 89
imp 7369 89
imp 302 7370
imp 7371 89
imp 7372 89
all 7373
+ 569 112
+ 7375 1
= 7376 5
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
imp 344 7381
imp 7382 89
imp 7383 89
imp 302 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
spec 354 113 1449
spec 7389 5 7390
imp 789 251
imp 1066 7392
all 7393
all 7394
imp 7395 89
imp 1136 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
imp 756 707
imp 740 7405
all 7406
all 7407
imp 7408 89
all 7409
imp 3389 341
imp 302 7411
all 7412
imp 789 707
imp 1066 7414
all 7415
all 7416
imp 7417 89
all 7418
imp 7419 89
imp 1692 7420
imp 7413 7421
imp 302 7422
imp 6669 707
imp 568 7424
all 7425
all 7426
imp 7427 89
all 7428
imp 7429 89
imp 1778 7430
imp 344 7431
imp 302 7432
all 7433
= 1306 578
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 575 7439
imp 7440 89
imp 7441 707
imp 568 7442
all 7443
all 7444
imp 7445 89
all 7446
imp 7447 89
imp 1863 7448
imp 344 7449
imp 302 7450
all 7451
all 7452
spec 720 127 1449
spec 7453 112 7454
spec 7434 17 7455
spec 7423 1 7456
mp 302 7457 1449
mp 7360 7458 1449
= 1285 7361
imp 7460 89
all 7461
imp 7462 89
= 1341 7375
imp 7464 89
all 7465
imp 7466 89
imp 7380 1692
imp 7467 7468
spec 1961 5033 1962
spec 7469 1 7470
= 5033 5033
spec 7461 5 1449
refl 5033
law 7474
mp 7472 7473 7475
intro 7476
mp 7463 7471 7477
mp 7366 7478 1449
mp 1952 7459 7479
imp 6669 251
imp 1205 7481
all 7482
all 7483
imp 7484 89
imp 3140 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
* 620 112
s 7494
= 619 7495
imp 7496 89
all 7497
imp 7498 89
* 1 7495
+ 7500 127
= 5 7501
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
imp 7499 7506
imp 7507 89
= 127 6301
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
imp 6299 7513
imp 7514 89
= 112 6301
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
imp 6299 7520
imp 7521 89
imp 7515 7522
imp 1066 7523
all 7524
all 7525
imp 7526 89
imp 7508 7527
imp 7528 89
imp 7529 89
all 7530
imp 3389 473
imp 302 7532
all 7533
= 8 569
imp 7535 89
all 7536
imp 7537 89
imp 7538 554
imp 302 7539
all 7540
* 846 127
s 7542
= 169 7543
imp 7544 89
all 7545
imp 7546 89
* 1 7543
+ 7548 17
= 5 7549
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
imp 7547 7554
imp 7555 89
= 252 578
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
imp 575 7561
imp 7562 89
imp 7563 592
imp 1205 7564
all 7565
all 7566
imp 7567 89
imp 7556 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 337 7573
imp 7541 7574
imp 550 7575
imp 337 425
imp 302 7577
all 7578
= 5 5763
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
imp 5762 7584
imp 7585 89
= 569 749
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 746 7591
imp 7592 89
= 112 749
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
imp 746 7598
imp 7599 89
imp 7593 7600
imp 568 7601
all 7602
all 7603
imp 7604 89
imp 7586 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 421 7610
imp 7579 7611
imp 417 7612
all 7613
spec 608 1 1449
spec 607 5 7615
spec 7614 112 7616
spec 7576 17 7617
mp 298 7618 1449
mp 7534 7619 1449
= 7376 17
imp 7621 89
all 7622
imp 7623 89
= 113 7375
imp 7625 89
all 7626
imp 7627 89
+ 576 127
= 128 7629
imp 7630 89
all 7631
imp 7632 89
+ 7629 1
= 7634 5
imp 7635 89
all 7636
imp 7637 89
imp 7638 692
imp 7633 7639
spec 6061 7361 6062
spec 7640 5 7641
+ 17 252
= 7643 7361
spec 7626 252 1449
spec 4981 252 4982
mp 7644 7645 7646
intro 7647
mp 7628 7642 7648
mp 7624 7649 1449
mp 117 7620 7650
imp 6692 251
imp 2189 7652
all 7653
all 7654
imp 7655 89
imp 3759 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
spec 7662 1 1449
imp 789 7522
imp 1066 7666
all 7667
all 7668
imp 7669 89
imp 7508 7670
imp 7671 89
spec 7488 17 1449
mp 7508 1449 1449
= 252 6591
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 6589 7679
imp 7680 89
= 127 6591
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
imp 6589 7686
imp 7687 89
imp 7681 7688
imp 5649 7689
= 252 749
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
imp 746 7695
imp 7696 89
imp 7593 7697
imp 2189 7698
all 7699
spec 7700 5 1449
spec 7690 1 7701
mp 1066 7702 1449
* 356 780
s 7704
= 7 7705
imp 7706 89
all 7707
imp 7708 89
* 1 7705
+ 7710 5
= 1413 7711
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
imp 7709 7716
imp 7717 89
imp 7718 7681
imp 5649 7719
imp 6692 7593
imp 2189 7721
all 7722
spec 7723 5 1449
spec 7720 1 7724
mp 1066 7725 1449
mp 789 7726 1449
mp 7515 7703 7727
intro 7728
intro 7729
gen 7730
gen 7731
mp 7669 7674 7732
intro 7733
mp 7672 7673 7734
intro 7735
mp 7490 7665 7736
intro 7737
intro 7738
mp 7526 1449 1449
intro 7740
intro 7741
mp 7528 1449 7742
intro 7743
dne 7744
mp 7526 7739 7745
intro 7746
intro 7674
intro 7748
mp 7528 1449 7749
intro 7750
dne 7751
mp 7508 7747 7752
intro 7753
mp 7529 7754 1449
mp 7664 1449 7755
intro 7756
gen 7757
mp 7531 7651 7758
intro 7759
dne 7760
mp 7493 1449 7761
intro 7762
gen 7763
mp 7410 7480 7764
intro 7765
dne 7766
intro 7767
mp 7366 1449 1449
intro 7769
intro 7770
mp 7368 1449 7771
intro 7772
dne 7773
mp 7366 7768 7774
intro 7775
mp 7360 1449 1449
intro 7777
intro 7778
mp 7368 1449 7779
intro 7780
dne 7781
mp 7360 7776 7782
intro 7783
mp 7369 1449 1449
intro 7785
intro 7786
mp 7371 1449 7787
intro 7788
dne 7789
mp 7369 7784 7790
intro 7791
mp 302 1449 1449
intro 7793
intro 7794
mp 7371 1449 7795
intro 7796
dne 7797
mp 302 7792 7798
intro 7799
mp 7372 7800 1449
mp 7404 1449 7801
intro 7802
gen 7803
mp 7374 7391 7804
intro 7805
dne 7806
gen 7807
gen 7808
gen 7809
gen 7810
mp 773 7357 7811
intro 7812
imp 756 7522
imp 3183 7814
all 7815
all 7816
imp 7817 89
all 7818
imp 7819 89
imp 337 7820
all 7821
= 25 17
imp 7823 89
all 7824
imp 7825 89
spec 7821 5 1449
spec 92 5 1449
mp 7826 7827 7828
intro 7829
= 169 618
imp 7831 89
all 7832
imp 7833 89
imp 7834 7814
all 7835
all 7836
imp 7837 89
all 7838
imp 7839 89
imp 480 7840
imp 7821 7841
all 7842
= 2 17
imp 7844 89
all 7845
imp 7846 89
imp 236 708
all 7848
all 7849
imp 7850 89
all 7851
imp 7852 89
imp 7847 7853
ind 7821
= 0 244
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
imp 242 7860
imp 7861 89
imp 6308 7862
imp 236 7863
all 7864
all 7865
spec 7851 0 1449
= 722 0
imp 7868 89
all 7869
imp 7870 89
imp 97 3564
imp 7871 7872
spec 3914 0 3915
spec 7873 5 7874
mp 236 7875 1449
mp 7847 7876 3930
mp 3904 3905 7877
intro 7878
dne 7879
intro 7880
intro 7881
gen 7882
gen 7883
mp 7866 7867 7884
intro 7885
intro 7886
mp 7854 7855 7887
mp 337 1449 1449
= 169 620
imp 7890 89
all 7891
imp 7892 89
imp 789 592
imp 7893 7894
all 7895
all 7896
imp 7897 89
all 7898
imp 7899 89
imp 6598 89
all 7901
imp 756 89
all 7903
imp 7904 89
= 780 244
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
imp 242 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
all 7915
spec 393 252 1449
spec 7916 127 7917
spec 7905 5 7918
imp 6669 7600
imp 850 7920
all 7921
all 7922
imp 7923 89
all 7924
imp 7925 89
* 618 252
s 7927
= 169 7928
imp 7929 89
all 7930
imp 7931 89
* 1 7928
+ 7933 17
= 5 7934
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
imp 7932 7939
imp 7940 89
imp 7697 7600
imp 740 7942
all 7943
all 7944
imp 7945 89
imp 7941 7946
imp 7947 89
imp 7948 89
all 7949
= 59 569
imp 7951 89
all 7952
imp 7953 89
imp 3389 7954
imp 302 7955
all 7956
* 620 569
s 7958
= 169 7959
imp 7960 89
all 7961
imp 7962 89
* 1 7959
+ 7964 17
= 5 7965
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
imp 7963 7970
imp 7971 89
= 569 782
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
imp 779 7977
imp 7978 89
= 112 782
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
imp 779 7984
imp 7985 89
imp 7979 7986
imp 1066 7987
all 7988
all 7989
imp 7990 89
imp 7972 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 3389 7996
imp 7957 7997
imp 1266 7998
= 289 569
imp 8000 89
all 8001
imp 8002 89
= 59 576
imp 8004 89
all 8005
imp 8006 89
imp 337 8007
imp 302 8008
all 8009
= 5 7188
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
imp 7187 8015
imp 8016 89
= 576 6662
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
imp 6660 8022
imp 8023 89
= 112 6662
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
imp 6660 8029
imp 8030 89
imp 8024 8031
imp 568 8032
all 8033
all 8034
imp 8035 89
imp 8017 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
imp 7538 8041
imp 8010 8042
imp 8003 8043
all 8044
= 747 578
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
imp 575 8050
imp 8051 89
imp 8052 592
imp 568 8053
all 8054
all 8055
imp 8056 89
imp 564 8057
imp 8058 89
imp 8059 89
all 8060
imp 8061 89
imp 337 8062
imp 557 8063
imp 550 8064
all 8065
all 8066
spec 608 5 1449
spec 8067 112 8068
spec 8045 17 8069
spec 7999 1 8070
mp 417 8071 1449
= 8 576
imp 8073 89
all 8074
imp 8075 89
imp 8076 7954
imp 302 8077
spec 8078 1 1449
mp 302 8079 1449
= 128 569
imp 8081 89
all 8082
imp 8083 89
= 25 252
imp 8085 89
all 8086
imp 8087 89
imp 1952 108
imp 8088 8089
spec 125 1 1449
spec 124 112 8091
spec 8090 252 8092
mp 421 8093 1449
mp 8084 8094 1449
mp 7538 8080 8095
intro 8096
intro 8097
gen 8098
mp 428 8072 8099
= 1487 127
imp 8101 89
all 8102
imp 8103 89
imp 1863 108
imp 6809 8105
spec 124 569 8091
spec 8106 112 8107
* 618 576
s 8109
= 7 8110
imp 8111 89
all 8112
imp 8113 89
* 1 8110
+ 8115 5
= 747 8116
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
imp 8114 8121
imp 8122 89
= 8 747
imp 8124 89
all 8125
imp 8126 89
imp 8123 8127
= 8 780
imp 8129 89
all 8130
imp 8131 89
imp 789 8132
all 8133
= 8 1413
imp 8135 89
all 8136
imp 8137 89
imp 7176 8138
all 8139
all 8140
spec 613 569 1449
spec 8141 252 8142
spec 8134 17 8143
spec 8128 1 8144
mp 6598 8145 1449
mp 8076 8108 8146
mp 8104 8147 1449
mp 421 8100 8148
imp 6692 7986
imp 2338 8150
all 8151
all 8152
imp 8153 89
all 8154
imp 8155 89
spec 8154 1 1449
= 5 252
imp 8158 89
= 722 576
imp 8160 89
all 8161
imp 8162 89
= 569 7289
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
imp 7288 8168
imp 8169 89
= 127 7289
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
imp 7288 8175
imp 8176 89
imp 8170 8177
imp 8163 8178
= 252 6662
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
imp 6660 8184
imp 8185 89
imp 8024 8186
imp 1205 8187
all 8188
spec 8189 5 1449
spec 8179 1 8190
mp 740 8191 1449
* 356 1413
s 8193
= 7 8194
imp 8195 89
all 8196
imp 8197 89
* 1 8194
+ 8199 5
= 1306 8200
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
imp 8198 8205
imp 8206 89
imp 8207 8170
imp 8163 8208
imp 6716 8024
imp 1205 8210
all 8211
spec 8212 5 1449
spec 8209 1 8213
mp 740 8214 1449
mp 6669 8215 1449
mp 7697 8192 8216
intro 8217
= 25 569
imp 8219 89
all 8220
imp 8221 89
spec 6812 252 6813
spec 6815 252 6816
mp 850 8224 1449
mp 8222 8223 8225
mp 8159 8226 1449
mp 740 8218 8227
mp 7600 1449 8228
intro 8229
* 6 747
s 8231
= 169 8232
imp 8233 89
all 8234
imp 8235 89
* 1 8232
+ 8237 17
= 127 8238
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
imp 8236 8243
imp 8244 89
subst 2454 5 252 1449 2474
* 846 780
s 8247
= 7 8248
imp 8249 89
all 8250
imp 8251 89
* 1 8248
+ 8253 5
= 1413 8254
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
imp 8252 8259
imp 8260 89
* 2193 747
s 8262
= 7 8263
imp 8264 89
all 8265
imp 8266 89
* 1 8263
+ 8268 5
= 127 8269
imp 8270 89
all 8271
imp 8272 89
imp 8273 89
imp 8267 8274
imp 8275 89
= 619 8248
imp 8277 89
all 8278
imp 8279 89
+ 8253 127
= 1413 8281
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
imp 8280 8286
imp 8287 89
* 2193 1413
s 8289
= 2861 8290
imp 8291 89
all 8292
imp 8293 89
* 1 8290
+ 8295 252
= 1306 8296
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
imp 8294 8301
imp 8302 89
= 7 8290
imp 8304 89
all 8305
imp 8306 89
+ 8295 5
= 1306 8308
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
imp 8307 8313
imp 8314 89
imp 8315 2778
imp 8303 8316
* 2526 1306
s 8318
= 169 8319
imp 8320 89
all 8321
imp 8322 89
* 1 8319
+ 8324 17
= 1645 8325
imp 8326 89
all 8327
imp 8328 89
imp 8329 89
imp 8323 8330
imp 8331 89
= 7 8319
imp 8333 89
all 8334
imp 8335 89
+ 8324 5
= 1645 8337
imp 8338 89
all 8339
imp 8340 89
imp 8341 89
imp 8336 8342
imp 8343 89
imp 8344 104
imp 8332 8345
all 8346
* 356 1645
s 8348
= 169 8349
imp 8350 89
all 8351
imp 8352 89
* 1 8349
+ 8354 17
= 1500 8355
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
imp 8353 8360
imp 8361 89
= 7 8349
imp 8363 89
all 8364
imp 8365 89
+ 8354 5
= 1500 8367
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
imp 8366 8372
imp 8373 89
imp 8374 104
imp 8362 8375
all 8376
all 8377
= 1583 519
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
imp 517 8383
imp 8384 89
= 1583 674
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
imp 673 8390
imp 8391 89
imp 8392 104
imp 8385 8393
all 8394
all 8395
all 8396
spec 687 780 1449
spec 8397 747 8398
spec 8378 252 8399
spec 8347 112 8400
spec 8317 1 8401
mp 8288 8402 1449
mp 8261 8403 1449
subst 8276 112 1 8404 1449
intro 8405
* 6 1413
s 8407
= 169 8408
imp 8409 89
all 8410
imp 8411 89
* 1 8408
+ 8413 17
= 1306 8414
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
imp 8412 8419
imp 8420 89
= 1 569
refl 252
law 8423
subst 8422 252 5 8246 8424
subst 8421 5 252 8425 1449
mp 8261 8406 8426
subst 8245 252 5 8246 8427
mp 7600 1449 8428
intro 8429
mp 8159 8230 8430
intro 8431
dne 8432
intro 8433
intro 8434
gen 8435
gen 8436
mp 7923 8157 8437
intro 8438
intro 8439
mp 7945 1449 1449
intro 8441
intro 8442
mp 7947 1449 8443
intro 8444
dne 8445
mp 7945 8440 8446
intro 8447
mp 7941 1449 1449
intro 8449
intro 8450
mp 7947 1449 8451
intro 8452
dne 8453
mp 7941 8448 8454
intro 8455
mp 7948 8456 1449
mp 8156 1449 8457
intro 8458
gen 8459
mp 7950 8149 8460
intro 8461
dne 8462
mp 7926 1449 8463
intro 8464
gen 8465
mp 7902 7919 8466
intro 8467
dne 8468
mp 7900 1449 8469
intro 8470
gen 8471
mp 7819 7889 8472
intro 8473
dne 8474
intro 8475
= 25 168
imp 8477 89
all 8478
imp 8479 89
imp 186 108
imp 8480 8481
spec 124 193 8091
spec 8482 17 8483
spec 102 1 1449
mp 102 8484 8485
mp 480 8486 1449
mp 337 8476 8487
intro 8488
intro 8489
gen 8490
mp 7843 7888 8491
mp 7822 7830 8492
intro 8493
intro 8494
intro 8495
gen 8496
gen 8497
gen 8498
gen 8499
mp 721 7813 8500
intro 8501
+ 527 5
= 8503 252
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
imp 673 8508
imp 8509 89
+ 527 17
= 8511 252
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
imp 517 8516
imp 8517 89
= 722 7928
imp 8519 89
all 8520
imp 8521 89
* 7928 1
+ 8523 112
= 8524 569
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
imp 8522 8529
imp 8530 89
= 7 7928
imp 8532 89
all 8533
imp 8534 89
+ 8523 5
= 8536 569
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
imp 8535 8541
imp 8542 89
imp 8543 2449
imp 8531 8544
* 7959 1
+ 8546 17
= 8547 576
imp 8548 89
all 8549
imp 8550 89
imp 8551 89
imp 7963 8552
imp 8553 89
= 7 7959
imp 8555 89
all 8556
imp 8557 89
+ 8546 5
= 8559 576
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
imp 8558 8564
imp 8565 89
imp 8566 104
imp 8554 8567
all 8568
= 644 747
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
imp 643 8574
imp 8575 89
= 362 747
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
imp 360 8581
imp 8582 89
imp 8583 104
imp 8576 8584
all 8585
all 8586
spec 663 127 1449
spec 8587 237 8588
spec 8569 5 8589
spec 8545 1 8590
+ 7933 5
= 569 8592
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
imp 8535 8597
imp 8598 89
imp 8599 8543
* 571 1
+ 8601 5
= 8602 576
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
imp 575 8607
imp 8608 89
imp 585 8609
all 8610
= 747 244
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
imp 242 8616
imp 8617 89
= 376 747
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
imp 242 8623
imp 8624 89
imp 8618 8625
all 8626
all 8627
spec 668 127 1449
spec 8628 112 8629
spec 8611 17 8630
spec 8600 5 8631
mp 526 8632 1449
mp 8518 8591 8633
spec 8600 1 8631
mp 681 8635 1449
mp 8510 8634 8636
intro 8637
intro 8638
gen 8639
gen 8640
gen 8641
gen 8642
gen 8643
mp 688 8502 8644
intro 8645
mp 242 1449 1449
intro 8647
intro 8648
mp 250 1449 8649
intro 8650
dne 8651
mp 242 1449 8652
mp 248 1449 1449
intro 8654
intro 8655
mp 250 1449 8656
intro 8657
dne 8658
spec 8513 1 1449
* 485 5
+ 8661 17
= 8662 1
= 1 252
refl 127
law 8665
subst 8664 127 244 1449 8666
= 8662 42
= 527 518
spec 66 238 1449
spec 8669 1 8670
refl 376
law 8672
subst 8668 375 243 8671 8673
subst 8663 244 127 8667 8674
mp 377 8660 8675
intro 8676
mp 8515 1449 8677
intro 8678
gen 8679
mp 247 8659 8680
intro 8681
dne 8682
mp 380 8653 8683
intro 8684
intro 8685
gen 8686
gen 8687
gen 8688
gen 8689
mp 669 8646 8690
intro 8691
imp 630 89
all 8693
+ 625 17
= 626 8695
+ 1 127
= 8697 4980
= 127 112
imp 8698 8699
= 4959 13
= 252 5
imp 8701 8702
all 8703
spec 46 112 1449
spec 8704 17 8705
spec 8700 625 8706
+ 5460 127
= 8708 1
= 569 1
* 620 1
+ 8711 112
+ 5460 112
= 8712 8713
imp 337 2449
imp 121 8715
spec 214 5 1449
spec 8716 1 8717
= 722 620
imp 8719 89
all 8720
imp 8721 89
= 619 846
imp 8723 89
all 8724
imp 8725 89
+ 1086 112
= 8727 569
+ 8711 127
= 8729 569
imp 8730 204
imp 8728 8731
imp 8726 8732
= 2861 2193
imp 8734 89
all 8735
imp 8736 89
+ 1209 127
= 8738 576
* 846 1
+ 8740 252
= 8741 576
imp 8742 204
imp 8739 8743
imp 8737 8744
all 8745
= 3747 2526
imp 8747 89
all 8748
imp 8749 89
+ 2194 252
= 8751 747
* 2193 1
+ 8753 17
= 8754 747
imp 8755 204
imp 8752 8756
imp 8750 8757
all 8758
all 8759
= 619 2672
imp 8761 89
all 8762
imp 8763 89
+ 2715 112
= 8765 780
* 2526 1
+ 8767 17
= 8768 780
imp 8769 204
imp 8766 8770
imp 8764 8771
all 8772
all 8773
all 8774
= 626 1413
= 629 1413
imp 8777 204
imp 8776 8778
imp 624 8779
all 8780
all 8781
all 8782
all 8783
spec 638 252 1449
spec 8784 127 8785
spec 8775 17 8786
spec 8760 112 8787
spec 8746 1 8788
spec 8733 5 8789
mp 8722 8790 1449
mp 630 8791 1449
mp 627 8792 1449
mp 108 8718 8793
= 2861 846
imp 8795 89
all 8796
imp 8797 89
= 8708 569
= 8712 569
imp 8800 337
imp 8799 8801
imp 8798 8802
= 3747 2193
imp 8804 89
all 8805
imp 8806 89
+ 1209 252
= 8808 576
+ 8740 127
= 8810 576
imp 8811 204
imp 8809 8812
imp 8807 8813
all 8814
= 6875 2526
imp 8816 89
all 8817
imp 8818 89
+ 2194 569
= 8820 747
imp 8821 8756
imp 8819 8822
all 8823
all 8824
spec 8775 112 8786
spec 8825 17 8826
spec 8815 5 8827
spec 8803 1 8828
mp 624 8829 1449
mp 627 8830 1449
mp 630 8831 1449
mp 204 8794 8832
subst 2454 5 1 8833 2474
subst 2453 1 5 8834 2493
refl 8695
law 8836
subst 8714 5 1 8835 8837
= 1 8727
refl 629
law 8840
subst 8839 629 252 1449 8841
subst 8710 629 8695 8838 8842
subst 8709 252 8695 8843 1449
mp 8696 8707 8844
mp 5374 1449 8845
intro 8846
gen 8847
mp 8694 1449 8848
intro 8849
dne 8850
mp 37 1449 8851
intro 8852
gen 8853
mp 647 1449 8854
intro 8855
dne 8856
intro 8857
mp 655 1449 1449
intro 8859
intro 8860
mp 657 1449 8861
intro 8862
dne 8863
mp 655 8858 8864
intro 8865
mp 360 1449 1449
intro 8867
intro 8868
mp 657 1449 8869
intro 8870
dne 8871
mp 360 8866 8872
intro 8873
mp 658 8874 1449
intro 8875
mp 648 1449 1449
intro 8877
intro 8878
mp 650 1449 8879
intro 8880
dne 8881
mp 648 8876 8882
intro 8883
mp 643 1449 1449
intro 8885
intro 8886
mp 650 1449 8887
intro 8888
dne 8889
mp 643 8884 8890
intro 8891
mp 651 8892 1449
intro 8893
intro 8894
gen 8895
gen 8896
gen 8897
gen 8898
mp 664 8692 8899
intro 8900
s 8708
+ 8902 1
= 8903 8708
imp 8904 89
all 8905
imp 8906 89
spec 181 626 1449
+ 8727 1
= 8909 8708
imp 8910 89
all 8911
imp 8912 89
= 8903 8727
imp 8914 89
all 8915
imp 8916 89
+ 5808 252
s 8918
+ 8919 1
* 846 17
+ 8921 127
= 8920 8922
imp 8923 89
all 8924
imp 8925 89
+ 8922 1
= 8927 5
imp 8928 89
all 8929
imp 8930 89
= 8920 5
imp 8932 89
all 8933
imp 8934 89
imp 8931 8935
imp 8926 8936
* 2193 127
+ 8938 569
s 8939
+ 8940 1
= 8941 17
imp 8942 89
all 8943
imp 8944 89
= 8941 5
imp 8946 89
all 8947
imp 8948 89
imp 108 8949
imp 8945 8950
all 8951
s 626
spec 125 8953 1449
spec 8952 629 8954
spec 8937 626 8955
+ 5460 620
+ 8957 1
= 8958 8727
imp 8959 89
all 8960
imp 8961 89
= 8903 8957
imp 8963 89
all 8964
imp 8965 89
+ 5808 846
= 8920 8967
imp 8968 89
all 8969
imp 8970 89
+ 8967 1
= 8972 5
imp 8973 89
all 8974
imp 8975 89
imp 8976 8935
imp 8971 8977
+ 625 618
spec 8952 8979 8954
spec 8978 629 8980
+ 5460 618
+ 8982 1
= 8983 8957
imp 8984 89
all 8985
imp 8986 89
= 8903 8982
imp 8988 89
all 8989
imp 8990 89
+ 5808 620
= 8920 8992
imp 8993 89
all 8994
imp 8995 89
+ 8992 1
= 8997 5
imp 8998 89
all 8999
imp 9000 89
imp 9001 8935
imp 8996 9002
+ 625 356
spec 8952 9004 8954
spec 9003 8979 9005
= 8953 9004
= 8902 1
imp 9008 8935
spec 110 8953 1449
spec 9009 9004 9010
= 1 8982
addS 625 112
law 9013
refl 9004
law 9015
subst 9012 9004 8953 9014 9016
mp 9007 9011 9017
mp 8991 9006 9018
+ 5460 1
= 9020 5460
imp 9021 89
all 9022
imp 9023 89
+ 5808 1
= 9025 5808
imp 9026 89
all 9027
imp 9028 89
+ 5808 5
= 8997 9030
imp 9031 89
all 9032
imp 9033 89
imp 3729 9034
imp 9029 9035
+ 8938 1
= 9037 8938
imp 9038 89
all 9039
imp 9040 89
+ 8938 17
+ 9042 1
+ 8938 5
= 9043 9044
imp 9045 89
all 9046
imp 9047 89
imp 108 9048
imp 9041 9049
all 9050
+ 6989 1
= 9052 112
imp 9053 89
all 9054
imp 9055 89
+ 6989 17
+ 9057 1
= 9058 135
imp 9059 89
all 9060
imp 9061 89
imp 108 9062
imp 9056 9063
all 9064
all 9065
spec 144 625 1449
spec 9066 625 9067
spec 9051 356 9068
spec 9036 618 9069
spec 92 625 1449
mp 9024 9070 9071
mp 624 9072 1449
mp 8987 9019 9073
mp 8966 8981 9074
+ 1086 1
= 9076 8727
imp 9077 89
all 9078
imp 9079 89
= 8958 1086
imp 9081 89
all 9082
imp 9083 89
= 8972 8921
imp 9085 89
all 9086
imp 9087 89
+ 8921 1
= 9089 5
imp 9090 89
all 9091
imp 9092 89
imp 9093 8976
imp 9088 9094
+ 8938 2193
+ 9096 1
= 9097 17
imp 9098 89
all 9099
imp 9100 89
= 9097 5
imp 9102 89
all 9103
imp 9104 89
imp 108 9105
imp 9101 9106
all 9107
spec 125 8979 1449
spec 9108 628 9109
spec 9095 629 9110
* 620 168
+ 9112 1
= 9113 1086
imp 9114 89
all 9115
imp 9116 89
= 8958 9112
imp 9118 89
all 9119
imp 9120 89
* 846 356
= 8972 9122
imp 9123 89
all 9124
imp 9125 89
+ 9122 1
= 9127 5
imp 9128 89
all 9129
imp 9130 89
imp 9131 8976
imp 9126 9132
* 618 6
spec 9108 9134 9109
spec 9133 628 9135
= 8979 9134
= 8957 1
imp 9138 8976
spec 110 8979 1449
spec 9139 9134 9140
= 1 9112
mulS 618 5
law 9143
refl 9134
law 9145
subst 9142 9134 8979 9144 9146
mp 9137 9141 9147
mp 9121 9136 9148
= 9127 1209
imp 9150 89
all 9151
imp 9152 89
imp 3564 9153
imp 5807 9154
= 6875 2193
imp 9156 89
all 9157
imp 9158 89
* 2193 17
+ 9160 1
= 9161 2194
imp 9162 89
all 9163
imp 9164 89
imp 108 9165
imp 9159 9166
all 9167
= 6888 112
imp 9169 89
all 9170
imp 9171 89
* 2526 17
+ 9173 1
= 9174 148
imp 9175 89
all 9176
imp 9177 89
imp 108 9178
imp 9172 9179
all 9180
all 9181
spec 157 618 1449
spec 9182 618 9183
spec 9168 6 9184
spec 9155 1 9185
mp 5803 9186 5841
mp 186 9187 1449
mp 9117 9149 9188
mp 9084 9111 9189
= 629 629
spec 9078 17 1449
mp 9191 9192 8841
intro 9193
mp 9080 9190 9194
mp 8962 9075 9195
mp 8917 8956 9196
= 629 626
= 8727 1
imp 9199 8931
spec 110 629 1449
spec 9200 626 9201
= 1 8708
refl 626
law 9204
subst 9203 626 252 1449 9205
subst 9199 252 626 9206 1449
mp 9198 9202 9207
mp 8913 9197 9208
mp 8907 8908 9209
intro 9210
mp 186 9211 6139
intro 9212
dne 9213
intro 9214
intro 9215
intro 9216
gen 9217
gen 9218
gen 9219
gen 9220
gen 9221
gen 9222
mp 639 8901 9223
intro 9224
imp 2453 89
spec 210 1 1449
spec 209 5 9227
imp 345 337
spec 206 5 1449
spec 9229 1 9230
mp 200 9231 1449
mp 204 9228 9232
subst 2453 1 5 1449 2493
mp 104 2452 9234
mp 108 1449 9235
intro 9236
mp 9226 9233 9237
intro 9238
gen 9239
gen 9240
mp 617 9225 9241
intro 9242
+ 5 243
= 9244 127
spec 8086 243 1449
* 5 485
+ 17 9247
= 9248 1
= 25 42
spec 15 5 1449
spec 9250 243 9251
subst 9249 244 127 8667 9252
mp 9245 9246 9253
intro 9254
mp 8088 1449 9255
intro 9256
gen 9257
mp 247 8659 9258
intro 9259
dne 9260
intro 9261
gen 9262
gen 9263
gen 9264
gen 9265
mp 614 9243 9266
intro 9267
* 6 252
s 9269
* 9270 1
* 7928 17
s 9272
= 9271 9273
imp 9274 89
all 9275
imp 9276 89
imp 950 9277
all 9278
imp 9279 89
all 9280
imp 204 425
imp 302 9282
all 9283
* 6 569
s 9285
* 9286 1
* 6585 17
s 9288
= 9287 9289
imp 9290 89
all 9291
imp 9292 89
imp 480 9293
all 9294
imp 9295 89
all 9296
imp 9297 89
imp 9284 9298
imp 417 9299
spec 499 17 1449
spec 9300 5 9301
mp 550 9302 1449
mp 557 9303 1449
+ 7933 112
= 5 9305
imp 9306 89
all 9307
imp 9308 89
imp 9309 89
imp 8522 9310
imp 9311 89
imp 756 7600
imp 740 9313
all 9314
all 9315
imp 9316 89
imp 9312 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
s 8661
* 484 252
+ 9324 17
* 9323 9325
+ 252 9326
= 9327 519
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
imp 517 9332
imp 9333 89
* 7959 112
s 9335
* 7958 576
+ 9337 127
* 9336 9338
+ 576 9339
= 9340 578
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
imp 575 9345
imp 9346 89
imp 585 9347
imp 568 9348
all 9349
all 9350
imp 9351 89
imp 9334 9352
imp 9353 89
s 375
* 237 127
+ 9356 5
* 9355 9357
+ 127 9358
spec 9320 9359 1449
= 25 484
imp 9361 89
all 9362
imp 9363 89
imp 121 3711
spec 175 5 1449
spec 9365 237 9366
= 128 484
imp 9368 89
all 9369
imp 9370 89
= 25 127
imp 9372 89
all 9373
imp 9374 89
= 113 252
imp 9376 89
all 9377
imp 9378 89
imp 1952 121
imp 9379 9380
imp 108 692
imp 3746 9382
all 9383
spec 125 5 1449
spec 9384 112 9385
spec 9381 237 9386
mp 9375 9387 1449
+ 6483 1
= 9389 484
imp 9390 89
all 9391
imp 9392 89
= 128 6483
imp 9394 89
all 9395
imp 9396 89
* 51 252
= 1285 9398
imp 9399 89
all 9400
imp 9401 89
+ 9398 1
= 9403 5
imp 9404 89
all 9405
imp 9406 89
imp 9407 1952
imp 9402 9408
spec 2773 5936 2774
spec 9409 237 9410
= 112 5936
spec 2779 5936 2780
= 1 6483
spec 56 112 1449
refl 5936
law 9416
subst 9414 5936 112 9415 9417
mp 9412 9413 9418
mp 9397 9411 9419
= 289 356
imp 9421 89
all 9422
imp 9423 89
= 289 618
imp 9425 89
all 9426
imp 9427 89
= 9403 625
imp 9429 89
all 9430
imp 9431 89
imp 1952 9432
imp 9428 9433
= 289 620
imp 9435 89
all 9436
imp 9437 89
+ 5546 1
= 9439 1086
imp 9440 89
all 9441
imp 9442 89
imp 108 9443
imp 9438 9444
all 9445
= 9439 148
imp 9447 89
all 9448
imp 9449 89
imp 108 9450
imp 550 9451
all 9452
all 9453
spec 157 51 1449
spec 9454 168 9455
spec 9446 112 9456
spec 9434 112 9457
spec 293 17 1449
mp 9424 9458 9459
spec 92 112 1449
mp 2042 9460 9461
mp 9393 9420 9462
mp 9371 9388 9463
mp 9364 9367 9464
mp 517 1449 9465
* 1 9357
+ 9467 127
* 9468 238
+ 9469 5
= 9359 9470
spec 9329 9468 1449
s 527
* 9473 9325
+ 252 9474
* 1 9325
+ 9476 252
* 9477 485
+ 9478 17
= 9475 9479
s 8523
* 7927 569
+ 9482 5
* 9481 9483
+ 569 9484
* 1 9483
+ 9486 569
* 9487 7928
+ 9488 5
= 9485 9489
all 9490
s 8546
* 7958 17
+ 9493 5
* 9492 9494
+ 17 9495
* 1 9494
+ 9497 17
* 9498 7959
+ 9499 5
= 9496 9500
all 9501
all 9502
spec 512 237 1449
spec 9503 127 9504
spec 9491 5 9505
spec 9480 1 9506
mp 9471 9472 9507
intro 9508
mp 9331 9466 9509
intro 9510
mp 9334 1449 9511
= 8601 9339
imp 9513 89
all 9514
imp 9515 89
* 7151 1
= 9517 5
imp 9518 89
all 9519
imp 9520 89
+ 747 5
= 9522 7188
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
imp 7187 9527
imp 9528 89
imp 9521 9529
imp 7195 9530
+ 9482 112
* 9273 9532
= 169 7197
imp 9534 89
all 9535
imp 9536 89
+ 7202 17
= 780 9538
imp 9539 89
all 9540
imp 9541 89
imp 9542 89
imp 9537 9543
imp 9544 89
* 7197 1
= 9546 5
imp 9547 89
all 9548
imp 9549 89
+ 780 5
= 9551 9538
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
imp 9537 9556
imp 9557 89
imp 9550 9558
imp 9545 9559
all 9560
= 169 7705
imp 9562 89
all 9563
imp 9564 89
+ 7710 17
= 1413 9566
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
imp 9565 9571
imp 9572 89
* 7705 1
= 9574 5
imp 9575 89
all 9576
imp 9577 89
+ 1413 5
= 9579 9566
imp 9580 89
all 9581
imp 9582 89
imp 9583 89
imp 9565 9584
imp 9585 89
imp 9578 9586
imp 9573 9587
all 9588
all 9589
= 1306 519
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
imp 517 9595
imp 9596 89
+ 1306 5
= 9598 519
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
imp 517 9603
imp 9604 89
imp 531 9605
imp 9597 9606
all 9607
all 9608
all 9609
spec 545 569 1449
spec 9610 252 9611
spec 9590 5 9612
spec 9561 1 9613
spec 9531 9533 9614
mp 585 9615 1449
= 8601 9336
imp 9617 89
all 9618
imp 9619 89
* 846 576
s 9621
* 9622 127
s 9623
= 9517 9624
imp 9625 89
all 9626
imp 9627 89
* 9624 5
= 9517 9629
imp 9630 89
all 9631
imp 9632 89
imp 9628 9633
= 9546 17
imp 9635 89
all 9636
imp 9637 89
= 9546 69
imp 9639 89
all 9640
imp 9641 89
imp 9638 9642
all 9643
spec 322 9270 1449
spec 9644 9273 9645
spec 9634 9532 9646
* 6 576
s 9648
* 9649 1
= 9650 9624
imp 9651 89
all 9652
imp 9653 89
imp 1340 9654
spec 9655 5 1449
mp 568 9656 1449
mp 9620 9647 9657
mp 9516 9616 9658
intro 9659
intro 9660
gen 9661
gen 9662
mp 9351 9512 9663
intro 9664
mp 9354 9360 9665
intro 9666
mp 9322 1449 9667
intro 9668
gen 9669
mp 9281 9304 9670
intro 9671
dne 9672
intro 9673
intro 9674
intro 9675
gen 9676
gen 9677
gen 9678
gen 9679
mp 609 9268 9680
intro 9681
mp 517 1449 1449
intro 9683
intro 9684
mp 525 1449 9685
intro 9686
dne 9687
mp 517 1449 9688
mp 523 1449 1449
intro 9690
intro 9691
mp 525 1449 9692
intro 9693
dne 9694
+ 569 17
= 9696 9305
imp 9697 89
all 9698
imp 9699 89
= 8523 17
imp 9701 89
all 9702
+ 576 112
+ 7964 127
= 9704 9705
imp 9706 89
all 9707
imp 9708 89
* 8 7928
+ 9710 112
= 9696 9711
spec 9707 8 1449
* 18 7959
+ 9714 127
= 4980 9715
* 5 7928
+ 9717 112
= 1 576
refl 569
law 9720
subst 9719 569 9718 1449 9721
* 17 7959
+ 9723 127
+ 9724 1
= 9725 9715
* 7959 5
= 1 9727
refl 8523
law 9729
subst 9728 8523 17 1449 9730
subst 2964 17 8523 9731 2966
+ 9724 9727
= 9733 1
* 127 252
* 1 9735
* 5 9735
+ 253 112
+ 9737 9738
+ 5 9739
+ 2519 9740
+ 9736 9741
+ 1 9742
= 1 9715
= 9715 1
+ 9737 253
+ 5 9746
+ 2519 9747
+ 9736 9748
+ 1 9749
+ 9750 112
* 252 569
* 5 9752
* 17 9752
+ 9754 5375
+ 17 9755
+ 992 9756
+ 9753 9757
+ 5 9758
+ 9759 127
= 9760 1
+ 9749 112
+ 1 9762
+ 9758 127
+ 5 9764
= 9765 8
= 9764 1
+ 9748 112
+ 9736 9768
+ 9757 127
+ 9753 9770
+ 9753 1
= 9771 9772
= 9770 1
+ 9747 112
+ 2519 9775
+ 9756 127
+ 992 9777
= 9778 2784
= 9777 1
+ 9746 112
+ 5 9781
+ 9755 127
+ 17 9783
= 9784 25
+ 9755 1
+ 5375 1
+ 9754 9787
= 9786 9788
* 569 576
* 112 9790
+ 9791 5
+ 9792 1
+ 9791 8
= 9793 9794
all 9795
spec 23 9737 1449
spec 9796 253 9797
spec 9789 112 9798
refl 9782
law 9800
subst 9785 9781 9739 9799 9801
+ 9756 1
+ 17 9786
= 9803 9804
+ 112 8
= 159 9806
all 9807
spec 23 5 1449
spec 9808 9746 9809
spec 9805 112 9810
subst 9780 9782 9740 9802 9811
refl 9776
law 9813
subst 9779 9775 9740 9812 9814
+ 9757 1
+ 992 9803
= 9816 9817
+ 2751 5
+ 9819 1
+ 2751 8
= 9820 9821
all 9822
spec 23 2519 1449
spec 9823 9747 9824
spec 9818 112 9825
subst 9774 9776 9741 9815 9826
refl 9769
law 9828
subst 9773 9768 9741 9827 9829
+ 9758 1
+ 9753 9816
= 9831 9832
* 17 9790
+ 9834 5
+ 9835 1
+ 9834 8
= 9836 9837
all 9838
spec 23 9736 1449
spec 9839 9748 9840
spec 9833 112 9841
subst 9767 9769 9742 9830 9842
refl 9763
law 9844
subst 9766 9762 9742 9843 9845
+ 9759 1
+ 5 9831
= 9847 9848
spec 23 1 1449
spec 22 9749 9850
spec 9849 112 9851
subst 9761 9763 9743 9846 9852
= 9715 8697
= 9714 1
+ 9735 252
+ 51 9856
* 13 9857
+ 5 17
+ 9752 569
+ 51 9860
* 9859 9861
= 9862 1
+ 9736 2519
+ 1 9864
+ 9865 9747
+ 9753 992
+ 5 9867
+ 9868 9756
= 9869 1
+ 9864 9747
+ 1 9871
+ 9867 9756
+ 5 9873
= 9874 8
+ 9867 1
+ 9753 2784
= 9876 9877
spec 9839 2519 9840
spec 9878 9747 9879
refl 9872
law 9881
subst 9875 9871 9749 9880 9882
+ 9868 1
+ 5 9876
= 9884 9885
spec 22 9864 9850
spec 9886 9747 9887
subst 9870 9872 9750 9883 9888
* 1 9857
* 5 9857
+ 9890 9891
* 5 9861
* 17 9861
+ 9893 9894
= 9895 1
+ 9865 9891
+ 9868 9894
= 9898 9884
= 9894 1
* 5 51
* 5 9856
+ 9901 9902
* 17 51
* 17 9860
+ 9904 9905
= 9906 1
+ 5 9902
+ 17 9905
= 9909 25
+ 9752 1
* 17 9911
+ 9754 70
= 9912 9913
* 112 8
+ 148 311
= 9915 9916
all 9917
spec 74 5 1449
spec 9918 9735 9919
spec 9914 252 9920
refl 9908
law 9922
subst 9910 9902 9746 9921 9923
+ 1 9905
= 9906 9925
refl 9903
law 9927
subst 9926 9901 5 4720 9928
subst 9907 9908 9747 9924 9929
* 17 289
+ 9904 70
= 9931 9932
spec 9918 51 9919
spec 9933 9856 9934
subst 9900 9903 9747 9930 9935
refl 9897
law 9937
subst 9899 9891 9747 9936 9938
+ 1 9894
= 9895 9940
= 9893 1
* 1 9856
+ 52 9943
* 5 9860
+ 9901 9945
= 9946 1
+ 1 9943
+ 5 9945
= 9949 8
* 5 9911
+ 9753 59
= 9951 9952
spec 74 1 1449
spec 73 9735 9954
spec 9953 252 9955
refl 9948
law 9957
subst 9950 9943 9864 9956 9958
+ 1 9945
= 9946 9960
spec 53 1 1449
refl 9944
law 9963
subst 9961 52 1 9962 9964
subst 9947 9948 9865 9959 9965
* 5 289
+ 9901 59
= 9967 9968
spec 73 51 9954
spec 9969 9856 9970
subst 9942 9944 9865 9966 9971
refl 9892
law 9973
subst 9941 9890 9865 9972 9974
subst 9896 9897 9866 9939 9975
* 9859 1
+ 59 70
= 9977 9978
spec 80 1 1449
spec 79 5 9980
spec 9979 9857 9981
subst 9863 9892 9866 9976 9982
subst 9863 9866 9750 9889 9983
* 13 7928
* 9859 7959
= 9986 9977
= 7959 1
+ 9856 51
+ 9860 51
= 9990 1
+ 51 252
+ 9735 9992
+ 9752 289
+ 51 9911
= 9994 9995
+ 9790 8
+ 9790 1
+ 5 9998
= 9997 9999
all 10000
spec 34 9735 1449
spec 10001 51 10002
spec 9996 252 10003
+ 9735 5023
+ 569 51
+ 9752 10006
= 10007 9911
+ 1 569
= 1341 10009
spec 15 252 1449
spec 10010 51 10011
refl 10005
law 10013
subst 10008 5023 9992 10012 10014
+ 9860 1
+ 9752 1341
= 10016 10017
+ 9790 5
+ 10019 1
= 10020 9997
all 10021
spec 23 9735 1449
spec 10022 252 10023
spec 10018 51 10024
subst 9991 10005 9993 10015 10025
subst 9991 9993 9857 10004 10026
s 9856
= 1 9990
+ 9856 0
s 10030
+ 9860 0
s 10032
= 10033 193
add0 9856
law 10035
refl 10031
law 10037
subst 10034 10030 9856 10036 10038
addS 9856 0
law 10040
subst 9991 10031 10028 10039 10041
refl 9989
law 10043
subst 10029 9989 10028 10042 10044
= 7959 193
= 7958 1
* 5009 252
* 9992 569
= 10049 1
+ 252 9735
spec 10010 9735 10011
+ 9398 9735
* 51 569
+ 10054 9752
+ 1 9752
= 10055 10056
spec 56 252 1449
refl 10053
law 10059
subst 10057 9398 252 10058 10060
* 9992 1
+ 55 4249
= 10062 10063
+ 51 5
* 10065 1
+ 55 59
= 10066 10067
all 10068
spec 80 51 1449
spec 10069 127 10070
spec 10064 252 10071
subst 10050 10053 10051 10061 10072
subst 10050 10051 9856 10052 10073
= 7958 2576
= 620 1
= 1 5023
= 5023 1
+ 127 0
s 10079
= 4647 193
add0 127
law 10082
refl 10080
law 10084
subst 10081 10079 127 10083 10085
addS 127 0
law 10087
subst 10078 10080 618 10086 10088
refl 5021
law 10090
subst 10077 5021 618 10089 10091
subst 10076 5021 5009 5026 10092
refl 7927
law 10094
subst 10075 618 5009 10093 10095
subst 10047 10048 9856 10074 10096
refl 7928
law 10098
subst 10046 7927 9856 10097 10099
subst 9988 10028 9989 10045 10100
subst 9988 9989 9857 10027 10101
refl 9985
law 10103
subst 9987 7928 9857 10102 10104
= 9714 7964
spec 9250 1 9251
refl 9710
law 10108
subst 10106 8 13 10107 10109
subst 9855 9985 9858 10105 10110
subst 9855 9858 9750 9984 10111
refl 9711
law 10113
subst 9854 9710 9750 10112 10114
subst 9745 9751 9743 9853 10115
subst 9744 9711 9743 10116 10114
+ 9740 9865
+ 5375 127
+ 9754 10119
+ 17 10120
+ 10121 9868
= 10122 1
+ 2519 9739
+ 9736 10124
+ 1 10125
+ 5 10126
+ 992 10120
+ 9753 10128
+ 5 10129
+ 17 10130
= 10131 1
+ 5 10125
+ 1 10133
+ 17 10129
+ 5 10135
= 10136 8
= 10135 1
+ 5 10124
+ 9736 10139
+ 17 10128
+ 9753 10141
= 10142 9772
+ 17 2784
+ 992 25
= 10144 10145
+ 5 113
= 9806 10147
all 10148
spec 34 5 1449
spec 10149 2519 10150
spec 10146 9739 10151
refl 10140
law 10153
subst 10143 10139 9741 10152 10154
+ 17 9772
+ 9753 25
= 10156 10157
spec 10149 9736 10150
spec 10158 10124 10159
subst 10138 10140 9742 10155 10160
refl 10134
law 10162
subst 10137 10133 9742 10161 10163
spec 10149 1 10150
spec 32 10125 10165
subst 10132 10134 9743 10164 10166
+ 9739 9865
+ 5 10168
+ 10120 9868
+ 17 10170
= 10171 25
= 10170 1
+ 2519 9738
+ 9736 10174
+ 1 10175
+ 9737 10176
+ 992 10119
+ 9753 10178
+ 5 10179
+ 9754 10180
= 10181 1
+ 9737 10175
+ 1 10183
+ 9754 10179
+ 5 10185
= 10186 8
= 10185 1
+ 9737 10174
+ 9736 10189
+ 9754 10178
+ 9753 10191
= 10192 9772
+ 9754 2784
+ 9754 1
+ 992 10195
= 10194 10196
+ 9791 1
+ 5 10198
= 9794 10199
all 10200
spec 34 9737 1449
spec 10201 2519 10202
spec 10197 9738 10203
refl 10190
law 10205
subst 10193 10189 10124 10204 10206
+ 9754 9772
+ 9753 10195
= 10208 10209
spec 10201 9736 10202
spec 10210 10174 10211
subst 10188 10190 10125 10207 10212
refl 10184
law 10214
subst 10187 10183 10125 10213 10215
+ 9754 8
+ 5 10195
= 10217 10218
spec 10201 1 10202
spec 10219 10175 10220
subst 10182 10184 10126 10216 10221
+ 9738 9865
+ 9737 10223
+ 10119 9868
+ 9754 10225
= 10226 10195
= 10225 1
+ 2519 112
+ 9736 10229
+ 1 10230
+ 253 10231
+ 992 127
+ 9753 10233
+ 5 10234
+ 5375 10235
= 10236 1
+ 253 10230
+ 1 10238
+ 5375 10234
+ 5 10240
= 10241 8
= 10240 1
+ 253 10229
+ 9736 10244
+ 5375 10233
+ 9753 10246
= 10247 9772
+ 5375 2784
+ 992 9787
= 10249 10250
+ 6195 8
+ 6195 1
+ 5 10253
= 10252 10254
all 10255
spec 34 253 1449
spec 10256 2519 10257
spec 10251 112 10258
refl 10245
law 10260
subst 10248 10244 10174 10259 10261
+ 5375 9772
+ 9753 9787
= 10263 10264
spec 10256 9736 10257
spec 10265 10229 10266
subst 10243 10245 10175 10262 10267
refl 10239
law 10269
subst 10242 10238 10175 10268 10270
+ 5375 8
+ 5 9787
= 10272 10273
spec 10256 1 10257
spec 10274 10230 10275
subst 10237 10239 10176 10271 10276
+ 112 9865
+ 253 10278
+ 127 9868
+ 5375 10280
= 10281 9787
= 10280 1
+ 112 9864
+ 1 10284
+ 127 9867
+ 5 10286
= 10287 8
= 10286 1
+ 112 2519
+ 9736 10290
+ 127 992
+ 9753 10292
= 10293 9772
= 128 8697
spec 15 112 1449
spec 10295 2519 10296
refl 10291
law 10298
subst 10294 10290 10229 10297 10299
+ 127 9772
+ 9753 128
= 10301 10302
+ 252 8
+ 5 1285
= 10304 10305
all 10306
spec 34 112 1449
spec 10307 9736 10308
spec 10303 2519 10309
subst 10289 10291 10230 10300 10310
refl 10285
law 10312
subst 10288 10284 10230 10311 10313
spec 10307 1 10308
spec 5016 9864 10315
subst 10283 10285 10231 10314 10316
refl 10279
law 10318
subst 10282 10278 10231 10317 10319
+ 10119 1
+ 5375 128
= 10321 10322
+ 6195 5
+ 10324 1
= 10325 10252
all 10326
spec 23 253 1449
spec 10327 112 10328
spec 10323 9865 10329
subst 10228 10279 10232 10320 10330
subst 10228 10232 10176 10277 10331
refl 10224
law 10333
subst 10227 10223 10176 10332 10334
+ 10120 1
+ 9754 10321
= 10336 10337
spec 9796 9738 9797
spec 10338 9865 10339
subst 10173 10224 10177 10335 10340
subst 10173 10177 10126 10222 10341
refl 10169
law 10343
subst 10172 10168 10126 10342 10344
+ 10121 1
+ 17 10336
= 10346 10347
spec 9808 9739 9809
spec 10348 9865 10349
subst 10123 10169 10127 10345 10350
subst 10123 10127 9743 10167 10351
+ 9740 8523
+ 10121 9727
= 10354 10346
= 9727 1
* 9857 1
* 9861 5
= 10358 1
* 9856 1
+ 55 10360
* 9860 5
+ 218 10362
= 10363 1
+ 1 10360
+ 5 10362
= 10366 8
= 10362 1
* 9735 1
+ 10369 4249
* 9752 5
* 569 5
+ 10371 10372
= 10373 1
+ 9736 4249
+ 9753 10372
= 10376 9772
* 569 1
= 10378 2576
spec 66 252 1449
spec 10379 1 10380
refl 10375
law 10382
subst 10377 4249 2519 10381 10383
+ 1 10372
= 10373 10385
= 10371 1
* 127 2519
* 252 992
= 10389 1
* 4167 252
* 253 1
* 5 4249
= 10392 10393
spec 85 127 4882
spec 10394 252 10395
* 4244 252
* 4896 569
= 10398 2576
= 4249 2519
spec 66 127 1449
spec 10400 1 10401
refl 10397
law 10403
subst 10399 4244 4167 10402 10404
= 1 10398
* 10372 1
* 569 59
= 10407 10408
all 10409
spec 86 127 1449
spec 10410 1 10411
spec 4899 252 10412
subst 10406 10397 10388 10413 10404
subst 10390 10397 10391 10405 10414
subst 10390 10391 9736 10396 10415
* 127 4249
* 252 10372
= 10418 4249
refl 10417
law 10420
subst 10419 4249 2519 10381 10421
* 9752 1
* 252 10378
= 10423 10424
spec 10410 252 10411
spec 10425 1 10426
subst 10387 10417 10388 10422 10427
subst 10387 10388 9736 10416 10428
refl 10370
law 10430
subst 10386 10369 9736 10429 10431
subst 10374 10375 9864 10384 10432
* 9860 1
+ 10423 10378
= 10434 10435
* 10019 1
* 9790 1
+ 10438 59
= 10437 10439
all 10440
spec 80 9735 1449
spec 10441 252 10442
spec 10436 1 10443
subst 10368 10370 9864 10433 10444
refl 10365
law 10446
subst 10367 10360 9864 10445 10447
+ 1 10362
= 10363 10449
spec 56 1 1449
refl 10361
law 10452
subst 10450 55 1 10451 10453
subst 10364 10365 9865 10448 10454
* 9861 1
+ 55 10434
= 10456 10457
spec 10069 9856 10070
spec 10458 1 10459
subst 10359 10361 9865 10455 10460
= 9727 64
subst 10462 7928 9857 10102 9730
subst 10356 10357 9865 10461 10463
refl 10353
law 10465
subst 10355 8523 9865 10464 10466
+ 1 9727
= 9733 10468
= 9724 1
= 9724 8697
= 9723 1
= 9723 70
refl 9717
law 10474
subst 10473 7928 9857 10102 10475
subst 10472 9891 9747 9936 10476
refl 9718
law 10478
subst 10471 9717 9747 10477 10479
subst 10470 9775 9740 9812 10480
+ 9718 8523
refl 10482
law 10483
subst 10469 9718 9740 10481 10484
subst 9734 10353 10118 10467 10485
subst 9734 10118 9743 10352 10486
subst 9734 9743 9711 10117 10487
subst 9726 8523 17 9732 10488
subst 9716 9718 569 9722 10489
mp 9712 9713 10490
intro 10491
mp 9709 1449 10492
intro 10493
gen 10494
mp 9703 1449 10495
intro 10496
dne 10497
mp 9700 1449 10498
intro 10499
gen 10500
mp 522 9695 10501
intro 10502
dne 10503
mp 536 9689 10504
intro 10505
intro 10506
intro 10507
gen 10508
gen 10509
gen 10510
gen 10511
gen 10512
mp 546 9682 10513
intro 10514
+ 4643 17
* 723 10516
+ 112 10517
= 10518 1
* 5 112
* 1 10520
* 17 112
* 1 10522
* 112 112
* 17 10524
* 1 10525
+ 17 10522
+ 5 10527
+ 10526 10528
+ 10523 10529
+ 10521 10530
+ 64 10531
* 5 10516
+ 10533 112
* 10534 618
+ 10535 17
= 1 10536
= 10536 1
+ 10526 10527
+ 10523 10539
+ 10521 10540
+ 64 10541
+ 10542 5
* 5 17
* 5 6334
* 112 127
* 5 10546
* 127 127
* 112 10548
* 5 10549
+ 112 10546
+ 10550 10551
+ 10547 10552
+ 10545 10553
+ 10544 10554
+ 10555 17
= 10556 1
+ 10541 5
+ 64 10558
+ 10554 17
+ 10544 10560
+ 10544 1
= 10561 10562
= 10560 1
+ 10540 5
+ 10521 10565
+ 10553 17
+ 10545 10567
+ 10545 1
= 10568 10569
= 10567 1
+ 10539 5
+ 10523 10572
+ 10552 17
+ 10547 10574
+ 10547 1
= 10575 10576
= 10574 1
+ 10527 5
+ 10526 10579
+ 10551 17
+ 10550 10581
+ 10550 1
= 10582 10583
= 10581 1
+ 5 10522
+ 17 10586
+ 112 25
+ 17 113
= 10588 10589
spec 5017 5 5018
spec 10590 10522 10591
+ 10522 5
+ 17 10593
+ 10546 17
+ 112 10595
= 10596 113
+ 10546 1
+ 1 10546
= 10598 10599
spec 15 10522 1449
spec 10600 5 10601
refl 10594
law 10603
subst 10597 10593 10586 10602 10604
+ 10551 1
+ 112 10598
= 10606 10607
spec 5036 10522 5037
spec 10608 5 10609
subst 10585 10594 10587 10605 10610
subst 10585 10587 10528 10592 10611
refl 10580
law 10613
subst 10584 10579 10528 10612 10614
+ 10552 1
+ 10550 10606
= 10616 10617
* 252 252
* 127 10619
* 17 10620
+ 10621 5
+ 10622 1
+ 10621 8
= 10623 10624
all 10625
spec 23 10526 1449
spec 10626 10527 10627
spec 10618 5 10628
subst 10578 10580 10529 10615 10629
refl 10573
law 10631
subst 10577 10572 10529 10630 10632
+ 10553 1
+ 10547 10616
= 10634 10635
* 17 9735
+ 10637 5
+ 10638 1
+ 10637 8
= 10639 10640
all 10641
spec 23 10523 1449
spec 10642 10539 10643
spec 10636 5 10644
subst 10571 10573 10530 10633 10645
refl 10566
law 10647
subst 10570 10565 10530 10646 10648
+ 10554 1
+ 10545 10634
= 10650 10651
* 17 854
+ 10653 5
+ 10654 1
+ 10653 8
= 10655 10656
all 10657
spec 23 10521 1449
spec 10658 10540 10659
spec 10652 5 10660
subst 10564 10566 10531 10649 10661
refl 10559
law 10663
subst 10563 10558 10531 10662 10664
+ 10555 1
+ 10544 10650
= 10666 10667
+ 10593 1
+ 10522 8
= 10669 10670
all 10671
spec 23 64 1449
spec 10672 10541 10673
spec 10668 5 10674
subst 10557 10559 10532 10665 10675
= 10536 42
= 10535 1
+ 10523 17
+ 64 10679
* 10680 4953
+ 10547 112
+ 10544 10682
* 10683 5009
= 10684 1
+ 64 10521
+ 10686 10540
+ 10544 10545
+ 10688 1
+ 10544 10569
= 10689 10690
spec 10672 10521 10673
spec 10691 10540 10692
* 64 4953
* 10679 4953
+ 10694 10695
* 10544 5009
* 10682 5009
+ 10697 10698
= 10699 1
+ 10686 10695
+ 10688 10698
= 10702 10689
= 10698 1
+ 10523 10526
+ 10705 10527
+ 10547 10550
+ 10707 1
+ 10547 10583
= 10708 10709
spec 10642 10526 10643
spec 10710 10527 10711
* 10523 4953
* 17 4953
+ 10713 10714
* 10547 5009
* 112 5009
+ 10716 10717
= 10718 1
+ 10705 10714
+ 10707 10717
= 10721 10708
= 10717 1
+ 9904 10522
* 112 51
+ 10725 10546
= 10726 10599
spec 53 17 1449
refl 10724
law 10729
subst 10727 9904 17 10728 10730
* 112 289
+ 10725 311
= 10732 10733
* 127 8
+ 4330 4244
= 10735 10736
all 10737
spec 74 17 1449
spec 10738 51 10739
spec 10734 112 10740
subst 10723 10724 10527 10731 10741
refl 10720
law 10743
subst 10722 10714 10527 10742 10744
+ 1 10717
= 10718 10746
= 10716 1
* 10523 51
* 10523 112
+ 10749 10750
* 10547 51
* 10547 127
+ 10752 10753
= 10754 1
+ 10523 10750
+ 10547 10753
= 10757 10576
= 10753 1
* 10522 112
* 1 10760
* 10546 127
* 5 10762
= 10763 59
* 10546 1
* 112 4244
= 10765 10766
all 4895
spec 86 17 1449
spec 10768 112 10769
spec 10767 112 10770
refl 10761
law 10772
subst 10764 10760 10525 10771 10773
* 10547 1
* 5 10765
= 10775 10776
spec 85 10522 4882
spec 10777 112 10778
subst 10759 10761 10526 10774 10779
refl 10756
law 10781
subst 10758 10750 10526 10780 10782
+ 1 10753
= 10754 10784
spec 53 10523 1449
refl 10751
law 10787
subst 10785 10749 10523 10786 10788
subst 10755 10756 10705 10783 10789
* 10547 289
+ 10752 10775
= 10791 10792
* 10637 8
* 10637 5
* 10637 1
+ 10795 10796
= 10794 10797
all 10798
spec 74 10523 1449
spec 10799 51 10800
spec 10793 112 10801
subst 10748 10751 10705 10790 10802
refl 10715
law 10804
subst 10747 10713 10705 10803 10805
subst 10719 10720 10706 10745 10806
* 10682 1
+ 10775 311
= 10808 10809
* 10638 1
+ 10796 59
= 10811 10812
all 10813
spec 80 10523 1449
spec 10814 17 10815
spec 10810 4953 10816
subst 10704 10715 10706 10807 10817
subst 10704 10706 10540 10712 10818
refl 10701
law 10820
subst 10703 10695 10540 10819 10821
+ 1 10698
= 10699 10823
= 10697 1
* 64 51
* 64 112
+ 10826 10827
* 10544 51
* 10544 127
+ 10829 10830
= 10831 1
+ 64 10827
+ 10544 10830
= 10834 10562
* 10544 1
* 5 70
= 10836 10837
spec 85 5 4882
spec 10838 112 10839
refl 10833
law 10841
subst 10835 10827 10521 10840 10842
+ 1 10830
= 10831 10844
spec 53 64 1449
refl 10828
law 10847
subst 10845 10826 64 10846 10848
subst 10832 10833 10686 10843 10849
* 10544 289
+ 10829 10836
= 10851 10852
* 10522 8
* 10522 5
* 10522 1
+ 10855 10856
= 10854 10857
all 10858
spec 74 64 1449
spec 10859 51 10860
spec 10853 112 10861
subst 10825 10828 10686 10850 10862
refl 10696
law 10864
subst 10824 10694 10686 10863 10865
subst 10700 10701 10687 10822 10866
* 10683 1
+ 10836 10808
= 10868 10869
* 10593 1
+ 10856 59
= 10871 10872
all 10873
spec 80 64 1449
spec 10874 10679 10875
spec 10870 4953 10876
subst 10685 10696 10687 10867 10877
subst 10685 10687 10542 10693 10878
* 10680 356
* 10683 618
= 10881 10868
= 618 1
spec 10295 51 10296
= 1 5021
= 5021 1
= 10080 193
add0 112
law 10888
refl 4988
law 10890
subst 10887 4753 112 10889 10891
addS 112 0
law 10893
subst 10886 4988 356 10892 10894
refl 4984
law 10896
subst 10885 4984 356 10895 10897
subst 10883 4984 4953 10884 10898
refl 10880
law 10900
subst 10882 356 4953 10899 10901
* 1 618
= 10535 10903
= 10534 1
+ 64 10523
+ 10906 17
+ 10544 10547
+ 10908 1
+ 10544 10576
= 10909 10910
spec 10672 10523 10673
spec 10911 17 10912
= 10534 4980
= 10533 1
* 1 10586
* 5 25
+ 10544 59
= 10917 10918
spec 73 5 9954
spec 10919 10522 10920
= 10533 59
= 10516 1
= 10516 42
spec 4886 17 4887
refl 502
law 10926
subst 10924 406 10522 10925 10927
subst 10923 10593 10586 10602 10928
refl 505
law 10930
subst 10922 502 10586 10929 10931
subst 10915 10916 10906 10921 10932
refl 506
law 10934
subst 10914 505 10906 10933 10935
subst 10905 10907 10680 10913 10936
refl 507
law 10938
subst 10904 506 10680 10937 10939
subst 10678 10880 10681 10902 10940
subst 10678 10681 10542 10879 10941
refl 508
law 10943
subst 10677 507 10542 10942 10944
subst 10538 10543 10532 10676 10945
subst 10537 508 10532 10946 10944
+ 10526 10586
+ 10523 10948
+ 10521 10949
+ 64 10950
+ 17 10951
+ 17 10546
+ 10550 10953
+ 10547 10954
+ 10545 10955
+ 10544 10956
+ 112 10957
= 10958 1
+ 17 10950
+ 64 10960
+ 112 10956
+ 10544 10962
= 10963 10562
= 10962 1
+ 17 10949
+ 10521 10966
+ 112 10955
+ 10545 10968
= 10969 10569
= 10968 1
+ 17 10948
+ 10523 10972
+ 112 10954
+ 10547 10974
= 10975 10576
= 10974 1
+ 10526 10587
+ 112 10953
+ 10550 10979
= 10980 10583
refl 10978
law 10982
subst 10981 10587 10528 10592 10983
+ 112 10583
+ 10550 113
= 10985 10986
spec 5017 10526 5018
spec 10987 10586 10988
subst 10977 10978 10529 10984 10989
refl 10973
law 10991
subst 10976 10972 10529 10990 10992
+ 112 10576
+ 10547 113
= 10994 10995
spec 5017 10523 5018
spec 10996 10948 10997
subst 10971 10973 10530 10993 10998
refl 10967
law 11000
subst 10970 10966 10530 10999 11001
+ 112 10569
+ 10545 113
= 11003 11004
spec 5017 10521 5018
spec 11005 10949 11006
subst 10965 10967 10531 11002 11007
refl 10961
law 11009
subst 10964 10960 10531 11008 11010
+ 112 10562
+ 10544 113
= 11012 11013
spec 5017 64 5018
spec 11014 10950 11015
subst 10959 10961 10532 11011 11016
= 10518 113
= 10517 1
+ 1 1113
+ 51 11020
* 11021 10586
+ 5 4878
+ 51 11023
* 11024 10953
= 11025 1
+ 10521 10705
+ 64 11027
+ 10586 11028
+ 10545 10707
+ 10544 11030
+ 10953 11031
= 11032 1
+ 10526 10522
+ 10523 11034
+ 10521 11035
+ 64 11036
+ 5 11037
+ 10550 10546
+ 10547 11039
+ 10545 11040
+ 10544 11041
+ 17 11042
= 11043 1
+ 5 11036
+ 64 11045
+ 17 11041
+ 10544 11047
= 11048 10562
= 11047 1
+ 5 11035
+ 10521 11051
+ 17 11040
+ 10545 11053
= 11054 10569
= 11053 1
+ 5 11034
+ 10523 11057
+ 17 11039
+ 10547 11059
= 11060 10576
+ 17 10583
+ 10550 25
= 11062 11063
spec 10149 10526 10150
spec 11064 10522 11065
refl 11058
law 11067
subst 11061 11057 10948 11066 11068
+ 17 10576
+ 10547 25
= 11070 11071
spec 10149 10523 10150
spec 11072 11034 11073
subst 11056 11058 10949 11069 11074
refl 11052
law 11076
subst 11055 11051 10949 11075 11077
+ 17 10569
+ 10545 25
= 11079 11080
spec 10149 10521 10150
spec 11081 11035 11082
subst 11050 11052 10950 11078 11083
refl 11046
law 11085
subst 11049 11045 10950 11084 11086
+ 17 10562
+ 10544 25
= 11088 11089
spec 10149 64 10150
spec 11090 11036 11091
subst 11044 11046 10951 11087 11092
+ 10522 11028
+ 5 11094
+ 10546 11031
+ 17 11096
= 11097 25
= 11096 1
+ 10522 11027
+ 64 11100
+ 10546 11030
+ 10544 11102
= 11103 10562
= 11102 1
+ 10522 10705
+ 10521 11106
+ 10546 10707
+ 10545 11108
= 11109 10569
= 11108 1
+ 10522 10526
+ 10523 11112
+ 10546 10550
+ 10547 11114
= 11115 10576
spec 10600 10526 10601
refl 11113
law 11118
subst 11116 11112 11034 11117 11119
+ 10546 10576
+ 10547 10598
= 11121 11122
+ 9735 8
+ 9735 1
+ 5 11125
= 11124 11126
all 11127
spec 34 10522 1449
spec 11128 10523 11129
spec 11123 10526 11130
subst 11111 11113 11035 11120 11131
refl 11107
law 11133
subst 11110 11106 11035 11132 11134
+ 10546 10569
+ 10545 10598
= 11136 11137
spec 11128 10521 11129
spec 11138 10705 11139
subst 11105 11107 11036 11135 11140
refl 11101
law 11142
subst 11104 11100 11036 11141 11143
+ 10546 10562
+ 10544 10598
= 11145 11146
spec 11128 64 11129
spec 11147 11027 11148
subst 11099 11101 11037 11144 11149
refl 11095
law 11151
subst 11098 11094 11037 11150 11152
+ 10953 1
+ 17 10598
= 11154 11155
spec 9808 10522 9809
spec 11156 11028 11157
subst 11033 11095 11038 11153 11158
subst 11033 11038 10951 11093 11159
* 51 10586
* 11020 10586
+ 11161 11162
* 51 10953
* 11023 10953
+ 11164 11165
= 11166 1
+ 10586 11162
+ 10953 11165
= 11169 11154
= 11165 1
+ 10521 10526
+ 10906 11172
+ 10545 10550
+ 10908 11174
= 11175 1
+ 10523 11172
+ 64 11177
+ 10547 11174
+ 10544 11179
= 11180 10562
+ 10547 10569
+ 10545 10576
= 11182 11183
+ 10637 1
+ 5 11185
= 10640 11186
all 11187
spec 34 10523 1449
spec 11188 10521 11189
spec 11184 10526 11190
refl 11178
law 11192
subst 11181 11177 11027 11191 11193
spec 10911 11172 10912
subst 11176 11178 11028 11194 11195
* 1113 10586
+ 10916 11197
* 5 10953
* 4878 10953
+ 11199 11200
= 11201 1
+ 10906 11197
+ 10908 11200
= 11204 10909
= 11200 1
* 1113 5
* 1113 10522
+ 11207 11208
* 4878 17
* 4878 10546
+ 11210 11211
= 11212 1
+ 10521 11208
+ 10545 11211
= 11215 10569
= 11211 1
* 112 10522
* 1 11218
* 127 10546
* 5 11220
= 11221 59
= 11220 1
* 406 112
* 4643 127
= 11225 4167
refl 11224
law 11227
subst 11226 406 10522 10925 11228
= 1 11225
* 4643 1
* 127 311
= 11231 11232
spec 4900 17 4901
spec 11233 112 11234
subst 11230 11224 11218 11235 11228
subst 11223 11224 10760 11229 11236
subst 11223 10760 10525 10771 11237
refl 11219
law 11239
subst 11222 11218 10525 11238 11240
spec 4881 10522 4883
subst 11217 11219 10526 11241 11242
refl 11214
law 11244
subst 11216 11208 10526 11243 11245
+ 1 11211
= 11212 11247
= 11210 1
* 1 148
* 5 146
= 11251 59
spec 4886 5 4887
refl 11250
law 11254
subst 11252 148 10520 11253 11255
spec 4881 5 4883
subst 11249 11250 10521 11256 11257
refl 11209
law 11259
subst 11248 11207 10521 11258 11260
subst 11213 11214 11172 11246 11261
* 4878 25
+ 11210 4879
= 11263 11264
* 17 252
* 11266 8
* 11266 5
* 11266 1
+ 11268 11269
= 11267 11270
all 11271
spec 74 1113 1449
spec 11272 5 11273
spec 11265 10522 11274
subst 11206 11209 11172 11262 11275
refl 11203
law 11277
subst 11205 11197 11172 11276 11278
+ 1 11200
= 11201 11280
refl 11198
law 11282
subst 11281 10916 10906 10921 11283
subst 11202 11203 11173 11279 11284
* 11023 1
+ 59 4879
= 11286 11287
spec 79 1113 9980
spec 11288 10586 11289
subst 11171 11198 11173 11285 11290
subst 11171 11173 11028 11196 11291
refl 11168
law 11293
subst 11170 11162 11028 11292 11294
+ 1 11165
= 11166 11296
= 11164 1
* 51 10522
+ 218 11299
* 51 10546
+ 5546 11301
= 11302 1
+ 5 11299
+ 17 11301
= 11305 25
spec 56 10522 1449
refl 11304
law 11308
subst 11306 11299 10522 11307 11309
+ 1 11301
= 11302 11311
spec 56 5 1449
refl 11300
law 11314
subst 11312 218 5 11313 11315
subst 11303 11304 10586 11310 11316
* 51 25
+ 5546 55
= 11318 11319
* 51 8
+ 218 55
= 11321 11322
all 11323
spec 74 51 1449
spec 11324 5 11325
spec 11320 10522 11326
subst 11298 11300 10586 11317 11327
refl 11163
law 11329
subst 11297 11161 10586 11328 11330
subst 11167 11168 11029 11295 11331
* 11024 1
+ 55 11286
= 11333 11334
spec 10069 11020 10070
spec 11335 10586 11336
subst 11026 11163 11029 11332 11337
subst 11026 11029 10951 11160 11338
* 11021 502
* 11024 10516
= 11341 11333
refl 11340
law 11343
subst 11342 502 10586 10929 11344
* 1 10516
= 10517 11346
= 723 1
+ 11020 51
+ 11023 51
= 11350 1
+ 51 1113
+ 1 11352
+ 5 289
+ 51 8
= 11354 11355
spec 34 1 1449
spec 33 51 11357
spec 11356 1113 11358
+ 1113 51
+ 1 11360
+ 4878 51
+ 5 11362
= 11363 8
+ 4878 1
+ 1 4878
= 11365 11366
spec 15 1113 1449
spec 11367 51 11368
refl 11361
law 11370
subst 11364 11360 11352 11369 11371
+ 11023 1
+ 5 11365
= 11373 11374
spec 22 1113 9850
spec 11375 51 11376
subst 11351 11361 11353 11372 11377
subst 11351 11353 11021 11359 11378
s 11020
= 1 11350
+ 11020 0
s 11382
+ 11023 0
s 11384
= 11385 193
add0 11020
law 11387
refl 11383
law 11389
subst 11386 11382 11020 11388 11390
addS 11020 0
law 11392
subst 11351 11383 11380 11391 11393
refl 11349
law 11395
subst 11381 11349 11380 11394 11396
= 723 193
= 625 1
* 4953 1
* 5009 5
= 11401 1
+ 55 311
+ 218 4330
= 11404 1
+ 1 311
+ 5 4330
= 11407 8
refl 11406
law 11409
subst 11408 311 1113 4888 11410
+ 1 4330
= 11404 11412
refl 11403
law 11414
subst 11413 55 1 10451 11415
subst 11405 11406 11020 11411 11416
* 5009 1
+ 55 4244
= 11418 11419
spec 10069 112 10070
spec 11420 1 11421
subst 11402 11403 11020 11417 11422
= 625 64
refl 361
law 11425
subst 11424 356 4953 10899 11426
subst 11399 11400 11020 11423 11427
refl 501
law 11429
subst 11398 361 11020 11428 11430
subst 11348 11380 11349 11397 11431
subst 11348 11349 11021 11379 11432
refl 503
law 11434
subst 11347 501 11021 11433 11435
subst 11019 11340 11022 11345 11436
subst 11019 11022 10951 11339 11437
refl 504
law 11439
subst 11018 503 10951 11438 11440
subst 10519 10952 10532 11017 11441
subst 10519 10532 508 10947 11442
gen 11443
gen 11444
gen 11445
gen 11446
mp 513 10515 11447
intro 11448
imp 480 9277
all 11450
imp 11451 89
all 11452
imp 11453 89
imp 204 11454
all 11455
spec 11455 1 1449
spec 92 1 1449
mp 92 11457 11458
intro 11459
imp 360 9277
all 11461
imp 11462 89
all 11463
imp 11464 89
imp 436 11465
imp 11455 11466
all 11467
= 7 0
imp 11469 89
all 11470
imp 11471 89
imp 11472 491
all 11473
imp 11474 89
all 11475
imp 11476 89
imp 97 11477
ind 11455
* 6 112
s 11480
* 11481 1
* 238 0
s 11483
= 11482 11484
imp 11485 89
all 11486
imp 11487 89
imp 11472 11488
all 11489
spec 11475 0 1449
imp 97 186
imp 236 11492
spec 3578 0 3579
spec 11493 1 11494
mp 11472 11495 1449
mp 97 11496 6076
mp 180 3569 11497
intro 11498
dne 11499
intro 11500
gen 11501
mp 11490 11491 11502
intro 11503
intro 11504
mp 11478 11479 11505
spec 8482 5 8483
mp 102 11507 8485
mp 436 11508 1449
mp 204 1449 11509
= 7 618
imp 11511 89
all 11512
imp 11513 89
* 7959 17
s 11515
= 9287 11516
imp 11517 89
all 11518
imp 11519 89
imp 11514 11520
all 11521
imp 11522 89
all 11523
imp 11524 89
* 441 5
= 11526 9481
imp 11527 89
all 11528
imp 11529 89
imp 11530 89
all 11531
* 571 5
= 11533 9492
imp 11534 89
all 11535
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
imp 950 11540
imp 2042 11541
imp 7957 11542
imp 1266 11543
imp 7538 8007
imp 302 11545
all 11546
* 742 5
s 9517
= 11548 11549
imp 11550 89
all 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 436 11556
imp 8088 11557
imp 11547 11558
imp 8003 11559
all 11560
= 59 747
imp 11562 89
all 11563
imp 11564 89
imp 421 11565
imp 302 11566
all 11567
* 775 5
* 7271 1
s 11570
= 11569 11571
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
all 11576
imp 11577 89
imp 436 11578
imp 432 11579
imp 11568 11580
imp 3187 11581
all 11582
all 11583
spec 457 112 1449
spec 11584 17 11585
spec 11561 17 11586
spec 11544 5 11587
mp 417 11588 1449
mp 428 11589 1449
mp 1968 11590 2169
mp 797 11591 1449
= 7 620
imp 11593 89
all 11594
imp 11595 89
* 9622 17
s 11597
= 9650 11598
imp 11599 89
all 11600
imp 11601 89
imp 11596 11602
all 11603
imp 11604 89
all 11605
imp 11606 89
= 7 846
imp 11608 89
all 11609
imp 11610 89
* 8232 1
* 8263 17
s 11613
= 11612 11614
imp 11615 89
all 11616
imp 11617 89
imp 11611 11618
all 11619
imp 11620 89
all 11621
imp 11622 89
* 127 11598
+ 11624 17
* 9622 11625
s 11626
= 9650 11627
imp 11628 89
all 11629
imp 11630 89
imp 11596 11631
all 11632
* 17 9481
+ 11634 1
spec 11621 11635 1449
* 775 1
= 11637 5
imp 11638 89
all 11639
imp 11640 89
s 9727
* 9336 11642
* 112 11642
+ 11644 5
* 7959 11645
s 11646
= 1 11627
* 9622 1
s 11649
* 127 11650
+ 11651 1
* 9622 11652
s 11653
* 9624 11650
= 11654 11655
* 8263 1
s 11657
* 5 11658
+ 11659 1
* 8263 11660
s 11661
* 8263 5
s 11663
* 11664 11658
= 11662 11665
all 11666
spec 468 7959 1449
spec 11667 112 11668
spec 11656 5 11669
refl 11647
law 11671
subst 11648 11647 11643 11670 11672
= 1 127
imp 11674 89
* 9624 11598
= 9650 11676
imp 11677 89
all 11678
imp 11679 89
* 8263 252
s 11681
= 11637 11682
imp 11683 89
all 11684
imp 11685 89
* 11682 5
= 11637 11687
imp 11688 89
all 11689
imp 11690 89
imp 11686 11691
= 9574 17
imp 11693 89
all 11694
imp 11695 89
= 9574 69
imp 11697 89
all 11698
imp 11699 89
imp 11696 11700
all 11701
* 193 569
s 11703
spec 322 11704 1449
spec 11702 9336 11705
spec 11692 11642 11706
= 11612 11682
imp 11708 89
all 11709
imp 11710 89
imp 1340 11711
spec 11712 1 1449
spec 209 127 9227
spec 325 1 1449
spec 324 127 11715
mp 11596 11716 1449
mp 3389 11714 11717
mp 11675 11718 1449
mp 3090 11713 11719
mp 9654 11707 11720
mp 11680 1449 11721
intro 11722
* 8263 112
s 11724
* 11682 11725
= 11612 11726
imp 11727 89
all 11728
imp 11729 89
subst 2453 1 127 1449 2493
* 846 747
s 11732
* 11733 1
= 11734 5
imp 11735 89
all 11736
imp 11737 89
* 11642 9336
= 1 11676
* 9624 1
* 1 9624
= 11741 11742
spec 66 9336 1449
spec 11743 11642 11744
refl 11643
law 11746
subst 11740 11643 11739 11745 11747
* 7241 1
= 11749 11598
imp 11750 89
all 11751
imp 11752 89
= 11734 11725
imp 11754 89
all 11755
imp 11756 89
* 11725 5
= 11734 11758
imp 11759 89
all 11760
imp 11761 89
imp 11757 11762
* 2193 780
s 11764
* 11765 1
= 11766 17
imp 11767 89
all 11768
imp 11769 89
= 11766 69
imp 11771 89
all 11772
imp 11773 89
imp 11770 11774
all 11775
spec 322 7212 1449
spec 11776 11642 11777
spec 11763 9336 11778
* 7212 17
= 11780 11642
spec 11751 17 1449
mp 11781 11782 1449
intro 11783
mp 11753 11779 11784
subst 11738 11739 11643 11748 11785
subst 11730 127 1 11731 11786
mp 11680 1449 11787
intro 11788
mp 11675 11723 11789
intro 11790
dne 11791
subst 11641 11643 11647 11673 11792
intro 11793
gen 11794
mp 11633 11636 11795
intro 11796
mp 11623 1449 11797
intro 11798
gen 11799
mp 11529 1449 11800
intro 11801
dne 11802
mp 11607 1449 11803
intro 11804
gen 11805
mp 11532 11592 11806
intro 11807
dne 11808
mp 11525 1449 11809
intro 11810
gen 11811
mp 11453 11510 11812
intro 11813
dne 11814
intro 11815
intro 11816
gen 11817
mp 11468 11506 11818
mp 11456 11460 11819
intro 11820
intro 11821
gen 11822
gen 11823
mp 500 11449 11824
intro 11825
s 148
* 17 11827
+ 11828 5
* 112 11829
s 11830
= 11831 1
* 17 17
* 5 11833
* 1 11834
+ 6165 10544
+ 11835 11836
+ 51 11837
s 406
* 11839 11827
= 1 11840
= 11840 1
+ 51 10544
+ 51 6165
* 11843 11844
+ 51 10522
+ 51 10520
* 11846 11847
= 11848 1
+ 11835 10544
+ 11844 11850
* 5 10525
+ 11852 10522
+ 11847 11853
= 11854 1
+ 6165 11850
+ 51 11856
+ 10520 11853
+ 51 11858
= 11859 289
+ 11852 1
+ 10520 11861
+ 10520 1
+ 11852 11863
= 11862 11864
+ 6334 8
+ 6334 1
+ 5 11867
= 11866 11868
all 11869
spec 34 6165 1449
spec 11870 11835 11871
spec 11865 10544 11872
refl 11857
law 11874
subst 11860 11856 11837 11873 11875
+ 11847 1
+ 51 11863
= 11877 11878
+ 10065 1
= 11880 11355
all 11881
spec 23 51 1449
spec 11882 6165 11883
spec 11879 11850 11884
subst 11855 11857 11838 11876 11885
* 51 11844
* 10544 11844
+ 11887 11888
* 51 11847
* 10522 11847
+ 11890 11891
= 11892 1
+ 11844 11888
+ 11847 11891
= 11895 11877
= 11891 1
+ 10544 11835
+ 10522 1
+ 1 10522
= 11899 11900
spec 15 10544 1449
spec 11901 11835 11902
* 10544 6165
+ 10829 11904
* 10522 51
* 10522 10520
+ 11906 11907
= 11908 1
+ 10544 11904
+ 10522 11907
= 11911 11899
= 11907 1
* 1 11833
* 5 11914
* 5 10524
* 17 11916
= 11917 1
* 64 11833
spec 10838 11833 10839
* 59 11833
* 69 10524
* 1 10524
= 11922 11923
= 70 6165
spec 66 5 1449
spec 11925 1 11926
refl 11921
law 11928
subst 11924 59 64 11927 11929
= 1 11922
* 148 1
* 112 59
= 11932 11933
all 11934
spec 86 5 1449
spec 11935 1 11936
spec 84 11833 11937
subst 11931 11921 11915 11938 11929
subst 11918 11921 11919 11930 11939
subst 11918 11919 11835 11920 11940
* 17 6165
* 5 11942
* 112 10520
* 17 11944
= 11945 70
= 11944 1
* 6165 17
* 10520 1
* 5 311
= 11949 11950
spec 85 17 4882
spec 11951 17 11952
* 70 17
* 148 112
= 11955 1113
= 311 1113
spec 66 17 1449
spec 11957 1 11958
refl 11954
law 11960
subst 11956 70 6165 11959 11961
= 1 11955
spec 10768 1 10769
spec 11934 17 11964
subst 11963 11954 11942 11965 11961
subst 11947 11954 11948 11962 11966
subst 11947 11948 11914 11953 11967
refl 11943
law 11969
subst 11946 11942 11914 11968 11970
* 17 311
= 10856 11972
spec 11935 17 11936
spec 11973 6165 11974
subst 11913 11943 11915 11971 11975
subst 11913 11915 11835 11941 11976
refl 11910
law 11978
subst 11912 11904 11835 11977 11979
+ 1 11907
= 11908 11981
spec 53 10544 1449
refl 11905
law 11984
subst 11982 10829 10544 11983 11985
subst 11909 11910 11898 11980 11986
* 10522 289
+ 11906 10856
= 11988 11989
* 10546 8
* 10546 5
+ 11992 10765
= 11991 11993
all 11994
spec 74 10544 1449
spec 11995 51 11996
spec 11990 6165 11997
subst 11897 11905 11898 11987 11998
subst 11897 11898 11850 11903 11999
refl 11894
law 12001
subst 11896 11888 11850 12000 12002
+ 1 11891
= 11892 12004
= 11890 1
* 51 51
* 51 6165
+ 12007 12008
* 51 10520
+ 12007 12010
= 12011 1
+ 51 12008
+ 51 12010
= 12014 289
spec 56 6165 1449
refl 12013
law 12017
subst 12015 12008 6165 12016 12018
+ 1 12010
= 12011 12020
spec 56 51 1449
refl 12009
law 12023
subst 12021 12007 51 12022 12024
subst 12012 12013 11844 12019 12025
* 51 289
+ 12007 55
= 12027 12028
spec 11324 51 11325
spec 12029 6165 12030
subst 12006 12009 11844 12026 12031
refl 11889
law 12033
subst 12005 11887 11844 12032 12034
subst 11893 11894 11851 12003 12035
* 11846 1
+ 55 10856
= 12037 12038
spec 10069 10544 10070
spec 12039 11844 12040
subst 11849 11889 11851 12036 12041
subst 11849 11851 11838 11886 12042
* 11843 459
* 11846 11827
= 12045 12037
= 11827 1
+ 6165 51
+ 1 10520
= 11863 12049
spec 15 6165 1449
spec 12050 51 12051
s 6165
+ 10520 51
= 1 12054
= 12054 1
+ 6165 0
s 12057
+ 10520 0
s 12059
= 12060 193
add0 6165
law 12062
refl 12058
law 12064
subst 12061 12057 6165 12063 12065
addS 6165 0
law 12067
subst 12056 12058 12053 12066 12068
refl 12048
law 12070
subst 12055 12048 12053 12069 12071
= 11827 193
refl 459
law 12074
subst 12073 70 6165 11959 12075
subst 12047 12053 12048 12072 12076
subst 12047 12048 11844 12052 12077
refl 12044
law 12079
subst 12046 459 11844 12078 12080
* 1 11827
= 11840 12082
= 11839 1
+ 10544 51
spec 11901 51 11902
s 10544
+ 10522 51
= 1 12088
= 12088 1
+ 10544 0
s 12091
+ 10522 0
s 12093
= 12094 193
add0 10544
law 12096
refl 12092
law 12098
subst 12095 12091 10544 12097 12099
addS 10544 0
law 12101
subst 12090 12092 12087 12100 12102
refl 12085
law 12104
subst 12089 12085 12087 12103 12105
= 11839 193
spec 11957 5 11958
refl 464
law 12109
subst 12107 69 10544 12108 12110
subst 12084 12087 12085 12106 12111
subst 12084 12085 11843 12086 12112
refl 465
law 12114
subst 12083 464 11843 12113 12115
subst 11842 12044 11845 12081 12116
subst 11842 11845 11838 12043 12117
subst 11841 465 11838 12118 12115
+ 11837 51
+ 10520 10522
+ 11852 12121
+ 12122 51
= 12123 1
+ 51 11836
+ 11835 12125
+ 11852 289
+ 51 11861
= 12127 12128
* 17 10549
+ 12130 8
+ 12130 1
+ 5 12132
= 12131 12133
all 12134
spec 34 11835 1449
spec 12135 51 12136
spec 12129 11836 12137
+ 11836 51
+ 11835 12139
+ 12121 51
+ 11852 12141
= 12142 11861
= 12141 1
+ 6165 11843
+ 10520 289
= 12146 11878
spec 11870 51 11871
spec 12147 10544 12148
+ 6165 12085
+ 10520 12088
= 12151 11863
refl 12150
law 12153
subst 12152 12085 11843 12086 12154
+ 12121 1
+ 10520 11899
= 12156 12157
+ 6334 5
+ 12159 1
= 12160 11866
all 12161
spec 23 6165 1449
spec 12162 10544 12163
spec 12158 51 12164
subst 12144 12150 12145 12155 12165
subst 12144 12145 12125 12149 12166
refl 12140
law 12168
subst 12143 12139 12125 12167 12169
+ 12122 1
+ 11852 12156
= 12171 12172
+ 12130 5
+ 12174 1
= 12175 12131
all 12176
spec 23 11835 1449
spec 12177 11836 12178
spec 12173 51 12179
subst 12124 12140 12126 12170 12180
subst 12124 12126 11838 12138 12181
s 11837
= 1 12123
+ 11837 0
s 12185
+ 12122 0
s 12187
= 12188 193
add0 11837
law 12190
refl 12186
law 12192
subst 12189 12185 11837 12191 12193
addS 11837 0
law 12195
subst 12124 12186 12183 12194 12196
refl 12120
law 12198
subst 12184 12120 12183 12197 12199
= 11831 193
= 11830 1
* 1 10544
+ 12203 5
+ 1 12204
* 17 12205
* 5 10522
+ 12207 17
+ 5 12208
* 112 12209
= 12210 1
* 17 12204
+ 70 12212
* 112 12208
+ 148 12214
= 12215 1
+ 6165 12212
+ 10520 12214
= 12218 11863
= 12214 1
* 17 12203
+ 12221 69
* 112 12207
+ 12223 406
= 12224 1
+ 11835 69
+ 11852 406
= 12227 11861
refl 12226
law 12229
subst 12228 69 10544 12108 12230
+ 1 406
= 12224 12232
= 12223 1
* 17 10544
* 1 12235
* 5 11218
= 12237 59
= 11218 1
* 10544 17
spec 11973 17 11974
* 69 17
= 11224 1113
refl 12242
law 12244
subst 12243 69 10544 12108 12245
= 1 11224
* 406 1
* 112 70
= 12248 12249
spec 10768 5 10769
spec 12250 17 12251
subst 12247 12242 12235 12252 12245
subst 12239 12242 12240 12246 12253
subst 12239 12240 11834 12241 12254
refl 12236
law 12256
subst 12238 12235 11834 12255 12257
* 6165 10544
spec 11951 10544 11952
* 70 10544
* 148 10522
= 12262 10523
refl 12261
law 12264
subst 12263 70 6165 11959 12265
= 1 12262
spec 11934 10544 11964
subst 12267 12261 12221 12268 12265
subst 12234 12261 12259 12266 12269
subst 12234 12259 12236 12260 12270
subst 12234 12236 11835 12258 12271
refl 12222
law 12273
subst 12233 12221 11835 12272 12274
subst 12225 12226 11850 12231 12275
+ 12207 1
* 112 12277
+ 12223 311
= 12278 12279
spec 10738 12203 10739
spec 12280 5 12281
subst 12220 12222 11850 12276 12282
refl 12217
law 12284
subst 12219 12212 11850 12283 12285
+ 1 12214
= 12215 12287
refl 12213
law 12289
subst 12288 70 6165 11959 12290
subst 12216 12217 11856 12286 12291
spec 10738 1 10739
spec 9917 12204 12293
subst 12211 12213 11856 12292 12294
subst 12211 11856 11837 11873 12295
= 11830 311
= 11829 1
+ 12204 1
+ 12208 5
= 12300 1
+ 12203 13
+ 12207 8
+ 5 12277
= 12303 12304
* 17 10546
+ 12306 8
+ 12306 1
+ 5 12308
= 12307 12309
all 12310
spec 34 12203 1449
spec 12311 1 12312
spec 12305 5 12313
+ 12203 8
+ 12207 18
= 12316 12277
refl 12315
law 12318
subst 12317 8 13 10107 12319
+ 12208 1
+ 12207 25
= 12321 12322
+ 12306 5
+ 12324 1
= 12325 12307
all 12326
spec 23 12203 1449
spec 12327 5 12328
spec 12323 1 12329
subst 12301 12315 12302 12320 12330
subst 12301 12302 12205 12314 12331
= 11829 13
= 11828 1
* 5 11844
* 17 11847
= 12336 1
+ 5 12203
spec 9250 12203 9251
* 5 6165
+ 9901 12340
* 17 10520
+ 9904 12342
= 12343 1
+ 5 12340
+ 17 12342
= 12346 25
= 12342 1
* 64 17
spec 10838 17 10839
* 59 17
* 69 112
= 12352 1113
refl 12351
law 12354
subst 12353 59 64 11927 12355
= 1 12352
spec 84 17 11937
subst 12357 12351 12340 12358 12355
subst 12348 12351 12349 12356 12359
subst 12348 12349 12203 12350 12360
refl 12345
law 12362
subst 12347 12340 12203 12361 12363
+ 1 12342
= 12343 12365
refl 12341
law 12367
subst 12366 9901 5 4720 12368
subst 12344 12345 12338 12364 12369
spec 9933 6165 9934
subst 12337 12341 12338 12370 12371
subst 12337 12338 12204 12339 12372
= 11828 70
refl 460
law 12375
subst 12374 459 11844 12078 12376
subst 12334 12335 12204 12373 12377
refl 461
law 12379
subst 12333 460 12204 12378 12380
subst 12298 12299 12205 12332 12381
refl 462
law 12383
subst 12297 461 12205 12382 12384
subst 12202 12206 11837 12296 12385
refl 463
law 12387
subst 12201 462 11837 12386 12388
subst 11832 12183 12120 12200 12389
subst 11832 12120 11838 12182 12390
subst 11832 11838 465 12119 12391
gen 12392
gen 12393
gen 12394
mp 469 11826 12395
intro 12396
* 6585 5
* 7212 1
s 12399
= 12398 12400
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
all 12405
imp 12406 89
= 58 252
imp 12408 89
all 12409
spec 7956 193 1449
spec 293 1 1449
mp 293 12411 12412
= 113 127
imp 12414 89
all 12415
imp 12416 89
imp 692 186
imp 3183 12418
spec 3578 17 3579
spec 12419 112 12420
+ 193 5
= 12422 17
spec 478 5 1449
+ 6 17
= 12425 1
+ 51 13
+ 168 5
= 1 12428
= 12428 1
+ 4951 5
= 12431 1
+ 51 18
= 12433 289
refl 11355
law 12435
subst 12434 8 13 10107 12436
+ 4951 1
+ 51 25
= 12438 12439
spec 11882 5 11883
spec 12440 1 12441
subst 12432 11355 12427 12437 12442
= 12428 13
= 168 1
+ 5 51
spec 9250 51 9251
= 1 4979
= 4979 1
+ 5 0
s 12450
= 4987 193
add0 5
law 12453
refl 12451
law 12455
subst 12452 12450 5 12454 12456
addS 5 0
law 12458
subst 12449 12451 6 12457 12459
refl 12446
law 12461
subst 12448 12446 6 12460 12462
subst 12445 12446 10065 12447 12463
refl 7
law 12465
subst 12444 6 10065 12464 12466
subst 12430 11880 12427 12443 12467
subst 12429 7 12427 12468 12466
+ 289 5
spec 11882 1 11883
spec 11881 5 12471
= 12425 42
= 6 1
+ 1 51
spec 15 1 1449
spec 14 51 12476
= 1 12446
= 12446 1
+ 1 0
s 12480
= 12451 193
add0 1
law 12483
refl 12481
law 12485
subst 12482 12480 1 12484 12486
addS 1 0
law 12488
subst 12479 12481 193 12487 12489
refl 12475
law 12491
subst 12478 12475 193 12490 12492
subst 12474 12475 289 12477 12493
refl 12422
law 12495
subst 12473 193 289 12494 12496
subst 12426 12470 12427 12472 12497
subst 12426 12427 7 12469 12498
subst 12426 7 17 1449 12499
mp 12423 12424 12500
intro 12501
mp 480 12421 12502
mp 12417 12503 1449
mp 950 12413 12504
* 8110 5
s 11749
= 12506 12507
imp 12508 89
all 12509
imp 12510 89
imp 12511 89
all 12512
imp 12513 89
* 6585 1
* 6584 6584
* 6584 12516
s 12517
= 12515 12518
imp 12519 89
all 12520
= 289 6584
imp 12522 89
all 12523
imp 12524 89
spec 404 437 1449
= 289 625
imp 12527 89
all 12528
imp 12529 89
imp 302 12530
imp 9428 12531
spec 309 168 1449
spec 12532 252 12533
mp 9424 12534 9459
mp 8003 12535 1449
mp 12525 12526 12536
* 620 747
s 12538
* 12539 5
s 11734
= 12540 12541
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
all 12546
imp 12547 89
* 618 17
* 618 8109
* 12549 12550
+ 12551 5
* 8110 12552
= 12553 12507
imp 12554 89
all 12555
imp 12556 89
* 356 6584
* 4359 12558
+ 12559 1
spec 12546 12560 1449
* 6585 12560
* 7212 12559
s 12563
= 12562 12564
spec 12555 12559 1449
= 12553 1
* 6585 12559
+ 12568 12515
* 8110 12551
+ 12570 12506
= 12571 1
+ 12568 12518
* 8109 8109
* 8109 12574
s 12575
+ 12570 12576
= 12577 1
* 570 12559
s 12579
+ 12568 12580
* 7150 12551
s 12582
+ 12570 12583
= 12584 1
+ 6585 570
* 12586 12559
s 12587
+ 8110 7150
* 12589 12551
s 12590
* 1 12551
s 12592
= 12591 12593
= 1 7241
= 7241 1
+ 356 168
* 12597 569
s 12598
+ 618 356
* 12600 576
s 12601
= 12602 1
+ 6584 570
s 12604
= 1 12589
+ 8110 1
+ 8109 1
s 12608
= 12607 12609
spec 11 6584 1449
spec 12610 570 12611
refl 12586
law 12613
subst 12606 12586 12605 12612 12614
= 12602 193
* 12600 1
+ 628 361
= 12617 12618
+ 620 5
* 12620 1
+ 8711 59
= 12621 12622
all 12623
spec 80 356 1449
spec 12624 168 12625
spec 12619 569 12626
refl 12599
law 12628
subst 12616 12598 12604 12627 12629
subst 12603 12605 12586 12615 12630
s 2613
= 7241 12632
+ 356 17
s 12634
= 1 12600
addS 356 17
law 12637
refl 12597
law 12639
subst 12636 12597 12635 12638 12640
= 620 193
+ 618 112
= 1 12643
refl 12634
law 12645
subst 12644 12634 127 1449 12646
refl 618
law 12648
subst 12642 127 12634 12647 12649
subst 10076 12635 12597 12641 12650
refl 7212
law 12652
subst 12633 618 12597 12651 12653
subst 12596 12599 12586 12631 12654
subst 12595 7212 12586 12655 12653
refl 12588
law 12657
subst 12594 12586 7212 12656 12658
+ 12568 12579
s 12660
+ 12570 12582
s 12662
= 12663 193
= 1 12590
* 12589 1
* 8110 1
* 7150 1
+ 12667 12668
= 12666 12669
+ 12539 5
* 12671 1
* 12539 1
+ 12673 59
= 12672 12674
all 12675
spec 80 6585 1449
spec 12676 570 12677
spec 12670 12559 12678
refl 12587
law 12680
subst 12665 12587 12660 12679 12681
refl 12661
law 12683
subst 12664 12660 12587 12682 12684
addS 12568 12579
law 12686
subst 12585 12661 12588 12685 12687
subst 12585 12588 12564 12659 12688
+ 12570 193
= 12577 12690
= 1 12582
= 12582 1
* 168 4359
* 569 12558
* 12694 12695
* 576 12550
* 1 12697
= 12698 12575
* 356 12549
= 1 12700
= 12700 1
* 168 5
* 356 12703
* 356 17
* 618 12705
= 12706 628
refl 12704
law 12708
subst 12707 12703 569 1449 12709
+ 12207 10520
+ 10544 12711
+ 5 12712
= 1 12706
= 12706 1
+ 5 10544
* 4953 12716
* 5009 10527
= 12718 1
+ 12716 12711
+ 10527 1
+ 17 11899
= 12721 12722
spec 9808 10544 9809
spec 12723 12711 12724
* 51 12716
* 112 12716
+ 12726 12727
* 51 10527
* 127 10527
+ 12729 12730
= 12731 1
+ 12716 12727
+ 10527 12730
= 12734 12721
= 12730 1
+ 10520 12207
+ 1 6334
= 11867 12738
spec 15 10520 1449
spec 12739 12207 12740
* 112 10544
+ 148 12742
* 127 10522
+ 146 12744
= 12745 1
+ 10520 12742
+ 6334 12744
= 12748 11867
= 12744 1
* 5 406
* 17 4643
= 12752 70
refl 12751
law 12754
subst 12753 406 10522 10925 12755
* 10520 17
* 6334 1
* 17 4244
= 12758 12759
spec 11935 112 11936
spec 12760 17 12761
* 148 17
* 146 112
= 12764 1113
refl 12763
law 12766
subst 12765 148 10520 11253 12767
= 1 12764
* 146 1
* 127 70
= 12770 12771
spec 4900 5 4901
spec 12772 17 12773
subst 12769 12763 12742 12774 12767
subst 12750 12763 12757 12768 12775
subst 12750 12757 12751 12762 12776
subst 12750 12751 12207 12756 12777
refl 12747
law 12779
subst 12749 12742 12207 12778 12780
+ 1 12744
= 12745 12782
refl 12743
law 12784
subst 12783 148 10520 11253 12785
subst 12746 12747 12737 12781 12786
* 127 25
+ 146 4244
= 12788 12789
* 252 8
+ 4896 4249
= 12791 12792
all 12793
spec 74 112 1449
spec 12794 5 12795
spec 12790 10544 12796
subst 12736 12743 12737 12787 12797
subst 12736 12737 12711 12741 12798
refl 12733
law 12800
subst 12735 12727 12711 12799 12801
+ 1 12730
= 12731 12803
= 12729 1
* 51 10544
+ 218 12806
+ 5546 11299
= 12808 1
+ 5 12806
+ 17 11299
= 12811 25
spec 56 10544 1449
refl 12810
law 12814
subst 12812 12806 10544 12813 12815
+ 1 11299
= 12808 12817
refl 12807
law 12819
subst 12818 218 5 11313 12820
subst 12809 12810 12716 12816 12821
spec 11320 10544 11326
subst 12805 12807 12716 12822 12823
refl 12728
law 12825
subst 12804 12726 12716 12824 12826
subst 12732 12733 12720 12802 12827
spec 11420 12716 11421
subst 12719 12728 12720 12828 12829
subst 12719 12720 12713 12725 12830
* 4953 12703
* 5009 12705
= 12833 11418
= 12705 1
* 4951 5
* 4953 17
= 12837 1
+ 218 69
+ 5546 406
= 12840 1
+ 5 69
+ 17 406
= 12843 25
refl 12842
law 12845
subst 12844 69 10544 12108 12846
= 12840 12232
refl 12839
law 12849
subst 12848 218 5 11313 12850
subst 12841 12842 12716 12847 12851
= 11400 11403
spec 10069 17 10070
spec 12853 5 12854
subst 12838 12839 12716 12852 12855
= 12705 6165
refl 12703
law 12858
subst 12857 168 4951 4999 12859
subst 12835 12836 12716 12856 12860
refl 12832
law 12862
subst 12834 12703 12716 12861 12863
* 1 12705
= 12706 12865
subst 12866 356 4953 10899 12709
subst 12715 12832 12717 12864 12867
subst 12715 12717 12713 12831 12868
subst 12714 12704 12713 12869 12709
+ 5 10520
* 4951 12871
+ 17 6334
* 4953 12873
= 12874 1
+ 10544 12207
+ 12871 12876
+ 10522 12306
+ 12873 12878
= 12879 1
+ 10520 12876
+ 5 12881
+ 6334 12878
+ 17 12883
= 12884 25
= 12883 1
+ 10544 12737
+ 6334 12306
+ 10522 12888
= 12889 11899
refl 12887
law 12891
subst 12890 12737 12711 12741 12892
+ 6334 11899
+ 10522 11867
= 12894 12895
+ 854 8
+ 854 1
+ 5 12898
= 12897 12899
all 12900
spec 34 10520 1449
spec 12901 10544 12902
spec 12896 12207 12903
subst 12886 12887 12712 12893 12904
refl 12882
law 12906
subst 12885 12881 12712 12905 12907
+ 12873 1
+ 17 11867
= 12909 12910
spec 9808 10520 9809
spec 12911 12876 12912
subst 12880 12882 12713 12908 12913
* 51 12871
* 17 12871
+ 12915 12916
* 51 12873
* 112 12873
+ 12918 12919
= 12920 1
+ 12871 12916
+ 12873 12919
= 12923 12909
= 12919 1
+ 69 12342
* 112 6334
+ 406 12927
= 12928 1
+ 10544 12342
+ 10522 12927
= 12931 11899
= 12927 1
* 10544 112
spec 11973 112 11974
* 406 127
= 12936 4167
refl 12352
law 12938
subst 12937 69 10544 12108 12939
= 1 12936
spec 12250 112 12251
subst 12941 12352 12342 12942 12939
subst 12933 12352 12934 12940 12943
subst 12933 12934 12207 12935 12944
refl 12930
law 12946
subst 12932 12342 12207 12945 12947
+ 1 12927
= 12928 12949
refl 12926
law 12951
subst 12950 69 10544 12108 12952
subst 12929 12930 12876 12948 12953
* 112 25
+ 406 311
= 12955 12956
spec 10738 5 10739
spec 12957 10520 12958
subst 12925 12926 12876 12954 12959
refl 12922
law 12961
subst 12924 12916 12876 12960 12962
+ 1 12919
= 12920 12964
= 12918 1
+ 218 12010
* 51 6334
+ 5546 12968
= 12969 1
+ 5 12010
+ 17 12968
= 12972 25
spec 56 10520 1449
refl 12971
law 12975
subst 12973 12010 10520 12974 12976
+ 1 12968
= 12969 12978
refl 12967
law 12980
subst 12979 218 5 11313 12981
subst 12970 12971 12871 12977 12982
spec 11320 10520 11326
subst 12966 12967 12871 12983 12984
refl 12917
law 12986
subst 12965 12915 12871 12985 12987
subst 12921 12922 12877 12963 12988
spec 12853 12871 12854
subst 12875 12917 12877 12989 12990
subst 12875 12877 12713 12914 12991
* 4951 4359
* 4953 12549
= 12994 11400
= 12549 1
* 4953 5
* 5009 17
= 12998 1
+ 218 148
+ 5546 146
= 13001 1
+ 5 148
+ 17 146
= 13004 25
refl 13003
law 13006
subst 13005 148 10520 11253 13007
+ 1 146
= 13001 13009
refl 13000
law 13011
subst 13010 218 5 11313 13012
subst 13002 13003 12871 13008 13013
spec 11420 5 11421
subst 12999 13000 12871 13014 13015
= 12549 6165
refl 4359
law 13018
subst 13017 356 4953 10899 13019
subst 12996 12997 12871 13016 13020
refl 12993
law 13022
subst 12995 4359 12871 13021 13023
* 1 12549
= 12700 13025
refl 12694
law 13027
subst 13026 168 4951 4999 13028
subst 12702 12993 12872 13024 13029
subst 12702 12872 12713 12992 13030
subst 12702 12713 12704 12870 13031
subst 12702 12704 6584 12710 13032
subst 12701 12694 6584 13033 13028
* 8109 1
= 13035 12575
= 1 12697
= 12697 1
* 569 356
* 13039 6584
* 576 618
* 13041 8109
* 1 8109
= 13042 13043
* 576 1
= 13045 2613
spec 66 569 1449
spec 13046 356 13047
refl 13040
law 13049
subst 13044 13039 6584 13048 13050
= 1 13042
* 13041 1
* 576 628
= 13053 13054
* 747 5
* 13056 1
* 747 59
= 13057 13058
all 13059
spec 86 569 1449
spec 13060 356 13061
spec 13055 6584 13062
subst 13052 13040 12695 13063 13050
subst 13038 13040 12516 13051 13064
refl 12695
law 13066
subst 13037 12695 12516 13065 13067
refl 12517
law 13069
subst 13036 12516 12695 13068 13070
subst 12699 6584 12694 13034 13071
* 12549 1
* 7150 13073
* 12700 13045
= 13074 13075
* 7196 59
* 747 1
* 625 13078
= 13077 13079
all 13080
* 5460 59
* 1086 70
= 13082 13083
all 13084
all 13085
spec 412 168 1449
spec 13086 569 13087
spec 13081 4359 13088
spec 13076 12558 13089
subst 12693 12696 12517 13072 13090
refl 12579
law 13092
subst 12692 12579 12517 13091 13093
refl 12573
law 13095
subst 12691 12517 12579 13094 13096
subst 12578 12581 12564 12689 13097
+ 12570 1
= 12571 13099
refl 12569
law 13101
subst 13100 12515 12518 1449 13102
subst 12572 12573 12564 13098 13103
+ 12551 1
* 8110 13105
+ 12570 12667
= 13106 13107
* 12539 8
+ 12540 12673
= 13109 13110
all 13111
spec 74 6585 1449
spec 13112 12559 13113
spec 13108 1 13114
subst 12567 12569 12564 13104 13115
mp 12565 12566 13116
intro 13117
mp 12557 12561 13118
intro 13119
mp 12548 1449 13120
intro 13121
gen 13122
mp 12521 12537 13123
intro 13124
dne 13125
mp 12514 1449 13126
intro 13127
gen 13128
mp 12410 12505 13129
intro 13130
dne 13131
mp 12407 1449 13132
intro 13133
gen 13134
mp 435 1449 13135
intro 13136
dne 13137
intro 13138
intro 13139
intro 13140
intro 13141
gen 13142
gen 13143
gen 13144
gen 13145
mp 458 12397 13146
intro 13147
* 4643 69
= 13149 1
* 112 83
* 112 69
* 127 13152
= 13153 1
* 112 10837
* 146 148
= 1 13156
spec 12772 70 12773
refl 408
law 13159
subst 13157 408 13155 13158 13160
= 13153 4244
= 13152 1
* 17 148
= 1 13164
= 13164 1
= 13164 70
refl 10837
law 13168
subst 13167 70 6165 11959 13169
subst 13166 12340 12203 12361 13170
subst 13165 10837 12203 13171 13169
* 17 64
= 12742 1
* 1 69
= 12751 59
refl 13175
law 13177
subst 13176 69 10544 12108 13178
* 6165 5
spec 11951 5 11952
* 70 5
= 12763 6165
refl 13182
law 13184
subst 13183 70 6165 11959 13185
= 1 12763
spec 11934 5 11964
subst 13187 13182 13173 13188 13185
subst 13174 13182 13180 13186 13189
subst 13174 13180 13175 13181 13190
subst 13174 13175 12203 13179 13191
= 13152 311
refl 83
law 13194
subst 13193 59 64 11927 13195
subst 13163 13173 12203 13192 13196
subst 13163 12203 10837 13172 13197
refl 13151
law 13199
subst 13162 83 10837 13198 13200
subst 13154 13155 408 13161 13201
spec 11233 59 11234
subst 13150 13151 408 13202 13203
gen 13204
gen 13205
gen 13206
gen 13207
mp 413 13148 13208
intro 13209
spec 395 1 1449
mp 302 13211 1449
* 168 1
* 17 11833
s 13214
= 13213 13215
imp 13216 89
all 13217
imp 13218 89
s 59
* 6 13220
= 13221 399
spec 13217 13220 1449
s 64
* 193 13224
* 1 1
* 1 13226
s 13227
= 13225 13228
subst 2454 5 193 1449 2474
* 6 5
s 13231
* 6827 13232
= 13233 1
+ 13226 13227
+ 13226 13235
+ 13226 13236
+ 1 13237
+ 1 13238
+ 1 13239
+ 51 13240
+ 51 13241
* 193 193
* 193 13243
s 13244
* 6 6
* 6 13246
s 13247
= 1 13248
= 13248 1
+ 13241 51
+ 397 398
+ 397 13252
+ 397 13253
+ 5 13254
+ 5 13255
+ 5 13256
+ 51 13257
+ 13258 51
= 13259 1
+ 13240 51
+ 51 13261
+ 13257 51
+ 51 13263
= 13264 289
= 13263 1
+ 51 13239
+ 1 13267
spec 11356 13239 11358
+ 13239 51
+ 1 13270
+ 13256 51
+ 5 13272
= 13273 8
= 13272 1
+ 51 13238
+ 1 13276
spec 11356 13238 11358
+ 13238 51
+ 1 13279
+ 13255 51
+ 5 13281
= 13282 8
= 13281 1
+ 51 13237
+ 1 13285
spec 11356 13237 11358
+ 13237 51
+ 1 13288
+ 13254 51
+ 5 13290
= 13291 8
= 13290 1
+ 51 13236
+ 13226 13294
+ 397 289
+ 397 1
+ 51 13297
= 13296 13298
+ 11833 8
+ 11833 1
+ 5 13301
= 13300 13302
all 13303
spec 34 13226 1449
spec 13304 51 13305
spec 13299 13236 13306
+ 13236 51
+ 13226 13308
+ 13253 51
+ 397 13310
= 13311 13297
= 13310 1
+ 51 13235
+ 13226 13314
spec 13299 13235 13306
+ 13235 51
+ 13226 13317
+ 13252 51
+ 397 13319
= 13320 13297
= 13319 1
+ 51 13227
+ 13226 13323
spec 13299 13227 13306
+ 13227 51
+ 13226 13326
+ 398 51
+ 397 13328
= 13329 13297
+ 398 1
+ 1 398
= 13331 13332
spec 15 13227 1449
spec 13333 51 13334
refl 13327
law 13336
subst 13330 13326 13323 13335 13337
+ 13252 1
+ 397 13331
= 13339 13340
+ 11833 5
+ 13342 1
= 13343 13300
all 13344
spec 23 13226 1449
spec 13345 13227 13346
spec 13341 51 13347
subst 13322 13327 13324 13338 13348
subst 13322 13324 13314 13325 13349
refl 13318
law 13351
subst 13321 13317 13314 13350 13352
+ 13253 1
+ 397 13339
= 13354 13355
spec 13345 13235 13346
spec 13356 51 13357
subst 13313 13318 13315 13353 13358
subst 13313 13315 13294 13316 13359
refl 13309
law 13361
subst 13312 13308 13294 13360 13362
+ 13254 1
+ 397 13354
= 13364 13365
spec 13345 13236 13346
spec 13366 51 13367
subst 13293 13309 13295 13363 13368
subst 13293 13295 13285 13307 13369
refl 13289
law 13371
subst 13292 13288 13285 13370 13372
+ 13255 1
+ 5 13364
= 13374 13375
spec 22 13237 9850
spec 13376 51 13377
subst 13284 13289 13286 13373 13378
subst 13284 13286 13276 13287 13379
refl 13280
law 13381
subst 13283 13279 13276 13380 13382
+ 13256 1
+ 5 13374
= 13384 13385
spec 22 13238 9850
spec 13386 51 13387
subst 13275 13280 13277 13383 13388
subst 13275 13277 13267 13278 13389
refl 13271
law 13391
subst 13274 13270 13267 13390 13392
+ 13257 1
+ 5 13384
= 13394 13395
spec 22 13239 9850
spec 13396 51 13397
subst 13266 13271 13268 13393 13398
subst 13266 13268 13241 13269 13399
refl 13262
law 13401
subst 13265 13261 13241 13400 13402
+ 13258 1
+ 51 13394
= 13404 13405
spec 11882 13240 11883
spec 13406 51 13407
subst 13260 13262 13242 13403 13408
s 13241
= 1 13259
+ 13241 0
s 13412
+ 13258 0
s 13414
= 13415 193
add0 13241
law 13417
refl 13413
law 13419
subst 13416 13412 13241 13418 13420
addS 13241 0
law 13422
subst 13260 13413 13410 13421 13423
refl 13251
law 13425
subst 13411 13251 13410 13424 13426
= 13248 193
= 13247 1
+ 1 13226
+ 1 13430
+ 51 13431
* 289 13432
+ 5 397
+ 5 13434
+ 51 13435
* 10065 13436
= 13437 1
+ 1 13236
+ 13432 13439
+ 5 13253
+ 13436 13441
= 13442 1
+ 13431 13439
+ 51 13444
+ 13435 13441
+ 51 13446
= 13447 289
= 13446 1
+ 13430 13439
+ 1 13450
+ 13434 13441
+ 5 13452
= 13453 8
= 13452 1
+ 13226 13439
+ 1 13456
+ 397 13441
+ 5 13458
= 13459 8
+ 397 8
+ 5 13297
= 13461 13462
spec 13304 1 13305
spec 13463 13236 13464
refl 13457
law 13466
subst 13460 13456 13238 13465 13467
+ 13434 1
= 13469 13462
spec 22 13226 9850
spec 13470 13439 13471
subst 13455 13457 13239 13468 13472
refl 13451
law 13474
subst 13454 13450 13239 13473 13475
+ 13435 1
+ 5 13469
= 13477 13478
spec 22 13430 9850
spec 13479 13439 13480
subst 13449 13451 13240 13476 13481
refl 13445
law 13483
subst 13448 13444 13240 13482 13484
+ 13436 1
+ 51 13477
= 13486 13487
spec 11882 13431 11883
spec 13488 13439 13489
subst 13443 13445 13241 13485 13490
* 51 13432
* 1 13432
+ 13492 13493
* 51 13436
* 5 13436
+ 13495 13496
= 13497 1
+ 13432 13493
+ 13436 13496
= 13500 13486
= 13496 1
* 1 13431
+ 52 13503
* 5 13435
+ 9901 13505
= 13506 1
+ 1 13503
+ 5 13505
= 13509 8
= 13505 1
* 1 13430
+ 13226 13512
* 5 13434
+ 397 13514
= 13515 13297
* 5 8
+ 397 59
= 13517 13518
spec 73 1 9954
spec 13519 13226 13520
refl 13513
law 13522
subst 13516 13512 13235 13521 13523
spec 13519 13430 13520
subst 13511 13513 13236 13524 13525
refl 13508
law 13527
subst 13510 13503 13236 13526 13528
+ 1 13505
= 13506 13530
refl 13504
law 13532
subst 13531 52 1 9962 13533
subst 13507 13508 13439 13529 13534
spec 9969 13431 9970
subst 13502 13504 13439 13535 13536
refl 13499
law 13538
subst 13501 13493 13439 13537 13539
+ 1 13496
= 13497 13541
= 13495 1
* 51 13431
+ 12007 13544
* 51 13435
+ 12007 13546
= 13547 1
+ 51 13544
+ 51 13546
= 13550 289
= 13546 1
* 51 13430
+ 55 13553
* 51 13434
+ 218 13555
= 13556 1
+ 1 13553
+ 5 13555
= 13559 8
= 13555 1
* 51 13226
+ 55 13562
* 51 397
+ 218 13564
= 13565 1
+ 1 13562
+ 5 13564
= 13568 8
spec 56 13226 1449
refl 13567
law 13571
subst 13569 13562 13226 13570 13572
+ 1 13564
= 13565 13574
refl 13563
law 13576
subst 13575 55 1 10451 13577
subst 13566 13567 13430 13573 13578
spec 11324 1 11325
spec 11323 13226 13580
subst 13561 13563 13430 13579 13581
refl 13558
law 13583
subst 13560 13553 13430 13582 13584
+ 1 13555
= 13556 13586
refl 13554
law 13588
subst 13587 55 1 10451 13589
subst 13557 13558 13431 13585 13590
spec 11323 13430 13580
subst 13552 13554 13431 13591 13592
refl 13549
law 13594
subst 13551 13544 13431 13593 13595
+ 1 13546
= 13547 13597
refl 13545
law 13599
subst 13598 12007 51 12022 13600
subst 13548 13549 13432 13596 13601
spec 12029 13431 12030
subst 13543 13545 13432 13602 13603
refl 13494
law 13605
subst 13542 13492 13432 13604 13606
subst 13498 13499 13440 13540 13607
spec 10069 1 10070
spec 10068 13432 13609
subst 13438 13494 13440 13608 13610
subst 13438 13440 13241 13491 13611
* 289 13243
* 10065 13246
= 13614 10066
= 13246 1
* 289 289
* 10065 10065
= 13618 1
+ 289 13430
spec 11881 13430 12471
* 1 289
+ 12027 13622
* 51 10065
* 5 10065
+ 13624 13625
= 13626 1
+ 289 13622
+ 10065 13625
= 13629 11880
= 13625 1
+ 52 13226
+ 9901 397
+ 1 397
= 13633 13634
refl 13632
law 13636
subst 13635 52 1 9962 13637
spec 9969 1 9970
subst 13631 13632 13430 13638 13639
refl 13628
law 13641
subst 13630 13622 13430 13640 13642
+ 1 13625
= 13626 13644
= 13624 1
+ 12007 218
= 13647 1
+ 51 55
+ 51 218
= 13650 289
refl 13649
law 13652
subst 13651 55 1 10451 13653
+ 1 218
= 13647 13655
refl 12028
law 13657
subst 13656 12007 51 12022 13658
subst 13648 13649 289 13654 13659
spec 12029 1 12030
subst 13646 12028 289 13660 13661
refl 13623
law 13663
subst 13645 12027 289 13662 13664
subst 13627 13628 13620 13643 13665
spec 10068 289 13609
subst 13619 13623 13620 13666 13667
subst 13619 13620 13432 13621 13668
* 289 193
* 10065 6
= 13671 10066
refl 13670
law 13673
subst 13672 193 289 12494 13674
* 1 6
= 13246 13676
refl 13243
law 13678
subst 13677 193 289 12494 13679
subst 13616 13670 13617 13675 13680
subst 13616 13617 13432 13669 13681
refl 13613
law 13683
subst 13615 13243 13432 13682 13684
* 1 13246
= 13247 13686
refl 13244
law 13688
subst 13687 193 289 12494 13689
subst 13429 13613 13433 13685 13690
subst 13429 13433 13241 13612 13691
refl 13245
law 13693
subst 13428 13244 13241 13692 13694
subst 13250 13410 13251 13427 13695
subst 13250 13251 13242 13409 13696
subst 13249 13245 13242 13697 13694
+ 51 289
+ 51 13430
* 13699 13700
+ 51 10065
+ 51 13434
* 13702 13703
= 13704 1
+ 1 13439
+ 51 13706
+ 13700 13707
+ 5 13441
+ 51 13709
+ 13703 13710
= 13711 1
+ 13430 13707
+ 51 13713
+ 13434 13710
+ 51 13715
= 13716 289
= 13715 1
+ 13226 13707
+ 1 13719
+ 397 13710
+ 5 13721
= 13722 8
= 13721 1
+ 13226 13706
+ 51 13725
+ 397 13709
+ 51 13727
= 13728 289
= 13727 1
spec 13463 13439 13464
subst 13730 13457 13239 13468 13731
refl 13726
law 13733
subst 13729 13725 13239 13732 13734
spec 13299 13706 13306
subst 13724 13726 13267 13735 13736
refl 13720
law 13738
subst 13723 13719 13267 13737 13739
spec 13470 13707 13471
subst 13718 13720 13268 13740 13741
subst 13718 13268 13241 13269 13742
refl 13714
law 13744
subst 13717 13713 13241 13743 13745
+ 13703 1
+ 51 13469
= 13747 13748
spec 11882 13430 11883
spec 13749 13707 13750
subst 13712 13714 13242 13746 13751
* 51 13700
* 289 13700
+ 13753 13754
* 51 13703
* 10065 13703
+ 13756 13757
= 13758 1
+ 13700 13754
+ 13703 13757
= 13761 13747
= 13757 1
+ 1 13235
+ 13700 13764
+ 5 13252
+ 13703 13766
= 13767 1
+ 13430 13764
+ 51 13769
+ 13434 13766
+ 51 13771
= 13772 289
= 13771 1
+ 13226 13764
+ 1 13775
+ 397 13766
+ 5 13777
= 13778 8
spec 13463 13235 13464
refl 13776
law 13781
subst 13779 13775 13439 13780 13782
spec 13470 13764 13471
subst 13774 13776 13706 13783 13784
refl 13770
law 13786
subst 13773 13769 13706 13785 13787
spec 13749 13764 13750
subst 13768 13770 13707 13788 13789
* 1 13700
+ 13753 13791
* 5 13703
+ 13756 13793
= 13794 1
+ 13700 13791
+ 13703 13793
= 13797 13747
= 13793 1
+ 52 13512
+ 9901 13514
= 13801 1
+ 1 13512
+ 5 13514
= 13804 8
refl 13803
law 13806
subst 13805 13512 13235 13521 13807
+ 1 13514
= 13801 13809
refl 13800
law 13811
subst 13810 52 1 9962 13812
subst 13802 13803 13764 13808 13813
spec 9969 13430 9970
subst 13799 13800 13764 13814 13815
refl 13796
law 13817
subst 13798 13791 13764 13816 13818
+ 1 13793
= 13794 13820
= 13756 1
+ 12007 13553
+ 12007 13555
= 13824 1
+ 51 13553
+ 51 13555
= 13827 289
refl 13826
law 13829
subst 13828 13553 13430 13582 13830
= 13824 13586
refl 13823
law 13833
subst 13832 12007 51 12022 13834
subst 13825 13826 13700 13831 13835
spec 12029 13430 12030
subst 13822 13823 13700 13836 13837
refl 13792
law 13839
subst 13821 13753 13700 13838 13840
subst 13795 13796 13765 13819 13841
spec 10068 13700 13609
subst 13763 13792 13765 13842 13843
subst 13763 13765 13707 13790 13844
refl 13760
law 13846
subst 13762 13754 13707 13845 13847
+ 1 13757
= 13758 13849
refl 13755
law 13851
subst 13850 13753 13700 13838 13852
subst 13759 13760 13708 13848 13853
* 13702 1
+ 55 10066
= 13855 13856
spec 10069 289 10070
spec 13857 13700 13858
subst 13705 13755 13708 13854 13859
subst 13705 13708 13242 13752 13860
* 193 1
s 13862
* 13699 13863
* 13702 13232
= 13865 13855
= 13232 1
+ 13430 51
+ 13434 51
= 13869 1
+ 51 13226
+ 1 13871
spec 11356 13226 11358
+ 13226 51
+ 1 13874
+ 397 51
+ 5 13876
= 13877 8
= 13297 13634
spec 15 13226 1449
spec 13879 51 13880
refl 13875
law 13882
subst 13878 13874 13871 13881 13883
spec 13470 51 13471
subst 13870 13875 13872 13884 13885
subst 13870 13872 13700 13873 13886
s 13430
= 1 13869
+ 13430 0
s 13890
+ 13434 0
s 13892
= 13893 193
add0 13430
law 13895
refl 13891
law 13897
subst 13894 13890 13430 13896 13898
addS 13430 0
law 13900
subst 13870 13891 13888 13899 13901
refl 13868
law 13903
subst 13889 13868 13888 13902 13904
= 13232 193
= 13231 1
* 289 1
* 10065 5
= 13909 1
+ 55 13226
+ 218 397
= 13912 13634
refl 13911
law 13914
subst 13913 55 1 10451 13915
spec 10068 1 13609
subst 13910 13911 13430 13916 13917
= 13231 64
refl 13862
law 13920
subst 13919 193 289 12494 13921
subst 13907 13908 13430 13918 13922
refl 13863
law 13924
subst 13906 13862 13430 13923 13925
subst 13867 13888 13868 13905 13926
subst 13867 13868 13700 13887 13927
refl 13864
law 13929
subst 13866 13863 13700 13928 13930
* 1 13232
= 13233 13932
s 193
= 6827 1
+ 289 51
+ 10065 51
= 13937 1
+ 51 12475
+ 51 12446
= 13940 289
refl 13939
law 13942
subst 13941 12475 289 12477 13943
spec 11881 51 12471
subst 13938 13939 13699 13944 13945
s 289
= 1 13937
+ 289 0
s 13949
+ 10065 0
s 13951
= 13952 193
add0 289
law 13954
refl 13950
law 13956
subst 13953 13949 289 13955 13957
addS 289 0
law 13959
subst 13938 13950 13947 13958 13960
refl 13936
law 13962
subst 13948 13936 13947 13961 13963
= 6827 193
refl 13934
law 13966
subst 13965 193 289 12494 13967
subst 13935 13947 13936 13964 13968
subst 13935 13936 13699 13946 13969
* 13934 13863
refl 13971
law 13972
subst 13933 13934 13699 13970 13973
subst 13234 13864 13701 13931 13974
subst 13234 13701 13242 13861 13975
subst 13234 13242 13245 13698 13976
subst 13229 193 5 13230 13977
mp 13222 13223 13978
intro 13979
mp 13219 1449 13980
intro 13981
gen 13982
mp 196 13212 13983
intro 13984
dne 13985
intro 13986
gen 13987
mp 405 13210 13988
intro 13989
spec 198 1 1449
mp 302 4117 1449
mp 4113 13992 4124
intro 13993
mp 192 13991 13994
intro 13995
gen 13996
mp 396 13990 13997
intro 13998
imp 383 89
all 14000
= 8503 17
imp 14002 89
all 14003
imp 14004 89
imp 14005 89
imp 673 14006
imp 14007 89
imp 14008 89
all 14009
imp 14010 89
* 193 5
spec 373 14012 1449
spec 14011 17 14013
imp 681 89
all 14015
imp 14016 89
spec 14015 1 1449
imp 8510 681
* 438 1
+ 14020 5
= 14021 569
imp 14022 89
all 14023
imp 14024 89
imp 14025 89
imp 6299 14026
imp 14027 89
imp 14028 6308
all 14029
= 376 576
imp 14031 89
all 14032
imp 14033 89
imp 14034 89
imp 242 14035
imp 14036 89
= 576 244
imp 14038 89
all 14039
imp 14040 89
imp 14041 89
imp 242 14042
imp 14043 89
imp 14037 14044
all 14045
all 14046
spec 387 112 1449
spec 14047 17 14048
spec 14030 5 14049
spec 14019 1 14050
mp 383 14051 1449
mp 251 14018 14052
intro 14053
mp 14017 1449 14054
intro 14055
gen 14056
mp 14001 14014 14057
intro 14058
dne 14059
gen 14060
gen 14061
gen 14062
mp 394 13999 14063
intro 14064
mp 382 1449 8649
intro 14066
dne 14067
mp 242 1449 14068
mp 380 1449 1449
intro 14070
intro 14071
mp 382 1449 14072
intro 14073
dne 14074
spec 521 1 1449
= 252 1
= 1 8662
subst 14078 376 127 1449 8673
subst 14077 376 244 8674 14079
mp 245 14076 14080
intro 14081
mp 523 1449 14082
intro 14083
gen 14084
mp 379 14075 14085
intro 14086
dne 14087
mp 248 14069 14088
intro 14089
intro 14090
gen 14091
gen 14092
gen 14093
gen 14094
mp 388 14065 14095
intro 14096
= 362 168
imp 14098 89
all 14099
imp 14100 89
imp 14101 89
imp 360 14102
imp 14103 89
imp 14104 89
all 14105
imp 14106 89
imp 372 14107
all 14108
= 7 168
imp 14110 89
all 14111
imp 14112 89
+ 13213 5
= 14114 0
imp 14115 89
all 14116
imp 14117 89
imp 14118 89
imp 14113 14119
imp 14120 89
imp 14121 89
all 14122
imp 14123 89
ind 372
+ 58 0
= 14126 0
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
imp 293 14131
imp 14132 89
spec 14122 0 1449
mp 293 1449 12412
* 193 0
+ 14136 0
= 14137 0
spec 14128 0 1449
* 6 0
+ 14140 0
= 14141 1
mul0 193
law 14143
add0 14136
law 14145
subst 14142 14136 0 14144 14146
mp 14138 14139 14147
intro 14148
mp 14130 14135 14149
intro 14150
mp 14133 14134 14151
intro 14152
mp 14124 14125 14153
+ 628 5
= 14155 356
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
imp 11514 14160
imp 14161 89
imp 14162 89
all 14163
imp 14164 89
mp 366 1449 1449
intro 14166
intro 14167
mp 368 1449 14168
intro 14169
dne 14170
+ 8711 5
= 14172 618
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
imp 11596 14177
imp 14178 89
imp 14179 89
all 14180
imp 14181 89
= 6 356
imp 14183 89
= 6523 618
imp 14185 89
all 14186
imp 14187 89
+ 628 168
= 14189 356
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
imp 14188 14194
imp 14195 89
spec 14180 6 1449
imp 12445 89
= 6528 5
imp 14199 89
all 14200
imp 14201 89
imp 14198 14202
imp 3564 14203
spec 210 6 1449
spec 14204 356 14205
mp 7834 14206 1449
mp 14184 14207 1449
mp 14188 1449 14208
+ 361 6
= 14210 168
spec 14191 1 1449
+ 625 168
= 14213 1
s 362
s 8695
= 14216 193
refl 14215
law 14218
subst 14217 362 17 1449 14219
addS 361 5
law 14221
subst 14214 14215 168 14220 14222
mp 14211 14212 14223
intro 14224
mp 14193 14209 14225
intro 14226
mp 14196 14197 14227
intro 14228
mp 14182 1449 14229
intro 14230
+ 628 0
= 14232 356
imp 14233 89
all 14234
imp 14235 89
imp 14236 89
imp 9428 14237
imp 14238 89
spec 14180 0 1449
spec 293 112 1449
mp 9428 1449 14241
* 356 193
+ 14243 0
= 14244 168
spec 14234 193 1449
+ 9134 0
= 14247 1
+ 361 356
= 8979 1
+ 64 1
+ 64 168
= 14251 14252
= 1 618
subst 3390 6 356 1449 3392
refl 356
law 14256
subst 14254 356 6 14255 14257
+ 58 6
refl 14259
law 14260
subst 14253 6 356 14258 14261
subst 14250 14210 168 14223 14262
mulS 356 1
law 14264
add0 14243
law 14266
subst 14248 14243 14249 14265 14267
subst 14248 14249 168 14263 14268
mp 14245 14246 14269
intro 14270
mp 14236 14242 14271
intro 14272
mp 14239 14240 14273
intro 14274
mp 14182 1449 14275
intro 14276
mp 14184 14231 14277
intro 14278
dne 14279
mp 14182 1449 14280
intro 14281
gen 14282
mp 365 14171 14283
intro 14284
dne 14285
intro 14286
mp 368 1449 8869
intro 14288
dne 14289
mp 360 14287 14290
mp 14165 1449 14291
intro 14292
gen 14293
mp 371 1449 14294
intro 14295
dne 14296
intro 14297
gen 14298
mp 14109 14154 14299
gen 14300
mp 374 14097 14301
intro 14302
= 8 356
imp 14304 89
all 14305
imp 14306 89
imp 14307 341
imp 302 14308
all 14309
imp 14310 345
imp 14311 89
imp 14312 89
imp 302 14313
imp 14314 89
imp 14315 89
all 14316
imp 14317 89
imp 353 14318
all 14319
= 8 0
imp 14321 89
all 14322
imp 14323 89
imp 14324 341
imp 302 14325
all 14326
imp 14327 200
imp 14328 89
imp 14329 89
imp 302 14330
imp 14331 89
imp 14332 89
all 14333
imp 14334 89
ind 353
= 59 168
imp 14337 89
all 14338
imp 14339 89
imp 14324 14340
imp 302 14341
all 14342
imp 102 89
imp 14343 14344
imp 14345 89
imp 14346 89
imp 293 14347
imp 14348 89
spec 14333 193 1449
= 289 0
imp 14351 89
all 14352
imp 14353 89
spec 181 0 1449
spec 3378 1 3379
spec 3377 0 14356
mp 302 14357 1449
mp 14324 14358 1449
mp 14354 14355 14359
intro 14360
dne 14361
intro 14362
intro 14363
gen 14364
mp 14343 1449 14365
mp 102 14366 8485
intro 14367
mp 14346 14135 14368
intro 14369
mp 14349 14350 14370
intro 14371
mp 14335 14336 14372
= 8 618
imp 14374 89
all 14375
imp 14376 89
imp 14377 341
imp 302 14378
all 14379
imp 692 89
imp 14380 14381
imp 14382 89
imp 14383 89
imp 302 14384
imp 14385 89
imp 14386 89
all 14387
imp 14388 89
* 5 168
= 289 14390
imp 14391 89
all 14392
imp 14393 89
* 17 356
= 59 14395
imp 14396 89
all 14397
imp 14398 89
imp 14307 14399
imp 302 14400
all 14401
= 113 14390
imp 14403 89
all 14404
imp 14405 89
imp 14406 89
imp 14402 14407
imp 14408 89
imp 14409 89
imp 14394 14410
imp 14411 89
spec 14387 13676 1449
= 289 168
imp 14414 89
all 14415
imp 14416 89
spec 308 6 4210
mp 302 14418 1449
spec 293 5 1449
mp 14417 14419 14420
mp 14394 1449 14421
imp 3390 89
= 70 112
imp 14424 89
all 14425
imp 14426 89
= 70 148
imp 14428 89
all 14429
imp 14430 89
imp 14427 14431
spec 322 1 1449
spec 321 5 14433
spec 14432 168 14434
imp 421 473
imp 302 14436
spec 14437 1 1449
mp 302 14438 1449
spec 324 17 11715
spec 209 168 9227
mp 14307 14441 1449
mp 14423 14442 1449
mp 360 14440 14443
mp 337 14439 14444
mp 341 14435 14445
mp 14399 1449 14446
intro 14447
= 64 14390
spec 14397 5 1449
= 6165 14395
subst 2453 1 168 1449 2493
* 1 356
= 361 14453
spec 66 168 1449
spec 14454 5 14455
subst 14451 168 1 14452 14456
mp 14449 14450 14457
intro 14458
mp 14399 1449 14459
intro 14460
mp 14423 14448 14461
intro 14462
dne 14463
intro 14464
intro 14465
gen 14466
mp 14402 1449 14467
= 8 14390
imp 14469 89
all 14470
imp 14471 89
spec 6061 1 6062
spec 9383 13676 14473
mp 121 14474 1449
spec 332 1 1449
spec 331 6 14476
mp 14417 14477 14420
mp 14472 14475 14478
mp 14406 14468 14479
intro 14480
mp 14409 14422 14481
intro 14482
mp 14412 14413 14483
intro 14484
intro 14485
mp 121 1449 1449
intro 14487
intro 14488
mp 346 1449 14489
intro 14490
dne 14491
mp 121 14486 14492
intro 14493
mp 344 1449 1449
intro 14495
intro 14496
mp 346 1449 14497
intro 14498
dne 14499
mp 344 14494 14500
intro 14501
mp 347 1449 1449
intro 14503
intro 14504
mp 349 1449 14505
intro 14506
dne 14507
mp 347 14502 14508
intro 14509
mp 349 1449 7795
intro 14511
dne 14512
mp 302 14510 14513
intro 14514
mp 350 14515 1449
mp 14389 1449 14516
intro 14517
gen 14518
mp 352 1449 14519
intro 14520
dne 14521
intro 14522
gen 14523
mp 14320 14373 14524
gen 14525
mp 355 14303 14526
intro 14527
+ 9904 1
= 14529 69
imp 14530 89
all 14531
imp 14532 89
= 25 9904
imp 14534 89
all 14535
imp 14536 89
= 113 10725
imp 14538 89
all 14539
imp 14540 89
+ 10725 1
= 14542 5
imp 14543 89
all 14544
imp 14545 89
imp 14546 121
imp 14541 14547
spec 9384 9901 9385
spec 14548 59 14549
= 5 9901
spec 2450 9901 2451
= 1 9904
refl 9901
law 14554
subst 14553 9901 5 4720 14555
mp 14551 14552 14556
mp 14537 14550 14557
= 14542 148
imp 14559 89
all 14560
imp 14561 89
imp 302 14562
imp 1968 14563
= 147 4330
imp 14565 89
all 14566
imp 14567 89
imp 108 14568
imp 2042 14569
all 14570
spec 2842 5 2843
spec 14571 51 14572
spec 14564 1 14573
mp 7826 14574 7828
mp 302 14575 1449
mp 14533 14558 14576
intro 14577
gen 14578
gen 14579
mp 333 14528 14580
intro 14581
+ 4979 1
= 14583 12446
imp 14584 89
all 14585
imp 14586 89
= 5034 18
imp 14588 89
all 14589
imp 14590 89
imp 14591 3746
all 14592
spec 166 5 1449
spec 14593 1 14594
spec 164 51 14595
= 169 12446
imp 14597 89
all 14598
imp 14599 89
= 14583 168
imp 14601 89
all 14602
imp 14603 89
+ 4984 1
= 14605 356
imp 14606 89
all 14607
imp 14608 89
= 14605 5
imp 14610 89
all 14611
imp 14612 89
imp 3564 14613
imp 14609 14614
+ 5021 1
= 14616 17
imp 14617 89
all 14618
imp 14619 89
= 14616 5
imp 14621 89
all 14622
imp 14623 89
imp 108 14624
imp 14620 14625
all 14626
spec 125 12446 1449
spec 14627 6 14628
spec 14615 12475 14629
= 12446 6
imp 12449 14613
spec 110 12446 1449
spec 14632 6 14633
subst 3390 6 10065 12464 3392
subst 12449 10065 6 14635 12447
mp 14631 14634 14636
mp 14604 14630 14637
= 7 12446
imp 14639 89
all 14640
imp 14641 89
= 722 168
imp 14643 89
all 14644
imp 14645 89
imp 186 3564
imp 14646 14647
spec 3914 193 3915
spec 14648 12475 14649
mp 173 14650 1449
= 193 12475
imp 12474 186
spec 110 193 1449
spec 14653 12475 14654
subst 12478 12475 289 12477 12492
subst 12474 289 12475 14656 12494
mp 14652 14655 14657
mp 14642 14651 14658
mp 14600 14638 14659
mp 14587 14596 14660
intro 14661
gen 14662
gen 14663
mp 326 14582 14664
intro 14665
= 4244 406
imp 14667 89
all 14668
imp 14669 89
* 112 64
= 14671 69
spec 14668 64 1449
* 127 10544
= 14674 1
* 311 5
* 4330 17
= 14677 6165
refl 14676
law 14679
subst 14678 311 17 1449 14680
= 1 14677
spec 4895 5 4902
subst 14682 14676 14671 14683 14680
subst 14675 14676 69 14681 14684
mp 14672 14673 14685
intro 14686
mp 14670 1449 14687
intro 14688
gen 14689
mp 314 1449 14690
intro 14691
dne 14692
intro 14693
gen 14694
gen 14695
gen 14696
mp 323 14666 14697
intro 14698
+ 12007 1
= 14700 69
imp 14701 89
all 14702
imp 14703 89
= 289 12007
imp 14705 89
all 14706
imp 14707 89
= 14700 5
imp 14709 89
all 14710
imp 14711 89
imp 14712 302
imp 14708 14713
spec 3378 12007 3379
spec 14714 59 14715
= 51 12007
imp 2476 302
spec 110 51 1449
spec 14718 12007 14719
= 1 12007
refl 12007
law 14722
subst 14721 12007 51 12022 14723
mp 14717 14720 14724
mp 14708 14716 14725
= 14700 148
imp 14727 89
all 14728
imp 14729 89
imp 302 14730
imp 550 14731
= 9439 4330
imp 14733 89
all 14734
imp 14735 89
imp 108 14736
imp 417 14737
all 14738
spec 9454 5 9455
spec 14739 51 14740
spec 14732 1 14741
mp 298 14742 1449
mp 302 14743 1449
mp 14704 14726 14744
intro 14745
intro 14746
gen 14747
gen 14748
mp 310 14699 14749
intro 14750
imp 97 293
spec 175 0 1449
spec 14752 1 14753
mp 97 14754 6076
gen 14755
mp 294 14751 14756
intro 14757
= 51 225
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
imp 223 14763
imp 14764 89
= 51 244
imp 14766 89
all 14767
imp 14768 89
imp 14769 89
imp 242 14770
imp 14771 89
s 4878
+ 14773 1
= 14774 258
imp 14775 89
all 14776
imp 14777 89
+ 263 4878
= 51 14779
imp 14780 89
all 14781
imp 14782 89
imp 14783 89
imp 14778 14784
imp 14785 89
imp 14772 14786
imp 236 14787
all 14788
all 14789
imp 14765 89
imp 14790 14791
imp 14792 89
imp 14793 89
imp 14765 14794
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
spec 285 51 1449
s 12007
= 217 14801
imp 14802 89
all 14803
imp 14804 89
* 1 14801
+ 14806 51
= 51 14807
imp 14808 89
all 14809
imp 14810 89
imp 14811 89
imp 14805 14812
imp 14813 89
* 168 51
s 14815
= 7 14816
imp 14817 89
all 14818
imp 14819 89
* 1 14816
+ 14821 5
= 51 14822
imp 14823 89
all 14824
imp 14825 89
imp 14826 89
imp 14820 14827
imp 14828 89
s 10520
+ 14830 1
* 256 51
s 14832
= 14831 14833
imp 14834 89
all 14835
imp 14836 89
* 1 14833
+ 14838 10520
= 51 14839
imp 14840 89
all 14841
imp 14842 89
imp 14843 89
imp 14837 14844
imp 14845 89
imp 14829 14846
imp 236 14847
all 14848
all 14849
imp 14814 89
imp 14850 14851
imp 14852 89
imp 14853 89
imp 14814 14854
imp 14855 89
spec 14797 51 1449
+ 216 0
= 14858 14801
spec 14803 0 1449
= 14858 1
+ 51 51
= 1 14801
= 14801 1
= 1 14862
= 14862 1
+ 51 0
s 14867
= 14868 193
add0 51
law 14870
refl 14868
law 14872
subst 14869 14867 51 14871 14873
addS 51 0
law 14875
subst 14866 14868 216 14874 14876
refl 14862
law 14878
subst 14865 14862 216 14877 14879
= 14801 193
refl 14801
law 14882
subst 14881 12007 51 12022 14883
subst 14864 216 14862 14880 14884
subst 14863 14801 14862 14885 14883
+ 14862 0
add0 14862
law 14888
= 14858 12480
refl 14858
law 14891
subst 14890 216 14862 14880 14892
subst 14861 14887 14862 14889 14893
subst 14861 14862 14801 14886 14894
mp 14859 14860 14895
intro 14896
mp 14805 1449 14897
* 0 14801
+ 14899 51
= 51 14900
spec 14809 0 1449
= 1 14900
= 14900 1
+ 0 51
spec 3 51 1449
= 14900 12475
= 14899 1
* 0 14862
spec 49 14862 1449
= 14899 48
refl 14899
law 14912
subst 14911 14801 14862 14885 14913
subst 14908 14909 0 14910 14914
refl 14900
law 14916
subst 14907 14899 0 14915 14917
subst 14904 14905 51 14906 14918
subst 14903 14900 51 14919 14917
mp 14901 14902 14920
intro 14921
mp 14811 14898 14922
intro 14923
mp 14814 1449 14924
mp 14850 1449 7884
mp 14814 14926 14924
intro 14927
mp 14853 14925 14928
intro 14929
mp 14856 14857 14930
intro 14931
mp 14799 14800 14932
intro 14933
gen 14934
mp 288 14758 14935
intro 14936
spec 3914 1 3915
spec 3577 5 14938
spec 6812 1 6813
mp 108 14940 1449
mp 187 14941 1449
mp 186 14939 14942
mp 204 14943 1449
mp 3904 3905 14944
intro 14945
dne 14946
intro 14947
intro 14948
gen 14949
gen 14950
mp 215 14937 14951
intro 14952
mp 192 13991 1449
= 619 112
imp 14955 89
all 14956
imp 14957 89
spec 14956 1 1449
+ 618 5
= 14960 1
= 1 133
refl 135
law 14963
subst 14962 135 17 1449 14964
subst 2964 17 135 14965 2966
= 14960 128
+ 51 4980
+ 112 193
+ 127 6
= 1 14970
= 14970 1
+ 127 10065
= 14973 1
+ 51 5033
= 14975 289
spec 10295 1 10296
refl 5012
law 14978
subst 14976 113 4980 14977 14979
+ 127 289
+ 51 128
= 14981 14982
spec 10307 51 10308
spec 14983 1 14984
subst 14974 5012 14968 14980 14985
= 14970 128
refl 14969
law 14988
subst 14987 193 289 12494 14989
subst 14972 5011 14968 14986 14990
subst 14971 14969 14968 14991 14989
+ 4953 1
+ 5009 5
= 14994 1
+ 5009 1
= 14996 14982
spec 11882 112 11883
spec 14997 1 14998
subst 14995 5012 14968 14980 14999
= 14960 13
refl 722
law 15002
subst 15001 356 4953 10899 15003
subst 14961 14993 14968 15000 15004
subst 14961 14968 14969 14992 15005
subst 14967 193 5 13230 15006
subst 14961 135 17 14966 15007
mp 3572 14959 15008
intro 15009
mp 14958 1449 15010
intro 15011
gen 15012
mp 196 14954 15013
intro 15014
dne 15015
mp 3575 1449 15016
intro 15017
= 112 113
subst 15019 0 1 4124 4759
subst 5933 25 5 1449 15020
mp 37 1449 15021
intro 15022
dne 15023
mp 3575 1449 15024
intro 15025
mp 192 15018 15026
intro 15027
dne 15028
mp 3575 1449 15029
intro 15030
gen 15031
mp 107 1449 15032
intro 15033
dne 15034
intro 15035
intro 15036
gen 15037
gen 15038
mp 211 14953 15039
intro 15040
= 8 168
imp 15042 89
all 15043
imp 15044 89
imp 894 15045
all 15046
imp 206 15047
all 15048
imp 97 89
imp 15050 14324
all 15051
ind 206
mp 97 1449 6076
intro 15054
dne 15055
intro 15056
gen 15057
mp 15052 15053 15058
= 25 356
imp 15060 89
all 15061
imp 15062 89
spec 175 1 1449
spec 174 17 15064
imp 14381 421
spec 15066 1 1449
mp 121 3742 1449
subst 3719 193 5 13230 15068
mp 3575 1449 15069
intro 15070
mp 345 15067 15071
mp 337 15065 15072
subst 14377 193 5 13230 15073
mp 15063 1449 15074
intro 15075
gen 15076
mp 196 14954 15077
intro 15078
dne 15079
mp 15045 1449 15080
intro 15081
spec 97 6 1449
subst 14307 0 1 4124 15083
mp 15045 1449 15084
intro 15085
mp 192 15082 15086
intro 15087
dne 15088
intro 15089
gen 15090
intro 15091
gen 15092
mp 15049 15059 15093
mp 207 15041 15094
intro 15095
= 193 0
imp 15097 89
= 6 193
imp 15099 89
all 15100
imp 15101 89
imp 15098 15102
imp 198 15103
all 15104
= 0 0
imp 15106 89
= 0 193
imp 15108 89
all 15109
imp 15110 89
imp 15107 15111
ind 198
mp 15106 1449 6079
intro 15114
dne 15115
intro 15116
mp 15112 15113 15117
= 193 193
spec 15100 1 1449
refl 193
law 15121
mp 15119 15120 15122
intro 15123
intro 15124
intro 15125
gen 15126
mp 15105 15118 15127
mp 199 15096 15128
intro 15129
mp 186 14939 1449
spec 110 1 1449
spec 109 5 15132
subst 2454 5 1 1449 2474
mp 2453 15133 15134
mp 204 15131 15135
mp 3904 3905 15136
intro 15137
intro 15138
gen 15139
gen 15140
mp 190 15130 15141
intro 15142
nz 1
law 15144
+ 5 193
= 15146 12450
+ 1 6
= 15148 12480
= 6 0
imp 15149 15150
+ 1 168
= 15152 13
= 168 5
imp 15153 15154
all 15155
spec 46 193 1449
spec 15156 0 15157
spec 15151 5 15158
+ 17 6
= 15160 1
= 1 4752
refl 12450
law 15163
subst 15162 12450 5 12454 15164
subst 12430 5 12450 15165 1449
+ 17 10065
= 15167 1
+ 17 289
= 15169 12439
spec 10149 51 10150
spec 15170 1 15171
subst 15168 11355 12427 12437 15172
= 15160 25
refl 15146
law 15175
subst 15174 193 289 12494 15176
subst 15161 11354 12427 15173 15177
subst 15161 12427 7 12469 15178
subst 15161 7 12450 15166 15179
mp 15147 15159 15180
mp 15097 15145 15181
mp 89 1449 15182
intro 15183
gen 15184
mp 179 1449 15185
intro 15186
dne 15187
intro 15188
gen 15189
mp 182 15143 15190
intro 15191
spec 14644 1 1449
+ 356 5
= 15194 193
= 1 135
refl 25
law 15197
subst 15196 25 5 1449 15198
subst 2454 5 25 15199 2474
= 15194 1
+ 51 42
s 25
s 135
= 1 15204
= 15204 1
+ 42 51
+ 5 112
+ 15208 51
= 15209 1
+ 1 4951
spec 11356 17 11358
+ 1 4979
+ 5 4984
= 15214 8
refl 15213
law 15216
subst 15215 4979 4951 4983 15217
+ 15208 1
= 15219 10147
spec 22 17 9850
spec 15220 51 15221
subst 15210 15213 15211 15218 15222
subst 15210 15211 15202 15212 15223
s 42
= 1 15209
+ 42 0
s 15227
+ 15208 0
s 15229
= 15230 193
add0 42
law 15232
refl 15228
law 15234
subst 15231 15227 42 15233 15235
addS 42 0
law 15237
subst 15210 15228 15225 15236 15238
refl 15207
law 15240
subst 15226 15207 15225 15239 15241
= 15204 193
spec 4981 1 4982
refl 15203
law 15245
subst 15243 25 42 15244 15246
subst 15206 15225 15207 15242 15247
subst 15206 15207 15202 15224 15248
subst 15205 15203 15202 15249 15246
+ 4953 5
= 15251 1
+ 51 135
= 15253 289
refl 12439
law 15255
subst 15254 25 42 15244 15256
= 14993 5012
spec 11882 17 11883
spec 15258 1 15259
subst 15252 12439 15202 15257 15260
= 15194 13
refl 169
law 15263
subst 15262 168 4951 4999 15264
subst 15201 12438 15202 15261 15265
subst 15201 15202 15203 15250 15266
subst 15195 25 5 15200 15267
mp 170 15193 15268
intro 15269
mp 14646 1449 15270
intro 15271
gen 15272
mp 107 1449 15273
intro 15274
dne 15275
intro 15276
gen 15277
gen 15278
mp 176 15192 15279
intro 15280
spec 130 1 1449
+ 113 5
= 15283 18
= 5034 113
= 5033 112
imp 15285 15286
= 7362 8
= 7361 5
imp 15288 15289
all 15290
spec 40 113 1449
spec 15291 17 15292
spec 15287 5 15293
+ 5033 17
= 15295 1
+ 1 15208
+ 133 5
= 1 15298
= 15298 1
+ 4946 5
= 15301 1
+ 5 4980
spec 32 112 10165
+ 17 5033
= 15305 25
refl 10147
law 15307
subst 15306 113 4980 14977 15308
+ 4946 1
+ 17 128
= 15310 15311
spec 9808 112 9809
spec 15312 1 15313
subst 15302 10147 15303 15309 15314
subst 15302 15303 15297 15304 15315
= 15298 13
spec 10295 5 10296
refl 159
law 15319
subst 15317 135 15208 15318 15320
subst 15300 15219 15297 15316 15321
subst 15299 159 15297 15322 15320
+ 4980 5
+ 5 127
+ 15325 17
= 15326 1
+ 1 135
+ 5 133
= 15329 8
refl 15328
law 15331
subst 15330 135 15208 15318 15332
+ 15325 1
= 15334 5015
spec 22 112 9850
spec 15335 5 15336
subst 15327 15328 15297 15333 15337
= 15295 42
refl 15283
law 15340
subst 15339 113 4980 14977 15341
subst 15296 15324 15297 15338 15342
subst 15296 15297 159 15323 15343
subst 15296 159 18 1449 15344
mp 15284 15294 15345
mp 114 15282 15346
intro 15347
mp 132 1449 15348
intro 15349
gen 15350
mp 162 1449 15351
intro 15352
dne 15353
intro 15354
gen 15355
gen 15356
gen 15357
mp 167 15281 15358
intro 15359
+ 1163 1
= 15361 146
imp 15362 89
all 15363
imp 15364 89
+ 4796 1
= 15366 1163
imp 15367 89
all 15368
imp 15369 89
+ 10520 4244
+ 1163 15371
= 15372 146
spec 15368 15371 1449
+ 6334 64
+ 4796 15375
= 15376 1113
= 1 9696
refl 532
law 15379
subst 15378 532 127 1449 15380
subst 8664 127 532 15381 8666
* 9696 5
+ 6334 15383
+ 4796 15384
* 9696 1
= 15385 15386
= 1 5033
refl 113
law 15389
subst 15388 113 17 1449 15390
subst 2964 17 113 15391 2966
= 15385 1
+ 10520 854
+ 2519 15394
+ 64 15395
* 532 113
* 9696 5033
= 1 15398
= 15398 1
+ 5 252
* 15401 4980
+ 17 569
* 15403 15325
= 15404 1
+ 64 10520
+ 2519 854
+ 15406 15407
+ 10544 6334
+ 992 6242
+ 15409 15410
= 15411 1
+ 10520 15407
+ 64 15413
+ 6334 15410
+ 10544 15415
= 15416 10562
+ 6334 2784
+ 992 11867
= 15418 15419
spec 12901 2519 12902
spec 15420 854 15421
refl 15414
law 15423
subst 15417 15413 15395 15422 15424
+ 15409 1
+ 10544 11867
= 15426 15427
spec 10672 10520 10673
spec 15428 15407 15429
subst 15412 15414 15396 15425 15430
* 5 4980
* 252 4980
+ 15432 15433
* 17 15325
* 569 15325
+ 15435 15436
= 15437 1
+ 15406 15433
+ 15409 15436
= 15440 15426
= 15436 1
+ 4249 1163
+ 10372 4796
= 15444 1
+ 2519 1163
+ 992 4796
= 15447 2784
spec 10379 112 10380
refl 15446
law 15450
subst 15448 1163 854 15449 15451
+ 1 4796
= 15444 15453
refl 15443
law 15455
subst 15454 4249 2519 10381 15456
subst 15445 15446 15407 15452 15457
* 569 8
+ 10372 10378
= 15459 15460
* 576 8
* 576 5
+ 15463 13045
= 15462 15464
all 15465
spec 74 252 1449
spec 15466 1 15467
spec 15461 112 15468
subst 15442 15443 15407 15458 15469
refl 15439
law 15471
subst 15441 15433 15407 15470 15472
+ 1 15436
= 15437 15474
= 15435 1
+ 59 10520
+ 69 6334
= 15478 12738
refl 15477
law 15480
subst 15479 59 64 11927 15481
spec 9918 1 9919
spec 72 112 15483
subst 15476 15477 15406 15482 15484
refl 15434
law 15486
subst 15475 15432 15406 15485 15487
subst 15438 15439 15408 15473 15488
* 15403 1
+ 70 10378
= 15490 15491
* 135 1
+ 311 59
= 15493 15494
all 15495
spec 80 5 1449
spec 15496 252 15497
spec 15492 4980 15498
subst 15405 15434 15408 15489 15499
subst 15405 15408 15396 15431 15500
* 15401 113
* 15403 5033
= 15503 15490
refl 15502
law 15505
subst 15504 113 4980 14977 15506
* 1 5033
= 15398 15508
spec 10010 5 10011
refl 15397
law 15511
subst 15509 532 15401 15510 15512
subst 15400 15502 15402 15507 15513
subst 15400 15402 15396 15501 15514
subst 15399 15397 15396 15515 15512
+ 2519 10520
+ 64 15517
+ 854 15518
+ 992 6334
+ 10544 15520
+ 6242 15521
= 15522 1
+ 854 15517
+ 64 15524
+ 6242 15520
+ 10544 15526
= 15527 10562
= 15526 1
+ 854 10520
+ 2519 15530
+ 6242 6334
+ 992 15532
= 15533 2784
+ 6242 1
+ 1 6242
= 15535 15536
spec 15 854 1449
spec 15537 10520 15538
refl 15531
law 15540
subst 15534 15530 15394 15539 15541
+ 6242 2784
+ 992 15535
= 15543 15544
+ 6269 8
+ 6269 1
+ 5 15547
= 15546 15548
all 15549
spec 34 854 1449
spec 15550 2519 15551
spec 15545 10520 15552
subst 15529 15531 15395 15542 15553
refl 15525
law 15555
subst 15528 15524 15395 15554 15556
+ 6242 10562
+ 10544 15535
= 15558 15559
spec 15550 64 15551
spec 15560 15517 15561
subst 15523 15525 15396 15557 15562
* 532 1
+ 10520 15564
+ 854 15565
+ 6242 15384
= 15567 15535
= 15384 1
+ 64 2519
+ 10520 15570
+ 10544 992
+ 6334 15572
= 15573 1
+ 10520 2519
+ 64 15575
+ 6334 992
+ 10544 15577
= 15578 10562
spec 12739 2519 12740
refl 15576
law 15581
subst 15579 15575 15517 15580 15582
+ 6334 10562
= 15584 15427
spec 12901 64 12902
spec 15585 2519 15586
subst 15574 15576 15518 15583 15587
= 15384 11867
= 15383 1
* 15401 1
* 15403 5
= 15592 1
+ 59 4249
+ 69 10372
= 15595 1
+ 64 4249
+ 10544 10372
= 15598 10562
refl 15597
law 15600
subst 15599 4249 2519 10381 15601
= 15595 10385
refl 15594
law 15604
subst 15603 59 64 11927 15605
subst 15596 15597 15570 15602 15606
spec 15492 1 15498
subst 15593 15594 15570 15607 15608
= 15383 64
refl 15564
law 15611
subst 15610 532 15401 15510 15612
subst 15590 15591 15570 15609 15613
refl 15565
law 15615
subst 15589 15564 15570 15614 15616
subst 15569 15571 15518 15588 15617
refl 15566
law 15619
subst 15568 15565 15518 15618 15620
+ 1 15384
= 15385 15622
+ 1163 15565
refl 15624
law 15625
subst 15623 1163 854 15449 15626
subst 15393 15566 15519 15621 15627
subst 15393 15519 15396 15563 15628
subst 15393 15396 15397 15516 15629
subst 15387 113 17 15392 15630
subst 15377 532 127 15382 15631
mp 15373 15374 15632
intro 15633
mp 15370 1449 15634
intro 15635
gen 15636
mp 116 1449 15637
intro 15638
dne 15639
mp 15365 1449 15640
intro 15641
gen 15642
mp 131 1449 15643
intro 15644
dne 15645
intro 15646
intro 15647
gen 15648
gen 15649
gen 15650
gen 15651
mp 158 15360 15652
intro 15653
+ 4943 1
= 15655 133
imp 15656 89
all 15657
imp 15658 89
+ 1166 1
= 15660 4943
imp 15661 89
all 15662
imp 15663 89
+ 4943 8
= 15665 133
spec 15662 8 1449
+ 1166 18
= 15668 4980
+ 9696 1
= 15668 15670
= 15668 1
+ 5 5006
+ 1 15673
+ 532 113
+ 9696 5033
= 1 15676
= 15676 1
+ 15401 4980
+ 15403 15325
= 15680 1
+ 1 5006
+ 5 15682
spec 32 5006 10165
+ 252 4980
+ 5 15685
+ 569 15325
+ 17 15687
= 15688 25
= 15687 1
+ 1 4943
+ 5 1166
= 15692 8
spec 10010 112 10011
refl 15691
law 15695
subst 15693 4943 5006 15694 15696
+ 576 8
+ 5 1487
= 15698 15699
all 15700
spec 34 252 1449
spec 15701 1 15702
spec 4971 112 15703
subst 15690 15691 15682 15697 15704
refl 15686
law 15706
subst 15689 15685 15682 15705 15707
+ 15403 1
+ 17 1341
= 15709 15710
spec 9808 252 9809
spec 15711 4980 15712
subst 15681 15686 15683 15708 15713
subst 15681 15683 15674 15684 15714
+ 15401 113
+ 15403 5033
= 15717 15709
refl 15716
law 15719
subst 15718 113 4980 14977 15720
+ 1 5033
= 15676 15722
refl 15675
law 15724
subst 15723 532 15401 15510 15725
subst 15678 15716 15679 15721 15726
subst 15678 15679 15674 15715 15727
subst 15677 15675 15674 15728 15725
+ 5006 13
+ 127 569
+ 15731 9859
= 15732 1
+ 1 15401
+ 112 15734
+ 5 15403
+ 127 15736
= 15737 1
+ 112 15401
+ 1 15739
+ 127 15403
+ 5 15741
= 15742 8
+ 127 25
= 15744 15311
spec 10307 5 10308
spec 15745 252 15746
refl 15740
law 15748
subst 15743 15739 15673 15747 15749
spec 5016 15401 10315
subst 15738 15740 15674 15750 15751
+ 252 13
+ 112 15753
+ 569 9859
+ 127 15755
= 15756 128
= 15755 1
+ 1 532
+ 5 9696
= 15760 8
refl 15759
law 15762
subst 15761 532 15401 15510 15763
spec 4971 5 15703
subst 15758 15759 15734 15764 15765
refl 15754
law 15767
subst 15757 15753 15734 15766 15768
+ 15731 1
+ 127 1341
= 15770 15771
+ 532 1
= 15773 10304
all 15774
spec 23 112 1449
spec 15775 252 15776
spec 15772 13 15777
subst 15733 15754 15735 15769 15778
subst 15733 15735 15674 15752 15779
+ 5006 8
+ 15731 18
= 15782 15770
refl 15781
law 15784
subst 15783 8 13 10107 15785
+ 1 18
= 15668 15787
refl 15665
law 15789
subst 15788 4943 5006 15694 15790
subst 15672 15781 15730 15786 15791
subst 15672 15730 15674 15780 15792
subst 15672 15674 15675 15729 15793
subst 15671 113 17 15392 15794
subst 15669 532 127 15382 15795
mp 15666 15667 15796
intro 15797
mp 15664 1449 15798
intro 15799
gen 15800
mp 116 1449 15801
intro 15802
dne 15803
mp 15659 1449 15804
intro 15805
gen 15806
mp 131 1449 15807
intro 15808
dne 15809
intro 15810
intro 15811
gen 15812
gen 15813
gen 15814
gen 15815
mp 145 15654 15816
intro 15817
= 5014 17
spec 2830 8 1449
+ 252 18
= 15821 1
= 15821 13
= 1 7361
subst 15824 5033 112 1449 7475
refl 112
law 15826
subst 11674 112 5033 15825 15827
+ 1 15325
+ 7361 5
= 1 15830
= 15830 1
+ 7643 5
= 15833 1
+ 5 8697
spec 32 127 10165
+ 17 532
= 15837 25
spec 4960 1 4961
refl 5015
law 15840
subst 15838 128 8697 15839 15841
+ 7643 1
+ 17 1285
= 15843 15844
spec 9808 127 9809
spec 15845 1 15846
subst 15834 5015 15835 15842 15847
subst 15834 15835 15829 15836 15848
= 15830 13
spec 4960 5 4961
refl 5034
law 15852
subst 15850 5033 15325 15851 15853
subst 15832 15334 15829 15849 15854
subst 15831 5034 15829 15855 15853
+ 127 13
+ 252 9859
= 15858 1
+ 5 7361
= 15860 8
refl 15722
law 15862
subst 15861 5033 15325 15851 15863
spec 4972 1 4973
spec 10306 5 15865
subst 15859 15722 15829 15864 15866
= 15821 1285
refl 5014
law 15869
subst 15868 8 13 10107 15870
subst 15822 15857 15829 15867 15871
subst 15822 15829 5034 15856 15872
subst 15823 5033 112 15828 15873
subst 15822 113 17 15392 15874
mp 15819 15820 15875
intro 15876
mp 2832 1449 15877
intro 15878
gen 15879
mp 116 1449 15880
intro 15881
dne 15882
mp 3746 1449 15883
intro 15884
gen 15885
mp 116 1449 15886
intro 15887
dne 15888
intro 15889
intro 15890
gen 15891
gen 15892
gen 15893
mp 126 15818 15894
intro 15895
= 12450 1
spec 106 0 1449
= 4752 1
subst 15899 5 1 1449 12454
mp 15897 15898 15900
intro 15901
intro 15902
gen 15903
gen 15904
mp 111 15896 15905
intro 15906
= 12475 193
spec 100 51 1449
= 1 6
subst 15910 193 289 12494 15122
subst 12479 289 193 15911 12477
mp 15908 15909 15912
intro 15913
gen 15914
mp 103 15907 15915
intro 15916
spec 95 1 1449
spec 3 1 1449
mp 3 15918 15919
intro 15920
gen 15921
mp 98 15917 15922
intro 15923
= 12480 1
spec 90 0 1449
mp 15925 15926 12484
intro 15927
gen 15928
mp 93 15924 15929
intro 15930
* 69 193
* 5 193
* 17 15933
= 15932 15934
imp 84 15935
all 15936
* 59 0
* 1 0
* 5 15939
= 15938 15940
ind 84
* 69 0
= 15943 1
* 5 0
= 6094 70
= 1 15945
mul0 1
law 15948
refl 15939
law 15950
subst 15947 15939 0 15949 15951
refl 15945
law 15953
subst 15946 0 15939 15952 15954
= 1 6094
mul0 5
law 15957
subst 15956 15945 0 15958 15954
subst 4113 15945 15940 15955 15959
mul0 59
law 15961
subst 15944 0 15940 15960 15962
mp 15941 15942 15963
* 406 6
= 15965 1
+ 82 69
* 406 5
+ 15968 406
= 15969 1
+ 83 69
+ 13152 406
= 15972 1
+ 59 5
* 17 15974
+ 69 17
* 112 15976
= 15977 311
* 17 6
= 1 15979
mulS 5 1
law 15981
refl 15933
law 15983
subst 15980 15933 15974 15982 15984
refl 15975
law 15986
subst 15978 15974 15933 15985 15987
= 1 15977
+ 69 1
* 112 15990
+ 13152 311
= 15991 15992
spec 10738 59 10739
spec 15993 5 15994
subst 15989 15975 15971 15995 15987
subst 15973 15975 15934 15988 15996
= 15969 12232
refl 15967
law 15999
subst 15998 82 83 1449 16000
subst 15970 15971 15934 15997 16001
mulS 69 1
law 16003
subst 15966 15967 15934 16002 16004
intro 16005
gen 16006
mp 15937 15964 16007
gen 16008
gen 16009
mp 87 15931 16010
intro 16011
+ 112 17
* 16013 5
= 16014 1
* 1 18
* 5 16013
= 16017 1
+ 6165 64
+ 10520 10544
= 16020 1
+ 70 64
+ 148 10544
= 16023 6040
spec 66 1 1449
spec 65 5 16025
refl 16022
law 16027
subst 16024 64 59 16026 16028
+ 1 10544
= 16020 16030
spec 65 17 16025
refl 16019
law 16033
subst 16031 6165 70 16032 16034
subst 16021 16022 77 16029 16035
* 5 113
+ 10520 59
= 16037 16038
spec 73 17 9954
spec 16039 5 16040
subst 16018 16019 77 16036 16041
* 16013 1
* 1 16013
= 16043 16044
spec 66 18 1449
spec 16045 1 16046
subst 16015 16016 77 16042 16047
gen 16048
gen 16049
gen 16050
mp 81 16012 16051
intro 16052
* 17 15146
* 17 193
+ 69 16055
= 16054 16056
imp 72 16057
all 16058
* 5 12480
+ 59 15945
= 16060 16061
ind 72
* 17 12450
= 16064 1
= 69 1
+ 59 0
+ 69 0
= 16068 15990
refl 16067
law 16070
subst 16069 0 15945 15959 16071
= 1 16068
add0 59
law 16074
subst 16073 16067 59 16075 16071
subst 16066 16067 16061 16072 16076
= 16064 70
refl 16060
law 16079
subst 16078 12480 1 12484 16080
subst 16065 59 16061 16077 16081
mp 16062 16063 16082
* 112 15160
= 16084 1
* 17 9
s 18
* 112 16087
= 16088 1
+ 68 17
* 112 18
+ 16091 112
= 16092 1
+ 71 17
+ 406 148
+ 16095 112
= 16096 1
+ 70 17
+ 69 16098
+ 148 112
+ 406 16100
+ 406 1
= 16101 16102
* 112 6
= 1 16104
mulS 17 1
law 16106
refl 16055
law 16108
subst 16105 16055 16098 16107 16109
refl 16099
law 16111
subst 16103 16098 16055 16110 16112
+ 16095 1
+ 406 6040
= 16114 16115
+ 4643 5
+ 16117 1
+ 4643 8
= 16118 16119
all 16120
spec 23 69 1449
spec 16121 70 16122
spec 16116 17 16123
subst 16097 16099 16056 16113 16124
= 16092 4980
refl 16090
law 16127
subst 16126 68 71 1449 16128
subst 16093 16094 16056 16125 16129
mulS 17 8
law 16131
subst 16089 16090 16056 16130 16132
= 16084 311
addS 5 1
law 16135
refl 16054
law 16137
subst 16134 15146 9 16136 16138
subst 16085 16086 16056 16133 16139
intro 16140
gen 16141
mp 16059 16083 16142
gen 16143
gen 16144
mp 75 16053 16145
intro 16146
= 15933 14012
imp 65 16148
all 16149
= 15939 48
ind 65
= 15945 1
* 0 5
= 1 16154
spec 49 1 1449
refl 48
law 16157
subst 16155 48 0 16156 16158
subst 16153 0 48 16159 15949
mp 16151 16152 16160
= 15979 1
= 15976 1
+ 64 5
* 6 17
= 1 16165
spec 62 1 1449
spec 61 5 16167
refl 14012
law 16169
subst 16166 14012 16164 16168 16170
= 15976 42
refl 15974
law 16173
subst 16172 59 64 1449 16174
subst 16163 16164 14012 16171 16175
subst 16162 15974 14012 16176 15982
intro 16177
gen 16178
mp 16150 16161 16179
gen 16180
mp 67 16147 16181
intro 16182
* 6 193
+ 15933 193
= 16184 16185
imp 61 16186
all 16187
+ 15939 0
= 14136 16189
ind 61
= 14140 1
+ 15945 0
= 1 16193
add0 15939
law 16195
refl 16189
law 16197
subst 16194 16189 15939 16196 16198
subst 4113 15939 16189 16199 15952
subst 16192 0 16189 16200 14144
mp 16190 16191 16201
* 168 6
= 16203 1
+ 12703 168
= 16205 1
+ 60 6
+ 69 5
+ 16208 168
= 16209 1
+ 60 5
s 16211
+ 16208 17
s 16213
= 16214 1
+ 15974 1
s 16216
+ 15976 5
s 16218
= 16219 1
+ 15974 193
+ 15976 6
= 16222 15148
refl 16221
law 16224
subst 16223 15974 15933 15985 16225
= 1 16222
addS 15974 1
law 16228
subst 16227 16221 16217 16229 16225
subst 16220 16221 16185 16226 16230
= 16214 193
+ 16208 1
+ 15990 5
= 16233 16234
+ 502 1
+ 16102 5
= 16236 16237
all 16238
spec 29 59 1449
spec 16239 1 16240
spec 16235 5 16241
refl 16212
law 16243
subst 16232 16211 16216 16242 16244
subst 16215 16217 16185 16231 16245
addS 60 5
law 16247
subst 16210 16212 16185 16246 16248
= 16205 15152
subst 16250 58 60 1449 14261
subst 16206 16207 16185 16249 16251
mulS 6 1
law 16253
subst 16204 14259 16185 16252 16254
intro 16255
gen 16256
mp 16188 16202 16257
gen 16258
mp 63 16183 16259
intro 16260
* 51 193
= 16262 193
imp 56 16263
all 16264
* 51 0
= 16266 0
ind 56
mul0 51
law 16269
mp 16267 16268 16270
* 51 6
= 16272 1
+ 55 51
+ 218 51
= 16275 1
+ 55 0
s 16277
+ 218 0
s 16279
= 16280 1
s 55
= 219 193
refl 16282
law 16284
subst 16283 55 1 1449 16285
= 16280 193
add0 55
law 16288
refl 16278
law 16290
subst 16287 16277 55 16289 16291
subst 16281 16282 193 16286 16292
addS 55 0
law 16294
subst 16276 16278 193 16293 16295
mulS 51 1
law 16297
subst 16273 16274 193 16296 16298
intro 16299
gen 16300
mp 16265 16271 16301
mp 57 16261 16302
intro 16303
= 9901 1
+ 15939 1
+ 15945 5
= 16307 1
= 16307 13
refl 16306
law 16310
subst 16309 15939 0 15949 16311
subst 16308 2 1 15919 16312
mulS 1 0
law 16314
subst 16305 16306 1 16313 16315
gen 16316
mp 54 16304 16317
intro 16318
* 0 193
= 16320 0
imp 49 16321
all 16322
* 0 0
= 16324 0
ind 49
mul0 0
law 16327
mp 16325 16326 16328
* 0 6
= 16330 1
+ 48 0
+ 16154 0
= 16333 1
add0 48
law 16335
subst 16334 48 0 1449 16336
mulS 0 1
law 16338
subst 16331 16332 0 16337 16339
intro 16340
gen 16341
mp 16323 16329 16342
mp 50 16319 16343
intro 16344
= 113 25
imp 16346 5374
= 128 8
= 127 5
imp 16348 16349
all 16350
spec 40 17 1449
spec 16351 5 16352
spec 16347 1 16353
= 135 1
= 15208 1
spec 14 5 12476
subst 16356 13 8 16357 1449
subst 16355 42 8 16358 15244
mp 36 16354 16359
intro 16360
gen 16361
gen 16362
gen 16363
mp 47 16345 16364
intro 16365
+ 17 193
= 16367 15146
imp 16368 37
imp 38 16369
all 16370
= 12450 12480
imp 16372 104
ind 38
subst 15899 12480 1 12484 1449
subst 2449 12450 1 16375 15165
intro 16376
mp 16373 16374 16377
= 15203 9
inj 25 8
law 16380
+ 112 6
= 16382 1
subst 16383 15146 9 16136 1449
= 1 16382
addS 17 1
law 16386
refl 16367
law 16388
subst 16385 16367 15203 16387 16389
subst 15206 16367 9 16384 16390
mp 16379 16381 16391
mp 36 1449 16392
intro 16393
intro 16394
gen 16395
mp 16371 16378 16396
gen 16397
gen 16398
mp 41 16366 16399
intro 16400
+ 112 18
= 16402 1
+ 16013 5
= 16404 1
+ 9859 1
+ 17 112
+ 16407 1
= 16408 10589
spec 9808 17 9809
spec 16409 1 16410
= 16404 13
spec 4981 5 4982
refl 19
law 16414
subst 16412 18 9859 16413 16415
subst 16405 16406 31 16411 16416
= 1 16404
+ 16013 1
= 16419 10588
spec 5036 5 5037
spec 16420 1 16421
subst 16418 19 20 16422 16415
subst 16403 19 31 16417 16423
gen 16424
gen 16425
gen 16426
mp 35 16401 16427
intro 16428
+ 17 13
+ 135 17
= 1 16431
spec 5036 1 5037
spec 9807 5 16433
refl 26
law 16435
subst 16432 26 16430 16434 16436
= 16402 113
refl 20
law 16439
subst 16438 8 13 10107 16440
subst 16403 16430 26 16437 16441
subst 16405 20 26 16442 16422
gen 16443
gen 16444
gen 16445
mp 30 16429 16446
intro 16447
+ 18 193
+ 17 15146
= 16449 16450
imp 21 16451
all 16452
+ 8 0
+ 5 12480
= 16454 16455
ind 21
+ 18 0
= 16458 1
= 18 25
= 1 12450
refl 12480
law 16462
subst 16461 12480 1 12484 16463
refl 8
law 16465
subst 16460 1 12480 16464 16466
add0 8
law 16468
subst 16459 8 16455 16467 16469
mp 16456 16457 16470
+ 16013 6
= 16472 1
s 19
s 16404
= 16475 1
s 20
s 16402
= 16478 1
+ 17 9
+ 112 16087
= 16481 113
= 1 15160
subst 16483 15146 9 16136 15176
refl 16480
law 16485
subst 16482 9 15146 16484 16486
= 1 16481
addS 17 8
law 16489
subst 16488 16480 16477 16490 16486
subst 16479 16480 16450 16487 16491
= 16475 193
refl 16474
law 16494
subst 16493 19 20 1449 16495
subst 16476 16477 16450 16492 16496
addS 18 1
law 16498
subst 16473 16474 16450 16497 16499
intro 16500
gen 16501
mp 16453 16471 16502
gen 16503
gen 16504
mp 24 16448 16505
intro 16506
= 15146 12422
imp 14 16508
all 16509
= 12480 2
ind 14
+ 0 5
= 1 16513
refl 2
law 16515
subst 16514 2 1 15919 16516
subst 15897 1 2 16517 12484
mp 16511 16512 16518
= 16087 1
s 13
= 1 12425
spec 11 1 1449
spec 10 5 16523
subst 16522 12422 16521 16524 12496
= 16087 193
refl 9
law 16527
subst 16526 8 13 1449 16528
subst 16520 16521 12422 16525 16529
subst 15161 9 12422 16530 16136
intro 16531
gen 16532
mp 16510 16519 16533
gen 16534
mp 16 16507 16535
intro 16536
+ 6 193
s 15146
= 16538 16539
imp 10 16540
all 16541
+ 193 0
= 16543 12481
ind 10
+ 6 0
= 16546 1
subst 15099 1 12480 16464 15122
add0 193
law 16549
subst 16547 193 12481 16548 16550
mp 16544 16545 16551
+ 168 6
= 16553 1
s 7
s 12428
= 16556 1
s 9
s 16087
= 16559 193
refl 16558
law 16561
subst 16560 9 15146 16484 16562
= 16556 193
refl 16555
law 16565
subst 16564 7 9 1449 16566
subst 16557 16558 16539 16563 16567
addS 6 1
law 16569
subst 16554 16555 16539 16568 16570
intro 16571
gen 16572
mp 16542 16552 16573
gen 16574
mp 12 16537 16575
intro 16576
+ 0 193
= 16578 193
imp 3 16579
all 16580
+ 0 0
= 16582 0
ind 3
add0 0
law 16585
mp 16583 16584 16586
+ 0 6
= 16588 1
s 2
s 16513
= 16591 193
refl 16590
law 16593
subst 16592 2 1 1449 16594
addS 0 1
law 16596
subst 16589 16590 193 16595 16597
intro 16598
gen 16599
mp 16581 16587 16600
mp 4 16577 16601"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 2 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((∀ n5 : Nat, (((n2 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((Nat.succ n5) = n3) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, (((n2 + n7) = (n6 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((((∀ n5 : Nat, (((n2 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((Nat.succ n5) = n4) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, (((n2 + n7) = (n6 * n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → ((∃ n5 : Nat, ((n1 + n5) = n0)) → ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((∃ n5 : Nat, ((n2 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) → (∃ n5 : Nat, (∃ n6 : Nat, (((Nat.succ n5) = n3) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (∃ n7 : Nat, ((n2 + n7) = (n6 * n0)))))))))))) → ((((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((∃ n5 : Nat, ((n2 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) → (∃ n5 : Nat, (∃ n6 : Nat, (((Nat.succ n5) = n4) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (∃ n7 : Nat, ((n2 + n7) = (n6 * n1)))))))))))) → (∃ n5 : Nat, ((n3 + n5) = n4))))))))))) :=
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
