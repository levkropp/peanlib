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


namespace Replay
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
v n3
= 4 11
imp 12 7
all 13
imp 14 7
v n1
* 1 16
s 17
= 4 18
imp 19 7
all 20
imp 21 7
v n2
* 3 18
+ 24 1
= 23 25
imp 26 7
all 27
imp 28 7
imp 29 7
imp 22 30
imp 31 7
s 23
+ 33 3
v n6
= 34 35
imp 36 7
all 37
imp 38 7
s 16
+ 40 3
* 33 11
s 42
= 41 43
imp 44 7
all 45
imp 46 7
* 3 43
+ 48 16
= 5 49
imp 50 7
all 51
imp 52 7
imp 53 7
imp 47 54
imp 55 7
v n8
* 16 57
s 58
+ 59 3
s 33
* 61 11
s 62
= 60 63
imp 64 7
all 65
imp 66 7
* 3 63
+ 68 58
= 5 69
imp 70 7
all 71
imp 72 7
imp 73 7
imp 67 74
imp 75 7
imp 56 76
imp 39 77
all 78
all 79
s 11
+ 81 3
s 5
* 83 16
s 84
= 82 85
imp 86 7
all 87
imp 88 7
* 3 85
+ 90 11
= 23 91
imp 92 7
all 93
imp 94 7
imp 95 7
imp 89 96
imp 97 7
imp 98 7
imp 80 99
imp 100 7
imp 101 7
imp 32 102
imp 103 7
imp 104 7
all 105
imp 106 7
imp 107 7
all 108
imp 109 7
= 41 11
imp 111 7
all 112
imp 113 7
+ 11 3
* 16 5
= 115 116
imp 117 7
all 118
imp 119 7
+ 5 3
= 121 1
imp 122 7
all 123
imp 124 7
= 40 0
imp 125 126
= 115 1
imp 128 7
all 129
imp 130 7
imp 131 126
= 40 81
v n10
* 16 134
s 135
+ 136 3
= 137 63
imp 138 7
all 139
imp 140 7
+ 68 135
= 5 142
imp 143 7
all 144
imp 145 7
imp 146 7
imp 141 147
imp 148 7
imp 56 149
imp 39 150
all 151
all 152
imp 153 99
imp 154 7
imp 155 7
imp 32 156
imp 157 7
imp 158 7
all 159
imp 160 7
imp 161 7
all 162
imp 163 7
v n5
= 41 165
imp 166 7
all 167
imp 168 7
+ 165 3
* 16 35
= 170 171
imp 172 7
all 173
imp 174 7
imp 175 7
imp 169 176
imp 177 7
imp 178 7
imp 164 179
imp 180 7
imp 181 7
imp 133 182
imp 183 7
imp 184 7
all 185
imp 186 7
imp 187 7
all 188
imp 189 7
imp 15 190
imp 10 191
imp 192 7
imp 132 193
imp 194 7
imp 195 7
imp 127 196
imp 197 7
imp 120 198
imp 114 199
imp 110 200
imp 15 201
imp 10 202
all 203
all 204
all 205
all 206"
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
v n3
+ 88 1
= 89 17
bot
imp 90 91
all 92
imp 93 91
= 25 5
imp 95 91
all 96
imp 97 91
= 89 5
imp 99 91
all 100
imp 101 91
imp 98 102
imp 94 103
all 104
all 105
all 106
= 7 5
imp 108 91
all 109
imp 110 91
imp 111 91
all 112
= 89 51
imp 114 91
all 115
imp 116 91
= 6 0
imp 117 118
s 51
+ 120 1
v n4
= 121 122
imp 123 91
all 124
imp 125 91
= 121 88
imp 127 91
all 128
imp 129 91
s 88
= 6 131
* 51 5
s 133
= 121 134
imp 135 91
all 136
imp 137 91
* 1 134
+ 139 51
= 17 140
imp 141 91
all 142
imp 143 91
imp 144 91
imp 138 145
imp 146 91
s 17
+ 148 1
v n6
= 149 150
imp 151 91
all 152
imp 153 91
* 148 88
s 155
= 7 156
imp 157 91
all 158
imp 159 91
* 1 156
+ 161 5
= 122 162
imp 163 91
all 164
imp 165 91
imp 166 91
imp 160 167
imp 168 91
v n10
* 5 170
s 171
+ 172 1
s 148
* 174 88
s 175
= 173 176
imp 177 91
all 178
imp 179 91
* 1 176
+ 181 171
= 122 182
imp 183 91
all 184
imp 185 91
imp 186 91
imp 180 187
imp 188 91
imp 169 189
imp 154 190
all 191
all 192
+ 131 1
s 122
* 195 5
s 196
= 194 197
imp 198 91
all 199
imp 200 91
* 1 197
+ 202 88
= 17 203
imp 204 91
all 205
imp 206 91
imp 207 91
imp 201 208
imp 209 91
imp 210 91
imp 193 211
imp 212 91
imp 213 91
imp 147 214
imp 215 91
imp 216 91
all 217
imp 218 91
imp 219 91
all 220
imp 221 91
v n5
= 7 223
imp 224 91
all 225
imp 226 91
+ 223 1
* 5 150
= 228 229
imp 230 91
all 231
imp 232 91
imp 233 91
imp 227 234
imp 235 91
imp 236 91
imp 222 237
imp 238 91
imp 239 91
imp 132 240
imp 241 91
imp 242 91
all 243
imp 244 91
imp 245 91
all 246
imp 247 91
imp 130 248
imp 126 249
imp 250 91
imp 119 251
imp 252 91
+ 122 1
= 254 51
imp 255 91
all 256
imp 257 91
imp 258 118
hyp
= 121 51
imp 261 91
all 262
imp 263 91
spec 112 51 260
= 121 223
imp 266 91
all 267
imp 268 91
= 228 5
imp 270 91
all 271
imp 272 91
= 121 5
imp 274 91
all 275
imp 276 91
imp 273 277
imp 269 278
= 121 17
imp 280 91
all 281
imp 282 91
imp 98 277
imp 283 284
all 285
spec 106 120 260
spec 286 88 287
spec 279 51 288
mp 126 289 260
mp 258 290 260
mp 264 265 291
intro 292
dne 293
intro 294
mp 259 260 295
= 254 5
imp 297 91
all 298
imp 299 91
imp 300 277
imp 126 301
spec 286 17 287
spec 302 51 303
mp 130 304 260
mp 117 305 260
mp 264 265 306
intro 307
dne 308
intro 309
mp 119 260 310
= 148 148
v n7
= 149 313
imp 314 91
all 315
imp 316 91
v n9
* 5 318
s 319
+ 320 1
= 321 176
imp 322 91
all 323
imp 324 91
+ 181 319
= 122 326
imp 327 91
all 328
imp 329 91
imp 330 91
imp 325 331
imp 332 91
imp 169 333
imp 317 334
all 335
all 336
s 223
* 338 5
s 339
= 194 340
imp 341 91
all 342
imp 343 91
* 1 340
+ 345 88
= 17 346
imp 347 91
all 348
imp 349 91
imp 350 91
imp 344 351
imp 352 91
imp 353 91
imp 337 354
imp 355 91
imp 356 91
imp 147 357
imp 358 91
imp 359 91
all 360
imp 361 91
imp 362 91
all 363
imp 364 91
= 7 122
imp 366 91
all 367
imp 368 91
* 5 223
= 254 370
imp 371 91
all 372
imp 373 91
imp 374 91
imp 369 375
imp 376 91
imp 377 91
imp 365 378
imp 379 91
imp 380 91
imp 312 381
imp 382 91
imp 383 91
all 384
imp 385 91
spec 246 5 260
= 6 6
v n8
* 5 389
s 390
+ 391 1
= 392 176
imp 393 91
all 394
imp 395 91
+ 181 390
= 122 397
imp 398 91
all 399
imp 400 91
imp 401 91
imp 396 402
imp 403 91
imp 169 404
imp 154 405
all 406
all 407
imp 408 211
imp 409 91
imp 410 91
imp 147 411
imp 412 91
imp 413 91
all 414
imp 415 91
imp 416 91
all 417
imp 418 91
= 7 88
imp 420 91
all 421
imp 422 91
* 5 122
= 89 424
imp 425 91
all 426
imp 427 91
imp 428 91
imp 423 429
imp 430 91
imp 431 91
imp 419 432
imp 433 91
imp 434 91
imp 388 435
imp 436 91
spec 384 1 260
refl 6
law 439
mp 388 260 440
mp 419 260 260
mp 423 260 260
mp 428 443 260
intro 444
mp 431 442 445
intro 446
mp 434 441 447
intro 448
mp 437 438 449
intro 450
mp 386 387 451
intro 452
intro 453
intro 454
mp 250 311 455
intro 456
mp 253 296 457
intro 458
intro 459
intro 460
intro 461
intro 462
intro 463
gen 464
gen 465
gen 466
gen 467
intro 468
s 1
= 470 0
nz 1
law 472
+ 5 470
+ 5 0
= 474 475
+ 1 6
+ 1 0
= 477 478
imp 479 118
+ 1 148
= 481 13
= 148 5
imp 482 483
all 484
spec 46 470 260
spec 485 0 486
spec 480 5 487
+ 17 6
= 489 1
+ 148 5
= 491 1
+ 17 0
= 1 493
add0 5
law 495
refl 475
law 497
subst 494 475 5 496 498
subst 492 5 475 499 260
+ 51 13
= 1 491
+ 51 5
+ 503 1
+ 51 17
+ 505 5
= 506 1
+ 51 8
+ 51 18
+ 51 1
= 509 510
= 25 42
spec 15 5 260
spec 512 1 513
refl 508
law 515
subst 511 8 13 514 516
+ 505 1
+ 51 25
= 518 519
= 504 508
all 521
spec 23 51 260
spec 522 5 523
spec 520 1 524
subst 507 508 501 517 525
= 491 13
= 148 1
+ 5 51
spec 512 51 513
+ 17 51
= 1 531
= 531 1
s 475
s 493
= 535 470
refl 534
law 537
subst 536 475 5 496 538
addS 5 0
law 540
subst 533 534 6 539 541
refl 529
law 543
subst 532 529 6 542 544
subst 528 529 503 530 545
refl 7
law 547
subst 527 6 503 546 548
subst 492 504 501 526 549
subst 502 7 501 550 548
+ 5 510
+ 17 503
= 553 1
+ 17 510
= 555 519
+ 88 8
+ 5 89
= 557 558
all 559
spec 34 5 260
spec 560 51 561
spec 556 1 562
subst 554 508 501 517 563
= 489 25
= 6 1
+ 1 51
spec 15 1 260
spec 14 51 568
= 1 529
= 529 1
s 478
= 534 470
add0 1
law 574
refl 572
law 576
subst 573 478 1 575 577
addS 1 0
law 579
subst 571 572 470 578 580
refl 567
law 582
subst 570 567 470 581 583
subst 566 567 510 569 584
refl 474
law 586
subst 565 470 510 585 587
subst 490 552 501 564 588
subst 490 501 7 551 589
subst 490 7 475 500 590
mp 476 488 591
mp 471 473 592
mp 91 260 593
intro 594
gen 595
mp 110 260 596
intro 597
dne 598
intro 599
gen 600
mp 113 469 601
intro 602
= 254 17
imp 604 91
all 605
imp 606 91
= 228 88
imp 608 91
all 609
imp 610 91
+ 122 8
= 612 17
spec 609 8 260
+ 223 18
= 615 1
= 1 88
+ 122 5
= 1 618
refl 89
law 620
subst 619 89 17 260 621
refl 17
law 623
subst 617 17 89 622 624
= 615 13
= 1 122
+ 223 17
= 1 628
refl 618
law 630
subst 629 618 88 260 631
refl 88
law 633
subst 627 88 618 632 634
+ 5 122
+ 1 636
+ 618 1
+ 628 5
= 1 639
= 639 1
+ 636 1
+ 17 223
+ 643 5
= 644 1
+ 1 122
+ 5 646
spec 560 1 561
spec 32 122 648
+ 5 254
+ 223 5
+ 17 651
= 652 25
+ 1 223
= 228 654
spec 15 122 260
spec 655 1 656
refl 650
law 658
subst 653 254 646 657 659
+ 643 1
+ 17 228
= 661 662
+ 88 5
+ 664 1
= 665 557
all 666
spec 23 5 260
spec 667 122 668
spec 663 1 669
subst 645 650 647 660 670
subst 645 647 637 649 671
= 639 13
spec 655 5 656
refl 638
law 675
subst 673 618 636 674 676
subst 641 642 637 672 677
subst 640 638 637 678 676
+ 122 13
+ 5 17
+ 223 681
= 682 1
+ 1 618
+ 5 628
= 685 8
refl 684
law 687
subst 686 618 636 674 688
+ 223 8
+ 5 228
= 690 691
+ 150 8
+ 150 1
+ 5 694
= 693 695
all 696
spec 34 122 260
spec 697 1 698
spec 692 5 699
subst 683 684 637 689 700
= 615 228
refl 612
law 703
subst 702 8 13 514 704
subst 616 680 637 701 705
subst 616 637 638 679 706
subst 626 618 88 635 707
subst 616 89 17 625 708
mp 613 614 709
intro 710
mp 611 260 711
intro 712
gen 713
mp 93 260 714
intro 715
dne 716
mp 607 260 717
intro 718
gen 719
mp 93 260 720
intro 721
dne 722
intro 723
intro 724
gen 725
gen 726
gen 727
mp 107 603 728
intro 729
* 69 470
* 5 470
* 17 732
= 731 733
imp 84 734
all 735
* 59 0
* 1 0
* 5 738
= 737 739
ind 84
* 69 0
= 742 1
= 0 1
* 5 0
* 17 0
= 746 70
= 1 745
mul0 1
law 749
refl 738
law 751
subst 748 738 0 750 752
refl 745
law 754
subst 747 0 738 753 755
= 1 746
mul0 5
law 758
subst 757 745 0 759 755
subst 744 745 739 756 760
mul0 59
law 762
subst 743 0 739 761 763
mp 740 741 764
* 88 17
* 766 6
= 767 1
+ 82 69
* 766 5
+ 770 766
= 771 1
+ 83 69
* 88 69
+ 774 766
= 775 1
+ 59 5
* 17 777
+ 69 17
* 88 779
* 88 1
= 780 781
* 17 6
= 1 783
mulS 5 1
law 785
refl 732
law 787
subst 784 732 777 786 788
refl 778
law 790
subst 782 777 732 789 791
= 1 780
+ 69 1
* 88 794
+ 774 781
= 795 796
* 122 8
* 122 5
* 122 1
+ 799 800
= 798 801
all 802
spec 74 17 260
spec 803 59 804
spec 797 5 805
subst 793 778 773 806 791
subst 776 778 733 792 807
+ 1 766
= 771 809
refl 769
law 811
subst 810 82 83 260 812
subst 772 773 733 808 813
mulS 69 1
law 815
subst 768 769 733 814 816
intro 817
gen 818
mp 736 765 819
gen 820
gen 821
mp 87 730 822
intro 823
+ 88 17
* 825 5
= 826 1
* 1 18
* 5 825
= 829 1
* 1 17
+ 831 64
* 5 88
* 5 17
+ 833 834
= 835 1
+ 70 64
* 88 5
+ 838 834
+ 838 1
= 839 840
spec 66 1 260
spec 65 5 842
refl 837
law 844
subst 841 64 59 843 845
+ 1 834
= 835 847
spec 65 17 842
refl 832
law 850
subst 848 831 70 849 851
subst 836 837 77 846 852
* 5 89
+ 833 59
= 854 855
spec 74 1 260
spec 73 17 857
spec 856 5 858
subst 830 832 77 853 859
* 825 1
* 1 825
= 861 862
spec 66 18 260
spec 863 1 864
subst 827 828 77 860 865
gen 866
gen 867
gen 868
mp 81 824 869
intro 870
* 17 474
* 17 470
+ 69 873
= 872 874
imp 72 875
all 876
* 5 478
+ 59 745
= 878 879
ind 72
* 17 475
= 882 1
= 69 1
+ 59 0
+ 69 0
= 886 794
refl 885
law 888
subst 887 0 745 760 889
= 1 886
add0 59
law 892
subst 891 885 59 893 889
subst 884 885 879 890 894
= 882 70
refl 878
law 897
subst 896 478 1 575 898
subst 883 59 879 895 899
mp 880 881 900
* 88 489
= 902 1
* 17 9
s 18
* 88 905
= 906 1
+ 68 17
* 88 18
+ 909 88
= 910 1
+ 71 17
+ 766 838
+ 913 88
= 914 1
+ 70 17
+ 69 916
+ 838 88
+ 766 918
+ 766 1
= 919 920
* 88 6
= 1 922
mulS 17 1
law 924
refl 873
law 926
subst 923 873 916 925 927
refl 917
law 929
subst 921 916 873 928 930
+ 913 1
+ 766 840
= 932 933
* 122 88
+ 935 5
+ 936 1
+ 935 8
= 937 938
all 939
spec 23 69 260
spec 940 70 941
spec 934 17 942
subst 915 917 874 931 943
+ 1 88
= 910 945
refl 908
law 947
subst 946 68 71 260 948
subst 911 912 874 944 949
mulS 17 8
law 951
subst 907 908 874 950 952
= 902 781
addS 5 1
law 955
refl 872
law 957
subst 954 474 9 956 958
subst 903 904 874 953 959
intro 960
gen 961
mp 877 901 962
gen 963
gen 964
mp 75 871 965
intro 966
* 470 5
= 732 968
imp 65 969
all 970
= 738 48
ind 65
= 745 1
* 0 5
= 1 975
spec 49 1 260
refl 48
law 978
subst 976 48 0 977 979
subst 974 0 48 980 750
mp 972 973 981
= 783 1
= 779 1
+ 64 5
* 6 17
= 1 986
spec 62 1 260
spec 61 5 988
refl 968
law 990
subst 987 968 985 989 991
= 779 42
refl 777
law 994
subst 993 59 64 260 995
subst 984 985 968 992 996
subst 983 777 968 997 786
intro 998
gen 999
mp 971 982 1000
gen 1001
mp 67 967 1002
intro 1003
* 6 470
+ 732 470
= 1005 1006
imp 61 1007
all 1008
* 470 0
+ 738 0
= 1010 1011
ind 61
* 6 0
= 1014 1
+ 745 0
= 1 1016
add0 738
law 1018
refl 1011
law 1020
subst 1017 1011 738 1019 1021
subst 744 738 1011 1022 753
mul0 470
law 1024
subst 1015 0 1011 1023 1025
mp 1012 1013 1026
* 148 6
= 1028 1
+ 58 6
* 148 5
+ 1031 148
= 1032 1
+ 60 6
+ 69 5
+ 1035 148
= 1036 1
+ 60 5
s 1038
+ 1035 17
s 1040
= 1041 1
+ 777 1
s 1043
+ 779 5
s 1045
= 1046 1
+ 777 470
+ 779 6
= 1049 477
refl 1048
law 1051
subst 1050 777 732 789 1052
= 1 1049
addS 777 1
law 1055
subst 1054 1048 1044 1056 1052
subst 1047 1048 1006 1053 1057
= 1041 470
+ 1035 1
+ 794 5
= 1060 1061
+ 766 5
+ 1063 1
+ 920 5
= 1064 1065
all 1066
spec 29 59 260
spec 1067 1 1068
spec 1062 5 1069
refl 1039
law 1071
subst 1059 1038 1043 1070 1072
subst 1042 1044 1006 1058 1073
addS 60 5
law 1075
subst 1037 1039 1006 1074 1076
= 1032 481
refl 1030
law 1079
subst 1078 58 60 260 1080
subst 1033 1034 1006 1077 1081
mulS 6 1
law 1083
subst 1029 1030 1006 1082 1084
intro 1085
gen 1086
mp 1009 1027 1087
gen 1088
mp 63 1004 1089
intro 1090
* 51 470
= 1092 470
imp 56 1093
all 1094
* 51 0
= 1096 0
ind 56
mul0 51
law 1099
mp 1097 1098 1100
* 51 6
= 1102 1
+ 55 51
+ 133 51
= 1105 1
+ 55 0
s 1107
+ 133 0
s 1109
= 1110 1
s 55
= 134 470
refl 1112
law 1114
subst 1113 55 1 260 1115
= 1110 470
add0 55
law 1118
refl 1108
law 1120
subst 1117 1107 55 1119 1121
subst 1111 1112 470 1116 1122
addS 55 0
law 1124
subst 1106 1108 470 1123 1125
mulS 51 1
law 1127
subst 1103 1104 470 1126 1128
intro 1129
gen 1130
mp 1095 1101 1131
mp 57 1091 1132
intro 1133
* 5 51
= 1135 1
+ 738 1
+ 745 5
= 1138 1
spec 3 1 260
= 1138 13
refl 1137
law 1142
subst 1141 738 0 750 1143
subst 1139 2 1 1140 1144
mulS 1 0
law 1146
subst 1136 1137 1 1145 1147
gen 1148
mp 54 1134 1149
intro 1150
* 0 470
= 1152 0
imp 49 1153
all 1154
* 0 0
= 1156 0
ind 49
mul0 0
law 1159
mp 1157 1158 1160
* 0 6
= 1162 1
+ 48 0
+ 975 0
= 1165 1
add0 48
law 1167
subst 1166 48 0 260 1168
mulS 0 1
law 1170
subst 1163 1164 0 1169 1171
intro 1172
gen 1173
mp 1155 1161 1174
mp 50 1151 1175
intro 1176
= 89 25
= 88 17
imp 1178 1179
= 254 8
= 122 5
imp 1181 1182
all 1183
spec 40 17 260
spec 1184 5 1185
spec 1180 1 1186
= 664 1
+ 5 88
= 1189 1
spec 14 5 568
subst 1190 13 8 1191 260
= 89 945
spec 15 17 260
spec 1193 1 1194
subst 1188 42 8 1192 1195
mp 36 1187 1196
intro 1197
gen 1198
gen 1199
gen 1200
mp 47 1177 1201
intro 1202
+ 17 470
= 1204 474
imp 1205 37
imp 38 1206
all 1207
= 475 478
= 5 1
imp 1209 1210
ind 38
= 17 1
= 493 1
subst 1214 478 1 575 260
subst 1213 475 1 1215 499
intro 1216
mp 1211 1212 1217
s 25
= 1219 9
inj 25 8
law 1221
s 664
= 1223 1
+ 88 6
= 1225 1
subst 1226 474 9 956 260
= 1 1225
addS 17 1
law 1229
refl 1204
law 1231
subst 1228 1204 1219 1230 1232
subst 1224 1204 9 1227 1233
mp 1220 1222 1234
mp 36 260 1235
intro 1236
intro 1237
gen 1238
mp 1208 1218 1239
gen 1240
gen 1241
mp 41 1203 1242
intro 1243
+ 88 18
= 1245 1
+ 825 5
= 1247 1
+ 681 1
+ 17 88
+ 1250 1
+ 17 89
= 1251 1252
spec 667 17 668
spec 1253 1 1254
= 1247 13
spec 1193 5 1194
refl 19
law 1258
subst 1256 18 681 1257 1259
subst 1248 1249 31 1255 1260
= 1 1247
+ 825 1
+ 88 25
= 1263 1264
= 638 612
all 1266
spec 23 17 260
spec 1267 5 1268
spec 1265 1 1269
subst 1262 19 20 1270 1259
subst 1246 19 31 1261 1271
gen 1272
gen 1273
gen 1274
mp 35 1244 1275
intro 1276
+ 17 13
+ 664 17
= 1 1279
spec 1267 1 1268
spec 666 5 1281
refl 26
law 1283
subst 1280 26 1278 1282 1284
= 1245 89
refl 20
law 1287
subst 1286 8 13 514 1288
subst 1246 1278 26 1285 1289
subst 1248 20 26 1290 1270
gen 1291
gen 1292
gen 1293
mp 30 1277 1294
intro 1295
+ 18 470
+ 17 474
= 1297 1298
imp 21 1299
all 1300
+ 8 0
+ 5 478
= 1302 1303
ind 21
+ 18 0
= 1306 1
= 18 25
= 1 475
refl 478
law 1310
subst 1309 478 1 575 1311
refl 8
law 1313
subst 1308 1 478 1312 1314
add0 8
law 1316
subst 1307 8 1303 1315 1317
mp 1304 1305 1318
+ 825 6
= 1320 1
s 19
s 1247
= 1323 1
s 20
s 1245
= 1326 1
+ 17 9
+ 88 905
= 1329 89
= 1 489
subst 1331 474 9 956 587
refl 1328
law 1333
subst 1330 9 474 1332 1334
= 1 1329
addS 17 8
law 1337
subst 1336 1328 1325 1338 1334
subst 1327 1328 1298 1335 1339
= 1323 470
refl 1322
law 1342
subst 1341 19 20 260 1343
subst 1324 1325 1298 1340 1344
addS 18 1
law 1346
subst 1321 1322 1298 1345 1347
intro 1348
gen 1349
mp 1301 1319 1350
gen 1351
gen 1352
mp 24 1296 1353
intro 1354
+ 470 5
= 474 1356
imp 14 1357
all 1358
= 478 2
ind 14
= 475 1
+ 0 5
= 1 1363
refl 2
law 1365
subst 1364 2 1 1140 1366
subst 1362 1 2 1367 575
mp 1360 1361 1368
= 905 1
s 13
+ 6 17
= 1 1372
spec 11 1 260
spec 10 5 1374
refl 1356
law 1376
subst 1373 1356 1371 1375 1377
= 905 470
refl 9
law 1380
subst 1379 8 13 260 1381
subst 1370 1371 1356 1378 1382
subst 490 9 1356 1383 956
intro 1384
gen 1385
mp 1359 1369 1386
gen 1387
mp 16 1355 1388
intro 1389
+ 6 470
s 474
= 1391 1392
imp 10 1393
all 1394
+ 470 0
= 1396 572
ind 10
+ 6 0
= 1399 1
= 6 470
refl 470
law 1402
subst 1401 1 478 1312 1403
add0 470
law 1405
subst 1400 470 572 1404 1406
mp 1397 1398 1407
+ 148 6
= 1409 1
s 7
s 491
= 1412 1
s 9
s 905
= 1415 470
refl 1414
law 1417
subst 1416 9 474 1332 1418
= 1412 470
refl 1411
law 1421
subst 1420 7 9 260 1422
subst 1413 1414 1392 1419 1423
addS 6 1
law 1425
subst 1410 1411 1392 1424 1426
intro 1427
gen 1428
mp 1395 1408 1429
gen 1430
mp 12 1390 1431
intro 1432
+ 0 470
= 1434 470
imp 3 1435
all 1436
+ 0 0
= 1438 0
ind 3
add0 0
law 1441
mp 1439 1440 1442
+ 0 6
= 1444 1
s 2
s 1363
= 1447 470
refl 1446
law 1449
subst 1448 2 1 260 1450
addS 0 1
law 1452
subst 1445 1446 470 1451 1453
intro 1454
gen 1455
mp 1437 1443 1456
mp 4 1433 1457"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n1 + n4) = (n3 * n0)) → False)) → False) → (((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → ((Nat.succ n2) = 0)) → ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → ((Nat.succ n2) = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((Nat.succ n4) = (Nat.succ n2)) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n1 + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) → ((∃ n4 : Nat, ((n1 + n4) = (n3 * n0))) → (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → ((Nat.succ n2) = 0)) ∧ (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → ((Nat.succ n2) = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ n4) = (Nat.succ n2)) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (∃ n6 : Nat, ((n1 + n6) = (n5 * n0))))))))))))))))))))) :=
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
