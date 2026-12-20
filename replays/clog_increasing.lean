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
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n5
+ 9 1
z
s 11
= 10 12
imp 13 5
all 14
imp 15 5
v n1
= 17 11
imp 16 18
= 2 12
imp 20 5
all 21
imp 22 5
imp 23 18
s 12
+ 25 1
= 26 9
imp 27 5
all 28
imp 29 5
= 26 0
imp 31 5
all 32
imp 33 5
s 17
= 35 3
* 12 17
s 37
= 26 38
imp 39 5
all 40
imp 41 5
v n2
* 1 38
+ 44 12
= 43 45
imp 46 5
all 47
imp 48 5
imp 49 5
imp 42 50
imp 51 5
s 43
+ 53 1
v n6
= 54 55
imp 56 5
all 57
imp 58 5
+ 35 1
* 53 3
s 61
= 60 62
imp 63 5
all 64
imp 65 5
* 1 62
+ 67 17
= 0 68
imp 69 5
all 70
imp 71 5
imp 72 5
imp 66 73
imp 74 5
v n11
* 17 76
s 77
+ 78 1
s 53
* 80 3
s 81
= 79 82
imp 83 5
all 84
imp 85 5
* 1 82
+ 87 77
= 0 88
imp 89 5
all 90
imp 91 5
imp 92 5
imp 86 93
imp 94 5
imp 75 95
imp 59 96
all 97
all 98
s 3
+ 100 1
s 0
* 102 17
s 103
= 101 104
imp 105 5
all 106
imp 107 5
* 1 104
+ 109 3
= 43 110
imp 111 5
all 112
imp 113 5
imp 114 5
imp 108 115
imp 116 5
imp 117 5
imp 99 118
imp 119 5
imp 120 5
imp 52 121
imp 122 5
imp 123 5
all 124
imp 125 5
imp 126 5
all 127
imp 128 5
= 60 55
imp 130 5
all 131
imp 132 5
+ 55 1
v n7
* 17 135
= 134 136
imp 137 5
all 138
imp 139 5
imp 140 5
imp 133 141
imp 142 5
imp 143 5
imp 129 144
imp 145 5
imp 146 5
imp 36 147
imp 148 5
imp 149 5
all 150
imp 151 5
imp 152 5
all 153
imp 154 5
imp 34 155
imp 30 156
imp 157 5
imp 24 158
imp 159 5
imp 160 5
imp 19 161
imp 162 5
= 1 11
imp 16 164
+ 3 1
= 166 12
imp 167 5
all 168
imp 169 5
imp 170 164
= 26 3
imp 172 5
all 173
imp 174 5
= 35 43
= 60 9
imp 177 5
all 178
imp 179 5
= 10 136
imp 181 5
all 182
imp 183 5
imp 184 5
imp 180 185
imp 186 5
imp 187 5
imp 129 188
imp 189 5
imp 190 5
imp 176 191
imp 192 5
imp 193 5
all 194
imp 195 5
imp 196 5
all 197
imp 198 5
imp 175 199
imp 30 200
imp 201 5
imp 171 202
imp 203 5
imp 204 5
imp 165 205
imp 206 5
+ 43 1
= 208 17
imp 209 5
all 210
imp 211 5
imp 207 212
imp 163 213
imp 8 214
all 215
all 216
all 217
all 218
all 219"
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
imp 1289 89
hyp
v n10
* 5 1396
s 1397
+ 1398 1
= 1399 258
imp 1400 89
all 1401
imp 1402 89
+ 263 1397
= 127 1404
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
imp 1403 1409
imp 1410 89
imp 251 1411
imp 740 1412
all 1413
all 1414
imp 1415 834
imp 1416 89
imp 1417 89
imp 232 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1336 89
all 1429
imp 1430 89
spec 892 127 1395
spec 1431 1 1432
= 1285 5
imp 1434 89
all 1435
imp 1436 89
= 1341 51
imp 1438 89
all 1439
imp 1440 89
imp 1441 1290
= 217 569
imp 1443 89
all 1444
imp 1445 89
v n12
* 5 1447
s 1448
+ 1449 1
= 1450 258
imp 1451 89
all 1452
imp 1453 89
+ 263 1448
= 127 1455
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
imp 1454 1460
imp 1461 89
imp 251 1462
imp 740 1463
all 1464
all 1465
imp 1466 834
imp 1467 89
imp 1468 89
imp 232 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
= 7 576
imp 1478 89
all 1479
imp 1480 89
+ 576 1
= 1482 1067
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
imp 1481 1487
imp 1488 89
imp 1489 89
imp 1477 1490
imp 1491 89
imp 1492 89
imp 1305 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 1300 1501
imp 1446 1502
imp 1503 89
imp 1291 1504
imp 1505 89
imp 1506 89
imp 1442 1507
imp 1508 89
= 1482 51
imp 1510 89
all 1511
imp 1512 89
= 112 0
imp 1513 1514
imp 1441 1514
= 217 576
imp 1517 89
all 1518
imp 1519 89
= 6 252
v n13
* 5 1522
s 1523
+ 1524 1
= 1525 258
imp 1526 89
all 1527
imp 1528 89
+ 263 1523
= 127 1530
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
imp 1529 1535
imp 1536 89
imp 251 1537
imp 740 1538
all 1539
all 1540
imp 1541 834
imp 1542 89
imp 1543 89
imp 232 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
= 7 747
imp 1553 89
all 1554
imp 1555 89
+ 747 1
= 1557 917
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 1556 1562
imp 1563 89
imp 1564 89
imp 1552 1565
imp 1566 89
imp 1567 89
imp 1521 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1446 1576
imp 1520 1577
imp 1578 89
imp 1516 1579
imp 1580 89
imp 1581 89
imp 1515 1582
imp 1583 89
imp 1066 1322
all 1585
all 1586
imp 1587 1101
imp 1588 89
imp 1589 89
imp 232 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
= 1341 5
imp 1599 89
all 1600
imp 1601 89
imp 1602 132
imp 1598 1603
imp 1584 1604
= 1557 51
imp 1606 89
all 1607
imp 1608 89
= 127 0
imp 1609 1610
imp 1513 1610
= 217 747
imp 1613 89
all 1614
imp 1615 89
= 6 569
v n14
* 5 1618
s 1619
+ 1620 1
= 1621 258
imp 1622 89
all 1623
imp 1624 89
+ 263 1619
= 127 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1625 1631
imp 1632 89
imp 251 1633
imp 740 1634
all 1635
all 1636
imp 1637 834
imp 1638 89
imp 1639 89
imp 232 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
= 7 780
imp 1649 89
all 1650
imp 1651 89
+ 780 1
= 1653 1397
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1652 1658
imp 1659 89
imp 1660 89
imp 1648 1661
imp 1662 89
imp 1663 89
imp 1617 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1520 1672
imp 1616 1673
imp 1674 89
imp 1612 1675
imp 1676 89
imp 1677 89
imp 1611 1678
imp 1679 89
= 1482 5
imp 1681 89
all 1682
imp 1683 89
= 1285 17
imp 1685 89
all 1686
imp 1687 89
imp 1684 1688
imp 1477 1689
imp 1680 1690
all 1691
= 1653 51
imp 1693 89
all 1694
imp 1695 89
imp 1696 1290
imp 1609 1290
= 217 780
imp 1699 89
all 1700
imp 1701 89
v n15
* 5 1703
s 1704
+ 1705 1
= 1706 258
imp 1707 89
all 1708
imp 1709 89
+ 263 1704
= 127 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
imp 1710 1716
imp 1717 89
imp 251 1718
imp 740 1719
all 1720
all 1721
imp 1722 834
imp 1723 89
imp 1724 89
imp 232 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
= 7 1396
imp 1734 89
all 1735
imp 1736 89
+ 1396 1
= 1738 1307
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
imp 1737 1743
imp 1744 89
imp 1745 89
imp 1733 1746
imp 1747 89
imp 1748 89
imp 1305 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1616 1757
imp 1702 1758
imp 1759 89
imp 1698 1760
imp 1761 89
imp 1762 89
imp 1697 1763
imp 1764 89
= 1557 5
imp 1766 89
all 1767
imp 1768 89
imp 1769 117
imp 1552 1770
imp 1765 1771
all 1772
all 1773
= 1738 51
imp 1775 89
all 1776
imp 1777 89
imp 1778 1290
= 217 1396
imp 1780 89
all 1781
imp 1782 89
v n16
* 5 1784
s 1785
+ 1786 1
= 1787 258
imp 1788 89
all 1789
imp 1790 89
+ 263 1785
= 127 1792
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1791 1797
imp 1798 89
imp 251 1799
imp 740 1800
all 1801
all 1802
imp 1803 834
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
= 1341 1448
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 1340 1819
imp 1820 89
imp 1821 89
imp 1814 1822
imp 1823 89
imp 1824 89
imp 1305 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1304 1833
imp 1783 1834
imp 1835 89
imp 1296 1836
imp 1837 89
imp 1838 89
imp 1779 1839
imp 1840 89
imp 1648 1377
imp 1841 1842
all 1843
all 1844
all 1845
spec 1383 252 1395
spec 1846 127 1847
spec 1774 17 1848
spec 1692 5 1849
spec 1605 1 1850
mp 1509 1851 1395
mp 1426 1852 1395
= 1285 127
imp 1854 89
all 1855
imp 1856 89
= 1341 252
imp 1858 89
all 1859
imp 1860 89
imp 1437 1602
imp 1861 1862
= 1482 17
imp 1864 89
all 1865
imp 1866 89
imp 108 1684
imp 1867 1868
all 1869
spec 125 127 1395
spec 1870 112 1871
spec 1863 1 1872
mp 1857 1873 1395
= 25 17
imp 1875 89
all 1876
imp 1877 89
= 5 0
imp 1441 1879
imp 1295 1879
= 6 112
= 1341 1067
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
imp 1340 1887
imp 1888 89
imp 1889 89
imp 1477 1890
imp 1891 89
imp 1892 89
imp 1882 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1304 1901
imp 1446 1902
imp 1903 89
imp 1881 1904
imp 1905 89
imp 1906 89
imp 1880 1907
imp 1908 89
imp 1513 1290
= 1482 917
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1481 1915
imp 1916 89
imp 1917 89
imp 1552 1918
imp 1919 89
imp 1920 89
imp 1305 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1300 1929
imp 1520 1930
imp 1931 89
imp 1291 1932
imp 1933 89
imp 1934 89
imp 1910 1935
imp 1936 89
= 113 112
imp 1938 89
all 1939
imp 1940 89
imp 1598 1437
imp 1941 1942
imp 1937 1943
imp 1520 1944
imp 1609 1514
= 1557 1397
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
imp 1556 1951
imp 1952 89
imp 1953 89
imp 1648 1954
imp 1955 89
imp 1956 89
imp 1521 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1446 1965
imp 1616 1966
imp 1967 89
imp 1516 1968
imp 1969 89
imp 1970 89
imp 1946 1971
imp 1972 89
= 128 17
imp 1974 89
all 1975
imp 1976 89
imp 1477 1602
imp 1977 1978
imp 1973 1979
imp 1616 1980
all 1981
= 1653 1307
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1652 1987
imp 1988 89
imp 1989 89
imp 1733 1990
imp 1991 89
imp 1992 89
imp 1305 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 1520 2001
imp 1702 2002
imp 2003 89
imp 1910 2004
imp 2005 89
imp 2006 89
imp 1697 2007
imp 2008 89
imp 1552 1684
imp 117 2010
imp 2009 2011
imp 1702 2012
all 2013
all 2014
imp 1648 692
imp 117 2016
imp 1841 2017
imp 1783 2018
all 2019
all 2020
all 2021
spec 1392 252 1395
spec 2022 112 2023
spec 2015 5 2024
spec 1982 5 2025
spec 1945 1 2026
imp 1441 89
imp 1684 89
imp 2029 1481
spec 616 252 1395
spec 2030 51 2031
mp 2028 2032 1395
mp 1446 2027 2033
mp 1909 2034 1395
spec 92 5 1395
mp 1878 2035 2036
mp 1426 2037 1395
mp 692 1874 2038
mp 1437 1853 2039
mp 117 1395 2040
intro 2041
gen 2042
mp 1428 1433 2043
intro 2044
dne 2045
mp 108 1395 2046
intro 2047
= 1 17
imp 1289 1879
imp 1882 1352
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 1304 2058
imp 1300 2059
imp 2060 89
imp 1881 2061
imp 2062 89
imp 2063 89
imp 2050 2064
imp 2065 89
imp 1441 191
imp 1289 191
imp 916 1493
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 1300 2076
imp 1446 2077
imp 2078 89
imp 2068 2079
imp 2080 89
imp 2081 89
imp 2067 2082
imp 2083 89
imp 2084 191
imp 1441 2085
imp 1513 191
= 128 917
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 950 2092
imp 2093 89
imp 2094 89
imp 1552 2095
imp 2096 89
imp 2097 89
imp 916 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 905 2106
imp 1520 2107
imp 2108 89
imp 915 2109
imp 2110 89
imp 2111 89
imp 2087 2112
imp 2113 89
imp 2114 191
imp 1513 2115
all 2116
spec 1283 127 1395
spec 2117 112 2118
spec 2086 5 2119
mp 1289 2120 1395
mp 2066 2121 1395
refl 5
law 2123
subst 2049 5 0 2122 2124
spec 97 1 1395
subst 204 0 5 2125 2126
mp 108 1395 2127
intro 2128
mp 1394 2048 2129
intro 2130
dne 2131
intro 2132
intro 2133
intro 2134
gen 2135
gen 2136
gen 2137
gen 2138
gen 2139
intro 2140
imp 1295 89
imp 2084 2076
imp 1300 2143
imp 1446 2144
imp 2114 2106
imp 905 2146
imp 1520 2147
all 2148
spec 982 127 1395
spec 2149 112 2150
spec 2145 17 2151
mp 1300 2152 1395
imp 1437 89
= 7 252
imp 2155 89
all 2156
imp 2157 89
imp 2154 2158
spec 616 112 1395
spec 2159 51 2160
mp 2142 2161 1395
mp 1304 2153 2162
mp 1368 2163 1395
= 1341 112
imp 2165 89
all 2166
imp 2167 89
+ 815 1
= 2169 112
imp 2170 89
all 2171
imp 2172 89
* 17 747
= 1482 2174
imp 2175 89
all 2176
imp 2177 89
+ 2174 1
= 2179 5
imp 2180 89
all 2181
imp 2182 89
imp 2183 1684
imp 2178 2184
= 1557 17
imp 2186 89
all 2187
imp 2188 89
imp 108 1769
imp 2189 2190
all 2191
* 1 569
spec 125 252 1395
spec 2192 2193 2194
spec 2185 17 2195
mp 1345 2196 1395
imp 1205 1322
all 2198
all 2199
+ 620 1
= 2201 1210
imp 2202 89
all 2203
imp 2204 89
+ 1215 252
= 17 2206
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
imp 2205 2211
imp 2212 89
imp 2213 89
imp 2200 2214
imp 2215 89
imp 2216 89
imp 232 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 850 1322
all 2226
all 2227
* 112 780
s 2229
+ 2230 1
= 2231 859
imp 2232 89
all 2233
imp 2234 89
+ 864 2229
= 17 2236
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
imp 2235 2241
imp 2242 89
imp 2243 89
imp 2228 2244
imp 2245 89
imp 2246 89
imp 232 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
= 169 127
imp 2256 89
all 2257
imp 2258 89
= 289 576
imp 2260 89
all 2261
imp 2262 89
= 289 747
imp 2264 89
all 2265
imp 2266 89
= 722 252
imp 2268 89
all 2269
imp 2270 89
s 576
= 169 2272
imp 2273 89
all 2274
imp 2275 89
imp 2276 1463
all 2277
all 2278
* 127 1396
s 2280
+ 2281 1
s 620
* 2283 5
s 2284
= 2282 2285
imp 2286 89
all 2287
imp 2288 89
* 1 2285
+ 2290 2280
= 17 2291
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
imp 2289 2296
imp 2297 89
imp 2298 89
imp 2279 2299
imp 2300 89
imp 2301 89
imp 232 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
= 169 780
imp 2311 89
all 2312
imp 2313 89
imp 2314 1463
all 2315
all 2316
* 2272 5
s 2318
= 722 2319
imp 2320 89
all 2321
imp 2322 89
* 1 2319
+ 2324 112
= 17 2325
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 2323 2330
imp 2331 89
imp 2332 89
imp 2317 2333
imp 2334 89
imp 2335 89
imp 232 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2344 2183
imp 2310 2345
imp 2271 2346
imp 2267 2347
= 289 780
imp 2349 89
all 2350
imp 2351 89
= 619 569
imp 2353 89
all 2354
imp 2355 89
s 747
= 169 2357
imp 2358 89
all 2359
imp 2360 89
imp 2361 1538
all 2362
all 2363
s 846
* 2365 5
s 2366
= 619 2367
imp 2368 89
all 2369
imp 2370 89
* 1 2367
+ 2372 127
= 17 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
imp 2371 2378
imp 2379 89
imp 2380 89
imp 2364 2381
imp 2382 89
imp 2383 89
imp 232 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
= 169 1396
imp 2393 89
all 2394
imp 2395 89
imp 2396 1538
all 2397
all 2398
* 2357 5
s 2400
= 722 2401
imp 2402 89
all 2403
imp 2404 89
* 1 2401
+ 2406 112
= 17 2407
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 2405 2412
imp 2413 89
imp 2414 89
imp 2399 2415
imp 2416 89
imp 2417 89
imp 232 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 108
imp 2392 2427
imp 2356 2428
imp 2352 2429
all 2430
= 289 1396
imp 2432 89
all 2433
imp 2434 89
= 2201 112
imp 2436 89
all 2437
imp 2438 89
s 780
= 169 2440
imp 2441 89
all 2442
imp 2443 89
imp 2444 1634
all 2445
all 2446
s 2272
* 2448 5
s 2449
= 619 2450
imp 2451 89
all 2452
imp 2453 89
* 1 2450
+ 2455 127
= 17 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2454 2461
imp 2462 89
imp 2463 89
imp 2447 2464
imp 2465 89
imp 2466 89
imp 232 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 1066 1634
all 2476
all 2477
imp 2478 1101
imp 2479 89
imp 2480 89
imp 232 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 108
imp 2475 2490
imp 2439 2491
imp 2435 2492
all 2493
all 2494
= 289 1306
imp 2496 89
all 2497
imp 2498 89
imp 1205 1719
all 2500
all 2501
imp 2502 1224
imp 2503 89
imp 2504 89
imp 232 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 1066 1719
all 2514
all 2515
imp 2516 1101
imp 2517 89
imp 2518 89
imp 232 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 108
imp 2513 2528
imp 132 2529
imp 2499 2530
all 2531
all 2532
all 2533
spec 1274 569 1395
spec 2534 6 2535
spec 2495 112 2536
spec 2431 2193 2537
spec 2348 17 2538
= 289 216
imp 2540 89
all 2541
imp 2542 89
= 217 5
imp 2544 89
all 2545
imp 2546 89
imp 2547 302
imp 2543 2548
imp 108 302
imp 298 2550
all 2551
spec 125 51 1395
spec 2552 216 2553
spec 2549 569 2554
spec 102 51 1395
mp 2543 2555 2556
mp 1520 2557 1395
mp 2263 2539 2558
= 8 252
imp 2560 89
all 2561
imp 2562 89
= 1 168
refl 6
law 2565
subst 2564 6 127 1395 2566
subst 2563 127 6 2567 1395
mp 2259 2559 2568
imp 1066 1463
all 2570
all 2571
imp 2572 1101
imp 2573 89
imp 2574 89
imp 232 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
* 112 1396
s 2584
+ 2585 1
= 2586 2285
imp 2587 89
all 2588
imp 2589 89
+ 2290 2584
= 17 2591
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 2590 2596
imp 2597 89
imp 2598 89
imp 2279 2599
imp 2600 89
imp 2601 89
imp 232 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2583 2610
imp 850 1538
all 2612
all 2613
* 112 1306
s 2615
+ 2616 1
= 2617 859
imp 2618 89
all 2619
imp 2620 89
+ 864 2615
= 17 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 2621 2627
imp 2628 89
imp 2629 89
imp 2614 2630
imp 2631 89
imp 2632 89
imp 232 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 1552 2641
all 2642
spec 887 569 1395
spec 2643 5 2644
spec 2611 1 2645
mp 1336 2646 1395
mp 2255 2569 2647
mp 2225 2648 1395
mp 2173 2197 2649
intro 2650
mp 1345 1395 1395
intro 2652
intro 2653
mp 1347 1395 2654
intro 2655
dne 2656
mp 1345 2651 2657
intro 2658
mp 1340 1395 1395
intro 2660
intro 2661
mp 1347 1395 2662
intro 2663
dne 2664
mp 1340 2659 2665
intro 2666
mp 1348 1395 1395
intro 2668
intro 2669
mp 1350 1395 2670
intro 2671
dne 2672
mp 1348 2667 2673
intro 2674
mp 1336 1395 1395
intro 2676
intro 2677
mp 1350 1395 2678
intro 2679
dne 2680
mp 1336 2675 2681
intro 2682
mp 1351 1395 1395
intro 2684
intro 2685
mp 1353 1395 2686
intro 2687
dne 2688
mp 1351 2683 2689
intro 2690
mp 1305 1395 1395
intro 2692
intro 2693
mp 1353 1395 2694
intro 2695
dne 2696
mp 1305 2691 2697
intro 2698
mp 1354 2699 1395
mp 2168 1395 2700
intro 2701
gen 2702
mp 1356 1395 2703
intro 2704
dne 2705
mp 1688 1395 2706
intro 2707
gen 2708
mp 1359 2164 2709
intro 2710
dne 2711
mp 692 1395 2712
intro 2713
imp 302 1437
imp 1289 2715
= 1341 17
imp 2717 89
all 2718
imp 2719 89
imp 108 1602
imp 2720 2721
all 2722
spec 125 112 1395
spec 2723 51 2724
spec 2716 1 2725
mp 1295 2726 1395
imp 1066 1412
all 2728
all 2729
imp 2730 1101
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
imp 2741 302
imp 1336 302
all 2743
spec 1261 127 1395
spec 2549 127 2554
mp 2543 2746 2556
mp 1300 2747 1395
mp 1266 2745 2748
spec 2744 5 2749
spec 2742 1 2750
mp 946 2751 1395
mp 302 2727 2752
mp 692 1395 2753
intro 2754
mp 2142 2714 2755
intro 2756
dne 2757
intro 2758
intro 2759
intro 2760
intro 2761
gen 2762
gen 2763
gen 2764
gen 2765
gen 2766
mp 1393 2141 2767
intro 2768
imp 797 89
= 722 5
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
imp 2775 337
spec 896 5 1395
spec 2776 17 2777
spec 181 1 1395
imp 1437 186
imp 568 2780
= 722 17
imp 2782 89
all 2783
imp 2784 89
imp 108 2774
imp 2785 2786
all 2787
spec 125 193 1395
spec 2788 112 2789
spec 2781 1 2790
imp 1289 1514
imp 1521 1493
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 1300 2800
imp 1446 2801
imp 2802 89
imp 2792 2803
imp 2804 89
imp 2805 89
imp 1516 2806
imp 2807 89
= 722 127
imp 2809 89
all 2810
imp 2811 89
imp 2741 2158
imp 2812 2813
imp 2808 2814
imp 1441 1610
imp 1617 1568
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 1446 2824
imp 1520 2825
imp 2826 89
imp 2816 2827
imp 2828 89
imp 2829 89
imp 1612 2830
imp 2831 89
imp 1336 1340
imp 568 2833
imp 2832 2834
all 2835
imp 1305 1664
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 1520 2844
imp 1616 2845
imp 2846 89
imp 1910 2847
imp 2848 89
imp 2849 89
imp 1698 2850
imp 2851 89
imp 1477 1481
imp 797 2853
imp 2852 2854
all 2855
all 2856
= 1341 1307
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
imp 1340 2862
imp 2863 89
imp 2864 89
imp 1733 2865
imp 2866 89
imp 2867 89
imp 1305 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 1304 2876
imp 1702 2877
imp 2878 89
imp 1296 2879
imp 2880 89
imp 2881 89
imp 1697 2882
imp 2883 89
imp 1552 950
imp 797 2885
imp 2884 2886
all 2887
all 2888
all 2889
spec 1375 127 1395
spec 2890 112 2891
spec 2857 17 2892
spec 2836 5 2893
spec 2815 1 2894
mp 1368 2895 1395
mp 797 2896 1395
mp 946 2897 1395
mp 950 2791 2898
mp 692 2899 1395
mp 180 2779 2900
intro 2901
mp 2770 2778 2902
intro 2903
intro 2904
intro 2905
gen 2906
gen 2907
gen 2908
gen 2909
gen 2910
mp 1384 2769 2911
intro 2912
= 722 569
imp 2914 89
all 2915
imp 2916 89
= 722 6
imp 2918 89
all 2919
imp 2920 89
= 619 168
imp 2922 89
all 2923
imp 2924 89
= 619 5
imp 2926 89
all 2927
imp 2928 89
imp 186 2929
imp 2925 2930
= 2201 17
imp 2932 89
all 2933
imp 2934 89
= 2201 5
imp 2936 89
all 2937
imp 2938 89
imp 108 2939
imp 2935 2940
all 2941
spec 125 168 1395
spec 2942 193 2943
spec 2931 252 2944
= 619 6
imp 2946 89
all 2947
imp 2948 89
imp 692 2949
spec 175 17 1395
spec 2950 1 2951
= 1285 112
imp 2953 89
all 2954
imp 2955 89
+ 846 1
= 2957 2319
imp 2958 89
all 2959
imp 2960 89
+ 2324 569
= 17 2962
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
imp 2961 2967
imp 2968 89
imp 2969 89
imp 2317 2970
imp 2971 89
imp 2972 89
imp 232 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2583 692
imp 2981 2982
imp 2956 2983
imp 2267 2984
= 1341 127
imp 2986 89
all 2987
imp 2988 89
= 619 2401
imp 2990 89
all 2991
imp 2992 89
+ 2406 127
= 17 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2993 2999
imp 3000 89
imp 3001 89
imp 2399 3002
imp 3003 89
imp 3004 89
imp 232 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 1205 1538
all 3014
all 3015
= 722 1210
imp 3017 89
all 3018
imp 3019 89
+ 1215 112
= 17 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3020 3026
imp 3027 89
imp 3028 89
imp 3016 3029
imp 3030 89
imp 3031 89
imp 232 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 108
imp 3013 3041
imp 2989 3042
imp 2352 3043
all 3044
= 1482 112
imp 3046 89
all 3047
imp 3048 89
= 169 1306
imp 3050 89
all 3051
imp 3052 89
imp 3053 1634
all 3054
all 3055
* 2440 5
s 3057
= 619 3058
imp 3059 89
all 3060
imp 3061 89
* 1 3058
+ 3063 127
= 17 3064
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
imp 3062 3069
imp 3070 89
imp 3071 89
imp 3056 3072
imp 3073 89
imp 3074 89
imp 232 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 2490
imp 3049 3084
imp 2435 3085
all 3086
all 3087
spec 2534 112 2535
spec 3088 5 3089
spec 3045 17 3090
spec 2985 1 3091
mp 2263 3092 2558
= 2201 6
imp 3094 89
all 3095
imp 3096 89
imp 3097 1437
spec 325 112 1395
spec 3098 5 3099
subst 2939 127 6 2567 1395
mp 2925 3100 3101
mp 1977 3093 3102
mp 2225 3103 1395
mp 1336 3104 1395
mp 121 2952 3105
mp 2921 2945 3106
mp 1340 3107 1395
intro 3108
mp 1345 3109 2657
intro 3110
mp 1340 3111 2665
intro 3112
mp 1348 3113 2673
intro 3114
mp 1336 3115 2681
intro 3116
mp 1351 3117 2689
intro 3118
mp 1305 3119 2697
intro 3120
mp 1354 3121 1395
mp 2917 1395 3122
intro 3123
gen 3124
mp 1356 1395 3125
intro 3126
dne 3127
mp 568 1395 3128
intro 3129
gen 3130
mp 1359 2164 3131
intro 3132
dne 3133
intro 3134
imp 1602 89
imp 3136 1340
spec 616 127 1395
spec 3137 51 3138
mp 1394 3139 1395
mp 1300 3135 3140
mp 950 1395 3141
intro 3142
= 169 17
imp 3144 89
all 3145
imp 3146 89
spec 181 5 1395
imp 692 2774
imp 2812 3149
= 619 17
imp 3151 89
all 3152
imp 3153 89
imp 108 2929
imp 3154 3155
all 3156
spec 125 6 1395
spec 3157 17 3158
spec 3150 5 3159
mp 797 3160 1395
= 1 112
imp 1289 2085
imp 914 2115
all 3164
spec 1279 127 1395
spec 3165 112 3166
spec 3163 17 3167
mp 1295 3168 1395
mp 1368 3169 1395
refl 17
law 3171
subst 3162 17 0 3170 3172
spec 97 5 1395
subst 337 0 17 3173 3174
mp 117 3161 3175
mp 3147 3148 3176
intro 3177
dne 3178
mp 950 1395 3179
intro 3180
mp 2142 3143 3181
intro 3182
dne 3183
mp 950 1395 3184
intro 3185
spec 2086 17 2119
mp 1289 3187 1395
mp 1368 3188 1395
subst 3162 17 0 3189 3172
subst 337 0 17 3190 3174
mp 117 3161 3191
mp 3147 3148 3192
intro 3193
dne 3194
mp 950 1395 3195
intro 3196
mp 1394 3186 3197
intro 3198
dne 3199
intro 3200
intro 3201
intro 3202
gen 3203
gen 3204
gen 3205
gen 3206
gen 3207
mp 1376 2913 3208
intro 3209
mp 910 1395 1395
intro 3211
intro 3212
mp 976 1395 3213
intro 3214
dne 3215
mp 909 3216 1395
intro 3217
intro 3218
gen 3219
gen 3220
gen 3221
mp 1284 3210 3222
intro 3223
mp 974 1395 1395
intro 3225
intro 3226
mp 976 1395 3227
intro 3228
dne 3229
mp 915 1395 1395
intro 3231
intro 3232
mp 973 3230 3233
intro 3234
dne 3235
mp 914 3236 1395
intro 3237
intro 3238
gen 3239
gen 3240
gen 3241
mp 1280 3224 3242
intro 3243
= 311 5
imp 3245 89
all 3246
imp 3247 89
imp 192 121
imp 3248 3249
spec 990 5 1395
spec 3250 1 3251
imp 2314 1412
all 3253
all 3254
= 2201 2319
imp 3256 89
all 3257
imp 3258 89
+ 2324 252
= 17 3260
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
imp 3259 3265
imp 3266 89
imp 3267 89
imp 3255 3268
imp 3269 89
imp 3270 89
imp 232 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 1205 1412
all 3280
all 3281
imp 3282 3029
imp 3283 89
imp 3284 89
imp 232 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 3248
imp 3279 3294
imp 1857 3295
imp 2396 1322
all 3297
all 3298
imp 3299 3002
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
imp 2314 1322
all 3311
all 3312
imp 3313 2333
imp 3314 89
imp 3315 89
imp 232 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 987
imp 3310 3325
imp 1861 3326
all 3327
imp 3053 1463
all 3329
all 3330
imp 3331 3072
imp 3332 89
imp 3333 89
imp 232 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 2583 987
imp 3342 3343
imp 3049 3344
all 3345
all 3346
imp 3016 1224
imp 3348 89
imp 3349 89
imp 232 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 1066 1538
all 3359
all 3360
imp 3361 1101
imp 3362 89
imp 3363 89
imp 232 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 987
imp 3358 3373
imp 132 3374
all 3375
all 3376
all 3377
spec 1256 127 1395
spec 3378 112 3379
spec 3347 17 3380
spec 3328 5 3381
spec 3296 1 3382
mp 132 3383 1395
mp 1235 3384 1395
mp 1249 3385 1395
mp 987 3252 3386
= 0 1
imp 3388 89
imp 302 3389
spec 189 0 1395
spec 3390 1 3391
imp 3293 302
mp 1266 2745 1395
spec 2744 17 3394
spec 3393 1 3395
mp 1249 3396 1395
mp 302 3392 3397
= 1 5
refl 1
law 3400
subst 3399 1 0 1395 3401
mp 3388 3398 3402
intro 3403
mp 192 3387 3404
intro 3405
intro 3406
intro 3407
intro 3408
gen 3409
gen 3410
gen 3411
gen 3412
gen 3413
mp 1275 3244 3414
intro 3415
imp 1062 302
all 3417
imp 1259 3418
all 3419
imp 1034 302
all 3421
ind 1259
imp 236 830
all 3424
all 3425
imp 3426 1023
imp 3427 89
imp 3428 89
imp 232 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3437 1035
spec 1037 5 1395
spec 3438 1 3439
mp 1034 3440 1395
subst 3399 1 51 3441 3401
spec 92 51 1395
subst 302 51 1 3442 3443
intro 3444
gen 3445
mp 3422 3423 3446
imp 2276 1082
all 3448
all 3449
= 722 2285
imp 3451 89
all 3452
imp 3453 89
+ 2290 112
= 17 3455
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 3454 3460
imp 3461 89
imp 3462 89
imp 3450 3463
imp 3464 89
imp 3465 89
imp 232 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 1208 3029
imp 3475 89
imp 3476 89
imp 232 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
* 1 127
= 5 3486
imp 3487 89
imp 3485 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3474 3493
imp 850 932
all 3495
all 3496
imp 3497 1051
imp 3498 89
imp 3499 89
imp 232 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
* 1 252
= 5 3509
imp 3510 89
imp 2741 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3508 3516
all 3517
spec 1123 17 1395
spec 3518 5 3519
spec 3494 1 3520
mp 1062 3521 1395
mp 1114 1395 1395
intro 3523
intro 3524
mp 1116 1395 3525
intro 3526
dne 3527
subst 2049 5 1113 3528 2124
spec 309 1 1395
spec 308 112 3530
imp 3485 302
spec 3532 1 1395
mp 1112 1395 1395
intro 3534
intro 3535
mp 1116 1395 3536
intro 3537
dne 3538
mp 1112 3533 3539
mp 302 3531 3540
mp 417 3541 1395
subst 302 1113 5 3529 3542
mp 298 1395 3543
intro 3544
gen 3545
mp 1119 3522 3546
intro 3547
dne 3548
intro 3549
gen 3550
intro 3551
gen 3552
mp 3420 3447 3553
intro 3554
gen 3555
mp 1262 3416 3556
intro 3557
imp 1477 89
all 3559
imp 3560 89
spec 892 252 1395
spec 3561 1 3562
* 127 1
= 3564 112
imp 3565 89
all 3566
imp 3567 89
* 252 1
= 3569 5
imp 3570 89
all 3571
imp 3572 89
imp 3313 3268
imp 3574 89
imp 3575 89
imp 232 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
* 569 112
s 3585
+ 3586 1
= 3587 2319
imp 3588 89
all 3589
imp 3590 89
+ 2324 3585
= 17 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 3591 3597
imp 3598 89
imp 3599 89
imp 3313 3600
imp 3601 89
imp 3602 89
imp 232 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 2396 1463
all 3612
all 3613
* 576 127
s 3615
+ 3616 1
= 3617 2401
imp 3618 89
all 3619
imp 3620 89
+ 2406 3615
= 17 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3621 3627
imp 3628 89
imp 3629 89
imp 3614 3630
imp 3631 89
imp 3632 89
imp 232 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3614 2415
imp 3642 89
imp 3643 89
imp 232 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
* 127 5
= 3653 1
imp 3652 3654
imp 3641 3655
imp 3053 1538
all 3657
all 3658
imp 3659 3072
imp 3660 89
imp 3661 89
imp 232 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
= 722 3058
imp 3671 89
all 3672
imp 3673 89
+ 3063 112
= 17 3675
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
imp 3674 3680
imp 3681 89
imp 3682 89
imp 3659 3683
imp 3684 89
imp 3685 89
imp 232 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 104
imp 3670 3695
all 3696
imp 2478 1137
imp 3698 89
imp 3699 89
imp 232 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 2489 104
imp 3708 3709
all 3710
all 3711
spec 1153 569 1395
spec 3712 127 3713
spec 3697 311 3714
spec 3656 17 3715
imp 568 1463
all 3717
all 3718
* 356 5
s 3720
= 3617 3721
imp 3722 89
all 3723
imp 3724 89
* 1 3721
+ 3726 3615
= 17 3727
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
imp 3725 3732
imp 3733 89
imp 3734 89
imp 3719 3735
imp 3736 89
imp 3737 89
imp 232 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
+ 1306 576
= 169 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 1463
all 3752
all 3753
* 576 112
s 3755
+ 3756 1
+ 780 252
s 3758
* 3759 5
s 3760
= 3757 3761
imp 3762 89
all 3763
imp 3764 89
* 1 3761
+ 3766 3755
= 17 3767
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
imp 3765 3772
imp 3773 89
imp 3774 89
imp 3754 3775
imp 3776 89
imp 3777 89
imp 232 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 2583 3786
+ 1447 569
= 169 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 1538
all 3793
all 3794
* 747 112
s 3796
+ 3797 1
+ 1396 127
s 3799
* 3800 5
s 3801
= 3798 3802
imp 3803 89
all 3804
imp 3805 89
* 1 3802
+ 3807 3796
= 17 3808
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 3806 3813
imp 3814 89
imp 3815 89
imp 3795 3816
imp 3817 89
imp 3818 89
imp 232 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 1552 3827
all 3828
= 2957 2401
imp 3830 89
all 3831
imp 3832 89
+ 2406 569
= 17 3834
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
imp 3833 3839
imp 3840 89
imp 3841 89
imp 3299 3842
imp 3843 89
imp 3844 89
imp 232 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3331 3683
imp 3854 89
imp 3855 89
imp 232 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
+ 1522 569
= 169 3865
imp 3866 89
all 3867
imp 3868 89
imp 3869 1634
all 3870
all 3871
+ 1306 127
s 3873
* 3874 5
s 3875
= 1165 3876
imp 3877 89
all 3878
imp 3879 89
* 1 3876
+ 3881 1163
= 17 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3880 3887
imp 3888 89
imp 3889 89
imp 3872 3890
imp 3891 89
imp 3892 89
imp 232 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 1648 3901
all 3902
all 3903
imp 3864 3904
imp 1159 1719
all 3906
all 3907
imp 3908 1183
imp 3909 89
imp 3910 89
imp 232 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 1733 3919
all 3920
all 3921
imp 1552 3922
all 3923
spec 1200 569 1395
spec 3924 252 3925
spec 3905 112 3926
mp 3853 3927 1395
spec 3829 5 3928
spec 3787 1 3929
mp 1336 3930 1395
subst 3746 532 127 1395 3931
mp 3611 3716 3932
mp 3584 3933 1395
= 311 311
= 3564 3653
imp 3936 89
spec 3937 1 1395
refl 311
law 3939
mp 3935 3938 3940
intro 3941
subst 3573 311 17 3934 3942
mp 3568 1395 3943
intro 3944
gen 3945
mp 1430 3563 3946
intro 3947
dne 3948
mp 315 1395 3949
intro 3950
gen 3951
mp 131 1395 3952
intro 3953
dne 3954
intro 3955
intro 3956
intro 3957
gen 3958
gen 3959
gen 3960
gen 3961
gen 3962
mp 1257 3558 3963
intro 3964
+ 747 846
= 169 3966
imp 3967 89
all 3968
imp 3969 89
imp 3970 932
all 3971
all 3972
+ 569 618
s 3974
* 3975 5
s 3976
= 1165 3977
imp 3978 89
all 3979
imp 3980 89
* 1 3977
+ 3982 1163
= 17 3983
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
imp 3981 3988
imp 3989 89
imp 3990 89
imp 3973 3991
imp 3992 89
imp 3993 89
imp 232 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 3508 4002
all 4003
imp 1196 4004
all 4005
imp 236 1082
all 4007
all 4008
imp 4009 1023
imp 4010 89
imp 4011 89
imp 232 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
+ 576 0
= 169 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 1082
all 4026
all 4027
* 127 112
s 4029
+ 4030 1
+ 252 0
s 4032
* 4033 5
s 4034
= 4031 4035
imp 4036 89
all 4037
imp 4038 89
* 1 4035
+ 4040 4029
= 17 4041
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
imp 4039 4046
imp 4047 89
imp 4048 89
imp 4028 4049
imp 4050 89
imp 4051 89
imp 232 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4020 4060
all 4061
ind 1196
+ 747 0
= 169 4064
imp 4065 89
all 4066
imp 4067 89
imp 4068 932
all 4069
all 4070
+ 569 0
s 4072
* 4073 5
s 4074
= 722 4075
imp 4076 89
all 4077
imp 4078 89
* 1 4075
+ 4080 112
= 17 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4079 4086
imp 4087 89
imp 4088 89
imp 4071 4089
imp 4090 89
imp 4091 89
imp 232 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
= 1 69
= 70 17
imp 236 932
all 4103
all 4104
imp 4105 1023
imp 4106 89
imp 4107 89
imp 232 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 1035
spec 1037 112 1395
spec 4117 1 4118
mp 4020 4119 1395
subst 3399 1 51 4120 3401
spec 53 5 1395
subst 4102 51 1 4121 4122
refl 59
law 4124
subst 4101 59 5 4123 4125
imp 568 932
all 4127
all 4128
= 2201 3721
imp 4130 89
all 4131
imp 4132 89
+ 3726 252
= 17 4134
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
imp 4133 4139
imp 4140 89
imp 4141 89
imp 4129 4142
imp 4143 89
imp 4144 89
imp 232 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
+ 17 0
+ 112 0
= 1 4155
add0 17
law 4157
refl 4154
law 4159
subst 4156 4154 17 4158 4160
subst 4153 17 4154 4161 1395
subst 4100 5 59 4126 4162
intro 4163
gen 4164
mp 4062 4063 4165
imp 2276 1412
all 4167
all 4168
imp 4169 3463
imp 4170 89
imp 4171 89
imp 232 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 2200 3029
imp 4181 89
imp 4182 89
imp 232 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
= 5 2193
imp 4192 89
imp 4191 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4180 4198
imp 2228 1051
imp 4200 89
imp 4201 89
imp 232 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
* 1 576
= 5 4211
imp 4212 89
imp 2583 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4210 4218
all 4219
spec 1123 127 1395
spec 4220 5 4221
spec 4199 1 4222
mp 3508 4223 1395
+ 780 2272
= 169 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 1412
all 4230
all 4231
* 569 127
s 4233
+ 4234 1
+ 576 620
s 4236
* 4237 5
s 4238
= 4235 4239
imp 4240 89
all 4241
imp 4242 89
* 1 4239
+ 4244 4233
= 17 4245
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
imp 4243 4250
imp 4251 89
imp 4252 89
imp 4232 4253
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
+ 1396 2357
= 169 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 1322
all 4270
all 4271
s 3966
* 4273 5
s 4274
= 722 4275
imp 4276 89
all 4277
imp 4278 89
* 1 4275
+ 4280 112
= 17 4281
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
imp 4279 4286
imp 4287 89
imp 4288 89
imp 4272 4289
imp 4290 89
imp 4291 89
imp 232 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
* 311 252
* 3653 569
= 4302 1
* 112 3509
* 127 992
= 4305 3564
subst 2049 5 3509 1395 2124
refl 4304
law 4308
subst 4306 3509 5 4307 4309
* 1 854
= 1 4305
= 4305 1
* 1113 252
* 5 127
* 4315 1
* 5 3564
= 4316 4317
spec 86 1 1395
spec 85 112 4319
spec 4318 252 4320
= 4302 2193
= 3564 3486
spec 66 112 1395
spec 4323 1 4324
refl 4301
law 4326
subst 4322 311 1113 4325 4327
= 1 4302
* 3653 1
* 127 59
= 4330 4331
* 252 5
* 4333 1
* 252 59
= 4334 4335
all 4336
spec 86 112 1395
spec 4337 1 4338
spec 4332 252 4339
subst 4329 4301 4304 4340 4327
subst 4313 4301 4314 4328 4341
subst 4313 4314 4311 4321 4342
subst 4312 4304 4311 4343 4309
subst 4303 4314 4311 4321 4328
subst 4303 4311 4304 4344 4345
subst 4303 4304 148 4310 4346
imp 568 1322
all 4348
all 4349
* 3615 780
s 4351
+ 4352 1
= 4353 3721
imp 4354 89
all 4355
imp 4356 89
+ 3726 4351
= 17 4358
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
imp 4357 4363
imp 4364 89
imp 4365 89
imp 4350 4366
imp 4367 89
imp 4368 89
imp 232 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
s 133
+ 127 168
+ 252 112
s 4380
= 4381 1
+ 17 127
+ 51 4383
+ 252 356
= 1 4385
= 4385 1
+ 51 17
+ 127 4388
+ 51 112
+ 252 4390
= 4391 1
+ 51 133
+ 51 4380
= 4394 289
+ 1 252
= 1285 4396
spec 15 127 1395
spec 4397 17 4398
refl 4393
law 4400
subst 4395 133 4383 4399 4401
+ 252 289
+ 51 1285
= 4403 4404
+ 569 8
+ 5 1341
= 4406 4407
all 4408
spec 34 127 1395
spec 4409 51 4410
spec 4405 17 4411
subst 4392 4393 4384 4402 4412
= 4385 1285
= 356 1
+ 17 51
+ 1 112
= 113 4417
spec 15 17 1395
spec 4418 51 4419
+ 112 51
= 1 4421
= 4421 1
s 4154
s 4155
= 4425 193
refl 4424
law 4427
subst 4426 4154 17 4158 4428
addS 17 0
law 4430
subst 4423 4424 168 4429 4431
refl 4416
law 4433
subst 4422 4416 168 4432 4434
subst 4415 4416 4388 4420 4435
refl 4379
law 4437
subst 4414 168 4388 4436 4438
subst 4387 4389 4384 4413 4439
subst 4386 4379 4384 4440 4438
+ 4383 51
+ 112 252
+ 4443 51
= 4444 1
+ 51 127
+ 17 4446
+ 112 289
+ 51 113
= 4448 4449
+ 127 8
+ 5 128
= 4451 4452
all 4453
spec 34 17 1395
spec 4454 51 4455
spec 4450 127 4456
+ 127 51
+ 17 4458
+ 252 51
+ 112 4460
= 4461 113
spec 4397 51 4398
refl 4459
law 4464
subst 4462 4458 4446 4463 4465
+ 4443 1
+ 112 1285
= 4467 4468
+ 127 5
+ 4470 1
= 4471 4451
all 4472
spec 23 17 1395
spec 4473 127 4474
spec 4469 51 4475
subst 4445 4459 4447 4466 4476
subst 4445 4447 4384 4457 4477
s 4383
= 1 4444
+ 4383 0
s 4481
+ 4443 0
s 4483
= 4484 193
add0 4383
law 4486
refl 4482
law 4488
subst 4485 4481 4383 4487 4489
addS 4383 0
law 4491
subst 4445 4482 4479 4490 4492
refl 4442
law 4494
subst 4480 4442 4479 4493 4495
= 4381 193
refl 4378
law 4498
subst 4497 133 4383 4399 4499
subst 4382 4479 4442 4496 4500
subst 4382 4442 4384 4478 4501
subst 4382 4384 4379 4441 4502
+ 780 576
= 169 4504
imp 4505 89
all 4506
imp 4507 89
imp 4508 1412
all 4509
all 4510
+ 576 252
s 4512
* 4513 5
s 4514
= 3587 4515
imp 4516 89
all 4517
imp 4518 89
* 1 4515
+ 4520 3585
= 17 4521
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
imp 4519 4526
imp 4527 89
imp 4528 89
imp 4511 4529
imp 4530 89
imp 4531 89
imp 232 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
+ 1396 747
= 169 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 1322
all 4546
all 4547
s 1155
* 4549 5
s 4550
= 722 4551
imp 4552 89
all 4553
imp 4554 89
* 1 4551
+ 4556 112
= 17 4557
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 4555 4562
imp 4563 89
imp 4564 89
imp 4548 4565
imp 4566 89
imp 4567 89
imp 232 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
s 4541
= 169 4577
imp 4578 89
all 4579
imp 4580 89
imp 4581 1322
all 4582
all 4583
s 4549
* 4585 5
s 4586
= 2231 4587
imp 4588 89
all 4589
imp 4590 89
* 1 4587
+ 4592 2229
= 17 4593
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
imp 4591 4598
imp 4599 89
imp 4600 89
imp 4584 4601
imp 4602 89
imp 4603 89
imp 232 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4576 4612
imp 850 1463
all 4614
all 4615
= 2586 859
imp 4617 89
all 4618
imp 4619 89
+ 864 2584
= 17 4621
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
imp 4620 4626
imp 4627 89
imp 4628 89
imp 4616 4629
imp 4630 89
imp 4631 89
imp 232 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 1477 4640
all 4641
spec 887 252 1395
spec 4642 133 4643
spec 4613 311 4644
= 3757 4551
imp 4646 89
all 4647
imp 4648 89
+ 4556 3755
= 17 4650
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
imp 4649 4655
imp 4656 89
imp 4657 89
imp 4548 4658
imp 4659 89
imp 4660 89
imp 232 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4191 4669
spec 4670 1 1395
mp 2741 4671 1395
mp 4540 4645 4672
subst 4377 4378 4379 4503 4673
subst 4300 4301 148 4347 4674
intro 4675
mp 3510 1395 1395
intro 4677
intro 4678
mp 3512 1395 4679
intro 4680
dne 4681
mp 3510 4676 4682
intro 4683
mp 2741 1395 1395
intro 4685
intro 4686
mp 3512 1395 4687
intro 4688
dne 4689
mp 2741 4684 4690
intro 4691
mp 3513 4692 1395
mp 4264 1395 4693
intro 4694
gen 4695
mp 3515 4224 4696
intro 4697
dne 4698
intro 4699
gen 4700
intro 4701
gen 4702
mp 4006 4166 4703
intro 4704
gen 4705
gen 4706
gen 4707
mp 1201 3965 4708
intro 4709
= 619 2285
imp 4711 89
all 4712
imp 4713 89
+ 2290 127
= 17 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 4714 4720
imp 4721 89
imp 4722 89
imp 3450 4723
imp 4724 89
imp 4725 89
imp 232 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 3474 104
imp 4734 4735
all 4736
all 4737
imp 1152 4738
all 4739
= 619 219
imp 4741 89
all 4742
imp 4743 89
+ 224 127
= 17 4745
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
imp 4744 4750
imp 4751 89
imp 4752 89
imp 3426 4753
imp 4754 89
imp 4755 89
imp 232 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 3437 104
imp 4764 4765
all 4766
all 4767
ind 1152
= 17 1
imp 4020 1035
spec 1037 17 1395
spec 4771 1 4772
mp 3437 4773 1395
subst 3399 1 51 4774 3401
spec 4771 5 4772
mp 4764 4776 1395
subst 4770 51 1 4775 4777
intro 4778
intro 4779
gen 4780
gen 4781
mp 4768 4769 4782
= 17 3486
imp 4784 89
imp 3485 4785
imp 4786 89
imp 4787 89
all 4788
imp 2361 932
all 4790
all 4791
= 722 2367
imp 4793 89
all 4794
imp 4795 89
+ 2372 112
= 17 4797
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
imp 4796 4802
imp 4803 89
imp 4804 89
imp 4792 4805
imp 4806 89
imp 4807 89
imp 232 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 3255 2333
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
imp 4827 3511
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4816 4832
imp 850 1412
all 4834
all 4835
imp 4836 1051
imp 4837 89
imp 4838 89
imp 232 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 1598 4193
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4847 4852
all 4853
spec 1123 112 1395
spec 4854 17 4855
spec 4833 5 4856
mp 4734 4857 1395
= 17 3509
imp 4859 89
imp 4827 4860
imp 4861 89
imp 4862 89
all 4863
imp 4792 2381
imp 4865 89
imp 4866 89
imp 232 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 2444 1412
all 4876
all 4877
= 722 2450
imp 4879 89
all 4880
imp 4881 89
+ 2455 112
= 17 4883
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
imp 4882 4888
imp 4889 89
imp 4890 89
imp 4878 4891
imp 4892 89
imp 4893 89
imp 232 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 3299 2415
imp 4903 89
imp 4904 89
imp 232 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 4193
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4902 4918
spec 4220 112 4221
spec 4919 5 4920
mp 4875 4921 1395
= 112 17
= 127 1
* 17 569
= 4925 1
mp 4859 1395 1395
intro 4927
intro 4928
mp 4861 1395 4929
intro 4930
dne 4931
subst 3162 17 3509 4932 3172
= 4925 2193
= 619 2319
imp 4935 89
all 4936
imp 4937 89
+ 2324 127
= 17 4939
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
imp 4938 4944
imp 4945 89
imp 4946 89
imp 3255 4947
imp 4948 89
imp 4949 89
imp 232 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
= 2201 2401
imp 4959 89
all 4960
imp 4961 89
+ 2406 252
= 17 4963
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
imp 4962 4968
imp 4969 89
imp 4970 89
imp 3299 4971
imp 4972 89
imp 4973 89
imp 232 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4913 4770
imp 4982 4983
imp 3864 104
imp 3342 4985
all 4986
spec 4987 5 1395
spec 4984 1 4988
= 112 253
imp 4990 89
imp 4958 4991
mp 4958 1395 1395
intro 4993
intro 4994
mp 4992 1395 4995
intro 4996
dne 4997
mp 4958 4989 4998
mp 4827 1395 1395
intro 5000
intro 5001
mp 4861 1395 5002
intro 5003
dne 5004
mp 4827 4999 5005
refl 253
law 5007
subst 4934 5 1 5006 5008
subst 4926 3509 17 4933 5009
mp 4990 1395 1395
intro 5011
intro 5012
mp 4992 1395 5013
intro 5014
dne 5015
subst 4924 253 17 5010 5016
mp 4923 1395 5017
intro 5018
gen 5019
mp 4864 4922 5020
intro 5021
dne 5022
mp 37 1395 5023
intro 5024
gen 5025
mp 4789 4858 5026
intro 5027
dne 5028
intro 5029
intro 5030
gen 5031
gen 5032
intro 5033
gen 5034
mp 4740 4783 5035
gen 5036
mp 1154 4710 5037
intro 5038
imp 4789 89
= 112 3509
imp 5041 89
imp 4827 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
* 620 17
s 5048
= 7 5049
imp 5050 89
all 5051
imp 5052 89
* 1 5049
+ 5054 5
= 112 5055
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
imp 5053 5060
imp 5061 89
imp 5062 89
all 5063
= 252 244
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
imp 242 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
all 5074
spec 393 5 1395
spec 5075 1 5076
spec 391 112 5077
= 127 2193
imp 5079 89
imp 4913 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
spec 5083 1 1395
= 127 225
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
imp 223 5091
imp 5092 89
= 569 244
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
imp 242 5098
imp 5099 89
= 569 924
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 923 5105
imp 5106 89
imp 5100 5107
imp 1205 5108
all 5109
all 5110
= 169 1210
imp 5112 89
all 5113
imp 5114 89
+ 1215 17
= 127 5116
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
imp 5115 5121
imp 5122 89
imp 5123 89
imp 5111 5124
imp 5125 89
imp 5126 89
imp 5093 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
spec 4825 17 1395
* 51 17
s 5134
= 217 5135
imp 5136 89
all 5137
imp 5138 89
* 1 5135
+ 5140 51
= 112 5141
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
imp 5139 5146
imp 5147 89
* 256 127
s 5149
= 1069 5150
imp 5151 89
all 5152
imp 5153 89
* 1 5150
+ 5155 1067
= 252 5156
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
imp 5154 5161
imp 5162 89
imp 804 5163
imp 1066 5164
all 5165
all 5166
imp 5167 5063
imp 5168 89
imp 5169 89
imp 5148 5170
imp 5171 89
spec 5130 5 1395
mp 5148 1395 1395
= 722 2357
imp 5175 89
all 5176
imp 5177 89
= 7 441
imp 5179 89
all 5180
imp 5181 89
* 1 441
+ 5183 5
= 569 5184
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
imp 5182 5189
imp 5190 89
s 356
* 5192 252
s 5193
= 919 5194
imp 5195 89
all 5196
imp 5197 89
* 1 5194
+ 5199 917
= 569 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5198 5205
imp 5206 89
imp 5191 5207
imp 5178 5208
* 256 569
s 5210
= 1399 5211
imp 5212 89
all 5213
imp 5214 89
* 1 5211
+ 5216 1397
= 576 5217
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
imp 5215 5222
imp 5223 89
imp 585 5224
imp 2444 5225
all 5226
spec 5227 5 1395
spec 5209 1 5228
= 1482 2272
imp 5230 89
all 5231
imp 5232 89
= 722 747
imp 5234 89
all 5235
imp 5236 89
imp 1769 2774
imp 5237 5238
spec 3157 569 3158
spec 5239 846 5240
mp 1066 5241 1395
spec 102 569 1395
mp 5233 5242 5243
mp 2276 5229 5244
mp 804 5245 1395
intro 5246
intro 5247
gen 5248
gen 5249
mp 5167 1395 5250
mp 5062 5251 1395
intro 5252
mp 5169 5174 5253
intro 5254
mp 5172 5173 5255
intro 5256
mp 5132 5133 5257
intro 5258
mp 4827 1395 5259
* 2283 17
s 5261
= 994 5262
imp 5263 89
all 5264
imp 5265 89
* 1 5262
+ 5267 992
= 112 5268
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
imp 5266 5273
imp 5274 89
= 619 5262
imp 5276 89
all 5277
imp 5278 89
+ 5267 127
= 112 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5279 5285
imp 5286 89
* 2365 112
s 5288
= 2201 5289
imp 5290 89
all 5291
imp 5292 89
* 1 5289
+ 5294 252
= 127 5295
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
imp 5293 5300
imp 5301 89
= 7 5289
imp 5303 89
all 5304
imp 5305 89
+ 5294 5
= 127 5307
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
imp 5306 5312
imp 5313 89
imp 5314 4924
imp 5302 5315
* 2448 127
s 5317
= 169 5318
imp 5319 89
all 5320
imp 5321 89
* 1 5318
+ 5323 17
= 252 5324
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
imp 5322 5329
imp 5330 89
= 7 5318
imp 5332 89
all 5333
imp 5334 89
+ 5323 5
= 252 5336
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
imp 5335 5341
imp 5342 89
imp 5343 104
imp 5331 5344
all 5345
= 169 441
imp 5347 89
all 5348
imp 5349 89
+ 5183 17
= 569 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 5350 5356
imp 5357 89
imp 5191 104
imp 5358 5359
all 5360
all 5361
= 576 519
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
imp 517 5367
imp 5368 89
= 576 674
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
imp 673 5374
imp 5375 89
imp 5376 104
imp 5369 5377
all 5378
all 5379
all 5380
spec 687 17 1395
spec 5381 5 5382
spec 5362 618 5383
spec 5346 112 5384
spec 5316 3509 5385
mp 5287 5386 1395
= 2201 620
imp 5388 89
all 5389
imp 5390 89
= 2957 846
imp 5392 89
all 5393
imp 5394 89
* 846 112
s 5396
= 7 5397
imp 5398 89
all 5399
imp 5400 89
* 1 5397
+ 5402 5
= 127 5403
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
imp 5401 5408
imp 5409 89
= 817 5289
imp 5411 89
all 5412
imp 5413 89
+ 5294 815
= 127 5415
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
imp 5414 5420
imp 5421 89
imp 5410 5422
imp 5395 5423
imp 2276 5164
all 5425
spec 5426 127 1395
spec 5424 1 5427
spec 92 618 1395
mp 5391 5428 5429
mp 5062 5430 1395
mp 5275 5387 5431
mp 5041 5260 5432
intro 5433
mp 5044 5086 5434
intro 5435
mp 5085 1395 5436
intro 5437
gen 5438
mp 5064 5078 5439
intro 5440
dne 5441
intro 5442
mp 1050 1395 1395
intro 5444
intro 5445
mp 1052 1395 5446
intro 5447
dne 5448
mp 1050 5443 5449
intro 5450
mp 853 1395 1395
intro 5452
intro 5453
mp 1052 1395 5454
intro 5455
dne 5456
mp 853 5451 5457
intro 5458
mp 1053 1395 1395
intro 5460
intro 5461
mp 1055 1395 5462
intro 5463
dne 5464
mp 1053 5459 5465
intro 5466
mp 232 1395 1395
intro 5468
intro 5469
mp 1055 1395 5470
intro 5471
dne 5472
mp 232 5467 5473
intro 5474
mp 1056 5475 1395
mp 5047 1395 5476
intro 5477
gen 5478
mp 1058 1395 5479
intro 5480
dne 5481
mp 5040 1395 5482
intro 5483
gen 5484
mp 1061 1395 5485
intro 5486
dne 5487
intro 5488
gen 5489
gen 5490
gen 5491
mp 1124 5039 5492
intro 5493
= 5 51
= 17 51
= 619 5135
imp 5497 89
all 5498
imp 5499 89
+ 5140 127
= 112 5501
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
imp 5500 5506
imp 5507 89
= 7 5135
imp 5509 89
all 5510
imp 5511 89
+ 5140 5
= 112 5513
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
imp 5512 5518
imp 5519 89
= 112 1
imp 5520 5521
imp 5508 5522
* 51 112
s 5524
= 169 5525
imp 5526 89
all 5527
imp 5528 89
* 1 5525
+ 5530 17
= 127 5531
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 5529 5536
imp 5537 89
= 7 5525
imp 5539 89
all 5540
imp 5541 89
+ 5530 5
= 127 5543
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
imp 5542 5548
imp 5549 89
imp 5550 104
imp 5538 5551
all 5552
= 569 519
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 517 5558
imp 5559 89
= 569 674
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
imp 673 5565
imp 5566 89
imp 5567 104
imp 5560 5568
all 5569
all 5570
all 5571
spec 687 5 1395
spec 5572 1 5573
spec 685 0 5574
spec 5553 17 5575
spec 5523 51 5576
mp 1022 5577 1395
mp 232 5578 1395
intro 5579
mp 1022 1395 1395
intro 5581
intro 5582
mp 1024 1395 5583
intro 5584
dne 5585
mp 1022 5580 5586
intro 5587
mp 1010 1395 1395
intro 5589
intro 5590
mp 1024 1395 5591
intro 5592
dne 5593
mp 1010 5588 5594
intro 5595
mp 1025 1395 1395
intro 5597
intro 5598
mp 1027 1395 5599
intro 5600
dne 5601
mp 1025 5596 5602
intro 5603
mp 1027 1395 5470
intro 5605
dne 5606
mp 232 5604 5607
intro 5608
mp 1028 5609 1395
mp 5496 1395 5610
intro 5611
gen 5612
mp 1030 1395 5613
intro 5614
dne 5615
mp 5495 1395 5616
intro 5617
gen 5618
mp 1033 1395 5619
intro 5620
dne 5621
intro 5622
gen 5623
gen 5624
mp 1038 5494 5625
intro 5626
+ 148 1
= 5628 17
imp 5629 89
all 5630
imp 5631 89
= 113 148
imp 5633 89
all 5634
imp 5635 89
= 128 146
imp 5637 89
all 5638
imp 5639 89
= 147 5
imp 5641 89
all 5642
imp 5643 89
imp 5644 692
imp 5640 5645
imp 108 1437
imp 1688 5647
all 5648
spec 125 17 1395
spec 5649 70 5650
spec 5646 5 5651
= 128 3653
imp 5653 89
all 5654
imp 5655 89
imp 302 5656
spec 332 17 1395
spec 5657 1 5658
imp 3389 302
imp 97 5660
spec 210 0 1395
spec 5661 1 5662
mp 97 5663 2126
refl 0
law 5665
subst 191 0 1 1395 5666
mp 191 1395 5667
intro 5668
mp 3389 5664 5669
mp 302 5659 5670
mp 5636 5652 5671
= 148 1
imp 5673 5644
spec 110 70 1395
spec 5674 5 5675
mp 984 5676 1395
mp 5632 5672 5677
intro 5678
* 17 0
mul0 17
law 5681
= 148 311
refl 70
law 5684
subst 5683 1 0 1395 5685
subst 5673 5680 0 5682 5686
= 1 148
subst 5688 70 5 1395 5685
subst 4770 70 0 5687 5689
mp 1879 1395 5690
intro 5691
mp 192 5679 5692
mp 117 1395 5693
intro 5694
gen 5695
mp 986 1395 5696
intro 5697
dne 5698
intro 5699
intro 5700
gen 5701
gen 5702
mp 991 5627 5703
intro 5704
mp 971 1395 1395
intro 5706
intro 5707
mp 973 3230 5708
intro 5709
dne 5710
mp 901 5711 1395
mp 905 5712 1395
intro 5713
intro 5714
intro 5715
gen 5716
gen 5717
gen 5718
mp 983 5705 5719
intro 5720
imp 204 89
spec 616 1 1395
spec 615 5 5723
mp 5722 5724 1395
mp 186 1395 5725
intro 5726
dne 5727
intro 5728
gen 5729
gen 5730
mp 897 5721 5731
intro 5732
imp 1062 89
all 5734
imp 5735 89
imp 891 5736
all 5737
imp 1034 89
all 5739
imp 5740 89
ind 891
spec 5739 51 1395
spec 287 1 1395
mp 287 5743 5744
intro 5745
mp 5741 5742 5746
imp 3474 89
all 5748
imp 5749 89
* 1 17
spec 5748 5751 1395
* 112 569
s 5753
+ 5754 1
= 5755 2285
imp 5756 89
all 5757
imp 5758 89
+ 2290 5753
= 17 5760
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
imp 5759 5765
imp 5766 89
imp 5767 89
imp 3450 5768
imp 5769 89
imp 5770 89
imp 232 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 1112 5779
* 112 576
s 5781
+ 5782 1
= 5783 859
imp 5784 89
all 5785
imp 5786 89
+ 864 5781
= 17 5788
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
imp 5787 5793
imp 5794 89
imp 5795 89
imp 3497 5796
imp 5797 89
imp 5798 89
imp 232 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 946 5807
all 5808
spec 887 17 1395
spec 5809 5 5810
spec 5780 1 5811
mp 845 5812 1395
mp 884 5752 5813
intro 5814
mp 5750 1395 5815
intro 5816
gen 5817
mp 890 1395 5818
intro 5819
dne 5820
intro 5821
gen 5822
mp 5738 5747 5823
gen 5824
mp 893 5733 5825
intro 5826
* 127 569
s 5828
+ 5829 1
= 5830 2285
imp 5831 89
all 5832
imp 5833 89
+ 2290 5828
= 17 5835
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
imp 5834 5840
imp 5841 89
imp 5842 89
imp 3450 5843
imp 5844 89
imp 5845 89
imp 232 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
* 252 576
s 5855
+ 5856 1
= 5857 2367
imp 5858 89
all 5859
imp 5860 89
+ 2372 5855
= 17 5862
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
imp 5861 5867
imp 5868 89
imp 5869 89
imp 4792 5870
imp 5871 89
imp 5872 89
imp 232 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
= 7 438
imp 5882 89
all 5883
imp 5884 89
* 1 438
+ 5886 5
= 569 5887
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
imp 5885 5892
imp 5893 89
imp 5894 251
imp 2361 5895
all 5896
all 5897
imp 5898 89
imp 5869 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 585 251
imp 2444 5907
all 5908
all 5909
imp 5910 89
imp 4890 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
* 17 127
= 780 749
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
imp 746 5925
imp 5926 89
imp 5927 251
imp 740 5928
all 5929
all 5930
imp 5931 89
imp 736 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
all 5940
all 5941
spec 772 5 1395
spec 5942 1 5943
spec 770 356 5944
spec 5919 5920 5945
* 569 747
s 5947
+ 5948 1
= 5949 2450
imp 5950 89
all 5951
imp 5952 89
+ 2455 5947
= 17 5954
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
imp 5953 5959
imp 5960 89
imp 5961 89
imp 4878 5962
imp 5963 89
imp 5964 89
imp 232 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
s 1396
= 169 5974
imp 5975 89
all 5976
imp 5977 89
imp 5978 1322
all 5979
all 5980
* 576 780
s 5982
+ 5983 1
s 2357
* 5985 5
s 5986
= 5984 5987
imp 5988 89
all 5989
imp 5990 89
* 1 5987
+ 5992 5982
= 17 5993
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
imp 5991 5998
imp 5999 89
imp 6000 89
imp 5981 6001
imp 6002 89
imp 6003 89
imp 232 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
= 112 225
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
imp 223 6017
imp 6018 89
= 252 1404
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
imp 1403 6024
imp 6025 89
imp 5071 6026
imp 2444 6027
all 6028
all 6029
= 112 5954
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
imp 5953 6035
imp 6036 89
imp 6037 89
imp 6030 6038
imp 6039 89
imp 6040 89
imp 6019 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
spec 6010 5 1395
spec 6044 1 1395
= 217 5525
imp 6049 89
all 6050
imp 6051 89
+ 5530 51
= 127 6053
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 6052 6058
imp 6059 89
= 289 846
imp 6061 89
all 6062
imp 6063 89
= 289 2272
imp 6065 89
all 6066
imp 6067 89
* 51 127
s 6069
= 7 6070
imp 6071 89
all 6072
imp 6073 89
* 1 6070
+ 6075 5
= 252 6076
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 6074 6081
imp 6082 89
imp 6083 5520
imp 6068 6084
spec 5897 0 1395
spec 6085 51 6086
spec 293 252 1395
mp 6064 6087 6088
mp 6060 6089 1395
mp 232 1395 6090
= 5 576
imp 6092 89
* 256 252
s 6094
= 919 6095
imp 6096 89
all 6097
imp 6098 89
* 1 6095
+ 6100 917
= 569 6101
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
imp 6099 6106
imp 6107 89
+ 256 1
= 6109 2357
imp 6110 89
all 6111
imp 6112 89
+ 5192 1
= 6114 2440
imp 6115 89
all 6116
imp 6117 89
* 5192 569
s 6119
= 7 6120
imp 6121 89
all 6122
imp 6123 89
* 1 6120
+ 6125 5
= 576 6126
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
imp 6124 6131
imp 6132 89
* 5192 127
s 6134
= 7 6135
imp 6136 89
all 6137
imp 6138 89
* 1 6135
+ 6140 5
= 252 6141
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
imp 6139 6146
imp 6147 89
imp 6133 6148
imp 6118 6149
* 1 747
imp 756 5894
imp 5978 6152
all 6153
spec 6154 6 1395
spec 6150 6151 6155
= 6114 6
imp 6157 89
all 6158
imp 6159 89
imp 2774 6160
spec 175 6 1395
spec 6161 576 6162
mp 1205 6163 1395
mp 6113 6156 6164
= 722 780
imp 6166 89
all 6167
imp 6168 89
* 356 569
s 6170
= 7 6171
imp 6172 89
all 6173
imp 6174 89
* 1 6171
+ 6176 5
= 576 6177
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
imp 6175 6182
imp 6183 89
= 1399 6120
imp 6185 89
all 6186
imp 6187 89
+ 6125 1397
= 576 6189
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
imp 6188 6194
imp 6195 89
imp 6184 6196
imp 6169 6197
* 256 576
s 6199
= 1309 6200
imp 6201 89
all 6202
imp 6203 89
* 1 6200
+ 6205 1307
= 747 6206
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
imp 6204 6211
imp 6212 89
imp 756 6213
imp 2396 6214
all 6215
spec 6216 5 1395
spec 6198 1 6217
mp 1205 6218 1395
all 6154
s 1306
= 169 6221
imp 6222 89
all 6223
imp 6224 89
imp 6225 790
all 6226
all 6227
= 722 2440
imp 6229 89
all 6230
imp 6231 89
imp 681 6184
imp 6232 6233
imp 6228 6234
s 1447
= 169 6236
imp 6237 89
all 6238
imp 6239 89
* 168 780
s 6241
= 7 6242
imp 6243 89
all 6244
imp 6245 89
* 1 6242
+ 6247 5
= 1396 6248
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6246 6253
imp 6254 89
imp 6255 756
imp 6240 6256
all 6257
all 6258
imp 5894 756
imp 5978 6260
imp 6259 6261
all 6262
* 168 1396
s 6264
= 7 6265
imp 6266 89
all 6267
imp 6268 89
* 1 6265
+ 6270 5
= 1306 6271
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
imp 6269 6276
imp 6277 89
imp 6278 789
imp 568 6279
all 6280
all 6281
imp 585 789
imp 797 6283
imp 6282 6284
all 6285
all 6286
* 168 1306
s 6288
= 7 6289
imp 6290 89
all 6291
imp 6292 89
* 1 6289
+ 6294 5
= 1447 6295
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 6293 6300
imp 6301 89
= 1396 578
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
imp 575 6307
imp 6308 89
imp 6302 6309
imp 568 6310
all 6311
all 6312
= 747 700
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
imp 698 6318
imp 6319 89
imp 6320 6255
imp 797 6321
imp 6313 6322
all 6323
all 6324
all 6325
* 168 1447
s 6327
= 7 6328
imp 6329 89
all 6330
imp 6331 89
* 1 6328
+ 6333 5
= 1522 6334
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
imp 6332 6339
imp 6340 89
imp 6341 585
imp 568 6342
all 6343
all 6344
imp 804 6278
imp 797 6346
imp 6345 6347
all 6348
all 6349
all 6350
all 6351
= 1618 782
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 779 6357
imp 6358 89
imp 6359 585
imp 568 6360
all 6361
all 6362
= 1447 578
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
imp 575 6368
imp 6369 89
imp 804 6370
imp 797 6371
imp 6363 6372
all 6373
all 6374
all 6375
all 6376
all 6377
spec 813 252 1395
spec 6378 127 6379
spec 6352 112 6380
spec 6326 17 6381
spec 6287 2272 6382
spec 6263 5 6383
spec 6235 1 6384
mp 6220 6385 1395
mp 2361 6386 1395
mp 251 6387 1395
mp 5894 6219 6388
mp 6108 6165 6389
intro 6390
= 25 747
imp 6392 89
all 6393
imp 6394 89
imp 4770 89
imp 6396 2774
imp 121 6397
spec 210 5 1395
spec 6398 576 6399
imp 2921 121
spec 325 5 1395
spec 6401 576 6402
mp 2361 6403 1395
mp 6395 6400 6404
mp 6093 6405 1395
mp 1205 6391 6406
mp 931 1395 6407
intro 6408
* 17 1396
s 6410
+ 6411 1
s 6
* 6413 127
s 6414
= 6412 6415
imp 6416 89
all 6417
imp 6418 89
* 1 6415
+ 6420 6410
= 252 6421
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
imp 6419 6426
imp 6427 89
subst 2049 5 576 1395 2124
s 2440
* 6430 127
s 6431
= 1399 6432
imp 6433 89
all 6434
imp 6435 89
* 1 6432
+ 6437 1397
= 252 6438
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
imp 6436 6443
imp 6444 89
* 2357 112
s 6446
= 7 6447
imp 6448 89
all 6449
imp 6450 89
* 1 6447
+ 6452 5
= 127 6453
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
imp 6451 6458
imp 6459 89
+ 2272 1
= 6461 6447
imp 6462 89
all 6463
imp 6464 89
+ 6452 576
= 127 6466
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
imp 6465 6471
imp 6472 89
+ 2357 1
* 2440 127
s 6475
= 6474 6476
imp 6477 89
all 6478
imp 6479 89
* 1 6476
+ 6481 747
= 252 6482
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 6480 6487
imp 6488 89
= 7 6476
imp 6490 89
all 6491
imp 6492 89
+ 6481 5
= 252 6494
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
imp 6493 6499
imp 6500 89
= 576 1
imp 6501 6502
imp 6489 6503
* 5974 252
s 6505
= 169 6506
imp 6507 89
all 6508
imp 6509 89
* 1 6506
+ 6511 17
= 569 6512
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
imp 6510 6517
imp 6518 89
= 7 6506
imp 6520 89
all 6521
imp 6522 89
+ 6511 5
= 569 6524
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
imp 6523 6529
imp 6530 89
imp 6531 104
imp 6519 6532
all 6533
= 169 6171
imp 6535 89
all 6536
imp 6537 89
+ 6176 17
= 576 6539
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
imp 6538 6544
imp 6545 89
imp 6184 104
imp 6546 6547
all 6548
all 6549
= 747 519
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
imp 517 6555
imp 6556 89
= 747 674
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
imp 673 6562
imp 6563 89
imp 6564 104
imp 6557 6565
all 6566
all 6567
all 6568
spec 687 112 1395
spec 6569 17 6570
spec 6550 576 6571
spec 6534 569 6572
spec 6504 1 6573
* 2357 252
s 6575
= 6461 6576
imp 6577 89
all 6578
imp 6579 89
* 1 6576
+ 6581 576
= 569 6582
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
imp 6580 6587
imp 6588 89
= 6474 2357
imp 6590 89
all 6591
imp 6592 89
+ 2440 1
= 6594 2440
imp 6595 89
all 6596
imp 6597 89
* 2440 569
s 6599
= 7 6600
imp 6601 89
all 6602
imp 6603 89
* 1 6600
+ 6605 5
= 576 6606
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
imp 6604 6611
imp 6612 89
imp 6613 6501
imp 6598 6614
spec 6154 576 1395
spec 6615 569 6616
spec 92 2272 1395
mp 6593 6617 6618
mp 6589 6619 1395
mp 6473 6574 6620
= 169 482
imp 6622 89
all 6623
imp 6624 89
* 1 482
+ 6626 17
= 252 6627
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
imp 6625 6632
imp 6633 89
subst 6634 5 576 1395 1395
mp 6460 6621 6635
subst 6445 569 1 6636 1395
subst 6428 576 5 6429 6637
mp 931 1395 6638
intro 6639
mp 6093 6409 6640
intro 6641
dne 6642
intro 6643
intro 6644
gen 6645
gen 6646
mp 4792 1395 6647
mp 5869 6648 1395
intro 6649
mp 5872 6091 6650
intro 6651
mp 5875 6048 6652
intro 6653
mp 6046 6047 6654
intro 6655
intro 6656
mp 5898 1395 1395
intro 6658
intro 6659
mp 5900 1395 6660
intro 6661
dne 6662
mp 5898 6657 6663
intro 6664
mp 5869 1395 1395
intro 6666
intro 6667
mp 5900 1395 6668
intro 6669
dne 6670
mp 5869 6665 6671
intro 6672
mp 5901 6673 1395
mp 6012 1395 6674
intro 6675
gen 6676
mp 5903 1395 6677
intro 6678
dne 6679
mp 5973 1395 6680
intro 6681
gen 6682
mp 5906 5946 6683
intro 6684
dne 6685
intro 6686
mp 736 1395 1395
intro 6688
intro 6689
mp 835 1395 6690
intro 6691
dne 6692
mp 736 6687 6693
intro 6694
mp 833 1395 1395
intro 6696
intro 6697
mp 835 1395 6698
intro 6699
dne 6700
mp 833 6695 6701
intro 6702
mp 836 1395 1395
intro 6704
intro 6705
mp 838 1395 6706
intro 6707
dne 6708
mp 836 6703 6709
intro 6710
mp 838 1395 5470
intro 6712
dne 6713
mp 232 6711 6714
intro 6715
mp 839 6716 1395
mp 5881 1395 6717
intro 6718
gen 6719
mp 841 1395 6720
intro 6721
dne 6722
mp 5854 1395 6723
intro 6724
gen 6725
mp 844 1395 6726
intro 6727
dne 6728
intro 6729
gen 6730
gen 6731
gen 6732
mp 888 5827 6733
intro 6734
* 356 576
s 6736
= 7 6737
imp 6738 89
all 6739
imp 6740 89
* 1 6737
+ 6742 5
= 747 6743
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
imp 6741 6748
imp 6749 89
imp 6750 89
all 6751
imp 789 89
all 6753
imp 6754 89
= 1396 244
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 242 6760
imp 6761 89
imp 6762 89
all 6763
imp 6764 89
all 6765
spec 393 569 1395
spec 6766 252 6767
spec 6755 5 6768
= 169 6737
imp 6770 89
all 6771
imp 6772 89
+ 6742 17
= 747 6774
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
imp 6773 6779
imp 6780 89
* 618 747
s 6782
= 7 6783
imp 6784 89
all 6785
imp 6786 89
* 1 6783
+ 6788 5
= 780 6789
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
imp 6787 6794
imp 6795 89
* 618 569
s 6797
= 169 6798
imp 6799 89
all 6800
imp 6801 89
* 1 6798
+ 6803 17
= 576 6804
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
imp 6802 6809
imp 6810 89
= 7 6798
imp 6812 89
all 6813
imp 6814 89
+ 6803 5
= 576 6816
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
imp 6815 6821
imp 6822 89
imp 6823 104
imp 6811 6824
* 620 576
s 6826
= 169 6827
imp 6828 89
all 6829
imp 6830 89
* 1 6827
+ 6832 17
= 747 6833
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
imp 6831 6838
imp 6839 89
= 7 6827
imp 6841 89
all 6842
imp 6843 89
+ 6832 5
= 747 6845
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 6844 6850
imp 6851 89
imp 6852 104
imp 6840 6853
all 6854
* 356 747
s 6856
= 169 6857
imp 6858 89
all 6859
imp 6860 89
* 1 6857
+ 6862 17
= 780 6863
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
imp 6861 6868
imp 6869 89
= 7 6857
imp 6871 89
all 6872
imp 6873 89
+ 6862 5
= 780 6875
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
imp 6874 6880
imp 6881 89
imp 6882 104
imp 6870 6883
all 6884
all 6885
= 1396 519
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
imp 517 6891
imp 6892 89
= 1396 674
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 673 6898
imp 6899 89
imp 6900 104
imp 6893 6901
all 6902
all 6903
all 6904
spec 687 252 1395
spec 6905 127 6906
spec 6886 17 6907
spec 6855 1 6908
spec 6825 5 6909
= 619 252
imp 6911 89
all 6912
imp 6913 89
imp 6796 6823
imp 6914 6915
imp 740 6256
all 6917
spec 6918 17 1395
spec 6916 1 6919
mp 2812 6920 1395
mp 6750 6921 1395
mp 5191 6910 6922
mp 5358 6923 1395
subst 6796 1 5 6924 1395
mp 6781 1395 6925
intro 6926
gen 6927
mp 6752 6769 6928
intro 6929
dne 6930
intro 6931
intro 6932
intro 6933
gen 6934
gen 6935
gen 6936
gen 6937
gen 6938
gen 6939
gen 6940
mp 814 6735 6941
intro 6942
imp 421 341
imp 302 6944
all 6945
+ 252 17
+ 6947 1
= 6948 5
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
imp 6946 6953
imp 6954 89
imp 6955 89
imp 302 6956
imp 6957 89
imp 6958 89
all 6959
+ 569 112
+ 6961 1
= 6962 5
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
imp 344 6967
imp 6968 89
imp 6969 89
imp 302 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
spec 354 113 1395
spec 6975 5 6976
imp 789 251
imp 1066 6978
all 6979
all 6980
imp 6981 89
imp 1136 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
imp 756 707
imp 740 6991
all 6992
all 6993
imp 6994 89
all 6995
imp 2563 341
imp 302 6997
all 6998
imp 789 707
imp 1066 7000
all 7001
all 7002
imp 7003 89
all 7004
imp 7005 89
imp 1602 7006
imp 6999 7007
imp 302 7008
imp 6255 707
imp 568 7010
all 7011
all 7012
imp 7013 89
all 7014
imp 7015 89
imp 1684 7016
imp 344 7017
imp 302 7018
all 7019
= 1306 578
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
imp 575 7025
imp 7026 89
imp 7027 707
imp 568 7028
all 7029
all 7030
imp 7031 89
all 7032
imp 7033 89
imp 1769 7034
imp 344 7035
imp 302 7036
all 7037
all 7038
spec 720 127 1395
spec 7039 112 7040
spec 7020 17 7041
spec 7009 1 7042
mp 302 7043 1395
mp 6946 7044 1395
= 1285 6947
imp 7046 89
all 7047
imp 7048 89
= 1341 6961
imp 7050 89
all 7051
imp 7052 89
imp 6966 1602
imp 7053 7054
spec 1870 4470 1871
spec 7055 1 7056
= 4470 4470
spec 7047 5 1395
refl 4470
law 7060
mp 7058 7059 7061
intro 7062
mp 7049 7057 7063
mp 6952 7064 1395
mp 1437 7045 7065
imp 6255 251
imp 1205 7067
all 7068
all 7069
imp 7070 89
imp 2213 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
* 620 112
s 7080
= 619 7081
imp 7082 89
all 7083
imp 7084 89
* 1 7081
+ 7086 127
= 5 7087
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
imp 7085 7092
imp 7093 89
= 127 5887
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 5885 7099
imp 7100 89
= 112 5887
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
imp 5885 7106
imp 7107 89
imp 7101 7108
imp 1066 7109
all 7110
all 7111
imp 7112 89
imp 7094 7113
imp 7114 89
imp 7115 89
all 7116
imp 2563 473
imp 302 7118
all 7119
= 8 569
imp 7121 89
all 7122
imp 7123 89
imp 7124 554
imp 302 7125
all 7126
* 846 127
s 7128
= 169 7129
imp 7130 89
all 7131
imp 7132 89
* 1 7129
+ 7134 17
= 5 7135
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
imp 7133 7140
imp 7141 89
= 252 578
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
imp 575 7147
imp 7148 89
imp 7149 592
imp 1205 7150
all 7151
all 7152
imp 7153 89
imp 7142 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 337 7159
imp 7127 7160
imp 550 7161
imp 337 425
imp 302 7163
all 7164
= 5 5351
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
imp 5350 7170
imp 7171 89
= 569 749
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
imp 746 7177
imp 7178 89
= 112 749
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
imp 746 7184
imp 7185 89
imp 7179 7186
imp 568 7187
all 7188
all 7189
imp 7190 89
imp 7172 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 421 7196
imp 7165 7197
imp 417 7198
all 7199
spec 608 1 1395
spec 607 5 7201
spec 7200 112 7202
spec 7162 17 7203
mp 298 7204 1395
mp 7120 7205 1395
= 6962 17
imp 7207 89
all 7208
imp 7209 89
= 113 6961
imp 7211 89
all 7212
imp 7213 89
+ 576 127
= 128 7215
imp 7216 89
all 7217
imp 7218 89
+ 7215 1
= 7220 5
imp 7221 89
all 7222
imp 7223 89
imp 7224 692
imp 7219 7225
spec 5649 6947 5650
spec 7226 5 7227
+ 17 252
= 7229 6947
spec 7212 252 1395
spec 4418 252 4419
mp 7230 7231 7232
intro 7233
mp 7214 7228 7234
mp 7210 7235 1395
mp 117 7206 7236
imp 6278 251
imp 2314 7238
all 7239
all 7240
imp 7241 89
imp 2969 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
spec 7248 1 1395
imp 789 7108
imp 1066 7252
all 7253
all 7254
imp 7255 89
imp 7094 7256
imp 7257 89
spec 7074 17 1395
mp 7094 1395 1395
= 252 6177
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
imp 6175 7265
imp 7266 89
= 127 6177
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 6175 7272
imp 7273 89
imp 7267 7274
imp 5237 7275
= 252 749
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
imp 746 7281
imp 7282 89
imp 7179 7283
imp 2314 7284
all 7285
spec 7286 5 1395
spec 7276 1 7287
mp 1066 7288 1395
* 356 780
s 7290
= 7 7291
imp 7292 89
all 7293
imp 7294 89
* 1 7291
+ 7296 5
= 1396 7297
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
imp 7295 7302
imp 7303 89
imp 7304 7267
imp 5237 7305
imp 6278 7179
imp 2314 7307
all 7308
spec 7309 5 1395
spec 7306 1 7310
mp 1066 7311 1395
mp 789 7312 1395
mp 7101 7289 7313
intro 7314
intro 7315
gen 7316
gen 7317
mp 7255 7260 7318
intro 7319
mp 7258 7259 7320
intro 7321
mp 7076 7251 7322
intro 7323
intro 7324
mp 7112 1395 1395
intro 7326
intro 7327
mp 7114 1395 7328
intro 7329
dne 7330
mp 7112 7325 7331
intro 7332
intro 7260
intro 7334
mp 7114 1395 7335
intro 7336
dne 7337
mp 7094 7333 7338
intro 7339
mp 7115 7340 1395
mp 7250 1395 7341
intro 7342
gen 7343
mp 7117 7237 7344
intro 7345
dne 7346
mp 7079 1395 7347
intro 7348
gen 7349
mp 6996 7066 7350
intro 7351
dne 7352
intro 7353
mp 6952 1395 1395
intro 7355
intro 7356
mp 6954 1395 7357
intro 7358
dne 7359
mp 6952 7354 7360
intro 7361
mp 6946 1395 1395
intro 7363
intro 7364
mp 6954 1395 7365
intro 7366
dne 7367
mp 6946 7362 7368
intro 7369
mp 6955 1395 1395
intro 7371
intro 7372
mp 6957 1395 7373
intro 7374
dne 7375
mp 6955 7370 7376
intro 7377
mp 302 1395 1395
intro 7379
intro 7380
mp 6957 1395 7381
intro 7382
dne 7383
mp 302 7378 7384
intro 7385
mp 6958 7386 1395
mp 6990 1395 7387
intro 7388
gen 7389
mp 6960 6977 7390
intro 7391
dne 7392
gen 7393
gen 7394
gen 7395
gen 7396
mp 773 6943 7397
intro 7398
imp 756 7108
imp 2259 7400
all 7401
all 7402
imp 7403 89
all 7404
imp 7405 89
imp 337 7406
all 7407
spec 7407 5 1395
mp 1878 7409 2036
intro 7410
= 169 618
imp 7412 89
all 7413
imp 7414 89
imp 7415 7400
all 7416
all 7417
imp 7418 89
all 7419
imp 7420 89
imp 480 7421
imp 7407 7422
all 7423
= 2 17
imp 7425 89
all 7426
imp 7427 89
imp 236 708
all 7429
all 7430
imp 7431 89
all 7432
imp 7433 89
imp 7428 7434
ind 7407
= 0 244
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
imp 242 7441
imp 7442 89
imp 5894 7443
imp 236 7444
all 7445
all 7446
spec 7432 0 1395
= 722 0
imp 7449 89
all 7450
imp 7451 89
imp 97 2774
imp 7452 7453
spec 3157 0 3158
spec 7454 5 7455
mp 236 7456 1395
mp 7428 7457 3174
mp 3147 3148 7458
intro 7459
dne 7460
intro 7461
intro 7462
gen 7463
gen 7464
mp 7447 7448 7465
intro 7466
intro 7467
mp 7435 7436 7468
mp 337 1395 1395
= 169 620
imp 7471 89
all 7472
imp 7473 89
imp 789 592
imp 7474 7475
all 7476
all 7477
imp 7478 89
all 7479
imp 7480 89
imp 6184 89
all 7482
imp 756 89
all 7484
imp 7485 89
= 780 244
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
imp 242 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
all 7496
spec 393 252 1395
spec 7497 127 7498
spec 7486 5 7499
imp 6255 7186
imp 850 7501
all 7502
all 7503
imp 7504 89
all 7505
imp 7506 89
* 618 252
s 7508
= 169 7509
imp 7510 89
all 7511
imp 7512 89
* 1 7509
+ 7514 17
= 5 7515
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
imp 7513 7520
imp 7521 89
imp 7283 7186
imp 740 7523
all 7524
all 7525
imp 7526 89
imp 7522 7527
imp 7528 89
imp 7529 89
all 7530
= 59 569
imp 7532 89
all 7533
imp 7534 89
imp 2563 7535
imp 302 7536
all 7537
* 620 569
s 7539
= 169 7540
imp 7541 89
all 7542
imp 7543 89
* 1 7540
+ 7545 17
= 5 7546
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
imp 7544 7551
imp 7552 89
= 569 782
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
imp 779 7558
imp 7559 89
= 112 782
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
imp 779 7565
imp 7566 89
imp 7560 7567
imp 1066 7568
all 7569
all 7570
imp 7571 89
imp 7553 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 2563 7577
imp 7538 7578
imp 1266 7579
= 289 569
imp 7581 89
all 7582
imp 7583 89
= 59 576
imp 7585 89
all 7586
imp 7587 89
imp 337 7588
imp 302 7589
all 7590
= 5 6774
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
imp 6773 7596
imp 7597 89
= 576 6248
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
imp 6246 7603
imp 7604 89
= 112 6248
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
imp 6246 7610
imp 7611 89
imp 7605 7612
imp 568 7613
all 7614
all 7615
imp 7616 89
imp 7598 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 7124 7622
imp 7591 7623
imp 7584 7624
all 7625
= 747 578
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
imp 575 7631
imp 7632 89
imp 7633 592
imp 568 7634
all 7635
all 7636
imp 7637 89
imp 564 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
imp 337 7643
imp 557 7644
imp 550 7645
all 7646
all 7647
spec 608 5 1395
spec 7648 112 7649
spec 7626 17 7650
spec 7580 1 7651
mp 417 7652 1395
= 8 576
imp 7654 89
all 7655
imp 7656 89
imp 7657 7535
imp 302 7658
spec 7659 1 1395
mp 302 7660 1395
= 128 569
imp 7662 89
all 7663
imp 7664 89
= 25 252
imp 7666 89
all 7667
imp 7668 89
imp 1437 108
imp 7669 7670
spec 125 1 1395
spec 124 112 7672
spec 7671 252 7673
mp 421 7674 1395
mp 7665 7675 1395
mp 7124 7661 7676
intro 7677
intro 7678
gen 7679
mp 428 7653 7680
= 1482 127
imp 7682 89
all 7683
imp 7684 89
imp 1769 108
imp 6395 7686
spec 124 569 7672
spec 7687 112 7688
* 618 576
s 7690
= 7 7691
imp 7692 89
all 7693
imp 7694 89
* 1 7691
+ 7696 5
= 747 7697
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 7695 7702
imp 7703 89
= 8 747
imp 7705 89
all 7706
imp 7707 89
imp 7704 7708
= 8 780
imp 7710 89
all 7711
imp 7712 89
imp 789 7713
all 7714
= 8 1396
imp 7716 89
all 7717
imp 7718 89
imp 6762 7719
all 7720
all 7721
spec 613 569 1395
spec 7722 252 7723
spec 7715 17 7724
spec 7709 1 7725
mp 6184 7726 1395
mp 7657 7689 7727
mp 7685 7728 1395
mp 421 7681 7729
imp 6278 7567
imp 2276 7731
all 7732
all 7733
imp 7734 89
all 7735
imp 7736 89
spec 7735 1 1395
= 5 252
imp 7739 89
= 722 576
imp 7741 89
all 7742
imp 7743 89
= 569 6875
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
imp 6874 7749
imp 7750 89
= 127 6875
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
imp 6874 7756
imp 7757 89
imp 7751 7758
imp 7744 7759
= 252 6248
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
imp 6246 7765
imp 7766 89
imp 7605 7767
imp 1205 7768
all 7769
spec 7770 5 1395
spec 7760 1 7771
mp 740 7772 1395
* 356 1396
s 7774
= 7 7775
imp 7776 89
all 7777
imp 7778 89
* 1 7775
+ 7780 5
= 1306 7781
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 7779 7786
imp 7787 89
imp 7788 7751
imp 7744 7789
imp 6302 7605
imp 1205 7791
all 7792
spec 7793 5 1395
spec 7790 1 7794
mp 740 7795 1395
mp 6255 7796 1395
mp 7283 7773 7797
intro 7798
= 25 569
imp 7800 89
all 7801
imp 7802 89
spec 6398 252 6399
spec 6401 252 6402
mp 850 7805 1395
mp 7803 7804 7806
mp 7740 7807 1395
mp 740 7799 7808
mp 7186 1395 7809
intro 7810
* 6 747
s 7812
= 169 7813
imp 7814 89
all 7815
imp 7816 89
* 1 7813
+ 7818 17
= 127 7819
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
imp 7817 7824
imp 7825 89
subst 2049 5 252 1395 2124
* 846 780
s 7828
= 7 7829
imp 7830 89
all 7831
imp 7832 89
* 1 7829
+ 7834 5
= 1396 7835
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
imp 7833 7840
imp 7841 89
* 2272 747
s 7843
= 7 7844
imp 7845 89
all 7846
imp 7847 89
* 1 7844
+ 7849 5
= 127 7850
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
imp 7848 7855
imp 7856 89
= 619 7829
imp 7858 89
all 7859
imp 7860 89
+ 7834 127
= 1396 7862
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
imp 7861 7867
imp 7868 89
* 2272 1396
s 7870
= 2201 7871
imp 7872 89
all 7873
imp 7874 89
* 1 7871
+ 7876 252
= 1306 7877
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
imp 7875 7882
imp 7883 89
= 7 7871
imp 7885 89
all 7886
imp 7887 89
+ 7876 5
= 1306 7889
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
imp 7888 7894
imp 7895 89
imp 7896 4924
imp 7884 7897
* 2357 1306
s 7899
= 169 7900
imp 7901 89
all 7902
imp 7903 89
* 1 7900
+ 7905 17
= 1447 7906
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
imp 7904 7911
imp 7912 89
= 7 7900
imp 7914 89
all 7915
imp 7916 89
+ 7905 5
= 1447 7918
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
imp 7917 7923
imp 7924 89
imp 7925 104
imp 7913 7926
all 7927
* 356 1447
s 7929
= 169 7930
imp 7931 89
all 7932
imp 7933 89
* 1 7930
+ 7935 17
= 1522 7936
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
imp 7934 7941
imp 7942 89
= 7 7930
imp 7944 89
all 7945
imp 7946 89
+ 7935 5
= 1522 7948
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
imp 7947 7953
imp 7954 89
imp 7955 104
imp 7943 7956
all 7957
all 7958
= 1618 519
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
imp 517 7964
imp 7965 89
= 1618 674
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
imp 673 7971
imp 7972 89
imp 7973 104
imp 7966 7974
all 7975
all 7976
all 7977
spec 687 780 1395
spec 7978 747 7979
spec 7959 252 7980
spec 7928 112 7981
spec 7898 1 7982
mp 7869 7983 1395
mp 7842 7984 1395
subst 7857 112 1 7985 1395
intro 7986
* 6 1396
s 7988
= 169 7989
imp 7990 89
all 7991
imp 7992 89
* 1 7989
+ 7994 17
= 1306 7995
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
imp 7993 8000
imp 8001 89
= 1 569
refl 252
law 8004
subst 8003 252 5 7827 8005
subst 8002 5 252 8006 1395
mp 7842 7987 8007
subst 7826 252 5 7827 8008
mp 7186 1395 8009
intro 8010
mp 7740 7811 8011
intro 8012
dne 8013
intro 8014
intro 8015
gen 8016
gen 8017
mp 7504 7738 8018
intro 8019
intro 8020
mp 7526 1395 1395
intro 8022
intro 8023
mp 7528 1395 8024
intro 8025
dne 8026
mp 7526 8021 8027
intro 8028
mp 7522 1395 1395
intro 8030
intro 8031
mp 7528 1395 8032
intro 8033
dne 8034
mp 7522 8029 8035
intro 8036
mp 7529 8037 1395
mp 7737 1395 8038
intro 8039
gen 8040
mp 7531 7730 8041
intro 8042
dne 8043
mp 7507 1395 8044
intro 8045
gen 8046
mp 7483 7500 8047
intro 8048
dne 8049
mp 7481 1395 8050
intro 8051
gen 8052
mp 7405 7470 8053
intro 8054
dne 8055
intro 8056
= 25 168
imp 8058 89
all 8059
imp 8060 89
imp 186 108
imp 8061 8062
spec 124 193 7672
spec 8063 17 8064
spec 102 1 1395
mp 102 8065 8066
mp 480 8067 1395
mp 337 8057 8068
intro 8069
intro 8070
gen 8071
mp 7424 7469 8072
mp 7408 7411 8073
intro 8074
intro 8075
intro 8076
gen 8077
gen 8078
gen 8079
gen 8080
mp 721 7399 8081
intro 8082
+ 527 5
= 8084 252
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 673 8089
imp 8090 89
+ 527 17
= 8092 252
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
imp 517 8097
imp 8098 89
= 722 7509
imp 8100 89
all 8101
imp 8102 89
* 7509 1
+ 8104 112
= 8105 569
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
imp 8103 8110
imp 8111 89
= 7 7509
imp 8113 89
all 8114
imp 8115 89
+ 8104 5
= 8117 569
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
imp 8116 8122
imp 8123 89
imp 8124 4770
imp 8112 8125
* 7540 1
+ 8127 17
= 8128 576
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
imp 7544 8133
imp 8134 89
= 7 7540
imp 8136 89
all 8137
imp 8138 89
+ 8127 5
= 8140 576
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
imp 8139 8145
imp 8146 89
imp 8147 104
imp 8135 8148
all 8149
= 644 747
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
imp 643 8155
imp 8156 89
= 362 747
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
imp 360 8162
imp 8163 89
imp 8164 104
imp 8157 8165
all 8166
all 8167
spec 663 127 1395
spec 8168 237 8169
spec 8150 5 8170
spec 8126 1 8171
+ 7514 5
= 569 8173
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
imp 8116 8178
imp 8179 89
imp 8180 8124
* 571 1
+ 8182 5
= 8183 576
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
imp 575 8188
imp 8189 89
imp 585 8190
all 8191
= 747 244
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
imp 242 8197
imp 8198 89
= 376 747
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
imp 242 8204
imp 8205 89
imp 8199 8206
all 8207
all 8208
spec 668 127 1395
spec 8209 112 8210
spec 8192 17 8211
spec 8181 5 8212
mp 526 8213 1395
mp 8099 8172 8214
spec 8181 1 8212
mp 681 8216 1395
mp 8091 8215 8217
intro 8218
intro 8219
gen 8220
gen 8221
gen 8222
gen 8223
gen 8224
mp 688 8083 8225
intro 8226
mp 242 1395 1395
intro 8228
intro 8229
mp 250 1395 8230
intro 8231
dne 8232
mp 242 1395 8233
mp 248 1395 1395
intro 8235
intro 8236
mp 250 1395 8237
intro 8238
dne 8239
spec 8094 1 1395
* 485 5
+ 8242 17
= 8243 1
= 1 252
refl 127
law 8246
subst 8245 127 244 1395 8247
= 8243 42
= 527 518
spec 66 238 1395
spec 8250 1 8251
refl 376
law 8253
subst 8249 375 243 8252 8254
subst 8244 244 127 8248 8255
mp 377 8241 8256
intro 8257
mp 8096 1395 8258
intro 8259
gen 8260
mp 247 8240 8261
intro 8262
dne 8263
mp 380 8234 8264
intro 8265
intro 8266
gen 8267
gen 8268
gen 8269
gen 8270
mp 669 8227 8271
intro 8272
imp 630 89
all 8274
+ 625 17
= 626 8276
+ 1 127
= 8278 4417
= 127 112
imp 8279 8280
= 4396 13
= 252 5
imp 8282 8283
all 8284
spec 46 112 1395
spec 8285 17 8286
spec 8281 625 8287
+ 5048 127
= 8289 1
= 569 1
* 620 1
+ 8292 112
+ 5048 112
= 8293 8294
imp 337 4770
imp 121 8296
spec 214 5 1395
spec 8297 1 8298
= 722 620
imp 8300 89
all 8301
imp 8302 89
= 619 846
imp 8304 89
all 8305
imp 8306 89
+ 1086 112
= 8308 569
+ 8292 127
= 8310 569
imp 8311 204
imp 8309 8312
imp 8307 8313
= 2201 2272
imp 8315 89
all 8316
imp 8317 89
+ 1209 127
= 8319 576
* 846 1
+ 8321 252
= 8322 576
imp 8323 204
imp 8320 8324
imp 8318 8325
all 8326
= 2957 2357
imp 8328 89
all 8329
imp 8330 89
+ 2318 252
= 8332 747
* 2272 1
+ 8334 17
= 8335 747
imp 8336 204
imp 8333 8337
imp 8331 8338
all 8339
all 8340
= 619 2440
imp 8342 89
all 8343
imp 8344 89
+ 2400 112
= 8346 780
* 2357 1
+ 8348 17
= 8349 780
imp 8350 204
imp 8347 8351
imp 8345 8352
all 8353
all 8354
all 8355
= 626 1396
= 629 1396
imp 8358 204
imp 8357 8359
imp 624 8360
all 8361
all 8362
all 8363
all 8364
spec 638 252 1395
spec 8365 127 8366
spec 8356 17 8367
spec 8341 112 8368
spec 8327 1 8369
spec 8314 5 8370
mp 8303 8371 1395
mp 630 8372 1395
mp 627 8373 1395
mp 108 8299 8374
= 2201 846
imp 8376 89
all 8377
imp 8378 89
= 8289 569
= 8293 569
imp 8381 337
imp 8380 8382
imp 8379 8383
= 2957 2272
imp 8385 89
all 8386
imp 8387 89
+ 1209 252
= 8389 576
+ 8321 127
= 8391 576
imp 8392 204
imp 8390 8393
imp 8388 8394
all 8395
= 6461 2357
imp 8397 89
all 8398
imp 8399 89
+ 2318 569
= 8401 747
imp 8402 8337
imp 8400 8403
all 8404
all 8405
spec 8356 112 8367
spec 8406 17 8407
spec 8396 5 8408
spec 8384 1 8409
mp 624 8410 1395
mp 627 8411 1395
mp 630 8412 1395
mp 204 8375 8413
subst 2049 5 1 8414 2124
subst 3399 1 5 8415 3401
refl 8276
law 8417
subst 8295 5 1 8416 8418
= 1 8308
refl 629
law 8421
subst 8420 629 252 1395 8422
subst 8291 629 8276 8419 8423
subst 8290 252 8276 8424 1395
mp 8277 8288 8425
mp 4923 1395 8426
intro 8427
gen 8428
mp 8275 1395 8429
intro 8430
dne 8431
mp 37 1395 8432
intro 8433
gen 8434
mp 647 1395 8435
intro 8436
dne 8437
intro 8438
mp 655 1395 1395
intro 8440
intro 8441
mp 657 1395 8442
intro 8443
dne 8444
mp 655 8439 8445
intro 8446
mp 360 1395 1395
intro 8448
intro 8449
mp 657 1395 8450
intro 8451
dne 8452
mp 360 8447 8453
intro 8454
mp 658 8455 1395
intro 8456
mp 648 1395 1395
intro 8458
intro 8459
mp 650 1395 8460
intro 8461
dne 8462
mp 648 8457 8463
intro 8464
mp 643 1395 1395
intro 8466
intro 8467
mp 650 1395 8468
intro 8469
dne 8470
mp 643 8465 8471
intro 8472
mp 651 8473 1395
intro 8474
intro 8475
gen 8476
gen 8477
gen 8478
gen 8479
mp 664 8273 8480
intro 8481
s 8289
+ 8483 1
= 8484 8289
imp 8485 89
all 8486
imp 8487 89
spec 181 626 1395
+ 8308 1
= 8490 8289
imp 8491 89
all 8492
imp 8493 89
= 8484 8308
imp 8495 89
all 8496
imp 8497 89
+ 5396 252
s 8499
+ 8500 1
* 846 17
+ 8502 127
= 8501 8503
imp 8504 89
all 8505
imp 8506 89
+ 8503 1
= 8508 5
imp 8509 89
all 8510
imp 8511 89
= 8501 5
imp 8513 89
all 8514
imp 8515 89
imp 8512 8516
imp 8507 8517
* 2272 127
+ 8519 569
s 8520
+ 8521 1
= 8522 17
imp 8523 89
all 8524
imp 8525 89
= 8522 5
imp 8527 89
all 8528
imp 8529 89
imp 108 8530
imp 8526 8531
all 8532
s 626
spec 125 8534 1395
spec 8533 629 8535
spec 8518 626 8536
+ 5048 620
+ 8538 1
= 8539 8308
imp 8540 89
all 8541
imp 8542 89
= 8484 8538
imp 8544 89
all 8545
imp 8546 89
+ 5396 846
= 8501 8548
imp 8549 89
all 8550
imp 8551 89
+ 8548 1
= 8553 5
imp 8554 89
all 8555
imp 8556 89
imp 8557 8516
imp 8552 8558
+ 625 618
spec 8533 8560 8535
spec 8559 629 8561
+ 5048 618
+ 8563 1
= 8564 8538
imp 8565 89
all 8566
imp 8567 89
= 8484 8563
imp 8569 89
all 8570
imp 8571 89
+ 5396 620
= 8501 8573
imp 8574 89
all 8575
imp 8576 89
+ 8573 1
= 8578 5
imp 8579 89
all 8580
imp 8581 89
imp 8582 8516
imp 8577 8583
+ 625 356
spec 8533 8585 8535
spec 8584 8560 8586
= 8534 8585
= 8483 1
imp 8589 8516
spec 110 8534 1395
spec 8590 8585 8591
= 1 8563
addS 625 112
law 8594
refl 8585
law 8596
subst 8593 8585 8534 8595 8597
mp 8588 8592 8598
mp 8572 8587 8599
+ 5048 1
= 8601 5048
imp 8602 89
all 8603
imp 8604 89
+ 5396 1
= 8606 5396
imp 8607 89
all 8608
imp 8609 89
+ 5396 5
= 8578 8611
imp 8612 89
all 8613
imp 8614 89
imp 2939 8615
imp 8610 8616
+ 8519 1
= 8618 8519
imp 8619 89
all 8620
imp 8621 89
+ 8519 17
+ 8623 1
+ 8519 5
= 8624 8625
imp 8626 89
all 8627
imp 8628 89
imp 108 8629
imp 8622 8630
all 8631
+ 6575 1
= 8633 112
imp 8634 89
all 8635
imp 8636 89
+ 6575 17
+ 8638 1
= 8639 135
imp 8640 89
all 8641
imp 8642 89
imp 108 8643
imp 8637 8644
all 8645
all 8646
spec 144 625 1395
spec 8647 625 8648
spec 8632 356 8649
spec 8617 618 8650
spec 92 625 1395
mp 8605 8651 8652
mp 624 8653 1395
mp 8568 8600 8654
mp 8547 8562 8655
+ 1086 1
= 8657 8308
imp 8658 89
all 8659
imp 8660 89
= 8539 1086
imp 8662 89
all 8663
imp 8664 89
= 8553 8502
imp 8666 89
all 8667
imp 8668 89
+ 8502 1
= 8670 5
imp 8671 89
all 8672
imp 8673 89
imp 8674 8557
imp 8669 8675
+ 8519 2272
+ 8677 1
= 8678 17
imp 8679 89
all 8680
imp 8681 89
= 8678 5
imp 8683 89
all 8684
imp 8685 89
imp 108 8686
imp 8682 8687
all 8688
spec 125 8560 1395
spec 8689 628 8690
spec 8676 629 8691
* 620 168
+ 8693 1
= 8694 1086
imp 8695 89
all 8696
imp 8697 89
= 8539 8693
imp 8699 89
all 8700
imp 8701 89
* 846 356
= 8553 8703
imp 8704 89
all 8705
imp 8706 89
+ 8703 1
= 8708 5
imp 8709 89
all 8710
imp 8711 89
imp 8712 8557
imp 8707 8713
* 618 6
spec 8689 8715 8690
spec 8714 628 8716
= 8560 8715
= 8538 1
imp 8719 8557
spec 110 8560 1395
spec 8720 8715 8721
= 1 8693
mulS 618 5
law 8724
refl 8715
law 8726
subst 8723 8715 8560 8725 8727
mp 8718 8722 8728
mp 8702 8717 8729
= 8708 1209
imp 8731 89
all 8732
imp 8733 89
imp 2774 8734
imp 5395 8735
= 6461 2272
imp 8737 89
all 8738
imp 8739 89
* 2272 17
+ 8741 1
= 8742 2318
imp 8743 89
all 8744
imp 8745 89
imp 108 8746
imp 8740 8747
all 8748
= 6474 112
imp 8750 89
all 8751
imp 8752 89
* 2357 17
+ 8754 1
= 8755 148
imp 8756 89
all 8757
imp 8758 89
imp 108 8759
imp 8753 8760
all 8761
all 8762
spec 157 618 1395
spec 8763 618 8764
spec 8749 6 8765
spec 8736 1 8766
mp 5391 8767 5429
mp 186 8768 1395
mp 8698 8730 8769
mp 8665 8692 8770
= 629 629
spec 8659 17 1395
mp 8772 8773 8422
intro 8774
mp 8661 8771 8775
mp 8543 8656 8776
mp 8498 8537 8777
= 629 626
= 8308 1
imp 8780 8512
spec 110 629 1395
spec 8781 626 8782
= 1 8289
refl 626
law 8785
subst 8784 626 252 1395 8786
subst 8780 252 626 8787 1395
mp 8779 8783 8788
mp 8494 8778 8789
mp 8488 8489 8790
intro 8791
mp 186 8792 5725
intro 8793
dne 8794
intro 8795
intro 8796
intro 8797
gen 8798
gen 8799
gen 8800
gen 8801
gen 8802
gen 8803
mp 639 8482 8804
intro 8805
imp 3399 89
spec 210 1 1395
spec 209 5 8808
imp 345 337
spec 206 5 1395
spec 8810 1 8811
mp 200 8812 1395
mp 204 8809 8813
imp 4770 121
spec 110 5 1395
spec 8815 1 8816
subst 3399 1 5 1395 3401
mp 104 8817 8818
mp 108 1395 8819
intro 8820
mp 8807 8814 8821
intro 8822
gen 8823
gen 8824
mp 617 8806 8825
intro 8826
+ 5 243
= 8828 127
spec 7667 243 1395
* 5 485
+ 17 8831
= 8832 1
= 25 42
spec 15 5 1395
spec 8834 243 8835
subst 8833 244 127 8248 8836
mp 8829 8830 8837
intro 8838
mp 7669 1395 8839
intro 8840
gen 8841
mp 247 8240 8842
intro 8843
dne 8844
intro 8845
gen 8846
gen 8847
gen 8848
gen 8849
mp 614 8827 8850
intro 8851
* 6 252
s 8853
* 8854 1
* 7509 17
s 8856
= 8855 8857
imp 8858 89
all 8859
imp 8860 89
imp 950 8861
all 8862
imp 8863 89
all 8864
imp 204 425
imp 302 8866
all 8867
* 6 569
s 8869
* 8870 1
* 6171 17
s 8872
= 8871 8873
imp 8874 89
all 8875
imp 8876 89
imp 480 8877
all 8878
imp 8879 89
all 8880
imp 8881 89
imp 8868 8882
imp 417 8883
spec 499 17 1395
spec 8884 5 8885
mp 550 8886 1395
mp 557 8887 1395
+ 7514 112
= 5 8889
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
imp 8103 8894
imp 8895 89
imp 756 7186
imp 740 8897
all 8898
all 8899
imp 8900 89
imp 8896 8901
imp 8902 89
imp 8903 89
all 8904
imp 8905 89
s 8242
* 484 252
+ 8908 17
* 8907 8909
+ 252 8910
= 8911 519
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
imp 517 8916
imp 8917 89
* 7540 112
s 8919
* 7539 576
+ 8921 127
* 8920 8922
+ 576 8923
= 8924 578
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
imp 575 8929
imp 8930 89
imp 585 8931
imp 568 8932
all 8933
all 8934
imp 8935 89
imp 8918 8936
imp 8937 89
s 375
* 237 127
+ 8940 5
* 8939 8941
+ 127 8942
spec 8904 8943 1395
= 25 484
imp 8945 89
all 8946
imp 8947 89
imp 121 2921
spec 175 5 1395
spec 8949 237 8950
= 128 484
imp 8952 89
all 8953
imp 8954 89
= 25 127
imp 8956 89
all 8957
imp 8958 89
= 113 252
imp 8960 89
all 8961
imp 8962 89
imp 1437 121
imp 8963 8964
imp 108 692
imp 1977 8966
all 8967
spec 125 5 1395
spec 8968 112 8969
spec 8965 237 8970
mp 8959 8971 1395
+ 6069 1
= 8973 484
imp 8974 89
all 8975
imp 8976 89
= 128 6069
imp 8978 89
all 8979
imp 8980 89
* 51 252
= 1285 8982
imp 8983 89
all 8984
imp 8985 89
+ 8982 1
= 8987 5
imp 8988 89
all 8989
imp 8990 89
imp 8991 1437
imp 8986 8992
spec 2723 5524 2724
spec 8993 237 8994
= 112 5524
imp 4924 1437
spec 110 112 1395
spec 8997 5524 8998
= 1 6069
spec 56 112 1395
refl 5524
law 9002
subst 9000 5524 112 9001 9003
mp 8996 8999 9004
mp 8981 8995 9005
= 128 127
imp 9007 89
all 9008
imp 9009 89
= 289 356
imp 9011 89
all 9012
imp 9013 89
= 289 618
imp 9015 89
all 9016
imp 9017 89
= 8987 625
imp 9019 89
all 9020
imp 9021 89
imp 1437 9022
imp 9018 9023
= 289 620
imp 9025 89
all 9026
imp 9027 89
+ 5134 1
= 9029 1086
imp 9030 89
all 9031
imp 9032 89
imp 108 9033
imp 9028 9034
all 9035
= 9029 148
imp 9037 89
all 9038
imp 9039 89
imp 108 9040
imp 550 9041
all 9042
all 9043
spec 157 51 1395
spec 9044 168 9045
spec 9036 112 9046
spec 9024 112 9047
spec 293 17 1395
mp 9014 9048 9049
spec 92 112 1395
mp 9010 9050 9051
mp 8977 9006 9052
mp 8955 8972 9053
mp 8948 8951 9054
mp 517 1395 9055
* 1 8941
+ 9057 127
* 9058 238
+ 9059 5
= 8943 9060
spec 8913 9058 1395
s 527
* 9063 8909
+ 252 9064
* 1 8909
+ 9066 252
* 9067 485
+ 9068 17
= 9065 9069
s 8104
* 7508 569
+ 9072 5
* 9071 9073
+ 569 9074
* 1 9073
+ 9076 569
* 9077 7509
+ 9078 5
= 9075 9079
all 9080
s 8127
* 7539 17
+ 9083 5
* 9082 9084
+ 17 9085
* 1 9084
+ 9087 17
* 9088 7540
+ 9089 5
= 9086 9090
all 9091
all 9092
spec 512 237 1395
spec 9093 127 9094
spec 9081 5 9095
spec 9070 1 9096
mp 9061 9062 9097
intro 9098
mp 8915 9056 9099
intro 9100
mp 8918 1395 9101
= 8182 8923
imp 9103 89
all 9104
imp 9105 89
* 6737 1
= 9107 5
imp 9108 89
all 9109
imp 9110 89
+ 747 5
= 9112 6774
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
imp 6773 9117
imp 9118 89
imp 9111 9119
imp 6781 9120
+ 9072 112
* 8857 9122
= 169 6783
imp 9124 89
all 9125
imp 9126 89
+ 6788 17
= 780 9128
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
imp 9127 9133
imp 9134 89
* 6783 1
= 9136 5
imp 9137 89
all 9138
imp 9139 89
+ 780 5
= 9141 9128
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
imp 9127 9146
imp 9147 89
imp 9140 9148
imp 9135 9149
all 9150
= 169 7291
imp 9152 89
all 9153
imp 9154 89
+ 7296 17
= 1396 9156
imp 9157 89
all 9158
imp 9159 89
imp 9160 89
imp 9155 9161
imp 9162 89
* 7291 1
= 9164 5
imp 9165 89
all 9166
imp 9167 89
+ 1396 5
= 9169 9156
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
imp 9155 9174
imp 9175 89
imp 9168 9176
imp 9163 9177
all 9178
all 9179
= 1306 519
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
imp 517 9185
imp 9186 89
+ 1306 5
= 9188 519
imp 9189 89
all 9190
imp 9191 89
imp 9192 89
imp 517 9193
imp 9194 89
imp 531 9195
imp 9187 9196
all 9197
all 9198
all 9199
spec 545 569 1395
spec 9200 252 9201
spec 9180 5 9202
spec 9151 1 9203
spec 9121 9123 9204
mp 585 9205 1395
= 8182 8920
imp 9207 89
all 9208
imp 9209 89
* 846 576
s 9211
* 9212 127
s 9213
= 9107 9214
imp 9215 89
all 9216
imp 9217 89
* 9214 5
= 9107 9219
imp 9220 89
all 9221
imp 9222 89
imp 9218 9223
= 9136 17
imp 9225 89
all 9226
imp 9227 89
= 9136 69
imp 9229 89
all 9230
imp 9231 89
imp 9228 9232
all 9233
spec 322 8854 1395
spec 9234 8857 9235
spec 9224 9122 9236
* 6 576
s 9238
* 9239 1
= 9240 9214
imp 9241 89
all 9242
imp 9243 89
imp 1340 9244
spec 9245 5 1395
mp 568 9246 1395
mp 9210 9237 9247
mp 9106 9206 9248
intro 9249
intro 9250
gen 9251
gen 9252
mp 8935 9102 9253
intro 9254
mp 8938 8944 9255
intro 9256
mp 8906 1395 9257
intro 9258
gen 9259
mp 8865 8888 9260
intro 9261
dne 9262
intro 9263
intro 9264
intro 9265
gen 9266
gen 9267
gen 9268
gen 9269
mp 609 8852 9270
intro 9271
mp 517 1395 1395
intro 9273
intro 9274
mp 525 1395 9275
intro 9276
dne 9277
mp 517 1395 9278
mp 523 1395 1395
intro 9280
intro 9281
mp 525 1395 9282
intro 9283
dne 9284
+ 569 17
= 9286 8889
imp 9287 89
all 9288
imp 9289 89
= 8104 17
imp 9291 89
all 9292
+ 576 112
+ 7545 127
= 9294 9295
imp 9296 89
all 9297
imp 9298 89
* 8 7509
+ 9300 112
= 9286 9301
spec 9297 8 1395
* 18 7540
+ 9304 127
= 4417 9305
* 5 7509
+ 9307 112
= 1 576
refl 569
law 9310
subst 9309 569 9308 1395 9311
* 17 7540
+ 9313 127
+ 9314 1
= 9315 9305
* 7540 5
= 1 9317
refl 8104
law 9319
subst 9318 8104 17 1395 9320
subst 3162 17 8104 9321 3172
+ 9314 9317
= 9323 1
* 127 252
* 1 9325
* 5 9325
+ 253 112
+ 9327 9328
+ 5 9329
+ 3509 9330
+ 9326 9331
+ 1 9332
= 1 9305
= 9305 1
+ 9327 253
+ 5 9336
+ 3509 9337
+ 9326 9338
+ 1 9339
+ 9340 112
* 252 569
* 5 9342
* 17 9342
+ 9344 4925
+ 17 9345
+ 992 9346
+ 9343 9347
+ 5 9348
+ 9349 127
= 9350 1
+ 9339 112
+ 1 9352
+ 9348 127
+ 5 9354
= 9355 8
= 9354 1
+ 9338 112
+ 9326 9358
+ 9347 127
+ 9343 9360
+ 9343 1
= 9361 9362
= 9360 1
+ 9337 112
+ 3509 9365
+ 9346 127
+ 992 9367
+ 992 1
= 9368 9369
= 9367 1
+ 9336 112
+ 5 9372
+ 9345 127
+ 17 9374
= 9375 25
+ 9345 1
+ 4925 1
+ 9344 9378
= 9377 9379
* 569 576
* 112 9381
+ 9382 5
+ 9383 1
+ 9382 8
= 9384 9385
all 9386
spec 23 9327 1395
spec 9387 253 9388
spec 9380 112 9389
refl 9373
law 9391
subst 9376 9372 9329 9390 9392
+ 9346 1
+ 17 9377
= 9394 9395
+ 112 8
= 159 9397
all 9398
spec 23 5 1395
spec 9399 9336 9400
spec 9396 112 9401
subst 9371 9373 9330 9393 9402
refl 9366
law 9404
subst 9370 9365 9330 9403 9405
+ 9347 1
+ 992 9394
= 9407 9408
* 17 576
+ 9410 5
+ 9411 1
+ 9410 8
= 9412 9413
all 9414
spec 23 3509 1395
spec 9415 9337 9416
spec 9409 112 9417
subst 9364 9366 9331 9406 9418
refl 9359
law 9420
subst 9363 9358 9331 9419 9421
+ 9348 1
+ 9343 9407
= 9423 9424
* 17 9381
+ 9426 5
+ 9427 1
+ 9426 8
= 9428 9429
all 9430
spec 23 9326 1395
spec 9431 9338 9432
spec 9425 112 9433
subst 9357 9359 9332 9422 9434
refl 9353
law 9436
subst 9356 9352 9332 9435 9437
+ 9349 1
+ 5 9423
= 9439 9440
spec 23 1 1395
spec 22 9339 9442
spec 9441 112 9443
subst 9351 9353 9333 9438 9444
= 9305 8278
= 9304 1
+ 9325 252
+ 51 9448
* 13 9449
+ 5 17
+ 9342 569
+ 51 9452
* 9451 9453
= 9454 1
+ 9326 3509
+ 1 9456
+ 9457 9337
+ 9343 992
+ 5 9459
+ 9460 9346
= 9461 1
+ 9456 9337
+ 1 9463
+ 9459 9346
+ 5 9465
= 9466 8
+ 9459 1
+ 9343 9369
= 9468 9469
spec 9431 3509 9432
spec 9470 9337 9471
refl 9464
law 9473
subst 9467 9463 9339 9472 9474
+ 9460 1
+ 5 9468
= 9476 9477
spec 22 9456 9442
spec 9478 9337 9479
subst 9462 9464 9340 9475 9480
* 1 9449
* 5 9449
+ 9482 9483
* 5 9453
* 17 9453
+ 9485 9486
= 9487 1
+ 9457 9483
+ 9460 9486
= 9490 9476
= 9486 1
* 5 51
* 5 9448
+ 9493 9494
* 17 51
* 17 9452
+ 9496 9497
= 9498 1
+ 5 9494
+ 17 9497
= 9501 25
+ 9342 1
* 17 9503
+ 9344 70
= 9504 9505
* 112 8
+ 148 311
= 9507 9508
all 9509
spec 74 5 1395
spec 9510 9325 9511
spec 9506 252 9512
refl 9500
law 9514
subst 9502 9494 9336 9513 9515
+ 1 9497
= 9498 9517
refl 9495
law 9519
subst 9518 9493 5 4122 9520
subst 9499 9500 9337 9516 9521
* 17 289
+ 9496 70
= 9523 9524
spec 9510 51 9511
spec 9525 9448 9526
subst 9492 9495 9337 9522 9527
refl 9489
law 9529
subst 9491 9483 9337 9528 9530
+ 1 9486
= 9487 9532
= 9485 1
* 1 9448
+ 52 9535
* 5 9452
+ 9493 9537
= 9538 1
+ 1 9535
+ 5 9537
= 9541 8
* 5 9503
+ 9343 59
= 9543 9544
spec 74 1 1395
spec 73 9325 9546
spec 9545 252 9547
refl 9540
law 9549
subst 9542 9535 9456 9548 9550
+ 1 9537
= 9538 9552
spec 53 1 1395
refl 9536
law 9555
subst 9553 52 1 9554 9556
subst 9539 9540 9457 9551 9557
* 5 289
+ 9493 59
= 9559 9560
spec 73 51 9546
spec 9561 9448 9562
subst 9534 9536 9457 9558 9563
refl 9484
law 9565
subst 9533 9482 9457 9564 9566
subst 9488 9489 9458 9531 9567
* 9451 1
+ 59 70
= 9569 9570
spec 80 1 1395
spec 79 5 9572
spec 9571 9449 9573
subst 9455 9484 9458 9568 9574
subst 9455 9458 9340 9481 9575
* 13 7509
* 9451 7540
= 9578 9569
= 7540 1
+ 9448 51
+ 9452 51
= 9582 1
+ 51 252
+ 9325 9584
+ 9342 289
+ 51 9503
= 9586 9587
+ 9381 8
+ 9381 1
+ 5 9590
= 9589 9591
all 9592
spec 34 9325 1395
spec 9593 51 9594
spec 9588 252 9595
+ 9325 4460
+ 569 51
+ 9342 9598
= 9599 9503
+ 1 569
= 1341 9601
spec 15 252 1395
spec 9602 51 9603
refl 9597
law 9605
subst 9600 4460 9584 9604 9606
+ 9452 1
+ 9342 1341
= 9608 9609
+ 9381 5
+ 9611 1
= 9612 9589
all 9613
spec 23 9325 1395
spec 9614 252 9615
spec 9610 51 9616
subst 9583 9597 9585 9607 9617
subst 9583 9585 9449 9596 9618
s 9448
= 1 9582
+ 9448 0
s 9622
+ 9452 0
s 9624
= 9625 193
add0 9448
law 9627
refl 9623
law 9629
subst 9626 9622 9448 9628 9630
addS 9448 0
law 9632
subst 9583 9623 9620 9631 9633
refl 9581
law 9635
subst 9621 9581 9620 9634 9636
= 7540 193
= 7539 1
* 4446 252
* 9584 569
= 9641 1
+ 252 9325
spec 9602 9325 9603
+ 8982 9325
* 51 569
+ 9646 9342
+ 1 9342
= 9647 9648
spec 56 252 1395
refl 9645
law 9651
subst 9649 8982 252 9650 9652
* 9584 1
+ 55 3569
= 9654 9655
+ 51 5
* 9657 1
+ 55 59
= 9658 9659
all 9660
spec 80 51 1395
spec 9661 127 9662
spec 9656 252 9663
subst 9642 9645 9643 9653 9664
subst 9642 9643 9448 9644 9665
= 7539 2193
= 620 1
= 1 4460
= 4460 1
+ 127 0
s 9671
= 4033 193
add0 127
law 9674
refl 9672
law 9676
subst 9673 9671 127 9675 9677
addS 127 0
law 9679
subst 9670 9672 618 9678 9680
refl 4458
law 9682
subst 9669 4458 618 9681 9683
subst 9668 4458 4446 4463 9684
refl 7508
law 9686
subst 9667 618 4446 9685 9687
subst 9639 9640 9448 9666 9688
refl 7509
law 9690
subst 9638 7508 9448 9689 9691
subst 9580 9620 9581 9637 9692
subst 9580 9581 9449 9619 9693
refl 9577
law 9695
subst 9579 7509 9449 9694 9696
= 9304 7545
spec 8834 1 8835
refl 9300
law 9700
subst 9698 8 13 9699 9701
subst 9447 9577 9450 9697 9702
subst 9447 9450 9340 9576 9703
refl 9301
law 9705
subst 9446 9300 9340 9704 9706
subst 9335 9341 9333 9445 9707
subst 9334 9301 9333 9708 9706
+ 9330 9457
+ 4925 127
+ 9344 9711
+ 17 9712
+ 9713 9460
= 9714 1
+ 3509 9329
+ 9326 9716
+ 1 9717
+ 5 9718
+ 992 9712
+ 9343 9720
+ 5 9721
+ 17 9722
= 9723 1
+ 5 9717
+ 1 9725
+ 17 9721
+ 5 9727
= 9728 8
= 9727 1
+ 5 9716
+ 9326 9731
+ 17 9720
+ 9343 9733
= 9734 9362
+ 17 9369
+ 992 25
= 9736 9737
+ 5 113
= 9397 9739
all 9740
spec 34 5 1395
spec 9741 3509 9742
spec 9738 9329 9743
refl 9732
law 9745
subst 9735 9731 9331 9744 9746
+ 17 9362
+ 9343 25
= 9748 9749
spec 9741 9326 9742
spec 9750 9716 9751
subst 9730 9732 9332 9747 9752
refl 9726
law 9754
subst 9729 9725 9332 9753 9755
spec 9741 1 9742
spec 32 9717 9757
subst 9724 9726 9333 9756 9758
+ 9329 9457
+ 5 9760
+ 9712 9460
+ 17 9762
= 9763 25
= 9762 1
+ 3509 9328
+ 9326 9766
+ 1 9767
+ 9327 9768
+ 992 9711
+ 9343 9770
+ 5 9771
+ 9344 9772
= 9773 1
+ 9327 9767
+ 1 9775
+ 9344 9771
+ 5 9777
= 9778 8
= 9777 1
+ 9327 9766
+ 9326 9781
+ 9344 9770
+ 9343 9783
= 9784 9362
+ 9344 9369
+ 9344 1
+ 992 9787
= 9786 9788
+ 9382 1
+ 5 9790
= 9385 9791
all 9792
spec 34 9327 1395
spec 9793 3509 9794
spec 9789 9328 9795
refl 9782
law 9797
subst 9785 9781 9716 9796 9798
+ 9344 9362
+ 9343 9787
= 9800 9801
spec 9793 9326 9794
spec 9802 9766 9803
subst 9780 9782 9717 9799 9804
refl 9776
law 9806
subst 9779 9775 9717 9805 9807
+ 9344 8
+ 5 9787
= 9809 9810
spec 9793 1 9794
spec 9811 9767 9812
subst 9774 9776 9718 9808 9813
+ 9328 9457
+ 9327 9815
+ 9711 9460
+ 9344 9817
= 9818 9787
= 9817 1
+ 3509 112
+ 9326 9821
+ 1 9822
+ 253 9823
+ 992 127
+ 9343 9825
+ 5 9826
+ 4925 9827
= 9828 1
+ 253 9822
+ 1 9830
+ 4925 9826
+ 5 9832
= 9833 8
= 9832 1
+ 253 9821
+ 9326 9836
+ 4925 9825
+ 9343 9838
= 9839 9362
+ 4925 9369
+ 992 9378
= 9841 9842
+ 5781 8
+ 5781 1
+ 5 9845
= 9844 9846
all 9847
spec 34 253 1395
spec 9848 3509 9849
spec 9843 112 9850
refl 9837
law 9852
subst 9840 9836 9766 9851 9853
+ 4925 9362
+ 9343 9378
= 9855 9856
spec 9848 9326 9849
spec 9857 9821 9858
subst 9835 9837 9767 9854 9859
refl 9831
law 9861
subst 9834 9830 9767 9860 9862
+ 4925 8
+ 5 9378
= 9864 9865
spec 9848 1 9849
spec 9866 9822 9867
subst 9829 9831 9768 9863 9868
+ 112 9457
+ 253 9870
+ 127 9460
+ 4925 9872
= 9873 9378
= 9872 1
+ 112 9456
+ 1 9876
+ 127 9459
+ 5 9878
= 9879 8
= 9878 1
+ 112 3509
+ 9326 9882
+ 127 992
+ 9343 9884
= 9885 9362
= 128 8278
spec 15 112 1395
spec 9887 3509 9888
refl 9883
law 9890
subst 9886 9882 9821 9889 9891
+ 127 9362
+ 9343 128
= 9893 9894
+ 252 8
+ 5 1285
= 9896 9897
all 9898
spec 34 112 1395
spec 9899 9326 9900
spec 9895 3509 9901
subst 9881 9883 9822 9892 9902
refl 9877
law 9904
subst 9880 9876 9822 9903 9905
spec 9899 1 9900
spec 4453 9456 9907
subst 9875 9877 9823 9906 9908
refl 9871
law 9910
subst 9874 9870 9823 9909 9911
+ 9711 1
+ 4925 128
= 9913 9914
+ 5781 5
+ 9916 1
= 9917 9844
all 9918
spec 23 253 1395
spec 9919 112 9920
spec 9915 9457 9921
subst 9820 9871 9824 9912 9922
subst 9820 9824 9768 9869 9923
refl 9816
law 9925
subst 9819 9815 9768 9924 9926
+ 9712 1
+ 9344 9913
= 9928 9929
spec 9387 9328 9388
spec 9930 9457 9931
subst 9765 9816 9769 9927 9932
subst 9765 9769 9718 9814 9933
refl 9761
law 9935
subst 9764 9760 9718 9934 9936
+ 9713 1
+ 17 9928
= 9938 9939
spec 9399 9329 9400
spec 9940 9457 9941
subst 9715 9761 9719 9937 9942
subst 9715 9719 9333 9759 9943
+ 9330 8104
+ 9713 9317
= 9946 9938
= 9317 1
* 9449 1
* 9453 5
= 9950 1
* 9448 1
+ 55 9952
* 9452 5
+ 218 9954
= 9955 1
+ 1 9952
+ 5 9954
= 9958 8
= 9954 1
* 9325 1
+ 9961 3569
* 9342 5
* 569 5
+ 9963 9964
= 9965 1
+ 9326 3569
+ 9343 9964
= 9968 9362
* 569 1
= 9970 2193
spec 66 252 1395
spec 9971 1 9972
refl 9967
law 9974
subst 9969 3569 3509 9973 9975
+ 1 9964
= 9965 9977
= 9963 1
* 127 3509
* 252 992
= 9981 1
* 3486 252
* 253 1
* 5 3569
= 9984 9985
spec 85 127 4319
spec 9986 252 9987
* 3564 252
* 4333 569
= 9990 2193
= 3569 3509
spec 66 127 1395
spec 9992 1 9993
refl 9989
law 9995
subst 9991 3564 3486 9994 9996
= 1 9990
* 9964 1
* 569 59
= 9999 10000
all 10001
spec 86 127 1395
spec 10002 1 10003
spec 4336 252 10004
subst 9998 9989 9980 10005 9996
subst 9982 9989 9983 9997 10006
subst 9982 9983 9326 9988 10007
* 127 3569
* 252 9964
= 10010 3569
refl 10009
law 10012
subst 10011 3569 3509 9973 10013
* 9342 1
* 252 9970
= 10015 10016
spec 10002 252 10003
spec 10017 1 10018
subst 9979 10009 9980 10014 10019
subst 9979 9980 9326 10008 10020
refl 9962
law 10022
subst 9978 9961 9326 10021 10023
subst 9966 9967 9456 9976 10024
* 9452 1
+ 10015 9970
= 10026 10027
* 9611 1
* 9381 1
+ 10030 59
= 10029 10031
all 10032
spec 80 9325 1395
spec 10033 252 10034
spec 10028 1 10035
subst 9960 9962 9456 10025 10036
refl 9957
law 10038
subst 9959 9952 9456 10037 10039
+ 1 9954
= 9955 10041
spec 56 1 1395
refl 9953
law 10044
subst 10042 55 1 10043 10045
subst 9956 9957 9457 10040 10046
* 9453 1
+ 55 10026
= 10048 10049
spec 9661 9448 9662
spec 10050 1 10051
subst 9951 9953 9457 10047 10052
= 9317 64
subst 10054 7509 9449 9694 9320
subst 9948 9949 9457 10053 10055
refl 9945
law 10057
subst 9947 8104 9457 10056 10058
+ 1 9317
= 9323 10060
= 9314 1
= 9314 8278
= 9313 1
= 9313 70
refl 9307
law 10066
subst 10065 7509 9449 9694 10067
subst 10064 9483 9337 9528 10068
refl 9308
law 10070
subst 10063 9307 9337 10069 10071
subst 10062 9365 9330 9403 10072
+ 9308 8104
refl 10074
law 10075
subst 10061 9308 9330 10073 10076
subst 9324 9945 9710 10059 10077
subst 9324 9710 9333 9944 10078
subst 9324 9333 9301 9709 10079
subst 9316 8104 17 9322 10080
subst 9306 9308 569 9312 10081
mp 9302 9303 10082
intro 10083
mp 9299 1395 10084
intro 10085
gen 10086
mp 9293 1395 10087
intro 10088
dne 10089
mp 9290 1395 10090
intro 10091
gen 10092
mp 522 9285 10093
intro 10094
dne 10095
mp 536 9279 10096
intro 10097
intro 10098
intro 10099
gen 10100
gen 10101
gen 10102
gen 10103
gen 10104
mp 546 9272 10105
intro 10106
+ 4029 17
* 723 10108
+ 112 10109
= 10110 1
* 5 112
* 1 10112
* 17 112
* 1 10114
* 112 112
* 17 10116
* 1 10117
+ 17 10114
+ 5 10119
+ 10118 10120
+ 10115 10121
+ 10113 10122
+ 64 10123
* 5 10108
+ 10125 112
* 10126 618
+ 10127 17
= 1 10128
= 10128 1
+ 10118 10119
+ 10115 10131
+ 10113 10132
+ 64 10133
+ 10134 5
* 5 17
* 5 5920
* 112 127
* 5 10138
* 127 127
* 112 10140
* 5 10141
+ 112 10138
+ 10142 10143
+ 10139 10144
+ 10137 10145
+ 10136 10146
+ 10147 17
= 10148 1
+ 10133 5
+ 64 10150
+ 10146 17
+ 10136 10152
+ 10136 1
= 10153 10154
= 10152 1
+ 10132 5
+ 10113 10157
+ 10145 17
+ 10137 10159
+ 10137 1
= 10160 10161
= 10159 1
+ 10131 5
+ 10115 10164
+ 10144 17
+ 10139 10166
+ 10139 1
= 10167 10168
= 10166 1
+ 10119 5
+ 10118 10171
+ 10143 17
+ 10142 10173
+ 10142 1
= 10174 10175
= 10173 1
+ 5 10114
+ 17 10178
+ 112 25
+ 17 113
= 10180 10181
spec 4454 5 4455
spec 10182 10114 10183
+ 10114 5
+ 17 10185
+ 10138 17
+ 112 10187
= 10188 113
+ 10138 1
+ 1 10138
= 10190 10191
spec 15 10114 1395
spec 10192 5 10193
refl 10186
law 10195
subst 10189 10185 10178 10194 10196
+ 10143 1
+ 112 10190
= 10198 10199
spec 4473 10114 4474
spec 10200 5 10201
subst 10177 10186 10179 10197 10202
subst 10177 10179 10120 10184 10203
refl 10172
law 10205
subst 10176 10171 10120 10204 10206
+ 10144 1
+ 10142 10198
= 10208 10209
* 252 252
* 127 10211
* 17 10212
+ 10213 5
+ 10214 1
+ 10213 8
= 10215 10216
all 10217
spec 23 10118 1395
spec 10218 10119 10219
spec 10210 5 10220
subst 10170 10172 10121 10207 10221
refl 10165
law 10223
subst 10169 10164 10121 10222 10224
+ 10145 1
+ 10139 10208
= 10226 10227
* 17 9325
+ 10229 5
+ 10230 1
+ 10229 8
= 10231 10232
all 10233
spec 23 10115 1395
spec 10234 10131 10235
spec 10228 5 10236
subst 10163 10165 10122 10225 10237
refl 10158
law 10239
subst 10162 10157 10122 10238 10240
+ 10146 1
+ 10137 10226
= 10242 10243
* 17 854
+ 10245 5
+ 10246 1
+ 10245 8
= 10247 10248
all 10249
spec 23 10113 1395
spec 10250 10132 10251
spec 10244 5 10252
subst 10156 10158 10123 10241 10253
refl 10151
law 10255
subst 10155 10150 10123 10254 10256
+ 10147 1
+ 10136 10242
= 10258 10259
+ 10185 1
+ 10114 8
= 10261 10262
all 10263
spec 23 64 1395
spec 10264 10133 10265
spec 10260 5 10266
subst 10149 10151 10124 10257 10267
= 10128 42
= 10127 1
+ 10115 17
+ 64 10271
* 10272 4390
+ 10139 112
+ 10136 10274
* 10275 4446
= 10276 1
+ 64 10113
+ 10278 10132
+ 10136 10137
+ 10280 1
+ 10136 10161
= 10281 10282
spec 10264 10113 10265
spec 10283 10132 10284
* 64 4390
* 10271 4390
+ 10286 10287
* 10136 4446
* 10274 4446
+ 10289 10290
= 10291 1
+ 10278 10287
+ 10280 10290
= 10294 10281
= 10290 1
+ 10115 10118
+ 10297 10119
+ 10139 10142
+ 10299 1
+ 10139 10175
= 10300 10301
spec 10234 10118 10235
spec 10302 10119 10303
* 10115 4390
* 17 4390
+ 10305 10306
* 10139 4446
* 112 4446
+ 10308 10309
= 10310 1
+ 10297 10306
+ 10299 10309
= 10313 10300
= 10309 1
+ 9496 10114
* 112 51
+ 10317 10138
= 10318 10191
spec 53 17 1395
refl 10316
law 10321
subst 10319 9496 17 10320 10322
* 112 289
+ 10317 311
= 10324 10325
* 127 8
+ 3653 3564
= 10327 10328
all 10329
spec 74 17 1395
spec 10330 51 10331
spec 10326 112 10332
subst 10315 10316 10119 10323 10333
refl 10312
law 10335
subst 10314 10306 10119 10334 10336
+ 1 10309
= 10310 10338
= 10308 1
* 10115 51
* 10115 112
+ 10341 10342
* 10139 51
* 10139 127
+ 10344 10345
= 10346 1
+ 10115 10342
+ 10139 10345
= 10349 10168
= 10345 1
* 10114 112
* 1 10352
* 10138 127
* 5 10354
= 10355 59
* 10138 1
* 112 3564
= 10357 10358
all 4332
spec 86 17 1395
spec 10360 112 10361
spec 10359 112 10362
refl 10353
law 10364
subst 10356 10352 10117 10363 10365
* 10139 1
* 5 10357
= 10367 10368
spec 85 10114 4319
spec 10369 112 10370
subst 10351 10353 10118 10366 10371
refl 10348
law 10373
subst 10350 10342 10118 10372 10374
+ 1 10345
= 10346 10376
spec 53 10115 1395
refl 10343
law 10379
subst 10377 10341 10115 10378 10380
subst 10347 10348 10297 10375 10381
* 10139 289
+ 10344 10367
= 10383 10384
* 10229 8
* 10229 5
* 10229 1
+ 10387 10388
= 10386 10389
all 10390
spec 74 10115 1395
spec 10391 51 10392
spec 10385 112 10393
subst 10340 10343 10297 10382 10394
refl 10307
law 10396
subst 10339 10305 10297 10395 10397
subst 10311 10312 10298 10337 10398
* 10274 1
+ 10367 311
= 10400 10401
* 10230 1
+ 10388 59
= 10403 10404
all 10405
spec 80 10115 1395
spec 10406 17 10407
spec 10402 4390 10408
subst 10296 10307 10298 10399 10409
subst 10296 10298 10132 10304 10410
refl 10293
law 10412
subst 10295 10287 10132 10411 10413
+ 1 10290
= 10291 10415
= 10289 1
* 64 51
* 64 112
+ 10418 10419
* 10136 51
* 10136 127
+ 10421 10422
= 10423 1
+ 64 10419
+ 10136 10422
= 10426 10154
* 10136 1
* 5 70
= 10428 10429
spec 85 5 4319
spec 10430 112 10431
refl 10425
law 10433
subst 10427 10419 10113 10432 10434
+ 1 10422
= 10423 10436
spec 53 64 1395
refl 10420
law 10439
subst 10437 10418 64 10438 10440
subst 10424 10425 10278 10435 10441
* 10136 289
+ 10421 10428
= 10443 10444
* 10114 8
* 10114 5
* 10114 1
+ 10447 10448
= 10446 10449
all 10450
spec 74 64 1395
spec 10451 51 10452
spec 10445 112 10453
subst 10417 10420 10278 10442 10454
refl 10288
law 10456
subst 10416 10286 10278 10455 10457
subst 10292 10293 10279 10414 10458
* 10275 1
+ 10428 10400
= 10460 10461
* 10185 1
+ 10448 59
= 10463 10464
all 10465
spec 80 64 1395
spec 10466 10271 10467
spec 10462 4390 10468
subst 10277 10288 10279 10459 10469
subst 10277 10279 10134 10285 10470
* 10272 356
* 10275 618
= 10473 10460
= 618 1
spec 9887 51 9888
= 1 4458
= 4458 1
= 9672 193
add0 112
law 10480
refl 4425
law 10482
subst 10479 4155 112 10481 10483
addS 112 0
law 10485
subst 10478 4425 356 10484 10486
refl 4421
law 10488
subst 10477 4421 356 10487 10489
subst 10475 4421 4390 10476 10490
refl 10472
law 10492
subst 10474 356 4390 10491 10493
* 1 618
= 10127 10495
= 10126 1
+ 64 10115
+ 10498 17
+ 10136 10139
+ 10500 1
+ 10136 10168
= 10501 10502
spec 10264 10115 10265
spec 10503 17 10504
= 10126 4417
= 10125 1
* 1 10178
* 5 25
+ 10136 59
= 10509 10510
spec 73 5 9546
spec 10511 10114 10512
= 10125 59
= 10108 1
= 10108 42
spec 4323 17 4324
refl 502
law 10518
subst 10516 406 10114 10517 10519
subst 10515 10185 10178 10194 10520
refl 505
law 10522
subst 10514 502 10178 10521 10523
subst 10507 10508 10498 10513 10524
refl 506
law 10526
subst 10506 505 10498 10525 10527
subst 10497 10499 10272 10505 10528
refl 507
law 10530
subst 10496 506 10272 10529 10531
subst 10270 10472 10273 10494 10532
subst 10270 10273 10134 10471 10533
refl 508
law 10535
subst 10269 507 10134 10534 10536
subst 10130 10135 10124 10268 10537
subst 10129 508 10124 10538 10536
+ 10118 10178
+ 10115 10540
+ 10113 10541
+ 64 10542
+ 17 10543
+ 17 10138
+ 10142 10545
+ 10139 10546
+ 10137 10547
+ 10136 10548
+ 112 10549
= 10550 1
+ 17 10542
+ 64 10552
+ 112 10548
+ 10136 10554
= 10555 10154
= 10554 1
+ 17 10541
+ 10113 10558
+ 112 10547
+ 10137 10560
= 10561 10161
= 10560 1
+ 17 10540
+ 10115 10564
+ 112 10546
+ 10139 10566
= 10567 10168
= 10566 1
+ 10118 10179
+ 112 10545
+ 10142 10571
= 10572 10175
refl 10570
law 10574
subst 10573 10179 10120 10184 10575
+ 112 10175
+ 10142 113
= 10577 10578
spec 4454 10118 4455
spec 10579 10178 10580
subst 10569 10570 10121 10576 10581
refl 10565
law 10583
subst 10568 10564 10121 10582 10584
+ 112 10168
+ 10139 113
= 10586 10587
spec 4454 10115 4455
spec 10588 10540 10589
subst 10563 10565 10122 10585 10590
refl 10559
law 10592
subst 10562 10558 10122 10591 10593
+ 112 10161
+ 10137 113
= 10595 10596
spec 4454 10113 4455
spec 10597 10541 10598
subst 10557 10559 10123 10594 10599
refl 10553
law 10601
subst 10556 10552 10123 10600 10602
+ 112 10154
+ 10136 113
= 10604 10605
spec 4454 64 4455
spec 10606 10542 10607
subst 10551 10553 10124 10603 10608
= 10110 113
= 10109 1
+ 1 1113
+ 51 10612
* 10613 10178
+ 5 4315
+ 51 10615
* 10616 10545
= 10617 1
+ 10113 10297
+ 64 10619
+ 10178 10620
+ 10137 10299
+ 10136 10622
+ 10545 10623
= 10624 1
+ 10118 10114
+ 10115 10626
+ 10113 10627
+ 64 10628
+ 5 10629
+ 10142 10138
+ 10139 10631
+ 10137 10632
+ 10136 10633
+ 17 10634
= 10635 1
+ 5 10628
+ 64 10637
+ 17 10633
+ 10136 10639
= 10640 10154
= 10639 1
+ 5 10627
+ 10113 10643
+ 17 10632
+ 10137 10645
= 10646 10161
= 10645 1
+ 5 10626
+ 10115 10649
+ 17 10631
+ 10139 10651
= 10652 10168
+ 17 10175
+ 10142 25
= 10654 10655
spec 9741 10118 9742
spec 10656 10114 10657
refl 10650
law 10659
subst 10653 10649 10540 10658 10660
+ 17 10168
+ 10139 25
= 10662 10663
spec 9741 10115 9742
spec 10664 10626 10665
subst 10648 10650 10541 10661 10666
refl 10644
law 10668
subst 10647 10643 10541 10667 10669
+ 17 10161
+ 10137 25
= 10671 10672
spec 9741 10113 9742
spec 10673 10627 10674
subst 10642 10644 10542 10670 10675
refl 10638
law 10677
subst 10641 10637 10542 10676 10678
+ 17 10154
+ 10136 25
= 10680 10681
spec 9741 64 9742
spec 10682 10628 10683
subst 10636 10638 10543 10679 10684
+ 10114 10620
+ 5 10686
+ 10138 10623
+ 17 10688
= 10689 25
= 10688 1
+ 10114 10619
+ 64 10692
+ 10138 10622
+ 10136 10694
= 10695 10154
= 10694 1
+ 10114 10297
+ 10113 10698
+ 10138 10299
+ 10137 10700
= 10701 10161
= 10700 1
+ 10114 10118
+ 10115 10704
+ 10138 10142
+ 10139 10706
= 10707 10168
spec 10192 10118 10193
refl 10705
law 10710
subst 10708 10704 10626 10709 10711
+ 10138 10168
+ 10139 10190
= 10713 10714
+ 9325 8
+ 9325 1
+ 5 10717
= 10716 10718
all 10719
spec 34 10114 1395
spec 10720 10115 10721
spec 10715 10118 10722
subst 10703 10705 10627 10712 10723
refl 10699
law 10725
subst 10702 10698 10627 10724 10726
+ 10138 10161
+ 10137 10190
= 10728 10729
spec 10720 10113 10721
spec 10730 10297 10731
subst 10697 10699 10628 10727 10732
refl 10693
law 10734
subst 10696 10692 10628 10733 10735
+ 10138 10154
+ 10136 10190
= 10737 10738
spec 10720 64 10721
spec 10739 10619 10740
subst 10691 10693 10629 10736 10741
refl 10687
law 10743
subst 10690 10686 10629 10742 10744
+ 10545 1
+ 17 10190
= 10746 10747
spec 9399 10114 9400
spec 10748 10620 10749
subst 10625 10687 10630 10745 10750
subst 10625 10630 10543 10685 10751
* 51 10178
* 10612 10178
+ 10753 10754
* 51 10545
* 10615 10545
+ 10756 10757
= 10758 1
+ 10178 10754
+ 10545 10757
= 10761 10746
= 10757 1
+ 10113 10118
+ 10498 10764
+ 10137 10142
+ 10500 10766
= 10767 1
+ 10115 10764
+ 64 10769
+ 10139 10766
+ 10136 10771
= 10772 10154
+ 10139 10161
+ 10137 10168
= 10774 10775
+ 10229 1
+ 5 10777
= 10232 10778
all 10779
spec 34 10115 1395
spec 10780 10113 10781
spec 10776 10118 10782
refl 10770
law 10784
subst 10773 10769 10619 10783 10785
spec 10503 10764 10504
subst 10768 10770 10620 10786 10787
* 1113 10178
+ 10508 10789
* 5 10545
* 4315 10545
+ 10791 10792
= 10793 1
+ 10498 10789
+ 10500 10792
= 10796 10501
= 10792 1
* 1113 5
* 1113 10114
+ 10799 10800
* 4315 17
* 4315 10138
+ 10802 10803
= 10804 1
+ 10113 10800
+ 10137 10803
= 10807 10161
= 10803 1
* 112 10114
* 1 10810
* 127 10138
* 5 10812
= 10813 59
= 10812 1
* 406 112
* 4029 127
= 10817 3486
refl 10816
law 10819
subst 10818 406 10114 10517 10820
= 1 10817
* 4029 1
* 127 311
= 10823 10824
spec 4337 17 4338
spec 10825 112 10826
subst 10822 10816 10810 10827 10820
subst 10815 10816 10352 10821 10828
subst 10815 10352 10117 10363 10829
refl 10811
law 10831
subst 10814 10810 10117 10830 10832
spec 4318 10114 4320
subst 10809 10811 10118 10833 10834
refl 10806
law 10836
subst 10808 10800 10118 10835 10837
+ 1 10803
= 10804 10839
= 10802 1
* 1 148
* 5 146
= 10843 59
spec 4323 5 4324
refl 10842
law 10846
subst 10844 148 10112 10845 10847
spec 4318 5 4320
subst 10841 10842 10113 10848 10849
refl 10801
law 10851
subst 10840 10799 10113 10850 10852
subst 10805 10806 10764 10838 10853
* 4315 25
+ 10802 4316
= 10855 10856
* 17 252
* 10858 8
* 10858 5
* 10858 1
+ 10860 10861
= 10859 10862
all 10863
spec 74 1113 1395
spec 10864 5 10865
spec 10857 10114 10866
subst 10798 10801 10764 10854 10867
refl 10795
law 10869
subst 10797 10789 10764 10868 10870
+ 1 10792
= 10793 10872
refl 10790
law 10874
subst 10873 10508 10498 10513 10875
subst 10794 10795 10765 10871 10876
* 10615 1
+ 59 4316
= 10878 10879
spec 79 1113 9572
spec 10880 10178 10881
subst 10763 10790 10765 10877 10882
subst 10763 10765 10620 10788 10883
refl 10760
law 10885
subst 10762 10754 10620 10884 10886
+ 1 10757
= 10758 10888
= 10756 1
* 51 10114
+ 218 10891
* 51 10138
+ 5134 10893
= 10894 1
+ 5 10891
+ 17 10893
= 10897 25
spec 56 10114 1395
refl 10896
law 10900
subst 10898 10891 10114 10899 10901
+ 1 10893
= 10894 10903
spec 56 5 1395
refl 10892
law 10906
subst 10904 218 5 10905 10907
subst 10895 10896 10178 10902 10908
* 51 25
+ 5134 55
= 10910 10911
* 51 8
+ 218 55
= 10913 10914
all 10915
spec 74 51 1395
spec 10916 5 10917
spec 10912 10114 10918
subst 10890 10892 10178 10909 10919
refl 10755
law 10921
subst 10889 10753 10178 10920 10922
subst 10759 10760 10621 10887 10923
* 10616 1
+ 55 10878
= 10925 10926
spec 9661 10612 9662
spec 10927 10178 10928
subst 10618 10755 10621 10924 10929
subst 10618 10621 10543 10752 10930
* 10613 502
* 10616 10108
= 10933 10925
refl 10932
law 10935
subst 10934 502 10178 10521 10936
* 1 10108
= 10109 10938
= 723 1
+ 10612 51
+ 10615 51
= 10942 1
+ 51 1113
+ 1 10944
+ 5 289
+ 51 8
= 10946 10947
spec 34 1 1395
spec 33 51 10949
spec 10948 1113 10950
+ 1113 51
+ 1 10952
+ 4315 51
+ 5 10954
= 10955 8
+ 4315 1
+ 1 4315
= 10957 10958
spec 15 1113 1395
spec 10959 51 10960
refl 10953
law 10962
subst 10956 10952 10944 10961 10963
+ 10615 1
+ 5 10957
= 10965 10966
spec 22 1113 9442
spec 10967 51 10968
subst 10943 10953 10945 10964 10969
subst 10943 10945 10613 10951 10970
s 10612
= 1 10942
+ 10612 0
s 10974
+ 10615 0
s 10976
= 10977 193
add0 10612
law 10979
refl 10975
law 10981
subst 10978 10974 10612 10980 10982
addS 10612 0
law 10984
subst 10943 10975 10972 10983 10985
refl 10941
law 10987
subst 10973 10941 10972 10986 10988
= 723 193
= 625 1
* 4390 1
* 4446 5
= 10993 1
+ 55 311
+ 218 3653
= 10996 1
+ 1 311
+ 5 3653
= 10999 8
refl 10998
law 11001
subst 11000 311 1113 4325 11002
+ 1 3653
= 10996 11004
refl 10995
law 11006
subst 11005 55 1 10043 11007
subst 10997 10998 10612 11003 11008
* 4446 1
+ 55 3564
= 11010 11011
spec 9661 112 9662
spec 11012 1 11013
subst 10994 10995 10612 11009 11014
= 625 64
refl 361
law 11017
subst 11016 356 4390 10491 11018
subst 10991 10992 10612 11015 11019
refl 501
law 11021
subst 10990 361 10612 11020 11022
subst 10940 10972 10941 10989 11023
subst 10940 10941 10613 10971 11024
refl 503
law 11026
subst 10939 501 10613 11025 11027
subst 10611 10932 10614 10937 11028
subst 10611 10614 10543 10931 11029
refl 504
law 11031
subst 10610 503 10543 11030 11032
subst 10111 10544 10124 10609 11033
subst 10111 10124 508 10539 11034
gen 11035
gen 11036
gen 11037
gen 11038
mp 513 10107 11039
intro 11040
imp 480 8861
all 11042
imp 11043 89
all 11044
imp 11045 89
imp 204 11046
all 11047
spec 11047 1 1395
spec 92 1 1395
mp 92 11049 11050
intro 11051
imp 360 8861
all 11053
imp 11054 89
all 11055
imp 11056 89
imp 436 11057
imp 11047 11058
all 11059
= 7 0
imp 11061 89
all 11062
imp 11063 89
imp 11064 491
all 11065
imp 11066 89
all 11067
imp 11068 89
imp 97 11069
ind 11047
* 6 112
s 11072
* 11073 1
* 238 0
s 11075
= 11074 11076
imp 11077 89
all 11078
imp 11079 89
imp 11064 11080
all 11081
spec 11067 0 1395
imp 97 186
imp 236 11084
spec 2788 0 2789
spec 11085 1 11086
mp 11064 11087 1395
mp 97 11088 2126
mp 180 2779 11089
intro 11090
dne 11091
intro 11092
gen 11093
mp 11082 11083 11094
intro 11095
intro 11096
mp 11070 11071 11097
spec 8063 5 8064
mp 102 11099 8066
mp 436 11100 1395
mp 204 1395 11101
= 7 618
imp 11103 89
all 11104
imp 11105 89
* 7540 17
s 11107
= 8871 11108
imp 11109 89
all 11110
imp 11111 89
imp 11106 11112
all 11113
imp 11114 89
all 11115
imp 11116 89
* 441 5
= 11118 9071
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
all 11123
* 571 5
= 11125 9082
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
all 11130
imp 11131 89
imp 950 11132
imp 9010 11133
imp 7538 11134
imp 1266 11135
imp 7124 7588
imp 302 11137
all 11138
* 742 5
s 9107
= 11140 11141
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
all 11146
imp 11147 89
imp 436 11148
imp 7669 11149
imp 11139 11150
imp 7584 11151
all 11152
= 59 747
imp 11154 89
all 11155
imp 11156 89
imp 421 11157
imp 302 11158
all 11159
* 775 5
* 6857 1
s 11162
= 11161 11163
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 436 11170
imp 432 11171
imp 11160 11172
imp 2263 11173
all 11174
all 11175
spec 457 112 1395
spec 11176 17 11177
spec 11153 17 11178
spec 11136 5 11179
mp 417 11180 1395
mp 428 11181 1395
spec 92 17 1395
mp 1941 11182 11183
mp 797 11184 1395
= 7 620
imp 11186 89
all 11187
imp 11188 89
* 9212 17
s 11190
= 9240 11191
imp 11192 89
all 11193
imp 11194 89
imp 11189 11195
all 11196
imp 11197 89
all 11198
imp 11199 89
= 7 846
imp 11201 89
all 11202
imp 11203 89
* 7813 1
* 7844 17
s 11206
= 11205 11207
imp 11208 89
all 11209
imp 11210 89
imp 11204 11211
all 11212
imp 11213 89
all 11214
imp 11215 89
* 127 11191
+ 11217 17
* 9212 11218
s 11219
= 9240 11220
imp 11221 89
all 11222
imp 11223 89
imp 11189 11224
all 11225
* 17 9071
+ 11227 1
spec 11214 11228 1395
* 775 1
= 11230 5
imp 11231 89
all 11232
imp 11233 89
s 9317
* 8920 11235
* 112 11235
+ 11237 5
* 7540 11238
s 11239
= 1 11220
* 9212 1
s 11242
* 127 11243
+ 11244 1
* 9212 11245
s 11246
* 9214 11243
= 11247 11248
* 7844 1
s 11250
* 5 11251
+ 11252 1
* 7844 11253
s 11254
* 7844 5
s 11256
* 11257 11251
= 11255 11258
all 11259
spec 468 7540 1395
spec 11260 112 11261
spec 11249 5 11262
refl 11240
law 11264
subst 11241 11240 11236 11263 11265
= 1 127
imp 11267 89
* 9214 11191
= 9240 11269
imp 11270 89
all 11271
imp 11272 89
* 7844 252
s 11274
= 11230 11275
imp 11276 89
all 11277
imp 11278 89
* 11275 5
= 11230 11280
imp 11281 89
all 11282
imp 11283 89
imp 11279 11284
= 9164 17
imp 11286 89
all 11287
imp 11288 89
= 9164 69
imp 11290 89
all 11291
imp 11292 89
imp 11289 11293
all 11294
* 193 569
s 11296
spec 322 11297 1395
spec 11295 8920 11298
spec 11285 11235 11299
= 11205 11275
imp 11301 89
all 11302
imp 11303 89
imp 1340 11304
spec 11305 1 1395
spec 209 127 8808
spec 325 1 1395
spec 324 127 11308
mp 11189 11309 1395
mp 2563 11307 11310
mp 11268 11311 1395
mp 2158 11306 11312
mp 9244 11300 11313
mp 11273 1395 11314
intro 11315
* 7844 112
s 11317
* 11275 11318
= 11205 11319
imp 11320 89
all 11321
imp 11322 89
subst 3399 1 127 1395 3401
* 846 747
s 11325
* 11326 1
= 11327 5
imp 11328 89
all 11329
imp 11330 89
* 11235 8920
= 1 11269
* 9214 1
* 1 9214
= 11334 11335
spec 66 8920 1395
spec 11336 11235 11337
refl 11236
law 11339
subst 11333 11236 11332 11338 11340
* 6827 1
= 11342 11191
imp 11343 89
all 11344
imp 11345 89
= 11327 11318
imp 11347 89
all 11348
imp 11349 89
* 11318 5
= 11327 11351
imp 11352 89
all 11353
imp 11354 89
imp 11350 11355
* 2272 780
s 11357
* 11358 1
= 11359 17
imp 11360 89
all 11361
imp 11362 89
= 11359 69
imp 11364 89
all 11365
imp 11366 89
imp 11363 11367
all 11368
spec 322 6798 1395
spec 11369 11235 11370
spec 11356 8920 11371
* 6798 17
= 11373 11235
spec 11344 17 1395
mp 11374 11375 1395
intro 11376
mp 11346 11372 11377
subst 11331 11332 11236 11341 11378
subst 11323 127 1 11324 11379
mp 11273 1395 11380
intro 11381
mp 11268 11316 11382
intro 11383
dne 11384
subst 11234 11236 11240 11266 11385
intro 11386
gen 11387
mp 11226 11229 11388
intro 11389
mp 11216 1395 11390
intro 11391
gen 11392
mp 11121 1395 11393
intro 11394
dne 11395
mp 11200 1395 11396
intro 11397
gen 11398
mp 11124 11185 11399
intro 11400
dne 11401
mp 11117 1395 11402
intro 11403
gen 11404
mp 11045 11102 11405
intro 11406
dne 11407
intro 11408
intro 11409
gen 11410
mp 11060 11098 11411
mp 11048 11052 11412
intro 11413
intro 11414
gen 11415
gen 11416
mp 500 11041 11417
intro 11418
s 148
* 17 11420
+ 11421 5
* 112 11422
s 11423
= 11424 1
* 17 17
* 5 11426
* 1 11427
+ 5751 10136
+ 11428 11429
+ 51 11430
s 406
* 11432 11420
= 1 11433
= 11433 1
+ 51 10136
+ 51 5751
* 11436 11437
+ 51 10114
+ 51 10112
* 11439 11440
= 11441 1
+ 11428 10136
+ 11437 11443
* 5 10117
+ 11445 10114
+ 11440 11446
= 11447 1
+ 5751 11443
+ 51 11449
+ 10112 11446
+ 51 11451
= 11452 289
+ 11445 1
+ 10112 11454
+ 10112 1
+ 11445 11456
= 11455 11457
+ 5920 8
+ 5920 1
+ 5 11460
= 11459 11461
all 11462
spec 34 5751 1395
spec 11463 11428 11464
spec 11458 10136 11465
refl 11450
law 11467
subst 11453 11449 11430 11466 11468
+ 11440 1
+ 51 11456
= 11470 11471
+ 9657 1
= 11473 10947
all 11474
spec 23 51 1395
spec 11475 5751 11476
spec 11472 11443 11477
subst 11448 11450 11431 11469 11478
* 51 11437
* 10136 11437
+ 11480 11481
* 51 11440
* 10114 11440
+ 11483 11484
= 11485 1
+ 11437 11481
+ 11440 11484
= 11488 11470
= 11484 1
+ 10136 11428
+ 10114 1
+ 1 10114
= 11492 11493
spec 15 10136 1395
spec 11494 11428 11495
* 10136 5751
+ 10421 11497
* 10114 51
* 10114 10112
+ 11499 11500
= 11501 1
+ 10136 11497
+ 10114 11500
= 11504 11492
= 11500 1
* 1 11426
* 5 11507
* 5 10116
* 17 11509
= 11510 1
* 64 11426
spec 10430 11426 10431
* 59 11426
* 69 10116
* 1 10116
= 11515 11516
= 70 5751
spec 66 5 1395
spec 11518 1 11519
refl 11514
law 11521
subst 11517 59 64 11520 11522
= 1 11515
* 148 1
* 112 59
= 11525 11526
all 11527
spec 86 5 1395
spec 11528 1 11529
spec 84 11426 11530
subst 11524 11514 11508 11531 11522
subst 11511 11514 11512 11523 11532
subst 11511 11512 11428 11513 11533
* 17 5751
* 5 11535
* 112 10112
* 17 11537
= 11538 70
= 11537 1
* 5751 17
* 10112 1
* 5 311
= 11542 11543
spec 85 17 4319
spec 11544 17 11545
* 70 17
* 148 112
= 11548 1113
= 311 1113
spec 66 17 1395
spec 11550 1 11551
refl 11547
law 11553
subst 11549 70 5751 11552 11554
= 1 11548
spec 10360 1 10361
spec 11527 17 11557
subst 11556 11547 11535 11558 11554
subst 11540 11547 11541 11555 11559
subst 11540 11541 11507 11546 11560
refl 11536
law 11562
subst 11539 11535 11507 11561 11563
* 17 311
= 10448 11565
spec 11528 17 11529
spec 11566 5751 11567
subst 11506 11536 11508 11564 11568
subst 11506 11508 11428 11534 11569
refl 11503
law 11571
subst 11505 11497 11428 11570 11572
+ 1 11500
= 11501 11574
spec 53 10136 1395
refl 11498
law 11577
subst 11575 10421 10136 11576 11578
subst 11502 11503 11491 11573 11579
* 10114 289
+ 11499 10448
= 11581 11582
* 10138 8
* 10138 5
+ 11585 10357
= 11584 11586
all 11587
spec 74 10136 1395
spec 11588 51 11589
spec 11583 5751 11590
subst 11490 11498 11491 11580 11591
subst 11490 11491 11443 11496 11592
refl 11487
law 11594
subst 11489 11481 11443 11593 11595
+ 1 11484
= 11485 11597
= 11483 1
* 51 51
* 51 5751
+ 11600 11601
* 51 10112
+ 11600 11603
= 11604 1
+ 51 11601
+ 51 11603
= 11607 289
spec 56 5751 1395
refl 11606
law 11610
subst 11608 11601 5751 11609 11611
+ 1 11603
= 11604 11613
spec 56 51 1395
refl 11602
law 11616
subst 11614 11600 51 11615 11617
subst 11605 11606 11437 11612 11618
* 51 289
+ 11600 55
= 11620 11621
spec 10916 51 10917
spec 11622 5751 11623
subst 11599 11602 11437 11619 11624
refl 11482
law 11626
subst 11598 11480 11437 11625 11627
subst 11486 11487 11444 11596 11628
* 11439 1
+ 55 10448
= 11630 11631
spec 9661 10136 9662
spec 11632 11437 11633
subst 11442 11482 11444 11629 11634
subst 11442 11444 11431 11479 11635
* 11436 459
* 11439 11420
= 11638 11630
= 11420 1
+ 5751 51
+ 1 10112
= 11456 11642
spec 15 5751 1395
spec 11643 51 11644
s 5751
+ 10112 51
= 1 11647
= 11647 1
+ 5751 0
s 11650
+ 10112 0
s 11652
= 11653 193
add0 5751
law 11655
refl 11651
law 11657
subst 11654 11650 5751 11656 11658
addS 5751 0
law 11660
subst 11649 11651 11646 11659 11661
refl 11641
law 11663
subst 11648 11641 11646 11662 11664
= 11420 193
refl 459
law 11667
subst 11666 70 5751 11552 11668
subst 11640 11646 11641 11665 11669
subst 11640 11641 11437 11645 11670
refl 11637
law 11672
subst 11639 459 11437 11671 11673
* 1 11420
= 11433 11675
= 11432 1
+ 10136 51
spec 11494 51 11495
s 10136
+ 10114 51
= 1 11681
= 11681 1
+ 10136 0
s 11684
+ 10114 0
s 11686
= 11687 193
add0 10136
law 11689
refl 11685
law 11691
subst 11688 11684 10136 11690 11692
addS 10136 0
law 11694
subst 11683 11685 11680 11693 11695
refl 11678
law 11697
subst 11682 11678 11680 11696 11698
= 11432 193
spec 11550 5 11551
refl 464
law 11702
subst 11700 69 10136 11701 11703
subst 11677 11680 11678 11699 11704
subst 11677 11678 11436 11679 11705
refl 465
law 11707
subst 11676 464 11436 11706 11708
subst 11435 11637 11438 11674 11709
subst 11435 11438 11431 11636 11710
subst 11434 465 11431 11711 11708
+ 11430 51
+ 10112 10114
+ 11445 11714
+ 11715 51
= 11716 1
+ 51 11429
+ 11428 11718
+ 11445 289
+ 51 11454
= 11720 11721
* 17 10141
+ 11723 8
+ 11723 1
+ 5 11725
= 11724 11726
all 11727
spec 34 11428 1395
spec 11728 51 11729
spec 11722 11429 11730
+ 11429 51
+ 11428 11732
+ 11714 51
+ 11445 11734
= 11735 11454
= 11734 1
+ 5751 11436
+ 10112 289
= 11739 11471
spec 11463 51 11464
spec 11740 10136 11741
+ 5751 11678
+ 10112 11681
= 11744 11456
refl 11743
law 11746
subst 11745 11678 11436 11679 11747
+ 11714 1
+ 10112 11492
= 11749 11750
+ 5920 5
+ 11752 1
= 11753 11459
all 11754
spec 23 5751 1395
spec 11755 10136 11756
spec 11751 51 11757
subst 11737 11743 11738 11748 11758
subst 11737 11738 11718 11742 11759
refl 11733
law 11761
subst 11736 11732 11718 11760 11762
+ 11715 1
+ 11445 11749
= 11764 11765
+ 11723 5
+ 11767 1
= 11768 11724
all 11769
spec 23 11428 1395
spec 11770 11429 11771
spec 11766 51 11772
subst 11717 11733 11719 11763 11773
subst 11717 11719 11431 11731 11774
s 11430
= 1 11716
+ 11430 0
s 11778
+ 11715 0
s 11780
= 11781 193
add0 11430
law 11783
refl 11779
law 11785
subst 11782 11778 11430 11784 11786
addS 11430 0
law 11788
subst 11717 11779 11776 11787 11789
refl 11713
law 11791
subst 11777 11713 11776 11790 11792
= 11424 193
= 11423 1
* 1 10136
+ 11796 5
+ 1 11797
* 17 11798
* 5 10114
+ 11800 17
+ 5 11801
* 112 11802
= 11803 1
* 17 11797
+ 70 11805
* 112 11801
+ 148 11807
= 11808 1
+ 5751 11805
+ 10112 11807
= 11811 11456
= 11807 1
* 17 11796
+ 11814 69
* 112 11800
+ 11816 406
= 11817 1
+ 11428 69
+ 11445 406
= 11820 11454
refl 11819
law 11822
subst 11821 69 10136 11701 11823
+ 1 406
= 11817 11825
= 11816 1
* 17 10136
* 1 11828
* 5 10810
= 11830 59
= 10810 1
* 10136 17
spec 11566 17 11567
* 69 17
= 10816 1113
refl 11835
law 11837
subst 11836 69 10136 11701 11838
= 1 10816
* 406 1
* 112 70
= 11841 11842
spec 10360 5 10361
spec 11843 17 11844
subst 11840 11835 11828 11845 11838
subst 11832 11835 11833 11839 11846
subst 11832 11833 11427 11834 11847
refl 11829
law 11849
subst 11831 11828 11427 11848 11850
* 5751 10136
spec 11544 10136 11545
* 70 10136
* 148 10114
= 11855 10115
refl 11854
law 11857
subst 11856 70 5751 11552 11858
= 1 11855
spec 11527 10136 11557
subst 11860 11854 11814 11861 11858
subst 11827 11854 11852 11859 11862
subst 11827 11852 11829 11853 11863
subst 11827 11829 11428 11851 11864
refl 11815
law 11866
subst 11826 11814 11428 11865 11867
subst 11818 11819 11443 11824 11868
+ 11800 1
* 112 11870
+ 11816 311
= 11871 11872
spec 10330 11796 10331
spec 11873 5 11874
subst 11813 11815 11443 11869 11875
refl 11810
law 11877
subst 11812 11805 11443 11876 11878
+ 1 11807
= 11808 11880
refl 11806
law 11882
subst 11881 70 5751 11552 11883
subst 11809 11810 11449 11879 11884
spec 10330 1 10331
spec 9509 11797 11886
subst 11804 11806 11449 11885 11887
subst 11804 11449 11430 11466 11888
= 11423 311
= 11422 1
+ 11797 1
+ 11801 5
= 11893 1
+ 11796 13
+ 11800 8
+ 5 11870
= 11896 11897
* 17 10138
+ 11899 8
+ 11899 1
+ 5 11901
= 11900 11902
all 11903
spec 34 11796 1395
spec 11904 1 11905
spec 11898 5 11906
+ 11796 8
+ 11800 18
= 11909 11870
refl 11908
law 11911
subst 11910 8 13 9699 11912
+ 11801 1
+ 11800 25
= 11914 11915
+ 11899 5
+ 11917 1
= 11918 11900
all 11919
spec 23 11796 1395
spec 11920 5 11921
spec 11916 1 11922
subst 11894 11908 11895 11913 11923
subst 11894 11895 11798 11907 11924
= 11422 13
= 11421 1
* 5 11437
* 17 11440
= 11929 1
+ 5 11796
spec 8834 11796 8835
* 5 5751
+ 9493 11933
* 17 10112
+ 9496 11935
= 11936 1
+ 5 11933
+ 17 11935
= 11939 25
= 11935 1
* 64 17
spec 10430 17 10431
* 59 17
* 69 112
= 11945 1113
refl 11944
law 11947
subst 11946 59 64 11520 11948
= 1 11945
spec 84 17 11530
subst 11950 11944 11933 11951 11948
subst 11941 11944 11942 11949 11952
subst 11941 11942 11796 11943 11953
refl 11938
law 11955
subst 11940 11933 11796 11954 11956
+ 1 11935
= 11936 11958
refl 11934
law 11960
subst 11959 9493 5 4122 11961
subst 11937 11938 11931 11957 11962
spec 9525 5751 9526
subst 11930 11934 11931 11963 11964
subst 11930 11931 11797 11932 11965
= 11421 70
refl 460
law 11968
subst 11967 459 11437 11671 11969
subst 11927 11928 11797 11966 11970
refl 461
law 11972
subst 11926 460 11797 11971 11973
subst 11891 11892 11798 11925 11974
refl 462
law 11976
subst 11890 461 11798 11975 11977
subst 11795 11799 11430 11889 11978
refl 463
law 11980
subst 11794 462 11430 11979 11981
subst 11425 11776 11713 11793 11982
subst 11425 11713 11431 11775 11983
subst 11425 11431 465 11712 11984
gen 11985
gen 11986
gen 11987
mp 469 11419 11988
intro 11989
* 6171 5
* 6798 1
s 11992
= 11991 11993
imp 11994 89
all 11995
imp 11996 89
imp 11997 89
all 11998
imp 11999 89
= 58 252
imp 12001 89
all 12002
spec 7537 193 1395
spec 293 1 1395
mp 293 12004 12005
= 113 127
imp 12007 89
all 12008
imp 12009 89
imp 692 186
imp 2259 12011
spec 2788 17 2789
spec 12012 112 12013
+ 193 5
= 12015 17
spec 478 5 1395
+ 6 17
= 12018 1
+ 51 13
+ 168 5
= 1 12021
= 12021 1
+ 4388 5
= 12024 1
+ 51 18
= 12026 289
refl 10947
law 12028
subst 12027 8 13 9699 12029
+ 4388 1
+ 51 25
= 12031 12032
spec 11475 5 11476
spec 12033 1 12034
subst 12025 10947 12020 12030 12035
= 12021 13
= 168 1
+ 5 51
spec 8834 51 8835
= 1 4416
= 4416 1
+ 5 0
s 12043
= 4424 193
add0 5
law 12046
refl 12044
law 12048
subst 12045 12043 5 12047 12049
addS 5 0
law 12051
subst 12042 12044 6 12050 12052
refl 12039
law 12054
subst 12041 12039 6 12053 12055
subst 12038 12039 9657 12040 12056
refl 7
law 12058
subst 12037 6 9657 12057 12059
subst 12023 11473 12020 12036 12060
subst 12022 7 12020 12061 12059
+ 289 5
spec 11475 1 11476
spec 11474 5 12064
= 12018 42
= 6 1
+ 1 51
spec 15 1 1395
spec 14 51 12069
= 1 12039
= 12039 1
+ 1 0
s 12073
= 12044 193
add0 1
law 12076
refl 12074
law 12078
subst 12075 12073 1 12077 12079
addS 1 0
law 12081
subst 12072 12074 193 12080 12082
refl 12068
law 12084
subst 12071 12068 193 12083 12085
subst 12067 12068 289 12070 12086
refl 12015
law 12088
subst 12066 193 289 12087 12089
subst 12019 12063 12020 12065 12090
subst 12019 12020 7 12062 12091
subst 12019 7 17 1395 12092
mp 12016 12017 12093
intro 12094
mp 480 12014 12095
mp 12010 12096 1395
mp 950 12006 12097
* 7691 5
s 11342
= 12099 12100
imp 12101 89
all 12102
imp 12103 89
imp 12104 89
all 12105
imp 12106 89
* 6171 1
* 6170 6170
* 6170 12109
s 12110
= 12108 12111
imp 12112 89
all 12113
= 289 6170
imp 12115 89
all 12116
imp 12117 89
spec 404 437 1395
= 289 625
imp 12120 89
all 12121
imp 12122 89
imp 302 12123
imp 9018 12124
spec 309 168 1395
spec 12125 252 12126
mp 9014 12127 9049
mp 7584 12128 1395
mp 12118 12119 12129
* 620 747
s 12131
* 12132 5
s 11327
= 12133 12134
imp 12135 89
all 12136
imp 12137 89
imp 12138 89
all 12139
imp 12140 89
* 618 17
* 618 7690
* 12142 12143
+ 12144 5
* 7691 12145
= 12146 12100
imp 12147 89
all 12148
imp 12149 89
* 356 6170
* 3720 12151
+ 12152 1
spec 12139 12153 1395
* 6171 12153
* 6798 12152
s 12156
= 12155 12157
spec 12148 12152 1395
= 12146 1
* 6171 12152
+ 12161 12108
* 7691 12144
+ 12163 12099
= 12164 1
+ 12161 12111
* 7690 7690
* 7690 12167
s 12168
+ 12163 12169
= 12170 1
* 570 12152
s 12172
+ 12161 12173
* 6736 12144
s 12175
+ 12163 12176
= 12177 1
+ 6171 570
* 12179 12152
s 12180
+ 7691 6736
* 12182 12144
s 12183
* 1 12144
s 12185
= 12184 12186
= 1 6827
= 6827 1
+ 356 168
* 12190 569
s 12191
+ 618 356
* 12193 576
s 12194
= 12195 1
+ 6170 570
s 12197
= 1 12182
+ 7691 1
+ 7690 1
s 12201
= 12200 12202
spec 11 6170 1395
spec 12203 570 12204
refl 12179
law 12206
subst 12199 12179 12198 12205 12207
= 12195 193
* 12193 1
+ 628 361
= 12210 12211
+ 620 5
* 12213 1
+ 8292 59
= 12214 12215
all 12216
spec 80 356 1395
spec 12217 168 12218
spec 12212 569 12219
refl 12192
law 12221
subst 12209 12191 12197 12220 12222
subst 12196 12198 12179 12208 12223
s 4211
= 6827 12225
+ 356 17
s 12227
= 1 12193
addS 356 17
law 12230
refl 12190
law 12232
subst 12229 12190 12228 12231 12233
= 620 193
+ 618 112
= 1 12236
refl 12227
law 12238
subst 12237 12227 127 1395 12239
refl 618
law 12241
subst 12235 127 12227 12240 12242
subst 9668 12228 12190 12234 12243
refl 6798
law 12245
subst 12226 618 12190 12244 12246
subst 12189 12192 12179 12224 12247
subst 12188 6798 12179 12248 12246
refl 12181
law 12250
subst 12187 12179 6798 12249 12251
+ 12161 12172
s 12253
+ 12163 12175
s 12255
= 12256 193
= 1 12183
* 12182 1
* 7691 1
* 6736 1
+ 12260 12261
= 12259 12262
+ 12132 5
* 12264 1
* 12132 1
+ 12266 59
= 12265 12267
all 12268
spec 80 6171 1395
spec 12269 570 12270
spec 12263 12152 12271
refl 12180
law 12273
subst 12258 12180 12253 12272 12274
refl 12254
law 12276
subst 12257 12253 12180 12275 12277
addS 12161 12172
law 12279
subst 12178 12254 12181 12278 12280
subst 12178 12181 12157 12252 12281
+ 12163 193
= 12170 12283
= 1 12175
= 12175 1
* 168 3720
* 569 12151
* 12287 12288
* 576 12143
* 1 12290
= 12291 12168
* 356 12142
= 1 12293
= 12293 1
* 168 5
* 356 12296
* 356 17
* 618 12298
= 12299 628
refl 12297
law 12301
subst 12300 12296 569 1395 12302
+ 11800 10112
+ 10136 12304
+ 5 12305
= 1 12299
= 12299 1
+ 5 10136
* 4390 12309
* 4446 10119
= 12311 1
+ 12309 12304
+ 10119 1
+ 17 11492
= 12314 12315
spec 9399 10136 9400
spec 12316 12304 12317
* 51 12309
* 112 12309
+ 12319 12320
* 51 10119
* 127 10119
+ 12322 12323
= 12324 1
+ 12309 12320
+ 10119 12323
= 12327 12314
= 12323 1
+ 10112 11800
+ 1 5920
= 11460 12331
spec 15 10112 1395
spec 12332 11800 12333
* 112 10136
+ 148 12335
* 127 10114
+ 146 12337
= 12338 1
+ 10112 12335
+ 5920 12337
= 12341 11460
= 12337 1
* 5 406
* 17 4029
= 12345 70
refl 12344
law 12347
subst 12346 406 10114 10517 12348
* 10112 17
* 5920 1
* 17 3564
= 12351 12352
spec 11528 112 11529
spec 12353 17 12354
* 148 17
* 146 112
= 12357 1113
refl 12356
law 12359
subst 12358 148 10112 10845 12360
= 1 12357
* 146 1
* 127 70
= 12363 12364
spec 4337 5 4338
spec 12365 17 12366
subst 12362 12356 12335 12367 12360
subst 12343 12356 12350 12361 12368
subst 12343 12350 12344 12355 12369
subst 12343 12344 11800 12349 12370
refl 12340
law 12372
subst 12342 12335 11800 12371 12373
+ 1 12337
= 12338 12375
refl 12336
law 12377
subst 12376 148 10112 10845 12378
subst 12339 12340 12330 12374 12379
* 127 25
+ 146 3564
= 12381 12382
* 252 8
+ 4333 3569
= 12384 12385
all 12386
spec 74 112 1395
spec 12387 5 12388
spec 12383 10136 12389
subst 12329 12336 12330 12380 12390
subst 12329 12330 12304 12334 12391
refl 12326
law 12393
subst 12328 12320 12304 12392 12394
+ 1 12323
= 12324 12396
= 12322 1
* 51 10136
+ 218 12399
+ 5134 10891
= 12401 1
+ 5 12399
+ 17 10891
= 12404 25
spec 56 10136 1395
refl 12403
law 12407
subst 12405 12399 10136 12406 12408
+ 1 10891
= 12401 12410
refl 12400
law 12412
subst 12411 218 5 10905 12413
subst 12402 12403 12309 12409 12414
spec 10912 10136 10918
subst 12398 12400 12309 12415 12416
refl 12321
law 12418
subst 12397 12319 12309 12417 12419
subst 12325 12326 12313 12395 12420
spec 11012 12309 11013
subst 12312 12321 12313 12421 12422
subst 12312 12313 12306 12318 12423
* 4390 12296
* 4446 12298
= 12426 11010
= 12298 1
* 4388 5
* 4390 17
= 12430 1
+ 218 69
+ 5134 406
= 12433 1
+ 5 69
+ 17 406
= 12436 25
refl 12435
law 12438
subst 12437 69 10136 11701 12439
= 12433 11825
refl 12432
law 12442
subst 12441 218 5 10905 12443
subst 12434 12435 12309 12440 12444
= 10992 10995
spec 9661 17 9662
spec 12446 5 12447
subst 12431 12432 12309 12445 12448
= 12298 5751
refl 12296
law 12451
subst 12450 168 4388 4436 12452
subst 12428 12429 12309 12449 12453
refl 12425
law 12455
subst 12427 12296 12309 12454 12456
* 1 12298
= 12299 12458
subst 12459 356 4390 10491 12302
subst 12308 12425 12310 12457 12460
subst 12308 12310 12306 12424 12461
subst 12307 12297 12306 12462 12302
+ 5 10112
* 4388 12464
+ 17 5920
* 4390 12466
= 12467 1
+ 10136 11800
+ 12464 12469
+ 10114 11899
+ 12466 12471
= 12472 1
+ 10112 12469
+ 5 12474
+ 5920 12471
+ 17 12476
= 12477 25
= 12476 1
+ 10136 12330
+ 5920 11899
+ 10114 12481
= 12482 11492
refl 12480
law 12484
subst 12483 12330 12304 12334 12485
+ 5920 11492
+ 10114 11460
= 12487 12488
+ 854 8
+ 854 1
+ 5 12491
= 12490 12492
all 12493
spec 34 10112 1395
spec 12494 10136 12495
spec 12489 11800 12496
subst 12479 12480 12305 12486 12497
refl 12475
law 12499
subst 12478 12474 12305 12498 12500
+ 12466 1
+ 17 11460
= 12502 12503
spec 9399 10112 9400
spec 12504 12469 12505
subst 12473 12475 12306 12501 12506
* 51 12464
* 17 12464
+ 12508 12509
* 51 12466
* 112 12466
+ 12511 12512
= 12513 1
+ 12464 12509
+ 12466 12512
= 12516 12502
= 12512 1
+ 69 11935
* 112 5920
+ 406 12520
= 12521 1
+ 10136 11935
+ 10114 12520
= 12524 11492
= 12520 1
* 10136 112
spec 11566 112 11567
* 406 127
= 12529 3486
refl 11945
law 12531
subst 12530 69 10136 11701 12532
= 1 12529
spec 11843 112 11844
subst 12534 11945 11935 12535 12532
subst 12526 11945 12527 12533 12536
subst 12526 12527 11800 12528 12537
refl 12523
law 12539
subst 12525 11935 11800 12538 12540
+ 1 12520
= 12521 12542
refl 12519
law 12544
subst 12543 69 10136 11701 12545
subst 12522 12523 12469 12541 12546
* 112 25
+ 406 311
= 12548 12549
spec 10330 5 10331
spec 12550 10112 12551
subst 12518 12519 12469 12547 12552
refl 12515
law 12554
subst 12517 12509 12469 12553 12555
+ 1 12512
= 12513 12557
= 12511 1
+ 218 11603
* 51 5920
+ 5134 12561
= 12562 1
+ 5 11603
+ 17 12561
= 12565 25
spec 56 10112 1395
refl 12564
law 12568
subst 12566 11603 10112 12567 12569
+ 1 12561
= 12562 12571
refl 12560
law 12573
subst 12572 218 5 10905 12574
subst 12563 12564 12464 12570 12575
spec 10912 10112 10918
subst 12559 12560 12464 12576 12577
refl 12510
law 12579
subst 12558 12508 12464 12578 12580
subst 12514 12515 12470 12556 12581
spec 12446 12464 12447
subst 12468 12510 12470 12582 12583
subst 12468 12470 12306 12507 12584
* 4388 3720
* 4390 12142
= 12587 10992
= 12142 1
* 4390 5
* 4446 17
= 12591 1
+ 218 148
+ 5134 146
= 12594 1
+ 5 148
+ 17 146
= 12597 25
refl 12596
law 12599
subst 12598 148 10112 10845 12600
+ 1 146
= 12594 12602
refl 12593
law 12604
subst 12603 218 5 10905 12605
subst 12595 12596 12464 12601 12606
spec 11012 5 11013
subst 12592 12593 12464 12607 12608
= 12142 5751
refl 3720
law 12611
subst 12610 356 4390 10491 12612
subst 12589 12590 12464 12609 12613
refl 12586
law 12615
subst 12588 3720 12464 12614 12616
* 1 12142
= 12293 12618
refl 12287
law 12620
subst 12619 168 4388 4436 12621
subst 12295 12586 12465 12617 12622
subst 12295 12465 12306 12585 12623
subst 12295 12306 12297 12463 12624
subst 12295 12297 6170 12303 12625
subst 12294 12287 6170 12626 12621
* 7690 1
= 12628 12168
= 1 12290
= 12290 1
* 569 356
* 12632 6170
* 576 618
* 12634 7690
* 1 7690
= 12635 12636
* 576 1
= 12638 4211
spec 66 569 1395
spec 12639 356 12640
refl 12633
law 12642
subst 12637 12632 6170 12641 12643
= 1 12635
* 12634 1
* 576 628
= 12646 12647
* 747 5
* 12649 1
* 747 59
= 12650 12651
all 12652
spec 86 569 1395
spec 12653 356 12654
spec 12648 6170 12655
subst 12645 12633 12288 12656 12643
subst 12631 12633 12109 12644 12657
refl 12288
law 12659
subst 12630 12288 12109 12658 12660
refl 12110
law 12662
subst 12629 12109 12288 12661 12663
subst 12292 6170 12287 12627 12664
* 12142 1
* 6736 12666
* 12293 12638
= 12667 12668
* 6782 59
* 747 1
* 625 12671
= 12670 12672
all 12673
* 5048 59
* 1086 70
= 12675 12676
all 12677
all 12678
spec 412 168 1395
spec 12679 569 12680
spec 12674 3720 12681
spec 12669 12151 12682
subst 12286 12289 12110 12665 12683
refl 12172
law 12685
subst 12285 12172 12110 12684 12686
refl 12166
law 12688
subst 12284 12110 12172 12687 12689
subst 12171 12174 12157 12282 12690
+ 12163 1
= 12164 12692
refl 12162
law 12694
subst 12693 12108 12111 1395 12695
subst 12165 12166 12157 12691 12696
+ 12144 1
* 7691 12698
+ 12163 12260
= 12699 12700
* 12132 8
+ 12133 12266
= 12702 12703
all 12704
spec 74 6171 1395
spec 12705 12152 12706
spec 12701 1 12707
subst 12160 12162 12157 12697 12708
mp 12158 12159 12709
intro 12710
mp 12150 12154 12711
intro 12712
mp 12141 1395 12713
intro 12714
gen 12715
mp 12114 12130 12716
intro 12717
dne 12718
mp 12107 1395 12719
intro 12720
gen 12721
mp 12003 12098 12722
intro 12723
dne 12724
mp 12000 1395 12725
intro 12726
gen 12727
mp 435 1395 12728
intro 12729
dne 12730
intro 12731
intro 12732
intro 12733
intro 12734
gen 12735
gen 12736
gen 12737
gen 12738
mp 458 11990 12739
intro 12740
* 4029 69
= 12742 1
* 112 83
* 112 69
* 127 12745
= 12746 1
* 112 10429
* 146 148
= 1 12749
spec 12365 70 12366
refl 408
law 12752
subst 12750 408 12748 12751 12753
= 12746 3564
= 12745 1
* 17 148
= 1 12757
= 12757 1
= 12757 70
refl 10429
law 12761
subst 12760 70 5751 11552 12762
subst 12759 11933 11796 11954 12763
subst 12758 10429 11796 12764 12762
* 17 64
= 12335 1
* 1 69
= 12344 59
refl 12768
law 12770
subst 12769 69 10136 11701 12771
* 5751 5
spec 11544 5 11545
* 70 5
= 12356 5751
refl 12775
law 12777
subst 12776 70 5751 11552 12778
= 1 12356
spec 11527 5 11557
subst 12780 12775 12766 12781 12778
subst 12767 12775 12773 12779 12782
subst 12767 12773 12768 12774 12783
subst 12767 12768 11796 12772 12784
= 12745 311
refl 83
law 12787
subst 12786 59 64 11520 12788
subst 12756 12766 11796 12785 12789
subst 12756 11796 10429 12765 12790
refl 12744
law 12792
subst 12755 83 10429 12791 12793
subst 12747 12748 408 12754 12794
spec 10825 59 10826
subst 12743 12744 408 12795 12796
gen 12797
gen 12798
gen 12799
gen 12800
mp 413 12741 12801
intro 12802
spec 395 1 1395
mp 302 12804 1395
* 168 1
* 17 11426
s 12807
= 12806 12808
imp 12809 89
all 12810
imp 12811 89
s 59
* 6 12813
= 12814 399
spec 12810 12813 1395
s 64
* 193 12817
* 1 1
* 1 12819
s 12820
= 12818 12821
subst 2049 5 193 1395 2124
* 6 5
s 12824
* 6413 12825
= 12826 1
+ 12819 12820
+ 12819 12828
+ 12819 12829
+ 1 12830
+ 1 12831
+ 1 12832
+ 51 12833
+ 51 12834
* 193 193
* 193 12836
s 12837
* 6 6
* 6 12839
s 12840
= 1 12841
= 12841 1
+ 12834 51
+ 397 398
+ 397 12845
+ 397 12846
+ 5 12847
+ 5 12848
+ 5 12849
+ 51 12850
+ 12851 51
= 12852 1
+ 12833 51
+ 51 12854
+ 12850 51
+ 51 12856
= 12857 289
= 12856 1
+ 51 12832
+ 1 12860
spec 10948 12832 10950
+ 12832 51
+ 1 12863
+ 12849 51
+ 5 12865
= 12866 8
= 12865 1
+ 51 12831
+ 1 12869
spec 10948 12831 10950
+ 12831 51
+ 1 12872
+ 12848 51
+ 5 12874
= 12875 8
= 12874 1
+ 51 12830
+ 1 12878
spec 10948 12830 10950
+ 12830 51
+ 1 12881
+ 12847 51
+ 5 12883
= 12884 8
= 12883 1
+ 51 12829
+ 12819 12887
+ 397 289
+ 397 1
+ 51 12890
= 12889 12891
+ 11426 8
+ 11426 1
+ 5 12894
= 12893 12895
all 12896
spec 34 12819 1395
spec 12897 51 12898
spec 12892 12829 12899
+ 12829 51
+ 12819 12901
+ 12846 51
+ 397 12903
= 12904 12890
= 12903 1
+ 51 12828
+ 12819 12907
spec 12892 12828 12899
+ 12828 51
+ 12819 12910
+ 12845 51
+ 397 12912
= 12913 12890
= 12912 1
+ 51 12820
+ 12819 12916
spec 12892 12820 12899
+ 12820 51
+ 12819 12919
+ 398 51
+ 397 12921
= 12922 12890
+ 398 1
+ 1 398
= 12924 12925
spec 15 12820 1395
spec 12926 51 12927
refl 12920
law 12929
subst 12923 12919 12916 12928 12930
+ 12845 1
+ 397 12924
= 12932 12933
+ 11426 5
+ 12935 1
= 12936 12893
all 12937
spec 23 12819 1395
spec 12938 12820 12939
spec 12934 51 12940
subst 12915 12920 12917 12931 12941
subst 12915 12917 12907 12918 12942
refl 12911
law 12944
subst 12914 12910 12907 12943 12945
+ 12846 1
+ 397 12932
= 12947 12948
spec 12938 12828 12939
spec 12949 51 12950
subst 12906 12911 12908 12946 12951
subst 12906 12908 12887 12909 12952
refl 12902
law 12954
subst 12905 12901 12887 12953 12955
+ 12847 1
+ 397 12947
= 12957 12958
spec 12938 12829 12939
spec 12959 51 12960
subst 12886 12902 12888 12956 12961
subst 12886 12888 12878 12900 12962
refl 12882
law 12964
subst 12885 12881 12878 12963 12965
+ 12848 1
+ 5 12957
= 12967 12968
spec 22 12830 9442
spec 12969 51 12970
subst 12877 12882 12879 12966 12971
subst 12877 12879 12869 12880 12972
refl 12873
law 12974
subst 12876 12872 12869 12973 12975
+ 12849 1
+ 5 12967
= 12977 12978
spec 22 12831 9442
spec 12979 51 12980
subst 12868 12873 12870 12976 12981
subst 12868 12870 12860 12871 12982
refl 12864
law 12984
subst 12867 12863 12860 12983 12985
+ 12850 1
+ 5 12977
= 12987 12988
spec 22 12832 9442
spec 12989 51 12990
subst 12859 12864 12861 12986 12991
subst 12859 12861 12834 12862 12992
refl 12855
law 12994
subst 12858 12854 12834 12993 12995
+ 12851 1
+ 51 12987
= 12997 12998
spec 11475 12833 11476
spec 12999 51 13000
subst 12853 12855 12835 12996 13001
s 12834
= 1 12852
+ 12834 0
s 13005
+ 12851 0
s 13007
= 13008 193
add0 12834
law 13010
refl 13006
law 13012
subst 13009 13005 12834 13011 13013
addS 12834 0
law 13015
subst 12853 13006 13003 13014 13016
refl 12844
law 13018
subst 13004 12844 13003 13017 13019
= 12841 193
= 12840 1
+ 1 12819
+ 1 13023
+ 51 13024
* 289 13025
+ 5 397
+ 5 13027
+ 51 13028
* 9657 13029
= 13030 1
+ 1 12829
+ 13025 13032
+ 5 12846
+ 13029 13034
= 13035 1
+ 13024 13032
+ 51 13037
+ 13028 13034
+ 51 13039
= 13040 289
= 13039 1
+ 13023 13032
+ 1 13043
+ 13027 13034
+ 5 13045
= 13046 8
= 13045 1
+ 12819 13032
+ 1 13049
+ 397 13034
+ 5 13051
= 13052 8
+ 397 8
+ 5 12890
= 13054 13055
spec 12897 1 12898
spec 13056 12829 13057
refl 13050
law 13059
subst 13053 13049 12831 13058 13060
+ 13027 1
= 13062 13055
spec 22 12819 9442
spec 13063 13032 13064
subst 13048 13050 12832 13061 13065
refl 13044
law 13067
subst 13047 13043 12832 13066 13068
+ 13028 1
+ 5 13062
= 13070 13071
spec 22 13023 9442
spec 13072 13032 13073
subst 13042 13044 12833 13069 13074
refl 13038
law 13076
subst 13041 13037 12833 13075 13077
+ 13029 1
+ 51 13070
= 13079 13080
spec 11475 13024 11476
spec 13081 13032 13082
subst 13036 13038 12834 13078 13083
* 51 13025
* 1 13025
+ 13085 13086
* 51 13029
* 5 13029
+ 13088 13089
= 13090 1
+ 13025 13086
+ 13029 13089
= 13093 13079
= 13089 1
* 1 13024
+ 52 13096
* 5 13028
+ 9493 13098
= 13099 1
+ 1 13096
+ 5 13098
= 13102 8
= 13098 1
* 1 13023
+ 12819 13105
* 5 13027
+ 397 13107
= 13108 12890
* 5 8
+ 397 59
= 13110 13111
spec 73 1 9546
spec 13112 12819 13113
refl 13106
law 13115
subst 13109 13105 12828 13114 13116
spec 13112 13023 13113
subst 13104 13106 12829 13117 13118
refl 13101
law 13120
subst 13103 13096 12829 13119 13121
+ 1 13098
= 13099 13123
refl 13097
law 13125
subst 13124 52 1 9554 13126
subst 13100 13101 13032 13122 13127
spec 9561 13024 9562
subst 13095 13097 13032 13128 13129
refl 13092
law 13131
subst 13094 13086 13032 13130 13132
+ 1 13089
= 13090 13134
= 13088 1
* 51 13024
+ 11600 13137
* 51 13028
+ 11600 13139
= 13140 1
+ 51 13137
+ 51 13139
= 13143 289
= 13139 1
* 51 13023
+ 55 13146
* 51 13027
+ 218 13148
= 13149 1
+ 1 13146
+ 5 13148
= 13152 8
= 13148 1
* 51 12819
+ 55 13155
* 51 397
+ 218 13157
= 13158 1
+ 1 13155
+ 5 13157
= 13161 8
spec 56 12819 1395
refl 13160
law 13164
subst 13162 13155 12819 13163 13165
+ 1 13157
= 13158 13167
refl 13156
law 13169
subst 13168 55 1 10043 13170
subst 13159 13160 13023 13166 13171
spec 10916 1 10917
spec 10915 12819 13173
subst 13154 13156 13023 13172 13174
refl 13151
law 13176
subst 13153 13146 13023 13175 13177
+ 1 13148
= 13149 13179
refl 13147
law 13181
subst 13180 55 1 10043 13182
subst 13150 13151 13024 13178 13183
spec 10915 13023 13173
subst 13145 13147 13024 13184 13185
refl 13142
law 13187
subst 13144 13137 13024 13186 13188
+ 1 13139
= 13140 13190
refl 13138
law 13192
subst 13191 11600 51 11615 13193
subst 13141 13142 13025 13189 13194
spec 11622 13024 11623
subst 13136 13138 13025 13195 13196
refl 13087
law 13198
subst 13135 13085 13025 13197 13199
subst 13091 13092 13033 13133 13200
spec 9661 1 9662
spec 9660 13025 13202
subst 13031 13087 13033 13201 13203
subst 13031 13033 12834 13084 13204
* 289 12836
* 9657 12839
= 13207 9658
= 12839 1
* 289 289
* 9657 9657
= 13211 1
+ 289 13023
spec 11474 13023 12064
* 1 289
+ 11620 13215
* 51 9657
* 5 9657
+ 13217 13218
= 13219 1
+ 289 13215
+ 9657 13218
= 13222 11473
= 13218 1
+ 52 12819
+ 9493 397
+ 1 397
= 13226 13227
refl 13225
law 13229
subst 13228 52 1 9554 13230
spec 9561 1 9562
subst 13224 13225 13023 13231 13232
refl 13221
law 13234
subst 13223 13215 13023 13233 13235
+ 1 13218
= 13219 13237
= 13217 1
+ 11600 218
= 13240 1
+ 51 55
+ 51 218
= 13243 289
refl 13242
law 13245
subst 13244 55 1 10043 13246
+ 1 218
= 13240 13248
refl 11621
law 13250
subst 13249 11600 51 11615 13251
subst 13241 13242 289 13247 13252
spec 11622 1 11623
subst 13239 11621 289 13253 13254
refl 13216
law 13256
subst 13238 11620 289 13255 13257
subst 13220 13221 13213 13236 13258
spec 9660 289 13202
subst 13212 13216 13213 13259 13260
subst 13212 13213 13025 13214 13261
* 289 193
* 9657 6
= 13264 9658
refl 13263
law 13266
subst 13265 193 289 12087 13267
* 1 6
= 12839 13269
refl 12836
law 13271
subst 13270 193 289 12087 13272
subst 13209 13263 13210 13268 13273
subst 13209 13210 13025 13262 13274
refl 13206
law 13276
subst 13208 12836 13025 13275 13277
* 1 12839
= 12840 13279
refl 12837
law 13281
subst 13280 193 289 12087 13282
subst 13022 13206 13026 13278 13283
subst 13022 13026 12834 13205 13284
refl 12838
law 13286
subst 13021 12837 12834 13285 13287
subst 12843 13003 12844 13020 13288
subst 12843 12844 12835 13002 13289
subst 12842 12838 12835 13290 13287
+ 51 289
+ 51 13023
* 13292 13293
+ 51 9657
+ 51 13027
* 13295 13296
= 13297 1
+ 1 13032
+ 51 13299
+ 13293 13300
+ 5 13034
+ 51 13302
+ 13296 13303
= 13304 1
+ 13023 13300
+ 51 13306
+ 13027 13303
+ 51 13308
= 13309 289
= 13308 1
+ 12819 13300
+ 1 13312
+ 397 13303
+ 5 13314
= 13315 8
= 13314 1
+ 12819 13299
+ 51 13318
+ 397 13302
+ 51 13320
= 13321 289
= 13320 1
spec 13056 13032 13057
subst 13323 13050 12832 13061 13324
refl 13319
law 13326
subst 13322 13318 12832 13325 13327
spec 12892 13299 12899
subst 13317 13319 12860 13328 13329
refl 13313
law 13331
subst 13316 13312 12860 13330 13332
spec 13063 13300 13064
subst 13311 13313 12861 13333 13334
subst 13311 12861 12834 12862 13335
refl 13307
law 13337
subst 13310 13306 12834 13336 13338
+ 13296 1
+ 51 13062
= 13340 13341
spec 11475 13023 11476
spec 13342 13300 13343
subst 13305 13307 12835 13339 13344
* 51 13293
* 289 13293
+ 13346 13347
* 51 13296
* 9657 13296
+ 13349 13350
= 13351 1
+ 13293 13347
+ 13296 13350
= 13354 13340
= 13350 1
+ 1 12828
+ 13293 13357
+ 5 12845
+ 13296 13359
= 13360 1
+ 13023 13357
+ 51 13362
+ 13027 13359
+ 51 13364
= 13365 289
= 13364 1
+ 12819 13357
+ 1 13368
+ 397 13359
+ 5 13370
= 13371 8
spec 13056 12828 13057
refl 13369
law 13374
subst 13372 13368 13032 13373 13375
spec 13063 13357 13064
subst 13367 13369 13299 13376 13377
refl 13363
law 13379
subst 13366 13362 13299 13378 13380
spec 13342 13357 13343
subst 13361 13363 13300 13381 13382
* 1 13293
+ 13346 13384
* 5 13296
+ 13349 13386
= 13387 1
+ 13293 13384
+ 13296 13386
= 13390 13340
= 13386 1
+ 52 13105
+ 9493 13107
= 13394 1
+ 1 13105
+ 5 13107
= 13397 8
refl 13396
law 13399
subst 13398 13105 12828 13114 13400
+ 1 13107
= 13394 13402
refl 13393
law 13404
subst 13403 52 1 9554 13405
subst 13395 13396 13357 13401 13406
spec 9561 13023 9562
subst 13392 13393 13357 13407 13408
refl 13389
law 13410
subst 13391 13384 13357 13409 13411
+ 1 13386
= 13387 13413
= 13349 1
+ 11600 13146
+ 11600 13148
= 13417 1
+ 51 13146
+ 51 13148
= 13420 289
refl 13419
law 13422
subst 13421 13146 13023 13175 13423
= 13417 13179
refl 13416
law 13426
subst 13425 11600 51 11615 13427
subst 13418 13419 13293 13424 13428
spec 11622 13023 11623
subst 13415 13416 13293 13429 13430
refl 13385
law 13432
subst 13414 13346 13293 13431 13433
subst 13388 13389 13358 13412 13434
spec 9660 13293 13202
subst 13356 13385 13358 13435 13436
subst 13356 13358 13300 13383 13437
refl 13353
law 13439
subst 13355 13347 13300 13438 13440
+ 1 13350
= 13351 13442
refl 13348
law 13444
subst 13443 13346 13293 13431 13445
subst 13352 13353 13301 13441 13446
* 13295 1
+ 55 9658
= 13448 13449
spec 9661 289 9662
spec 13450 13293 13451
subst 13298 13348 13301 13447 13452
subst 13298 13301 12835 13345 13453
* 193 1
s 13455
* 13292 13456
* 13295 12825
= 13458 13448
= 12825 1
+ 13023 51
+ 13027 51
= 13462 1
+ 51 12819
+ 1 13464
spec 10948 12819 10950
+ 12819 51
+ 1 13467
+ 397 51
+ 5 13469
= 13470 8
= 12890 13227
spec 15 12819 1395
spec 13472 51 13473
refl 13468
law 13475
subst 13471 13467 13464 13474 13476
spec 13063 51 13064
subst 13463 13468 13465 13477 13478
subst 13463 13465 13293 13466 13479
s 13023
= 1 13462
+ 13023 0
s 13483
+ 13027 0
s 13485
= 13486 193
add0 13023
law 13488
refl 13484
law 13490
subst 13487 13483 13023 13489 13491
addS 13023 0
law 13493
subst 13463 13484 13481 13492 13494
refl 13461
law 13496
subst 13482 13461 13481 13495 13497
= 12825 193
= 12824 1
* 289 1
* 9657 5
= 13502 1
+ 55 12819
+ 218 397
= 13505 13227
refl 13504
law 13507
subst 13506 55 1 10043 13508
spec 9660 1 13202
subst 13503 13504 13023 13509 13510
= 12824 64
refl 13455
law 13513
subst 13512 193 289 12087 13514
subst 13500 13501 13023 13511 13515
refl 13456
law 13517
subst 13499 13455 13023 13516 13518
subst 13460 13481 13461 13498 13519
subst 13460 13461 13293 13480 13520
refl 13457
law 13522
subst 13459 13456 13293 13521 13523
* 1 12825
= 12826 13525
s 193
= 6413 1
+ 289 51
+ 9657 51
= 13530 1
+ 51 12068
+ 51 12039
= 13533 289
refl 13532
law 13535
subst 13534 12068 289 12070 13536
spec 11474 51 12064
subst 13531 13532 13292 13537 13538
s 289
= 1 13530
+ 289 0
s 13542
+ 9657 0
s 13544
= 13545 193
add0 289
law 13547
refl 13543
law 13549
subst 13546 13542 289 13548 13550
addS 289 0
law 13552
subst 13531 13543 13540 13551 13553
refl 13529
law 13555
subst 13541 13529 13540 13554 13556
= 6413 193
refl 13527
law 13559
subst 13558 193 289 12087 13560
subst 13528 13540 13529 13557 13561
subst 13528 13529 13292 13539 13562
* 13527 13456
refl 13564
law 13565
subst 13526 13527 13292 13563 13566
subst 12827 13457 13294 13524 13567
subst 12827 13294 12835 13454 13568
subst 12827 12835 12838 13291 13569
subst 12822 193 5 12823 13570
mp 12815 12816 13571
intro 13572
mp 12812 1395 13573
intro 13574
gen 13575
mp 196 12805 13576
intro 13577
dne 13578
intro 13579
gen 13580
mp 405 12803 13581
intro 13582
spec 198 1 1395
mp 302 3392 1395
mp 3388 13585 3402
intro 13586
mp 192 13584 13587
intro 13588
gen 13589
mp 396 13583 13590
intro 13591
imp 383 89
all 13593
= 8084 17
imp 13595 89
all 13596
imp 13597 89
imp 13598 89
imp 673 13599
imp 13600 89
imp 13601 89
all 13602
imp 13603 89
* 193 5
spec 373 13605 1395
spec 13604 17 13606
imp 681 89
all 13608
imp 13609 89
spec 13608 1 1395
imp 8091 681
* 438 1
+ 13613 5
= 13614 569
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
imp 5885 13619
imp 13620 89
imp 13621 5894
all 13622
= 376 576
imp 13624 89
all 13625
imp 13626 89
imp 13627 89
imp 242 13628
imp 13629 89
= 576 244
imp 13631 89
all 13632
imp 13633 89
imp 13634 89
imp 242 13635
imp 13636 89
imp 13630 13637
all 13638
all 13639
spec 387 112 1395
spec 13640 17 13641
spec 13623 5 13642
spec 13612 1 13643
mp 383 13644 1395
mp 251 13611 13645
intro 13646
mp 13610 1395 13647
intro 13648
gen 13649
mp 13594 13607 13650
intro 13651
dne 13652
gen 13653
gen 13654
gen 13655
mp 394 13592 13656
intro 13657
mp 382 1395 8230
intro 13659
dne 13660
mp 242 1395 13661
mp 380 1395 1395
intro 13663
intro 13664
mp 382 1395 13665
intro 13666
dne 13667
spec 521 1 1395
= 252 1
= 1 8243
subst 13671 376 127 1395 8254
subst 13670 376 244 8255 13672
mp 245 13669 13673
intro 13674
mp 523 1395 13675
intro 13676
gen 13677
mp 379 13668 13678
intro 13679
dne 13680
mp 248 13662 13681
intro 13682
intro 13683
gen 13684
gen 13685
gen 13686
gen 13687
mp 388 13658 13688
intro 13689
= 362 168
imp 13691 89
all 13692
imp 13693 89
imp 13694 89
imp 360 13695
imp 13696 89
imp 13697 89
all 13698
imp 13699 89
imp 372 13700
all 13701
= 7 168
imp 13703 89
all 13704
imp 13705 89
+ 12806 5
= 13707 0
imp 13708 89
all 13709
imp 13710 89
imp 13711 89
imp 13706 13712
imp 13713 89
imp 13714 89
all 13715
imp 13716 89
ind 372
+ 58 0
= 13719 0
imp 13720 89
all 13721
imp 13722 89
imp 13723 89
imp 293 13724
imp 13725 89
spec 13715 0 1395
mp 293 1395 12005
* 193 0
+ 13729 0
= 13730 0
spec 13721 0 1395
* 6 0
+ 13733 0
= 13734 1
mul0 193
law 13736
add0 13729
law 13738
subst 13735 13729 0 13737 13739
mp 13731 13732 13740
intro 13741
mp 13723 13728 13742
intro 13743
mp 13726 13727 13744
intro 13745
mp 13717 13718 13746
+ 628 5
= 13748 356
imp 13749 89
all 13750
imp 13751 89
imp 13752 89
imp 11106 13753
imp 13754 89
imp 13755 89
all 13756
imp 13757 89
mp 366 1395 1395
intro 13759
intro 13760
mp 368 1395 13761
intro 13762
dne 13763
+ 8292 5
= 13765 618
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
imp 11189 13770
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
= 6 356
imp 13776 89
= 6109 618
imp 13778 89
all 13779
imp 13780 89
+ 628 168
= 13782 356
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
imp 13781 13787
imp 13788 89
spec 13773 6 1395
imp 12038 89
= 6114 5
imp 13792 89
all 13793
imp 13794 89
imp 13791 13795
imp 2774 13796
spec 210 6 1395
spec 13797 356 13798
mp 7415 13799 1395
mp 13777 13800 1395
mp 13781 1395 13801
+ 361 6
= 13803 168
spec 13784 1 1395
+ 625 168
= 13806 1
s 362
s 8276
= 13809 193
refl 13808
law 13811
subst 13810 362 17 1395 13812
addS 361 5
law 13814
subst 13807 13808 168 13813 13815
mp 13804 13805 13816
intro 13817
mp 13786 13802 13818
intro 13819
mp 13789 13790 13820
intro 13821
mp 13775 1395 13822
intro 13823
+ 628 0
= 13825 356
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
imp 9018 13830
imp 13831 89
spec 13773 0 1395
spec 293 112 1395
mp 9018 1395 13834
* 356 193
+ 13836 0
= 13837 168
spec 13827 193 1395
+ 8715 0
= 13840 1
+ 361 356
= 8560 1
+ 64 1
+ 64 168
= 13844 13845
= 1 618
subst 2564 6 356 1395 2566
refl 356
law 13849
subst 13847 356 6 13848 13850
+ 58 6
refl 13852
law 13853
subst 13846 6 356 13851 13854
subst 13843 13803 168 13816 13855
mulS 356 1
law 13857
add0 13836
law 13859
subst 13841 13836 13842 13858 13860
subst 13841 13842 168 13856 13861
mp 13838 13839 13862
intro 13863
mp 13829 13835 13864
intro 13865
mp 13832 13833 13866
intro 13867
mp 13775 1395 13868
intro 13869
mp 13777 13824 13870
intro 13871
dne 13872
mp 13775 1395 13873
intro 13874
gen 13875
mp 365 13764 13876
intro 13877
dne 13878
intro 13879
mp 368 1395 8450
intro 13881
dne 13882
mp 360 13880 13883
mp 13758 1395 13884
intro 13885
gen 13886
mp 371 1395 13887
intro 13888
dne 13889
intro 13890
gen 13891
mp 13702 13747 13892
gen 13893
mp 374 13690 13894
intro 13895
= 8 356
imp 13897 89
all 13898
imp 13899 89
imp 13900 341
imp 302 13901
all 13902
imp 13903 345
imp 13904 89
imp 13905 89
imp 302 13906
imp 13907 89
imp 13908 89
all 13909
imp 13910 89
imp 353 13911
all 13912
= 8 0
imp 13914 89
all 13915
imp 13916 89
imp 13917 341
imp 302 13918
all 13919
imp 13920 200
imp 13921 89
imp 13922 89
imp 302 13923
imp 13924 89
imp 13925 89
all 13926
imp 13927 89
ind 353
= 59 168
imp 13930 89
all 13931
imp 13932 89
imp 13917 13933
imp 302 13934
all 13935
imp 102 89
imp 13936 13937
imp 13938 89
imp 13939 89
imp 293 13940
imp 13941 89
spec 13926 193 1395
= 289 0
imp 13944 89
all 13945
imp 13946 89
spec 181 0 1395
spec 2552 1 2553
spec 2551 0 13949
mp 302 13950 1395
mp 13917 13951 1395
mp 13947 13948 13952
intro 13953
dne 13954
intro 13955
intro 13956
gen 13957
mp 13936 1395 13958
mp 102 13959 8066
intro 13960
mp 13939 13728 13961
intro 13962
mp 13942 13943 13963
intro 13964
mp 13928 13929 13965
= 8 618
imp 13967 89
all 13968
imp 13969 89
imp 13970 341
imp 302 13971
all 13972
imp 692 89
imp 13973 13974
imp 13975 89
imp 13976 89
imp 302 13977
imp 13978 89
imp 13979 89
all 13980
imp 13981 89
* 5 168
= 289 13983
imp 13984 89
all 13985
imp 13986 89
* 17 356
= 59 13988
imp 13989 89
all 13990
imp 13991 89
imp 13900 13992
imp 302 13993
all 13994
= 113 13983
imp 13996 89
all 13997
imp 13998 89
imp 13999 89
imp 13995 14000
imp 14001 89
imp 14002 89
imp 13987 14003
imp 14004 89
spec 13980 13269 1395
= 289 168
imp 14007 89
all 14008
imp 14009 89
spec 308 6 3530
mp 302 14011 1395
spec 293 5 1395
mp 14010 14012 14013
mp 13987 1395 14014
imp 2564 89
= 70 112
imp 14017 89
all 14018
imp 14019 89
= 70 148
imp 14021 89
all 14022
imp 14023 89
imp 14020 14024
spec 322 1 1395
spec 321 5 14026
spec 14025 168 14027
imp 421 473
imp 302 14029
spec 14030 1 1395
mp 302 14031 1395
spec 324 17 11308
spec 209 168 8808
mp 13900 14034 1395
mp 14016 14035 1395
mp 360 14033 14036
mp 337 14032 14037
mp 341 14028 14038
mp 13992 1395 14039
intro 14040
= 64 13983
spec 13990 5 1395
= 5751 13988
subst 3399 1 168 1395 3401
* 1 356
= 361 14046
spec 66 168 1395
spec 14047 5 14048
subst 14044 168 1 14045 14049
mp 14042 14043 14050
intro 14051
mp 13992 1395 14052
intro 14053
mp 14016 14041 14054
intro 14055
dne 14056
intro 14057
intro 14058
gen 14059
mp 13995 1395 14060
= 8 13983
imp 14062 89
all 14063
imp 14064 89
spec 5649 1 5650
spec 8967 13269 14066
mp 121 14067 1395
spec 332 1 1395
spec 331 6 14069
mp 14010 14070 14013
mp 14065 14068 14071
mp 13999 14061 14072
intro 14073
mp 14002 14015 14074
intro 14075
mp 14005 14006 14076
intro 14077
intro 14078
mp 121 1395 1395
intro 14080
intro 14081
mp 346 1395 14082
intro 14083
dne 14084
mp 121 14079 14085
intro 14086
mp 344 1395 1395
intro 14088
intro 14089
mp 346 1395 14090
intro 14091
dne 14092
mp 344 14087 14093
intro 14094
mp 347 1395 1395
intro 14096
intro 14097
mp 349 1395 14098
intro 14099
dne 14100
mp 347 14095 14101
intro 14102
mp 349 1395 7381
intro 14104
dne 14105
mp 302 14103 14106
intro 14107
mp 350 14108 1395
mp 13982 1395 14109
intro 14110
gen 14111
mp 352 1395 14112
intro 14113
dne 14114
intro 14115
gen 14116
mp 13913 13966 14117
gen 14118
mp 355 13896 14119
intro 14120
+ 9496 1
= 14122 69
imp 14123 89
all 14124
imp 14125 89
= 25 9496
imp 14127 89
all 14128
imp 14129 89
= 113 10317
imp 14131 89
all 14132
imp 14133 89
+ 10317 1
= 14135 5
imp 14136 89
all 14137
imp 14138 89
imp 14139 121
imp 14134 14140
spec 8968 9493 8969
spec 14141 59 14142
= 5 9493
spec 8815 9493 8816
= 1 9496
refl 9493
law 14147
subst 14146 9493 5 4122 14148
mp 14144 14145 14149
mp 14130 14143 14150
= 14135 148
imp 14152 89
all 14153
imp 14154 89
imp 302 14155
imp 1941 14156
= 147 3653
imp 14158 89
all 14159
imp 14160 89
imp 108 14161
imp 9010 14162
all 14163
* 252 17
+ 14165 1
= 14166 148
imp 14167 89
all 14168
imp 14169 89
imp 108 14170
imp 2956 14171
all 14172
all 14173
spec 157 5 1395
spec 14174 5 14175
spec 14164 51 14176
spec 14157 1 14177
mp 1878 14178 2036
mp 302 14179 1395
mp 14126 14151 14180
intro 14181
gen 14182
gen 14183
mp 333 14121 14184
intro 14185
+ 4416 1
= 14187 12039
imp 14188 89
all 14189
imp 14190 89
= 4471 18
imp 14192 89
all 14193
imp 14194 89
imp 14195 1977
all 14196
spec 166 5 1395
spec 14197 1 14198
spec 164 51 14199
= 169 12039
imp 14201 89
all 14202
imp 14203 89
= 14187 168
imp 14205 89
all 14206
imp 14207 89
+ 4421 1
= 14209 356
imp 14210 89
all 14211
imp 14212 89
= 14209 5
imp 14214 89
all 14215
imp 14216 89
imp 2774 14217
imp 14213 14218
+ 4458 1
= 14220 17
imp 14221 89
all 14222
imp 14223 89
= 14220 5
imp 14225 89
all 14226
imp 14227 89
imp 108 14228
imp 14224 14229
all 14230
spec 125 12039 1395
spec 14231 6 14232
spec 14219 12068 14233
= 12039 6
imp 12042 14217
spec 110 12039 1395
spec 14236 6 14237
subst 2564 6 9657 12057 2566
subst 12042 9657 6 14239 12040
mp 14235 14238 14240
mp 14208 14234 14241
= 7 12039
imp 14243 89
all 14244
imp 14245 89
= 722 168
imp 14247 89
all 14248
imp 14249 89
imp 186 2774
imp 14250 14251
spec 3157 193 3158
spec 14252 12068 14253
mp 173 14254 1395
= 193 12068
imp 12067 186
spec 110 193 1395
spec 14257 12068 14258
subst 12071 12068 289 12070 12085
subst 12067 289 12068 14260 12087
mp 14256 14259 14261
mp 14246 14255 14262
mp 14204 14242 14263
mp 14191 14200 14264
intro 14265
gen 14266
gen 14267
mp 326 14186 14268
intro 14269
= 3564 406
imp 14271 89
all 14272
imp 14273 89
* 112 64
= 14275 69
spec 14272 64 1395
* 127 10136
= 14278 1
* 311 5
* 3653 17
= 14281 5751
refl 14280
law 14283
subst 14282 311 17 1395 14284
= 1 14281
spec 4332 5 4339
subst 14286 14280 14275 14287 14284
subst 14279 14280 69 14285 14288
mp 14276 14277 14289
intro 14290
mp 14274 1395 14291
intro 14292
gen 14293
mp 314 1395 14294
intro 14295
dne 14296
intro 14297
gen 14298
gen 14299
gen 14300
mp 323 14270 14301
intro 14302
+ 11600 1
= 14304 69
imp 14305 89
all 14306
imp 14307 89
= 289 11600
imp 14309 89
all 14310
imp 14311 89
= 14304 5
imp 14313 89
all 14314
imp 14315 89
imp 14316 302
imp 14312 14317
spec 2552 11600 2553
spec 14318 59 14319
= 51 11600
= 51 1
imp 14322 302
spec 110 51 1395
spec 14323 11600 14324
= 1 11600
refl 11600
law 14327
subst 14326 11600 51 11615 14328
mp 14321 14325 14329
mp 14312 14320 14330
= 14304 148
imp 14332 89
all 14333
imp 14334 89
imp 302 14335
imp 550 14336
= 9029 3653
imp 14338 89
all 14339
imp 14340 89
imp 108 14341
imp 417 14342
all 14343
spec 9044 5 9045
spec 14344 51 14345
spec 14337 1 14346
mp 298 14347 1395
mp 302 14348 1395
mp 14308 14331 14349
intro 14350
intro 14351
gen 14352
gen 14353
mp 310 14303 14354
intro 14355
imp 97 293
spec 175 0 1395
spec 14357 1 14358
mp 97 14359 2126
gen 14360
mp 294 14356 14361
intro 14362
= 51 225
imp 14364 89
all 14365
imp 14366 89
imp 14367 89
imp 223 14368
imp 14369 89
= 51 244
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
imp 242 14375
imp 14376 89
s 4315
+ 14378 1
= 14379 258
imp 14380 89
all 14381
imp 14382 89
+ 263 4315
= 51 14384
imp 14385 89
all 14386
imp 14387 89
imp 14388 89
imp 14383 14389
imp 14390 89
imp 14377 14391
imp 236 14392
all 14393
all 14394
imp 14370 89
imp 14395 14396
imp 14397 89
imp 14398 89
imp 14370 14399
imp 14400 89
imp 14401 89
all 14402
imp 14403 89
spec 285 51 1395
s 11600
= 217 14406
imp 14407 89
all 14408
imp 14409 89
* 1 14406
+ 14411 51
= 51 14412
imp 14413 89
all 14414
imp 14415 89
imp 14416 89
imp 14410 14417
imp 14418 89
* 168 51
s 14420
= 7 14421
imp 14422 89
all 14423
imp 14424 89
* 1 14421
+ 14426 5
= 51 14427
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
imp 14425 14432
imp 14433 89
s 10112
+ 14435 1
* 256 51
s 14437
= 14436 14438
imp 14439 89
all 14440
imp 14441 89
* 1 14438
+ 14443 10112
= 51 14444
imp 14445 89
all 14446
imp 14447 89
imp 14448 89
imp 14442 14449
imp 14450 89
imp 14434 14451
imp 236 14452
all 14453
all 14454
imp 14419 89
imp 14455 14456
imp 14457 89
imp 14458 89
imp 14419 14459
imp 14460 89
spec 14402 51 1395
+ 216 0
= 14463 14406
spec 14408 0 1395
= 14463 1
+ 51 51
= 1 14406
= 14406 1
= 1 14467
= 14467 1
+ 51 0
s 14472
= 14473 193
add0 51
law 14475
refl 14473
law 14477
subst 14474 14472 51 14476 14478
addS 51 0
law 14480
subst 14471 14473 216 14479 14481
refl 14467
law 14483
subst 14470 14467 216 14482 14484
= 14406 193
refl 14406
law 14487
subst 14486 11600 51 11615 14488
subst 14469 216 14467 14485 14489
subst 14468 14406 14467 14490 14488
+ 14467 0
add0 14467
law 14493
= 14463 12073
refl 14463
law 14496
subst 14495 216 14467 14485 14497
subst 14466 14492 14467 14494 14498
subst 14466 14467 14406 14491 14499
mp 14464 14465 14500
intro 14501
mp 14410 1395 14502
* 0 14406
+ 14504 51
= 51 14505
spec 14414 0 1395
= 1 14505
= 14505 1
+ 0 51
spec 3 51 1395
= 14505 12068
= 14504 1
* 0 14467
spec 49 14467 1395
= 14504 48
refl 14504
law 14517
subst 14516 14406 14467 14490 14518
subst 14513 14514 0 14515 14519
refl 14505
law 14521
subst 14512 14504 0 14520 14522
subst 14509 14510 51 14511 14523
subst 14508 14505 51 14524 14522
mp 14506 14507 14525
intro 14526
mp 14416 14503 14527
intro 14528
mp 14419 1395 14529
mp 14455 1395 7465
mp 14419 14531 14529
intro 14532
mp 14458 14530 14533
intro 14534
mp 14461 14462 14535
intro 14536
mp 14404 14405 14537
intro 14538
gen 14539
mp 288 14363 14540
intro 14541
spec 3157 1 3158
spec 2787 5 14543
spec 6398 1 6399
mp 108 14545 1395
mp 187 14546 1395
mp 186 14544 14547
mp 204 14548 1395
mp 3147 3148 14549
intro 14550
dne 14551
intro 14552
intro 14553
gen 14554
gen 14555
mp 215 14542 14556
intro 14557
mp 192 13584 1395
= 619 112
imp 14560 89
all 14561
imp 14562 89
spec 14561 1 1395
+ 618 5
= 14565 1
= 1 133
refl 135
law 14568
subst 14567 135 17 1395 14569
subst 3162 17 135 14570 3172
= 14565 128
+ 51 4417
+ 112 193
+ 127 6
= 1 14575
= 14575 1
+ 127 9657
= 14578 1
+ 51 4470
= 14580 289
spec 9887 1 9888
refl 4449
law 14583
subst 14581 113 4417 14582 14584
+ 127 289
+ 51 128
= 14586 14587
spec 9899 51 9900
spec 14588 1 14589
subst 14579 4449 14573 14585 14590
= 14575 128
refl 14574
law 14593
subst 14592 193 289 12087 14594
subst 14577 4448 14573 14591 14595
subst 14576 14574 14573 14596 14594
+ 4390 1
+ 4446 5
= 14599 1
+ 4446 1
= 14601 14587
spec 11475 112 11476
spec 14602 1 14603
subst 14600 4449 14573 14585 14604
= 14565 13
refl 722
law 14607
subst 14606 356 4390 10491 14608
subst 14566 14598 14573 14605 14609
subst 14566 14573 14574 14597 14610
subst 14572 193 5 12823 14611
subst 14566 135 17 14571 14612
mp 2782 14564 14613
intro 14614
mp 14563 1395 14615
intro 14616
gen 14617
mp 196 14559 14618
intro 14619
dne 14620
mp 2785 1395 14621
intro 14622
= 112 113
subst 14624 0 1 3402 4161
subst 5521 25 5 1395 14625
mp 37 1395 14626
intro 14627
dne 14628
mp 2785 1395 14629
intro 14630
mp 192 14623 14631
intro 14632
dne 14633
mp 2785 1395 14634
intro 14635
gen 14636
mp 107 1395 14637
intro 14638
dne 14639
intro 14640
intro 14641
gen 14642
gen 14643
mp 211 14558 14644
intro 14645
= 8 168
imp 14647 89
all 14648
imp 14649 89
imp 894 14650
all 14651
imp 206 14652
all 14653
imp 97 89
imp 14655 13917
all 14656
ind 206
mp 97 1395 2126
intro 14659
dne 14660
intro 14661
gen 14662
mp 14657 14658 14663
= 25 356
imp 14665 89
all 14666
imp 14667 89
spec 175 1 1395
spec 174 17 14669
imp 13974 421
spec 14671 1 1395
mp 121 2952 1395
subst 2929 193 5 12823 14673
mp 2785 1395 14674
intro 14675
mp 345 14672 14676
mp 337 14670 14677
subst 13970 193 5 12823 14678
mp 14668 1395 14679
intro 14680
gen 14681
mp 196 14559 14682
intro 14683
dne 14684
mp 14650 1395 14685
intro 14686
spec 97 6 1395
subst 13900 0 1 3402 14688
mp 14650 1395 14689
intro 14690
mp 192 14687 14691
intro 14692
dne 14693
intro 14694
gen 14695
intro 14696
gen 14697
mp 14654 14664 14698
mp 207 14646 14699
intro 14700
= 193 0
imp 14702 89
= 6 193
imp 14704 89
all 14705
imp 14706 89
imp 14703 14707
imp 198 14708
all 14709
= 0 0
imp 14711 89
= 0 193
imp 14713 89
all 14714
imp 14715 89
imp 14712 14716
ind 198
mp 14711 1395 5666
intro 14719
dne 14720
intro 14721
mp 14717 14718 14722
= 193 193
spec 14705 1 1395
refl 193
law 14726
mp 14724 14725 14727
intro 14728
intro 14729
intro 14730
gen 14731
mp 14710 14723 14732
mp 199 14701 14733
intro 14734
mp 186 14544 1395
spec 110 1 1395
spec 109 5 14737
subst 2049 5 1 1395 2124
mp 3399 14738 14739
mp 204 14736 14740
mp 3147 3148 14741
intro 14742
intro 14743
gen 14744
gen 14745
mp 190 14735 14746
intro 14747
nz 1
law 14749
+ 5 193
= 14751 12043
+ 1 6
= 14753 12073
= 6 0
imp 14754 14755
+ 1 168
= 14757 13
= 168 5
imp 14758 14759
all 14760
spec 46 193 1395
spec 14761 0 14762
spec 14756 5 14763
+ 17 6
= 14765 1
= 1 4154
refl 12043
law 14768
subst 14767 12043 5 12047 14769
subst 12023 5 12043 14770 1395
+ 17 9657
= 14772 1
+ 17 289
= 14774 12032
spec 9741 51 9742
spec 14775 1 14776
subst 14773 10947 12020 12030 14777
= 14765 25
refl 14751
law 14780
subst 14779 193 289 12087 14781
subst 14766 10946 12020 14778 14782
subst 14766 12020 7 12062 14783
subst 14766 7 12043 14771 14784
mp 14752 14764 14785
mp 14702 14750 14786
mp 89 1395 14787
intro 14788
gen 14789
mp 179 1395 14790
intro 14791
dne 14792
intro 14793
gen 14794
mp 182 14748 14795
intro 14796
spec 14248 1 1395
+ 356 5
= 14799 193
= 1 135
refl 25
law 14802
subst 14801 25 5 1395 14803
subst 2049 5 25 14804 2124
= 14799 1
+ 51 42
s 25
s 135
= 1 14809
= 14809 1
+ 42 51
+ 5 112
+ 14813 51
= 14814 1
+ 1 4388
spec 10948 17 10950
+ 1 4416
+ 5 4421
= 14819 8
refl 14818
law 14821
subst 14820 4416 4388 4420 14822
+ 14813 1
= 14824 9739
spec 22 17 9442
spec 14825 51 14826
subst 14815 14818 14816 14823 14827
subst 14815 14816 14807 14817 14828
s 42
= 1 14814
+ 42 0
s 14832
+ 14813 0
s 14834
= 14835 193
add0 42
law 14837
refl 14833
law 14839
subst 14836 14832 42 14838 14840
addS 42 0
law 14842
subst 14815 14833 14830 14841 14843
refl 14812
law 14845
subst 14831 14812 14830 14844 14846
= 14809 193
spec 4418 1 4419
refl 14808
law 14850
subst 14848 25 42 14849 14851
subst 14811 14830 14812 14847 14852
subst 14811 14812 14807 14829 14853
subst 14810 14808 14807 14854 14851
+ 4390 5
= 14856 1
+ 51 135
= 14858 289
refl 12032
law 14860
subst 14859 25 42 14849 14861
= 14598 4449
spec 11475 17 11476
spec 14863 1 14864
subst 14857 12032 14807 14862 14865
= 14799 13
refl 169
law 14868
subst 14867 168 4388 4436 14869
subst 14806 12031 14807 14866 14870
subst 14806 14807 14808 14855 14871
subst 14800 25 5 14805 14872
mp 170 14798 14873
intro 14874
mp 14250 1395 14875
intro 14876
gen 14877
mp 107 1395 14878
intro 14879
dne 14880
intro 14881
gen 14882
gen 14883
mp 176 14797 14884
intro 14885
spec 130 1 1395
+ 113 5
= 14888 18
= 4471 113
= 4470 112
imp 14890 14891
= 6948 8
= 6947 5
imp 14893 14894
all 14895
spec 40 113 1395
spec 14896 17 14897
spec 14892 5 14898
+ 4470 17
= 14900 1
+ 1 14813
+ 133 5
= 1 14903
= 14903 1
+ 4383 5
= 14906 1
+ 5 4417
spec 32 112 9757
+ 17 4470
= 14910 25
refl 9739
law 14912
subst 14911 113 4417 14582 14913
+ 4383 1
+ 17 128
= 14915 14916
spec 9399 112 9400
spec 14917 1 14918
subst 14907 9739 14908 14914 14919
subst 14907 14908 14902 14909 14920
= 14903 13
spec 9887 5 9888
refl 159
law 14924
subst 14922 135 14813 14923 14925
subst 14905 14824 14902 14921 14926
subst 14904 159 14902 14927 14925
+ 4417 5
+ 5 127
+ 14930 17
= 14931 1
+ 1 135
+ 5 133
= 14934 8
refl 14933
law 14936
subst 14935 135 14813 14923 14937
+ 14930 1
= 14939 4452
spec 22 112 9442
spec 14940 5 14941
subst 14932 14933 14902 14938 14942
= 14900 42
refl 14888
law 14945
subst 14944 113 4417 14582 14946
subst 14901 14929 14902 14943 14947
subst 14901 14902 159 14928 14948
subst 14901 159 18 1395 14949
mp 14889 14899 14950
mp 114 14887 14951
intro 14952
mp 132 1395 14953
intro 14954
gen 14955
mp 162 1395 14956
intro 14957
dne 14958
intro 14959
gen 14960
gen 14961
gen 14962
mp 167 14886 14963
intro 14964
+ 1163 1
= 14966 146
imp 14967 89
all 14968
imp 14969 89
+ 4233 1
= 14971 1163
imp 14972 89
all 14973
imp 14974 89
+ 10112 3564
+ 1163 14976
= 14977 146
spec 14973 14976 1395
+ 5920 64
+ 4233 14980
= 14981 1113
= 1 9286
refl 532
law 14984
subst 14983 532 127 1395 14985
subst 8245 127 532 14986 8247
* 9286 5
+ 5920 14988
+ 4233 14989
* 9286 1
= 14990 14991
= 1 4470
refl 113
law 14994
subst 14993 113 17 1395 14995
subst 3162 17 113 14996 3172
= 14990 1
+ 10112 854
+ 3509 14999
+ 64 15000
* 532 113
* 9286 4470
= 1 15003
= 15003 1
+ 5 252
* 15006 4417
+ 17 569
* 15008 14930
= 15009 1
+ 64 10112
+ 3509 854
+ 15011 15012
+ 10136 5920
+ 992 5828
+ 15014 15015
= 15016 1
+ 10112 15012
+ 64 15018
+ 5920 15015
+ 10136 15020
= 15021 10154
+ 5920 9369
+ 992 11460
= 15023 15024
spec 12494 3509 12495
spec 15025 854 15026
refl 15019
law 15028
subst 15022 15018 15000 15027 15029
+ 15014 1
+ 10136 11460
= 15031 15032
spec 10264 10112 10265
spec 15033 15012 15034
subst 15017 15019 15001 15030 15035
* 5 4417
* 252 4417
+ 15037 15038
* 17 14930
* 569 14930
+ 15040 15041
= 15042 1
+ 15011 15038
+ 15014 15041
= 15045 15031
= 15041 1
+ 3569 1163
+ 9964 4233
= 15049 1
+ 3509 1163
+ 992 4233
= 15052 9369
spec 9971 112 9972
refl 15051
law 15055
subst 15053 1163 854 15054 15056
+ 1 4233
= 15049 15058
refl 15048
law 15060
subst 15059 3569 3509 9973 15061
subst 15050 15051 15012 15057 15062
* 569 8
+ 9964 9970
= 15064 15065
* 576 8
* 576 5
+ 15068 12638
= 15067 15069
all 15070
spec 74 252 1395
spec 15071 1 15072
spec 15066 112 15073
subst 15047 15048 15012 15063 15074
refl 15044
law 15076
subst 15046 15038 15012 15075 15077
+ 1 15041
= 15042 15079
= 15040 1
+ 59 10112
+ 69 5920
= 15083 12331
refl 15082
law 15085
subst 15084 59 64 11520 15086
spec 9510 1 9511
spec 72 112 15088
subst 15081 15082 15011 15087 15089
refl 15039
law 15091
subst 15080 15037 15011 15090 15092
subst 15043 15044 15013 15078 15093
* 15008 1
+ 70 9970
= 15095 15096
* 135 1
+ 311 59
= 15098 15099
all 15100
spec 80 5 1395
spec 15101 252 15102
spec 15097 4417 15103
subst 15010 15039 15013 15094 15104
subst 15010 15013 15001 15036 15105
* 15006 113
* 15008 4470
= 15108 15095
refl 15107
law 15110
subst 15109 113 4417 14582 15111
* 1 4470
= 15003 15113
spec 9602 5 9603
refl 15002
law 15116
subst 15114 532 15006 15115 15117
subst 15005 15107 15007 15112 15118
subst 15005 15007 15001 15106 15119
subst 15004 15002 15001 15120 15117
+ 3509 10112
+ 64 15122
+ 854 15123
+ 992 5920
+ 10136 15125
+ 5828 15126
= 15127 1
+ 854 15122
+ 64 15129
+ 5828 15125
+ 10136 15131
= 15132 10154
= 15131 1
+ 854 10112
+ 3509 15135
+ 5828 5920
+ 992 15137
= 15138 9369
+ 5828 1
+ 1 5828
= 15140 15141
spec 15 854 1395
spec 15142 10112 15143
refl 15136
law 15145
subst 15139 15135 14999 15144 15146
+ 5828 9369
+ 992 15140
= 15148 15149
+ 5855 8
+ 5855 1
+ 5 15152
= 15151 15153
all 15154
spec 34 854 1395
spec 15155 3509 15156
spec 15150 10112 15157
subst 15134 15136 15000 15147 15158
refl 15130
law 15160
subst 15133 15129 15000 15159 15161
+ 5828 10154
+ 10136 15140
= 15163 15164
spec 15155 64 15156
spec 15165 15122 15166
subst 15128 15130 15001 15162 15167
* 532 1
+ 10112 15169
+ 854 15170
+ 5828 14989
= 15172 15140
= 14989 1
+ 64 3509
+ 10112 15175
+ 10136 992
+ 5920 15177
= 15178 1
+ 10112 3509
+ 64 15180
+ 5920 992
+ 10136 15182
= 15183 10154
spec 12332 3509 12333
refl 15181
law 15186
subst 15184 15180 15122 15185 15187
+ 5920 10154
= 15189 15032
spec 12494 64 12495
spec 15190 3509 15191
subst 15179 15181 15123 15188 15192
= 14989 11460
= 14988 1
* 15006 1
* 15008 5
= 15197 1
+ 59 3569
+ 69 9964
= 15200 1
+ 64 3569
+ 10136 9964
= 15203 10154
refl 15202
law 15205
subst 15204 3569 3509 9973 15206
= 15200 9977
refl 15199
law 15209
subst 15208 59 64 11520 15210
subst 15201 15202 15175 15207 15211
spec 15097 1 15103
subst 15198 15199 15175 15212 15213
= 14988 64
refl 15169
law 15216
subst 15215 532 15006 15115 15217
subst 15195 15196 15175 15214 15218
refl 15170
law 15220
subst 15194 15169 15175 15219 15221
subst 15174 15176 15123 15193 15222
refl 15171
law 15224
subst 15173 15170 15123 15223 15225
+ 1 14989
= 14990 15227
+ 1163 15170
refl 15229
law 15230
subst 15228 1163 854 15054 15231
subst 14998 15171 15124 15226 15232
subst 14998 15124 15001 15168 15233
subst 14998 15001 15002 15121 15234
subst 14992 113 17 14997 15235
subst 14982 532 127 14987 15236
mp 14978 14979 15237
intro 15238
mp 14975 1395 15239
intro 15240
gen 15241
mp 116 1395 15242
intro 15243
dne 15244
mp 14970 1395 15245
intro 15246
gen 15247
mp 131 1395 15248
intro 15249
dne 15250
intro 15251
intro 15252
gen 15253
gen 15254
gen 15255
gen 15256
mp 158 14965 15257
intro 15258
+ 4380 1
= 15260 133
imp 15261 89
all 15262
imp 15263 89
+ 1166 1
= 15265 4380
imp 15266 89
all 15267
imp 15268 89
+ 4380 8
= 15270 133
spec 15267 8 1395
+ 1166 18
= 15273 4417
+ 9286 1
= 15273 15275
= 15273 1
+ 5 4443
+ 1 15278
+ 532 113
+ 9286 4470
= 1 15281
= 15281 1
+ 15006 4417
+ 15008 14930
= 15285 1
+ 1 4443
+ 5 15287
spec 32 4443 9757
+ 252 4417
+ 5 15290
+ 569 14930
+ 17 15292
= 15293 25
= 15292 1
+ 1 4380
+ 5 1166
= 15297 8
spec 9602 112 9603
refl 15296
law 15300
subst 15298 4380 4443 15299 15301
+ 576 8
+ 5 1482
= 15303 15304
all 15305
spec 34 252 1395
spec 15306 1 15307
spec 4408 112 15308
subst 15295 15296 15287 15302 15309
refl 15291
law 15311
subst 15294 15290 15287 15310 15312
+ 15008 1
+ 17 1341
= 15314 15315
spec 9399 252 9400
spec 15316 4417 15317
subst 15286 15291 15288 15313 15318
subst 15286 15288 15279 15289 15319
+ 15006 113
+ 15008 4470
= 15322 15314
refl 15321
law 15324
subst 15323 113 4417 14582 15325
+ 1 4470
= 15281 15327
refl 15280
law 15329
subst 15328 532 15006 15115 15330
subst 15283 15321 15284 15326 15331
subst 15283 15284 15279 15320 15332
subst 15282 15280 15279 15333 15330
+ 4443 13
+ 127 569
+ 15336 9451
= 15337 1
+ 1 15006
+ 112 15339
+ 5 15008
+ 127 15341
= 15342 1
+ 112 15006
+ 1 15344
+ 127 15008
+ 5 15346
= 15347 8
+ 127 25
= 15349 14916
spec 9899 5 9900
spec 15350 252 15351
refl 15345
law 15353
subst 15348 15344 15278 15352 15354
spec 4453 15006 9907
subst 15343 15345 15279 15355 15356
+ 252 13
+ 112 15358
+ 569 9451
+ 127 15360
= 15361 128
= 15360 1
+ 1 532
+ 5 9286
= 15365 8
refl 15364
law 15367
subst 15366 532 15006 15115 15368
spec 4408 5 15308
subst 15363 15364 15339 15369 15370
refl 15359
law 15372
subst 15362 15358 15339 15371 15373
+ 15336 1
+ 127 1341
= 15375 15376
+ 532 1
= 15378 9896
all 15379
spec 23 112 1395
spec 15380 252 15381
spec 15377 13 15382
subst 15338 15359 15340 15374 15383
subst 15338 15340 15279 15357 15384
+ 4443 8
+ 15336 18
= 15387 15375
refl 15386
law 15389
subst 15388 8 13 9699 15390
+ 1 18
= 15273 15392
refl 15270
law 15394
subst 15393 4380 4443 15299 15395
subst 15277 15386 15335 15391 15396
subst 15277 15335 15279 15385 15397
subst 15277 15279 15280 15334 15398
subst 15276 113 17 14997 15399
subst 15274 532 127 14987 15400
mp 15271 15272 15401
intro 15402
mp 15269 1395 15403
intro 15404
gen 15405
mp 116 1395 15406
intro 15407
dne 15408
mp 15264 1395 15409
intro 15410
gen 15411
mp 131 1395 15412
intro 15413
dne 15414
intro 15415
intro 15416
gen 15417
gen 15418
gen 15419
gen 15420
mp 145 15259 15421
intro 15422
= 4451 17
spec 2954 8 1395
+ 252 18
= 15426 1
= 15426 13
= 1 6947
subst 15429 4470 112 1395 7061
refl 112
law 15431
subst 11267 112 4470 15430 15432
+ 1 14930
+ 6947 5
= 1 15435
= 15435 1
+ 7229 5
= 15438 1
+ 5 8278
spec 32 127 9757
+ 17 532
= 15442 25
spec 4397 1 4398
refl 4452
law 15445
subst 15443 128 8278 15444 15446
+ 7229 1
+ 17 1285
= 15448 15449
spec 9399 127 9400
spec 15450 1 15451
subst 15439 4452 15440 15447 15452
subst 15439 15440 15434 15441 15453
= 15435 13
spec 4397 5 4398
refl 4471
law 15457
subst 15455 4470 14930 15456 15458
subst 15437 14939 15434 15454 15459
subst 15436 4471 15434 15460 15458
+ 127 13
+ 252 9451
= 15463 1
+ 5 6947
= 15465 8
refl 15327
law 15467
subst 15466 4470 14930 15456 15468
spec 4409 1 4410
spec 9898 5 15470
subst 15464 15327 15434 15469 15471
= 15426 1285
refl 4451
law 15474
subst 15473 8 13 9699 15475
subst 15427 15462 15434 15472 15476
subst 15427 15434 4471 15461 15477
subst 15428 4470 112 15433 15478
subst 15427 113 17 14997 15479
mp 15424 15425 15480
intro 15481
mp 2956 1395 15482
intro 15483
gen 15484
mp 116 1395 15485
intro 15486
dne 15487
mp 1977 1395 15488
intro 15489
gen 15490
mp 116 1395 15491
intro 15492
dne 15493
intro 15494
intro 15495
gen 15496
gen 15497
gen 15498
mp 126 15423 15499
intro 15500
= 12043 1
spec 106 0 1395
= 4154 1
subst 15504 5 1 1395 12047
mp 15502 15503 15505
intro 15506
intro 15507
gen 15508
gen 15509
mp 111 15501 15510
intro 15511
= 12068 193
spec 100 51 1395
= 1 6
subst 15515 193 289 12087 14727
subst 12072 289 193 15516 12070
mp 15513 15514 15517
intro 15518
gen 15519
mp 103 15512 15520
intro 15521
spec 95 1 1395
spec 3 1 1395
mp 3 15523 15524
intro 15525
gen 15526
mp 98 15522 15527
intro 15528
= 12073 1
spec 90 0 1395
mp 15530 15531 12077
intro 15532
gen 15533
mp 93 15529 15534
intro 15535
* 69 193
* 5 193
* 17 15538
= 15537 15539
imp 84 15540
all 15541
* 59 0
* 1 0
* 5 15544
= 15543 15545
ind 84
* 69 0
= 15548 1
* 5 0
= 5680 70
= 1 15550
mul0 1
law 15553
refl 15544
law 15555
subst 15552 15544 0 15554 15556
refl 15550
law 15558
subst 15551 0 15544 15557 15559
= 1 5680
mul0 5
law 15562
subst 15561 15550 0 15563 15559
subst 3388 15550 15545 15560 15564
mul0 59
law 15566
subst 15549 0 15545 15565 15567
mp 15546 15547 15568
* 406 6
= 15570 1
+ 82 69
* 406 5
+ 15573 406
= 15574 1
+ 83 69
+ 12745 406
= 15577 1
+ 59 5
* 17 15579
+ 69 17
* 112 15581
= 15582 311
* 17 6
= 1 15584
mulS 5 1
law 15586
refl 15538
law 15588
subst 15585 15538 15579 15587 15589
refl 15580
law 15591
subst 15583 15579 15538 15590 15592
= 1 15582
+ 69 1
* 112 15595
+ 12745 311
= 15596 15597
spec 10330 59 10331
spec 15598 5 15599
subst 15594 15580 15576 15600 15592
subst 15578 15580 15539 15593 15601
= 15574 11825
refl 15572
law 15604
subst 15603 82 83 1395 15605
subst 15575 15576 15539 15602 15606
mulS 69 1
law 15608
subst 15571 15572 15539 15607 15609
intro 15610
gen 15611
mp 15542 15569 15612
gen 15613
gen 15614
mp 87 15536 15615
intro 15616
+ 112 17
* 15618 5
= 15619 1
* 1 18
* 5 15618
= 15622 1
+ 5751 64
+ 10112 10136
= 15625 1
+ 70 64
+ 148 10136
= 15628 5628
spec 66 1 1395
spec 65 5 15630
refl 15627
law 15632
subst 15629 64 59 15631 15633
+ 1 10136
= 15625 15635
spec 65 17 15630
refl 15624
law 15638
subst 15636 5751 70 15637 15639
subst 15626 15627 77 15634 15640
* 5 113
+ 10112 59
= 15642 15643
spec 73 17 9546
spec 15644 5 15645
subst 15623 15624 77 15641 15646
* 15618 1
* 1 15618
= 15648 15649
spec 66 18 1395
spec 15650 1 15651
subst 15620 15621 77 15647 15652
gen 15653
gen 15654
gen 15655
mp 81 15617 15656
intro 15657
* 17 14751
* 17 193
+ 69 15660
= 15659 15661
imp 72 15662
all 15663
* 5 12073
+ 59 15550
= 15665 15666
ind 72
* 17 12043
= 15669 1
= 69 1
+ 59 0
+ 69 0
= 15673 15595
refl 15672
law 15675
subst 15674 0 15550 15564 15676
= 1 15673
add0 59
law 15679
subst 15678 15672 59 15680 15676
subst 15671 15672 15666 15677 15681
= 15669 70
refl 15665
law 15684
subst 15683 12073 1 12077 15685
subst 15670 59 15666 15682 15686
mp 15667 15668 15687
* 112 14765
= 15689 1
* 17 9
s 18
* 112 15692
= 15693 1
+ 68 17
* 112 18
+ 15696 112
= 15697 1
+ 71 17
+ 406 148
+ 15700 112
= 15701 1
+ 70 17
+ 69 15703
+ 148 112
+ 406 15705
+ 406 1
= 15706 15707
* 112 6
= 1 15709
mulS 17 1
law 15711
refl 15660
law 15713
subst 15710 15660 15703 15712 15714
refl 15704
law 15716
subst 15708 15703 15660 15715 15717
+ 15700 1
+ 406 5628
= 15719 15720
+ 4029 5
+ 15722 1
+ 4029 8
= 15723 15724
all 15725
spec 23 69 1395
spec 15726 70 15727
spec 15721 17 15728
subst 15702 15704 15661 15718 15729
= 15697 4417
refl 15695
law 15732
subst 15731 68 71 1395 15733
subst 15698 15699 15661 15730 15734
mulS 17 8
law 15736
subst 15694 15695 15661 15735 15737
= 15689 311
addS 5 1
law 15740
refl 15659
law 15742
subst 15739 14751 9 15741 15743
subst 15690 15691 15661 15738 15744
intro 15745
gen 15746
mp 15664 15688 15747
gen 15748
gen 15749
mp 75 15658 15750
intro 15751
= 15538 13605
imp 65 15753
all 15754
= 15544 48
ind 65
= 15550 1
* 0 5
= 1 15759
spec 49 1 1395
refl 48
law 15762
subst 15760 48 0 15761 15763
subst 15758 0 48 15764 15554
mp 15756 15757 15765
= 15584 1
= 15581 1
+ 64 5
* 6 17
= 1 15770
spec 62 1 1395
spec 61 5 15772
refl 13605
law 15774
subst 15771 13605 15769 15773 15775
= 15581 42
refl 15579
law 15778
subst 15777 59 64 1395 15779
subst 15768 15769 13605 15776 15780
subst 15767 15579 13605 15781 15587
intro 15782
gen 15783
mp 15755 15766 15784
gen 15785
mp 67 15752 15786
intro 15787
* 6 193
+ 15538 193
= 15789 15790
imp 61 15791
all 15792
+ 15544 0
= 13729 15794
ind 61
= 13733 1
+ 15550 0
= 1 15798
add0 15544
law 15800
refl 15794
law 15802
subst 15799 15794 15544 15801 15803
subst 3388 15544 15794 15804 15557
subst 15797 0 15794 15805 13737
mp 15795 15796 15806
* 168 6
= 15808 1
+ 12296 168
= 15810 1
+ 60 6
+ 69 5
+ 15813 168
= 15814 1
+ 60 5
s 15816
+ 15813 17
s 15818
= 15819 1
+ 15579 1
s 15821
+ 15581 5
s 15823
= 15824 1
+ 15579 193
+ 15581 6
= 15827 14753
refl 15826
law 15829
subst 15828 15579 15538 15590 15830
= 1 15827
addS 15579 1
law 15833
subst 15832 15826 15822 15834 15830
subst 15825 15826 15790 15831 15835
= 15819 193
+ 15813 1
+ 15595 5
= 15838 15839
+ 502 1
+ 15707 5
= 15841 15842
all 15843
spec 29 59 1395
spec 15844 1 15845
spec 15840 5 15846
refl 15817
law 15848
subst 15837 15816 15821 15847 15849
subst 15820 15822 15790 15836 15850
addS 60 5
law 15852
subst 15815 15817 15790 15851 15853
= 15810 14757
subst 15855 58 60 1395 13854
subst 15811 15812 15790 15854 15856
mulS 6 1
law 15858
subst 15809 13852 15790 15857 15859
intro 15860
gen 15861
mp 15793 15807 15862
gen 15863
mp 63 15788 15864
intro 15865
* 51 193
= 15867 193
imp 56 15868
all 15869
* 51 0
= 15871 0
ind 56
mul0 51
law 15874
mp 15872 15873 15875
* 51 6
= 15877 1
+ 55 51
+ 218 51
= 15880 1
+ 55 0
s 15882
+ 218 0
s 15884
= 15885 1
s 55
= 219 193
refl 15887
law 15889
subst 15888 55 1 1395 15890
= 15885 193
add0 55
law 15893
refl 15883
law 15895
subst 15892 15882 55 15894 15896
subst 15886 15887 193 15891 15897
addS 55 0
law 15899
subst 15881 15883 193 15898 15900
mulS 51 1
law 15902
subst 15878 15879 193 15901 15903
intro 15904
gen 15905
mp 15870 15876 15906
mp 57 15866 15907
intro 15908
= 9493 1
+ 15544 1
+ 15550 5
= 15912 1
= 15912 13
refl 15911
law 15915
subst 15914 15544 0 15554 15916
subst 15913 2 1 15524 15917
mulS 1 0
law 15919
subst 15910 15911 1 15918 15920
gen 15921
mp 54 15909 15922
intro 15923
* 0 193
= 15925 0
imp 49 15926
all 15927
* 0 0
= 15929 0
ind 49
mul0 0
law 15932
mp 15930 15931 15933
* 0 6
= 15935 1
+ 48 0
+ 15759 0
= 15938 1
add0 48
law 15940
subst 15939 48 0 1395 15941
mulS 0 1
law 15943
subst 15936 15937 0 15942 15944
intro 15945
gen 15946
mp 15928 15934 15947
mp 50 15924 15948
intro 15949
= 113 25
imp 15951 4923
= 128 8
= 127 5
imp 15953 15954
all 15955
spec 40 17 1395
spec 15956 5 15957
spec 15952 1 15958
= 135 1
= 14813 1
spec 14 5 12069
subst 15961 13 8 15962 1395
subst 15960 42 8 15963 14849
mp 36 15959 15964
intro 15965
gen 15966
gen 15967
gen 15968
mp 47 15950 15969
intro 15970
+ 17 193
= 15972 14751
imp 15973 37
imp 38 15974
all 15975
= 12043 12073
imp 15977 104
ind 38
subst 15504 12073 1 12077 1395
subst 4770 12043 1 15980 14770
intro 15981
mp 15978 15979 15982
= 14808 9
inj 25 8
law 15985
+ 112 6
= 15987 1
subst 15988 14751 9 15741 1395
= 1 15987
addS 17 1
law 15991
refl 15972
law 15993
subst 15990 15972 14808 15992 15994
subst 14811 15972 9 15989 15995
mp 15984 15986 15996
mp 36 1395 15997
intro 15998
intro 15999
gen 16000
mp 15976 15983 16001
gen 16002
gen 16003
mp 41 15971 16004
intro 16005
+ 112 18
= 16007 1
+ 15618 5
= 16009 1
+ 9451 1
+ 17 112
+ 16012 1
= 16013 10181
spec 9399 17 9400
spec 16014 1 16015
= 16009 13
spec 4418 5 4419
refl 19
law 16019
subst 16017 18 9451 16018 16020
subst 16010 16011 31 16016 16021
= 1 16009
+ 15618 1
= 16024 10180
spec 4473 5 4474
spec 16025 1 16026
subst 16023 19 20 16027 16020
subst 16008 19 31 16022 16028
gen 16029
gen 16030
gen 16031
mp 35 16006 16032
intro 16033
+ 17 13
+ 135 17
= 1 16036
spec 4473 1 4474
spec 9398 5 16038
refl 26
law 16040
subst 16037 26 16035 16039 16041
= 16007 113
refl 20
law 16044
subst 16043 8 13 9699 16045
subst 16008 16035 26 16042 16046
subst 16010 20 26 16047 16027
gen 16048
gen 16049
gen 16050
mp 30 16034 16051
intro 16052
+ 18 193
+ 17 14751
= 16054 16055
imp 21 16056
all 16057
+ 8 0
+ 5 12073
= 16059 16060
ind 21
+ 18 0
= 16063 1
= 18 25
= 1 12043
refl 12073
law 16067
subst 16066 12073 1 12077 16068
refl 8
law 16070
subst 16065 1 12073 16069 16071
add0 8
law 16073
subst 16064 8 16060 16072 16074
mp 16061 16062 16075
+ 15618 6
= 16077 1
s 19
s 16009
= 16080 1
s 20
s 16007
= 16083 1
+ 17 9
+ 112 15692
= 16086 113
= 1 14765
subst 16088 14751 9 15741 14781
refl 16085
law 16090
subst 16087 9 14751 16089 16091
= 1 16086
addS 17 8
law 16094
subst 16093 16085 16082 16095 16091
subst 16084 16085 16055 16092 16096
= 16080 193
refl 16079
law 16099
subst 16098 19 20 1395 16100
subst 16081 16082 16055 16097 16101
addS 18 1
law 16103
subst 16078 16079 16055 16102 16104
intro 16105
gen 16106
mp 16058 16076 16107
gen 16108
gen 16109
mp 24 16053 16110
intro 16111
= 14751 12015
imp 14 16113
all 16114
= 12073 2
ind 14
+ 0 5
= 1 16118
refl 2
law 16120
subst 16119 2 1 15524 16121
subst 15502 1 2 16122 12077
mp 16116 16117 16123
= 15692 1
s 13
= 1 12018
spec 11 1 1395
spec 10 5 16128
subst 16127 12015 16126 16129 12089
= 15692 193
refl 9
law 16132
subst 16131 8 13 1395 16133
subst 16125 16126 12015 16130 16134
subst 14766 9 12015 16135 15741
intro 16136
gen 16137
mp 16115 16124 16138
gen 16139
mp 16 16112 16140
intro 16141
+ 6 193
s 14751
= 16143 16144
imp 10 16145
all 16146
+ 193 0
= 16148 12074
ind 10
+ 6 0
= 16151 1
subst 14704 1 12073 16069 14727
add0 193
law 16154
subst 16152 193 12074 16153 16155
mp 16149 16150 16156
+ 168 6
= 16158 1
s 7
s 12021
= 16161 1
s 9
s 15692
= 16164 193
refl 16163
law 16166
subst 16165 9 14751 16089 16167
= 16161 193
refl 16160
law 16170
subst 16169 7 9 1395 16171
subst 16162 16163 16144 16168 16172
addS 6 1
law 16174
subst 16159 16160 16144 16173 16175
intro 16176
gen 16177
mp 16147 16157 16178
gen 16179
mp 12 16142 16180
intro 16181
+ 0 193
= 16183 193
imp 3 16184
all 16185
+ 0 0
= 16187 0
ind 3
add0 0
law 16190
mp 16188 16189 16191
+ 0 6
= 16193 1
s 2
s 16118
= 16196 193
refl 16195
law 16198
subst 16197 2 1 1395 16199
addS 0 1
law 16201
subst 16194 16195 193 16200 16202
intro 16203
gen 16204
mp 16186 16192 16205
mp 4 16182 16206"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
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
    (link Peanis.Theory.pa target part9.rest 1 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((Nat.succ n5) = n3) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (((∀ n7 : Nat, (((n1 + n7) = (n6 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((((∀ n5 : Nat, (((n2 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((Nat.succ n5) = n4) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, (((n2 + n7) = (n6 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((n1 + n5) = n2)) → ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (∃ n5 : Nat, (∃ n6 : Nat, (((Nat.succ n5) = n3) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) ∧ (∃ n7 : Nat, ((n1 + n7) = (n6 * n0)))))))))))) → ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((∃ n5 : Nat, ((n2 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) → (∃ n5 : Nat, (∃ n6 : Nat, (((Nat.succ n5) = n4) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (∃ n7 : Nat, ((n2 + n7) = (n6 * n0)))))))))))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))) :=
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
