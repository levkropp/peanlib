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
  peanis_table% "v n5
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
v n2
= 10 3
imp 9 11
v n4
+ 13 1
= 14 4
imp 15 6
all 16
imp 17 6
imp 18 11
s 4
+ 20 1
= 21 0
imp 22 6
all 23
imp 24 6
= 21 13
imp 26 6
all 27
imp 28 6
v n1
s 30
= 31 13
* 4 30
s 33
= 21 34
imp 35 6
all 36
imp 37 6
* 1 34
+ 39 4
= 10 40
imp 41 6
all 42
imp 43 6
imp 44 6
imp 38 45
imp 46 6
s 10
+ 48 1
v n6
= 49 50
imp 51 6
all 52
imp 53 6
+ 31 1
v n3
* 48 56
s 57
= 55 58
imp 59 6
all 60
imp 61 6
* 1 58
+ 63 30
= 13 64
imp 65 6
all 66
imp 67 6
imp 68 6
imp 62 69
imp 70 6
v n11
* 30 72
s 73
+ 74 1
s 48
* 76 56
s 77
= 75 78
imp 79 6
all 80
imp 81 6
* 1 78
+ 83 73
= 13 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 82 89
imp 90 6
imp 71 91
imp 54 92
all 93
all 94
s 56
+ 96 1
s 13
* 98 30
s 99
= 97 100
imp 101 6
all 102
imp 103 6
* 1 100
+ 105 56
= 10 106
imp 107 6
all 108
imp 109 6
imp 110 6
imp 104 111
imp 112 6
imp 113 6
imp 95 114
imp 115 6
imp 116 6
imp 47 117
imp 118 6
imp 119 6
all 120
imp 121 6
imp 122 6
all 123
imp 124 6
= 55 50
imp 126 6
all 127
imp 128 6
+ 50 1
v n7
* 30 131
= 130 132
imp 133 6
all 134
imp 135 6
imp 136 6
imp 129 137
imp 138 6
imp 139 6
imp 125 140
imp 141 6
imp 142 6
imp 32 143
imp 144 6
imp 145 6
all 146
imp 147 6
imp 148 6
all 149
imp 150 6
imp 29 151
imp 25 152
imp 153 6
imp 19 154
imp 155 6
imp 156 6
imp 12 157
imp 158 6
v n9
* 30 160
s 161
+ 162 1
= 163 78
imp 164 6
all 165
imp 166 6
+ 83 161
= 13 168
imp 169 6
all 170
imp 171 6
imp 172 6
imp 167 173
imp 174 6
imp 71 175
imp 54 176
all 177
all 178
imp 179 114
imp 180 6
imp 181 6
imp 47 182
imp 183 6
imp 184 6
all 185
imp 186 6
imp 187 6
all 188
imp 189 6
= 14 30
imp 191 6
all 192
imp 193 6
+ 56 1
= 195 10
imp 196 6
all 197
imp 198 6
imp 194 199
imp 190 200
imp 159 201
all 202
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
imp 186 89
imp 223 204
all 224
all 225
s 51
+ 227 1
= 228 112
imp 229 89
all 230
imp 231 89
= 228 17
imp 233 89
all 234
imp 235 89
= 113 51
imp 237 89
all 238
imp 239 89
imp 240 191
= 25 51
imp 242 89
all 243
imp 244 89
imp 245 191
= 6 17
* 51 5
s 248
= 228 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 51
= 17 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
v n6
= 169 263
imp 264 89
all 265
imp 266 89
* 168 112
s 268
= 7 269
imp 270 89
all 271
imp 272 89
* 1 269
+ 274 5
= 127 275
imp 276 89
all 277
imp 278 89
imp 279 89
imp 273 280
imp 281 89
v n9
* 5 283
s 284
+ 285 1
s 168
* 287 112
s 288
= 286 289
imp 290 89
all 291
imp 292 89
* 1 289
+ 294 284
= 127 295
imp 296 89
all 297
imp 298 89
imp 299 89
imp 293 300
imp 301 89
imp 282 302
imp 267 303
all 304
all 305
s 112
+ 307 1
s 127
* 309 5
s 310
= 308 311
imp 312 89
all 313
imp 314 89
* 1 311
+ 316 112
= 17 317
imp 318 89
all 319
imp 320 89
imp 321 89
imp 315 322
imp 323 89
imp 324 89
imp 306 325
imp 326 89
imp 327 89
imp 262 328
imp 329 89
imp 330 89
all 331
imp 332 89
imp 333 89
all 334
imp 335 89
= 7 127
imp 337 89
all 338
imp 339 89
v n5
* 5 341
= 128 342
imp 343 89
all 344
imp 345 89
imp 346 89
imp 340 347
imp 348 89
imp 349 89
imp 336 350
imp 351 89
imp 352 89
imp 247 353
imp 354 89
imp 355 89
all 356
imp 357 89
imp 358 89
all 359
imp 360 89
imp 236 361
imp 232 362
imp 363 89
imp 246 364
imp 365 89
imp 366 89
imp 241 367
imp 368 89
imp 369 361
imp 236 370
imp 232 371
all 372
all 373
all 374
+ 51 1
= 376 5
imp 377 89
all 378
imp 379 89
= 25 69
imp 381 89
all 382
imp 383 89
imp 380 384
all 385
all 386
= 70 5
imp 388 89
all 389
imp 390 89
imp 192 108
imp 391 392
all 393
all 394
= 169 0
imp 396 89
all 397
imp 398 89
s 342
+ 400 1
= 401 289
imp 402 89
all 403
imp 404 89
+ 294 342
= 127 406
imp 407 89
all 408
imp 409 89
imp 410 89
imp 405 411
imp 412 89
imp 282 413
imp 399 414
all 415
all 416
imp 262 89
imp 417 418
imp 419 89
imp 420 89
imp 262 421
imp 422 89
imp 423 89
all 424
imp 425 89
imp 426 89
all 427
imp 428 89
all 429
= 376 6
imp 431 89
all 432
imp 433 89
all 434
= 376 17
imp 436 89
all 437
imp 438 89
= 376 69
imp 440 89
all 441
imp 442 89
imp 380 443
imp 439 444
all 445
all 446
* 112 1
= 448 17
imp 449 89
all 450
imp 451 89
= 448 69
imp 453 89
all 454
imp 455 89
imp 452 456
all 457
all 458
all 459
imp 173 108
all 461
all 462
= 8 112
imp 464 89
all 465
imp 466 89
= 59 17
imp 468 89
all 469
imp 470 89
imp 467 471
imp 380 472
all 473
imp 121 89
imp 474 475
imp 476 89
imp 477 89
imp 380 478
imp 479 89
imp 480 89
all 481
imp 482 89
all 483
all 484
= 7 307
imp 486 89
all 487
imp 488 89
* 307 1
+ 490 5
= 491 17
imp 492 89
all 493
imp 494 89
imp 495 89
imp 489 496
imp 497 89
imp 498 89
all 499
imp 500 89
all 501
all 502
* 269 1
+ 504 5
= 505 127
imp 506 89
all 507
imp 508 89
imp 509 89
imp 273 510
imp 511 89
imp 512 282
all 513
all 514
all 515
all 516
imp 282 89
all 518
imp 519 89
all 520
all 521
all 522
imp 380 197
all 524
* 5 5
* 5 526
s 527
= 58 528
imp 529 89
all 530
imp 531 89
imp 380 532
all 533
* 112 17
* 535 59
* 148 70
= 536 537
all 538
all 539
all 540
all 541
= 376 127
imp 543 89
all 544
imp 545 89
= 8 127
imp 547 89
all 548
imp 549 89
= 59 341
imp 551 89
all 552
imp 553 89
imp 550 554
imp 380 555
all 556
= 25 112
imp 558 89
all 559
imp 560 89
* 168 341
s 562
* 563 5
* 307 341
s 565
* 566 1
s 567
= 564 568
imp 569 89
all 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 219 575
imp 561 576
imp 557 577
imp 546 578
all 579
all 580
all 581
all 582
s 70
* 5 584
+ 585 1
* 17 586
s 587
s 69
* 589 584
= 588 590
all 591
all 592
all 593
= 59 112
imp 595 89
all 596
imp 597 89
imp 204 598
imp 380 599
all 600
= 7 112
imp 602 89
all 603
imp 604 89
* 6 127
s 606
* 607 1
* 307 127
s 609
* 610 17
s 611
= 608 612
imp 613 89
all 614
imp 615 89
imp 605 616
all 617
imp 618 89
all 619
imp 620 89
imp 601 621
imp 439 622
all 623
all 624
s 490
+ 535 5
* 626 627
+ 17 628
* 1 627
+ 630 17
* 631 307
+ 632 5
= 629 633
all 634
all 635
all 636
all 637
= 169 610
imp 639 89
all 640
imp 641 89
* 1 610
+ 643 17
= 341 644
imp 645 89
all 646
imp 647 89
imp 648 89
imp 642 649
imp 650 89
* 610 1
= 652 5
imp 653 89
all 654
imp 655 89
+ 341 5
= 657 644
imp 658 89
all 659
imp 660 89
imp 661 89
imp 642 662
imp 663 89
imp 656 664
imp 651 665
all 666
all 667
all 668
all 669
all 670
= 376 112
imp 672 89
all 673
imp 674 89
= 59 127
imp 676 89
all 677
imp 678 89
imp 467 679
imp 380 680
all 681
= 5 644
imp 683 89
all 684
imp 685 89
imp 686 89
imp 642 687
imp 688 89
= 169 341
imp 690 89
all 691
imp 692 89
* 168 263
s 694
= 7 695
imp 696 89
all 697
imp 698 89
v n7
* 1 695
+ 701 5
= 700 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 699 707
imp 708 89
= 112 702
imp 710 89
all 711
imp 712 89
imp 713 89
imp 699 714
imp 715 89
imp 709 716
imp 693 717
all 718
all 719
imp 720 89
imp 689 721
imp 722 89
imp 723 89
all 724
imp 725 89
imp 467 726
imp 682 727
imp 675 728
all 729
all 730
all 731
all 732
imp 282 550
all 734
all 735
all 736
all 737
+ 309 1
s 341
= 739 740
imp 741 89
all 742
imp 743 89
+ 310 112
= 745 341
* 309 1
+ 747 17
= 748 341
imp 749 204
imp 746 750
imp 744 751
all 752
all 753
all 754
all 755
all 756
all 757
= 169 307
imp 759 89
all 760
imp 761 89
+ 490 17
= 763 127
imp 764 89
all 765
imp 766 89
imp 767 89
imp 762 768
imp 769 89
= 491 127
imp 771 89
all 772
imp 773 89
imp 774 89
imp 489 775
imp 776 89
imp 777 104
imp 770 778
all 779
all 780
all 781
all 782
imp 282 512
all 784
all 785
all 786
all 787
= 7 610
imp 789 89
all 790
imp 791 89
+ 643 5
= 341 793
imp 794 89
all 795
imp 796 89
imp 797 89
imp 792 798
imp 799 89
imp 800 104
imp 651 801
all 802
all 803
all 804
all 805
all 806
= 128 5
imp 808 89
all 809
imp 810 89
* 168 127
s 812
= 7 813
imp 814 89
all 815
imp 816 89
* 1 813
+ 818 5
= 112 819
imp 820 89
all 821
imp 822 89
imp 823 89
imp 817 824
imp 825 89
imp 709 826
imp 693 827
all 828
all 829
imp 830 89
all 831
imp 832 89
imp 811 833
imp 474 834
imp 380 835
all 836
all 837
all 838
all 839
* 168 700
s 841
= 7 842
imp 843 89
all 844
imp 845 89
v n8
* 1 842
+ 848 5
= 847 849
imp 850 89
all 851
imp 852 89
imp 853 89
imp 846 854
imp 855 89
imp 856 282
imp 267 857
all 858
all 859
imp 860 89
imp 324 861
imp 862 89
imp 863 89
all 864
imp 865 89
imp 866 89
all 867
imp 868 89
all 869
all 870
all 871
all 872
* 168 847
s 874
= 7 875
imp 876 89
all 877
imp 878 89
* 1 875
+ 880 5
= 283 881
imp 882 89
all 883
imp 884 89
imp 885 89
imp 879 886
imp 887 89
imp 888 709
imp 693 889
all 890
all 891
= 169 112
imp 893 89
all 894
imp 895 89
= 341 819
imp 897 89
all 898
imp 899 89
imp 900 89
imp 817 901
imp 902 89
imp 903 709
imp 896 904
imp 892 905
all 906
all 907
all 908
all 909
all 910
all 911
all 912
* 5 700
s 914
+ 915 1
= 916 289
imp 917 89
all 918
imp 919 89
+ 294 914
= 127 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 920 926
imp 927 89
imp 282 928
imp 267 929
all 930
all 931
imp 932 325
imp 933 89
imp 934 89
imp 262 935
imp 936 89
imp 937 89
all 938
imp 939 89
imp 940 89
all 941
imp 942 89
s 263
= 169 944
imp 945 89
all 946
imp 947 89
imp 948 929
all 949
all 950
* 112 341
s 952
+ 953 1
s 309
* 955 5
s 956
= 954 957
imp 958 89
all 959
imp 960 89
* 1 957
+ 962 952
= 17 963
imp 964 89
all 965
imp 966 89
imp 967 89
imp 961 968
imp 969 89
imp 970 89
imp 951 971
imp 972 89
imp 973 89
imp 262 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 943 982
all 983
all 984
all 985
imp 943 89
all 987
imp 988 89
all 989
all 990
* 5 263
s 992
+ 993 1
= 994 289
imp 995 89
all 996
imp 997 89
+ 294 992
= 127 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 998 1004
imp 1005 89
imp 282 1006
imp 399 1007
all 1008
all 1009
= 308 249
imp 1011 89
all 1012
imp 1013 89
+ 254 112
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
imp 262 1026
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
= 308 957
imp 1039 89
all 1040
imp 1041 89
+ 962 112
= 17 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1042 1048
imp 1049 89
imp 1050 89
imp 951 1051
imp 1052 89
imp 1053 89
imp 262 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
= 169 700
imp 1063 89
all 1064
imp 1065 89
* 5 847
s 1067
+ 1068 1
= 1069 289
imp 1070 89
all 1071
imp 1072 89
+ 294 1067
= 127 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1073 1079
imp 1080 89
imp 282 1081
imp 1066 1082
all 1083
all 1084
* 740 5
s 1086
= 308 1087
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
imp 262 1104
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
= 739 1087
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
imp 262 1140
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
+ 847 263
= 169 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 303
all 1160
all 1161
* 341 112
s 1163
+ 1164 1
+ 263 127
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
imp 262 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 336 1194
all 1195
all 1196
imp 943 1197
all 1198
all 1199
all 1200
= 169 847
imp 1202 89
all 1203
imp 1204 89
imp 1205 303
all 1206
all 1207
* 944 5
s 1209
= 739 1210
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
imp 262 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1066 303
all 1236
all 1237
imp 1238 1101
imp 1239 89
imp 1240 89
imp 262 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 391
imp 1235 1250
imp 132 1251
all 1252
all 1253
all 1254
all 1255
all 1256
imp 943 380
all 1258
all 1259
imp 380 1260
all 1261
= 376 341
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
imp 369 191
imp 245 1276
all 1277
all 1278
all 1279
imp 240 1276
all 1281
all 1282
all 1283
+ 341 1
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
= 228 341
imp 1297 89
all 1298
imp 1299 89
= 228 127
imp 1301 89
all 1302
imp 1303 89
= 6 127
v n11
* 5 1306
s 1307
+ 1308 1
= 1309 289
imp 1310 89
all 1311
imp 1312 89
+ 294 1307
= 127 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1313 1319
imp 1320 89
imp 282 1321
imp 267 1322
all 1323
all 1324
imp 1325 325
imp 1326 89
imp 1327 89
imp 262 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
= 7 263
imp 1337 89
all 1338
imp 1339 89
+ 263 1
= 1341 914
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
imp 336 340
imp 896 1369
imp 1368 1370
all 1371
all 1372
all 1373
all 1374
all 1375
imp 896 89
= 308 5
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1382 467
hyp
spec 225 5 1384
spec 1383 17 1385
spec 181 1 1384
= 1285 5
imp 1388 89
all 1389
imp 1390 89
imp 1391 186
imp 693 1392
= 308 17
imp 1394 89
all 1395
imp 1396 89
imp 108 1381
imp 1397 1398
all 1399
spec 125 193 1384
spec 1400 112 1401
spec 1393 1 1402
= 1341 51
imp 1404 89
all 1405
imp 1406 89
= 112 0
imp 1407 1408
imp 1289 1408
= 228 263
imp 1411 89
all 1412
imp 1413 89
= 6 341
v n12
* 5 1416
s 1417
+ 1418 1
= 1419 289
imp 1420 89
all 1421
imp 1422 89
+ 294 1417
= 127 1424
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
imp 1423 1429
imp 1430 89
imp 282 1431
imp 267 1432
all 1433
all 1434
imp 1435 325
imp 1436 89
imp 1437 89
imp 262 1438
imp 1439 89
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
= 7 700
imp 1447 89
all 1448
imp 1449 89
+ 700 1
= 1451 1067
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 1450 1456
imp 1457 89
imp 1458 89
imp 1446 1459
imp 1460 89
imp 1461 89
imp 1415 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 1300 1470
imp 1414 1471
imp 1472 89
imp 1410 1473
imp 1474 89
imp 1475 89
imp 1409 1476
imp 1477 89
= 308 127
imp 1479 89
all 1480
imp 1481 89
v n10
* 5 1483
s 1484
+ 1485 1
= 1486 289
imp 1487 89
all 1488
imp 1489 89
+ 294 1484
= 127 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 1490 1496
imp 1497 89
imp 282 1498
imp 1066 1499
all 1500
all 1501
imp 1502 1101
imp 1503 89
imp 1504 89
imp 262 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
= 7 341
imp 1514 89
all 1515
imp 1516 89
imp 1513 1517
imp 1482 1518
imp 1478 1519
= 1451 51
imp 1521 89
all 1522
imp 1523 89
= 127 0
imp 1524 1525
imp 1407 1525
= 228 700
imp 1528 89
all 1529
imp 1530 89
= 6 263
v n13
* 5 1533
s 1534
+ 1535 1
= 1536 289
imp 1537 89
all 1538
imp 1539 89
+ 294 1534
= 127 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1540 1546
imp 1547 89
imp 282 1548
imp 267 1549
all 1550
all 1551
imp 1552 325
imp 1553 89
imp 1554 89
imp 262 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
= 7 847
imp 1564 89
all 1565
imp 1566 89
+ 847 1
= 1568 284
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 1567 1573
imp 1574 89
imp 1575 89
imp 1563 1576
imp 1577 89
imp 1578 89
imp 1532 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1414 1587
imp 1531 1588
imp 1589 89
imp 1527 1590
imp 1591 89
imp 1592 89
imp 1526 1593
imp 1594 89
imp 1336 1340
imp 693 1596
imp 1595 1597
all 1598
= 1568 51
imp 1600 89
all 1601
imp 1602 89
imp 1603 1290
imp 1524 1290
= 228 847
imp 1606 89
all 1607
imp 1608 89
v n14
* 5 1610
s 1611
+ 1612 1
= 1613 289
imp 1614 89
all 1615
imp 1616 89
+ 294 1611
= 127 1618
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 1617 1623
imp 1624 89
imp 282 1625
imp 267 1626
all 1627
all 1628
imp 1629 325
imp 1630 89
imp 1631 89
imp 262 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
= 7 283
imp 1641 89
all 1642
imp 1643 89
+ 283 1
= 1645 1484
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1644 1650
imp 1651 89
imp 1652 89
imp 1640 1653
imp 1654 89
imp 1655 89
imp 1305 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1531 1664
imp 1609 1665
imp 1666 89
imp 1605 1667
imp 1668 89
imp 1669 89
imp 1604 1670
imp 1671 89
imp 1446 1450
imp 896 1673
imp 1672 1674
all 1675
all 1676
= 1645 51
imp 1678 89
all 1679
imp 1680 89
imp 1681 1290
= 228 283
imp 1683 89
all 1684
imp 1685 89
v n15
* 5 1687
s 1688
+ 1689 1
= 1690 289
imp 1691 89
all 1692
imp 1693 89
+ 294 1688
= 127 1695
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
imp 1694 1700
imp 1701 89
imp 282 1702
imp 267 1703
all 1704
all 1705
imp 1706 325
imp 1707 89
imp 1708 89
imp 262 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
= 1341 1307
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1340 1722
imp 1723 89
imp 1724 89
imp 1717 1725
imp 1726 89
imp 1727 89
imp 1305 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 1304 1736
imp 1686 1737
imp 1738 89
imp 1296 1739
imp 1740 89
imp 1741 89
imp 1682 1742
imp 1743 89
imp 1563 340
imp 896 1745
imp 1744 1746
all 1747
all 1748
all 1749
spec 1375 127 1384
spec 1750 112 1751
spec 1677 17 1752
spec 1599 5 1753
spec 1520 1 1754
mp 1368 1755 1384
mp 896 1756 1384
mp 336 1757 1384
mp 340 1403 1758
mp 811 1759 1384
mp 180 1387 1760
intro 1761
mp 1377 1386 1762
intro 1763
intro 1764
intro 1765
gen 1766
gen 1767
gen 1768
gen 1769
gen 1770
intro 1771
imp 1289 89
imp 1295 89
imp 1407 191
imp 1289 191
imp 247 1462
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1300 1784
imp 1414 1785
imp 1786 89
imp 1776 1787
imp 1788 89
imp 1789 89
imp 1775 1790
imp 1791 89
imp 1792 1784
imp 1300 1793
imp 1414 1794
imp 1524 191
= 128 284
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 340 1801
imp 1802 89
imp 1803 89
imp 1563 1804
imp 1805 89
imp 1806 89
imp 247 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 236 1815
imp 1531 1816
imp 1817 89
imp 246 1818
imp 1819 89
imp 1820 89
imp 1796 1821
imp 1822 89
imp 1823 1815
imp 236 1824
imp 1531 1825
all 1826
spec 374 127 1384
spec 1827 112 1828
spec 1795 17 1829
mp 1300 1830 1384
imp 1391 89
imp 1832 1517
spec 221 112 1384
spec 1833 51 1834
mp 1774 1835 1384
mp 1304 1831 1836
mp 1368 1837 1384
= 308 263
imp 1839 89
all 1840
imp 1841 89
= 308 6
imp 1843 89
all 1844
imp 1845 89
= 739 168
imp 1847 89
all 1848
imp 1849 89
= 739 5
imp 1851 89
all 1852
imp 1853 89
imp 186 1854
imp 1850 1855
+ 740 1
= 1857 17
imp 1858 89
all 1859
imp 1860 89
= 1857 5
imp 1862 89
all 1863
imp 1864 89
imp 108 1865
imp 1861 1866
all 1867
spec 125 168 1384
spec 1868 193 1869
spec 1856 341 1870
= 739 6
imp 1872 89
all 1873
imp 1874 89
imp 811 1875
spec 175 17 1384
spec 1876 1 1877
imp 1205 1322
all 1879
all 1880
= 1857 1210
imp 1882 89
all 1883
imp 1884 89
+ 1215 341
= 17 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1885 1891
imp 1892 89
imp 1893 89
imp 1881 1894
imp 1895 89
imp 1896 89
imp 262 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
= 128 17
imp 1906 89
all 1907
imp 1908 89
= 376 700
imp 1910 89
all 1911
imp 1912 89
= 376 847
imp 1914 89
all 1915
imp 1916 89
= 1285 112
imp 1918 89
all 1919
imp 1920 89
= 169 283
imp 1922 89
all 1923
imp 1924 89
imp 1925 1432
all 1926
all 1927
+ 944 1
s 700
* 1930 5
s 1931
= 1929 1932
imp 1933 89
all 1934
imp 1935 89
* 1 1932
+ 1937 263
= 17 1938
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
imp 1936 1943
imp 1944 89
imp 1945 89
imp 1928 1946
imp 1947 89
imp 1948 89
imp 262 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1066 1432
all 1958
all 1959
imp 1960 1101
imp 1961 89
imp 1962 89
imp 262 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1971 811
imp 1957 1972
imp 1921 1973
imp 1917 1974
= 376 283
imp 1976 89
all 1977
imp 1978 89
= 1341 127
imp 1980 89
all 1981
imp 1982 89
= 169 1483
imp 1984 89
all 1985
imp 1986 89
imp 1987 1549
all 1988
all 1989
s 847
* 1991 5
s 1992
= 739 1993
imp 1994 89
all 1995
imp 1996 89
* 1 1993
+ 1998 127
= 17 1999
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
imp 1997 2004
imp 2005 89
imp 2006 89
imp 1990 2007
imp 2008 89
imp 2009 89
imp 262 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 1205 1549
all 2019
all 2020
= 308 1210
imp 2022 89
all 2023
imp 2024 89
+ 1215 112
= 17 2026
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
imp 2025 2031
imp 2032 89
imp 2033 89
imp 2021 2034
imp 2035 89
imp 2036 89
imp 262 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 108
imp 2018 2046
imp 1983 2047
imp 1979 2048
all 2049
= 376 1483
imp 2051 89
all 2052
imp 2053 89
= 1451 112
imp 2055 89
all 2056
imp 2057 89
= 169 1306
imp 2059 89
all 2060
imp 2061 89
imp 2062 1626
all 2063
all 2064
s 283
* 2066 5
s 2067
= 739 2068
imp 2069 89
all 2070
imp 2071 89
* 1 2068
+ 2073 127
= 17 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2072 2079
imp 2080 89
imp 2081 89
imp 2065 2082
imp 2083 89
imp 2084 89
imp 262 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 1066 1626
all 2094
all 2095
imp 2096 1101
imp 2097 89
imp 2098 89
imp 262 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2107 108
imp 2093 2108
imp 2058 2109
imp 2054 2110
all 2111
all 2112
= 376 1306
imp 2114 89
all 2115
imp 2116 89
imp 1205 1703
all 2118
all 2119
imp 2120 1224
imp 2121 89
imp 2122 89
imp 262 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 1066 1703
all 2132
all 2133
imp 2134 1101
imp 2135 89
imp 2136 89
imp 262 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 108
imp 2131 2146
imp 132 2147
imp 2117 2148
all 2149
all 2150
all 2151
spec 1274 263 1384
spec 2152 112 2153
spec 2113 5 2154
spec 2050 17 2155
spec 1975 1 2156
= 376 227
imp 2158 89
all 2159
imp 2160 89
= 228 5
imp 2162 89
all 2163
imp 2164 89
imp 2165 380
imp 2161 2166
imp 108 380
imp 439 2168
all 2169
spec 125 51 1384
spec 2170 227 2171
spec 2167 263 2172
spec 102 51 1384
mp 2161 2173 2174
mp 1531 2175 1384
mp 1913 2157 2176
= 1857 6
imp 2178 89
all 2179
imp 2180 89
imp 2181 1391
spec 462 112 1384
spec 2182 5 2183
= 1 168
refl 6
law 2186
subst 2185 6 127 1384 2187
subst 1865 127 6 2188 1384
mp 1850 2184 2189
mp 1909 2177 2190
mp 1905 2191 1384
mp 1336 2192 1384
mp 121 1878 2193
mp 1846 1871 2194
mp 1340 2195 1384
intro 2196
mp 1345 1384 1384
intro 2198
intro 2199
mp 1347 1384 2200
intro 2201
dne 2202
mp 1345 2197 2203
intro 2204
mp 1340 1384 1384
intro 2206
intro 2207
mp 1347 1384 2208
intro 2209
dne 2210
mp 1340 2205 2211
intro 2212
mp 1348 1384 1384
intro 2214
intro 2215
mp 1350 1384 2216
intro 2217
dne 2218
mp 1348 2213 2219
intro 2220
mp 1336 1384 1384
intro 2222
intro 2223
mp 1350 1384 2224
intro 2225
dne 2226
mp 1336 2221 2227
intro 2228
mp 1351 1384 1384
intro 2230
intro 2231
mp 1353 1384 2232
intro 2233
dne 2234
mp 1351 2229 2235
intro 2236
mp 1305 1384 1384
intro 2238
intro 2239
mp 1353 1384 2240
intro 2241
dne 2242
mp 1305 2237 2243
intro 2244
mp 1354 2245 1384
mp 1842 1384 2246
intro 2247
gen 2248
mp 1356 1384 2249
intro 2250
dne 2251
mp 693 1384 2252
intro 2253
gen 2254
mp 1359 1838 2255
intro 2256
dne 2257
intro 2258
= 1341 5
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 2264 1340
spec 221 127 1384
spec 2265 51 2266
mp 1773 2267 1384
mp 1300 2259 2268
mp 340 1384 2269
intro 2270
= 169 17
imp 2272 89
all 2273
imp 2274 89
spec 181 5 1384
imp 811 1381
imp 1482 2277
= 739 17
imp 2279 89
all 2280
imp 2281 89
imp 108 1854
imp 2282 2283
all 2284
spec 125 6 1384
spec 2285 17 2286
spec 2278 5 2287
mp 896 2288 1384
= 1 112
imp 1792 191
imp 1289 2291
imp 1823 191
imp 245 2293
all 2294
spec 1279 127 1384
spec 2295 112 2296
spec 2292 17 2297
mp 1295 2298 1384
mp 1368 2299 1384
refl 17
law 2301
subst 2290 17 0 2300 2302
spec 97 5 1384
subst 467 0 17 2303 2304
mp 117 2289 2305
mp 2275 2276 2306
intro 2307
dne 2308
mp 340 1384 2309
intro 2310
mp 1774 2271 2311
intro 2312
dne 2313
mp 340 1384 2314
intro 2315
imp 1407 2291
imp 1524 2293
all 2318
spec 1283 127 1384
spec 2319 112 2320
spec 2317 17 2321
mp 1289 2322 1384
mp 1368 2323 1384
subst 2290 17 0 2324 2302
subst 467 0 17 2325 2304
mp 117 2289 2326
mp 2275 2276 2327
intro 2328
dne 2329
mp 340 1384 2330
intro 2331
mp 1773 2316 2332
intro 2333
dne 2334
intro 2335
intro 2336
intro 2337
gen 2338
gen 2339
gen 2340
gen 2341
gen 2342
mp 1376 1772 2343
intro 2344
mp 241 1384 1384
intro 2346
intro 2347
mp 368 1384 2348
intro 2349
dne 2350
mp 240 2351 1384
intro 2352
intro 2353
gen 2354
gen 2355
gen 2356
mp 1284 2345 2357
intro 2358
mp 366 1384 1384
intro 2360
intro 2361
mp 368 1384 2362
intro 2363
dne 2364
mp 246 1384 1384
intro 2366
intro 2367
mp 365 2365 2368
intro 2369
dne 2370
mp 245 2371 1384
intro 2372
intro 2373
gen 2374
gen 2375
gen 2376
mp 1280 2359 2377
intro 2378
= 448 5
imp 2380 89
all 2381
imp 2382 89
imp 192 121
imp 2383 2384
spec 394 5 1384
spec 2385 1 2386
= 1285 127
imp 2388 89
all 2389
imp 2390 89
imp 1925 1499
all 2392
all 2393
= 1857 1932
imp 2395 89
all 2396
imp 2397 89
+ 1937 341
= 17 2399
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
imp 2398 2404
imp 2405 89
imp 2406 89
imp 2394 2407
imp 2408 89
imp 2409 89
imp 262 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 1205 1499
all 2419
all 2420
imp 2421 2034
imp 2422 89
imp 2423 89
imp 262 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 2383
imp 2418 2433
imp 2391 2434
= 1341 341
imp 2436 89
all 2437
imp 2438 89
imp 1987 1322
all 2440
all 2441
imp 2442 2007
imp 2443 89
imp 2444 89
imp 262 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 1925 1322
all 2454
all 2455
= 308 1932
imp 2457 89
all 2458
imp 2459 89
+ 1937 112
= 17 2461
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
imp 2460 2466
imp 2467 89
imp 2468 89
imp 2456 2469
imp 2470 89
imp 2471 89
imp 262 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 391
imp 2453 2481
imp 2439 2482
all 2483
imp 2062 1432
all 2485
all 2486
imp 2487 2082
imp 2488 89
imp 2489 89
imp 262 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 1971 391
imp 2498 2499
imp 2058 2500
all 2501
all 2502
imp 2021 1224
imp 2504 89
imp 2505 89
imp 262 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 1066 1549
all 2515
all 2516
imp 2517 1101
imp 2518 89
imp 2519 89
imp 262 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 391
imp 2514 2529
imp 132 2530
all 2531
all 2532
all 2533
spec 1256 127 1384
spec 2534 112 2535
spec 2503 17 2536
spec 2484 5 2537
spec 2435 1 2538
mp 132 2539 1384
mp 1235 2540 1384
mp 1249 2541 1384
mp 391 2387 2542
= 0 1
imp 2544 89
imp 380 2545
spec 189 0 1384
spec 2546 1 2547
imp 2432 380
imp 1336 380
all 2550
spec 1261 127 1384
mp 1266 2552 1384
spec 2551 17 2553
spec 2549 1 2554
mp 1249 2555 1384
mp 380 2548 2556
= 1 5
refl 1
law 2559
subst 2558 1 0 1384 2560
mp 2544 2557 2561
intro 2562
mp 192 2543 2563
intro 2564
intro 2565
intro 2566
intro 2567
gen 2568
gen 2569
gen 2570
gen 2571
gen 2572
mp 1275 2379 2573
intro 2574
imp 1062 380
all 2576
imp 1259 2577
all 2578
imp 1034 380
all 2580
ind 1259
imp 399 929
all 2583
all 2584
imp 2585 1023
imp 2586 89
imp 2587 89
imp 262 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 1035
spec 1037 5 1384
spec 2597 1 2598
mp 1034 2599 1384
subst 2558 1 51 2600 2560
spec 92 51 1384
subst 380 51 1 2601 2602
intro 2603
gen 2604
mp 2581 2582 2605
= 169 1930
imp 2607 89
all 2608
imp 2609 89
imp 2610 1082
all 2611
all 2612
s 740
* 2614 5
s 2615
= 308 2616
imp 2617 89
all 2618
imp 2619 89
* 1 2616
+ 2621 112
= 17 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 2620 2627
imp 2628 89
imp 2629 89
imp 2613 2630
imp 2631 89
imp 2632 89
imp 262 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 1208 2034
imp 2642 89
imp 2643 89
imp 262 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
* 1 127
= 5 2653
imp 2654 89
imp 2652 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2641 2660
imp 948 303
all 2662
all 2663
imp 2664 1051
imp 2665 89
imp 2666 89
imp 262 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
* 1 341
= 5 2676
imp 2677 89
imp 1513 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2675 2683
all 2684
spec 1123 17 1384
spec 2685 5 2686
spec 2661 1 2687
mp 1062 2688 1384
= 1 17
mp 1114 1384 1384
intro 2691
intro 2692
mp 1116 1384 2693
intro 2694
dne 2695
refl 5
law 2697
subst 2690 5 1113 2696 2698
spec 446 1 1384
spec 445 112 2700
imp 2652 380
spec 2702 1 1384
mp 1112 1384 1384
intro 2704
intro 2705
mp 1116 1384 2706
intro 2707
dne 2708
mp 1112 2703 2709
mp 380 2701 2710
mp 546 2711 1384
subst 380 1113 5 2699 2712
mp 439 1384 2713
intro 2714
gen 2715
mp 1119 2689 2716
intro 2717
dne 2718
intro 2719
gen 2720
intro 2721
gen 2722
mp 2579 2606 2723
intro 2724
gen 2725
mp 1262 2575 2726
intro 2727
imp 1336 89
all 2729
imp 1446 89
all 2731
imp 2732 89
spec 990 341 1384
spec 2733 1 2734
* 127 1
= 2736 112
imp 2737 89
all 2738
imp 2739 89
* 341 1
= 2741 5
imp 2742 89
all 2743
imp 2744 89
imp 2456 2407
imp 2746 89
imp 2747 89
imp 262 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
* 263 112
s 2757
+ 2758 1
= 2759 1932
imp 2760 89
all 2761
imp 2762 89
+ 1937 2757
= 17 2764
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
imp 2763 2769
imp 2770 89
imp 2771 89
imp 2456 2772
imp 2773 89
imp 2774 89
imp 262 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 1987 1432
all 2784
all 2785
* 700 127
s 2787
+ 2788 1
= 2789 1993
imp 2790 89
all 2791
imp 2792 89
+ 1998 2787
= 17 2794
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
imp 2793 2799
imp 2800 89
imp 2801 89
imp 2786 2802
imp 2803 89
imp 2804 89
imp 262 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
= 308 1993
imp 2814 89
all 2815
imp 2816 89
+ 1998 112
= 17 2818
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
imp 2817 2823
imp 2824 89
imp 2825 89
imp 2786 2826
imp 2827 89
imp 2828 89
imp 262 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
* 127 5
= 2838 1
imp 2837 2839
imp 2813 2840
imp 2062 1549
all 2842
all 2843
imp 2844 2082
imp 2845 89
imp 2846 89
imp 262 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
= 308 2068
imp 2856 89
all 2857
imp 2858 89
+ 2073 112
= 17 2860
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
imp 2859 2865
imp 2866 89
imp 2867 89
imp 2844 2868
imp 2869 89
imp 2870 89
imp 262 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 104
imp 2855 2880
all 2881
imp 2096 1137
imp 2883 89
imp 2884 89
imp 262 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2107 104
imp 2893 2894
all 2895
all 2896
spec 1153 263 1384
spec 2897 127 2898
spec 2882 448 2899
spec 2841 17 2900
imp 693 1432
all 2902
all 2903
* 307 5
s 2905
= 2789 2906
imp 2907 89
all 2908
imp 2909 89
* 1 2906
+ 2911 2787
= 17 2912
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
imp 2910 2917
imp 2918 89
imp 2919 89
imp 2904 2920
imp 2921 89
imp 2922 89
imp 262 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
+ 1306 700
= 169 2932
imp 2933 89
all 2934
imp 2935 89
imp 2936 1432
all 2937
all 2938
* 700 112
s 2940
+ 2941 1
+ 283 341
s 2943
* 2944 5
s 2945
= 2942 2946
imp 2947 89
all 2948
imp 2949 89
* 1 2946
+ 2951 2940
= 17 2952
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
imp 2950 2957
imp 2958 89
imp 2959 89
imp 2939 2960
imp 2961 89
imp 2962 89
imp 262 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 1971 2971
+ 1416 263
= 169 2973
imp 2974 89
all 2975
imp 2976 89
imp 2977 1549
all 2978
all 2979
* 847 112
s 2981
+ 2982 1
+ 1483 127
s 2984
* 2985 5
s 2986
= 2983 2987
imp 2988 89
all 2989
imp 2990 89
* 1 2987
+ 2992 2981
= 17 2993
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 2991 2998
imp 2999 89
imp 3000 89
imp 2980 3001
imp 3002 89
imp 3003 89
imp 262 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 1563 3012
all 3013
= 1929 1993
imp 3015 89
all 3016
imp 3017 89
+ 1998 263
= 17 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
imp 3018 3024
imp 3025 89
imp 3026 89
imp 2442 3027
imp 3028 89
imp 3029 89
imp 262 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 2487 2868
imp 3039 89
imp 3040 89
imp 262 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
+ 1533 263
= 169 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 1626
all 3055
all 3056
+ 1306 127
s 3058
* 3059 5
s 3060
= 1165 3061
imp 3062 89
all 3063
imp 3064 89
* 1 3061
+ 3066 1163
= 17 3067
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
imp 3065 3072
imp 3073 89
imp 3074 89
imp 3057 3075
imp 3076 89
imp 3077 89
imp 262 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 1640 3086
all 3087
all 3088
imp 3049 3089
imp 1159 1703
all 3091
all 3092
imp 3093 1183
imp 3094 89
imp 3095 89
imp 262 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 1717 3104
all 3105
all 3106
imp 1563 3107
all 3108
spec 1200 263 1384
spec 3109 341 3110
spec 3090 112 3111
mp 3038 3112 1384
spec 3014 5 3113
spec 2972 1 3114
mp 1336 3115 1384
subst 2931 657 127 1384 3116
mp 2783 2901 3117
mp 2756 3118 1384
= 448 448
= 2736 2838
imp 3121 89
spec 3122 1 1384
refl 448
law 3124
mp 3120 3123 3125
intro 3126
subst 2745 448 17 3119 3127
mp 2740 1384 3128
intro 3129
gen 3130
mp 2730 2735 3131
intro 3132
dne 3133
mp 452 1384 3134
intro 3135
gen 3136
mp 131 1384 3137
intro 3138
dne 3139
intro 3140
intro 3141
intro 3142
gen 3143
gen 3144
gen 3145
gen 3146
gen 3147
mp 1257 2728 3148
intro 3149
+ 847 944
= 169 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 303
all 3156
all 3157
+ 263 309
s 3159
* 3160 5
s 3161
= 1165 3162
imp 3163 89
all 3164
imp 3165 89
* 1 3162
+ 3167 1163
= 17 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3166 3173
imp 3174 89
imp 3175 89
imp 3158 3176
imp 3177 89
imp 3178 89
imp 262 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 2675 3187
all 3188
imp 1196 3189
all 3190
imp 399 1082
all 3192
all 3193
imp 3194 1023
imp 3195 89
imp 3196 89
imp 262 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
+ 700 0
= 169 3206
imp 3207 89
all 3208
imp 3209 89
imp 3210 1082
all 3211
all 3212
* 127 112
s 3214
+ 3215 1
+ 341 0
s 3217
* 3218 5
s 3219
= 3216 3220
imp 3221 89
all 3222
imp 3223 89
* 1 3220
+ 3225 3214
= 17 3226
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 3224 3231
imp 3232 89
imp 3233 89
imp 3213 3234
imp 3235 89
imp 3236 89
imp 262 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3205 3245
all 3246
ind 1196
+ 847 0
= 169 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 303
all 3254
all 3255
+ 263 0
s 3257
* 3258 5
s 3259
= 308 3260
imp 3261 89
all 3262
imp 3263 89
* 1 3260
+ 3265 112
= 17 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3264 3271
imp 3272 89
imp 3273 89
imp 3256 3274
imp 3275 89
imp 3276 89
imp 262 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
= 1 69
= 70 17
imp 399 303
all 3288
all 3289
imp 3290 1023
imp 3291 89
imp 3292 89
imp 262 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 1035
spec 1037 112 1384
spec 3302 1 3303
mp 3205 3304 1384
subst 2558 1 51 3305 2560
spec 53 5 1384
subst 3287 51 1 3306 3307
refl 59
law 3309
subst 3286 59 5 3308 3310
imp 693 303
all 3312
all 3313
= 1857 2906
imp 3315 89
all 3316
imp 3317 89
+ 2911 341
= 17 3319
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 3318 3324
imp 3325 89
imp 3326 89
imp 3314 3327
imp 3328 89
imp 3329 89
imp 262 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
+ 17 0
+ 112 0
= 1 3340
add0 17
law 3342
refl 3339
law 3344
subst 3341 3339 17 3343 3345
subst 3338 17 3339 3346 1384
subst 3285 5 59 3311 3347
intro 3348
gen 3349
mp 3247 3248 3350
imp 2610 1499
all 3352
all 3353
imp 3354 2630
imp 3355 89
imp 3356 89
imp 262 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 1881 2034
imp 3366 89
imp 3367 89
imp 262 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
* 1 263
= 5 3377
imp 3378 89
imp 3376 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3365 3384
imp 948 1322
all 3386
all 3387
imp 3388 1051
imp 3389 89
imp 3390 89
imp 262 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
* 1 700
= 5 3400
imp 3401 89
imp 1971 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3399 3407
all 3408
spec 1123 127 1384
spec 3409 5 3410
spec 3385 1 3411
mp 2675 3412 1384
+ 283 1930
= 169 3414
imp 3415 89
all 3416
imp 3417 89
imp 3418 1499
all 3419
all 3420
* 263 127
s 3422
+ 3423 1
+ 700 740
s 3425
* 3426 5
s 3427
= 3424 3428
imp 3429 89
all 3430
imp 3431 89
* 1 3428
+ 3433 3422
= 17 3434
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 3432 3439
imp 3440 89
imp 3441 89
imp 3421 3442
imp 3443 89
imp 3444 89
imp 262 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
+ 1483 1991
= 169 3454
imp 3455 89
all 3456
imp 3457 89
imp 3458 1322
all 3459
all 3460
s 3151
* 3462 5
s 3463
= 308 3464
imp 3465 89
all 3466
imp 3467 89
* 1 3464
+ 3469 112
= 17 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 3468 3475
imp 3476 89
imp 3477 89
imp 3461 3478
imp 3479 89
imp 3480 89
imp 262 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
* 448 341
* 2838 263
= 3491 1
* 112 2676
* 127 992
= 3494 2736
subst 2690 5 2676 1384 2698
refl 3493
law 3497
subst 3495 2676 5 3496 3498
* 1 952
= 1 3494
= 3494 1
* 1113 341
* 5 127
* 3504 1
* 5 2736
= 3505 3506
spec 86 1 1384
spec 85 112 3508
spec 3507 341 3509
= 3491 3377
= 2736 2653
spec 66 112 1384
spec 3512 1 3513
refl 3490
law 3515
subst 3511 448 1113 3514 3516
= 1 3491
* 2838 1
* 127 59
= 3519 3520
* 341 5
* 3522 1
* 341 59
= 3523 3524
all 3525
spec 86 112 1384
spec 3526 1 3527
spec 3521 341 3528
subst 3518 3490 3493 3529 3516
subst 3502 3490 3503 3517 3530
subst 3502 3503 3500 3510 3531
subst 3501 3493 3500 3532 3498
subst 3492 3503 3500 3510 3517
subst 3492 3500 3493 3533 3534
subst 3492 3493 148 3499 3535
imp 693 1322
all 3537
all 3538
* 2787 283
s 3540
+ 3541 1
= 3542 2906
imp 3543 89
all 3544
imp 3545 89
+ 2911 3540
= 17 3547
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
imp 3546 3552
imp 3553 89
imp 3554 89
imp 3539 3555
imp 3556 89
imp 3557 89
imp 262 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
s 133
+ 127 168
+ 341 112
s 3569
= 3570 1
+ 17 127
+ 51 3572
+ 341 307
= 1 3574
= 3574 1
+ 51 17
+ 127 3577
+ 51 112
+ 341 3579
= 3580 1
+ 51 133
+ 51 3569
= 3583 376
+ 1 341
= 1285 3585
spec 15 127 1384
spec 3586 17 3587
refl 3582
law 3589
subst 3584 133 3572 3588 3590
+ 341 376
+ 51 1285
= 3592 3593
+ 263 8
+ 5 1341
= 3595 3596
all 3597
spec 34 127 1384
spec 3598 51 3599
spec 3594 17 3600
subst 3581 3582 3573 3591 3601
= 3574 1285
= 307 1
+ 17 51
+ 1 112
= 113 3606
spec 15 17 1384
spec 3607 51 3608
+ 112 51
= 1 3610
= 3610 1
s 3339
s 3340
= 3614 193
refl 3613
law 3616
subst 3615 3339 17 3343 3617
addS 17 0
law 3619
subst 3612 3613 168 3618 3620
refl 3605
law 3622
subst 3611 3605 168 3621 3623
subst 3604 3605 3577 3609 3624
refl 3568
law 3626
subst 3603 168 3577 3625 3627
subst 3576 3578 3573 3602 3628
subst 3575 3568 3573 3629 3627
+ 3572 51
+ 112 341
+ 3632 51
= 3633 1
+ 51 127
+ 17 3635
+ 112 376
+ 51 113
= 3637 3638
+ 127 8
+ 5 128
= 3640 3641
all 3642
spec 34 17 1384
spec 3643 51 3644
spec 3639 127 3645
+ 127 51
+ 17 3647
+ 341 51
+ 112 3649
= 3650 113
spec 3586 51 3587
refl 3648
law 3653
subst 3651 3647 3635 3652 3654
+ 3632 1
+ 112 1285
= 3656 3657
+ 127 5
+ 3659 1
= 3660 3640
all 3661
spec 23 17 1384
spec 3662 127 3663
spec 3658 51 3664
subst 3634 3648 3636 3655 3665
subst 3634 3636 3573 3646 3666
s 3572
= 1 3633
+ 3572 0
s 3670
+ 3632 0
s 3672
= 3673 193
add0 3572
law 3675
refl 3671
law 3677
subst 3674 3670 3572 3676 3678
addS 3572 0
law 3680
subst 3634 3671 3668 3679 3681
refl 3631
law 3683
subst 3669 3631 3668 3682 3684
= 3570 193
refl 3567
law 3687
subst 3686 133 3572 3588 3688
subst 3571 3668 3631 3685 3689
subst 3571 3631 3573 3667 3690
subst 3571 3573 3568 3630 3691
+ 283 700
= 169 3693
imp 3694 89
all 3695
imp 3696 89
imp 3697 1499
all 3698
all 3699
+ 700 341
s 3701
* 3702 5
s 3703
= 2759 3704
imp 3705 89
all 3706
imp 3707 89
* 1 3704
+ 3709 2757
= 17 3710
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
imp 3708 3715
imp 3716 89
imp 3717 89
imp 3700 3718
imp 3719 89
imp 3720 89
imp 262 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
+ 1483 847
= 169 3730
imp 3731 89
all 3732
imp 3733 89
imp 3734 1322
all 3735
all 3736
s 1155
* 3738 5
s 3739
= 308 3740
imp 3741 89
all 3742
imp 3743 89
* 1 3740
+ 3745 112
= 17 3746
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
imp 3744 3751
imp 3752 89
imp 3753 89
imp 3737 3754
imp 3755 89
imp 3756 89
imp 262 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
s 3730
= 169 3766
imp 3767 89
all 3768
imp 3769 89
imp 3770 1322
all 3771
all 3772
* 112 283
s 3774
+ 3775 1
s 3738
* 3777 5
s 3778
= 3776 3779
imp 3780 89
all 3781
imp 3782 89
* 1 3779
+ 3784 3774
= 17 3785
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 3783 3790
imp 3791 89
imp 3792 89
imp 3773 3793
imp 3794 89
imp 3795 89
imp 262 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3765 3804
imp 948 1432
all 3806
all 3807
* 112 1483
s 3809
+ 3810 1
= 3811 957
imp 3812 89
all 3813
imp 3814 89
+ 962 3809
= 17 3816
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
imp 3815 3821
imp 3822 89
imp 3823 89
imp 3808 3824
imp 3825 89
imp 3826 89
imp 262 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 1446 3835
all 3836
spec 985 341 1384
spec 3837 133 3838
spec 3805 448 3839
= 2942 3740
imp 3841 89
all 3842
imp 3843 89
+ 3745 2940
= 17 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 3844 3850
imp 3851 89
imp 3852 89
imp 3737 3853
imp 3854 89
imp 3855 89
imp 262 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3376 3864
spec 3865 1 1384
mp 1513 3866 1384
mp 3729 3840 3867
subst 3566 3567 3568 3692 3868
subst 3489 3490 148 3536 3869
intro 3870
mp 2677 1384 1384
intro 3872
intro 3873
mp 2679 1384 3874
intro 3875
dne 3876
mp 2677 3871 3877
intro 3878
mp 1513 1384 1384
intro 3880
intro 3881
mp 2679 1384 3882
intro 3883
dne 3884
mp 1513 3879 3885
intro 3886
mp 2680 3887 1384
mp 3453 1384 3888
intro 3889
gen 3890
mp 2682 3413 3891
intro 3892
dne 3893
intro 3894
gen 3895
intro 3896
gen 3897
mp 3191 3351 3898
intro 3899
gen 3900
gen 3901
gen 3902
mp 1201 3150 3903
intro 3904
= 739 2616
imp 3906 89
all 3907
imp 3908 89
+ 2621 127
= 17 3910
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
imp 3909 3915
imp 3916 89
imp 3917 89
imp 2613 3918
imp 3919 89
imp 3920 89
imp 262 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 2641 104
imp 3929 3930
all 3931
all 3932
imp 1152 3933
all 3934
= 739 249
imp 3936 89
all 3937
imp 3938 89
+ 254 127
= 17 3940
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
imp 3939 3945
imp 3946 89
imp 3947 89
imp 2585 3948
imp 3949 89
imp 3950 89
imp 262 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 2596 104
imp 3959 3960
all 3961
all 3962
ind 1152
= 17 1
imp 3205 1035
spec 1037 17 1384
spec 3966 1 3967
mp 2596 3968 1384
subst 2558 1 51 3969 2560
spec 3966 5 3967
mp 3959 3971 1384
subst 3965 51 1 3970 3972
intro 3973
intro 3974
gen 3975
gen 3976
mp 3963 3964 3977
= 17 2653
imp 3979 89
imp 2652 3980
imp 3981 89
imp 3982 89
all 3983
= 169 1991
imp 3985 89
all 3986
imp 3987 89
imp 3988 303
all 3989
all 3990
s 944
* 3992 5
s 3993
= 308 3994
imp 3995 89
all 3996
imp 3997 89
* 1 3994
+ 3999 112
= 17 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
imp 3998 4005
imp 4006 89
imp 4007 89
imp 3991 4008
imp 4009 89
imp 4010 89
imp 262 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 2394 2469
imp 4020 89
imp 4021 89
imp 262 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 2678
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4019 4035
imp 948 1499
all 4037
all 4038
imp 4039 1051
imp 4040 89
imp 4041 89
imp 262 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 1066 1322
all 4051
all 4052
imp 4053 1101
imp 4054 89
imp 4055 89
imp 262 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4064 3379
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4050 4069
all 4070
spec 1123 112 1384
spec 4071 17 4072
spec 4036 5 4073
mp 3929 4074 1384
= 17 2676
imp 4076 89
imp 4030 4077
imp 4078 89
imp 4079 89
all 4080
= 739 3994
imp 4082 89
all 4083
imp 4084 89
+ 3999 127
= 17 4086
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
imp 4085 4091
imp 4092 89
imp 4093 89
imp 3991 4094
imp 4095 89
imp 4096 89
imp 262 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
= 169 2066
imp 4106 89
all 4107
imp 4108 89
imp 4109 1499
all 4110
all 4111
s 1930
* 4113 5
s 4114
= 308 4115
imp 4116 89
all 4117
imp 4118 89
* 1 4115
+ 4120 112
= 17 4121
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
imp 4119 4126
imp 4127 89
imp 4128 89
imp 4112 4129
imp 4130 89
imp 4131 89
imp 262 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 2442 2826
imp 4141 89
imp 4142 89
imp 262 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 3379
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4140 4156
spec 3409 112 3410
spec 4157 5 4158
mp 4105 4159 1384
= 112 17
= 127 1
* 17 263
= 4163 1
mp 4076 1384 1384
intro 4165
intro 4166
mp 4078 1384 4167
intro 4168
dne 4169
subst 2290 17 2676 4170 2302
= 4163 3377
= 739 1932
imp 4173 89
all 4174
imp 4175 89
+ 1937 127
= 17 4177
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
imp 4176 4182
imp 4183 89
imp 4184 89
imp 2394 4185
imp 4186 89
imp 4187 89
imp 262 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
= 1857 1993
imp 4197 89
all 4198
imp 4199 89
+ 1998 341
= 17 4201
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
imp 4200 4206
imp 4207 89
imp 4208 89
imp 2442 4209
imp 4210 89
imp 4211 89
imp 262 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4151 3965
imp 4220 4221
imp 3049 104
imp 2498 4223
all 4224
spec 4225 5 1384
spec 4222 1 4226
= 112 342
imp 4228 89
imp 4196 4229
mp 4196 1384 1384
intro 4231
intro 4232
mp 4230 1384 4233
intro 4234
dne 4235
mp 4196 4227 4236
mp 4030 1384 1384
intro 4238
intro 4239
mp 4078 1384 4240
intro 4241
dne 4242
mp 4030 4237 4243
refl 342
law 4245
subst 4172 5 1 4244 4246
subst 4164 2676 17 4171 4247
mp 4228 1384 1384
intro 4249
intro 4250
mp 4230 1384 4251
intro 4252
dne 4253
subst 4162 342 17 4248 4254
mp 4161 1384 4255
intro 4256
gen 4257
mp 4081 4160 4258
intro 4259
dne 4260
mp 37 1384 4261
intro 4262
gen 4263
mp 3984 4075 4264
intro 4265
dne 4266
intro 4267
intro 4268
gen 4269
gen 4270
intro 4271
gen 4272
mp 3935 3978 4273
gen 4274
mp 1154 3905 4275
intro 4276
imp 3984 89
= 112 2676
imp 4279 89
imp 4030 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
* 740 17
s 4286
= 7 4287
imp 4288 89
all 4289
imp 4290 89
* 1 4287
+ 4292 5
= 112 4293
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
imp 4291 4298
imp 4299 89
imp 4300 89
all 4301
= 341 275
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 273 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
all 4312
spec 522 5 1384
spec 4313 1 4314
spec 520 112 4315
= 127 3377
imp 4317 89
imp 4151 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
spec 4321 1 1384
= 127 255
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
imp 253 4329
imp 4330 89
= 263 275
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
imp 273 4336
imp 4337 89
= 263 295
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
imp 293 4343
imp 4344 89
imp 4338 4345
imp 1205 4346
all 4347
all 4348
= 169 1210
imp 4350 89
all 4351
imp 4352 89
+ 1215 17
= 127 4354
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
imp 4353 4359
imp 4360 89
imp 4361 89
imp 4349 4362
imp 4363 89
imp 4364 89
imp 4331 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
spec 4028 17 1384
* 51 17
s 4372
= 228 4373
imp 4374 89
all 4375
imp 4376 89
* 1 4373
+ 4378 51
= 112 4379
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 4377 4384
imp 4385 89
* 287 127
s 4387
= 1069 4388
imp 4389 89
all 4390
imp 4391 89
* 1 4388
+ 4393 1067
= 341 4394
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
imp 4392 4399
imp 4400 89
imp 903 4401
imp 1066 4402
all 4403
all 4404
imp 4405 4301
imp 4406 89
imp 4407 89
imp 4386 4408
imp 4409 89
spec 4368 5 1384
mp 4386 1384 1384
= 308 1991
imp 4413 89
all 4414
imp 4415 89
= 7 566
imp 4417 89
all 4418
imp 4419 89
* 1 566
+ 4421 5
= 263 4422
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
imp 4420 4427
imp 4428 89
s 307
* 4430 341
s 4431
= 286 4432
imp 4433 89
all 4434
imp 4435 89
* 1 4432
+ 4437 284
= 263 4438
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 4436 4443
imp 4444 89
imp 4429 4445
imp 4416 4446
* 287 263
s 4448
= 1486 4449
imp 4450 89
all 4451
imp 4452 89
* 1 4449
+ 4454 1484
= 700 4455
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
imp 4453 4460
imp 4461 89
imp 709 4462
imp 4109 4463
all 4464
spec 4465 5 1384
spec 4447 1 4466
= 1451 1930
imp 4468 89
all 4469
imp 4470 89
= 308 847
imp 4472 89
all 4473
imp 4474 89
= 1568 5
imp 4476 89
all 4477
imp 4478 89
imp 4479 1381
imp 4475 4480
spec 2285 263 2286
spec 4481 944 4482
mp 1066 4483 1384
spec 102 263 1384
mp 4471 4484 4485
mp 2610 4467 4486
mp 903 4487 1384
intro 4488
intro 4489
gen 4490
gen 4491
mp 4405 1384 4492
mp 4300 4493 1384
intro 4494
mp 4407 4412 4495
intro 4496
mp 4410 4411 4497
intro 4498
mp 4370 4371 4499
intro 4500
mp 4030 1384 4501
* 2614 17
s 4503
= 994 4504
imp 4505 89
all 4506
imp 4507 89
* 1 4504
+ 4509 992
= 112 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 4508 4515
imp 4516 89
= 739 4504
imp 4518 89
all 4519
imp 4520 89
+ 4509 127
= 112 4522
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
imp 4521 4527
imp 4528 89
* 3992 112
s 4530
= 1857 4531
imp 4532 89
all 4533
imp 4534 89
* 1 4531
+ 4536 341
= 127 4537
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
imp 4535 4542
imp 4543 89
= 7 4531
imp 4545 89
all 4546
imp 4547 89
+ 4536 5
= 127 4549
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
imp 4548 4554
imp 4555 89
imp 4556 4162
imp 4544 4557
* 4113 127
s 4559
= 169 4560
imp 4561 89
all 4562
imp 4563 89
* 1 4560
+ 4565 17
= 341 4566
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 4564 4571
imp 4572 89
= 7 4560
imp 4574 89
all 4575
imp 4576 89
+ 4565 5
= 341 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 4577 4583
imp 4584 89
imp 4585 104
imp 4573 4586
all 4587
= 169 566
imp 4589 89
all 4590
imp 4591 89
+ 4421 17
= 263 4593
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
imp 4592 4598
imp 4599 89
imp 4429 104
imp 4600 4601
all 4602
all 4603
= 700 644
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 642 4609
imp 4610 89
= 700 793
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 792 4616
imp 4617 89
imp 4618 104
imp 4611 4619
all 4620
all 4621
all 4622
spec 806 17 1384
spec 4623 5 4624
spec 4604 309 4625
spec 4588 112 4626
spec 4558 2676 4627
mp 4529 4628 1384
= 1857 740
imp 4630 89
all 4631
imp 4632 89
= 1929 944
imp 4634 89
all 4635
imp 4636 89
* 944 112
s 4638
= 7 4639
imp 4640 89
all 4641
imp 4642 89
* 1 4639
+ 4644 5
= 127 4645
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
imp 4643 4650
imp 4651 89
= 916 4531
imp 4653 89
all 4654
imp 4655 89
+ 4536 914
= 127 4657
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 4656 4662
imp 4663 89
imp 4652 4664
imp 4637 4665
imp 2610 4402
all 4667
spec 4668 127 1384
spec 4666 1 4669
spec 92 309 1384
mp 4633 4670 4671
mp 4300 4672 1384
mp 4517 4629 4673
mp 4279 4502 4674
intro 4675
mp 4282 4324 4676
intro 4677
mp 4323 1384 4678
intro 4679
gen 4680
mp 4302 4316 4681
intro 4682
dne 4683
intro 4684
mp 1050 1384 1384
intro 4686
intro 4687
mp 1052 1384 4688
intro 4689
dne 4690
mp 1050 4685 4691
intro 4692
mp 951 1384 1384
intro 4694
intro 4695
mp 1052 1384 4696
intro 4697
dne 4698
mp 951 4693 4699
intro 4700
mp 1053 1384 1384
intro 4702
intro 4703
mp 1055 1384 4704
intro 4705
dne 4706
mp 1053 4701 4707
intro 4708
mp 262 1384 1384
intro 4710
intro 4711
mp 1055 1384 4712
intro 4713
dne 4714
mp 262 4709 4715
intro 4716
mp 1056 4717 1384
mp 4285 1384 4718
intro 4719
gen 4720
mp 1058 1384 4721
intro 4722
dne 4723
mp 4278 1384 4724
intro 4725
gen 4726
mp 1061 1384 4727
intro 4728
dne 4729
intro 4730
gen 4731
gen 4732
gen 4733
mp 1124 4277 4734
intro 4735
= 5 51
= 17 51
= 739 4373
imp 4739 89
all 4740
imp 4741 89
+ 4378 127
= 112 4743
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 4742 4748
imp 4749 89
= 7 4373
imp 4751 89
all 4752
imp 4753 89
+ 4378 5
= 112 4755
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
imp 4754 4760
imp 4761 89
= 112 1
imp 4762 4763
imp 4750 4764
* 51 112
s 4766
= 169 4767
imp 4768 89
all 4769
imp 4770 89
* 1 4767
+ 4772 17
= 127 4773
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 4771 4778
imp 4779 89
= 7 4767
imp 4781 89
all 4782
imp 4783 89
+ 4772 5
= 127 4785
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 4784 4790
imp 4791 89
imp 4792 104
imp 4780 4793
all 4794
= 263 644
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 642 4800
imp 4801 89
= 263 793
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
imp 792 4807
imp 4808 89
imp 4809 104
imp 4802 4810
all 4811
all 4812
all 4813
spec 806 5 1384
spec 4814 1 4815
spec 804 0 4816
spec 4795 17 4817
spec 4765 51 4818
mp 1022 4819 1384
mp 262 4820 1384
intro 4821
mp 1022 1384 1384
intro 4823
intro 4824
mp 1024 1384 4825
intro 4826
dne 4827
mp 1022 4822 4828
intro 4829
mp 1010 1384 1384
intro 4831
intro 4832
mp 1024 1384 4833
intro 4834
dne 4835
mp 1010 4830 4836
intro 4837
mp 1025 1384 1384
intro 4839
intro 4840
mp 1027 1384 4841
intro 4842
dne 4843
mp 1025 4838 4844
intro 4845
mp 1027 1384 4712
intro 4847
dne 4848
mp 262 4846 4849
intro 4850
mp 1028 4851 1384
mp 4738 1384 4852
intro 4853
gen 4854
mp 1030 1384 4855
intro 4856
dne 4857
mp 4737 1384 4858
intro 4859
gen 4860
mp 1033 1384 4861
intro 4862
dne 4863
intro 4864
gen 4865
gen 4866
mp 1038 4736 4867
intro 4868
imp 1062 89
all 4870
imp 4871 89
imp 989 4872
all 4873
imp 1034 89
all 4875
imp 4876 89
ind 989
spec 4875 51 1384
spec 429 1 1384
mp 429 4879 4880
intro 4881
mp 4877 4878 4882
imp 2641 89
all 4884
imp 4885 89
* 1 17
spec 4884 4887 1384
* 112 263
s 4889
+ 4890 1
= 4891 2616
imp 4892 89
all 4893
imp 4894 89
+ 2621 4889
= 17 4896
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 4895 4901
imp 4902 89
imp 4903 89
imp 2613 4904
imp 4905 89
imp 4906 89
imp 262 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 1112 4915
* 112 700
s 4917
+ 4918 1
= 4919 957
imp 4920 89
all 4921
imp 4922 89
+ 962 4917
= 17 4924
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
imp 4923 4929
imp 4930 89
imp 4931 89
imp 2664 4932
imp 4933 89
imp 4934 89
imp 262 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 336 4943
all 4944
spec 985 17 1384
spec 4945 5 4946
spec 4916 1 4947
mp 943 4948 1384
mp 982 4888 4949
intro 4950
mp 4886 1384 4951
intro 4952
gen 4953
mp 988 1384 4954
intro 4955
dne 4956
intro 4957
gen 4958
mp 4874 4883 4959
gen 4960
mp 991 4869 4961
intro 4962
* 127 263
s 4964
+ 4965 1
= 4966 2616
imp 4967 89
all 4968
imp 4969 89
+ 2621 4964
= 17 4971
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
imp 4970 4976
imp 4977 89
imp 4978 89
imp 2613 4979
imp 4980 89
imp 4981 89
imp 262 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
* 341 700
s 4991
+ 4992 1
= 4993 3994
imp 4994 89
all 4995
imp 4996 89
+ 3999 4991
= 17 4998
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 4997 5003
imp 5004 89
imp 5005 89
imp 3991 5006
imp 5007 89
imp 5008 89
imp 262 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
= 7 563
imp 5018 89
all 5019
imp 5020 89
* 1 563
+ 5022 5
= 263 5023
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
imp 5021 5028
imp 5029 89
imp 5030 282
imp 3988 5031
all 5032
all 5033
imp 5034 89
imp 5005 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 709 282
imp 4109 5043
all 5044
all 5045
imp 5046 89
imp 4128 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
* 17 127
= 283 849
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
imp 846 5061
imp 5062 89
imp 5063 282
imp 267 5064
all 5065
all 5066
imp 5067 89
imp 324 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
all 5076
all 5077
spec 872 5 1384
spec 5078 1 5079
spec 870 307 5080
spec 5055 5056 5081
* 263 847
s 5083
+ 5084 1
= 5085 4115
imp 5086 89
all 5087
imp 5088 89
+ 4120 5083
= 17 5090
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
imp 5089 5095
imp 5096 89
imp 5097 89
imp 4112 5098
imp 5099 89
imp 5100 89
imp 262 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
s 1483
= 169 5110
imp 5111 89
all 5112
imp 5113 89
imp 5114 1322
all 5115
all 5116
* 700 283
s 5118
+ 5119 1
s 1991
* 5121 5
s 5122
= 5120 5123
imp 5124 89
all 5125
imp 5126 89
* 1 5123
+ 5128 5118
= 17 5129
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
imp 5127 5134
imp 5135 89
imp 5136 89
imp 5117 5137
imp 5138 89
imp 5139 89
imp 262 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
= 112 255
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
imp 253 5153
imp 5154 89
= 341 1491
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 1490 5160
imp 5161 89
imp 4309 5162
imp 4109 5163
all 5164
all 5165
= 112 5090
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
imp 5089 5171
imp 5172 89
imp 5173 89
imp 5166 5174
imp 5175 89
imp 5176 89
imp 5155 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
spec 5146 5 1384
spec 5180 1 1384
= 228 4767
imp 5185 89
all 5186
imp 5187 89
+ 4772 51
= 127 5189
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 5188 5194
imp 5195 89
= 376 944
imp 5197 89
all 5198
imp 5199 89
= 376 1930
imp 5201 89
all 5202
imp 5203 89
* 51 127
s 5205
= 7 5206
imp 5207 89
all 5208
imp 5209 89
* 1 5206
+ 5211 5
= 341 5212
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
imp 5210 5217
imp 5218 89
imp 5219 4762
imp 5204 5220
spec 5033 0 1384
spec 5221 51 5222
spec 434 341 1384
mp 5200 5223 5224
mp 5196 5225 1384
mp 262 1384 5226
= 5 700
imp 5228 89
* 287 341
s 5230
= 286 5231
imp 5232 89
all 5233
imp 5234 89
* 1 5231
+ 5236 284
= 263 5237
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 5235 5242
imp 5243 89
+ 287 1
= 5245 1991
imp 5246 89
all 5247
imp 5248 89
+ 4430 1
= 5250 2066
imp 5251 89
all 5252
imp 5253 89
* 4430 263
s 5255
= 7 5256
imp 5257 89
all 5258
imp 5259 89
* 1 5256
+ 5261 5
= 700 5262
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
imp 5260 5267
imp 5268 89
* 4430 127
s 5270
= 7 5271
imp 5272 89
all 5273
imp 5274 89
* 1 5271
+ 5276 5
= 341 5277
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
imp 5275 5282
imp 5283 89
imp 5269 5284
imp 5254 5285
* 1 847
imp 856 5030
imp 5114 5288
all 5289
spec 5290 6 1384
spec 5286 5287 5291
= 5250 6
imp 5293 89
all 5294
imp 5295 89
imp 1381 5296
spec 175 6 1384
spec 5297 700 5298
mp 1205 5299 1384
mp 5249 5292 5300
= 308 283
imp 5302 89
all 5303
imp 5304 89
* 307 263
s 5306
= 7 5307
imp 5308 89
all 5309
imp 5310 89
* 1 5307
+ 5312 5
= 700 5313
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
imp 5311 5318
imp 5319 89
= 1486 5256
imp 5321 89
all 5322
imp 5323 89
+ 5261 1484
= 700 5325
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
imp 5324 5330
imp 5331 89
imp 5320 5332
imp 5305 5333
* 287 700
s 5335
= 1309 5336
imp 5337 89
all 5338
imp 5339 89
* 1 5336
+ 5341 1307
= 847 5342
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 5340 5347
imp 5348 89
imp 856 5349
imp 1987 5350
all 5351
spec 5352 5 1384
spec 5334 1 5353
mp 1205 5354 1384
all 5290
s 1306
= 169 5357
imp 5358 89
all 5359
imp 5360 89
imp 5361 889
all 5362
all 5363
= 308 2066
imp 5365 89
all 5366
imp 5367 89
imp 800 5320
imp 5368 5369
imp 5364 5370
s 1416
= 169 5372
imp 5373 89
all 5374
imp 5375 89
* 168 283
s 5377
= 7 5378
imp 5379 89
all 5380
imp 5381 89
* 1 5378
+ 5383 5
= 1483 5384
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
imp 5382 5389
imp 5390 89
imp 5391 856
imp 5376 5392
all 5393
all 5394
imp 5030 856
imp 5114 5396
imp 5395 5397
all 5398
* 168 1483
s 5400
= 7 5401
imp 5402 89
all 5403
imp 5404 89
* 1 5401
+ 5406 5
= 1306 5407
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 5405 5412
imp 5413 89
imp 5414 888
imp 693 5415
all 5416
all 5417
imp 709 888
imp 896 5419
imp 5418 5420
all 5421
all 5422
* 168 1306
s 5424
= 7 5425
imp 5426 89
all 5427
imp 5428 89
* 1 5425
+ 5430 5
= 1416 5431
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
imp 5429 5436
imp 5437 89
= 1483 702
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
imp 699 5443
imp 5444 89
imp 5438 5445
imp 693 5446
all 5447
all 5448
= 847 819
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
imp 817 5454
imp 5455 89
imp 5456 5391
imp 896 5457
imp 5449 5458
all 5459
all 5460
all 5461
* 168 1416
s 5463
= 7 5464
imp 5465 89
all 5466
imp 5467 89
* 1 5464
+ 5469 5
= 1533 5470
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
imp 5468 5475
imp 5476 89
imp 5477 709
imp 693 5478
all 5479
all 5480
imp 903 5414
imp 896 5482
imp 5481 5483
all 5484
all 5485
all 5486
all 5487
= 1610 881
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
imp 879 5493
imp 5494 89
imp 5495 709
imp 693 5496
all 5497
all 5498
= 1416 702
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
imp 699 5504
imp 5505 89
imp 903 5506
imp 896 5507
imp 5499 5508
all 5509
all 5510
all 5511
all 5512
all 5513
spec 912 341 1384
spec 5514 127 5515
spec 5488 112 5516
spec 5462 17 5517
spec 5423 1930 5518
spec 5399 5 5519
spec 5371 1 5520
mp 5356 5521 1384
mp 3988 5522 1384
mp 282 5523 1384
mp 5030 5355 5524
mp 5244 5301 5525
intro 5526
= 25 847
imp 5528 89
all 5529
imp 5530 89
imp 3965 89
imp 5532 1381
imp 121 5533
spec 210 5 1384
spec 5534 700 5535
imp 1846 121
spec 462 5 1384
spec 5537 700 5538
mp 3988 5539 1384
mp 5531 5536 5540
mp 5229 5541 1384
mp 1205 5527 5542
mp 302 1384 5543
intro 5544
* 17 1483
s 5546
+ 5547 1
s 6
* 5549 127
s 5550
= 5548 5551
imp 5552 89
all 5553
imp 5554 89
* 1 5551
+ 5556 5546
= 341 5557
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
imp 5555 5562
imp 5563 89
subst 2690 5 700 1384 2698
s 2066
* 5566 127
s 5567
= 1486 5568
imp 5569 89
all 5570
imp 5571 89
* 1 5568
+ 5573 1484
= 341 5574
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
imp 5572 5579
imp 5580 89
* 1991 112
s 5582
= 7 5583
imp 5584 89
all 5585
imp 5586 89
* 1 5583
+ 5588 5
= 127 5589
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
imp 5587 5594
imp 5595 89
+ 1930 1
= 5597 5583
imp 5598 89
all 5599
imp 5600 89
+ 5588 700
= 127 5602
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 5601 5607
imp 5608 89
+ 1991 1
* 2066 127
s 5611
= 5610 5612
imp 5613 89
all 5614
imp 5615 89
* 1 5612
+ 5617 847
= 341 5618
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
imp 5616 5623
imp 5624 89
= 7 5612
imp 5626 89
all 5627
imp 5628 89
+ 5617 5
= 341 5630
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
imp 5629 5635
imp 5636 89
= 700 1
imp 5637 5638
imp 5625 5639
* 5110 341
s 5641
= 169 5642
imp 5643 89
all 5644
imp 5645 89
* 1 5642
+ 5647 17
= 263 5648
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
imp 5646 5653
imp 5654 89
= 7 5642
imp 5656 89
all 5657
imp 5658 89
+ 5647 5
= 263 5660
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
imp 5659 5665
imp 5666 89
imp 5667 104
imp 5655 5668
all 5669
= 169 5307
imp 5671 89
all 5672
imp 5673 89
+ 5312 17
= 700 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 5674 5680
imp 5681 89
imp 5320 104
imp 5682 5683
all 5684
all 5685
= 847 644
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 642 5691
imp 5692 89
= 847 793
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
imp 792 5698
imp 5699 89
imp 5700 104
imp 5693 5701
all 5702
all 5703
all 5704
spec 806 112 1384
spec 5705 17 5706
spec 5686 700 5707
spec 5670 263 5708
spec 5640 1 5709
* 1991 341
s 5711
= 5597 5712
imp 5713 89
all 5714
imp 5715 89
* 1 5712
+ 5717 700
= 263 5718
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
imp 5716 5723
imp 5724 89
= 5610 1991
imp 5726 89
all 5727
imp 5728 89
+ 2066 1
= 5730 2066
imp 5731 89
all 5732
imp 5733 89
* 2066 263
s 5735
= 7 5736
imp 5737 89
all 5738
imp 5739 89
* 1 5736
+ 5741 5
= 700 5742
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
imp 5740 5747
imp 5748 89
imp 5749 5637
imp 5734 5750
spec 5290 700 1384
spec 5751 263 5752
spec 92 1930 1384
mp 5729 5753 5754
mp 5725 5755 1384
mp 5609 5710 5756
= 169 607
imp 5758 89
all 5759
imp 5760 89
* 1 607
+ 5762 17
= 341 5763
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
imp 5761 5768
imp 5769 89
subst 5770 5 700 1384 1384
mp 5596 5757 5771
subst 5581 263 1 5772 1384
subst 5564 700 5 5565 5773
mp 302 1384 5774
intro 5775
mp 5229 5545 5776
intro 5777
dne 5778
intro 5779
intro 5780
gen 5781
gen 5782
mp 3991 1384 5783
mp 5005 5784 1384
intro 5785
mp 5008 5227 5786
intro 5787
mp 5011 5184 5788
intro 5789
mp 5182 5183 5790
intro 5791
intro 5792
mp 5034 1384 1384
intro 5794
intro 5795
mp 5036 1384 5796
intro 5797
dne 5798
mp 5034 5793 5799
intro 5800
mp 5005 1384 1384
intro 5802
intro 5803
mp 5036 1384 5804
intro 5805
dne 5806
mp 5005 5801 5807
intro 5808
mp 5037 5809 1384
mp 5148 1384 5810
intro 5811
gen 5812
mp 5039 1384 5813
intro 5814
dne 5815
mp 5109 1384 5816
intro 5817
gen 5818
mp 5042 5082 5819
intro 5820
dne 5821
intro 5822
mp 324 1384 1384
intro 5824
intro 5825
mp 933 1384 5826
intro 5827
dne 5828
mp 324 5823 5829
intro 5830
mp 932 1384 1384
intro 5832
intro 5833
mp 933 1384 5834
intro 5835
dne 5836
mp 932 5831 5837
intro 5838
mp 934 1384 1384
intro 5840
intro 5841
mp 936 1384 5842
intro 5843
dne 5844
mp 934 5839 5845
intro 5846
mp 936 1384 4712
intro 5848
dne 5849
mp 262 5847 5850
intro 5851
mp 937 5852 1384
mp 5017 1384 5853
intro 5854
gen 5855
mp 939 1384 5856
intro 5857
dne 5858
mp 4990 1384 5859
intro 5860
gen 5861
mp 942 1384 5862
intro 5863
dne 5864
intro 5865
gen 5866
gen 5867
gen 5868
mp 986 4963 5869
intro 5870
* 307 700
s 5872
= 7 5873
imp 5874 89
all 5875
imp 5876 89
* 1 5873
+ 5878 5
= 847 5879
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
imp 5877 5884
imp 5885 89
imp 5886 89
all 5887
imp 888 89
all 5889
imp 5890 89
= 1483 275
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
imp 273 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
all 5901
spec 522 263 1384
spec 5902 341 5903
spec 5891 5 5904
= 169 5873
imp 5906 89
all 5907
imp 5908 89
+ 5878 17
= 847 5910
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
imp 5909 5915
imp 5916 89
* 309 847
s 5918
= 7 5919
imp 5920 89
all 5921
imp 5922 89
* 1 5919
+ 5924 5
= 283 5925
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 5923 5930
imp 5931 89
* 309 263
s 5933
= 169 5934
imp 5935 89
all 5936
imp 5937 89
* 1 5934
+ 5939 17
= 700 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 5938 5945
imp 5946 89
= 7 5934
imp 5948 89
all 5949
imp 5950 89
+ 5939 5
= 700 5952
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
imp 5951 5957
imp 5958 89
imp 5959 104
imp 5947 5960
* 740 700
s 5962
= 169 5963
imp 5964 89
all 5965
imp 5966 89
* 1 5963
+ 5968 17
= 847 5969
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
imp 5967 5974
imp 5975 89
= 7 5963
imp 5977 89
all 5978
imp 5979 89
+ 5968 5
= 847 5981
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
imp 5980 5986
imp 5987 89
imp 5988 104
imp 5976 5989
all 5990
* 307 847
s 5992
= 169 5993
imp 5994 89
all 5995
imp 5996 89
* 1 5993
+ 5998 17
= 283 5999
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 5997 6004
imp 6005 89
= 7 5993
imp 6007 89
all 6008
imp 6009 89
+ 5998 5
= 283 6011
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
imp 6010 6016
imp 6017 89
imp 6018 104
imp 6006 6019
all 6020
all 6021
= 1483 644
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 642 6027
imp 6028 89
= 1483 793
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 792 6034
imp 6035 89
imp 6036 104
imp 6029 6037
all 6038
all 6039
all 6040
spec 806 341 1384
spec 6041 127 6042
spec 6022 17 6043
spec 5991 1 6044
spec 5961 5 6045
= 739 341
imp 6047 89
all 6048
imp 6049 89
imp 5932 5959
imp 6050 6051
imp 267 5392
all 6053
spec 6054 17 1384
spec 6052 1 6055
mp 1482 6056 1384
mp 5886 6057 1384
mp 4429 6046 6058
mp 4600 6059 1384
subst 5932 1 5 6060 1384
mp 5917 1384 6061
intro 6062
gen 6063
mp 5888 5905 6064
intro 6065
dne 6066
intro 6067
intro 6068
intro 6069
gen 6070
gen 6071
gen 6072
gen 6073
gen 6074
gen 6075
gen 6076
mp 913 5871 6077
intro 6078
imp 550 471
imp 380 6080
all 6081
+ 341 17
+ 6083 1
= 6084 5
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
imp 6082 6089
imp 6090 89
imp 6091 89
imp 380 6092
imp 6093 89
imp 6094 89
all 6095
+ 263 112
+ 6097 1
= 6098 5
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
imp 474 6103
imp 6104 89
imp 6105 89
imp 380 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
spec 484 113 1384
spec 6111 5 6112
imp 888 282
imp 1066 6114
all 6115
all 6116
imp 6117 89
imp 1136 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 856 826
imp 267 6127
all 6128
all 6129
imp 6130 89
all 6131
= 8 341
imp 6133 89
all 6134
imp 6135 89
imp 6136 471
imp 380 6137
all 6138
imp 888 826
imp 1066 6140
all 6141
all 6142
imp 6143 89
all 6144
imp 6145 89
imp 2263 6146
imp 6139 6147
imp 380 6148
= 1451 5
imp 6150 89
all 6151
imp 6152 89
imp 5391 826
imp 693 6154
all 6155
all 6156
imp 6157 89
all 6158
imp 6159 89
imp 6153 6160
imp 474 6161
imp 380 6162
all 6163
= 1306 702
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
imp 699 6169
imp 6170 89
imp 6171 826
imp 693 6172
all 6173
all 6174
imp 6175 89
all 6176
imp 6177 89
imp 4479 6178
imp 474 6179
imp 380 6180
all 6181
all 6182
spec 839 127 1384
spec 6183 112 6184
spec 6164 17 6185
spec 6149 1 6186
mp 380 6187 1384
mp 6082 6188 1384
= 1285 6083
imp 6190 89
all 6191
imp 6192 89
= 1341 6097
imp 6194 89
all 6195
imp 6196 89
imp 6102 2263
imp 6197 6198
= 1451 17
imp 6200 89
all 6201
imp 6202 89
imp 108 6153
imp 6203 6204
all 6205
spec 125 127 1384
spec 6206 3659 6207
spec 6199 1 6208
= 3659 3659
spec 6191 5 1384
refl 3659
law 6212
mp 6210 6211 6213
intro 6214
mp 6193 6209 6215
mp 6088 6216 1384
mp 1391 6189 6217
imp 5391 282
imp 1205 6219
all 6220
all 6221
imp 6222 89
imp 1893 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
* 740 112
s 6232
= 739 6233
imp 6234 89
all 6235
imp 6236 89
* 1 6233
+ 6238 127
= 5 6239
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 6237 6244
imp 6245 89
= 127 5023
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
imp 5021 6251
imp 6252 89
= 112 5023
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
imp 5021 6258
imp 6259 89
imp 6253 6260
imp 1066 6261
all 6262
all 6263
imp 6264 89
imp 6246 6265
imp 6266 89
imp 6267 89
all 6268
imp 6136 598
imp 380 6270
all 6271
= 8 263
imp 6273 89
all 6274
imp 6275 89
imp 6276 679
imp 380 6277
all 6278
* 944 127
s 6280
= 169 6281
imp 6282 89
all 6283
imp 6284 89
* 1 6281
+ 6286 17
= 5 6287
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
imp 6285 6292
imp 6293 89
= 341 702
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
imp 699 6299
imp 6300 89
imp 6301 716
imp 1205 6302
all 6303
all 6304
imp 6305 89
imp 6294 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 467 6311
imp 6279 6312
imp 675 6313
imp 467 554
imp 380 6315
all 6316
= 5 4593
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
imp 4592 6322
imp 6323 89
= 263 849
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
imp 846 6329
imp 6330 89
= 112 849
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
imp 846 6336
imp 6337 89
imp 6331 6338
imp 693 6339
all 6340
all 6341
imp 6342 89
imp 6324 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 550 6348
imp 6317 6349
imp 546 6350
all 6351
spec 732 1 1384
spec 731 5 6353
spec 6352 112 6354
spec 6314 17 6355
mp 439 6356 1384
mp 6272 6357 1384
= 6098 17
imp 6359 89
all 6360
imp 6361 89
= 113 6097
imp 6363 89
all 6364
imp 6365 89
+ 700 127
= 128 6367
imp 6368 89
all 6369
imp 6370 89
+ 6367 1
= 6372 5
imp 6373 89
all 6374
imp 6375 89
imp 6376 811
imp 6371 6377
= 1285 17
imp 6379 89
all 6380
imp 6381 89
imp 108 1391
imp 6382 6383
all 6384
spec 125 17 1384
spec 6385 6083 6386
spec 6378 5 6387
+ 17 341
= 6389 6083
spec 6364 341 1384
spec 3607 341 3608
mp 6390 6391 6392
intro 6393
mp 6366 6388 6394
mp 6362 6395 1384
mp 117 6358 6396
imp 5414 282
imp 1925 6398
all 6399
all 6400
imp 6401 89
imp 1945 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
spec 6408 1 1384
imp 888 6260
imp 1066 6412
all 6413
all 6414
imp 6415 89
imp 6246 6416
imp 6417 89
spec 6226 17 1384
mp 6246 1384 1384
= 341 5313
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
imp 5311 6425
imp 6426 89
= 127 5313
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
imp 5311 6432
imp 6433 89
imp 6427 6434
imp 4475 6435
= 341 849
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 846 6441
imp 6442 89
imp 6331 6443
imp 1925 6444
all 6445
spec 6446 5 1384
spec 6436 1 6447
mp 1066 6448 1384
* 307 283
s 6450
= 7 6451
imp 6452 89
all 6453
imp 6454 89
* 1 6451
+ 6456 5
= 1483 6457
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
imp 6455 6462
imp 6463 89
imp 6464 6427
imp 4475 6465
imp 5414 6331
imp 1925 6467
all 6468
spec 6469 5 1384
spec 6466 1 6470
mp 1066 6471 1384
mp 888 6472 1384
mp 6253 6449 6473
intro 6474
intro 6475
gen 6476
gen 6477
mp 6415 6420 6478
intro 6479
mp 6418 6419 6480
intro 6481
mp 6228 6411 6482
intro 6483
intro 6484
mp 6264 1384 1384
intro 6486
intro 6487
mp 6266 1384 6488
intro 6489
dne 6490
mp 6264 6485 6491
intro 6492
intro 6420
intro 6494
mp 6266 1384 6495
intro 6496
dne 6497
mp 6246 6493 6498
intro 6499
mp 6267 6500 1384
mp 6410 1384 6501
intro 6502
gen 6503
mp 6269 6397 6504
intro 6505
dne 6506
mp 6231 1384 6507
intro 6508
gen 6509
mp 6132 6218 6510
intro 6511
dne 6512
intro 6513
mp 6088 1384 1384
intro 6515
intro 6516
mp 6090 1384 6517
intro 6518
dne 6519
mp 6088 6514 6520
intro 6521
mp 6082 1384 1384
intro 6523
intro 6524
mp 6090 1384 6525
intro 6526
dne 6527
mp 6082 6522 6528
intro 6529
mp 6091 1384 1384
intro 6531
intro 6532
mp 6093 1384 6533
intro 6534
dne 6535
mp 6091 6530 6536
intro 6537
mp 380 1384 1384
intro 6539
intro 6540
mp 6093 1384 6541
intro 6542
dne 6543
mp 380 6538 6544
intro 6545
mp 6094 6546 1384
mp 6126 1384 6547
intro 6548
gen 6549
mp 6096 6113 6550
intro 6551
dne 6552
gen 6553
gen 6554
gen 6555
gen 6556
mp 873 6079 6557
intro 6558
= 169 127
imp 6560 89
all 6561
imp 6562 89
imp 856 6260
imp 6563 6564
all 6565
all 6566
imp 6567 89
all 6568
imp 6569 89
imp 467 6570
all 6571
= 25 17
imp 6573 89
all 6574
imp 6575 89
spec 6571 5 1384
spec 92 5 1384
mp 6576 6577 6578
intro 6579
= 169 309
imp 6581 89
all 6582
imp 6583 89
imp 6584 6564
all 6585
all 6586
imp 6587 89
all 6588
imp 6589 89
imp 605 6590
imp 6571 6591
all 6592
= 2 17
imp 6594 89
all 6595
imp 6596 89
imp 399 827
all 6598
all 6599
imp 6600 89
all 6601
imp 6602 89
imp 6597 6603
ind 6571
= 0 275
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
imp 273 6610
imp 6611 89
imp 5030 6612
imp 399 6613
all 6614
all 6615
spec 6601 0 1384
= 308 0
imp 6618 89
all 6619
imp 6620 89
imp 97 1381
imp 6621 6622
spec 2285 0 2286
spec 6623 5 6624
mp 399 6625 1384
mp 6597 6626 2304
mp 2275 2276 6627
intro 6628
dne 6629
intro 6630
intro 6631
gen 6632
gen 6633
mp 6616 6617 6634
intro 6635
intro 6636
mp 6604 6605 6637
mp 467 1384 1384
= 169 740
imp 6640 89
all 6641
imp 6642 89
imp 888 716
imp 6643 6644
all 6645
all 6646
imp 6647 89
all 6648
imp 6649 89
imp 5320 89
all 6651
imp 856 89
all 6653
imp 6654 89
= 283 275
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
imp 273 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
all 6665
spec 522 341 1384
spec 6666 127 6667
spec 6655 5 6668
imp 5391 6338
imp 948 6670
all 6671
all 6672
imp 6673 89
all 6674
imp 6675 89
* 309 341
s 6677
= 169 6678
imp 6679 89
all 6680
imp 6681 89
* 1 6678
+ 6683 17
= 5 6684
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
imp 6682 6689
imp 6690 89
imp 6443 6338
imp 267 6692
all 6693
all 6694
imp 6695 89
imp 6691 6696
imp 6697 89
imp 6698 89
all 6699
= 59 263
imp 6701 89
all 6702
imp 6703 89
imp 6136 6704
imp 380 6705
all 6706
* 740 263
s 6708
= 169 6709
imp 6710 89
all 6711
imp 6712 89
* 1 6709
+ 6714 17
= 5 6715
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 6713 6720
imp 6721 89
= 263 881
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
imp 879 6727
imp 6728 89
= 112 881
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
imp 879 6734
imp 6735 89
imp 6729 6736
imp 1066 6737
all 6738
all 6739
imp 6740 89
imp 6722 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 6136 6746
imp 6707 6747
imp 1266 6748
= 376 263
imp 6750 89
all 6751
imp 6752 89
= 59 700
imp 6754 89
all 6755
imp 6756 89
imp 467 6757
imp 380 6758
all 6759
= 5 5910
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
imp 5909 6765
imp 6766 89
= 700 5384
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
imp 5382 6772
imp 6773 89
= 112 5384
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
imp 5382 6779
imp 6780 89
imp 6774 6781
imp 693 6782
all 6783
all 6784
imp 6785 89
imp 6767 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 6276 6791
imp 6760 6792
imp 6753 6793
all 6794
= 847 702
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
imp 699 6800
imp 6801 89
imp 6802 716
imp 693 6803
all 6804
all 6805
imp 6806 89
imp 689 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 467 6812
imp 682 6813
imp 675 6814
all 6815
all 6816
spec 732 5 1384
spec 6817 112 6818
spec 6795 17 6819
spec 6749 1 6820
mp 546 6821 1384
= 8 700
imp 6823 89
all 6824
imp 6825 89
imp 6826 6704
imp 380 6827
spec 6828 1 1384
mp 380 6829 1384
= 128 263
imp 6831 89
all 6832
imp 6833 89
= 25 341
imp 6835 89
all 6836
imp 6837 89
imp 1391 108
imp 6838 6839
spec 125 1 1384
spec 124 112 6841
spec 6840 341 6842
mp 550 6843 1384
mp 6834 6844 1384
mp 6276 6830 6845
intro 6846
intro 6847
gen 6848
mp 557 6822 6849
= 1451 127
imp 6851 89
all 6852
imp 6853 89
imp 4479 108
imp 5531 6855
spec 124 263 6841
spec 6856 112 6857
* 309 700
s 6859
= 7 6860
imp 6861 89
all 6862
imp 6863 89
* 1 6860
+ 6865 5
= 847 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 6864 6871
imp 6872 89
= 8 847
imp 6874 89
all 6875
imp 6876 89
imp 6873 6877
= 8 283
imp 6879 89
all 6880
imp 6881 89
imp 888 6882
all 6883
= 8 1483
imp 6885 89
all 6886
imp 6887 89
imp 5898 6888
all 6889
all 6890
spec 737 263 1384
spec 6891 341 6892
spec 6884 17 6893
spec 6878 1 6894
mp 5320 6895 1384
mp 6826 6858 6896
mp 6854 6897 1384
mp 550 6850 6898
imp 5414 6736
imp 2610 6900
all 6901
all 6902
imp 6903 89
all 6904
imp 6905 89
spec 6904 1 1384
= 5 341
imp 6908 89
= 308 700
imp 6910 89
all 6911
imp 6912 89
= 263 6011
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
imp 6010 6918
imp 6919 89
= 127 6011
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 6010 6925
imp 6926 89
imp 6920 6927
imp 6913 6928
= 341 5384
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 5382 6934
imp 6935 89
imp 6774 6936
imp 1205 6937
all 6938
spec 6939 5 1384
spec 6929 1 6940
mp 267 6941 1384
* 307 1483
s 6943
= 7 6944
imp 6945 89
all 6946
imp 6947 89
* 1 6944
+ 6949 5
= 1306 6950
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
imp 6948 6955
imp 6956 89
imp 6957 6920
imp 6913 6958
imp 5438 6774
imp 1205 6960
all 6961
spec 6962 5 1384
spec 6959 1 6963
mp 267 6964 1384
mp 5391 6965 1384
mp 6443 6942 6966
intro 6967
= 25 263
imp 6969 89
all 6970
imp 6971 89
spec 5534 341 5535
spec 5537 341 5538
mp 948 6974 1384
mp 6972 6973 6975
mp 6909 6976 1384
mp 267 6968 6977
mp 6338 1384 6978
intro 6979
* 6 847
s 6981
= 169 6982
imp 6983 89
all 6984
imp 6985 89
* 1 6982
+ 6987 17
= 127 6988
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 6986 6993
imp 6994 89
subst 2690 5 341 1384 2698
* 944 283
s 6997
= 7 6998
imp 6999 89
all 7000
imp 7001 89
* 1 6998
+ 7003 5
= 1483 7004
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 7002 7009
imp 7010 89
* 1930 847
s 7012
= 7 7013
imp 7014 89
all 7015
imp 7016 89
* 1 7013
+ 7018 5
= 127 7019
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
imp 7017 7024
imp 7025 89
= 739 6998
imp 7027 89
all 7028
imp 7029 89
+ 7003 127
= 1483 7031
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
imp 7030 7036
imp 7037 89
* 1930 1483
s 7039
= 1857 7040
imp 7041 89
all 7042
imp 7043 89
* 1 7040
+ 7045 341
= 1306 7046
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
imp 7044 7051
imp 7052 89
= 7 7040
imp 7054 89
all 7055
imp 7056 89
+ 7045 5
= 1306 7058
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
imp 7057 7063
imp 7064 89
imp 7065 4162
imp 7053 7066
* 1991 1306
s 7068
= 169 7069
imp 7070 89
all 7071
imp 7072 89
* 1 7069
+ 7074 17
= 1416 7075
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
imp 7073 7080
imp 7081 89
= 7 7069
imp 7083 89
all 7084
imp 7085 89
+ 7074 5
= 1416 7087
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
imp 7086 7092
imp 7093 89
imp 7094 104
imp 7082 7095
all 7096
* 307 1416
s 7098
= 169 7099
imp 7100 89
all 7101
imp 7102 89
* 1 7099
+ 7104 17
= 1533 7105
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 7103 7110
imp 7111 89
= 7 7099
imp 7113 89
all 7114
imp 7115 89
+ 7104 5
= 1533 7117
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
imp 7116 7122
imp 7123 89
imp 7124 104
imp 7112 7125
all 7126
all 7127
= 1610 644
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
imp 642 7133
imp 7134 89
= 1610 793
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
imp 792 7140
imp 7141 89
imp 7142 104
imp 7135 7143
all 7144
all 7145
all 7146
spec 806 283 1384
spec 7147 847 7148
spec 7128 341 7149
spec 7097 112 7150
spec 7067 1 7151
mp 7038 7152 1384
mp 7011 7153 1384
subst 7026 112 1 7154 1384
intro 7155
* 6 1483
s 7157
= 169 7158
imp 7159 89
all 7160
imp 7161 89
* 1 7158
+ 7163 17
= 1306 7164
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
imp 7162 7169
imp 7170 89
= 1 263
refl 341
law 7173
subst 7172 341 5 6996 7174
subst 7171 5 341 7175 1384
mp 7011 7156 7176
subst 6995 341 5 6996 7177
mp 6338 1384 7178
intro 7179
mp 6909 6980 7180
intro 7181
dne 7182
intro 7183
intro 7184
gen 7185
gen 7186
mp 6673 6907 7187
intro 7188
intro 7189
mp 6695 1384 1384
intro 7191
intro 7192
mp 6697 1384 7193
intro 7194
dne 7195
mp 6695 7190 7196
intro 7197
mp 6691 1384 1384
intro 7199
intro 7200
mp 6697 1384 7201
intro 7202
dne 7203
mp 6691 7198 7204
intro 7205
mp 6698 7206 1384
mp 6906 1384 7207
intro 7208
gen 7209
mp 6700 6899 7210
intro 7211
dne 7212
mp 6676 1384 7213
intro 7214
gen 7215
mp 6652 6669 7216
intro 7217
dne 7218
mp 6650 1384 7219
intro 7220
gen 7221
mp 6569 6639 7222
intro 7223
dne 7224
intro 7225
= 25 168
imp 7227 89
all 7228
imp 7229 89
imp 186 108
imp 7230 7231
spec 124 193 6841
spec 7232 17 7233
spec 102 1 1384
mp 102 7234 7235
mp 605 7236 1384
mp 467 7226 7237
intro 7238
intro 7239
gen 7240
mp 6593 6638 7241
mp 6572 6580 7242
intro 7243
intro 7244
intro 7245
gen 7246
gen 7247
gen 7248
gen 7249
mp 840 6559 7250
intro 7251
+ 652 5
= 7253 341
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
imp 792 7258
imp 7259 89
+ 652 17
= 7261 341
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
imp 642 7266
imp 7267 89
= 308 6678
imp 7269 89
all 7270
imp 7271 89
* 6678 1
+ 7273 112
= 7274 263
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
imp 7272 7279
imp 7280 89
= 7 6678
imp 7282 89
all 7283
imp 7284 89
+ 7273 5
= 7286 263
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
imp 7285 7291
imp 7292 89
imp 7293 3965
imp 7281 7294
* 6709 1
+ 7296 17
= 7297 700
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
imp 6713 7302
imp 7303 89
= 7 6709
imp 7305 89
all 7306
imp 7307 89
+ 7296 5
= 7309 700
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 7308 7314
imp 7315 89
imp 7316 104
imp 7304 7317
all 7318
= 763 847
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
imp 762 7324
imp 7325 89
= 491 847
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
imp 489 7331
imp 7332 89
imp 7333 104
imp 7326 7334
all 7335
all 7336
spec 782 127 1384
spec 7337 268 7338
spec 7319 5 7339
spec 7295 1 7340
+ 6683 5
= 263 7342
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
imp 7285 7347
imp 7348 89
imp 7349 7293
* 695 1
+ 7351 5
= 7352 700
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 699 7357
imp 7358 89
imp 709 7359
all 7360
= 847 275
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
imp 273 7366
imp 7367 89
= 505 847
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
imp 273 7373
imp 7374 89
imp 7368 7375
all 7376
all 7377
spec 787 127 1384
spec 7378 112 7379
spec 7361 17 7380
spec 7350 5 7381
mp 651 7382 1384
mp 7268 7341 7383
spec 7350 1 7381
mp 800 7385 1384
mp 7260 7384 7386
intro 7387
intro 7388
gen 7389
gen 7390
gen 7391
gen 7392
gen 7393
mp 807 7252 7394
intro 7395
mp 273 1384 1384
intro 7397
intro 7398
mp 281 1384 7399
intro 7400
dne 7401
mp 273 1384 7402
mp 279 1384 1384
intro 7404
intro 7405
mp 281 1384 7406
intro 7407
dne 7408
spec 7263 1 1384
* 610 5
+ 7411 17
= 7412 1
= 1 341
refl 127
law 7415
subst 7414 127 275 1384 7416
= 7412 42
= 652 643
spec 66 269 1384
spec 7419 1 7420
refl 505
law 7422
subst 7418 504 274 7421 7423
subst 7413 275 127 7417 7424
mp 506 7410 7425
intro 7426
mp 7265 1384 7427
intro 7428
gen 7429
mp 278 7409 7430
intro 7431
dne 7432
mp 509 7403 7433
intro 7434
intro 7435
gen 7436
gen 7437
gen 7438
gen 7439
mp 788 7396 7440
intro 7441
imp 749 89
all 7443
+ 310 17
= 745 7445
+ 1 127
= 7447 3606
= 127 112
imp 7448 7449
= 3585 13
= 341 5
imp 7451 7452
all 7453
spec 46 112 1384
spec 7454 17 7455
spec 7450 310 7456
+ 4286 127
= 7458 1
= 263 1
* 740 1
+ 7461 112
+ 4286 112
= 7462 7463
imp 467 3965
imp 121 7465
spec 214 5 1384
spec 7466 1 7467
= 308 740
imp 7469 89
all 7470
imp 7471 89
= 739 944
imp 7473 89
all 7474
imp 7475 89
+ 1086 112
= 7477 263
+ 7461 127
= 7479 263
imp 7480 204
imp 7478 7481
imp 7476 7482
= 1857 1930
imp 7484 89
all 7485
imp 7486 89
+ 1209 127
= 7488 700
* 944 1
+ 7490 341
= 7491 700
imp 7492 204
imp 7489 7493
imp 7487 7494
all 7495
= 1929 1991
imp 7497 89
all 7498
imp 7499 89
+ 1931 341
= 7501 847
* 1930 1
+ 7503 17
= 7504 847
imp 7505 204
imp 7502 7506
imp 7500 7507
all 7508
all 7509
= 739 2066
imp 7511 89
all 7512
imp 7513 89
+ 1992 112
= 7515 283
* 1991 1
+ 7517 17
= 7518 283
imp 7519 204
imp 7516 7520
imp 7514 7521
all 7522
all 7523
all 7524
= 745 1483
= 748 1483
imp 7527 204
imp 7526 7528
imp 744 7529
all 7530
all 7531
all 7532
all 7533
spec 757 341 1384
spec 7534 127 7535
spec 7525 17 7536
spec 7510 112 7537
spec 7496 1 7538
spec 7483 5 7539
mp 7472 7540 1384
mp 749 7541 1384
mp 746 7542 1384
mp 108 7468 7543
= 1857 944
imp 7545 89
all 7546
imp 7547 89
= 7458 263
= 7462 263
imp 7550 467
imp 7549 7551
imp 7548 7552
= 1929 1930
imp 7554 89
all 7555
imp 7556 89
+ 1209 341
= 7558 700
+ 7490 127
= 7560 700
imp 7561 204
imp 7559 7562
imp 7557 7563
all 7564
= 5597 1991
imp 7566 89
all 7567
imp 7568 89
+ 1931 263
= 7570 847
imp 7571 7506
imp 7569 7572
all 7573
all 7574
spec 7525 112 7536
spec 7575 17 7576
spec 7565 5 7577
spec 7553 1 7578
mp 744 7579 1384
mp 746 7580 1384
mp 749 7581 1384
mp 204 7544 7582
subst 2690 5 1 7583 2698
subst 2558 1 5 7584 2560
refl 7445
law 7586
subst 7464 5 1 7585 7587
= 1 7477
refl 748
law 7590
subst 7589 748 341 1384 7591
subst 7460 748 7445 7588 7592
subst 7459 341 7445 7593 1384
mp 7446 7457 7594
mp 4161 1384 7595
intro 7596
gen 7597
mp 7444 1384 7598
intro 7599
dne 7600
mp 37 1384 7601
intro 7602
gen 7603
mp 766 1384 7604
intro 7605
dne 7606
intro 7607
mp 774 1384 1384
intro 7609
intro 7610
mp 776 1384 7611
intro 7612
dne 7613
mp 774 7608 7614
intro 7615
mp 489 1384 1384
intro 7617
intro 7618
mp 776 1384 7619
intro 7620
dne 7621
mp 489 7616 7622
intro 7623
mp 777 7624 1384
intro 7625
mp 767 1384 1384
intro 7627
intro 7628
mp 769 1384 7629
intro 7630
dne 7631
mp 767 7626 7632
intro 7633
mp 762 1384 1384
intro 7635
intro 7636
mp 769 1384 7637
intro 7638
dne 7639
mp 762 7634 7640
intro 7641
mp 770 7642 1384
intro 7643
intro 7644
gen 7645
gen 7646
gen 7647
gen 7648
mp 783 7442 7649
intro 7650
s 7458
+ 7652 1
= 7653 7458
imp 7654 89
all 7655
imp 7656 89
spec 181 745 1384
+ 7477 1
= 7659 7458
imp 7660 89
all 7661
imp 7662 89
= 7653 7477
imp 7664 89
all 7665
imp 7666 89
+ 4638 341
s 7668
+ 7669 1
* 944 17
+ 7671 127
= 7670 7672
imp 7673 89
all 7674
imp 7675 89
+ 7672 1
= 7677 5
imp 7678 89
all 7679
imp 7680 89
= 7670 5
imp 7682 89
all 7683
imp 7684 89
imp 7681 7685
imp 7676 7686
* 1930 127
+ 7688 263
s 7689
+ 7690 1
= 7691 17
imp 7692 89
all 7693
imp 7694 89
= 7691 5
imp 7696 89
all 7697
imp 7698 89
imp 108 7699
imp 7695 7700
all 7701
s 745
spec 125 7703 1384
spec 7702 748 7704
spec 7687 745 7705
+ 4286 740
+ 7707 1
= 7708 7477
imp 7709 89
all 7710
imp 7711 89
= 7653 7707
imp 7713 89
all 7714
imp 7715 89
+ 4638 944
= 7670 7717
imp 7718 89
all 7719
imp 7720 89
+ 7717 1
= 7722 5
imp 7723 89
all 7724
imp 7725 89
imp 7726 7685
imp 7721 7727
+ 310 309
spec 7702 7729 7704
spec 7728 748 7730
+ 4286 309
+ 7732 1
= 7733 7707
imp 7734 89
all 7735
imp 7736 89
= 7653 7732
imp 7738 89
all 7739
imp 7740 89
+ 4638 740
= 7670 7742
imp 7743 89
all 7744
imp 7745 89
+ 7742 1
= 7747 5
imp 7748 89
all 7749
imp 7750 89
imp 7751 7685
imp 7746 7752
+ 310 307
spec 7702 7754 7704
spec 7753 7729 7755
= 7703 7754
= 7652 1
imp 7758 7685
spec 110 7703 1384
spec 7759 7754 7760
= 1 7732
addS 310 112
law 7763
refl 7754
law 7765
subst 7762 7754 7703 7764 7766
mp 7757 7761 7767
mp 7741 7756 7768
+ 4286 1
= 7770 4286
imp 7771 89
all 7772
imp 7773 89
+ 4638 1
= 7775 4638
imp 7776 89
all 7777
imp 7778 89
+ 4638 5
= 7747 7780
imp 7781 89
all 7782
imp 7783 89
imp 1865 7784
imp 7779 7785
+ 7688 1
= 7787 7688
imp 7788 89
all 7789
imp 7790 89
+ 7688 17
+ 7792 1
+ 7688 5
= 7793 7794
imp 7795 89
all 7796
imp 7797 89
imp 108 7798
imp 7791 7799
all 7800
+ 5711 1
= 7802 112
imp 7803 89
all 7804
imp 7805 89
+ 5711 17
+ 7807 1
= 7808 135
imp 7809 89
all 7810
imp 7811 89
imp 108 7812
imp 7806 7813
all 7814
all 7815
spec 144 310 1384
spec 7816 310 7817
spec 7801 307 7818
spec 7786 309 7819
spec 92 310 1384
mp 7774 7820 7821
mp 744 7822 1384
mp 7737 7769 7823
mp 7716 7731 7824
+ 1086 1
= 7826 7477
imp 7827 89
all 7828
imp 7829 89
= 7708 1086
imp 7831 89
all 7832
imp 7833 89
= 7722 7671
imp 7835 89
all 7836
imp 7837 89
+ 7671 1
= 7839 5
imp 7840 89
all 7841
imp 7842 89
imp 7843 7726
imp 7838 7844
+ 7688 1930
+ 7846 1
= 7847 17
imp 7848 89
all 7849
imp 7850 89
= 7847 5
imp 7852 89
all 7853
imp 7854 89
imp 108 7855
imp 7851 7856
all 7857
spec 125 7729 1384
spec 7858 747 7859
spec 7845 748 7860
* 740 168
+ 7862 1
= 7863 1086
imp 7864 89
all 7865
imp 7866 89
= 7708 7862
imp 7868 89
all 7869
imp 7870 89
* 944 307
= 7722 7872
imp 7873 89
all 7874
imp 7875 89
+ 7872 1
= 7877 5
imp 7878 89
all 7879
imp 7880 89
imp 7881 7726
imp 7876 7882
* 309 6
spec 7858 7884 7859
spec 7883 747 7885
= 7729 7884
= 7707 1
imp 7888 7726
spec 110 7729 1384
spec 7889 7884 7890
= 1 7862
mulS 309 5
law 7893
refl 7884
law 7895
subst 7892 7884 7729 7894 7896
mp 7887 7891 7897
mp 7871 7886 7898
= 7877 1209
imp 7900 89
all 7901
imp 7902 89
imp 1381 7903
imp 4637 7904
= 5597 1930
imp 7906 89
all 7907
imp 7908 89
* 1930 17
+ 7910 1
= 7911 1931
imp 7912 89
all 7913
imp 7914 89
imp 108 7915
imp 7909 7916
all 7917
= 5610 112
imp 7919 89
all 7920
imp 7921 89
* 1991 17
+ 7923 1
= 7924 148
imp 7925 89
all 7926
imp 7927 89
imp 108 7928
imp 7922 7929
all 7930
all 7931
spec 157 309 1384
spec 7932 309 7933
spec 7918 6 7934
spec 7905 1 7935
mp 4633 7936 4671
mp 186 7937 1384
mp 7867 7899 7938
mp 7834 7861 7939
= 748 748
spec 7828 17 1384
mp 7941 7942 7591
intro 7943
mp 7830 7940 7944
mp 7712 7825 7945
mp 7667 7706 7946
= 748 745
= 7477 1
imp 7949 7681
spec 110 748 1384
spec 7950 745 7951
= 1 7458
refl 745
law 7954
subst 7953 745 341 1384 7955
subst 7949 341 745 7956 1384
mp 7948 7952 7957
mp 7663 7947 7958
mp 7657 7658 7959
intro 7960
imp 204 89
spec 221 1 1384
spec 220 5 7963
mp 7962 7964 1384
mp 186 7961 7965
intro 7966
dne 7967
intro 7968
intro 7969
intro 7970
gen 7971
gen 7972
gen 7973
gen 7974
gen 7975
gen 7976
mp 758 7651 7977
intro 7978
+ 5 274
= 7980 127
spec 6836 274 1384
* 5 610
+ 17 7983
= 7984 1
= 25 42
spec 15 5 1384
spec 7986 274 7987
subst 7985 275 127 7417 7988
mp 7981 7982 7989
intro 7990
mp 6838 1384 7991
intro 7992
gen 7993
mp 278 7409 7994
intro 7995
dne 7996
intro 7997
gen 7998
gen 7999
gen 8000
gen 8001
mp 738 7979 8002
intro 8003
* 6 341
s 8005
* 8006 1
* 6678 17
s 8008
= 8007 8009
imp 8010 89
all 8011
imp 8012 89
imp 340 8013
all 8014
imp 8015 89
all 8016
imp 204 554
imp 380 8018
all 8019
* 6 263
s 8021
* 8022 1
* 5307 17
s 8024
= 8023 8025
imp 8026 89
all 8027
imp 8028 89
imp 605 8029
all 8030
imp 8031 89
all 8032
imp 8033 89
imp 8020 8034
imp 546 8035
spec 624 17 1384
spec 8036 5 8037
mp 675 8038 1384
mp 682 8039 1384
+ 6683 112
= 5 8041
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
imp 7272 8046
imp 8047 89
imp 856 6338
imp 267 8049
all 8050
all 8051
imp 8052 89
imp 8048 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
s 7411
* 609 341
+ 8060 17
* 8059 8061
+ 341 8062
= 8063 644
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
imp 642 8068
imp 8069 89
* 6709 112
s 8071
* 6708 700
+ 8073 127
* 8072 8074
+ 700 8075
= 8076 702
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
imp 699 8081
imp 8082 89
imp 709 8083
imp 693 8084
all 8085
all 8086
imp 8087 89
imp 8070 8088
imp 8089 89
s 504
* 268 127
+ 8092 5
* 8091 8093
+ 127 8094
spec 8056 8095 1384
= 25 609
imp 8097 89
all 8098
imp 8099 89
imp 121 1846
spec 175 5 1384
spec 8101 268 8102
= 128 609
imp 8104 89
all 8105
imp 8106 89
= 25 127
imp 8108 89
all 8109
imp 8110 89
= 113 341
imp 8112 89
all 8113
imp 8114 89
imp 1391 121
imp 8115 8116
imp 108 811
imp 1909 8118
all 8119
spec 125 5 1384
spec 8120 112 8121
spec 8117 268 8122
mp 8111 8123 1384
+ 5205 1
= 8125 609
imp 8126 89
all 8127
imp 8128 89
= 128 5205
imp 8130 89
all 8131
imp 8132 89
* 51 341
= 1285 8134
imp 8135 89
all 8136
imp 8137 89
+ 8134 1
= 8139 5
imp 8140 89
all 8141
imp 8142 89
imp 8143 1391
imp 8138 8144
= 1341 17
imp 8146 89
all 8147
imp 8148 89
imp 108 2263
imp 8149 8150
all 8151
spec 125 112 1384
spec 8152 4766 8153
spec 8145 268 8154
= 112 4766
imp 4162 1391
spec 110 112 1384
spec 8157 4766 8158
= 1 5205
spec 56 112 1384
refl 4766
law 8162
subst 8160 4766 112 8161 8163
mp 8156 8159 8164
mp 8133 8155 8165
= 128 127
imp 8167 89
all 8168
imp 8169 89
= 376 307
imp 8171 89
all 8172
imp 8173 89
= 376 309
imp 8175 89
all 8176
imp 8177 89
= 8139 310
imp 8179 89
all 8180
imp 8181 89
imp 1391 8182
imp 8178 8183
= 376 740
imp 8185 89
all 8186
imp 8187 89
+ 4372 1
= 8189 1086
imp 8190 89
all 8191
imp 8192 89
imp 108 8193
imp 8188 8194
all 8195
= 8189 148
imp 8197 89
all 8198
imp 8199 89
imp 108 8200
imp 675 8201
all 8202
all 8203
spec 157 51 1384
spec 8204 168 8205
spec 8196 112 8206
spec 8184 112 8207
spec 434 17 1384
mp 8174 8208 8209
spec 92 112 1384
mp 8170 8210 8211
mp 8129 8166 8212
mp 8107 8124 8213
mp 8100 8103 8214
mp 642 1384 8215
* 1 8093
+ 8217 127
* 8218 269
+ 8219 5
= 8095 8220
spec 8065 8218 1384
s 652
* 8223 8061
+ 341 8224
* 1 8061
+ 8226 341
* 8227 610
+ 8228 17
= 8225 8229
s 7273
* 6677 263
+ 8232 5
* 8231 8233
+ 263 8234
* 1 8233
+ 8236 263
* 8237 6678
+ 8238 5
= 8235 8239
all 8240
s 7296
* 6708 17
+ 8243 5
* 8242 8244
+ 17 8245
* 1 8244
+ 8247 17
* 8248 6709
+ 8249 5
= 8246 8250
all 8251
all 8252
spec 637 268 1384
spec 8253 127 8254
spec 8241 5 8255
spec 8230 1 8256
mp 8221 8222 8257
intro 8258
mp 8067 8216 8259
intro 8260
mp 8070 1384 8261
= 7351 8075
imp 8263 89
all 8264
imp 8265 89
* 5873 1
= 8267 5
imp 8268 89
all 8269
imp 8270 89
+ 847 5
= 8272 5910
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
imp 5909 8277
imp 8278 89
imp 8271 8279
imp 5917 8280
+ 8232 112
* 8009 8282
= 169 5919
imp 8284 89
all 8285
imp 8286 89
+ 5924 17
= 283 8288
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
imp 8287 8293
imp 8294 89
* 5919 1
= 8296 5
imp 8297 89
all 8298
imp 8299 89
+ 283 5
= 8301 8288
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
imp 8287 8306
imp 8307 89
imp 8300 8308
imp 8295 8309
all 8310
= 169 6451
imp 8312 89
all 8313
imp 8314 89
+ 6456 17
= 1483 8316
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
imp 8315 8321
imp 8322 89
* 6451 1
= 8324 5
imp 8325 89
all 8326
imp 8327 89
+ 1483 5
= 8329 8316
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
imp 8315 8334
imp 8335 89
imp 8328 8336
imp 8323 8337
all 8338
all 8339
= 1306 644
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
imp 642 8345
imp 8346 89
+ 1306 5
= 8348 644
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 642 8353
imp 8354 89
imp 656 8355
imp 8347 8356
all 8357
all 8358
all 8359
spec 670 263 1384
spec 8360 341 8361
spec 8340 5 8362
spec 8311 1 8363
spec 8281 8283 8364
mp 709 8365 1384
= 7351 8072
imp 8367 89
all 8368
imp 8369 89
* 944 700
s 8371
* 8372 127
s 8373
= 8267 8374
imp 8375 89
all 8376
imp 8377 89
* 8374 5
= 8267 8379
imp 8380 89
all 8381
imp 8382 89
imp 8378 8383
= 8296 17
imp 8385 89
all 8386
imp 8387 89
= 8296 69
imp 8389 89
all 8390
imp 8391 89
imp 8388 8392
all 8393
spec 459 8006 1384
spec 8394 8009 8395
spec 8384 8282 8396
* 6 700
s 8398
* 8399 1
= 8400 8374
imp 8401 89
all 8402
imp 8403 89
imp 1340 8404
spec 8405 5 1384
mp 693 8406 1384
mp 8370 8397 8407
mp 8266 8366 8408
intro 8409
intro 8410
gen 8411
gen 8412
mp 8087 8262 8413
intro 8414
mp 8090 8096 8415
intro 8416
mp 8058 1384 8417
intro 8418
gen 8419
mp 8017 8040 8420
intro 8421
dne 8422
intro 8423
intro 8424
intro 8425
gen 8426
gen 8427
gen 8428
gen 8429
mp 733 8004 8430
intro 8431
mp 642 1384 1384
intro 8433
intro 8434
mp 650 1384 8435
intro 8436
dne 8437
mp 642 1384 8438
mp 648 1384 1384
intro 8440
intro 8441
mp 650 1384 8442
intro 8443
dne 8444
+ 263 17
= 8446 8041
imp 8447 89
all 8448
imp 8449 89
= 7273 17
imp 8451 89
all 8452
+ 700 112
+ 6714 127
= 8454 8455
imp 8456 89
all 8457
imp 8458 89
* 8 6678
+ 8460 112
= 8446 8461
spec 8457 8 1384
* 18 6709
+ 8464 127
= 3606 8465
* 5 6678
+ 8467 112
= 1 700
refl 263
law 8470
subst 8469 263 8468 1384 8471
* 17 6709
+ 8473 127
+ 8474 1
= 8475 8465
* 6709 5
= 1 8477
refl 7273
law 8479
subst 8478 7273 17 1384 8480
subst 2290 17 7273 8481 2302
+ 8474 8477
= 8483 1
* 127 341
* 1 8485
* 5 8485
+ 342 112
+ 8487 8488
+ 5 8489
+ 2676 8490
+ 8486 8491
+ 1 8492
= 1 8465
= 8465 1
+ 8487 342
+ 5 8496
+ 2676 8497
+ 8486 8498
+ 1 8499
+ 8500 112
* 341 263
* 5 8502
* 17 8502
+ 8504 4163
+ 17 8505
+ 992 8506
+ 8503 8507
+ 5 8508
+ 8509 127
= 8510 1
+ 8499 112
+ 1 8512
+ 8508 127
+ 5 8514
= 8515 8
= 8514 1
+ 8498 112
+ 8486 8518
+ 8507 127
+ 8503 8520
+ 8503 1
= 8521 8522
= 8520 1
+ 8497 112
+ 2676 8525
+ 8506 127
+ 992 8527
+ 992 1
= 8528 8529
= 8527 1
+ 8496 112
+ 5 8532
+ 8505 127
+ 17 8534
= 8535 25
+ 8505 1
+ 4163 1
+ 8504 8538
= 8537 8539
* 263 700
* 112 8541
+ 8542 5
+ 8543 1
+ 8542 8
= 8544 8545
all 8546
spec 23 8487 1384
spec 8547 342 8548
spec 8540 112 8549
refl 8533
law 8551
subst 8536 8532 8489 8550 8552
+ 8506 1
+ 17 8537
= 8554 8555
+ 112 8
= 159 8557
all 8558
spec 23 5 1384
spec 8559 8496 8560
spec 8556 112 8561
subst 8531 8533 8490 8553 8562
refl 8526
law 8564
subst 8530 8525 8490 8563 8565
+ 8507 1
+ 992 8554
= 8567 8568
* 17 700
+ 8570 5
+ 8571 1
+ 8570 8
= 8572 8573
all 8574
spec 23 2676 1384
spec 8575 8497 8576
spec 8569 112 8577
subst 8524 8526 8491 8566 8578
refl 8519
law 8580
subst 8523 8518 8491 8579 8581
+ 8508 1
+ 8503 8567
= 8583 8584
* 17 8541
+ 8586 5
+ 8587 1
+ 8586 8
= 8588 8589
all 8590
spec 23 8486 1384
spec 8591 8498 8592
spec 8585 112 8593
subst 8517 8519 8492 8582 8594
refl 8513
law 8596
subst 8516 8512 8492 8595 8597
+ 8509 1
+ 5 8583
= 8599 8600
spec 23 1 1384
spec 22 8499 8602
spec 8601 112 8603
subst 8511 8513 8493 8598 8604
= 8465 7447
= 8464 1
+ 8485 341
+ 51 8608
* 13 8609
+ 5 17
+ 8502 263
+ 51 8612
* 8611 8613
= 8614 1
+ 8486 2676
+ 1 8616
+ 8617 8497
+ 8503 992
+ 5 8619
+ 8620 8506
= 8621 1
+ 8616 8497
+ 1 8623
+ 8619 8506
+ 5 8625
= 8626 8
+ 8619 1
+ 8503 8529
= 8628 8629
spec 8591 2676 8592
spec 8630 8497 8631
refl 8624
law 8633
subst 8627 8623 8499 8632 8634
+ 8620 1
+ 5 8628
= 8636 8637
spec 22 8616 8602
spec 8638 8497 8639
subst 8622 8624 8500 8635 8640
* 1 8609
* 5 8609
+ 8642 8643
* 5 8613
* 17 8613
+ 8645 8646
= 8647 1
+ 8617 8643
+ 8620 8646
= 8650 8636
= 8646 1
* 5 51
* 5 8608
+ 8653 8654
* 17 51
* 17 8612
+ 8656 8657
= 8658 1
+ 5 8654
+ 17 8657
= 8661 25
+ 8502 1
* 17 8663
+ 8504 70
= 8664 8665
* 112 8
+ 148 448
= 8667 8668
all 8669
spec 74 5 1384
spec 8670 8485 8671
spec 8666 341 8672
refl 8660
law 8674
subst 8662 8654 8496 8673 8675
+ 1 8657
= 8658 8677
refl 8655
law 8679
subst 8678 8653 5 3307 8680
subst 8659 8660 8497 8676 8681
* 17 376
+ 8656 70
= 8683 8684
spec 8670 51 8671
spec 8685 8608 8686
subst 8652 8655 8497 8682 8687
refl 8649
law 8689
subst 8651 8643 8497 8688 8690
+ 1 8646
= 8647 8692
= 8645 1
* 1 8608
+ 52 8695
* 5 8612
+ 8653 8697
= 8698 1
+ 1 8695
+ 5 8697
= 8701 8
* 5 8663
+ 8503 59
= 8703 8704
spec 74 1 1384
spec 73 8485 8706
spec 8705 341 8707
refl 8700
law 8709
subst 8702 8695 8616 8708 8710
+ 1 8697
= 8698 8712
spec 53 1 1384
refl 8696
law 8715
subst 8713 52 1 8714 8716
subst 8699 8700 8617 8711 8717
* 5 376
+ 8653 59
= 8719 8720
spec 73 51 8706
spec 8721 8608 8722
subst 8694 8696 8617 8718 8723
refl 8644
law 8725
subst 8693 8642 8617 8724 8726
subst 8648 8649 8618 8691 8727
* 8611 1
+ 59 70
= 8729 8730
spec 80 1 1384
spec 79 5 8732
spec 8731 8609 8733
subst 8615 8644 8618 8728 8734
subst 8615 8618 8500 8641 8735
* 13 6678
* 8611 6709
= 8738 8729
= 6709 1
+ 8608 51
+ 8612 51
= 8742 1
+ 51 341
+ 8485 8744
+ 8502 376
+ 51 8663
= 8746 8747
+ 8541 8
+ 8541 1
+ 5 8750
= 8749 8751
all 8752
spec 34 8485 1384
spec 8753 51 8754
spec 8748 341 8755
+ 8485 3649
+ 263 51
+ 8502 8758
= 8759 8663
+ 1 263
= 1341 8761
spec 15 341 1384
spec 8762 51 8763
refl 8757
law 8765
subst 8760 3649 8744 8764 8766
+ 8612 1
+ 8502 1341
= 8768 8769
+ 8541 5
+ 8771 1
= 8772 8749
all 8773
spec 23 8485 1384
spec 8774 341 8775
spec 8770 51 8776
subst 8743 8757 8745 8767 8777
subst 8743 8745 8609 8756 8778
s 8608
= 1 8742
+ 8608 0
s 8782
+ 8612 0
s 8784
= 8785 193
add0 8608
law 8787
refl 8783
law 8789
subst 8786 8782 8608 8788 8790
addS 8608 0
law 8792
subst 8743 8783 8780 8791 8793
refl 8741
law 8795
subst 8781 8741 8780 8794 8796
= 6709 193
= 6708 1
* 3635 341
* 8744 263
= 8801 1
+ 341 8485
spec 8762 8485 8763
+ 8134 8485
* 51 263
+ 8806 8502
+ 1 8502
= 8807 8808
spec 56 341 1384
refl 8805
law 8811
subst 8809 8134 341 8810 8812
* 8744 1
+ 55 2741
= 8814 8815
+ 51 5
* 8817 1
+ 55 59
= 8818 8819
all 8820
spec 80 51 1384
spec 8821 127 8822
spec 8816 341 8823
subst 8802 8805 8803 8813 8824
subst 8802 8803 8608 8804 8825
= 6708 3377
= 740 1
= 1 3649
= 3649 1
+ 127 0
s 8831
= 3218 193
add0 127
law 8834
refl 8832
law 8836
subst 8833 8831 127 8835 8837
addS 127 0
law 8839
subst 8830 8832 309 8838 8840
refl 3647
law 8842
subst 8829 3647 309 8841 8843
subst 8828 3647 3635 3652 8844
refl 6677
law 8846
subst 8827 309 3635 8845 8847
subst 8799 8800 8608 8826 8848
refl 6678
law 8850
subst 8798 6677 8608 8849 8851
subst 8740 8780 8741 8797 8852
subst 8740 8741 8609 8779 8853
refl 8737
law 8855
subst 8739 6678 8609 8854 8856
= 8464 6714
spec 7986 1 7987
refl 8460
law 8860
subst 8858 8 13 8859 8861
subst 8607 8737 8610 8857 8862
subst 8607 8610 8500 8736 8863
refl 8461
law 8865
subst 8606 8460 8500 8864 8866
subst 8495 8501 8493 8605 8867
subst 8494 8461 8493 8868 8866
+ 8490 8617
+ 4163 127
+ 8504 8871
+ 17 8872
+ 8873 8620
= 8874 1
+ 2676 8489
+ 8486 8876
+ 1 8877
+ 5 8878
+ 992 8872
+ 8503 8880
+ 5 8881
+ 17 8882
= 8883 1
+ 5 8877
+ 1 8885
+ 17 8881
+ 5 8887
= 8888 8
= 8887 1
+ 5 8876
+ 8486 8891
+ 17 8880
+ 8503 8893
= 8894 8522
+ 17 8529
+ 992 25
= 8896 8897
+ 5 113
= 8557 8899
all 8900
spec 34 5 1384
spec 8901 2676 8902
spec 8898 8489 8903
refl 8892
law 8905
subst 8895 8891 8491 8904 8906
+ 17 8522
+ 8503 25
= 8908 8909
spec 8901 8486 8902
spec 8910 8876 8911
subst 8890 8892 8492 8907 8912
refl 8886
law 8914
subst 8889 8885 8492 8913 8915
spec 8901 1 8902
spec 32 8877 8917
subst 8884 8886 8493 8916 8918
+ 8489 8617
+ 5 8920
+ 8872 8620
+ 17 8922
= 8923 25
= 8922 1
+ 2676 8488
+ 8486 8926
+ 1 8927
+ 8487 8928
+ 992 8871
+ 8503 8930
+ 5 8931
+ 8504 8932
= 8933 1
+ 8487 8927
+ 1 8935
+ 8504 8931
+ 5 8937
= 8938 8
= 8937 1
+ 8487 8926
+ 8486 8941
+ 8504 8930
+ 8503 8943
= 8944 8522
+ 8504 8529
+ 8504 1
+ 992 8947
= 8946 8948
+ 8542 1
+ 5 8950
= 8545 8951
all 8952
spec 34 8487 1384
spec 8953 2676 8954
spec 8949 8488 8955
refl 8942
law 8957
subst 8945 8941 8876 8956 8958
+ 8504 8522
+ 8503 8947
= 8960 8961
spec 8953 8486 8954
spec 8962 8926 8963
subst 8940 8942 8877 8959 8964
refl 8936
law 8966
subst 8939 8935 8877 8965 8967
+ 8504 8
+ 5 8947
= 8969 8970
spec 8953 1 8954
spec 8971 8927 8972
subst 8934 8936 8878 8968 8973
+ 8488 8617
+ 8487 8975
+ 8871 8620
+ 8504 8977
= 8978 8947
= 8977 1
+ 2676 112
+ 8486 8981
+ 1 8982
+ 342 8983
+ 992 127
+ 8503 8985
+ 5 8986
+ 4163 8987
= 8988 1
+ 342 8982
+ 1 8990
+ 4163 8986
+ 5 8992
= 8993 8
= 8992 1
+ 342 8981
+ 8486 8996
+ 4163 8985
+ 8503 8998
= 8999 8522
+ 4163 8529
+ 992 8538
= 9001 9002
+ 4917 8
+ 4917 1
+ 5 9005
= 9004 9006
all 9007
spec 34 342 1384
spec 9008 2676 9009
spec 9003 112 9010
refl 8997
law 9012
subst 9000 8996 8926 9011 9013
+ 4163 8522
+ 8503 8538
= 9015 9016
spec 9008 8486 9009
spec 9017 8981 9018
subst 8995 8997 8927 9014 9019
refl 8991
law 9021
subst 8994 8990 8927 9020 9022
+ 4163 8
+ 5 8538
= 9024 9025
spec 9008 1 9009
spec 9026 8982 9027
subst 8989 8991 8928 9023 9028
+ 112 8617
+ 342 9030
+ 127 8620
+ 4163 9032
= 9033 8538
= 9032 1
+ 112 8616
+ 1 9036
+ 127 8619
+ 5 9038
= 9039 8
= 9038 1
+ 112 2676
+ 8486 9042
+ 127 992
+ 8503 9044
= 9045 8522
= 128 7447
spec 15 112 1384
spec 9047 2676 9048
refl 9043
law 9050
subst 9046 9042 8981 9049 9051
+ 127 8522
+ 8503 128
= 9053 9054
+ 341 8
+ 5 1285
= 9056 9057
all 9058
spec 34 112 1384
spec 9059 8486 9060
spec 9055 2676 9061
subst 9041 9043 8982 9052 9062
refl 9037
law 9064
subst 9040 9036 8982 9063 9065
spec 9059 1 9060
spec 3642 8616 9067
subst 9035 9037 8983 9066 9068
refl 9031
law 9070
subst 9034 9030 8983 9069 9071
+ 8871 1
+ 4163 128
= 9073 9074
+ 4917 5
+ 9076 1
= 9077 9004
all 9078
spec 23 342 1384
spec 9079 112 9080
spec 9075 8617 9081
subst 8980 9031 8984 9072 9082
subst 8980 8984 8928 9029 9083
refl 8976
law 9085
subst 8979 8975 8928 9084 9086
+ 8872 1
+ 8504 9073
= 9088 9089
spec 8547 8488 8548
spec 9090 8617 9091
subst 8925 8976 8929 9087 9092
subst 8925 8929 8878 8974 9093
refl 8921
law 9095
subst 8924 8920 8878 9094 9096
+ 8873 1
+ 17 9088
= 9098 9099
spec 8559 8489 8560
spec 9100 8617 9101
subst 8875 8921 8879 9097 9102
subst 8875 8879 8493 8919 9103
+ 8490 7273
+ 8873 8477
= 9106 9098
= 8477 1
* 8609 1
* 8613 5
= 9110 1
* 8608 1
+ 55 9112
* 8612 5
+ 248 9114
= 9115 1
+ 1 9112
+ 5 9114
= 9118 8
= 9114 1
* 8485 1
+ 9121 2741
* 8502 5
* 263 5
+ 9123 9124
= 9125 1
+ 8486 2741
+ 8503 9124
= 9128 8522
* 263 1
= 9130 3377
spec 66 341 1384
spec 9131 1 9132
refl 9127
law 9134
subst 9129 2741 2676 9133 9135
+ 1 9124
= 9125 9137
= 9123 1
* 127 2676
* 341 992
= 9141 1
* 2653 341
* 342 1
* 5 2741
= 9144 9145
spec 85 127 3508
spec 9146 341 9147
* 2736 341
* 3522 263
= 9150 3377
= 2741 2676
spec 66 127 1384
spec 9152 1 9153
refl 9149
law 9155
subst 9151 2736 2653 9154 9156
= 1 9150
* 9124 1
* 263 59
= 9159 9160
all 9161
spec 86 127 1384
spec 9162 1 9163
spec 3525 341 9164
subst 9158 9149 9140 9165 9156
subst 9142 9149 9143 9157 9166
subst 9142 9143 8486 9148 9167
* 127 2741
* 341 9124
= 9170 2741
refl 9169
law 9172
subst 9171 2741 2676 9133 9173
* 8502 1
* 341 9130
= 9175 9176
spec 9162 341 9163
spec 9177 1 9178
subst 9139 9169 9140 9174 9179
subst 9139 9140 8486 9168 9180
refl 9122
law 9182
subst 9138 9121 8486 9181 9183
subst 9126 9127 8616 9136 9184
* 8612 1
+ 9175 9130
= 9186 9187
* 8771 1
* 8541 1
+ 9190 59
= 9189 9191
all 9192
spec 80 8485 1384
spec 9193 341 9194
spec 9188 1 9195
subst 9120 9122 8616 9185 9196
refl 9117
law 9198
subst 9119 9112 8616 9197 9199
+ 1 9114
= 9115 9201
spec 56 1 1384
refl 9113
law 9204
subst 9202 55 1 9203 9205
subst 9116 9117 8617 9200 9206
* 8613 1
+ 55 9186
= 9208 9209
spec 8821 8608 8822
spec 9210 1 9211
subst 9111 9113 8617 9207 9212
= 8477 64
subst 9214 6678 8609 8854 8480
subst 9108 9109 8617 9213 9215
refl 9105
law 9217
subst 9107 7273 8617 9216 9218
+ 1 8477
= 8483 9220
= 8474 1
= 8474 7447
= 8473 1
= 8473 70
refl 8467
law 9226
subst 9225 6678 8609 8854 9227
subst 9224 8643 8497 8688 9228
refl 8468
law 9230
subst 9223 8467 8497 9229 9231
subst 9222 8525 8490 8563 9232
+ 8468 7273
refl 9234
law 9235
subst 9221 8468 8490 9233 9236
subst 8484 9105 8870 9219 9237
subst 8484 8870 8493 9104 9238
subst 8484 8493 8461 8869 9239
subst 8476 7273 17 8482 9240
subst 8466 8468 263 8472 9241
mp 8462 8463 9242
intro 9243
mp 8459 1384 9244
intro 9245
gen 9246
mp 8453 1384 9247
intro 9248
dne 9249
mp 8450 1384 9250
intro 9251
gen 9252
mp 647 8445 9253
intro 9254
dne 9255
mp 661 8439 9256
intro 9257
intro 9258
intro 9259
gen 9260
gen 9261
gen 9262
gen 9263
gen 9264
mp 671 8432 9265
intro 9266
+ 3214 17
* 311 9268
+ 112 9269
= 9270 1
* 5 112
* 1 9272
* 17 112
* 1 9274
* 112 112
* 17 9276
* 1 9277
+ 17 9274
+ 5 9279
+ 9278 9280
+ 9275 9281
+ 9273 9282
+ 64 9283
* 5 9268
+ 9285 112
* 9286 309
+ 9287 17
= 1 9288
= 9288 1
+ 9278 9279
+ 9275 9291
+ 9273 9292
+ 64 9293
+ 9294 5
* 5 17
* 5 5056
* 112 127
* 5 9298
* 127 127
* 112 9300
* 5 9301
+ 112 9298
+ 9302 9303
+ 9299 9304
+ 9297 9305
+ 9296 9306
+ 9307 17
= 9308 1
+ 9293 5
+ 64 9310
+ 9306 17
+ 9296 9312
+ 9296 1
= 9313 9314
= 9312 1
+ 9292 5
+ 9273 9317
+ 9305 17
+ 9297 9319
+ 9297 1
= 9320 9321
= 9319 1
+ 9291 5
+ 9275 9324
+ 9304 17
+ 9299 9326
+ 9299 1
= 9327 9328
= 9326 1
+ 9279 5
+ 9278 9331
+ 9303 17
+ 9302 9333
+ 9302 1
= 9334 9335
= 9333 1
+ 5 9274
+ 17 9338
+ 112 25
+ 17 113
= 9340 9341
spec 3643 5 3644
spec 9342 9274 9343
+ 9274 5
+ 17 9345
+ 9298 17
+ 112 9347
= 9348 113
+ 9298 1
+ 1 9298
= 9350 9351
spec 15 9274 1384
spec 9352 5 9353
refl 9346
law 9355
subst 9349 9345 9338 9354 9356
+ 9303 1
+ 112 9350
= 9358 9359
spec 3662 9274 3663
spec 9360 5 9361
subst 9337 9346 9339 9357 9362
subst 9337 9339 9280 9344 9363
refl 9332
law 9365
subst 9336 9331 9280 9364 9366
+ 9304 1
+ 9302 9358
= 9368 9369
* 341 341
* 127 9371
* 17 9372
+ 9373 5
+ 9374 1
+ 9373 8
= 9375 9376
all 9377
spec 23 9278 1384
spec 9378 9279 9379
spec 9370 5 9380
subst 9330 9332 9281 9367 9381
refl 9325
law 9383
subst 9329 9324 9281 9382 9384
+ 9305 1
+ 9299 9368
= 9386 9387
* 17 8485
+ 9389 5
+ 9390 1
+ 9389 8
= 9391 9392
all 9393
spec 23 9275 1384
spec 9394 9291 9395
spec 9388 5 9396
subst 9323 9325 9282 9385 9397
refl 9318
law 9399
subst 9322 9317 9282 9398 9400
+ 9306 1
+ 9297 9386
= 9402 9403
* 17 952
+ 9405 5
+ 9406 1
+ 9405 8
= 9407 9408
all 9409
spec 23 9273 1384
spec 9410 9292 9411
spec 9404 5 9412
subst 9316 9318 9283 9401 9413
refl 9311
law 9415
subst 9315 9310 9283 9414 9416
+ 9307 1
+ 9296 9402
= 9418 9419
+ 9345 1
+ 9274 8
= 9421 9422
all 9423
spec 23 64 1384
spec 9424 9293 9425
spec 9420 5 9426
subst 9309 9311 9284 9417 9427
= 9288 42
= 9287 1
+ 9275 17
+ 64 9431
* 9432 3579
+ 9299 112
+ 9296 9434
* 9435 3635
= 9436 1
+ 64 9273
+ 9438 9292
+ 9296 9297
+ 9440 1
+ 9296 9321
= 9441 9442
spec 9424 9273 9425
spec 9443 9292 9444
* 64 3579
* 9431 3579
+ 9446 9447
* 9296 3635
* 9434 3635
+ 9449 9450
= 9451 1
+ 9438 9447
+ 9440 9450
= 9454 9441
= 9450 1
+ 9275 9278
+ 9457 9279
+ 9299 9302
+ 9459 1
+ 9299 9335
= 9460 9461
spec 9394 9278 9395
spec 9462 9279 9463
* 9275 3579
* 17 3579
+ 9465 9466
* 9299 3635
* 112 3635
+ 9468 9469
= 9470 1
+ 9457 9466
+ 9459 9469
= 9473 9460
= 9469 1
+ 8656 9274
* 112 51
+ 9477 9298
= 9478 9351
spec 53 17 1384
refl 9476
law 9481
subst 9479 8656 17 9480 9482
* 112 376
+ 9477 448
= 9484 9485
* 127 8
+ 2838 2736
= 9487 9488
all 9489
spec 74 17 1384
spec 9490 51 9491
spec 9486 112 9492
subst 9475 9476 9279 9483 9493
refl 9472
law 9495
subst 9474 9466 9279 9494 9496
+ 1 9469
= 9470 9498
= 9468 1
* 9275 51
* 9275 112
+ 9501 9502
* 9299 51
* 9299 127
+ 9504 9505
= 9506 1
+ 9275 9502
+ 9299 9505
= 9509 9328
= 9505 1
* 9274 112
* 1 9512
* 9298 127
* 5 9514
= 9515 59
* 9298 1
* 112 2736
= 9517 9518
all 3521
spec 86 17 1384
spec 9520 112 9521
spec 9519 112 9522
refl 9513
law 9524
subst 9516 9512 9277 9523 9525
* 9299 1
* 5 9517
= 9527 9528
spec 85 9274 3508
spec 9529 112 9530
subst 9511 9513 9278 9526 9531
refl 9508
law 9533
subst 9510 9502 9278 9532 9534
+ 1 9505
= 9506 9536
spec 53 9275 1384
refl 9503
law 9539
subst 9537 9501 9275 9538 9540
subst 9507 9508 9457 9535 9541
* 9299 376
+ 9504 9527
= 9543 9544
* 9389 8
* 9389 5
* 9389 1
+ 9547 9548
= 9546 9549
all 9550
spec 74 9275 1384
spec 9551 51 9552
spec 9545 112 9553
subst 9500 9503 9457 9542 9554
refl 9467
law 9556
subst 9499 9465 9457 9555 9557
subst 9471 9472 9458 9497 9558
* 9434 1
+ 9527 448
= 9560 9561
* 9390 1
+ 9548 59
= 9563 9564
all 9565
spec 80 9275 1384
spec 9566 17 9567
spec 9562 3579 9568
subst 9456 9467 9458 9559 9569
subst 9456 9458 9292 9464 9570
refl 9453
law 9572
subst 9455 9447 9292 9571 9573
+ 1 9450
= 9451 9575
= 9449 1
* 64 51
* 64 112
+ 9578 9579
* 9296 51
* 9296 127
+ 9581 9582
= 9583 1
+ 64 9579
+ 9296 9582
= 9586 9314
* 9296 1
* 5 70
= 9588 9589
spec 85 5 3508
spec 9590 112 9591
refl 9585
law 9593
subst 9587 9579 9273 9592 9594
+ 1 9582
= 9583 9596
spec 53 64 1384
refl 9580
law 9599
subst 9597 9578 64 9598 9600
subst 9584 9585 9438 9595 9601
* 9296 376
+ 9581 9588
= 9603 9604
* 9274 8
* 9274 5
* 9274 1
+ 9607 9608
= 9606 9609
all 9610
spec 74 64 1384
spec 9611 51 9612
spec 9605 112 9613
subst 9577 9580 9438 9602 9614
refl 9448
law 9616
subst 9576 9446 9438 9615 9617
subst 9452 9453 9439 9574 9618
* 9435 1
+ 9588 9560
= 9620 9621
* 9345 1
+ 9608 59
= 9623 9624
all 9625
spec 80 64 1384
spec 9626 9431 9627
spec 9622 3579 9628
subst 9437 9448 9439 9619 9629
subst 9437 9439 9294 9445 9630
* 9432 307
* 9435 309
= 9633 9620
= 309 1
spec 9047 51 9048
= 1 3647
= 3647 1
= 8832 193
add0 112
law 9640
refl 3614
law 9642
subst 9639 3340 112 9641 9643
addS 112 0
law 9645
subst 9638 3614 307 9644 9646
refl 3610
law 9648
subst 9637 3610 307 9647 9649
subst 9635 3610 3579 9636 9650
refl 9632
law 9652
subst 9634 307 3579 9651 9653
* 1 309
= 9287 9655
= 9286 1
+ 64 9275
+ 9658 17
+ 9296 9299
+ 9660 1
+ 9296 9328
= 9661 9662
spec 9424 9275 9425
spec 9663 17 9664
= 9286 3606
= 9285 1
* 1 9338
* 5 25
+ 9296 59
= 9669 9670
spec 73 5 8706
spec 9671 9274 9672
= 9285 59
= 9268 1
= 9268 42
spec 3512 17 3513
refl 627
law 9678
subst 9676 535 9274 9677 9679
subst 9675 9345 9338 9354 9680
refl 630
law 9682
subst 9674 627 9338 9681 9683
subst 9667 9668 9658 9673 9684
refl 631
law 9686
subst 9666 630 9658 9685 9687
subst 9657 9659 9432 9665 9688
refl 632
law 9690
subst 9656 631 9432 9689 9691
subst 9430 9632 9433 9654 9692
subst 9430 9433 9294 9631 9693
refl 633
law 9695
subst 9429 632 9294 9694 9696
subst 9290 9295 9284 9428 9697
subst 9289 633 9284 9698 9696
+ 9278 9338
+ 9275 9700
+ 9273 9701
+ 64 9702
+ 17 9703
+ 17 9298
+ 9302 9705
+ 9299 9706
+ 9297 9707
+ 9296 9708
+ 112 9709
= 9710 1
+ 17 9702
+ 64 9712
+ 112 9708
+ 9296 9714
= 9715 9314
= 9714 1
+ 17 9701
+ 9273 9718
+ 112 9707
+ 9297 9720
= 9721 9321
= 9720 1
+ 17 9700
+ 9275 9724
+ 112 9706
+ 9299 9726
= 9727 9328
= 9726 1
+ 9278 9339
+ 112 9705
+ 9302 9731
= 9732 9335
refl 9730
law 9734
subst 9733 9339 9280 9344 9735
+ 112 9335
+ 9302 113
= 9737 9738
spec 3643 9278 3644
spec 9739 9338 9740
subst 9729 9730 9281 9736 9741
refl 9725
law 9743
subst 9728 9724 9281 9742 9744
+ 112 9328
+ 9299 113
= 9746 9747
spec 3643 9275 3644
spec 9748 9700 9749
subst 9723 9725 9282 9745 9750
refl 9719
law 9752
subst 9722 9718 9282 9751 9753
+ 112 9321
+ 9297 113
= 9755 9756
spec 3643 9273 3644
spec 9757 9701 9758
subst 9717 9719 9283 9754 9759
refl 9713
law 9761
subst 9716 9712 9283 9760 9762
+ 112 9314
+ 9296 113
= 9764 9765
spec 3643 64 3644
spec 9766 9702 9767
subst 9711 9713 9284 9763 9768
= 9270 113
= 9269 1
+ 1 1113
+ 51 9772
* 9773 9338
+ 5 3504
+ 51 9775
* 9776 9705
= 9777 1
+ 9273 9457
+ 64 9779
+ 9338 9780
+ 9297 9459
+ 9296 9782
+ 9705 9783
= 9784 1
+ 9278 9274
+ 9275 9786
+ 9273 9787
+ 64 9788
+ 5 9789
+ 9302 9298
+ 9299 9791
+ 9297 9792
+ 9296 9793
+ 17 9794
= 9795 1
+ 5 9788
+ 64 9797
+ 17 9793
+ 9296 9799
= 9800 9314
= 9799 1
+ 5 9787
+ 9273 9803
+ 17 9792
+ 9297 9805
= 9806 9321
= 9805 1
+ 5 9786
+ 9275 9809
+ 17 9791
+ 9299 9811
= 9812 9328
+ 17 9335
+ 9302 25
= 9814 9815
spec 8901 9278 8902
spec 9816 9274 9817
refl 9810
law 9819
subst 9813 9809 9700 9818 9820
+ 17 9328
+ 9299 25
= 9822 9823
spec 8901 9275 8902
spec 9824 9786 9825
subst 9808 9810 9701 9821 9826
refl 9804
law 9828
subst 9807 9803 9701 9827 9829
+ 17 9321
+ 9297 25
= 9831 9832
spec 8901 9273 8902
spec 9833 9787 9834
subst 9802 9804 9702 9830 9835
refl 9798
law 9837
subst 9801 9797 9702 9836 9838
+ 17 9314
+ 9296 25
= 9840 9841
spec 8901 64 8902
spec 9842 9788 9843
subst 9796 9798 9703 9839 9844
+ 9274 9780
+ 5 9846
+ 9298 9783
+ 17 9848
= 9849 25
= 9848 1
+ 9274 9779
+ 64 9852
+ 9298 9782
+ 9296 9854
= 9855 9314
= 9854 1
+ 9274 9457
+ 9273 9858
+ 9298 9459
+ 9297 9860
= 9861 9321
= 9860 1
+ 9274 9278
+ 9275 9864
+ 9298 9302
+ 9299 9866
= 9867 9328
spec 9352 9278 9353
refl 9865
law 9870
subst 9868 9864 9786 9869 9871
+ 9298 9328
+ 9299 9350
= 9873 9874
+ 8485 8
+ 8485 1
+ 5 9877
= 9876 9878
all 9879
spec 34 9274 1384
spec 9880 9275 9881
spec 9875 9278 9882
subst 9863 9865 9787 9872 9883
refl 9859
law 9885
subst 9862 9858 9787 9884 9886
+ 9298 9321
+ 9297 9350
= 9888 9889
spec 9880 9273 9881
spec 9890 9457 9891
subst 9857 9859 9788 9887 9892
refl 9853
law 9894
subst 9856 9852 9788 9893 9895
+ 9298 9314
+ 9296 9350
= 9897 9898
spec 9880 64 9881
spec 9899 9779 9900
subst 9851 9853 9789 9896 9901
refl 9847
law 9903
subst 9850 9846 9789 9902 9904
+ 9705 1
+ 17 9350
= 9906 9907
spec 8559 9274 8560
spec 9908 9780 9909
subst 9785 9847 9790 9905 9910
subst 9785 9790 9703 9845 9911
* 51 9338
* 9772 9338
+ 9913 9914
* 51 9705
* 9775 9705
+ 9916 9917
= 9918 1
+ 9338 9914
+ 9705 9917
= 9921 9906
= 9917 1
+ 9273 9278
+ 9658 9924
+ 9297 9302
+ 9660 9926
= 9927 1
+ 9275 9924
+ 64 9929
+ 9299 9926
+ 9296 9931
= 9932 9314
+ 9299 9321
+ 9297 9328
= 9934 9935
+ 9389 1
+ 5 9937
= 9392 9938
all 9939
spec 34 9275 1384
spec 9940 9273 9941
spec 9936 9278 9942
refl 9930
law 9944
subst 9933 9929 9779 9943 9945
spec 9663 9924 9664
subst 9928 9930 9780 9946 9947
* 1113 9338
+ 9668 9949
* 5 9705
* 3504 9705
+ 9951 9952
= 9953 1
+ 9658 9949
+ 9660 9952
= 9956 9661
= 9952 1
* 1113 5
* 1113 9274
+ 9959 9960
* 3504 17
* 3504 9298
+ 9962 9963
= 9964 1
+ 9273 9960
+ 9297 9963
= 9967 9321
= 9963 1
* 112 9274
* 1 9970
* 127 9298
* 5 9972
= 9973 59
= 9972 1
* 535 112
* 3214 127
= 9977 2653
refl 9976
law 9979
subst 9978 535 9274 9677 9980
= 1 9977
* 3214 1
* 127 448
= 9983 9984
spec 3526 17 3527
spec 9985 112 9986
subst 9982 9976 9970 9987 9980
subst 9975 9976 9512 9981 9988
subst 9975 9512 9277 9523 9989
refl 9971
law 9991
subst 9974 9970 9277 9990 9992
spec 3507 9274 3509
subst 9969 9971 9278 9993 9994
refl 9966
law 9996
subst 9968 9960 9278 9995 9997
+ 1 9963
= 9964 9999
= 9962 1
* 1 148
* 5 146
= 10003 59
spec 3512 5 3513
refl 10002
law 10006
subst 10004 148 9272 10005 10007
spec 3507 5 3509
subst 10001 10002 9273 10008 10009
refl 9961
law 10011
subst 10000 9959 9273 10010 10012
subst 9965 9966 9924 9998 10013
* 3504 25
+ 9962 3505
= 10015 10016
* 17 341
* 10018 8
* 10018 5
* 10018 1
+ 10020 10021
= 10019 10022
all 10023
spec 74 1113 1384
spec 10024 5 10025
spec 10017 9274 10026
subst 9958 9961 9924 10014 10027
refl 9955
law 10029
subst 9957 9949 9924 10028 10030
+ 1 9952
= 9953 10032
refl 9950
law 10034
subst 10033 9668 9658 9673 10035
subst 9954 9955 9925 10031 10036
* 9775 1
+ 59 3505
= 10038 10039
spec 79 1113 8732
spec 10040 9338 10041
subst 9923 9950 9925 10037 10042
subst 9923 9925 9780 9948 10043
refl 9920
law 10045
subst 9922 9914 9780 10044 10046
+ 1 9917
= 9918 10048
= 9916 1
* 51 9274
+ 248 10051
* 51 9298
+ 4372 10053
= 10054 1
+ 5 10051
+ 17 10053
= 10057 25
spec 56 9274 1384
refl 10056
law 10060
subst 10058 10051 9274 10059 10061
+ 1 10053
= 10054 10063
spec 56 5 1384
refl 10052
law 10066
subst 10064 248 5 10065 10067
subst 10055 10056 9338 10062 10068
* 51 25
+ 4372 55
= 10070 10071
* 51 8
+ 248 55
= 10073 10074
all 10075
spec 74 51 1384
spec 10076 5 10077
spec 10072 9274 10078
subst 10050 10052 9338 10069 10079
refl 9915
law 10081
subst 10049 9913 9338 10080 10082
subst 9919 9920 9781 10047 10083
* 9776 1
+ 55 10038
= 10085 10086
spec 8821 9772 8822
spec 10087 9338 10088
subst 9778 9915 9781 10084 10089
subst 9778 9781 9703 9912 10090
* 9773 627
* 9776 9268
= 10093 10085
refl 10092
law 10095
subst 10094 627 9338 9681 10096
* 1 9268
= 9269 10098
= 311 1
+ 9772 51
+ 9775 51
= 10102 1
+ 51 1113
+ 1 10104
+ 5 376
+ 51 8
= 10106 10107
spec 34 1 1384
spec 33 51 10109
spec 10108 1113 10110
+ 1113 51
+ 1 10112
+ 3504 51
+ 5 10114
= 10115 8
+ 3504 1
+ 1 3504
= 10117 10118
spec 15 1113 1384
spec 10119 51 10120
refl 10113
law 10122
subst 10116 10112 10104 10121 10123
+ 9775 1
+ 5 10117
= 10125 10126
spec 22 1113 8602
spec 10127 51 10128
subst 10103 10113 10105 10124 10129
subst 10103 10105 9773 10111 10130
s 9772
= 1 10102
+ 9772 0
s 10134
+ 9775 0
s 10136
= 10137 193
add0 9772
law 10139
refl 10135
law 10141
subst 10138 10134 9772 10140 10142
addS 9772 0
law 10144
subst 10103 10135 10132 10143 10145
refl 10101
law 10147
subst 10133 10101 10132 10146 10148
= 311 193
= 310 1
* 3579 1
* 3635 5
= 10153 1
+ 55 448
+ 248 2838
= 10156 1
+ 1 448
+ 5 2838
= 10159 8
refl 10158
law 10161
subst 10160 448 1113 3514 10162
+ 1 2838
= 10156 10164
refl 10155
law 10166
subst 10165 55 1 9203 10167
subst 10157 10158 9772 10163 10168
* 3635 1
+ 55 2736
= 10170 10171
spec 8821 112 8822
spec 10172 1 10173
subst 10154 10155 9772 10169 10174
= 310 64
refl 490
law 10177
subst 10176 307 3579 9651 10178
subst 10151 10152 9772 10175 10179
refl 626
law 10181
subst 10150 490 9772 10180 10182
subst 10100 10132 10101 10149 10183
subst 10100 10101 9773 10131 10184
refl 628
law 10186
subst 10099 626 9773 10185 10187
subst 9771 10092 9774 10097 10188
subst 9771 9774 9703 10091 10189
refl 629
law 10191
subst 9770 628 9703 10190 10192
subst 9271 9704 9284 9769 10193
subst 9271 9284 633 9699 10194
gen 10195
gen 10196
gen 10197
gen 10198
mp 638 9267 10199
intro 10200
imp 605 8013
all 10202
imp 10203 89
all 10204
imp 10205 89
imp 204 10206
all 10207
spec 10207 1 1384
spec 92 1 1384
mp 92 10209 10210
intro 10211
imp 489 8013
all 10213
imp 10214 89
all 10215
imp 10216 89
imp 219 10217
imp 10207 10218
all 10219
= 7 0
imp 10221 89
all 10222
imp 10223 89
imp 10224 616
all 10225
imp 10226 89
all 10227
imp 10228 89
imp 97 10229
ind 10207
* 6 112
s 10232
* 10233 1
* 269 0
s 10235
= 10234 10236
imp 10237 89
all 10238
imp 10239 89
imp 10224 10240
all 10241
spec 10227 0 1384
imp 97 186
imp 399 10244
spec 1400 0 1401
spec 10245 1 10246
mp 10224 10247 1384
spec 97 1 1384
mp 97 10248 10249
mp 180 1387 10250
intro 10251
dne 10252
intro 10253
gen 10254
mp 10242 10243 10255
intro 10256
intro 10257
mp 10230 10231 10258
spec 7232 5 7233
mp 102 10260 7235
mp 219 10261 1384
mp 204 1384 10262
= 7 309
imp 10264 89
all 10265
imp 10266 89
* 6709 17
s 10268
= 8023 10269
imp 10270 89
all 10271
imp 10272 89
imp 10267 10273
all 10274
imp 10275 89
all 10276
imp 10277 89
* 566 5
= 10279 8231
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
all 10284
= 113 112
imp 10286 89
all 10287
imp 10288 89
* 695 5
= 10290 8242
imp 10291 89
all 10292
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
imp 340 10297
imp 8170 10298
imp 6707 10299
imp 1266 10300
imp 6276 6757
imp 380 10302
all 10303
* 842 5
s 8267
= 10305 10306
imp 10307 89
all 10308
imp 10309 89
imp 10310 89
all 10311
imp 10312 89
imp 219 10313
imp 6838 10314
imp 10304 10315
imp 6753 10316
all 10317
= 59 847
imp 10319 89
all 10320
imp 10321 89
imp 550 10322
imp 380 10323
all 10324
* 875 5
* 5993 1
s 10327
= 10326 10328
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
imp 219 10335
imp 561 10336
imp 10325 10337
imp 1913 10338
all 10339
all 10340
spec 582 112 1384
spec 10341 17 10342
spec 10318 17 10343
spec 10301 5 10344
mp 546 10345 1384
mp 557 10346 1384
spec 92 17 1384
mp 10289 10347 10348
mp 896 10349 1384
= 7 740
imp 10351 89
all 10352
imp 10353 89
* 8372 17
s 10355
= 8400 10356
imp 10357 89
all 10358
imp 10359 89
imp 10354 10360
all 10361
imp 10362 89
all 10363
imp 10364 89
= 7 944
imp 10366 89
all 10367
imp 10368 89
* 6982 1
* 7013 17
s 10371
= 10370 10372
imp 10373 89
all 10374
imp 10375 89
imp 10369 10376
all 10377
imp 10378 89
all 10379
imp 10380 89
* 127 10356
+ 10382 17
* 8372 10383
s 10384
= 8400 10385
imp 10386 89
all 10387
imp 10388 89
imp 10354 10389
all 10390
* 17 8231
+ 10392 1
spec 10379 10393 1384
* 875 1
= 10395 5
imp 10396 89
all 10397
imp 10398 89
s 8477
* 8072 10400
* 112 10400
+ 10402 5
* 6709 10403
s 10404
= 1 10385
* 8372 1
s 10407
* 127 10408
+ 10409 1
* 8372 10410
s 10411
* 8374 10408
= 10412 10413
* 7013 1
s 10415
* 5 10416
+ 10417 1
* 7013 10418
s 10419
* 7013 5
s 10421
* 10422 10416
= 10420 10423
all 10424
spec 593 6709 1384
spec 10425 112 10426
spec 10414 5 10427
refl 10405
law 10429
subst 10406 10405 10401 10428 10430
= 1 127
imp 10432 89
* 8374 10356
= 8400 10434
imp 10435 89
all 10436
imp 10437 89
* 7013 341
s 10439
= 10395 10440
imp 10441 89
all 10442
imp 10443 89
* 10440 5
= 10395 10445
imp 10446 89
all 10447
imp 10448 89
imp 10444 10449
= 8324 17
imp 10451 89
all 10452
imp 10453 89
= 8324 69
imp 10455 89
all 10456
imp 10457 89
imp 10454 10458
all 10459
* 193 263
s 10461
spec 459 10462 1384
spec 10460 8072 10463
spec 10450 10400 10464
= 10370 10440
imp 10466 89
all 10467
imp 10468 89
imp 1340 10469
spec 10470 1 1384
spec 210 1 1384
spec 209 127 10472
spec 462 1 1384
spec 461 127 10474
mp 10354 10475 1384
mp 6136 10473 10476
mp 10433 10477 1384
mp 1517 10471 10478
mp 8404 10465 10479
mp 10438 1384 10480
intro 10481
* 7013 112
s 10483
* 10440 10484
= 10370 10485
imp 10486 89
all 10487
imp 10488 89
subst 2558 1 127 1384 2560
* 944 847
s 10491
* 10492 1
= 10493 5
imp 10494 89
all 10495
imp 10496 89
* 10400 8072
= 1 10434
* 8374 1
* 1 8374
= 10500 10501
spec 66 8072 1384
spec 10502 10400 10503
refl 10401
law 10505
subst 10499 10401 10498 10504 10506
* 5963 1
= 10508 10356
imp 10509 89
all 10510
imp 10511 89
= 10493 10484
imp 10513 89
all 10514
imp 10515 89
* 10484 5
= 10493 10517
imp 10518 89
all 10519
imp 10520 89
imp 10516 10521
* 1930 283
s 10523
* 10524 1
= 10525 17
imp 10526 89
all 10527
imp 10528 89
= 10525 69
imp 10530 89
all 10531
imp 10532 89
imp 10529 10533
all 10534
spec 459 5934 1384
spec 10535 10400 10536
spec 10522 8072 10537
* 5934 17
= 10539 10400
spec 10510 17 1384
mp 10540 10541 1384
intro 10542
mp 10512 10538 10543
subst 10497 10498 10401 10507 10544
subst 10489 127 1 10490 10545
mp 10438 1384 10546
intro 10547
mp 10433 10482 10548
intro 10549
dne 10550
subst 10399 10401 10405 10431 10551
intro 10552
gen 10553
mp 10391 10394 10554
intro 10555
mp 10381 1384 10556
intro 10557
gen 10558
mp 10282 1384 10559
intro 10560
dne 10561
mp 10365 1384 10562
intro 10563
gen 10564
mp 10285 10350 10565
intro 10566
dne 10567
mp 10278 1384 10568
intro 10569
gen 10570
mp 10205 10263 10571
intro 10572
dne 10573
intro 10574
intro 10575
gen 10576
mp 10220 10259 10577
mp 10208 10212 10578
intro 10579
intro 10580
gen 10581
gen 10582
mp 625 10201 10583
intro 10584
s 148
* 17 10586
+ 10587 5
* 112 10588
s 10589
= 10590 1
* 17 17
* 5 10592
* 1 10593
+ 4887 9296
+ 10594 10595
+ 51 10596
s 535
* 10598 10586
= 1 10599
= 10599 1
+ 51 9296
+ 51 4887
* 10602 10603
+ 51 9274
+ 51 9272
* 10605 10606
= 10607 1
+ 10594 9296
+ 10603 10609
* 5 9277
+ 10611 9274
+ 10606 10612
= 10613 1
+ 4887 10609
+ 51 10615
+ 9272 10612
+ 51 10617
= 10618 376
+ 10611 1
+ 9272 10620
+ 9272 1
+ 10611 10622
= 10621 10623
+ 5056 8
+ 5056 1
+ 5 10626
= 10625 10627
all 10628
spec 34 4887 1384
spec 10629 10594 10630
spec 10624 9296 10631
refl 10616
law 10633
subst 10619 10615 10596 10632 10634
+ 10606 1
+ 51 10622
= 10636 10637
+ 8817 1
= 10639 10107
all 10640
spec 23 51 1384
spec 10641 4887 10642
spec 10638 10609 10643
subst 10614 10616 10597 10635 10644
* 51 10603
* 9296 10603
+ 10646 10647
* 51 10606
* 9274 10606
+ 10649 10650
= 10651 1
+ 10603 10647
+ 10606 10650
= 10654 10636
= 10650 1
+ 9296 10594
+ 9274 1
+ 1 9274
= 10658 10659
spec 15 9296 1384
spec 10660 10594 10661
* 9296 4887
+ 9581 10663
* 9274 51
* 9274 9272
+ 10665 10666
= 10667 1
+ 9296 10663
+ 9274 10666
= 10670 10658
= 10666 1
* 1 10592
* 5 10673
* 5 9276
* 17 10675
= 10676 1
* 64 10592
spec 9590 10592 9591
* 59 10592
* 69 9276
* 1 9276
= 10681 10682
= 70 4887
spec 66 5 1384
spec 10684 1 10685
refl 10680
law 10687
subst 10683 59 64 10686 10688
= 1 10681
* 148 1
* 112 59
= 10691 10692
all 10693
spec 86 5 1384
spec 10694 1 10695
spec 84 10592 10696
subst 10690 10680 10674 10697 10688
subst 10677 10680 10678 10689 10698
subst 10677 10678 10594 10679 10699
* 17 4887
* 5 10701
* 112 9272
* 17 10703
= 10704 70
= 10703 1
* 4887 17
* 9272 1
* 5 448
= 10708 10709
spec 85 17 3508
spec 10710 17 10711
* 70 17
* 148 112
= 10714 1113
= 448 1113
spec 66 17 1384
spec 10716 1 10717
refl 10713
law 10719
subst 10715 70 4887 10718 10720
= 1 10714
spec 9520 1 9521
spec 10693 17 10723
subst 10722 10713 10701 10724 10720
subst 10706 10713 10707 10721 10725
subst 10706 10707 10673 10712 10726
refl 10702
law 10728
subst 10705 10701 10673 10727 10729
* 17 448
= 9608 10731
spec 10694 17 10695
spec 10732 4887 10733
subst 10672 10702 10674 10730 10734
subst 10672 10674 10594 10700 10735
refl 10669
law 10737
subst 10671 10663 10594 10736 10738
+ 1 10666
= 10667 10740
spec 53 9296 1384
refl 10664
law 10743
subst 10741 9581 9296 10742 10744
subst 10668 10669 10657 10739 10745
* 9274 376
+ 10665 9608
= 10747 10748
* 9298 8
* 9298 5
+ 10751 9517
= 10750 10752
all 10753
spec 74 9296 1384
spec 10754 51 10755
spec 10749 4887 10756
subst 10656 10664 10657 10746 10757
subst 10656 10657 10609 10662 10758
refl 10653
law 10760
subst 10655 10647 10609 10759 10761
+ 1 10650
= 10651 10763
= 10649 1
* 51 51
* 51 4887
+ 10766 10767
* 51 9272
+ 10766 10769
= 10770 1
+ 51 10767
+ 51 10769
= 10773 376
spec 56 4887 1384
refl 10772
law 10776
subst 10774 10767 4887 10775 10777
+ 1 10769
= 10770 10779
spec 56 51 1384
refl 10768
law 10782
subst 10780 10766 51 10781 10783
subst 10771 10772 10603 10778 10784
* 51 376
+ 10766 55
= 10786 10787
spec 10076 51 10077
spec 10788 4887 10789
subst 10765 10768 10603 10785 10790
refl 10648
law 10792
subst 10764 10646 10603 10791 10793
subst 10652 10653 10610 10762 10794
* 10605 1
+ 55 9608
= 10796 10797
spec 8821 9296 8822
spec 10798 10603 10799
subst 10608 10648 10610 10795 10800
subst 10608 10610 10597 10645 10801
* 10602 584
* 10605 10586
= 10804 10796
= 10586 1
+ 4887 51
+ 1 9272
= 10622 10808
spec 15 4887 1384
spec 10809 51 10810
s 4887
+ 9272 51
= 1 10813
= 10813 1
+ 4887 0
s 10816
+ 9272 0
s 10818
= 10819 193
add0 4887
law 10821
refl 10817
law 10823
subst 10820 10816 4887 10822 10824
addS 4887 0
law 10826
subst 10815 10817 10812 10825 10827
refl 10807
law 10829
subst 10814 10807 10812 10828 10830
= 10586 193
refl 584
law 10833
subst 10832 70 4887 10718 10834
subst 10806 10812 10807 10831 10835
subst 10806 10807 10603 10811 10836
refl 10803
law 10838
subst 10805 584 10603 10837 10839
* 1 10586
= 10599 10841
= 10598 1
+ 9296 51
spec 10660 51 10661
s 9296
+ 9274 51
= 1 10847
= 10847 1
+ 9296 0
s 10850
+ 9274 0
s 10852
= 10853 193
add0 9296
law 10855
refl 10851
law 10857
subst 10854 10850 9296 10856 10858
addS 9296 0
law 10860
subst 10849 10851 10846 10859 10861
refl 10844
law 10863
subst 10848 10844 10846 10862 10864
= 10598 193
spec 10716 5 10717
refl 589
law 10868
subst 10866 69 9296 10867 10869
subst 10843 10846 10844 10865 10870
subst 10843 10844 10602 10845 10871
refl 590
law 10873
subst 10842 589 10602 10872 10874
subst 10601 10803 10604 10840 10875
subst 10601 10604 10597 10802 10876
subst 10600 590 10597 10877 10874
+ 10596 51
+ 9272 9274
+ 10611 10880
+ 10881 51
= 10882 1
+ 51 10595
+ 10594 10884
+ 10611 376
+ 51 10620
= 10886 10887
* 17 9301
+ 10889 8
+ 10889 1
+ 5 10891
= 10890 10892
all 10893
spec 34 10594 1384
spec 10894 51 10895
spec 10888 10595 10896
+ 10595 51
+ 10594 10898
+ 10880 51
+ 10611 10900
= 10901 10620
= 10900 1
+ 4887 10602
+ 9272 376
= 10905 10637
spec 10629 51 10630
spec 10906 9296 10907
+ 4887 10844
+ 9272 10847
= 10910 10622
refl 10909
law 10912
subst 10911 10844 10602 10845 10913
+ 10880 1
+ 9272 10658
= 10915 10916
+ 5056 5
+ 10918 1
= 10919 10625
all 10920
spec 23 4887 1384
spec 10921 9296 10922
spec 10917 51 10923
subst 10903 10909 10904 10914 10924
subst 10903 10904 10884 10908 10925
refl 10899
law 10927
subst 10902 10898 10884 10926 10928
+ 10881 1
+ 10611 10915
= 10930 10931
+ 10889 5
+ 10933 1
= 10934 10890
all 10935
spec 23 10594 1384
spec 10936 10595 10937
spec 10932 51 10938
subst 10883 10899 10885 10929 10939
subst 10883 10885 10597 10897 10940
s 10596
= 1 10882
+ 10596 0
s 10944
+ 10881 0
s 10946
= 10947 193
add0 10596
law 10949
refl 10945
law 10951
subst 10948 10944 10596 10950 10952
addS 10596 0
law 10954
subst 10883 10945 10942 10953 10955
refl 10879
law 10957
subst 10943 10879 10942 10956 10958
= 10590 193
= 10589 1
* 1 9296
+ 10962 5
+ 1 10963
* 17 10964
* 5 9274
+ 10966 17
+ 5 10967
* 112 10968
= 10969 1
* 17 10963
+ 70 10971
* 112 10967
+ 148 10973
= 10974 1
+ 4887 10971
+ 9272 10973
= 10977 10622
= 10973 1
* 17 10962
+ 10980 69
* 112 10966
+ 10982 535
= 10983 1
+ 10594 69
+ 10611 535
= 10986 10620
refl 10985
law 10988
subst 10987 69 9296 10867 10989
+ 1 535
= 10983 10991
= 10982 1
* 17 9296
* 1 10994
* 5 9970
= 10996 59
= 9970 1
* 9296 17
spec 10732 17 10733
* 69 17
= 9976 1113
refl 11001
law 11003
subst 11002 69 9296 10867 11004
= 1 9976
* 535 1
* 112 70
= 11007 11008
spec 9520 5 9521
spec 11009 17 11010
subst 11006 11001 10994 11011 11004
subst 10998 11001 10999 11005 11012
subst 10998 10999 10593 11000 11013
refl 10995
law 11015
subst 10997 10994 10593 11014 11016
* 4887 9296
spec 10710 9296 10711
* 70 9296
* 148 9274
= 11021 9275
refl 11020
law 11023
subst 11022 70 4887 10718 11024
= 1 11021
spec 10693 9296 10723
subst 11026 11020 10980 11027 11024
subst 10993 11020 11018 11025 11028
subst 10993 11018 10995 11019 11029
subst 10993 10995 10594 11017 11030
refl 10981
law 11032
subst 10992 10980 10594 11031 11033
subst 10984 10985 10609 10990 11034
+ 10966 1
* 112 11036
+ 10982 448
= 11037 11038
spec 9490 10962 9491
spec 11039 5 11040
subst 10979 10981 10609 11035 11041
refl 10976
law 11043
subst 10978 10971 10609 11042 11044
+ 1 10973
= 10974 11046
refl 10972
law 11048
subst 11047 70 4887 10718 11049
subst 10975 10976 10615 11045 11050
spec 9490 1 9491
spec 8669 10963 11052
subst 10970 10972 10615 11051 11053
subst 10970 10615 10596 10632 11054
= 10589 448
= 10588 1
+ 10963 1
+ 10967 5
= 11059 1
+ 10962 13
+ 10966 8
+ 5 11036
= 11062 11063
* 17 9298
+ 11065 8
+ 11065 1
+ 5 11067
= 11066 11068
all 11069
spec 34 10962 1384
spec 11070 1 11071
spec 11064 5 11072
+ 10962 8
+ 10966 18
= 11075 11036
refl 11074
law 11077
subst 11076 8 13 8859 11078
+ 10967 1
+ 10966 25
= 11080 11081
+ 11065 5
+ 11083 1
= 11084 11066
all 11085
spec 23 10962 1384
spec 11086 5 11087
spec 11082 1 11088
subst 11060 11074 11061 11079 11089
subst 11060 11061 10964 11073 11090
= 10588 13
= 10587 1
* 5 10603
* 17 10606
= 11095 1
+ 5 10962
spec 7986 10962 7987
* 5 4887
+ 8653 11099
* 17 9272
+ 8656 11101
= 11102 1
+ 5 11099
+ 17 11101
= 11105 25
= 11101 1
* 64 17
spec 9590 17 9591
* 59 17
* 69 112
= 11111 1113
refl 11110
law 11113
subst 11112 59 64 10686 11114
= 1 11111
spec 84 17 10696
subst 11116 11110 11099 11117 11114
subst 11107 11110 11108 11115 11118
subst 11107 11108 10962 11109 11119
refl 11104
law 11121
subst 11106 11099 10962 11120 11122
+ 1 11101
= 11102 11124
refl 11100
law 11126
subst 11125 8653 5 3307 11127
subst 11103 11104 11097 11123 11128
spec 8685 4887 8686
subst 11096 11100 11097 11129 11130
subst 11096 11097 10963 11098 11131
= 10587 70
refl 585
law 11134
subst 11133 584 10603 10837 11135
subst 11093 11094 10963 11132 11136
refl 586
law 11138
subst 11092 585 10963 11137 11139
subst 11057 11058 10964 11091 11140
refl 587
law 11142
subst 11056 586 10964 11141 11143
subst 10961 10965 10596 11055 11144
refl 588
law 11146
subst 10960 587 10596 11145 11147
subst 10591 10942 10879 10959 11148
subst 10591 10879 10597 10941 11149
subst 10591 10597 590 10878 11150
gen 11151
gen 11152
gen 11153
mp 594 10585 11154
intro 11155
* 5307 5
* 5934 1
s 11158
= 11157 11159
imp 11160 89
all 11161
imp 11162 89
imp 11163 89
all 11164
imp 11165 89
= 58 341
imp 11167 89
all 11168
spec 6706 193 1384
spec 434 1 1384
mp 434 11170 11171
= 113 127
imp 11173 89
all 11174
imp 11175 89
imp 811 186
imp 6563 11177
spec 1400 17 1401
spec 11178 112 11179
+ 193 5
= 11181 17
spec 603 5 1384
+ 6 17
= 11184 1
+ 51 13
+ 168 5
= 1 11187
= 11187 1
+ 3577 5
= 11190 1
+ 51 18
= 11192 376
refl 10107
law 11194
subst 11193 8 13 8859 11195
+ 3577 1
+ 51 25
= 11197 11198
spec 10641 5 10642
spec 11199 1 11200
subst 11191 10107 11186 11196 11201
= 11187 13
= 168 1
+ 5 51
spec 7986 51 7987
= 1 3605
= 3605 1
+ 5 0
s 11209
= 3613 193
add0 5
law 11212
refl 11210
law 11214
subst 11211 11209 5 11213 11215
addS 5 0
law 11217
subst 11208 11210 6 11216 11218
refl 11205
law 11220
subst 11207 11205 6 11219 11221
subst 11204 11205 8817 11206 11222
refl 7
law 11224
subst 11203 6 8817 11223 11225
subst 11189 10639 11186 11202 11226
subst 11188 7 11186 11227 11225
+ 376 5
spec 10641 1 10642
spec 10640 5 11230
= 11184 42
= 6 1
+ 1 51
spec 15 1 1384
spec 14 51 11235
= 1 11205
= 11205 1
+ 1 0
s 11239
= 11210 193
add0 1
law 11242
refl 11240
law 11244
subst 11241 11239 1 11243 11245
addS 1 0
law 11247
subst 11238 11240 193 11246 11248
refl 11234
law 11250
subst 11237 11234 193 11249 11251
subst 11233 11234 376 11236 11252
refl 11181
law 11254
subst 11232 193 376 11253 11255
subst 11185 11229 11186 11231 11256
subst 11185 11186 7 11228 11257
subst 11185 7 17 1384 11258
mp 11182 11183 11259
intro 11260
mp 605 11180 11261
mp 11176 11262 1384
mp 340 11172 11263
* 6860 5
s 10508
= 11265 11266
imp 11267 89
all 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
* 5307 1
* 5306 5306
* 5306 11275
s 11276
= 11274 11277
imp 11278 89
all 11279
= 376 5306
imp 11281 89
all 11282
imp 11283 89
spec 533 562 1384
= 376 310
imp 11286 89
all 11287
imp 11288 89
imp 380 11289
imp 8178 11290
spec 446 168 1384
spec 11291 341 11292
mp 8174 11293 8209
mp 6753 11294 1384
mp 11284 11285 11295
* 740 847
s 11297
* 11298 5
s 10493
= 11299 11300
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
all 11305
imp 11306 89
* 309 17
* 309 6859
* 11308 11309
+ 11310 5
* 6860 11311
= 11312 11266
imp 11313 89
all 11314
imp 11315 89
* 307 5306
* 2905 11317
+ 11318 1
spec 11305 11319 1384
* 5307 11319
* 5934 11318
s 11322
= 11321 11323
spec 11314 11318 1384
= 11312 1
* 5307 11318
+ 11327 11274
* 6860 11310
+ 11329 11265
= 11330 1
+ 11327 11277
* 6859 6859
* 6859 11333
s 11334
+ 11329 11335
= 11336 1
* 694 11318
s 11338
+ 11327 11339
* 5872 11310
s 11341
+ 11329 11342
= 11343 1
+ 5307 694
* 11345 11318
s 11346
+ 6860 5872
* 11348 11310
s 11349
* 1 11310
s 11351
= 11350 11352
= 1 5963
= 5963 1
+ 307 168
* 11356 263
s 11357
+ 309 307
* 11359 700
s 11360
= 11361 1
+ 5306 694
s 11363
= 1 11348
+ 6860 1
+ 6859 1
s 11367
= 11366 11368
spec 11 5306 1384
spec 11369 694 11370
refl 11345
law 11372
subst 11365 11345 11364 11371 11373
= 11361 193
* 11359 1
+ 747 490
= 11376 11377
+ 740 5
* 11379 1
+ 7461 59
= 11380 11381
all 11382
spec 80 307 1384
spec 11383 168 11384
spec 11378 263 11385
refl 11358
law 11387
subst 11375 11357 11363 11386 11388
subst 11362 11364 11345 11374 11389
s 3400
= 5963 11391
+ 307 17
s 11393
= 1 11359
addS 307 17
law 11396
refl 11356
law 11398
subst 11395 11356 11394 11397 11399
= 740 193
+ 309 112
= 1 11402
refl 11393
law 11404
subst 11403 11393 127 1384 11405
refl 309
law 11407
subst 11401 127 11393 11406 11408
subst 8828 11394 11356 11400 11409
refl 5934
law 11411
subst 11392 309 11356 11410 11412
subst 11355 11358 11345 11390 11413
subst 11354 5934 11345 11414 11412
refl 11347
law 11416
subst 11353 11345 5934 11415 11417
+ 11327 11338
s 11419
+ 11329 11341
s 11421
= 11422 193
= 1 11349
* 11348 1
* 6860 1
* 5872 1
+ 11426 11427
= 11425 11428
+ 11298 5
* 11430 1
* 11298 1
+ 11432 59
= 11431 11433
all 11434
spec 80 5307 1384
spec 11435 694 11436
spec 11429 11318 11437
refl 11346
law 11439
subst 11424 11346 11419 11438 11440
refl 11420
law 11442
subst 11423 11419 11346 11441 11443
addS 11327 11338
law 11445
subst 11344 11420 11347 11444 11446
subst 11344 11347 11323 11418 11447
+ 11329 193
= 11336 11449
= 1 11341
= 11341 1
* 168 2905
* 263 11317
* 11453 11454
* 700 11309
* 1 11456
= 11457 11334
* 307 11308
= 1 11459
= 11459 1
* 168 5
* 307 11462
* 307 17
* 309 11464
= 11465 747
refl 11463
law 11467
subst 11466 11462 263 1384 11468
+ 10966 9272
+ 9296 11470
+ 5 11471
= 1 11465
= 11465 1
+ 5 9296
* 3579 11475
* 3635 9279
= 11477 1
+ 11475 11470
+ 9279 1
+ 17 10658
= 11480 11481
spec 8559 9296 8560
spec 11482 11470 11483
* 51 11475
* 112 11475
+ 11485 11486
* 51 9279
* 127 9279
+ 11488 11489
= 11490 1
+ 11475 11486
+ 9279 11489
= 11493 11480
= 11489 1
+ 9272 10966
+ 1 5056
= 10626 11497
spec 15 9272 1384
spec 11498 10966 11499
* 112 9296
+ 148 11501
* 127 9274
+ 146 11503
= 11504 1
+ 9272 11501
+ 5056 11503
= 11507 10626
= 11503 1
* 5 535
* 17 3214
= 11511 70
refl 11510
law 11513
subst 11512 535 9274 9677 11514
* 9272 17
* 5056 1
* 17 2736
= 11517 11518
spec 10694 112 10695
spec 11519 17 11520
* 148 17
* 146 112
= 11523 1113
refl 11522
law 11525
subst 11524 148 9272 10005 11526
= 1 11523
* 146 1
* 127 70
= 11529 11530
spec 3526 5 3527
spec 11531 17 11532
subst 11528 11522 11501 11533 11526
subst 11509 11522 11516 11527 11534
subst 11509 11516 11510 11521 11535
subst 11509 11510 10966 11515 11536
refl 11506
law 11538
subst 11508 11501 10966 11537 11539
+ 1 11503
= 11504 11541
refl 11502
law 11543
subst 11542 148 9272 10005 11544
subst 11505 11506 11496 11540 11545
* 127 25
+ 146 2736
= 11547 11548
* 341 8
+ 3522 2741
= 11550 11551
all 11552
spec 74 112 1384
spec 11553 5 11554
spec 11549 9296 11555
subst 11495 11502 11496 11546 11556
subst 11495 11496 11470 11500 11557
refl 11492
law 11559
subst 11494 11486 11470 11558 11560
+ 1 11489
= 11490 11562
= 11488 1
* 51 9296
+ 248 11565
+ 4372 10051
= 11567 1
+ 5 11565
+ 17 10051
= 11570 25
spec 56 9296 1384
refl 11569
law 11573
subst 11571 11565 9296 11572 11574
+ 1 10051
= 11567 11576
refl 11566
law 11578
subst 11577 248 5 10065 11579
subst 11568 11569 11475 11575 11580
spec 10072 9296 10078
subst 11564 11566 11475 11581 11582
refl 11487
law 11584
subst 11563 11485 11475 11583 11585
subst 11491 11492 11479 11561 11586
spec 10172 11475 10173
subst 11478 11487 11479 11587 11588
subst 11478 11479 11472 11484 11589
* 3579 11462
* 3635 11464
= 11592 10170
= 11464 1
* 3577 5
* 3579 17
= 11596 1
+ 248 69
+ 4372 535
= 11599 1
+ 5 69
+ 17 535
= 11602 25
refl 11601
law 11604
subst 11603 69 9296 10867 11605
= 11599 10991
refl 11598
law 11608
subst 11607 248 5 10065 11609
subst 11600 11601 11475 11606 11610
= 10152 10155
spec 8821 17 8822
spec 11612 5 11613
subst 11597 11598 11475 11611 11614
= 11464 4887
refl 11462
law 11617
subst 11616 168 3577 3625 11618
subst 11594 11595 11475 11615 11619
refl 11591
law 11621
subst 11593 11462 11475 11620 11622
* 1 11464
= 11465 11624
subst 11625 307 3579 9651 11468
subst 11474 11591 11476 11623 11626
subst 11474 11476 11472 11590 11627
subst 11473 11463 11472 11628 11468
+ 5 9272
* 3577 11630
+ 17 5056
* 3579 11632
= 11633 1
+ 9296 10966
+ 11630 11635
+ 9274 11065
+ 11632 11637
= 11638 1
+ 9272 11635
+ 5 11640
+ 5056 11637
+ 17 11642
= 11643 25
= 11642 1
+ 9296 11496
+ 5056 11065
+ 9274 11647
= 11648 10658
refl 11646
law 11650
subst 11649 11496 11470 11500 11651
+ 5056 10658
+ 9274 10626
= 11653 11654
+ 952 8
+ 952 1
+ 5 11657
= 11656 11658
all 11659
spec 34 9272 1384
spec 11660 9296 11661
spec 11655 10966 11662
subst 11645 11646 11471 11652 11663
refl 11641
law 11665
subst 11644 11640 11471 11664 11666
+ 11632 1
+ 17 10626
= 11668 11669
spec 8559 9272 8560
spec 11670 11635 11671
subst 11639 11641 11472 11667 11672
* 51 11630
* 17 11630
+ 11674 11675
* 51 11632
* 112 11632
+ 11677 11678
= 11679 1
+ 11630 11675
+ 11632 11678
= 11682 11668
= 11678 1
+ 69 11101
* 112 5056
+ 535 11686
= 11687 1
+ 9296 11101
+ 9274 11686
= 11690 10658
= 11686 1
* 9296 112
spec 10732 112 10733
* 535 127
= 11695 2653
refl 11111
law 11697
subst 11696 69 9296 10867 11698
= 1 11695
spec 11009 112 11010
subst 11700 11111 11101 11701 11698
subst 11692 11111 11693 11699 11702
subst 11692 11693 10966 11694 11703
refl 11689
law 11705
subst 11691 11101 10966 11704 11706
+ 1 11686
= 11687 11708
refl 11685
law 11710
subst 11709 69 9296 10867 11711
subst 11688 11689 11635 11707 11712
* 112 25
+ 535 448
= 11714 11715
spec 9490 5 9491
spec 11716 9272 11717
subst 11684 11685 11635 11713 11718
refl 11681
law 11720
subst 11683 11675 11635 11719 11721
+ 1 11678
= 11679 11723
= 11677 1
+ 248 10769
* 51 5056
+ 4372 11727
= 11728 1
+ 5 10769
+ 17 11727
= 11731 25
spec 56 9272 1384
refl 11730
law 11734
subst 11732 10769 9272 11733 11735
+ 1 11727
= 11728 11737
refl 11726
law 11739
subst 11738 248 5 10065 11740
subst 11729 11730 11630 11736 11741
spec 10072 9272 10078
subst 11725 11726 11630 11742 11743
refl 11676
law 11745
subst 11724 11674 11630 11744 11746
subst 11680 11681 11636 11722 11747
spec 11612 11630 11613
subst 11634 11676 11636 11748 11749
subst 11634 11636 11472 11673 11750
* 3577 2905
* 3579 11308
= 11753 10152
= 11308 1
* 3579 5
* 3635 17
= 11757 1
+ 248 148
+ 4372 146
= 11760 1
+ 5 148
+ 17 146
= 11763 25
refl 11762
law 11765
subst 11764 148 9272 10005 11766
+ 1 146
= 11760 11768
refl 11759
law 11770
subst 11769 248 5 10065 11771
subst 11761 11762 11630 11767 11772
spec 10172 5 10173
subst 11758 11759 11630 11773 11774
= 11308 4887
refl 2905
law 11777
subst 11776 307 3579 9651 11778
subst 11755 11756 11630 11775 11779
refl 11752
law 11781
subst 11754 2905 11630 11780 11782
* 1 11308
= 11459 11784
refl 11453
law 11786
subst 11785 168 3577 3625 11787
subst 11461 11752 11631 11783 11788
subst 11461 11631 11472 11751 11789
subst 11461 11472 11463 11629 11790
subst 11461 11463 5306 11469 11791
subst 11460 11453 5306 11792 11787
* 6859 1
= 11794 11334
= 1 11456
= 11456 1
* 263 307
* 11798 5306
* 700 309
* 11800 6859
* 1 6859
= 11801 11802
* 700 1
= 11804 3400
spec 66 263 1384
spec 11805 307 11806
refl 11799
law 11808
subst 11803 11798 5306 11807 11809
= 1 11801
* 11800 1
* 700 747
= 11812 11813
* 847 5
* 11815 1
* 847 59
= 11816 11817
all 11818
spec 86 263 1384
spec 11819 307 11820
spec 11814 5306 11821
subst 11811 11799 11454 11822 11809
subst 11797 11799 11275 11810 11823
refl 11454
law 11825
subst 11796 11454 11275 11824 11826
refl 11276
law 11828
subst 11795 11275 11454 11827 11829
subst 11458 5306 11453 11793 11830
* 11308 1
* 5872 11832
* 11459 11804
= 11833 11834
* 5918 59
* 847 1
* 310 11837
= 11836 11838
all 11839
* 4286 59
* 1086 70
= 11841 11842
all 11843
all 11844
spec 541 168 1384
spec 11845 263 11846
spec 11840 2905 11847
spec 11835 11317 11848
subst 11452 11455 11276 11831 11849
refl 11338
law 11851
subst 11451 11338 11276 11850 11852
refl 11332
law 11854
subst 11450 11276 11338 11853 11855
subst 11337 11340 11323 11448 11856
+ 11329 1
= 11330 11858
refl 11328
law 11860
subst 11859 11274 11277 1384 11861
subst 11331 11332 11323 11857 11862
+ 11310 1
* 6860 11864
+ 11329 11426
= 11865 11866
* 11298 8
+ 11299 11432
= 11868 11869
all 11870
spec 74 5307 1384
spec 11871 11318 11872
spec 11867 1 11873
subst 11326 11328 11323 11863 11874
mp 11324 11325 11875
intro 11876
mp 11316 11320 11877
intro 11878
mp 11307 1384 11879
intro 11880
gen 11881
mp 11280 11296 11882
intro 11883
dne 11884
mp 11273 1384 11885
intro 11886
gen 11887
mp 11169 11264 11888
intro 11889
dne 11890
mp 11166 1384 11891
intro 11892
gen 11893
mp 218 1384 11894
intro 11895
dne 11896
intro 11897
intro 11898
intro 11899
intro 11900
gen 11901
gen 11902
gen 11903
gen 11904
mp 583 11156 11905
intro 11906
* 3214 69
= 11908 1
* 112 83
* 112 69
* 127 11911
= 11912 1
* 112 9589
* 146 148
= 1 11915
spec 11531 70 11532
refl 537
law 11918
subst 11916 537 11914 11917 11919
= 11912 2736
= 11911 1
* 17 148
= 1 11923
= 11923 1
= 11923 70
refl 9589
law 11927
subst 11926 70 4887 10718 11928
subst 11925 11099 10962 11120 11929
subst 11924 9589 10962 11930 11928
* 17 64
= 11501 1
* 1 69
= 11510 59
refl 11934
law 11936
subst 11935 69 9296 10867 11937
* 4887 5
spec 10710 5 10711
* 70 5
= 11522 4887
refl 11941
law 11943
subst 11942 70 4887 10718 11944
= 1 11522
spec 10693 5 10723
subst 11946 11941 11932 11947 11944
subst 11933 11941 11939 11945 11948
subst 11933 11939 11934 11940 11949
subst 11933 11934 10962 11938 11950
= 11911 448
refl 83
law 11953
subst 11952 59 64 10686 11954
subst 11922 11932 10962 11951 11955
subst 11922 10962 9589 11931 11956
refl 11910
law 11958
subst 11921 83 9589 11957 11959
subst 11913 11914 537 11920 11960
spec 9985 59 9986
subst 11909 11910 537 11961 11962
gen 11963
gen 11964
gen 11965
gen 11966
mp 542 11907 11967
intro 11968
spec 524 1 1384
mp 380 11970 1384
* 168 1
* 17 10592
s 11973
= 11972 11974
imp 11975 89
all 11976
imp 11977 89
s 59
* 6 11979
= 11980 528
spec 11976 11979 1384
s 64
* 193 11983
* 1 1
* 1 11985
s 11986
= 11984 11987
subst 2690 5 193 1384 2698
* 6 5
s 11990
* 5549 11991
= 11992 1
+ 11985 11986
+ 11985 11994
+ 11985 11995
+ 1 11996
+ 1 11997
+ 1 11998
+ 51 11999
+ 51 12000
* 193 193
* 193 12002
s 12003
* 6 6
* 6 12005
s 12006
= 1 12007
= 12007 1
+ 12000 51
+ 526 527
+ 526 12011
+ 526 12012
+ 5 12013
+ 5 12014
+ 5 12015
+ 51 12016
+ 12017 51
= 12018 1
+ 11999 51
+ 51 12020
+ 12016 51
+ 51 12022
= 12023 376
= 12022 1
+ 51 11998
+ 1 12026
spec 10108 11998 10110
+ 11998 51
+ 1 12029
+ 12015 51
+ 5 12031
= 12032 8
= 12031 1
+ 51 11997
+ 1 12035
spec 10108 11997 10110
+ 11997 51
+ 1 12038
+ 12014 51
+ 5 12040
= 12041 8
= 12040 1
+ 51 11996
+ 1 12044
spec 10108 11996 10110
+ 11996 51
+ 1 12047
+ 12013 51
+ 5 12049
= 12050 8
= 12049 1
+ 51 11995
+ 11985 12053
+ 526 376
+ 526 1
+ 51 12056
= 12055 12057
+ 10592 8
+ 10592 1
+ 5 12060
= 12059 12061
all 12062
spec 34 11985 1384
spec 12063 51 12064
spec 12058 11995 12065
+ 11995 51
+ 11985 12067
+ 12012 51
+ 526 12069
= 12070 12056
= 12069 1
+ 51 11994
+ 11985 12073
spec 12058 11994 12065
+ 11994 51
+ 11985 12076
+ 12011 51
+ 526 12078
= 12079 12056
= 12078 1
+ 51 11986
+ 11985 12082
spec 12058 11986 12065
+ 11986 51
+ 11985 12085
+ 527 51
+ 526 12087
= 12088 12056
+ 527 1
+ 1 527
= 12090 12091
spec 15 11986 1384
spec 12092 51 12093
refl 12086
law 12095
subst 12089 12085 12082 12094 12096
+ 12011 1
+ 526 12090
= 12098 12099
+ 10592 5
+ 12101 1
= 12102 12059
all 12103
spec 23 11985 1384
spec 12104 11986 12105
spec 12100 51 12106
subst 12081 12086 12083 12097 12107
subst 12081 12083 12073 12084 12108
refl 12077
law 12110
subst 12080 12076 12073 12109 12111
+ 12012 1
+ 526 12098
= 12113 12114
spec 12104 11994 12105
spec 12115 51 12116
subst 12072 12077 12074 12112 12117
subst 12072 12074 12053 12075 12118
refl 12068
law 12120
subst 12071 12067 12053 12119 12121
+ 12013 1
+ 526 12113
= 12123 12124
spec 12104 11995 12105
spec 12125 51 12126
subst 12052 12068 12054 12122 12127
subst 12052 12054 12044 12066 12128
refl 12048
law 12130
subst 12051 12047 12044 12129 12131
+ 12014 1
+ 5 12123
= 12133 12134
spec 22 11996 8602
spec 12135 51 12136
subst 12043 12048 12045 12132 12137
subst 12043 12045 12035 12046 12138
refl 12039
law 12140
subst 12042 12038 12035 12139 12141
+ 12015 1
+ 5 12133
= 12143 12144
spec 22 11997 8602
spec 12145 51 12146
subst 12034 12039 12036 12142 12147
subst 12034 12036 12026 12037 12148
refl 12030
law 12150
subst 12033 12029 12026 12149 12151
+ 12016 1
+ 5 12143
= 12153 12154
spec 22 11998 8602
spec 12155 51 12156
subst 12025 12030 12027 12152 12157
subst 12025 12027 12000 12028 12158
refl 12021
law 12160
subst 12024 12020 12000 12159 12161
+ 12017 1
+ 51 12153
= 12163 12164
spec 10641 11999 10642
spec 12165 51 12166
subst 12019 12021 12001 12162 12167
s 12000
= 1 12018
+ 12000 0
s 12171
+ 12017 0
s 12173
= 12174 193
add0 12000
law 12176
refl 12172
law 12178
subst 12175 12171 12000 12177 12179
addS 12000 0
law 12181
subst 12019 12172 12169 12180 12182
refl 12010
law 12184
subst 12170 12010 12169 12183 12185
= 12007 193
= 12006 1
+ 1 11985
+ 1 12189
+ 51 12190
* 376 12191
+ 5 526
+ 5 12193
+ 51 12194
* 8817 12195
= 12196 1
+ 1 11995
+ 12191 12198
+ 5 12012
+ 12195 12200
= 12201 1
+ 12190 12198
+ 51 12203
+ 12194 12200
+ 51 12205
= 12206 376
= 12205 1
+ 12189 12198
+ 1 12209
+ 12193 12200
+ 5 12211
= 12212 8
= 12211 1
+ 11985 12198
+ 1 12215
+ 526 12200
+ 5 12217
= 12218 8
+ 526 8
+ 5 12056
= 12220 12221
spec 12063 1 12064
spec 12222 11995 12223
refl 12216
law 12225
subst 12219 12215 11997 12224 12226
+ 12193 1
= 12228 12221
spec 22 11985 8602
spec 12229 12198 12230
subst 12214 12216 11998 12227 12231
refl 12210
law 12233
subst 12213 12209 11998 12232 12234
+ 12194 1
+ 5 12228
= 12236 12237
spec 22 12189 8602
spec 12238 12198 12239
subst 12208 12210 11999 12235 12240
refl 12204
law 12242
subst 12207 12203 11999 12241 12243
+ 12195 1
+ 51 12236
= 12245 12246
spec 10641 12190 10642
spec 12247 12198 12248
subst 12202 12204 12000 12244 12249
* 51 12191
* 1 12191
+ 12251 12252
* 51 12195
* 5 12195
+ 12254 12255
= 12256 1
+ 12191 12252
+ 12195 12255
= 12259 12245
= 12255 1
* 1 12190
+ 52 12262
* 5 12194
+ 8653 12264
= 12265 1
+ 1 12262
+ 5 12264
= 12268 8
= 12264 1
* 1 12189
+ 11985 12271
* 5 12193
+ 526 12273
= 12274 12056
* 5 8
+ 526 59
= 12276 12277
spec 73 1 8706
spec 12278 11985 12279
refl 12272
law 12281
subst 12275 12271 11994 12280 12282
spec 12278 12189 12279
subst 12270 12272 11995 12283 12284
refl 12267
law 12286
subst 12269 12262 11995 12285 12287
+ 1 12264
= 12265 12289
refl 12263
law 12291
subst 12290 52 1 8714 12292
subst 12266 12267 12198 12288 12293
spec 8721 12190 8722
subst 12261 12263 12198 12294 12295
refl 12258
law 12297
subst 12260 12252 12198 12296 12298
+ 1 12255
= 12256 12300
= 12254 1
* 51 12190
+ 10766 12303
* 51 12194
+ 10766 12305
= 12306 1
+ 51 12303
+ 51 12305
= 12309 376
= 12305 1
* 51 12189
+ 55 12312
* 51 12193
+ 248 12314
= 12315 1
+ 1 12312
+ 5 12314
= 12318 8
= 12314 1
* 51 11985
+ 55 12321
* 51 526
+ 248 12323
= 12324 1
+ 1 12321
+ 5 12323
= 12327 8
spec 56 11985 1384
refl 12326
law 12330
subst 12328 12321 11985 12329 12331
+ 1 12323
= 12324 12333
refl 12322
law 12335
subst 12334 55 1 9203 12336
subst 12325 12326 12189 12332 12337
spec 10076 1 10077
spec 10075 11985 12339
subst 12320 12322 12189 12338 12340
refl 12317
law 12342
subst 12319 12312 12189 12341 12343
+ 1 12314
= 12315 12345
refl 12313
law 12347
subst 12346 55 1 9203 12348
subst 12316 12317 12190 12344 12349
spec 10075 12189 12339
subst 12311 12313 12190 12350 12351
refl 12308
law 12353
subst 12310 12303 12190 12352 12354
+ 1 12305
= 12306 12356
refl 12304
law 12358
subst 12357 10766 51 10781 12359
subst 12307 12308 12191 12355 12360
spec 10788 12190 10789
subst 12302 12304 12191 12361 12362
refl 12253
law 12364
subst 12301 12251 12191 12363 12365
subst 12257 12258 12199 12299 12366
spec 8821 1 8822
spec 8820 12191 12368
subst 12197 12253 12199 12367 12369
subst 12197 12199 12000 12250 12370
* 376 12002
* 8817 12005
= 12373 8818
= 12005 1
* 376 376
* 8817 8817
= 12377 1
+ 376 12189
spec 10640 12189 11230
* 1 376
+ 10786 12381
* 51 8817
* 5 8817
+ 12383 12384
= 12385 1
+ 376 12381
+ 8817 12384
= 12388 10639
= 12384 1
+ 52 11985
+ 8653 526
+ 1 526
= 12392 12393
refl 12391
law 12395
subst 12394 52 1 8714 12396
spec 8721 1 8722
subst 12390 12391 12189 12397 12398
refl 12387
law 12400
subst 12389 12381 12189 12399 12401
+ 1 12384
= 12385 12403
= 12383 1
+ 10766 248
= 12406 1
+ 51 55
+ 51 248
= 12409 376
refl 12408
law 12411
subst 12410 55 1 9203 12412
+ 1 248
= 12406 12414
refl 10787
law 12416
subst 12415 10766 51 10781 12417
subst 12407 12408 376 12413 12418
spec 10788 1 10789
subst 12405 10787 376 12419 12420
refl 12382
law 12422
subst 12404 10786 376 12421 12423
subst 12386 12387 12379 12402 12424
spec 8820 376 12368
subst 12378 12382 12379 12425 12426
subst 12378 12379 12191 12380 12427
* 376 193
* 8817 6
= 12430 8818
refl 12429
law 12432
subst 12431 193 376 11253 12433
* 1 6
= 12005 12435
refl 12002
law 12437
subst 12436 193 376 11253 12438
subst 12375 12429 12376 12434 12439
subst 12375 12376 12191 12428 12440
refl 12372
law 12442
subst 12374 12002 12191 12441 12443
* 1 12005
= 12006 12445
refl 12003
law 12447
subst 12446 193 376 11253 12448
subst 12188 12372 12192 12444 12449
subst 12188 12192 12000 12371 12450
refl 12004
law 12452
subst 12187 12003 12000 12451 12453
subst 12009 12169 12010 12186 12454
subst 12009 12010 12001 12168 12455
subst 12008 12004 12001 12456 12453
+ 51 376
+ 51 12189
* 12458 12459
+ 51 8817
+ 51 12193
* 12461 12462
= 12463 1
+ 1 12198
+ 51 12465
+ 12459 12466
+ 5 12200
+ 51 12468
+ 12462 12469
= 12470 1
+ 12189 12466
+ 51 12472
+ 12193 12469
+ 51 12474
= 12475 376
= 12474 1
+ 11985 12466
+ 1 12478
+ 526 12469
+ 5 12480
= 12481 8
= 12480 1
+ 11985 12465
+ 51 12484
+ 526 12468
+ 51 12486
= 12487 376
= 12486 1
spec 12222 12198 12223
subst 12489 12216 11998 12227 12490
refl 12485
law 12492
subst 12488 12484 11998 12491 12493
spec 12058 12465 12065
subst 12483 12485 12026 12494 12495
refl 12479
law 12497
subst 12482 12478 12026 12496 12498
spec 12229 12466 12230
subst 12477 12479 12027 12499 12500
subst 12477 12027 12000 12028 12501
refl 12473
law 12503
subst 12476 12472 12000 12502 12504
+ 12462 1
+ 51 12228
= 12506 12507
spec 10641 12189 10642
spec 12508 12466 12509
subst 12471 12473 12001 12505 12510
* 51 12459
* 376 12459
+ 12512 12513
* 51 12462
* 8817 12462
+ 12515 12516
= 12517 1
+ 12459 12513
+ 12462 12516
= 12520 12506
= 12516 1
+ 1 11994
+ 12459 12523
+ 5 12011
+ 12462 12525
= 12526 1
+ 12189 12523
+ 51 12528
+ 12193 12525
+ 51 12530
= 12531 376
= 12530 1
+ 11985 12523
+ 1 12534
+ 526 12525
+ 5 12536
= 12537 8
spec 12222 11994 12223
refl 12535
law 12540
subst 12538 12534 12198 12539 12541
spec 12229 12523 12230
subst 12533 12535 12465 12542 12543
refl 12529
law 12545
subst 12532 12528 12465 12544 12546
spec 12508 12523 12509
subst 12527 12529 12466 12547 12548
* 1 12459
+ 12512 12550
* 5 12462
+ 12515 12552
= 12553 1
+ 12459 12550
+ 12462 12552
= 12556 12506
= 12552 1
+ 52 12271
+ 8653 12273
= 12560 1
+ 1 12271
+ 5 12273
= 12563 8
refl 12562
law 12565
subst 12564 12271 11994 12280 12566
+ 1 12273
= 12560 12568
refl 12559
law 12570
subst 12569 52 1 8714 12571
subst 12561 12562 12523 12567 12572
spec 8721 12189 8722
subst 12558 12559 12523 12573 12574
refl 12555
law 12576
subst 12557 12550 12523 12575 12577
+ 1 12552
= 12553 12579
= 12515 1
+ 10766 12312
+ 10766 12314
= 12583 1
+ 51 12312
+ 51 12314
= 12586 376
refl 12585
law 12588
subst 12587 12312 12189 12341 12589
= 12583 12345
refl 12582
law 12592
subst 12591 10766 51 10781 12593
subst 12584 12585 12459 12590 12594
spec 10788 12189 10789
subst 12581 12582 12459 12595 12596
refl 12551
law 12598
subst 12580 12512 12459 12597 12599
subst 12554 12555 12524 12578 12600
spec 8820 12459 12368
subst 12522 12551 12524 12601 12602
subst 12522 12524 12466 12549 12603
refl 12519
law 12605
subst 12521 12513 12466 12604 12606
+ 1 12516
= 12517 12608
refl 12514
law 12610
subst 12609 12512 12459 12597 12611
subst 12518 12519 12467 12607 12612
* 12461 1
+ 55 8818
= 12614 12615
spec 8821 376 8822
spec 12616 12459 12617
subst 12464 12514 12467 12613 12618
subst 12464 12467 12001 12511 12619
* 193 1
s 12621
* 12458 12622
* 12461 11991
= 12624 12614
= 11991 1
+ 12189 51
+ 12193 51
= 12628 1
+ 51 11985
+ 1 12630
spec 10108 11985 10110
+ 11985 51
+ 1 12633
+ 526 51
+ 5 12635
= 12636 8
= 12056 12393
spec 15 11985 1384
spec 12638 51 12639
refl 12634
law 12641
subst 12637 12633 12630 12640 12642
spec 12229 51 12230
subst 12629 12634 12631 12643 12644
subst 12629 12631 12459 12632 12645
s 12189
= 1 12628
+ 12189 0
s 12649
+ 12193 0
s 12651
= 12652 193
add0 12189
law 12654
refl 12650
law 12656
subst 12653 12649 12189 12655 12657
addS 12189 0
law 12659
subst 12629 12650 12647 12658 12660
refl 12627
law 12662
subst 12648 12627 12647 12661 12663
= 11991 193
= 11990 1
* 376 1
* 8817 5
= 12668 1
+ 55 11985
+ 248 526
= 12671 12393
refl 12670
law 12673
subst 12672 55 1 9203 12674
spec 8820 1 12368
subst 12669 12670 12189 12675 12676
= 11990 64
refl 12621
law 12679
subst 12678 193 376 11253 12680
subst 12666 12667 12189 12677 12681
refl 12622
law 12683
subst 12665 12621 12189 12682 12684
subst 12626 12647 12627 12664 12685
subst 12626 12627 12459 12646 12686
refl 12623
law 12688
subst 12625 12622 12459 12687 12689
* 1 11991
= 11992 12691
s 193
= 5549 1
+ 376 51
+ 8817 51
= 12696 1
+ 51 11234
+ 51 11205
= 12699 376
refl 12698
law 12701
subst 12700 11234 376 11236 12702
spec 10640 51 11230
subst 12697 12698 12458 12703 12704
s 376
= 1 12696
+ 376 0
s 12708
+ 8817 0
s 12710
= 12711 193
add0 376
law 12713
refl 12709
law 12715
subst 12712 12708 376 12714 12716
addS 376 0
law 12718
subst 12697 12709 12706 12717 12719
refl 12695
law 12721
subst 12707 12695 12706 12720 12722
= 5549 193
refl 12693
law 12725
subst 12724 193 376 11253 12726
subst 12694 12706 12695 12723 12727
subst 12694 12695 12458 12705 12728
* 12693 12622
refl 12730
law 12731
subst 12692 12693 12458 12729 12732
subst 11993 12623 12460 12690 12733
subst 11993 12460 12001 12620 12734
subst 11993 12001 12004 12457 12735
subst 11988 193 5 11989 12736
mp 11981 11982 12737
intro 12738
mp 11978 1384 12739
intro 12740
gen 12741
mp 196 11971 12742
intro 12743
dne 12744
intro 12745
gen 12746
mp 534 11969 12747
intro 12748
spec 198 1 1384
mp 380 2548 1384
mp 2544 12751 2561
intro 12752
mp 192 12750 12753
intro 12754
gen 12755
mp 525 12749 12756
intro 12757
imp 512 89
all 12759
= 7253 17
imp 12761 89
all 12762
imp 12763 89
imp 12764 89
imp 792 12765
imp 12766 89
imp 12767 89
all 12768
imp 12769 89
* 193 5
spec 502 12771 1384
spec 12770 17 12772
imp 800 89
all 12774
imp 12775 89
spec 12774 1 1384
imp 7260 800
* 563 1
+ 12779 5
= 12780 263
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
imp 5021 12785
imp 12786 89
imp 12787 5030
all 12788
= 505 700
imp 12790 89
all 12791
imp 12792 89
imp 12793 89
imp 273 12794
imp 12795 89
= 700 275
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
imp 273 12801
imp 12802 89
imp 12796 12803
all 12804
all 12805
spec 516 112 1384
spec 12806 17 12807
spec 12789 5 12808
spec 12778 1 12809
mp 512 12810 1384
mp 282 12777 12811
intro 12812
mp 12776 1384 12813
intro 12814
gen 12815
mp 12760 12773 12816
intro 12817
dne 12818
gen 12819
gen 12820
gen 12821
mp 523 12758 12822
intro 12823
mp 511 1384 7399
intro 12825
dne 12826
mp 273 1384 12827
mp 509 1384 1384
intro 12829
intro 12830
mp 511 1384 12831
intro 12832
dne 12833
spec 646 1 1384
= 341 1
= 1 7412
subst 12837 505 127 1384 7423
subst 12836 505 275 7424 12838
mp 276 12835 12839
intro 12840
mp 648 1384 12841
intro 12842
gen 12843
mp 508 12834 12844
intro 12845
dne 12846
mp 279 12828 12847
intro 12848
intro 12849
gen 12850
gen 12851
gen 12852
gen 12853
mp 517 12824 12854
intro 12855
= 491 168
imp 12857 89
all 12858
imp 12859 89
imp 12860 89
imp 489 12861
imp 12862 89
imp 12863 89
all 12864
imp 12865 89
imp 501 12866
all 12867
= 7 168
imp 12869 89
all 12870
imp 12871 89
+ 11972 5
= 12873 0
imp 12874 89
all 12875
imp 12876 89
imp 12877 89
imp 12872 12878
imp 12879 89
imp 12880 89
all 12881
imp 12882 89
ind 501
+ 58 0
= 12885 0
imp 12886 89
all 12887
imp 12888 89
imp 12889 89
imp 434 12890
imp 12891 89
spec 12881 0 1384
mp 434 1384 11171
* 193 0
+ 12895 0
= 12896 0
spec 12887 0 1384
* 6 0
+ 12899 0
= 12900 1
mul0 193
law 12902
add0 12895
law 12904
subst 12901 12895 0 12903 12905
mp 12897 12898 12906
intro 12907
mp 12889 12894 12908
intro 12909
mp 12892 12893 12910
intro 12911
mp 12883 12884 12912
+ 747 5
= 12914 307
imp 12915 89
all 12916
imp 12917 89
imp 12918 89
imp 10267 12919
imp 12920 89
imp 12921 89
all 12922
imp 12923 89
mp 495 1384 1384
intro 12925
intro 12926
mp 497 1384 12927
intro 12928
dne 12929
+ 7461 5
= 12931 309
imp 12932 89
all 12933
imp 12934 89
imp 12935 89
imp 10354 12936
imp 12937 89
imp 12938 89
all 12939
imp 12940 89
= 6 307
imp 12942 89
= 5245 309
imp 12944 89
all 12945
imp 12946 89
+ 747 168
= 12948 307
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
imp 12947 12953
imp 12954 89
spec 12939 6 1384
imp 11204 89
= 5250 5
imp 12958 89
all 12959
imp 12960 89
imp 12957 12961
imp 1381 12962
spec 210 6 1384
spec 12963 307 12964
mp 6584 12965 1384
mp 12943 12966 1384
mp 12947 1384 12967
+ 490 6
= 12969 168
spec 12950 1 1384
+ 310 168
= 12972 1
s 491
s 7445
= 12975 193
refl 12974
law 12977
subst 12976 491 17 1384 12978
addS 490 5
law 12980
subst 12973 12974 168 12979 12981
mp 12970 12971 12982
intro 12983
mp 12952 12968 12984
intro 12985
mp 12955 12956 12986
intro 12987
mp 12941 1384 12988
intro 12989
+ 747 0
= 12991 307
imp 12992 89
all 12993
imp 12994 89
imp 12995 89
imp 8178 12996
imp 12997 89
spec 12939 0 1384
spec 434 112 1384
mp 8178 1384 13000
* 307 193
+ 13002 0
= 13003 168
spec 12993 193 1384
+ 7884 0
= 13006 1
+ 490 307
= 7729 1
+ 64 1
+ 64 168
= 13010 13011
= 1 309
subst 2185 6 307 1384 2187
refl 307
law 13015
subst 13013 307 6 13014 13016
+ 58 6
refl 13018
law 13019
subst 13012 6 307 13017 13020
subst 13009 12969 168 12982 13021
mulS 307 1
law 13023
add0 13002
law 13025
subst 13007 13002 13008 13024 13026
subst 13007 13008 168 13022 13027
mp 13004 13005 13028
intro 13029
mp 12995 13001 13030
intro 13031
mp 12998 12999 13032
intro 13033
mp 12941 1384 13034
intro 13035
mp 12943 12990 13036
intro 13037
dne 13038
mp 12941 1384 13039
intro 13040
gen 13041
mp 494 12930 13042
intro 13043
dne 13044
intro 13045
mp 497 1384 7619
intro 13047
dne 13048
mp 489 13046 13049
mp 12924 1384 13050
intro 13051
gen 13052
mp 500 1384 13053
intro 13054
dne 13055
intro 13056
gen 13057
mp 12868 12913 13058
gen 13059
mp 503 12856 13060
intro 13061
= 8 307
imp 13063 89
all 13064
imp 13065 89
imp 13066 471
imp 380 13067
all 13068
imp 13069 475
imp 13070 89
imp 13071 89
imp 380 13072
imp 13073 89
imp 13074 89
all 13075
imp 13076 89
imp 483 13077
all 13078
= 8 0
imp 13080 89
all 13081
imp 13082 89
imp 13083 471
imp 380 13084
all 13085
imp 13086 200
imp 13087 89
imp 13088 89
imp 380 13089
imp 13090 89
imp 13091 89
all 13092
imp 13093 89
ind 483
= 59 168
imp 13096 89
all 13097
imp 13098 89
imp 13083 13099
imp 380 13100
all 13101
imp 102 89
imp 13102 13103
imp 13104 89
imp 13105 89
imp 434 13106
imp 13107 89
spec 13092 193 1384
= 376 0
imp 13110 89
all 13111
imp 13112 89
spec 181 0 1384
spec 2170 1 2171
spec 2169 0 13115
mp 380 13116 1384
mp 13083 13117 1384
mp 13113 13114 13118
intro 13119
dne 13120
intro 13121
intro 13122
gen 13123
mp 13102 1384 13124
mp 102 13125 7235
intro 13126
mp 13105 12894 13127
intro 13128
mp 13108 13109 13129
intro 13130
mp 13094 13095 13131
= 8 309
imp 13133 89
all 13134
imp 13135 89
imp 13136 471
imp 380 13137
all 13138
imp 811 89
imp 13139 13140
imp 13141 89
imp 13142 89
imp 380 13143
imp 13144 89
imp 13145 89
all 13146
imp 13147 89
* 5 168
= 376 13149
imp 13150 89
all 13151
imp 13152 89
* 17 307
= 59 13154
imp 13155 89
all 13156
imp 13157 89
imp 13066 13158
imp 380 13159
all 13160
= 113 13149
imp 13162 89
all 13163
imp 13164 89
imp 13165 89
imp 13161 13166
imp 13167 89
imp 13168 89
imp 13153 13169
imp 13170 89
spec 13146 12435 1384
= 376 168
imp 13173 89
all 13174
imp 13175 89
spec 445 6 2700
mp 380 13177 1384
spec 434 5 1384
mp 13176 13178 13179
mp 13153 1384 13180
imp 2185 89
= 70 112
imp 13183 89
all 13184
imp 13185 89
= 70 148
imp 13187 89
all 13188
imp 13189 89
imp 13186 13190
spec 459 1 1384
spec 458 5 13192
spec 13191 168 13193
imp 550 598
imp 380 13195
spec 13196 1 1384
mp 380 13197 1384
spec 461 17 10474
spec 209 168 10472
mp 13066 13200 1384
mp 13182 13201 1384
mp 489 13199 13202
mp 467 13198 13203
mp 471 13194 13204
mp 13158 1384 13205
intro 13206
= 64 13149
spec 13156 5 1384
= 4887 13154
subst 2558 1 168 1384 2560
* 1 307
= 490 13212
spec 66 168 1384
spec 13213 5 13214
subst 13210 168 1 13211 13215
mp 13208 13209 13216
intro 13217
mp 13158 1384 13218
intro 13219
mp 13182 13207 13220
intro 13221
dne 13222
intro 13223
intro 13224
gen 13225
mp 13161 1384 13226
= 8 13149
imp 13228 89
all 13229
imp 13230 89
spec 6385 1 6386
spec 8119 12435 13232
mp 121 13233 1384
spec 386 1 1384
spec 385 6 13235
mp 13176 13236 13179
mp 13231 13234 13237
mp 13165 13227 13238
intro 13239
mp 13168 13181 13240
intro 13241
mp 13171 13172 13242
intro 13243
intro 13244
mp 121 1384 1384
intro 13246
intro 13247
mp 476 1384 13248
intro 13249
dne 13250
mp 121 13245 13251
intro 13252
mp 474 1384 1384
intro 13254
intro 13255
mp 476 1384 13256
intro 13257
dne 13258
mp 474 13253 13259
intro 13260
mp 477 1384 1384
intro 13262
intro 13263
mp 479 1384 13264
intro 13265
dne 13266
mp 477 13261 13267
intro 13268
mp 479 1384 6541
intro 13270
dne 13271
mp 380 13269 13272
intro 13273
mp 480 13274 1384
mp 13148 1384 13275
intro 13276
gen 13277
mp 482 1384 13278
intro 13279
dne 13280
intro 13281
gen 13282
mp 13079 13132 13283
gen 13284
mp 485 13062 13285
intro 13286
+ 3605 1
= 13288 11205
imp 13289 89
all 13290
imp 13291 89
= 3660 18
imp 13293 89
all 13294
imp 13295 89
imp 13296 1909
all 13297
spec 166 5 1384
spec 13298 1 13299
spec 164 51 13300
= 169 11205
imp 13302 89
all 13303
imp 13304 89
= 13288 168
imp 13306 89
all 13307
imp 13308 89
+ 3610 1
= 13310 307
imp 13311 89
all 13312
imp 13313 89
= 13310 5
imp 13315 89
all 13316
imp 13317 89
imp 1381 13318
imp 13314 13319
+ 3647 1
= 13321 17
imp 13322 89
all 13323
imp 13324 89
= 13321 5
imp 13326 89
all 13327
imp 13328 89
imp 108 13329
imp 13325 13330
all 13331
spec 125 11205 1384
spec 13332 6 13333
spec 13320 11234 13334
= 11205 6
imp 11208 13318
spec 110 11205 1384
spec 13337 6 13338
subst 2185 6 8817 11223 2187
subst 11208 8817 6 13340 11206
mp 13336 13339 13341
mp 13309 13335 13342
= 7 11205
imp 13344 89
all 13345
imp 13346 89
= 308 168
imp 13348 89
all 13349
imp 13350 89
imp 186 1381
imp 13351 13352
spec 2285 193 2286
spec 13353 11234 13354
mp 173 13355 1384
= 193 11234
imp 11233 186
spec 110 193 1384
spec 13358 11234 13359
subst 11237 11234 376 11236 11251
subst 11233 376 11234 13361 11253
mp 13357 13360 13362
mp 13347 13356 13363
mp 13305 13343 13364
mp 13292 13301 13365
intro 13366
gen 13367
gen 13368
mp 463 13287 13369
intro 13370
= 2736 535
imp 13372 89
all 13373
imp 13374 89
* 112 64
= 13376 69
spec 13373 64 1384
* 127 9296
= 13379 1
* 448 5
* 2838 17
= 13382 4887
refl 13381
law 13384
subst 13383 448 17 1384 13385
= 1 13382
spec 3521 5 3528
subst 13387 13381 13376 13388 13385
subst 13380 13381 69 13386 13389
mp 13377 13378 13390
intro 13391
mp 13375 1384 13392
intro 13393
gen 13394
mp 451 1384 13395
intro 13396
dne 13397
intro 13398
gen 13399
gen 13400
gen 13401
mp 460 13371 13402
intro 13403
+ 10766 1
= 13405 69
imp 13406 89
all 13407
imp 13408 89
= 376 10766
imp 13410 89
all 13411
imp 13412 89
= 13405 5
imp 13414 89
all 13415
imp 13416 89
imp 13417 380
imp 13413 13418
spec 2170 10766 2171
spec 13419 59 13420
= 51 10766
= 51 1
imp 13423 380
spec 110 51 1384
spec 13424 10766 13425
= 1 10766
refl 10766
law 13428
subst 13427 10766 51 10781 13429
mp 13422 13426 13430
mp 13413 13421 13431
= 13405 148
imp 13433 89
all 13434
imp 13435 89
imp 380 13436
imp 675 13437
= 8189 2838
imp 13439 89
all 13440
imp 13441 89
imp 108 13442
imp 546 13443
all 13444
spec 8204 5 8205
spec 13445 51 13446
spec 13438 1 13447
mp 439 13448 1384
mp 380 13449 1384
mp 13409 13432 13450
intro 13451
intro 13452
gen 13453
gen 13454
mp 447 13404 13455
intro 13456
imp 97 434
spec 175 0 1384
spec 13458 1 13459
mp 97 13460 10249
gen 13461
mp 435 13457 13462
intro 13463
= 51 255
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
imp 253 13469
imp 13470 89
= 51 275
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
imp 273 13476
imp 13477 89
s 3504
+ 13479 1
= 13480 289
imp 13481 89
all 13482
imp 13483 89
+ 294 3504
= 51 13485
imp 13486 89
all 13487
imp 13488 89
imp 13489 89
imp 13484 13490
imp 13491 89
imp 13478 13492
imp 399 13493
all 13494
all 13495
imp 13471 89
imp 13496 13497
imp 13498 89
imp 13499 89
imp 13471 13500
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
spec 427 51 1384
s 10766
= 228 13507
imp 13508 89
all 13509
imp 13510 89
* 1 13507
+ 13512 51
= 51 13513
imp 13514 89
all 13515
imp 13516 89
imp 13517 89
imp 13511 13518
imp 13519 89
* 168 51
s 13521
= 7 13522
imp 13523 89
all 13524
imp 13525 89
* 1 13522
+ 13527 5
= 51 13528
imp 13529 89
all 13530
imp 13531 89
imp 13532 89
imp 13526 13533
imp 13534 89
s 9272
+ 13536 1
* 287 51
s 13538
= 13537 13539
imp 13540 89
all 13541
imp 13542 89
* 1 13539
+ 13544 9272
= 51 13545
imp 13546 89
all 13547
imp 13548 89
imp 13549 89
imp 13543 13550
imp 13551 89
imp 13535 13552
imp 399 13553
all 13554
all 13555
imp 13520 89
imp 13556 13557
imp 13558 89
imp 13559 89
imp 13520 13560
imp 13561 89
spec 13503 51 1384
+ 227 0
= 13564 13507
spec 13509 0 1384
= 13564 1
+ 51 51
= 1 13507
= 13507 1
= 1 13568
= 13568 1
+ 51 0
s 13573
= 13574 193
add0 51
law 13576
refl 13574
law 13578
subst 13575 13573 51 13577 13579
addS 51 0
law 13581
subst 13572 13574 227 13580 13582
refl 13568
law 13584
subst 13571 13568 227 13583 13585
= 13507 193
refl 13507
law 13588
subst 13587 10766 51 10781 13589
subst 13570 227 13568 13586 13590
subst 13569 13507 13568 13591 13589
+ 13568 0
add0 13568
law 13594
= 13564 11239
refl 13564
law 13597
subst 13596 227 13568 13586 13598
subst 13567 13593 13568 13595 13599
subst 13567 13568 13507 13592 13600
mp 13565 13566 13601
intro 13602
mp 13511 1384 13603
* 0 13507
+ 13605 51
= 51 13606
spec 13515 0 1384
= 1 13606
= 13606 1
+ 0 51
spec 3 51 1384
= 13606 11234
= 13605 1
* 0 13568
spec 49 13568 1384
= 13605 48
refl 13605
law 13618
subst 13617 13507 13568 13591 13619
subst 13614 13615 0 13616 13620
refl 13606
law 13622
subst 13613 13605 0 13621 13623
subst 13610 13611 51 13612 13624
subst 13609 13606 51 13625 13623
mp 13607 13608 13626
intro 13627
mp 13517 13604 13628
intro 13629
mp 13520 1384 13630
mp 13556 1384 6634
mp 13520 13632 13630
intro 13633
mp 13559 13631 13634
intro 13635
mp 13562 13563 13636
intro 13637
mp 13505 13506 13638
intro 13639
gen 13640
mp 430 13464 13641
intro 13642
+ 148 1
= 13644 17
imp 13645 89
all 13646
imp 13647 89
= 113 148
imp 13649 89
all 13650
imp 13651 89
= 128 146
imp 13653 89
all 13654
imp 13655 89
= 147 5
imp 13657 89
all 13658
imp 13659 89
imp 13660 811
imp 13656 13661
spec 6385 70 6386
spec 13662 5 13663
= 128 2838
imp 13665 89
all 13666
imp 13667 89
imp 380 13668
spec 386 17 1384
spec 13669 1 13670
imp 2545 380
imp 97 13672
spec 210 0 1384
spec 13673 1 13674
mp 97 13675 10249
refl 0
law 13677
subst 191 0 1 1384 13678
mp 191 1384 13679
intro 13680
mp 2545 13676 13681
mp 380 13671 13682
mp 13652 13664 13683
= 148 1
imp 13685 13660
spec 110 70 1384
spec 13686 5 13687
mp 388 13688 1384
mp 13648 13684 13689
intro 13690
= 5 0
* 17 0
mul0 17
law 13694
= 148 448
refl 70
law 13697
subst 13696 1 0 1384 13698
subst 13685 13693 0 13695 13699
= 1 148
subst 13701 70 5 1384 13698
subst 3965 70 0 13700 13702
mp 13692 1384 13703
intro 13704
mp 192 13691 13705
mp 117 1384 13706
intro 13707
gen 13708
mp 390 1384 13709
intro 13710
dne 13711
intro 13712
intro 13713
gen 13714
gen 13715
mp 395 13643 13716
intro 13717
+ 8656 1
= 13719 69
imp 13720 89
all 13721
imp 13722 89
= 25 8656
imp 13724 89
all 13725
imp 13726 89
= 113 9477
imp 13728 89
all 13729
imp 13730 89
+ 9477 1
= 13732 5
imp 13733 89
all 13734
imp 13735 89
imp 13736 121
imp 13731 13737
spec 8120 8653 8121
spec 13738 59 13739
= 5 8653
imp 3965 121
spec 110 5 1384
spec 13742 8653 13743
= 1 8656
refl 8653
law 13746
subst 13745 8653 5 3307 13747
mp 13741 13744 13748
mp 13727 13740 13749
= 13732 148
imp 13751 89
all 13752
imp 13753 89
imp 380 13754
imp 10289 13755
= 147 2838
imp 13757 89
all 13758
imp 13759 89
imp 108 13760
imp 8170 13761
all 13762
* 341 17
+ 13764 1
= 13765 148
imp 13766 89
all 13767
imp 13768 89
imp 108 13769
imp 1921 13770
all 13771
all 13772
spec 157 5 1384
spec 13773 5 13774
spec 13763 51 13775
spec 13756 1 13776
mp 6576 13777 6578
mp 380 13778 1384
mp 13723 13750 13779
intro 13780
gen 13781
gen 13782
mp 387 13718 13783
intro 13784
mp 363 1384 1384
intro 13786
intro 13787
mp 365 2365 13788
intro 13789
dne 13790
mp 232 13791 1384
mp 236 13792 1384
intro 13793
intro 13794
intro 13795
gen 13796
gen 13797
gen 13798
mp 375 13785 13799
intro 13800
mp 186 1384 7965
intro 13802
dne 13803
intro 13804
gen 13805
gen 13806
mp 226 13801 13807
intro 13808
imp 2558 89
spec 209 5 10472
imp 475 467
spec 206 5 1384
spec 13812 1 13813
mp 200 13814 1384
mp 204 13811 13815
spec 13742 1 13743
subst 2558 1 5 1384 2560
mp 104 13817 13818
mp 108 1384 13819
intro 13820
mp 13810 13816 13821
intro 13822
gen 13823
gen 13824
mp 222 13809 13825
intro 13826
spec 2285 1 2286
spec 1399 5 13828
spec 5534 1 5535
mp 108 13830 1384
mp 187 13831 1384
mp 186 13829 13832
mp 204 13833 1384
mp 2275 2276 13834
intro 13835
dne 13836
intro 13837
intro 13838
gen 13839
gen 13840
mp 215 13827 13841
intro 13842
mp 192 12750 1384
= 739 112
imp 13845 89
all 13846
imp 13847 89
spec 13846 1 1384
+ 309 5
= 13850 1
= 1 133
refl 135
law 13853
subst 13852 135 17 1384 13854
subst 2290 17 135 13855 2302
= 13850 128
+ 51 3606
+ 112 193
+ 127 6
= 1 13860
= 13860 1
+ 127 8817
= 13863 1
+ 51 3659
= 13865 376
spec 9047 1 9048
refl 3638
law 13868
subst 13866 113 3606 13867 13869
+ 127 376
+ 51 128
= 13871 13872
spec 9059 51 9060
spec 13873 1 13874
subst 13864 3638 13858 13870 13875
= 13860 128
refl 13859
law 13878
subst 13877 193 376 11253 13879
subst 13862 3637 13858 13876 13880
subst 13861 13859 13858 13881 13879
+ 3579 1
+ 3635 5
= 13884 1
+ 3635 1
= 13886 13872
spec 10641 112 10642
spec 13887 1 13888
subst 13885 3638 13858 13870 13889
= 13850 13
refl 308
law 13892
subst 13891 307 3579 9651 13893
subst 13851 13883 13858 13890 13894
subst 13851 13858 13859 13882 13895
subst 13857 193 5 11989 13896
subst 13851 135 17 13856 13897
mp 1394 13849 13898
intro 13899
mp 13848 1384 13900
intro 13901
gen 13902
mp 196 13844 13903
intro 13904
dne 13905
mp 1397 1384 13906
intro 13907
= 112 113
subst 13909 0 1 2561 3346
subst 4763 25 5 1384 13910
mp 37 1384 13911
intro 13912
dne 13913
mp 1397 1384 13914
intro 13915
mp 192 13908 13916
intro 13917
dne 13918
mp 1397 1384 13919
intro 13920
gen 13921
mp 107 1384 13922
intro 13923
dne 13924
intro 13925
intro 13926
gen 13927
gen 13928
mp 211 13843 13929
intro 13930
= 8 168
imp 13932 89
all 13933
imp 13934 89
imp 223 13935
all 13936
imp 206 13937
all 13938
imp 97 89
imp 13940 13083
all 13941
ind 206
mp 97 1384 10249
intro 13944
dne 13945
intro 13946
gen 13947
mp 13942 13943 13948
= 25 307
imp 13950 89
all 13951
imp 13952 89
spec 175 1 1384
spec 174 17 13954
imp 13140 550
spec 13956 1 1384
mp 121 1878 1384
subst 1854 193 5 11989 13958
mp 1397 1384 13959
intro 13960
mp 475 13957 13961
mp 467 13955 13962
subst 13136 193 5 11989 13963
mp 13953 1384 13964
intro 13965
gen 13966
mp 196 13844 13967
intro 13968
dne 13969
mp 13935 1384 13970
intro 13971
spec 97 6 1384
subst 13066 0 1 2561 13973
mp 13935 1384 13974
intro 13975
mp 192 13972 13976
intro 13977
dne 13978
intro 13979
gen 13980
intro 13981
gen 13982
mp 13939 13949 13983
mp 207 13931 13984
intro 13985
= 193 0
imp 13987 89
= 6 193
imp 13989 89
all 13990
imp 13991 89
imp 13988 13992
imp 198 13993
all 13994
= 0 0
imp 13996 89
= 0 193
imp 13998 89
all 13999
imp 14000 89
imp 13997 14001
ind 198
mp 13996 1384 13678
intro 14004
dne 14005
intro 14006
mp 14002 14003 14007
= 193 193
spec 13990 1 1384
refl 193
law 14011
mp 14009 14010 14012
intro 14013
intro 14014
intro 14015
gen 14016
mp 13995 14008 14017
mp 199 13986 14018
intro 14019
mp 186 13829 1384
spec 110 1 1384
spec 109 5 14022
subst 2690 5 1 1384 2698
mp 2558 14023 14024
mp 204 14021 14025
mp 2275 2276 14026
intro 14027
intro 14028
gen 14029
gen 14030
mp 190 14020 14031
intro 14032
nz 1
law 14034
+ 5 193
= 14036 11209
+ 1 6
= 14038 11239
= 6 0
imp 14039 14040
+ 1 168
= 14042 13
= 168 5
imp 14043 14044
all 14045
spec 46 193 1384
spec 14046 0 14047
spec 14041 5 14048
+ 17 6
= 14050 1
= 1 3339
refl 11209
law 14053
subst 14052 11209 5 11213 14054
subst 11189 5 11209 14055 1384
+ 17 8817
= 14057 1
+ 17 376
= 14059 11198
spec 8901 51 8902
spec 14060 1 14061
subst 14058 10107 11186 11196 14062
= 14050 25
refl 14036
law 14065
subst 14064 193 376 11253 14066
subst 14051 10106 11186 14063 14067
subst 14051 11186 7 11228 14068
subst 14051 7 11209 14056 14069
mp 14037 14049 14070
mp 13987 14035 14071
mp 89 1384 14072
intro 14073
gen 14074
mp 179 1384 14075
intro 14076
dne 14077
intro 14078
gen 14079
mp 182 14033 14080
intro 14081
spec 13349 1 1384
+ 307 5
= 14084 193
= 1 135
refl 25
law 14087
subst 14086 25 5 1384 14088
subst 2690 5 25 14089 2698
= 14084 1
+ 51 42
s 25
s 135
= 1 14094
= 14094 1
+ 42 51
+ 5 112
+ 14098 51
= 14099 1
+ 1 3577
spec 10108 17 10110
+ 1 3605
+ 5 3610
= 14104 8
refl 14103
law 14106
subst 14105 3605 3577 3609 14107
+ 14098 1
= 14109 8899
spec 22 17 8602
spec 14110 51 14111
subst 14100 14103 14101 14108 14112
subst 14100 14101 14092 14102 14113
s 42
= 1 14099
+ 42 0
s 14117
+ 14098 0
s 14119
= 14120 193
add0 42
law 14122
refl 14118
law 14124
subst 14121 14117 42 14123 14125
addS 42 0
law 14127
subst 14100 14118 14115 14126 14128
refl 14097
law 14130
subst 14116 14097 14115 14129 14131
= 14094 193
spec 3607 1 3608
refl 14093
law 14135
subst 14133 25 42 14134 14136
subst 14096 14115 14097 14132 14137
subst 14096 14097 14092 14114 14138
subst 14095 14093 14092 14139 14136
+ 3579 5
= 14141 1
+ 51 135
= 14143 376
refl 11198
law 14145
subst 14144 25 42 14134 14146
= 13883 3638
spec 10641 17 10642
spec 14148 1 14149
subst 14142 11198 14092 14147 14150
= 14084 13
refl 169
law 14153
subst 14152 168 3577 3625 14154
subst 14091 11197 14092 14151 14155
subst 14091 14092 14093 14140 14156
subst 14085 25 5 14090 14157
mp 170 14083 14158
intro 14159
mp 13351 1384 14160
intro 14161
gen 14162
mp 107 1384 14163
intro 14164
dne 14165
intro 14166
gen 14167
gen 14168
mp 176 14082 14169
intro 14170
spec 130 1 1384
+ 113 5
= 14173 18
= 3660 113
= 3659 112
imp 14175 14176
= 6084 8
= 6083 5
imp 14178 14179
all 14180
spec 40 113 1384
spec 14181 17 14182
spec 14177 5 14183
+ 3659 17
= 14185 1
+ 1 14098
+ 133 5
= 1 14188
= 14188 1
+ 3572 5
= 14191 1
+ 5 3606
spec 32 112 8917
+ 17 3659
= 14195 25
refl 8899
law 14197
subst 14196 113 3606 13867 14198
+ 3572 1
+ 17 128
= 14200 14201
spec 8559 112 8560
spec 14202 1 14203
subst 14192 8899 14193 14199 14204
subst 14192 14193 14187 14194 14205
= 14188 13
spec 9047 5 9048
refl 159
law 14209
subst 14207 135 14098 14208 14210
subst 14190 14109 14187 14206 14211
subst 14189 159 14187 14212 14210
+ 3606 5
+ 5 127
+ 14215 17
= 14216 1
+ 1 135
+ 5 133
= 14219 8
refl 14218
law 14221
subst 14220 135 14098 14208 14222
+ 14215 1
= 14224 3641
spec 22 112 8602
spec 14225 5 14226
subst 14217 14218 14187 14223 14227
= 14185 42
refl 14173
law 14230
subst 14229 113 3606 13867 14231
subst 14186 14214 14187 14228 14232
subst 14186 14187 159 14213 14233
subst 14186 159 18 1384 14234
mp 14174 14184 14235
mp 114 14172 14236
intro 14237
mp 132 1384 14238
intro 14239
gen 14240
mp 162 1384 14241
intro 14242
dne 14243
intro 14244
gen 14245
gen 14246
gen 14247
mp 167 14171 14248
intro 14249
+ 1163 1
= 14251 146
imp 14252 89
all 14253
imp 14254 89
+ 3422 1
= 14256 1163
imp 14257 89
all 14258
imp 14259 89
+ 9272 2736
+ 1163 14261
= 14262 146
spec 14258 14261 1384
+ 5056 64
+ 3422 14265
= 14266 1113
= 1 8446
refl 657
law 14269
subst 14268 657 127 1384 14270
subst 7414 127 657 14271 7416
* 8446 5
+ 5056 14273
+ 3422 14274
* 8446 1
= 14275 14276
= 1 3659
refl 113
law 14279
subst 14278 113 17 1384 14280
subst 2290 17 113 14281 2302
= 14275 1
+ 9272 952
+ 2676 14284
+ 64 14285
* 657 113
* 8446 3659
= 1 14288
= 14288 1
+ 5 341
* 14291 3606
+ 17 263
* 14293 14215
= 14294 1
+ 64 9272
+ 2676 952
+ 14296 14297
+ 9296 5056
+ 992 4964
+ 14299 14300
= 14301 1
+ 9272 14297
+ 64 14303
+ 5056 14300
+ 9296 14305
= 14306 9314
+ 5056 8529
+ 992 10626
= 14308 14309
spec 11660 2676 11661
spec 14310 952 14311
refl 14304
law 14313
subst 14307 14303 14285 14312 14314
+ 14299 1
+ 9296 10626
= 14316 14317
spec 9424 9272 9425
spec 14318 14297 14319
subst 14302 14304 14286 14315 14320
* 5 3606
* 341 3606
+ 14322 14323
* 17 14215
* 263 14215
+ 14325 14326
= 14327 1
+ 14296 14323
+ 14299 14326
= 14330 14316
= 14326 1
+ 2741 1163
+ 9124 3422
= 14334 1
+ 2676 1163
+ 992 3422
= 14337 8529
spec 9131 112 9132
refl 14336
law 14340
subst 14338 1163 952 14339 14341
+ 1 3422
= 14334 14343
refl 14333
law 14345
subst 14344 2741 2676 9133 14346
subst 14335 14336 14297 14342 14347
* 263 8
+ 9124 9130
= 14349 14350
* 700 8
* 700 5
+ 14353 11804
= 14352 14354
all 14355
spec 74 341 1384
spec 14356 1 14357
spec 14351 112 14358
subst 14332 14333 14297 14348 14359
refl 14329
law 14361
subst 14331 14323 14297 14360 14362
+ 1 14326
= 14327 14364
= 14325 1
+ 59 9272
+ 69 5056
= 14368 11497
refl 14367
law 14370
subst 14369 59 64 10686 14371
spec 8670 1 8671
spec 72 112 14373
subst 14366 14367 14296 14372 14374
refl 14324
law 14376
subst 14365 14322 14296 14375 14377
subst 14328 14329 14298 14363 14378
* 14293 1
+ 70 9130
= 14380 14381
* 135 1
+ 448 59
= 14383 14384
all 14385
spec 80 5 1384
spec 14386 341 14387
spec 14382 3606 14388
subst 14295 14324 14298 14379 14389
subst 14295 14298 14286 14321 14390
* 14291 113
* 14293 3659
= 14393 14380
refl 14392
law 14395
subst 14394 113 3606 13867 14396
* 1 3659
= 14288 14398
spec 8762 5 8763
refl 14287
law 14401
subst 14399 657 14291 14400 14402
subst 14290 14392 14292 14397 14403
subst 14290 14292 14286 14391 14404
subst 14289 14287 14286 14405 14402
+ 2676 9272
+ 64 14407
+ 952 14408
+ 992 5056
+ 9296 14410
+ 4964 14411
= 14412 1
+ 952 14407
+ 64 14414
+ 4964 14410
+ 9296 14416
= 14417 9314
= 14416 1
+ 952 9272
+ 2676 14420
+ 4964 5056
+ 992 14422
= 14423 8529
+ 4964 1
+ 1 4964
= 14425 14426
spec 15 952 1384
spec 14427 9272 14428
refl 14421
law 14430
subst 14424 14420 14284 14429 14431
+ 4964 8529
+ 992 14425
= 14433 14434
+ 4991 8
+ 4991 1
+ 5 14437
= 14436 14438
all 14439
spec 34 952 1384
spec 14440 2676 14441
spec 14435 9272 14442
subst 14419 14421 14285 14432 14443
refl 14415
law 14445
subst 14418 14414 14285 14444 14446
+ 4964 9314
+ 9296 14425
= 14448 14449
spec 14440 64 14441
spec 14450 14407 14451
subst 14413 14415 14286 14447 14452
* 657 1
+ 9272 14454
+ 952 14455
+ 4964 14274
= 14457 14425
= 14274 1
+ 64 2676
+ 9272 14460
+ 9296 992
+ 5056 14462
= 14463 1
+ 9272 2676
+ 64 14465
+ 5056 992
+ 9296 14467
= 14468 9314
spec 11498 2676 11499
refl 14466
law 14471
subst 14469 14465 14407 14470 14472
+ 5056 9314
= 14474 14317
spec 11660 64 11661
spec 14475 2676 14476
subst 14464 14466 14408 14473 14477
= 14274 10626
= 14273 1
* 14291 1
* 14293 5
= 14482 1
+ 59 2741
+ 69 9124
= 14485 1
+ 64 2741
+ 9296 9124
= 14488 9314
refl 14487
law 14490
subst 14489 2741 2676 9133 14491
= 14485 9137
refl 14484
law 14494
subst 14493 59 64 10686 14495
subst 14486 14487 14460 14492 14496
spec 14382 1 14388
subst 14483 14484 14460 14497 14498
= 14273 64
refl 14454
law 14501
subst 14500 657 14291 14400 14502
subst 14480 14481 14460 14499 14503
refl 14455
law 14505
subst 14479 14454 14460 14504 14506
subst 14459 14461 14408 14478 14507
refl 14456
law 14509
subst 14458 14455 14408 14508 14510
+ 1 14274
= 14275 14512
+ 1163 14455
refl 14514
law 14515
subst 14513 1163 952 14339 14516
subst 14283 14456 14409 14511 14517
subst 14283 14409 14286 14453 14518
subst 14283 14286 14287 14406 14519
subst 14277 113 17 14282 14520
subst 14267 657 127 14272 14521
mp 14263 14264 14522
intro 14523
mp 14260 1384 14524
intro 14525
gen 14526
mp 116 1384 14527
intro 14528
dne 14529
mp 14255 1384 14530
intro 14531
gen 14532
mp 131 1384 14533
intro 14534
dne 14535
intro 14536
intro 14537
gen 14538
gen 14539
gen 14540
gen 14541
mp 158 14250 14542
intro 14543
+ 3569 1
= 14545 133
imp 14546 89
all 14547
imp 14548 89
+ 1166 1
= 14550 3569
imp 14551 89
all 14552
imp 14553 89
+ 3569 8
= 14555 133
spec 14552 8 1384
+ 1166 18
= 14558 3606
+ 8446 1
= 14558 14560
= 14558 1
+ 5 3632
+ 1 14563
+ 657 113
+ 8446 3659
= 1 14566
= 14566 1
+ 14291 3606
+ 14293 14215
= 14570 1
+ 1 3632
+ 5 14572
spec 32 3632 8917
+ 341 3606
+ 5 14575
+ 263 14215
+ 17 14577
= 14578 25
= 14577 1
+ 1 3569
+ 5 1166
= 14582 8
spec 8762 112 8763
refl 14581
law 14585
subst 14583 3569 3632 14584 14586
+ 700 8
+ 5 1451
= 14588 14589
all 14590
spec 34 341 1384
spec 14591 1 14592
spec 3597 112 14593
subst 14580 14581 14572 14587 14594
refl 14576
law 14596
subst 14579 14575 14572 14595 14597
+ 14293 1
+ 17 1341
= 14599 14600
spec 8559 341 8560
spec 14601 3606 14602
subst 14571 14576 14573 14598 14603
subst 14571 14573 14564 14574 14604
+ 14291 113
+ 14293 3659
= 14607 14599
refl 14606
law 14609
subst 14608 113 3606 13867 14610
+ 1 3659
= 14566 14612
refl 14565
law 14614
subst 14613 657 14291 14400 14615
subst 14568 14606 14569 14611 14616
subst 14568 14569 14564 14605 14617
subst 14567 14565 14564 14618 14615
+ 3632 13
+ 127 263
+ 14621 8611
= 14622 1
+ 1 14291
+ 112 14624
+ 5 14293
+ 127 14626
= 14627 1
+ 112 14291
+ 1 14629
+ 127 14293
+ 5 14631
= 14632 8
+ 127 25
= 14634 14201
spec 9059 5 9060
spec 14635 341 14636
refl 14630
law 14638
subst 14633 14629 14563 14637 14639
spec 3642 14291 9067
subst 14628 14630 14564 14640 14641
+ 341 13
+ 112 14643
+ 263 8611
+ 127 14645
= 14646 128
= 14645 1
+ 1 657
+ 5 8446
= 14650 8
refl 14649
law 14652
subst 14651 657 14291 14400 14653
spec 3597 5 14593
subst 14648 14649 14624 14654 14655
refl 14644
law 14657
subst 14647 14643 14624 14656 14658
+ 14621 1
+ 127 1341
= 14660 14661
+ 657 1
= 14663 9056
all 14664
spec 23 112 1384
spec 14665 341 14666
spec 14662 13 14667
subst 14623 14644 14625 14659 14668
subst 14623 14625 14564 14642 14669
+ 3632 8
+ 14621 18
= 14672 14660
refl 14671
law 14674
subst 14673 8 13 8859 14675
+ 1 18
= 14558 14677
refl 14555
law 14679
subst 14678 3569 3632 14584 14680
subst 14562 14671 14620 14676 14681
subst 14562 14620 14564 14670 14682
subst 14562 14564 14565 14619 14683
subst 14561 113 17 14282 14684
subst 14559 657 127 14272 14685
mp 14556 14557 14686
intro 14687
mp 14554 1384 14688
intro 14689
gen 14690
mp 116 1384 14691
intro 14692
dne 14693
mp 14549 1384 14694
intro 14695
gen 14696
mp 131 1384 14697
intro 14698
dne 14699
intro 14700
intro 14701
gen 14702
gen 14703
gen 14704
gen 14705
mp 145 14544 14706
intro 14707
= 3640 17
spec 1919 8 1384
+ 341 18
= 14711 1
= 14711 13
= 1 6083
subst 14714 3659 112 1384 6213
refl 112
law 14716
subst 10432 112 3659 14715 14717
+ 1 14215
+ 6083 5
= 1 14720
= 14720 1
+ 6389 5
= 14723 1
+ 5 7447
spec 32 127 8917
+ 17 657
= 14727 25
spec 3586 1 3587
refl 3641
law 14730
subst 14728 128 7447 14729 14731
+ 6389 1
+ 17 1285
= 14733 14734
spec 8559 127 8560
spec 14735 1 14736
subst 14724 3641 14725 14732 14737
subst 14724 14725 14719 14726 14738
= 14720 13
spec 3586 5 3587
refl 3660
law 14742
subst 14740 3659 14215 14741 14743
subst 14722 14224 14719 14739 14744
subst 14721 3660 14719 14745 14743
+ 127 13
+ 341 8611
= 14748 1
+ 5 6083
= 14750 8
refl 14612
law 14752
subst 14751 3659 14215 14741 14753
spec 3598 1 3599
spec 9058 5 14755
subst 14749 14612 14719 14754 14756
= 14711 1285
refl 3640
law 14759
subst 14758 8 13 8859 14760
subst 14712 14747 14719 14757 14761
subst 14712 14719 3660 14746 14762
subst 14713 3659 112 14718 14763
subst 14712 113 17 14282 14764
mp 14709 14710 14765
intro 14766
mp 1921 1384 14767
intro 14768
gen 14769
mp 116 1384 14770
intro 14771
dne 14772
mp 1909 1384 14773
intro 14774
gen 14775
mp 116 1384 14776
intro 14777
dne 14778
intro 14779
intro 14780
gen 14781
gen 14782
gen 14783
mp 126 14708 14784
intro 14785
= 11209 1
spec 106 0 1384
= 3339 1
subst 14789 5 1 1384 11213
mp 14787 14788 14790
intro 14791
intro 14792
gen 14793
gen 14794
mp 111 14786 14795
intro 14796
= 11234 193
spec 100 51 1384
= 1 6
subst 14800 193 376 11253 14012
subst 11238 376 193 14801 11236
mp 14798 14799 14802
intro 14803
gen 14804
mp 103 14797 14805
intro 14806
spec 95 1 1384
spec 3 1 1384
mp 3 14808 14809
intro 14810
gen 14811
mp 98 14807 14812
intro 14813
= 11239 1
spec 90 0 1384
mp 14815 14816 11243
intro 14817
gen 14818
mp 93 14814 14819
intro 14820
* 69 193
* 5 193
* 17 14823
= 14822 14824
imp 84 14825
all 14826
* 59 0
* 1 0
* 5 14829
= 14828 14830
ind 84
* 69 0
= 14833 1
* 5 0
= 13693 70
= 1 14835
mul0 1
law 14838
refl 14829
law 14840
subst 14837 14829 0 14839 14841
refl 14835
law 14843
subst 14836 0 14829 14842 14844
= 1 13693
mul0 5
law 14847
subst 14846 14835 0 14848 14844
subst 2544 14835 14830 14845 14849
mul0 59
law 14851
subst 14834 0 14830 14850 14852
mp 14831 14832 14853
* 535 6
= 14855 1
+ 82 69
* 535 5
+ 14858 535
= 14859 1
+ 83 69
+ 11911 535
= 14862 1
+ 59 5
* 17 14864
+ 69 17
* 112 14866
= 14867 448
* 17 6
= 1 14869
mulS 5 1
law 14871
refl 14823
law 14873
subst 14870 14823 14864 14872 14874
refl 14865
law 14876
subst 14868 14864 14823 14875 14877
= 1 14867
+ 69 1
* 112 14880
+ 11911 448
= 14881 14882
spec 9490 59 9491
spec 14883 5 14884
subst 14879 14865 14861 14885 14877
subst 14863 14865 14824 14878 14886
= 14859 10991
refl 14857
law 14889
subst 14888 82 83 1384 14890
subst 14860 14861 14824 14887 14891
mulS 69 1
law 14893
subst 14856 14857 14824 14892 14894
intro 14895
gen 14896
mp 14827 14854 14897
gen 14898
gen 14899
mp 87 14821 14900
intro 14901
+ 112 17
* 14903 5
= 14904 1
* 1 18
* 5 14903
= 14907 1
+ 4887 64
+ 9272 9296
= 14910 1
+ 70 64
+ 148 9296
= 14913 13644
spec 66 1 1384
spec 65 5 14915
refl 14912
law 14917
subst 14914 64 59 14916 14918
+ 1 9296
= 14910 14920
spec 65 17 14915
refl 14909
law 14923
subst 14921 4887 70 14922 14924
subst 14911 14912 77 14919 14925
* 5 113
+ 9272 59
= 14927 14928
spec 73 17 8706
spec 14929 5 14930
subst 14908 14909 77 14926 14931
* 14903 1
* 1 14903
= 14933 14934
spec 66 18 1384
spec 14935 1 14936
subst 14905 14906 77 14932 14937
gen 14938
gen 14939
gen 14940
mp 81 14902 14941
intro 14942
* 17 14036
* 17 193
+ 69 14945
= 14944 14946
imp 72 14947
all 14948
* 5 11239
+ 59 14835
= 14950 14951
ind 72
* 17 11209
= 14954 1
= 69 1
+ 59 0
+ 69 0
= 14958 14880
refl 14957
law 14960
subst 14959 0 14835 14849 14961
= 1 14958
add0 59
law 14964
subst 14963 14957 59 14965 14961
subst 14956 14957 14951 14962 14966
= 14954 70
refl 14950
law 14969
subst 14968 11239 1 11243 14970
subst 14955 59 14951 14967 14971
mp 14952 14953 14972
* 112 14050
= 14974 1
* 17 9
s 18
* 112 14977
= 14978 1
+ 68 17
* 112 18
+ 14981 112
= 14982 1
+ 71 17
+ 535 148
+ 14985 112
= 14986 1
+ 70 17
+ 69 14988
+ 148 112
+ 535 14990
+ 535 1
= 14991 14992
* 112 6
= 1 14994
mulS 17 1
law 14996
refl 14945
law 14998
subst 14995 14945 14988 14997 14999
refl 14989
law 15001
subst 14993 14988 14945 15000 15002
+ 14985 1
+ 535 13644
= 15004 15005
+ 3214 5
+ 15007 1
+ 3214 8
= 15008 15009
all 15010
spec 23 69 1384
spec 15011 70 15012
spec 15006 17 15013
subst 14987 14989 14946 15003 15014
= 14982 3606
refl 14980
law 15017
subst 15016 68 71 1384 15018
subst 14983 14984 14946 15015 15019
mulS 17 8
law 15021
subst 14979 14980 14946 15020 15022
= 14974 448
addS 5 1
law 15025
refl 14944
law 15027
subst 15024 14036 9 15026 15028
subst 14975 14976 14946 15023 15029
intro 15030
gen 15031
mp 14949 14973 15032
gen 15033
gen 15034
mp 75 14943 15035
intro 15036
= 14823 12771
imp 65 15038
all 15039
= 14829 48
ind 65
= 14835 1
* 0 5
= 1 15044
spec 49 1 1384
refl 48
law 15047
subst 15045 48 0 15046 15048
subst 15043 0 48 15049 14839
mp 15041 15042 15050
= 14869 1
= 14866 1
+ 64 5
* 6 17
= 1 15055
spec 62 1 1384
spec 61 5 15057
refl 12771
law 15059
subst 15056 12771 15054 15058 15060
= 14866 42
refl 14864
law 15063
subst 15062 59 64 1384 15064
subst 15053 15054 12771 15061 15065
subst 15052 14864 12771 15066 14872
intro 15067
gen 15068
mp 15040 15051 15069
gen 15070
mp 67 15037 15071
intro 15072
* 6 193
+ 14823 193
= 15074 15075
imp 61 15076
all 15077
+ 14829 0
= 12895 15079
ind 61
= 12899 1
+ 14835 0
= 1 15083
add0 14829
law 15085
refl 15079
law 15087
subst 15084 15079 14829 15086 15088
subst 2544 14829 15079 15089 14842
subst 15082 0 15079 15090 12903
mp 15080 15081 15091
* 168 6
= 15093 1
+ 11462 168
= 15095 1
+ 60 6
+ 69 5
+ 15098 168
= 15099 1
+ 60 5
s 15101
+ 15098 17
s 15103
= 15104 1
+ 14864 1
s 15106
+ 14866 5
s 15108
= 15109 1
+ 14864 193
+ 14866 6
= 15112 14038
refl 15111
law 15114
subst 15113 14864 14823 14875 15115
= 1 15112
addS 14864 1
law 15118
subst 15117 15111 15107 15119 15115
subst 15110 15111 15075 15116 15120
= 15104 193
+ 15098 1
+ 14880 5
= 15123 15124
+ 627 1
+ 14992 5
= 15126 15127
all 15128
spec 29 59 1384
spec 15129 1 15130
spec 15125 5 15131
refl 15102
law 15133
subst 15122 15101 15106 15132 15134
subst 15105 15107 15075 15121 15135
addS 60 5
law 15137
subst 15100 15102 15075 15136 15138
= 15095 14042
subst 15140 58 60 1384 13020
subst 15096 15097 15075 15139 15141
mulS 6 1
law 15143
subst 15094 13018 15075 15142 15144
intro 15145
gen 15146
mp 15078 15092 15147
gen 15148
mp 63 15073 15149
intro 15150
* 51 193
= 15152 193
imp 56 15153
all 15154
* 51 0
= 15156 0
ind 56
mul0 51
law 15159
mp 15157 15158 15160
* 51 6
= 15162 1
+ 55 51
+ 248 51
= 15165 1
+ 55 0
s 15167
+ 248 0
s 15169
= 15170 1
s 55
= 249 193
refl 15172
law 15174
subst 15173 55 1 1384 15175
= 15170 193
add0 55
law 15178
refl 15168
law 15180
subst 15177 15167 55 15179 15181
subst 15171 15172 193 15176 15182
addS 55 0
law 15184
subst 15166 15168 193 15183 15185
mulS 51 1
law 15187
subst 15163 15164 193 15186 15188
intro 15189
gen 15190
mp 15155 15161 15191
mp 57 15151 15192
intro 15193
= 8653 1
+ 14829 1
+ 14835 5
= 15197 1
= 15197 13
refl 15196
law 15200
subst 15199 14829 0 14839 15201
subst 15198 2 1 14809 15202
mulS 1 0
law 15204
subst 15195 15196 1 15203 15205
gen 15206
mp 54 15194 15207
intro 15208
* 0 193
= 15210 0
imp 49 15211
all 15212
* 0 0
= 15214 0
ind 49
mul0 0
law 15217
mp 15215 15216 15218
* 0 6
= 15220 1
+ 48 0
+ 15044 0
= 15223 1
add0 48
law 15225
subst 15224 48 0 1384 15226
mulS 0 1
law 15228
subst 15221 15222 0 15227 15229
intro 15230
gen 15231
mp 15213 15219 15232
mp 50 15209 15233
intro 15234
= 113 25
imp 15236 4161
= 128 8
= 127 5
imp 15238 15239
all 15240
spec 40 17 1384
spec 15241 5 15242
spec 15237 1 15243
= 135 1
= 14098 1
spec 14 5 11235
subst 15246 13 8 15247 1384
subst 15245 42 8 15248 14134
mp 36 15244 15249
intro 15250
gen 15251
gen 15252
gen 15253
mp 47 15235 15254
intro 15255
+ 17 193
= 15257 14036
imp 15258 37
imp 38 15259
all 15260
= 11209 11239
imp 15262 104
ind 38
subst 14789 11239 1 11243 1384
subst 3965 11209 1 15265 14055
intro 15266
mp 15263 15264 15267
= 14093 9
inj 25 8
law 15270
+ 112 6
= 15272 1
subst 15273 14036 9 15026 1384
= 1 15272
addS 17 1
law 15276
refl 15257
law 15278
subst 15275 15257 14093 15277 15279
subst 14096 15257 9 15274 15280
mp 15269 15271 15281
mp 36 1384 15282
intro 15283
intro 15284
gen 15285
mp 15261 15268 15286
gen 15287
gen 15288
mp 41 15256 15289
intro 15290
+ 112 18
= 15292 1
+ 14903 5
= 15294 1
+ 8611 1
+ 17 112
+ 15297 1
= 15298 9341
spec 8559 17 8560
spec 15299 1 15300
= 15294 13
spec 3607 5 3608
refl 19
law 15304
subst 15302 18 8611 15303 15305
subst 15295 15296 31 15301 15306
= 1 15294
+ 14903 1
= 15309 9340
spec 3662 5 3663
spec 15310 1 15311
subst 15308 19 20 15312 15305
subst 15293 19 31 15307 15313
gen 15314
gen 15315
gen 15316
mp 35 15291 15317
intro 15318
+ 17 13
+ 135 17
= 1 15321
spec 3662 1 3663
spec 8558 5 15323
refl 26
law 15325
subst 15322 26 15320 15324 15326
= 15292 113
refl 20
law 15329
subst 15328 8 13 8859 15330
subst 15293 15320 26 15327 15331
subst 15295 20 26 15332 15312
gen 15333
gen 15334
gen 15335
mp 30 15319 15336
intro 15337
+ 18 193
+ 17 14036
= 15339 15340
imp 21 15341
all 15342
+ 8 0
+ 5 11239
= 15344 15345
ind 21
+ 18 0
= 15348 1
= 18 25
= 1 11209
refl 11239
law 15352
subst 15351 11239 1 11243 15353
refl 8
law 15355
subst 15350 1 11239 15354 15356
add0 8
law 15358
subst 15349 8 15345 15357 15359
mp 15346 15347 15360
+ 14903 6
= 15362 1
s 19
s 15294
= 15365 1
s 20
s 15292
= 15368 1
+ 17 9
+ 112 14977
= 15371 113
= 1 14050
subst 15373 14036 9 15026 14066
refl 15370
law 15375
subst 15372 9 14036 15374 15376
= 1 15371
addS 17 8
law 15379
subst 15378 15370 15367 15380 15376
subst 15369 15370 15340 15377 15381
= 15365 193
refl 15364
law 15384
subst 15383 19 20 1384 15385
subst 15366 15367 15340 15382 15386
addS 18 1
law 15388
subst 15363 15364 15340 15387 15389
intro 15390
gen 15391
mp 15343 15361 15392
gen 15393
gen 15394
mp 24 15338 15395
intro 15396
= 14036 11181
imp 14 15398
all 15399
= 11239 2
ind 14
+ 0 5
= 1 15403
refl 2
law 15405
subst 15404 2 1 14809 15406
subst 14787 1 2 15407 11243
mp 15401 15402 15408
= 14977 1
s 13
= 1 11184
spec 11 1 1384
spec 10 5 15413
subst 15412 11181 15411 15414 11255
= 14977 193
refl 9
law 15417
subst 15416 8 13 1384 15418
subst 15410 15411 11181 15415 15419
subst 14051 9 11181 15420 15026
intro 15421
gen 15422
mp 15400 15409 15423
gen 15424
mp 16 15397 15425
intro 15426
+ 6 193
s 14036
= 15428 15429
imp 10 15430
all 15431
+ 193 0
= 15433 11240
ind 10
+ 6 0
= 15436 1
subst 13989 1 11239 15354 14012
add0 193
law 15439
subst 15437 193 11240 15438 15440
mp 15434 15435 15441
+ 168 6
= 15443 1
s 7
s 11187
= 15446 1
s 9
s 14977
= 15449 193
refl 15448
law 15451
subst 15450 9 14036 15374 15452
= 15446 193
refl 15445
law 15455
subst 15454 7 9 1384 15456
subst 15447 15448 15429 15453 15457
addS 6 1
law 15459
subst 15444 15445 15429 15458 15460
intro 15461
gen 15462
mp 15432 15442 15463
gen 15464
mp 12 15427 15465
intro 15466
+ 0 193
= 15468 193
imp 3 15469
all 15470
+ 0 0
= 15472 0
ind 3
add0 0
law 15475
mp 15473 15474 15476
+ 0 6
= 15478 1
s 2
s 15403
= 15481 193
refl 15480
law 15483
subst 15482 2 1 1384 15484
addS 0 1
law 15486
subst 15479 15480 193 15485 15487
intro 15488
gen 15489
mp 15471 15477 15490
mp 4 15467 15491"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 5 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((Nat.succ n5) = n2) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (((∀ n7 : Nat, (((n1 + n7) = (n6 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((n2 + n5) = n3) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ (((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (∃ n5 : Nat, (∃ n6 : Nat, (((Nat.succ n5) = n2) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) ∧ (∃ n7 : Nat, ((n1 + n7) = (n6 * n0)))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → ((∃ n5 : Nat, ((n1 + n5) = n4)) → (∃ n5 : Nat, ((n2 + n5) = n3)))))))))) :=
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
