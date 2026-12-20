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
v n1
* 1 11
s 12
= 4 13
imp 14 7
all 15
imp 16 7
v n2
* 3 13
+ 19 1
= 18 20
imp 21 7
all 22
imp 23 7
imp 24 7
imp 17 25
imp 26 7
s 18
+ 28 3
v n7
= 29 30
imp 31 7
all 32
imp 33 7
s 11
+ 35 3
v n3
* 28 37
s 38
= 36 39
imp 40 7
all 41
imp 42 7
* 3 39
+ 44 11
= 5 45
imp 46 7
all 47
imp 48 7
imp 49 7
imp 43 50
imp 51 7
v n8
* 11 53
s 54
+ 55 3
s 28
* 57 37
s 58
= 56 59
imp 60 7
all 61
imp 62 7
* 3 59
+ 64 54
= 5 65
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
imp 52 72
imp 34 73
all 74
all 75
s 5
+ 77 3
v n5
s 79
* 80 11
s 81
= 78 82
imp 83 7
all 84
imp 85 7
* 3 82
+ 87 5
= 18 88
imp 89 7
all 90
imp 91 7
imp 92 7
imp 86 93
imp 94 7
imp 95 7
imp 76 96
imp 97 7
imp 98 7
imp 27 99
imp 100 7
imp 101 7
all 102
imp 103 7
imp 104 7
all 105
imp 106 7
+ 5 3
= 108 1
imp 109 7
all 110
imp 111 7
= 3 0
imp 112 113
+ 18 3
= 115 1
imp 116 7
all 117
imp 118 7
imp 119 113
= 4 18
imp 121 7
all 122
imp 123 7
= 35 18
v n6
= 29 126
imp 127 7
all 128
imp 129 7
v n10
* 11 131
s 132
+ 133 3
= 134 59
imp 135 7
all 136
imp 137 7
+ 64 132
= 5 139
imp 140 7
all 141
imp 142 7
imp 143 7
imp 138 144
imp 145 7
imp 52 146
imp 130 147
all 148
all 149
s 37
+ 151 3
* 77 11
s 153
= 152 154
imp 155 7
all 156
imp 157 7
* 3 154
+ 159 37
= 18 160
imp 161 7
all 162
imp 163 7
imp 164 7
imp 158 165
imp 166 7
imp 167 7
imp 150 168
imp 169 7
imp 170 7
imp 27 171
imp 172 7
imp 173 7
all 174
imp 175 7
imp 176 7
all 177
imp 178 7
= 36 5
imp 180 7
all 181
imp 182 7
* 11 126
= 108 184
imp 185 7
all 186
imp 187 7
imp 188 7
imp 183 189
imp 190 7
imp 191 7
imp 179 192
imp 193 7
imp 194 7
imp 125 195
imp 196 7
imp 197 7
all 198
imp 199 7
imp 200 7
all 201
imp 202 7
imp 124 203
imp 10 204
imp 205 7
imp 120 206
imp 207 7
imp 208 7
imp 114 209
imp 210 7
= 3 18
imp 211 212
imp 107 213
imp 10 214
all 215
all 216
all 217
all 218"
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
imp 811 117
imp 336 1377
imp 1368 1378
all 1379
all 1380
all 1381
all 1382
all 1383
= 739 112
imp 1385 89
all 1386
imp 1387 89
s 146
+ 1389 1
= 1390 148
imp 1391 89
all 1392
imp 1393 89
imp 108 1394
imp 439 1395
imp 1388 1396
all 1397
all 1398
all 1399
all 1400
imp 1249 186
imp 1235 1402
imp 1388 1403
imp 1300 1404
all 1405
all 1406
all 1407
all 1408
all 1409
imp 336 811
imp 117 1411
imp 1368 1412
imp 1300 1413
all 1414
all 1415
all 1416
all 1417
all 1418
hyp
spec 214 1 1420
spec 213 17 1421
= 25 17
imp 1423 89
all 1424
imp 1425 89
imp 1295 191
v n10
* 5 1428
s 1429
+ 1430 1
= 1431 289
imp 1432 89
all 1433
imp 1434 89
+ 294 1429
= 127 1436
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
imp 1435 1441
imp 1442 89
imp 282 1443
imp 267 1444
all 1445
all 1446
imp 1447 325
imp 1448 89
imp 1449 89
imp 262 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
= 128 992
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 340 1463
imp 1464 89
imp 1465 89
imp 1458 1466
imp 1467 89
imp 1468 89
imp 247 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 236 1477
imp 1304 1478
imp 1479 89
imp 246 1480
imp 1481 89
imp 1482 89
imp 1427 1483
imp 1484 89
= 5 0
imp 1289 1486
imp 240 1486
= 6 112
= 7 341
imp 1490 89
all 1491
imp 1492 89
= 1285 914
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1493 1498
imp 1499 89
imp 1500 89
imp 1336 1501
imp 1502 89
imp 1503 89
imp 1489 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 232 1512
imp 1300 1513
imp 1514 89
imp 1488 1515
imp 1516 89
imp 1517 89
imp 1487 1518
imp 1519 89
= 308 1210
imp 1521 89
all 1522
imp 1523 89
+ 1215 112
= 17 1525
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
imp 1524 1530
imp 1531 89
imp 1532 89
imp 1208 1533
imp 1534 89
imp 1535 89
imp 262 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
= 25 127
imp 1545 89
all 1546
imp 1547 89
imp 121 1548
imp 1544 1549
imp 1520 1550
= 1341 51
imp 1552 89
all 1553
imp 1554 89
imp 1555 1290
= 228 263
imp 1557 89
all 1558
imp 1559 89
v n12
* 5 1561
s 1562
+ 1563 1
= 1564 289
imp 1565 89
all 1566
imp 1567 89
+ 294 1562
= 127 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1568 1574
imp 1575 89
imp 282 1576
imp 267 1577
all 1578
all 1579
imp 1580 325
imp 1581 89
imp 1582 89
imp 262 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
= 1341 1067
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 1340 1596
imp 1597 89
imp 1598 89
imp 1591 1599
imp 1600 89
imp 1601 89
imp 1305 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1304 1610
imp 1560 1611
imp 1612 89
imp 1296 1613
imp 1614 89
imp 1615 89
imp 1556 1616
imp 1617 89
imp 1458 1377
imp 1618 1619
all 1620
+ 700 1
= 1622 51
imp 1623 89
all 1624
imp 1625 89
imp 1626 1290
= 228 700
imp 1628 89
all 1629
imp 1630 89
v n13
* 5 1632
s 1633
+ 1634 1
= 1635 289
imp 1636 89
all 1637
imp 1638 89
+ 294 1633
= 127 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 1639 1645
imp 1646 89
imp 282 1647
imp 267 1648
all 1649
all 1650
imp 1651 325
imp 1652 89
imp 1653 89
imp 262 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
= 7 700
imp 1663 89
all 1664
imp 1665 89
= 1622 284
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1666 1671
imp 1672 89
imp 1673 89
imp 1662 1674
imp 1675 89
imp 1676 89
imp 1305 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1300 1685
imp 1631 1686
imp 1687 89
imp 1291 1688
imp 1689 89
imp 1690 89
imp 1627 1691
imp 1692 89
= 1285 5
imp 1694 89
all 1695
imp 1696 89
imp 1697 117
imp 1336 1698
imp 1693 1699
all 1700
all 1701
+ 847 1
= 1703 51
imp 1704 89
all 1705
imp 1706 89
imp 1707 1290
= 228 847
imp 1709 89
all 1710
imp 1711 89
v n14
* 5 1713
s 1714
+ 1715 1
= 1716 289
imp 1717 89
all 1718
imp 1719 89
+ 294 1714
= 127 1721
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 1720 1726
imp 1727 89
imp 282 1728
imp 267 1729
all 1730
all 1731
imp 1732 325
imp 1733 89
imp 1734 89
imp 262 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
= 1341 1429
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
imp 1340 1748
imp 1749 89
imp 1750 89
imp 1743 1751
imp 1752 89
imp 1753 89
imp 1305 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1304 1762
imp 1712 1763
imp 1764 89
imp 1296 1765
imp 1766 89
imp 1767 89
imp 1708 1768
imp 1769 89
imp 1591 1377
imp 1770 1771
all 1772
all 1773
all 1774
spec 1383 112 1420
spec 1775 5 1776
spec 1702 1 1777
spec 1621 17 1778
spec 1551 5 1779
mp 1485 1780 1420
mp 1148 1781 1420
spec 92 5 1420
mp 1426 1782 1783
mp 467 1422 1784
imp 605 89
spec 225 1 1420
spec 224 17 1787
imp 336 89
all 1789
imp 1458 89
all 1791
imp 1792 89
spec 990 112 1420
spec 1793 1 1794
spec 181 1 1420
= 169 127
imp 1797 89
all 1798
imp 1799 89
imp 811 186
imp 1800 1801
= 308 17
imp 1803 89
all 1804
imp 1805 89
= 308 5
imp 1807 89
all 1808
imp 1809 89
imp 108 1810
imp 1806 1811
all 1812
spec 125 193 1420
spec 1813 17 1814
spec 1802 1 1815
+ 740 1
= 1817 1210
imp 1818 89
all 1819
imp 1820 89
+ 1215 341
= 17 1822
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
imp 1821 1827
imp 1828 89
imp 1829 89
imp 1208 1830
imp 1831 89
imp 1832 89
imp 262 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
= 308 341
imp 1842 89
all 1843
imp 1844 89
imp 1066 1444
all 1846
all 1847
imp 1848 1137
imp 1849 89
imp 1850 89
imp 262 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
= 169 283
imp 1860 89
all 1861
imp 1862 89
imp 1863 1444
all 1864
all 1865
s 700
* 1867 5
s 1868
= 308 1869
imp 1870 89
all 1871
imp 1872 89
* 1 1869
+ 1874 112
= 17 1875
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 1873 1880
imp 1881 89
imp 1882 89
imp 1866 1883
imp 1884 89
imp 1885 89
imp 262 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 186
imp 1859 1895
imp 1845 1896
imp 1560 1897
= 739 263
imp 1899 89
all 1900
imp 1901 89
imp 1205 1322
all 1903
all 1904
imp 1905 1224
imp 1906 89
imp 1907 89
imp 262 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
= 169 1428
imp 1917 89
all 1918
imp 1919 89
imp 1920 1322
all 1921
all 1922
s 847
* 1924 5
s 1925
= 308 1926
imp 1927 89
all 1928
imp 1929 89
* 1 1926
+ 1931 112
= 17 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1930 1937
imp 1938 89
imp 1939 89
imp 1923 1940
imp 1941 89
imp 1942 89
imp 262 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 186
imp 1916 1952
imp 1902 1953
imp 1631 1954
all 1955
= 1817 112
imp 1957 89
all 1958
imp 1959 89
imp 1863 1577
all 1961
all 1962
= 739 1869
imp 1964 89
all 1965
imp 1966 89
+ 1874 127
= 17 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 1967 1973
imp 1974 89
imp 1975 89
imp 1963 1976
imp 1977 89
imp 1978 89
imp 262 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1066 1577
all 1988
all 1989
imp 1990 1101
imp 1991 89
imp 1992 89
imp 262 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 186
imp 1987 2002
imp 1960 2003
imp 1712 2004
all 2005
all 2006
= 228 283
imp 2008 89
all 2009
imp 2010 89
imp 1205 1648
all 2012
all 2013
imp 2014 1224
imp 2015 89
imp 2016 89
imp 262 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 1066 1648
all 2026
all 2027
imp 2028 1101
imp 2029 89
imp 2030 89
imp 262 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 186
imp 2025 2040
imp 1388 2041
imp 2011 2042
all 2043
all 2044
all 2045
spec 1409 127 1420
spec 2046 5 2047
spec 2007 112 2048
spec 1956 1 2049
spec 1898 17 2050
mp 1300 2051 1420
mp 1800 2052 1420
mp 336 2053 1420
mp 1841 2054 1420
mp 605 1816 2055
= 113 112
imp 2057 89
all 2058
imp 2059 89
imp 1848 1101
imp 2061 89
imp 2062 89
imp 262 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2071 811
imp 2060 2072
imp 1618 2073
imp 1560 2074
= 112 0
imp 1626 2076
imp 1289 2076
= 6 341
imp 2079 1677
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 1300 2087
imp 1631 2088
imp 2089 89
imp 2078 2090
imp 2091 89
imp 2092 89
imp 2077 2093
imp 2094 89
= 128 17
imp 2096 89
all 2097
imp 2098 89
imp 1336 1697
imp 2099 2100
imp 2095 2101
imp 1631 2102
all 2103
= 7 847
imp 2105 89
all 2106
imp 2107 89
= 1703 1429
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
imp 2108 2113
imp 2114 89
imp 2115 89
imp 1743 2116
imp 2117 89
imp 2118 89
imp 1305 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 1560 2127
imp 1712 2128
imp 2129 89
imp 1556 2130
imp 2131 89
imp 2132 89
imp 1708 2133
imp 2134 89
= 1341 5
imp 2136 89
all 2137
imp 2138 89
imp 1591 2139
imp 117 2140
imp 2135 2141
imp 1712 2142
all 2143
all 2144
+ 283 1
= 2146 51
imp 2147 89
all 2148
imp 2149 89
imp 2150 1290
v n15
* 5 2152
s 2153
+ 2154 1
= 2155 289
imp 2156 89
all 2157
imp 2158 89
+ 294 2153
= 127 2160
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
imp 2159 2165
imp 2166 89
imp 282 2167
imp 267 2168
all 2169
all 2170
imp 2171 325
imp 2172 89
imp 2173 89
imp 262 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
= 1341 1307
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 1340 2187
imp 2188 89
imp 2189 89
imp 2182 2190
imp 2191 89
imp 2192 89
imp 1305 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 1304 2201
imp 2011 2202
imp 2203 89
imp 1296 2204
imp 2205 89
imp 2206 89
imp 2151 2207
imp 2208 89
imp 1662 811
imp 117 2210
imp 2209 2211
imp 2011 2212
all 2213
all 2214
all 2215
spec 1418 127 1420
spec 2216 17 2217
spec 2145 5 2218
spec 2104 5 2219
spec 2075 1 2220
mp 1300 2221 1420
mp 1520 2222 1420
mp 1426 2223 1783
mp 336 2224 1420
mp 121 2056 2225
mp 180 1796 2226
mp 89 1420 2227
intro 2228
gen 2229
mp 1790 1795 2230
intro 2231
dne 2232
intro 2233
mp 1786 1788 2234
mp 121 1785 2235
intro 2236
intro 2237
intro 2238
gen 2239
gen 2240
gen 2241
gen 2242
intro 2243
imp 1295 89
imp 1555 191
imp 1289 191
= 1622 1067
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
imp 1666 2252
imp 2253 89
imp 2254 89
imp 1591 2255
imp 2256 89
imp 2257 89
imp 247 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 1300 2266
imp 1560 2267
imp 2268 89
imp 2247 2269
imp 2270 89
imp 2271 89
imp 2246 2272
imp 2273 89
imp 2274 2266
imp 1300 2275
imp 1560 2276
imp 1626 191
= 128 284
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 340 2283
imp 2284 89
imp 2285 89
imp 1662 2286
imp 2287 89
imp 2288 89
imp 247 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 236 2297
imp 1631 2298
imp 2299 89
imp 246 2300
imp 2301 89
imp 2302 89
imp 2278 2303
imp 2304 89
imp 2305 2297
imp 236 2306
imp 1631 2307
all 2308
spec 374 127 1420
spec 2309 112 2310
spec 2277 17 2311
mp 1300 2312 1420
imp 1697 89
imp 2314 1493
spec 221 112 1420
spec 2315 51 2316
mp 2245 2317 1420
mp 1304 2313 2318
mp 1368 2319 1420
= 1285 17
imp 2321 89
all 2322
imp 2323 89
= 1341 112
imp 2325 89
all 2326
imp 2327 89
+ 914 1
= 2329 112
imp 2330 89
all 2331
imp 2332 89
* 17 847
= 1622 2334
imp 2335 89
all 2336
imp 2337 89
+ 2334 1
= 2339 5
imp 2340 89
all 2341
imp 2342 89
= 1622 5
imp 2344 89
all 2345
imp 2346 89
imp 2343 2347
imp 2338 2348
= 1703 17
imp 2350 89
all 2351
imp 2352 89
= 1703 5
imp 2354 89
all 2355
imp 2356 89
imp 108 2357
imp 2353 2358
all 2359
* 1 263
spec 125 341 1420
spec 2360 2361 2362
spec 2349 17 2363
mp 1345 2364 1420
imp 1905 1830
imp 2366 89
imp 2367 89
imp 262 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 948 1322
all 2377
all 2378
* 112 283
s 2380
+ 2381 1
= 2382 957
imp 2383 89
all 2384
imp 2385 89
+ 962 2380
= 17 2387
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 2386 2392
imp 2393 89
imp 2394 89
imp 2379 2395
imp 2396 89
imp 2397 89
imp 262 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
= 376 700
imp 2407 89
all 2408
imp 2409 89
= 376 847
imp 2411 89
all 2412
imp 2413 89
= 169 1867
imp 2415 89
all 2416
imp 2417 89
imp 2418 1577
all 2419
all 2420
* 127 1428
s 2422
+ 2423 1
s 740
* 2425 5
s 2426
= 2424 2427
imp 2428 89
all 2429
imp 2430 89
* 1 2427
+ 2432 2422
= 17 2433
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
imp 2431 2438
imp 2439 89
imp 2440 89
imp 2421 2441
imp 2442 89
imp 2443 89
imp 262 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 1963 1883
imp 2453 89
imp 2454 89
imp 262 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 2343
imp 2452 2464
imp 1845 2465
imp 2414 2466
= 376 283
imp 2468 89
all 2469
imp 2470 89
= 169 1924
imp 2472 89
all 2473
imp 2474 89
imp 2475 1648
all 2476
all 2477
s 944
* 2479 5
s 2480
= 739 2481
imp 2482 89
all 2483
imp 2484 89
* 1 2481
+ 2486 127
= 17 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 2485 2492
imp 2493 89
imp 2494 89
imp 2478 2495
imp 2496 89
imp 2497 89
imp 262 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 1920 1648
all 2507
all 2508
imp 2509 1940
imp 2510 89
imp 2511 89
imp 262 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 108
imp 2506 2521
imp 1902 2522
imp 2471 2523
all 2524
= 376 1428
imp 2526 89
all 2527
imp 2528 89
s 283
= 169 2530
imp 2531 89
all 2532
imp 2533 89
imp 2534 1729
all 2535
all 2536
s 1867
* 2538 5
s 2539
= 739 2540
imp 2541 89
all 2542
imp 2543 89
* 1 2540
+ 2545 127
= 17 2546
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
imp 2544 2551
imp 2552 89
imp 2553 89
imp 2537 2554
imp 2555 89
imp 2556 89
imp 262 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 1066 1729
all 2566
all 2567
imp 2568 1101
imp 2569 89
imp 2570 89
imp 262 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 2579 108
imp 2565 2580
imp 1960 2581
imp 2529 2582
all 2583
all 2584
= 376 1306
imp 2586 89
all 2587
imp 2588 89
imp 1205 2168
all 2590
all 2591
imp 2592 1224
imp 2593 89
imp 2594 89
imp 262 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 1066 2168
all 2604
all 2605
imp 2606 1101
imp 2607 89
imp 2608 89
imp 262 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 108
imp 2603 2618
imp 132 2619
imp 2589 2620
all 2621
all 2622
all 2623
spec 1274 263 1420
spec 2624 6 2625
spec 2585 112 2626
spec 2525 2361 2627
spec 2467 17 2628
= 376 227
imp 2630 89
all 2631
imp 2632 89
= 228 5
imp 2634 89
all 2635
imp 2636 89
imp 2637 380
imp 2633 2638
imp 108 380
imp 439 2640
all 2641
spec 125 51 1420
spec 2642 227 2643
spec 2639 263 2644
spec 102 51 1420
mp 2633 2645 2646
mp 1631 2647 1420
mp 2410 2629 2648
= 8 341
imp 2650 89
all 2651
imp 2652 89
= 1 168
refl 6
law 2655
subst 2654 6 127 1420 2656
subst 2653 127 6 2657 1420
mp 1800 2649 2658
* 112 1428
s 2660
+ 2661 1
= 2662 2427
imp 2663 89
all 2664
imp 2665 89
+ 2432 2660
= 17 2667
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
imp 2666 2672
imp 2673 89
imp 2674 89
imp 2421 2675
imp 2676 89
imp 2677 89
imp 262 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2001 2686
imp 948 1648
all 2688
all 2689
* 112 1306
s 2691
+ 2692 1
= 2693 957
imp 2694 89
all 2695
imp 2696 89
+ 962 2691
= 17 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2697 2703
imp 2704 89
imp 2705 89
imp 2690 2706
imp 2707 89
imp 2708 89
imp 262 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 1662 2717
all 2718
spec 985 263 1420
spec 2719 5 2720
spec 2687 1 2721
mp 1336 2722 1420
mp 2406 2659 2723
mp 2376 2724 1420
mp 2333 2365 2725
intro 2726
mp 1345 1420 1420
intro 2728
intro 2729
mp 1347 1420 2730
intro 2731
dne 2732
mp 1345 2727 2733
intro 2734
mp 1340 1420 1420
intro 2736
intro 2737
mp 1347 1420 2738
intro 2739
dne 2740
mp 1340 2735 2741
intro 2742
mp 1348 1420 1420
intro 2744
intro 2745
mp 1350 1420 2746
intro 2747
dne 2748
mp 1348 2743 2749
intro 2750
mp 1336 1420 1420
intro 2752
intro 2753
mp 1350 1420 2754
intro 2755
dne 2756
mp 1336 2751 2757
intro 2758
mp 1351 1420 1420
intro 2760
intro 2761
mp 1353 1420 2762
intro 2763
dne 2764
mp 1351 2759 2765
intro 2766
mp 1305 1420 1420
intro 2768
intro 2769
mp 1353 1420 2770
intro 2771
dne 2772
mp 1305 2767 2773
intro 2774
mp 1354 2775 1420
mp 2328 1420 2776
intro 2777
gen 2778
mp 1356 1420 2779
intro 2780
dne 2781
mp 2324 1420 2782
intro 2783
gen 2784
mp 1359 2320 2785
intro 2786
dne 2787
mp 811 1420 2788
intro 2789
imp 380 1697
imp 1289 2791
= 1341 17
imp 2793 89
all 2794
imp 2795 89
imp 108 2139
imp 2796 2797
all 2798
spec 125 112 1420
spec 2799 51 2800
spec 2792 1 2801
mp 1295 2802 1420
imp 2071 380
imp 1336 380
all 2805
spec 1261 127 1420
spec 2639 127 2644
mp 2633 2808 2646
mp 1300 2809 1420
mp 1266 2807 2810
spec 2806 5 2811
spec 2804 1 2812
mp 336 2813 1420
mp 380 2803 2814
mp 811 1420 2815
intro 2816
mp 2245 2790 2817
intro 2818
dne 2819
intro 2820
intro 2821
intro 2822
intro 2823
gen 2824
gen 2825
gen 2826
gen 2827
gen 2828
mp 1419 2244 2829
intro 2830
* 17 341
+ 2832 1
= 2833 5
imp 2834 89
all 2835
imp 2836 89
= 169 2832
imp 2838 89
all 2839
imp 2840 89
* 112 263
= 308 2842
imp 2843 89
all 2844
imp 2845 89
+ 2842 1
= 2847 5
imp 2848 89
all 2849
imp 2850 89
imp 2851 1810
imp 2846 2852
= 739 17
imp 2854 89
all 2855
imp 2856 89
= 739 5
imp 2858 89
all 2859
imp 2860 89
imp 108 2861
imp 2857 2862
all 2863
* 5 127
spec 125 6 1420
spec 2864 2865 2866
spec 2853 1 2867
* 51 17
s 2869
+ 2870 1
= 2871 2832
imp 2872 89
all 2873
imp 2874 89
= 169 2870
imp 2876 89
all 2877
imp 2878 89
* 51 112
s 2880
= 308 2881
imp 2882 89
all 2883
imp 2884 89
+ 2881 1
= 2886 5
imp 2887 89
all 2888
imp 2889 89
imp 2890 1810
imp 2885 2891
spec 2864 249 2866
spec 2892 2865 2893
= 6 249
= 168 1
imp 2896 1810
spec 110 6 1420
spec 2897 249 2898
+ 51 5
= 1 2870
= 2870 1
+ 5 51
= 25 42
spec 15 5 1420
spec 2904 51 2905
+ 17 51
= 1 2907
= 2907 1
+ 5 0
s 2910
+ 17 0
s 2912
= 2913 193
add0 5
law 2915
refl 2911
law 2917
subst 2914 2910 5 2916 2918
addS 5 0
law 2920
subst 2909 2911 6 2919 2921
refl 2903
law 2923
subst 2908 2903 6 2922 2924
= 2870 193
spec 56 5 1420
refl 249
law 2928
subst 2926 248 5 2927 2929
subst 2902 6 2903 2925 2930
subst 2902 2903 2900 2906 2931
subst 2901 249 2900 2932 2929
subst 2896 2903 2900 2906 2925
subst 2896 2900 249 2933 2934
mp 2895 2899 2935
mp 2879 2894 2936
* 341 17
+ 2938 1
= 2939 2832
imp 2940 89
all 2941
imp 2942 89
= 2871 2938
imp 2944 89
all 2945
imp 2946 89
* 263 112
= 2886 2948
imp 2949 89
all 2950
imp 2951 89
+ 2948 1
= 2953 5
imp 2954 89
all 2955
imp 2956 89
imp 2957 2890
imp 2952 2958
* 51 127
s 2960
+ 2961 1
= 2962 17
imp 2963 89
all 2964
imp 2965 89
= 2962 5
imp 2967 89
all 2968
imp 2969 89
imp 108 2970
imp 2966 2971
all 2972
* 127 5
spec 125 249 1420
spec 2973 2974 2975
spec 2959 2865 2976
* 263 5
= 2886 2978
imp 2979 89
all 2980
imp 2981 89
imp 121 2982
imp 675 2983
imp 1560 2984
* 700 5
= 2871 2986
imp 2987 89
all 2988
imp 2989 89
imp 108 2990
imp 439 2991
imp 1631 2992
all 2993
= 2871 148
imp 2995 89
all 2996
imp 2997 89
imp 108 2998
imp 439 2999
imp 232 3000
all 3001
all 3002
spec 1400 51 1420
spec 3003 127 3004
spec 2994 5 3005
spec 2985 5 3006
mp 1300 3007 1420
imp 1894 380
spec 2806 112 2811
spec 3009 5 3010
mp 1235 3011 1420
mp 439 3008 3012
mp 1426 3013 1783
mp 2947 2977 3014
= 2974 2865
= 2938 1
imp 3017 2957
spec 110 2974 1420
spec 3018 2865 3019
* 341 1
* 1 341
= 3021 3022
spec 66 127 1420
spec 3023 5 3024
mp 3016 3020 3025
mp 2943 3015 3026
mp 2875 2937 3027
mp 2841 2868 3028
imp 2475 303
all 3030
all 3031
* 127 700
s 3033
+ 3034 1
= 3035 2481
imp 3036 89
all 3037
imp 3038 89
+ 2486 3033
= 17 3040
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
imp 3039 3045
imp 3046 89
imp 3047 89
imp 3032 3048
imp 3049 89
imp 3050 89
imp 262 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
= 376 263
imp 3060 89
all 3061
imp 3062 89
= 1817 127
imp 3064 89
all 3065
imp 3066 89
imp 2534 1444
all 3068
all 3069
* 341 847
s 3071
+ 3072 1
= 3073 2540
imp 3074 89
all 3075
imp 3076 89
+ 2545 3071
= 17 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3077 3083
imp 3084 89
imp 3085 89
imp 3070 3086
imp 3087 89
imp 3088 89
imp 262 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 1205 1444
all 3098
all 3099
imp 3100 1533
imp 3101 89
imp 3102 89
imp 262 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3111 2851
imp 3097 3112
imp 3067 3113
imp 3063 3114
+ 944 1
= 3116 341
imp 3117 89
all 3118
imp 3119 89
s 1428
= 169 3121
imp 3122 89
all 3123
imp 3124 89
imp 3125 1322
all 3126
all 3127
s 1924
* 3129 5
s 3130
= 739 3131
imp 3132 89
all 3133
imp 3134 89
* 1 3131
+ 3136 127
= 17 3137
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 3135 3142
imp 3143 89
imp 3144 89
imp 3128 3145
imp 3146 89
imp 3147 89
imp 262 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 1863 1322
all 3157
all 3158
imp 3159 1883
imp 3160 89
imp 3161 89
imp 262 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 108
imp 3156 3171
imp 3120 3172
imp 2410 3173
all 3174
+ 1867 1
= 3176 112
imp 3177 89
all 3178
imp 3179 89
s 1306
= 169 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 1577
all 3186
all 3187
s 2530
* 3189 5
s 3190
= 739 3191
imp 3192 89
all 3193
imp 3194 89
* 1 3191
+ 3196 127
= 17 3197
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
imp 3195 3202
imp 3203 89
imp 3204 89
imp 3188 3205
imp 3206 89
imp 3207 89
imp 262 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 2001 108
imp 3216 3217
imp 3180 3218
imp 2414 3219
all 3220
all 3221
imp 2039 108
imp 2025 3223
imp 132 3224
imp 2471 3225
all 3226
all 3227
all 3228
spec 1274 127 1420
spec 3229 307 3230
spec 3222 17 3231
spec 3175 2865 3232
spec 3115 1 3233
mp 1266 3234 2810
mp 1388 3235 1420
* 112 847
s 3237
+ 3238 1
= 3239 2540
imp 3240 89
all 3241
imp 3242 89
+ 2545 3237
= 17 3244
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 3243 3249
imp 3250 89
imp 3251 89
imp 3070 3252
imp 3253 89
imp 3254 89
imp 262 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 1894 3263
imp 1336 2406
all 3265
spec 985 127 1420
spec 3266 112 3267
spec 3264 5 3268
mp 1235 3269 1420
mp 3059 3236 3270
mp 1249 3271 1420
mp 2837 3029 3272
intro 3273
intro 3274
intro 3275
intro 3276
gen 3277
gen 3278
gen 3279
gen 3280
gen 3281
mp 1410 2831 3282
intro 3283
* 309 17
+ 3285 1
= 3286 148
imp 3287 89
all 3288
imp 3289 89
= 1390 3285
imp 3291 89
all 3292
imp 3293 89
* 740 112
= 1165 3295
imp 3296 89
all 3297
imp 3298 89
+ 3295 1
= 3300 5
imp 3301 89
all 3302
imp 3303 89
= 1165 5
imp 3305 89
all 3306
imp 3307 89
imp 3304 3308
imp 3299 3309
* 263 127
s 3311
+ 3312 1
= 3313 17
imp 3314 89
all 3315
imp 3316 89
= 3313 5
imp 3318 89
all 3319
imp 3320 89
imp 108 3321
imp 3317 3322
all 3323
* 307 5
s 148
spec 125 3326 1420
spec 3324 3325 3327
spec 3310 70 3328
+ 146 51
+ 3330 1
= 3331 3285
imp 3332 89
all 3333
imp 3334 89
= 1390 3330
imp 3336 89
all 3337
imp 3338 89
+ 1163 51
= 1165 3340
imp 3341 89
all 3342
imp 3343 89
+ 3340 1
= 3345 5
imp 3346 89
all 3347
imp 3348 89
imp 3349 3308
imp 3344 3350
+ 148 51
spec 3324 3352 3327
spec 3351 3325 3353
= 3326 3352
= 1389 1
imp 3356 3308
spec 110 3326 1420
spec 3357 3352 3358
* 5 112
+ 51 3360
= 1 3330
= 3330 1
+ 3360 51
* 17 127
+ 3365 1
+ 1 3365
= 3366 3367
spec 15 3360 1420
spec 3368 51 3369
+ 1 51
= 3330 3371
* 127 1
* 1 127
= 3373 3374
spec 66 112 1420
spec 3375 5 3376
refl 3352
law 3378
subst 3372 148 3360 3377 3379
subst 3363 3364 3361 3370 3380
subst 3362 3352 3361 3381 3379
s 3360
+ 3365 51
= 1 3384
= 3384 1
+ 3360 0
s 3387
+ 3365 0
s 3389
= 3390 193
add0 3360
law 3392
refl 3388
law 3394
subst 3391 3387 3360 3393 3395
addS 3360 0
law 3397
subst 3386 3388 3383 3396 3398
refl 3364
law 3400
subst 3385 3364 3383 3399 3401
= 1389 193
refl 3326
law 3404
subst 3403 148 3360 3377 3405
subst 3356 3383 3364 3402 3406
subst 3356 3364 3361 3370 3407
subst 3356 3361 3352 3382 3408
mp 3355 3359 3409
mp 3339 3354 3410
+ 146 17
+ 3412 1
= 3413 3285
imp 3414 89
all 3415
imp 3416 89
= 3331 3412
imp 3418 89
all 3419
imp 3420 89
+ 1163 112
= 3345 3422
imp 3423 89
all 3424
imp 3425 89
+ 3422 1
= 3427 5
imp 3428 89
all 3429
imp 3430 89
imp 3431 3349
imp 3426 3432
+ 3311 51
+ 3434 1
= 3435 17
imp 3436 89
all 3437
imp 3438 89
= 3435 5
imp 3440 89
all 3441
imp 3442 89
imp 108 3443
imp 3439 3444
all 3445
+ 148 5
spec 125 3352 1420
spec 3446 3447 3448
spec 3433 3325 3449
= 147 146
imp 3451 89
all 3452
imp 3453 89
+ 1163 1
= 3455 1163
imp 3456 89
all 3457
imp 3458 89
+ 1163 5
= 3345 3460
imp 3461 89
all 3462
imp 3463 89
imp 380 3464
imp 3459 3465
+ 3311 1
= 3467 3311
imp 3468 89
all 3469
imp 3470 89
+ 3311 17
+ 3472 1
+ 3311 5
= 3473 3474
imp 3475 89
all 3476
imp 3477 89
imp 108 3478
imp 3471 3479
all 3480
* 700 341
+ 3482 1
= 3483 112
imp 3484 89
all 3485
imp 3486 89
+ 3482 17
+ 3488 1
= 3489 135
imp 3490 89
all 3491
imp 3492 89
imp 108 3493
imp 3487 3494
all 3495
all 3496
spec 144 148 1420
spec 3497 148 3498
spec 3481 51 3499
spec 3466 5 3500
spec 92 148 1420
mp 3454 3501 3502
mp 439 3503 1420
mp 3421 3450 3504
= 3447 3325
= 3412 1
imp 3507 3431
spec 110 3447 1420
spec 3508 3325 3509
+ 5 3360
= 1 3285
= 3285 1
+ 51 112
* 3514 5
+ 51 127
* 3516 17
= 3517 1
+ 248 148
+ 2869 146
= 3520 1
+ 5 148
+ 17 146
= 3523 25
refl 3522
law 3525
subst 3524 148 3360 3377 3526
+ 1 146
= 3520 3528
refl 3519
law 3530
subst 3529 248 5 2927 3531
subst 3521 3522 3511 3527 3532
* 3516 1
+ 55 3373
= 3534 3535
* 2900 1
+ 55 59
= 3537 3538
all 3539
spec 80 51 1420
spec 3540 112 3541
spec 3536 5 3542
subst 3518 3519 3511 3533 3543
* 1 17
= 3285 3545
= 309 1
+ 112 51
+ 1 127
= 128 3549
spec 15 112 1420
spec 3550 51 3551
+ 127 51
= 1 3553
= 3553 1
+ 112 0
s 3556
+ 127 0
s 3558
= 3559 193
add0 112
law 3561
refl 3557
law 3563
subst 3560 3556 112 3562 3564
addS 112 0
law 3566
subst 3555 3557 307 3565 3567
refl 3548
law 3569
subst 3554 3548 307 3568 3570
subst 3547 3548 3514 3552 3571
refl 3325
law 3573
subst 3546 307 3514 3572 3574
subst 3513 3515 3511 3544 3575
subst 3512 3325 3511 3576 3574
+ 3360 5
spec 3368 5 3369
= 3412 42
refl 3447
law 3581
subst 3580 148 3360 3377 3582
subst 3507 3578 3511 3579 3583
subst 3507 3511 3325 3577 3584
mp 3506 3510 3585
mp 3417 3505 3586
mp 3335 3411 3587
mp 3294 3329 3588
= 3300 2974
imp 3590 89
all 3591
imp 3592 89
imp 121 3593
imp 3067 3594
* 944 17
+ 3596 1
* 341 5
= 3597 3598
imp 3599 89
all 3600
imp 3601 89
imp 108 3602
imp 3120 3603
all 3604
* 1867 17
+ 3606 1
= 3607 148
imp 3608 89
all 3609
imp 3610 89
imp 108 3611
imp 3180 3612
all 3613
all 3614
spec 157 307 1420
spec 3615 17 3616
spec 3605 5 3617
spec 3595 1 3618
mp 1388 3619 1420
mp 108 3620 1420
mp 3290 3589 3621
intro 3622
intro 3623
intro 3624
gen 3625
gen 3626
gen 3627
gen 3628
mp 1401 3284 3629
intro 3630
imp 896 89
imp 1810 89
imp 3633 467
spec 225 5 1420
spec 3634 17 3635
imp 1697 186
imp 693 3637
spec 1813 112 1814
spec 3638 1 3639
imp 1555 2076
imp 2079 2258
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 1300 3649
imp 1560 3650
imp 3651 89
imp 2078 3652
imp 3653 89
imp 3654 89
imp 3641 3655
imp 3656 89
= 308 127
imp 3658 89
all 3659
imp 3660 89
imp 2071 1493
imp 3661 3662
imp 3657 3663
= 127 0
imp 1626 3665
imp 1555 3665
= 6 263
= 1703 284
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 2108 3673
imp 3674 89
imp 3675 89
imp 1662 3676
imp 3677 89
imp 3678 89
imp 3668 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 1560 3687
imp 1631 3688
imp 3689 89
imp 3667 3690
imp 3691 89
imp 3692 89
imp 3666 3693
imp 3694 89
imp 1336 1340
imp 693 3696
imp 3695 3697
all 3698
= 7 283
imp 3700 89
all 3701
imp 3702 89
= 2146 1429
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
imp 3703 3708
imp 3709 89
imp 3710 89
imp 1743 3711
imp 3712 89
imp 3713 89
imp 1305 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 1631 3722
imp 1712 3723
imp 3724 89
imp 1627 3725
imp 3726 89
imp 3727 89
imp 1708 3728
imp 3729 89
imp 1591 1666
imp 896 3731
imp 3730 3732
all 3733
all 3734
imp 1662 340
imp 896 3736
imp 2209 3737
all 3738
all 3739
all 3740
spec 1375 127 1420
spec 3741 112 3742
spec 3735 17 3743
spec 3699 5 3744
spec 3664 1 3745
mp 1368 3746 1420
mp 896 3747 1420
mp 336 3748 1420
mp 340 3640 3749
mp 811 3750 1420
mp 180 1796 3751
intro 3752
mp 3632 3636 3753
intro 3754
intro 3755
intro 3756
gen 3757
gen 3758
gen 3759
gen 3760
gen 3761
mp 1384 3631 3762
intro 3763
imp 1289 89
= 308 263
imp 3766 89
all 3767
imp 3768 89
= 308 6
imp 3770 89
all 3771
imp 3772 89
= 739 168
imp 3774 89
all 3775
imp 3776 89
imp 186 2861
imp 3777 3778
= 1817 17
imp 3780 89
all 3781
imp 3782 89
= 1817 5
imp 3784 89
all 3785
imp 3786 89
imp 108 3787
imp 3783 3788
all 3789
spec 125 168 1420
spec 3790 193 3791
spec 3779 341 3792
= 739 6
imp 3794 89
all 3795
imp 3796 89
imp 811 3797
spec 175 17 1420
spec 3798 1 3799
= 1285 112
imp 3801 89
all 3802
imp 3803 89
= 3116 1869
imp 3805 89
all 3806
imp 3807 89
+ 1874 263
= 17 3809
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
imp 3808 3814
imp 3815 89
imp 3816 89
imp 1963 3817
imp 3818 89
imp 3819 89
imp 262 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 2001 811
imp 3828 3829
imp 3804 3830
imp 2414 3831
= 1341 127
imp 3833 89
all 3834
imp 3835 89
= 739 1926
imp 3837 89
all 3838
imp 3839 89
+ 1931 127
= 17 3841
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
imp 3840 3846
imp 3847 89
imp 3848 89
imp 2509 3849
imp 3850 89
imp 3851 89
imp 262 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 2014 1533
imp 3861 89
imp 3862 89
imp 262 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 108
imp 3860 3872
imp 3836 3873
imp 2471 3874
all 3875
= 1622 112
imp 3877 89
all 3878
imp 3879 89
= 169 1306
imp 3881 89
all 3882
imp 3883 89
imp 3884 1729
all 3885
all 3886
* 2530 5
s 3888
= 739 3889
imp 3890 89
all 3891
imp 3892 89
* 1 3889
+ 3894 127
= 17 3895
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
imp 3893 3900
imp 3901 89
imp 3902 89
imp 3887 3903
imp 3904 89
imp 3905 89
imp 262 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 2580
imp 3880 3915
imp 2529 3916
all 3917
all 3918
spec 2624 112 2625
spec 3919 5 3920
spec 3876 17 3921
spec 3832 1 3922
mp 2410 3923 2648
= 1817 6
imp 3925 89
all 3926
imp 3927 89
imp 3928 1697
spec 462 112 1420
spec 3929 5 3930
subst 3787 127 6 2657 1420
mp 3777 3931 3932
mp 2099 3924 3933
mp 2376 3934 1420
mp 1336 3935 1420
mp 121 3800 3936
mp 3773 3793 3937
mp 1340 3938 1420
intro 3939
mp 1345 3940 2733
intro 3941
mp 1340 3942 2741
intro 3943
mp 1348 3944 2749
intro 3945
mp 1336 3946 2757
intro 3947
mp 1351 3948 2765
intro 3949
mp 1305 3950 2773
intro 3951
mp 1354 3952 1420
mp 3769 1420 3953
intro 3954
gen 3955
mp 1356 1420 3956
intro 3957
dne 3958
mp 693 1420 3959
intro 3960
gen 3961
mp 1359 2320 3962
intro 3963
dne 3964
intro 3965
imp 2139 89
imp 3967 1340
spec 221 127 1420
spec 3968 51 3969
mp 3765 3970 1420
mp 1300 3966 3971
mp 340 1420 3972
intro 3973
= 169 17
imp 3975 89
all 3976
imp 3977 89
spec 181 5 1420
imp 811 1810
imp 3661 3980
spec 2864 17 2866
spec 3981 5 3982
mp 896 3983 1420
= 1 112
imp 2274 191
imp 1289 3986
imp 2305 191
imp 245 3988
all 3989
spec 1279 127 1420
spec 3990 112 3991
spec 3987 17 3992
mp 1295 3993 1420
mp 1368 3994 1420
refl 17
law 3996
subst 3985 17 0 3995 3997
spec 97 5 1420
subst 467 0 17 3998 3999
mp 117 3984 4000
mp 3978 3979 4001
intro 4002
dne 4003
mp 340 1420 4004
intro 4005
mp 2245 3974 4006
intro 4007
dne 4008
mp 340 1420 4009
intro 4010
imp 1555 3986
imp 1626 3988
all 4013
spec 1283 127 1420
spec 4014 112 4015
spec 4012 17 4016
mp 1289 4017 1420
mp 1368 4018 1420
subst 3985 17 0 4019 3997
subst 467 0 17 4020 3999
mp 117 3984 4021
mp 3978 3979 4022
intro 4023
dne 4024
mp 340 1420 4025
intro 4026
mp 3765 4011 4027
intro 4028
dne 4029
intro 4030
intro 4031
intro 4032
gen 4033
gen 4034
gen 4035
gen 4036
gen 4037
mp 1376 3764 4038
intro 4039
mp 241 1420 1420
intro 4041
intro 4042
mp 368 1420 4043
intro 4044
dne 4045
mp 240 4046 1420
intro 4047
intro 4048
gen 4049
gen 4050
gen 4051
mp 1284 4040 4052
intro 4053
mp 366 1420 1420
intro 4055
intro 4056
mp 368 1420 4057
intro 4058
dne 4059
mp 246 1420 1420
intro 4061
intro 4062
mp 365 4060 4063
intro 4064
dne 4065
mp 245 4066 1420
intro 4067
intro 4068
gen 4069
gen 4070
gen 4071
mp 1280 4054 4072
intro 4073
= 448 5
imp 4075 89
all 4076
imp 4077 89
imp 192 121
imp 4078 4079
spec 394 5 1420
spec 4080 1 4081
= 1285 127
imp 4083 89
all 4084
imp 4085 89
= 1817 1869
imp 4087 89
all 4088
imp 4089 89
+ 1874 341
= 17 4091
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
imp 4090 4096
imp 4097 89
imp 4098 89
imp 1866 4099
imp 4100 89
imp 4101 89
imp 262 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 3111 4078
imp 4110 4111
imp 4086 4112
= 1341 341
imp 4114 89
all 4115
imp 4116 89
imp 1923 3849
imp 4118 89
imp 4119 89
imp 262 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 3170 391
imp 4128 4129
imp 4117 4130
all 4131
imp 3884 1577
all 4133
all 4134
imp 4135 3903
imp 4136 89
imp 4137 89
imp 262 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 2001 391
imp 4146 4147
imp 3880 4148
all 4149
all 4150
imp 2039 391
imp 2025 4152
imp 132 4153
all 4154
all 4155
all 4156
spec 1256 127 1420
spec 4157 112 4158
spec 4151 17 4159
spec 4132 5 4160
spec 4113 1 4161
mp 132 4162 1420
mp 1235 4163 1420
mp 1249 4164 1420
mp 391 4082 4165
= 0 1
imp 4167 89
imp 380 4168
spec 189 0 1420
spec 4169 1 4170
imp 3111 380
mp 1266 2807 1420
spec 2806 17 4173
spec 4172 1 4174
mp 1249 4175 1420
mp 380 4171 4176
= 1 5
refl 1
law 4179
subst 4178 1 0 1420 4180
mp 4167 4177 4181
intro 4182
mp 192 4166 4183
intro 4184
intro 4185
intro 4186
intro 4187
gen 4188
gen 4189
gen 4190
gen 4191
gen 4192
mp 1275 4074 4193
intro 4194
imp 1062 380
all 4196
imp 1259 4197
all 4198
imp 1034 380
all 4200
ind 1259
imp 399 929
all 4203
all 4204
imp 4205 1023
imp 4206 89
imp 4207 89
imp 262 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 1035
spec 1037 5 1420
spec 4217 1 4218
mp 1034 4219 1420
subst 4178 1 51 4220 4180
spec 92 51 1420
subst 380 51 1 4221 4222
intro 4223
gen 4224
mp 4201 4202 4225
imp 2418 1082
all 4227
all 4228
= 308 2427
imp 4230 89
all 4231
imp 4232 89
+ 2432 112
= 17 4234
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
imp 4233 4239
imp 4240 89
imp 4241 89
imp 4229 4242
imp 4243 89
imp 4244 89
imp 262 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
= 5 3374
imp 4254 89
imp 1544 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4253 4260
imp 948 303
all 4262
all 4263
imp 4264 1051
imp 4265 89
imp 4266 89
imp 262 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
= 5 3022
imp 4276 89
imp 2071 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4275 4282
all 4283
spec 1123 17 1420
spec 4284 5 4285
spec 4261 1 4286
mp 1062 4287 1420
= 1 17
mp 1114 1420 1420
intro 4290
intro 4291
mp 1116 1420 4292
intro 4293
dne 4294
refl 5
law 4296
subst 4289 5 1113 4295 4297
spec 446 1 1420
spec 445 112 4299
imp 1544 380
spec 4301 1 1420
mp 1112 1420 1420
intro 4303
intro 4304
mp 1116 1420 4305
intro 4306
dne 4307
mp 1112 4302 4308
mp 380 4300 4309
mp 546 4310 1420
subst 380 1113 5 4298 4311
mp 439 1420 4312
intro 4313
gen 4314
mp 1119 4288 4315
intro 4316
dne 4317
intro 4318
gen 4319
intro 4320
gen 4321
mp 4199 4226 4322
intro 4323
gen 4324
mp 1262 4195 4325
intro 4326
imp 1336 89
all 4328
imp 1591 89
all 4330
imp 4331 89
spec 990 341 1420
spec 4332 1 4333
= 3373 112
imp 4335 89
all 4336
imp 4337 89
= 3021 5
imp 4339 89
all 4340
imp 4341 89
imp 3159 4099
imp 4343 89
imp 4344 89
imp 262 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
s 2948
+ 4354 1
= 4355 1869
imp 4356 89
all 4357
imp 4358 89
+ 1874 2948
= 17 4360
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 4359 4365
imp 4366 89
imp 4367 89
imp 3159 4368
imp 4369 89
imp 4370 89
imp 262 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 1920 1577
all 4380
all 4381
* 700 127
s 4383
+ 4384 1
= 4385 1926
imp 4386 89
all 4387
imp 4388 89
+ 1931 4383
= 17 4390
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
imp 4389 4395
imp 4396 89
imp 4397 89
imp 4382 4398
imp 4399 89
imp 4400 89
imp 262 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4382 1940
imp 4410 89
imp 4411 89
imp 262 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
= 2974 1
imp 4420 4421
imp 4409 4422
imp 3884 1648
all 4424
all 4425
imp 4426 3903
imp 4427 89
imp 4428 89
imp 262 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
= 308 3889
imp 4438 89
all 4439
imp 4440 89
+ 3894 112
= 17 4442
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
imp 4441 4447
imp 4448 89
imp 4449 89
imp 4426 4450
imp 4451 89
imp 4452 89
imp 262 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 4461 104
imp 4437 4462
all 4463
imp 2568 1137
imp 4465 89
imp 4466 89
imp 262 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 2579 104
imp 4475 4476
all 4477
all 4478
spec 1153 263 1420
spec 4479 127 4480
spec 4464 448 4481
spec 4423 17 4482
imp 693 1577
all 4484
all 4485
s 3325
= 4385 4487
imp 4488 89
all 4489
imp 4490 89
* 1 4487
+ 4492 4383
= 17 4493
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 4491 4498
imp 4499 89
imp 4500 89
imp 4486 4501
imp 4502 89
imp 4503 89
imp 262 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
+ 1306 700
= 169 4513
imp 4514 89
all 4515
imp 4516 89
imp 4517 1577
all 4518
all 4519
* 700 112
s 4521
+ 4522 1
+ 283 341
s 4524
* 4525 5
s 4526
= 4523 4527
imp 4528 89
all 4529
imp 4530 89
* 1 4527
+ 4532 4521
= 17 4533
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
imp 4531 4538
imp 4539 89
imp 4540 89
imp 4520 4541
imp 4542 89
imp 4543 89
imp 262 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 2001 4552
+ 1561 263
= 169 4554
imp 4555 89
all 4556
imp 4557 89
imp 4558 1648
all 4559
all 4560
* 847 112
s 4562
+ 4563 1
+ 1428 127
s 4565
* 4566 5
s 4567
= 4564 4568
imp 4569 89
all 4570
imp 4571 89
* 1 4568
+ 4573 4562
= 17 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 4572 4579
imp 4580 89
imp 4581 89
imp 4561 4582
imp 4583 89
imp 4584 89
imp 262 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 1662 4593
all 4594
= 3116 1926
imp 4596 89
all 4597
imp 4598 89
+ 1931 263
= 17 4600
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
imp 4599 4605
imp 4606 89
imp 4607 89
imp 1923 4608
imp 4609 89
imp 4610 89
imp 262 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4135 4450
imp 4620 89
imp 4621 89
imp 262 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
+ 1632 263
= 169 4631
imp 4632 89
all 4633
imp 4634 89
imp 4635 1729
all 4636
all 4637
+ 1306 127
s 4639
* 4640 5
s 4641
= 1165 4642
imp 4643 89
all 4644
imp 4645 89
* 1 4642
+ 4647 1163
= 17 4648
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
imp 4646 4653
imp 4654 89
imp 4655 89
imp 4638 4656
imp 4657 89
imp 4658 89
imp 262 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 1743 4667
all 4668
all 4669
imp 4630 4670
imp 1159 2168
all 4672
all 4673
imp 4674 1183
imp 4675 89
imp 4676 89
imp 262 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 2182 4685
all 4686
all 4687
imp 1662 4688
all 4689
spec 1200 263 1420
spec 4690 341 4691
spec 4671 112 4692
mp 4619 4693 1420
spec 4595 5 4694
spec 4553 1 4695
mp 1336 4696 1420
subst 4512 657 127 1420 4697
mp 4379 4483 4698
mp 4353 4699 1420
= 448 448
= 3373 2974
imp 4702 89
spec 4703 1 1420
refl 448
law 4705
mp 4701 4704 4706
intro 4707
subst 4342 448 17 4700 4708
mp 4338 1420 4709
intro 4710
gen 4711
mp 4329 4334 4712
intro 4713
dne 4714
mp 452 1420 4715
intro 4716
gen 4717
mp 131 1420 4718
intro 4719
dne 4720
intro 4721
intro 4722
intro 4723
gen 4724
gen 4725
gen 4726
gen 4727
gen 4728
mp 1257 4327 4729
intro 4730
+ 847 944
= 169 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 303
all 4737
all 4738
+ 263 309
s 4740
* 4741 5
s 4742
= 1165 4743
imp 4744 89
all 4745
imp 4746 89
* 1 4743
+ 4748 1163
= 17 4749
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
imp 4747 4754
imp 4755 89
imp 4756 89
imp 4739 4757
imp 4758 89
imp 4759 89
imp 262 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4275 4768
all 4769
imp 1196 4770
all 4771
imp 399 1082
all 4773
all 4774
imp 4775 1023
imp 4776 89
imp 4777 89
imp 262 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
+ 700 0
= 169 4787
imp 4788 89
all 4789
imp 4790 89
imp 4791 1082
all 4792
all 4793
* 127 112
s 4795
+ 4796 1
+ 341 0
s 4798
* 4799 5
s 4800
= 4797 4801
imp 4802 89
all 4803
imp 4804 89
* 1 4801
+ 4806 4795
= 17 4807
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
imp 4805 4812
imp 4813 89
imp 4814 89
imp 4794 4815
imp 4816 89
imp 4817 89
imp 262 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4786 4826
all 4827
ind 1196
+ 847 0
= 169 4830
imp 4831 89
all 4832
imp 4833 89
imp 4834 303
all 4835
all 4836
+ 263 0
s 4838
* 4839 5
s 4840
= 308 4841
imp 4842 89
all 4843
imp 4844 89
* 1 4841
+ 4846 112
= 17 4847
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
imp 4845 4852
imp 4853 89
imp 4854 89
imp 4837 4855
imp 4856 89
imp 4857 89
imp 262 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
= 1 69
= 70 17
imp 399 303
all 4869
all 4870
imp 4871 1023
imp 4872 89
imp 4873 89
imp 262 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 1035
spec 1037 112 1420
spec 4883 1 4884
mp 4786 4885 1420
subst 4178 1 51 4886 4180
spec 53 5 1420
subst 4868 51 1 4887 4888
refl 59
law 4890
subst 4867 59 5 4889 4891
imp 693 303
all 4893
all 4894
= 1817 4487
imp 4896 89
all 4897
imp 4898 89
+ 4492 341
= 17 4900
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
imp 4899 4905
imp 4906 89
imp 4907 89
imp 4895 4908
imp 4909 89
imp 4910 89
imp 262 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
= 1 3556
add0 17
law 4921
refl 2912
law 4923
subst 4920 2912 17 4922 4924
subst 4919 17 2912 4925 1420
subst 4866 5 59 4892 4926
intro 4927
gen 4928
mp 4828 4829 4929
imp 2418 1444
all 4931
all 4932
imp 4933 4242
imp 4934 89
imp 4935 89
imp 262 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 1905 1533
imp 4945 89
imp 4946 89
imp 262 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
= 5 2361
imp 4956 89
imp 4955 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4944 4962
imp 2379 1051
imp 4964 89
imp 4965 89
imp 262 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
* 1 700
= 5 4975
imp 4976 89
imp 2001 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4974 4982
all 4983
spec 1123 127 1420
spec 4984 5 4985
spec 4963 1 4986
mp 4275 4987 1420
+ 283 1867
= 169 4989
imp 4990 89
all 4991
imp 4992 89
imp 4993 1444
all 4994
all 4995
+ 700 740
s 4997
* 4998 5
s 4999
= 3313 5000
imp 5001 89
all 5002
imp 5003 89
* 1 5000
+ 5005 3311
= 17 5006
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
imp 5004 5011
imp 5012 89
imp 5013 89
imp 4996 5014
imp 5015 89
imp 5016 89
imp 262 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
+ 1428 1924
= 169 5026
imp 5027 89
all 5028
imp 5029 89
imp 5030 1322
all 5031
all 5032
s 4732
* 5034 5
s 5035
= 308 5036
imp 5037 89
all 5038
imp 5039 89
* 1 5036
+ 5041 112
= 17 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 5040 5047
imp 5048 89
imp 5049 89
imp 5033 5050
imp 5051 89
imp 5052 89
imp 262 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
* 448 341
* 2974 263
= 5063 1
* 112 3022
* 127 992
= 5066 3373
subst 4289 5 3022 1420 4297
refl 5065
law 5069
subst 5067 3022 5 5068 5070
* 1 952
= 1 5066
= 5066 1
* 1113 341
* 2865 1
* 5 3373
= 5076 5077
spec 86 1 1420
spec 85 112 5079
spec 5078 341 5080
= 5063 2361
spec 3375 1 3376
refl 5062
law 5084
subst 5082 448 1113 5083 5085
= 1 5063
* 2974 1
* 127 59
= 5088 5089
* 3598 1
* 341 59
= 5091 5092
all 5093
spec 86 112 1420
spec 5094 1 5095
spec 5090 341 5096
subst 5087 5062 5065 5097 5085
subst 5074 5062 5075 5086 5098
subst 5074 5075 5072 5081 5099
subst 5073 5065 5072 5100 5070
subst 5064 5075 5072 5081 5086
subst 5064 5072 5065 5101 5102
subst 5064 5065 148 5071 5103
imp 693 1322
all 5105
all 5106
* 4383 283
s 5108
+ 5109 1
= 5110 4487
imp 5111 89
all 5112
imp 5113 89
+ 4492 5108
= 17 5115
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
imp 5114 5120
imp 5121 89
imp 5122 89
imp 5107 5123
imp 5124 89
imp 5125 89
imp 262 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
s 133
+ 127 168
+ 341 112
s 5137
= 5138 1
+ 17 127
+ 51 5140
+ 341 307
= 1 5142
= 5142 1
+ 51 17
+ 127 5145
+ 341 3514
= 5147 1
+ 51 133
+ 51 5137
= 5150 376
+ 1 341
= 1285 5152
spec 15 127 1420
spec 5153 17 5154
refl 5149
law 5156
subst 5151 133 5140 5155 5157
+ 341 376
+ 51 1285
= 5159 5160
+ 263 8
+ 5 1341
= 5162 5163
all 5164
spec 34 127 1420
spec 5165 51 5166
spec 5161 17 5167
subst 5148 5149 5141 5158 5168
= 5142 1285
= 307 1
+ 1 112
= 113 5172
spec 15 17 1420
spec 5173 51 5174
= 1 3548
= 3548 1
= 3557 193
refl 2913
law 5179
subst 5178 2912 17 4922 5180
addS 17 0
law 5182
subst 5177 2913 168 5181 5183
refl 2907
law 5185
subst 5176 2907 168 5184 5186
subst 5171 2907 5145 5175 5187
refl 5136
law 5189
subst 5170 168 5145 5188 5190
subst 5144 5146 5141 5169 5191
subst 5143 5136 5141 5192 5190
+ 5140 51
+ 112 341
+ 5195 51
= 5196 1
+ 17 3516
+ 112 376
+ 51 113
= 5199 5200
+ 127 8
+ 5 128
= 5202 5203
all 5204
spec 34 17 1420
spec 5205 51 5206
spec 5201 127 5207
+ 17 3553
+ 341 51
+ 112 5210
= 5211 113
spec 5153 51 5154
refl 5209
law 5214
subst 5212 3553 3516 5213 5215
+ 5195 1
+ 112 1285
= 5217 5218
+ 127 5
+ 5220 1
= 5221 5202
all 5222
spec 23 17 1420
spec 5223 127 5224
spec 5219 51 5225
subst 5197 5209 5198 5216 5226
subst 5197 5198 5141 5208 5227
s 5140
= 1 5196
+ 5140 0
s 5231
+ 5195 0
s 5233
= 5234 193
add0 5140
law 5236
refl 5232
law 5238
subst 5235 5231 5140 5237 5239
addS 5140 0
law 5241
subst 5197 5232 5229 5240 5242
refl 5194
law 5244
subst 5230 5194 5229 5243 5245
= 5138 193
refl 5135
law 5248
subst 5247 133 5140 5155 5249
subst 5139 5229 5194 5246 5250
subst 5139 5194 5141 5228 5251
subst 5139 5141 5136 5193 5252
+ 283 700
= 169 5254
imp 5255 89
all 5256
imp 5257 89
imp 5258 1444
all 5259
all 5260
+ 700 341
s 5262
* 5263 5
s 5264
= 4355 5265
imp 5266 89
all 5267
imp 5268 89
* 1 5265
+ 5270 2948
= 17 5271
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 5269 5276
imp 5277 89
imp 5278 89
imp 5261 5279
imp 5280 89
imp 5281 89
imp 262 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
+ 1428 847
= 169 5291
imp 5292 89
all 5293
imp 5294 89
imp 5295 1322
all 5296
all 5297
s 1155
* 5299 5
s 5300
= 308 5301
imp 5302 89
all 5303
imp 5304 89
* 1 5301
+ 5306 112
= 17 5307
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
imp 5305 5312
imp 5313 89
imp 5314 89
imp 5298 5315
imp 5316 89
imp 5317 89
imp 262 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
s 5291
= 169 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 1322
all 5332
all 5333
s 5299
* 5335 5
s 5336
= 2382 5337
imp 5338 89
all 5339
imp 5340 89
* 1 5337
+ 5342 2380
= 17 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 5341 5348
imp 5349 89
imp 5350 89
imp 5334 5351
imp 5352 89
imp 5353 89
imp 262 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 5326 5362
imp 948 1577
all 5364
all 5365
= 2662 957
imp 5367 89
all 5368
imp 5369 89
+ 962 2660
= 17 5371
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 5370 5376
imp 5377 89
imp 5378 89
imp 5366 5379
imp 5380 89
imp 5381 89
imp 262 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 1591 5390
all 5391
spec 985 341 1420
spec 5392 133 5393
spec 5363 448 5394
= 4523 5301
imp 5396 89
all 5397
imp 5398 89
+ 5306 4521
= 17 5400
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
imp 5399 5405
imp 5406 89
imp 5407 89
imp 5298 5408
imp 5409 89
imp 5410 89
imp 262 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 4955 5419
spec 5420 1 1420
mp 2071 5421 1420
mp 5290 5395 5422
subst 5134 5135 5136 5253 5423
subst 5061 5062 148 5104 5424
intro 5425
mp 4276 1420 1420
intro 5427
intro 5428
mp 4278 1420 5429
intro 5430
dne 5431
mp 4276 5426 5432
intro 5433
mp 2071 1420 1420
intro 5435
intro 5436
mp 4278 1420 5437
intro 5438
dne 5439
mp 2071 5434 5440
intro 5441
mp 4279 5442 1420
mp 5025 1420 5443
intro 5444
gen 5445
mp 4281 4988 5446
intro 5447
dne 5448
intro 5449
gen 5450
intro 5451
gen 5452
mp 4772 4930 5453
intro 5454
gen 5455
gen 5456
gen 5457
mp 1201 4731 5458
intro 5459
= 739 2427
imp 5461 89
all 5462
imp 5463 89
+ 2432 127
= 17 5465
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
imp 5464 5470
imp 5471 89
imp 5472 89
imp 4229 5473
imp 5474 89
imp 5475 89
imp 262 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 4253 104
imp 5484 5485
all 5486
all 5487
imp 1152 5488
all 5489
= 739 249
imp 5491 89
all 5492
imp 5493 89
+ 254 127
= 17 5495
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
imp 5494 5500
imp 5501 89
imp 5502 89
imp 4205 5503
imp 5504 89
imp 5505 89
imp 262 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 4216 104
imp 5514 5515
all 5516
all 5517
ind 1152
= 17 1
imp 4786 1035
spec 1037 17 1420
spec 5521 1 5522
mp 4216 5523 1420
subst 4178 1 51 5524 4180
spec 5521 5 5522
mp 5514 5526 1420
subst 5520 51 1 5525 5527
intro 5528
intro 5529
gen 5530
gen 5531
mp 5518 5519 5532
= 17 3374
imp 5534 89
imp 1544 5535
imp 5536 89
imp 5537 89
all 5538
= 308 2481
imp 5540 89
all 5541
imp 5542 89
+ 2486 112
= 17 5544
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
imp 5543 5549
imp 5550 89
imp 5551 89
imp 3032 5552
imp 5553 89
imp 5554 89
imp 262 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 1894 4277
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5563 5568
imp 948 1444
all 5570
all 5571
imp 5572 1051
imp 5573 89
imp 5574 89
imp 262 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 1066 1322
all 5584
all 5585
imp 5586 1101
imp 5587 89
imp 5588 89
imp 262 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 4957
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5583 5602
all 5603
spec 1123 112 1420
spec 5604 17 5605
spec 5569 5 5606
mp 5484 5607 1420
= 17 3022
imp 5609 89
imp 1894 5610
imp 5611 89
imp 5612 89
all 5613
imp 3032 2495
imp 5615 89
imp 5616 89
imp 262 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
= 308 2540
imp 5626 89
all 5627
imp 5628 89
+ 2545 112
= 17 5630
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
imp 5629 5635
imp 5636 89
imp 5637 89
imp 3070 5638
imp 5639 89
imp 5640 89
imp 262 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 1951 4957
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 5649 5654
spec 4984 112 4985
spec 5655 5 5656
mp 5625 5657 1420
= 112 17
= 127 1
* 17 263
= 5661 1
mp 5609 1420 1420
intro 5663
intro 5664
mp 5611 1420 5665
intro 5666
dne 5667
subst 3985 17 3022 5668 3997
= 5661 2361
imp 1866 1976
imp 5671 89
imp 5672 89
imp 262 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
= 1817 1926
imp 5682 89
all 5683
imp 5684 89
+ 1931 341
= 17 5686
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 5685 5691
imp 5692 89
imp 5693 89
imp 1923 5694
imp 5695 89
imp 5696 89
imp 262 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 1951 5520
imp 5705 5706
imp 4630 104
imp 4146 5708
all 5709
spec 5710 5 1420
spec 5707 1 5711
= 112 342
imp 5713 89
imp 5681 5714
mp 5681 1420 1420
intro 5716
intro 5717
mp 5715 1420 5718
intro 5719
dne 5720
mp 5681 5712 5721
mp 1894 1420 1420
intro 5723
intro 5724
mp 5611 1420 5725
intro 5726
dne 5727
mp 1894 5722 5728
refl 342
law 5730
subst 5670 5 1 5729 5731
subst 5662 3022 17 5669 5732
mp 5713 1420 1420
intro 5734
intro 5735
mp 5715 1420 5736
intro 5737
dne 5738
subst 5660 342 17 5733 5739
mp 5659 1420 5740
intro 5741
gen 5742
mp 5614 5658 5743
intro 5744
dne 5745
mp 37 1420 5746
intro 5747
gen 5748
mp 5539 5608 5749
intro 5750
dne 5751
intro 5752
intro 5753
gen 5754
gen 5755
intro 5756
gen 5757
mp 5490 5533 5758
gen 5759
mp 1154 5460 5760
intro 5761
imp 5539 89
= 112 3022
imp 5764 89
imp 1894 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
* 740 17
s 5771
= 7 5772
imp 5773 89
all 5774
imp 5775 89
* 1 5772
+ 5777 5
= 112 5778
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
imp 5776 5783
imp 5784 89
imp 5785 89
all 5786
= 341 275
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
imp 273 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
all 5797
spec 522 5 1420
spec 5798 1 5799
spec 520 112 5800
= 127 2361
imp 5802 89
imp 1951 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
spec 5806 1 1420
= 127 255
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
imp 253 5814
imp 5815 89
= 263 275
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
imp 273 5821
imp 5822 89
= 263 295
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
imp 293 5828
imp 5829 89
imp 5823 5830
imp 1205 5831
all 5832
all 5833
= 169 1210
imp 5835 89
all 5836
imp 5837 89
+ 1215 17
= 127 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
imp 5838 5844
imp 5845 89
imp 5846 89
imp 5834 5847
imp 5848 89
imp 5849 89
imp 5816 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
spec 1892 17 1420
= 228 2870
imp 5857 89
all 5858
imp 5859 89
* 1 2870
+ 5861 51
= 112 5862
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
imp 5860 5867
imp 5868 89
* 287 127
s 5870
= 1069 5871
imp 5872 89
all 5873
imp 5874 89
* 1 5871
+ 5876 1067
= 341 5877
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
imp 5875 5882
imp 5883 89
imp 903 5884
imp 1066 5885
all 5886
all 5887
imp 5888 5786
imp 5889 89
imp 5890 89
imp 5869 5891
imp 5892 89
spec 5853 5 1420
mp 5869 1420 1420
= 308 1924
imp 5896 89
all 5897
imp 5898 89
= 7 566
imp 5900 89
all 5901
imp 5902 89
* 1 566
+ 5904 5
= 263 5905
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
imp 5903 5910
imp 5911 89
s 307
* 5913 341
s 5914
= 286 5915
imp 5916 89
all 5917
imp 5918 89
* 1 5915
+ 5920 284
= 263 5921
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
imp 5919 5926
imp 5927 89
imp 5912 5928
imp 5899 5929
* 287 263
s 5931
= 1431 5932
imp 5933 89
all 5934
imp 5935 89
* 1 5932
+ 5937 1429
= 700 5938
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
imp 5936 5943
imp 5944 89
imp 709 5945
imp 2534 5946
all 5947
spec 5948 5 1420
spec 5930 1 5949
= 1622 1867
imp 5951 89
all 5952
imp 5953 89
= 308 847
imp 5955 89
all 5956
imp 5957 89
imp 2357 1810
imp 5958 5959
spec 2864 263 2866
spec 5960 944 5961
mp 1066 5962 1420
spec 102 263 1420
mp 5954 5963 5964
mp 2418 5950 5965
mp 903 5966 1420
intro 5967
intro 5968
gen 5969
gen 5970
mp 5888 1420 5971
mp 5785 5972 1420
intro 5973
mp 5890 5895 5974
intro 5975
mp 5893 5894 5976
intro 5977
mp 5855 5856 5978
intro 5979
mp 1894 1420 5980
* 2425 17
s 5982
= 994 5983
imp 5984 89
all 5985
imp 5986 89
* 1 5983
+ 5988 992
= 112 5989
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
imp 5987 5994
imp 5995 89
= 739 5983
imp 5997 89
all 5998
imp 5999 89
+ 5988 127
= 112 6001
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
imp 6000 6006
imp 6007 89
* 2479 112
s 6009
= 1817 6010
imp 6011 89
all 6012
imp 6013 89
* 1 6010
+ 6015 341
= 127 6016
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
imp 6014 6021
imp 6022 89
= 7 6010
imp 6024 89
all 6025
imp 6026 89
+ 6015 5
= 127 6028
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 6027 6033
imp 6034 89
imp 6035 5660
imp 6023 6036
* 2538 127
s 6038
= 169 6039
imp 6040 89
all 6041
imp 6042 89
* 1 6039
+ 6044 17
= 341 6045
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
imp 6043 6050
imp 6051 89
= 7 6039
imp 6053 89
all 6054
imp 6055 89
+ 6044 5
= 341 6057
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
imp 6056 6062
imp 6063 89
imp 6064 104
imp 6052 6065
all 6066
= 169 566
imp 6068 89
all 6069
imp 6070 89
+ 5904 17
= 263 6072
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
imp 6071 6077
imp 6078 89
imp 5912 104
imp 6079 6080
all 6081
all 6082
= 700 644
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
imp 642 6088
imp 6089 89
= 700 793
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
imp 792 6095
imp 6096 89
imp 6097 104
imp 6090 6098
all 6099
all 6100
all 6101
spec 806 17 1420
spec 6102 5 6103
spec 6083 309 6104
spec 6067 112 6105
spec 6037 3022 6106
mp 6008 6107 1420
= 1817 740
imp 6109 89
all 6110
imp 6111 89
= 3116 944
imp 6113 89
all 6114
imp 6115 89
* 944 112
s 6117
= 7 6118
imp 6119 89
all 6120
imp 6121 89
* 1 6118
+ 6123 5
= 127 6124
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
imp 6122 6129
imp 6130 89
= 916 6010
imp 6132 89
all 6133
imp 6134 89
+ 6015 914
= 127 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 6135 6141
imp 6142 89
imp 6131 6143
imp 6116 6144
imp 2418 5885
all 6146
spec 6147 127 1420
spec 6145 1 6148
spec 92 309 1420
mp 6112 6149 6150
mp 5785 6151 1420
mp 5996 6108 6152
mp 5764 5981 6153
intro 6154
mp 5767 5809 6155
intro 6156
mp 5808 1420 6157
intro 6158
gen 6159
mp 5787 5801 6160
intro 6161
dne 6162
intro 6163
mp 1050 1420 1420
intro 6165
intro 6166
mp 1052 1420 6167
intro 6168
dne 6169
mp 1050 6164 6170
intro 6171
mp 951 1420 1420
intro 6173
intro 6174
mp 1052 1420 6175
intro 6176
dne 6177
mp 951 6172 6178
intro 6179
mp 1053 1420 1420
intro 6181
intro 6182
mp 1055 1420 6183
intro 6184
dne 6185
mp 1053 6180 6186
intro 6187
mp 262 1420 1420
intro 6189
intro 6190
mp 1055 1420 6191
intro 6192
dne 6193
mp 262 6188 6194
intro 6195
mp 1056 6196 1420
mp 5770 1420 6197
intro 6198
gen 6199
mp 1058 1420 6200
intro 6201
dne 6202
mp 5763 1420 6203
intro 6204
gen 6205
mp 1061 1420 6206
intro 6207
dne 6208
intro 6209
gen 6210
gen 6211
gen 6212
mp 1124 5762 6213
intro 6214
= 5 51
= 17 51
= 739 2870
imp 6218 89
all 6219
imp 6220 89
+ 5861 127
= 112 6222
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
imp 6221 6227
imp 6228 89
= 7 2870
imp 6230 89
all 6231
imp 6232 89
+ 5861 5
= 112 6234
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
imp 6233 6239
imp 6240 89
= 112 1
imp 6241 6242
imp 6229 6243
= 169 2881
imp 6245 89
all 6246
imp 6247 89
* 1 2881
+ 6249 17
= 127 6250
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
imp 6248 6255
imp 6256 89
= 7 2881
imp 6258 89
all 6259
imp 6260 89
+ 6249 5
= 127 6262
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 6261 6267
imp 6268 89
imp 6269 104
imp 6257 6270
all 6271
= 263 644
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
imp 642 6277
imp 6278 89
= 263 793
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
imp 792 6284
imp 6285 89
imp 6286 104
imp 6279 6287
all 6288
all 6289
all 6290
spec 806 5 1420
spec 6291 1 6292
spec 804 0 6293
spec 6272 17 6294
spec 6244 51 6295
mp 1022 6296 1420
mp 262 6297 1420
intro 6298
mp 1022 1420 1420
intro 6300
intro 6301
mp 1024 1420 6302
intro 6303
dne 6304
mp 1022 6299 6305
intro 6306
mp 1010 1420 1420
intro 6308
intro 6309
mp 1024 1420 6310
intro 6311
dne 6312
mp 1010 6307 6313
intro 6314
mp 1025 1420 1420
intro 6316
intro 6317
mp 1027 1420 6318
intro 6319
dne 6320
mp 1025 6315 6321
intro 6322
mp 1027 1420 6191
intro 6324
dne 6325
mp 262 6323 6326
intro 6327
mp 1028 6328 1420
mp 6217 1420 6329
intro 6330
gen 6331
mp 1030 1420 6332
intro 6333
dne 6334
mp 6216 1420 6335
intro 6336
gen 6337
mp 1033 1420 6338
intro 6339
dne 6340
intro 6341
gen 6342
gen 6343
mp 1038 6215 6344
intro 6345
imp 1062 89
all 6347
imp 6348 89
imp 989 6349
all 6350
imp 1034 89
all 6352
imp 6353 89
ind 989
spec 6352 51 1420
spec 429 1 1420
mp 429 6356 6357
intro 6358
mp 6354 6355 6359
imp 4253 89
all 6361
imp 6362 89
spec 6361 3545 1420
s 2842
+ 6365 1
= 6366 2427
imp 6367 89
all 6368
imp 6369 89
+ 2432 2842
= 17 6371
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 6370 6376
imp 6377 89
imp 6378 89
imp 4229 6379
imp 6380 89
imp 6381 89
imp 262 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 1112 6390
* 112 700
s 6392
+ 6393 1
= 6394 957
imp 6395 89
all 6396
imp 6397 89
+ 962 6392
= 17 6399
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 6398 6404
imp 6405 89
imp 6406 89
imp 4264 6407
imp 6408 89
imp 6409 89
imp 262 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
imp 336 6418
all 6419
spec 985 17 1420
spec 6420 5 6421
spec 6391 1 6422
mp 943 6423 1420
mp 982 6364 6424
intro 6425
mp 6363 1420 6426
intro 6427
gen 6428
mp 988 1420 6429
intro 6430
dne 6431
intro 6432
gen 6433
mp 6351 6360 6434
gen 6435
mp 991 6346 6436
intro 6437
* 127 263
s 6439
+ 6440 1
= 6441 2427
imp 6442 89
all 6443
imp 6444 89
+ 2432 6439
= 17 6446
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
imp 6445 6451
imp 6452 89
imp 6453 89
imp 4229 6454
imp 6455 89
imp 6456 89
imp 262 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
* 341 700
s 6466
+ 6467 1
= 6468 2481
imp 6469 89
all 6470
imp 6471 89
+ 2486 6466
= 17 6473
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
imp 6472 6478
imp 6479 89
imp 6480 89
imp 3032 6481
imp 6482 89
imp 6483 89
imp 262 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
= 7 563
imp 6493 89
all 6494
imp 6495 89
* 1 563
+ 6497 5
= 263 6498
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
imp 6496 6503
imp 6504 89
imp 6505 282
imp 2475 6506
all 6507
all 6508
imp 6509 89
imp 6480 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
all 6516
imp 709 282
imp 2534 6518
all 6519
all 6520
imp 6521 89
imp 5637 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
= 283 849
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
imp 846 6535
imp 6536 89
imp 6537 282
imp 267 6538
all 6539
all 6540
imp 6541 89
imp 324 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
all 6550
all 6551
spec 872 5 1420
spec 6552 1 6553
spec 870 307 6554
spec 6530 3365 6555
* 263 847
s 6557
+ 6558 1
= 6559 2540
imp 6560 89
all 6561
imp 6562 89
+ 2545 6557
= 17 6564
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
imp 6563 6569
imp 6570 89
imp 6571 89
imp 3070 6572
imp 6573 89
imp 6574 89
imp 262 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
* 700 283
s 6584
+ 6585 1
= 6586 3131
imp 6587 89
all 6588
imp 6589 89
+ 3136 6584
= 17 6591
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
imp 6590 6596
imp 6597 89
imp 6598 89
imp 3128 6599
imp 6600 89
imp 6601 89
imp 262 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
= 112 255
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
imp 253 6615
imp 6616 89
= 341 1436
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
imp 1435 6622
imp 6623 89
imp 5794 6624
imp 2534 6625
all 6626
all 6627
= 112 6564
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 6563 6633
imp 6634 89
imp 6635 89
imp 6628 6636
imp 6637 89
imp 6638 89
imp 6617 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
spec 6608 5 1420
spec 6642 1 1420
= 228 2881
imp 6647 89
all 6648
imp 6649 89
+ 6249 51
= 127 6651
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
imp 6650 6656
imp 6657 89
= 376 944
imp 6659 89
all 6660
imp 6661 89
= 376 1867
imp 6663 89
all 6664
imp 6665 89
= 7 2961
imp 6667 89
all 6668
imp 6669 89
* 1 2961
+ 6671 5
= 341 6672
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
imp 6670 6677
imp 6678 89
imp 6679 6241
imp 6666 6680
spec 6508 0 1420
spec 6681 51 6682
spec 434 341 1420
mp 6662 6683 6684
mp 6658 6685 1420
mp 262 1420 6686
= 5 700
imp 6688 89
* 287 341
s 6690
= 286 6691
imp 6692 89
all 6693
imp 6694 89
* 1 6691
+ 6696 284
= 263 6697
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
imp 6695 6702
imp 6703 89
+ 287 1
= 6705 1924
imp 6706 89
all 6707
imp 6708 89
+ 5913 1
= 6710 2530
imp 6711 89
all 6712
imp 6713 89
* 5913 263
s 6715
= 7 6716
imp 6717 89
all 6718
imp 6719 89
* 1 6716
+ 6721 5
= 700 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
imp 6720 6727
imp 6728 89
* 5913 127
s 6730
= 7 6731
imp 6732 89
all 6733
imp 6734 89
* 1 6731
+ 6736 5
= 341 6737
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
imp 6735 6742
imp 6743 89
imp 6729 6744
imp 6714 6745
* 1 847
imp 856 6505
imp 3125 6748
all 6749
spec 6750 6 1420
spec 6746 6747 6751
= 6710 6
imp 6753 89
all 6754
imp 6755 89
imp 1810 6756
spec 175 6 1420
spec 6757 700 6758
mp 1205 6759 1420
mp 6709 6752 6760
= 308 283
imp 6762 89
all 6763
imp 6764 89
* 307 263
s 6766
= 7 6767
imp 6768 89
all 6769
imp 6770 89
* 1 6767
+ 6772 5
= 700 6773
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 6771 6778
imp 6779 89
= 1431 6716
imp 6781 89
all 6782
imp 6783 89
+ 6721 1429
= 700 6785
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 6784 6790
imp 6791 89
imp 6780 6792
imp 6765 6793
* 287 700
s 6795
= 1309 6796
imp 6797 89
all 6798
imp 6799 89
* 1 6796
+ 6801 1307
= 847 6802
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 6800 6807
imp 6808 89
imp 856 6809
imp 1920 6810
all 6811
spec 6812 5 1420
spec 6794 1 6813
mp 1205 6814 1420
all 6750
imp 3185 889
all 6817
all 6818
= 308 2530
imp 6820 89
all 6821
imp 6822 89
imp 800 6780
imp 6823 6824
imp 6819 6825
s 1561
= 169 6827
imp 6828 89
all 6829
imp 6830 89
* 168 283
s 6832
= 7 6833
imp 6834 89
all 6835
imp 6836 89
* 1 6833
+ 6838 5
= 1428 6839
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 6837 6844
imp 6845 89
imp 6846 856
imp 6831 6847
all 6848
all 6849
imp 6505 856
imp 3125 6851
imp 6850 6852
all 6853
* 168 1428
s 6855
= 7 6856
imp 6857 89
all 6858
imp 6859 89
* 1 6856
+ 6861 5
= 1306 6862
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 6860 6867
imp 6868 89
imp 6869 888
imp 693 6870
all 6871
all 6872
imp 709 888
imp 896 6874
imp 6873 6875
all 6876
all 6877
* 168 1306
s 6879
= 7 6880
imp 6881 89
all 6882
imp 6883 89
* 1 6880
+ 6885 5
= 1561 6886
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
imp 6884 6891
imp 6892 89
= 1428 702
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 699 6898
imp 6899 89
imp 6893 6900
imp 693 6901
all 6902
all 6903
= 847 819
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
imp 817 6909
imp 6910 89
imp 6911 6846
imp 896 6912
imp 6904 6913
all 6914
all 6915
all 6916
* 168 1561
s 6918
= 7 6919
imp 6920 89
all 6921
imp 6922 89
* 1 6919
+ 6924 5
= 1632 6925
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 6923 6930
imp 6931 89
imp 6932 709
imp 693 6933
all 6934
all 6935
imp 903 6869
imp 896 6937
imp 6936 6938
all 6939
all 6940
all 6941
all 6942
= 1713 881
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
imp 879 6948
imp 6949 89
imp 6950 709
imp 693 6951
all 6952
all 6953
= 1561 702
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 699 6959
imp 6960 89
imp 903 6961
imp 896 6962
imp 6954 6963
all 6964
all 6965
all 6966
all 6967
all 6968
spec 912 341 1420
spec 6969 127 6970
spec 6943 112 6971
spec 6917 17 6972
spec 6878 1867 6973
spec 6854 5 6974
spec 6826 1 6975
mp 6816 6976 1420
mp 2475 6977 1420
mp 282 6978 1420
mp 6505 6815 6979
mp 6704 6761 6980
intro 6981
= 25 847
imp 6983 89
all 6984
imp 6985 89
imp 5520 89
imp 6987 1810
imp 121 6988
spec 210 5 1420
spec 6989 700 6990
imp 3773 121
spec 462 5 1420
spec 6992 700 6993
mp 2475 6994 1420
mp 6986 6991 6995
mp 6689 6996 1420
mp 1205 6982 6997
mp 302 1420 6998
intro 6999
* 17 1428
s 7001
+ 7002 1
s 6
* 7004 127
s 7005
= 7003 7006
imp 7007 89
all 7008
imp 7009 89
* 1 7006
+ 7011 7001
= 341 7012
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
imp 7010 7017
imp 7018 89
subst 4289 5 700 1420 4297
* 3189 127
s 7021
= 1431 7022
imp 7023 89
all 7024
imp 7025 89
* 1 7022
+ 7027 1429
= 341 7028
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
imp 7026 7033
imp 7034 89
* 1924 112
s 7036
= 7 7037
imp 7038 89
all 7039
imp 7040 89
* 1 7037
+ 7042 5
= 127 7043
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
imp 7041 7048
imp 7049 89
= 3176 7037
imp 7051 89
all 7052
imp 7053 89
+ 7042 700
= 127 7055
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
imp 7054 7060
imp 7061 89
+ 1924 1
* 2530 127
s 7064
= 7063 7065
imp 7066 89
all 7067
imp 7068 89
* 1 7065
+ 7070 847
= 341 7071
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
imp 7069 7076
imp 7077 89
= 7 7065
imp 7079 89
all 7080
imp 7081 89
+ 7070 5
= 341 7083
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
imp 7082 7088
imp 7089 89
= 700 1
imp 7090 7091
imp 7078 7092
* 3121 341
s 7094
= 169 7095
imp 7096 89
all 7097
imp 7098 89
* 1 7095
+ 7100 17
= 263 7101
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
imp 7099 7106
imp 7107 89
= 7 7095
imp 7109 89
all 7110
imp 7111 89
+ 7100 5
= 263 7113
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
imp 7112 7118
imp 7119 89
imp 7120 104
imp 7108 7121
all 7122
= 169 6767
imp 7124 89
all 7125
imp 7126 89
+ 6772 17
= 700 7128
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
imp 7127 7133
imp 7134 89
imp 6780 104
imp 7135 7136
all 7137
all 7138
= 847 644
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 642 7144
imp 7145 89
= 847 793
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
imp 792 7151
imp 7152 89
imp 7153 104
imp 7146 7154
all 7155
all 7156
all 7157
spec 806 112 1420
spec 7158 17 7159
spec 7139 700 7160
spec 7123 263 7161
spec 7093 1 7162
* 1924 341
s 7164
= 3176 7165
imp 7166 89
all 7167
imp 7168 89
* 1 7165
+ 7170 700
= 263 7171
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
imp 7169 7176
imp 7177 89
= 7063 1924
imp 7179 89
all 7180
imp 7181 89
+ 2530 1
= 7183 2530
imp 7184 89
all 7185
imp 7186 89
* 2530 263
s 7188
= 7 7189
imp 7190 89
all 7191
imp 7192 89
* 1 7189
+ 7194 5
= 700 7195
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
imp 7193 7200
imp 7201 89
imp 7202 7090
imp 7187 7203
spec 6750 700 1420
spec 7204 263 7205
spec 92 1867 1420
mp 7182 7206 7207
mp 7178 7208 1420
mp 7062 7163 7209
= 169 607
imp 7211 89
all 7212
imp 7213 89
* 1 607
+ 7215 17
= 341 7216
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
imp 7214 7221
imp 7222 89
subst 7223 5 700 1420 1420
mp 7050 7210 7224
subst 7035 263 1 7225 1420
subst 7019 700 5 7020 7226
mp 302 1420 7227
intro 7228
mp 6689 7000 7229
intro 7230
dne 7231
intro 7232
intro 7233
gen 7234
gen 7235
mp 3032 1420 7236
mp 6480 7237 1420
intro 7238
mp 6483 6687 7239
intro 7240
mp 6486 6646 7241
intro 7242
mp 6644 6645 7243
intro 7244
intro 7245
mp 6509 1420 1420
intro 7247
intro 7248
mp 6511 1420 7249
intro 7250
dne 7251
mp 6509 7246 7252
intro 7253
mp 6480 1420 1420
intro 7255
intro 7256
mp 6511 1420 7257
intro 7258
dne 7259
mp 6480 7254 7260
intro 7261
mp 6512 7262 1420
mp 6610 1420 7263
intro 7264
gen 7265
mp 6514 1420 7266
intro 7267
dne 7268
mp 6583 1420 7269
intro 7270
gen 7271
mp 6517 6556 7272
intro 7273
dne 7274
intro 7275
mp 324 1420 1420
intro 7277
intro 7278
mp 933 1420 7279
intro 7280
dne 7281
mp 324 7276 7282
intro 7283
mp 932 1420 1420
intro 7285
intro 7286
mp 933 1420 7287
intro 7288
dne 7289
mp 932 7284 7290
intro 7291
mp 934 1420 1420
intro 7293
intro 7294
mp 936 1420 7295
intro 7296
dne 7297
mp 934 7292 7298
intro 7299
mp 936 1420 6191
intro 7301
dne 7302
mp 262 7300 7303
intro 7304
mp 937 7305 1420
mp 6492 1420 7306
intro 7307
gen 7308
mp 939 1420 7309
intro 7310
dne 7311
mp 6465 1420 7312
intro 7313
gen 7314
mp 942 1420 7315
intro 7316
dne 7317
intro 7318
gen 7319
gen 7320
gen 7321
mp 986 6438 7322
intro 7323
* 307 700
s 7325
= 7 7326
imp 7327 89
all 7328
imp 7329 89
* 1 7326
+ 7331 5
= 847 7332
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
imp 7330 7337
imp 7338 89
imp 7339 89
all 7340
imp 888 89
all 7342
imp 7343 89
= 1428 275
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
imp 273 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
all 7354
spec 522 263 1420
spec 7355 341 7356
spec 7344 5 7357
= 169 7326
imp 7359 89
all 7360
imp 7361 89
+ 7331 17
= 847 7363
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
imp 7362 7368
imp 7369 89
* 309 847
s 7371
= 7 7372
imp 7373 89
all 7374
imp 7375 89
* 1 7372
+ 7377 5
= 283 7378
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
imp 7376 7383
imp 7384 89
* 309 263
s 7386
= 169 7387
imp 7388 89
all 7389
imp 7390 89
* 1 7387
+ 7392 17
= 700 7393
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
imp 7391 7398
imp 7399 89
= 7 7387
imp 7401 89
all 7402
imp 7403 89
+ 7392 5
= 700 7405
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
imp 7404 7410
imp 7411 89
imp 7412 104
imp 7400 7413
* 740 700
s 7415
= 169 7416
imp 7417 89
all 7418
imp 7419 89
* 1 7416
+ 7421 17
= 847 7422
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
imp 7420 7427
imp 7428 89
= 7 7416
imp 7430 89
all 7431
imp 7432 89
+ 7421 5
= 847 7434
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 7433 7439
imp 7440 89
imp 7441 104
imp 7429 7442
all 7443
* 307 847
s 7445
= 169 7446
imp 7447 89
all 7448
imp 7449 89
* 1 7446
+ 7451 17
= 283 7452
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
imp 7450 7457
imp 7458 89
= 7 7446
imp 7460 89
all 7461
imp 7462 89
+ 7451 5
= 283 7464
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
imp 7463 7469
imp 7470 89
imp 7471 104
imp 7459 7472
all 7473
all 7474
= 1428 644
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
imp 642 7480
imp 7481 89
= 1428 793
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
imp 792 7487
imp 7488 89
imp 7489 104
imp 7482 7490
all 7491
all 7492
all 7493
spec 806 341 1420
spec 7494 127 7495
spec 7475 17 7496
spec 7444 1 7497
spec 7414 5 7498
= 739 341
imp 7500 89
all 7501
imp 7502 89
imp 7385 7412
imp 7503 7504
imp 267 6847
all 7506
spec 7507 17 1420
spec 7505 1 7508
mp 3661 7509 1420
mp 7339 7510 1420
mp 5912 7499 7511
mp 6079 7512 1420
subst 7385 1 5 7513 1420
mp 7370 1420 7514
intro 7515
gen 7516
mp 7341 7358 7517
intro 7518
dne 7519
intro 7520
intro 7521
intro 7522
gen 7523
gen 7524
gen 7525
gen 7526
gen 7527
gen 7528
gen 7529
mp 913 7324 7530
intro 7531
imp 550 471
imp 380 7533
all 7534
+ 341 17
+ 7536 1
= 7537 5
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 7535 7542
imp 7543 89
imp 7544 89
imp 380 7545
imp 7546 89
imp 7547 89
all 7548
+ 263 112
+ 7550 1
= 7551 5
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
imp 474 7556
imp 7557 89
imp 7558 89
imp 380 7559
imp 7560 89
imp 7561 89
all 7562
imp 7563 89
spec 484 113 1420
spec 7564 5 7565
imp 888 282
imp 1066 7567
all 7568
all 7569
imp 7570 89
imp 1136 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 856 826
imp 267 7580
all 7581
all 7582
imp 7583 89
all 7584
imp 2653 471
imp 380 7586
all 7587
imp 888 826
imp 1066 7589
all 7590
all 7591
imp 7592 89
all 7593
imp 7594 89
imp 2139 7595
imp 7588 7596
imp 380 7597
imp 6846 826
imp 693 7599
all 7600
all 7601
imp 7602 89
all 7603
imp 7604 89
imp 2347 7605
imp 474 7606
imp 380 7607
all 7608
= 1306 702
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
imp 699 7614
imp 7615 89
imp 7616 826
imp 693 7617
all 7618
all 7619
imp 7620 89
all 7621
imp 7622 89
imp 2357 7623
imp 474 7624
imp 380 7625
all 7626
all 7627
spec 839 127 1420
spec 7628 112 7629
spec 7609 17 7630
spec 7598 1 7631
mp 380 7632 1420
mp 7535 7633 1420
= 1285 7536
imp 7635 89
all 7636
imp 7637 89
= 1341 7550
imp 7639 89
all 7640
imp 7641 89
imp 7555 2139
imp 7642 7643
= 1622 17
imp 7645 89
all 7646
imp 7647 89
imp 108 2347
imp 7648 7649
all 7650
spec 125 127 1420
spec 7651 5220 7652
spec 7644 1 7653
= 5220 5220
spec 7636 5 1420
refl 5220
law 7657
mp 7655 7656 7658
intro 7659
mp 7638 7654 7660
mp 7541 7661 1420
mp 1697 7634 7662
imp 6846 282
imp 1205 7664
all 7665
all 7666
imp 7667 89
imp 1829 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
s 3295
= 739 7677
imp 7678 89
all 7679
imp 7680 89
* 1 7677
+ 7682 127
= 5 7683
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
imp 7681 7688
imp 7689 89
= 127 6498
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
imp 6496 7695
imp 7696 89
= 112 6498
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 6496 7702
imp 7703 89
imp 7697 7704
imp 1066 7705
all 7706
all 7707
imp 7708 89
imp 7690 7709
imp 7710 89
imp 7711 89
all 7712
imp 2653 598
imp 380 7714
all 7715
= 8 263
imp 7717 89
all 7718
imp 7719 89
imp 7720 679
imp 380 7721
all 7722
* 944 127
s 7724
= 169 7725
imp 7726 89
all 7727
imp 7728 89
* 1 7725
+ 7730 17
= 5 7731
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
imp 7729 7736
imp 7737 89
= 341 702
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
imp 699 7743
imp 7744 89
imp 7745 716
imp 1205 7746
all 7747
all 7748
imp 7749 89
imp 7738 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 467 7755
imp 7723 7756
imp 675 7757
imp 467 554
imp 380 7759
all 7760
= 5 6072
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
imp 6071 7766
imp 7767 89
= 263 849
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
imp 846 7773
imp 7774 89
= 112 849
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
imp 846 7780
imp 7781 89
imp 7775 7782
imp 693 7783
all 7784
all 7785
imp 7786 89
imp 7768 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 550 7792
imp 7761 7793
imp 546 7794
all 7795
spec 732 1 1420
spec 731 5 7797
spec 7796 112 7798
spec 7758 17 7799
mp 439 7800 1420
mp 7716 7801 1420
= 7551 17
imp 7803 89
all 7804
imp 7805 89
= 113 7550
imp 7807 89
all 7808
imp 7809 89
+ 700 127
= 128 7811
imp 7812 89
all 7813
imp 7814 89
+ 7811 1
= 7816 5
imp 7817 89
all 7818
imp 7819 89
imp 7820 811
imp 7815 7821
imp 108 1697
imp 2324 7823
all 7824
spec 125 17 1420
spec 7825 7536 7826
spec 7822 5 7827
+ 17 341
= 7829 7536
spec 7808 341 1420
spec 5173 341 5174
mp 7830 7831 7832
intro 7833
mp 7810 7828 7834
mp 7806 7835 1420
mp 117 7802 7836
imp 6869 282
imp 1863 7838
all 7839
all 7840
imp 7841 89
imp 3816 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
spec 7848 1 1420
imp 888 7704
imp 1066 7852
all 7853
all 7854
imp 7855 89
imp 7690 7856
imp 7857 89
spec 7671 17 1420
mp 7690 1420 1420
= 341 6773
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
imp 6771 7865
imp 7866 89
= 127 6773
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
imp 6771 7872
imp 7873 89
imp 7867 7874
imp 5958 7875
= 341 849
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
imp 846 7881
imp 7882 89
imp 7775 7883
imp 1863 7884
all 7885
spec 7886 5 1420
spec 7876 1 7887
mp 1066 7888 1420
* 307 283
s 7890
= 7 7891
imp 7892 89
all 7893
imp 7894 89
* 1 7891
+ 7896 5
= 1428 7897
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
imp 7895 7902
imp 7903 89
imp 7904 7867
imp 5958 7905
imp 6869 7775
imp 1863 7907
all 7908
spec 7909 5 1420
spec 7906 1 7910
mp 1066 7911 1420
mp 888 7912 1420
mp 7697 7889 7913
intro 7914
intro 7915
gen 7916
gen 7917
mp 7855 7860 7918
intro 7919
mp 7858 7859 7920
intro 7921
mp 7673 7851 7922
intro 7923
intro 7924
mp 7708 1420 1420
intro 7926
intro 7927
mp 7710 1420 7928
intro 7929
dne 7930
mp 7708 7925 7931
intro 7932
intro 7860
intro 7934
mp 7710 1420 7935
intro 7936
dne 7937
mp 7690 7933 7938
intro 7939
mp 7711 7940 1420
mp 7850 1420 7941
intro 7942
gen 7943
mp 7713 7837 7944
intro 7945
dne 7946
mp 7676 1420 7947
intro 7948
gen 7949
mp 7585 7663 7950
intro 7951
dne 7952
intro 7953
mp 7541 1420 1420
intro 7955
intro 7956
mp 7543 1420 7957
intro 7958
dne 7959
mp 7541 7954 7960
intro 7961
mp 7535 1420 1420
intro 7963
intro 7964
mp 7543 1420 7965
intro 7966
dne 7967
mp 7535 7962 7968
intro 7969
mp 7544 1420 1420
intro 7971
intro 7972
mp 7546 1420 7973
intro 7974
dne 7975
mp 7544 7970 7976
intro 7977
mp 380 1420 1420
intro 7979
intro 7980
mp 7546 1420 7981
intro 7982
dne 7983
mp 380 7978 7984
intro 7985
mp 7547 7986 1420
mp 7579 1420 7987
intro 7988
gen 7989
mp 7549 7566 7990
intro 7991
dne 7992
gen 7993
gen 7994
gen 7995
gen 7996
mp 873 7532 7997
intro 7998
imp 856 7704
imp 1800 8000
all 8001
all 8002
imp 8003 89
all 8004
imp 8005 89
imp 467 8006
all 8007
spec 8007 5 1420
mp 1426 8009 1783
intro 8010
= 169 309
imp 8012 89
all 8013
imp 8014 89
imp 8015 8000
all 8016
all 8017
imp 8018 89
all 8019
imp 8020 89
imp 605 8021
imp 8007 8022
all 8023
= 2 17
imp 8025 89
all 8026
imp 8027 89
imp 399 827
all 8029
all 8030
imp 8031 89
all 8032
imp 8033 89
imp 8028 8034
ind 8007
= 0 275
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
imp 273 8041
imp 8042 89
imp 6505 8043
imp 399 8044
all 8045
all 8046
spec 8032 0 1420
= 308 0
imp 8049 89
all 8050
imp 8051 89
imp 97 1810
imp 8052 8053
spec 2864 0 2866
spec 8054 5 8055
mp 399 8056 1420
mp 8028 8057 3999
mp 3978 3979 8058
intro 8059
dne 8060
intro 8061
intro 8062
gen 8063
gen 8064
mp 8047 8048 8065
intro 8066
intro 8067
mp 8035 8036 8068
mp 467 1420 1420
= 169 740
imp 8071 89
all 8072
imp 8073 89
imp 888 716
imp 8074 8075
all 8076
all 8077
imp 8078 89
all 8079
imp 8080 89
imp 6780 89
all 8082
imp 856 89
all 8084
imp 8085 89
= 283 275
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
imp 273 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
all 8096
spec 522 341 1420
spec 8097 127 8098
spec 8086 5 8099
imp 6846 7782
imp 948 8101
all 8102
all 8103
imp 8104 89
all 8105
imp 8106 89
* 309 341
s 8108
= 169 8109
imp 8110 89
all 8111
imp 8112 89
* 1 8109
+ 8114 17
= 5 8115
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
imp 8113 8120
imp 8121 89
imp 7883 7782
imp 267 8123
all 8124
all 8125
imp 8126 89
imp 8122 8127
imp 8128 89
imp 8129 89
all 8130
= 59 263
imp 8132 89
all 8133
imp 8134 89
imp 2653 8135
imp 380 8136
all 8137
* 740 263
s 8139
= 169 8140
imp 8141 89
all 8142
imp 8143 89
* 1 8140
+ 8145 17
= 5 8146
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
imp 8144 8151
imp 8152 89
= 263 881
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
imp 879 8158
imp 8159 89
= 112 881
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
imp 879 8165
imp 8166 89
imp 8160 8167
imp 1066 8168
all 8169
all 8170
imp 8171 89
imp 8153 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
imp 2653 8177
imp 8138 8178
imp 1266 8179
= 59 700
imp 8181 89
all 8182
imp 8183 89
imp 467 8184
imp 380 8185
all 8186
= 5 7363
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
imp 7362 8192
imp 8193 89
= 700 6839
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
imp 6837 8199
imp 8200 89
= 112 6839
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
imp 6837 8206
imp 8207 89
imp 8201 8208
imp 693 8209
all 8210
all 8211
imp 8212 89
imp 8194 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 7720 8218
imp 8187 8219
imp 3063 8220
all 8221
= 847 702
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 699 8227
imp 8228 89
imp 8229 716
imp 693 8230
all 8231
all 8232
imp 8233 89
imp 689 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
imp 467 8239
imp 682 8240
imp 675 8241
all 8242
all 8243
spec 732 5 1420
spec 8244 112 8245
spec 8222 17 8246
spec 8180 1 8247
mp 546 8248 1420
= 8 700
imp 8250 89
all 8251
imp 8252 89
imp 8253 8135
imp 380 8254
spec 8255 1 1420
mp 380 8256 1420
= 128 263
imp 8258 89
all 8259
imp 8260 89
= 25 341
imp 8262 89
all 8263
imp 8264 89
imp 1697 108
imp 8265 8266
spec 125 1 1420
spec 124 112 8268
spec 8267 341 8269
mp 550 8270 1420
mp 8261 8271 1420
mp 7720 8257 8272
intro 8273
intro 8274
gen 8275
mp 557 8249 8276
= 1622 127
imp 8278 89
all 8279
imp 8280 89
imp 2357 108
imp 6986 8282
spec 124 263 8268
spec 8283 112 8284
* 309 700
s 8286
= 7 8287
imp 8288 89
all 8289
imp 8290 89
* 1 8287
+ 8292 5
= 847 8293
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
imp 8291 8298
imp 8299 89
= 8 847
imp 8301 89
all 8302
imp 8303 89
imp 8300 8304
= 8 283
imp 8306 89
all 8307
imp 8308 89
imp 888 8309
all 8310
= 8 1428
imp 8312 89
all 8313
imp 8314 89
imp 7351 8315
all 8316
all 8317
spec 737 263 1420
spec 8318 341 8319
spec 8311 17 8320
spec 8305 1 8321
mp 6780 8322 1420
mp 8253 8285 8323
mp 8281 8324 1420
mp 550 8277 8325
imp 6869 8167
imp 2418 8327
all 8328
all 8329
imp 8330 89
all 8331
imp 8332 89
spec 8331 1 1420
= 5 341
imp 8335 89
= 308 700
imp 8337 89
all 8338
imp 8339 89
= 263 7464
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
imp 7463 8345
imp 8346 89
= 127 7464
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
imp 7463 8352
imp 8353 89
imp 8347 8354
imp 8340 8355
= 341 6839
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
imp 6837 8361
imp 8362 89
imp 8201 8363
imp 1205 8364
all 8365
spec 8366 5 1420
spec 8356 1 8367
mp 267 8368 1420
* 307 1428
s 8370
= 7 8371
imp 8372 89
all 8373
imp 8374 89
* 1 8371
+ 8376 5
= 1306 8377
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
imp 8375 8382
imp 8383 89
imp 8384 8347
imp 8340 8385
imp 6893 8201
imp 1205 8387
all 8388
spec 8389 5 1420
spec 8386 1 8390
mp 267 8391 1420
mp 6846 8392 1420
mp 7883 8369 8393
intro 8394
= 25 263
imp 8396 89
all 8397
imp 8398 89
spec 6989 341 6990
spec 6992 341 6993
mp 948 8401 1420
mp 8399 8400 8402
mp 8336 8403 1420
mp 267 8395 8404
mp 7782 1420 8405
intro 8406
* 6 847
s 8408
= 169 8409
imp 8410 89
all 8411
imp 8412 89
* 1 8409
+ 8414 17
= 127 8415
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
imp 8413 8420
imp 8421 89
subst 4289 5 341 1420 4297
* 944 283
s 8424
= 7 8425
imp 8426 89
all 8427
imp 8428 89
* 1 8425
+ 8430 5
= 1428 8431
imp 8432 89
all 8433
imp 8434 89
imp 8435 89
imp 8429 8436
imp 8437 89
* 1867 847
s 8439
= 7 8440
imp 8441 89
all 8442
imp 8443 89
* 1 8440
+ 8445 5
= 127 8446
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
imp 8444 8451
imp 8452 89
= 739 8425
imp 8454 89
all 8455
imp 8456 89
+ 8430 127
= 1428 8458
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
imp 8457 8463
imp 8464 89
* 1867 1428
s 8466
= 1817 8467
imp 8468 89
all 8469
imp 8470 89
* 1 8467
+ 8472 341
= 1306 8473
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
imp 8471 8478
imp 8479 89
= 7 8467
imp 8481 89
all 8482
imp 8483 89
+ 8472 5
= 1306 8485
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
imp 8484 8490
imp 8491 89
imp 8492 5660
imp 8480 8493
* 1924 1306
s 8495
= 169 8496
imp 8497 89
all 8498
imp 8499 89
* 1 8496
+ 8501 17
= 1561 8502
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
imp 8500 8507
imp 8508 89
= 7 8496
imp 8510 89
all 8511
imp 8512 89
+ 8501 5
= 1561 8514
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
imp 8513 8519
imp 8520 89
imp 8521 104
imp 8509 8522
all 8523
* 307 1561
s 8525
= 169 8526
imp 8527 89
all 8528
imp 8529 89
* 1 8526
+ 8531 17
= 1632 8532
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
imp 8530 8537
imp 8538 89
= 7 8526
imp 8540 89
all 8541
imp 8542 89
+ 8531 5
= 1632 8544
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
imp 8543 8549
imp 8550 89
imp 8551 104
imp 8539 8552
all 8553
all 8554
= 1713 644
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
imp 642 8560
imp 8561 89
= 1713 793
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
imp 792 8567
imp 8568 89
imp 8569 104
imp 8562 8570
all 8571
all 8572
all 8573
spec 806 283 1420
spec 8574 847 8575
spec 8555 341 8576
spec 8524 112 8577
spec 8494 1 8578
mp 8465 8579 1420
mp 8438 8580 1420
subst 8453 112 1 8581 1420
intro 8582
* 6 1428
s 8584
= 169 8585
imp 8586 89
all 8587
imp 8588 89
* 1 8585
+ 8590 17
= 1306 8591
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
imp 8589 8596
imp 8597 89
= 1 263
refl 341
law 8600
subst 8599 341 5 8423 8601
subst 8598 5 341 8602 1420
mp 8438 8583 8603
subst 8422 341 5 8423 8604
mp 7782 1420 8605
intro 8606
mp 8336 8407 8607
intro 8608
dne 8609
intro 8610
intro 8611
gen 8612
gen 8613
mp 8104 8334 8614
intro 8615
intro 8616
mp 8126 1420 1420
intro 8618
intro 8619
mp 8128 1420 8620
intro 8621
dne 8622
mp 8126 8617 8623
intro 8624
mp 8122 1420 1420
intro 8626
intro 8627
mp 8128 1420 8628
intro 8629
dne 8630
mp 8122 8625 8631
intro 8632
mp 8129 8633 1420
mp 8333 1420 8634
intro 8635
gen 8636
mp 8131 8326 8637
intro 8638
dne 8639
mp 8107 1420 8640
intro 8641
gen 8642
mp 8083 8100 8643
intro 8644
dne 8645
mp 8081 1420 8646
intro 8647
gen 8648
mp 8005 8070 8649
intro 8650
dne 8651
intro 8652
= 25 168
imp 8654 89
all 8655
imp 8656 89
imp 186 108
imp 8657 8658
spec 124 193 8268
spec 8659 17 8660
spec 102 1 1420
mp 102 8661 8662
mp 605 8663 1420
mp 467 8653 8664
intro 8665
intro 8666
gen 8667
mp 8024 8069 8668
mp 8008 8011 8669
intro 8670
intro 8671
intro 8672
gen 8673
gen 8674
gen 8675
gen 8676
mp 840 7999 8677
intro 8678
+ 652 5
= 8680 341
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
imp 792 8685
imp 8686 89
+ 652 17
= 8688 341
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
imp 642 8693
imp 8694 89
= 308 8109
imp 8696 89
all 8697
imp 8698 89
* 8109 1
+ 8700 112
= 8701 263
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
imp 8699 8706
imp 8707 89
= 7 8109
imp 8709 89
all 8710
imp 8711 89
+ 8700 5
= 8713 263
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
imp 8712 8718
imp 8719 89
imp 8720 5520
imp 8708 8721
* 8140 1
+ 8723 17
= 8724 700
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
imp 8144 8729
imp 8730 89
= 7 8140
imp 8732 89
all 8733
imp 8734 89
+ 8723 5
= 8736 700
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
imp 8735 8741
imp 8742 89
imp 8743 104
imp 8731 8744
all 8745
= 763 847
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
imp 762 8751
imp 8752 89
= 491 847
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
imp 489 8758
imp 8759 89
imp 8760 104
imp 8753 8761
all 8762
all 8763
spec 782 127 1420
spec 8764 268 8765
spec 8746 5 8766
spec 8722 1 8767
+ 8114 5
= 263 8769
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
imp 8712 8774
imp 8775 89
imp 8776 8720
* 695 1
+ 8778 5
= 8779 700
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
imp 699 8784
imp 8785 89
imp 709 8786
all 8787
= 847 275
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
imp 273 8793
imp 8794 89
= 505 847
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
imp 273 8800
imp 8801 89
imp 8795 8802
all 8803
all 8804
spec 787 127 1420
spec 8805 112 8806
spec 8788 17 8807
spec 8777 5 8808
mp 651 8809 1420
mp 8695 8768 8810
spec 8777 1 8808
mp 800 8812 1420
mp 8687 8811 8813
intro 8814
intro 8815
gen 8816
gen 8817
gen 8818
gen 8819
gen 8820
mp 807 8679 8821
intro 8822
mp 273 1420 1420
intro 8824
intro 8825
mp 281 1420 8826
intro 8827
dne 8828
mp 273 1420 8829
mp 279 1420 1420
intro 8831
intro 8832
mp 281 1420 8833
intro 8834
dne 8835
spec 8690 1 1420
* 610 5
+ 8838 17
= 8839 1
= 1 341
refl 127
law 8842
subst 8841 127 275 1420 8843
= 8839 42
= 652 643
spec 66 269 1420
spec 8846 1 8847
refl 505
law 8849
subst 8845 504 274 8848 8850
subst 8840 275 127 8844 8851
mp 506 8837 8852
intro 8853
mp 8692 1420 8854
intro 8855
gen 8856
mp 278 8836 8857
intro 8858
dne 8859
mp 509 8830 8860
intro 8861
intro 8862
gen 8863
gen 8864
gen 8865
gen 8866
mp 788 8823 8867
intro 8868
imp 749 89
all 8870
+ 310 17
= 745 8872
= 3549 5172
= 127 112
imp 8874 8875
= 5152 13
= 341 5
imp 8877 8878
all 8879
spec 46 112 1420
spec 8880 17 8881
spec 8876 310 8882
+ 5771 127
= 8884 1
= 263 1
* 740 1
+ 8887 112
+ 5771 112
= 8888 8889
imp 467 5520
imp 121 8891
spec 214 5 1420
spec 8892 1 8893
= 308 740
imp 8895 89
all 8896
imp 8897 89
= 739 944
imp 8899 89
all 8900
imp 8901 89
+ 1086 112
= 8903 263
+ 8887 127
= 8905 263
imp 8906 204
imp 8904 8907
imp 8902 8908
= 1817 1867
imp 8910 89
all 8911
imp 8912 89
+ 1209 127
= 8914 700
* 944 1
+ 8916 341
= 8917 700
imp 8918 204
imp 8915 8919
imp 8913 8920
all 8921
= 3116 1924
imp 8923 89
all 8924
imp 8925 89
+ 1868 341
= 8927 847
* 1867 1
+ 8929 17
= 8930 847
imp 8931 204
imp 8928 8932
imp 8926 8933
all 8934
all 8935
= 739 2530
imp 8937 89
all 8938
imp 8939 89
+ 1925 112
= 8941 283
* 1924 1
+ 8943 17
= 8944 283
imp 8945 204
imp 8942 8946
imp 8940 8947
all 8948
all 8949
all 8950
= 745 1428
= 748 1428
imp 8953 204
imp 8952 8954
imp 744 8955
all 8956
all 8957
all 8958
all 8959
spec 757 341 1420
spec 8960 127 8961
spec 8951 17 8962
spec 8936 112 8963
spec 8922 1 8964
spec 8909 5 8965
mp 8898 8966 1420
mp 749 8967 1420
mp 746 8968 1420
mp 108 8894 8969
= 1817 944
imp 8971 89
all 8972
imp 8973 89
= 8884 263
= 8888 263
imp 8976 467
imp 8975 8977
imp 8974 8978
= 3116 1867
imp 8980 89
all 8981
imp 8982 89
+ 1209 341
= 8984 700
+ 8916 127
= 8986 700
imp 8987 204
imp 8985 8988
imp 8983 8989
all 8990
= 3176 1924
imp 8992 89
all 8993
imp 8994 89
+ 1868 263
= 8996 847
imp 8997 8932
imp 8995 8998
all 8999
all 9000
spec 8951 112 8962
spec 9001 17 9002
spec 8991 5 9003
spec 8979 1 9004
mp 744 9005 1420
mp 746 9006 1420
mp 749 9007 1420
mp 204 8970 9008
subst 4289 5 1 9009 4297
subst 4178 1 5 9010 4180
refl 8872
law 9012
subst 8890 5 1 9011 9013
= 1 8903
refl 748
law 9016
subst 9015 748 341 1420 9017
subst 8886 748 8872 9014 9018
subst 8885 341 8872 9019 1420
mp 8873 8883 9020
mp 5659 1420 9021
intro 9022
gen 9023
mp 8871 1420 9024
intro 9025
dne 9026
mp 37 1420 9027
intro 9028
gen 9029
mp 766 1420 9030
intro 9031
dne 9032
intro 9033
mp 774 1420 1420
intro 9035
intro 9036
mp 776 1420 9037
intro 9038
dne 9039
mp 774 9034 9040
intro 9041
mp 489 1420 1420
intro 9043
intro 9044
mp 776 1420 9045
intro 9046
dne 9047
mp 489 9042 9048
intro 9049
mp 777 9050 1420
intro 9051
mp 767 1420 1420
intro 9053
intro 9054
mp 769 1420 9055
intro 9056
dne 9057
mp 767 9052 9058
intro 9059
mp 762 1420 1420
intro 9061
intro 9062
mp 769 1420 9063
intro 9064
dne 9065
mp 762 9060 9066
intro 9067
mp 770 9068 1420
intro 9069
intro 9070
gen 9071
gen 9072
gen 9073
gen 9074
mp 783 8869 9075
intro 9076
s 8884
+ 9078 1
= 9079 8884
imp 9080 89
all 9081
imp 9082 89
spec 181 745 1420
+ 8903 1
= 9085 8884
imp 9086 89
all 9087
imp 9088 89
= 9079 8903
imp 9090 89
all 9091
imp 9092 89
+ 6117 341
s 9094
+ 9095 1
+ 3596 127
= 9096 9097
imp 9098 89
all 9099
imp 9100 89
+ 9097 1
= 9102 5
imp 9103 89
all 9104
imp 9105 89
= 9096 5
imp 9107 89
all 9108
imp 9109 89
imp 9106 9110
imp 9101 9111
* 1867 127
+ 9113 263
s 9114
+ 9115 1
= 9116 17
imp 9117 89
all 9118
imp 9119 89
= 9116 5
imp 9121 89
all 9122
imp 9123 89
imp 108 9124
imp 9120 9125
all 9126
s 745
spec 125 9128 1420
spec 9127 748 9129
spec 9112 745 9130
+ 5771 740
+ 9132 1
= 9133 8903
imp 9134 89
all 9135
imp 9136 89
= 9079 9132
imp 9138 89
all 9139
imp 9140 89
+ 6117 944
= 9096 9142
imp 9143 89
all 9144
imp 9145 89
+ 9142 1
= 9147 5
imp 9148 89
all 9149
imp 9150 89
imp 9151 9110
imp 9146 9152
+ 310 309
spec 9127 9154 9129
spec 9153 748 9155
+ 5771 309
+ 9157 1
= 9158 9132
imp 9159 89
all 9160
imp 9161 89
= 9079 9157
imp 9163 89
all 9164
imp 9165 89
+ 6117 740
= 9096 9167
imp 9168 89
all 9169
imp 9170 89
+ 9167 1
= 9172 5
imp 9173 89
all 9174
imp 9175 89
imp 9176 9110
imp 9171 9177
+ 310 307
spec 9127 9179 9129
spec 9178 9154 9180
= 9128 9179
= 9078 1
imp 9183 9110
spec 110 9128 1420
spec 9184 9179 9185
= 1 9157
addS 310 112
law 9188
refl 9179
law 9190
subst 9187 9179 9128 9189 9191
mp 9182 9186 9192
mp 9166 9181 9193
+ 5771 1
= 9195 5771
imp 9196 89
all 9197
imp 9198 89
+ 6117 1
= 9200 6117
imp 9201 89
all 9202
imp 9203 89
+ 6117 5
= 9172 9205
imp 9206 89
all 9207
imp 9208 89
imp 3787 9209
imp 9204 9210
+ 9113 1
= 9212 9113
imp 9213 89
all 9214
imp 9215 89
+ 9113 17
+ 9217 1
+ 9113 5
= 9218 9219
imp 9220 89
all 9221
imp 9222 89
imp 108 9223
imp 9216 9224
all 9225
+ 7164 1
= 9227 112
imp 9228 89
all 9229
imp 9230 89
+ 7164 17
+ 9232 1
= 9233 135
imp 9234 89
all 9235
imp 9236 89
imp 108 9237
imp 9231 9238
all 9239
all 9240
spec 144 310 1420
spec 9241 310 9242
spec 9226 307 9243
spec 9211 309 9244
spec 92 310 1420
mp 9199 9245 9246
mp 744 9247 1420
mp 9162 9194 9248
mp 9141 9156 9249
+ 1086 1
= 9251 8903
imp 9252 89
all 9253
imp 9254 89
= 9133 1086
imp 9256 89
all 9257
imp 9258 89
= 9147 3596
imp 9260 89
all 9261
imp 9262 89
= 3597 5
imp 9264 89
all 9265
imp 9266 89
imp 9267 9151
imp 9263 9268
+ 9113 1867
+ 9270 1
= 9271 17
imp 9272 89
all 9273
imp 9274 89
= 9271 5
imp 9276 89
all 9277
imp 9278 89
imp 108 9279
imp 9275 9280
all 9281
spec 125 9154 1420
spec 9282 747 9283
spec 9269 748 9284
* 740 168
+ 9286 1
= 9287 1086
imp 9288 89
all 9289
imp 9290 89
= 9133 9286
imp 9292 89
all 9293
imp 9294 89
* 944 307
= 9147 9296
imp 9297 89
all 9298
imp 9299 89
+ 9296 1
= 9301 5
imp 9302 89
all 9303
imp 9304 89
imp 9305 9151
imp 9300 9306
* 309 6
spec 9282 9308 9283
spec 9307 747 9309
= 9154 9308
= 9132 1
imp 9312 9151
spec 110 9154 1420
spec 9313 9308 9314
= 1 9286
mulS 309 5
law 9317
refl 9308
law 9319
subst 9316 9308 9154 9318 9320
mp 9311 9315 9321
mp 9295 9310 9322
= 9301 1209
imp 9324 89
all 9325
imp 9326 89
imp 1810 9327
imp 6116 9328
= 3176 1867
imp 9330 89
all 9331
imp 9332 89
= 3607 1868
imp 9334 89
all 9335
imp 9336 89
imp 108 9337
imp 9333 9338
all 9339
= 7063 112
imp 9341 89
all 9342
imp 9343 89
* 1924 17
+ 9345 1
= 9346 148
imp 9347 89
all 9348
imp 9349 89
imp 108 9350
imp 9344 9351
all 9352
all 9353
spec 157 309 1420
spec 9354 309 9355
spec 9340 6 9356
spec 9329 1 9357
mp 6112 9358 6150
mp 186 9359 1420
mp 9291 9323 9360
mp 9259 9285 9361
= 748 748
spec 9253 17 1420
mp 9363 9364 9017
intro 9365
mp 9255 9362 9366
mp 9137 9250 9367
mp 9093 9131 9368
= 748 745
= 8903 1
imp 9371 9106
spec 110 748 1420
spec 9372 745 9373
= 1 8884
refl 745
law 9376
subst 9375 745 341 1420 9377
subst 9371 341 745 9378 1420
mp 9370 9374 9379
mp 9089 9369 9380
mp 9083 9084 9381
intro 9382
imp 204 89
spec 221 1 1420
spec 220 5 9385
mp 9384 9386 1420
mp 186 9383 9387
intro 9388
dne 9389
intro 9390
intro 9391
intro 9392
gen 9393
gen 9394
gen 9395
gen 9396
gen 9397
gen 9398
mp 758 9077 9399
intro 9400
+ 5 274
= 9402 127
spec 8263 274 1420
* 5 610
+ 17 9405
= 9406 1
spec 2904 274 2905
subst 9407 275 127 8844 9408
mp 9403 9404 9409
intro 9410
mp 8265 1420 9411
intro 9412
gen 9413
mp 278 8836 9414
intro 9415
dne 9416
intro 9417
gen 9418
gen 9419
gen 9420
gen 9421
mp 738 9401 9422
intro 9423
* 6 341
s 9425
* 9426 1
* 8109 17
s 9428
= 9427 9429
imp 9430 89
all 9431
imp 9432 89
imp 340 9433
all 9434
imp 9435 89
all 9436
imp 204 554
imp 380 9438
all 9439
* 6 263
s 9441
* 9442 1
* 6767 17
s 9444
= 9443 9445
imp 9446 89
all 9447
imp 9448 89
imp 605 9449
all 9450
imp 9451 89
all 9452
imp 9453 89
imp 9440 9454
imp 546 9455
spec 624 17 1420
spec 9456 5 9457
mp 675 9458 1420
mp 682 9459 1420
+ 8114 112
= 5 9461
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
imp 8699 9466
imp 9467 89
imp 856 7782
imp 267 9469
all 9470
all 9471
imp 9472 89
imp 9468 9473
imp 9474 89
imp 9475 89
all 9476
imp 9477 89
s 8838
* 609 341
+ 9480 17
* 9479 9481
+ 341 9482
= 9483 644
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
imp 642 9488
imp 9489 89
* 8140 112
s 9491
* 8139 700
+ 9493 127
* 9492 9494
+ 700 9495
= 9496 702
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
imp 699 9501
imp 9502 89
imp 709 9503
imp 693 9504
all 9505
all 9506
imp 9507 89
imp 9490 9508
imp 9509 89
s 504
* 268 127
+ 9512 5
* 9511 9513
+ 127 9514
spec 9476 9515 1420
= 25 609
imp 9517 89
all 9518
imp 9519 89
imp 121 3773
spec 175 5 1420
spec 9521 268 9522
= 128 609
imp 9524 89
all 9525
imp 9526 89
= 113 341
imp 9528 89
all 9529
imp 9530 89
imp 1697 121
imp 9531 9532
imp 108 811
imp 2099 9534
all 9535
spec 125 5 1420
spec 9536 112 9537
spec 9533 268 9538
mp 1548 9539 1420
+ 2960 1
= 9541 609
imp 9542 89
all 9543
imp 9544 89
= 128 2960
imp 9546 89
all 9547
imp 9548 89
* 51 341
= 1285 9550
imp 9551 89
all 9552
imp 9553 89
+ 9550 1
= 9555 5
imp 9556 89
all 9557
imp 9558 89
imp 9559 1697
imp 9554 9560
spec 2799 2880 2800
spec 9561 268 9562
= 112 2880
imp 5660 1697
spec 110 112 1420
spec 9565 2880 9566
= 1 2960
spec 56 112 1420
refl 2880
law 9570
subst 9568 2880 112 9569 9571
mp 9564 9567 9572
mp 9549 9563 9573
= 128 127
imp 9575 89
all 9576
imp 9577 89
= 376 307
imp 9579 89
all 9580
imp 9581 89
= 376 309
imp 9583 89
all 9584
imp 9585 89
= 9555 310
imp 9587 89
all 9588
imp 9589 89
imp 1697 9590
imp 9586 9591
= 376 740
imp 9593 89
all 9594
imp 9595 89
+ 2869 1
= 9597 1086
imp 9598 89
all 9599
imp 9600 89
imp 108 9601
imp 9596 9602
all 9603
= 9597 148
imp 9605 89
all 9606
imp 9607 89
imp 108 9608
imp 675 9609
all 9610
all 9611
spec 157 51 1420
spec 9612 168 9613
spec 9604 112 9614
spec 9592 112 9615
spec 434 17 1420
mp 9582 9616 9617
spec 92 112 1420
mp 9578 9618 9619
mp 9545 9574 9620
mp 9527 9540 9621
mp 9520 9523 9622
mp 642 1420 9623
* 1 9513
+ 9625 127
* 9626 269
+ 9627 5
= 9515 9628
spec 9485 9626 1420
s 652
* 9631 9481
+ 341 9632
* 1 9481
+ 9634 341
* 9635 610
+ 9636 17
= 9633 9637
s 8700
* 8108 263
+ 9640 5
* 9639 9641
+ 263 9642
* 1 9641
+ 9644 263
* 9645 8109
+ 9646 5
= 9643 9647
all 9648
s 8723
* 8139 17
+ 9651 5
* 9650 9652
+ 17 9653
* 1 9652
+ 9655 17
* 9656 8140
+ 9657 5
= 9654 9658
all 9659
all 9660
spec 637 268 1420
spec 9661 127 9662
spec 9649 5 9663
spec 9638 1 9664
mp 9629 9630 9665
intro 9666
mp 9487 9624 9667
intro 9668
mp 9490 1420 9669
= 8778 9495
imp 9671 89
all 9672
imp 9673 89
* 7326 1
= 9675 5
imp 9676 89
all 9677
imp 9678 89
+ 847 5
= 9680 7363
imp 9681 89
all 9682
imp 9683 89
imp 9684 89
imp 7362 9685
imp 9686 89
imp 9679 9687
imp 7370 9688
+ 9640 112
* 9429 9690
= 169 7372
imp 9692 89
all 9693
imp 9694 89
+ 7377 17
= 283 9696
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
imp 9695 9701
imp 9702 89
* 7372 1
= 9704 5
imp 9705 89
all 9706
imp 9707 89
+ 283 5
= 9709 9696
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
imp 9695 9714
imp 9715 89
imp 9708 9716
imp 9703 9717
all 9718
= 169 7891
imp 9720 89
all 9721
imp 9722 89
+ 7896 17
= 1428 9724
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
imp 9723 9729
imp 9730 89
* 7891 1
= 9732 5
imp 9733 89
all 9734
imp 9735 89
+ 1428 5
= 9737 9724
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
imp 9723 9742
imp 9743 89
imp 9736 9744
imp 9731 9745
all 9746
all 9747
= 1306 644
imp 9749 89
all 9750
imp 9751 89
imp 9752 89
imp 642 9753
imp 9754 89
+ 1306 5
= 9756 644
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
imp 642 9761
imp 9762 89
imp 656 9763
imp 9755 9764
all 9765
all 9766
all 9767
spec 670 263 1420
spec 9768 341 9769
spec 9748 5 9770
spec 9719 1 9771
spec 9689 9691 9772
mp 709 9773 1420
= 8778 9492
imp 9775 89
all 9776
imp 9777 89
* 944 700
s 9779
* 9780 127
s 9781
= 9675 9782
imp 9783 89
all 9784
imp 9785 89
* 9782 5
= 9675 9787
imp 9788 89
all 9789
imp 9790 89
imp 9786 9791
= 9704 17
imp 9793 89
all 9794
imp 9795 89
= 9704 69
imp 9797 89
all 9798
imp 9799 89
imp 9796 9800
all 9801
spec 459 9426 1420
spec 9802 9429 9803
spec 9792 9690 9804
* 6 700
s 9806
* 9807 1
= 9808 9782
imp 9809 89
all 9810
imp 9811 89
imp 1340 9812
spec 9813 5 1420
mp 693 9814 1420
mp 9778 9805 9815
mp 9674 9774 9816
intro 9817
intro 9818
gen 9819
gen 9820
mp 9507 9670 9821
intro 9822
mp 9510 9516 9823
intro 9824
mp 9478 1420 9825
intro 9826
gen 9827
mp 9437 9460 9828
intro 9829
dne 9830
intro 9831
intro 9832
intro 9833
gen 9834
gen 9835
gen 9836
gen 9837
mp 733 9424 9838
intro 9839
mp 642 1420 1420
intro 9841
intro 9842
mp 650 1420 9843
intro 9844
dne 9845
mp 642 1420 9846
mp 648 1420 1420
intro 9848
intro 9849
mp 650 1420 9850
intro 9851
dne 9852
+ 263 17
= 9854 9461
imp 9855 89
all 9856
imp 9857 89
= 8700 17
imp 9859 89
all 9860
+ 700 112
+ 8145 127
= 9862 9863
imp 9864 89
all 9865
imp 9866 89
* 8 8109
+ 9868 112
= 9854 9869
spec 9865 8 1420
* 18 8140
+ 9872 127
= 5172 9873
* 5 8109
+ 9875 112
= 1 700
refl 263
law 9878
subst 9877 263 9876 1420 9879
* 17 8140
+ 9881 127
+ 9882 1
= 9883 9873
* 8140 5
= 1 9885
refl 8700
law 9887
subst 9886 8700 17 1420 9888
subst 3985 17 8700 9889 3997
+ 9882 9885
= 9891 1
* 127 341
* 1 9893
* 5 9893
+ 342 112
+ 9895 9896
+ 5 9897
+ 3022 9898
+ 9894 9899
+ 1 9900
= 1 9873
= 9873 1
+ 9895 342
+ 5 9904
+ 3022 9905
+ 9894 9906
+ 1 9907
+ 9908 112
* 341 263
* 5 9910
* 17 9910
+ 9912 5661
+ 17 9913
+ 992 9914
+ 9911 9915
+ 5 9916
+ 9917 127
= 9918 1
+ 9907 112
+ 1 9920
+ 9916 127
+ 5 9922
= 9923 8
= 9922 1
+ 9906 112
+ 9894 9926
+ 9915 127
+ 9911 9928
+ 9911 1
= 9929 9930
= 9928 1
+ 9905 112
+ 3022 9933
+ 9914 127
+ 992 9935
+ 992 1
= 9936 9937
= 9935 1
+ 9904 112
+ 5 9940
+ 9913 127
+ 17 9942
= 9943 25
+ 9913 1
+ 5661 1
+ 9912 9946
= 9945 9947
* 263 700
* 112 9949
+ 9950 5
+ 9951 1
+ 9950 8
= 9952 9953
all 9954
spec 23 9895 1420
spec 9955 342 9956
spec 9948 112 9957
refl 9941
law 9959
subst 9944 9940 9897 9958 9960
+ 9914 1
+ 17 9945
= 9962 9963
+ 112 8
= 159 9965
all 9966
spec 23 5 1420
spec 9967 9904 9968
spec 9964 112 9969
subst 9939 9941 9898 9961 9970
refl 9934
law 9972
subst 9938 9933 9898 9971 9973
+ 9915 1
+ 992 9962
= 9975 9976
* 17 700
+ 9978 5
+ 9979 1
+ 9978 8
= 9980 9981
all 9982
spec 23 3022 1420
spec 9983 9905 9984
spec 9977 112 9985
subst 9932 9934 9899 9974 9986
refl 9927
law 9988
subst 9931 9926 9899 9987 9989
+ 9916 1
+ 9911 9975
= 9991 9992
* 17 9949
+ 9994 5
+ 9995 1
+ 9994 8
= 9996 9997
all 9998
spec 23 9894 1420
spec 9999 9906 10000
spec 9993 112 10001
subst 9925 9927 9900 9990 10002
refl 9921
law 10004
subst 9924 9920 9900 10003 10005
+ 9917 1
+ 5 9991
= 10007 10008
spec 23 1 1420
spec 22 9907 10010
spec 10009 112 10011
subst 9919 9921 9901 10006 10012
= 9873 3549
= 9872 1
+ 9893 341
+ 51 10016
* 13 10017
+ 5 17
+ 9910 263
+ 51 10020
* 10019 10021
= 10022 1
+ 9894 3022
+ 1 10024
+ 10025 9905
+ 9911 992
+ 5 10027
+ 10028 9914
= 10029 1
+ 10024 9905
+ 1 10031
+ 10027 9914
+ 5 10033
= 10034 8
+ 10027 1
+ 9911 9937
= 10036 10037
spec 9999 3022 10000
spec 10038 9905 10039
refl 10032
law 10041
subst 10035 10031 9907 10040 10042
+ 10028 1
+ 5 10036
= 10044 10045
spec 22 10024 10010
spec 10046 9905 10047
subst 10030 10032 9908 10043 10048
* 1 10017
* 5 10017
+ 10050 10051
* 5 10021
* 17 10021
+ 10053 10054
= 10055 1
+ 10025 10051
+ 10028 10054
= 10058 10044
= 10054 1
* 5 51
* 5 10016
+ 10061 10062
* 17 51
* 17 10020
+ 10064 10065
= 10066 1
+ 5 10062
+ 17 10065
= 10069 25
+ 9910 1
* 17 10071
+ 9912 70
= 10072 10073
* 112 8
+ 148 448
= 10075 10076
all 10077
spec 74 5 1420
spec 10078 9893 10079
spec 10074 341 10080
refl 10068
law 10082
subst 10070 10062 9904 10081 10083
+ 1 10065
= 10066 10085
refl 10063
law 10087
subst 10086 10061 5 4888 10088
subst 10067 10068 9905 10084 10089
* 17 376
+ 10064 70
= 10091 10092
spec 10078 51 10079
spec 10093 10016 10094
subst 10060 10063 9905 10090 10095
refl 10057
law 10097
subst 10059 10051 9905 10096 10098
+ 1 10054
= 10055 10100
= 10053 1
* 1 10016
+ 52 10103
* 5 10020
+ 10061 10105
= 10106 1
+ 1 10103
+ 5 10105
= 10109 8
* 5 10071
+ 9911 59
= 10111 10112
spec 74 1 1420
spec 73 9893 10114
spec 10113 341 10115
refl 10108
law 10117
subst 10110 10103 10024 10116 10118
+ 1 10105
= 10106 10120
spec 53 1 1420
refl 10104
law 10123
subst 10121 52 1 10122 10124
subst 10107 10108 10025 10119 10125
* 5 376
+ 10061 59
= 10127 10128
spec 73 51 10114
spec 10129 10016 10130
subst 10102 10104 10025 10126 10131
refl 10052
law 10133
subst 10101 10050 10025 10132 10134
subst 10056 10057 10026 10099 10135
* 10019 1
+ 59 70
= 10137 10138
spec 80 1 1420
spec 79 5 10140
spec 10139 10017 10141
subst 10023 10052 10026 10136 10142
subst 10023 10026 9908 10049 10143
* 13 8109
* 10019 8140
= 10146 10137
= 8140 1
+ 10016 51
+ 10020 51
= 10150 1
+ 51 341
+ 9893 10152
+ 9910 376
+ 51 10071
= 10154 10155
+ 9949 8
+ 9949 1
+ 5 10158
= 10157 10159
all 10160
spec 34 9893 1420
spec 10161 51 10162
spec 10156 341 10163
+ 9893 5210
+ 263 51
+ 9910 10166
= 10167 10071
+ 1 263
= 1341 10169
spec 15 341 1420
spec 10170 51 10171
refl 10165
law 10173
subst 10168 5210 10152 10172 10174
+ 10020 1
+ 9910 1341
= 10176 10177
+ 9949 5
+ 10179 1
= 10180 10157
all 10181
spec 23 9893 1420
spec 10182 341 10183
spec 10178 51 10184
subst 10151 10165 10153 10175 10185
subst 10151 10153 10017 10164 10186
s 10016
= 1 10150
+ 10016 0
s 10190
+ 10020 0
s 10192
= 10193 193
add0 10016
law 10195
refl 10191
law 10197
subst 10194 10190 10016 10196 10198
addS 10016 0
law 10200
subst 10151 10191 10188 10199 10201
refl 10149
law 10203
subst 10189 10149 10188 10202 10204
= 8140 193
= 8139 1
* 3516 341
* 10152 263
= 10209 1
+ 341 9893
spec 10170 9893 10171
+ 9550 9893
* 51 263
+ 10214 9910
+ 1 9910
= 10215 10216
spec 56 341 1420
refl 10213
law 10219
subst 10217 9550 341 10218 10220
* 10152 1
+ 55 3021
= 10222 10223
spec 3540 127 3541
spec 10224 341 10225
subst 10210 10213 10211 10221 10226
subst 10210 10211 10016 10212 10227
= 8139 2361
= 740 1
= 1 5210
= 5210 1
= 4799 193
add0 127
law 10234
refl 3559
law 10236
subst 10233 3558 127 10235 10237
addS 127 0
law 10239
subst 10232 3559 309 10238 10240
refl 3553
law 10242
subst 10231 3553 309 10241 10243
subst 10230 3553 3516 5213 10244
refl 8108
law 10246
subst 10229 309 3516 10245 10247
subst 10207 10208 10016 10228 10248
refl 8109
law 10250
subst 10206 8108 10016 10249 10251
subst 10148 10188 10149 10205 10252
subst 10148 10149 10017 10187 10253
refl 10145
law 10255
subst 10147 8109 10017 10254 10256
= 9872 8145
spec 2904 1 2905
refl 9868
law 10260
subst 10258 8 13 10259 10261
subst 10015 10145 10018 10257 10262
subst 10015 10018 9908 10144 10263
refl 9869
law 10265
subst 10014 9868 9908 10264 10266
subst 9903 9909 9901 10013 10267
subst 9902 9869 9901 10268 10266
+ 9898 10025
+ 5661 127
+ 9912 10271
+ 17 10272
+ 10273 10028
= 10274 1
+ 3022 9897
+ 9894 10276
+ 1 10277
+ 5 10278
+ 992 10272
+ 9911 10280
+ 5 10281
+ 17 10282
= 10283 1
+ 5 10277
+ 1 10285
+ 17 10281
+ 5 10287
= 10288 8
= 10287 1
+ 5 10276
+ 9894 10291
+ 17 10280
+ 9911 10293
= 10294 9930
+ 17 9937
+ 992 25
= 10296 10297
+ 5 113
= 9965 10299
all 10300
spec 34 5 1420
spec 10301 3022 10302
spec 10298 9897 10303
refl 10292
law 10305
subst 10295 10291 9899 10304 10306
+ 17 9930
+ 9911 25
= 10308 10309
spec 10301 9894 10302
spec 10310 10276 10311
subst 10290 10292 9900 10307 10312
refl 10286
law 10314
subst 10289 10285 9900 10313 10315
spec 10301 1 10302
spec 32 10277 10317
subst 10284 10286 9901 10316 10318
+ 9897 10025
+ 5 10320
+ 10272 10028
+ 17 10322
= 10323 25
= 10322 1
+ 3022 9896
+ 9894 10326
+ 1 10327
+ 9895 10328
+ 992 10271
+ 9911 10330
+ 5 10331
+ 9912 10332
= 10333 1
+ 9895 10327
+ 1 10335
+ 9912 10331
+ 5 10337
= 10338 8
= 10337 1
+ 9895 10326
+ 9894 10341
+ 9912 10330
+ 9911 10343
= 10344 9930
+ 9912 9937
+ 9912 1
+ 992 10347
= 10346 10348
+ 9950 1
+ 5 10350
= 9953 10351
all 10352
spec 34 9895 1420
spec 10353 3022 10354
spec 10349 9896 10355
refl 10342
law 10357
subst 10345 10341 10276 10356 10358
+ 9912 9930
+ 9911 10347
= 10360 10361
spec 10353 9894 10354
spec 10362 10326 10363
subst 10340 10342 10277 10359 10364
refl 10336
law 10366
subst 10339 10335 10277 10365 10367
+ 9912 8
+ 5 10347
= 10369 10370
spec 10353 1 10354
spec 10371 10327 10372
subst 10334 10336 10278 10368 10373
+ 9896 10025
+ 9895 10375
+ 10271 10028
+ 9912 10377
= 10378 10347
= 10377 1
+ 3022 112
+ 9894 10381
+ 1 10382
+ 342 10383
+ 992 127
+ 9911 10385
+ 5 10386
+ 5661 10387
= 10388 1
+ 342 10382
+ 1 10390
+ 5661 10386
+ 5 10392
= 10393 8
= 10392 1
+ 342 10381
+ 9894 10396
+ 5661 10385
+ 9911 10398
= 10399 9930
+ 5661 9937
+ 992 9946
= 10401 10402
+ 6392 8
+ 6392 1
+ 5 10405
= 10404 10406
all 10407
spec 34 342 1420
spec 10408 3022 10409
spec 10403 112 10410
refl 10397
law 10412
subst 10400 10396 10326 10411 10413
+ 5661 9930
+ 9911 9946
= 10415 10416
spec 10408 9894 10409
spec 10417 10381 10418
subst 10395 10397 10327 10414 10419
refl 10391
law 10421
subst 10394 10390 10327 10420 10422
+ 5661 8
+ 5 9946
= 10424 10425
spec 10408 1 10409
spec 10426 10382 10427
subst 10389 10391 10328 10423 10428
+ 112 10025
+ 342 10430
+ 127 10028
+ 5661 10432
= 10433 9946
= 10432 1
+ 112 10024
+ 1 10436
+ 127 10027
+ 5 10438
= 10439 8
= 10438 1
+ 112 3022
+ 9894 10442
+ 127 992
+ 9911 10444
= 10445 9930
spec 3550 3022 3551
refl 10443
law 10448
subst 10446 10442 10381 10447 10449
+ 127 9930
+ 9911 128
= 10451 10452
+ 341 8
+ 5 1285
= 10454 10455
all 10456
spec 34 112 1420
spec 10457 9894 10458
spec 10453 3022 10459
subst 10441 10443 10382 10450 10460
refl 10437
law 10462
subst 10440 10436 10382 10461 10463
spec 10457 1 10458
spec 5204 10024 10465
subst 10435 10437 10383 10464 10466
refl 10431
law 10468
subst 10434 10430 10383 10467 10469
+ 10271 1
+ 5661 128
= 10471 10472
+ 6392 5
+ 10474 1
= 10475 10404
all 10476
spec 23 342 1420
spec 10477 112 10478
spec 10473 10025 10479
subst 10380 10431 10384 10470 10480
subst 10380 10384 10328 10429 10481
refl 10376
law 10483
subst 10379 10375 10328 10482 10484
+ 10272 1
+ 9912 10471
= 10486 10487
spec 9955 9896 9956
spec 10488 10025 10489
subst 10325 10376 10329 10485 10490
subst 10325 10329 10278 10374 10491
refl 10321
law 10493
subst 10324 10320 10278 10492 10494
+ 10273 1
+ 17 10486
= 10496 10497
spec 9967 9897 9968
spec 10498 10025 10499
subst 10275 10321 10279 10495 10500
subst 10275 10279 9901 10319 10501
+ 9898 8700
+ 10273 9885
= 10504 10496
= 9885 1
* 10017 1
* 10021 5
= 10508 1
* 10016 1
+ 55 10510
* 10020 5
+ 248 10512
= 10513 1
+ 1 10510
+ 5 10512
= 10516 8
= 10512 1
* 9893 1
+ 10519 3021
* 9910 5
+ 10521 2978
= 10522 1
+ 9894 3021
+ 9911 2978
= 10525 9930
* 263 1
= 10527 2361
spec 66 341 1420
spec 10528 1 10529
refl 10524
law 10531
subst 10526 3021 3022 10530 10532
+ 1 2978
= 10522 10534
= 10521 1
* 127 3022
* 341 992
= 10538 1
* 3374 341
* 342 1
* 5 3021
= 10541 10542
spec 85 127 5079
spec 10543 341 10544
* 3373 341
* 3598 263
= 10547 2361
spec 3023 1 3024
refl 10546
law 10550
subst 10548 3373 3374 10549 10551
= 1 10547
* 2978 1
* 263 59
= 10554 10555
all 10556
spec 86 127 1420
spec 10557 1 10558
spec 5093 341 10559
subst 10553 10546 10537 10560 10551
subst 10539 10546 10540 10552 10561
subst 10539 10540 9894 10545 10562
* 127 3021
* 341 2978
= 10565 3021
refl 10564
law 10567
subst 10566 3021 3022 10530 10568
* 9910 1
* 341 10527
= 10570 10571
spec 10557 341 10558
spec 10572 1 10573
subst 10536 10564 10537 10569 10574
subst 10536 10537 9894 10563 10575
refl 10520
law 10577
subst 10535 10519 9894 10576 10578
subst 10523 10524 10024 10533 10579
* 10020 1
+ 10570 10527
= 10581 10582
* 10179 1
* 9949 1
+ 10585 59
= 10584 10586
all 10587
spec 80 9893 1420
spec 10588 341 10589
spec 10583 1 10590
subst 10518 10520 10024 10580 10591
refl 10515
law 10593
subst 10517 10510 10024 10592 10594
+ 1 10512
= 10513 10596
spec 56 1 1420
refl 10511
law 10599
subst 10597 55 1 10598 10600
subst 10514 10515 10025 10595 10601
* 10021 1
+ 55 10581
= 10603 10604
spec 3540 10016 3541
spec 10605 1 10606
subst 10509 10511 10025 10602 10607
= 9885 64
subst 10609 8109 10017 10254 9888
subst 10506 10507 10025 10608 10610
refl 10503
law 10612
subst 10505 8700 10025 10611 10613
+ 1 9885
= 9891 10615
= 9882 1
= 9882 3549
= 9881 1
= 9881 70
refl 9875
law 10621
subst 10620 8109 10017 10254 10622
subst 10619 10051 9905 10096 10623
refl 9876
law 10625
subst 10618 9875 9905 10624 10626
subst 10617 9933 9898 9971 10627
+ 9876 8700
refl 10629
law 10630
subst 10616 9876 9898 10628 10631
subst 9892 10503 10270 10614 10632
subst 9892 10270 9901 10502 10633
subst 9892 9901 9869 10269 10634
subst 9884 8700 17 9890 10635
subst 9874 9876 263 9880 10636
mp 9870 9871 10637
intro 10638
mp 9867 1420 10639
intro 10640
gen 10641
mp 9861 1420 10642
intro 10643
dne 10644
mp 9858 1420 10645
intro 10646
gen 10647
mp 647 9853 10648
intro 10649
dne 10650
mp 661 9847 10651
intro 10652
intro 10653
intro 10654
gen 10655
gen 10656
gen 10657
gen 10658
gen 10659
mp 671 9840 10660
intro 10661
+ 4795 17
* 311 10663
+ 112 10664
= 10665 1
* 1 3360
* 17 112
* 1 10668
* 112 112
* 17 10670
* 1 10671
+ 17 10668
+ 5 10673
+ 10672 10674
+ 10669 10675
+ 10667 10676
+ 64 10677
* 5 10663
+ 10679 112
* 10680 309
+ 10681 17
= 1 10682
= 10682 1
+ 10672 10673
+ 10669 10685
+ 10667 10686
+ 64 10687
+ 10688 5
* 5 17
* 5 3365
* 112 127
* 5 10692
* 127 127
* 112 10694
* 5 10695
+ 112 10692
+ 10696 10697
+ 10693 10698
+ 10691 10699
+ 10690 10700
+ 10701 17
= 10702 1
+ 10687 5
+ 64 10704
+ 10700 17
+ 10690 10706
+ 10690 1
= 10707 10708
= 10706 1
+ 10686 5
+ 10667 10711
+ 10699 17
+ 10691 10713
+ 10691 1
= 10714 10715
= 10713 1
+ 10685 5
+ 10669 10718
+ 10698 17
+ 10693 10720
+ 10693 1
= 10721 10722
= 10720 1
+ 10673 5
+ 10672 10725
+ 10697 17
+ 10696 10727
+ 10696 1
= 10728 10729
= 10727 1
+ 5 10668
+ 17 10732
+ 112 25
+ 17 113
= 10734 10735
spec 5205 5 5206
spec 10736 10668 10737
+ 10668 5
+ 17 10739
+ 10692 17
+ 112 10741
= 10742 113
+ 10692 1
+ 1 10692
= 10744 10745
spec 15 10668 1420
spec 10746 5 10747
refl 10740
law 10749
subst 10743 10739 10732 10748 10750
+ 10697 1
+ 112 10744
= 10752 10753
spec 5223 10668 5224
spec 10754 5 10755
subst 10731 10740 10733 10751 10756
subst 10731 10733 10674 10738 10757
refl 10726
law 10759
subst 10730 10725 10674 10758 10760
+ 10698 1
+ 10696 10752
= 10762 10763
* 341 341
* 127 10765
* 17 10766
+ 10767 5
+ 10768 1
+ 10767 8
= 10769 10770
all 10771
spec 23 10672 1420
spec 10772 10673 10773
spec 10764 5 10774
subst 10724 10726 10675 10761 10775
refl 10719
law 10777
subst 10723 10718 10675 10776 10778
+ 10699 1
+ 10693 10762
= 10780 10781
* 17 9893
+ 10783 5
+ 10784 1
+ 10783 8
= 10785 10786
all 10787
spec 23 10669 1420
spec 10788 10685 10789
spec 10782 5 10790
subst 10717 10719 10676 10779 10791
refl 10712
law 10793
subst 10716 10711 10676 10792 10794
+ 10700 1
+ 10691 10780
= 10796 10797
* 17 952
+ 10799 5
+ 10800 1
+ 10799 8
= 10801 10802
all 10803
spec 23 10667 1420
spec 10804 10686 10805
spec 10798 5 10806
subst 10710 10712 10677 10795 10807
refl 10705
law 10809
subst 10709 10704 10677 10808 10810
+ 10701 1
+ 10690 10796
= 10812 10813
+ 10739 1
+ 10668 8
= 10815 10816
all 10817
spec 23 64 1420
spec 10818 10687 10819
spec 10814 5 10820
subst 10703 10705 10678 10811 10821
= 10682 42
= 10681 1
+ 10669 17
+ 64 10825
* 10826 3514
+ 10693 112
+ 10690 10828
* 10829 3516
= 10830 1
+ 64 10667
+ 10832 10686
+ 10690 10691
+ 10834 1
+ 10690 10715
= 10835 10836
spec 10818 10667 10819
spec 10837 10686 10838
* 64 3514
* 10825 3514
+ 10840 10841
* 10690 3516
* 10828 3516
+ 10843 10844
= 10845 1
+ 10832 10841
+ 10834 10844
= 10848 10835
= 10844 1
+ 10669 10672
+ 10851 10673
+ 10693 10696
+ 10853 1
+ 10693 10729
= 10854 10855
spec 10788 10672 10789
spec 10856 10673 10857
* 10669 3514
* 17 3514
+ 10859 10860
* 10693 3516
* 112 3516
+ 10862 10863
= 10864 1
+ 10851 10860
+ 10853 10863
= 10867 10854
= 10863 1
+ 10064 10668
* 112 51
+ 10871 10692
= 10872 10745
spec 53 17 1420
refl 10870
law 10875
subst 10873 10064 17 10874 10876
* 112 376
+ 10871 448
= 10878 10879
* 127 8
+ 2974 3373
= 10881 10882
all 10883
spec 74 17 1420
spec 10884 51 10885
spec 10880 112 10886
subst 10869 10870 10673 10877 10887
refl 10866
law 10889
subst 10868 10860 10673 10888 10890
+ 1 10863
= 10864 10892
= 10862 1
* 10669 51
* 10669 112
+ 10895 10896
* 10693 51
* 10693 127
+ 10898 10899
= 10900 1
+ 10669 10896
+ 10693 10899
= 10903 10722
= 10899 1
* 10668 112
* 1 10906
* 10692 127
* 5 10908
= 10909 59
* 10692 1
* 112 3373
= 10911 10912
all 5090
spec 86 17 1420
spec 10914 112 10915
spec 10913 112 10916
refl 10907
law 10918
subst 10910 10906 10671 10917 10919
* 10693 1
* 5 10911
= 10921 10922
spec 85 10668 5079
spec 10923 112 10924
subst 10905 10907 10672 10920 10925
refl 10902
law 10927
subst 10904 10896 10672 10926 10928
+ 1 10899
= 10900 10930
spec 53 10669 1420
refl 10897
law 10933
subst 10931 10895 10669 10932 10934
subst 10901 10902 10851 10929 10935
* 10693 376
+ 10898 10921
= 10937 10938
* 10783 8
* 10783 5
* 10783 1
+ 10941 10942
= 10940 10943
all 10944
spec 74 10669 1420
spec 10945 51 10946
spec 10939 112 10947
subst 10894 10897 10851 10936 10948
refl 10861
law 10950
subst 10893 10859 10851 10949 10951
subst 10865 10866 10852 10891 10952
* 10828 1
+ 10921 448
= 10954 10955
* 10784 1
+ 10942 59
= 10957 10958
all 10959
spec 80 10669 1420
spec 10960 17 10961
spec 10956 3514 10962
subst 10850 10861 10852 10953 10963
subst 10850 10852 10686 10858 10964
refl 10847
law 10966
subst 10849 10841 10686 10965 10967
+ 1 10844
= 10845 10969
= 10843 1
* 64 51
* 64 112
+ 10972 10973
* 10690 51
* 10690 127
+ 10975 10976
= 10977 1
+ 64 10973
+ 10690 10976
= 10980 10708
* 10690 1
* 5 70
= 10982 10983
spec 85 5 5079
spec 10984 112 10985
refl 10979
law 10987
subst 10981 10973 10667 10986 10988
+ 1 10976
= 10977 10990
spec 53 64 1420
refl 10974
law 10993
subst 10991 10972 64 10992 10994
subst 10978 10979 10832 10989 10995
* 10690 376
+ 10975 10982
= 10997 10998
* 10668 8
* 10668 5
* 10668 1
+ 11001 11002
= 11000 11003
all 11004
spec 74 64 1420
spec 11005 51 11006
spec 10999 112 11007
subst 10971 10974 10832 10996 11008
refl 10842
law 11010
subst 10970 10840 10832 11009 11011
subst 10846 10847 10833 10968 11012
* 10829 1
+ 10982 10954
= 11014 11015
* 10739 1
+ 11002 59
= 11017 11018
all 11019
spec 80 64 1420
spec 11020 10825 11021
spec 11016 3514 11022
subst 10831 10842 10833 11013 11023
subst 10831 10833 10688 10839 11024
* 10826 307
* 10829 309
= 11027 11014
refl 11026
law 11029
subst 11028 307 3514 3572 11030
* 1 309
= 10681 11032
= 10680 1
+ 64 10669
+ 11035 17
+ 10690 10693
+ 11037 1
+ 10690 10722
= 11038 11039
spec 10818 10669 10819
spec 11040 17 11041
= 10680 5172
= 10679 1
* 1 10732
* 5 25
+ 10690 59
= 11046 11047
spec 73 5 10114
spec 11048 10668 11049
= 10679 59
= 10663 1
= 10663 42
spec 3375 17 3376
refl 627
law 11055
subst 11053 535 10668 11054 11056
subst 11052 10739 10732 10748 11057
refl 630
law 11059
subst 11051 627 10732 11058 11060
subst 11044 11045 11035 11050 11061
refl 631
law 11063
subst 11043 630 11035 11062 11064
subst 11034 11036 10826 11042 11065
refl 632
law 11067
subst 11033 631 10826 11066 11068
subst 10824 11026 10827 11031 11069
subst 10824 10827 10688 11025 11070
refl 633
law 11072
subst 10823 632 10688 11071 11073
subst 10684 10689 10678 10822 11074
subst 10683 633 10678 11075 11073
+ 10672 10732
+ 10669 11077
+ 10667 11078
+ 64 11079
+ 17 11080
+ 17 10692
+ 10696 11082
+ 10693 11083
+ 10691 11084
+ 10690 11085
+ 112 11086
= 11087 1
+ 17 11079
+ 64 11089
+ 112 11085
+ 10690 11091
= 11092 10708
= 11091 1
+ 17 11078
+ 10667 11095
+ 112 11084
+ 10691 11097
= 11098 10715
= 11097 1
+ 17 11077
+ 10669 11101
+ 112 11083
+ 10693 11103
= 11104 10722
= 11103 1
+ 10672 10733
+ 112 11082
+ 10696 11108
= 11109 10729
refl 11107
law 11111
subst 11110 10733 10674 10738 11112
+ 112 10729
+ 10696 113
= 11114 11115
spec 5205 10672 5206
spec 11116 10732 11117
subst 11106 11107 10675 11113 11118
refl 11102
law 11120
subst 11105 11101 10675 11119 11121
+ 112 10722
+ 10693 113
= 11123 11124
spec 5205 10669 5206
spec 11125 11077 11126
subst 11100 11102 10676 11122 11127
refl 11096
law 11129
subst 11099 11095 10676 11128 11130
+ 112 10715
+ 10691 113
= 11132 11133
spec 5205 10667 5206
spec 11134 11078 11135
subst 11094 11096 10677 11131 11136
refl 11090
law 11138
subst 11093 11089 10677 11137 11139
+ 112 10708
+ 10690 113
= 11141 11142
spec 5205 64 5206
spec 11143 11079 11144
subst 11088 11090 10678 11140 11145
= 10665 113
= 10664 1
+ 1 1113
+ 51 11149
* 11150 10732
+ 5 2865
+ 51 11152
* 11153 11082
= 11154 1
+ 10667 10851
+ 64 11156
+ 10732 11157
+ 10691 10853
+ 10690 11159
+ 11082 11160
= 11161 1
+ 10672 10668
+ 10669 11163
+ 10667 11164
+ 64 11165
+ 5 11166
+ 10696 10692
+ 10693 11168
+ 10691 11169
+ 10690 11170
+ 17 11171
= 11172 1
+ 5 11165
+ 64 11174
+ 17 11170
+ 10690 11176
= 11177 10708
= 11176 1
+ 5 11164
+ 10667 11180
+ 17 11169
+ 10691 11182
= 11183 10715
= 11182 1
+ 5 11163
+ 10669 11186
+ 17 11168
+ 10693 11188
= 11189 10722
+ 17 10729
+ 10696 25
= 11191 11192
spec 10301 10672 10302
spec 11193 10668 11194
refl 11187
law 11196
subst 11190 11186 11077 11195 11197
+ 17 10722
+ 10693 25
= 11199 11200
spec 10301 10669 10302
spec 11201 11163 11202
subst 11185 11187 11078 11198 11203
refl 11181
law 11205
subst 11184 11180 11078 11204 11206
+ 17 10715
+ 10691 25
= 11208 11209
spec 10301 10667 10302
spec 11210 11164 11211
subst 11179 11181 11079 11207 11212
refl 11175
law 11214
subst 11178 11174 11079 11213 11215
+ 17 10708
+ 10690 25
= 11217 11218
spec 10301 64 10302
spec 11219 11165 11220
subst 11173 11175 11080 11216 11221
+ 10668 11157
+ 5 11223
+ 10692 11160
+ 17 11225
= 11226 25
= 11225 1
+ 10668 11156
+ 64 11229
+ 10692 11159
+ 10690 11231
= 11232 10708
= 11231 1
+ 10668 10851
+ 10667 11235
+ 10692 10853
+ 10691 11237
= 11238 10715
= 11237 1
+ 10668 10672
+ 10669 11241
+ 10692 10696
+ 10693 11243
= 11244 10722
spec 10746 10672 10747
refl 11242
law 11247
subst 11245 11241 11163 11246 11248
+ 10692 10722
+ 10693 10744
= 11250 11251
+ 9893 8
+ 9893 1
+ 5 11254
= 11253 11255
all 11256
spec 34 10668 1420
spec 11257 10669 11258
spec 11252 10672 11259
subst 11240 11242 11164 11249 11260
refl 11236
law 11262
subst 11239 11235 11164 11261 11263
+ 10692 10715
+ 10691 10744
= 11265 11266
spec 11257 10667 11258
spec 11267 10851 11268
subst 11234 11236 11165 11264 11269
refl 11230
law 11271
subst 11233 11229 11165 11270 11272
+ 10692 10708
+ 10690 10744
= 11274 11275
spec 11257 64 11258
spec 11276 11156 11277
subst 11228 11230 11166 11273 11278
refl 11224
law 11280
subst 11227 11223 11166 11279 11281
+ 11082 1
+ 17 10744
= 11283 11284
spec 9967 10668 9968
spec 11285 11157 11286
subst 11162 11224 11167 11282 11287
subst 11162 11167 11080 11222 11288
* 51 10732
* 11149 10732
+ 11290 11291
* 51 11082
* 11152 11082
+ 11293 11294
= 11295 1
+ 10732 11291
+ 11082 11294
= 11298 11283
= 11294 1
+ 10667 10672
+ 11035 11301
+ 10691 10696
+ 11037 11303
= 11304 1
+ 10669 11301
+ 64 11306
+ 10693 11303
+ 10690 11308
= 11309 10708
+ 10693 10715
+ 10691 10722
= 11311 11312
+ 10783 1
+ 5 11314
= 10786 11315
all 11316
spec 34 10669 1420
spec 11317 10667 11318
spec 11313 10672 11319
refl 11307
law 11321
subst 11310 11306 11156 11320 11322
spec 11040 11301 11041
subst 11305 11307 11157 11323 11324
* 1113 10732
+ 11045 11326
* 5 11082
* 2865 11082
+ 11328 11329
= 11330 1
+ 11035 11326
+ 11037 11329
= 11333 11038
= 11329 1
* 1113 5
* 1113 10668
+ 11336 11337
* 2865 17
* 2865 10692
+ 11339 11340
= 11341 1
+ 10667 11337
+ 10691 11340
= 11344 10715
= 11340 1
* 112 10668
* 1 11347
* 127 10692
* 5 11349
= 11350 59
= 11349 1
* 535 112
* 4795 127
= 11354 3374
refl 11353
law 11356
subst 11355 535 10668 11054 11357
= 1 11354
* 4795 1
* 127 448
= 11360 11361
spec 5094 17 5095
spec 11362 112 11363
subst 11359 11353 11347 11364 11357
subst 11352 11353 10906 11358 11365
subst 11352 10906 10671 10917 11366
refl 11348
law 11368
subst 11351 11347 10671 11367 11369
spec 5078 10668 5080
subst 11346 11348 10672 11370 11371
refl 11343
law 11373
subst 11345 11337 10672 11372 11374
+ 1 11340
= 11341 11376
= 11339 1
* 1 148
* 5 146
= 11380 59
refl 11379
law 11382
subst 11381 148 3360 3377 11383
spec 5078 5 5080
subst 11378 11379 10667 11384 11385
refl 11338
law 11387
subst 11377 11336 10667 11386 11388
subst 11342 11343 11301 11375 11389
* 2865 25
+ 11339 5076
= 11391 11392
* 2832 8
* 2832 5
* 2832 1
+ 11395 11396
= 11394 11397
all 11398
spec 74 1113 1420
spec 11399 5 11400
spec 11393 10668 11401
subst 11335 11338 11301 11390 11402
refl 11332
law 11404
subst 11334 11326 11301 11403 11405
+ 1 11329
= 11330 11407
refl 11327
law 11409
subst 11408 11045 11035 11050 11410
subst 11331 11332 11302 11406 11411
* 11152 1
+ 59 5076
= 11413 11414
spec 79 1113 10140
spec 11415 10732 11416
subst 11300 11327 11302 11412 11417
subst 11300 11302 11157 11325 11418
refl 11297
law 11420
subst 11299 11291 11157 11419 11421
+ 1 11294
= 11295 11423
= 11293 1
* 51 10668
+ 248 11426
* 51 10692
+ 2869 11428
= 11429 1
+ 5 11426
+ 17 11428
= 11432 25
spec 56 10668 1420
refl 11431
law 11435
subst 11433 11426 10668 11434 11436
+ 1 11428
= 11429 11438
refl 11427
law 11440
subst 11439 248 5 2927 11441
subst 11430 11431 10732 11437 11442
* 51 25
+ 2869 55
= 11444 11445
* 51 8
+ 248 55
= 11447 11448
all 11449
spec 74 51 1420
spec 11450 5 11451
spec 11446 10668 11452
subst 11425 11427 10732 11443 11453
refl 11292
law 11455
subst 11424 11290 10732 11454 11456
subst 11296 11297 11158 11422 11457
* 11153 1
+ 55 11413
= 11459 11460
spec 3540 11149 3541
spec 11461 10732 11462
subst 11155 11292 11158 11458 11463
subst 11155 11158 11080 11289 11464
* 11150 627
* 11153 10663
= 11467 11459
refl 11466
law 11469
subst 11468 627 10732 11058 11470
* 1 10663
= 10664 11472
= 311 1
+ 11149 51
+ 11152 51
= 11476 1
+ 51 1113
+ 1 11478
+ 5 376
+ 51 8
= 11480 11481
spec 34 1 1420
spec 33 51 11483
spec 11482 1113 11484
+ 1113 51
+ 1 11486
+ 2865 51
+ 5 11488
= 11489 8
+ 2865 1
+ 1 2865
= 11491 11492
spec 15 1113 1420
spec 11493 51 11494
refl 11487
law 11496
subst 11490 11486 11478 11495 11497
+ 11152 1
+ 5 11491
= 11499 11500
spec 22 1113 10010
spec 11501 51 11502
subst 11477 11487 11479 11498 11503
subst 11477 11479 11150 11485 11504
s 11149
= 1 11476
+ 11149 0
s 11508
+ 11152 0
s 11510
= 11511 193
add0 11149
law 11513
refl 11509
law 11515
subst 11512 11508 11149 11514 11516
addS 11149 0
law 11518
subst 11477 11509 11506 11517 11519
refl 11475
law 11521
subst 11507 11475 11506 11520 11522
= 311 193
= 310 1
* 3514 1
* 3516 5
= 11527 1
+ 55 448
+ 248 2974
= 11530 1
+ 1 448
+ 5 2974
= 11533 8
refl 11532
law 11535
subst 11534 448 1113 5083 11536
+ 1 2974
= 11530 11538
refl 11529
law 11540
subst 11539 55 1 10598 11541
subst 11531 11532 11149 11537 11542
spec 3536 1 3542
subst 11528 11529 11149 11543 11544
= 310 64
refl 490
law 11547
subst 11546 307 3514 3572 11548
subst 11525 11526 11149 11545 11549
refl 626
law 11551
subst 11524 490 11149 11550 11552
subst 11474 11506 11475 11523 11553
subst 11474 11475 11150 11505 11554
refl 628
law 11556
subst 11473 626 11150 11555 11557
subst 11148 11466 11151 11471 11558
subst 11148 11151 11080 11465 11559
refl 629
law 11561
subst 11147 628 11080 11560 11562
subst 10666 11081 10678 11146 11563
subst 10666 10678 633 11076 11564
gen 11565
gen 11566
gen 11567
gen 11568
mp 638 10662 11569
intro 11570
imp 605 9433
all 11572
imp 11573 89
all 11574
imp 11575 89
imp 204 11576
all 11577
spec 11577 1 1420
spec 92 1 1420
mp 92 11579 11580
intro 11581
imp 489 9433
all 11583
imp 11584 89
all 11585
imp 11586 89
imp 219 11587
imp 11577 11588
all 11589
= 7 0
imp 11591 89
all 11592
imp 11593 89
imp 11594 616
all 11595
imp 11596 89
all 11597
imp 11598 89
imp 97 11599
ind 11577
* 6 112
s 11602
* 11603 1
* 269 0
s 11605
= 11604 11606
imp 11607 89
all 11608
imp 11609 89
imp 11594 11610
all 11611
spec 11597 0 1420
imp 97 186
imp 399 11614
spec 1813 0 1814
spec 11615 1 11616
mp 11594 11617 1420
spec 97 1 1420
mp 97 11618 11619
mp 180 1796 11620
intro 11621
dne 11622
intro 11623
gen 11624
mp 11612 11613 11625
intro 11626
intro 11627
mp 11600 11601 11628
spec 8659 5 8660
mp 102 11630 8662
mp 219 11631 1420
mp 204 1420 11632
= 7 309
imp 11634 89
all 11635
imp 11636 89
* 8140 17
s 11638
= 9443 11639
imp 11640 89
all 11641
imp 11642 89
imp 11637 11643
all 11644
imp 11645 89
all 11646
imp 11647 89
* 566 5
= 11649 9639
imp 11650 89
all 11651
imp 11652 89
imp 11653 89
all 11654
* 695 5
= 11656 9650
imp 11657 89
all 11658
imp 11659 89
imp 11660 89
all 11661
imp 11662 89
imp 340 11663
imp 9578 11664
imp 8138 11665
imp 1266 11666
imp 7720 8184
imp 380 11668
all 11669
* 842 5
s 9675
= 11671 11672
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
imp 219 11679
imp 8265 11680
imp 11670 11681
imp 3063 11682
all 11683
= 59 847
imp 11685 89
all 11686
imp 11687 89
imp 550 11688
imp 380 11689
all 11690
* 875 5
* 7446 1
s 11693
= 11692 11694
imp 11695 89
all 11696
imp 11697 89
imp 11698 89
all 11699
imp 11700 89
imp 219 11701
imp 561 11702
imp 11691 11703
imp 2410 11704
all 11705
all 11706
spec 582 112 1420
spec 11707 17 11708
spec 11684 17 11709
spec 11667 5 11710
mp 546 11711 1420
mp 557 11712 1420
spec 92 17 1420
mp 2060 11713 11714
mp 896 11715 1420
= 7 740
imp 11717 89
all 11718
imp 11719 89
* 9780 17
s 11721
= 9808 11722
imp 11723 89
all 11724
imp 11725 89
imp 11720 11726
all 11727
imp 11728 89
all 11729
imp 11730 89
= 7 944
imp 11732 89
all 11733
imp 11734 89
* 8409 1
* 8440 17
s 11737
= 11736 11738
imp 11739 89
all 11740
imp 11741 89
imp 11735 11742
all 11743
imp 11744 89
all 11745
imp 11746 89
* 127 11722
+ 11748 17
* 9780 11749
s 11750
= 9808 11751
imp 11752 89
all 11753
imp 11754 89
imp 11720 11755
all 11756
* 17 9639
+ 11758 1
spec 11745 11759 1420
* 875 1
= 11761 5
imp 11762 89
all 11763
imp 11764 89
s 9885
* 9492 11766
* 112 11766
+ 11768 5
* 8140 11769
s 11770
= 1 11751
* 9780 1
s 11773
* 127 11774
+ 11775 1
* 9780 11776
s 11777
* 9782 11774
= 11778 11779
* 8440 1
s 11781
* 5 11782
+ 11783 1
* 8440 11784
s 11785
* 8440 5
s 11787
* 11788 11782
= 11786 11789
all 11790
spec 593 8140 1420
spec 11791 112 11792
spec 11780 5 11793
refl 11771
law 11795
subst 11772 11771 11767 11794 11796
= 1 127
imp 11798 89
* 9782 11722
= 9808 11800
imp 11801 89
all 11802
imp 11803 89
* 8440 341
s 11805
= 11761 11806
imp 11807 89
all 11808
imp 11809 89
* 11806 5
= 11761 11811
imp 11812 89
all 11813
imp 11814 89
imp 11810 11815
= 9732 17
imp 11817 89
all 11818
imp 11819 89
= 9732 69
imp 11821 89
all 11822
imp 11823 89
imp 11820 11824
all 11825
* 193 263
s 11827
spec 459 11828 1420
spec 11826 9492 11829
spec 11816 11766 11830
= 11736 11806
imp 11832 89
all 11833
imp 11834 89
imp 1340 11835
spec 11836 1 1420
spec 210 1 1420
spec 209 127 11838
spec 462 1 1420
spec 461 127 11840
mp 11720 11841 1420
mp 2653 11839 11842
mp 11799 11843 1420
mp 1493 11837 11844
mp 9812 11831 11845
mp 11804 1420 11846
intro 11847
* 8440 112
s 11849
* 11806 11850
= 11736 11851
imp 11852 89
all 11853
imp 11854 89
subst 4178 1 127 1420 4180
* 944 847
s 11857
* 11858 1
= 11859 5
imp 11860 89
all 11861
imp 11862 89
* 11766 9492
= 1 11800
* 9782 1
* 1 9782
= 11866 11867
spec 66 9492 1420
spec 11868 11766 11869
refl 11767
law 11871
subst 11865 11767 11864 11870 11872
* 7416 1
= 11874 11722
imp 11875 89
all 11876
imp 11877 89
= 11859 11850
imp 11879 89
all 11880
imp 11881 89
* 11850 5
= 11859 11883
imp 11884 89
all 11885
imp 11886 89
imp 11882 11887
* 1867 283
s 11889
* 11890 1
= 11891 17
imp 11892 89
all 11893
imp 11894 89
= 11891 69
imp 11896 89
all 11897
imp 11898 89
imp 11895 11899
all 11900
spec 459 7387 1420
spec 11901 11766 11902
spec 11888 9492 11903
* 7387 17
= 11905 11766
spec 11876 17 1420
mp 11906 11907 1420
intro 11908
mp 11878 11904 11909
subst 11863 11864 11767 11873 11910
subst 11855 127 1 11856 11911
mp 11804 1420 11912
intro 11913
mp 11799 11848 11914
intro 11915
dne 11916
subst 11765 11767 11771 11797 11917
intro 11918
gen 11919
mp 11757 11760 11920
intro 11921
mp 11747 1420 11922
intro 11923
gen 11924
mp 11652 1420 11925
intro 11926
dne 11927
mp 11731 1420 11928
intro 11929
gen 11930
mp 11655 11716 11931
intro 11932
dne 11933
mp 11648 1420 11934
intro 11935
gen 11936
mp 11575 11633 11937
intro 11938
dne 11939
intro 11940
intro 11941
gen 11942
mp 11590 11629 11943
mp 11578 11582 11944
intro 11945
intro 11946
gen 11947
gen 11948
mp 625 11571 11949
intro 11950
* 17 3326
+ 11952 5
* 112 11953
s 11954
= 11955 1
* 17 17
* 5 11957
* 1 11958
+ 3545 10690
+ 11959 11960
+ 51 11961
s 535
* 11963 3326
= 1 11964
= 11964 1
+ 51 10690
+ 51 3545
* 11967 11968
+ 51 10668
* 11970 3361
= 11971 1
+ 11959 10690
+ 11968 11973
* 5 10671
+ 11975 10668
+ 3361 11976
= 11977 1
+ 3545 11973
+ 51 11979
+ 3360 11976
+ 51 11981
= 11982 376
+ 11975 1
+ 3360 11984
+ 3360 1
+ 11975 11986
= 11985 11987
+ 3365 8
+ 5 3366
= 11989 11990
all 11991
spec 34 3545 1420
spec 11992 11959 11993
spec 11988 10690 11994
refl 11980
law 11996
subst 11983 11979 11961 11995 11997
+ 3361 1
+ 51 11986
= 11999 12000
+ 2900 1
= 12002 11481
all 12003
spec 23 51 1420
spec 12004 3545 12005
spec 12001 11973 12006
subst 11978 11980 11962 11998 12007
* 51 11968
* 10690 11968
+ 12009 12010
* 51 3361
* 10668 3361
+ 12012 12013
= 12014 1
+ 11968 12010
+ 3361 12013
= 12017 11999
= 12013 1
+ 10690 11959
+ 10668 1
+ 1 10668
= 12021 12022
spec 15 10690 1420
spec 12023 11959 12024
* 10690 3545
+ 10975 12026
* 10668 51
* 10668 3360
+ 12028 12029
= 12030 1
+ 10690 12026
+ 10668 12029
= 12033 12021
= 12029 1
* 1 11957
* 5 12036
* 5 10670
* 17 12038
= 12039 1
* 64 11957
spec 10984 11957 10985
* 59 11957
* 69 10670
* 1 10670
= 12044 12045
= 70 3545
spec 66 5 1420
spec 12047 1 12048
refl 12043
law 12050
subst 12046 59 64 12049 12051
= 1 12044
* 148 1
* 112 59
= 12054 12055
all 12056
spec 86 5 1420
spec 12057 1 12058
spec 84 11957 12059
subst 12053 12043 12037 12060 12051
subst 12040 12043 12041 12052 12061
subst 12040 12041 11959 12042 12062
* 17 3545
* 5 12064
* 112 3360
* 17 12066
= 12067 70
= 12066 1
* 3545 17
* 3360 1
* 5 448
= 12071 12072
spec 85 17 5079
spec 12073 17 12074
* 70 17
* 148 112
= 12077 1113
= 448 1113
spec 66 17 1420
spec 12079 1 12080
refl 12076
law 12082
subst 12078 70 3545 12081 12083
= 1 12077
spec 10914 1 10915
spec 12056 17 12086
subst 12085 12076 12064 12087 12083
subst 12069 12076 12070 12084 12088
subst 12069 12070 12036 12075 12089
refl 12065
law 12091
subst 12068 12064 12036 12090 12092
* 17 448
= 11002 12094
spec 12057 17 12058
spec 12095 3545 12096
subst 12035 12065 12037 12093 12097
subst 12035 12037 11959 12063 12098
refl 12032
law 12100
subst 12034 12026 11959 12099 12101
+ 1 12029
= 12030 12103
spec 53 10690 1420
refl 12027
law 12106
subst 12104 10975 10690 12105 12107
subst 12031 12032 12020 12102 12108
* 10668 376
+ 12028 11002
= 12110 12111
* 10692 8
* 10692 5
+ 12114 10911
= 12113 12115
all 12116
spec 74 10690 1420
spec 12117 51 12118
spec 12112 3545 12119
subst 12019 12027 12020 12109 12120
subst 12019 12020 11973 12025 12121
refl 12016
law 12123
subst 12018 12010 11973 12122 12124
+ 1 12013
= 12014 12126
= 12012 1
* 51 51
* 51 3545
+ 12129 12130
* 51 3360
+ 12129 12132
= 12133 1
+ 51 12130
+ 51 12132
= 12136 376
spec 56 3545 1420
refl 12135
law 12139
subst 12137 12130 3545 12138 12140
+ 1 12132
= 12133 12142
spec 56 51 1420
refl 12131
law 12145
subst 12143 12129 51 12144 12146
subst 12134 12135 11968 12141 12147
* 51 376
+ 12129 55
= 12149 12150
spec 11450 51 11451
spec 12151 3545 12152
subst 12128 12131 11968 12148 12153
refl 12011
law 12155
subst 12127 12009 11968 12154 12156
subst 12015 12016 11974 12125 12157
* 11970 1
+ 55 11002
= 12159 12160
spec 3540 10690 3541
spec 12161 11968 12162
subst 11972 12011 11974 12158 12163
subst 11972 11974 11962 12008 12164
* 11967 584
* 11970 3326
= 12167 12159
= 3326 1
+ 3545 51
+ 1 3360
= 11986 12171
spec 15 3545 1420
spec 12172 51 12173
s 3545
= 1 3364
= 3364 1
+ 3545 0
s 12178
= 3388 193
add0 3545
law 12181
refl 12179
law 12183
subst 12180 12178 3545 12182 12184
addS 3545 0
law 12186
subst 12177 12179 12175 12185 12187
refl 12170
law 12189
subst 12176 12170 12175 12188 12190
= 3326 193
refl 584
law 12193
subst 12192 70 3545 12081 12194
subst 12169 12175 12170 12191 12195
subst 12169 12170 11968 12174 12196
refl 12166
law 12198
subst 12168 584 11968 12197 12199
* 1 3326
= 11964 12201
= 11963 1
+ 10690 51
spec 12023 51 12024
s 10690
+ 10668 51
= 1 12207
= 12207 1
+ 10690 0
s 12210
+ 10668 0
s 12212
= 12213 193
add0 10690
law 12215
refl 12211
law 12217
subst 12214 12210 10690 12216 12218
addS 10690 0
law 12220
subst 12209 12211 12206 12219 12221
refl 12204
law 12223
subst 12208 12204 12206 12222 12224
= 11963 193
spec 12079 5 12080
refl 589
law 12228
subst 12226 69 10690 12227 12229
subst 12203 12206 12204 12225 12230
subst 12203 12204 11967 12205 12231
refl 590
law 12233
subst 12202 589 11967 12232 12234
subst 11966 12166 11969 12200 12235
subst 11966 11969 11962 12165 12236
subst 11965 590 11962 12237 12234
+ 11961 51
+ 3360 10668
+ 11975 12240
+ 12241 51
= 12242 1
+ 51 11960
+ 11959 12244
+ 11975 376
+ 51 11984
= 12246 12247
* 17 10695
+ 12249 8
+ 12249 1
+ 5 12251
= 12250 12252
all 12253
spec 34 11959 1420
spec 12254 51 12255
spec 12248 11960 12256
+ 11960 51
+ 11959 12258
+ 12240 51
+ 11975 12260
= 12261 11984
= 12260 1
+ 3545 11967
+ 3360 376
= 12265 12000
spec 11992 51 11993
spec 12266 10690 12267
+ 3545 12204
+ 3360 12207
= 12270 11986
refl 12269
law 12272
subst 12271 12204 11967 12205 12273
+ 12240 1
+ 3360 12021
= 12275 12276
+ 3365 5
+ 12278 1
= 12279 11989
all 12280
spec 23 3545 1420
spec 12281 10690 12282
spec 12277 51 12283
subst 12263 12269 12264 12274 12284
subst 12263 12264 12244 12268 12285
refl 12259
law 12287
subst 12262 12258 12244 12286 12288
+ 12241 1
+ 11975 12275
= 12290 12291
+ 12249 5
+ 12293 1
= 12294 12250
all 12295
spec 23 11959 1420
spec 12296 11960 12297
spec 12292 51 12298
subst 12243 12259 12245 12289 12299
subst 12243 12245 11962 12257 12300
s 11961
= 1 12242
+ 11961 0
s 12304
+ 12241 0
s 12306
= 12307 193
add0 11961
law 12309
refl 12305
law 12311
subst 12308 12304 11961 12310 12312
addS 11961 0
law 12314
subst 12243 12305 12302 12313 12315
refl 12239
law 12317
subst 12303 12239 12302 12316 12318
= 11955 193
= 11954 1
* 1 10690
+ 12322 5
+ 1 12323
* 17 12324
* 5 10668
+ 12326 17
+ 5 12327
* 112 12328
= 12329 1
* 17 12323
+ 70 12331
* 112 12327
+ 148 12333
= 12334 1
+ 3545 12331
+ 3360 12333
= 12337 11986
= 12333 1
* 17 12322
+ 12340 69
* 112 12326
+ 12342 535
= 12343 1
+ 11959 69
+ 11975 535
= 12346 11984
refl 12345
law 12348
subst 12347 69 10690 12227 12349
+ 1 535
= 12343 12351
= 12342 1
* 17 10690
* 1 12354
* 5 11347
= 12356 59
= 11347 1
* 10690 17
spec 12095 17 12096
* 69 17
= 11353 1113
refl 12361
law 12363
subst 12362 69 10690 12227 12364
= 1 11353
* 535 1
* 112 70
= 12367 12368
spec 10914 5 10915
spec 12369 17 12370
subst 12366 12361 12354 12371 12364
subst 12358 12361 12359 12365 12372
subst 12358 12359 11958 12360 12373
refl 12355
law 12375
subst 12357 12354 11958 12374 12376
* 3545 10690
spec 12073 10690 12074
* 70 10690
* 148 10668
= 12381 10669
refl 12380
law 12383
subst 12382 70 3545 12081 12384
= 1 12381
spec 12056 10690 12086
subst 12386 12380 12340 12387 12384
subst 12353 12380 12378 12385 12388
subst 12353 12378 12355 12379 12389
subst 12353 12355 11959 12377 12390
refl 12341
law 12392
subst 12352 12340 11959 12391 12393
subst 12344 12345 11973 12350 12394
+ 12326 1
* 112 12396
+ 12342 448
= 12397 12398
spec 10884 12322 10885
spec 12399 5 12400
subst 12339 12341 11973 12395 12401
refl 12336
law 12403
subst 12338 12331 11973 12402 12404
+ 1 12333
= 12334 12406
refl 12332
law 12408
subst 12407 70 3545 12081 12409
subst 12335 12336 11979 12405 12410
spec 10884 1 10885
spec 10077 12323 12412
subst 12330 12332 11979 12411 12413
subst 12330 11979 11961 11995 12414
= 11954 448
= 11953 1
+ 12323 1
+ 12327 5
= 12419 1
+ 12322 13
+ 12326 8
+ 5 12396
= 12422 12423
* 17 10692
+ 12425 8
+ 12425 1
+ 5 12427
= 12426 12428
all 12429
spec 34 12322 1420
spec 12430 1 12431
spec 12424 5 12432
+ 12322 8
+ 12326 18
= 12435 12396
refl 12434
law 12437
subst 12436 8 13 10259 12438
+ 12327 1
+ 12326 25
= 12440 12441
+ 12425 5
+ 12443 1
= 12444 12426
all 12445
spec 23 12322 1420
spec 12446 5 12447
spec 12442 1 12448
subst 12420 12434 12421 12439 12449
subst 12420 12421 12324 12433 12450
= 11953 13
= 11952 1
* 5 11968
* 17 3361
= 12455 1
+ 5 12322
spec 2904 12322 2905
* 5 3545
+ 10061 12459
* 17 3360
+ 10064 12461
= 12462 1
+ 5 12459
+ 17 12461
= 12465 25
= 12461 1
* 64 17
spec 10984 17 10985
* 59 17
* 69 112
= 12471 1113
refl 12470
law 12473
subst 12472 59 64 12049 12474
= 1 12471
spec 84 17 12059
subst 12476 12470 12459 12477 12474
subst 12467 12470 12468 12475 12478
subst 12467 12468 12322 12469 12479
refl 12464
law 12481
subst 12466 12459 12322 12480 12482
+ 1 12461
= 12462 12484
refl 12460
law 12486
subst 12485 10061 5 4888 12487
subst 12463 12464 12457 12483 12488
spec 10093 3545 10094
subst 12456 12460 12457 12489 12490
subst 12456 12457 12323 12458 12491
= 11952 70
refl 585
law 12494
subst 12493 584 11968 12197 12495
subst 12453 12454 12323 12492 12496
refl 586
law 12498
subst 12452 585 12323 12497 12499
subst 12417 12418 12324 12451 12500
refl 587
law 12502
subst 12416 586 12324 12501 12503
subst 12321 12325 11961 12415 12504
refl 588
law 12506
subst 12320 587 11961 12505 12507
subst 11956 12302 12239 12319 12508
subst 11956 12239 11962 12301 12509
subst 11956 11962 590 12238 12510
gen 12511
gen 12512
gen 12513
mp 594 11951 12514
intro 12515
* 6767 5
* 7387 1
s 12518
= 12517 12519
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
= 58 341
imp 12527 89
all 12528
spec 8137 193 1420
spec 434 1 1420
mp 434 12530 12531
= 113 127
imp 12533 89
all 12534
imp 12535 89
spec 1802 112 1815
+ 193 5
= 12538 17
spec 603 5 1420
+ 6 17
= 12541 1
+ 51 13
+ 168 5
= 1 12544
= 12544 1
+ 5145 5
= 12547 1
+ 51 18
= 12549 376
refl 11481
law 12551
subst 12550 8 13 10259 12552
+ 5145 1
+ 51 25
= 12554 12555
spec 12004 5 12005
spec 12556 1 12557
subst 12548 11481 12543 12553 12558
= 12544 13
refl 7
law 12561
subst 12560 6 2900 2934 12562
subst 12546 12002 12543 12559 12563
subst 12545 7 12543 12564 12562
+ 376 5
spec 12004 1 12005
spec 12003 5 12567
= 12541 42
= 6 1
spec 15 1 1420
spec 14 51 12571
= 1 2903
= 2903 1
+ 1 0
s 12575
= 2911 193
add0 1
law 12578
refl 12576
law 12580
subst 12577 12575 1 12579 12581
addS 1 0
law 12583
subst 12574 12576 193 12582 12584
refl 3371
law 12586
subst 12573 3371 193 12585 12587
subst 12570 3371 376 12572 12588
refl 12538
law 12590
subst 12569 193 376 12589 12591
subst 12542 12566 12543 12568 12592
subst 12542 12543 7 12565 12593
subst 12542 7 17 1420 12594
mp 12539 12540 12595
intro 12596
mp 605 12537 12597
mp 12536 12598 1420
mp 340 12532 12599
* 8287 5
s 11874
= 12601 12602
imp 12603 89
all 12604
imp 12605 89
imp 12606 89
all 12607
imp 12608 89
* 6767 1
* 6766 6766
* 6766 12611
s 12612
= 12610 12613
imp 12614 89
all 12615
= 376 6766
imp 12617 89
all 12618
imp 12619 89
spec 533 562 1420
= 376 310
imp 12622 89
all 12623
imp 12624 89
imp 380 12625
imp 9586 12626
spec 446 168 1420
spec 12627 341 12628
mp 9582 12629 9617
mp 3063 12630 1420
mp 12620 12621 12631
* 740 847
s 12633
* 12634 5
s 11859
= 12635 12636
imp 12637 89
all 12638
imp 12639 89
imp 12640 89
all 12641
imp 12642 89
* 309 8286
* 3285 12644
+ 12645 5
* 8287 12646
= 12647 12602
imp 12648 89
all 12649
imp 12650 89
* 307 6766
* 3325 12652
+ 12653 1
spec 12641 12654 1420
* 6767 12654
* 7387 12653
s 12657
= 12656 12658
spec 12649 12653 1420
= 12647 1
* 6767 12653
+ 12662 12610
* 8287 12645
+ 12664 12601
= 12665 1
+ 12662 12613
* 8286 8286
* 8286 12668
s 12669
+ 12664 12670
= 12671 1
* 694 12653
s 12673
+ 12662 12674
* 7325 12645
s 12676
+ 12664 12677
= 12678 1
+ 6767 694
* 12680 12653
s 12681
+ 8287 7325
* 12683 12645
s 12684
* 1 12645
s 12686
= 12685 12687
= 1 7416
= 7416 1
+ 307 168
* 12691 263
s 12692
+ 309 307
* 12694 700
s 12695
= 12696 1
+ 6766 694
s 12698
= 1 12683
+ 8287 1
+ 8286 1
s 12702
= 12701 12703
spec 11 6766 1420
spec 12704 694 12705
refl 12680
law 12707
subst 12700 12680 12699 12706 12708
= 12696 193
* 12694 1
+ 747 490
= 12711 12712
+ 740 5
* 12714 1
+ 8887 59
= 12715 12716
all 12717
spec 80 307 1420
spec 12718 168 12719
spec 12713 263 12720
refl 12693
law 12722
subst 12710 12692 12698 12721 12723
subst 12697 12699 12680 12709 12724
s 4975
= 7416 12726
+ 307 17
s 12728
= 1 12694
addS 307 17
law 12731
refl 12691
law 12733
subst 12730 12691 12729 12732 12734
= 740 193
+ 309 112
= 1 12737
refl 12728
law 12739
subst 12738 12728 127 1420 12740
refl 309
law 12742
subst 12736 127 12728 12741 12743
subst 10230 12729 12691 12735 12744
refl 7387
law 12746
subst 12727 309 12691 12745 12747
subst 12690 12693 12680 12725 12748
subst 12689 7387 12680 12749 12747
refl 12682
law 12751
subst 12688 12680 7387 12750 12752
+ 12662 12673
s 12754
+ 12664 12676
s 12756
= 12757 193
= 1 12684
* 12683 1
* 8287 1
* 7325 1
+ 12761 12762
= 12760 12763
+ 12634 5
* 12765 1
* 12634 1
+ 12767 59
= 12766 12768
all 12769
spec 80 6767 1420
spec 12770 694 12771
spec 12764 12653 12772
refl 12681
law 12774
subst 12759 12681 12754 12773 12775
refl 12755
law 12777
subst 12758 12754 12681 12776 12778
addS 12662 12673
law 12780
subst 12679 12755 12682 12779 12781
subst 12679 12682 12658 12753 12782
+ 12664 193
= 12671 12784
= 1 12676
= 12676 1
* 168 3325
* 263 12652
* 12788 12789
* 700 12644
* 1 12791
= 12792 12669
* 307 3285
= 1 12794
= 12794 1
* 168 5
* 307 12797
* 307 17
* 309 12799
= 12800 747
refl 12798
law 12802
subst 12801 12797 263 1420 12803
+ 12326 3360
+ 10690 12805
+ 5 12806
= 1 12800
= 12800 1
+ 5 10690
* 3514 12810
* 3516 10673
= 12812 1
+ 12810 12805
+ 10673 1
+ 17 12021
= 12815 12816
spec 9967 10690 9968
spec 12817 12805 12818
* 51 12810
* 112 12810
+ 12820 12821
* 51 10673
* 127 10673
+ 12823 12824
= 12825 1
+ 12810 12821
+ 10673 12824
= 12828 12815
= 12824 1
+ 3360 12326
spec 3368 12326 3369
* 112 10690
+ 148 12833
* 127 10668
+ 146 12835
= 12836 1
+ 3360 12833
+ 3365 12835
= 12839 3366
= 12835 1
* 5 535
* 17 4795
= 12843 70
refl 12842
law 12845
subst 12844 535 10668 11054 12846
* 3360 17
* 3365 1
* 17 3373
= 12849 12850
spec 12057 112 12058
spec 12851 17 12852
* 148 17
* 146 112
= 12855 1113
refl 12854
law 12857
subst 12856 148 3360 3377 12858
= 1 12855
* 146 1
* 127 70
= 12861 12862
spec 5094 5 5095
spec 12863 17 12864
subst 12860 12854 12833 12865 12858
subst 12841 12854 12848 12859 12866
subst 12841 12848 12842 12853 12867
subst 12841 12842 12326 12847 12868
refl 12838
law 12870
subst 12840 12833 12326 12869 12871
+ 1 12835
= 12836 12873
refl 12834
law 12875
subst 12874 148 3360 3377 12876
subst 12837 12838 12831 12872 12877
* 127 25
+ 146 3373
= 12879 12880
* 341 8
+ 3598 3021
= 12882 12883
all 12884
spec 74 112 1420
spec 12885 5 12886
spec 12881 10690 12887
subst 12830 12834 12831 12878 12888
subst 12830 12831 12805 12832 12889
refl 12827
law 12891
subst 12829 12821 12805 12890 12892
+ 1 12824
= 12825 12894
= 12823 1
* 51 10690
+ 248 12897
+ 2869 11426
= 12899 1
+ 5 12897
+ 17 11426
= 12902 25
spec 56 10690 1420
refl 12901
law 12905
subst 12903 12897 10690 12904 12906
+ 1 11426
= 12899 12908
refl 12898
law 12910
subst 12909 248 5 2927 12911
subst 12900 12901 12810 12907 12912
spec 11446 10690 11452
subst 12896 12898 12810 12913 12914
refl 12822
law 12916
subst 12895 12820 12810 12915 12917
subst 12826 12827 12814 12893 12918
spec 3536 12810 3542
subst 12813 12822 12814 12919 12920
subst 12813 12814 12807 12819 12921
* 3514 12797
* 3516 12799
= 12924 3534
= 12799 1
* 5145 5
* 3514 17
= 12928 1
+ 248 69
+ 2869 535
= 12931 1
+ 5 69
+ 17 535
= 12934 25
refl 12933
law 12936
subst 12935 69 10690 12227 12937
= 12931 12351
refl 12930
law 12940
subst 12939 248 5 2927 12941
subst 12932 12933 12810 12938 12942
= 11526 11529
spec 3540 17 3541
spec 12944 5 12945
subst 12929 12930 12810 12943 12946
= 12799 3545
refl 12797
law 12949
subst 12948 168 5145 5188 12950
subst 12926 12927 12810 12947 12951
refl 12923
law 12953
subst 12925 12797 12810 12952 12954
* 1 12799
= 12800 12956
subst 12957 307 3514 3572 12803
subst 12809 12923 12811 12955 12958
subst 12809 12811 12807 12922 12959
subst 12808 12798 12807 12960 12803
* 5145 3511
+ 17 3365
* 3514 12963
= 12964 1
+ 10690 12326
+ 3511 12966
+ 10668 12425
+ 12963 12968
= 12969 1
+ 3360 12966
+ 5 12971
+ 3365 12968
+ 17 12973
= 12974 25
= 12973 1
+ 10690 12831
+ 3365 12425
+ 10668 12978
= 12979 12021
refl 12977
law 12981
subst 12980 12831 12805 12832 12982
+ 3365 12021
+ 10668 3366
= 12984 12985
+ 952 8
+ 952 1
+ 5 12988
= 12987 12989
all 12990
spec 34 3360 1420
spec 12991 10690 12992
spec 12986 12326 12993
subst 12976 12977 12806 12983 12994
refl 12972
law 12996
subst 12975 12971 12806 12995 12997
+ 12963 1
+ 17 3366
= 12999 13000
spec 9967 3360 9968
spec 13001 12966 13002
subst 12970 12972 12807 12998 13003
* 51 3511
* 17 3511
+ 13005 13006
* 51 12963
* 112 12963
+ 13008 13009
= 13010 1
+ 3511 13006
+ 12963 13009
= 13013 12999
= 13009 1
+ 69 12461
* 112 3365
+ 535 13017
= 13018 1
+ 10690 12461
+ 10668 13017
= 13021 12021
= 13017 1
* 10690 112
spec 12095 112 12096
* 535 127
= 13026 3374
refl 12471
law 13028
subst 13027 69 10690 12227 13029
= 1 13026
spec 12369 112 12370
subst 13031 12471 12461 13032 13029
subst 13023 12471 13024 13030 13033
subst 13023 13024 12326 13025 13034
refl 13020
law 13036
subst 13022 12461 12326 13035 13037
+ 1 13017
= 13018 13039
refl 13016
law 13041
subst 13040 69 10690 12227 13042
subst 13019 13020 12966 13038 13043
* 112 25
+ 535 448
= 13045 13046
spec 10884 5 10885
spec 13047 3360 13048
subst 13015 13016 12966 13044 13049
refl 13012
law 13051
subst 13014 13006 12966 13050 13052
+ 1 13009
= 13010 13054
= 13008 1
+ 248 12132
* 51 3365
+ 2869 13058
= 13059 1
+ 5 12132
+ 17 13058
= 13062 25
spec 56 3360 1420
refl 13061
law 13065
subst 13063 12132 3360 13064 13066
+ 1 13058
= 13059 13068
refl 13057
law 13070
subst 13069 248 5 2927 13071
subst 13060 13061 3511 13067 13072
spec 11446 3360 11452
subst 13056 13057 3511 13073 13074
refl 13007
law 13076
subst 13055 13005 3511 13075 13077
subst 13011 13012 12967 13053 13078
spec 12944 3511 12945
subst 12965 13007 12967 13079 13080
subst 12965 12967 12807 13004 13081
* 5145 3325
* 3514 3285
= 13084 11526
refl 13083
law 13086
subst 13085 3325 3511 3576 13087
* 1 3285
= 12794 13089
refl 12788
law 13091
subst 13090 168 5145 5188 13092
subst 12796 13083 12962 13088 13093
subst 12796 12962 12807 13082 13094
subst 12796 12807 12798 12961 13095
subst 12796 12798 6766 12804 13096
subst 12795 12788 6766 13097 13092
* 8286 1
= 13099 12669
= 1 12791
= 12791 1
* 263 307
* 13103 6766
* 700 309
* 13105 8286
* 1 8286
= 13106 13107
* 700 1
= 13109 4975
spec 66 263 1420
spec 13110 307 13111
refl 13104
law 13113
subst 13108 13103 6766 13112 13114
= 1 13106
* 13105 1
* 700 747
= 13117 13118
* 847 5
* 13120 1
* 847 59
= 13121 13122
all 13123
spec 86 263 1420
spec 13124 307 13125
spec 13119 6766 13126
subst 13116 13104 12789 13127 13114
subst 13102 13104 12611 13115 13128
refl 12789
law 13130
subst 13101 12789 12611 13129 13131
refl 12612
law 13133
subst 13100 12611 12789 13132 13134
subst 12793 6766 12788 13098 13135
* 3285 1
* 7325 13137
* 12794 13109
= 13138 13139
* 7371 59
* 847 1
* 310 13142
= 13141 13143
all 13144
* 5771 59
* 1086 70
= 13146 13147
all 13148
all 13149
spec 541 168 1420
spec 13150 263 13151
spec 13145 3325 13152
spec 13140 12652 13153
subst 12787 12790 12612 13136 13154
refl 12673
law 13156
subst 12786 12673 12612 13155 13157
refl 12667
law 13159
subst 12785 12612 12673 13158 13160
subst 12672 12675 12658 12783 13161
+ 12664 1
= 12665 13163
refl 12663
law 13165
subst 13164 12610 12613 1420 13166
subst 12666 12667 12658 13162 13167
+ 12645 1
* 8287 13169
+ 12664 12761
= 13170 13171
* 12634 8
+ 12635 12767
= 13173 13174
all 13175
spec 74 6767 1420
spec 13176 12653 13177
spec 13172 1 13178
subst 12661 12663 12658 13168 13179
mp 12659 12660 13180
intro 13181
mp 12651 12655 13182
intro 13183
mp 12643 1420 13184
intro 13185
gen 13186
mp 12616 12632 13187
intro 13188
dne 13189
mp 12609 1420 13190
intro 13191
gen 13192
mp 12529 12600 13193
intro 13194
dne 13195
mp 12526 1420 13196
intro 13197
gen 13198
mp 218 1420 13199
intro 13200
dne 13201
intro 13202
intro 13203
intro 13204
intro 13205
gen 13206
gen 13207
gen 13208
gen 13209
mp 583 12516 13210
intro 13211
* 4795 69
= 13213 1
* 112 83
* 112 69
* 127 13216
= 13217 1
* 112 10983
* 146 148
= 1 13220
spec 12863 70 12864
refl 537
law 13223
subst 13221 537 13219 13222 13224
= 13217 3373
= 13216 1
* 17 148
= 1 13228
= 13228 1
= 13228 70
refl 10983
law 13232
subst 13231 70 3545 12081 13233
subst 13230 12459 12322 12480 13234
subst 13229 10983 12322 13235 13233
* 17 64
= 12833 1
* 1 69
= 12842 59
refl 13239
law 13241
subst 13240 69 10690 12227 13242
* 3545 5
spec 12073 5 12074
* 70 5
= 12854 3545
refl 13246
law 13248
subst 13247 70 3545 12081 13249
= 1 12854
spec 12056 5 12086
subst 13251 13246 13237 13252 13249
subst 13238 13246 13244 13250 13253
subst 13238 13244 13239 13245 13254
subst 13238 13239 12322 13243 13255
= 13216 448
refl 83
law 13258
subst 13257 59 64 12049 13259
subst 13227 13237 12322 13256 13260
subst 13227 12322 10983 13236 13261
refl 13215
law 13263
subst 13226 83 10983 13262 13264
subst 13218 13219 537 13225 13265
spec 11362 59 11363
subst 13214 13215 537 13266 13267
gen 13268
gen 13269
gen 13270
gen 13271
mp 542 13212 13272
intro 13273
spec 524 1 1420
mp 380 13275 1420
* 168 1
* 17 11957
s 13278
= 13277 13279
imp 13280 89
all 13281
imp 13282 89
s 59
* 6 13284
= 13285 528
spec 13281 13284 1420
s 64
* 193 13288
* 1 1
* 1 13290
s 13291
= 13289 13292
subst 4289 5 193 1420 4297
* 6 5
s 13295
* 7004 13296
= 13297 1
+ 13290 13291
+ 13290 13299
+ 13290 13300
+ 1 13301
+ 1 13302
+ 1 13303
+ 51 13304
+ 51 13305
* 193 193
* 193 13307
s 13308
* 6 6
* 6 13310
s 13311
= 1 13312
= 13312 1
+ 13305 51
+ 526 527
+ 526 13316
+ 526 13317
+ 5 13318
+ 5 13319
+ 5 13320
+ 51 13321
+ 13322 51
= 13323 1
+ 13304 51
+ 51 13325
+ 13321 51
+ 51 13327
= 13328 376
= 13327 1
+ 51 13303
+ 1 13331
spec 11482 13303 11484
+ 13303 51
+ 1 13334
+ 13320 51
+ 5 13336
= 13337 8
= 13336 1
+ 51 13302
+ 1 13340
spec 11482 13302 11484
+ 13302 51
+ 1 13343
+ 13319 51
+ 5 13345
= 13346 8
= 13345 1
+ 51 13301
+ 1 13349
spec 11482 13301 11484
+ 13301 51
+ 1 13352
+ 13318 51
+ 5 13354
= 13355 8
= 13354 1
+ 51 13300
+ 13290 13358
+ 526 376
+ 526 1
+ 51 13361
= 13360 13362
+ 11957 8
+ 11957 1
+ 5 13365
= 13364 13366
all 13367
spec 34 13290 1420
spec 13368 51 13369
spec 13363 13300 13370
+ 13300 51
+ 13290 13372
+ 13317 51
+ 526 13374
= 13375 13361
= 13374 1
+ 51 13299
+ 13290 13378
spec 13363 13299 13370
+ 13299 51
+ 13290 13381
+ 13316 51
+ 526 13383
= 13384 13361
= 13383 1
+ 51 13291
+ 13290 13387
spec 13363 13291 13370
+ 13291 51
+ 13290 13390
+ 527 51
+ 526 13392
= 13393 13361
+ 527 1
+ 1 527
= 13395 13396
spec 15 13291 1420
spec 13397 51 13398
refl 13391
law 13400
subst 13394 13390 13387 13399 13401
+ 13316 1
+ 526 13395
= 13403 13404
+ 11957 5
+ 13406 1
= 13407 13364
all 13408
spec 23 13290 1420
spec 13409 13291 13410
spec 13405 51 13411
subst 13386 13391 13388 13402 13412
subst 13386 13388 13378 13389 13413
refl 13382
law 13415
subst 13385 13381 13378 13414 13416
+ 13317 1
+ 526 13403
= 13418 13419
spec 13409 13299 13410
spec 13420 51 13421
subst 13377 13382 13379 13417 13422
subst 13377 13379 13358 13380 13423
refl 13373
law 13425
subst 13376 13372 13358 13424 13426
+ 13318 1
+ 526 13418
= 13428 13429
spec 13409 13300 13410
spec 13430 51 13431
subst 13357 13373 13359 13427 13432
subst 13357 13359 13349 13371 13433
refl 13353
law 13435
subst 13356 13352 13349 13434 13436
+ 13319 1
+ 5 13428
= 13438 13439
spec 22 13301 10010
spec 13440 51 13441
subst 13348 13353 13350 13437 13442
subst 13348 13350 13340 13351 13443
refl 13344
law 13445
subst 13347 13343 13340 13444 13446
+ 13320 1
+ 5 13438
= 13448 13449
spec 22 13302 10010
spec 13450 51 13451
subst 13339 13344 13341 13447 13452
subst 13339 13341 13331 13342 13453
refl 13335
law 13455
subst 13338 13334 13331 13454 13456
+ 13321 1
+ 5 13448
= 13458 13459
spec 22 13303 10010
spec 13460 51 13461
subst 13330 13335 13332 13457 13462
subst 13330 13332 13305 13333 13463
refl 13326
law 13465
subst 13329 13325 13305 13464 13466
+ 13322 1
+ 51 13458
= 13468 13469
spec 12004 13304 12005
spec 13470 51 13471
subst 13324 13326 13306 13467 13472
s 13305
= 1 13323
+ 13305 0
s 13476
+ 13322 0
s 13478
= 13479 193
add0 13305
law 13481
refl 13477
law 13483
subst 13480 13476 13305 13482 13484
addS 13305 0
law 13486
subst 13324 13477 13474 13485 13487
refl 13315
law 13489
subst 13475 13315 13474 13488 13490
= 13312 193
= 13311 1
+ 1 13290
+ 1 13494
+ 51 13495
* 376 13496
+ 5 526
+ 5 13498
+ 51 13499
* 2900 13500
= 13501 1
+ 1 13300
+ 13496 13503
+ 5 13317
+ 13500 13505
= 13506 1
+ 13495 13503
+ 51 13508
+ 13499 13505
+ 51 13510
= 13511 376
= 13510 1
+ 13494 13503
+ 1 13514
+ 13498 13505
+ 5 13516
= 13517 8
= 13516 1
+ 13290 13503
+ 1 13520
+ 526 13505
+ 5 13522
= 13523 8
+ 526 8
+ 5 13361
= 13525 13526
spec 13368 1 13369
spec 13527 13300 13528
refl 13521
law 13530
subst 13524 13520 13302 13529 13531
+ 13498 1
= 13533 13526
spec 22 13290 10010
spec 13534 13503 13535
subst 13519 13521 13303 13532 13536
refl 13515
law 13538
subst 13518 13514 13303 13537 13539
+ 13499 1
+ 5 13533
= 13541 13542
spec 22 13494 10010
spec 13543 13503 13544
subst 13513 13515 13304 13540 13545
refl 13509
law 13547
subst 13512 13508 13304 13546 13548
+ 13500 1
+ 51 13541
= 13550 13551
spec 12004 13495 12005
spec 13552 13503 13553
subst 13507 13509 13305 13549 13554
* 51 13496
* 1 13496
+ 13556 13557
* 51 13500
* 5 13500
+ 13559 13560
= 13561 1
+ 13496 13557
+ 13500 13560
= 13564 13550
= 13560 1
* 1 13495
+ 52 13567
* 5 13499
+ 10061 13569
= 13570 1
+ 1 13567
+ 5 13569
= 13573 8
= 13569 1
* 1 13494
+ 13290 13576
* 5 13498
+ 526 13578
= 13579 13361
* 5 8
+ 526 59
= 13581 13582
spec 73 1 10114
spec 13583 13290 13584
refl 13577
law 13586
subst 13580 13576 13299 13585 13587
spec 13583 13494 13584
subst 13575 13577 13300 13588 13589
refl 13572
law 13591
subst 13574 13567 13300 13590 13592
+ 1 13569
= 13570 13594
refl 13568
law 13596
subst 13595 52 1 10122 13597
subst 13571 13572 13503 13593 13598
spec 10129 13495 10130
subst 13566 13568 13503 13599 13600
refl 13563
law 13602
subst 13565 13557 13503 13601 13603
+ 1 13560
= 13561 13605
= 13559 1
* 51 13495
+ 12129 13608
* 51 13499
+ 12129 13610
= 13611 1
+ 51 13608
+ 51 13610
= 13614 376
= 13610 1
* 51 13494
+ 55 13617
* 51 13498
+ 248 13619
= 13620 1
+ 1 13617
+ 5 13619
= 13623 8
= 13619 1
* 51 13290
+ 55 13626
* 51 526
+ 248 13628
= 13629 1
+ 1 13626
+ 5 13628
= 13632 8
spec 56 13290 1420
refl 13631
law 13635
subst 13633 13626 13290 13634 13636
+ 1 13628
= 13629 13638
refl 13627
law 13640
subst 13639 55 1 10598 13641
subst 13630 13631 13494 13637 13642
spec 11450 1 11451
spec 11449 13290 13644
subst 13625 13627 13494 13643 13645
refl 13622
law 13647
subst 13624 13617 13494 13646 13648
+ 1 13619
= 13620 13650
refl 13618
law 13652
subst 13651 55 1 10598 13653
subst 13621 13622 13495 13649 13654
spec 11449 13494 13644
subst 13616 13618 13495 13655 13656
refl 13613
law 13658
subst 13615 13608 13495 13657 13659
+ 1 13610
= 13611 13661
refl 13609
law 13663
subst 13662 12129 51 12144 13664
subst 13612 13613 13496 13660 13665
spec 12151 13495 12152
subst 13607 13609 13496 13666 13667
refl 13558
law 13669
subst 13606 13556 13496 13668 13670
subst 13562 13563 13504 13604 13671
spec 3540 1 3541
spec 3539 13496 13673
subst 13502 13558 13504 13672 13674
subst 13502 13504 13305 13555 13675
* 376 13307
* 2900 13310
= 13678 3537
= 13310 1
* 376 376
* 2900 2900
= 13682 1
+ 376 13494
spec 12003 13494 12567
* 1 376
+ 12149 13686
* 51 2900
* 5 2900
+ 13688 13689
= 13690 1
+ 376 13686
+ 2900 13689
= 13693 12002
= 13689 1
+ 52 13290
+ 10061 526
+ 1 526
= 13697 13698
refl 13696
law 13700
subst 13699 52 1 10122 13701
spec 10129 1 10130
subst 13695 13696 13494 13702 13703
refl 13692
law 13705
subst 13694 13686 13494 13704 13706
+ 1 13689
= 13690 13708
= 13688 1
+ 12129 248
= 13711 1
+ 51 55
+ 51 248
= 13714 376
refl 13713
law 13716
subst 13715 55 1 10598 13717
+ 1 248
= 13711 13719
refl 12150
law 13721
subst 13720 12129 51 12144 13722
subst 13712 13713 376 13718 13723
spec 12151 1 12152
subst 13710 12150 376 13724 13725
refl 13687
law 13727
subst 13709 12149 376 13726 13728
subst 13691 13692 13684 13707 13729
spec 3539 376 13673
subst 13683 13687 13684 13730 13731
subst 13683 13684 13496 13685 13732
* 376 193
* 2900 6
= 13735 3537
refl 13734
law 13737
subst 13736 193 376 12589 13738
* 1 6
= 13310 13740
refl 13307
law 13742
subst 13741 193 376 12589 13743
subst 13680 13734 13681 13739 13744
subst 13680 13681 13496 13733 13745
refl 13677
law 13747
subst 13679 13307 13496 13746 13748
* 1 13310
= 13311 13750
refl 13308
law 13752
subst 13751 193 376 12589 13753
subst 13493 13677 13497 13749 13754
subst 13493 13497 13305 13676 13755
refl 13309
law 13757
subst 13492 13308 13305 13756 13758
subst 13314 13474 13315 13491 13759
subst 13314 13315 13306 13473 13760
subst 13313 13309 13306 13761 13758
+ 51 376
+ 51 13494
* 13763 13764
+ 51 2900
+ 51 13498
* 13766 13767
= 13768 1
+ 1 13503
+ 51 13770
+ 13764 13771
+ 5 13505
+ 51 13773
+ 13767 13774
= 13775 1
+ 13494 13771
+ 51 13777
+ 13498 13774
+ 51 13779
= 13780 376
= 13779 1
+ 13290 13771
+ 1 13783
+ 526 13774
+ 5 13785
= 13786 8
= 13785 1
+ 13290 13770
+ 51 13789
+ 526 13773
+ 51 13791
= 13792 376
= 13791 1
spec 13527 13503 13528
subst 13794 13521 13303 13532 13795
refl 13790
law 13797
subst 13793 13789 13303 13796 13798
spec 13363 13770 13370
subst 13788 13790 13331 13799 13800
refl 13784
law 13802
subst 13787 13783 13331 13801 13803
spec 13534 13771 13535
subst 13782 13784 13332 13804 13805
subst 13782 13332 13305 13333 13806
refl 13778
law 13808
subst 13781 13777 13305 13807 13809
+ 13767 1
+ 51 13533
= 13811 13812
spec 12004 13494 12005
spec 13813 13771 13814
subst 13776 13778 13306 13810 13815
* 51 13764
* 376 13764
+ 13817 13818
* 51 13767
* 2900 13767
+ 13820 13821
= 13822 1
+ 13764 13818
+ 13767 13821
= 13825 13811
= 13821 1
+ 1 13299
+ 13764 13828
+ 5 13316
+ 13767 13830
= 13831 1
+ 13494 13828
+ 51 13833
+ 13498 13830
+ 51 13835
= 13836 376
= 13835 1
+ 13290 13828
+ 1 13839
+ 526 13830
+ 5 13841
= 13842 8
spec 13527 13299 13528
refl 13840
law 13845
subst 13843 13839 13503 13844 13846
spec 13534 13828 13535
subst 13838 13840 13770 13847 13848
refl 13834
law 13850
subst 13837 13833 13770 13849 13851
spec 13813 13828 13814
subst 13832 13834 13771 13852 13853
* 1 13764
+ 13817 13855
* 5 13767
+ 13820 13857
= 13858 1
+ 13764 13855
+ 13767 13857
= 13861 13811
= 13857 1
+ 52 13576
+ 10061 13578
= 13865 1
+ 1 13576
+ 5 13578
= 13868 8
refl 13867
law 13870
subst 13869 13576 13299 13585 13871
+ 1 13578
= 13865 13873
refl 13864
law 13875
subst 13874 52 1 10122 13876
subst 13866 13867 13828 13872 13877
spec 10129 13494 10130
subst 13863 13864 13828 13878 13879
refl 13860
law 13881
subst 13862 13855 13828 13880 13882
+ 1 13857
= 13858 13884
= 13820 1
+ 12129 13617
+ 12129 13619
= 13888 1
+ 51 13617
+ 51 13619
= 13891 376
refl 13890
law 13893
subst 13892 13617 13494 13646 13894
= 13888 13650
refl 13887
law 13897
subst 13896 12129 51 12144 13898
subst 13889 13890 13764 13895 13899
spec 12151 13494 12152
subst 13886 13887 13764 13900 13901
refl 13856
law 13903
subst 13885 13817 13764 13902 13904
subst 13859 13860 13829 13883 13905
spec 3539 13764 13673
subst 13827 13856 13829 13906 13907
subst 13827 13829 13771 13854 13908
refl 13824
law 13910
subst 13826 13818 13771 13909 13911
+ 1 13821
= 13822 13913
refl 13819
law 13915
subst 13914 13817 13764 13902 13916
subst 13823 13824 13772 13912 13917
* 13766 1
+ 55 3537
= 13919 13920
spec 3540 376 3541
spec 13921 13764 13922
subst 13769 13819 13772 13918 13923
subst 13769 13772 13306 13816 13924
* 193 1
s 13926
* 13763 13927
* 13766 13296
= 13929 13919
= 13296 1
+ 13494 51
+ 13498 51
= 13933 1
+ 51 13290
+ 1 13935
spec 11482 13290 11484
+ 13290 51
+ 1 13938
+ 526 51
+ 5 13940
= 13941 8
= 13361 13698
spec 15 13290 1420
spec 13943 51 13944
refl 13939
law 13946
subst 13942 13938 13935 13945 13947
spec 13534 51 13535
subst 13934 13939 13936 13948 13949
subst 13934 13936 13764 13937 13950
s 13494
= 1 13933
+ 13494 0
s 13954
+ 13498 0
s 13956
= 13957 193
add0 13494
law 13959
refl 13955
law 13961
subst 13958 13954 13494 13960 13962
addS 13494 0
law 13964
subst 13934 13955 13952 13963 13965
refl 13932
law 13967
subst 13953 13932 13952 13966 13968
= 13296 193
= 13295 1
* 376 1
* 2900 5
= 13973 1
+ 55 13290
+ 248 526
= 13976 13698
refl 13975
law 13978
subst 13977 55 1 10598 13979
spec 3539 1 13673
subst 13974 13975 13494 13980 13981
= 13295 64
refl 13926
law 13984
subst 13983 193 376 12589 13985
subst 13971 13972 13494 13982 13986
refl 13927
law 13988
subst 13970 13926 13494 13987 13989
subst 13931 13952 13932 13969 13990
subst 13931 13932 13764 13951 13991
refl 13928
law 13993
subst 13930 13927 13764 13992 13994
* 1 13296
= 13297 13996
s 193
= 7004 1
+ 376 51
+ 2900 51
= 14001 1
+ 51 3371
+ 51 2903
= 14004 376
refl 14003
law 14006
subst 14005 3371 376 12572 14007
spec 12003 51 12567
subst 14002 14003 13763 14008 14009
s 376
= 1 14001
+ 376 0
s 14013
+ 2900 0
s 14015
= 14016 193
add0 376
law 14018
refl 14014
law 14020
subst 14017 14013 376 14019 14021
addS 376 0
law 14023
subst 14002 14014 14011 14022 14024
refl 14000
law 14026
subst 14012 14000 14011 14025 14027
= 7004 193
refl 13998
law 14030
subst 14029 193 376 12589 14031
subst 13999 14011 14000 14028 14032
subst 13999 14000 13763 14010 14033
* 13998 13927
refl 14035
law 14036
subst 13997 13998 13763 14034 14037
subst 13298 13928 13765 13995 14038
subst 13298 13765 13306 13925 14039
subst 13298 13306 13309 13762 14040
subst 13293 193 5 13294 14041
mp 13286 13287 14042
intro 14043
mp 13283 1420 14044
intro 14045
gen 14046
mp 196 13276 14047
intro 14048
dne 14049
intro 14050
gen 14051
mp 534 13274 14052
intro 14053
spec 198 1 1420
mp 380 4171 1420
mp 4167 14056 4181
intro 14057
mp 192 14055 14058
intro 14059
gen 14060
mp 525 14054 14061
intro 14062
imp 512 89
all 14064
= 8680 17
imp 14066 89
all 14067
imp 14068 89
imp 14069 89
imp 792 14070
imp 14071 89
imp 14072 89
all 14073
imp 14074 89
* 193 5
spec 502 14076 1420
spec 14075 17 14077
imp 800 89
all 14079
imp 14080 89
spec 14079 1 1420
imp 8687 800
* 563 1
+ 14084 5
= 14085 263
imp 14086 89
all 14087
imp 14088 89
imp 14089 89
imp 6496 14090
imp 14091 89
imp 14092 6505
all 14093
= 505 700
imp 14095 89
all 14096
imp 14097 89
imp 14098 89
imp 273 14099
imp 14100 89
= 700 275
imp 14102 89
all 14103
imp 14104 89
imp 14105 89
imp 273 14106
imp 14107 89
imp 14101 14108
all 14109
all 14110
spec 516 112 1420
spec 14111 17 14112
spec 14094 5 14113
spec 14083 1 14114
mp 512 14115 1420
mp 282 14082 14116
intro 14117
mp 14081 1420 14118
intro 14119
gen 14120
mp 14065 14078 14121
intro 14122
dne 14123
gen 14124
gen 14125
gen 14126
mp 523 14063 14127
intro 14128
mp 511 1420 8826
intro 14130
dne 14131
mp 273 1420 14132
mp 509 1420 1420
intro 14134
intro 14135
mp 511 1420 14136
intro 14137
dne 14138
spec 646 1 1420
= 341 1
= 1 8839
subst 14142 505 127 1420 8850
subst 14141 505 275 8851 14143
mp 276 14140 14144
intro 14145
mp 648 1420 14146
intro 14147
gen 14148
mp 508 14139 14149
intro 14150
dne 14151
mp 279 14133 14152
intro 14153
intro 14154
gen 14155
gen 14156
gen 14157
gen 14158
mp 517 14129 14159
intro 14160
= 491 168
imp 14162 89
all 14163
imp 14164 89
imp 14165 89
imp 489 14166
imp 14167 89
imp 14168 89
all 14169
imp 14170 89
imp 501 14171
all 14172
= 7 168
imp 14174 89
all 14175
imp 14176 89
+ 13277 5
= 14178 0
imp 14179 89
all 14180
imp 14181 89
imp 14182 89
imp 14177 14183
imp 14184 89
imp 14185 89
all 14186
imp 14187 89
ind 501
+ 58 0
= 14190 0
imp 14191 89
all 14192
imp 14193 89
imp 14194 89
imp 434 14195
imp 14196 89
spec 14186 0 1420
mp 434 1420 12531
* 193 0
+ 14200 0
= 14201 0
spec 14192 0 1420
* 6 0
+ 14204 0
= 14205 1
mul0 193
law 14207
add0 14200
law 14209
subst 14206 14200 0 14208 14210
mp 14202 14203 14211
intro 14212
mp 14194 14199 14213
intro 14214
mp 14197 14198 14215
intro 14216
mp 14188 14189 14217
+ 747 5
= 14219 307
imp 14220 89
all 14221
imp 14222 89
imp 14223 89
imp 11637 14224
imp 14225 89
imp 14226 89
all 14227
imp 14228 89
mp 495 1420 1420
intro 14230
intro 14231
mp 497 1420 14232
intro 14233
dne 14234
+ 8887 5
= 14236 309
imp 14237 89
all 14238
imp 14239 89
imp 14240 89
imp 11720 14241
imp 14242 89
imp 14243 89
all 14244
imp 14245 89
= 6 307
imp 14247 89
= 6705 309
imp 14249 89
all 14250
imp 14251 89
+ 747 168
= 14253 307
imp 14254 89
all 14255
imp 14256 89
imp 14257 89
imp 14252 14258
imp 14259 89
spec 14244 6 1420
imp 2896 89
= 6710 5
imp 14263 89
all 14264
imp 14265 89
imp 14262 14266
imp 1810 14267
spec 210 6 1420
spec 14268 307 14269
mp 8015 14270 1420
mp 14248 14271 1420
mp 14252 1420 14272
+ 490 6
= 14274 168
spec 14255 1 1420
+ 310 168
= 14277 1
s 491
s 8872
= 14280 193
refl 14279
law 14282
subst 14281 491 17 1420 14283
addS 490 5
law 14285
subst 14278 14279 168 14284 14286
mp 14275 14276 14287
intro 14288
mp 14257 14273 14289
intro 14290
mp 14260 14261 14291
intro 14292
mp 14246 1420 14293
intro 14294
+ 747 0
= 14296 307
imp 14297 89
all 14298
imp 14299 89
imp 14300 89
imp 9586 14301
imp 14302 89
spec 14244 0 1420
spec 434 112 1420
mp 9586 1420 14305
* 307 193
+ 14307 0
= 14308 168
spec 14298 193 1420
+ 9308 0
= 14311 1
+ 490 307
= 9154 1
+ 64 1
+ 64 168
= 14315 14316
= 1 309
subst 2654 6 307 1420 2656
refl 307
law 14320
subst 14318 307 6 14319 14321
+ 58 6
refl 14323
law 14324
subst 14317 6 307 14322 14325
subst 14314 14274 168 14287 14326
mulS 307 1
law 14328
add0 14307
law 14330
subst 14312 14307 14313 14329 14331
subst 14312 14313 168 14327 14332
mp 14309 14310 14333
intro 14334
mp 14300 14306 14335
intro 14336
mp 14303 14304 14337
intro 14338
mp 14246 1420 14339
intro 14340
mp 14248 14295 14341
intro 14342
dne 14343
mp 14246 1420 14344
intro 14345
gen 14346
mp 494 14235 14347
intro 14348
dne 14349
intro 14350
mp 497 1420 9045
intro 14352
dne 14353
mp 489 14351 14354
mp 14229 1420 14355
intro 14356
gen 14357
mp 500 1420 14358
intro 14359
dne 14360
intro 14361
gen 14362
mp 14173 14218 14363
gen 14364
mp 503 14161 14365
intro 14366
= 8 307
imp 14368 89
all 14369
imp 14370 89
imp 14371 471
imp 380 14372
all 14373
imp 14374 475
imp 14375 89
imp 14376 89
imp 380 14377
imp 14378 89
imp 14379 89
all 14380
imp 14381 89
imp 483 14382
all 14383
= 8 0
imp 14385 89
all 14386
imp 14387 89
imp 14388 471
imp 380 14389
all 14390
imp 14391 200
imp 14392 89
imp 14393 89
imp 380 14394
imp 14395 89
imp 14396 89
all 14397
imp 14398 89
ind 483
= 59 168
imp 14401 89
all 14402
imp 14403 89
imp 14388 14404
imp 380 14405
all 14406
imp 102 89
imp 14407 14408
imp 14409 89
imp 14410 89
imp 434 14411
imp 14412 89
spec 14397 193 1420
= 376 0
imp 14415 89
all 14416
imp 14417 89
spec 181 0 1420
spec 2642 1 2643
spec 2641 0 14420
mp 380 14421 1420
mp 14388 14422 1420
mp 14418 14419 14423
intro 14424
dne 14425
intro 14426
intro 14427
gen 14428
mp 14407 1420 14429
mp 102 14430 8662
intro 14431
mp 14410 14199 14432
intro 14433
mp 14413 14414 14434
intro 14435
mp 14399 14400 14436
= 8 309
imp 14438 89
all 14439
imp 14440 89
imp 14441 471
imp 380 14442
all 14443
imp 811 89
imp 14444 14445
imp 14446 89
imp 14447 89
imp 380 14448
imp 14449 89
imp 14450 89
all 14451
imp 14452 89
* 5 168
= 376 14454
imp 14455 89
all 14456
imp 14457 89
* 17 307
= 59 14459
imp 14460 89
all 14461
imp 14462 89
imp 14371 14463
imp 380 14464
all 14465
= 113 14454
imp 14467 89
all 14468
imp 14469 89
imp 14470 89
imp 14466 14471
imp 14472 89
imp 14473 89
imp 14458 14474
imp 14475 89
spec 14451 13740 1420
= 376 168
imp 14478 89
all 14479
imp 14480 89
spec 445 6 4299
mp 380 14482 1420
spec 434 5 1420
mp 14481 14483 14484
mp 14458 1420 14485
imp 2654 89
= 70 112
imp 14488 89
all 14489
imp 14490 89
= 70 148
imp 14492 89
all 14493
imp 14494 89
imp 14491 14495
spec 459 1 1420
spec 458 5 14497
spec 14496 168 14498
imp 550 598
imp 380 14500
spec 14501 1 1420
mp 380 14502 1420
spec 461 17 11840
spec 209 168 11838
mp 14371 14505 1420
mp 14487 14506 1420
mp 489 14504 14507
mp 467 14503 14508
mp 471 14499 14509
mp 14463 1420 14510
intro 14511
= 64 14454
spec 14461 5 1420
= 3545 14459
subst 4178 1 168 1420 4180
* 1 307
= 490 14517
spec 66 168 1420
spec 14518 5 14519
subst 14515 168 1 14516 14520
mp 14513 14514 14521
intro 14522
mp 14463 1420 14523
intro 14524
mp 14487 14512 14525
intro 14526
dne 14527
intro 14528
intro 14529
gen 14530
mp 14466 1420 14531
= 8 14454
imp 14533 89
all 14534
imp 14535 89
spec 7825 1 7826
spec 9535 13740 14537
mp 121 14538 1420
spec 386 1 1420
spec 385 6 14540
mp 14481 14541 14484
mp 14536 14539 14542
mp 14470 14532 14543
intro 14544
mp 14473 14486 14545
intro 14546
mp 14476 14477 14547
intro 14548
intro 14549
mp 121 1420 1420
intro 14551
intro 14552
mp 476 1420 14553
intro 14554
dne 14555
mp 121 14550 14556
intro 14557
mp 474 1420 1420
intro 14559
intro 14560
mp 476 1420 14561
intro 14562
dne 14563
mp 474 14558 14564
intro 14565
mp 477 1420 1420
intro 14567
intro 14568
mp 479 1420 14569
intro 14570
dne 14571
mp 477 14566 14572
intro 14573
mp 479 1420 7981
intro 14575
dne 14576
mp 380 14574 14577
intro 14578
mp 480 14579 1420
mp 14453 1420 14580
intro 14581
gen 14582
mp 482 1420 14583
intro 14584
dne 14585
intro 14586
gen 14587
mp 14384 14437 14588
gen 14589
mp 485 14367 14590
intro 14591
+ 2907 1
= 14593 2903
imp 14594 89
all 14595
imp 14596 89
= 5221 18
imp 14598 89
all 14599
imp 14600 89
imp 14601 2099
all 14602
spec 166 5 1420
spec 14603 1 14604
spec 164 51 14605
= 169 2903
imp 14607 89
all 14608
imp 14609 89
= 14593 168
imp 14611 89
all 14612
imp 14613 89
+ 3548 1
= 14615 307
imp 14616 89
all 14617
imp 14618 89
= 14615 5
imp 14620 89
all 14621
imp 14622 89
imp 1810 14623
imp 14619 14624
+ 3553 1
= 14626 17
imp 14627 89
all 14628
imp 14629 89
= 14626 5
imp 14631 89
all 14632
imp 14633 89
imp 108 14634
imp 14630 14635
all 14636
spec 125 2903 1420
spec 14637 6 14638
spec 14625 3371 14639
= 2903 6
imp 2909 14623
spec 110 2903 1420
spec 14642 6 14643
subst 2654 6 2900 2934 2656
subst 2909 2900 6 14645 2906
mp 14641 14644 14646
mp 14614 14640 14647
= 7 2903
imp 14649 89
all 14650
imp 14651 89
= 308 168
imp 14653 89
all 14654
imp 14655 89
imp 186 1810
imp 14656 14657
spec 2864 193 2866
spec 14658 3371 14659
mp 173 14660 1420
= 193 3371
imp 12570 186
spec 110 193 1420
spec 14663 3371 14664
subst 12573 3371 376 12572 12587
subst 12570 376 3371 14666 12589
mp 14662 14665 14667
mp 14652 14661 14668
mp 14610 14648 14669
mp 14597 14606 14670
intro 14671
gen 14672
gen 14673
mp 463 14592 14674
intro 14675
= 3373 535
imp 14677 89
all 14678
imp 14679 89
* 112 64
= 14681 69
spec 14678 64 1420
* 127 10690
= 14684 1
* 448 5
* 2974 17
= 14687 3545
refl 14686
law 14689
subst 14688 448 17 1420 14690
= 1 14687
spec 5090 5 5096
subst 14692 14686 14681 14693 14690
subst 14685 14686 69 14691 14694
mp 14682 14683 14695
intro 14696
mp 14680 1420 14697
intro 14698
gen 14699
mp 451 1420 14700
intro 14701
dne 14702
intro 14703
gen 14704
gen 14705
gen 14706
mp 460 14676 14707
intro 14708
+ 12129 1
= 14710 69
imp 14711 89
all 14712
imp 14713 89
= 376 12129
imp 14715 89
all 14716
imp 14717 89
= 14710 5
imp 14719 89
all 14720
imp 14721 89
imp 14722 380
imp 14718 14723
spec 2642 12129 2643
spec 14724 59 14725
= 51 12129
= 51 1
imp 14728 380
spec 110 51 1420
spec 14729 12129 14730
= 1 12129
refl 12129
law 14733
subst 14732 12129 51 12144 14734
mp 14727 14731 14735
mp 14718 14726 14736
= 14710 148
imp 14738 89
all 14739
imp 14740 89
imp 380 14741
imp 675 14742
= 9597 2974
imp 14744 89
all 14745
imp 14746 89
imp 108 14747
imp 546 14748
all 14749
spec 9612 5 9613
spec 14750 51 14751
spec 14743 1 14752
mp 439 14753 1420
mp 380 14754 1420
mp 14714 14737 14755
intro 14756
intro 14757
gen 14758
gen 14759
mp 447 14709 14760
intro 14761
imp 97 434
spec 175 0 1420
spec 14763 1 14764
mp 97 14765 11619
gen 14766
mp 435 14762 14767
intro 14768
= 51 255
imp 14770 89
all 14771
imp 14772 89
imp 14773 89
imp 253 14774
imp 14775 89
= 51 275
imp 14777 89
all 14778
imp 14779 89
imp 14780 89
imp 273 14781
imp 14782 89
s 2865
+ 14784 1
= 14785 289
imp 14786 89
all 14787
imp 14788 89
+ 294 2865
= 51 14790
imp 14791 89
all 14792
imp 14793 89
imp 14794 89
imp 14789 14795
imp 14796 89
imp 14783 14797
imp 399 14798
all 14799
all 14800
imp 14776 89
imp 14801 14802
imp 14803 89
imp 14804 89
imp 14776 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
spec 427 51 1420
s 12129
= 228 14812
imp 14813 89
all 14814
imp 14815 89
* 1 14812
+ 14817 51
= 51 14818
imp 14819 89
all 14820
imp 14821 89
imp 14822 89
imp 14816 14823
imp 14824 89
* 168 51
s 14826
= 7 14827
imp 14828 89
all 14829
imp 14830 89
* 1 14827
+ 14832 5
= 51 14833
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
imp 14831 14838
imp 14839 89
+ 3383 1
* 287 51
s 14842
= 14841 14843
imp 14844 89
all 14845
imp 14846 89
* 1 14843
+ 14848 3360
= 51 14849
imp 14850 89
all 14851
imp 14852 89
imp 14853 89
imp 14847 14854
imp 14855 89
imp 14840 14856
imp 399 14857
all 14858
all 14859
imp 14825 89
imp 14860 14861
imp 14862 89
imp 14863 89
imp 14825 14864
imp 14865 89
spec 14808 51 1420
+ 227 0
= 14868 14812
spec 14814 0 1420
= 14868 1
+ 51 51
= 1 14812
= 14812 1
= 1 14872
= 14872 1
+ 51 0
s 14877
= 14878 193
add0 51
law 14880
refl 14878
law 14882
subst 14879 14877 51 14881 14883
addS 51 0
law 14885
subst 14876 14878 227 14884 14886
refl 14872
law 14888
subst 14875 14872 227 14887 14889
= 14812 193
refl 14812
law 14892
subst 14891 12129 51 12144 14893
subst 14874 227 14872 14890 14894
subst 14873 14812 14872 14895 14893
+ 14872 0
add0 14872
law 14898
= 14868 12575
refl 14868
law 14901
subst 14900 227 14872 14890 14902
subst 14871 14897 14872 14899 14903
subst 14871 14872 14812 14896 14904
mp 14869 14870 14905
intro 14906
mp 14816 1420 14907
* 0 14812
+ 14909 51
= 51 14910
spec 14820 0 1420
= 1 14910
= 14910 1
+ 0 51
spec 3 51 1420
= 14910 3371
= 14909 1
* 0 14872
spec 49 14872 1420
= 14909 48
refl 14909
law 14922
subst 14921 14812 14872 14895 14923
subst 14918 14919 0 14920 14924
refl 14910
law 14926
subst 14917 14909 0 14925 14927
subst 14914 14915 51 14916 14928
subst 14913 14910 51 14929 14927
mp 14911 14912 14930
intro 14931
mp 14822 14908 14932
intro 14933
mp 14825 1420 14934
mp 14860 1420 8065
mp 14825 14936 14934
intro 14937
mp 14863 14935 14938
intro 14939
mp 14866 14867 14940
intro 14941
mp 14810 14811 14942
intro 14943
gen 14944
mp 430 14769 14945
intro 14946
+ 148 1
= 14948 17
imp 14949 89
all 14950
imp 14951 89
= 113 148
imp 14953 89
all 14954
imp 14955 89
= 128 146
imp 14957 89
all 14958
imp 14959 89
= 147 5
imp 14961 89
all 14962
imp 14963 89
imp 14964 811
imp 14960 14965
spec 7825 70 7826
spec 14966 5 14967
= 128 2974
imp 14969 89
all 14970
imp 14971 89
imp 380 14972
spec 386 17 1420
spec 14973 1 14974
imp 4168 380
imp 97 14976
spec 210 0 1420
spec 14977 1 14978
mp 97 14979 11619
refl 0
law 14981
subst 191 0 1 1420 14982
mp 191 1420 14983
intro 14984
mp 4168 14980 14985
mp 380 14975 14986
mp 14956 14968 14987
= 148 1
imp 14989 14964
spec 110 70 1420
spec 14990 5 14991
mp 388 14992 1420
mp 14952 14988 14993
intro 14994
* 17 0
mul0 17
law 14997
= 148 448
refl 70
law 15000
subst 14999 1 0 1420 15001
subst 14989 14996 0 14998 15002
= 1 148
subst 15004 70 5 1420 15001
subst 5520 70 0 15003 15005
mp 1486 1420 15006
intro 15007
mp 192 14995 15008
mp 117 1420 15009
intro 15010
gen 15011
mp 390 1420 15012
intro 15013
dne 15014
intro 15015
intro 15016
gen 15017
gen 15018
mp 395 14947 15019
intro 15020
+ 10064 1
= 15022 69
imp 15023 89
all 15024
imp 15025 89
= 25 10064
imp 15027 89
all 15028
imp 15029 89
= 113 10871
imp 15031 89
all 15032
imp 15033 89
+ 10871 1
= 15035 5
imp 15036 89
all 15037
imp 15038 89
imp 15039 121
imp 15034 15040
spec 9536 10061 9537
spec 15041 59 15042
= 5 10061
imp 5520 121
spec 110 5 1420
spec 15045 10061 15046
= 1 10064
refl 10061
law 15049
subst 15048 10061 5 4888 15050
mp 15044 15047 15051
mp 15030 15043 15052
= 15035 148
imp 15054 89
all 15055
imp 15056 89
imp 380 15057
imp 2060 15058
= 147 2974
imp 15060 89
all 15061
imp 15062 89
imp 108 15063
imp 9578 15064
all 15065
= 2939 148
imp 15067 89
all 15068
imp 15069 89
imp 108 15070
imp 3804 15071
all 15072
all 15073
spec 157 5 1420
spec 15074 5 15075
spec 15066 51 15076
spec 15059 1 15077
mp 1426 15078 1783
mp 380 15079 1420
mp 15026 15053 15080
intro 15081
gen 15082
gen 15083
mp 387 15021 15084
intro 15085
mp 363 1420 1420
intro 15087
intro 15088
mp 365 4060 15089
intro 15090
dne 15091
mp 232 15092 1420
mp 236 15093 1420
intro 15094
intro 15095
intro 15096
gen 15097
gen 15098
gen 15099
mp 375 15086 15100
intro 15101
mp 186 1420 9387
intro 15103
dne 15104
intro 15105
gen 15106
gen 15107
mp 226 15102 15108
intro 15109
imp 4178 89
spec 209 5 11838
imp 475 467
spec 206 5 1420
spec 15113 1 15114
mp 200 15115 1420
mp 204 15112 15116
spec 15045 1 15046
subst 4178 1 5 1420 4180
mp 104 15118 15119
mp 108 1420 15120
intro 15121
mp 15111 15117 15122
intro 15123
gen 15124
gen 15125
mp 222 15110 15126
intro 15127
spec 2864 1 2866
spec 1812 5 15129
spec 6989 1 6990
mp 108 15131 1420
mp 187 15132 1420
mp 186 15130 15133
mp 204 15134 1420
mp 3978 3979 15135
intro 15136
dne 15137
intro 15138
intro 15139
gen 15140
gen 15141
mp 215 15128 15142
intro 15143
mp 192 14055 1420
spec 1386 1 1420
+ 309 5
= 15147 1
= 1 133
refl 135
law 15150
subst 15149 135 17 1420 15151
subst 3985 17 135 15152 3997
= 15147 128
+ 51 5172
+ 112 193
+ 127 6
= 1 15157
= 15157 1
+ 127 2900
= 15160 1
+ 51 5220
= 15162 376
spec 3550 1 3551
refl 5200
law 15165
subst 15163 113 5172 15164 15166
+ 127 376
+ 51 128
= 15168 15169
spec 10457 51 10458
spec 15170 1 15171
subst 15161 5200 15155 15167 15172
= 15157 128
refl 15156
law 15175
subst 15174 193 376 12589 15176
subst 15159 5199 15155 15173 15177
subst 15158 15156 15155 15178 15176
+ 3514 1
+ 3516 5
= 15181 1
+ 3516 1
= 15183 15169
spec 12004 112 12005
spec 15184 1 15185
subst 15182 5200 15155 15167 15186
= 15147 13
refl 308
law 15189
subst 15188 307 3514 3572 15190
subst 15148 15180 15155 15187 15191
subst 15148 15155 15156 15179 15192
subst 15154 193 5 13294 15193
subst 15148 135 17 15153 15194
mp 1803 15146 15195
intro 15196
mp 1388 1420 15197
intro 15198
gen 15199
mp 196 15145 15200
intro 15201
dne 15202
mp 1806 1420 15203
intro 15204
= 112 113
subst 15206 0 1 4181 4925
subst 6242 25 5 1420 15207
mp 37 1420 15208
intro 15209
dne 15210
mp 1806 1420 15211
intro 15212
mp 192 15205 15213
intro 15214
dne 15215
mp 1806 1420 15216
intro 15217
gen 15218
mp 107 1420 15219
intro 15220
dne 15221
intro 15222
intro 15223
gen 15224
gen 15225
mp 211 15144 15226
intro 15227
= 8 168
imp 15229 89
all 15230
imp 15231 89
imp 223 15232
all 15233
imp 206 15234
all 15235
imp 97 89
imp 15237 14388
all 15238
ind 206
mp 97 1420 11619
intro 15241
dne 15242
intro 15243
gen 15244
mp 15239 15240 15245
= 25 307
imp 15247 89
all 15248
imp 15249 89
spec 175 1 1420
spec 174 17 15251
imp 14445 550
spec 15253 1 1420
mp 121 3800 1420
subst 2861 193 5 13294 15255
mp 1806 1420 15256
intro 15257
mp 475 15254 15258
mp 467 15252 15259
subst 14441 193 5 13294 15260
mp 15250 1420 15261
intro 15262
gen 15263
mp 196 15145 15264
intro 15265
dne 15266
mp 15232 1420 15267
intro 15268
spec 97 6 1420
subst 14371 0 1 4181 15270
mp 15232 1420 15271
intro 15272
mp 192 15269 15273
intro 15274
dne 15275
intro 15276
gen 15277
intro 15278
gen 15279
mp 15236 15246 15280
mp 207 15228 15281
intro 15282
= 193 0
imp 15284 89
= 6 193
imp 15286 89
all 15287
imp 15288 89
imp 15285 15289
imp 198 15290
all 15291
= 0 0
imp 15293 89
= 0 193
imp 15295 89
all 15296
imp 15297 89
imp 15294 15298
ind 198
mp 15293 1420 14982
intro 15301
dne 15302
intro 15303
mp 15299 15300 15304
= 193 193
spec 15287 1 1420
refl 193
law 15308
mp 15306 15307 15309
intro 15310
intro 15311
intro 15312
gen 15313
mp 15292 15305 15314
mp 199 15283 15315
intro 15316
mp 186 15130 1420
spec 110 1 1420
spec 109 5 15319
subst 4289 5 1 1420 4297
mp 4178 15320 15321
mp 204 15318 15322
mp 3978 3979 15323
intro 15324
intro 15325
gen 15326
gen 15327
mp 190 15317 15328
intro 15329
nz 1
law 15331
+ 5 193
= 15333 2910
+ 1 6
= 15335 12575
= 6 0
imp 15336 15337
+ 1 168
= 15339 13
= 168 5
imp 15340 15341
all 15342
spec 46 193 1420
spec 15343 0 15344
spec 15338 5 15345
+ 17 6
= 15347 1
= 1 2912
refl 2910
law 15350
subst 15349 2910 5 2916 15351
subst 12546 5 2910 15352 1420
+ 17 2900
= 15354 1
+ 17 376
= 15356 12555
spec 10301 51 10302
spec 15357 1 15358
subst 15355 11481 12543 12553 15359
= 15347 25
refl 15333
law 15362
subst 15361 193 376 12589 15363
subst 15348 11480 12543 15360 15364
subst 15348 12543 7 12565 15365
subst 15348 7 2910 15353 15366
mp 15334 15346 15367
mp 15284 15332 15368
mp 89 1420 15369
intro 15370
gen 15371
mp 179 1420 15372
intro 15373
dne 15374
intro 15375
gen 15376
mp 182 15330 15377
intro 15378
spec 14654 1 1420
+ 307 5
= 15381 193
= 1 135
refl 25
law 15384
subst 15383 25 5 1420 15385
subst 4289 5 25 15386 4297
= 15381 1
+ 51 42
s 25
s 135
= 1 15391
= 15391 1
+ 42 51
+ 5 112
+ 15395 51
= 15396 1
+ 1 5145
spec 11482 17 11484
+ 1 2907
+ 5 3548
= 15401 8
refl 15400
law 15403
subst 15402 2907 5145 5175 15404
+ 15395 1
= 15406 10299
spec 22 17 10010
spec 15407 51 15408
subst 15397 15400 15398 15405 15409
subst 15397 15398 15389 15399 15410
s 42
= 1 15396
+ 42 0
s 15414
+ 15395 0
s 15416
= 15417 193
add0 42
law 15419
refl 15415
law 15421
subst 15418 15414 42 15420 15422
addS 42 0
law 15424
subst 15397 15415 15412 15423 15425
refl 15394
law 15427
subst 15413 15394 15412 15426 15428
= 15391 193
spec 5173 1 5174
refl 15390
law 15432
subst 15430 25 42 15431 15433
subst 15393 15412 15394 15429 15434
subst 15393 15394 15389 15411 15435
subst 15392 15390 15389 15436 15433
+ 3514 5
= 15438 1
+ 51 135
= 15440 376
refl 12555
law 15442
subst 15441 25 42 15431 15443
= 15180 5200
spec 12004 17 12005
spec 15445 1 15446
subst 15439 12555 15389 15444 15447
= 15381 13
refl 169
law 15450
subst 15449 168 5145 5188 15451
subst 15388 12554 15389 15448 15452
subst 15388 15389 15390 15437 15453
subst 15382 25 5 15387 15454
mp 170 15380 15455
intro 15456
mp 14656 1420 15457
intro 15458
gen 15459
mp 107 1420 15460
intro 15461
dne 15462
intro 15463
gen 15464
gen 15465
mp 176 15379 15466
intro 15467
spec 130 1 1420
+ 113 5
= 15470 18
= 5221 113
= 5220 112
imp 15472 15473
= 7537 8
= 7536 5
imp 15475 15476
all 15477
spec 40 113 1420
spec 15478 17 15479
spec 15474 5 15480
+ 5220 17
= 15482 1
+ 1 15395
+ 133 5
= 1 15485
= 15485 1
+ 5140 5
= 15488 1
+ 5 5172
spec 32 112 10317
+ 17 5220
= 15492 25
refl 10299
law 15494
subst 15493 113 5172 15164 15495
+ 5140 1
+ 17 128
= 15497 15498
spec 9967 112 9968
spec 15499 1 15500
subst 15489 10299 15490 15496 15501
subst 15489 15490 15484 15491 15502
= 15485 13
spec 3550 5 3551
refl 159
law 15506
subst 15504 135 15395 15505 15507
subst 15487 15406 15484 15503 15508
subst 15486 159 15484 15509 15507
+ 5172 5
+ 5 127
+ 15512 17
= 15513 1
+ 1 135
+ 5 133
= 15516 8
refl 15515
law 15518
subst 15517 135 15395 15505 15519
+ 15512 1
= 15521 5203
spec 22 112 10010
spec 15522 5 15523
subst 15514 15515 15484 15520 15524
= 15482 42
refl 15470
law 15527
subst 15526 113 5172 15164 15528
subst 15483 15511 15484 15525 15529
subst 15483 15484 159 15510 15530
subst 15483 159 18 1420 15531
mp 15471 15481 15532
mp 114 15469 15533
intro 15534
mp 132 1420 15535
intro 15536
gen 15537
mp 162 1420 15538
intro 15539
dne 15540
intro 15541
gen 15542
gen 15543
gen 15544
mp 167 15468 15545
intro 15546
= 3455 146
imp 15548 89
all 15549
imp 15550 89
= 3467 1163
imp 15552 89
all 15553
imp 15554 89
+ 3360 3373
+ 1163 15556
= 15557 146
spec 15553 15556 1420
+ 3365 64
+ 3311 15560
= 15561 1113
= 1 9854
refl 657
law 15564
subst 15563 657 127 1420 15565
subst 8841 127 657 15566 8843
* 9854 5
+ 3365 15568
+ 3311 15569
* 9854 1
= 15570 15571
= 1 5220
refl 113
law 15574
subst 15573 113 17 1420 15575
subst 3985 17 113 15576 3997
= 15570 1
+ 3360 952
+ 3022 15579
+ 64 15580
* 657 113
* 9854 5220
= 1 15583
= 15583 1
+ 5 341
* 15586 5172
+ 17 263
* 15588 15512
= 15589 1
+ 64 3360
+ 3022 952
+ 15591 15592
+ 10690 3365
+ 992 6439
+ 15594 15595
= 15596 1
+ 3360 15592
+ 64 15598
+ 3365 15595
+ 10690 15600
= 15601 10708
+ 3365 9937
+ 992 3366
= 15603 15604
spec 12991 3022 12992
spec 15605 952 15606
refl 15599
law 15608
subst 15602 15598 15580 15607 15609
+ 15594 1
+ 10690 3366
= 15611 15612
spec 10818 3360 10819
spec 15613 15592 15614
subst 15597 15599 15581 15610 15615
* 5 5172
* 341 5172
+ 15617 15618
* 17 15512
* 263 15512
+ 15620 15621
= 15622 1
+ 15591 15618
+ 15594 15621
= 15625 15611
= 15621 1
+ 3021 1163
+ 2978 3311
= 15629 1
+ 3022 1163
+ 992 3311
= 15632 9937
spec 10528 112 10529
refl 15631
law 15635
subst 15633 1163 952 15634 15636
+ 1 3311
= 15629 15638
refl 15628
law 15640
subst 15639 3021 3022 10530 15641
subst 15630 15631 15592 15637 15642
* 263 8
+ 2978 10527
= 15644 15645
* 700 8
+ 2986 13109
= 15647 15648
all 15649
spec 74 341 1420
spec 15650 1 15651
spec 15646 112 15652
subst 15627 15628 15592 15643 15653
refl 15624
law 15655
subst 15626 15618 15592 15654 15656
+ 1 15621
= 15622 15658
= 15620 1
+ 59 3360
+ 69 3365
= 15662 3367
refl 15661
law 15664
subst 15663 59 64 12049 15665
spec 10078 1 10079
spec 72 112 15667
subst 15660 15661 15591 15666 15668
refl 15619
law 15670
subst 15659 15617 15591 15669 15671
subst 15623 15624 15593 15657 15672
* 15588 1
+ 70 10527
= 15674 15675
* 135 1
+ 448 59
= 15677 15678
all 15679
spec 80 5 1420
spec 15680 341 15681
spec 15676 5172 15682
subst 15590 15619 15593 15673 15683
subst 15590 15593 15581 15616 15684
* 15586 113
* 15588 5220
= 15687 15674
refl 15686
law 15689
subst 15688 113 5172 15164 15690
* 1 5220
= 15583 15692
spec 10170 5 10171
refl 15582
law 15695
subst 15693 657 15586 15694 15696
subst 15585 15686 15587 15691 15697
subst 15585 15587 15581 15685 15698
subst 15584 15582 15581 15699 15696
+ 3022 3360
+ 64 15701
+ 952 15702
+ 992 3365
+ 10690 15704
+ 6439 15705
= 15706 1
+ 952 15701
+ 64 15708
+ 6439 15704
+ 10690 15710
= 15711 10708
= 15710 1
+ 952 3360
+ 3022 15714
+ 6439 3365
+ 992 15716
= 15717 9937
+ 6439 1
+ 1 6439
= 15719 15720
spec 15 952 1420
spec 15721 3360 15722
refl 15715
law 15724
subst 15718 15714 15579 15723 15725
+ 6439 9937
+ 992 15719
= 15727 15728
+ 6466 8
+ 6466 1
+ 5 15731
= 15730 15732
all 15733
spec 34 952 1420
spec 15734 3022 15735
spec 15729 3360 15736
subst 15713 15715 15580 15726 15737
refl 15709
law 15739
subst 15712 15708 15580 15738 15740
+ 6439 10708
+ 10690 15719
= 15742 15743
spec 15734 64 15735
spec 15744 15701 15745
subst 15707 15709 15581 15741 15746
* 657 1
+ 3360 15748
+ 952 15749
+ 6439 15569
= 15751 15719
= 15569 1
+ 64 3022
+ 3360 15754
+ 10690 992
+ 3365 15756
= 15757 1
+ 3360 3022
+ 64 15759
+ 3365 992
+ 10690 15761
= 15762 10708
spec 3368 3022 3369
refl 15760
law 15765
subst 15763 15759 15701 15764 15766
+ 3365 10708
= 15768 15612
spec 12991 64 12992
spec 15769 3022 15770
subst 15758 15760 15702 15767 15771
= 15569 3366
= 15568 1
* 15586 1
* 15588 5
= 15776 1
+ 59 3021
+ 69 2978
= 15779 1
+ 64 3021
+ 10690 2978
= 15782 10708
refl 15781
law 15784
subst 15783 3021 3022 10530 15785
= 15779 10534
refl 15778
law 15788
subst 15787 59 64 12049 15789
subst 15780 15781 15754 15786 15790
spec 15676 1 15682
subst 15777 15778 15754 15791 15792
= 15568 64
refl 15748
law 15795
subst 15794 657 15586 15694 15796
subst 15774 15775 15754 15793 15797
refl 15749
law 15799
subst 15773 15748 15754 15798 15800
subst 15753 15755 15702 15772 15801
refl 15750
law 15803
subst 15752 15749 15702 15802 15804
+ 1 15569
= 15570 15806
+ 1163 15749
refl 15808
law 15809
subst 15807 1163 952 15634 15810
subst 15578 15750 15703 15805 15811
subst 15578 15703 15581 15747 15812
subst 15578 15581 15582 15700 15813
subst 15572 113 17 15577 15814
subst 15562 657 127 15567 15815
mp 15558 15559 15816
intro 15817
mp 15555 1420 15818
intro 15819
gen 15820
mp 116 1420 15821
intro 15822
dne 15823
mp 15551 1420 15824
intro 15825
gen 15826
mp 131 1420 15827
intro 15828
dne 15829
intro 15830
intro 15831
gen 15832
gen 15833
gen 15834
gen 15835
mp 158 15547 15836
intro 15837
+ 5137 1
= 15839 133
imp 15840 89
all 15841
imp 15842 89
+ 1166 1
= 15844 5137
imp 15845 89
all 15846
imp 15847 89
+ 5137 8
= 15849 133
spec 15846 8 1420
+ 1166 18
= 15852 5172
+ 9854 1
= 15852 15854
= 15852 1
+ 5 5195
+ 1 15857
+ 657 113
+ 9854 5220
= 1 15860
= 15860 1
+ 15586 5172
+ 15588 15512
= 15864 1
+ 1 5195
+ 5 15866
spec 32 5195 10317
+ 341 5172
+ 5 15869
+ 263 15512
+ 17 15871
= 15872 25
= 15871 1
+ 1 5137
+ 5 1166
= 15876 8
spec 10170 112 10171
refl 15875
law 15879
subst 15877 5137 5195 15878 15880
+ 700 8
+ 5 1622
= 15882 15883
all 15884
spec 34 341 1420
spec 15885 1 15886
spec 5164 112 15887
subst 15874 15875 15866 15881 15888
refl 15870
law 15890
subst 15873 15869 15866 15889 15891
+ 15588 1
+ 17 1341
= 15893 15894
spec 9967 341 9968
spec 15895 5172 15896
subst 15865 15870 15867 15892 15897
subst 15865 15867 15858 15868 15898
+ 15586 113
+ 15588 5220
= 15901 15893
refl 15900
law 15903
subst 15902 113 5172 15164 15904
+ 1 5220
= 15860 15906
refl 15859
law 15908
subst 15907 657 15586 15694 15909
subst 15862 15900 15863 15905 15910
subst 15862 15863 15858 15899 15911
subst 15861 15859 15858 15912 15909
+ 5195 13
+ 127 263
+ 15915 10019
= 15916 1
+ 1 15586
+ 112 15918
+ 5 15588
+ 127 15920
= 15921 1
+ 112 15586
+ 1 15923
+ 127 15588
+ 5 15925
= 15926 8
+ 127 25
= 15928 15498
spec 10457 5 10458
spec 15929 341 15930
refl 15924
law 15932
subst 15927 15923 15857 15931 15933
spec 5204 15586 10465
subst 15922 15924 15858 15934 15935
+ 341 13
+ 112 15937
+ 263 10019
+ 127 15939
= 15940 128
= 15939 1
+ 1 657
+ 5 9854
= 15944 8
refl 15943
law 15946
subst 15945 657 15586 15694 15947
spec 5164 5 15887
subst 15942 15943 15918 15948 15949
refl 15938
law 15951
subst 15941 15937 15918 15950 15952
+ 15915 1
+ 127 1341
= 15954 15955
+ 657 1
= 15957 10454
all 15958
spec 23 112 1420
spec 15959 341 15960
spec 15956 13 15961
subst 15917 15938 15919 15953 15962
subst 15917 15919 15858 15936 15963
+ 5195 8
+ 15915 18
= 15966 15954
refl 15965
law 15968
subst 15967 8 13 10259 15969
+ 1 18
= 15852 15971
refl 15849
law 15973
subst 15972 5137 5195 15878 15974
subst 15856 15965 15914 15970 15975
subst 15856 15914 15858 15964 15976
subst 15856 15858 15859 15913 15977
subst 15855 113 17 15577 15978
subst 15853 657 127 15567 15979
mp 15850 15851 15980
intro 15981
mp 15848 1420 15982
intro 15983
gen 15984
mp 116 1420 15985
intro 15986
dne 15987
mp 15843 1420 15988
intro 15989
gen 15990
mp 131 1420 15991
intro 15992
dne 15993
intro 15994
intro 15995
gen 15996
gen 15997
gen 15998
gen 15999
mp 145 15838 16000
intro 16001
= 5202 17
spec 3802 8 1420
+ 341 18
= 16005 1
= 16005 13
= 1 7536
subst 16008 5220 112 1420 7658
refl 112
law 16010
subst 11798 112 5220 16009 16011
+ 1 15512
+ 7536 5
= 1 16014
= 16014 1
+ 7829 5
= 16017 1
+ 5 3549
spec 32 127 10317
+ 17 657
= 16021 25
spec 5153 1 5154
refl 5203
law 16024
subst 16022 128 3549 16023 16025
+ 7829 1
+ 17 1285
= 16027 16028
spec 9967 127 9968
spec 16029 1 16030
subst 16018 5203 16019 16026 16031
subst 16018 16019 16013 16020 16032
= 16014 13
spec 5153 5 5154
refl 5221
law 16036
subst 16034 5220 15512 16035 16037
subst 16016 15521 16013 16033 16038
subst 16015 5221 16013 16039 16037
+ 127 13
+ 341 10019
= 16042 1
+ 5 7536
= 16044 8
refl 15906
law 16046
subst 16045 5220 15512 16035 16047
spec 5165 1 5166
spec 10456 5 16049
subst 16043 15906 16013 16048 16050
= 16005 1285
refl 5202
law 16053
subst 16052 8 13 10259 16054
subst 16006 16041 16013 16051 16055
subst 16006 16013 5221 16040 16056
subst 16007 5220 112 16012 16057
subst 16006 113 17 15577 16058
mp 16003 16004 16059
intro 16060
mp 3804 1420 16061
intro 16062
gen 16063
mp 116 1420 16064
intro 16065
dne 16066
mp 2099 1420 16067
intro 16068
gen 16069
mp 116 1420 16070
intro 16071
dne 16072
intro 16073
intro 16074
gen 16075
gen 16076
gen 16077
mp 126 16002 16078
intro 16079
= 2910 1
spec 106 0 1420
= 2912 1
subst 16083 5 1 1420 2916
mp 16081 16082 16084
intro 16085
intro 16086
gen 16087
gen 16088
mp 111 16080 16089
intro 16090
= 3371 193
spec 100 51 1420
= 1 6
subst 16094 193 376 12589 15309
subst 12574 376 193 16095 12572
mp 16092 16093 16096
intro 16097
gen 16098
mp 103 16091 16099
intro 16100
spec 95 1 1420
spec 3 1 1420
mp 3 16102 16103
intro 16104
gen 16105
mp 98 16101 16106
intro 16107
= 12575 1
spec 90 0 1420
mp 16109 16110 12579
intro 16111
gen 16112
mp 93 16108 16113
intro 16114
* 69 193
* 5 193
* 17 16117
= 16116 16118
imp 84 16119
all 16120
* 59 0
* 1 0
* 5 16123
= 16122 16124
ind 84
* 69 0
= 16127 1
* 5 0
= 14996 70
= 1 16129
mul0 1
law 16132
refl 16123
law 16134
subst 16131 16123 0 16133 16135
refl 16129
law 16137
subst 16130 0 16123 16136 16138
= 1 14996
mul0 5
law 16141
subst 16140 16129 0 16142 16138
subst 4167 16129 16124 16139 16143
mul0 59
law 16145
subst 16128 0 16124 16144 16146
mp 16125 16126 16147
* 535 6
= 16149 1
+ 82 69
* 535 5
+ 16152 535
= 16153 1
+ 83 69
+ 13216 535
= 16156 1
+ 59 5
* 17 16158
+ 69 17
* 112 16160
= 16161 448
* 17 6
= 1 16163
mulS 5 1
law 16165
refl 16117
law 16167
subst 16164 16117 16158 16166 16168
refl 16159
law 16170
subst 16162 16158 16117 16169 16171
= 1 16161
+ 69 1
* 112 16174
+ 13216 448
= 16175 16176
spec 10884 59 10885
spec 16177 5 16178
subst 16173 16159 16155 16179 16171
subst 16157 16159 16118 16172 16180
= 16153 12351
refl 16151
law 16183
subst 16182 82 83 1420 16184
subst 16154 16155 16118 16181 16185
mulS 69 1
law 16187
subst 16150 16151 16118 16186 16188
intro 16189
gen 16190
mp 16121 16148 16191
gen 16192
gen 16193
mp 87 16115 16194
intro 16195
+ 112 17
* 16197 5
= 16198 1
* 1 18
* 5 16197
= 16201 1
+ 3545 64
+ 3360 10690
= 16204 1
+ 70 64
+ 148 10690
= 16207 14948
spec 66 1 1420
spec 65 5 16209
refl 16206
law 16211
subst 16208 64 59 16210 16212
+ 1 10690
= 16204 16214
spec 65 17 16209
refl 16203
law 16217
subst 16215 3545 70 16216 16218
subst 16205 16206 77 16213 16219
* 5 113
+ 3360 59
= 16221 16222
spec 73 17 10114
spec 16223 5 16224
subst 16202 16203 77 16220 16225
* 16197 1
* 1 16197
= 16227 16228
spec 66 18 1420
spec 16229 1 16230
subst 16199 16200 77 16226 16231
gen 16232
gen 16233
gen 16234
mp 81 16196 16235
intro 16236
* 17 15333
* 17 193
+ 69 16239
= 16238 16240
imp 72 16241
all 16242
* 5 12575
+ 59 16129
= 16244 16245
ind 72
* 17 2910
= 16248 1
= 69 1
+ 59 0
+ 69 0
= 16252 16174
refl 16251
law 16254
subst 16253 0 16129 16143 16255
= 1 16252
add0 59
law 16258
subst 16257 16251 59 16259 16255
subst 16250 16251 16245 16256 16260
= 16248 70
refl 16244
law 16263
subst 16262 12575 1 12579 16264
subst 16249 59 16245 16261 16265
mp 16246 16247 16266
* 112 15347
= 16268 1
* 17 9
s 18
* 112 16271
= 16272 1
+ 68 17
* 112 18
+ 16275 112
= 16276 1
+ 71 17
+ 535 148
+ 16279 112
= 16280 1
+ 70 17
+ 69 16282
+ 148 112
+ 535 16284
+ 535 1
= 16285 16286
* 112 6
= 1 16288
mulS 17 1
law 16290
refl 16239
law 16292
subst 16289 16239 16282 16291 16293
refl 16283
law 16295
subst 16287 16282 16239 16294 16296
+ 16279 1
+ 535 14948
= 16298 16299
+ 4795 5
+ 16301 1
+ 4795 8
= 16302 16303
all 16304
spec 23 69 1420
spec 16305 70 16306
spec 16300 17 16307
subst 16281 16283 16240 16297 16308
= 16276 5172
refl 16274
law 16311
subst 16310 68 71 1420 16312
subst 16277 16278 16240 16309 16313
mulS 17 8
law 16315
subst 16273 16274 16240 16314 16316
= 16268 448
addS 5 1
law 16319
refl 16238
law 16321
subst 16318 15333 9 16320 16322
subst 16269 16270 16240 16317 16323
intro 16324
gen 16325
mp 16243 16267 16326
gen 16327
gen 16328
mp 75 16237 16329
intro 16330
= 16117 14076
imp 65 16332
all 16333
= 16123 48
ind 65
= 16129 1
* 0 5
= 1 16338
spec 49 1 1420
refl 48
law 16341
subst 16339 48 0 16340 16342
subst 16337 0 48 16343 16133
mp 16335 16336 16344
= 16163 1
= 16160 1
+ 64 5
* 6 17
= 1 16349
spec 62 1 1420
spec 61 5 16351
refl 14076
law 16353
subst 16350 14076 16348 16352 16354
= 16160 42
refl 16158
law 16357
subst 16356 59 64 1420 16358
subst 16347 16348 14076 16355 16359
subst 16346 16158 14076 16360 16166
intro 16361
gen 16362
mp 16334 16345 16363
gen 16364
mp 67 16331 16365
intro 16366
* 6 193
+ 16117 193
= 16368 16369
imp 61 16370
all 16371
+ 16123 0
= 14200 16373
ind 61
= 14204 1
+ 16129 0
= 1 16377
add0 16123
law 16379
refl 16373
law 16381
subst 16378 16373 16123 16380 16382
subst 4167 16123 16373 16383 16136
subst 16376 0 16373 16384 14208
mp 16374 16375 16385
* 168 6
= 16387 1
+ 12797 168
= 16389 1
+ 60 6
+ 69 5
+ 16392 168
= 16393 1
+ 60 5
s 16395
+ 16392 17
s 16397
= 16398 1
+ 16158 1
s 16400
+ 16160 5
s 16402
= 16403 1
+ 16158 193
+ 16160 6
= 16406 15335
refl 16405
law 16408
subst 16407 16158 16117 16169 16409
= 1 16406
addS 16158 1
law 16412
subst 16411 16405 16401 16413 16409
subst 16404 16405 16369 16410 16414
= 16398 193
+ 16392 1
+ 16174 5
= 16417 16418
+ 627 1
+ 16286 5
= 16420 16421
all 16422
spec 29 59 1420
spec 16423 1 16424
spec 16419 5 16425
refl 16396
law 16427
subst 16416 16395 16400 16426 16428
subst 16399 16401 16369 16415 16429
addS 60 5
law 16431
subst 16394 16396 16369 16430 16432
= 16389 15339
subst 16434 58 60 1420 14325
subst 16390 16391 16369 16433 16435
mulS 6 1
law 16437
subst 16388 14323 16369 16436 16438
intro 16439
gen 16440
mp 16372 16386 16441
gen 16442
mp 63 16367 16443
intro 16444
* 51 193
= 16446 193
imp 56 16447
all 16448
* 51 0
= 16450 0
ind 56
mul0 51
law 16453
mp 16451 16452 16454
* 51 6
= 16456 1
+ 55 51
+ 248 51
= 16459 1
+ 55 0
s 16461
+ 248 0
s 16463
= 16464 1
s 55
= 249 193
refl 16466
law 16468
subst 16467 55 1 1420 16469
= 16464 193
add0 55
law 16472
refl 16462
law 16474
subst 16471 16461 55 16473 16475
subst 16465 16466 193 16470 16476
addS 55 0
law 16478
subst 16460 16462 193 16477 16479
mulS 51 1
law 16481
subst 16457 16458 193 16480 16482
intro 16483
gen 16484
mp 16449 16455 16485
mp 57 16445 16486
intro 16487
= 10061 1
+ 16123 1
+ 16129 5
= 16491 1
= 16491 13
refl 16490
law 16494
subst 16493 16123 0 16133 16495
subst 16492 2 1 16103 16496
mulS 1 0
law 16498
subst 16489 16490 1 16497 16499
gen 16500
mp 54 16488 16501
intro 16502
* 0 193
= 16504 0
imp 49 16505
all 16506
* 0 0
= 16508 0
ind 49
mul0 0
law 16511
mp 16509 16510 16512
* 0 6
= 16514 1
+ 48 0
+ 16338 0
= 16517 1
add0 48
law 16519
subst 16518 48 0 1420 16520
mulS 0 1
law 16522
subst 16515 16516 0 16521 16523
intro 16524
gen 16525
mp 16507 16513 16526
mp 50 16503 16527
intro 16528
= 113 25
imp 16530 5659
= 128 8
= 127 5
imp 16532 16533
all 16534
spec 40 17 1420
spec 16535 5 16536
spec 16531 1 16537
= 135 1
= 15395 1
spec 14 5 12571
subst 16540 13 8 16541 1420
subst 16539 42 8 16542 15431
mp 36 16538 16543
intro 16544
gen 16545
gen 16546
gen 16547
mp 47 16529 16548
intro 16549
+ 17 193
= 16551 15333
imp 16552 37
imp 38 16553
all 16554
= 2910 12575
imp 16556 104
ind 38
subst 16083 12575 1 12579 1420
subst 5520 2910 1 16559 15352
intro 16560
mp 16557 16558 16561
= 15390 9
inj 25 8
law 16564
+ 112 6
= 16566 1
subst 16567 15333 9 16320 1420
= 1 16566
addS 17 1
law 16570
refl 16551
law 16572
subst 16569 16551 15390 16571 16573
subst 15393 16551 9 16568 16574
mp 16563 16565 16575
mp 36 1420 16576
intro 16577
intro 16578
gen 16579
mp 16555 16562 16580
gen 16581
gen 16582
mp 41 16550 16583
intro 16584
+ 112 18
= 16586 1
+ 16197 5
= 16588 1
+ 10019 1
+ 17 112
+ 16591 1
= 16592 10735
spec 9967 17 9968
spec 16593 1 16594
= 16588 13
spec 5173 5 5174
refl 19
law 16598
subst 16596 18 10019 16597 16599
subst 16589 16590 31 16595 16600
= 1 16588
+ 16197 1
= 16603 10734
spec 5223 5 5224
spec 16604 1 16605
subst 16602 19 20 16606 16599
subst 16587 19 31 16601 16607
gen 16608
gen 16609
gen 16610
mp 35 16585 16611
intro 16612
+ 17 13
+ 135 17
= 1 16615
spec 5223 1 5224
spec 9966 5 16617
refl 26
law 16619
subst 16616 26 16614 16618 16620
= 16586 113
refl 20
law 16623
subst 16622 8 13 10259 16624
subst 16587 16614 26 16621 16625
subst 16589 20 26 16626 16606
gen 16627
gen 16628
gen 16629
mp 30 16613 16630
intro 16631
+ 18 193
+ 17 15333
= 16633 16634
imp 21 16635
all 16636
+ 8 0
+ 5 12575
= 16638 16639
ind 21
+ 18 0
= 16642 1
= 18 25
= 1 2910
refl 12575
law 16646
subst 16645 12575 1 12579 16647
refl 8
law 16649
subst 16644 1 12575 16648 16650
add0 8
law 16652
subst 16643 8 16639 16651 16653
mp 16640 16641 16654
+ 16197 6
= 16656 1
s 19
s 16588
= 16659 1
s 20
s 16586
= 16662 1
+ 17 9
+ 112 16271
= 16665 113
= 1 15347
subst 16667 15333 9 16320 15363
refl 16664
law 16669
subst 16666 9 15333 16668 16670
= 1 16665
addS 17 8
law 16673
subst 16672 16664 16661 16674 16670
subst 16663 16664 16634 16671 16675
= 16659 193
refl 16658
law 16678
subst 16677 19 20 1420 16679
subst 16660 16661 16634 16676 16680
addS 18 1
law 16682
subst 16657 16658 16634 16681 16683
intro 16684
gen 16685
mp 16637 16655 16686
gen 16687
gen 16688
mp 24 16632 16689
intro 16690
= 15333 12538
imp 14 16692
all 16693
= 12575 2
ind 14
+ 0 5
= 1 16697
refl 2
law 16699
subst 16698 2 1 16103 16700
subst 16081 1 2 16701 12579
mp 16695 16696 16702
= 16271 1
s 13
= 1 12541
spec 11 1 1420
spec 10 5 16707
subst 16706 12538 16705 16708 12591
= 16271 193
refl 9
law 16711
subst 16710 8 13 1420 16712
subst 16704 16705 12538 16709 16713
subst 15348 9 12538 16714 16320
intro 16715
gen 16716
mp 16694 16703 16717
gen 16718
mp 16 16691 16719
intro 16720
+ 6 193
s 15333
= 16722 16723
imp 10 16724
all 16725
+ 193 0
= 16727 12576
ind 10
+ 6 0
= 16730 1
subst 15286 1 12575 16648 15309
add0 193
law 16733
subst 16731 193 12576 16732 16734
mp 16728 16729 16735
+ 168 6
= 16737 1
s 7
s 12544
= 16740 1
s 9
s 16271
= 16743 193
refl 16742
law 16745
subst 16744 9 15333 16668 16746
= 16740 193
refl 16739
law 16749
subst 16748 7 9 1420 16750
subst 16741 16742 16723 16747 16751
addS 6 1
law 16753
subst 16738 16739 16723 16752 16754
intro 16755
gen 16756
mp 16726 16736 16757
gen 16758
mp 12 16721 16759
intro 16760
+ 0 193
= 16762 193
imp 3 16763
all 16764
+ 0 0
= 16766 0
ind 3
add0 0
law 16769
mp 16767 16768 16770
+ 0 6
= 16772 1
s 2
s 16697
= 16775 193
refl 16774
law 16777
subst 16776 2 1 1420 16778
addS 0 1
law 16780
subst 16773 16774 193 16779 16781
intro 16782
gen 16783
mp 16765 16771 16784
mp 4 16761 16785"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 1 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((∀ n4 : Nat, (((n2 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((Nat.succ n4) = n3) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, (((n2 + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n3 = n1)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((∃ n4 : Nat, ((n2 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ n4) = n3) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ (∃ n6 : Nat, ((n2 + n6) = (n5 * n0)))))))))))) → (n3 = n1)))))))) :=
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
