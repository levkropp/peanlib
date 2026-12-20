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
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n2
= 4 11
imp 12 7
all 13
imp 14 7
+ 5 3
= 16 1
imp 17 7
all 18
imp 19 7
= 3 0
imp 20 21
+ 11 3
= 23 1
imp 24 7
all 25
imp 26 7
imp 27 21
v n1
s 29
= 30 11
* 1 29
s 32
= 4 33
imp 34 7
all 35
imp 36 7
* 3 33
+ 38 1
= 11 39
imp 40 7
all 41
imp 42 7
imp 43 7
imp 37 44
imp 45 7
s 11
+ 47 3
v n6
= 48 49
imp 50 7
all 51
imp 52 7
+ 30 3
* 47 5
s 55
= 54 56
imp 57 7
all 58
imp 59 7
v n4
* 3 56
+ 62 29
= 61 63
imp 64 7
all 65
imp 66 7
imp 67 7
imp 60 68
imp 69 7
v n9
* 29 71
s 72
+ 73 3
s 47
* 75 5
s 76
= 74 77
imp 78 7
all 79
imp 80 7
* 3 77
+ 82 72
= 61 83
imp 84 7
all 85
imp 86 7
imp 87 7
imp 81 88
imp 89 7
imp 70 90
imp 53 91
all 92
all 93
s 5
+ 95 3
s 61
* 97 29
s 98
= 96 99
imp 100 7
all 101
imp 102 7
* 3 99
+ 104 5
= 11 105
imp 106 7
all 107
imp 108 7
imp 109 7
imp 103 110
imp 111 7
imp 112 7
imp 94 113
imp 114 7
imp 115 7
imp 46 116
imp 117 7
imp 118 7
all 119
imp 120 7
imp 121 7
all 122
imp 123 7
= 54 61
imp 125 7
all 126
imp 127 7
+ 61 3
v n5
* 29 130
= 129 131
imp 132 7
all 133
imp 134 7
imp 135 7
imp 128 136
imp 137 7
imp 138 7
imp 124 139
imp 140 7
imp 141 7
imp 31 142
imp 143 7
imp 144 7
all 145
imp 146 7
imp 147 7
all 148
imp 149 7
imp 15 150
imp 10 151
imp 152 7
imp 28 153
imp 154 7
imp 155 7
imp 22 156
imp 157 7
+ 1 3
= 159 29
imp 160 7
all 161
imp 162 7
imp 158 163
imp 15 164
imp 10 165
all 166
all 167
all 168"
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
s 51
+ 223 1
= 224 112
imp 225 89
all 226
imp 227 89
= 224 17
imp 229 89
all 230
imp 231 89
= 113 51
imp 233 89
all 234
imp 235 89
imp 236 191
= 25 51
imp 238 89
all 239
imp 240 89
imp 241 191
= 6 17
* 51 5
s 244
= 224 245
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
v n6
= 169 259
imp 260 89
all 261
imp 262 89
* 168 112
s 264
= 7 265
imp 266 89
all 267
imp 268 89
* 1 265
+ 270 5
= 127 271
imp 272 89
all 273
imp 274 89
imp 275 89
imp 269 276
imp 277 89
v n9
* 5 279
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
imp 278 298
imp 263 299
all 300
all 301
s 112
+ 303 1
s 127
* 305 5
s 306
= 304 307
imp 308 89
all 309
imp 310 89
* 1 307
+ 312 112
= 17 313
imp 314 89
all 315
imp 316 89
imp 317 89
imp 311 318
imp 319 89
imp 320 89
imp 302 321
imp 322 89
imp 323 89
imp 258 324
imp 325 89
imp 326 89
all 327
imp 328 89
imp 329 89
all 330
imp 331 89
= 7 127
imp 333 89
all 334
imp 335 89
v n5
* 5 337
= 128 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 336 343
imp 344 89
imp 345 89
imp 332 346
imp 347 89
imp 348 89
imp 243 349
imp 350 89
imp 351 89
all 352
imp 353 89
imp 354 89
all 355
imp 356 89
imp 232 357
imp 228 358
imp 359 89
imp 242 360
imp 361 89
imp 362 89
imp 237 363
imp 364 89
imp 365 357
imp 232 366
imp 228 367
all 368
all 369
all 370
+ 51 1
= 372 5
imp 373 89
all 374
imp 375 89
= 25 69
imp 377 89
all 378
imp 379 89
imp 376 380
all 381
all 382
= 70 5
imp 384 89
all 385
imp 386 89
imp 192 108
imp 387 388
all 389
all 390
= 169 0
imp 392 89
all 393
imp 394 89
s 338
+ 396 1
= 397 285
imp 398 89
all 399
imp 400 89
+ 290 338
= 127 402
imp 403 89
all 404
imp 405 89
imp 406 89
imp 401 407
imp 408 89
imp 278 409
imp 395 410
all 411
all 412
imp 258 89
imp 413 414
imp 415 89
imp 416 89
imp 258 417
imp 418 89
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
all 425
= 372 6
imp 427 89
all 428
imp 429 89
all 430
= 372 17
imp 432 89
all 433
imp 434 89
= 372 69
imp 436 89
all 437
imp 438 89
imp 376 439
imp 435 440
all 441
all 442
* 112 1
= 444 17
imp 445 89
all 446
imp 447 89
= 444 69
imp 449 89
all 450
imp 451 89
imp 448 452
all 453
all 454
all 455
imp 173 108
all 457
all 458
= 8 112
imp 460 89
all 461
imp 462 89
= 59 17
imp 464 89
all 465
imp 466 89
imp 463 467
imp 376 468
all 469
imp 121 89
imp 470 471
imp 472 89
imp 473 89
imp 376 474
imp 475 89
imp 476 89
all 477
imp 478 89
all 479
all 480
= 7 303
imp 482 89
all 483
imp 484 89
* 303 1
+ 486 5
= 487 17
imp 488 89
all 489
imp 490 89
imp 491 89
imp 485 492
imp 493 89
imp 494 89
all 495
imp 496 89
all 497
all 498
* 265 1
+ 500 5
= 501 127
imp 502 89
all 503
imp 504 89
imp 505 89
imp 269 506
imp 507 89
imp 508 278
all 509
all 510
all 511
all 512
imp 278 89
all 514
imp 515 89
all 516
all 517
all 518
imp 376 197
all 520
* 5 5
* 5 522
s 523
= 58 524
imp 525 89
all 526
imp 527 89
imp 376 528
all 529
* 112 17
* 531 59
* 148 70
= 532 533
all 534
all 535
all 536
all 537
= 372 127
imp 539 89
all 540
imp 541 89
= 8 127
imp 543 89
all 544
imp 545 89
= 59 337
imp 547 89
all 548
imp 549 89
imp 546 550
imp 376 551
all 552
= 25 112
imp 554 89
all 555
imp 556 89
* 168 337
s 558
* 559 5
* 303 337
s 561
* 562 1
s 563
= 560 564
imp 565 89
all 566
imp 567 89
imp 568 89
all 569
imp 570 89
imp 219 571
imp 557 572
imp 553 573
imp 542 574
all 575
all 576
all 577
all 578
s 70
* 5 580
+ 581 1
* 17 582
s 583
s 69
* 585 580
= 584 586
all 587
all 588
all 589
= 59 112
imp 591 89
all 592
imp 593 89
imp 204 594
imp 376 595
all 596
= 7 112
imp 598 89
all 599
imp 600 89
* 6 127
s 602
* 603 1
* 303 127
s 605
* 606 17
s 607
= 604 608
imp 609 89
all 610
imp 611 89
imp 601 612
all 613
imp 614 89
all 615
imp 616 89
imp 597 617
imp 435 618
all 619
all 620
s 486
+ 531 5
* 622 623
+ 17 624
* 1 623
+ 626 17
* 627 303
+ 628 5
= 625 629
all 630
all 631
all 632
all 633
= 169 606
imp 635 89
all 636
imp 637 89
* 1 606
+ 639 17
= 337 640
imp 641 89
all 642
imp 643 89
imp 644 89
imp 638 645
imp 646 89
* 606 1
= 648 5
imp 649 89
all 650
imp 651 89
+ 337 5
= 653 640
imp 654 89
all 655
imp 656 89
imp 657 89
imp 638 658
imp 659 89
imp 652 660
imp 647 661
all 662
all 663
all 664
all 665
all 666
= 372 112
imp 668 89
all 669
imp 670 89
= 59 127
imp 672 89
all 673
imp 674 89
imp 463 675
imp 376 676
all 677
= 5 640
imp 679 89
all 680
imp 681 89
imp 682 89
imp 638 683
imp 684 89
= 169 337
imp 686 89
all 687
imp 688 89
* 168 259
s 690
= 7 691
imp 692 89
all 693
imp 694 89
v n7
* 1 691
+ 697 5
= 696 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 695 703
imp 704 89
= 112 698
imp 706 89
all 707
imp 708 89
imp 709 89
imp 695 710
imp 711 89
imp 705 712
imp 689 713
all 714
all 715
imp 716 89
imp 685 717
imp 718 89
imp 719 89
all 720
imp 721 89
imp 463 722
imp 678 723
imp 671 724
all 725
all 726
all 727
all 728
imp 278 546
all 730
all 731
all 732
all 733
+ 305 1
s 337
= 735 736
imp 737 89
all 738
imp 739 89
+ 306 112
= 741 337
* 305 1
+ 743 17
= 744 337
imp 745 204
imp 742 746
imp 740 747
all 748
all 749
all 750
all 751
all 752
all 753
= 169 303
imp 755 89
all 756
imp 757 89
+ 486 17
= 759 127
imp 760 89
all 761
imp 762 89
imp 763 89
imp 758 764
imp 765 89
= 487 127
imp 767 89
all 768
imp 769 89
imp 770 89
imp 485 771
imp 772 89
imp 773 104
imp 766 774
all 775
all 776
all 777
all 778
imp 278 508
all 780
all 781
all 782
all 783
= 7 606
imp 785 89
all 786
imp 787 89
+ 639 5
= 337 789
imp 790 89
all 791
imp 792 89
imp 793 89
imp 788 794
imp 795 89
imp 796 104
imp 647 797
all 798
all 799
all 800
all 801
all 802
= 128 5
imp 804 89
all 805
imp 806 89
* 168 127
s 808
= 7 809
imp 810 89
all 811
imp 812 89
* 1 809
+ 814 5
= 112 815
imp 816 89
all 817
imp 818 89
imp 819 89
imp 813 820
imp 821 89
imp 705 822
imp 689 823
all 824
all 825
imp 826 89
all 827
imp 828 89
imp 807 829
imp 470 830
imp 376 831
all 832
all 833
all 834
all 835
* 168 696
s 837
= 7 838
imp 839 89
all 840
imp 841 89
v n8
* 1 838
+ 844 5
= 843 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 842 850
imp 851 89
imp 852 278
imp 263 853
all 854
all 855
imp 856 89
imp 320 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
all 865
all 866
all 867
all 868
* 168 843
s 870
= 7 871
imp 872 89
all 873
imp 874 89
* 1 871
+ 876 5
= 279 877
imp 878 89
all 879
imp 880 89
imp 881 89
imp 875 882
imp 883 89
imp 884 705
imp 689 885
all 886
all 887
= 169 112
imp 889 89
all 890
imp 891 89
= 337 815
imp 893 89
all 894
imp 895 89
imp 896 89
imp 813 897
imp 898 89
imp 899 705
imp 892 900
imp 888 901
all 902
all 903
all 904
all 905
all 906
all 907
all 908
* 5 696
s 910
+ 911 1
= 912 285
imp 913 89
all 914
imp 915 89
+ 290 910
= 127 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 916 922
imp 923 89
imp 278 924
imp 263 925
all 926
all 927
imp 928 321
imp 929 89
imp 930 89
imp 258 931
imp 932 89
imp 933 89
all 934
imp 935 89
imp 936 89
all 937
imp 938 89
s 259
= 169 940
imp 941 89
all 942
imp 943 89
imp 944 925
all 945
all 946
* 112 337
s 948
+ 949 1
s 305
* 951 5
s 952
= 950 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 948
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 947 967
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
imp 939 978
all 979
all 980
all 981
imp 939 89
all 983
imp 984 89
all 985
all 986
* 5 259
s 988
+ 989 1
= 990 285
imp 991 89
all 992
imp 993 89
+ 290 988
= 127 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 994 1000
imp 1001 89
imp 278 1002
imp 395 1003
all 1004
all 1005
= 304 245
imp 1007 89
all 1008
imp 1009 89
+ 250 112
= 17 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1010 1016
imp 1017 89
imp 1018 89
imp 1006 1019
imp 1020 89
imp 1021 89
imp 258 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
= 1 51
imp 1030 1031
all 1032
all 1033
= 304 953
imp 1035 89
all 1036
imp 1037 89
+ 958 112
= 17 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1038 1044
imp 1045 89
imp 1046 89
imp 947 1047
imp 1048 89
imp 1049 89
imp 258 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
= 169 696
imp 1059 89
all 1060
imp 1061 89
* 5 843
s 1063
+ 1064 1
= 1065 285
imp 1066 89
all 1067
imp 1068 89
+ 290 1063
= 127 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1069 1075
imp 1076 89
imp 278 1077
imp 1062 1078
all 1079
all 1080
* 736 5
s 1082
= 304 1083
imp 1084 89
all 1085
imp 1086 89
* 1 1083
+ 1088 112
= 17 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 1087 1094
imp 1095 89
imp 1096 89
imp 1081 1097
imp 1098 89
imp 1099 89
imp 258 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
* 1 112
= 5 1109
imp 1110 89
imp 1108 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1058 1116
all 1117
all 1118
all 1119
= 735 1083
imp 1121 89
all 1122
imp 1123 89
+ 1088 127
= 17 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
imp 1132 89
imp 1081 1133
imp 1134 89
imp 1135 89
imp 258 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1108 104
imp 1144 1145
all 1146
all 1147
all 1148
all 1149
+ 843 259
= 169 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 299
all 1156
all 1157
* 337 112
s 1159
+ 1160 1
+ 259 127
s 1162
* 1163 5
s 1164
= 1161 1165
imp 1166 89
all 1167
imp 1168 89
* 1 1165
+ 1170 1159
= 17 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 1169 1176
imp 1177 89
imp 1178 89
imp 1158 1179
imp 1180 89
imp 1181 89
imp 258 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 332 1190
all 1191
all 1192
imp 939 1193
all 1194
all 1195
all 1196
= 169 843
imp 1198 89
all 1199
imp 1200 89
imp 1201 299
all 1202
all 1203
* 940 5
s 1205
= 735 1206
imp 1207 89
all 1208
imp 1209 89
* 1 1206
+ 1211 127
= 17 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1210 1217
imp 1218 89
imp 1219 89
imp 1204 1220
imp 1221 89
imp 1222 89
imp 258 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1062 299
all 1232
all 1233
imp 1234 1097
imp 1235 89
imp 1236 89
imp 258 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1245 387
imp 1231 1246
imp 132 1247
all 1248
all 1249
all 1250
all 1251
all 1252
imp 939 376
all 1254
all 1255
imp 376 1256
all 1257
= 372 337
imp 1259 89
all 1260
imp 1261 89
imp 1245 108
imp 1231 1263
imp 132 1264
imp 1262 1265
all 1266
all 1267
all 1268
all 1269
all 1270
= 224 337
imp 1272 89
all 1273
imp 1274 89
+ 337 1
= 1276 51
imp 1277 89
all 1278
imp 1279 89
= 17 0
imp 1280 1281
= 128 51
imp 1283 89
all 1284
imp 1285 89
imp 1286 1281
= 224 127
imp 1288 89
all 1289
imp 1290 89
= 6 127
v n11
* 5 1293
s 1294
+ 1295 1
= 1296 285
imp 1297 89
all 1298
imp 1299 89
+ 290 1294
= 127 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1300 1306
imp 1307 89
imp 278 1308
imp 263 1309
all 1310
all 1311
imp 1312 321
imp 1313 89
imp 1314 89
imp 258 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
= 7 259
imp 1324 89
all 1325
imp 1326 89
+ 259 1
= 1328 910
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 1327 1333
imp 1334 89
imp 1335 89
imp 1323 1336
imp 1337 89
imp 1338 89
imp 1292 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1291 1347
imp 1275 1348
imp 1349 89
imp 1287 1350
imp 1351 89
imp 1352 89
imp 1282 1353
imp 1354 89
imp 332 807
imp 117 1356
imp 1355 1357
imp 1275 1358
all 1359
all 1360
all 1361
all 1362
all 1363
imp 336 892
imp 332 1365
imp 1355 1366
imp 1275 1367
all 1368
all 1369
all 1370
all 1371
all 1372
imp 395 925
all 1374
all 1375
imp 1376 414
imp 1377 89
imp 1378 89
imp 258 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
= 5 0
imp 1286 1388
imp 236 1388
= 6 112
v n10
* 5 1392
s 1393
+ 1394 1
= 1395 285
imp 1396 89
all 1397
imp 1398 89
+ 290 1393
= 127 1400
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
imp 1399 1405
imp 1406 89
imp 278 1407
imp 263 1408
all 1409
all 1410
imp 1411 321
imp 1412 89
imp 1413 89
imp 258 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
= 7 337
imp 1423 89
all 1424
imp 1425 89
= 1276 988
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
imp 1426 1431
imp 1432 89
imp 1433 89
imp 1422 1434
imp 1435 89
imp 1436 89
imp 1391 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 228 1445
imp 1291 1446
imp 1447 89
imp 1390 1448
imp 1449 89
imp 1450 89
imp 1389 1451
imp 1452 89
imp 395 1078
all 1454
all 1455
imp 1456 1019
imp 1457 89
imp 1458 89
imp 258 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 601 435
imp 1467 1468
imp 1453 1469
imp 1291 1470
= 224 259
imp 1472 89
all 1473
imp 1474 89
= 1328 51
imp 1476 89
all 1477
imp 1478 89
imp 1479 1281
v n12
* 5 1481
s 1482
+ 1483 1
= 1484 285
imp 1485 89
all 1486
imp 1487 89
+ 290 1482
= 127 1489
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 1488 1494
imp 1495 89
imp 278 1496
imp 263 1497
all 1498
all 1499
imp 1500 321
imp 1501 89
imp 1502 89
imp 258 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
= 7 696
imp 1512 89
all 1513
imp 1514 89
+ 696 1
= 1516 1063
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
imp 1515 1521
imp 1522 89
imp 1523 89
imp 1511 1524
imp 1525 89
imp 1526 89
imp 1292 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1275 1535
imp 1475 1536
imp 1537 89
imp 1282 1538
imp 1539 89
imp 1540 89
imp 1480 1541
imp 1542 89
imp 1426 892
imp 1422 1544
imp 1543 1545
imp 1475 1546
all 1547
all 1548
= 224 696
imp 1550 89
all 1551
imp 1552 89
= 1516 51
imp 1554 89
all 1555
imp 1556 89
imp 1557 1281
v n13
* 5 1559
s 1560
+ 1561 1
= 1562 285
imp 1563 89
all 1564
imp 1565 89
+ 290 1560
= 127 1567
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 1566 1572
imp 1573 89
imp 278 1574
imp 263 1575
all 1576
all 1577
imp 1578 321
imp 1579 89
imp 1580 89
imp 258 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
= 1328 280
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
imp 1327 1594
imp 1595 89
imp 1596 89
imp 1589 1597
imp 1598 89
imp 1599 89
imp 1292 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1291 1608
imp 1553 1609
imp 1610 89
imp 1287 1611
imp 1612 89
imp 1613 89
imp 1558 1614
imp 1615 89
imp 1323 1365
imp 1616 1617
imp 1553 1618
all 1619
all 1620
all 1621
hyp
spec 1372 17 1623
spec 1622 5 1624
spec 1549 1 1625
spec 1369 0 1626
spec 1471 51 1627
mp 228 1628 1623
mp 365 1629 1623
spec 425 17 1623
mp 1387 1630 1631
mp 232 1632 1623
intro 1633
intro 1634
intro 1635
gen 1636
gen 1637
gen 1638
intro 1639
imp 117 89
imp 807 89
imp 1642 336
spec 221 17 1623
spec 1643 5 1644
spec 181 1 1623
= 1276 5
imp 1647 89
all 1648
imp 1649 89
imp 1650 186
imp 689 1651
= 304 17
imp 1653 89
all 1654
imp 1655 89
= 304 5
imp 1657 89
all 1658
imp 1659 89
imp 108 1660
imp 1656 1661
all 1662
spec 125 193 1623
spec 1663 112 1664
spec 1652 1 1665
mp 336 1666 1623
= 112 0
imp 1479 1668
imp 1280 1668
= 6 337
imp 1671 1527
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1275 1679
imp 1475 1680
imp 1681 89
imp 1670 1682
imp 1683 89
imp 1684 89
imp 1669 1685
imp 1686 89
imp 1062 1408
all 1688
all 1689
imp 1690 1097
imp 1691 89
imp 1692 89
imp 258 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1701 1650
imp 132 1702
imp 1687 1703
imp 1475 1704
= 127 0
imp 1557 1706
imp 1479 1706
= 6 259
= 7 843
imp 1710 89
all 1711
imp 1712 89
+ 843 1
= 1714 280
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 1713 1719
imp 1720 89
imp 1721 89
imp 1589 1722
imp 1723 89
imp 1724 89
imp 1709 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1475 1733
imp 1553 1734
imp 1735 89
imp 1708 1736
imp 1737 89
imp 1738 89
imp 1707 1739
imp 1740 89
= 1276 17
imp 1742 89
all 1743
imp 1744 89
= 1328 5
imp 1746 89
all 1747
imp 1748 89
imp 1323 1749
imp 1745 1750
imp 1741 1751
imp 1553 1752
all 1753
= 224 843
imp 1755 89
all 1756
imp 1757 89
= 1714 51
imp 1759 89
all 1760
imp 1761 89
imp 1762 1281
v n14
* 5 1764
s 1765
+ 1766 1
= 1767 285
imp 1768 89
all 1769
imp 1770 89
+ 290 1765
= 127 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 1771 1777
imp 1778 89
imp 278 1779
imp 263 1780
all 1781
all 1782
imp 1783 321
imp 1784 89
imp 1785 89
imp 258 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
= 7 279
imp 1795 89
all 1796
imp 1797 89
+ 279 1
= 1799 1393
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
imp 1798 1804
imp 1805 89
imp 1806 89
imp 1794 1807
imp 1808 89
imp 1809 89
imp 1292 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 1553 1818
imp 1758 1819
imp 1820 89
imp 1558 1821
imp 1822 89
imp 1823 89
imp 1763 1824
imp 1825 89
= 1516 5
imp 1827 89
all 1828
imp 1829 89
imp 1511 1830
imp 117 1831
imp 1826 1832
imp 1758 1833
all 1834
all 1835
= 224 279
imp 1837 89
all 1838
imp 1839 89
= 1799 51
imp 1841 89
all 1842
imp 1843 89
imp 1844 1281
v n15
* 5 1846
s 1847
+ 1848 1
= 1849 285
imp 1850 89
all 1851
imp 1852 89
+ 290 1847
= 127 1854
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
imp 1853 1859
imp 1860 89
imp 278 1861
imp 263 1862
all 1863
all 1864
imp 1865 321
imp 1866 89
imp 1867 89
imp 258 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
= 1328 1294
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
imp 1327 1881
imp 1882 89
imp 1883 89
imp 1876 1884
imp 1885 89
imp 1886 89
imp 1292 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1291 1895
imp 1840 1896
imp 1897 89
imp 1287 1898
imp 1899 89
imp 1900 89
imp 1845 1901
imp 1902 89
imp 1589 807
imp 117 1904
imp 1903 1905
imp 1840 1906
all 1907
all 1908
all 1909
spec 1363 127 1623
spec 1910 112 1911
spec 1836 17 1912
spec 1754 5 1913
spec 1705 1 1914
mp 1275 1915 1623
mp 1355 1916 1623
mp 117 1917 1623
mp 332 1918 1623
mp 807 1667 1919
mp 180 1646 1920
intro 1921
mp 1641 1645 1922
intro 1923
intro 1924
intro 1925
intro 1926
gen 1927
gen 1928
gen 1929
gen 1930
gen 1931
mp 1373 1640 1932
intro 1933
imp 1286 89
imp 1479 191
imp 1280 191
imp 243 1527
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1275 1945
imp 1475 1946
imp 1947 89
imp 1937 1948
imp 1949 89
imp 1950 89
imp 1936 1951
imp 1952 89
imp 1953 1945
imp 1275 1954
imp 1475 1955
imp 1557 191
= 128 280
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
imp 336 1962
imp 1963 89
imp 1964 89
imp 1589 1965
imp 1966 89
imp 1967 89
imp 243 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 232 1976
imp 1553 1977
imp 1978 89
imp 242 1979
imp 1980 89
imp 1981 89
imp 1957 1982
imp 1983 89
imp 1984 1976
imp 232 1985
imp 1553 1986
all 1987
spec 370 127 1623
spec 1988 112 1989
spec 1956 17 1990
mp 1275 1991 1623
imp 1650 89
imp 1993 1426
spec 221 112 1623
spec 1994 51 1995
mp 1935 1996 1623
mp 1291 1992 1997
mp 1355 1998 1623
= 1328 112
imp 2000 89
all 2001
imp 2002 89
+ 910 1
= 2004 112
imp 2005 89
all 2006
imp 2007 89
* 17 843
= 1516 2009
imp 2010 89
all 2011
imp 2012 89
+ 2009 1
= 2014 5
imp 2015 89
all 2016
imp 2017 89
imp 2018 1830
imp 2013 2019
= 1714 17
imp 2021 89
all 2022
imp 2023 89
= 1714 5
imp 2025 89
all 2026
imp 2027 89
imp 108 2028
imp 2024 2029
all 2030
* 1 259
spec 125 337 1623
spec 2031 2032 2033
spec 2020 17 2034
mp 1332 2035 1623
imp 1201 1309
all 2037
all 2038
+ 736 1
= 2040 1206
imp 2041 89
all 2042
imp 2043 89
+ 1211 337
= 17 2045
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 2044 2050
imp 2051 89
imp 2052 89
imp 2039 2053
imp 2054 89
imp 2055 89
imp 258 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 944 1309
all 2065
all 2066
* 112 279
s 2068
+ 2069 1
= 2070 953
imp 2071 89
all 2072
imp 2073 89
+ 958 2068
= 17 2075
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
imp 2074 2080
imp 2081 89
imp 2082 89
imp 2067 2083
imp 2084 89
imp 2085 89
imp 258 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
= 169 127
imp 2095 89
all 2096
imp 2097 89
= 372 696
imp 2099 89
all 2100
imp 2101 89
= 372 843
imp 2103 89
all 2104
imp 2105 89
= 304 337
imp 2107 89
all 2108
imp 2109 89
s 696
= 169 2111
imp 2112 89
all 2113
imp 2114 89
imp 2115 1497
all 2116
all 2117
* 127 1392
s 2119
+ 2120 1
s 736
* 2122 5
s 2123
= 2121 2124
imp 2125 89
all 2126
imp 2127 89
* 1 2124
+ 2129 2119
= 17 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2128 2135
imp 2136 89
imp 2137 89
imp 2118 2138
imp 2139 89
imp 2140 89
imp 258 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
= 169 279
imp 2150 89
all 2151
imp 2152 89
imp 2153 1497
all 2154
all 2155
* 2111 5
s 2157
= 304 2158
imp 2159 89
all 2160
imp 2161 89
* 1 2158
+ 2163 112
= 17 2164
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
imp 2162 2169
imp 2170 89
imp 2171 89
imp 2156 2172
imp 2173 89
imp 2174 89
imp 258 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 2018
imp 2149 2184
imp 2110 2185
imp 2106 2186
= 372 279
imp 2188 89
all 2189
imp 2190 89
= 735 259
imp 2192 89
all 2193
imp 2194 89
s 843
= 169 2196
imp 2197 89
all 2198
imp 2199 89
imp 2200 1575
all 2201
all 2202
s 940
* 2204 5
s 2205
= 735 2206
imp 2207 89
all 2208
imp 2209 89
* 1 2206
+ 2211 127
= 17 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 2210 2217
imp 2218 89
imp 2219 89
imp 2203 2220
imp 2221 89
imp 2222 89
imp 258 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
= 169 1392
imp 2232 89
all 2233
imp 2234 89
imp 2235 1575
all 2236
all 2237
* 2196 5
s 2239
= 304 2240
imp 2241 89
all 2242
imp 2243 89
* 1 2240
+ 2245 112
= 17 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
imp 2244 2251
imp 2252 89
imp 2253 89
imp 2238 2254
imp 2255 89
imp 2256 89
imp 258 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 108
imp 2231 2266
imp 2195 2267
imp 2191 2268
all 2269
= 372 1392
imp 2271 89
all 2272
imp 2273 89
= 2040 112
imp 2275 89
all 2276
imp 2277 89
s 279
= 169 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 1780
all 2284
all 2285
s 2111
* 2287 5
s 2288
= 735 2289
imp 2290 89
all 2291
imp 2292 89
* 1 2289
+ 2294 127
= 17 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2293 2300
imp 2301 89
imp 2302 89
imp 2286 2303
imp 2304 89
imp 2305 89
imp 258 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 1062 1780
all 2315
all 2316
imp 2317 1097
imp 2318 89
imp 2319 89
imp 258 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 108
imp 2314 2329
imp 2278 2330
imp 2274 2331
all 2332
all 2333
= 372 1293
imp 2335 89
all 2336
imp 2337 89
imp 1201 1862
all 2339
all 2340
imp 2341 1220
imp 2342 89
imp 2343 89
imp 258 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 1062 1862
all 2353
all 2354
imp 2355 1097
imp 2356 89
imp 2357 89
imp 258 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 108
imp 2352 2367
imp 132 2368
imp 2338 2369
all 2370
all 2371
all 2372
spec 1270 259 1623
spec 2373 6 2374
spec 2334 112 2375
spec 2270 2032 2376
spec 2187 17 2377
= 372 223
imp 2379 89
all 2380
imp 2381 89
= 224 5
imp 2383 89
all 2384
imp 2385 89
imp 2386 376
imp 2382 2387
imp 108 376
imp 435 2389
all 2390
spec 125 51 1623
spec 2391 223 2392
spec 2388 259 2393
spec 102 51 1623
mp 2382 2394 2395
mp 1553 2396 1623
mp 2102 2378 2397
= 8 337
imp 2399 89
all 2400
imp 2401 89
= 1 168
refl 6
law 2404
subst 2403 6 127 1623 2405
subst 2402 127 6 2406 1623
mp 2098 2398 2407
imp 1062 1497
all 2409
all 2410
imp 2411 1097
imp 2412 89
imp 2413 89
imp 258 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
* 112 1392
s 2423
+ 2424 1
= 2425 2124
imp 2426 89
all 2427
imp 2428 89
+ 2129 2423
= 17 2430
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 2429 2435
imp 2436 89
imp 2437 89
imp 2118 2438
imp 2439 89
imp 2440 89
imp 258 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2422 2449
imp 944 1575
all 2451
all 2452
* 112 1293
s 2454
+ 2455 1
= 2456 953
imp 2457 89
all 2458
imp 2459 89
+ 958 2454
= 17 2461
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
imp 2460 2466
imp 2467 89
imp 2468 89
imp 2453 2469
imp 2470 89
imp 2471 89
imp 258 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 1589 2480
all 2481
spec 981 259 1623
spec 2482 5 2483
spec 2450 1 2484
mp 1323 2485 1623
mp 2094 2408 2486
mp 2064 2487 1623
mp 2008 2036 2488
intro 2489
mp 1332 1623 1623
intro 2491
intro 2492
mp 1334 1623 2493
intro 2494
dne 2495
mp 1332 2490 2496
intro 2497
mp 1327 1623 1623
intro 2499
intro 2500
mp 1334 1623 2501
intro 2502
dne 2503
mp 1327 2498 2504
intro 2505
mp 1335 1623 1623
intro 2507
intro 2508
mp 1337 1623 2509
intro 2510
dne 2511
mp 1335 2506 2512
intro 2513
mp 1323 1623 1623
intro 2515
intro 2516
mp 1337 1623 2517
intro 2518
dne 2519
mp 1323 2514 2520
intro 2521
mp 1338 1623 1623
intro 2523
intro 2524
mp 1340 1623 2525
intro 2526
dne 2527
mp 1338 2522 2528
intro 2529
mp 1292 1623 1623
intro 2531
intro 2532
mp 1340 1623 2533
intro 2534
dne 2535
mp 1292 2530 2536
intro 2537
mp 1341 2538 1623
mp 2003 1623 2539
intro 2540
gen 2541
mp 1343 1623 2542
intro 2543
dne 2544
mp 1745 1623 2545
intro 2546
gen 2547
mp 1346 1999 2548
intro 2549
dne 2550
mp 807 1623 2551
intro 2552
imp 376 1650
imp 1280 2554
= 1328 17
imp 2556 89
all 2557
imp 2558 89
imp 108 1749
imp 2559 2560
all 2561
spec 125 112 1623
spec 2562 51 2563
spec 2555 1 2564
mp 1286 2565 1623
imp 1701 376
imp 1323 376
all 2568
spec 1257 127 1623
spec 2388 127 2393
mp 2382 2571 2395
mp 1275 2572 1623
mp 1262 2570 2573
spec 2569 5 2574
spec 2567 1 2575
mp 332 2576 1623
mp 376 2566 2577
mp 807 1623 2578
intro 2579
mp 1935 2553 2580
intro 2581
dne 2582
intro 2583
intro 2584
intro 2585
intro 2586
gen 2587
gen 2588
gen 2589
gen 2590
gen 2591
mp 1364 1934 2592
intro 2593
= 444 5
imp 2595 89
all 2596
imp 2597 89
imp 192 121
imp 2598 2599
spec 390 5 1623
spec 2600 1 2601
= 1276 127
imp 2603 89
all 2604
imp 2605 89
imp 2153 1408
all 2607
all 2608
= 2040 2158
imp 2610 89
all 2611
imp 2612 89
+ 2163 337
= 17 2614
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
imp 2613 2619
imp 2620 89
imp 2621 89
imp 2609 2622
imp 2623 89
imp 2624 89
imp 258 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 1201 1408
all 2634
all 2635
= 304 1206
imp 2637 89
all 2638
imp 2639 89
+ 1211 112
= 17 2641
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 2640 2646
imp 2647 89
imp 2648 89
imp 2636 2649
imp 2650 89
imp 2651 89
imp 258 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 2598
imp 2633 2661
imp 2606 2662
= 1328 337
imp 2664 89
all 2665
imp 2666 89
imp 2235 1309
all 2668
all 2669
= 735 2240
imp 2671 89
all 2672
imp 2673 89
+ 2245 127
= 17 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 2674 2680
imp 2681 89
imp 2682 89
imp 2670 2683
imp 2684 89
imp 2685 89
imp 258 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2153 1309
all 2695
all 2696
imp 2697 2172
imp 2698 89
imp 2699 89
imp 258 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 387
imp 2694 2709
imp 2667 2710
all 2711
= 1516 112
imp 2713 89
all 2714
imp 2715 89
= 169 1293
imp 2717 89
all 2718
imp 2719 89
imp 2720 1497
all 2721
all 2722
* 2279 5
s 2724
= 735 2725
imp 2726 89
all 2727
imp 2728 89
* 1 2725
+ 2730 127
= 17 2731
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 2729 2736
imp 2737 89
imp 2738 89
imp 2723 2739
imp 2740 89
imp 2741 89
imp 258 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2422 387
imp 2750 2751
imp 2716 2752
all 2753
all 2754
imp 1201 1575
all 2756
all 2757
imp 2758 1220
imp 2759 89
imp 2760 89
imp 258 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 1062 1575
all 2770
all 2771
imp 2772 1097
imp 2773 89
imp 2774 89
imp 258 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 387
imp 2769 2784
imp 132 2785
all 2786
all 2787
all 2788
spec 1252 127 1623
spec 2789 112 2790
spec 2755 17 2791
spec 2712 5 2792
spec 2663 1 2793
mp 132 2794 1623
mp 1231 2795 1623
mp 1245 2796 1623
mp 387 2602 2797
= 0 1
imp 2799 89
imp 376 2800
spec 189 0 1623
spec 2801 1 2802
imp 2660 376
mp 1262 2570 1623
spec 2569 17 2805
spec 2804 1 2806
mp 1245 2807 1623
mp 376 2803 2808
= 1 5
refl 1
law 2811
subst 2810 1 0 1623 2812
mp 2799 2809 2813
intro 2814
mp 192 2798 2815
intro 2816
intro 2817
intro 2818
intro 2819
gen 2820
gen 2821
gen 2822
gen 2823
gen 2824
mp 1271 2594 2825
intro 2826
imp 1058 376
all 2828
imp 1255 2829
all 2830
imp 1030 376
all 2832
ind 1255
imp 1376 1019
imp 2835 89
imp 2836 89
imp 258 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2845 1031
spec 1033 5 1623
spec 2846 1 2847
mp 1030 2848 1623
subst 2810 1 51 2849 2812
spec 92 51 1623
subst 376 51 1 2850 2851
intro 2852
gen 2853
mp 2833 2834 2854
imp 2115 1078
all 2856
all 2857
= 304 2124
imp 2859 89
all 2860
imp 2861 89
+ 2129 112
= 17 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 2862 2868
imp 2869 89
imp 2870 89
imp 2858 2871
imp 2872 89
imp 2873 89
imp 258 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 1204 2649
imp 2883 89
imp 2884 89
imp 258 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
* 1 127
= 5 2894
imp 2895 89
imp 2893 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2882 2901
imp 944 299
all 2903
all 2904
imp 2905 1047
imp 2906 89
imp 2907 89
imp 258 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
* 1 337
= 5 2917
imp 2918 89
imp 1701 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2916 2924
all 2925
spec 1119 17 1623
spec 2926 5 2927
spec 2902 1 2928
mp 1058 2929 1623
= 1 17
mp 1110 1623 1623
intro 2932
intro 2933
mp 1112 1623 2934
intro 2935
dne 2936
refl 5
law 2938
subst 2931 5 1109 2937 2939
spec 442 1 1623
spec 441 112 2941
imp 2893 376
spec 2943 1 1623
mp 1108 1623 1623
intro 2945
intro 2946
mp 1112 1623 2947
intro 2948
dne 2949
mp 1108 2944 2950
mp 376 2942 2951
mp 542 2952 1623
subst 376 1109 5 2940 2953
mp 435 1623 2954
intro 2955
gen 2956
mp 1115 2930 2957
intro 2958
dne 2959
intro 2960
gen 2961
intro 2962
gen 2963
mp 2831 2855 2964
intro 2965
gen 2966
mp 1258 2827 2967
intro 2968
imp 1323 89
all 2970
imp 1511 89
all 2972
imp 2973 89
spec 986 337 1623
spec 2974 1 2975
* 127 1
= 2977 112
imp 2978 89
all 2979
imp 2980 89
* 337 1
= 2982 5
imp 2983 89
all 2984
imp 2985 89
imp 2697 2622
imp 2987 89
imp 2988 89
imp 258 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
* 259 112
s 2998
+ 2999 1
= 3000 2158
imp 3001 89
all 3002
imp 3003 89
+ 2163 2998
= 17 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3004 3010
imp 3011 89
imp 3012 89
imp 2697 3013
imp 3014 89
imp 3015 89
imp 258 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 2235 1497
all 3025
all 3026
* 696 127
s 3028
+ 3029 1
= 3030 2240
imp 3031 89
all 3032
imp 3033 89
+ 2245 3028
= 17 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 3034 3040
imp 3041 89
imp 3042 89
imp 3027 3043
imp 3044 89
imp 3045 89
imp 258 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3027 2254
imp 3055 89
imp 3056 89
imp 258 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
* 127 5
= 3066 1
imp 3065 3067
imp 3054 3068
imp 2720 1575
all 3070
all 3071
imp 3072 2739
imp 3073 89
imp 3074 89
imp 258 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
= 304 2725
imp 3084 89
all 3085
imp 3086 89
+ 2730 112
= 17 3088
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
imp 3087 3093
imp 3094 89
imp 3095 89
imp 3072 3096
imp 3097 89
imp 3098 89
imp 258 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3107 104
imp 3083 3108
all 3109
imp 2317 1133
imp 3111 89
imp 3112 89
imp 258 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 2328 104
imp 3121 3122
all 3123
all 3124
spec 1149 259 1623
spec 3125 127 3126
spec 3110 444 3127
spec 3069 17 3128
imp 689 1497
all 3130
all 3131
* 303 5
s 3133
= 3030 3134
imp 3135 89
all 3136
imp 3137 89
* 1 3134
+ 3139 3028
= 17 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 3138 3145
imp 3146 89
imp 3147 89
imp 3132 3148
imp 3149 89
imp 3150 89
imp 258 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
+ 1293 696
= 169 3160
imp 3161 89
all 3162
imp 3163 89
imp 3164 1497
all 3165
all 3166
* 696 112
s 3168
+ 3169 1
+ 279 337
s 3171
* 3172 5
s 3173
= 3170 3174
imp 3175 89
all 3176
imp 3177 89
* 1 3174
+ 3179 3168
= 17 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 3178 3185
imp 3186 89
imp 3187 89
imp 3167 3188
imp 3189 89
imp 3190 89
imp 258 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 2422 3199
+ 1481 259
= 169 3201
imp 3202 89
all 3203
imp 3204 89
imp 3205 1575
all 3206
all 3207
* 843 112
s 3209
+ 3210 1
+ 1392 127
s 3212
* 3213 5
s 3214
= 3211 3215
imp 3216 89
all 3217
imp 3218 89
* 1 3215
+ 3220 3209
= 17 3221
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
imp 3219 3226
imp 3227 89
imp 3228 89
imp 3208 3229
imp 3230 89
imp 3231 89
imp 258 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 1589 3240
all 3241
+ 940 1
= 3243 2240
imp 3244 89
all 3245
imp 3246 89
+ 2245 259
= 17 3248
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 3247 3253
imp 3254 89
imp 3255 89
imp 2670 3256
imp 3257 89
imp 3258 89
imp 258 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 2723 3096
imp 3268 89
imp 3269 89
imp 258 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
+ 1559 259
= 169 3279
imp 3280 89
all 3281
imp 3282 89
imp 3283 1780
all 3284
all 3285
+ 1293 127
s 3287
* 3288 5
s 3289
= 1161 3290
imp 3291 89
all 3292
imp 3293 89
* 1 3290
+ 3295 1159
= 17 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 3294 3301
imp 3302 89
imp 3303 89
imp 3286 3304
imp 3305 89
imp 3306 89
imp 258 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 1794 3315
all 3316
all 3317
imp 3278 3318
imp 1155 1862
all 3320
all 3321
imp 3322 1179
imp 3323 89
imp 3324 89
imp 258 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 1876 3333
all 3334
all 3335
imp 1589 3336
all 3337
spec 1196 259 1623
spec 3338 337 3339
spec 3319 112 3340
mp 3267 3341 1623
spec 3242 5 3342
spec 3200 1 3343
mp 1323 3344 1623
subst 3159 653 127 1623 3345
mp 3024 3129 3346
mp 2997 3347 1623
= 444 444
= 2977 3066
imp 3350 89
spec 3351 1 1623
refl 444
law 3353
mp 3349 3352 3354
intro 3355
subst 2986 444 17 3348 3356
mp 2981 1623 3357
intro 3358
gen 3359
mp 2971 2976 3360
intro 3361
dne 3362
mp 448 1623 3363
intro 3364
gen 3365
mp 131 1623 3366
intro 3367
dne 3368
intro 3369
intro 3370
intro 3371
gen 3372
gen 3373
gen 3374
gen 3375
gen 3376
mp 1253 2969 3377
intro 3378
+ 843 940
= 169 3380
imp 3381 89
all 3382
imp 3383 89
imp 3384 299
all 3385
all 3386
+ 259 305
s 3388
* 3389 5
s 3390
= 1161 3391
imp 3392 89
all 3393
imp 3394 89
* 1 3391
+ 3396 1159
= 17 3397
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
imp 3395 3402
imp 3403 89
imp 3404 89
imp 3387 3405
imp 3406 89
imp 3407 89
imp 258 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 2916 3416
all 3417
imp 1192 3418
all 3419
+ 696 0
= 169 3421
imp 3422 89
all 3423
imp 3424 89
imp 3425 1078
all 3426
all 3427
* 127 112
s 3429
+ 3430 1
+ 337 0
s 3432
* 3433 5
s 3434
= 3431 3435
imp 3436 89
all 3437
imp 3438 89
* 1 3435
+ 3440 3429
= 17 3441
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
imp 3439 3446
imp 3447 89
imp 3448 89
imp 3428 3449
imp 3450 89
imp 3451 89
imp 258 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 1467 3460
all 3461
ind 1192
+ 843 0
= 169 3464
imp 3465 89
all 3466
imp 3467 89
imp 3468 299
all 3469
all 3470
+ 259 0
s 3472
* 3473 5
s 3474
= 304 3475
imp 3476 89
all 3477
imp 3478 89
* 1 3475
+ 3480 112
= 17 3481
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
imp 3479 3486
imp 3487 89
imp 3488 89
imp 3471 3489
imp 3490 89
imp 3491 89
imp 258 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
= 1 69
= 70 17
imp 395 299
all 3503
all 3504
imp 3505 1019
imp 3506 89
imp 3507 89
imp 258 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 1031
spec 1033 112 1623
spec 3517 1 3518
mp 1467 3519 1623
subst 2810 1 51 3520 2812
spec 53 5 1623
subst 3502 51 1 3521 3522
refl 59
law 3524
subst 3501 59 5 3523 3525
imp 689 299
all 3527
all 3528
= 2040 3134
imp 3530 89
all 3531
imp 3532 89
+ 3139 337
= 17 3534
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 3533 3539
imp 3540 89
imp 3541 89
imp 3529 3542
imp 3543 89
imp 3544 89
imp 258 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
+ 17 0
+ 112 0
= 1 3555
add0 17
law 3557
refl 3554
law 3559
subst 3556 3554 17 3558 3560
subst 3553 17 3554 3561 1623
subst 3500 5 59 3526 3562
intro 3563
gen 3564
mp 3462 3463 3565
imp 2115 1408
all 3567
all 3568
imp 3569 2871
imp 3570 89
imp 3571 89
imp 258 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 2039 2649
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
= 5 2032
imp 3592 89
imp 3591 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3580 3598
imp 2067 1047
imp 3600 89
imp 3601 89
imp 258 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
* 1 696
= 5 3611
imp 3612 89
imp 2422 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3610 3618
all 3619
spec 1119 127 1623
spec 3620 5 3621
spec 3599 1 3622
mp 2916 3623 1623
+ 279 2111
= 169 3625
imp 3626 89
all 3627
imp 3628 89
imp 3629 1408
all 3630
all 3631
* 259 127
s 3633
+ 3634 1
+ 696 736
s 3636
* 3637 5
s 3638
= 3635 3639
imp 3640 89
all 3641
imp 3642 89
* 1 3639
+ 3644 3633
= 17 3645
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
imp 3643 3650
imp 3651 89
imp 3652 89
imp 3632 3653
imp 3654 89
imp 3655 89
imp 258 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
+ 1392 2196
= 169 3665
imp 3666 89
all 3667
imp 3668 89
imp 3669 1309
all 3670
all 3671
s 3380
* 3673 5
s 3674
= 304 3675
imp 3676 89
all 3677
imp 3678 89
* 1 3675
+ 3680 112
= 17 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3679 3686
imp 3687 89
imp 3688 89
imp 3672 3689
imp 3690 89
imp 3691 89
imp 258 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
* 444 337
* 3066 259
= 3702 1
* 112 2917
* 127 988
= 3705 2977
subst 2931 5 2917 1623 2939
refl 3704
law 3708
subst 3706 2917 5 3707 3709
* 1 948
= 1 3705
= 3705 1
* 1109 337
* 5 127
* 3715 1
* 5 2977
= 3716 3717
spec 86 1 1623
spec 85 112 3719
spec 3718 337 3720
= 3702 2032
= 2977 2894
spec 66 112 1623
spec 3723 1 3724
refl 3701
law 3726
subst 3722 444 1109 3725 3727
= 1 3702
* 3066 1
* 127 59
= 3730 3731
* 337 5
* 3733 1
* 337 59
= 3734 3735
all 3736
spec 86 112 1623
spec 3737 1 3738
spec 3732 337 3739
subst 3729 3701 3704 3740 3727
subst 3713 3701 3714 3728 3741
subst 3713 3714 3711 3721 3742
subst 3712 3704 3711 3743 3709
subst 3703 3714 3711 3721 3728
subst 3703 3711 3704 3744 3745
subst 3703 3704 148 3710 3746
imp 689 1309
all 3748
all 3749
* 3028 279
s 3751
+ 3752 1
= 3753 3134
imp 3754 89
all 3755
imp 3756 89
+ 3139 3751
= 17 3758
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
imp 3757 3763
imp 3764 89
imp 3765 89
imp 3750 3766
imp 3767 89
imp 3768 89
imp 258 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
s 133
+ 127 168
+ 337 112
s 3780
= 3781 1
+ 17 127
+ 51 3783
+ 337 303
= 1 3785
= 3785 1
+ 51 17
+ 127 3788
+ 51 112
+ 337 3790
= 3791 1
+ 51 133
+ 51 3780
= 3794 372
+ 1 337
= 1276 3796
spec 15 127 1623
spec 3797 17 3798
refl 3793
law 3800
subst 3795 133 3783 3799 3801
+ 337 372
+ 51 1276
= 3803 3804
+ 259 8
+ 5 1328
= 3806 3807
all 3808
spec 34 127 1623
spec 3809 51 3810
spec 3805 17 3811
subst 3792 3793 3784 3802 3812
= 3785 1276
= 303 1
+ 17 51
+ 1 112
= 113 3817
spec 15 17 1623
spec 3818 51 3819
+ 112 51
= 1 3821
= 3821 1
s 3554
s 3555
= 3825 193
refl 3824
law 3827
subst 3826 3554 17 3558 3828
addS 17 0
law 3830
subst 3823 3824 168 3829 3831
refl 3816
law 3833
subst 3822 3816 168 3832 3834
subst 3815 3816 3788 3820 3835
refl 3779
law 3837
subst 3814 168 3788 3836 3838
subst 3787 3789 3784 3813 3839
subst 3786 3779 3784 3840 3838
+ 3783 51
+ 112 337
+ 3843 51
= 3844 1
+ 51 127
+ 17 3846
+ 112 372
+ 51 113
= 3848 3849
+ 127 8
+ 5 128
= 3851 3852
all 3853
spec 34 17 1623
spec 3854 51 3855
spec 3850 127 3856
+ 127 51
+ 17 3858
+ 337 51
+ 112 3860
= 3861 113
spec 3797 51 3798
refl 3859
law 3864
subst 3862 3858 3846 3863 3865
+ 3843 1
+ 112 1276
= 3867 3868
+ 127 5
+ 3870 1
= 3871 3851
all 3872
spec 23 17 1623
spec 3873 127 3874
spec 3869 51 3875
subst 3845 3859 3847 3866 3876
subst 3845 3847 3784 3857 3877
s 3783
= 1 3844
+ 3783 0
s 3881
+ 3843 0
s 3883
= 3884 193
add0 3783
law 3886
refl 3882
law 3888
subst 3885 3881 3783 3887 3889
addS 3783 0
law 3891
subst 3845 3882 3879 3890 3892
refl 3842
law 3894
subst 3880 3842 3879 3893 3895
= 3781 193
refl 3778
law 3898
subst 3897 133 3783 3799 3899
subst 3782 3879 3842 3896 3900
subst 3782 3842 3784 3878 3901
subst 3782 3784 3779 3841 3902
+ 279 696
= 169 3904
imp 3905 89
all 3906
imp 3907 89
imp 3908 1408
all 3909
all 3910
+ 696 337
s 3912
* 3913 5
s 3914
= 3000 3915
imp 3916 89
all 3917
imp 3918 89
* 1 3915
+ 3920 2998
= 17 3921
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
imp 3919 3926
imp 3927 89
imp 3928 89
imp 3911 3929
imp 3930 89
imp 3931 89
imp 258 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
+ 1392 843
= 169 3941
imp 3942 89
all 3943
imp 3944 89
imp 3945 1309
all 3946
all 3947
s 1151
* 3949 5
s 3950
= 304 3951
imp 3952 89
all 3953
imp 3954 89
* 1 3951
+ 3956 112
= 17 3957
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
imp 3955 3962
imp 3963 89
imp 3964 89
imp 3948 3965
imp 3966 89
imp 3967 89
imp 258 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
s 3941
= 169 3977
imp 3978 89
all 3979
imp 3980 89
imp 3981 1309
all 3982
all 3983
s 3949
* 3985 5
s 3986
= 2070 3987
imp 3988 89
all 3989
imp 3990 89
* 1 3987
+ 3992 2068
= 17 3993
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
imp 3991 3998
imp 3999 89
imp 4000 89
imp 3984 4001
imp 4002 89
imp 4003 89
imp 258 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 3976 4012
imp 944 1497
all 4014
all 4015
= 2425 953
imp 4017 89
all 4018
imp 4019 89
+ 958 2423
= 17 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4020 4026
imp 4027 89
imp 4028 89
imp 4016 4029
imp 4030 89
imp 4031 89
imp 258 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 1511 4040
all 4041
spec 981 337 1623
spec 4042 133 4043
spec 4013 444 4044
= 3170 3951
imp 4046 89
all 4047
imp 4048 89
+ 3956 3168
= 17 4050
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
imp 4049 4055
imp 4056 89
imp 4057 89
imp 3948 4058
imp 4059 89
imp 4060 89
imp 258 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 3591 4069
spec 4070 1 1623
mp 1701 4071 1623
mp 3940 4045 4072
subst 3777 3778 3779 3903 4073
subst 3700 3701 148 3747 4074
intro 4075
mp 2918 1623 1623
intro 4077
intro 4078
mp 2920 1623 4079
intro 4080
dne 4081
mp 2918 4076 4082
intro 4083
mp 1701 1623 1623
intro 4085
intro 4086
mp 2920 1623 4087
intro 4088
dne 4089
mp 1701 4084 4090
intro 4091
mp 2921 4092 1623
mp 3664 1623 4093
intro 4094
gen 4095
mp 2923 3624 4096
intro 4097
dne 4098
intro 4099
gen 4100
intro 4101
gen 4102
mp 3420 3566 4103
intro 4104
gen 4105
gen 4106
gen 4107
mp 1197 3379 4108
intro 4109
= 735 2124
imp 4111 89
all 4112
imp 4113 89
+ 2129 127
= 17 4115
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
imp 4114 4120
imp 4121 89
imp 4122 89
imp 2858 4123
imp 4124 89
imp 4125 89
imp 258 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 2882 104
imp 4134 4135
all 4136
all 4137
imp 1148 4138
all 4139
= 735 245
imp 4141 89
all 4142
imp 4143 89
+ 250 127
= 17 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
imp 4144 4150
imp 4151 89
imp 4152 89
imp 1376 4153
imp 4154 89
imp 4155 89
imp 258 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 2845 104
imp 4164 4165
all 4166
all 4167
ind 1148
= 17 1
imp 1467 1031
spec 1033 17 1623
spec 4171 1 4172
mp 2845 4173 1623
subst 2810 1 51 4174 2812
spec 4171 5 4172
mp 4164 4176 1623
subst 4170 51 1 4175 4177
intro 4178
intro 4179
gen 4180
gen 4181
mp 4168 4169 4182
= 17 2894
imp 4184 89
imp 2893 4185
imp 4186 89
imp 4187 89
all 4188
imp 2200 299
all 4190
all 4191
= 304 2206
imp 4193 89
all 4194
imp 4195 89
+ 2211 112
= 17 4197
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
imp 4196 4202
imp 4203 89
imp 4204 89
imp 4192 4205
imp 4206 89
imp 4207 89
imp 258 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 2609 2172
imp 4217 89
imp 4218 89
imp 258 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 2919
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4216 4232
imp 944 1408
all 4234
all 4235
imp 4236 1047
imp 4237 89
imp 4238 89
imp 258 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 1062 1309
all 4248
all 4249
imp 4250 1097
imp 4251 89
imp 4252 89
imp 258 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 3593
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4247 4266
all 4267
spec 1119 112 1623
spec 4268 17 4269
spec 4233 5 4270
mp 4134 4271 1623
= 17 2917
imp 4273 89
imp 4227 4274
imp 4275 89
imp 4276 89
all 4277
imp 4192 2220
imp 4279 89
imp 4280 89
imp 258 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 2283 1408
all 4290
all 4291
= 304 2289
imp 4293 89
all 4294
imp 4295 89
+ 2294 112
= 17 4297
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 4296 4302
imp 4303 89
imp 4304 89
imp 4292 4305
imp 4306 89
imp 4307 89
imp 258 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 2670 2254
imp 4317 89
imp 4318 89
imp 258 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 3593
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4316 4332
spec 3620 112 3621
spec 4333 5 4334
mp 4289 4335 1623
= 112 17
= 127 1
* 17 259
= 4339 1
= 1 112
mp 4273 1623 1623
intro 4342
intro 4343
mp 4275 1623 4344
intro 4345
dne 4346
refl 17
law 4348
subst 4341 17 2917 4347 4349
= 4339 2032
= 735 2158
imp 4352 89
all 4353
imp 4354 89
+ 2163 127
= 17 4356
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
imp 4355 4361
imp 4362 89
imp 4363 89
imp 2609 4364
imp 4365 89
imp 4366 89
imp 258 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
= 2040 2240
imp 4376 89
all 4377
imp 4378 89
+ 2245 337
= 17 4380
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
imp 4379 4385
imp 4386 89
imp 4387 89
imp 2670 4388
imp 4389 89
imp 4390 89
imp 258 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4327 4170
imp 4399 4400
imp 3278 104
imp 2750 4402
all 4403
spec 4404 5 1623
spec 4401 1 4405
= 112 338
imp 4407 89
imp 4375 4408
mp 4375 1623 1623
intro 4410
intro 4411
mp 4409 1623 4412
intro 4413
dne 4414
mp 4375 4406 4415
mp 4227 1623 1623
intro 4417
intro 4418
mp 4275 1623 4419
intro 4420
dne 4421
mp 4227 4416 4422
refl 338
law 4424
subst 4351 5 1 4423 4425
subst 4340 2917 17 4350 4426
mp 4407 1623 1623
intro 4428
intro 4429
mp 4409 1623 4430
intro 4431
dne 4432
subst 4338 338 17 4427 4433
mp 4337 1623 4434
intro 4435
gen 4436
mp 4278 4336 4437
intro 4438
dne 4439
mp 37 1623 4440
intro 4441
gen 4442
mp 4189 4272 4443
intro 4444
dne 4445
intro 4446
intro 4447
gen 4448
gen 4449
intro 4450
gen 4451
mp 4140 4183 4452
gen 4453
mp 1150 4110 4454
intro 4455
imp 4189 89
= 112 2917
imp 4458 89
imp 4227 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
* 736 17
s 4465
= 7 4466
imp 4467 89
all 4468
imp 4469 89
* 1 4466
+ 4471 5
= 112 4472
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
imp 4470 4477
imp 4478 89
imp 4479 89
all 4480
= 337 271
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 269 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
all 4491
spec 518 5 1623
spec 4492 1 4493
spec 516 112 4494
= 127 2032
imp 4496 89
imp 4327 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
spec 4500 1 1623
= 127 251
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
imp 249 4508
imp 4509 89
= 259 271
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 269 4515
imp 4516 89
= 259 291
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
imp 289 4522
imp 4523 89
imp 4517 4524
imp 1201 4525
all 4526
all 4527
= 169 1206
imp 4529 89
all 4530
imp 4531 89
+ 1211 17
= 127 4533
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
imp 4532 4538
imp 4539 89
imp 4540 89
imp 4528 4541
imp 4542 89
imp 4543 89
imp 4510 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
spec 4225 17 1623
* 51 17
s 4551
= 224 4552
imp 4553 89
all 4554
imp 4555 89
* 1 4552
+ 4557 51
= 112 4558
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 4556 4563
imp 4564 89
* 283 127
s 4566
= 1065 4567
imp 4568 89
all 4569
imp 4570 89
* 1 4567
+ 4572 1063
= 337 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4571 4578
imp 4579 89
imp 899 4580
imp 1062 4581
all 4582
all 4583
imp 4584 4480
imp 4585 89
imp 4586 89
imp 4565 4587
imp 4588 89
spec 4547 5 1623
mp 4565 1623 1623
= 304 2196
imp 4592 89
all 4593
imp 4594 89
= 7 562
imp 4596 89
all 4597
imp 4598 89
* 1 562
+ 4600 5
= 259 4601
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
imp 4599 4606
imp 4607 89
s 303
* 4609 337
s 4610
= 282 4611
imp 4612 89
all 4613
imp 4614 89
* 1 4611
+ 4616 280
= 259 4617
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
imp 4615 4622
imp 4623 89
imp 4608 4624
imp 4595 4625
* 283 259
s 4627
= 1395 4628
imp 4629 89
all 4630
imp 4631 89
* 1 4628
+ 4633 1393
= 696 4634
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
imp 4632 4639
imp 4640 89
imp 705 4641
imp 2283 4642
all 4643
spec 4644 5 1623
spec 4626 1 4645
= 1516 2111
imp 4647 89
all 4648
imp 4649 89
= 304 843
imp 4651 89
all 4652
imp 4653 89
imp 2028 1660
imp 4654 4655
= 735 17
imp 4657 89
all 4658
imp 4659 89
= 735 5
imp 4661 89
all 4662
imp 4663 89
imp 108 4664
imp 4660 4665
all 4666
spec 125 6 1623
spec 4667 259 4668
spec 4656 940 4669
mp 1062 4670 1623
spec 102 259 1623
mp 4650 4671 4672
mp 2115 4646 4673
mp 899 4674 1623
intro 4675
intro 4676
gen 4677
gen 4678
mp 4584 1623 4679
mp 4479 4680 1623
intro 4681
mp 4586 4591 4682
intro 4683
mp 4589 4590 4684
intro 4685
mp 4549 4550 4686
intro 4687
mp 4227 1623 4688
* 2122 17
s 4690
= 990 4691
imp 4692 89
all 4693
imp 4694 89
* 1 4691
+ 4696 988
= 112 4697
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 4695 4702
imp 4703 89
= 735 4691
imp 4705 89
all 4706
imp 4707 89
+ 4696 127
= 112 4709
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
imp 4708 4714
imp 4715 89
* 2204 112
s 4717
= 2040 4718
imp 4719 89
all 4720
imp 4721 89
* 1 4718
+ 4723 337
= 127 4724
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
imp 4722 4729
imp 4730 89
= 7 4718
imp 4732 89
all 4733
imp 4734 89
+ 4723 5
= 127 4736
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
imp 4735 4741
imp 4742 89
imp 4743 4338
imp 4731 4744
* 2287 127
s 4746
= 169 4747
imp 4748 89
all 4749
imp 4750 89
* 1 4747
+ 4752 17
= 337 4753
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
imp 4751 4758
imp 4759 89
= 7 4747
imp 4761 89
all 4762
imp 4763 89
+ 4752 5
= 337 4765
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
imp 4764 4770
imp 4771 89
imp 4772 104
imp 4760 4773
all 4774
= 169 562
imp 4776 89
all 4777
imp 4778 89
+ 4600 17
= 259 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 4779 4785
imp 4786 89
imp 4608 104
imp 4787 4788
all 4789
all 4790
= 696 640
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
imp 638 4796
imp 4797 89
= 696 789
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 788 4803
imp 4804 89
imp 4805 104
imp 4798 4806
all 4807
all 4808
all 4809
spec 802 17 1623
spec 4810 5 4811
spec 4791 305 4812
spec 4775 112 4813
spec 4745 2917 4814
mp 4716 4815 1623
= 2040 736
imp 4817 89
all 4818
imp 4819 89
= 3243 940
imp 4821 89
all 4822
imp 4823 89
* 940 112
s 4825
= 7 4826
imp 4827 89
all 4828
imp 4829 89
* 1 4826
+ 4831 5
= 127 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4830 4837
imp 4838 89
= 912 4718
imp 4840 89
all 4841
imp 4842 89
+ 4723 910
= 127 4844
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
imp 4843 4849
imp 4850 89
imp 4839 4851
imp 4824 4852
imp 2115 4581
all 4854
spec 4855 127 1623
spec 4853 1 4856
spec 92 305 1623
mp 4820 4857 4858
mp 4479 4859 1623
mp 4704 4816 4860
mp 4458 4689 4861
intro 4862
mp 4461 4503 4863
intro 4864
mp 4502 1623 4865
intro 4866
gen 4867
mp 4481 4495 4868
intro 4869
dne 4870
intro 4871
mp 1046 1623 1623
intro 4873
intro 4874
mp 1048 1623 4875
intro 4876
dne 4877
mp 1046 4872 4878
intro 4879
mp 947 1623 1623
intro 4881
intro 4882
mp 1048 1623 4883
intro 4884
dne 4885
mp 947 4880 4886
intro 4887
mp 1049 1623 1623
intro 4889
intro 4890
mp 1051 1623 4891
intro 4892
dne 4893
mp 1049 4888 4894
intro 4895
mp 258 1623 1623
intro 4897
intro 4898
mp 1051 1623 4899
intro 4900
dne 4901
mp 258 4896 4902
intro 4903
mp 1052 4904 1623
mp 4464 1623 4905
intro 4906
gen 4907
mp 1054 1623 4908
intro 4909
dne 4910
mp 4457 1623 4911
intro 4912
gen 4913
mp 1057 1623 4914
intro 4915
dne 4916
intro 4917
gen 4918
gen 4919
gen 4920
mp 1120 4456 4921
intro 4922
= 5 51
= 17 51
= 735 4552
imp 4926 89
all 4927
imp 4928 89
+ 4557 127
= 112 4930
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
imp 4929 4935
imp 4936 89
= 7 4552
imp 4938 89
all 4939
imp 4940 89
+ 4557 5
= 112 4942
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
imp 4941 4947
imp 4948 89
= 112 1
imp 4949 4950
imp 4937 4951
* 51 112
s 4953
= 169 4954
imp 4955 89
all 4956
imp 4957 89
* 1 4954
+ 4959 17
= 127 4960
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
imp 4958 4965
imp 4966 89
= 7 4954
imp 4968 89
all 4969
imp 4970 89
+ 4959 5
= 127 4972
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
imp 4971 4977
imp 4978 89
imp 4979 104
imp 4967 4980
all 4981
= 259 640
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
imp 638 4987
imp 4988 89
= 259 789
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
imp 788 4994
imp 4995 89
imp 4996 104
imp 4989 4997
all 4998
all 4999
all 5000
spec 802 5 1623
spec 5001 1 5002
spec 800 0 5003
spec 4982 17 5004
spec 4952 51 5005
mp 1018 5006 1623
mp 258 5007 1623
intro 5008
mp 1018 1623 1623
intro 5010
intro 5011
mp 1020 1623 5012
intro 5013
dne 5014
mp 1018 5009 5015
intro 5016
mp 1006 1623 1623
intro 5018
intro 5019
mp 1020 1623 5020
intro 5021
dne 5022
mp 1006 5017 5023
intro 5024
mp 1021 1623 1623
intro 5026
intro 5027
mp 1023 1623 5028
intro 5029
dne 5030
mp 1021 5025 5031
intro 5032
mp 1023 1623 4899
intro 5034
dne 5035
mp 258 5033 5036
intro 5037
mp 1024 5038 1623
mp 4925 1623 5039
intro 5040
gen 5041
mp 1026 1623 5042
intro 5043
dne 5044
mp 4924 1623 5045
intro 5046
gen 5047
mp 1029 1623 5048
intro 5049
dne 5050
intro 5051
gen 5052
gen 5053
mp 1034 4923 5054
intro 5055
imp 1058 89
all 5057
imp 5058 89
imp 985 5059
all 5060
imp 1030 89
all 5062
imp 5063 89
ind 985
spec 5062 51 1623
spec 425 1 1623
mp 425 5066 5067
intro 5068
mp 5064 5065 5069
imp 2882 89
all 5071
imp 5072 89
* 1 17
spec 5071 5074 1623
* 112 259
s 5076
+ 5077 1
= 5078 2124
imp 5079 89
all 5080
imp 5081 89
+ 2129 5076
= 17 5083
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 5082 5088
imp 5089 89
imp 5090 89
imp 2858 5091
imp 5092 89
imp 5093 89
imp 258 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 1108 5102
* 112 696
s 5104
+ 5105 1
= 5106 953
imp 5107 89
all 5108
imp 5109 89
+ 958 5104
= 17 5111
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
imp 5110 5116
imp 5117 89
imp 5118 89
imp 2905 5119
imp 5120 89
imp 5121 89
imp 258 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 332 5130
all 5131
spec 981 17 1623
spec 5132 5 5133
spec 5103 1 5134
mp 939 5135 1623
mp 978 5075 5136
intro 5137
mp 5073 1623 5138
intro 5139
gen 5140
mp 984 1623 5141
intro 5142
dne 5143
intro 5144
gen 5145
mp 5061 5070 5146
gen 5147
mp 987 5056 5148
intro 5149
* 127 259
s 5151
+ 5152 1
= 5153 2124
imp 5154 89
all 5155
imp 5156 89
+ 2129 5151
= 17 5158
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
imp 5157 5163
imp 5164 89
imp 5165 89
imp 2858 5166
imp 5167 89
imp 5168 89
imp 258 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
* 337 696
s 5178
+ 5179 1
= 5180 2206
imp 5181 89
all 5182
imp 5183 89
+ 2211 5178
= 17 5185
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
imp 5184 5190
imp 5191 89
imp 5192 89
imp 4192 5193
imp 5194 89
imp 5195 89
imp 258 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
= 7 559
imp 5205 89
all 5206
imp 5207 89
* 1 559
+ 5209 5
= 259 5210
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 5208 5215
imp 5216 89
imp 5217 278
imp 2200 5218
all 5219
all 5220
imp 5221 89
imp 5192 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
all 5228
imp 705 278
imp 2283 5230
all 5231
all 5232
imp 5233 89
imp 4304 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
* 17 127
= 279 845
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
imp 842 5248
imp 5249 89
imp 5250 278
imp 263 5251
all 5252
all 5253
imp 5254 89
imp 320 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
all 5263
all 5264
spec 868 5 1623
spec 5265 1 5266
spec 866 303 5267
spec 5242 5243 5268
* 259 843
s 5270
+ 5271 1
= 5272 2289
imp 5273 89
all 5274
imp 5275 89
+ 2294 5270
= 17 5277
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
imp 5276 5282
imp 5283 89
imp 5284 89
imp 4292 5285
imp 5286 89
imp 5287 89
imp 258 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
s 1392
= 169 5297
imp 5298 89
all 5299
imp 5300 89
imp 5301 1309
all 5302
all 5303
* 696 279
s 5305
+ 5306 1
s 2196
* 5308 5
s 5309
= 5307 5310
imp 5311 89
all 5312
imp 5313 89
* 1 5310
+ 5315 5305
= 17 5316
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
imp 5314 5321
imp 5322 89
imp 5323 89
imp 5304 5324
imp 5325 89
imp 5326 89
imp 258 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
= 112 251
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 249 5340
imp 5341 89
= 337 1400
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 1399 5347
imp 5348 89
imp 4488 5349
imp 2283 5350
all 5351
all 5352
= 112 5277
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5276 5358
imp 5359 89
imp 5360 89
imp 5353 5361
imp 5362 89
imp 5363 89
imp 5342 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
spec 5333 5 1623
spec 5367 1 1623
= 224 4954
imp 5372 89
all 5373
imp 5374 89
+ 4959 51
= 127 5376
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
imp 5375 5381
imp 5382 89
= 372 940
imp 5384 89
all 5385
imp 5386 89
= 372 2111
imp 5388 89
all 5389
imp 5390 89
* 51 127
s 5392
= 7 5393
imp 5394 89
all 5395
imp 5396 89
* 1 5393
+ 5398 5
= 337 5399
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
imp 5397 5404
imp 5405 89
imp 5406 4949
imp 5391 5407
spec 5220 0 1623
spec 5408 51 5409
spec 430 337 1623
mp 5387 5410 5411
mp 5383 5412 1623
mp 258 1623 5413
= 5 696
imp 5415 89
* 283 337
s 5417
= 282 5418
imp 5419 89
all 5420
imp 5421 89
* 1 5418
+ 5423 280
= 259 5424
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 5422 5429
imp 5430 89
+ 283 1
= 5432 2196
imp 5433 89
all 5434
imp 5435 89
+ 4609 1
= 5437 2279
imp 5438 89
all 5439
imp 5440 89
* 4609 259
s 5442
= 7 5443
imp 5444 89
all 5445
imp 5446 89
* 1 5443
+ 5448 5
= 696 5449
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
imp 5447 5454
imp 5455 89
* 4609 127
s 5457
= 7 5458
imp 5459 89
all 5460
imp 5461 89
* 1 5458
+ 5463 5
= 337 5464
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
imp 5462 5469
imp 5470 89
imp 5456 5471
imp 5441 5472
* 1 843
imp 852 5217
imp 5301 5475
all 5476
spec 5477 6 1623
spec 5473 5474 5478
= 5437 6
imp 5480 89
all 5481
imp 5482 89
imp 1660 5483
spec 175 6 1623
spec 5484 696 5485
mp 1201 5486 1623
mp 5436 5479 5487
= 304 279
imp 5489 89
all 5490
imp 5491 89
* 303 259
s 5493
= 7 5494
imp 5495 89
all 5496
imp 5497 89
* 1 5494
+ 5499 5
= 696 5500
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 5498 5505
imp 5506 89
= 1395 5443
imp 5508 89
all 5509
imp 5510 89
+ 5448 1393
= 696 5512
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
imp 5511 5517
imp 5518 89
imp 5507 5519
imp 5492 5520
* 283 696
s 5522
= 1296 5523
imp 5524 89
all 5525
imp 5526 89
* 1 5523
+ 5528 1294
= 843 5529
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
imp 5527 5534
imp 5535 89
imp 852 5536
imp 2235 5537
all 5538
spec 5539 5 1623
spec 5521 1 5540
mp 1201 5541 1623
all 5477
s 1293
= 169 5544
imp 5545 89
all 5546
imp 5547 89
imp 5548 885
all 5549
all 5550
= 304 2279
imp 5552 89
all 5553
imp 5554 89
imp 796 5507
imp 5555 5556
imp 5551 5557
s 1481
= 169 5559
imp 5560 89
all 5561
imp 5562 89
* 168 279
s 5564
= 7 5565
imp 5566 89
all 5567
imp 5568 89
* 1 5565
+ 5570 5
= 1392 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 5569 5576
imp 5577 89
imp 5578 852
imp 5563 5579
all 5580
all 5581
imp 5217 852
imp 5301 5583
imp 5582 5584
all 5585
* 168 1392
s 5587
= 7 5588
imp 5589 89
all 5590
imp 5591 89
* 1 5588
+ 5593 5
= 1293 5594
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
imp 5592 5599
imp 5600 89
imp 5601 884
imp 689 5602
all 5603
all 5604
imp 705 884
imp 892 5606
imp 5605 5607
all 5608
all 5609
* 168 1293
s 5611
= 7 5612
imp 5613 89
all 5614
imp 5615 89
* 1 5612
+ 5617 5
= 1481 5618
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
imp 5616 5623
imp 5624 89
= 1392 698
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
imp 695 5630
imp 5631 89
imp 5625 5632
imp 689 5633
all 5634
all 5635
= 843 815
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 813 5641
imp 5642 89
imp 5643 5578
imp 892 5644
imp 5636 5645
all 5646
all 5647
all 5648
* 168 1481
s 5650
= 7 5651
imp 5652 89
all 5653
imp 5654 89
* 1 5651
+ 5656 5
= 1559 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
imp 5655 5662
imp 5663 89
imp 5664 705
imp 689 5665
all 5666
all 5667
imp 899 5601
imp 892 5669
imp 5668 5670
all 5671
all 5672
all 5673
all 5674
= 1764 877
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 875 5680
imp 5681 89
imp 5682 705
imp 689 5683
all 5684
all 5685
= 1481 698
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 695 5691
imp 5692 89
imp 899 5693
imp 892 5694
imp 5686 5695
all 5696
all 5697
all 5698
all 5699
all 5700
spec 908 337 1623
spec 5701 127 5702
spec 5675 112 5703
spec 5649 17 5704
spec 5610 2111 5705
spec 5586 5 5706
spec 5558 1 5707
mp 5543 5708 1623
mp 2200 5709 1623
mp 278 5710 1623
mp 5217 5542 5711
mp 5431 5488 5712
intro 5713
= 25 843
imp 5715 89
all 5716
imp 5717 89
imp 4170 89
imp 5719 1660
imp 121 5720
spec 210 5 1623
spec 5721 696 5722
= 304 6
imp 5724 89
all 5725
imp 5726 89
imp 5727 121
spec 458 5 1623
spec 5728 696 5729
mp 2200 5730 1623
mp 5718 5723 5731
mp 5416 5732 1623
mp 1201 5714 5733
mp 298 1623 5734
intro 5735
* 17 1392
s 5737
+ 5738 1
s 6
* 5740 127
s 5741
= 5739 5742
imp 5743 89
all 5744
imp 5745 89
* 1 5742
+ 5747 5737
= 337 5748
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
imp 5746 5753
imp 5754 89
subst 2931 5 696 1623 2939
s 2279
* 5757 127
s 5758
= 1395 5759
imp 5760 89
all 5761
imp 5762 89
* 1 5759
+ 5764 1393
= 337 5765
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
imp 5763 5770
imp 5771 89
* 2196 112
s 5773
= 7 5774
imp 5775 89
all 5776
imp 5777 89
* 1 5774
+ 5779 5
= 127 5780
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
imp 5778 5785
imp 5786 89
+ 2111 1
= 5788 5774
imp 5789 89
all 5790
imp 5791 89
+ 5779 696
= 127 5793
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
imp 5792 5798
imp 5799 89
+ 2196 1
* 2279 127
s 5802
= 5801 5803
imp 5804 89
all 5805
imp 5806 89
* 1 5803
+ 5808 843
= 337 5809
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
imp 5807 5814
imp 5815 89
= 7 5803
imp 5817 89
all 5818
imp 5819 89
+ 5808 5
= 337 5821
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
imp 5820 5826
imp 5827 89
= 696 1
imp 5828 5829
imp 5816 5830
* 5297 337
s 5832
= 169 5833
imp 5834 89
all 5835
imp 5836 89
* 1 5833
+ 5838 17
= 259 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
imp 5837 5844
imp 5845 89
= 7 5833
imp 5847 89
all 5848
imp 5849 89
+ 5838 5
= 259 5851
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
imp 5850 5856
imp 5857 89
imp 5858 104
imp 5846 5859
all 5860
= 169 5494
imp 5862 89
all 5863
imp 5864 89
+ 5499 17
= 696 5866
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
imp 5865 5871
imp 5872 89
imp 5507 104
imp 5873 5874
all 5875
all 5876
= 843 640
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
imp 638 5882
imp 5883 89
= 843 789
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
imp 788 5889
imp 5890 89
imp 5891 104
imp 5884 5892
all 5893
all 5894
all 5895
spec 802 112 1623
spec 5896 17 5897
spec 5877 696 5898
spec 5861 259 5899
spec 5831 1 5900
* 2196 337
s 5902
= 5788 5903
imp 5904 89
all 5905
imp 5906 89
* 1 5903
+ 5908 696
= 259 5909
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
imp 5907 5914
imp 5915 89
= 5801 2196
imp 5917 89
all 5918
imp 5919 89
+ 2279 1
= 5921 2279
imp 5922 89
all 5923
imp 5924 89
* 2279 259
s 5926
= 7 5927
imp 5928 89
all 5929
imp 5930 89
* 1 5927
+ 5932 5
= 696 5933
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
imp 5931 5938
imp 5939 89
imp 5940 5828
imp 5925 5941
spec 5477 696 1623
spec 5942 259 5943
spec 92 2111 1623
mp 5920 5944 5945
mp 5916 5946 1623
mp 5800 5901 5947
= 169 603
imp 5949 89
all 5950
imp 5951 89
* 1 603
+ 5953 17
= 337 5954
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
imp 5952 5959
imp 5960 89
subst 5961 5 696 1623 1623
mp 5787 5948 5962
subst 5772 259 1 5963 1623
subst 5755 696 5 5756 5964
mp 298 1623 5965
intro 5966
mp 5416 5736 5967
intro 5968
dne 5969
intro 5970
intro 5971
gen 5972
gen 5973
mp 4192 1623 5974
mp 5192 5975 1623
intro 5976
mp 5195 5414 5977
intro 5978
mp 5198 5371 5979
intro 5980
mp 5369 5370 5981
intro 5982
intro 5983
mp 5221 1623 1623
intro 5985
intro 5986
mp 5223 1623 5987
intro 5988
dne 5989
mp 5221 5984 5990
intro 5991
mp 5192 1623 1623
intro 5993
intro 5994
mp 5223 1623 5995
intro 5996
dne 5997
mp 5192 5992 5998
intro 5999
mp 5224 6000 1623
mp 5335 1623 6001
intro 6002
gen 6003
mp 5226 1623 6004
intro 6005
dne 6006
mp 5296 1623 6007
intro 6008
gen 6009
mp 5229 5269 6010
intro 6011
dne 6012
intro 6013
mp 320 1623 1623
intro 6015
intro 6016
mp 929 1623 6017
intro 6018
dne 6019
mp 320 6014 6020
intro 6021
mp 928 1623 1623
intro 6023
intro 6024
mp 929 1623 6025
intro 6026
dne 6027
mp 928 6022 6028
intro 6029
mp 930 1623 1623
intro 6031
intro 6032
mp 932 1623 6033
intro 6034
dne 6035
mp 930 6030 6036
intro 6037
mp 932 1623 4899
intro 6039
dne 6040
mp 258 6038 6041
intro 6042
mp 933 6043 1623
mp 5204 1623 6044
intro 6045
gen 6046
mp 935 1623 6047
intro 6048
dne 6049
mp 5177 1623 6050
intro 6051
gen 6052
mp 938 1623 6053
intro 6054
dne 6055
intro 6056
gen 6057
gen 6058
gen 6059
mp 982 5150 6060
intro 6061
* 303 696
s 6063
= 7 6064
imp 6065 89
all 6066
imp 6067 89
* 1 6064
+ 6069 5
= 843 6070
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
imp 6068 6075
imp 6076 89
imp 6077 89
all 6078
imp 884 89
all 6080
imp 6081 89
= 1392 271
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 269 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
all 6092
spec 518 259 1623
spec 6093 337 6094
spec 6082 5 6095
= 169 6064
imp 6097 89
all 6098
imp 6099 89
+ 6069 17
= 843 6101
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
imp 6100 6106
imp 6107 89
* 305 843
s 6109
= 7 6110
imp 6111 89
all 6112
imp 6113 89
* 1 6110
+ 6115 5
= 279 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6114 6121
imp 6122 89
* 305 259
s 6124
= 169 6125
imp 6126 89
all 6127
imp 6128 89
* 1 6125
+ 6130 17
= 696 6131
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
imp 6129 6136
imp 6137 89
= 7 6125
imp 6139 89
all 6140
imp 6141 89
+ 6130 5
= 696 6143
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
imp 6142 6148
imp 6149 89
imp 6150 104
imp 6138 6151
* 736 696
s 6153
= 169 6154
imp 6155 89
all 6156
imp 6157 89
* 1 6154
+ 6159 17
= 843 6160
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
imp 6158 6165
imp 6166 89
= 7 6154
imp 6168 89
all 6169
imp 6170 89
+ 6159 5
= 843 6172
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
imp 6171 6177
imp 6178 89
imp 6179 104
imp 6167 6180
all 6181
* 303 843
s 6183
= 169 6184
imp 6185 89
all 6186
imp 6187 89
* 1 6184
+ 6189 17
= 279 6190
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
imp 6188 6195
imp 6196 89
= 7 6184
imp 6198 89
all 6199
imp 6200 89
+ 6189 5
= 279 6202
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
imp 6201 6207
imp 6208 89
imp 6209 104
imp 6197 6210
all 6211
all 6212
= 1392 640
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
imp 638 6218
imp 6219 89
= 1392 789
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
imp 788 6225
imp 6226 89
imp 6227 104
imp 6220 6228
all 6229
all 6230
all 6231
spec 802 337 1623
spec 6232 127 6233
spec 6213 17 6234
spec 6182 1 6235
spec 6152 5 6236
= 304 127
imp 6238 89
all 6239
imp 6240 89
= 735 337
imp 6242 89
all 6243
imp 6244 89
imp 6123 6150
imp 6245 6246
imp 263 5579
all 6248
spec 6249 17 1623
spec 6247 1 6250
mp 6241 6251 1623
mp 6077 6252 1623
mp 4608 6237 6253
mp 4787 6254 1623
subst 6123 1 5 6255 1623
mp 6108 1623 6256
intro 6257
gen 6258
mp 6079 6096 6259
intro 6260
dne 6261
intro 6262
intro 6263
intro 6264
gen 6265
gen 6266
gen 6267
gen 6268
gen 6269
gen 6270
gen 6271
mp 909 6062 6272
intro 6273
imp 546 467
imp 376 6275
all 6276
+ 337 17
+ 6278 1
= 6279 5
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
imp 6277 6284
imp 6285 89
imp 6286 89
imp 376 6287
imp 6288 89
imp 6289 89
all 6290
+ 259 112
+ 6292 1
= 6293 5
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
imp 470 6298
imp 6299 89
imp 6300 89
imp 376 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
spec 480 113 1623
spec 6306 5 6307
imp 884 278
imp 1062 6309
all 6310
all 6311
imp 6312 89
imp 1132 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 852 822
imp 263 6322
all 6323
all 6324
imp 6325 89
all 6326
imp 2402 467
imp 376 6328
all 6329
imp 884 822
imp 1062 6331
all 6332
all 6333
imp 6334 89
all 6335
imp 6336 89
imp 1749 6337
imp 6330 6338
imp 376 6339
imp 5578 822
imp 689 6341
all 6342
all 6343
imp 6344 89
all 6345
imp 6346 89
imp 1830 6347
imp 470 6348
imp 376 6349
all 6350
= 1293 698
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
imp 695 6356
imp 6357 89
imp 6358 822
imp 689 6359
all 6360
all 6361
imp 6362 89
all 6363
imp 6364 89
imp 2028 6365
imp 470 6366
imp 376 6367
all 6368
all 6369
spec 835 127 1623
spec 6370 112 6371
spec 6351 17 6372
spec 6340 1 6373
mp 376 6374 1623
mp 6277 6375 1623
= 1276 6278
imp 6377 89
all 6378
imp 6379 89
= 1328 6292
imp 6381 89
all 6382
imp 6383 89
imp 6297 1749
imp 6384 6385
= 1516 17
imp 6387 89
all 6388
imp 6389 89
imp 108 1830
imp 6390 6391
all 6392
spec 125 127 1623
spec 6393 3870 6394
spec 6386 1 6395
= 3870 3870
spec 6378 5 1623
refl 3870
law 6399
mp 6397 6398 6400
intro 6401
mp 6380 6396 6402
mp 6283 6403 1623
mp 1650 6376 6404
imp 5578 278
imp 1201 6406
all 6407
all 6408
imp 6409 89
imp 2052 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
* 736 112
s 6419
= 735 6420
imp 6421 89
all 6422
imp 6423 89
* 1 6420
+ 6425 127
= 5 6426
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
imp 6424 6431
imp 6432 89
= 127 5210
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 5208 6438
imp 6439 89
= 112 5210
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
imp 5208 6445
imp 6446 89
imp 6440 6447
imp 1062 6448
all 6449
all 6450
imp 6451 89
imp 6433 6452
imp 6453 89
imp 6454 89
all 6455
imp 2402 594
imp 376 6457
all 6458
= 8 259
imp 6460 89
all 6461
imp 6462 89
imp 6463 675
imp 376 6464
all 6465
* 940 127
s 6467
= 169 6468
imp 6469 89
all 6470
imp 6471 89
* 1 6468
+ 6473 17
= 5 6474
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
imp 6472 6479
imp 6480 89
= 337 698
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
imp 695 6486
imp 6487 89
imp 6488 712
imp 1201 6489
all 6490
all 6491
imp 6492 89
imp 6481 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 463 6498
imp 6466 6499
imp 671 6500
imp 463 550
imp 376 6502
all 6503
= 5 4780
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 4779 6509
imp 6510 89
= 259 845
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
imp 842 6516
imp 6517 89
= 112 845
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
imp 842 6523
imp 6524 89
imp 6518 6525
imp 689 6526
all 6527
all 6528
imp 6529 89
imp 6511 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 546 6535
imp 6504 6536
imp 542 6537
all 6538
spec 728 1 1623
spec 727 5 6540
spec 6539 112 6541
spec 6501 17 6542
mp 435 6543 1623
mp 6459 6544 1623
= 6293 17
imp 6546 89
all 6547
imp 6548 89
= 113 6292
imp 6550 89
all 6551
imp 6552 89
+ 696 127
= 128 6554
imp 6555 89
all 6556
imp 6557 89
+ 6554 1
= 6559 5
imp 6560 89
all 6561
imp 6562 89
imp 6563 807
imp 6558 6564
imp 108 1650
imp 1745 6566
all 6567
spec 125 17 1623
spec 6568 6278 6569
spec 6565 5 6570
+ 17 337
= 6572 6278
spec 6551 337 1623
spec 3818 337 3819
mp 6573 6574 6575
intro 6576
mp 6553 6571 6577
mp 6549 6578 1623
mp 117 6545 6579
= 3243 2158
imp 6581 89
all 6582
imp 6583 89
+ 2163 259
= 17 6585
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
imp 6584 6590
imp 6591 89
imp 5601 278
imp 2153 6593
all 6594
all 6595
imp 6596 89
imp 6592 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
spec 6603 1 1623
imp 884 6447
imp 1062 6607
all 6608
all 6609
imp 6610 89
imp 6433 6611
imp 6612 89
spec 6413 17 1623
mp 6433 1623 1623
= 337 5500
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
imp 5498 6620
imp 6621 89
= 127 5500
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 5498 6627
imp 6628 89
imp 6622 6629
imp 4654 6630
= 337 845
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
imp 842 6636
imp 6637 89
imp 6518 6638
imp 2153 6639
all 6640
spec 6641 5 1623
spec 6631 1 6642
mp 1062 6643 1623
* 303 279
s 6645
= 7 6646
imp 6647 89
all 6648
imp 6649 89
* 1 6646
+ 6651 5
= 1392 6652
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
imp 6650 6657
imp 6658 89
imp 6659 6622
imp 4654 6660
imp 5601 6518
imp 2153 6662
all 6663
spec 6664 5 1623
spec 6661 1 6665
mp 1062 6666 1623
mp 884 6667 1623
mp 6440 6644 6668
intro 6669
intro 6670
gen 6671
gen 6672
mp 6610 6615 6673
intro 6674
mp 6613 6614 6675
intro 6676
mp 6415 6606 6677
intro 6678
intro 6679
mp 6451 1623 1623
intro 6681
intro 6682
mp 6453 1623 6683
intro 6684
dne 6685
mp 6451 6680 6686
intro 6687
intro 6615
intro 6689
mp 6453 1623 6690
intro 6691
dne 6692
mp 6433 6688 6693
intro 6694
mp 6454 6695 1623
mp 6605 1623 6696
intro 6697
gen 6698
mp 6456 6580 6699
intro 6700
dne 6701
mp 6418 1623 6702
intro 6703
gen 6704
mp 6327 6405 6705
intro 6706
dne 6707
intro 6708
mp 6283 1623 1623
intro 6710
intro 6711
mp 6285 1623 6712
intro 6713
dne 6714
mp 6283 6709 6715
intro 6716
mp 6277 1623 1623
intro 6718
intro 6719
mp 6285 1623 6720
intro 6721
dne 6722
mp 6277 6717 6723
intro 6724
mp 6286 1623 1623
intro 6726
intro 6727
mp 6288 1623 6728
intro 6729
dne 6730
mp 6286 6725 6731
intro 6732
mp 376 1623 1623
intro 6734
intro 6735
mp 6288 1623 6736
intro 6737
dne 6738
mp 376 6733 6739
intro 6740
mp 6289 6741 1623
mp 6321 1623 6742
intro 6743
gen 6744
mp 6291 6308 6745
intro 6746
dne 6747
gen 6748
gen 6749
gen 6750
gen 6751
mp 869 6274 6752
intro 6753
imp 852 6447
imp 2098 6755
all 6756
all 6757
imp 6758 89
all 6759
imp 6760 89
imp 463 6761
all 6762
= 25 17
imp 6764 89
all 6765
imp 6766 89
spec 6762 5 1623
spec 92 5 1623
mp 6767 6768 6769
intro 6770
= 169 305
imp 6772 89
all 6773
imp 6774 89
imp 6775 6755
all 6776
all 6777
imp 6778 89
all 6779
imp 6780 89
imp 601 6781
imp 6762 6782
all 6783
= 2 17
imp 6785 89
all 6786
imp 6787 89
imp 395 823
all 6789
all 6790
imp 6791 89
all 6792
imp 6793 89
imp 6788 6794
ind 6762
= 0 271
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
imp 269 6801
imp 6802 89
imp 5217 6803
imp 395 6804
all 6805
all 6806
spec 6792 0 1623
= 169 17
imp 6809 89
all 6810
imp 6811 89
spec 181 5 1623
= 304 0
imp 6814 89
all 6815
imp 6816 89
imp 97 1660
imp 6817 6818
spec 4667 0 4668
spec 6819 5 6820
mp 395 6821 1623
spec 97 5 1623
mp 6788 6822 6823
mp 6812 6813 6824
intro 6825
dne 6826
intro 6827
intro 6828
gen 6829
gen 6830
mp 6807 6808 6831
intro 6832
intro 6833
mp 6795 6796 6834
mp 463 1623 1623
= 169 736
imp 6837 89
all 6838
imp 6839 89
imp 884 712
imp 6840 6841
all 6842
all 6843
imp 6844 89
all 6845
imp 6846 89
imp 5507 89
all 6848
imp 852 89
all 6850
imp 6851 89
= 279 271
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
imp 269 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
all 6862
spec 518 337 1623
spec 6863 127 6864
spec 6852 5 6865
imp 5578 6525
imp 944 6867
all 6868
all 6869
imp 6870 89
all 6871
imp 6872 89
* 305 337
s 6874
= 169 6875
imp 6876 89
all 6877
imp 6878 89
* 1 6875
+ 6880 17
= 5 6881
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
imp 6879 6886
imp 6887 89
imp 6638 6525
imp 263 6889
all 6890
all 6891
imp 6892 89
imp 6888 6893
imp 6894 89
imp 6895 89
all 6896
= 59 259
imp 6898 89
all 6899
imp 6900 89
imp 2402 6901
imp 376 6902
all 6903
* 736 259
s 6905
= 169 6906
imp 6907 89
all 6908
imp 6909 89
* 1 6906
+ 6911 17
= 5 6912
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
imp 6910 6917
imp 6918 89
= 259 877
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
imp 875 6924
imp 6925 89
= 112 877
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 875 6931
imp 6932 89
imp 6926 6933
imp 1062 6934
all 6935
all 6936
imp 6937 89
imp 6919 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
imp 2402 6943
imp 6904 6944
imp 1262 6945
= 372 259
imp 6947 89
all 6948
imp 6949 89
= 59 696
imp 6951 89
all 6952
imp 6953 89
imp 463 6954
imp 376 6955
all 6956
= 5 6101
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 6100 6962
imp 6963 89
= 696 5571
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 5569 6969
imp 6970 89
= 112 5571
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
imp 5569 6976
imp 6977 89
imp 6971 6978
imp 689 6979
all 6980
all 6981
imp 6982 89
imp 6964 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 6463 6988
imp 6957 6989
imp 6950 6990
all 6991
= 843 698
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 695 6997
imp 6998 89
imp 6999 712
imp 689 7000
all 7001
all 7002
imp 7003 89
imp 685 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 463 7009
imp 678 7010
imp 671 7011
all 7012
all 7013
spec 728 5 1623
spec 7014 112 7015
spec 6992 17 7016
spec 6946 1 7017
mp 542 7018 1623
= 8 696
imp 7020 89
all 7021
imp 7022 89
imp 7023 6901
imp 376 7024
spec 7025 1 1623
mp 376 7026 1623
= 128 259
imp 7028 89
all 7029
imp 7030 89
= 25 337
imp 7032 89
all 7033
imp 7034 89
imp 1650 108
imp 7035 7036
spec 125 1 1623
spec 124 112 7038
spec 7037 337 7039
mp 546 7040 1623
mp 7031 7041 1623
mp 6463 7027 7042
intro 7043
intro 7044
gen 7045
mp 553 7019 7046
= 1516 127
imp 7048 89
all 7049
imp 7050 89
imp 2028 108
imp 5718 7052
spec 124 259 7038
spec 7053 112 7054
* 305 696
s 7056
= 7 7057
imp 7058 89
all 7059
imp 7060 89
* 1 7057
+ 7062 5
= 843 7063
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
imp 7061 7068
imp 7069 89
= 8 843
imp 7071 89
all 7072
imp 7073 89
imp 7070 7074
= 8 279
imp 7076 89
all 7077
imp 7078 89
imp 884 7079
all 7080
= 8 1392
imp 7082 89
all 7083
imp 7084 89
imp 6089 7085
all 7086
all 7087
spec 733 259 1623
spec 7088 337 7089
spec 7081 17 7090
spec 7075 1 7091
mp 5507 7092 1623
mp 7023 7055 7093
mp 7051 7094 1623
mp 546 7047 7095
imp 5601 6933
imp 2115 7097
all 7098
all 7099
imp 7100 89
all 7101
imp 7102 89
spec 7101 1 1623
= 5 337
imp 7105 89
= 304 696
imp 7107 89
all 7108
imp 7109 89
= 259 6202
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
imp 6201 7115
imp 7116 89
= 127 6202
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
imp 6201 7122
imp 7123 89
imp 7117 7124
imp 7110 7125
= 337 5571
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
imp 5569 7131
imp 7132 89
imp 6971 7133
imp 1201 7134
all 7135
spec 7136 5 1623
spec 7126 1 7137
mp 263 7138 1623
* 303 1392
s 7140
= 7 7141
imp 7142 89
all 7143
imp 7144 89
* 1 7141
+ 7146 5
= 1293 7147
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
imp 7145 7152
imp 7153 89
imp 7154 7117
imp 7110 7155
imp 5625 6971
imp 1201 7157
all 7158
spec 7159 5 1623
spec 7156 1 7160
mp 263 7161 1623
mp 5578 7162 1623
mp 6638 7139 7163
intro 7164
= 25 259
imp 7166 89
all 7167
imp 7168 89
spec 5721 337 5722
spec 5728 337 5729
mp 944 7171 1623
mp 7169 7170 7172
mp 7106 7173 1623
mp 263 7165 7174
mp 6525 1623 7175
intro 7176
* 6 843
s 7178
= 169 7179
imp 7180 89
all 7181
imp 7182 89
* 1 7179
+ 7184 17
= 127 7185
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
imp 7183 7190
imp 7191 89
subst 2931 5 337 1623 2939
* 940 279
s 7194
= 7 7195
imp 7196 89
all 7197
imp 7198 89
* 1 7195
+ 7200 5
= 1392 7201
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
imp 7199 7206
imp 7207 89
* 2111 843
s 7209
= 7 7210
imp 7211 89
all 7212
imp 7213 89
* 1 7210
+ 7215 5
= 127 7216
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
imp 7214 7221
imp 7222 89
= 735 7195
imp 7224 89
all 7225
imp 7226 89
+ 7200 127
= 1392 7228
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
imp 7227 7233
imp 7234 89
* 2111 1392
s 7236
= 2040 7237
imp 7238 89
all 7239
imp 7240 89
* 1 7237
+ 7242 337
= 1293 7243
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
imp 7241 7248
imp 7249 89
= 7 7237
imp 7251 89
all 7252
imp 7253 89
+ 7242 5
= 1293 7255
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
imp 7254 7260
imp 7261 89
imp 7262 4338
imp 7250 7263
* 2196 1293
s 7265
= 169 7266
imp 7267 89
all 7268
imp 7269 89
* 1 7266
+ 7271 17
= 1481 7272
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
imp 7270 7277
imp 7278 89
= 7 7266
imp 7280 89
all 7281
imp 7282 89
+ 7271 5
= 1481 7284
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
imp 7283 7289
imp 7290 89
imp 7291 104
imp 7279 7292
all 7293
* 303 1481
s 7295
= 169 7296
imp 7297 89
all 7298
imp 7299 89
* 1 7296
+ 7301 17
= 1559 7302
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
imp 7300 7307
imp 7308 89
= 7 7296
imp 7310 89
all 7311
imp 7312 89
+ 7301 5
= 1559 7314
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 7313 7319
imp 7320 89
imp 7321 104
imp 7309 7322
all 7323
all 7324
= 1764 640
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 638 7330
imp 7331 89
= 1764 789
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
imp 788 7337
imp 7338 89
imp 7339 104
imp 7332 7340
all 7341
all 7342
all 7343
spec 802 279 1623
spec 7344 843 7345
spec 7325 337 7346
spec 7294 112 7347
spec 7264 1 7348
mp 7235 7349 1623
mp 7208 7350 1623
subst 7223 112 1 7351 1623
intro 7352
* 6 1392
s 7354
= 169 7355
imp 7356 89
all 7357
imp 7358 89
* 1 7355
+ 7360 17
= 1293 7361
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
imp 7359 7366
imp 7367 89
= 1 259
refl 337
law 7370
subst 7369 337 5 7193 7371
subst 7368 5 337 7372 1623
mp 7208 7353 7373
subst 7192 337 5 7193 7374
mp 6525 1623 7375
intro 7376
mp 7106 7177 7377
intro 7378
dne 7379
intro 7380
intro 7381
gen 7382
gen 7383
mp 6870 7104 7384
intro 7385
intro 7386
mp 6892 1623 1623
intro 7388
intro 7389
mp 6894 1623 7390
intro 7391
dne 7392
mp 6892 7387 7393
intro 7394
mp 6888 1623 1623
intro 7396
intro 7397
mp 6894 1623 7398
intro 7399
dne 7400
mp 6888 7395 7401
intro 7402
mp 6895 7403 1623
mp 7103 1623 7404
intro 7405
gen 7406
mp 6897 7096 7407
intro 7408
dne 7409
mp 6873 1623 7410
intro 7411
gen 7412
mp 6849 6866 7413
intro 7414
dne 7415
mp 6847 1623 7416
intro 7417
gen 7418
mp 6760 6836 7419
intro 7420
dne 7421
intro 7422
= 25 168
imp 7424 89
all 7425
imp 7426 89
imp 186 108
imp 7427 7428
spec 124 193 7038
spec 7429 17 7430
spec 102 1 1623
mp 102 7431 7432
mp 601 7433 1623
mp 463 7423 7434
intro 7435
intro 7436
gen 7437
mp 6784 6835 7438
mp 6763 6771 7439
intro 7440
intro 7441
intro 7442
gen 7443
gen 7444
gen 7445
gen 7446
mp 836 6754 7447
intro 7448
+ 648 5
= 7450 337
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
imp 788 7455
imp 7456 89
+ 648 17
= 7458 337
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
imp 638 7463
imp 7464 89
= 304 6875
imp 7466 89
all 7467
imp 7468 89
* 6875 1
+ 7470 112
= 7471 259
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 7469 7476
imp 7477 89
= 7 6875
imp 7479 89
all 7480
imp 7481 89
+ 7470 5
= 7483 259
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
imp 7482 7488
imp 7489 89
imp 7490 4170
imp 7478 7491
* 6906 1
+ 7493 17
= 7494 696
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
imp 6910 7499
imp 7500 89
= 7 6906
imp 7502 89
all 7503
imp 7504 89
+ 7493 5
= 7506 696
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
imp 7505 7511
imp 7512 89
imp 7513 104
imp 7501 7514
all 7515
= 759 843
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
imp 758 7521
imp 7522 89
= 487 843
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
imp 485 7528
imp 7529 89
imp 7530 104
imp 7523 7531
all 7532
all 7533
spec 778 127 1623
spec 7534 264 7535
spec 7516 5 7536
spec 7492 1 7537
+ 6880 5
= 259 7539
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
imp 7482 7544
imp 7545 89
imp 7546 7490
* 691 1
+ 7548 5
= 7549 696
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
imp 695 7554
imp 7555 89
imp 705 7556
all 7557
= 843 271
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
imp 269 7563
imp 7564 89
= 501 843
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
imp 269 7570
imp 7571 89
imp 7565 7572
all 7573
all 7574
spec 783 127 1623
spec 7575 112 7576
spec 7558 17 7577
spec 7547 5 7578
mp 647 7579 1623
mp 7465 7538 7580
spec 7547 1 7578
mp 796 7582 1623
mp 7457 7581 7583
intro 7584
intro 7585
gen 7586
gen 7587
gen 7588
gen 7589
gen 7590
mp 803 7449 7591
intro 7592
mp 269 1623 1623
intro 7594
intro 7595
mp 277 1623 7596
intro 7597
dne 7598
mp 269 1623 7599
mp 275 1623 1623
intro 7601
intro 7602
mp 277 1623 7603
intro 7604
dne 7605
spec 7460 1 1623
* 606 5
+ 7608 17
= 7609 1
= 1 337
refl 127
law 7612
subst 7611 127 271 1623 7613
= 7609 42
= 648 639
spec 66 265 1623
spec 7616 1 7617
refl 501
law 7619
subst 7615 500 270 7618 7620
subst 7610 271 127 7614 7621
mp 502 7607 7622
intro 7623
mp 7462 1623 7624
intro 7625
gen 7626
mp 274 7606 7627
intro 7628
dne 7629
mp 505 7600 7630
intro 7631
intro 7632
gen 7633
gen 7634
gen 7635
gen 7636
mp 784 7593 7637
intro 7638
imp 745 89
all 7640
+ 306 17
= 741 7642
+ 1 127
= 7644 3817
= 127 112
imp 7645 7646
= 3796 13
= 337 5
imp 7648 7649
all 7650
spec 46 112 1623
spec 7651 17 7652
spec 7647 306 7653
+ 4465 127
= 7655 1
= 259 1
* 736 1
+ 7658 112
+ 4465 112
= 7659 7660
imp 463 4170
imp 121 7662
spec 214 5 1623
spec 7663 1 7664
= 304 736
imp 7666 89
all 7667
imp 7668 89
= 735 940
imp 7670 89
all 7671
imp 7672 89
+ 1082 112
= 7674 259
+ 7658 127
= 7676 259
imp 7677 204
imp 7675 7678
imp 7673 7679
= 2040 2111
imp 7681 89
all 7682
imp 7683 89
+ 1205 127
= 7685 696
* 940 1
+ 7687 337
= 7688 696
imp 7689 204
imp 7686 7690
imp 7684 7691
all 7692
= 3243 2196
imp 7694 89
all 7695
imp 7696 89
+ 2157 337
= 7698 843
* 2111 1
+ 7700 17
= 7701 843
imp 7702 204
imp 7699 7703
imp 7697 7704
all 7705
all 7706
= 735 2279
imp 7708 89
all 7709
imp 7710 89
+ 2239 112
= 7712 279
* 2196 1
+ 7714 17
= 7715 279
imp 7716 204
imp 7713 7717
imp 7711 7718
all 7719
all 7720
all 7721
= 741 1392
= 744 1392
imp 7724 204
imp 7723 7725
imp 740 7726
all 7727
all 7728
all 7729
all 7730
spec 753 337 1623
spec 7731 127 7732
spec 7722 17 7733
spec 7707 112 7734
spec 7693 1 7735
spec 7680 5 7736
mp 7669 7737 1623
mp 745 7738 1623
mp 742 7739 1623
mp 108 7665 7740
= 2040 940
imp 7742 89
all 7743
imp 7744 89
= 7655 259
= 7659 259
imp 7747 463
imp 7746 7748
imp 7745 7749
= 3243 2111
imp 7751 89
all 7752
imp 7753 89
+ 1205 337
= 7755 696
+ 7687 127
= 7757 696
imp 7758 204
imp 7756 7759
imp 7754 7760
all 7761
= 5788 2196
imp 7763 89
all 7764
imp 7765 89
+ 2157 259
= 7767 843
imp 7768 7703
imp 7766 7769
all 7770
all 7771
spec 7722 112 7733
spec 7772 17 7773
spec 7762 5 7774
spec 7750 1 7775
mp 740 7776 1623
mp 742 7777 1623
mp 745 7778 1623
mp 204 7741 7779
subst 2931 5 1 7780 2939
subst 2810 1 5 7781 2812
refl 7642
law 7783
subst 7661 5 1 7782 7784
= 1 7674
refl 744
law 7787
subst 7786 744 337 1623 7788
subst 7657 744 7642 7785 7789
subst 7656 337 7642 7790 1623
mp 7643 7654 7791
mp 4337 1623 7792
intro 7793
gen 7794
mp 7641 1623 7795
intro 7796
dne 7797
mp 37 1623 7798
intro 7799
gen 7800
mp 762 1623 7801
intro 7802
dne 7803
intro 7804
mp 770 1623 1623
intro 7806
intro 7807
mp 772 1623 7808
intro 7809
dne 7810
mp 770 7805 7811
intro 7812
mp 485 1623 1623
intro 7814
intro 7815
mp 772 1623 7816
intro 7817
dne 7818
mp 485 7813 7819
intro 7820
mp 773 7821 1623
intro 7822
mp 763 1623 1623
intro 7824
intro 7825
mp 765 1623 7826
intro 7827
dne 7828
mp 763 7823 7829
intro 7830
mp 758 1623 1623
intro 7832
intro 7833
mp 765 1623 7834
intro 7835
dne 7836
mp 758 7831 7837
intro 7838
mp 766 7839 1623
intro 7840
intro 7841
gen 7842
gen 7843
gen 7844
gen 7845
mp 779 7639 7846
intro 7847
s 7655
+ 7849 1
= 7850 7655
imp 7851 89
all 7852
imp 7853 89
spec 181 741 1623
+ 7674 1
= 7856 7655
imp 7857 89
all 7858
imp 7859 89
= 7850 7674
imp 7861 89
all 7862
imp 7863 89
+ 4825 337
s 7865
+ 7866 1
* 940 17
+ 7868 127
= 7867 7869
imp 7870 89
all 7871
imp 7872 89
+ 7869 1
= 7874 5
imp 7875 89
all 7876
imp 7877 89
= 7867 5
imp 7879 89
all 7880
imp 7881 89
imp 7878 7882
imp 7873 7883
* 2111 127
+ 7885 259
s 7886
+ 7887 1
= 7888 17
imp 7889 89
all 7890
imp 7891 89
= 7888 5
imp 7893 89
all 7894
imp 7895 89
imp 108 7896
imp 7892 7897
all 7898
s 741
spec 125 7900 1623
spec 7899 744 7901
spec 7884 741 7902
+ 4465 736
+ 7904 1
= 7905 7674
imp 7906 89
all 7907
imp 7908 89
= 7850 7904
imp 7910 89
all 7911
imp 7912 89
+ 4825 940
= 7867 7914
imp 7915 89
all 7916
imp 7917 89
+ 7914 1
= 7919 5
imp 7920 89
all 7921
imp 7922 89
imp 7923 7882
imp 7918 7924
+ 306 305
spec 7899 7926 7901
spec 7925 744 7927
+ 4465 305
+ 7929 1
= 7930 7904
imp 7931 89
all 7932
imp 7933 89
= 7850 7929
imp 7935 89
all 7936
imp 7937 89
+ 4825 736
= 7867 7939
imp 7940 89
all 7941
imp 7942 89
+ 7939 1
= 7944 5
imp 7945 89
all 7946
imp 7947 89
imp 7948 7882
imp 7943 7949
+ 306 303
spec 7899 7951 7901
spec 7950 7926 7952
= 7900 7951
= 7849 1
imp 7955 7882
spec 110 7900 1623
spec 7956 7951 7957
= 1 7929
addS 306 112
law 7960
refl 7951
law 7962
subst 7959 7951 7900 7961 7963
mp 7954 7958 7964
mp 7938 7953 7965
+ 4465 1
= 7967 4465
imp 7968 89
all 7969
imp 7970 89
+ 4825 1
= 7972 4825
imp 7973 89
all 7974
imp 7975 89
= 2040 5
imp 7977 89
all 7978
imp 7979 89
+ 4825 5
= 7944 7981
imp 7982 89
all 7983
imp 7984 89
imp 7980 7985
imp 7976 7986
+ 7885 1
= 7988 7885
imp 7989 89
all 7990
imp 7991 89
+ 7885 17
+ 7993 1
+ 7885 5
= 7994 7995
imp 7996 89
all 7997
imp 7998 89
imp 108 7999
imp 7992 8000
all 8001
+ 5902 1
= 8003 112
imp 8004 89
all 8005
imp 8006 89
+ 5902 17
+ 8008 1
= 8009 135
imp 8010 89
all 8011
imp 8012 89
imp 108 8013
imp 8007 8014
all 8015
all 8016
spec 144 306 1623
spec 8017 306 8018
spec 8002 303 8019
spec 7987 305 8020
spec 92 306 1623
mp 7971 8021 8022
mp 740 8023 1623
mp 7934 7966 8024
mp 7913 7928 8025
+ 1082 1
= 8027 7674
imp 8028 89
all 8029
imp 8030 89
= 7905 1082
imp 8032 89
all 8033
imp 8034 89
= 7919 7868
imp 8036 89
all 8037
imp 8038 89
+ 7868 1
= 8040 5
imp 8041 89
all 8042
imp 8043 89
imp 8044 7923
imp 8039 8045
+ 7885 2111
+ 8047 1
= 8048 17
imp 8049 89
all 8050
imp 8051 89
= 8048 5
imp 8053 89
all 8054
imp 8055 89
imp 108 8056
imp 8052 8057
all 8058
spec 125 7926 1623
spec 8059 743 8060
spec 8046 744 8061
* 736 168
+ 8063 1
= 8064 1082
imp 8065 89
all 8066
imp 8067 89
= 7905 8063
imp 8069 89
all 8070
imp 8071 89
* 940 303
= 7919 8073
imp 8074 89
all 8075
imp 8076 89
+ 8073 1
= 8078 5
imp 8079 89
all 8080
imp 8081 89
imp 8082 7923
imp 8077 8083
* 305 6
spec 8059 8085 8060
spec 8084 743 8086
= 7926 8085
= 7904 1
imp 8089 7923
spec 110 7926 1623
spec 8090 8085 8091
= 1 8063
mulS 305 5
law 8094
refl 8085
law 8096
subst 8093 8085 7926 8095 8097
mp 8088 8092 8098
mp 8072 8087 8099
= 8078 1205
imp 8101 89
all 8102
imp 8103 89
imp 1660 8104
imp 4824 8105
= 5788 2111
imp 8107 89
all 8108
imp 8109 89
* 2111 17
+ 8111 1
= 8112 2157
imp 8113 89
all 8114
imp 8115 89
imp 108 8116
imp 8110 8117
all 8118
= 5801 112
imp 8120 89
all 8121
imp 8122 89
* 2196 17
+ 8124 1
= 8125 148
imp 8126 89
all 8127
imp 8128 89
imp 108 8129
imp 8123 8130
all 8131
all 8132
spec 157 305 1623
spec 8133 305 8134
spec 8119 6 8135
spec 8106 1 8136
mp 4820 8137 4858
mp 186 8138 1623
mp 8068 8100 8139
mp 8035 8062 8140
= 744 744
spec 8029 17 1623
mp 8142 8143 7788
intro 8144
mp 8031 8141 8145
mp 7909 8026 8146
mp 7864 7903 8147
= 744 741
= 7674 1
imp 8150 7878
spec 110 744 1623
spec 8151 741 8152
= 1 7655
refl 741
law 8155
subst 8154 741 337 1623 8156
subst 8150 337 741 8157 1623
mp 8149 8153 8158
mp 7860 8148 8159
mp 7854 7855 8160
intro 8161
imp 204 89
spec 221 1 1623
spec 220 5 8164
mp 8163 8165 1623
mp 186 8162 8166
intro 8167
dne 8168
intro 8169
intro 8170
intro 8171
gen 8172
gen 8173
gen 8174
gen 8175
gen 8176
gen 8177
mp 754 7848 8178
intro 8179
+ 5 270
= 8181 127
spec 7033 270 1623
* 5 606
+ 17 8184
= 8185 1
= 25 42
spec 15 5 1623
spec 8187 270 8188
subst 8186 271 127 7614 8189
mp 8182 8183 8190
intro 8191
mp 7035 1623 8192
intro 8193
gen 8194
mp 274 7606 8195
intro 8196
dne 8197
intro 8198
gen 8199
gen 8200
gen 8201
gen 8202
mp 734 8180 8203
intro 8204
* 6 337
s 8206
* 8207 1
* 6875 17
s 8209
= 8208 8210
imp 8211 89
all 8212
imp 8213 89
imp 336 8214
all 8215
imp 8216 89
all 8217
imp 204 550
imp 376 8219
all 8220
* 6 259
s 8222
* 8223 1
* 5494 17
s 8225
= 8224 8226
imp 8227 89
all 8228
imp 8229 89
imp 601 8230
all 8231
imp 8232 89
all 8233
imp 8234 89
imp 8221 8235
imp 542 8236
spec 620 17 1623
spec 8237 5 8238
mp 671 8239 1623
mp 678 8240 1623
+ 6880 112
= 5 8242
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 7469 8247
imp 8248 89
imp 852 6525
imp 263 8250
all 8251
all 8252
imp 8253 89
imp 8249 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
s 7608
* 605 337
+ 8261 17
* 8260 8262
+ 337 8263
= 8264 640
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
imp 638 8269
imp 8270 89
* 6906 112
s 8272
* 6905 696
+ 8274 127
* 8273 8275
+ 696 8276
= 8277 698
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
imp 695 8282
imp 8283 89
imp 705 8284
imp 689 8285
all 8286
all 8287
imp 8288 89
imp 8271 8289
imp 8290 89
s 500
* 264 127
+ 8293 5
* 8292 8294
+ 127 8295
spec 8257 8296 1623
= 25 605
imp 8298 89
all 8299
imp 8300 89
imp 121 5727
spec 175 5 1623
spec 8302 264 8303
= 128 605
imp 8305 89
all 8306
imp 8307 89
= 25 127
imp 8309 89
all 8310
imp 8311 89
= 113 337
imp 8313 89
all 8314
imp 8315 89
imp 1650 121
imp 8316 8317
= 128 17
imp 8319 89
all 8320
imp 8321 89
imp 108 807
imp 8322 8323
all 8324
spec 125 5 1623
spec 8325 112 8326
spec 8318 264 8327
mp 8312 8328 1623
+ 5392 1
= 8330 605
imp 8331 89
all 8332
imp 8333 89
= 128 5392
imp 8335 89
all 8336
imp 8337 89
* 51 337
= 1276 8339
imp 8340 89
all 8341
imp 8342 89
+ 8339 1
= 8344 5
imp 8345 89
all 8346
imp 8347 89
imp 8348 1650
imp 8343 8349
spec 2562 4953 2563
spec 8350 264 8351
= 112 4953
imp 4338 1650
spec 110 112 1623
spec 8354 4953 8355
= 1 5392
spec 56 112 1623
refl 4953
law 8359
subst 8357 4953 112 8358 8360
mp 8353 8356 8361
mp 8338 8352 8362
= 128 127
imp 8364 89
all 8365
imp 8366 89
= 372 303
imp 8368 89
all 8369
imp 8370 89
= 372 305
imp 8372 89
all 8373
imp 8374 89
= 8344 306
imp 8376 89
all 8377
imp 8378 89
imp 1650 8379
imp 8375 8380
= 372 736
imp 8382 89
all 8383
imp 8384 89
+ 4551 1
= 8386 1082
imp 8387 89
all 8388
imp 8389 89
imp 108 8390
imp 8385 8391
all 8392
= 8386 148
imp 8394 89
all 8395
imp 8396 89
imp 108 8397
imp 671 8398
all 8399
all 8400
spec 157 51 1623
spec 8401 168 8402
spec 8393 112 8403
spec 8381 112 8404
spec 430 17 1623
mp 8371 8405 8406
spec 92 112 1623
mp 8367 8407 8408
mp 8334 8363 8409
mp 8308 8329 8410
mp 8301 8304 8411
mp 638 1623 8412
* 1 8294
+ 8414 127
* 8415 265
+ 8416 5
= 8296 8417
spec 8266 8415 1623
s 648
* 8420 8262
+ 337 8421
* 1 8262
+ 8423 337
* 8424 606
+ 8425 17
= 8422 8426
s 7470
* 6874 259
+ 8429 5
* 8428 8430
+ 259 8431
* 1 8430
+ 8433 259
* 8434 6875
+ 8435 5
= 8432 8436
all 8437
s 7493
* 6905 17
+ 8440 5
* 8439 8441
+ 17 8442
* 1 8441
+ 8444 17
* 8445 6906
+ 8446 5
= 8443 8447
all 8448
all 8449
spec 633 264 1623
spec 8450 127 8451
spec 8438 5 8452
spec 8427 1 8453
mp 8418 8419 8454
intro 8455
mp 8268 8413 8456
intro 8457
mp 8271 1623 8458
= 7548 8276
imp 8460 89
all 8461
imp 8462 89
* 6064 1
= 8464 5
imp 8465 89
all 8466
imp 8467 89
+ 843 5
= 8469 6101
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
imp 6100 8474
imp 8475 89
imp 8468 8476
imp 6108 8477
+ 8429 112
* 8210 8479
= 169 6110
imp 8481 89
all 8482
imp 8483 89
+ 6115 17
= 279 8485
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
imp 8484 8490
imp 8491 89
* 6110 1
= 8493 5
imp 8494 89
all 8495
imp 8496 89
+ 279 5
= 8498 8485
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
imp 8484 8503
imp 8504 89
imp 8497 8505
imp 8492 8506
all 8507
= 169 6646
imp 8509 89
all 8510
imp 8511 89
+ 6651 17
= 1392 8513
imp 8514 89
all 8515
imp 8516 89
imp 8517 89
imp 8512 8518
imp 8519 89
* 6646 1
= 8521 5
imp 8522 89
all 8523
imp 8524 89
+ 1392 5
= 8526 8513
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
imp 8512 8531
imp 8532 89
imp 8525 8533
imp 8520 8534
all 8535
all 8536
= 1293 640
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
imp 638 8542
imp 8543 89
+ 1293 5
= 8545 640
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
imp 638 8550
imp 8551 89
imp 652 8552
imp 8544 8553
all 8554
all 8555
all 8556
spec 666 259 1623
spec 8557 337 8558
spec 8537 5 8559
spec 8508 1 8560
spec 8478 8480 8561
mp 705 8562 1623
= 7548 8273
imp 8564 89
all 8565
imp 8566 89
* 940 696
s 8568
* 8569 127
s 8570
= 8464 8571
imp 8572 89
all 8573
imp 8574 89
* 8571 5
= 8464 8576
imp 8577 89
all 8578
imp 8579 89
imp 8575 8580
= 8493 17
imp 8582 89
all 8583
imp 8584 89
= 8493 69
imp 8586 89
all 8587
imp 8588 89
imp 8585 8589
all 8590
spec 455 8207 1623
spec 8591 8210 8592
spec 8581 8479 8593
* 6 696
s 8595
* 8596 1
= 8597 8571
imp 8598 89
all 8599
imp 8600 89
imp 1327 8601
spec 8602 5 1623
mp 689 8603 1623
mp 8567 8594 8604
mp 8463 8563 8605
intro 8606
intro 8607
gen 8608
gen 8609
mp 8288 8459 8610
intro 8611
mp 8291 8297 8612
intro 8613
mp 8259 1623 8614
intro 8615
gen 8616
mp 8218 8241 8617
intro 8618
dne 8619
intro 8620
intro 8621
intro 8622
gen 8623
gen 8624
gen 8625
gen 8626
mp 729 8205 8627
intro 8628
mp 638 1623 1623
intro 8630
intro 8631
mp 646 1623 8632
intro 8633
dne 8634
mp 638 1623 8635
mp 644 1623 1623
intro 8637
intro 8638
mp 646 1623 8639
intro 8640
dne 8641
+ 259 17
= 8643 8242
imp 8644 89
all 8645
imp 8646 89
= 7470 17
imp 8648 89
all 8649
+ 696 112
+ 6911 127
= 8651 8652
imp 8653 89
all 8654
imp 8655 89
* 8 6875
+ 8657 112
= 8643 8658
spec 8654 8 1623
* 18 6906
+ 8661 127
= 3817 8662
* 5 6875
+ 8664 112
= 1 696
refl 259
law 8667
subst 8666 259 8665 1623 8668
* 17 6906
+ 8670 127
+ 8671 1
= 8672 8662
* 6906 5
= 1 8674
refl 7470
law 8676
subst 8675 7470 17 1623 8677
subst 4341 17 7470 8678 4349
+ 8671 8674
= 8680 1
* 127 337
* 1 8682
* 5 8682
+ 338 112
+ 8684 8685
+ 5 8686
+ 2917 8687
+ 8683 8688
+ 1 8689
= 1 8662
= 8662 1
+ 8684 338
+ 5 8693
+ 2917 8694
+ 8683 8695
+ 1 8696
+ 8697 112
* 337 259
* 5 8699
* 17 8699
+ 8701 4339
+ 17 8702
+ 988 8703
+ 8700 8704
+ 5 8705
+ 8706 127
= 8707 1
+ 8696 112
+ 1 8709
+ 8705 127
+ 5 8711
= 8712 8
= 8711 1
+ 8695 112
+ 8683 8715
+ 8704 127
+ 8700 8717
+ 8700 1
= 8718 8719
= 8717 1
+ 8694 112
+ 2917 8722
+ 8703 127
+ 988 8724
+ 988 1
= 8725 8726
= 8724 1
+ 8693 112
+ 5 8729
+ 8702 127
+ 17 8731
= 8732 25
+ 8702 1
+ 4339 1
+ 8701 8735
= 8734 8736
* 259 696
* 112 8738
+ 8739 5
+ 8740 1
+ 8739 8
= 8741 8742
all 8743
spec 23 8684 1623
spec 8744 338 8745
spec 8737 112 8746
refl 8730
law 8748
subst 8733 8729 8686 8747 8749
+ 8703 1
+ 17 8734
= 8751 8752
+ 112 8
= 159 8754
all 8755
spec 23 5 1623
spec 8756 8693 8757
spec 8753 112 8758
subst 8728 8730 8687 8750 8759
refl 8723
law 8761
subst 8727 8722 8687 8760 8762
+ 8704 1
+ 988 8751
= 8764 8765
* 17 696
+ 8767 5
+ 8768 1
+ 8767 8
= 8769 8770
all 8771
spec 23 2917 1623
spec 8772 8694 8773
spec 8766 112 8774
subst 8721 8723 8688 8763 8775
refl 8716
law 8777
subst 8720 8715 8688 8776 8778
+ 8705 1
+ 8700 8764
= 8780 8781
* 17 8738
+ 8783 5
+ 8784 1
+ 8783 8
= 8785 8786
all 8787
spec 23 8683 1623
spec 8788 8695 8789
spec 8782 112 8790
subst 8714 8716 8689 8779 8791
refl 8710
law 8793
subst 8713 8709 8689 8792 8794
+ 8706 1
+ 5 8780
= 8796 8797
spec 23 1 1623
spec 22 8696 8799
spec 8798 112 8800
subst 8708 8710 8690 8795 8801
= 8662 7644
= 8661 1
+ 8682 337
+ 51 8805
* 13 8806
+ 5 17
+ 8699 259
+ 51 8809
* 8808 8810
= 8811 1
+ 8683 2917
+ 1 8813
+ 8814 8694
+ 8700 988
+ 5 8816
+ 8817 8703
= 8818 1
+ 8813 8694
+ 1 8820
+ 8816 8703
+ 5 8822
= 8823 8
+ 8816 1
+ 8700 8726
= 8825 8826
spec 8788 2917 8789
spec 8827 8694 8828
refl 8821
law 8830
subst 8824 8820 8696 8829 8831
+ 8817 1
+ 5 8825
= 8833 8834
spec 22 8813 8799
spec 8835 8694 8836
subst 8819 8821 8697 8832 8837
* 1 8806
* 5 8806
+ 8839 8840
* 5 8810
* 17 8810
+ 8842 8843
= 8844 1
+ 8814 8840
+ 8817 8843
= 8847 8833
= 8843 1
* 5 51
* 5 8805
+ 8850 8851
* 17 51
* 17 8809
+ 8853 8854
= 8855 1
+ 5 8851
+ 17 8854
= 8858 25
+ 8699 1
* 17 8860
+ 8701 70
= 8861 8862
* 112 8
+ 148 444
= 8864 8865
all 8866
spec 74 5 1623
spec 8867 8682 8868
spec 8863 337 8869
refl 8857
law 8871
subst 8859 8851 8693 8870 8872
+ 1 8854
= 8855 8874
refl 8852
law 8876
subst 8875 8850 5 3522 8877
subst 8856 8857 8694 8873 8878
* 17 372
+ 8853 70
= 8880 8881
spec 8867 51 8868
spec 8882 8805 8883
subst 8849 8852 8694 8879 8884
refl 8846
law 8886
subst 8848 8840 8694 8885 8887
+ 1 8843
= 8844 8889
= 8842 1
* 1 8805
+ 52 8892
* 5 8809
+ 8850 8894
= 8895 1
+ 1 8892
+ 5 8894
= 8898 8
* 5 8860
+ 8700 59
= 8900 8901
spec 74 1 1623
spec 73 8682 8903
spec 8902 337 8904
refl 8897
law 8906
subst 8899 8892 8813 8905 8907
+ 1 8894
= 8895 8909
spec 53 1 1623
refl 8893
law 8912
subst 8910 52 1 8911 8913
subst 8896 8897 8814 8908 8914
* 5 372
+ 8850 59
= 8916 8917
spec 73 51 8903
spec 8918 8805 8919
subst 8891 8893 8814 8915 8920
refl 8841
law 8922
subst 8890 8839 8814 8921 8923
subst 8845 8846 8815 8888 8924
* 8808 1
+ 59 70
= 8926 8927
spec 80 1 1623
spec 79 5 8929
spec 8928 8806 8930
subst 8812 8841 8815 8925 8931
subst 8812 8815 8697 8838 8932
* 13 6875
* 8808 6906
= 8935 8926
= 6906 1
+ 8805 51
+ 8809 51
= 8939 1
+ 51 337
+ 8682 8941
+ 8699 372
+ 51 8860
= 8943 8944
+ 8738 8
+ 8738 1
+ 5 8947
= 8946 8948
all 8949
spec 34 8682 1623
spec 8950 51 8951
spec 8945 337 8952
+ 8682 3860
+ 259 51
+ 8699 8955
= 8956 8860
+ 1 259
= 1328 8958
spec 15 337 1623
spec 8959 51 8960
refl 8954
law 8962
subst 8957 3860 8941 8961 8963
+ 8809 1
+ 8699 1328
= 8965 8966
+ 8738 5
+ 8968 1
= 8969 8946
all 8970
spec 23 8682 1623
spec 8971 337 8972
spec 8967 51 8973
subst 8940 8954 8942 8964 8974
subst 8940 8942 8806 8953 8975
s 8805
= 1 8939
+ 8805 0
s 8979
+ 8809 0
s 8981
= 8982 193
add0 8805
law 8984
refl 8980
law 8986
subst 8983 8979 8805 8985 8987
addS 8805 0
law 8989
subst 8940 8980 8977 8988 8990
refl 8938
law 8992
subst 8978 8938 8977 8991 8993
= 6906 193
= 6905 1
* 3846 337
* 8941 259
= 8998 1
+ 337 8682
spec 8959 8682 8960
+ 8339 8682
* 51 259
+ 9003 8699
+ 1 8699
= 9004 9005
spec 56 337 1623
refl 9002
law 9008
subst 9006 8339 337 9007 9009
* 8941 1
+ 55 2982
= 9011 9012
+ 51 5
* 9014 1
+ 55 59
= 9015 9016
all 9017
spec 80 51 1623
spec 9018 127 9019
spec 9013 337 9020
subst 8999 9002 9000 9010 9021
subst 8999 9000 8805 9001 9022
= 6905 2032
= 736 1
= 1 3860
= 3860 1
+ 127 0
s 9028
= 3433 193
add0 127
law 9031
refl 9029
law 9033
subst 9030 9028 127 9032 9034
addS 127 0
law 9036
subst 9027 9029 305 9035 9037
refl 3858
law 9039
subst 9026 3858 305 9038 9040
subst 9025 3858 3846 3863 9041
refl 6874
law 9043
subst 9024 305 3846 9042 9044
subst 8996 8997 8805 9023 9045
refl 6875
law 9047
subst 8995 6874 8805 9046 9048
subst 8937 8977 8938 8994 9049
subst 8937 8938 8806 8976 9050
refl 8934
law 9052
subst 8936 6875 8806 9051 9053
= 8661 6911
spec 8187 1 8188
refl 8657
law 9057
subst 9055 8 13 9056 9058
subst 8804 8934 8807 9054 9059
subst 8804 8807 8697 8933 9060
refl 8658
law 9062
subst 8803 8657 8697 9061 9063
subst 8692 8698 8690 8802 9064
subst 8691 8658 8690 9065 9063
+ 8687 8814
+ 4339 127
+ 8701 9068
+ 17 9069
+ 9070 8817
= 9071 1
+ 2917 8686
+ 8683 9073
+ 1 9074
+ 5 9075
+ 988 9069
+ 8700 9077
+ 5 9078
+ 17 9079
= 9080 1
+ 5 9074
+ 1 9082
+ 17 9078
+ 5 9084
= 9085 8
= 9084 1
+ 5 9073
+ 8683 9088
+ 17 9077
+ 8700 9090
= 9091 8719
+ 17 8726
+ 988 25
= 9093 9094
+ 5 113
= 8754 9096
all 9097
spec 34 5 1623
spec 9098 2917 9099
spec 9095 8686 9100
refl 9089
law 9102
subst 9092 9088 8688 9101 9103
+ 17 8719
+ 8700 25
= 9105 9106
spec 9098 8683 9099
spec 9107 9073 9108
subst 9087 9089 8689 9104 9109
refl 9083
law 9111
subst 9086 9082 8689 9110 9112
spec 9098 1 9099
spec 32 9074 9114
subst 9081 9083 8690 9113 9115
+ 8686 8814
+ 5 9117
+ 9069 8817
+ 17 9119
= 9120 25
= 9119 1
+ 2917 8685
+ 8683 9123
+ 1 9124
+ 8684 9125
+ 988 9068
+ 8700 9127
+ 5 9128
+ 8701 9129
= 9130 1
+ 8684 9124
+ 1 9132
+ 8701 9128
+ 5 9134
= 9135 8
= 9134 1
+ 8684 9123
+ 8683 9138
+ 8701 9127
+ 8700 9140
= 9141 8719
+ 8701 8726
+ 8701 1
+ 988 9144
= 9143 9145
+ 8739 1
+ 5 9147
= 8742 9148
all 9149
spec 34 8684 1623
spec 9150 2917 9151
spec 9146 8685 9152
refl 9139
law 9154
subst 9142 9138 9073 9153 9155
+ 8701 8719
+ 8700 9144
= 9157 9158
spec 9150 8683 9151
spec 9159 9123 9160
subst 9137 9139 9074 9156 9161
refl 9133
law 9163
subst 9136 9132 9074 9162 9164
+ 8701 8
+ 5 9144
= 9166 9167
spec 9150 1 9151
spec 9168 9124 9169
subst 9131 9133 9075 9165 9170
+ 8685 8814
+ 8684 9172
+ 9068 8817
+ 8701 9174
= 9175 9144
= 9174 1
+ 2917 112
+ 8683 9178
+ 1 9179
+ 338 9180
+ 988 127
+ 8700 9182
+ 5 9183
+ 4339 9184
= 9185 1
+ 338 9179
+ 1 9187
+ 4339 9183
+ 5 9189
= 9190 8
= 9189 1
+ 338 9178
+ 8683 9193
+ 4339 9182
+ 8700 9195
= 9196 8719
+ 4339 8726
+ 988 8735
= 9198 9199
+ 5104 8
+ 5104 1
+ 5 9202
= 9201 9203
all 9204
spec 34 338 1623
spec 9205 2917 9206
spec 9200 112 9207
refl 9194
law 9209
subst 9197 9193 9123 9208 9210
+ 4339 8719
+ 8700 8735
= 9212 9213
spec 9205 8683 9206
spec 9214 9178 9215
subst 9192 9194 9124 9211 9216
refl 9188
law 9218
subst 9191 9187 9124 9217 9219
+ 4339 8
+ 5 8735
= 9221 9222
spec 9205 1 9206
spec 9223 9179 9224
subst 9186 9188 9125 9220 9225
+ 112 8814
+ 338 9227
+ 127 8817
+ 4339 9229
= 9230 8735
= 9229 1
+ 112 8813
+ 1 9233
+ 127 8816
+ 5 9235
= 9236 8
= 9235 1
+ 112 2917
+ 8683 9239
+ 127 988
+ 8700 9241
= 9242 8719
= 128 7644
spec 15 112 1623
spec 9244 2917 9245
refl 9240
law 9247
subst 9243 9239 9178 9246 9248
+ 127 8719
+ 8700 128
= 9250 9251
+ 337 8
+ 5 1276
= 9253 9254
all 9255
spec 34 112 1623
spec 9256 8683 9257
spec 9252 2917 9258
subst 9238 9240 9179 9249 9259
refl 9234
law 9261
subst 9237 9233 9179 9260 9262
spec 9256 1 9257
spec 3853 8813 9264
subst 9232 9234 9180 9263 9265
refl 9228
law 9267
subst 9231 9227 9180 9266 9268
+ 9068 1
+ 4339 128
= 9270 9271
+ 5104 5
+ 9273 1
= 9274 9201
all 9275
spec 23 338 1623
spec 9276 112 9277
spec 9272 8814 9278
subst 9177 9228 9181 9269 9279
subst 9177 9181 9125 9226 9280
refl 9173
law 9282
subst 9176 9172 9125 9281 9283
+ 9069 1
+ 8701 9270
= 9285 9286
spec 8744 8685 8745
spec 9287 8814 9288
subst 9122 9173 9126 9284 9289
subst 9122 9126 9075 9171 9290
refl 9118
law 9292
subst 9121 9117 9075 9291 9293
+ 9070 1
+ 17 9285
= 9295 9296
spec 8756 8686 8757
spec 9297 8814 9298
subst 9072 9118 9076 9294 9299
subst 9072 9076 8690 9116 9300
+ 8687 7470
+ 9070 8674
= 9303 9295
= 8674 1
* 8806 1
* 8810 5
= 9307 1
* 8805 1
+ 55 9309
* 8809 5
+ 244 9311
= 9312 1
+ 1 9309
+ 5 9311
= 9315 8
= 9311 1
* 8682 1
+ 9318 2982
* 8699 5
* 259 5
+ 9320 9321
= 9322 1
+ 8683 2982
+ 8700 9321
= 9325 8719
* 259 1
= 9327 2032
spec 66 337 1623
spec 9328 1 9329
refl 9324
law 9331
subst 9326 2982 2917 9330 9332
+ 1 9321
= 9322 9334
= 9320 1
* 127 2917
* 337 988
= 9338 1
* 2894 337
* 338 1
* 5 2982
= 9341 9342
spec 85 127 3719
spec 9343 337 9344
* 2977 337
* 3733 259
= 9347 2032
= 2982 2917
spec 66 127 1623
spec 9349 1 9350
refl 9346
law 9352
subst 9348 2977 2894 9351 9353
= 1 9347
* 9321 1
* 259 59
= 9356 9357
all 9358
spec 86 127 1623
spec 9359 1 9360
spec 3736 337 9361
subst 9355 9346 9337 9362 9353
subst 9339 9346 9340 9354 9363
subst 9339 9340 8683 9345 9364
* 127 2982
* 337 9321
= 9367 2982
refl 9366
law 9369
subst 9368 2982 2917 9330 9370
* 8699 1
* 337 9327
= 9372 9373
spec 9359 337 9360
spec 9374 1 9375
subst 9336 9366 9337 9371 9376
subst 9336 9337 8683 9365 9377
refl 9319
law 9379
subst 9335 9318 8683 9378 9380
subst 9323 9324 8813 9333 9381
* 8809 1
+ 9372 9327
= 9383 9384
* 8968 1
* 8738 1
+ 9387 59
= 9386 9388
all 9389
spec 80 8682 1623
spec 9390 337 9391
spec 9385 1 9392
subst 9317 9319 8813 9382 9393
refl 9314
law 9395
subst 9316 9309 8813 9394 9396
+ 1 9311
= 9312 9398
spec 56 1 1623
refl 9310
law 9401
subst 9399 55 1 9400 9402
subst 9313 9314 8814 9397 9403
* 8810 1
+ 55 9383
= 9405 9406
spec 9018 8805 9019
spec 9407 1 9408
subst 9308 9310 8814 9404 9409
= 8674 64
subst 9411 6875 8806 9051 8677
subst 9305 9306 8814 9410 9412
refl 9302
law 9414
subst 9304 7470 8814 9413 9415
+ 1 8674
= 8680 9417
= 8671 1
= 8671 7644
= 8670 1
= 8670 70
refl 8664
law 9423
subst 9422 6875 8806 9051 9424
subst 9421 8840 8694 8885 9425
refl 8665
law 9427
subst 9420 8664 8694 9426 9428
subst 9419 8722 8687 8760 9429
+ 8665 7470
refl 9431
law 9432
subst 9418 8665 8687 9430 9433
subst 8681 9302 9067 9416 9434
subst 8681 9067 8690 9301 9435
subst 8681 8690 8658 9066 9436
subst 8673 7470 17 8679 9437
subst 8663 8665 259 8669 9438
mp 8659 8660 9439
intro 9440
mp 8656 1623 9441
intro 9442
gen 9443
mp 8650 1623 9444
intro 9445
dne 9446
mp 8647 1623 9447
intro 9448
gen 9449
mp 643 8642 9450
intro 9451
dne 9452
mp 657 8636 9453
intro 9454
intro 9455
intro 9456
gen 9457
gen 9458
gen 9459
gen 9460
gen 9461
mp 667 8629 9462
intro 9463
+ 3429 17
* 307 9465
+ 112 9466
= 9467 1
* 5 112
* 1 9469
* 17 112
* 1 9471
* 112 112
* 17 9473
* 1 9474
+ 17 9471
+ 5 9476
+ 9475 9477
+ 9472 9478
+ 9470 9479
+ 64 9480
* 5 9465
+ 9482 112
* 9483 305
+ 9484 17
= 1 9485
= 9485 1
+ 9475 9476
+ 9472 9488
+ 9470 9489
+ 64 9490
+ 9491 5
* 5 17
* 5 5243
* 112 127
* 5 9495
* 127 127
* 112 9497
* 5 9498
+ 112 9495
+ 9499 9500
+ 9496 9501
+ 9494 9502
+ 9493 9503
+ 9504 17
= 9505 1
+ 9490 5
+ 64 9507
+ 9503 17
+ 9493 9509
+ 9493 1
= 9510 9511
= 9509 1
+ 9489 5
+ 9470 9514
+ 9502 17
+ 9494 9516
+ 9494 1
= 9517 9518
= 9516 1
+ 9488 5
+ 9472 9521
+ 9501 17
+ 9496 9523
+ 9496 1
= 9524 9525
= 9523 1
+ 9476 5
+ 9475 9528
+ 9500 17
+ 9499 9530
+ 9499 1
= 9531 9532
= 9530 1
+ 5 9471
+ 17 9535
+ 112 25
+ 17 113
= 9537 9538
spec 3854 5 3855
spec 9539 9471 9540
+ 9471 5
+ 17 9542
+ 9495 17
+ 112 9544
= 9545 113
+ 9495 1
+ 1 9495
= 9547 9548
spec 15 9471 1623
spec 9549 5 9550
refl 9543
law 9552
subst 9546 9542 9535 9551 9553
+ 9500 1
+ 112 9547
= 9555 9556
spec 3873 9471 3874
spec 9557 5 9558
subst 9534 9543 9536 9554 9559
subst 9534 9536 9477 9541 9560
refl 9529
law 9562
subst 9533 9528 9477 9561 9563
+ 9501 1
+ 9499 9555
= 9565 9566
* 337 337
* 127 9568
* 17 9569
+ 9570 5
+ 9571 1
+ 9570 8
= 9572 9573
all 9574
spec 23 9475 1623
spec 9575 9476 9576
spec 9567 5 9577
subst 9527 9529 9478 9564 9578
refl 9522
law 9580
subst 9526 9521 9478 9579 9581
+ 9502 1
+ 9496 9565
= 9583 9584
* 17 8682
+ 9586 5
+ 9587 1
+ 9586 8
= 9588 9589
all 9590
spec 23 9472 1623
spec 9591 9488 9592
spec 9585 5 9593
subst 9520 9522 9479 9582 9594
refl 9515
law 9596
subst 9519 9514 9479 9595 9597
+ 9503 1
+ 9494 9583
= 9599 9600
* 17 948
+ 9602 5
+ 9603 1
+ 9602 8
= 9604 9605
all 9606
spec 23 9470 1623
spec 9607 9489 9608
spec 9601 5 9609
subst 9513 9515 9480 9598 9610
refl 9508
law 9612
subst 9512 9507 9480 9611 9613
+ 9504 1
+ 9493 9599
= 9615 9616
+ 9542 1
+ 9471 8
= 9618 9619
all 9620
spec 23 64 1623
spec 9621 9490 9622
spec 9617 5 9623
subst 9506 9508 9481 9614 9624
= 9485 42
= 9484 1
+ 9472 17
+ 64 9628
* 9629 3790
+ 9496 112
+ 9493 9631
* 9632 3846
= 9633 1
+ 64 9470
+ 9635 9489
+ 9493 9494
+ 9637 1
+ 9493 9518
= 9638 9639
spec 9621 9470 9622
spec 9640 9489 9641
* 64 3790
* 9628 3790
+ 9643 9644
* 9493 3846
* 9631 3846
+ 9646 9647
= 9648 1
+ 9635 9644
+ 9637 9647
= 9651 9638
= 9647 1
+ 9472 9475
+ 9654 9476
+ 9496 9499
+ 9656 1
+ 9496 9532
= 9657 9658
spec 9591 9475 9592
spec 9659 9476 9660
* 9472 3790
* 17 3790
+ 9662 9663
* 9496 3846
* 112 3846
+ 9665 9666
= 9667 1
+ 9654 9663
+ 9656 9666
= 9670 9657
= 9666 1
+ 8853 9471
* 112 51
+ 9674 9495
= 9675 9548
spec 53 17 1623
refl 9673
law 9678
subst 9676 8853 17 9677 9679
* 112 372
+ 9674 444
= 9681 9682
* 127 8
+ 3066 2977
= 9684 9685
all 9686
spec 74 17 1623
spec 9687 51 9688
spec 9683 112 9689
subst 9672 9673 9476 9680 9690
refl 9669
law 9692
subst 9671 9663 9476 9691 9693
+ 1 9666
= 9667 9695
= 9665 1
* 9472 51
* 9472 112
+ 9698 9699
* 9496 51
* 9496 127
+ 9701 9702
= 9703 1
+ 9472 9699
+ 9496 9702
= 9706 9525
= 9702 1
* 9471 112
* 1 9709
* 9495 127
* 5 9711
= 9712 59
* 9495 1
* 112 2977
= 9714 9715
all 3732
spec 86 17 1623
spec 9717 112 9718
spec 9716 112 9719
refl 9710
law 9721
subst 9713 9709 9474 9720 9722
* 9496 1
* 5 9714
= 9724 9725
spec 85 9471 3719
spec 9726 112 9727
subst 9708 9710 9475 9723 9728
refl 9705
law 9730
subst 9707 9699 9475 9729 9731
+ 1 9702
= 9703 9733
spec 53 9472 1623
refl 9700
law 9736
subst 9734 9698 9472 9735 9737
subst 9704 9705 9654 9732 9738
* 9496 372
+ 9701 9724
= 9740 9741
* 9586 8
* 9586 5
* 9586 1
+ 9744 9745
= 9743 9746
all 9747
spec 74 9472 1623
spec 9748 51 9749
spec 9742 112 9750
subst 9697 9700 9654 9739 9751
refl 9664
law 9753
subst 9696 9662 9654 9752 9754
subst 9668 9669 9655 9694 9755
* 9631 1
+ 9724 444
= 9757 9758
* 9587 1
+ 9745 59
= 9760 9761
all 9762
spec 80 9472 1623
spec 9763 17 9764
spec 9759 3790 9765
subst 9653 9664 9655 9756 9766
subst 9653 9655 9489 9661 9767
refl 9650
law 9769
subst 9652 9644 9489 9768 9770
+ 1 9647
= 9648 9772
= 9646 1
* 64 51
* 64 112
+ 9775 9776
* 9493 51
* 9493 127
+ 9778 9779
= 9780 1
+ 64 9776
+ 9493 9779
= 9783 9511
* 9493 1
* 5 70
= 9785 9786
spec 85 5 3719
spec 9787 112 9788
refl 9782
law 9790
subst 9784 9776 9470 9789 9791
+ 1 9779
= 9780 9793
spec 53 64 1623
refl 9777
law 9796
subst 9794 9775 64 9795 9797
subst 9781 9782 9635 9792 9798
* 9493 372
+ 9778 9785
= 9800 9801
* 9471 8
* 9471 5
* 9471 1
+ 9804 9805
= 9803 9806
all 9807
spec 74 64 1623
spec 9808 51 9809
spec 9802 112 9810
subst 9774 9777 9635 9799 9811
refl 9645
law 9813
subst 9773 9643 9635 9812 9814
subst 9649 9650 9636 9771 9815
* 9632 1
+ 9785 9757
= 9817 9818
* 9542 1
+ 9805 59
= 9820 9821
all 9822
spec 80 64 1623
spec 9823 9628 9824
spec 9819 3790 9825
subst 9634 9645 9636 9816 9826
subst 9634 9636 9491 9642 9827
* 9629 303
* 9632 305
= 9830 9817
= 305 1
spec 9244 51 9245
= 1 3858
= 3858 1
= 9029 193
add0 112
law 9837
refl 3825
law 9839
subst 9836 3555 112 9838 9840
addS 112 0
law 9842
subst 9835 3825 303 9841 9843
refl 3821
law 9845
subst 9834 3821 303 9844 9846
subst 9832 3821 3790 9833 9847
refl 9829
law 9849
subst 9831 303 3790 9848 9850
* 1 305
= 9484 9852
= 9483 1
+ 64 9472
+ 9855 17
+ 9493 9496
+ 9857 1
+ 9493 9525
= 9858 9859
spec 9621 9472 9622
spec 9860 17 9861
= 9483 3817
= 9482 1
* 1 9535
* 5 25
+ 9493 59
= 9866 9867
spec 73 5 8903
spec 9868 9471 9869
= 9482 59
= 9465 1
= 9465 42
spec 3723 17 3724
refl 623
law 9875
subst 9873 531 9471 9874 9876
subst 9872 9542 9535 9551 9877
refl 626
law 9879
subst 9871 623 9535 9878 9880
subst 9864 9865 9855 9870 9881
refl 627
law 9883
subst 9863 626 9855 9882 9884
subst 9854 9856 9629 9862 9885
refl 628
law 9887
subst 9853 627 9629 9886 9888
subst 9627 9829 9630 9851 9889
subst 9627 9630 9491 9828 9890
refl 629
law 9892
subst 9626 628 9491 9891 9893
subst 9487 9492 9481 9625 9894
subst 9486 629 9481 9895 9893
+ 9475 9535
+ 9472 9897
+ 9470 9898
+ 64 9899
+ 17 9900
+ 17 9495
+ 9499 9902
+ 9496 9903
+ 9494 9904
+ 9493 9905
+ 112 9906
= 9907 1
+ 17 9899
+ 64 9909
+ 112 9905
+ 9493 9911
= 9912 9511
= 9911 1
+ 17 9898
+ 9470 9915
+ 112 9904
+ 9494 9917
= 9918 9518
= 9917 1
+ 17 9897
+ 9472 9921
+ 112 9903
+ 9496 9923
= 9924 9525
= 9923 1
+ 9475 9536
+ 112 9902
+ 9499 9928
= 9929 9532
refl 9927
law 9931
subst 9930 9536 9477 9541 9932
+ 112 9532
+ 9499 113
= 9934 9935
spec 3854 9475 3855
spec 9936 9535 9937
subst 9926 9927 9478 9933 9938
refl 9922
law 9940
subst 9925 9921 9478 9939 9941
+ 112 9525
+ 9496 113
= 9943 9944
spec 3854 9472 3855
spec 9945 9897 9946
subst 9920 9922 9479 9942 9947
refl 9916
law 9949
subst 9919 9915 9479 9948 9950
+ 112 9518
+ 9494 113
= 9952 9953
spec 3854 9470 3855
spec 9954 9898 9955
subst 9914 9916 9480 9951 9956
refl 9910
law 9958
subst 9913 9909 9480 9957 9959
+ 112 9511
+ 9493 113
= 9961 9962
spec 3854 64 3855
spec 9963 9899 9964
subst 9908 9910 9481 9960 9965
= 9467 113
= 9466 1
+ 1 1109
+ 51 9969
* 9970 9535
+ 5 3715
+ 51 9972
* 9973 9902
= 9974 1
+ 9470 9654
+ 64 9976
+ 9535 9977
+ 9494 9656
+ 9493 9979
+ 9902 9980
= 9981 1
+ 9475 9471
+ 9472 9983
+ 9470 9984
+ 64 9985
+ 5 9986
+ 9499 9495
+ 9496 9988
+ 9494 9989
+ 9493 9990
+ 17 9991
= 9992 1
+ 5 9985
+ 64 9994
+ 17 9990
+ 9493 9996
= 9997 9511
= 9996 1
+ 5 9984
+ 9470 10000
+ 17 9989
+ 9494 10002
= 10003 9518
= 10002 1
+ 5 9983
+ 9472 10006
+ 17 9988
+ 9496 10008
= 10009 9525
+ 17 9532
+ 9499 25
= 10011 10012
spec 9098 9475 9099
spec 10013 9471 10014
refl 10007
law 10016
subst 10010 10006 9897 10015 10017
+ 17 9525
+ 9496 25
= 10019 10020
spec 9098 9472 9099
spec 10021 9983 10022
subst 10005 10007 9898 10018 10023
refl 10001
law 10025
subst 10004 10000 9898 10024 10026
+ 17 9518
+ 9494 25
= 10028 10029
spec 9098 9470 9099
spec 10030 9984 10031
subst 9999 10001 9899 10027 10032
refl 9995
law 10034
subst 9998 9994 9899 10033 10035
+ 17 9511
+ 9493 25
= 10037 10038
spec 9098 64 9099
spec 10039 9985 10040
subst 9993 9995 9900 10036 10041
+ 9471 9977
+ 5 10043
+ 9495 9980
+ 17 10045
= 10046 25
= 10045 1
+ 9471 9976
+ 64 10049
+ 9495 9979
+ 9493 10051
= 10052 9511
= 10051 1
+ 9471 9654
+ 9470 10055
+ 9495 9656
+ 9494 10057
= 10058 9518
= 10057 1
+ 9471 9475
+ 9472 10061
+ 9495 9499
+ 9496 10063
= 10064 9525
spec 9549 9475 9550
refl 10062
law 10067
subst 10065 10061 9983 10066 10068
+ 9495 9525
+ 9496 9547
= 10070 10071
+ 8682 8
+ 8682 1
+ 5 10074
= 10073 10075
all 10076
spec 34 9471 1623
spec 10077 9472 10078
spec 10072 9475 10079
subst 10060 10062 9984 10069 10080
refl 10056
law 10082
subst 10059 10055 9984 10081 10083
+ 9495 9518
+ 9494 9547
= 10085 10086
spec 10077 9470 10078
spec 10087 9654 10088
subst 10054 10056 9985 10084 10089
refl 10050
law 10091
subst 10053 10049 9985 10090 10092
+ 9495 9511
+ 9493 9547
= 10094 10095
spec 10077 64 10078
spec 10096 9976 10097
subst 10048 10050 9986 10093 10098
refl 10044
law 10100
subst 10047 10043 9986 10099 10101
+ 9902 1
+ 17 9547
= 10103 10104
spec 8756 9471 8757
spec 10105 9977 10106
subst 9982 10044 9987 10102 10107
subst 9982 9987 9900 10042 10108
* 51 9535
* 9969 9535
+ 10110 10111
* 51 9902
* 9972 9902
+ 10113 10114
= 10115 1
+ 9535 10111
+ 9902 10114
= 10118 10103
= 10114 1
+ 9470 9475
+ 9855 10121
+ 9494 9499
+ 9857 10123
= 10124 1
+ 9472 10121
+ 64 10126
+ 9496 10123
+ 9493 10128
= 10129 9511
+ 9496 9518
+ 9494 9525
= 10131 10132
+ 9586 1
+ 5 10134
= 9589 10135
all 10136
spec 34 9472 1623
spec 10137 9470 10138
spec 10133 9475 10139
refl 10127
law 10141
subst 10130 10126 9976 10140 10142
spec 9860 10121 9861
subst 10125 10127 9977 10143 10144
* 1109 9535
+ 9865 10146
* 5 9902
* 3715 9902
+ 10148 10149
= 10150 1
+ 9855 10146
+ 9857 10149
= 10153 9858
= 10149 1
* 1109 5
* 1109 9471
+ 10156 10157
* 3715 17
* 3715 9495
+ 10159 10160
= 10161 1
+ 9470 10157
+ 9494 10160
= 10164 9518
= 10160 1
* 112 9471
* 1 10167
* 127 9495
* 5 10169
= 10170 59
= 10169 1
* 531 112
* 3429 127
= 10174 2894
refl 10173
law 10176
subst 10175 531 9471 9874 10177
= 1 10174
* 3429 1
* 127 444
= 10180 10181
spec 3737 17 3738
spec 10182 112 10183
subst 10179 10173 10167 10184 10177
subst 10172 10173 9709 10178 10185
subst 10172 9709 9474 9720 10186
refl 10168
law 10188
subst 10171 10167 9474 10187 10189
spec 3718 9471 3720
subst 10166 10168 9475 10190 10191
refl 10163
law 10193
subst 10165 10157 9475 10192 10194
+ 1 10160
= 10161 10196
= 10159 1
* 1 148
* 5 146
= 10200 59
spec 3723 5 3724
refl 10199
law 10203
subst 10201 148 9469 10202 10204
spec 3718 5 3720
subst 10198 10199 9470 10205 10206
refl 10158
law 10208
subst 10197 10156 9470 10207 10209
subst 10162 10163 10121 10195 10210
* 3715 25
+ 10159 3716
= 10212 10213
* 17 337
* 10215 8
* 10215 5
* 10215 1
+ 10217 10218
= 10216 10219
all 10220
spec 74 1109 1623
spec 10221 5 10222
spec 10214 9471 10223
subst 10155 10158 10121 10211 10224
refl 10152
law 10226
subst 10154 10146 10121 10225 10227
+ 1 10149
= 10150 10229
refl 10147
law 10231
subst 10230 9865 9855 9870 10232
subst 10151 10152 10122 10228 10233
* 9972 1
+ 59 3716
= 10235 10236
spec 79 1109 8929
spec 10237 9535 10238
subst 10120 10147 10122 10234 10239
subst 10120 10122 9977 10145 10240
refl 10117
law 10242
subst 10119 10111 9977 10241 10243
+ 1 10114
= 10115 10245
= 10113 1
* 51 9471
+ 244 10248
* 51 9495
+ 4551 10250
= 10251 1
+ 5 10248
+ 17 10250
= 10254 25
spec 56 9471 1623
refl 10253
law 10257
subst 10255 10248 9471 10256 10258
+ 1 10250
= 10251 10260
spec 56 5 1623
refl 10249
law 10263
subst 10261 244 5 10262 10264
subst 10252 10253 9535 10259 10265
* 51 25
+ 4551 55
= 10267 10268
* 51 8
+ 244 55
= 10270 10271
all 10272
spec 74 51 1623
spec 10273 5 10274
spec 10269 9471 10275
subst 10247 10249 9535 10266 10276
refl 10112
law 10278
subst 10246 10110 9535 10277 10279
subst 10116 10117 9978 10244 10280
* 9973 1
+ 55 10235
= 10282 10283
spec 9018 9969 9019
spec 10284 9535 10285
subst 9975 10112 9978 10281 10286
subst 9975 9978 9900 10109 10287
* 9970 623
* 9973 9465
= 10290 10282
refl 10289
law 10292
subst 10291 623 9535 9878 10293
* 1 9465
= 9466 10295
= 307 1
+ 9969 51
+ 9972 51
= 10299 1
+ 51 1109
+ 1 10301
+ 5 372
+ 51 8
= 10303 10304
spec 34 1 1623
spec 33 51 10306
spec 10305 1109 10307
+ 1109 51
+ 1 10309
+ 3715 51
+ 5 10311
= 10312 8
+ 3715 1
+ 1 3715
= 10314 10315
spec 15 1109 1623
spec 10316 51 10317
refl 10310
law 10319
subst 10313 10309 10301 10318 10320
+ 9972 1
+ 5 10314
= 10322 10323
spec 22 1109 8799
spec 10324 51 10325
subst 10300 10310 10302 10321 10326
subst 10300 10302 9970 10308 10327
s 9969
= 1 10299
+ 9969 0
s 10331
+ 9972 0
s 10333
= 10334 193
add0 9969
law 10336
refl 10332
law 10338
subst 10335 10331 9969 10337 10339
addS 9969 0
law 10341
subst 10300 10332 10329 10340 10342
refl 10298
law 10344
subst 10330 10298 10329 10343 10345
= 307 193
= 306 1
* 3790 1
* 3846 5
= 10350 1
+ 55 444
+ 244 3066
= 10353 1
+ 1 444
+ 5 3066
= 10356 8
refl 10355
law 10358
subst 10357 444 1109 3725 10359
+ 1 3066
= 10353 10361
refl 10352
law 10363
subst 10362 55 1 9400 10364
subst 10354 10355 9969 10360 10365
* 3846 1
+ 55 2977
= 10367 10368
spec 9018 112 9019
spec 10369 1 10370
subst 10351 10352 9969 10366 10371
= 306 64
refl 486
law 10374
subst 10373 303 3790 9848 10375
subst 10348 10349 9969 10372 10376
refl 622
law 10378
subst 10347 486 9969 10377 10379
subst 10297 10329 10298 10346 10380
subst 10297 10298 9970 10328 10381
refl 624
law 10383
subst 10296 622 9970 10382 10384
subst 9968 10289 9971 10294 10385
subst 9968 9971 9900 10288 10386
refl 625
law 10388
subst 9967 624 9900 10387 10389
subst 9468 9901 9481 9966 10390
subst 9468 9481 629 9896 10391
gen 10392
gen 10393
gen 10394
gen 10395
mp 634 9464 10396
intro 10397
imp 601 8214
all 10399
imp 10400 89
all 10401
imp 10402 89
imp 204 10403
all 10404
spec 10404 1 1623
spec 92 1 1623
mp 92 10406 10407
intro 10408
imp 485 8214
all 10410
imp 10411 89
all 10412
imp 10413 89
imp 219 10414
imp 10404 10415
all 10416
= 7 0
imp 10418 89
all 10419
imp 10420 89
imp 10421 612
all 10422
imp 10423 89
all 10424
imp 10425 89
imp 97 10426
ind 10404
* 6 112
s 10429
* 10430 1
* 265 0
s 10432
= 10431 10433
imp 10434 89
all 10435
imp 10436 89
imp 10421 10437
all 10438
spec 10424 0 1623
imp 97 186
imp 395 10441
spec 1663 0 1664
spec 10442 1 10443
mp 10421 10444 1623
spec 97 1 1623
mp 97 10445 10446
mp 180 1646 10447
intro 10448
dne 10449
intro 10450
gen 10451
mp 10439 10440 10452
intro 10453
intro 10454
mp 10427 10428 10455
spec 7429 5 7430
mp 102 10457 7432
mp 219 10458 1623
mp 204 1623 10459
= 7 305
imp 10461 89
all 10462
imp 10463 89
* 6906 17
s 10465
= 8224 10466
imp 10467 89
all 10468
imp 10469 89
imp 10464 10470
all 10471
imp 10472 89
all 10473
imp 10474 89
* 562 5
= 10476 8428
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
all 10481
= 113 112
imp 10483 89
all 10484
imp 10485 89
* 691 5
= 10487 8439
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
all 10492
imp 10493 89
imp 336 10494
imp 8367 10495
imp 6904 10496
imp 1262 10497
imp 6463 6954
imp 376 10499
all 10500
* 838 5
s 8464
= 10502 10503
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
imp 219 10510
imp 7035 10511
imp 10501 10512
imp 6950 10513
all 10514
= 59 843
imp 10516 89
all 10517
imp 10518 89
imp 546 10519
imp 376 10520
all 10521
* 871 5
* 6184 1
s 10524
= 10523 10525
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
imp 219 10532
imp 557 10533
imp 10522 10534
imp 2102 10535
all 10536
all 10537
spec 578 112 1623
spec 10538 17 10539
spec 10515 17 10540
spec 10498 5 10541
mp 542 10542 1623
mp 553 10543 1623
spec 92 17 1623
mp 10486 10544 10545
mp 892 10546 1623
= 7 736
imp 10548 89
all 10549
imp 10550 89
* 8569 17
s 10552
= 8597 10553
imp 10554 89
all 10555
imp 10556 89
imp 10551 10557
all 10558
imp 10559 89
all 10560
imp 10561 89
= 7 940
imp 10563 89
all 10564
imp 10565 89
* 7179 1
* 7210 17
s 10568
= 10567 10569
imp 10570 89
all 10571
imp 10572 89
imp 10566 10573
all 10574
imp 10575 89
all 10576
imp 10577 89
* 127 10553
+ 10579 17
* 8569 10580
s 10581
= 8597 10582
imp 10583 89
all 10584
imp 10585 89
imp 10551 10586
all 10587
* 17 8428
+ 10589 1
spec 10576 10590 1623
* 871 1
= 10592 5
imp 10593 89
all 10594
imp 10595 89
s 8674
* 8273 10597
* 112 10597
+ 10599 5
* 6906 10600
s 10601
= 1 10582
* 8569 1
s 10604
* 127 10605
+ 10606 1
* 8569 10607
s 10608
* 8571 10605
= 10609 10610
* 7210 1
s 10612
* 5 10613
+ 10614 1
* 7210 10615
s 10616
* 7210 5
s 10618
* 10619 10613
= 10617 10620
all 10621
spec 589 6906 1623
spec 10622 112 10623
spec 10611 5 10624
refl 10602
law 10626
subst 10603 10602 10598 10625 10627
= 1 127
imp 10629 89
* 8571 10553
= 8597 10631
imp 10632 89
all 10633
imp 10634 89
* 7210 337
s 10636
= 10592 10637
imp 10638 89
all 10639
imp 10640 89
* 10637 5
= 10592 10642
imp 10643 89
all 10644
imp 10645 89
imp 10641 10646
= 8521 17
imp 10648 89
all 10649
imp 10650 89
= 8521 69
imp 10652 89
all 10653
imp 10654 89
imp 10651 10655
all 10656
* 193 259
s 10658
spec 455 10659 1623
spec 10657 8273 10660
spec 10647 10597 10661
= 10567 10637
imp 10663 89
all 10664
imp 10665 89
imp 1327 10666
spec 10667 1 1623
spec 210 1 1623
spec 209 127 10669
spec 458 1 1623
spec 457 127 10671
mp 10551 10672 1623
mp 2402 10670 10673
mp 10630 10674 1623
mp 1426 10668 10675
mp 8601 10662 10676
mp 10635 1623 10677
intro 10678
* 7210 112
s 10680
* 10637 10681
= 10567 10682
imp 10683 89
all 10684
imp 10685 89
subst 2810 1 127 1623 2812
* 940 843
s 10688
* 10689 1
= 10690 5
imp 10691 89
all 10692
imp 10693 89
* 10597 8273
= 1 10631
* 8571 1
* 1 8571
= 10697 10698
spec 66 8273 1623
spec 10699 10597 10700
refl 10598
law 10702
subst 10696 10598 10695 10701 10703
* 6154 1
= 10705 10553
imp 10706 89
all 10707
imp 10708 89
= 10690 10681
imp 10710 89
all 10711
imp 10712 89
* 10681 5
= 10690 10714
imp 10715 89
all 10716
imp 10717 89
imp 10713 10718
* 2111 279
s 10720
* 10721 1
= 10722 17
imp 10723 89
all 10724
imp 10725 89
= 10722 69
imp 10727 89
all 10728
imp 10729 89
imp 10726 10730
all 10731
spec 455 6125 1623
spec 10732 10597 10733
spec 10719 8273 10734
* 6125 17
= 10736 10597
spec 10707 17 1623
mp 10737 10738 1623
intro 10739
mp 10709 10735 10740
subst 10694 10695 10598 10704 10741
subst 10686 127 1 10687 10742
mp 10635 1623 10743
intro 10744
mp 10630 10679 10745
intro 10746
dne 10747
subst 10596 10598 10602 10628 10748
intro 10749
gen 10750
mp 10588 10591 10751
intro 10752
mp 10578 1623 10753
intro 10754
gen 10755
mp 10479 1623 10756
intro 10757
dne 10758
mp 10562 1623 10759
intro 10760
gen 10761
mp 10482 10547 10762
intro 10763
dne 10764
mp 10475 1623 10765
intro 10766
gen 10767
mp 10402 10460 10768
intro 10769
dne 10770
intro 10771
intro 10772
gen 10773
mp 10417 10456 10774
mp 10405 10409 10775
intro 10776
intro 10777
gen 10778
gen 10779
mp 621 10398 10780
intro 10781
s 148
* 17 10783
+ 10784 5
* 112 10785
s 10786
= 10787 1
* 17 17
* 5 10789
* 1 10790
+ 5074 9493
+ 10791 10792
+ 51 10793
s 531
* 10795 10783
= 1 10796
= 10796 1
+ 51 9493
+ 51 5074
* 10799 10800
+ 51 9471
+ 51 9469
* 10802 10803
= 10804 1
+ 10791 9493
+ 10800 10806
* 5 9474
+ 10808 9471
+ 10803 10809
= 10810 1
+ 5074 10806
+ 51 10812
+ 9469 10809
+ 51 10814
= 10815 372
+ 10808 1
+ 9469 10817
+ 9469 1
+ 10808 10819
= 10818 10820
+ 5243 8
+ 5243 1
+ 5 10823
= 10822 10824
all 10825
spec 34 5074 1623
spec 10826 10791 10827
spec 10821 9493 10828
refl 10813
law 10830
subst 10816 10812 10793 10829 10831
+ 10803 1
+ 51 10819
= 10833 10834
+ 9014 1
= 10836 10304
all 10837
spec 23 51 1623
spec 10838 5074 10839
spec 10835 10806 10840
subst 10811 10813 10794 10832 10841
* 51 10800
* 9493 10800
+ 10843 10844
* 51 10803
* 9471 10803
+ 10846 10847
= 10848 1
+ 10800 10844
+ 10803 10847
= 10851 10833
= 10847 1
+ 9493 10791
+ 9471 1
+ 1 9471
= 10855 10856
spec 15 9493 1623
spec 10857 10791 10858
* 9493 5074
+ 9778 10860
* 9471 51
* 9471 9469
+ 10862 10863
= 10864 1
+ 9493 10860
+ 9471 10863
= 10867 10855
= 10863 1
* 1 10789
* 5 10870
* 5 9473
* 17 10872
= 10873 1
* 64 10789
spec 9787 10789 9788
* 59 10789
* 69 9473
* 1 9473
= 10878 10879
= 70 5074
spec 66 5 1623
spec 10881 1 10882
refl 10877
law 10884
subst 10880 59 64 10883 10885
= 1 10878
* 148 1
* 112 59
= 10888 10889
all 10890
spec 86 5 1623
spec 10891 1 10892
spec 84 10789 10893
subst 10887 10877 10871 10894 10885
subst 10874 10877 10875 10886 10895
subst 10874 10875 10791 10876 10896
* 17 5074
* 5 10898
* 112 9469
* 17 10900
= 10901 70
= 10900 1
* 5074 17
* 9469 1
* 5 444
= 10905 10906
spec 85 17 3719
spec 10907 17 10908
* 70 17
* 148 112
= 10911 1109
= 444 1109
spec 66 17 1623
spec 10913 1 10914
refl 10910
law 10916
subst 10912 70 5074 10915 10917
= 1 10911
spec 9717 1 9718
spec 10890 17 10920
subst 10919 10910 10898 10921 10917
subst 10903 10910 10904 10918 10922
subst 10903 10904 10870 10909 10923
refl 10899
law 10925
subst 10902 10898 10870 10924 10926
* 17 444
= 9805 10928
spec 10891 17 10892
spec 10929 5074 10930
subst 10869 10899 10871 10927 10931
subst 10869 10871 10791 10897 10932
refl 10866
law 10934
subst 10868 10860 10791 10933 10935
+ 1 10863
= 10864 10937
spec 53 9493 1623
refl 10861
law 10940
subst 10938 9778 9493 10939 10941
subst 10865 10866 10854 10936 10942
* 9471 372
+ 10862 9805
= 10944 10945
* 9495 8
* 9495 5
+ 10948 9714
= 10947 10949
all 10950
spec 74 9493 1623
spec 10951 51 10952
spec 10946 5074 10953
subst 10853 10861 10854 10943 10954
subst 10853 10854 10806 10859 10955
refl 10850
law 10957
subst 10852 10844 10806 10956 10958
+ 1 10847
= 10848 10960
= 10846 1
* 51 51
* 51 5074
+ 10963 10964
* 51 9469
+ 10963 10966
= 10967 1
+ 51 10964
+ 51 10966
= 10970 372
spec 56 5074 1623
refl 10969
law 10973
subst 10971 10964 5074 10972 10974
+ 1 10966
= 10967 10976
spec 56 51 1623
refl 10965
law 10979
subst 10977 10963 51 10978 10980
subst 10968 10969 10800 10975 10981
* 51 372
+ 10963 55
= 10983 10984
spec 10273 51 10274
spec 10985 5074 10986
subst 10962 10965 10800 10982 10987
refl 10845
law 10989
subst 10961 10843 10800 10988 10990
subst 10849 10850 10807 10959 10991
* 10802 1
+ 55 9805
= 10993 10994
spec 9018 9493 9019
spec 10995 10800 10996
subst 10805 10845 10807 10992 10997
subst 10805 10807 10794 10842 10998
* 10799 580
* 10802 10783
= 11001 10993
= 10783 1
+ 5074 51
+ 1 9469
= 10819 11005
spec 15 5074 1623
spec 11006 51 11007
s 5074
+ 9469 51
= 1 11010
= 11010 1
+ 5074 0
s 11013
+ 9469 0
s 11015
= 11016 193
add0 5074
law 11018
refl 11014
law 11020
subst 11017 11013 5074 11019 11021
addS 5074 0
law 11023
subst 11012 11014 11009 11022 11024
refl 11004
law 11026
subst 11011 11004 11009 11025 11027
= 10783 193
refl 580
law 11030
subst 11029 70 5074 10915 11031
subst 11003 11009 11004 11028 11032
subst 11003 11004 10800 11008 11033
refl 11000
law 11035
subst 11002 580 10800 11034 11036
* 1 10783
= 10796 11038
= 10795 1
+ 9493 51
spec 10857 51 10858
s 9493
+ 9471 51
= 1 11044
= 11044 1
+ 9493 0
s 11047
+ 9471 0
s 11049
= 11050 193
add0 9493
law 11052
refl 11048
law 11054
subst 11051 11047 9493 11053 11055
addS 9493 0
law 11057
subst 11046 11048 11043 11056 11058
refl 11041
law 11060
subst 11045 11041 11043 11059 11061
= 10795 193
spec 10913 5 10914
refl 585
law 11065
subst 11063 69 9493 11064 11066
subst 11040 11043 11041 11062 11067
subst 11040 11041 10799 11042 11068
refl 586
law 11070
subst 11039 585 10799 11069 11071
subst 10798 11000 10801 11037 11072
subst 10798 10801 10794 10999 11073
subst 10797 586 10794 11074 11071
+ 10793 51
+ 9469 9471
+ 10808 11077
+ 11078 51
= 11079 1
+ 51 10792
+ 10791 11081
+ 10808 372
+ 51 10817
= 11083 11084
* 17 9498
+ 11086 8
+ 11086 1
+ 5 11088
= 11087 11089
all 11090
spec 34 10791 1623
spec 11091 51 11092
spec 11085 10792 11093
+ 10792 51
+ 10791 11095
+ 11077 51
+ 10808 11097
= 11098 10817
= 11097 1
+ 5074 10799
+ 9469 372
= 11102 10834
spec 10826 51 10827
spec 11103 9493 11104
+ 5074 11041
+ 9469 11044
= 11107 10819
refl 11106
law 11109
subst 11108 11041 10799 11042 11110
+ 11077 1
+ 9469 10855
= 11112 11113
+ 5243 5
+ 11115 1
= 11116 10822
all 11117
spec 23 5074 1623
spec 11118 9493 11119
spec 11114 51 11120
subst 11100 11106 11101 11111 11121
subst 11100 11101 11081 11105 11122
refl 11096
law 11124
subst 11099 11095 11081 11123 11125
+ 11078 1
+ 10808 11112
= 11127 11128
+ 11086 5
+ 11130 1
= 11131 11087
all 11132
spec 23 10791 1623
spec 11133 10792 11134
spec 11129 51 11135
subst 11080 11096 11082 11126 11136
subst 11080 11082 10794 11094 11137
s 10793
= 1 11079
+ 10793 0
s 11141
+ 11078 0
s 11143
= 11144 193
add0 10793
law 11146
refl 11142
law 11148
subst 11145 11141 10793 11147 11149
addS 10793 0
law 11151
subst 11080 11142 11139 11150 11152
refl 11076
law 11154
subst 11140 11076 11139 11153 11155
= 10787 193
= 10786 1
* 1 9493
+ 11159 5
+ 1 11160
* 17 11161
* 5 9471
+ 11163 17
+ 5 11164
* 112 11165
= 11166 1
* 17 11160
+ 70 11168
* 112 11164
+ 148 11170
= 11171 1
+ 5074 11168
+ 9469 11170
= 11174 10819
= 11170 1
* 17 11159
+ 11177 69
* 112 11163
+ 11179 531
= 11180 1
+ 10791 69
+ 10808 531
= 11183 10817
refl 11182
law 11185
subst 11184 69 9493 11064 11186
+ 1 531
= 11180 11188
= 11179 1
* 17 9493
* 1 11191
* 5 10167
= 11193 59
= 10167 1
* 9493 17
spec 10929 17 10930
* 69 17
= 10173 1109
refl 11198
law 11200
subst 11199 69 9493 11064 11201
= 1 10173
* 531 1
* 112 70
= 11204 11205
spec 9717 5 9718
spec 11206 17 11207
subst 11203 11198 11191 11208 11201
subst 11195 11198 11196 11202 11209
subst 11195 11196 10790 11197 11210
refl 11192
law 11212
subst 11194 11191 10790 11211 11213
* 5074 9493
spec 10907 9493 10908
* 70 9493
* 148 9471
= 11218 9472
refl 11217
law 11220
subst 11219 70 5074 10915 11221
= 1 11218
spec 10890 9493 10920
subst 11223 11217 11177 11224 11221
subst 11190 11217 11215 11222 11225
subst 11190 11215 11192 11216 11226
subst 11190 11192 10791 11214 11227
refl 11178
law 11229
subst 11189 11177 10791 11228 11230
subst 11181 11182 10806 11187 11231
+ 11163 1
* 112 11233
+ 11179 444
= 11234 11235
spec 9687 11159 9688
spec 11236 5 11237
subst 11176 11178 10806 11232 11238
refl 11173
law 11240
subst 11175 11168 10806 11239 11241
+ 1 11170
= 11171 11243
refl 11169
law 11245
subst 11244 70 5074 10915 11246
subst 11172 11173 10812 11242 11247
spec 9687 1 9688
spec 8866 11160 11249
subst 11167 11169 10812 11248 11250
subst 11167 10812 10793 10829 11251
= 10786 444
= 10785 1
+ 11160 1
+ 11164 5
= 11256 1
+ 11159 13
+ 11163 8
+ 5 11233
= 11259 11260
* 17 9495
+ 11262 8
+ 11262 1
+ 5 11264
= 11263 11265
all 11266
spec 34 11159 1623
spec 11267 1 11268
spec 11261 5 11269
+ 11159 8
+ 11163 18
= 11272 11233
refl 11271
law 11274
subst 11273 8 13 9056 11275
+ 11164 1
+ 11163 25
= 11277 11278
+ 11262 5
+ 11280 1
= 11281 11263
all 11282
spec 23 11159 1623
spec 11283 5 11284
spec 11279 1 11285
subst 11257 11271 11258 11276 11286
subst 11257 11258 11161 11270 11287
= 10785 13
= 10784 1
* 5 10800
* 17 10803
= 11292 1
+ 5 11159
spec 8187 11159 8188
* 5 5074
+ 8850 11296
* 17 9469
+ 8853 11298
= 11299 1
+ 5 11296
+ 17 11298
= 11302 25
= 11298 1
* 64 17
spec 9787 17 9788
* 59 17
* 69 112
= 11308 1109
refl 11307
law 11310
subst 11309 59 64 10883 11311
= 1 11308
spec 84 17 10893
subst 11313 11307 11296 11314 11311
subst 11304 11307 11305 11312 11315
subst 11304 11305 11159 11306 11316
refl 11301
law 11318
subst 11303 11296 11159 11317 11319
+ 1 11298
= 11299 11321
refl 11297
law 11323
subst 11322 8850 5 3522 11324
subst 11300 11301 11294 11320 11325
spec 8882 5074 8883
subst 11293 11297 11294 11326 11327
subst 11293 11294 11160 11295 11328
= 10784 70
refl 581
law 11331
subst 11330 580 10800 11034 11332
subst 11290 11291 11160 11329 11333
refl 582
law 11335
subst 11289 581 11160 11334 11336
subst 11254 11255 11161 11288 11337
refl 583
law 11339
subst 11253 582 11161 11338 11340
subst 11158 11162 10793 11252 11341
refl 584
law 11343
subst 11157 583 10793 11342 11344
subst 10788 11139 11076 11156 11345
subst 10788 11076 10794 11138 11346
subst 10788 10794 586 11075 11347
gen 11348
gen 11349
gen 11350
mp 590 10782 11351
intro 11352
* 5494 5
* 6125 1
s 11355
= 11354 11356
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
= 58 337
imp 11364 89
all 11365
spec 6903 193 1623
spec 430 1 1623
mp 430 11367 11368
= 113 127
imp 11370 89
all 11371
imp 11372 89
imp 807 186
imp 2098 11374
spec 1663 17 1664
spec 11375 112 11376
+ 193 5
= 11378 17
spec 599 5 1623
+ 6 17
= 11381 1
+ 51 13
+ 168 5
= 1 11384
= 11384 1
+ 3788 5
= 11387 1
+ 51 18
= 11389 372
refl 10304
law 11391
subst 11390 8 13 9056 11392
+ 3788 1
+ 51 25
= 11394 11395
spec 10838 5 10839
spec 11396 1 11397
subst 11388 10304 11383 11393 11398
= 11384 13
= 168 1
+ 5 51
spec 8187 51 8188
= 1 3816
= 3816 1
+ 5 0
s 11406
= 3824 193
add0 5
law 11409
refl 11407
law 11411
subst 11408 11406 5 11410 11412
addS 5 0
law 11414
subst 11405 11407 6 11413 11415
refl 11402
law 11417
subst 11404 11402 6 11416 11418
subst 11401 11402 9014 11403 11419
refl 7
law 11421
subst 11400 6 9014 11420 11422
subst 11386 10836 11383 11399 11423
subst 11385 7 11383 11424 11422
+ 372 5
spec 10838 1 10839
spec 10837 5 11427
= 11381 42
= 6 1
+ 1 51
spec 15 1 1623
spec 14 51 11432
= 1 11402
= 11402 1
+ 1 0
s 11436
= 11407 193
add0 1
law 11439
refl 11437
law 11441
subst 11438 11436 1 11440 11442
addS 1 0
law 11444
subst 11435 11437 193 11443 11445
refl 11431
law 11447
subst 11434 11431 193 11446 11448
subst 11430 11431 372 11433 11449
refl 11378
law 11451
subst 11429 193 372 11450 11452
subst 11382 11426 11383 11428 11453
subst 11382 11383 7 11425 11454
subst 11382 7 17 1623 11455
mp 11379 11380 11456
intro 11457
mp 601 11377 11458
mp 11373 11459 1623
mp 336 11369 11460
* 7057 5
s 10705
= 11462 11463
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
all 11468
imp 11469 89
* 5494 1
* 5493 5493
* 5493 11472
s 11473
= 11471 11474
imp 11475 89
all 11476
= 372 5493
imp 11478 89
all 11479
imp 11480 89
spec 529 558 1623
= 372 306
imp 11483 89
all 11484
imp 11485 89
imp 376 11486
imp 8375 11487
spec 442 168 1623
spec 11488 337 11489
mp 8371 11490 8406
mp 6950 11491 1623
mp 11481 11482 11492
* 736 843
s 11494
* 11495 5
s 10690
= 11496 11497
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
* 305 17
* 305 7056
* 11505 11506
+ 11507 5
* 7057 11508
= 11509 11463
imp 11510 89
all 11511
imp 11512 89
* 303 5493
* 3133 11514
+ 11515 1
spec 11502 11516 1623
* 5494 11516
* 6125 11515
s 11519
= 11518 11520
spec 11511 11515 1623
= 11509 1
* 5494 11515
+ 11524 11471
* 7057 11507
+ 11526 11462
= 11527 1
+ 11524 11474
* 7056 7056
* 7056 11530
s 11531
+ 11526 11532
= 11533 1
* 690 11515
s 11535
+ 11524 11536
* 6063 11507
s 11538
+ 11526 11539
= 11540 1
+ 5494 690
* 11542 11515
s 11543
+ 7057 6063
* 11545 11507
s 11546
* 1 11507
s 11548
= 11547 11549
= 1 6154
= 6154 1
+ 303 168
* 11553 259
s 11554
+ 305 303
* 11556 696
s 11557
= 11558 1
+ 5493 690
s 11560
= 1 11545
+ 7057 1
+ 7056 1
s 11564
= 11563 11565
spec 11 5493 1623
spec 11566 690 11567
refl 11542
law 11569
subst 11562 11542 11561 11568 11570
= 11558 193
* 11556 1
+ 743 486
= 11573 11574
+ 736 5
* 11576 1
+ 7658 59
= 11577 11578
all 11579
spec 80 303 1623
spec 11580 168 11581
spec 11575 259 11582
refl 11555
law 11584
subst 11572 11554 11560 11583 11585
subst 11559 11561 11542 11571 11586
s 3611
= 6154 11588
+ 303 17
s 11590
= 1 11556
addS 303 17
law 11593
refl 11553
law 11595
subst 11592 11553 11591 11594 11596
= 736 193
+ 305 112
= 1 11599
refl 11590
law 11601
subst 11600 11590 127 1623 11602
refl 305
law 11604
subst 11598 127 11590 11603 11605
subst 9025 11591 11553 11597 11606
refl 6125
law 11608
subst 11589 305 11553 11607 11609
subst 11552 11555 11542 11587 11610
subst 11551 6125 11542 11611 11609
refl 11544
law 11613
subst 11550 11542 6125 11612 11614
+ 11524 11535
s 11616
+ 11526 11538
s 11618
= 11619 193
= 1 11546
* 11545 1
* 7057 1
* 6063 1
+ 11623 11624
= 11622 11625
+ 11495 5
* 11627 1
* 11495 1
+ 11629 59
= 11628 11630
all 11631
spec 80 5494 1623
spec 11632 690 11633
spec 11626 11515 11634
refl 11543
law 11636
subst 11621 11543 11616 11635 11637
refl 11617
law 11639
subst 11620 11616 11543 11638 11640
addS 11524 11535
law 11642
subst 11541 11617 11544 11641 11643
subst 11541 11544 11520 11615 11644
+ 11526 193
= 11533 11646
= 1 11538
= 11538 1
* 168 3133
* 259 11514
* 11650 11651
* 696 11506
* 1 11653
= 11654 11531
* 303 11505
= 1 11656
= 11656 1
* 168 5
* 303 11659
* 303 17
* 305 11661
= 11662 743
refl 11660
law 11664
subst 11663 11659 259 1623 11665
+ 11163 9469
+ 9493 11667
+ 5 11668
= 1 11662
= 11662 1
+ 5 9493
* 3790 11672
* 3846 9476
= 11674 1
+ 11672 11667
+ 9476 1
+ 17 10855
= 11677 11678
spec 8756 9493 8757
spec 11679 11667 11680
* 51 11672
* 112 11672
+ 11682 11683
* 51 9476
* 127 9476
+ 11685 11686
= 11687 1
+ 11672 11683
+ 9476 11686
= 11690 11677
= 11686 1
+ 9469 11163
+ 1 5243
= 10823 11694
spec 15 9469 1623
spec 11695 11163 11696
* 112 9493
+ 148 11698
* 127 9471
+ 146 11700
= 11701 1
+ 9469 11698
+ 5243 11700
= 11704 10823
= 11700 1
* 5 531
* 17 3429
= 11708 70
refl 11707
law 11710
subst 11709 531 9471 9874 11711
* 9469 17
* 5243 1
* 17 2977
= 11714 11715
spec 10891 112 10892
spec 11716 17 11717
* 148 17
* 146 112
= 11720 1109
refl 11719
law 11722
subst 11721 148 9469 10202 11723
= 1 11720
* 146 1
* 127 70
= 11726 11727
spec 3737 5 3738
spec 11728 17 11729
subst 11725 11719 11698 11730 11723
subst 11706 11719 11713 11724 11731
subst 11706 11713 11707 11718 11732
subst 11706 11707 11163 11712 11733
refl 11703
law 11735
subst 11705 11698 11163 11734 11736
+ 1 11700
= 11701 11738
refl 11699
law 11740
subst 11739 148 9469 10202 11741
subst 11702 11703 11693 11737 11742
* 127 25
+ 146 2977
= 11744 11745
* 337 8
+ 3733 2982
= 11747 11748
all 11749
spec 74 112 1623
spec 11750 5 11751
spec 11746 9493 11752
subst 11692 11699 11693 11743 11753
subst 11692 11693 11667 11697 11754
refl 11689
law 11756
subst 11691 11683 11667 11755 11757
+ 1 11686
= 11687 11759
= 11685 1
* 51 9493
+ 244 11762
+ 4551 10248
= 11764 1
+ 5 11762
+ 17 10248
= 11767 25
spec 56 9493 1623
refl 11766
law 11770
subst 11768 11762 9493 11769 11771
+ 1 10248
= 11764 11773
refl 11763
law 11775
subst 11774 244 5 10262 11776
subst 11765 11766 11672 11772 11777
spec 10269 9493 10275
subst 11761 11763 11672 11778 11779
refl 11684
law 11781
subst 11760 11682 11672 11780 11782
subst 11688 11689 11676 11758 11783
spec 10369 11672 10370
subst 11675 11684 11676 11784 11785
subst 11675 11676 11669 11681 11786
* 3790 11659
* 3846 11661
= 11789 10367
= 11661 1
* 3788 5
* 3790 17
= 11793 1
+ 244 69
+ 4551 531
= 11796 1
+ 5 69
+ 17 531
= 11799 25
refl 11798
law 11801
subst 11800 69 9493 11064 11802
= 11796 11188
refl 11795
law 11805
subst 11804 244 5 10262 11806
subst 11797 11798 11672 11803 11807
= 10349 10352
spec 9018 17 9019
spec 11809 5 11810
subst 11794 11795 11672 11808 11811
= 11661 5074
refl 11659
law 11814
subst 11813 168 3788 3836 11815
subst 11791 11792 11672 11812 11816
refl 11788
law 11818
subst 11790 11659 11672 11817 11819
* 1 11661
= 11662 11821
subst 11822 303 3790 9848 11665
subst 11671 11788 11673 11820 11823
subst 11671 11673 11669 11787 11824
subst 11670 11660 11669 11825 11665
+ 5 9469
* 3788 11827
+ 17 5243
* 3790 11829
= 11830 1
+ 9493 11163
+ 11827 11832
+ 9471 11262
+ 11829 11834
= 11835 1
+ 9469 11832
+ 5 11837
+ 5243 11834
+ 17 11839
= 11840 25
= 11839 1
+ 9493 11693
+ 5243 11262
+ 9471 11844
= 11845 10855
refl 11843
law 11847
subst 11846 11693 11667 11697 11848
+ 5243 10855
+ 9471 10823
= 11850 11851
+ 948 8
+ 948 1
+ 5 11854
= 11853 11855
all 11856
spec 34 9469 1623
spec 11857 9493 11858
spec 11852 11163 11859
subst 11842 11843 11668 11849 11860
refl 11838
law 11862
subst 11841 11837 11668 11861 11863
+ 11829 1
+ 17 10823
= 11865 11866
spec 8756 9469 8757
spec 11867 11832 11868
subst 11836 11838 11669 11864 11869
* 51 11827
* 17 11827
+ 11871 11872
* 51 11829
* 112 11829
+ 11874 11875
= 11876 1
+ 11827 11872
+ 11829 11875
= 11879 11865
= 11875 1
+ 69 11298
* 112 5243
+ 531 11883
= 11884 1
+ 9493 11298
+ 9471 11883
= 11887 10855
= 11883 1
* 9493 112
spec 10929 112 10930
* 531 127
= 11892 2894
refl 11308
law 11894
subst 11893 69 9493 11064 11895
= 1 11892
spec 11206 112 11207
subst 11897 11308 11298 11898 11895
subst 11889 11308 11890 11896 11899
subst 11889 11890 11163 11891 11900
refl 11886
law 11902
subst 11888 11298 11163 11901 11903
+ 1 11883
= 11884 11905
refl 11882
law 11907
subst 11906 69 9493 11064 11908
subst 11885 11886 11832 11904 11909
* 112 25
+ 531 444
= 11911 11912
spec 9687 5 9688
spec 11913 9469 11914
subst 11881 11882 11832 11910 11915
refl 11878
law 11917
subst 11880 11872 11832 11916 11918
+ 1 11875
= 11876 11920
= 11874 1
+ 244 10966
* 51 5243
+ 4551 11924
= 11925 1
+ 5 10966
+ 17 11924
= 11928 25
spec 56 9469 1623
refl 11927
law 11931
subst 11929 10966 9469 11930 11932
+ 1 11924
= 11925 11934
refl 11923
law 11936
subst 11935 244 5 10262 11937
subst 11926 11927 11827 11933 11938
spec 10269 9469 10275
subst 11922 11923 11827 11939 11940
refl 11873
law 11942
subst 11921 11871 11827 11941 11943
subst 11877 11878 11833 11919 11944
spec 11809 11827 11810
subst 11831 11873 11833 11945 11946
subst 11831 11833 11669 11870 11947
* 3788 3133
* 3790 11505
= 11950 10349
= 11505 1
* 3790 5
* 3846 17
= 11954 1
+ 244 148
+ 4551 146
= 11957 1
+ 5 148
+ 17 146
= 11960 25
refl 11959
law 11962
subst 11961 148 9469 10202 11963
+ 1 146
= 11957 11965
refl 11956
law 11967
subst 11966 244 5 10262 11968
subst 11958 11959 11827 11964 11969
spec 10369 5 10370
subst 11955 11956 11827 11970 11971
= 11505 5074
refl 3133
law 11974
subst 11973 303 3790 9848 11975
subst 11952 11953 11827 11972 11976
refl 11949
law 11978
subst 11951 3133 11827 11977 11979
* 1 11505
= 11656 11981
refl 11650
law 11983
subst 11982 168 3788 3836 11984
subst 11658 11949 11828 11980 11985
subst 11658 11828 11669 11948 11986
subst 11658 11669 11660 11826 11987
subst 11658 11660 5493 11666 11988
subst 11657 11650 5493 11989 11984
* 7056 1
= 11991 11531
= 1 11653
= 11653 1
* 259 303
* 11995 5493
* 696 305
* 11997 7056
* 1 7056
= 11998 11999
* 696 1
= 12001 3611
spec 66 259 1623
spec 12002 303 12003
refl 11996
law 12005
subst 12000 11995 5493 12004 12006
= 1 11998
* 11997 1
* 696 743
= 12009 12010
* 843 5
* 12012 1
* 843 59
= 12013 12014
all 12015
spec 86 259 1623
spec 12016 303 12017
spec 12011 5493 12018
subst 12008 11996 11651 12019 12006
subst 11994 11996 11472 12007 12020
refl 11651
law 12022
subst 11993 11651 11472 12021 12023
refl 11473
law 12025
subst 11992 11472 11651 12024 12026
subst 11655 5493 11650 11990 12027
* 11505 1
* 6063 12029
* 11656 12001
= 12030 12031
* 6109 59
* 843 1
* 306 12034
= 12033 12035
all 12036
* 4465 59
* 1082 70
= 12038 12039
all 12040
all 12041
spec 537 168 1623
spec 12042 259 12043
spec 12037 3133 12044
spec 12032 11514 12045
subst 11649 11652 11473 12028 12046
refl 11535
law 12048
subst 11648 11535 11473 12047 12049
refl 11529
law 12051
subst 11647 11473 11535 12050 12052
subst 11534 11537 11520 11645 12053
+ 11526 1
= 11527 12055
refl 11525
law 12057
subst 12056 11471 11474 1623 12058
subst 11528 11529 11520 12054 12059
+ 11507 1
* 7057 12061
+ 11526 11623
= 12062 12063
* 11495 8
+ 11496 11629
= 12065 12066
all 12067
spec 74 5494 1623
spec 12068 11515 12069
spec 12064 1 12070
subst 11523 11525 11520 12060 12071
mp 11521 11522 12072
intro 12073
mp 11513 11517 12074
intro 12075
mp 11504 1623 12076
intro 12077
gen 12078
mp 11477 11493 12079
intro 12080
dne 12081
mp 11470 1623 12082
intro 12083
gen 12084
mp 11366 11461 12085
intro 12086
dne 12087
mp 11363 1623 12088
intro 12089
gen 12090
mp 218 1623 12091
intro 12092
dne 12093
intro 12094
intro 12095
intro 12096
intro 12097
gen 12098
gen 12099
gen 12100
gen 12101
mp 579 11353 12102
intro 12103
* 3429 69
= 12105 1
* 112 83
* 112 69
* 127 12108
= 12109 1
* 112 9786
* 146 148
= 1 12112
spec 11728 70 11729
refl 533
law 12115
subst 12113 533 12111 12114 12116
= 12109 2977
= 12108 1
* 17 148
= 1 12120
= 12120 1
= 12120 70
refl 9786
law 12124
subst 12123 70 5074 10915 12125
subst 12122 11296 11159 11317 12126
subst 12121 9786 11159 12127 12125
* 17 64
= 11698 1
* 1 69
= 11707 59
refl 12131
law 12133
subst 12132 69 9493 11064 12134
* 5074 5
spec 10907 5 10908
* 70 5
= 11719 5074
refl 12138
law 12140
subst 12139 70 5074 10915 12141
= 1 11719
spec 10890 5 10920
subst 12143 12138 12129 12144 12141
subst 12130 12138 12136 12142 12145
subst 12130 12136 12131 12137 12146
subst 12130 12131 11159 12135 12147
= 12108 444
refl 83
law 12150
subst 12149 59 64 10883 12151
subst 12119 12129 11159 12148 12152
subst 12119 11159 9786 12128 12153
refl 12107
law 12155
subst 12118 83 9786 12154 12156
subst 12110 12111 533 12117 12157
spec 10182 59 10183
subst 12106 12107 533 12158 12159
gen 12160
gen 12161
gen 12162
gen 12163
mp 538 12104 12164
intro 12165
spec 520 1 1623
mp 376 12167 1623
* 168 1
* 17 10789
s 12170
= 12169 12171
imp 12172 89
all 12173
imp 12174 89
s 59
* 6 12176
= 12177 524
spec 12173 12176 1623
s 64
* 193 12180
* 1 1
* 1 12182
s 12183
= 12181 12184
subst 2931 5 193 1623 2939
* 6 5
s 12187
* 5740 12188
= 12189 1
+ 12182 12183
+ 12182 12191
+ 12182 12192
+ 1 12193
+ 1 12194
+ 1 12195
+ 51 12196
+ 51 12197
* 193 193
* 193 12199
s 12200
* 6 6
* 6 12202
s 12203
= 1 12204
= 12204 1
+ 12197 51
+ 522 523
+ 522 12208
+ 522 12209
+ 5 12210
+ 5 12211
+ 5 12212
+ 51 12213
+ 12214 51
= 12215 1
+ 12196 51
+ 51 12217
+ 12213 51
+ 51 12219
= 12220 372
= 12219 1
+ 51 12195
+ 1 12223
spec 10305 12195 10307
+ 12195 51
+ 1 12226
+ 12212 51
+ 5 12228
= 12229 8
= 12228 1
+ 51 12194
+ 1 12232
spec 10305 12194 10307
+ 12194 51
+ 1 12235
+ 12211 51
+ 5 12237
= 12238 8
= 12237 1
+ 51 12193
+ 1 12241
spec 10305 12193 10307
+ 12193 51
+ 1 12244
+ 12210 51
+ 5 12246
= 12247 8
= 12246 1
+ 51 12192
+ 12182 12250
+ 522 372
+ 522 1
+ 51 12253
= 12252 12254
+ 10789 8
+ 10789 1
+ 5 12257
= 12256 12258
all 12259
spec 34 12182 1623
spec 12260 51 12261
spec 12255 12192 12262
+ 12192 51
+ 12182 12264
+ 12209 51
+ 522 12266
= 12267 12253
= 12266 1
+ 51 12191
+ 12182 12270
spec 12255 12191 12262
+ 12191 51
+ 12182 12273
+ 12208 51
+ 522 12275
= 12276 12253
= 12275 1
+ 51 12183
+ 12182 12279
spec 12255 12183 12262
+ 12183 51
+ 12182 12282
+ 523 51
+ 522 12284
= 12285 12253
+ 523 1
+ 1 523
= 12287 12288
spec 15 12183 1623
spec 12289 51 12290
refl 12283
law 12292
subst 12286 12282 12279 12291 12293
+ 12208 1
+ 522 12287
= 12295 12296
+ 10789 5
+ 12298 1
= 12299 12256
all 12300
spec 23 12182 1623
spec 12301 12183 12302
spec 12297 51 12303
subst 12278 12283 12280 12294 12304
subst 12278 12280 12270 12281 12305
refl 12274
law 12307
subst 12277 12273 12270 12306 12308
+ 12209 1
+ 522 12295
= 12310 12311
spec 12301 12191 12302
spec 12312 51 12313
subst 12269 12274 12271 12309 12314
subst 12269 12271 12250 12272 12315
refl 12265
law 12317
subst 12268 12264 12250 12316 12318
+ 12210 1
+ 522 12310
= 12320 12321
spec 12301 12192 12302
spec 12322 51 12323
subst 12249 12265 12251 12319 12324
subst 12249 12251 12241 12263 12325
refl 12245
law 12327
subst 12248 12244 12241 12326 12328
+ 12211 1
+ 5 12320
= 12330 12331
spec 22 12193 8799
spec 12332 51 12333
subst 12240 12245 12242 12329 12334
subst 12240 12242 12232 12243 12335
refl 12236
law 12337
subst 12239 12235 12232 12336 12338
+ 12212 1
+ 5 12330
= 12340 12341
spec 22 12194 8799
spec 12342 51 12343
subst 12231 12236 12233 12339 12344
subst 12231 12233 12223 12234 12345
refl 12227
law 12347
subst 12230 12226 12223 12346 12348
+ 12213 1
+ 5 12340
= 12350 12351
spec 22 12195 8799
spec 12352 51 12353
subst 12222 12227 12224 12349 12354
subst 12222 12224 12197 12225 12355
refl 12218
law 12357
subst 12221 12217 12197 12356 12358
+ 12214 1
+ 51 12350
= 12360 12361
spec 10838 12196 10839
spec 12362 51 12363
subst 12216 12218 12198 12359 12364
s 12197
= 1 12215
+ 12197 0
s 12368
+ 12214 0
s 12370
= 12371 193
add0 12197
law 12373
refl 12369
law 12375
subst 12372 12368 12197 12374 12376
addS 12197 0
law 12378
subst 12216 12369 12366 12377 12379
refl 12207
law 12381
subst 12367 12207 12366 12380 12382
= 12204 193
= 12203 1
+ 1 12182
+ 1 12386
+ 51 12387
* 372 12388
+ 5 522
+ 5 12390
+ 51 12391
* 9014 12392
= 12393 1
+ 1 12192
+ 12388 12395
+ 5 12209
+ 12392 12397
= 12398 1
+ 12387 12395
+ 51 12400
+ 12391 12397
+ 51 12402
= 12403 372
= 12402 1
+ 12386 12395
+ 1 12406
+ 12390 12397
+ 5 12408
= 12409 8
= 12408 1
+ 12182 12395
+ 1 12412
+ 522 12397
+ 5 12414
= 12415 8
+ 522 8
+ 5 12253
= 12417 12418
spec 12260 1 12261
spec 12419 12192 12420
refl 12413
law 12422
subst 12416 12412 12194 12421 12423
+ 12390 1
= 12425 12418
spec 22 12182 8799
spec 12426 12395 12427
subst 12411 12413 12195 12424 12428
refl 12407
law 12430
subst 12410 12406 12195 12429 12431
+ 12391 1
+ 5 12425
= 12433 12434
spec 22 12386 8799
spec 12435 12395 12436
subst 12405 12407 12196 12432 12437
refl 12401
law 12439
subst 12404 12400 12196 12438 12440
+ 12392 1
+ 51 12433
= 12442 12443
spec 10838 12387 10839
spec 12444 12395 12445
subst 12399 12401 12197 12441 12446
* 51 12388
* 1 12388
+ 12448 12449
* 51 12392
* 5 12392
+ 12451 12452
= 12453 1
+ 12388 12449
+ 12392 12452
= 12456 12442
= 12452 1
* 1 12387
+ 52 12459
* 5 12391
+ 8850 12461
= 12462 1
+ 1 12459
+ 5 12461
= 12465 8
= 12461 1
* 1 12386
+ 12182 12468
* 5 12390
+ 522 12470
= 12471 12253
* 5 8
+ 522 59
= 12473 12474
spec 73 1 8903
spec 12475 12182 12476
refl 12469
law 12478
subst 12472 12468 12191 12477 12479
spec 12475 12386 12476
subst 12467 12469 12192 12480 12481
refl 12464
law 12483
subst 12466 12459 12192 12482 12484
+ 1 12461
= 12462 12486
refl 12460
law 12488
subst 12487 52 1 8911 12489
subst 12463 12464 12395 12485 12490
spec 8918 12387 8919
subst 12458 12460 12395 12491 12492
refl 12455
law 12494
subst 12457 12449 12395 12493 12495
+ 1 12452
= 12453 12497
= 12451 1
* 51 12387
+ 10963 12500
* 51 12391
+ 10963 12502
= 12503 1
+ 51 12500
+ 51 12502
= 12506 372
= 12502 1
* 51 12386
+ 55 12509
* 51 12390
+ 244 12511
= 12512 1
+ 1 12509
+ 5 12511
= 12515 8
= 12511 1
* 51 12182
+ 55 12518
* 51 522
+ 244 12520
= 12521 1
+ 1 12518
+ 5 12520
= 12524 8
spec 56 12182 1623
refl 12523
law 12527
subst 12525 12518 12182 12526 12528
+ 1 12520
= 12521 12530
refl 12519
law 12532
subst 12531 55 1 9400 12533
subst 12522 12523 12386 12529 12534
spec 10273 1 10274
spec 10272 12182 12536
subst 12517 12519 12386 12535 12537
refl 12514
law 12539
subst 12516 12509 12386 12538 12540
+ 1 12511
= 12512 12542
refl 12510
law 12544
subst 12543 55 1 9400 12545
subst 12513 12514 12387 12541 12546
spec 10272 12386 12536
subst 12508 12510 12387 12547 12548
refl 12505
law 12550
subst 12507 12500 12387 12549 12551
+ 1 12502
= 12503 12553
refl 12501
law 12555
subst 12554 10963 51 10978 12556
subst 12504 12505 12388 12552 12557
spec 10985 12387 10986
subst 12499 12501 12388 12558 12559
refl 12450
law 12561
subst 12498 12448 12388 12560 12562
subst 12454 12455 12396 12496 12563
spec 9018 1 9019
spec 9017 12388 12565
subst 12394 12450 12396 12564 12566
subst 12394 12396 12197 12447 12567
* 372 12199
* 9014 12202
= 12570 9015
= 12202 1
* 372 372
* 9014 9014
= 12574 1
+ 372 12386
spec 10837 12386 11427
* 1 372
+ 10983 12578
* 51 9014
* 5 9014
+ 12580 12581
= 12582 1
+ 372 12578
+ 9014 12581
= 12585 10836
= 12581 1
+ 52 12182
+ 8850 522
+ 1 522
= 12589 12590
refl 12588
law 12592
subst 12591 52 1 8911 12593
spec 8918 1 8919
subst 12587 12588 12386 12594 12595
refl 12584
law 12597
subst 12586 12578 12386 12596 12598
+ 1 12581
= 12582 12600
= 12580 1
+ 10963 244
= 12603 1
+ 51 55
+ 51 244
= 12606 372
refl 12605
law 12608
subst 12607 55 1 9400 12609
+ 1 244
= 12603 12611
refl 10984
law 12613
subst 12612 10963 51 10978 12614
subst 12604 12605 372 12610 12615
spec 10985 1 10986
subst 12602 10984 372 12616 12617
refl 12579
law 12619
subst 12601 10983 372 12618 12620
subst 12583 12584 12576 12599 12621
spec 9017 372 12565
subst 12575 12579 12576 12622 12623
subst 12575 12576 12388 12577 12624
* 372 193
* 9014 6
= 12627 9015
refl 12626
law 12629
subst 12628 193 372 11450 12630
* 1 6
= 12202 12632
refl 12199
law 12634
subst 12633 193 372 11450 12635
subst 12572 12626 12573 12631 12636
subst 12572 12573 12388 12625 12637
refl 12569
law 12639
subst 12571 12199 12388 12638 12640
* 1 12202
= 12203 12642
refl 12200
law 12644
subst 12643 193 372 11450 12645
subst 12385 12569 12389 12641 12646
subst 12385 12389 12197 12568 12647
refl 12201
law 12649
subst 12384 12200 12197 12648 12650
subst 12206 12366 12207 12383 12651
subst 12206 12207 12198 12365 12652
subst 12205 12201 12198 12653 12650
+ 51 372
+ 51 12386
* 12655 12656
+ 51 9014
+ 51 12390
* 12658 12659
= 12660 1
+ 1 12395
+ 51 12662
+ 12656 12663
+ 5 12397
+ 51 12665
+ 12659 12666
= 12667 1
+ 12386 12663
+ 51 12669
+ 12390 12666
+ 51 12671
= 12672 372
= 12671 1
+ 12182 12663
+ 1 12675
+ 522 12666
+ 5 12677
= 12678 8
= 12677 1
+ 12182 12662
+ 51 12681
+ 522 12665
+ 51 12683
= 12684 372
= 12683 1
spec 12419 12395 12420
subst 12686 12413 12195 12424 12687
refl 12682
law 12689
subst 12685 12681 12195 12688 12690
spec 12255 12662 12262
subst 12680 12682 12223 12691 12692
refl 12676
law 12694
subst 12679 12675 12223 12693 12695
spec 12426 12663 12427
subst 12674 12676 12224 12696 12697
subst 12674 12224 12197 12225 12698
refl 12670
law 12700
subst 12673 12669 12197 12699 12701
+ 12659 1
+ 51 12425
= 12703 12704
spec 10838 12386 10839
spec 12705 12663 12706
subst 12668 12670 12198 12702 12707
* 51 12656
* 372 12656
+ 12709 12710
* 51 12659
* 9014 12659
+ 12712 12713
= 12714 1
+ 12656 12710
+ 12659 12713
= 12717 12703
= 12713 1
+ 1 12191
+ 12656 12720
+ 5 12208
+ 12659 12722
= 12723 1
+ 12386 12720
+ 51 12725
+ 12390 12722
+ 51 12727
= 12728 372
= 12727 1
+ 12182 12720
+ 1 12731
+ 522 12722
+ 5 12733
= 12734 8
spec 12419 12191 12420
refl 12732
law 12737
subst 12735 12731 12395 12736 12738
spec 12426 12720 12427
subst 12730 12732 12662 12739 12740
refl 12726
law 12742
subst 12729 12725 12662 12741 12743
spec 12705 12720 12706
subst 12724 12726 12663 12744 12745
* 1 12656
+ 12709 12747
* 5 12659
+ 12712 12749
= 12750 1
+ 12656 12747
+ 12659 12749
= 12753 12703
= 12749 1
+ 52 12468
+ 8850 12470
= 12757 1
+ 1 12468
+ 5 12470
= 12760 8
refl 12759
law 12762
subst 12761 12468 12191 12477 12763
+ 1 12470
= 12757 12765
refl 12756
law 12767
subst 12766 52 1 8911 12768
subst 12758 12759 12720 12764 12769
spec 8918 12386 8919
subst 12755 12756 12720 12770 12771
refl 12752
law 12773
subst 12754 12747 12720 12772 12774
+ 1 12749
= 12750 12776
= 12712 1
+ 10963 12509
+ 10963 12511
= 12780 1
+ 51 12509
+ 51 12511
= 12783 372
refl 12782
law 12785
subst 12784 12509 12386 12538 12786
= 12780 12542
refl 12779
law 12789
subst 12788 10963 51 10978 12790
subst 12781 12782 12656 12787 12791
spec 10985 12386 10986
subst 12778 12779 12656 12792 12793
refl 12748
law 12795
subst 12777 12709 12656 12794 12796
subst 12751 12752 12721 12775 12797
spec 9017 12656 12565
subst 12719 12748 12721 12798 12799
subst 12719 12721 12663 12746 12800
refl 12716
law 12802
subst 12718 12710 12663 12801 12803
+ 1 12713
= 12714 12805
refl 12711
law 12807
subst 12806 12709 12656 12794 12808
subst 12715 12716 12664 12804 12809
* 12658 1
+ 55 9015
= 12811 12812
spec 9018 372 9019
spec 12813 12656 12814
subst 12661 12711 12664 12810 12815
subst 12661 12664 12198 12708 12816
* 193 1
s 12818
* 12655 12819
* 12658 12188
= 12821 12811
= 12188 1
+ 12386 51
+ 12390 51
= 12825 1
+ 51 12182
+ 1 12827
spec 10305 12182 10307
+ 12182 51
+ 1 12830
+ 522 51
+ 5 12832
= 12833 8
= 12253 12590
spec 15 12182 1623
spec 12835 51 12836
refl 12831
law 12838
subst 12834 12830 12827 12837 12839
spec 12426 51 12427
subst 12826 12831 12828 12840 12841
subst 12826 12828 12656 12829 12842
s 12386
= 1 12825
+ 12386 0
s 12846
+ 12390 0
s 12848
= 12849 193
add0 12386
law 12851
refl 12847
law 12853
subst 12850 12846 12386 12852 12854
addS 12386 0
law 12856
subst 12826 12847 12844 12855 12857
refl 12824
law 12859
subst 12845 12824 12844 12858 12860
= 12188 193
= 12187 1
* 372 1
* 9014 5
= 12865 1
+ 55 12182
+ 244 522
= 12868 12590
refl 12867
law 12870
subst 12869 55 1 9400 12871
spec 9017 1 12565
subst 12866 12867 12386 12872 12873
= 12187 64
refl 12818
law 12876
subst 12875 193 372 11450 12877
subst 12863 12864 12386 12874 12878
refl 12819
law 12880
subst 12862 12818 12386 12879 12881
subst 12823 12844 12824 12861 12882
subst 12823 12824 12656 12843 12883
refl 12820
law 12885
subst 12822 12819 12656 12884 12886
* 1 12188
= 12189 12888
s 193
= 5740 1
+ 372 51
+ 9014 51
= 12893 1
+ 51 11431
+ 51 11402
= 12896 372
refl 12895
law 12898
subst 12897 11431 372 11433 12899
spec 10837 51 11427
subst 12894 12895 12655 12900 12901
s 372
= 1 12893
+ 372 0
s 12905
+ 9014 0
s 12907
= 12908 193
add0 372
law 12910
refl 12906
law 12912
subst 12909 12905 372 12911 12913
addS 372 0
law 12915
subst 12894 12906 12903 12914 12916
refl 12892
law 12918
subst 12904 12892 12903 12917 12919
= 5740 193
refl 12890
law 12922
subst 12921 193 372 11450 12923
subst 12891 12903 12892 12920 12924
subst 12891 12892 12655 12902 12925
* 12890 12819
refl 12927
law 12928
subst 12889 12890 12655 12926 12929
subst 12190 12820 12657 12887 12930
subst 12190 12657 12198 12817 12931
subst 12190 12198 12201 12654 12932
subst 12185 193 5 12186 12933
mp 12178 12179 12934
intro 12935
mp 12175 1623 12936
intro 12937
gen 12938
mp 196 12168 12939
intro 12940
dne 12941
intro 12942
gen 12943
mp 530 12166 12944
intro 12945
spec 198 1 1623
mp 376 2803 1623
mp 2799 12948 2813
intro 12949
mp 192 12947 12950
intro 12951
gen 12952
mp 521 12946 12953
intro 12954
imp 508 89
all 12956
= 7450 17
imp 12958 89
all 12959
imp 12960 89
imp 12961 89
imp 788 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
* 193 5
spec 498 12968 1623
spec 12967 17 12969
imp 796 89
all 12971
imp 12972 89
spec 12971 1 1623
imp 7457 796
* 559 1
+ 12976 5
= 12977 259
imp 12978 89
all 12979
imp 12980 89
imp 12981 89
imp 5208 12982
imp 12983 89
imp 12984 5217
all 12985
= 501 696
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
imp 269 12991
imp 12992 89
= 696 271
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
imp 269 12998
imp 12999 89
imp 12993 13000
all 13001
all 13002
spec 512 112 1623
spec 13003 17 13004
spec 12986 5 13005
spec 12975 1 13006
mp 508 13007 1623
mp 278 12974 13008
intro 13009
mp 12973 1623 13010
intro 13011
gen 13012
mp 12957 12970 13013
intro 13014
dne 13015
gen 13016
gen 13017
gen 13018
mp 519 12955 13019
intro 13020
mp 507 1623 7596
intro 13022
dne 13023
mp 269 1623 13024
mp 505 1623 1623
intro 13026
intro 13027
mp 507 1623 13028
intro 13029
dne 13030
spec 642 1 1623
= 337 1
= 1 7609
subst 13034 501 127 1623 7620
subst 13033 501 271 7621 13035
mp 272 13032 13036
intro 13037
mp 644 1623 13038
intro 13039
gen 13040
mp 504 13031 13041
intro 13042
dne 13043
mp 275 13025 13044
intro 13045
intro 13046
gen 13047
gen 13048
gen 13049
gen 13050
mp 513 13021 13051
intro 13052
= 487 168
imp 13054 89
all 13055
imp 13056 89
imp 13057 89
imp 485 13058
imp 13059 89
imp 13060 89
all 13061
imp 13062 89
imp 497 13063
all 13064
= 7 168
imp 13066 89
all 13067
imp 13068 89
+ 12169 5
= 13070 0
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
imp 13069 13075
imp 13076 89
imp 13077 89
all 13078
imp 13079 89
ind 497
+ 58 0
= 13082 0
imp 13083 89
all 13084
imp 13085 89
imp 13086 89
imp 430 13087
imp 13088 89
spec 13078 0 1623
mp 430 1623 11368
* 193 0
+ 13092 0
= 13093 0
spec 13084 0 1623
* 6 0
+ 13096 0
= 13097 1
mul0 193
law 13099
add0 13092
law 13101
subst 13098 13092 0 13100 13102
mp 13094 13095 13103
intro 13104
mp 13086 13091 13105
intro 13106
mp 13089 13090 13107
intro 13108
mp 13080 13081 13109
+ 743 5
= 13111 303
imp 13112 89
all 13113
imp 13114 89
imp 13115 89
imp 10464 13116
imp 13117 89
imp 13118 89
all 13119
imp 13120 89
mp 491 1623 1623
intro 13122
intro 13123
mp 493 1623 13124
intro 13125
dne 13126
+ 7658 5
= 13128 305
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
imp 10551 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
= 6 303
imp 13139 89
= 5432 305
imp 13141 89
all 13142
imp 13143 89
+ 743 168
= 13145 303
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
imp 13144 13150
imp 13151 89
spec 13136 6 1623
imp 11401 89
= 5437 5
imp 13155 89
all 13156
imp 13157 89
imp 13154 13158
imp 1660 13159
spec 210 6 1623
spec 13160 303 13161
mp 6775 13162 1623
mp 13140 13163 1623
mp 13144 1623 13164
+ 486 6
= 13166 168
spec 13147 1 1623
+ 306 168
= 13169 1
s 487
s 7642
= 13172 193
refl 13171
law 13174
subst 13173 487 17 1623 13175
addS 486 5
law 13177
subst 13170 13171 168 13176 13178
mp 13167 13168 13179
intro 13180
mp 13149 13165 13181
intro 13182
mp 13152 13153 13183
intro 13184
mp 13138 1623 13185
intro 13186
+ 743 0
= 13188 303
imp 13189 89
all 13190
imp 13191 89
imp 13192 89
imp 8375 13193
imp 13194 89
spec 13136 0 1623
spec 430 112 1623
mp 8375 1623 13197
* 303 193
+ 13199 0
= 13200 168
spec 13190 193 1623
+ 8085 0
= 13203 1
+ 486 303
= 7926 1
+ 64 1
+ 64 168
= 13207 13208
= 1 305
subst 2403 6 303 1623 2405
refl 303
law 13212
subst 13210 303 6 13211 13213
+ 58 6
refl 13215
law 13216
subst 13209 6 303 13214 13217
subst 13206 13166 168 13179 13218
mulS 303 1
law 13220
add0 13199
law 13222
subst 13204 13199 13205 13221 13223
subst 13204 13205 168 13219 13224
mp 13201 13202 13225
intro 13226
mp 13192 13198 13227
intro 13228
mp 13195 13196 13229
intro 13230
mp 13138 1623 13231
intro 13232
mp 13140 13187 13233
intro 13234
dne 13235
mp 13138 1623 13236
intro 13237
gen 13238
mp 490 13127 13239
intro 13240
dne 13241
intro 13242
mp 493 1623 7816
intro 13244
dne 13245
mp 485 13243 13246
mp 13121 1623 13247
intro 13248
gen 13249
mp 496 1623 13250
intro 13251
dne 13252
intro 13253
gen 13254
mp 13065 13110 13255
gen 13256
mp 499 13053 13257
intro 13258
= 8 303
imp 13260 89
all 13261
imp 13262 89
imp 13263 467
imp 376 13264
all 13265
imp 13266 471
imp 13267 89
imp 13268 89
imp 376 13269
imp 13270 89
imp 13271 89
all 13272
imp 13273 89
imp 479 13274
all 13275
= 8 0
imp 13277 89
all 13278
imp 13279 89
imp 13280 467
imp 376 13281
all 13282
imp 13283 200
imp 13284 89
imp 13285 89
imp 376 13286
imp 13287 89
imp 13288 89
all 13289
imp 13290 89
ind 479
= 59 168
imp 13293 89
all 13294
imp 13295 89
imp 13280 13296
imp 376 13297
all 13298
imp 102 89
imp 13299 13300
imp 13301 89
imp 13302 89
imp 430 13303
imp 13304 89
spec 13289 193 1623
= 372 0
imp 13307 89
all 13308
imp 13309 89
spec 181 0 1623
spec 2391 1 2392
spec 2390 0 13312
mp 376 13313 1623
mp 13280 13314 1623
mp 13310 13311 13315
intro 13316
dne 13317
intro 13318
intro 13319
gen 13320
mp 13299 1623 13321
mp 102 13322 7432
intro 13323
mp 13302 13091 13324
intro 13325
mp 13305 13306 13326
intro 13327
mp 13291 13292 13328
= 8 305
imp 13330 89
all 13331
imp 13332 89
imp 13333 467
imp 376 13334
all 13335
imp 13336 1642
imp 13337 89
imp 13338 89
imp 376 13339
imp 13340 89
imp 13341 89
all 13342
imp 13343 89
* 5 168
= 372 13345
imp 13346 89
all 13347
imp 13348 89
* 17 303
= 59 13350
imp 13351 89
all 13352
imp 13353 89
imp 13263 13354
imp 376 13355
all 13356
= 113 13345
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
imp 13357 13362
imp 13363 89
imp 13364 89
imp 13349 13365
imp 13366 89
spec 13342 12632 1623
= 372 168
imp 13369 89
all 13370
imp 13371 89
spec 441 6 2941
mp 376 13373 1623
spec 430 5 1623
mp 13372 13374 13375
mp 13349 1623 13376
imp 2403 89
= 70 112
imp 13379 89
all 13380
imp 13381 89
= 70 148
imp 13383 89
all 13384
imp 13385 89
imp 13382 13386
spec 455 1 1623
spec 454 5 13388
spec 13387 168 13389
imp 546 594
imp 376 13391
spec 13392 1 1623
mp 376 13393 1623
spec 457 17 10671
spec 209 168 10669
mp 13263 13396 1623
mp 13378 13397 1623
mp 485 13395 13398
mp 463 13394 13399
mp 467 13390 13400
mp 13354 1623 13401
intro 13402
= 64 13345
spec 13352 5 1623
= 5074 13350
subst 2810 1 168 1623 2812
* 1 303
= 486 13408
spec 66 168 1623
spec 13409 5 13410
subst 13406 168 1 13407 13411
mp 13404 13405 13412
intro 13413
mp 13354 1623 13414
intro 13415
mp 13378 13403 13416
intro 13417
dne 13418
intro 13419
intro 13420
gen 13421
mp 13357 1623 13422
= 8 13345
imp 13424 89
all 13425
imp 13426 89
spec 6568 1 6569
spec 8324 12632 13428
mp 121 13429 1623
spec 382 1 1623
spec 381 6 13431
mp 13372 13432 13375
mp 13427 13430 13433
mp 13361 13423 13434
intro 13435
mp 13364 13377 13436
intro 13437
mp 13367 13368 13438
intro 13439
intro 13440
mp 121 1623 1623
intro 13442
intro 13443
mp 472 1623 13444
intro 13445
dne 13446
mp 121 13441 13447
intro 13448
mp 470 1623 1623
intro 13450
intro 13451
mp 472 1623 13452
intro 13453
dne 13454
mp 470 13449 13455
intro 13456
mp 473 1623 1623
intro 13458
intro 13459
mp 475 1623 13460
intro 13461
dne 13462
mp 473 13457 13463
intro 13464
mp 475 1623 6736
intro 13466
dne 13467
mp 376 13465 13468
intro 13469
mp 476 13470 1623
mp 13344 1623 13471
intro 13472
gen 13473
mp 478 1623 13474
intro 13475
dne 13476
intro 13477
gen 13478
mp 13276 13329 13479
gen 13480
mp 481 13259 13481
intro 13482
+ 3816 1
= 13484 11402
imp 13485 89
all 13486
imp 13487 89
= 3871 18
imp 13489 89
all 13490
imp 13491 89
imp 13492 8322
all 13493
spec 166 5 1623
spec 13494 1 13495
spec 164 51 13496
= 169 11402
imp 13498 89
all 13499
imp 13500 89
= 13484 168
imp 13502 89
all 13503
imp 13504 89
+ 3821 1
= 13506 303
imp 13507 89
all 13508
imp 13509 89
= 13506 5
imp 13511 89
all 13512
imp 13513 89
imp 1660 13514
imp 13510 13515
+ 3858 1
= 13517 17
imp 13518 89
all 13519
imp 13520 89
= 13517 5
imp 13522 89
all 13523
imp 13524 89
imp 108 13525
imp 13521 13526
all 13527
spec 125 11402 1623
spec 13528 6 13529
spec 13516 11431 13530
= 11402 6
imp 11405 13514
spec 110 11402 1623
spec 13533 6 13534
subst 2403 6 9014 11420 2405
subst 11405 9014 6 13536 11403
mp 13532 13535 13537
mp 13505 13531 13538
= 7 11402
imp 13540 89
all 13541
imp 13542 89
= 304 168
imp 13544 89
all 13545
imp 13546 89
imp 186 1660
imp 13547 13548
spec 4667 193 4668
spec 13549 11431 13550
mp 173 13551 1623
= 193 11431
imp 11430 186
spec 110 193 1623
spec 13554 11431 13555
subst 11434 11431 372 11433 11448
subst 11430 372 11431 13557 11450
mp 13553 13556 13558
mp 13543 13552 13559
mp 13501 13539 13560
mp 13488 13497 13561
intro 13562
gen 13563
gen 13564
mp 459 13483 13565
intro 13566
= 2977 531
imp 13568 89
all 13569
imp 13570 89
* 112 64
= 13572 69
spec 13569 64 1623
* 127 9493
= 13575 1
* 444 5
* 3066 17
= 13578 5074
refl 13577
law 13580
subst 13579 444 17 1623 13581
= 1 13578
spec 3732 5 3739
subst 13583 13577 13572 13584 13581
subst 13576 13577 69 13582 13585
mp 13573 13574 13586
intro 13587
mp 13571 1623 13588
intro 13589
gen 13590
mp 447 1623 13591
intro 13592
dne 13593
intro 13594
gen 13595
gen 13596
gen 13597
mp 456 13567 13598
intro 13599
+ 10963 1
= 13601 69
imp 13602 89
all 13603
imp 13604 89
= 372 10963
imp 13606 89
all 13607
imp 13608 89
= 13601 5
imp 13610 89
all 13611
imp 13612 89
imp 13613 376
imp 13609 13614
spec 2391 10963 2392
spec 13615 59 13616
= 51 10963
= 51 1
imp 13619 376
spec 110 51 1623
spec 13620 10963 13621
= 1 10963
refl 10963
law 13624
subst 13623 10963 51 10978 13625
mp 13618 13622 13626
mp 13609 13617 13627
= 13601 148
imp 13629 89
all 13630
imp 13631 89
imp 376 13632
imp 671 13633
= 8386 3066
imp 13635 89
all 13636
imp 13637 89
imp 108 13638
imp 542 13639
all 13640
spec 8401 5 8402
spec 13641 51 13642
spec 13634 1 13643
mp 435 13644 1623
mp 376 13645 1623
mp 13605 13628 13646
intro 13647
intro 13648
gen 13649
gen 13650
mp 443 13600 13651
intro 13652
imp 97 430
spec 175 0 1623
spec 13654 1 13655
mp 97 13656 10446
gen 13657
mp 431 13653 13658
intro 13659
= 51 251
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
imp 249 13665
imp 13666 89
= 51 271
imp 13668 89
all 13669
imp 13670 89
imp 13671 89
imp 269 13672
imp 13673 89
s 3715
+ 13675 1
= 13676 285
imp 13677 89
all 13678
imp 13679 89
+ 290 3715
= 51 13681
imp 13682 89
all 13683
imp 13684 89
imp 13685 89
imp 13680 13686
imp 13687 89
imp 13674 13688
imp 395 13689
all 13690
all 13691
imp 13667 89
imp 13692 13693
imp 13694 89
imp 13695 89
imp 13667 13696
imp 13697 89
imp 13698 89
all 13699
imp 13700 89
spec 423 51 1623
s 10963
= 224 13703
imp 13704 89
all 13705
imp 13706 89
* 1 13703
+ 13708 51
= 51 13709
imp 13710 89
all 13711
imp 13712 89
imp 13713 89
imp 13707 13714
imp 13715 89
* 168 51
s 13717
= 7 13718
imp 13719 89
all 13720
imp 13721 89
* 1 13718
+ 13723 5
= 51 13724
imp 13725 89
all 13726
imp 13727 89
imp 13728 89
imp 13722 13729
imp 13730 89
s 9469
+ 13732 1
* 283 51
s 13734
= 13733 13735
imp 13736 89
all 13737
imp 13738 89
* 1 13735
+ 13740 9469
= 51 13741
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
imp 13739 13746
imp 13747 89
imp 13731 13748
imp 395 13749
all 13750
all 13751
imp 13716 89
imp 13752 13753
imp 13754 89
imp 13755 89
imp 13716 13756
imp 13757 89
spec 13699 51 1623
+ 223 0
= 13760 13703
spec 13705 0 1623
= 13760 1
+ 51 51
= 1 13703
= 13703 1
= 1 13764
= 13764 1
+ 51 0
s 13769
= 13770 193
add0 51
law 13772
refl 13770
law 13774
subst 13771 13769 51 13773 13775
addS 51 0
law 13777
subst 13768 13770 223 13776 13778
refl 13764
law 13780
subst 13767 13764 223 13779 13781
= 13703 193
refl 13703
law 13784
subst 13783 10963 51 10978 13785
subst 13766 223 13764 13782 13786
subst 13765 13703 13764 13787 13785
+ 13764 0
add0 13764
law 13790
= 13760 11436
refl 13760
law 13793
subst 13792 223 13764 13782 13794
subst 13763 13789 13764 13791 13795
subst 13763 13764 13703 13788 13796
mp 13761 13762 13797
intro 13798
mp 13707 1623 13799
* 0 13703
+ 13801 51
= 51 13802
spec 13711 0 1623
= 1 13802
= 13802 1
+ 0 51
spec 3 51 1623
= 13802 11431
= 13801 1
* 0 13764
spec 49 13764 1623
= 13801 48
refl 13801
law 13814
subst 13813 13703 13764 13787 13815
subst 13810 13811 0 13812 13816
refl 13802
law 13818
subst 13809 13801 0 13817 13819
subst 13806 13807 51 13808 13820
subst 13805 13802 51 13821 13819
mp 13803 13804 13822
intro 13823
mp 13713 13800 13824
intro 13825
mp 13716 1623 13826
mp 13752 1623 6831
mp 13716 13828 13826
intro 13829
mp 13755 13827 13830
intro 13831
mp 13758 13759 13832
intro 13833
mp 13701 13702 13834
intro 13835
gen 13836
mp 426 13660 13837
intro 13838
+ 148 1
= 13840 17
imp 13841 89
all 13842
imp 13843 89
= 113 148
imp 13845 89
all 13846
imp 13847 89
= 128 146
imp 13849 89
all 13850
imp 13851 89
= 147 5
imp 13853 89
all 13854
imp 13855 89
imp 13856 807
imp 13852 13857
spec 6568 70 6569
spec 13858 5 13859
= 128 3066
imp 13861 89
all 13862
imp 13863 89
imp 376 13864
spec 382 17 1623
spec 13865 1 13866
imp 2800 376
imp 97 13868
spec 210 0 1623
spec 13869 1 13870
mp 97 13871 10446
refl 0
law 13873
subst 191 0 1 1623 13874
mp 191 1623 13875
intro 13876
mp 2800 13872 13877
mp 376 13867 13878
mp 13848 13860 13879
= 148 1
imp 13881 13856
spec 110 70 1623
spec 13882 5 13883
mp 384 13884 1623
mp 13844 13880 13885
intro 13886
* 17 0
mul0 17
law 13889
= 148 444
refl 70
law 13892
subst 13891 1 0 1623 13893
subst 13881 13888 0 13890 13894
= 1 148
subst 13896 70 5 1623 13893
subst 4170 70 0 13895 13897
mp 1388 1623 13898
intro 13899
mp 192 13887 13900
mp 117 1623 13901
intro 13902
gen 13903
mp 386 1623 13904
intro 13905
dne 13906
intro 13907
intro 13908
gen 13909
gen 13910
mp 391 13839 13911
intro 13912
+ 8853 1
= 13914 69
imp 13915 89
all 13916
imp 13917 89
= 25 8853
imp 13919 89
all 13920
imp 13921 89
= 113 9674
imp 13923 89
all 13924
imp 13925 89
+ 9674 1
= 13927 5
imp 13928 89
all 13929
imp 13930 89
imp 13931 121
imp 13926 13932
spec 8325 8850 8326
spec 13933 59 13934
= 5 8850
imp 4170 121
spec 110 5 1623
spec 13937 8850 13938
= 1 8853
refl 8850
law 13941
subst 13940 8850 5 3522 13942
mp 13936 13939 13943
mp 13922 13935 13944
= 13927 148
imp 13946 89
all 13947
imp 13948 89
imp 376 13949
imp 10486 13950
= 147 3066
imp 13952 89
all 13953
imp 13954 89
imp 108 13955
imp 8367 13956
all 13957
= 1276 112
imp 13959 89
all 13960
imp 13961 89
* 337 17
+ 13963 1
= 13964 148
imp 13965 89
all 13966
imp 13967 89
imp 108 13968
imp 13962 13969
all 13970
all 13971
spec 157 5 1623
spec 13972 5 13973
spec 13958 51 13974
spec 13951 1 13975
mp 6767 13976 6769
mp 376 13977 1623
mp 13918 13945 13978
intro 13979
gen 13980
gen 13981
mp 383 13913 13982
intro 13983
mp 362 1623 1623
intro 13985
intro 13986
mp 364 1623 13987
intro 13988
dne 13989
mp 359 1623 1623
intro 13991
intro 13992
mp 361 13990 13993
intro 13994
dne 13995
mp 228 13996 1623
mp 232 13997 1623
intro 13998
intro 13999
intro 14000
gen 14001
gen 14002
gen 14003
mp 371 13984 14004
intro 14005
imp 2810 89
spec 209 5 10669
imp 471 463
spec 206 5 1623
spec 14009 1 14010
mp 200 14011 1623
mp 204 14008 14012
spec 13937 1 13938
subst 2810 1 5 1623 2812
mp 104 14014 14015
mp 108 1623 14016
intro 14017
mp 14007 14013 14018
intro 14019
gen 14020
gen 14021
mp 222 14006 14022
intro 14023
spec 4667 1 4668
spec 1662 5 14025
spec 5721 1 5722
mp 108 14027 1623
mp 187 14028 1623
mp 186 14026 14029
mp 204 14030 1623
mp 6812 6813 14031
intro 14032
dne 14033
intro 14034
intro 14035
gen 14036
gen 14037
mp 215 14024 14038
intro 14039
mp 192 12947 1623
= 735 112
imp 14042 89
all 14043
imp 14044 89
spec 14043 1 1623
+ 305 5
= 14047 1
= 1 133
refl 135
law 14050
subst 14049 135 17 1623 14051
subst 4341 17 135 14052 4349
= 14047 128
+ 51 3817
+ 112 193
+ 127 6
= 1 14057
= 14057 1
+ 127 9014
= 14060 1
+ 51 3870
= 14062 372
spec 9244 1 9245
refl 3849
law 14065
subst 14063 113 3817 14064 14066
+ 127 372
+ 51 128
= 14068 14069
spec 9256 51 9257
spec 14070 1 14071
subst 14061 3849 14055 14067 14072
= 14057 128
refl 14056
law 14075
subst 14074 193 372 11450 14076
subst 14059 3848 14055 14073 14077
subst 14058 14056 14055 14078 14076
+ 3790 1
+ 3846 5
= 14081 1
+ 3846 1
= 14083 14069
spec 10838 112 10839
spec 14084 1 14085
subst 14082 3849 14055 14067 14086
= 14047 13
refl 304
law 14089
subst 14088 303 3790 9848 14090
subst 14048 14080 14055 14087 14091
subst 14048 14055 14056 14079 14092
subst 14054 193 5 12186 14093
subst 14048 135 17 14053 14094
mp 1653 14046 14095
intro 14096
mp 14045 1623 14097
intro 14098
gen 14099
mp 196 14041 14100
intro 14101
dne 14102
mp 1656 1623 14103
intro 14104
= 112 113
subst 14106 0 1 2813 3561
subst 4950 25 5 1623 14107
mp 37 1623 14108
intro 14109
dne 14110
mp 1656 1623 14111
intro 14112
mp 192 14105 14113
intro 14114
dne 14115
mp 1656 1623 14116
intro 14117
gen 14118
mp 107 1623 14119
intro 14120
dne 14121
intro 14122
intro 14123
gen 14124
gen 14125
mp 211 14040 14126
intro 14127
imp 186 89
= 8 168
imp 14130 89
all 14131
imp 14132 89
imp 14129 14133
all 14134
imp 206 14135
all 14136
imp 97 89
imp 14138 13280
all 14139
ind 206
mp 97 1623 10446
intro 14142
dne 14143
intro 14144
gen 14145
mp 14140 14141 14146
= 25 303
imp 14148 89
all 14149
imp 14150 89
spec 175 1 1623
spec 174 17 14152
imp 1642 546
spec 14154 1 1623
= 735 6
imp 14156 89
all 14157
imp 14158 89
imp 807 14159
spec 175 17 1623
spec 14160 1 14161
mp 121 14162 1623
subst 4664 193 5 12186 14163
mp 1656 1623 14164
intro 14165
mp 471 14155 14166
mp 463 14153 14167
subst 13333 193 5 12186 14168
mp 14151 1623 14169
intro 14170
gen 14171
mp 196 14041 14172
intro 14173
dne 14174
mp 14133 1623 14175
intro 14176
spec 97 6 1623
subst 13263 0 1 2813 14178
mp 14133 1623 14179
intro 14180
mp 192 14177 14181
intro 14182
dne 14183
intro 14184
gen 14185
intro 14186
gen 14187
mp 14137 14147 14188
mp 207 14128 14189
intro 14190
= 193 0
imp 14192 89
= 6 193
imp 14194 89
all 14195
imp 14196 89
imp 14193 14197
imp 198 14198
all 14199
= 0 0
imp 14201 89
= 0 193
imp 14203 89
all 14204
imp 14205 89
imp 14202 14206
ind 198
mp 14201 1623 13874
intro 14209
dne 14210
intro 14211
mp 14207 14208 14212
= 193 193
spec 14195 1 1623
refl 193
law 14216
mp 14214 14215 14217
intro 14218
intro 14219
intro 14220
gen 14221
mp 14200 14213 14222
mp 199 14191 14223
intro 14224
mp 186 14026 1623
spec 110 1 1623
spec 109 5 14227
subst 2931 5 1 1623 2939
mp 2810 14228 14229
mp 204 14226 14230
mp 6812 6813 14231
intro 14232
intro 14233
gen 14234
gen 14235
mp 190 14225 14236
intro 14237
nz 1
law 14239
+ 5 193
= 14241 11406
+ 1 6
= 14243 11436
= 6 0
imp 14244 14245
+ 1 168
= 14247 13
= 168 5
imp 14248 14249
all 14250
spec 46 193 1623
spec 14251 0 14252
spec 14246 5 14253
+ 17 6
= 14255 1
= 1 3554
refl 11406
law 14258
subst 14257 11406 5 11410 14259
subst 11386 5 11406 14260 1623
+ 17 9014
= 14262 1
+ 17 372
= 14264 11395
spec 9098 51 9099
spec 14265 1 14266
subst 14263 10304 11383 11393 14267
= 14255 25
refl 14241
law 14270
subst 14269 193 372 11450 14271
subst 14256 10303 11383 14268 14272
subst 14256 11383 7 11425 14273
subst 14256 7 11406 14261 14274
mp 14242 14254 14275
mp 14192 14240 14276
mp 89 1623 14277
intro 14278
gen 14279
mp 179 1623 14280
intro 14281
dne 14282
intro 14283
gen 14284
mp 182 14238 14285
intro 14286
spec 13545 1 1623
+ 303 5
= 14289 193
= 1 135
refl 25
law 14292
subst 14291 25 5 1623 14293
subst 2931 5 25 14294 2939
= 14289 1
+ 51 42
s 25
s 135
= 1 14299
= 14299 1
+ 42 51
+ 5 112
+ 14303 51
= 14304 1
+ 1 3788
spec 10305 17 10307
+ 1 3816
+ 5 3821
= 14309 8
refl 14308
law 14311
subst 14310 3816 3788 3820 14312
+ 14303 1
= 14314 9096
spec 22 17 8799
spec 14315 51 14316
subst 14305 14308 14306 14313 14317
subst 14305 14306 14297 14307 14318
s 42
= 1 14304
+ 42 0
s 14322
+ 14303 0
s 14324
= 14325 193
add0 42
law 14327
refl 14323
law 14329
subst 14326 14322 42 14328 14330
addS 42 0
law 14332
subst 14305 14323 14320 14331 14333
refl 14302
law 14335
subst 14321 14302 14320 14334 14336
= 14299 193
spec 3818 1 3819
refl 14298
law 14340
subst 14338 25 42 14339 14341
subst 14301 14320 14302 14337 14342
subst 14301 14302 14297 14319 14343
subst 14300 14298 14297 14344 14341
+ 3790 5
= 14346 1
+ 51 135
= 14348 372
refl 11395
law 14350
subst 14349 25 42 14339 14351
= 14080 3849
spec 10838 17 10839
spec 14353 1 14354
subst 14347 11395 14297 14352 14355
= 14289 13
refl 169
law 14358
subst 14357 168 3788 3836 14359
subst 14296 11394 14297 14356 14360
subst 14296 14297 14298 14345 14361
subst 14290 25 5 14295 14362
mp 170 14288 14363
intro 14364
mp 13547 1623 14365
intro 14366
gen 14367
mp 107 1623 14368
intro 14369
dne 14370
intro 14371
gen 14372
gen 14373
mp 176 14287 14374
intro 14375
spec 130 1 1623
+ 113 5
= 14378 18
= 3871 113
= 3870 112
imp 14380 14381
= 6279 8
= 6278 5
imp 14383 14384
all 14385
spec 40 113 1623
spec 14386 17 14387
spec 14382 5 14388
+ 3870 17
= 14390 1
+ 1 14303
+ 133 5
= 1 14393
= 14393 1
+ 3783 5
= 14396 1
+ 5 3817
spec 32 112 9114
+ 17 3870
= 14400 25
refl 9096
law 14402
subst 14401 113 3817 14064 14403
+ 3783 1
+ 17 128
= 14405 14406
spec 8756 112 8757
spec 14407 1 14408
subst 14397 9096 14398 14404 14409
subst 14397 14398 14392 14399 14410
= 14393 13
spec 9244 5 9245
refl 159
law 14414
subst 14412 135 14303 14413 14415
subst 14395 14314 14392 14411 14416
subst 14394 159 14392 14417 14415
+ 3817 5
+ 5 127
+ 14420 17
= 14421 1
+ 1 135
+ 5 133
= 14424 8
refl 14423
law 14426
subst 14425 135 14303 14413 14427
+ 14420 1
= 14429 3852
spec 22 112 8799
spec 14430 5 14431
subst 14422 14423 14392 14428 14432
= 14390 42
refl 14378
law 14435
subst 14434 113 3817 14064 14436
subst 14391 14419 14392 14433 14437
subst 14391 14392 159 14418 14438
subst 14391 159 18 1623 14439
mp 14379 14389 14440
mp 114 14377 14441
intro 14442
mp 132 1623 14443
intro 14444
gen 14445
mp 162 1623 14446
intro 14447
dne 14448
intro 14449
gen 14450
gen 14451
gen 14452
mp 167 14376 14453
intro 14454
+ 1159 1
= 14456 146
imp 14457 89
all 14458
imp 14459 89
+ 3633 1
= 14461 1159
imp 14462 89
all 14463
imp 14464 89
+ 9469 2977
+ 1159 14466
= 14467 146
spec 14463 14466 1623
+ 5243 64
+ 3633 14470
= 14471 1109
= 1 8643
refl 653
law 14474
subst 14473 653 127 1623 14475
subst 7611 127 653 14476 7613
* 8643 5
+ 5243 14478
+ 3633 14479
* 8643 1
= 14480 14481
= 1 3870
refl 113
law 14484
subst 14483 113 17 1623 14485
subst 4341 17 113 14486 4349
= 14480 1
+ 9469 948
+ 2917 14489
+ 64 14490
* 653 113
* 8643 3870
= 1 14493
= 14493 1
+ 5 337
* 14496 3817
+ 17 259
* 14498 14420
= 14499 1
+ 64 9469
+ 2917 948
+ 14501 14502
+ 9493 5243
+ 988 5151
+ 14504 14505
= 14506 1
+ 9469 14502
+ 64 14508
+ 5243 14505
+ 9493 14510
= 14511 9511
+ 5243 8726
+ 988 10823
= 14513 14514
spec 11857 2917 11858
spec 14515 948 14516
refl 14509
law 14518
subst 14512 14508 14490 14517 14519
+ 14504 1
+ 9493 10823
= 14521 14522
spec 9621 9469 9622
spec 14523 14502 14524
subst 14507 14509 14491 14520 14525
* 5 3817
* 337 3817
+ 14527 14528
* 17 14420
* 259 14420
+ 14530 14531
= 14532 1
+ 14501 14528
+ 14504 14531
= 14535 14521
= 14531 1
+ 2982 1159
+ 9321 3633
= 14539 1
+ 2917 1159
+ 988 3633
= 14542 8726
spec 9328 112 9329
refl 14541
law 14545
subst 14543 1159 948 14544 14546
+ 1 3633
= 14539 14548
refl 14538
law 14550
subst 14549 2982 2917 9330 14551
subst 14540 14541 14502 14547 14552
* 259 8
+ 9321 9327
= 14554 14555
* 696 8
* 696 5
+ 14558 12001
= 14557 14559
all 14560
spec 74 337 1623
spec 14561 1 14562
spec 14556 112 14563
subst 14537 14538 14502 14553 14564
refl 14534
law 14566
subst 14536 14528 14502 14565 14567
+ 1 14531
= 14532 14569
= 14530 1
+ 59 9469
+ 69 5243
= 14573 11694
refl 14572
law 14575
subst 14574 59 64 10883 14576
spec 8867 1 8868
spec 72 112 14578
subst 14571 14572 14501 14577 14579
refl 14529
law 14581
subst 14570 14527 14501 14580 14582
subst 14533 14534 14503 14568 14583
* 14498 1
+ 70 9327
= 14585 14586
* 135 1
+ 444 59
= 14588 14589
all 14590
spec 80 5 1623
spec 14591 337 14592
spec 14587 3817 14593
subst 14500 14529 14503 14584 14594
subst 14500 14503 14491 14526 14595
* 14496 113
* 14498 3870
= 14598 14585
refl 14597
law 14600
subst 14599 113 3817 14064 14601
* 1 3870
= 14493 14603
spec 8959 5 8960
refl 14492
law 14606
subst 14604 653 14496 14605 14607
subst 14495 14597 14497 14602 14608
subst 14495 14497 14491 14596 14609
subst 14494 14492 14491 14610 14607
+ 2917 9469
+ 64 14612
+ 948 14613
+ 988 5243
+ 9493 14615
+ 5151 14616
= 14617 1
+ 948 14612
+ 64 14619
+ 5151 14615
+ 9493 14621
= 14622 9511
= 14621 1
+ 948 9469
+ 2917 14625
+ 5151 5243
+ 988 14627
= 14628 8726
+ 5151 1
+ 1 5151
= 14630 14631
spec 15 948 1623
spec 14632 9469 14633
refl 14626
law 14635
subst 14629 14625 14489 14634 14636
+ 5151 8726
+ 988 14630
= 14638 14639
+ 5178 8
+ 5178 1
+ 5 14642
= 14641 14643
all 14644
spec 34 948 1623
spec 14645 2917 14646
spec 14640 9469 14647
subst 14624 14626 14490 14637 14648
refl 14620
law 14650
subst 14623 14619 14490 14649 14651
+ 5151 9511
+ 9493 14630
= 14653 14654
spec 14645 64 14646
spec 14655 14612 14656
subst 14618 14620 14491 14652 14657
* 653 1
+ 9469 14659
+ 948 14660
+ 5151 14479
= 14662 14630
= 14479 1
+ 64 2917
+ 9469 14665
+ 9493 988
+ 5243 14667
= 14668 1
+ 9469 2917
+ 64 14670
+ 5243 988
+ 9493 14672
= 14673 9511
spec 11695 2917 11696
refl 14671
law 14676
subst 14674 14670 14612 14675 14677
+ 5243 9511
= 14679 14522
spec 11857 64 11858
spec 14680 2917 14681
subst 14669 14671 14613 14678 14682
= 14479 10823
= 14478 1
* 14496 1
* 14498 5
= 14687 1
+ 59 2982
+ 69 9321
= 14690 1
+ 64 2982
+ 9493 9321
= 14693 9511
refl 14692
law 14695
subst 14694 2982 2917 9330 14696
= 14690 9334
refl 14689
law 14699
subst 14698 59 64 10883 14700
subst 14691 14692 14665 14697 14701
spec 14587 1 14593
subst 14688 14689 14665 14702 14703
= 14478 64
refl 14659
law 14706
subst 14705 653 14496 14605 14707
subst 14685 14686 14665 14704 14708
refl 14660
law 14710
subst 14684 14659 14665 14709 14711
subst 14664 14666 14613 14683 14712
refl 14661
law 14714
subst 14663 14660 14613 14713 14715
+ 1 14479
= 14480 14717
+ 1159 14660
refl 14719
law 14720
subst 14718 1159 948 14544 14721
subst 14488 14661 14614 14716 14722
subst 14488 14614 14491 14658 14723
subst 14488 14491 14492 14611 14724
subst 14482 113 17 14487 14725
subst 14472 653 127 14477 14726
mp 14468 14469 14727
intro 14728
mp 14465 1623 14729
intro 14730
gen 14731
mp 116 1623 14732
intro 14733
dne 14734
mp 14460 1623 14735
intro 14736
gen 14737
mp 131 1623 14738
intro 14739
dne 14740
intro 14741
intro 14742
gen 14743
gen 14744
gen 14745
gen 14746
mp 158 14455 14747
intro 14748
+ 3780 1
= 14750 133
imp 14751 89
all 14752
imp 14753 89
+ 1162 1
= 14755 3780
imp 14756 89
all 14757
imp 14758 89
+ 3780 8
= 14760 133
spec 14757 8 1623
+ 1162 18
= 14763 3817
+ 8643 1
= 14763 14765
= 14763 1
+ 5 3843
+ 1 14768
+ 653 113
+ 8643 3870
= 1 14771
= 14771 1
+ 14496 3817
+ 14498 14420
= 14775 1
+ 1 3843
+ 5 14777
spec 32 3843 9114
+ 337 3817
+ 5 14780
+ 259 14420
+ 17 14782
= 14783 25
= 14782 1
+ 1 3780
+ 5 1162
= 14787 8
spec 8959 112 8960
refl 14786
law 14790
subst 14788 3780 3843 14789 14791
+ 696 8
+ 5 1516
= 14793 14794
all 14795
spec 34 337 1623
spec 14796 1 14797
spec 3808 112 14798
subst 14785 14786 14777 14792 14799
refl 14781
law 14801
subst 14784 14780 14777 14800 14802
+ 14498 1
+ 17 1328
= 14804 14805
spec 8756 337 8757
spec 14806 3817 14807
subst 14776 14781 14778 14803 14808
subst 14776 14778 14769 14779 14809
+ 14496 113
+ 14498 3870
= 14812 14804
refl 14811
law 14814
subst 14813 113 3817 14064 14815
+ 1 3870
= 14771 14817
refl 14770
law 14819
subst 14818 653 14496 14605 14820
subst 14773 14811 14774 14816 14821
subst 14773 14774 14769 14810 14822
subst 14772 14770 14769 14823 14820
+ 3843 13
+ 127 259
+ 14826 8808
= 14827 1
+ 1 14496
+ 112 14829
+ 5 14498
+ 127 14831
= 14832 1
+ 112 14496
+ 1 14834
+ 127 14498
+ 5 14836
= 14837 8
+ 127 25
= 14839 14406
spec 9256 5 9257
spec 14840 337 14841
refl 14835
law 14843
subst 14838 14834 14768 14842 14844
spec 3853 14496 9264
subst 14833 14835 14769 14845 14846
+ 337 13
+ 112 14848
+ 259 8808
+ 127 14850
= 14851 128
= 14850 1
+ 1 653
+ 5 8643
= 14855 8
refl 14854
law 14857
subst 14856 653 14496 14605 14858
spec 3808 5 14798
subst 14853 14854 14829 14859 14860
refl 14849
law 14862
subst 14852 14848 14829 14861 14863
+ 14826 1
+ 127 1328
= 14865 14866
+ 653 1
= 14868 9253
all 14869
spec 23 112 1623
spec 14870 337 14871
spec 14867 13 14872
subst 14828 14849 14830 14864 14873
subst 14828 14830 14769 14847 14874
+ 3843 8
+ 14826 18
= 14877 14865
refl 14876
law 14879
subst 14878 8 13 9056 14880
+ 1 18
= 14763 14882
refl 14760
law 14884
subst 14883 3780 3843 14789 14885
subst 14767 14876 14825 14881 14886
subst 14767 14825 14769 14875 14887
subst 14767 14769 14770 14824 14888
subst 14766 113 17 14487 14889
subst 14764 653 127 14477 14890
mp 14761 14762 14891
intro 14892
mp 14759 1623 14893
intro 14894
gen 14895
mp 116 1623 14896
intro 14897
dne 14898
mp 14754 1623 14899
intro 14900
gen 14901
mp 131 1623 14902
intro 14903
dne 14904
intro 14905
intro 14906
gen 14907
gen 14908
gen 14909
gen 14910
mp 145 14749 14911
intro 14912
= 3851 17
spec 13960 8 1623
+ 337 18
= 14916 1
= 14916 13
= 1 6278
subst 14919 3870 112 1623 6400
refl 112
law 14921
subst 10629 112 3870 14920 14922
+ 1 14420
+ 6278 5
= 1 14925
= 14925 1
+ 6572 5
= 14928 1
+ 5 7644
spec 32 127 9114
+ 17 653
= 14932 25
spec 3797 1 3798
refl 3852
law 14935
subst 14933 128 7644 14934 14936
+ 6572 1
+ 17 1276
= 14938 14939
spec 8756 127 8757
spec 14940 1 14941
subst 14929 3852 14930 14937 14942
subst 14929 14930 14924 14931 14943
= 14925 13
spec 3797 5 3798
refl 3871
law 14947
subst 14945 3870 14420 14946 14948
subst 14927 14429 14924 14944 14949
subst 14926 3871 14924 14950 14948
+ 127 13
+ 337 8808
= 14953 1
+ 5 6278
= 14955 8
refl 14817
law 14957
subst 14956 3870 14420 14946 14958
spec 3809 1 3810
spec 9255 5 14960
subst 14954 14817 14924 14959 14961
= 14916 1276
refl 3851
law 14964
subst 14963 8 13 9056 14965
subst 14917 14952 14924 14962 14966
subst 14917 14924 3871 14951 14967
subst 14918 3870 112 14923 14968
subst 14917 113 17 14487 14969
mp 14914 14915 14970
intro 14971
mp 13962 1623 14972
intro 14973
gen 14974
mp 116 1623 14975
intro 14976
dne 14977
mp 8322 1623 14978
intro 14979
gen 14980
mp 116 1623 14981
intro 14982
dne 14983
intro 14984
intro 14985
gen 14986
gen 14987
gen 14988
mp 126 14913 14989
intro 14990
= 11406 1
spec 106 0 1623
= 3554 1
subst 14994 5 1 1623 11410
mp 14992 14993 14995
intro 14996
intro 14997
gen 14998
gen 14999
mp 111 14991 15000
intro 15001
= 11431 193
spec 100 51 1623
= 1 6
subst 15005 193 372 11450 14217
subst 11435 372 193 15006 11433
mp 15003 15004 15007
intro 15008
gen 15009
mp 103 15002 15010
intro 15011
spec 95 1 1623
spec 3 1 1623
mp 3 15013 15014
intro 15015
gen 15016
mp 98 15012 15017
intro 15018
= 11436 1
spec 90 0 1623
mp 15020 15021 11440
intro 15022
gen 15023
mp 93 15019 15024
intro 15025
* 69 193
* 5 193
* 17 15028
= 15027 15029
imp 84 15030
all 15031
* 59 0
* 1 0
* 5 15034
= 15033 15035
ind 84
* 69 0
= 15038 1
* 5 0
= 13888 70
= 1 15040
mul0 1
law 15043
refl 15034
law 15045
subst 15042 15034 0 15044 15046
refl 15040
law 15048
subst 15041 0 15034 15047 15049
= 1 13888
mul0 5
law 15052
subst 15051 15040 0 15053 15049
subst 2799 15040 15035 15050 15054
mul0 59
law 15056
subst 15039 0 15035 15055 15057
mp 15036 15037 15058
* 531 6
= 15060 1
+ 82 69
* 531 5
+ 15063 531
= 15064 1
+ 83 69
+ 12108 531
= 15067 1
+ 59 5
* 17 15069
+ 69 17
* 112 15071
= 15072 444
* 17 6
= 1 15074
mulS 5 1
law 15076
refl 15028
law 15078
subst 15075 15028 15069 15077 15079
refl 15070
law 15081
subst 15073 15069 15028 15080 15082
= 1 15072
+ 69 1
* 112 15085
+ 12108 444
= 15086 15087
spec 9687 59 9688
spec 15088 5 15089
subst 15084 15070 15066 15090 15082
subst 15068 15070 15029 15083 15091
= 15064 11188
refl 15062
law 15094
subst 15093 82 83 1623 15095
subst 15065 15066 15029 15092 15096
mulS 69 1
law 15098
subst 15061 15062 15029 15097 15099
intro 15100
gen 15101
mp 15032 15059 15102
gen 15103
gen 15104
mp 87 15026 15105
intro 15106
+ 112 17
* 15108 5
= 15109 1
* 1 18
* 5 15108
= 15112 1
+ 5074 64
+ 9469 9493
= 15115 1
+ 70 64
+ 148 9493
= 15118 13840
spec 66 1 1623
spec 65 5 15120
refl 15117
law 15122
subst 15119 64 59 15121 15123
+ 1 9493
= 15115 15125
spec 65 17 15120
refl 15114
law 15128
subst 15126 5074 70 15127 15129
subst 15116 15117 77 15124 15130
* 5 113
+ 9469 59
= 15132 15133
spec 73 17 8903
spec 15134 5 15135
subst 15113 15114 77 15131 15136
* 15108 1
* 1 15108
= 15138 15139
spec 66 18 1623
spec 15140 1 15141
subst 15110 15111 77 15137 15142
gen 15143
gen 15144
gen 15145
mp 81 15107 15146
intro 15147
* 17 14241
* 17 193
+ 69 15150
= 15149 15151
imp 72 15152
all 15153
* 5 11436
+ 59 15040
= 15155 15156
ind 72
* 17 11406
= 15159 1
= 69 1
+ 59 0
+ 69 0
= 15163 15085
refl 15162
law 15165
subst 15164 0 15040 15054 15166
= 1 15163
add0 59
law 15169
subst 15168 15162 59 15170 15166
subst 15161 15162 15156 15167 15171
= 15159 70
refl 15155
law 15174
subst 15173 11436 1 11440 15175
subst 15160 59 15156 15172 15176
mp 15157 15158 15177
* 112 14255
= 15179 1
* 17 9
s 18
* 112 15182
= 15183 1
+ 68 17
* 112 18
+ 15186 112
= 15187 1
+ 71 17
+ 531 148
+ 15190 112
= 15191 1
+ 70 17
+ 69 15193
+ 148 112
+ 531 15195
+ 531 1
= 15196 15197
* 112 6
= 1 15199
mulS 17 1
law 15201
refl 15150
law 15203
subst 15200 15150 15193 15202 15204
refl 15194
law 15206
subst 15198 15193 15150 15205 15207
+ 15190 1
+ 531 13840
= 15209 15210
+ 3429 5
+ 15212 1
+ 3429 8
= 15213 15214
all 15215
spec 23 69 1623
spec 15216 70 15217
spec 15211 17 15218
subst 15192 15194 15151 15208 15219
= 15187 3817
refl 15185
law 15222
subst 15221 68 71 1623 15223
subst 15188 15189 15151 15220 15224
mulS 17 8
law 15226
subst 15184 15185 15151 15225 15227
= 15179 444
addS 5 1
law 15230
refl 15149
law 15232
subst 15229 14241 9 15231 15233
subst 15180 15181 15151 15228 15234
intro 15235
gen 15236
mp 15154 15178 15237
gen 15238
gen 15239
mp 75 15148 15240
intro 15241
= 15028 12968
imp 65 15243
all 15244
= 15034 48
ind 65
= 15040 1
* 0 5
= 1 15249
spec 49 1 1623
refl 48
law 15252
subst 15250 48 0 15251 15253
subst 15248 0 48 15254 15044
mp 15246 15247 15255
= 15074 1
= 15071 1
+ 64 5
* 6 17
= 1 15260
spec 62 1 1623
spec 61 5 15262
refl 12968
law 15264
subst 15261 12968 15259 15263 15265
= 15071 42
refl 15069
law 15268
subst 15267 59 64 1623 15269
subst 15258 15259 12968 15266 15270
subst 15257 15069 12968 15271 15077
intro 15272
gen 15273
mp 15245 15256 15274
gen 15275
mp 67 15242 15276
intro 15277
* 6 193
+ 15028 193
= 15279 15280
imp 61 15281
all 15282
+ 15034 0
= 13092 15284
ind 61
= 13096 1
+ 15040 0
= 1 15288
add0 15034
law 15290
refl 15284
law 15292
subst 15289 15284 15034 15291 15293
subst 2799 15034 15284 15294 15047
subst 15287 0 15284 15295 13100
mp 15285 15286 15296
* 168 6
= 15298 1
+ 11659 168
= 15300 1
+ 60 6
+ 69 5
+ 15303 168
= 15304 1
+ 60 5
s 15306
+ 15303 17
s 15308
= 15309 1
+ 15069 1
s 15311
+ 15071 5
s 15313
= 15314 1
+ 15069 193
+ 15071 6
= 15317 14243
refl 15316
law 15319
subst 15318 15069 15028 15080 15320
= 1 15317
addS 15069 1
law 15323
subst 15322 15316 15312 15324 15320
subst 15315 15316 15280 15321 15325
= 15309 193
+ 15303 1
+ 15085 5
= 15328 15329
+ 623 1
+ 15197 5
= 15331 15332
all 15333
spec 29 59 1623
spec 15334 1 15335
spec 15330 5 15336
refl 15307
law 15338
subst 15327 15306 15311 15337 15339
subst 15310 15312 15280 15326 15340
addS 60 5
law 15342
subst 15305 15307 15280 15341 15343
= 15300 14247
subst 15345 58 60 1623 13217
subst 15301 15302 15280 15344 15346
mulS 6 1
law 15348
subst 15299 13215 15280 15347 15349
intro 15350
gen 15351
mp 15283 15297 15352
gen 15353
mp 63 15278 15354
intro 15355
* 51 193
= 15357 193
imp 56 15358
all 15359
* 51 0
= 15361 0
ind 56
mul0 51
law 15364
mp 15362 15363 15365
* 51 6
= 15367 1
+ 55 51
+ 244 51
= 15370 1
+ 55 0
s 15372
+ 244 0
s 15374
= 15375 1
s 55
= 245 193
refl 15377
law 15379
subst 15378 55 1 1623 15380
= 15375 193
add0 55
law 15383
refl 15373
law 15385
subst 15382 15372 55 15384 15386
subst 15376 15377 193 15381 15387
addS 55 0
law 15389
subst 15371 15373 193 15388 15390
mulS 51 1
law 15392
subst 15368 15369 193 15391 15393
intro 15394
gen 15395
mp 15360 15366 15396
mp 57 15356 15397
intro 15398
= 8850 1
+ 15034 1
+ 15040 5
= 15402 1
= 15402 13
refl 15401
law 15405
subst 15404 15034 0 15044 15406
subst 15403 2 1 15014 15407
mulS 1 0
law 15409
subst 15400 15401 1 15408 15410
gen 15411
mp 54 15399 15412
intro 15413
* 0 193
= 15415 0
imp 49 15416
all 15417
* 0 0
= 15419 0
ind 49
mul0 0
law 15422
mp 15420 15421 15423
* 0 6
= 15425 1
+ 48 0
+ 15249 0
= 15428 1
add0 48
law 15430
subst 15429 48 0 1623 15431
mulS 0 1
law 15433
subst 15426 15427 0 15432 15434
intro 15435
gen 15436
mp 15418 15424 15437
mp 50 15414 15438
intro 15439
= 113 25
imp 15441 4337
= 128 8
= 127 5
imp 15443 15444
all 15445
spec 40 17 1623
spec 15446 5 15447
spec 15442 1 15448
= 135 1
= 14303 1
spec 14 5 11432
subst 15451 13 8 15452 1623
subst 15450 42 8 15453 14339
mp 36 15449 15454
intro 15455
gen 15456
gen 15457
gen 15458
mp 47 15440 15459
intro 15460
+ 17 193
= 15462 14241
imp 15463 37
imp 38 15464
all 15465
= 11406 11436
imp 15467 104
ind 38
subst 14994 11436 1 11440 1623
subst 4170 11406 1 15470 14260
intro 15471
mp 15468 15469 15472
= 14298 9
inj 25 8
law 15475
+ 112 6
= 15477 1
subst 15478 14241 9 15231 1623
= 1 15477
addS 17 1
law 15481
refl 15462
law 15483
subst 15480 15462 14298 15482 15484
subst 14301 15462 9 15479 15485
mp 15474 15476 15486
mp 36 1623 15487
intro 15488
intro 15489
gen 15490
mp 15466 15473 15491
gen 15492
gen 15493
mp 41 15461 15494
intro 15495
+ 112 18
= 15497 1
+ 15108 5
= 15499 1
+ 8808 1
+ 17 112
+ 15502 1
= 15503 9538
spec 8756 17 8757
spec 15504 1 15505
= 15499 13
spec 3818 5 3819
refl 19
law 15509
subst 15507 18 8808 15508 15510
subst 15500 15501 31 15506 15511
= 1 15499
+ 15108 1
= 15514 9537
spec 3873 5 3874
spec 15515 1 15516
subst 15513 19 20 15517 15510
subst 15498 19 31 15512 15518
gen 15519
gen 15520
gen 15521
mp 35 15496 15522
intro 15523
+ 17 13
+ 135 17
= 1 15526
spec 3873 1 3874
spec 8755 5 15528
refl 26
law 15530
subst 15527 26 15525 15529 15531
= 15497 113
refl 20
law 15534
subst 15533 8 13 9056 15535
subst 15498 15525 26 15532 15536
subst 15500 20 26 15537 15517
gen 15538
gen 15539
gen 15540
mp 30 15524 15541
intro 15542
+ 18 193
+ 17 14241
= 15544 15545
imp 21 15546
all 15547
+ 8 0
+ 5 11436
= 15549 15550
ind 21
+ 18 0
= 15553 1
= 18 25
= 1 11406
refl 11436
law 15557
subst 15556 11436 1 11440 15558
refl 8
law 15560
subst 15555 1 11436 15559 15561
add0 8
law 15563
subst 15554 8 15550 15562 15564
mp 15551 15552 15565
+ 15108 6
= 15567 1
s 19
s 15499
= 15570 1
s 20
s 15497
= 15573 1
+ 17 9
+ 112 15182
= 15576 113
= 1 14255
subst 15578 14241 9 15231 14271
refl 15575
law 15580
subst 15577 9 14241 15579 15581
= 1 15576
addS 17 8
law 15584
subst 15583 15575 15572 15585 15581
subst 15574 15575 15545 15582 15586
= 15570 193
refl 15569
law 15589
subst 15588 19 20 1623 15590
subst 15571 15572 15545 15587 15591
addS 18 1
law 15593
subst 15568 15569 15545 15592 15594
intro 15595
gen 15596
mp 15548 15566 15597
gen 15598
gen 15599
mp 24 15543 15600
intro 15601
= 14241 11378
imp 14 15603
all 15604
= 11436 2
ind 14
+ 0 5
= 1 15608
refl 2
law 15610
subst 15609 2 1 15014 15611
subst 14992 1 2 15612 11440
mp 15606 15607 15613
= 15182 1
s 13
= 1 11381
spec 11 1 1623
spec 10 5 15618
subst 15617 11378 15616 15619 11452
= 15182 193
refl 9
law 15622
subst 15621 8 13 1623 15623
subst 15615 15616 11378 15620 15624
subst 14256 9 11378 15625 15231
intro 15626
gen 15627
mp 15605 15614 15628
gen 15629
mp 16 15602 15630
intro 15631
+ 6 193
s 14241
= 15633 15634
imp 10 15635
all 15636
+ 193 0
= 15638 11437
ind 10
+ 6 0
= 15641 1
subst 14194 1 11436 15559 14217
add0 193
law 15644
subst 15642 193 11437 15643 15645
mp 15639 15640 15646
+ 168 6
= 15648 1
s 7
s 11384
= 15651 1
s 9
s 15182
= 15654 193
refl 15653
law 15656
subst 15655 9 14241 15579 15657
= 15651 193
refl 15650
law 15660
subst 15659 7 9 1623 15661
subst 15652 15653 15634 15658 15662
addS 6 1
law 15664
subst 15649 15650 15634 15663 15665
intro 15666
gen 15667
mp 15637 15647 15668
gen 15669
mp 12 15632 15670
intro 15671
+ 0 193
= 15673 193
imp 3 15674
all 15675
+ 0 0
= 15677 0
ind 3
add0 0
law 15680
mp 15678 15679 15681
+ 0 6
= 15683 1
s 2
s 15608
= 15686 193
refl 15685
law 15688
subst 15687 2 1 1623 15689
addS 0 1
law 15691
subst 15684 15685 193 15690 15692
intro 15693
gen 15694
mp 15676 15682 15695
mp 4 15672 15696"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 6 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 4 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((∀ n3 : Nat, (((n1 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((Nat.succ n3) = n2) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → ((((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((∃ n3 : Nat, ((n1 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → (∃ n3 : Nat, (∃ n4 : Nat, (((Nat.succ n3) = n2) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (∃ n5 : Nat, ((n1 + n5) = (n4 * n0)))))))))))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)))))))) :=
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
