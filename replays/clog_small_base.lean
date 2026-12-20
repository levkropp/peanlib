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
  peanis_table% "v n2
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
= 3 3
imp 9 10
v n1
+ 12 1
= 13 4
imp 14 6
all 15
imp 16 6
imp 17 10
s 4
+ 19 1
= 20 0
imp 21 6
all 22
imp 23 6
= 20 12
imp 25 6
all 26
imp 27 6
s 12
= 29 3
* 4 12
s 31
= 20 32
imp 33 6
all 34
imp 35 6
* 1 32
+ 37 4
= 0 38
imp 39 6
all 40
imp 41 6
imp 42 6
imp 36 43
imp 44 6
s 0
+ 46 1
v n6
= 47 48
imp 49 6
all 50
imp 51 6
+ 29 1
v n3
* 46 54
s 55
= 53 56
imp 57 6
all 58
imp 59 6
v n4
* 1 56
+ 62 12
= 61 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 60 68
imp 69 6
v n8
* 12 71
s 72
+ 73 1
s 46
* 75 54
s 76
= 74 77
imp 78 6
all 79
imp 80 6
* 1 77
+ 82 72
= 61 83
imp 84 6
all 85
imp 86 6
imp 87 6
imp 81 88
imp 89 6
imp 70 90
imp 52 91
all 92
all 93
s 54
+ 95 1
s 61
* 97 12
s 98
= 96 99
imp 100 6
all 101
imp 102 6
* 1 99
+ 104 54
= 0 105
imp 106 6
all 107
imp 108 6
imp 109 6
imp 103 110
imp 111 6
imp 112 6
imp 94 113
imp 114 6
imp 115 6
imp 45 116
imp 117 6
imp 118 6
all 119
imp 120 6
imp 121 6
all 122
imp 123 6
= 53 54
imp 125 6
all 126
imp 127 6
+ 54 1
* 12 61
= 129 130
imp 131 6
all 132
imp 133 6
imp 134 6
imp 128 135
imp 136 6
imp 137 6
imp 124 138
imp 139 6
imp 140 6
imp 30 141
imp 142 6
imp 143 6
all 144
imp 145 6
imp 146 6
all 147
imp 148 6
imp 28 149
imp 24 150
imp 151 6
imp 18 152
imp 153 6
imp 154 6
imp 11 155
imp 156 6
imp 9 157
all 158
all 159"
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
= 8 51
imp 114 91
all 115
imp 116 91
= 0 0
imp 117 118
s 51
+ 120 1
= 121 17
imp 122 91
all 123
imp 124 91
= 121 5
imp 126 91
all 127
imp 128 91
= 6 0
* 51 5
s 131
= 121 132
imp 133 91
all 134
imp 135 91
* 1 132
+ 137 51
= 17 138
imp 139 91
all 140
imp 141 91
imp 142 91
imp 136 143
imp 144 91
s 17
+ 146 1
v n6
= 147 148
imp 149 91
all 150
imp 151 91
* 146 88
s 153
= 7 154
imp 155 91
all 156
imp 157 91
v n4
* 1 154
+ 160 5
= 159 161
imp 162 91
all 163
imp 164 91
imp 165 91
imp 158 166
imp 167 91
v n8
* 5 169
s 170
+ 171 1
s 146
* 173 88
s 174
= 172 175
imp 176 91
all 177
imp 178 91
* 1 175
+ 180 170
= 159 181
imp 182 91
all 183
imp 184 91
imp 185 91
imp 179 186
imp 187 91
imp 168 188
imp 152 189
all 190
all 191
s 88
+ 193 1
s 159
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
imp 192 211
imp 212 91
imp 213 91
imp 145 214
imp 215 91
imp 216 91
all 217
imp 218 91
imp 219 91
all 220
imp 221 91
= 7 88
imp 223 91
all 224
imp 225 91
* 5 159
= 89 227
imp 228 91
all 229
imp 230 91
imp 231 91
imp 226 232
imp 233 91
imp 234 91
imp 222 235
imp 236 91
imp 237 91
imp 130 238
imp 239 91
imp 240 91
all 241
imp 242 91
imp 243 91
all 244
imp 245 91
imp 129 246
imp 125 247
imp 248 91
imp 119 249
imp 250 91
= 25 51
imp 252 91
all 253
imp 254 91
imp 255 118
hyp
refl 0
law 258
intro 259
mp 256 257 260
mp 119 257 260
= 121 51
imp 263 91
all 264
imp 265 91
spec 112 51 257
= 121 88
imp 268 91
all 269
imp 270 91
imp 102 129
imp 271 272
imp 98 129
imp 125 274
all 275
spec 106 120 257
spec 276 5 277
spec 273 51 278
mp 125 279 257
mp 255 280 257
mp 266 267 281
intro 282
dne 283
intro 284
intro 285
mp 248 262 286
intro 287
mp 251 261 288
intro 289
intro 290
gen 291
gen 292
intro 293
s 1
= 295 0
nz 1
law 297
+ 5 295
+ 5 0
= 299 300
+ 1 6
+ 1 0
= 302 303
imp 304 130
+ 1 146
= 306 13
= 146 5
imp 307 308
all 309
spec 46 295 257
spec 310 0 311
spec 305 5 312
+ 17 6
= 314 1
+ 146 5
= 316 1
+ 17 0
= 1 318
add0 5
law 320
refl 300
law 322
subst 319 300 5 321 323
subst 317 5 300 324 257
+ 51 13
= 1 316
+ 51 5
+ 328 1
+ 51 17
+ 330 5
= 331 1
+ 51 8
+ 51 18
+ 51 1
= 334 335
= 25 42
spec 15 5 257
spec 337 1 338
refl 333
law 340
subst 336 8 13 339 341
+ 330 1
+ 51 25
= 343 344
= 329 333
all 346
spec 23 51 257
spec 347 5 348
spec 345 1 349
subst 332 333 326 342 350
= 316 13
= 146 1
+ 5 51
spec 337 51 338
+ 17 51
= 1 356
= 356 1
s 300
s 318
= 360 295
refl 359
law 362
subst 361 300 5 321 363
addS 5 0
law 365
subst 358 359 6 364 366
refl 354
law 368
subst 357 354 6 367 369
subst 353 354 328 355 370
refl 7
law 372
subst 352 6 328 371 373
subst 317 329 326 351 374
subst 327 7 326 375 373
+ 5 335
+ 17 328
= 378 1
+ 17 335
= 380 344
+ 88 8
+ 5 89
= 382 383
all 384
spec 34 5 257
spec 385 51 386
spec 381 1 387
subst 379 333 326 342 388
= 314 25
= 6 1
+ 1 51
spec 15 1 257
spec 14 51 393
= 1 354
= 354 1
s 303
= 359 295
add0 1
law 399
refl 397
law 401
subst 398 303 1 400 402
addS 1 0
law 404
subst 396 397 295 403 405
refl 392
law 407
subst 395 392 295 406 408
subst 391 392 335 394 409
refl 299
law 411
subst 390 295 335 410 412
subst 315 377 326 389 413
subst 315 326 7 376 414
subst 315 7 300 325 415
mp 301 313 416
mp 296 298 417
mp 91 257 418
intro 419
gen 420
mp 110 257 421
intro 422
dne 423
intro 424
gen 425
mp 113 294 426
intro 427
+ 159 1
= 429 17
imp 430 91
all 431
imp 432 91
v n5
+ 434 1
= 435 88
imp 436 91
all 437
imp 438 91
+ 159 8
= 440 17
spec 437 8 257
+ 434 18
= 443 1
= 1 88
+ 159 5
= 1 446
refl 89
law 448
subst 447 89 17 257 449
refl 17
law 451
subst 445 17 89 450 452
= 443 13
= 1 159
+ 434 17
= 1 456
refl 446
law 458
subst 457 446 88 257 459
refl 88
law 461
subst 455 88 446 460 462
+ 5 159
+ 1 464
+ 446 1
+ 456 5
= 1 467
= 467 1
+ 464 1
+ 17 434
+ 471 5
= 472 1
+ 1 159
+ 5 474
spec 385 1 386
spec 32 159 476
+ 5 429
+ 434 5
+ 17 479
= 480 25
+ 1 434
= 435 482
spec 15 159 257
spec 483 1 484
refl 478
law 486
subst 481 429 474 485 487
+ 471 1
+ 17 435
= 489 490
+ 88 5
+ 492 1
= 493 382
all 494
spec 23 5 257
spec 495 159 496
spec 491 1 497
subst 473 478 475 488 498
subst 473 475 465 477 499
= 467 13
spec 483 5 484
refl 466
law 503
subst 501 446 464 502 504
subst 469 470 465 500 505
subst 468 466 465 506 504
+ 159 13
+ 5 17
+ 434 509
= 510 1
+ 1 446
+ 5 456
= 513 8
refl 512
law 515
subst 514 446 464 502 516
+ 434 8
+ 5 435
= 518 519
+ 148 8
+ 148 1
+ 5 522
= 521 523
all 524
spec 34 159 257
spec 525 1 526
spec 520 5 527
subst 511 512 465 517 528
= 443 435
refl 440
law 531
subst 530 8 13 339 532
subst 444 508 465 529 533
subst 444 465 466 507 534
subst 454 446 88 463 535
subst 444 89 17 453 536
mp 441 442 537
intro 538
mp 439 257 539
intro 540
gen 541
mp 93 257 542
intro 543
dne 544
mp 433 257 545
intro 546
gen 547
mp 93 257 548
intro 549
dne 550
intro 551
intro 552
gen 553
gen 554
gen 555
mp 107 428 556
intro 557
* 69 295
* 5 295
* 17 560
= 559 561
imp 84 562
all 563
* 59 0
* 1 0
* 5 566
= 565 567
ind 84
* 69 0
= 570 1
= 0 1
* 5 0
* 17 0
= 574 70
= 1 573
mul0 1
law 577
refl 566
law 579
subst 576 566 0 578 580
refl 573
law 582
subst 575 0 566 581 583
= 1 574
mul0 5
law 586
subst 585 573 0 587 583
subst 572 573 567 584 588
mul0 59
law 590
subst 571 0 567 589 591
mp 568 569 592
* 88 17
* 594 6
= 595 1
+ 82 69
* 594 5
+ 598 594
= 599 1
+ 83 69
* 88 69
+ 602 594
= 603 1
+ 59 5
* 17 605
+ 69 17
* 88 607
* 88 1
= 608 609
* 17 6
= 1 611
mulS 5 1
law 613
refl 560
law 615
subst 612 560 605 614 616
refl 606
law 618
subst 610 605 560 617 619
= 1 608
+ 69 1
* 88 622
+ 602 609
= 623 624
* 159 8
* 159 5
* 159 1
+ 627 628
= 626 629
all 630
spec 74 17 257
spec 631 59 632
spec 625 5 633
subst 621 606 601 634 619
subst 604 606 561 620 635
+ 1 594
= 599 637
refl 597
law 639
subst 638 82 83 257 640
subst 600 601 561 636 641
mulS 69 1
law 643
subst 596 597 561 642 644
intro 645
gen 646
mp 564 593 647
gen 648
gen 649
mp 87 558 650
intro 651
+ 88 17
* 653 5
= 654 1
* 1 18
* 5 653
= 657 1
* 1 17
+ 659 64
* 5 88
* 5 17
+ 661 662
= 663 1
+ 70 64
* 88 5
+ 666 662
+ 666 1
= 667 668
spec 66 1 257
spec 65 5 670
refl 665
law 672
subst 669 64 59 671 673
+ 1 662
= 663 675
spec 65 17 670
refl 660
law 678
subst 676 659 70 677 679
subst 664 665 77 674 680
* 5 89
+ 661 59
= 682 683
spec 74 1 257
spec 73 17 685
spec 684 5 686
subst 658 660 77 681 687
* 653 1
* 1 653
= 689 690
spec 66 18 257
spec 691 1 692
subst 655 656 77 688 693
gen 694
gen 695
gen 696
mp 81 652 697
intro 698
* 17 299
* 17 295
+ 69 701
= 700 702
imp 72 703
all 704
* 5 303
+ 59 573
= 706 707
ind 72
* 17 300
= 710 1
= 69 1
+ 59 0
+ 69 0
= 714 622
refl 713
law 716
subst 715 0 573 588 717
= 1 714
add0 59
law 720
subst 719 713 59 721 717
subst 712 713 707 718 722
= 710 70
refl 706
law 725
subst 724 303 1 400 726
subst 711 59 707 723 727
mp 708 709 728
* 88 314
= 730 1
* 17 9
s 18
* 88 733
= 734 1
+ 68 17
* 88 18
+ 737 88
= 738 1
+ 71 17
+ 594 666
+ 741 88
= 742 1
+ 70 17
+ 69 744
+ 666 88
+ 594 746
+ 594 1
= 747 748
* 88 6
= 1 750
mulS 17 1
law 752
refl 701
law 754
subst 751 701 744 753 755
refl 745
law 757
subst 749 744 701 756 758
+ 741 1
+ 594 668
= 760 761
* 159 88
+ 763 5
+ 764 1
+ 763 8
= 765 766
all 767
spec 23 69 257
spec 768 70 769
spec 762 17 770
subst 743 745 702 759 771
+ 1 88
= 738 773
refl 736
law 775
subst 774 68 71 257 776
subst 739 740 702 772 777
mulS 17 8
law 779
subst 735 736 702 778 780
= 730 609
addS 5 1
law 783
refl 700
law 785
subst 782 299 9 784 786
subst 731 732 702 781 787
intro 788
gen 789
mp 705 729 790
gen 791
gen 792
mp 75 699 793
intro 794
* 295 5
= 560 796
imp 65 797
all 798
= 566 48
ind 65
= 573 1
* 0 5
= 1 803
spec 49 1 257
refl 48
law 806
subst 804 48 0 805 807
subst 802 0 48 808 578
mp 800 801 809
= 611 1
= 607 1
+ 64 5
* 6 17
= 1 814
spec 62 1 257
spec 61 5 816
refl 796
law 818
subst 815 796 813 817 819
= 607 42
refl 605
law 822
subst 821 59 64 257 823
subst 812 813 796 820 824
subst 811 605 796 825 614
intro 826
gen 827
mp 799 810 828
gen 829
mp 67 795 830
intro 831
* 6 295
+ 560 295
= 833 834
imp 61 835
all 836
* 295 0
+ 566 0
= 838 839
ind 61
* 6 0
= 842 1
+ 573 0
= 1 844
add0 566
law 846
refl 839
law 848
subst 845 839 566 847 849
subst 572 566 839 850 581
mul0 295
law 852
subst 843 0 839 851 853
mp 840 841 854
* 146 6
= 856 1
+ 58 6
* 146 5
+ 859 146
= 860 1
+ 60 6
+ 69 5
+ 863 146
= 864 1
+ 60 5
s 866
+ 863 17
s 868
= 869 1
+ 605 1
s 871
+ 607 5
s 873
= 874 1
+ 605 295
+ 607 6
= 877 302
refl 876
law 879
subst 878 605 560 617 880
= 1 877
addS 605 1
law 883
subst 882 876 872 884 880
subst 875 876 834 881 885
= 869 295
+ 863 1
+ 622 5
= 888 889
+ 594 5
+ 891 1
+ 748 5
= 892 893
all 894
spec 29 59 257
spec 895 1 896
spec 890 5 897
refl 867
law 899
subst 887 866 871 898 900
subst 870 872 834 886 901
addS 60 5
law 903
subst 865 867 834 902 904
= 860 306
refl 858
law 907
subst 906 58 60 257 908
subst 861 862 834 905 909
mulS 6 1
law 911
subst 857 858 834 910 912
intro 913
gen 914
mp 837 855 915
gen 916
mp 63 832 917
intro 918
* 51 295
= 920 295
imp 56 921
all 922
* 51 0
= 924 0
ind 56
mul0 51
law 927
mp 925 926 928
* 51 6
= 930 1
+ 55 51
+ 131 51
= 933 1
+ 55 0
s 935
+ 131 0
s 937
= 938 1
s 55
= 132 295
refl 940
law 942
subst 941 55 1 257 943
= 938 295
add0 55
law 946
refl 936
law 948
subst 945 935 55 947 949
subst 939 940 295 944 950
addS 55 0
law 952
subst 934 936 295 951 953
mulS 51 1
law 955
subst 931 932 295 954 956
intro 957
gen 958
mp 923 929 959
mp 57 919 960
intro 961
* 5 51
= 963 1
+ 566 1
+ 573 5
= 966 1
spec 3 1 257
= 966 13
refl 965
law 970
subst 969 566 0 578 971
subst 967 2 1 968 972
mulS 1 0
law 974
subst 964 965 1 973 975
gen 976
mp 54 962 977
intro 978
* 0 295
= 980 0
imp 49 981
all 982
* 0 0
= 984 0
ind 49
mul0 0
law 987
mp 985 986 988
* 0 6
= 990 1
+ 48 0
+ 803 0
= 993 1
add0 48
law 995
subst 994 48 0 257 996
mulS 0 1
law 998
subst 991 992 0 997 999
intro 1000
gen 1001
mp 983 989 1002
mp 50 979 1003
intro 1004
= 89 25
= 88 17
imp 1006 1007
= 429 8
= 159 5
imp 1009 1010
all 1011
spec 40 17 257
spec 1012 5 1013
spec 1008 1 1014
= 492 1
+ 5 88
= 1017 1
spec 14 5 393
subst 1018 13 8 1019 257
= 89 773
spec 15 17 257
spec 1021 1 1022
subst 1016 42 8 1020 1023
mp 36 1015 1024
intro 1025
gen 1026
gen 1027
gen 1028
mp 47 1005 1029
intro 1030
+ 17 295
= 1032 299
imp 1033 37
imp 38 1034
all 1035
= 300 303
= 5 1
imp 1037 1038
ind 38
= 17 1
= 318 1
subst 1042 303 1 400 257
subst 1041 300 1 1043 324
intro 1044
mp 1039 1040 1045
s 25
= 1047 9
inj 25 8
law 1049
s 492
= 1051 1
+ 88 6
= 1053 1
subst 1054 299 9 784 257
= 1 1053
addS 17 1
law 1057
refl 1032
law 1059
subst 1056 1032 1047 1058 1060
subst 1052 1032 9 1055 1061
mp 1048 1050 1062
mp 36 257 1063
intro 1064
intro 1065
gen 1066
mp 1036 1046 1067
gen 1068
gen 1069
mp 41 1031 1070
intro 1071
+ 88 18
= 1073 1
+ 653 5
= 1075 1
+ 509 1
+ 17 88
+ 1078 1
+ 17 89
= 1079 1080
spec 495 17 496
spec 1081 1 1082
= 1075 13
spec 1021 5 1022
refl 19
law 1086
subst 1084 18 509 1085 1087
subst 1076 1077 31 1083 1088
= 1 1075
+ 653 1
+ 88 25
= 1091 1092
= 466 440
all 1094
spec 23 17 257
spec 1095 5 1096
spec 1093 1 1097
subst 1090 19 20 1098 1087
subst 1074 19 31 1089 1099
gen 1100
gen 1101
gen 1102
mp 35 1072 1103
intro 1104
+ 17 13
+ 492 17
= 1 1107
spec 1095 1 1096
spec 494 5 1109
refl 26
law 1111
subst 1108 26 1106 1110 1112
= 1073 89
refl 20
law 1115
subst 1114 8 13 339 1116
subst 1074 1106 26 1113 1117
subst 1076 20 26 1118 1098
gen 1119
gen 1120
gen 1121
mp 30 1105 1122
intro 1123
+ 18 295
+ 17 299
= 1125 1126
imp 21 1127
all 1128
+ 8 0
+ 5 303
= 1130 1131
ind 21
+ 18 0
= 1134 1
= 18 25
= 1 300
refl 303
law 1138
subst 1137 303 1 400 1139
refl 8
law 1141
subst 1136 1 303 1140 1142
add0 8
law 1144
subst 1135 8 1131 1143 1145
mp 1132 1133 1146
+ 653 6
= 1148 1
s 19
s 1075
= 1151 1
s 20
s 1073
= 1154 1
+ 17 9
+ 88 733
= 1157 89
= 1 314
subst 1159 299 9 784 412
refl 1156
law 1161
subst 1158 9 299 1160 1162
= 1 1157
addS 17 8
law 1165
subst 1164 1156 1153 1166 1162
subst 1155 1156 1126 1163 1167
= 1151 295
refl 1150
law 1170
subst 1169 19 20 257 1171
subst 1152 1153 1126 1168 1172
addS 18 1
law 1174
subst 1149 1150 1126 1173 1175
intro 1176
gen 1177
mp 1129 1147 1178
gen 1179
gen 1180
mp 24 1124 1181
intro 1182
+ 295 5
= 299 1184
imp 14 1185
all 1186
= 303 2
ind 14
= 300 1
+ 0 5
= 1 1191
refl 2
law 1193
subst 1192 2 1 968 1194
subst 1190 1 2 1195 400
mp 1188 1189 1196
= 733 1
s 13
+ 6 17
= 1 1200
spec 11 1 257
spec 10 5 1202
refl 1184
law 1204
subst 1201 1184 1199 1203 1205
= 733 295
refl 9
law 1208
subst 1207 8 13 257 1209
subst 1198 1199 1184 1206 1210
subst 315 9 1184 1211 784
intro 1212
gen 1213
mp 1187 1197 1214
gen 1215
mp 16 1183 1216
intro 1217
+ 6 295
s 299
= 1219 1220
imp 10 1221
all 1222
+ 295 0
= 1224 397
ind 10
+ 6 0
= 1227 1
= 6 295
refl 295
law 1230
subst 1229 1 303 1140 1231
add0 295
law 1233
subst 1228 295 397 1232 1234
mp 1225 1226 1235
+ 146 6
= 1237 1
s 7
s 316
= 1240 1
s 9
s 733
= 1243 295
refl 1242
law 1245
subst 1244 9 299 1160 1246
= 1240 295
refl 1239
law 1249
subst 1248 7 9 257 1250
subst 1241 1242 1220 1247 1251
addS 6 1
law 1253
subst 1238 1239 1220 1252 1254
intro 1255
gen 1256
mp 1223 1236 1257
gen 1258
mp 12 1218 1259
intro 1260
+ 0 295
= 1262 295
imp 3 1263
all 1264
+ 0 0
= 1266 0
ind 3
add0 0
law 1269
mp 1267 1268 1270
+ 0 6
= 1272 1
s 2
s 1191
= 1275 295
refl 1274
law 1277
subst 1276 2 1 257 1278
addS 0 1
law 1280
subst 1273 1274 295 1279 1281
intro 1282
gen 1283
mp 1265 1271 1284
mp 4 1261 1285"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → (((((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → (0 = 0)) → ((((((∀ n2 : Nat, (((n1 + n2) = (Nat.succ 0)) → False)) → False) → (0 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((Nat.succ n2) = 0) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n1 + n4) = (n3 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (0 = 0)) ∧ (((∃ n2 : Nat, ((n1 + n2) = (Nat.succ 0))) → (0 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → (∃ n2 : Nat, (∃ n3 : Nat, (((Nat.succ n2) = 0) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (∃ n4 : Nat, ((n1 + n4) = (n3 * n0))))))))))))))) :=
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
