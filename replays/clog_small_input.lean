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
  peanis_table% "v n1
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
+ 10 1
= 11 4
imp 12 6
all 13
imp 14 6
= 3 3
imp 15 16
imp 9 16
s 4
+ 19 1
= 20 10
imp 21 6
all 22
imp 23 6
= 20 0
imp 25 6
all 26
imp 27 6
s 0
= 29 3
* 4 0
s 31
= 20 32
imp 33 6
all 34
imp 35 6
* 1 32
+ 37 4
= 10 38
imp 39 6
all 40
imp 41 6
imp 42 6
imp 36 43
imp 44 6
s 10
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
+ 62 0
= 61 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 60 68
imp 69 6
v n8
* 0 71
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
* 97 0
s 98
= 96 99
imp 100 6
all 101
imp 102 6
* 1 99
+ 104 54
= 10 105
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
* 0 61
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
imp 17 155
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
imp 98 129
imp 125 268
all 269
spec 106 120 257
spec 270 1 271
spec 269 51 272
mp 129 273 257
mp 117 274 257
mp 266 267 275
intro 276
dne 277
intro 278
intro 279
mp 248 262 280
intro 281
mp 251 261 282
intro 283
intro 284
gen 285
gen 286
intro 287
s 1
= 289 0
nz 1
law 291
+ 5 289
+ 5 0
= 293 294
+ 1 6
+ 1 0
= 296 297
imp 298 130
+ 1 146
= 300 13
= 146 5
imp 301 302
all 303
spec 46 289 257
spec 304 0 305
spec 299 5 306
+ 17 6
= 308 1
+ 146 5
= 310 1
+ 17 0
= 1 312
add0 5
law 314
refl 294
law 316
subst 313 294 5 315 317
subst 311 5 294 318 257
+ 51 13
= 1 310
+ 51 5
+ 322 1
+ 51 17
+ 324 5
= 325 1
+ 51 8
+ 51 18
+ 51 1
= 328 329
= 25 42
spec 15 5 257
spec 331 1 332
refl 327
law 334
subst 330 8 13 333 335
+ 324 1
+ 51 25
= 337 338
= 323 327
all 340
spec 23 51 257
spec 341 5 342
spec 339 1 343
subst 326 327 320 336 344
= 310 13
= 146 1
+ 5 51
spec 331 51 332
+ 17 51
= 1 350
= 350 1
s 294
s 312
= 354 289
refl 353
law 356
subst 355 294 5 315 357
addS 5 0
law 359
subst 352 353 6 358 360
refl 348
law 362
subst 351 348 6 361 363
subst 347 348 322 349 364
refl 7
law 366
subst 346 6 322 365 367
subst 311 323 320 345 368
subst 321 7 320 369 367
+ 5 329
+ 17 322
= 372 1
+ 17 329
= 374 338
+ 88 8
+ 5 89
= 376 377
all 378
spec 34 5 257
spec 379 51 380
spec 375 1 381
subst 373 327 320 336 382
= 308 25
= 6 1
+ 1 51
spec 15 1 257
spec 14 51 387
= 1 348
= 348 1
s 297
= 353 289
add0 1
law 393
refl 391
law 395
subst 392 297 1 394 396
addS 1 0
law 398
subst 390 391 289 397 399
refl 386
law 401
subst 389 386 289 400 402
subst 385 386 329 388 403
refl 293
law 405
subst 384 289 329 404 406
subst 309 371 320 383 407
subst 309 320 7 370 408
subst 309 7 294 319 409
mp 295 307 410
mp 290 292 411
mp 91 257 412
intro 413
gen 414
mp 110 257 415
intro 416
dne 417
intro 418
gen 419
mp 113 288 420
intro 421
+ 159 1
= 423 17
imp 424 91
all 425
imp 426 91
v n5
+ 428 1
= 429 88
imp 430 91
all 431
imp 432 91
+ 159 8
= 434 17
spec 431 8 257
+ 428 18
= 437 1
= 1 88
+ 159 5
= 1 440
refl 89
law 442
subst 441 89 17 257 443
refl 17
law 445
subst 439 17 89 444 446
= 437 13
= 1 159
+ 428 17
= 1 450
refl 440
law 452
subst 451 440 88 257 453
refl 88
law 455
subst 449 88 440 454 456
+ 5 159
+ 1 458
+ 440 1
+ 450 5
= 1 461
= 461 1
+ 458 1
+ 17 428
+ 465 5
= 466 1
+ 1 159
+ 5 468
spec 379 1 380
spec 32 159 470
+ 5 423
+ 428 5
+ 17 473
= 474 25
+ 1 428
= 429 476
spec 15 159 257
spec 477 1 478
refl 472
law 480
subst 475 423 468 479 481
+ 465 1
+ 17 429
= 483 484
+ 88 5
+ 486 1
= 487 376
all 488
spec 23 5 257
spec 489 159 490
spec 485 1 491
subst 467 472 469 482 492
subst 467 469 459 471 493
= 461 13
spec 477 5 478
refl 460
law 497
subst 495 440 458 496 498
subst 463 464 459 494 499
subst 462 460 459 500 498
+ 159 13
+ 5 17
+ 428 503
= 504 1
+ 1 440
+ 5 450
= 507 8
refl 506
law 509
subst 508 440 458 496 510
+ 428 8
+ 5 429
= 512 513
+ 148 8
+ 148 1
+ 5 516
= 515 517
all 518
spec 34 159 257
spec 519 1 520
spec 514 5 521
subst 505 506 459 511 522
= 437 429
refl 434
law 525
subst 524 8 13 333 526
subst 438 502 459 523 527
subst 438 459 460 501 528
subst 448 440 88 457 529
subst 438 89 17 447 530
mp 435 436 531
intro 532
mp 433 257 533
intro 534
gen 535
mp 93 257 536
intro 537
dne 538
mp 427 257 539
intro 540
gen 541
mp 93 257 542
intro 543
dne 544
intro 545
intro 546
gen 547
gen 548
gen 549
mp 107 422 550
intro 551
* 69 289
* 5 289
* 17 554
= 553 555
imp 84 556
all 557
* 59 0
* 1 0
* 5 560
= 559 561
ind 84
* 69 0
= 564 1
= 0 1
* 5 0
* 17 0
= 568 70
= 1 567
mul0 1
law 571
refl 560
law 573
subst 570 560 0 572 574
refl 567
law 576
subst 569 0 560 575 577
= 1 568
mul0 5
law 580
subst 579 567 0 581 577
subst 566 567 561 578 582
mul0 59
law 584
subst 565 0 561 583 585
mp 562 563 586
* 88 17
* 588 6
= 589 1
+ 82 69
* 588 5
+ 592 588
= 593 1
+ 83 69
* 88 69
+ 596 588
= 597 1
+ 59 5
* 17 599
+ 69 17
* 88 601
* 88 1
= 602 603
* 17 6
= 1 605
mulS 5 1
law 607
refl 554
law 609
subst 606 554 599 608 610
refl 600
law 612
subst 604 599 554 611 613
= 1 602
+ 69 1
* 88 616
+ 596 603
= 617 618
* 159 8
* 159 5
* 159 1
+ 621 622
= 620 623
all 624
spec 74 17 257
spec 625 59 626
spec 619 5 627
subst 615 600 595 628 613
subst 598 600 555 614 629
+ 1 588
= 593 631
refl 591
law 633
subst 632 82 83 257 634
subst 594 595 555 630 635
mulS 69 1
law 637
subst 590 591 555 636 638
intro 639
gen 640
mp 558 587 641
gen 642
gen 643
mp 87 552 644
intro 645
+ 88 17
* 647 5
= 648 1
* 1 18
* 5 647
= 651 1
* 1 17
+ 653 64
* 5 88
* 5 17
+ 655 656
= 657 1
+ 70 64
* 88 5
+ 660 656
+ 660 1
= 661 662
spec 66 1 257
spec 65 5 664
refl 659
law 666
subst 663 64 59 665 667
+ 1 656
= 657 669
spec 65 17 664
refl 654
law 672
subst 670 653 70 671 673
subst 658 659 77 668 674
* 5 89
+ 655 59
= 676 677
spec 74 1 257
spec 73 17 679
spec 678 5 680
subst 652 654 77 675 681
* 647 1
* 1 647
= 683 684
spec 66 18 257
spec 685 1 686
subst 649 650 77 682 687
gen 688
gen 689
gen 690
mp 81 646 691
intro 692
* 17 293
* 17 289
+ 69 695
= 694 696
imp 72 697
all 698
* 5 297
+ 59 567
= 700 701
ind 72
* 17 294
= 704 1
= 69 1
+ 59 0
+ 69 0
= 708 616
refl 707
law 710
subst 709 0 567 582 711
= 1 708
add0 59
law 714
subst 713 707 59 715 711
subst 706 707 701 712 716
= 704 70
refl 700
law 719
subst 718 297 1 394 720
subst 705 59 701 717 721
mp 702 703 722
* 88 308
= 724 1
* 17 9
s 18
* 88 727
= 728 1
+ 68 17
* 88 18
+ 731 88
= 732 1
+ 71 17
+ 588 660
+ 735 88
= 736 1
+ 70 17
+ 69 738
+ 660 88
+ 588 740
+ 588 1
= 741 742
* 88 6
= 1 744
mulS 17 1
law 746
refl 695
law 748
subst 745 695 738 747 749
refl 739
law 751
subst 743 738 695 750 752
+ 735 1
+ 588 662
= 754 755
* 159 88
+ 757 5
+ 758 1
+ 757 8
= 759 760
all 761
spec 23 69 257
spec 762 70 763
spec 756 17 764
subst 737 739 696 753 765
+ 1 88
= 732 767
refl 730
law 769
subst 768 68 71 257 770
subst 733 734 696 766 771
mulS 17 8
law 773
subst 729 730 696 772 774
= 724 603
addS 5 1
law 777
refl 694
law 779
subst 776 293 9 778 780
subst 725 726 696 775 781
intro 782
gen 783
mp 699 723 784
gen 785
gen 786
mp 75 693 787
intro 788
* 289 5
= 554 790
imp 65 791
all 792
= 560 48
ind 65
= 567 1
* 0 5
= 1 797
spec 49 1 257
refl 48
law 800
subst 798 48 0 799 801
subst 796 0 48 802 572
mp 794 795 803
= 605 1
= 601 1
+ 64 5
* 6 17
= 1 808
spec 62 1 257
spec 61 5 810
refl 790
law 812
subst 809 790 807 811 813
= 601 42
refl 599
law 816
subst 815 59 64 257 817
subst 806 807 790 814 818
subst 805 599 790 819 608
intro 820
gen 821
mp 793 804 822
gen 823
mp 67 789 824
intro 825
* 6 289
+ 554 289
= 827 828
imp 61 829
all 830
* 289 0
+ 560 0
= 832 833
ind 61
* 6 0
= 836 1
+ 567 0
= 1 838
add0 560
law 840
refl 833
law 842
subst 839 833 560 841 843
subst 566 560 833 844 575
mul0 289
law 846
subst 837 0 833 845 847
mp 834 835 848
* 146 6
= 850 1
+ 58 6
* 146 5
+ 853 146
= 854 1
+ 60 6
+ 69 5
+ 857 146
= 858 1
+ 60 5
s 860
+ 857 17
s 862
= 863 1
+ 599 1
s 865
+ 601 5
s 867
= 868 1
+ 599 289
+ 601 6
= 871 296
refl 870
law 873
subst 872 599 554 611 874
= 1 871
addS 599 1
law 877
subst 876 870 866 878 874
subst 869 870 828 875 879
= 863 289
+ 857 1
+ 616 5
= 882 883
+ 588 5
+ 885 1
+ 742 5
= 886 887
all 888
spec 29 59 257
spec 889 1 890
spec 884 5 891
refl 861
law 893
subst 881 860 865 892 894
subst 864 866 828 880 895
addS 60 5
law 897
subst 859 861 828 896 898
= 854 300
refl 852
law 901
subst 900 58 60 257 902
subst 855 856 828 899 903
mulS 6 1
law 905
subst 851 852 828 904 906
intro 907
gen 908
mp 831 849 909
gen 910
mp 63 826 911
intro 912
* 51 289
= 914 289
imp 56 915
all 916
* 51 0
= 918 0
ind 56
mul0 51
law 921
mp 919 920 922
* 51 6
= 924 1
+ 55 51
+ 131 51
= 927 1
+ 55 0
s 929
+ 131 0
s 931
= 932 1
s 55
= 132 289
refl 934
law 936
subst 935 55 1 257 937
= 932 289
add0 55
law 940
refl 930
law 942
subst 939 929 55 941 943
subst 933 934 289 938 944
addS 55 0
law 946
subst 928 930 289 945 947
mulS 51 1
law 949
subst 925 926 289 948 950
intro 951
gen 952
mp 917 923 953
mp 57 913 954
intro 955
* 5 51
= 957 1
+ 560 1
+ 567 5
= 960 1
spec 3 1 257
= 960 13
refl 959
law 964
subst 963 560 0 572 965
subst 961 2 1 962 966
mulS 1 0
law 968
subst 958 959 1 967 969
gen 970
mp 54 956 971
intro 972
* 0 289
= 974 0
imp 49 975
all 976
* 0 0
= 978 0
ind 49
mul0 0
law 981
mp 979 980 982
* 0 6
= 984 1
+ 48 0
+ 797 0
= 987 1
add0 48
law 989
subst 988 48 0 257 990
mulS 0 1
law 992
subst 985 986 0 991 993
intro 994
gen 995
mp 977 983 996
mp 50 973 997
intro 998
= 89 25
= 88 17
imp 1000 1001
= 423 8
= 159 5
imp 1003 1004
all 1005
spec 40 17 257
spec 1006 5 1007
spec 1002 1 1008
= 486 1
+ 5 88
= 1011 1
spec 14 5 387
subst 1012 13 8 1013 257
= 89 767
spec 15 17 257
spec 1015 1 1016
subst 1010 42 8 1014 1017
mp 36 1009 1018
intro 1019
gen 1020
gen 1021
gen 1022
mp 47 999 1023
intro 1024
+ 17 289
= 1026 293
imp 1027 37
imp 38 1028
all 1029
= 294 297
= 5 1
imp 1031 1032
ind 38
= 17 1
= 312 1
subst 1036 297 1 394 257
subst 1035 294 1 1037 318
intro 1038
mp 1033 1034 1039
s 25
= 1041 9
inj 25 8
law 1043
s 486
= 1045 1
+ 88 6
= 1047 1
subst 1048 293 9 778 257
= 1 1047
addS 17 1
law 1051
refl 1026
law 1053
subst 1050 1026 1041 1052 1054
subst 1046 1026 9 1049 1055
mp 1042 1044 1056
mp 36 257 1057
intro 1058
intro 1059
gen 1060
mp 1030 1040 1061
gen 1062
gen 1063
mp 41 1025 1064
intro 1065
+ 88 18
= 1067 1
+ 647 5
= 1069 1
+ 503 1
+ 17 88
+ 1072 1
+ 17 89
= 1073 1074
spec 489 17 490
spec 1075 1 1076
= 1069 13
spec 1015 5 1016
refl 19
law 1080
subst 1078 18 503 1079 1081
subst 1070 1071 31 1077 1082
= 1 1069
+ 647 1
+ 88 25
= 1085 1086
= 460 434
all 1088
spec 23 17 257
spec 1089 5 1090
spec 1087 1 1091
subst 1084 19 20 1092 1081
subst 1068 19 31 1083 1093
gen 1094
gen 1095
gen 1096
mp 35 1066 1097
intro 1098
+ 17 13
+ 486 17
= 1 1101
spec 1089 1 1090
spec 488 5 1103
refl 26
law 1105
subst 1102 26 1100 1104 1106
= 1067 89
refl 20
law 1109
subst 1108 8 13 333 1110
subst 1068 1100 26 1107 1111
subst 1070 20 26 1112 1092
gen 1113
gen 1114
gen 1115
mp 30 1099 1116
intro 1117
+ 18 289
+ 17 293
= 1119 1120
imp 21 1121
all 1122
+ 8 0
+ 5 297
= 1124 1125
ind 21
+ 18 0
= 1128 1
= 18 25
= 1 294
refl 297
law 1132
subst 1131 297 1 394 1133
refl 8
law 1135
subst 1130 1 297 1134 1136
add0 8
law 1138
subst 1129 8 1125 1137 1139
mp 1126 1127 1140
+ 647 6
= 1142 1
s 19
s 1069
= 1145 1
s 20
s 1067
= 1148 1
+ 17 9
+ 88 727
= 1151 89
= 1 308
subst 1153 293 9 778 406
refl 1150
law 1155
subst 1152 9 293 1154 1156
= 1 1151
addS 17 8
law 1159
subst 1158 1150 1147 1160 1156
subst 1149 1150 1120 1157 1161
= 1145 289
refl 1144
law 1164
subst 1163 19 20 257 1165
subst 1146 1147 1120 1162 1166
addS 18 1
law 1168
subst 1143 1144 1120 1167 1169
intro 1170
gen 1171
mp 1123 1141 1172
gen 1173
gen 1174
mp 24 1118 1175
intro 1176
+ 289 5
= 293 1178
imp 14 1179
all 1180
= 297 2
ind 14
= 294 1
+ 0 5
= 1 1185
refl 2
law 1187
subst 1186 2 1 962 1188
subst 1184 1 2 1189 394
mp 1182 1183 1190
= 727 1
s 13
+ 6 17
= 1 1194
spec 11 1 257
spec 10 5 1196
refl 1178
law 1198
subst 1195 1178 1193 1197 1199
= 727 289
refl 9
law 1202
subst 1201 8 13 257 1203
subst 1192 1193 1178 1200 1204
subst 309 9 1178 1205 778
intro 1206
gen 1207
mp 1181 1191 1208
gen 1209
mp 16 1177 1210
intro 1211
+ 6 289
s 293
= 1213 1214
imp 10 1215
all 1216
+ 289 0
= 1218 391
ind 10
+ 6 0
= 1221 1
= 6 289
refl 289
law 1224
subst 1223 1 297 1134 1225
add0 289
law 1227
subst 1222 289 391 1226 1228
mp 1219 1220 1229
+ 146 6
= 1231 1
s 7
s 310
= 1234 1
s 9
s 727
= 1237 289
refl 1236
law 1239
subst 1238 9 293 1154 1240
= 1234 289
refl 1233
law 1243
subst 1242 7 9 257 1244
subst 1235 1236 1214 1241 1245
addS 6 1
law 1247
subst 1232 1233 1214 1246 1248
intro 1249
gen 1250
mp 1217 1230 1251
gen 1252
mp 12 1212 1253
intro 1254
+ 0 289
= 1256 289
imp 3 1257
all 1258
+ 0 0
= 1260 0
ind 3
add0 0
law 1263
mp 1261 1262 1264
+ 0 6
= 1266 1
s 2
s 1185
= 1269 289
refl 1268
law 1271
subst 1270 2 1 257 1272
addS 0 1
law 1274
subst 1267 1268 289 1273 1275
intro 1276
gen 1277
mp 1259 1265 1278
mp 4 1255 1279"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 + n2) = (Nat.succ 0)) → False)) → False) → (((((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → (0 = 0)) → ((((((∀ n2 : Nat, (((n1 + n2) = (Nat.succ 0)) → False)) → False) → (0 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((Nat.succ n2) = 0) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n1 + n4) = (n3 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = (Nat.succ 0))) → (((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (0 = 0)) ∧ (((∃ n2 : Nat, ((n1 + n2) = (Nat.succ 0))) → (0 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → (∃ n2 : Nat, (∃ n3 : Nat, (((Nat.succ n2) = 0) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (∃ n4 : Nat, ((n1 + n4) = (n3 * n0))))))))))))))) :=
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
