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
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
= 1 3
imp 9 10
v n2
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
v n1
s 29
= 30 12
* 4 29
s 32
= 20 33
imp 34 6
all 35
imp 36 6
* 1 33
+ 38 4
= 12 39
imp 40 6
all 41
imp 42 6
imp 43 6
imp 37 44
imp 45 6
s 12
+ 47 1
v n6
= 48 49
imp 50 6
all 51
imp 52 6
+ 30 1
* 47 0
s 55
= 54 56
imp 57 6
all 58
imp 59 6
v n4
* 1 56
+ 62 29
= 61 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 60 68
imp 69 6
v n9
* 29 71
s 72
+ 73 1
s 47
* 75 0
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
imp 53 91
all 92
all 93
s 0
+ 95 1
s 61
* 97 29
s 98
= 96 99
imp 100 6
all 101
imp 102 6
* 1 99
+ 104 0
= 12 105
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
imp 46 116
imp 117 6
imp 118 6
all 119
imp 120 6
imp 121 6
all 122
imp 123 6
= 54 61
imp 125 6
all 126
imp 127 6
+ 61 1
v n5
* 29 130
= 129 131
imp 132 6
all 133
imp 134 6
imp 135 6
imp 128 136
imp 137 6
imp 138 6
imp 124 139
imp 140 6
imp 141 6
imp 31 142
imp 143 6
imp 144 6
all 145
imp 146 6
imp 147 6
all 148
imp 149 6
imp 28 150
imp 24 151
imp 152 6
imp 18 153
imp 154 6
imp 155 6
imp 11 156
imp 157 6
imp 158 6
all 159
imp 160 6
all 161
all 162"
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
+ 51 1
= 223 5
imp 224 89
all 225
imp 226 89
imp 227 197
all 228
s 51
+ 230 1
* 51 5
s 232
= 231 233
imp 234 89
all 235
imp 236 89
* 1 233
+ 238 51
= 17 239
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
= 169 0
imp 247 89
all 248
imp 249 89
* 168 112
s 251
= 7 252
imp 253 89
all 254
imp 255 89
* 1 252
+ 257 5
= 127 258
imp 259 89
all 260
imp 261 89
imp 262 89
imp 256 263
imp 264 89
v n5
* 5 266
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 265 285
imp 250 286
all 287
all 288
imp 246 89
imp 289 290
imp 291 89
imp 292 89
imp 246 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
all 301
= 25 51
imp 303 89
all 304
imp 305 89
= 0 0
imp 306 307
imp 191 307
= 231 17
imp 310 89
all 311
imp 312 89
v n7
* 5 314
s 315
+ 316 1
= 317 272
imp 318 89
all 319
imp 320 89
+ 277 315
= 127 322
imp 323 89
all 324
imp 325 89
imp 326 89
imp 321 327
imp 328 89
imp 265 329
imp 250 330
all 331
all 332
s 112
+ 334 1
= 335 233
imp 336 89
all 337
imp 338 89
+ 238 112
= 17 340
imp 341 89
all 342
imp 343 89
imp 344 89
imp 339 345
imp 346 89
imp 347 89
imp 333 348
imp 349 89
imp 350 89
imp 246 351
imp 352 89
imp 353 89
all 354
imp 355 89
imp 356 89
all 357
imp 358 89
* 5 112
= 169 360
imp 361 89
all 362
imp 363 89
imp 364 89
imp 204 365
imp 366 89
imp 367 89
imp 359 368
imp 369 89
imp 370 89
all 371
imp 372 89
imp 227 373
imp 313 374
imp 375 89
imp 309 376
imp 377 89
imp 378 89
imp 308 379
imp 380 89
imp 219 381
all 382
all 383
= 231 112
imp 385 89
all 386
imp 387 89
= 223 17
imp 389 89
all 390
imp 391 89
= 113 51
imp 393 89
all 394
imp 395 89
imp 396 191
= 5 0
imp 398 191
v n6
= 169 400
imp 401 89
all 402
imp 403 89
v n8
* 5 405
s 406
+ 407 1
= 408 272
imp 409 89
all 410
imp 411 89
+ 277 406
= 127 413
imp 414 89
all 415
imp 416 89
imp 417 89
imp 412 418
imp 419 89
imp 265 420
imp 404 421
all 422
all 423
s 127
* 425 5
s 426
= 335 427
imp 428 89
all 429
imp 430 89
* 1 427
+ 432 112
= 17 433
imp 434 89
all 435
imp 436 89
imp 437 89
imp 431 438
imp 439 89
imp 440 89
imp 424 441
imp 442 89
imp 443 89
imp 246 444
imp 445 89
imp 446 89
all 447
imp 448 89
imp 449 89
all 450
imp 451 89
= 8 112
imp 453 89
all 454
imp 455 89
* 5 127
= 335 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 456 462
imp 463 89
imp 464 89
imp 452 465
imp 466 89
imp 467 89
all 468
imp 469 89
imp 392 470
imp 388 471
imp 472 89
imp 399 473
imp 474 89
imp 475 89
imp 397 476
imp 477 89
imp 478 470
imp 392 479
imp 388 480
all 481
all 482
all 483
= 223 6
imp 485 89
all 486
imp 487 89
all 488
imp 186 89
imp 490 204
all 491
all 492
= 231 127
imp 494 89
all 495
imp 496 89
= 223 112
imp 498 89
all 499
imp 500 89
= 128 51
imp 502 89
all 503
imp 504 89
imp 505 398
= 17 0
imp 507 398
= 169 314
imp 509 89
all 510
imp 511 89
v n9
* 5 513
s 514
+ 515 1
= 516 272
imp 517 89
all 518
imp 519 89
+ 277 514
= 127 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 520 526
imp 527 89
imp 265 528
imp 512 529
all 530
all 531
s 266
* 533 5
s 534
= 335 535
imp 536 89
all 537
imp 538 89
* 1 535
+ 540 112
= 17 541
imp 542 89
all 543
imp 544 89
imp 545 89
imp 539 546
imp 547 89
imp 548 89
imp 532 549
imp 550 89
imp 551 89
imp 246 552
imp 553 89
imp 554 89
all 555
imp 556 89
imp 557 89
all 558
imp 559 89
= 8 127
imp 561 89
all 562
imp 563 89
+ 425 1
= 565 267
imp 566 89
all 567
imp 568 89
imp 569 89
imp 564 570
imp 571 89
imp 572 89
imp 560 573
imp 574 89
imp 575 89
all 576
imp 577 89
imp 501 578
imp 497 579
imp 580 89
imp 508 581
imp 582 89
imp 583 89
imp 506 584
imp 585 89
imp 461 586
imp 456 587
imp 452 588
imp 501 589
imp 497 590
all 591
all 592
all 593
all 594
= 565 533
imp 596 89
all 597
imp 598 89
+ 426 112
= 600 266
* 425 1
+ 602 17
= 603 266
imp 604 204
imp 601 605
imp 599 606
all 607
all 608
all 609
all 610
all 611
all 612
= 169 334
imp 614 89
all 615
imp 616 89
* 334 1
+ 618 17
= 619 127
imp 620 89
all 621
imp 622 89
imp 623 89
imp 617 624
imp 625 89
= 7 334
imp 627 89
all 628
imp 629 89
+ 618 5
= 631 127
imp 632 89
all 633
imp 634 89
imp 635 89
imp 630 636
imp 637 89
imp 638 104
imp 626 639
all 640
all 641
all 642
all 643
* 252 1
+ 645 5
= 646 127
imp 647 89
all 648
imp 649 89
imp 650 89
imp 256 651
imp 652 89
imp 265 653
all 654
all 655
all 656
all 657
* 334 127
s 659
= 169 660
imp 661 89
all 662
imp 663 89
* 1 660
+ 665 17
= 266 666
imp 667 89
all 668
imp 669 89
imp 670 89
imp 664 671
imp 672 89
= 7 660
imp 674 89
all 675
imp 676 89
+ 665 5
= 266 678
imp 679 89
all 680
imp 681 89
imp 682 89
imp 677 683
imp 684 89
imp 685 104
imp 673 686
all 687
all 688
all 689
all 690
all 691
* 5 400
s 693
+ 694 1
= 695 272
imp 696 89
all 697
imp 698 89
+ 277 693
= 127 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 699 705
imp 706 89
imp 265 707
imp 250 708
all 709
all 710
imp 711 348
imp 712 89
imp 713 89
imp 246 714
imp 715 89
imp 716 89
all 717
imp 718 89
imp 719 89
all 720
imp 721 89
= 1 51
imp 722 723
all 724
all 725
= 631 17
imp 727 89
all 728
imp 729 89
imp 730 89
imp 630 731
imp 732 89
imp 733 89
all 734
imp 735 89
all 736
all 737
imp 653 265
all 739
all 740
all 741
all 742
imp 265 89
all 744
imp 745 89
all 746
all 747
all 748
s 400
= 169 750
imp 751 89
all 752
imp 753 89
imp 754 330
all 755
all 756
s 425
* 758 5
s 759
= 335 760
imp 761 89
all 762
imp 763 89
* 1 760
+ 765 112
= 17 766
imp 767 89
all 768
imp 769 89
imp 770 89
imp 764 771
imp 772 89
imp 773 89
imp 757 774
imp 775 89
imp 776 89
imp 246 777
imp 778 89
imp 779 89
all 780
imp 781 89
imp 782 89
all 783
imp 784 89
imp 512 421
all 786
all 787
imp 788 549
imp 789 89
imp 790 89
imp 246 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
* 1 112
= 5 800
imp 801 89
imp 799 802
imp 803 89
imp 804 89
all 805
imp 806 89
imp 785 807
all 808
all 809
all 810
= 223 69
imp 812 89
all 813
imp 814 89
imp 227 815
imp 392 816
all 817
all 818
imp 404 330
all 820
all 821
imp 822 441
imp 823 89
imp 824 89
imp 246 825
imp 826 89
imp 827 89
all 828
imp 829 89
imp 830 89
all 831
imp 832 89
imp 833 227
all 834
all 835
imp 227 836
all 837
= 565 112
imp 839 89
all 840
imp 841 89
s 146
+ 843 1
= 844 148
imp 845 89
all 846
imp 847 89
imp 108 848
imp 392 849
imp 842 850
all 851
all 852
all 853
all 854
imp 396 398
imp 191 398
= 169 457
imp 858 89
all 859
imp 860 89
imp 861 89
imp 204 862
imp 863 89
imp 864 89
imp 799 865
imp 866 89
imp 867 89
all 868
imp 869 89
imp 227 870
imp 388 871
imp 872 89
imp 857 873
imp 874 89
imp 875 89
imp 856 876
imp 877 89
imp 833 878
imp 388 879
all 880
all 881
all 882
* 112 1
= 884 17
imp 885 89
all 886
imp 887 89
= 884 69
imp 889 89
all 890
imp 891 89
imp 888 892
all 893
all 894
all 895
imp 173 108
all 897
all 898
= 25 69
imp 900 89
all 901
imp 902 89
imp 227 903
all 904
all 905
= 59 17
imp 907 89
all 908
imp 909 89
imp 456 910
imp 227 911
all 912
imp 121 89
imp 913 914
imp 915 89
imp 916 89
imp 227 917
imp 918 89
imp 919 89
all 920
imp 921 89
all 922
all 923
* 5 5
* 5 925
s 926
= 58 927
imp 928 89
all 929
imp 930 89
imp 227 931
all 932
* 112 17
* 934 59
* 148 70
= 935 936
all 937
all 938
all 939
all 940
= 223 127
imp 942 89
all 943
imp 944 89
= 59 266
imp 946 89
all 947
imp 948 89
imp 564 949
imp 227 950
all 951
= 25 112
imp 953 89
all 954
imp 955 89
* 168 266
s 957
* 958 5
* 334 266
s 960
* 961 1
s 962
= 959 963
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 219 970
imp 956 971
imp 952 972
imp 945 973
all 974
all 975
all 976
all 977
s 70
* 5 979
+ 980 1
* 17 981
s 982
s 69
* 984 979
= 983 985
all 986
all 987
all 988
= 59 112
imp 990 89
all 991
imp 992 89
imp 204 993
imp 227 994
all 995
= 7 112
imp 997 89
all 998
imp 999 89
* 6 127
s 1001
* 1002 1
* 660 17
s 1004
= 1003 1005
imp 1006 89
all 1007
imp 1008 89
imp 1000 1009
all 1010
imp 1011 89
all 1012
imp 1013 89
imp 996 1014
imp 392 1015
all 1016
all 1017
s 618
+ 934 5
* 1019 1020
+ 17 1021
* 1 1020
+ 1023 17
* 1024 334
+ 1025 5
= 1022 1026
all 1027
all 1028
all 1029
all 1030
* 660 1
= 1032 5
imp 1033 89
all 1034
imp 1035 89
+ 266 5
= 1037 666
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 664 1042
imp 1043 89
imp 1036 1044
imp 673 1045
all 1046
all 1047
all 1048
all 1049
all 1050
= 59 127
imp 1052 89
all 1053
imp 1054 89
imp 456 1055
imp 227 1056
all 1057
= 5 666
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 664 1063
imp 1064 89
= 169 266
imp 1066 89
all 1067
imp 1068 89
* 168 400
s 1070
= 7 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 5
= 314 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1075 1082
imp 1083 89
= 112 1077
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1075 1089
imp 1090 89
imp 1084 1091
imp 1069 1092
all 1093
all 1094
imp 1095 89
imp 1065 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 456 1101
imp 1058 1102
imp 501 1103
all 1104
all 1105
all 1106
all 1107
imp 265 564
all 1109
all 1110
all 1111
all 1112
= 128 5
imp 1114 89
all 1115
imp 1116 89
* 168 127
s 1118
= 7 1119
imp 1120 89
all 1121
imp 1122 89
* 1 1119
+ 1124 5
= 112 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1123 1130
imp 1131 89
imp 1084 1132
imp 1069 1133
all 1134
all 1135
imp 1136 89
all 1137
imp 1138 89
imp 1117 1139
imp 913 1140
imp 227 1141
all 1142
all 1143
all 1144
all 1145
* 168 314
s 1147
= 7 1148
imp 1149 89
all 1150
imp 1151 89
* 1 1148
+ 1153 5
= 405 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1152 1159
imp 1160 89
imp 1161 265
imp 404 1162
all 1163
all 1164
imp 1165 89
imp 440 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
all 1174
all 1175
all 1176
all 1177
* 168 405
s 1179
= 7 1180
imp 1181 89
all 1182
imp 1183 89
* 1 1180
+ 1185 5
= 513 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
imp 1193 1084
imp 1069 1194
all 1195
all 1196
= 169 112
imp 1198 89
all 1199
imp 1200 89
= 266 1125
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1123 1206
imp 1207 89
imp 1208 1084
imp 1201 1209
imp 1197 1210
all 1211
all 1212
all 1213
all 1214
all 1215
all 1216
all 1217
* 112 266
s 1219
+ 1220 1
= 1221 760
imp 1222 89
all 1223
imp 1224 89
+ 765 1219
= 17 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1225 1231
imp 1232 89
imp 1233 89
imp 757 1234
imp 1235 89
imp 1236 89
imp 246 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 833 1245
all 1246
all 1247
all 1248
= 231 5
imp 1250 89
all 1251
imp 1252 89
= 6 0
imp 1254 191
= 223 168
imp 1256 89
all 1257
imp 1258 89
= 8 334
imp 1260 89
all 1261
imp 1262 89
s 334
+ 1264 1
= 1265 457
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 452 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1259 1278
imp 388 1279
imp 1280 89
imp 1255 1281
imp 1282 89
imp 1283 89
imp 397 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
all 1289
imp 1253 1290
all 1291
= 8 51
imp 1293 89
all 1294
imp 1295 89
imp 1296 307
imp 307 307
= 223 0
imp 1299 89
all 1300
imp 1301 89
= 8 0
imp 1303 89
all 1304
imp 1305 89
* 5 17
= 223 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1306 1312
imp 1313 89
imp 1314 89
imp 722 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1302 1320
imp 1253 1321
imp 1322 89
imp 1298 1323
imp 1324 89
imp 1325 89
imp 1297 1326
imp 1327 89
all 1328
imp 306 381
all 1330
all 1331
imp 478 89
all 1333
imp 1334 89
all 1335
all 1336
= 113 457
imp 1338 89
all 1339
imp 1340 89
imp 505 1254
imp 396 1254
= 6 334
v n10
* 5 1345
s 1346
+ 1347 1
= 1348 272
imp 1349 89
all 1350
imp 1351 89
+ 277 1346
= 127 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 265 1360
imp 404 1361
all 1362
all 1363
imp 1364 441
imp 1365 89
imp 1366 89
imp 246 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
= 7 266
imp 1376 89
all 1377
imp 1378 89
+ 266 1
= 1380 693
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
imp 1379 1385
imp 1386 89
imp 1387 89
imp 1375 1388
imp 1389 89
imp 1390 89
imp 1344 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 388 1399
imp 497 1400
imp 1401 89
imp 1343 1402
imp 1403 89
imp 1404 89
imp 1342 1405
imp 1406 89
imp 1341 1407
imp 1000 1408
imp 452 1409
imp 388 1410
imp 497 1411
all 1412
all 1413
all 1414
all 1415
imp 1341 89
imp 1000 1417
imp 1418 89
imp 1419 89
imp 452 1420
imp 1421 89
imp 1422 89
imp 1254 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1253 1431
imp 313 1432
imp 1433 89
imp 1297 1434
imp 1435 89
imp 1436 89
imp 308 1437
imp 1438 89
imp 1296 1439
all 1440
all 1441
imp 306 1439
all 1443
all 1444
imp 306 89
imp 306 191
= 6 17
imp 404 529
all 1449
all 1450
imp 1451 441
imp 1452 89
imp 1453 89
imp 246 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
= 7 127
imp 1463 89
all 1464
imp 1465 89
= 128 267
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
imp 1466 1471
imp 1472 89
imp 1473 89
imp 1462 1474
imp 1475 89
imp 1476 89
imp 1448 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 313 1485
imp 388 1486
imp 1487 89
imp 1447 1488
imp 1489 89
imp 1490 89
imp 397 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
hyp
imp 1296 89
spec 228 1 1497
= 223 230
imp 1500 89
all 1501
imp 1502 89
imp 1253 227
imp 1503 1504
imp 108 227
imp 392 1506
all 1507
spec 125 51 1497
spec 1508 230 1509
spec 1505 1 1510
spec 102 51 1497
mp 1503 1511 1512
mp 1253 1513 1497
mp 227 1499 1514
imp 505 191
imp 1448 1391
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 388 1524
imp 497 1525
imp 1526 89
imp 397 1527
imp 1528 89
imp 1529 89
imp 1516 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
= 335 267
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
imp 456 1540
imp 1541 89
imp 1542 89
imp 1462 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 392 1548
imp 497 1549
imp 1550 89
imp 399 1551
imp 1552 89
imp 1553 89
imp 1516 1554
imp 1555 89
imp 1556 89
all 1557
= 1380 51
imp 1559 89
all 1560
imp 1561 89
imp 1562 191
= 231 266
imp 1564 89
all 1565
imp 1566 89
= 335 693
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 456 1572
imp 1573 89
imp 1574 89
imp 1375 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 392 1580
imp 1567 1581
imp 1582 89
imp 399 1583
imp 1584 89
imp 1585 89
imp 1563 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
spec 1336 17 1497
spec 1591 1 1592
v n11
* 5 1594
s 1595
+ 1596 1
= 1597 272
imp 1598 89
all 1599
imp 1600 89
+ 277 1595
= 127 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
imp 1601 1607
imp 1608 89
imp 265 1609
imp 404 1610
all 1611
all 1612
imp 1613 441
imp 1614 89
imp 1615 89
imp 246 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
= 7 400
imp 1625 89
all 1626
imp 1627 89
+ 400 1
= 1629 315
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1628 1634
imp 1635 89
imp 1636 89
imp 1624 1637
imp 1638 89
imp 1639 89
imp 1448 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 497 1648
imp 1567 1649
imp 1650 89
imp 1516 1651
imp 1652 89
imp 1653 89
imp 1563 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 507 191
= 565 693
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
imp 564 1665
imp 1666 89
imp 1667 89
imp 1375 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 501 1673
imp 1567 1674
imp 1675 89
imp 1660 1676
imp 1677 89
imp 1678 89
imp 1563 1679
imp 1680 89
imp 1681 1673
imp 501 1682
imp 1567 1683
= 231 400
imp 1685 89
all 1686
imp 1687 89
= 1629 51
imp 1689 89
all 1690
imp 1691 89
imp 1692 191
= 335 315
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 456 1698
imp 1699 89
imp 1700 89
imp 1624 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 392 1706
imp 1688 1707
imp 1708 89
imp 399 1709
imp 1710 89
imp 1711 89
imp 1693 1712
imp 1713 89
imp 1714 1706
imp 392 1715
imp 1688 1716
all 1717
spec 483 112 1497
spec 1718 5 1719
spec 1684 1 1720
mp 497 1721 1497
= 231 168
imp 1723 89
all 1724
imp 1725 89
= 231 6
imp 1727 89
all 1728
imp 1729 89
imp 1730 227
spec 898 51 1497
spec 1731 5 1732
subst 1253 17 6 1497 1497
mp 1726 1733 1734
mp 392 1722 1735
mp 1556 1736 1497
v n12
* 5 1738
s 1739
+ 1740 1
= 1741 272
imp 1742 89
all 1743
imp 1744 89
+ 277 1739
= 127 1746
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 1745 1751
imp 1752 89
imp 265 1753
imp 404 1754
all 1755
all 1756
imp 1757 441
imp 1758 89
imp 1759 89
imp 246 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
= 7 314
imp 1769 89
all 1770
imp 1771 89
+ 314 1
= 1773 406
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 1772 1778
imp 1779 89
imp 1780 89
imp 1768 1781
imp 1782 89
imp 1783 89
imp 1448 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1567 1792
imp 1688 1793
imp 1794 89
imp 1563 1795
imp 1796 89
imp 1797 89
imp 1693 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1562 1254
imp 1344 1640
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 497 1812
imp 1567 1813
imp 1814 89
imp 1342 1815
imp 1816 89
imp 1817 89
imp 1804 1818
imp 1819 89
spec 1801 6 1497
imp 512 1361
all 1822
all 1823
imp 1824 549
imp 1825 89
imp 1826 89
imp 246 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
= 168 0
imp 1692 1836
imp 1562 1836
= 6 425
imp 1839 1784
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1567 1847
imp 1688 1848
imp 1849 89
imp 1838 1850
imp 1851 89
imp 1852 89
imp 1837 1853
imp 1854 89
imp 1384 1855
imp 1379 1856
imp 1835 1857
imp 1567 1858
imp 1688 1859
= 231 314
imp 1861 89
all 1862
imp 1863 89
= 1773 51
imp 1865 89
all 1866
imp 1867 89
imp 1868 1254
imp 1692 1254
v n13
* 5 1871
s 1872
+ 1873 1
= 1874 272
imp 1875 89
all 1876
imp 1877 89
+ 277 1872
= 127 1879
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
imp 1878 1884
imp 1885 89
imp 265 1886
imp 404 1887
all 1888
all 1889
imp 1890 441
imp 1891 89
imp 1892 89
imp 246 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
= 7 405
imp 1902 89
all 1903
imp 1904 89
+ 405 1
= 1906 514
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1905 1911
imp 1912 89
imp 1913 89
imp 1901 1914
imp 1915 89
imp 1916 89
imp 1344 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1688 1925
imp 1864 1926
imp 1927 89
imp 1870 1928
imp 1929 89
imp 1930 89
imp 1869 1931
imp 1932 89
imp 1633 1933
imp 1628 1934
imp 1624 1935
imp 1688 1936
imp 1864 1937
all 1938
= 231 405
imp 1940 89
all 1941
imp 1942 89
= 113 406
imp 1944 89
all 1945
imp 1946 89
= 1906 51
imp 1948 89
all 1949
imp 1950 89
imp 1951 1254
v n14
* 5 1953
s 1954
+ 1955 1
= 1956 272
imp 1957 89
all 1958
imp 1959 89
+ 277 1954
= 127 1961
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
imp 1960 1966
imp 1967 89
imp 265 1968
imp 404 1969
all 1970
all 1971
imp 1972 441
imp 1973 89
imp 1974 89
imp 246 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
= 1380 1346
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
imp 1379 1988
imp 1989 89
imp 1990 89
imp 1983 1991
imp 1992 89
imp 1993 89
imp 1344 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 388 2002
imp 1943 2003
imp 2004 89
imp 1343 2005
imp 2006 89
imp 2007 89
imp 1952 2008
imp 2009 89
imp 1947 2010
imp 1000 2011
imp 1768 2012
imp 388 2013
imp 1943 2014
all 2015
all 2016
spec 1415 127 1497
spec 2017 112 2018
spec 1939 5 2019
spec 1860 1 2020
mp 1567 2021 1497
mp 497 2022 1497
mp 1462 2023 1497
= 1 127
refl 112
law 2026
subst 2025 112 168 1497 2027
spec 175 1 1497
spec 174 17 2029
mp 456 2030 1497
subst 186 168 112 2028 2031
mp 1466 2024 2032
* 17 400
= 8 2034
imp 2035 89
all 2036
imp 2037 89
subst 2038 168 112 2028 1497
mp 1470 2033 2039
mp 1820 1821 2040
intro 2041
intro 2042
mp 1539 1497 1497
intro 2044
intro 2045
mp 1541 1497 2046
intro 2047
dne 2048
mp 1539 2043 2049
intro 2050
mp 456 1497 1497
intro 2052
intro 2053
mp 1541 1497 2054
intro 2055
dne 2056
mp 456 2051 2057
intro 2058
mp 1542 1497 1497
intro 2060
intro 2061
mp 1544 1497 2062
intro 2063
dne 2064
mp 1542 2059 2065
intro 2066
mp 1462 1497 1497
intro 2068
intro 2069
mp 1544 1497 2070
intro 2071
dne 2072
mp 1462 2067 2073
intro 2074
mp 1545 2075 1497
mp 1803 1497 2076
intro 2077
gen 2078
mp 1547 1737 2079
intro 2080
dne 2081
mp 1659 1497 2082
intro 2083
gen 2084
mp 1558 1593 2085
intro 2086
dne 2087
mp 1535 1497 2088
intro 2089
gen 2090
mp 196 1515 2091
intro 2092
dne 2093
intro 2094
spec 221 1 1497
spec 220 51 2096
mp 1498 2097 1497
mp 1253 2095 2098
intro 2099
imp 914 1000
spec 221 5 1497
spec 2101 51 2102
mp 1446 2103 1497
mp 313 2100 2104
mp 1496 1497 2105
intro 2106
spec 1494 0 1497
imp 396 307
= 113 267
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 1000 2114
imp 2115 89
imp 2116 89
imp 1462 2117
imp 2118 89
imp 2119 89
imp 1254 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 1253 2128
imp 388 2129
imp 2130 89
imp 1297 2131
imp 2132 89
imp 2133 89
imp 2109 2134
imp 2135 89
imp 1296 2136
spec 1441 5 1497
spec 2137 1 2138
mp 1296 2139 1497
mp 1439 2108 2140
intro 2141
mp 1496 1497 2142
intro 2143
mp 1498 2107 2144
intro 2145
dne 2146
mp 1496 1497 2147
intro 2148
imp 396 2136
spec 1444 5 1497
spec 2150 1 2151
mp 306 2152 1497
mp 1439 2108 2153
intro 2154
mp 1496 1497 2155
intro 2156
mp 1446 2149 2157
intro 2158
dne 2159
gen 2160
gen 2161
intro 2162
refl 0
law 2164
intro 2165
mp 308 1497 2166
mp 1297 1497 2166
= 231 51
imp 2169 89
all 2170
imp 2171 89
spec 181 51 1497
imp 121 1253
imp 388 2174
imp 108 1253
imp 313 2176
all 2177
spec 125 230 1497
spec 2178 5 2179
spec 2175 51 2180
mp 313 2181 1497
mp 306 2182 1497
mp 2172 2173 2183
intro 2184
dne 2185
intro 2186
intro 2187
mp 1433 2168 2188
intro 2189
mp 1436 2167 2190
intro 2191
intro 2192
gen 2193
gen 2194
mp 1445 2163 2195
intro 2196
spec 2178 1 2179
spec 2177 51 2198
mp 1253 2199 1497
mp 1296 2200 1497
mp 2172 2173 2201
intro 2202
dne 2203
intro 2204
intro 2205
mp 1433 2168 2206
intro 2207
mp 1436 2167 2208
intro 2209
intro 2210
gen 2211
gen 2212
mp 1442 2197 2213
intro 2214
= 1380 5
imp 2216 89
all 2217
imp 2218 89
imp 2219 1253
imp 1567 2220
spec 2178 112 2179
spec 2221 51 2222
mp 497 2223 1497
mp 505 2224 1497
mp 2172 2173 2225
intro 2226
dne 2227
intro 2228
mp 1342 1497 2229
imp 1117 1253
imp 497 2231
spec 2178 17 2179
spec 2232 51 2233
mp 388 2234 1497
mp 396 2235 1497
mp 2172 2173 2236
intro 2237
dne 2238
intro 2239
mp 1343 1497 2240
= 168 168
imp 560 1474
imp 2243 89
imp 2244 89
imp 2242 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
spec 1397 5 1497
= 6 6
imp 2252 1423
imp 2253 89
spec 2248 1 1497
refl 6
law 2256
mp 2252 1497 2257
mp 452 1497 1497
mp 1000 1497 1497
mp 1341 2260 1497
intro 2261
mp 1419 2259 2262
intro 2263
mp 1422 2258 2264
intro 2265
mp 2254 2255 2266
intro 2267
mp 2250 2251 2268
intro 2269
intro 2270
intro 2271
mp 1401 2241 2272
intro 2273
mp 1404 2230 2274
intro 2275
intro 2276
intro 2277
intro 2278
intro 2279
intro 2280
gen 2281
gen 2282
gen 2283
gen 2284
mp 1416 2215 2285
intro 2286
spec 198 1 1497
mp 192 2288 1497
imp 1462 573
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 501 2294
imp 497 2295
imp 2296 89
imp 1660 2297
imp 2298 89
imp 2299 89
imp 1516 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
= 1 17
refl 5
law 2307
subst 2306 5 193 1497 2308
= 1265 693
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
imp 1263 2314
imp 2315 89
imp 2316 89
imp 1375 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 1259 2322
imp 1567 2323
imp 2324 89
imp 1255 2325
imp 2326 89
imp 2327 89
imp 1563 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
spec 1291 17 1497
imp 396 89
imp 1117 89
imp 2336 1466
spec 221 17 1497
spec 2337 51 2338
mp 2335 2339 1497
mp 388 2334 2340
spec 2333 1 2341
subst 1591 193 5 2309 2342
mp 2305 1497 2343
intro 2344
gen 2345
mp 196 2289 2346
intro 2347
dne 2348
mp 1335 1497 2349
intro 2350
spec 1333 0 1497
imp 250 421
all 2353
all 2354
imp 2355 348
imp 2356 89
imp 2357 89
imp 246 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 865
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 227 2371
imp 388 2372
imp 2373 89
imp 309 2374
imp 2375 89
imp 2376 89
imp 2109 2377
imp 2378 89
= 1 5
refl 1
law 2381
subst 2380 1 0 1497 2382
spec 1328 5 1497
subst 2379 0 1 2383 2384
mp 381 2352 2385
intro 2386
mp 1335 1497 2387
intro 2388
mp 192 2351 2389
intro 2390
dne 2391
mp 1335 1497 2392
intro 2393
imp 396 2379
spec 1331 5 1497
spec 2395 1 2396
mp 306 2397 1497
mp 381 2352 2398
intro 2399
mp 1335 1497 2400
intro 2401
mp 1446 2394 2402
intro 2403
dne 2404
gen 2405
gen 2406
mp 1337 2287 2407
intro 2408
mp 309 1497 2166
mp 375 2410 2188
intro 2411
mp 378 2167 2412
intro 2413
intro 2414
gen 2415
gen 2416
mp 1332 2409 2417
intro 2418
mp 1298 1497 2166
spec 181 0 1497
= 2 0
imp 2422 89
all 2423
imp 2424 89
imp 97 227
imp 1302 2426
spec 1508 0 1509
spec 2427 0 2428
mp 1302 2429 1497
spec 92 0 1497
mp 2425 2430 2431
mp 1302 2421 2432
intro 2433
dne 2434
intro 2435
intro 2436
mp 1322 2420 2437
intro 2438
mp 1325 2168 2439
intro 2440
gen 2441
mp 1329 2419 2442
intro 2443
s 6
= 2445 0
imp 2446 191
= 223 270
imp 2448 89
all 2449
imp 2450 89
= 8 1264
imp 2452 89
all 2453
imp 2454 89
s 1264
+ 2456 1
= 2457 457
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 2455 2462
imp 2463 89
imp 2464 89
imp 452 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2451 2470
imp 388 2471
imp 2472 89
imp 2447 2473
imp 2474 89
imp 2475 89
imp 397 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 1289 2481
all 2482
= 51 0
imp 2484 191
= 223 51
imp 2486 89
all 2487
imp 2488 89
= 231 360
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
imp 1296 2494
imp 2495 89
imp 2496 89
imp 833 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2489 2502
imp 313 2503
imp 2504 89
imp 2485 2505
imp 2506 89
imp 2507 89
imp 1447 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
ind 1289
imp 2484 307
= 231 1307
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
imp 1296 2520
imp 2521 89
imp 2522 89
imp 722 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2489 2528
imp 1253 2529
imp 2530 89
imp 2515 2531
imp 2532 89
imp 2533 89
imp 1297 2534
imp 2535 89
spec 2511 0 1497
spec 383 1 1497
spec 382 51 2538
mp 1253 2539 1497
mp 2536 2537 2540
intro 2541
mp 2513 2514 2542
= 270 0
imp 2544 191
= 223 1264
imp 2546 89
all 2547
imp 2548 89
= 8 758
imp 2550 89
all 2551
imp 2552 89
s 758
+ 2554 1
= 2555 267
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 2553 2560
imp 2561 89
imp 2562 89
imp 1462 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2549 2568
imp 497 2569
imp 2570 89
imp 2545 2571
imp 2572 89
imp 2573 89
imp 1516 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
= 223 334
imp 2580 89
all 2581
imp 2582 89
imp 1836 191
= 8 425
imp 2585 89
all 2586
imp 2587 89
+ 758 1
= 2589 267
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2588 2594
imp 2595 89
imp 2596 89
imp 1462 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2583 2602
imp 497 2603
imp 2604 89
imp 2584 2605
imp 2606 89
imp 2607 89
imp 1516 2608
imp 2609 89
imp 2610 2602
imp 2583 2611
imp 497 2612
imp 1588 1580
imp 392 2614
imp 1567 2615
all 2616
spec 483 17 1497
spec 2617 6 2618
spec 2613 1 2619
mp 388 2620 1497
spec 488 5 1497
mp 1259 2621 2622
mp 1286 2623 1497
= 1264 0
imp 2625 191
= 223 758
imp 2627 89
all 2628
imp 2629 89
s 533
= 8 2631
imp 2632 89
all 2633
imp 2634 89
s 2631
+ 2636 1
= 2637 693
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 2635 2642
imp 2643 89
imp 2644 89
imp 1375 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2630 2650
imp 1567 2651
imp 2652 89
imp 2626 2653
imp 2654 89
imp 2655 89
imp 1563 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2544 1254
s 314
= 169 2663
imp 2664 89
all 2665
imp 2666 89
imp 2667 529
all 2668
all 2669
* 2631 5
s 2671
= 335 2672
imp 2673 89
all 2674
imp 2675 89
* 1 2672
+ 2677 112
= 17 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
imp 2676 2683
imp 2684 89
imp 2685 89
imp 2670 2686
imp 2687 89
imp 2688 89
imp 246 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 2563
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2549 2702
imp 497 2703
imp 2704 89
imp 2662 2705
imp 2706 89
imp 2707 89
imp 1342 2708
imp 2709 89
spec 2659 6 1497
imp 191 1836
s 405
= 169 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 1361
all 2718
all 2719
s 750
* 2721 5
s 2722
= 335 2723
imp 2724 89
all 2725
imp 2726 89
* 1 2723
+ 2728 112
= 17 2729
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 2727 2734
imp 2735 89
imp 2736 89
imp 2720 2737
imp 2738 89
imp 2739 89
imp 246 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
= 169 693
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 204 2753
imp 2754 89
imp 2755 89
imp 2748 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 227 2761
imp 1567 2762
imp 2763 89
imp 2712 2764
imp 2765 89
imp 2766 89
imp 1838 2767
imp 2768 89
+ 457 1
= 2770 1264
imp 2771 89
all 2772
imp 2773 89
* 17 266
+ 2775 1
= 2776 5
imp 2777 89
all 2778
imp 2779 89
= 8 2775
imp 2781 89
all 2782
imp 2783 89
= 457 1
imp 2784 2785
imp 2780 2786
spec 214 800 1497
spec 2787 270 2788
= 2555 5
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
imp 2794 2553
spec 492 270 1497
spec 2795 800 2796
mp 2462 2797 1497
mp 2774 2789 2798
mp 1269 2799 1497
imp 754 421
all 2801
all 2802
* 112 400
s 2804
+ 2805 1
= 2806 760
imp 2807 89
all 2808
imp 2809 89
+ 765 2804
= 17 2811
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
imp 2810 2816
imp 2817 89
imp 2818 89
imp 2803 2819
imp 2820 89
imp 2821 89
imp 246 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2697 2769
imp 1567 2831
imp 1692 398
imp 512 1610
all 2834
all 2835
imp 2836 549
imp 2837 89
imp 2838 89
imp 246 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
= 169 315
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
imp 204 2852
imp 2853 89
imp 2854 89
imp 2847 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 227 2860
imp 1688 2861
imp 2862 89
imp 857 2863
imp 2864 89
imp 2865 89
imp 2833 2866
imp 2867 89
imp 1375 2868
imp 1688 2869
all 2870
spec 882 112 1497
spec 2871 6 2872
spec 2832 800 2873
mp 497 2874 1497
* 112 314
s 2876
+ 2877 1
= 2878 2672
imp 2879 89
all 2880
imp 2881 89
+ 2677 2876
= 17 2883
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
imp 2882 2888
imp 2889 89
imp 2890 89
imp 2670 2891
imp 2892 89
imp 2893 89
imp 246 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 560 2902
imp 754 1361
all 2904
all 2905
* 112 405
s 2907
+ 2908 1
= 2909 760
imp 2910 89
all 2911
imp 2912 89
+ 765 2907
= 17 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 2913 2919
imp 2920 89
imp 2921 89
imp 2906 2922
imp 2923 89
imp 2924 89
imp 246 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 1375 2933
all 2934
spec 1248 112 1497
spec 2935 5 2936
spec 2903 1 2937
mp 452 2938 1497
mp 2830 2875 2939
subst 2769 800 270 2800 2940
mp 2710 2711 2941
intro 2942
mp 2661 1497 2943
intro 2944
imp 2544 398
imp 560 2563
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2549 2951
imp 497 2952
imp 2953 89
imp 2946 2954
imp 2955 89
imp 2956 89
imp 506 2957
imp 2958 89
spec 2659 5 1497
imp 1562 507
imp 2625 507
= 169 405
imp 2963 89
all 2964
imp 2965 89
imp 2966 1361
all 2967
all 2968
* 750 5
s 2970
= 335 2971
imp 2972 89
all 2973
imp 2974 89
* 1 2971
+ 2976 112
= 17 2977
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 2975 2982
imp 2983 89
imp 2984 89
imp 2969 2985
imp 2986 89
imp 2987 89
imp 246 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2996 2645
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 2630 3001
imp 1567 3002
imp 3003 89
imp 2962 3004
imp 3005 89
imp 3006 89
imp 2961 3007
imp 3008 89
imp 2559 3009
imp 2553 3010
imp 560 3011
imp 2630 3012
imp 1567 3013
= 223 2631
imp 3015 89
all 3016
imp 3017 89
= 758 0
imp 3019 398
= 8 2721
imp 3021 89
all 3022
imp 3023 89
s 2721
+ 3025 1
= 3026 315
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
imp 3024 3031
imp 3032 89
imp 3033 89
imp 2847 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3018 3039
imp 1688 3040
imp 3041 89
imp 3020 3042
imp 3043 89
imp 3044 89
imp 2833 3045
imp 3046 89
imp 2641 3047
imp 2635 3048
imp 1375 3049
imp 3018 3050
imp 1688 3051
all 3052
imp 1868 398
imp 512 1754
all 3055
all 3056
imp 3057 549
imp 3058 89
imp 3059 89
imp 246 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
= 565 406
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
imp 564 3073
imp 3074 89
imp 3075 89
imp 3068 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 501 3081
imp 1864 3082
imp 3083 89
imp 508 3084
imp 3085 89
imp 3086 89
imp 3054 3087
imp 3088 89
imp 1697 3089
imp 456 3090
imp 1624 3091
imp 501 3092
imp 1864 3093
all 3094
all 3095
spec 594 112 1497
spec 3096 270 3097
spec 3053 5 3098
spec 3014 1 3099
mp 497 3100 1497
spec 488 168 1497
mp 2549 3101 3102
mp 452 3103 1497
= 335 1264
imp 3105 89
all 3106
imp 3107 89
= 25 425
imp 3109 89
all 3110
imp 3111 89
= 565 5
imp 3113 89
all 3114
imp 3115 89
imp 3116 108
imp 3112 3117
spec 125 1 1497
spec 124 168 3119
spec 3118 270 3120
mp 1263 3121 1497
spec 102 168 1497
mp 3108 3122 3123
mp 2455 3104 3124
mp 2461 3125 1497
mp 2959 2960 3126
intro 3127
mp 2661 1497 3128
intro 3129
mp 2462 2945 3130
intro 3131
dne 3132
intro 3133
mp 1269 1497 1497
intro 3135
intro 3136
mp 1271 1497 3137
intro 3138
dne 3139
mp 1269 3134 3140
intro 3141
mp 1263 1497 1497
intro 3143
intro 3144
mp 1271 1497 3145
intro 3146
dne 3147
mp 1263 3142 3148
intro 3149
mp 1272 1497 1497
intro 3151
intro 3152
mp 1274 1497 3153
intro 3154
dne 3155
mp 1272 3150 3156
intro 3157
intro 2259
intro 3159
mp 1274 1497 3160
intro 3161
dne 3162
mp 452 3158 3163
intro 3164
mp 1275 3165 1497
mp 2661 1497 3166
intro 3167
gen 3168
mp 1277 2624 3169
intro 3170
dne 3171
mp 2579 1497 3172
intro 3173
gen 3174
mp 1288 1497 3175
intro 3176
dne 3177
intro 3178
gen 3179
mp 2483 2543 3180
intro 3181
gen 3182
mp 1292 2444 3183
intro 3184
imp 2667 421
all 3186
all 3187
* 127 400
s 3189
+ 3190 1
= 3191 2672
imp 3192 89
all 3193
imp 3194 89
+ 2677 3189
= 17 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 3195 3201
imp 3202 89
imp 3203 89
imp 3188 3204
imp 3205 89
imp 3206 89
imp 246 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 2717 529
all 3216
all 3217
* 266 314
s 3219
+ 3220 1
= 3221 2723
imp 3222 89
all 3223
imp 3224 89
+ 2728 3219
= 17 3226
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 3225 3231
imp 3232 89
imp 3233 89
imp 3218 3234
imp 3235 89
imp 3236 89
imp 246 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
= 7 958
imp 3246 89
all 3247
imp 3248 89
* 1 958
+ 3250 5
= 400 3251
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 3249 3256
imp 3257 89
imp 3258 265
imp 2717 3259
all 3260
all 3261
imp 3262 89
imp 3233 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
s 2663
* 3271 5
s 3272
= 335 3273
imp 3274 89
all 3275
imp 3276 89
* 1 3273
+ 3278 112
= 17 3279
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 3277 3284
imp 3285 89
s 513
= 169 3287
imp 3288 89
all 3289
imp 3290 89
imp 1084 265
imp 3291 3292
all 3293
all 3294
imp 3295 89
imp 3286 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
* 17 127
= 513 1154
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
imp 1152 3310
imp 3311 89
imp 3312 265
imp 404 3313
all 3314
all 3315
imp 3316 89
imp 440 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
all 3325
all 3326
spec 1177 5 1497
spec 3327 1 3328
spec 1175 334 3329
spec 3304 3305 3330
imp 3291 1361
all 3332
all 3333
* 400 405
s 3335
+ 3336 1
= 3337 3273
imp 3338 89
all 3339
imp 3340 89
+ 3278 3335
= 17 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3341 3347
imp 3348 89
imp 3349 89
imp 3334 3350
imp 3351 89
imp 3352 89
imp 246 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
s 1345
= 169 3362
imp 3363 89
all 3364
imp 3365 89
imp 3366 1610
all 3367
all 3368
* 314 513
s 3370
+ 3371 1
s 2713
* 3373 5
s 3374
= 3372 3375
imp 3376 89
all 3377
imp 3378 89
* 1 3375
+ 3380 3370
= 17 3381
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
imp 3379 3386
imp 3387 89
imp 3388 89
imp 3369 3389
imp 3390 89
imp 3391 89
imp 246 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
= 112 239
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 237 3405
imp 3406 89
= 266 258
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 256 3412
imp 3413 89
= 266 1353
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 1352 3419
imp 3420 89
imp 3414 3421
imp 3291 3422
all 3423
all 3424
= 112 3342
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
imp 3341 3430
imp 3431 89
imp 3432 89
imp 3425 3433
imp 3434 89
imp 3435 89
imp 3407 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
spec 3398 5 1497
spec 3439 1 1497
* 51 112
s 3444
= 231 3445
imp 3446 89
all 3447
imp 3448 89
* 1 3445
+ 3450 51
= 127 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 3449 3456
imp 3457 89
= 223 750
imp 3459 89
all 3460
imp 3461 89
= 223 2663
imp 3463 89
all 3464
imp 3465 89
* 51 127
s 3467
= 7 3468
imp 3469 89
all 3470
imp 3471 89
* 1 3468
+ 3473 5
= 266 3474
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 3472 3479
imp 3480 89
* 51 17
s 3482
= 7 3483
imp 3484 89
all 3485
imp 3486 89
* 1 3483
+ 3488 5
= 112 3489
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
imp 3487 3494
imp 3495 89
imp 3481 3496
imp 3466 3497
spec 3261 0 1497
spec 3498 51 3499
spec 488 266 1497
mp 3462 3500 3501
mp 3458 3502 1497
mp 246 1497 3503
= 5 314
imp 3505 89
* 270 266
s 3507
= 516 3508
imp 3509 89
all 3510
imp 3511 89
* 1 3508
+ 3513 514
= 400 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3512 3519
imp 3520 89
+ 270 1
= 3522 2713
imp 3523 89
all 3524
imp 3525 89
= 1265 3287
imp 3527 89
all 3528
imp 3529 89
* 1264 400
s 3531
= 7 3532
imp 3533 89
all 3534
imp 3535 89
* 1 3532
+ 3537 5
= 314 3538
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 3536 3543
imp 3544 89
* 1264 127
s 3546
= 7 3547
imp 3548 89
all 3549
imp 3550 89
* 1 3547
+ 3552 5
= 266 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 3551 3558
imp 3559 89
imp 3545 3560
imp 3530 3561
* 1 405
imp 1161 3258
imp 3366 3564
all 3565
spec 3566 6 1497
spec 3562 3563 3567
= 335 5
imp 3569 89
all 3570
imp 3571 89
= 1265 6
imp 3573 89
all 3574
imp 3575 89
imp 3572 3576
spec 175 6 1497
spec 3577 314 3578
mp 2966 3579 1497
mp 3526 3568 3580
= 335 513
imp 3582 89
all 3583
imp 3584 89
* 334 400
s 3586
= 7 3587
imp 3588 89
all 3589
imp 3590 89
* 1 3587
+ 3592 5
= 314 3593
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
imp 3591 3598
imp 3599 89
= 1348 3532
imp 3601 89
all 3602
imp 3603 89
+ 3537 1346
= 314 3605
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 3604 3610
imp 3611 89
imp 3600 3612
imp 3585 3613
= 169 1345
imp 3615 89
all 3616
imp 3617 89
* 270 314
s 3619
= 1597 3620
imp 3621 89
all 3622
imp 3623 89
* 1 3620
+ 3625 1595
= 405 3626
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 3624 3631
imp 3632 89
imp 1161 3633
imp 3618 3634
all 3635
spec 3636 5 1497
spec 3614 1 3637
mp 2966 3638 1497
all 3566
s 1594
= 169 3641
imp 3642 89
all 3643
imp 3644 89
imp 3645 1194
all 3646
all 3647
= 335 3287
imp 3649 89
all 3650
imp 3651 89
imp 685 3600
imp 3652 3653
imp 3648 3654
s 1738
= 169 3656
imp 3657 89
all 3658
imp 3659 89
* 168 513
s 3661
= 7 3662
imp 3663 89
all 3664
imp 3665 89
* 1 3662
+ 3667 5
= 1345 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 3666 3673
imp 3674 89
imp 3675 1161
imp 3660 3676
all 3677
all 3678
imp 3258 1161
imp 3366 3680
imp 3679 3681
all 3682
* 168 1345
s 3684
= 7 3685
imp 3686 89
all 3687
imp 3688 89
* 1 3685
+ 3690 5
= 1594 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 3689 3696
imp 3697 89
imp 3698 1193
imp 1069 3699
all 3700
all 3701
imp 1084 1193
imp 1201 3703
imp 3702 3704
all 3705
all 3706
* 168 1594
s 3708
= 7 3709
imp 3710 89
all 3711
imp 3712 89
* 1 3709
+ 3714 5
= 1738 3715
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 3713 3720
imp 3721 89
= 1345 1077
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 1075 3727
imp 3728 89
imp 3722 3729
imp 1069 3730
all 3731
all 3732
= 405 1125
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
imp 1123 3738
imp 3739 89
imp 3740 3675
imp 1201 3741
imp 3733 3742
all 3743
all 3744
all 3745
* 168 1738
s 3747
= 7 3748
imp 3749 89
all 3750
imp 3751 89
* 1 3748
+ 3753 5
= 1871 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3752 3759
imp 3760 89
imp 3761 1084
imp 1069 3762
all 3763
all 3764
imp 1208 3698
imp 1201 3766
imp 3765 3767
all 3768
all 3769
all 3770
all 3771
= 1953 1186
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
imp 1184 3777
imp 3778 89
imp 3779 1084
imp 1069 3780
all 3781
all 3782
= 1738 1077
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 1075 3788
imp 3789 89
imp 1208 3790
imp 1201 3791
imp 3783 3792
all 3793
all 3794
all 3795
all 3796
all 3797
spec 1217 266 1497
spec 3798 127 3799
spec 3772 112 3800
spec 3746 17 3801
spec 3707 2663 3802
spec 3683 5 3803
spec 3655 1 3804
mp 3640 3805 1497
mp 2717 3806 1497
mp 265 3807 1497
mp 3258 3639 3808
mp 3521 3581 3809
intro 3810
= 25 405
imp 3812 89
all 3813
imp 3814 89
= 17 1
imp 3816 89
imp 3817 3572
imp 121 3818
spec 210 5 1497
spec 3819 314 3820
= 335 6
imp 3822 89
all 3823
imp 3824 89
imp 3825 121
spec 898 5 1497
spec 3826 314 3827
mp 2717 3828 1497
mp 3815 3821 3829
mp 3506 3830 1497
mp 2966 3811 3831
mp 528 1497 3832
intro 3833
* 17 1345
s 3835
+ 3836 1
* 2445 127
s 3838
= 3837 3839
imp 3840 89
all 3841
imp 3842 89
* 1 3839
+ 3844 3835
= 266 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 3843 3850
imp 3851 89
subst 2306 5 314 1497 2308
s 3287
* 3854 127
s 3855
= 1348 3856
imp 3857 89
all 3858
imp 3859 89
* 1 3856
+ 3861 1346
= 266 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3860 3867
imp 3868 89
* 2713 112
s 3870
= 7 3871
imp 3872 89
all 3873
imp 3874 89
* 1 3871
+ 3876 5
= 127 3877
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 3875 3882
imp 3883 89
+ 2663 1
= 3885 3871
imp 3886 89
all 3887
imp 3888 89
+ 3876 314
= 127 3890
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
imp 3889 3895
imp 3896 89
+ 2713 1
* 3287 127
s 3899
= 3898 3900
imp 3901 89
all 3902
imp 3903 89
* 1 3900
+ 3905 405
= 266 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3904 3911
imp 3912 89
= 7 3900
imp 3914 89
all 3915
imp 3916 89
+ 3905 5
= 266 3918
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 3917 3923
imp 3924 89
= 314 1
imp 3925 3926
imp 3913 3927
* 3362 266
s 3929
= 169 3930
imp 3931 89
all 3932
imp 3933 89
* 1 3930
+ 3935 17
= 400 3936
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
imp 3934 3941
imp 3942 89
= 7 3930
imp 3944 89
all 3945
imp 3946 89
+ 3935 5
= 400 3948
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
imp 3947 3953
imp 3954 89
imp 3955 104
imp 3943 3956
all 3957
= 169 3587
imp 3959 89
all 3960
imp 3961 89
+ 3592 17
= 314 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
imp 3962 3968
imp 3969 89
imp 3600 104
imp 3970 3971
all 3972
all 3973
= 405 666
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
imp 664 3979
imp 3980 89
= 405 678
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 677 3986
imp 3987 89
imp 3988 104
imp 3981 3989
all 3990
all 3991
all 3992
spec 691 112 1497
spec 3993 17 3994
spec 3974 314 3995
spec 3958 400 3996
spec 3928 1 3997
* 2713 266
s 3999
= 3885 4000
imp 4001 89
all 4002
imp 4003 89
* 1 4000
+ 4005 314
= 400 4006
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
imp 4004 4011
imp 4012 89
= 3898 2713
imp 4014 89
all 4015
imp 4016 89
+ 3287 1
= 4018 3287
imp 4019 89
all 4020
imp 4021 89
* 3287 400
s 4023
= 7 4024
imp 4025 89
all 4026
imp 4027 89
* 1 4024
+ 4029 5
= 314 4030
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
imp 4028 4035
imp 4036 89
imp 4037 3925
imp 4022 4038
spec 3566 314 1497
spec 4039 400 4040
spec 92 2663 1497
mp 4017 4041 4042
mp 4013 4043 1497
mp 3897 3998 4044
= 169 1002
imp 4046 89
all 4047
imp 4048 89
* 1 1002
+ 4050 17
= 266 4051
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
imp 4049 4056
imp 4057 89
subst 4058 5 314 1497 1497
mp 3884 4045 4059
subst 3869 400 1 4060 1497
subst 3852 314 5 3853 4061
mp 528 1497 4062
intro 4063
mp 3506 3834 4064
intro 4065
dne 4066
intro 4067
intro 4068
gen 4069
gen 4070
mp 3218 1497 4071
mp 3233 4072 1497
intro 4073
mp 3236 3504 4074
intro 4075
mp 3239 3443 4076
intro 4077
mp 3441 3442 4078
intro 4079
intro 4080
mp 3262 1497 1497
intro 4082
intro 4083
mp 3264 1497 4084
intro 4085
dne 4086
mp 3262 4081 4087
intro 4088
mp 3233 1497 1497
intro 4090
intro 4091
mp 3264 1497 4092
intro 4093
dne 4094
mp 3233 4089 4095
intro 4096
mp 3265 4097 1497
mp 3400 1497 4098
intro 4099
gen 4100
mp 3267 1497 4101
intro 4102
dne 4103
mp 3361 1497 4104
intro 4105
gen 4106
mp 3270 3331 4107
intro 4108
dne 4109
intro 4110
mp 440 1497 1497
intro 4112
intro 4113
mp 823 1497 4114
intro 4115
dne 4116
mp 440 4111 4117
intro 4118
mp 822 1497 1497
intro 4120
intro 4121
mp 823 1497 4122
intro 4123
dne 4124
mp 822 4119 4125
intro 4126
mp 824 1497 1497
intro 4128
intro 4129
mp 826 1497 4130
intro 4131
dne 4132
mp 824 4127 4133
intro 4134
mp 246 1497 1497
intro 4136
intro 4137
mp 826 1497 4138
intro 4139
dne 4140
mp 246 4135 4141
intro 4142
mp 827 4143 1497
mp 3245 1497 4144
intro 4145
gen 4146
mp 829 1497 4147
intro 4148
dne 4149
mp 3215 1497 4150
intro 4151
gen 4152
mp 832 1497 4153
intro 4154
dne 4155
intro 4156
gen 4157
gen 4158
gen 4159
mp 1249 3185 4160
intro 4161
* 334 314
s 4163
= 7 4164
imp 4165 89
all 4166
imp 4167 89
* 1 4164
+ 4169 5
= 405 4170
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 4168 4175
imp 4176 89
imp 4177 89
all 4178
imp 1193 89
all 4180
imp 4181 89
= 1345 258
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 256 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
all 4192
spec 748 400 1497
spec 4193 266 4194
spec 4182 5 4195
= 169 4164
imp 4197 89
all 4198
imp 4199 89
+ 4169 17
= 405 4201
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
imp 4200 4206
imp 4207 89
* 425 405
s 4209
= 7 4210
imp 4211 89
all 4212
imp 4213 89
* 1 4210
+ 4215 5
= 513 4216
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
imp 4214 4221
imp 4222 89
= 169 961
imp 4224 89
all 4225
imp 4226 89
* 1 961
+ 4228 17
= 400 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 4227 4234
imp 4235 89
= 7 961
imp 4237 89
all 4238
imp 4239 89
+ 4228 5
= 400 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 4240 4246
imp 4247 89
* 425 400
s 4249
= 169 4250
imp 4251 89
all 4252
imp 4253 89
* 1 4250
+ 4255 17
= 314 4256
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 4254 4261
imp 4262 89
= 7 4250
imp 4264 89
all 4265
imp 4266 89
+ 4255 5
= 314 4268
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
imp 4267 4273
imp 4274 89
imp 4275 104
imp 4263 4276
* 533 314
s 4278
= 169 4279
imp 4280 89
all 4281
imp 4282 89
* 1 4279
+ 4284 17
= 405 4285
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 4283 4290
imp 4291 89
= 7 4279
imp 4293 89
all 4294
imp 4295 89
+ 4284 5
= 405 4297
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 4296 4302
imp 4303 89
imp 4304 104
imp 4292 4305
all 4306
* 334 405
s 4308
= 169 4309
imp 4310 89
all 4311
imp 4312 89
* 1 4309
+ 4314 17
= 513 4315
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
imp 4313 4320
imp 4321 89
= 7 4309
imp 4323 89
all 4324
imp 4325 89
+ 4314 5
= 513 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4326 4332
imp 4333 89
imp 4334 104
imp 4322 4335
all 4336
all 4337
= 1345 666
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
imp 664 4343
imp 4344 89
= 1345 678
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
imp 677 4350
imp 4351 89
imp 4352 104
imp 4345 4353
all 4354
all 4355
all 4356
spec 691 266 1497
spec 4357 127 4358
spec 4338 17 4359
spec 4307 1 4360
spec 4277 5 4361
= 335 127
imp 4363 89
all 4364
imp 4365 89
= 565 266
imp 4367 89
all 4368
imp 4369 89
imp 4223 4275
imp 4370 4371
imp 404 3676
all 4373
spec 4374 17 1497
spec 4372 1 4375
mp 4366 4376 1497
mp 4177 4377 1497
mp 4248 4362 4378
mp 4236 4379 1497
subst 4223 1 5 4380 1497
mp 4208 1497 4381
intro 4382
gen 4383
mp 4179 4196 4384
intro 4385
dne 4386
intro 4387
intro 4388
intro 4389
gen 4390
gen 4391
gen 4392
gen 4393
gen 4394
gen 4395
gen 4396
mp 1218 4162 4397
intro 4398
imp 564 910
imp 227 4400
all 4401
+ 266 17
+ 4403 1
= 4404 5
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 4402 4409
imp 4410 89
imp 4411 89
imp 227 4412
imp 4413 89
imp 4414 89
all 4415
+ 400 112
+ 4417 1
= 4418 5
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
imp 913 4423
imp 4424 89
imp 4425 89
imp 227 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
spec 923 113 1497
spec 4431 5 4432
= 565 535
imp 4434 89
all 4435
imp 4436 89
+ 540 127
= 17 4438
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 4437 4443
imp 4444 89
imp 1193 265
imp 512 4446
all 4447
all 4448
imp 4449 89
imp 4445 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 1161 1132
imp 404 4459
all 4460
all 4461
imp 4462 89
all 4463
= 8 266
imp 4465 89
all 4466
imp 4467 89
imp 4468 910
imp 227 4469
all 4470
= 1629 5
imp 4472 89
all 4473
imp 4474 89
imp 1193 1132
imp 512 4476
all 4477
all 4478
imp 4479 89
all 4480
imp 4481 89
imp 4475 4482
imp 4471 4483
imp 227 4484
= 1773 5
imp 4486 89
all 4487
imp 4488 89
imp 3675 1132
imp 1069 4490
all 4491
all 4492
imp 4493 89
all 4494
imp 4495 89
imp 4489 4496
imp 913 4497
imp 227 4498
all 4499
= 1906 5
imp 4501 89
all 4502
imp 4503 89
= 1594 1077
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
imp 1075 4509
imp 4510 89
imp 4511 1132
imp 1069 4512
all 4513
all 4514
imp 4515 89
all 4516
imp 4517 89
imp 4504 4518
imp 913 4519
imp 227 4520
all 4521
all 4522
spec 1145 127 1497
spec 4523 112 4524
spec 4500 17 4525
spec 4485 1 4526
mp 227 4527 1497
mp 4402 4528 1497
= 1380 4403
imp 4530 89
all 4531
imp 4532 89
= 1629 4417
imp 4534 89
all 4535
imp 4536 89
imp 4422 4475
imp 4537 4538
= 1773 17
imp 4540 89
all 4541
imp 4542 89
imp 108 4489
imp 4543 4544
all 4545
+ 127 5
spec 125 127 1497
spec 4546 4547 4548
spec 4539 1 4549
= 4547 4547
spec 4531 5 1497
refl 4547
law 4553
mp 4551 4552 4554
intro 4555
mp 4533 4550 4556
mp 4408 4557 1497
mp 2219 4529 4558
+ 533 1
= 4560 2971
imp 4561 89
all 4562
imp 4563 89
+ 2976 266
= 17 4565
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
imp 4564 4570
imp 4571 89
imp 3675 265
imp 2966 4573
all 4574
all 4575
imp 4576 89
imp 4572 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
* 533 112
s 4586
= 565 4587
imp 4588 89
all 4589
imp 4590 89
* 1 4587
+ 4592 127
= 5 4593
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
imp 4591 4598
imp 4599 89
= 127 3251
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
imp 3249 4605
imp 4606 89
= 112 3251
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
imp 3249 4612
imp 4613 89
imp 4607 4614
imp 512 4615
all 4616
all 4617
imp 4618 89
imp 4600 4619
imp 4620 89
imp 4621 89
all 4622
imp 4468 993
imp 227 4624
all 4625
= 8 400
imp 4627 89
all 4628
imp 4629 89
imp 4630 1055
imp 227 4631
all 4632
* 750 127
s 4634
= 169 4635
imp 4636 89
all 4637
imp 4638 89
* 1 4635
+ 4640 17
= 5 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 4639 4646
imp 4647 89
= 266 1077
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
imp 1075 4653
imp 4654 89
imp 4655 1091
imp 2966 4656
all 4657
all 4658
imp 4659 89
imp 4648 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 456 4665
imp 4633 4666
imp 501 4667
imp 456 949
imp 227 4669
all 4670
= 5 4229
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 4227 4676
imp 4677 89
= 400 1154
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 1152 4683
imp 4684 89
= 112 1154
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
imp 1152 4690
imp 4691 89
imp 4685 4692
imp 1069 4693
all 4694
all 4695
imp 4696 89
imp 4678 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 564 4702
imp 4671 4703
imp 945 4704
all 4705
spec 1107 1 1497
spec 1106 5 4707
spec 4706 112 4708
spec 4668 17 4709
mp 392 4710 1497
mp 4626 4711 1497
= 4418 17
imp 4713 89
all 4714
imp 4715 89
= 113 4417
imp 4717 89
all 4718
imp 4719 89
+ 314 127
= 128 4721
imp 4722 89
all 4723
imp 4724 89
+ 4721 1
= 4726 5
imp 4727 89
all 4728
imp 4729 89
imp 4730 1117
imp 4725 4731
= 1380 17
imp 4733 89
all 4734
imp 4735 89
imp 108 2219
imp 4736 4737
all 4738
spec 125 17 1497
spec 4739 4403 4740
spec 4732 5 4741
+ 17 266
= 4743 4403
spec 4718 266 1497
+ 1 112
= 113 4746
spec 15 17 1497
spec 4747 266 4748
mp 4744 4745 4749
intro 4750
mp 4720 4742 4751
mp 4716 4752 1497
mp 117 4712 4753
+ 750 1
* 2663 5
s 4756
= 4755 4757
imp 4758 89
all 4759
imp 4760 89
* 1 4757
+ 4762 400
= 17 4763
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
imp 4761 4768
imp 4769 89
= 169 513
imp 4771 89
all 4772
imp 4773 89
imp 3698 265
imp 4774 4775
all 4776
all 4777
imp 4778 89
imp 4770 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
spec 4785 1 1497
imp 1193 4614
imp 512 4789
all 4790
all 4791
imp 4792 89
imp 4600 4793
imp 4794 89
spec 4580 17 1497
mp 4600 1497 1497
= 335 405
imp 4798 89
all 4799
imp 4800 89
= 266 3593
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 3591 4806
imp 4807 89
= 127 3593
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 3591 4813
imp 4814 89
imp 4808 4815
imp 4801 4816
= 266 1154
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 1152 4822
imp 4823 89
imp 4685 4824
imp 4774 4825
all 4826
spec 4827 5 1497
spec 4817 1 4828
mp 512 4829 1497
* 334 513
s 4831
= 7 4832
imp 4833 89
all 4834
imp 4835 89
* 1 4832
+ 4837 5
= 1345 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 4836 4843
imp 4844 89
imp 4845 4808
imp 4801 4846
imp 3698 4685
imp 4774 4848
all 4849
spec 4850 5 1497
spec 4847 1 4851
mp 512 4852 1497
mp 1193 4853 1497
mp 4607 4830 4854
intro 4855
intro 4856
gen 4857
gen 4858
mp 4792 4797 4859
intro 4860
mp 4795 4796 4861
intro 4862
mp 4582 4788 4863
intro 4864
intro 4865
mp 4618 1497 1497
intro 4867
intro 4868
mp 4620 1497 4869
intro 4870
dne 4871
mp 4618 4866 4872
intro 4873
intro 4797
intro 4875
mp 4620 1497 4876
intro 4877
dne 4878
mp 4600 4874 4879
intro 4880
mp 4621 4881 1497
mp 4787 1497 4882
intro 4883
gen 4884
mp 4623 4754 4885
intro 4886
dne 4887
mp 4585 1497 4888
intro 4889
gen 4890
mp 4464 4559 4891
intro 4892
dne 4893
intro 4894
mp 4408 1497 1497
intro 4896
intro 4897
mp 4410 1497 4898
intro 4899
dne 4900
mp 4408 4895 4901
intro 4902
mp 4402 1497 1497
intro 4904
intro 4905
mp 4410 1497 4906
intro 4907
dne 4908
mp 4402 4903 4909
intro 4910
mp 4411 1497 1497
intro 4912
intro 4913
mp 4413 1497 4914
intro 4915
dne 4916
mp 4411 4911 4917
intro 4918
mp 227 1497 1497
intro 4920
intro 4921
mp 4413 1497 4922
intro 4923
dne 4924
mp 227 4919 4925
intro 4926
mp 4414 4927 1497
mp 4458 1497 4928
intro 4929
gen 4930
mp 4416 4433 4931
intro 4932
dne 4933
gen 4934
gen 4935
gen 4936
gen 4937
mp 1178 4399 4938
intro 4939
= 169 127
imp 4941 89
all 4942
imp 4943 89
imp 1161 4614
imp 4944 4945
all 4946
all 4947
imp 4948 89
all 4949
imp 4950 89
imp 456 4951
all 4952
= 25 17
imp 4954 89
all 4955
imp 4956 89
spec 4952 5 1497
spec 92 5 1497
mp 4957 4958 4959
intro 4960
= 169 425
imp 4962 89
all 4963
imp 4964 89
imp 4965 4945
all 4966
all 4967
imp 4968 89
all 4969
imp 4970 89
imp 1000 4971
imp 4952 4972
all 4973
= 2 17
imp 4975 89
all 4976
imp 4977 89
imp 250 1133
all 4979
all 4980
imp 4981 89
all 4982
imp 4983 89
imp 4978 4984
ind 4952
= 0 258
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
imp 256 4991
imp 4992 89
imp 3258 4993
imp 250 4994
all 4995
all 4996
spec 4982 0 1497
= 169 17
imp 4999 89
all 5000
imp 5001 89
spec 181 5 1497
= 335 0
imp 5004 89
all 5005
imp 5006 89
imp 97 3572
imp 5007 5008
= 565 17
imp 5010 89
all 5011
imp 5012 89
imp 108 3116
imp 5013 5014
all 5015
spec 125 6 1497
spec 5016 0 5017
spec 5009 5 5018
mp 250 5019 1497
spec 97 5 1497
mp 4978 5020 5021
mp 5002 5003 5022
intro 5023
dne 5024
intro 5025
intro 5026
gen 5027
gen 5028
mp 4997 4998 5029
intro 5030
intro 5031
mp 4985 4986 5032
= 169 533
imp 5034 89
all 5035
imp 5036 89
imp 1193 1091
imp 5037 5038
all 5039
all 5040
imp 5041 89
all 5042
imp 5043 89
imp 3600 89
all 5045
imp 1161 89
all 5047
imp 5048 89
= 513 258
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
imp 256 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
all 5059
spec 748 266 1497
spec 5060 127 5061
spec 5049 5 5062
imp 3675 4692
imp 754 5064
all 5065
all 5066
imp 5067 89
all 5068
imp 5069 89
* 425 266
s 5071
= 169 5072
imp 5073 89
all 5074
imp 5075 89
* 1 5072
+ 5077 17
= 5 5078
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
imp 5076 5083
imp 5084 89
imp 4824 4692
imp 404 5086
all 5087
all 5088
imp 5089 89
imp 5085 5090
imp 5091 89
imp 5092 89
all 5093
= 223 266
imp 5095 89
all 5096
imp 5097 89
= 59 400
imp 5099 89
all 5100
imp 5101 89
imp 4468 5102
imp 227 5103
all 5104
* 533 400
s 5106
= 169 5107
imp 5108 89
all 5109
imp 5110 89
* 1 5107
+ 5112 17
= 5 5113
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
imp 5111 5118
imp 5119 89
= 400 1186
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
imp 1184 5125
imp 5126 89
= 112 1186
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
imp 1184 5132
imp 5133 89
imp 5127 5134
imp 512 5135
all 5136
all 5137
imp 5138 89
imp 5120 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 4468 5144
imp 5105 5145
imp 5098 5146
= 223 400
imp 5148 89
all 5149
imp 5150 89
= 59 314
imp 5152 89
all 5153
imp 5154 89
imp 456 5155
imp 227 5156
all 5157
= 5 4201
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
imp 4200 5163
imp 5164 89
= 314 3668
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
imp 3666 5170
imp 5171 89
= 112 3668
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
imp 3666 5177
imp 5178 89
imp 5172 5179
imp 1069 5180
all 5181
all 5182
imp 5183 89
imp 5165 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 4630 5189
imp 5158 5190
imp 5151 5191
all 5192
= 405 1077
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 1075 5198
imp 5199 89
imp 5200 1091
imp 1069 5201
all 5202
all 5203
imp 5204 89
imp 1065 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 456 5210
imp 1058 5211
imp 501 5212
all 5213
all 5214
spec 1107 5 1497
spec 5215 112 5216
spec 5193 17 5217
spec 5147 1 5218
mp 945 5219 1497
= 8 314
imp 5221 89
all 5222
imp 5223 89
imp 5224 5102
imp 227 5225
spec 5226 1 1497
mp 227 5227 1497
= 128 400
imp 5229 89
all 5230
imp 5231 89
= 25 266
imp 5233 89
all 5234
imp 5235 89
imp 2219 108
imp 5236 5237
spec 124 112 3119
spec 5238 266 5239
mp 564 5240 1497
mp 5232 5241 1497
mp 4630 5228 5242
intro 5243
intro 5244
gen 5245
mp 952 5220 5246
= 1773 127
imp 5248 89
all 5249
imp 5250 89
imp 4504 108
imp 3815 5252
spec 124 400 3119
spec 5253 112 5254
* 425 314
s 5256
= 7 5257
imp 5258 89
all 5259
imp 5260 89
* 1 5257
+ 5262 5
= 405 5263
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
imp 5261 5268
imp 5269 89
= 8 405
imp 5271 89
all 5272
imp 5273 89
imp 5270 5274
= 8 513
imp 5276 89
all 5277
imp 5278 89
imp 1193 5279
all 5280
= 8 1345
imp 5282 89
all 5283
imp 5284 89
imp 4189 5285
all 5286
all 5287
spec 1112 400 1497
spec 5288 266 5289
spec 5281 17 5290
spec 5275 1 5291
mp 3600 5292 1497
mp 5224 5255 5293
mp 5251 5294 1497
mp 564 5247 5295
imp 3698 5134
imp 2667 5297
all 5298
all 5299
imp 5300 89
all 5301
imp 5302 89
spec 5301 1 1497
= 5 266
imp 5305 89
= 335 314
imp 5307 89
all 5308
imp 5309 89
= 400 4327
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
imp 4326 5315
imp 5316 89
= 127 4327
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
imp 4326 5322
imp 5323 89
imp 5317 5324
imp 5310 5325
= 266 3668
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 3666 5331
imp 5332 89
imp 5172 5333
imp 2966 5334
all 5335
spec 5336 5 1497
spec 5326 1 5337
mp 404 5338 1497
* 334 1345
s 5340
= 7 5341
imp 5342 89
all 5343
imp 5344 89
* 1 5341
+ 5346 5
= 1594 5347
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 5345 5352
imp 5353 89
imp 5354 5317
imp 5310 5355
imp 3722 5172
imp 2966 5357
all 5358
spec 5359 5 1497
spec 5356 1 5360
mp 404 5361 1497
mp 3675 5362 1497
mp 4824 5339 5363
intro 5364
= 25 400
imp 5366 89
all 5367
imp 5368 89
spec 3819 266 3820
spec 3826 266 3827
mp 754 5371 1497
mp 5369 5370 5372
mp 5306 5373 1497
mp 404 5365 5374
mp 4692 1497 5375
intro 5376
* 6 405
s 5378
= 169 5379
imp 5380 89
all 5381
imp 5382 89
* 1 5379
+ 5384 17
= 127 5385
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
imp 5383 5390
imp 5391 89
subst 2306 5 266 1497 2308
* 750 513
s 5394
= 7 5395
imp 5396 89
all 5397
imp 5398 89
* 1 5395
+ 5400 5
= 1345 5401
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
imp 5399 5406
imp 5407 89
* 2663 405
s 5409
= 7 5410
imp 5411 89
all 5412
imp 5413 89
* 1 5410
+ 5415 5
= 127 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 5414 5421
imp 5422 89
= 565 5395
imp 5424 89
all 5425
imp 5426 89
+ 5400 127
= 1345 5428
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
imp 5427 5433
imp 5434 89
* 2663 1345
s 5436
= 4560 5437
imp 5438 89
all 5439
imp 5440 89
* 1 5437
+ 5442 266
= 1594 5443
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
imp 5441 5448
imp 5449 89
= 7 5437
imp 5451 89
all 5452
imp 5453 89
+ 5442 5
= 1594 5455
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
imp 5454 5460
imp 5461 89
= 127 1
imp 5462 5463
imp 5450 5464
* 2713 1594
s 5466
= 169 5467
imp 5468 89
all 5469
imp 5470 89
* 1 5467
+ 5472 17
= 1738 5473
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
imp 5471 5478
imp 5479 89
= 7 5467
imp 5481 89
all 5482
imp 5483 89
+ 5472 5
= 1738 5485
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
imp 5484 5490
imp 5491 89
imp 5492 104
imp 5480 5493
all 5494
* 334 1738
s 5496
= 169 5497
imp 5498 89
all 5499
imp 5500 89
* 1 5497
+ 5502 17
= 1871 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
imp 5501 5508
imp 5509 89
= 7 5497
imp 5511 89
all 5512
imp 5513 89
+ 5502 5
= 1871 5515
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
imp 5514 5520
imp 5521 89
imp 5522 104
imp 5510 5523
all 5524
all 5525
= 1953 666
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
imp 664 5531
imp 5532 89
= 1953 678
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
imp 677 5538
imp 5539 89
imp 5540 104
imp 5533 5541
all 5542
all 5543
all 5544
spec 691 513 1497
spec 5545 405 5546
spec 5526 266 5547
spec 5495 112 5548
spec 5465 1 5549
mp 5435 5550 1497
mp 5408 5551 1497
subst 5423 112 1 5552 1497
intro 5553
* 6 1345
s 5555
= 169 5556
imp 5557 89
all 5558
imp 5559 89
* 1 5556
+ 5561 17
= 1594 5562
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
imp 5560 5567
imp 5568 89
= 1 400
refl 266
law 5571
subst 5570 266 5 5393 5572
subst 5569 5 266 5573 1497
mp 5408 5554 5574
subst 5392 266 5 5393 5575
mp 4692 1497 5576
intro 5577
mp 5306 5377 5578
intro 5579
dne 5580
intro 5581
intro 5582
gen 5583
gen 5584
mp 5067 5304 5585
intro 5586
intro 5587
mp 5089 1497 1497
intro 5589
intro 5590
mp 5091 1497 5591
intro 5592
dne 5593
mp 5089 5588 5594
intro 5595
mp 5085 1497 1497
intro 5597
intro 5598
mp 5091 1497 5599
intro 5600
dne 5601
mp 5085 5596 5602
intro 5603
mp 5092 5604 1497
mp 5303 1497 5605
intro 5606
gen 5607
mp 5094 5296 5608
intro 5609
dne 5610
mp 5070 1497 5611
intro 5612
gen 5613
mp 5046 5063 5614
intro 5615
dne 5616
mp 5044 1497 5617
intro 5618
gen 5619
mp 4950 2052 5620
intro 5621
dne 5622
intro 5623
= 25 168
imp 5625 89
all 5626
imp 5627 89
imp 186 108
imp 5628 5629
spec 124 193 3119
spec 5630 17 5631
spec 102 1 1497
mp 102 5632 5633
mp 1000 5634 1497
mp 456 5624 5635
intro 5636
intro 5637
gen 5638
mp 4974 5033 5639
mp 4953 4961 5640
intro 5641
intro 5642
intro 5643
gen 5644
gen 5645
gen 5646
gen 5647
mp 1146 4940 5648
intro 5649
mp 262 1497 1497
intro 5651
intro 5652
mp 264 1497 5653
intro 5654
dne 5655
+ 5 257
= 5657 127
spec 5234 257 1497
* 5 660
+ 17 5660
= 5661 1
= 1 266
refl 127
law 5664
subst 5663 127 258 1497 5665
= 25 42
spec 15 5 1497
spec 5667 257 5668
subst 5662 258 127 5666 5669
mp 5658 5659 5670
intro 5671
mp 5236 1497 5672
intro 5673
gen 5674
mp 261 5656 5675
intro 5676
dne 5677
intro 5678
gen 5679
gen 5680
gen 5681
gen 5682
mp 1113 5650 5683
intro 5684
* 6 266
s 5686
* 5687 1
* 5072 17
s 5689
= 5688 5690
imp 5691 89
all 5692
imp 5693 89
imp 1466 5694
all 5695
imp 5696 89
all 5697
imp 204 949
imp 227 5699
all 5700
* 6 400
s 5702
* 5703 1
* 3587 17
s 5705
= 5704 5706
imp 5707 89
all 5708
imp 5709 89
imp 1000 5710
all 5711
imp 5712 89
all 5713
imp 5714 89
imp 5701 5715
imp 945 5716
spec 1017 17 1497
spec 5717 5 5718
mp 501 5719 1497
mp 1058 5720 1497
= 335 5072
imp 5722 89
all 5723
imp 5724 89
+ 5077 112
= 5 5726
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 5725 5731
imp 5732 89
imp 1161 4692
imp 404 5734
all 5735
all 5736
imp 5737 89
imp 5733 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
* 660 5
s 5744
* 659 266
+ 5746 17
* 5745 5747
+ 266 5748
= 5749 666
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
imp 664 5754
imp 5755 89
* 5107 112
s 5757
* 5106 314
+ 5759 127
* 5758 5760
+ 314 5761
= 5762 1077
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
imp 1075 5767
imp 5768 89
imp 1084 5769
imp 1069 5770
all 5771
all 5772
imp 5773 89
imp 5756 5774
imp 5775 89
s 645
* 251 127
+ 5778 5
* 5777 5779
+ 127 5780
spec 5741 5781 1497
= 25 659
imp 5783 89
all 5784
imp 5785 89
imp 121 3825
spec 175 5 1497
spec 5787 251 5788
= 128 659
imp 5790 89
all 5791
imp 5792 89
= 25 127
imp 5794 89
all 5795
imp 5796 89
= 113 266
imp 5798 89
all 5799
imp 5800 89
imp 2219 121
imp 5801 5802
= 128 17
imp 5804 89
all 5805
imp 5806 89
imp 108 1117
imp 5807 5808
all 5809
spec 125 5 1497
spec 5810 112 5811
spec 5803 251 5812
mp 5797 5813 1497
+ 3467 1
= 5815 659
imp 5816 89
all 5817
imp 5818 89
= 128 3467
imp 5820 89
all 5821
imp 5822 89
* 51 266
= 1380 5824
imp 5825 89
all 5826
imp 5827 89
+ 5824 1
= 5829 5
imp 5830 89
all 5831
imp 5832 89
imp 5833 2219
imp 5828 5834
= 1629 17
imp 5836 89
all 5837
imp 5838 89
imp 108 4475
imp 5839 5840
all 5841
spec 125 112 1497
spec 5842 3444 5843
spec 5835 251 5844
= 112 3444
imp 5463 2219
spec 110 112 1497
spec 5847 3444 5848
= 1 3467
spec 56 112 1497
refl 3444
law 5852
subst 5850 3444 112 5851 5853
mp 5846 5849 5854
mp 5823 5845 5855
= 128 127
imp 5857 89
all 5858
imp 5859 89
= 223 425
imp 5861 89
all 5862
imp 5863 89
= 5829 426
imp 5865 89
all 5866
imp 5867 89
imp 2219 5868
imp 5864 5869
= 223 533
imp 5871 89
all 5872
imp 5873 89
+ 3482 1
= 5875 534
imp 5876 89
all 5877
imp 5878 89
imp 108 5879
imp 5874 5880
all 5881
= 5875 148
imp 5883 89
all 5884
imp 5885 89
imp 108 5886
imp 501 5887
all 5888
all 5889
spec 157 51 1497
spec 5890 168 5891
spec 5882 112 5892
spec 5870 112 5893
spec 488 17 1497
mp 2583 5894 5895
spec 92 112 1497
mp 5860 5896 5897
mp 5819 5856 5898
mp 5793 5814 5899
mp 5786 5789 5900
mp 664 1497 5901
* 1 5779
+ 5903 127
* 5904 252
+ 5905 5
= 5781 5906
spec 5751 5904 1497
s 1032
* 5909 5747
+ 266 5910
* 1 5747
+ 5912 266
* 5913 660
+ 5914 17
= 5911 5915
* 5072 1
s 5917
* 5071 400
+ 5919 5
* 5918 5920
+ 400 5921
* 1 5920
+ 5923 400
* 5924 5072
+ 5925 5
= 5922 5926
all 5927
* 5107 1
s 5929
* 5106 17
+ 5931 5
* 5930 5932
+ 17 5933
* 1 5932
+ 5935 17
* 5936 5107
+ 5937 5
= 5934 5938
all 5939
all 5940
spec 1030 251 1497
spec 5941 127 5942
spec 5928 5 5943
spec 5916 1 5944
mp 5907 5908 5945
intro 5946
mp 5753 5902 5947
intro 5948
mp 5756 1497 5949
* 1071 1
= 5951 5761
imp 5952 89
all 5953
imp 5954 89
* 4164 1
= 5956 5
imp 5957 89
all 5958
imp 5959 89
+ 405 5
= 5961 4201
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
imp 4200 5966
imp 5967 89
imp 5960 5968
imp 4208 5969
+ 5919 112
* 5690 5971
= 169 4210
imp 5973 89
all 5974
imp 5975 89
+ 4215 17
= 513 5977
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
imp 5976 5982
imp 5983 89
* 4210 1
= 5985 5
imp 5986 89
all 5987
imp 5988 89
+ 513 5
= 5990 5977
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
imp 5976 5995
imp 5996 89
imp 5989 5997
imp 5984 5998
all 5999
= 169 4832
imp 6001 89
all 6002
imp 6003 89
+ 4837 17
= 1345 6005
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
imp 6004 6010
imp 6011 89
* 4832 1
= 6013 5
imp 6014 89
all 6015
imp 6016 89
+ 1345 5
= 6018 6005
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 6004 6023
imp 6024 89
imp 6017 6025
imp 6012 6026
all 6027
all 6028
= 1594 666
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 664 6034
imp 6035 89
+ 1594 5
= 6037 666
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
imp 664 6042
imp 6043 89
imp 1036 6044
imp 6036 6045
all 6046
all 6047
all 6048
spec 1050 400 1497
spec 6049 266 6050
spec 6029 5 6051
spec 6000 1 6052
spec 5970 5972 6053
mp 1084 6054 1497
= 5951 5758
imp 6056 89
all 6057
imp 6058 89
* 750 314
s 6060
* 6061 127
s 6062
= 5956 6063
imp 6064 89
all 6065
imp 6066 89
* 6063 5
= 5956 6068
imp 6069 89
all 6070
imp 6071 89
imp 6067 6072
= 5985 17
imp 6074 89
all 6075
imp 6076 89
= 5985 69
imp 6078 89
all 6079
imp 6080 89
imp 6077 6081
all 6082
spec 895 5687 1497
spec 6083 5690 6084
spec 6073 5971 6085
* 6 314
s 6087
* 6088 1
= 6089 6063
imp 6090 89
all 6091
imp 6092 89
imp 1628 6093
spec 6094 5 1497
mp 1069 6095 1497
mp 6059 6086 6096
mp 5955 6055 6097
intro 6098
intro 6099
gen 6100
gen 6101
mp 5773 5950 6102
intro 6103
mp 5776 5782 6104
intro 6105
mp 5743 1497 6106
intro 6107
gen 6108
mp 5698 5721 6109
intro 6110
dne 6111
intro 6112
intro 6113
intro 6114
gen 6115
gen 6116
gen 6117
gen 6118
mp 1108 5685 6119
intro 6120
mp 664 1497 1497
intro 6122
intro 6123
mp 672 1497 6124
intro 6125
dne 6126
mp 664 1497 6127
mp 670 1497 1497
intro 6129
intro 6130
mp 672 1497 6131
intro 6132
dne 6133
+ 400 17
= 6135 5726
imp 6136 89
all 6137
imp 6138 89
= 5917 17
imp 6140 89
all 6141
+ 314 112
+ 5112 127
= 6143 6144
imp 6145 89
all 6146
imp 6147 89
* 8 5072
+ 6149 112
= 6135 6150
spec 6146 8 1497
* 18 5107
+ 6153 127
= 4746 6154
* 5 5072
+ 6156 112
= 1 314
refl 400
law 6159
subst 6158 400 6157 1497 6160
* 17 5107
+ 6162 127
+ 6163 1
= 6164 6154
= 1 112
* 5107 5
= 1 6167
refl 5917
law 6169
subst 6168 5917 17 1497 6170
refl 17
law 6172
subst 6166 17 5917 6171 6173
+ 6163 6167
= 6175 1
* 127 266
* 1 6177
* 1 266
* 5 6177
+ 267 112
+ 6180 6181
+ 5 6182
+ 6179 6183
+ 6178 6184
+ 1 6185
= 1 6154
= 6154 1
+ 6180 267
+ 5 6189
+ 6179 6190
+ 6178 6191
+ 1 6192
+ 6193 112
* 266 400
* 5 6195
* 17 6195
+ 6197 2034
+ 17 6198
+ 693 6199
+ 6196 6200
+ 5 6201
+ 6202 127
= 6203 1
+ 6192 112
+ 1 6205
+ 6201 127
+ 5 6207
= 6208 8
= 6207 1
+ 6191 112
+ 6178 6211
+ 6200 127
+ 6196 6213
+ 6196 1
= 6214 6215
= 6213 1
+ 6190 112
+ 6179 6218
+ 6199 127
+ 693 6220
+ 693 1
= 6221 6222
= 6220 1
+ 6189 112
+ 5 6225
+ 6198 127
+ 17 6227
= 6228 25
+ 6198 1
+ 2034 1
+ 6197 6231
= 6230 6232
* 400 314
* 112 6234
+ 6235 5
+ 6236 1
+ 6235 8
= 6237 6238
all 6239
spec 23 6180 1497
spec 6240 267 6241
spec 6233 112 6242
refl 6226
law 6244
subst 6229 6225 6182 6243 6245
+ 6199 1
+ 17 6230
= 6247 6248
+ 112 8
= 159 6250
all 6251
spec 23 5 1497
spec 6252 6189 6253
spec 6249 112 6254
subst 6224 6226 6183 6246 6255
refl 6219
law 6257
subst 6223 6218 6183 6256 6258
+ 6200 1
+ 693 6247
= 6260 6261
* 17 314
+ 6263 5
+ 6264 1
+ 6263 8
= 6265 6266
all 6267
spec 23 6179 1497
spec 6268 6190 6269
spec 6262 112 6270
subst 6217 6219 6184 6259 6271
refl 6212
law 6273
subst 6216 6211 6184 6272 6274
+ 6201 1
+ 6196 6260
= 6276 6277
* 17 6234
+ 6279 5
+ 6280 1
+ 6279 8
= 6281 6282
all 6283
spec 23 6178 1497
spec 6284 6191 6285
spec 6278 112 6286
subst 6210 6212 6185 6275 6287
refl 6206
law 6289
subst 6209 6205 6185 6288 6290
+ 6202 1
+ 5 6276
= 6292 6293
spec 23 1 1497
spec 22 6192 6295
spec 6294 112 6296
subst 6204 6206 6186 6291 6297
+ 1 127
= 6154 6299
= 6153 1
+ 6177 266
+ 51 6302
* 13 6303
+ 5 17
+ 6195 400
+ 51 6306
* 6305 6307
= 6308 1
+ 6178 6179
+ 1 6310
+ 6311 6190
+ 6196 693
+ 5 6313
+ 6314 6199
= 6315 1
+ 6310 6190
+ 1 6317
+ 6313 6199
+ 5 6319
= 6320 8
+ 6313 1
+ 6196 6222
= 6322 6323
spec 6284 6179 6285
spec 6324 6190 6325
refl 6318
law 6327
subst 6321 6317 6192 6326 6328
+ 6314 1
+ 5 6322
= 6330 6331
spec 22 6310 6295
spec 6332 6190 6333
subst 6316 6318 6193 6329 6334
* 1 6303
* 5 6303
+ 6336 6337
* 5 6307
* 17 6307
+ 6339 6340
= 6341 1
+ 6311 6337
+ 6314 6340
= 6344 6330
= 6340 1
* 5 51
* 5 6302
+ 6347 6348
* 17 51
* 17 6306
+ 6350 6351
= 6352 1
+ 5 6348
+ 17 6351
= 6355 25
+ 6195 1
* 17 6357
+ 6197 70
= 6358 6359
* 112 8
+ 148 884
= 6361 6362
all 6363
spec 74 5 1497
spec 6364 6177 6365
spec 6360 266 6366
refl 6354
law 6368
subst 6356 6348 6189 6367 6369
+ 1 6351
= 6352 6371
spec 53 5 1497
refl 6349
law 6374
subst 6372 6347 5 6373 6375
subst 6353 6354 6190 6370 6376
* 17 223
+ 6350 70
= 6378 6379
spec 6364 51 6365
spec 6380 6302 6381
subst 6346 6349 6190 6377 6382
refl 6343
law 6384
subst 6345 6337 6190 6383 6385
+ 1 6340
= 6341 6387
= 6339 1
* 1 6302
+ 52 6390
* 5 6306
+ 6347 6392
= 6393 1
+ 1 6390
+ 5 6392
= 6396 8
* 5 6357
+ 6196 59
= 6398 6399
spec 74 1 1497
spec 73 6177 6401
spec 6400 266 6402
refl 6395
law 6404
subst 6397 6390 6310 6403 6405
+ 1 6392
= 6393 6407
spec 53 1 1497
refl 6391
law 6410
subst 6408 52 1 6409 6411
subst 6394 6395 6311 6406 6412
* 5 223
+ 6347 59
= 6414 6415
spec 73 51 6401
spec 6416 6302 6417
subst 6389 6391 6311 6413 6418
refl 6338
law 6420
subst 6388 6336 6311 6419 6421
subst 6342 6343 6312 6386 6422
* 6305 1
+ 59 70
= 6424 6425
spec 80 1 1497
spec 79 5 6427
spec 6426 6303 6428
subst 6309 6338 6312 6423 6429
subst 6309 6312 6193 6335 6430
* 13 5072
* 6305 5107
= 6433 6424
= 5107 1
+ 6302 51
+ 6306 51
= 6437 1
+ 51 266
+ 6177 6439
+ 6195 223
+ 51 6357
= 6441 6442
+ 6234 8
+ 6234 1
+ 5 6445
= 6444 6446
all 6447
spec 34 6177 1497
spec 6448 51 6449
spec 6443 266 6450
+ 266 51
+ 6177 6452
+ 400 51
+ 6195 6454
= 6455 6357
+ 1 400
= 1629 6457
spec 15 266 1497
spec 6458 51 6459
refl 6453
law 6461
subst 6456 6452 6439 6460 6462
+ 6306 1
+ 6195 1629
= 6464 6465
+ 6234 5
+ 6467 1
= 6468 6444
all 6469
spec 23 6177 1497
spec 6470 266 6471
spec 6466 51 6472
subst 6438 6453 6440 6463 6473
subst 6438 6440 6303 6451 6474
s 6302
= 1 6437
+ 6302 0
s 6478
+ 6306 0
s 6480
= 6481 193
add0 6302
law 6483
refl 6479
law 6485
subst 6482 6478 6302 6484 6486
addS 6302 0
law 6488
subst 6438 6479 6476 6487 6489
refl 6436
law 6491
subst 6477 6436 6476 6490 6492
= 5107 193
= 5106 1
+ 51 127
* 6496 266
* 6439 400
= 6498 1
+ 266 6177
spec 6458 6177 6459
+ 5824 6177
* 51 400
+ 6503 6195
+ 1 6195
= 6504 6505
spec 56 266 1497
refl 6502
law 6508
subst 6506 5824 266 6507 6509
* 6439 1
* 266 1
+ 55 6512
= 6511 6513
+ 51 5
* 6515 1
+ 55 59
= 6516 6517
all 6518
spec 80 51 1497
spec 6519 127 6520
spec 6514 266 6521
subst 6499 6502 6500 6510 6522
subst 6499 6500 6302 6501 6523
* 1 400
= 5106 6525
= 533 1
+ 127 51
+ 1 266
= 1380 6529
spec 15 127 1497
spec 6530 51 6531
= 1 6452
= 6452 1
+ 127 0
s 6535
+ 266 0
s 6537
= 6538 193
add0 127
law 6540
refl 6536
law 6542
subst 6539 6535 127 6541 6543
addS 127 0
law 6545
subst 6534 6536 425 6544 6546
refl 6528
law 6548
subst 6533 6528 425 6547 6549
subst 6527 6528 6496 6532 6550
refl 5071
law 6552
subst 6526 425 6496 6551 6553
subst 6495 6497 6302 6524 6554
refl 5072
law 6556
subst 6494 5071 6302 6555 6557
subst 6435 6476 6436 6493 6558
subst 6435 6436 6303 6475 6559
refl 6432
law 6561
subst 6434 5072 6303 6560 6562
= 6153 5112
spec 5667 1 5668
refl 6149
law 6566
subst 6564 8 13 6565 6567
subst 6301 6432 6304 6563 6568
subst 6301 6304 6193 6431 6569
refl 6150
law 6571
subst 6300 6149 6193 6570 6572
subst 6188 6194 6186 6298 6573
subst 6187 6150 6186 6574 6572
+ 6183 6311
+ 2034 127
+ 6197 6577
+ 17 6578
+ 6579 6314
= 6580 1
+ 6179 6182
+ 6178 6582
+ 1 6583
+ 5 6584
+ 693 6578
+ 6196 6586
+ 5 6587
+ 17 6588
= 6589 1
+ 5 6583
+ 1 6591
+ 17 6587
+ 5 6593
= 6594 8
= 6593 1
+ 5 6582
+ 6178 6597
+ 17 6586
+ 6196 6599
= 6600 6215
+ 17 6222
+ 693 25
= 6602 6603
+ 5 113
= 6250 6605
all 6606
spec 34 5 1497
spec 6607 6179 6608
spec 6604 6182 6609
refl 6598
law 6611
subst 6601 6597 6184 6610 6612
+ 17 6215
+ 6196 25
= 6614 6615
spec 6607 6178 6608
spec 6616 6582 6617
subst 6596 6598 6185 6613 6618
refl 6592
law 6620
subst 6595 6591 6185 6619 6621
spec 6607 1 6608
spec 32 6583 6623
subst 6590 6592 6186 6622 6624
+ 6182 6311
+ 5 6626
+ 6578 6314
+ 17 6628
= 6629 25
= 6628 1
+ 6179 6181
+ 6178 6632
+ 1 6633
+ 6180 6634
+ 693 6577
+ 6196 6636
+ 5 6637
+ 6197 6638
= 6639 1
+ 6180 6633
+ 1 6641
+ 6197 6637
+ 5 6643
= 6644 8
= 6643 1
+ 6180 6632
+ 6178 6647
+ 6197 6636
+ 6196 6649
= 6650 6215
+ 6197 6222
+ 6197 1
+ 693 6653
= 6652 6654
+ 6235 1
+ 5 6656
= 6238 6657
all 6658
spec 34 6180 1497
spec 6659 6179 6660
spec 6655 6181 6661
refl 6648
law 6663
subst 6651 6647 6582 6662 6664
+ 6197 6215
+ 6196 6653
= 6666 6667
spec 6659 6178 6660
spec 6668 6632 6669
subst 6646 6648 6583 6665 6670
refl 6642
law 6672
subst 6645 6641 6583 6671 6673
+ 6197 8
+ 5 6653
= 6675 6676
spec 6659 1 6660
spec 6677 6633 6678
subst 6640 6642 6584 6674 6679
+ 6181 6311
+ 6180 6681
+ 6577 6314
+ 6197 6683
= 6684 6653
= 6683 1
+ 6179 112
+ 6178 6687
+ 1 6688
+ 267 6689
+ 693 127
+ 6196 6691
+ 5 6692
+ 2034 6693
= 6694 1
+ 267 6688
+ 1 6696
+ 2034 6692
+ 5 6698
= 6699 8
= 6698 1
+ 267 6687
+ 6178 6702
+ 2034 6691
+ 6196 6704
= 6705 6215
+ 2034 6222
+ 693 6231
= 6707 6708
+ 2876 8
+ 2876 1
+ 5 6711
= 6710 6712
all 6713
spec 34 267 1497
spec 6714 6179 6715
spec 6709 112 6716
refl 6703
law 6718
subst 6706 6702 6632 6717 6719
+ 2034 6215
+ 6196 6231
= 6721 6722
spec 6714 6178 6715
spec 6723 6687 6724
subst 6701 6703 6633 6720 6725
refl 6697
law 6727
subst 6700 6696 6633 6726 6728
+ 2034 8
+ 5 6231
= 6730 6731
spec 6714 1 6715
spec 6732 6688 6733
subst 6695 6697 6634 6729 6734
+ 112 6311
+ 267 6736
+ 127 6314
+ 2034 6738
= 6739 6231
= 6738 1
+ 112 6310
+ 1 6742
+ 127 6313
+ 5 6744
= 6745 8
= 6744 1
+ 112 6179
+ 6178 6748
+ 127 693
+ 6196 6750
= 6751 6215
= 128 6299
spec 15 112 1497
spec 6753 6179 6754
refl 6749
law 6756
subst 6752 6748 6687 6755 6757
+ 127 6215
+ 6196 128
= 6759 6760
+ 266 8
+ 5 1380
= 6762 6763
all 6764
spec 34 112 1497
spec 6765 6178 6766
spec 6761 6179 6767
subst 6747 6749 6688 6758 6768
refl 6743
law 6770
subst 6746 6742 6688 6769 6771
+ 127 8
+ 5 128
= 6773 6774
spec 6765 1 6766
spec 6775 6310 6776
subst 6741 6743 6689 6772 6777
refl 6737
law 6779
subst 6740 6736 6689 6778 6780
+ 6577 1
+ 2034 128
= 6782 6783
+ 2876 5
+ 6785 1
= 6786 6710
all 6787
spec 23 267 1497
spec 6788 112 6789
spec 6784 6311 6790
subst 6686 6737 6690 6781 6791
subst 6686 6690 6634 6735 6792
refl 6682
law 6794
subst 6685 6681 6634 6793 6795
+ 6578 1
+ 6197 6782
= 6797 6798
spec 6240 6181 6241
spec 6799 6311 6800
subst 6631 6682 6635 6796 6801
subst 6631 6635 6584 6680 6802
refl 6627
law 6804
subst 6630 6626 6584 6803 6805
+ 6579 1
+ 17 6797
= 6807 6808
spec 6252 6182 6253
spec 6809 6311 6810
subst 6581 6627 6585 6806 6811
subst 6581 6585 6186 6625 6812
+ 6183 5917
+ 6579 6167
= 6815 6807
= 6167 1
* 6303 1
* 6307 5
= 6819 1
* 6302 1
+ 55 6821
* 6306 5
+ 232 6823
= 6824 1
+ 1 6821
+ 5 6823
= 6827 8
= 6823 1
* 6177 1
+ 6830 6512
* 6195 5
* 400 5
+ 6832 6833
= 6834 1
+ 6178 6512
+ 6196 6833
= 6837 6215
* 400 1
= 6839 6525
spec 66 266 1497
spec 6840 1 6841
refl 6836
law 6843
subst 6838 6512 6179 6842 6844
+ 1 6833
= 6834 6846
= 6832 1
* 127 6179
* 266 693
= 6850 1
* 1 127
* 6852 266
* 267 1
* 5 6512
= 6854 6855
spec 86 1 1497
spec 85 127 6857
spec 6856 266 6858
* 127 1
* 6860 266
* 266 5
* 6862 400
= 6863 6525
= 6512 6179
spec 66 127 1497
spec 6865 1 6866
refl 6861
law 6868
subst 6864 6860 6852 6867 6869
= 1 6863
* 6862 1
* 266 59
= 6872 6873
* 6833 1
* 400 59
= 6875 6876
all 6877
spec 86 127 1497
spec 6878 1 6879
spec 6874 266 6880
subst 6871 6861 6849 6881 6869
subst 6851 6861 6853 6870 6882
subst 6851 6853 6178 6859 6883
* 127 6512
* 266 6833
= 6886 6512
refl 6885
law 6888
subst 6887 6512 6179 6842 6889
* 6195 1
* 266 6839
= 6891 6892
spec 6878 266 6879
spec 6893 1 6894
subst 6848 6885 6849 6890 6895
subst 6848 6849 6178 6884 6896
refl 6831
law 6898
subst 6847 6830 6178 6897 6899
subst 6835 6836 6310 6845 6900
* 6306 1
+ 6891 6839
= 6902 6903
* 6467 1
* 6234 1
+ 6906 59
= 6905 6907
all 6908
spec 80 6177 1497
spec 6909 266 6910
spec 6904 1 6911
subst 6829 6831 6310 6901 6912
refl 6826
law 6914
subst 6828 6821 6310 6913 6915
+ 1 6823
= 6824 6917
spec 56 1 1497
refl 6822
law 6920
subst 6918 55 1 6919 6921
subst 6825 6826 6311 6916 6922
* 6307 1
+ 55 6902
= 6924 6925
spec 6519 6302 6520
spec 6926 1 6927
subst 6820 6822 6311 6923 6928
= 6167 64
subst 6930 5072 6303 6560 6170
subst 6817 6818 6311 6929 6931
refl 6814
law 6933
subst 6816 5917 6311 6932 6934
+ 1 6167
= 6175 6936
= 6163 1
= 6163 6299
= 6162 1
= 6162 70
refl 6156
law 6942
subst 6941 5072 6303 6560 6943
subst 6940 6337 6190 6383 6944
refl 6157
law 6946
subst 6939 6156 6190 6945 6947
subst 6938 6218 6183 6256 6948
+ 6157 5917
refl 6950
law 6951
subst 6937 6157 6183 6949 6952
subst 6176 6814 6576 6935 6953
subst 6176 6576 6186 6813 6954
subst 6176 6186 6150 6575 6955
subst 6165 5917 17 6174 6956
subst 6155 6157 400 6161 6957
mp 6151 6152 6958
intro 6959
mp 6148 1497 6960
intro 6961
gen 6962
mp 6142 1497 6963
intro 6964
dne 6965
mp 6139 1497 6966
intro 6967
gen 6968
mp 669 6134 6969
intro 6970
dne 6971
mp 1041 6128 6972
intro 6973
intro 6974
intro 6975
gen 6976
gen 6977
gen 6978
gen 6979
gen 6980
mp 1051 6121 6981
intro 6982
* 127 112
+ 6984 17
* 427 6985
+ 112 6986
= 6987 1
* 1 360
* 17 112
* 1 6990
* 112 112
* 17 6992
* 1 6993
+ 17 6990
+ 5 6995
+ 6994 6996
+ 6991 6997
+ 6989 6998
+ 64 6999
* 5 6985
+ 7001 112
* 7002 425
+ 7003 17
= 1 7004
= 7004 1
+ 6994 6995
+ 6991 7007
+ 6989 7008
+ 64 7009
+ 7010 5
* 5 3305
* 112 127
* 5 7013
* 127 127
* 112 7015
* 5 7016
+ 112 7013
+ 7017 7018
+ 7014 7019
+ 7012 7020
+ 1307 7021
+ 7022 17
= 7023 1
+ 7009 5
+ 64 7025
+ 7021 17
+ 1307 7027
+ 1307 1
= 7028 7029
= 7027 1
+ 7008 5
+ 6989 7032
+ 7020 17
+ 7012 7034
+ 7012 1
= 7035 7036
= 7034 1
+ 7007 5
+ 6991 7039
+ 7019 17
+ 7014 7041
+ 7014 1
= 7042 7043
= 7041 1
+ 6995 5
+ 6994 7046
+ 7018 17
+ 7017 7048
+ 7017 1
= 7049 7050
= 7048 1
+ 5 6990
+ 17 7053
+ 112 25
+ 17 113
= 7055 7056
all 6775
spec 34 17 1497
spec 7058 5 7059
spec 7057 6990 7060
+ 6990 5
+ 17 7062
+ 7013 17
+ 112 7064
= 7065 113
+ 7013 1
+ 1 7013
= 7067 7068
spec 15 6990 1497
spec 7069 5 7070
refl 7063
law 7072
subst 7066 7062 7053 7071 7073
+ 7018 1
+ 112 7067
= 7075 7076
+ 4547 1
= 7078 6773
all 7079
spec 23 17 1497
spec 7080 6990 7081
spec 7077 5 7082
subst 7052 7063 7054 7074 7083
subst 7052 7054 6996 7061 7084
refl 7047
law 7086
subst 7051 7046 6996 7085 7087
+ 7019 1
+ 7017 7075
= 7089 7090
* 266 266
* 127 7092
* 17 7093
+ 7094 5
+ 7095 1
+ 7094 8
= 7096 7097
all 7098
spec 23 6994 1497
spec 7099 6995 7100
spec 7091 5 7101
subst 7045 7047 6997 7088 7102
refl 7040
law 7104
subst 7044 7039 6997 7103 7105
+ 7020 1
+ 7014 7089
= 7107 7108
* 17 6177
+ 7110 5
+ 7111 1
+ 7110 8
= 7112 7113
all 7114
spec 23 6991 1497
spec 7115 7007 7116
spec 7109 5 7117
subst 7038 7040 6998 7106 7118
refl 7033
law 7120
subst 7037 7032 6998 7119 7121
+ 7021 1
+ 7012 7107
= 7123 7124
* 17 1219
+ 7126 5
+ 7127 1
+ 7126 8
= 7128 7129
all 7130
spec 23 6989 1497
spec 7131 7008 7132
spec 7125 5 7133
subst 7031 7033 6999 7122 7134
refl 7026
law 7136
subst 7030 7025 6999 7135 7137
+ 7022 1
+ 1307 7123
= 7139 7140
+ 7062 1
+ 6990 8
= 7142 7143
all 7144
spec 23 64 1497
spec 7145 7009 7146
spec 7141 5 7147
subst 7024 7026 7000 7138 7148
= 7004 42
= 7003 1
+ 6991 17
+ 64 7152
+ 51 112
* 7153 7154
+ 7014 112
+ 1307 7156
* 7157 6496
= 7158 1
+ 64 6989
+ 7160 7008
+ 1307 7012
+ 7162 1
+ 1307 7036
= 7163 7164
spec 7145 6989 7146
spec 7165 7008 7166
* 64 7154
* 7152 7154
+ 7168 7169
* 1307 6496
* 7156 6496
+ 7171 7172
= 7173 1
+ 7160 7169
+ 7162 7172
= 7176 7163
= 7172 1
+ 6991 6994
+ 7179 6995
+ 7014 7017
+ 7181 1
+ 7014 7050
= 7182 7183
spec 7115 6994 7116
spec 7184 6995 7185
* 6991 7154
* 17 7154
+ 7187 7188
* 7014 6496
* 112 6496
+ 7190 7191
= 7192 1
+ 7179 7188
+ 7181 7191
= 7195 7182
= 7191 1
+ 6350 6990
* 112 51
+ 7199 7013
= 7200 7068
spec 53 17 1497
refl 7198
law 7203
subst 7201 6350 17 7202 7204
* 112 223
+ 7199 884
= 7206 7207
* 127 8
* 127 5
+ 7210 6860
= 7209 7211
all 7212
spec 74 17 1497
spec 7213 51 7214
spec 7208 112 7215
subst 7197 7198 6995 7205 7216
refl 7194
law 7218
subst 7196 7188 6995 7217 7219
+ 1 7191
= 7192 7221
= 7190 1
* 6991 51
* 6991 112
+ 7224 7225
* 7014 51
* 7014 127
+ 7227 7228
= 7229 1
+ 6991 7225
+ 7014 7228
= 7232 7043
= 7228 1
* 6990 112
* 1 7235
* 7013 127
* 5 7237
= 7238 59
* 7013 1
* 112 6860
= 7240 7241
* 7210 1
* 127 59
= 7243 7244
all 7245
spec 86 17 1497
spec 7246 112 7247
spec 7242 112 7248
refl 7236
law 7250
subst 7239 7235 6993 7249 7251
* 7014 1
* 5 7240
= 7253 7254
spec 85 6990 6857
spec 7255 112 7256
subst 7234 7236 6994 7252 7257
refl 7231
law 7259
subst 7233 7225 6994 7258 7260
+ 1 7228
= 7229 7262
spec 53 6991 1497
refl 7226
law 7265
subst 7263 7224 6991 7264 7266
subst 7230 7231 7179 7261 7267
* 7014 223
+ 7227 7253
= 7269 7270
* 7110 8
* 7110 5
* 7110 1
+ 7273 7274
= 7272 7275
all 7276
spec 74 6991 1497
spec 7277 51 7278
spec 7271 112 7279
subst 7223 7226 7179 7268 7280
refl 7189
law 7282
subst 7222 7187 7179 7281 7283
subst 7193 7194 7180 7220 7284
* 7156 1
+ 7253 884
= 7286 7287
* 7111 1
+ 7274 59
= 7289 7290
all 7291
spec 80 6991 1497
spec 7292 17 7293
spec 7288 7154 7294
subst 7178 7189 7180 7285 7295
subst 7178 7180 7008 7186 7296
refl 7175
law 7298
subst 7177 7169 7008 7297 7299
+ 1 7172
= 7173 7301
= 7171 1
* 64 51
* 64 112
+ 7304 7305
* 1307 51
* 1307 127
+ 7307 7308
= 7309 1
+ 64 7305
+ 1307 7308
= 7312 7029
* 1307 1
* 5 70
= 7314 7315
spec 85 5 6857
spec 7316 112 7317
refl 7311
law 7319
subst 7313 7305 6989 7318 7320
+ 1 7308
= 7309 7322
spec 53 64 1497
refl 7306
law 7325
subst 7323 7304 64 7324 7326
subst 7310 7311 7160 7321 7327
* 1307 223
+ 7307 7314
= 7329 7330
* 6990 8
* 6990 5
* 6990 1
+ 7333 7334
= 7332 7335
all 7336
spec 74 64 1497
spec 7337 51 7338
spec 7331 112 7339
subst 7303 7306 7160 7328 7340
refl 7170
law 7342
subst 7302 7168 7160 7341 7343
subst 7174 7175 7161 7300 7344
* 7157 1
+ 7314 7286
= 7346 7347
* 7062 1
+ 7334 59
= 7349 7350
all 7351
spec 80 64 1497
spec 7352 7152 7353
spec 7348 7154 7354
subst 7159 7170 7161 7345 7355
subst 7159 7161 7010 7167 7356
* 7153 334
* 7157 425
= 7359 7346
= 425 1
+ 112 51
spec 6753 51 6754
= 1 6528
= 6528 1
+ 112 0
s 7366
= 6536 193
add0 112
law 7369
refl 7367
law 7371
subst 7368 7366 112 7370 7372
addS 112 0
law 7374
subst 7365 7367 334 7373 7375
refl 7362
law 7377
subst 7364 7362 334 7376 7378
subst 7361 7362 7154 7363 7379
refl 7358
law 7381
subst 7360 334 7154 7380 7382
* 1 425
= 7003 7384
= 7002 1
+ 64 6991
+ 7387 17
+ 1307 7014
+ 7389 1
+ 1307 7043
= 7390 7391
spec 7145 6991 7146
spec 7392 17 7393
= 7002 4746
= 7001 1
* 1 7053
* 5 25
+ 1307 59
= 7398 7399
spec 73 5 6401
spec 7400 6990 7401
= 7001 59
= 6985 1
= 6985 42
= 6860 6852
spec 66 112 1497
spec 7406 17 7407
refl 1020
law 7409
subst 7405 934 6990 7408 7410
subst 7404 7062 7053 7071 7411
refl 1023
law 7413
subst 7403 1020 7053 7412 7414
subst 7396 7397 7387 7402 7415
refl 1024
law 7417
subst 7395 1023 7387 7416 7418
subst 7386 7388 7153 7394 7419
refl 1025
law 7421
subst 7385 1024 7153 7420 7422
subst 7151 7358 7155 7383 7423
subst 7151 7155 7010 7357 7424
refl 1026
law 7426
subst 7150 1025 7010 7425 7427
subst 7006 7011 7000 7149 7428
subst 7005 1026 7000 7429 7427
+ 6994 7053
+ 6991 7431
+ 6989 7432
+ 64 7433
+ 17 7434
+ 17 7013
+ 7017 7436
+ 7014 7437
+ 7012 7438
+ 1307 7439
+ 112 7440
= 7441 1
+ 17 7433
+ 64 7443
+ 112 7439
+ 1307 7445
= 7446 7029
= 7445 1
+ 17 7432
+ 6989 7449
+ 112 7438
+ 7012 7451
= 7452 7036
= 7451 1
+ 17 7431
+ 6991 7455
+ 112 7437
+ 7014 7457
= 7458 7043
= 7457 1
+ 6994 7054
+ 112 7436
+ 7017 7462
= 7463 7050
refl 7461
law 7465
subst 7464 7054 6996 7061 7466
+ 112 7050
+ 7017 113
= 7468 7469
spec 7058 6994 7059
spec 7470 7053 7471
subst 7460 7461 6997 7467 7472
refl 7456
law 7474
subst 7459 7455 6997 7473 7475
+ 112 7043
+ 7014 113
= 7477 7478
spec 7058 6991 7059
spec 7479 7431 7480
subst 7454 7456 6998 7476 7481
refl 7450
law 7483
subst 7453 7449 6998 7482 7484
+ 112 7036
+ 7012 113
= 7486 7487
spec 7058 6989 7059
spec 7488 7432 7489
subst 7448 7450 6999 7485 7490
refl 7444
law 7492
subst 7447 7443 6999 7491 7493
+ 112 7029
+ 1307 113
= 7495 7496
spec 7058 64 7059
spec 7497 7433 7498
subst 7442 7444 7000 7494 7499
= 6987 113
= 6986 1
+ 1 800
+ 51 7503
* 7504 7053
+ 5 457
+ 51 7506
* 7507 7436
= 7508 1
+ 6989 7179
+ 64 7510
+ 7053 7511
+ 7012 7181
+ 1307 7513
+ 7436 7514
= 7515 1
+ 6994 6990
+ 6991 7517
+ 6989 7518
+ 64 7519
+ 5 7520
+ 7017 7013
+ 7014 7522
+ 7012 7523
+ 1307 7524
+ 17 7525
= 7526 1
+ 5 7519
+ 64 7528
+ 17 7524
+ 1307 7530
= 7531 7029
= 7530 1
+ 5 7518
+ 6989 7534
+ 17 7523
+ 7012 7536
= 7537 7036
= 7536 1
+ 5 7517
+ 6991 7540
+ 17 7522
+ 7014 7542
= 7543 7043
+ 17 7050
+ 7017 25
= 7545 7546
spec 6607 6994 6608
spec 7547 6990 7548
refl 7541
law 7550
subst 7544 7540 7431 7549 7551
+ 17 7043
+ 7014 25
= 7553 7554
spec 6607 6991 6608
spec 7555 7517 7556
subst 7539 7541 7432 7552 7557
refl 7535
law 7559
subst 7538 7534 7432 7558 7560
+ 17 7036
+ 7012 25
= 7562 7563
spec 6607 6989 6608
spec 7564 7518 7565
subst 7533 7535 7433 7561 7566
refl 7529
law 7568
subst 7532 7528 7433 7567 7569
+ 17 7029
+ 1307 25
= 7571 7572
spec 6607 64 6608
spec 7573 7519 7574
subst 7527 7529 7434 7570 7575
+ 6990 7511
+ 5 7577
+ 7013 7514
+ 17 7579
= 7580 25
= 7579 1
+ 6990 7510
+ 64 7583
+ 7013 7513
+ 1307 7585
= 7586 7029
= 7585 1
+ 6990 7179
+ 6989 7589
+ 7013 7181
+ 7012 7591
= 7592 7036
= 7591 1
+ 6990 6994
+ 6991 7595
+ 7013 7017
+ 7014 7597
= 7598 7043
spec 7069 6994 7070
refl 7596
law 7601
subst 7599 7595 7517 7600 7602
+ 7013 7043
+ 7014 7067
= 7604 7605
+ 6177 8
+ 6177 1
+ 5 7608
= 7607 7609
all 7610
spec 34 6990 1497
spec 7611 6991 7612
spec 7606 6994 7613
subst 7594 7596 7518 7603 7614
refl 7590
law 7616
subst 7593 7589 7518 7615 7617
+ 7013 7036
+ 7012 7067
= 7619 7620
spec 7611 6989 7612
spec 7621 7179 7622
subst 7588 7590 7519 7618 7623
refl 7584
law 7625
subst 7587 7583 7519 7624 7626
+ 7013 7029
+ 1307 7067
= 7628 7629
spec 7611 64 7612
spec 7630 7510 7631
subst 7582 7584 7520 7627 7632
refl 7578
law 7634
subst 7581 7577 7520 7633 7635
+ 7436 1
+ 17 7067
= 7637 7638
spec 6252 6990 6253
spec 7639 7511 7640
subst 7516 7578 7521 7636 7641
subst 7516 7521 7434 7576 7642
* 51 7053
* 7503 7053
+ 7644 7645
* 51 7436
* 7506 7436
+ 7647 7648
= 7649 1
+ 7053 7645
+ 7436 7648
= 7652 7637
= 7648 1
+ 6989 6994
+ 7387 7655
+ 7012 7017
+ 7389 7657
= 7658 1
+ 6991 7655
+ 64 7660
+ 7014 7657
+ 1307 7662
= 7663 7029
+ 7014 7036
+ 7012 7043
= 7665 7666
+ 7110 1
+ 5 7668
= 7113 7669
all 7670
spec 34 6991 1497
spec 7671 6989 7672
spec 7667 6994 7673
refl 7661
law 7675
subst 7664 7660 7510 7674 7676
spec 7392 7655 7393
subst 7659 7661 7511 7677 7678
* 800 7053
+ 7397 7680
* 5 7436
* 457 7436
+ 7682 7683
= 7684 1
+ 7387 7680
+ 7389 7683
= 7687 7390
= 7683 1
* 800 5
* 800 6990
+ 7690 7691
* 457 17
* 457 7013
+ 7693 7694
= 7695 1
+ 6989 7691
+ 7012 7694
= 7698 7036
= 7694 1
* 112 6990
* 1 7701
* 127 7013
* 5 7703
= 7704 59
= 7703 1
* 934 112
* 6984 127
= 7708 6852
refl 7707
law 7710
subst 7709 934 6990 7408 7711
= 1 7708
* 6984 1
* 127 884
= 7714 7715
all 6874
spec 86 112 1497
spec 7717 17 7718
spec 7716 112 7719
subst 7713 7707 7701 7720 7711
subst 7706 7707 7235 7712 7721
subst 7706 7235 6993 7249 7722
refl 7702
law 7724
subst 7705 7701 6993 7723 7725
* 457 1
* 5 6860
= 7727 7728
spec 85 112 6857
spec 7729 6990 7730
subst 7700 7702 6994 7726 7731
refl 7697
law 7733
subst 7699 7691 6994 7732 7734
+ 1 7694
= 7695 7736
= 7693 1
* 1 148
* 5 146
= 7740 59
spec 7406 5 7407
refl 7739
law 7743
subst 7741 148 360 7742 7744
spec 7729 5 7730
subst 7738 7739 6989 7745 7746
refl 7692
law 7748
subst 7737 7690 6989 7747 7749
subst 7696 7697 7655 7735 7750
* 457 25
+ 7693 7727
= 7752 7753
* 2775 8
* 2775 5
* 2775 1
+ 7756 7757
= 7755 7758
all 7759
spec 74 800 1497
spec 7760 5 7761
spec 7754 6990 7762
subst 7689 7692 7655 7751 7763
refl 7686
law 7765
subst 7688 7680 7655 7764 7766
+ 1 7683
= 7684 7768
refl 7681
law 7770
subst 7769 7397 7387 7402 7771
subst 7685 7686 7656 7767 7772
* 7506 1
+ 59 7727
= 7774 7775
spec 79 800 6427
spec 7776 7053 7777
subst 7654 7681 7656 7773 7778
subst 7654 7656 7511 7679 7779
refl 7651
law 7781
subst 7653 7645 7511 7780 7782
+ 1 7648
= 7649 7784
= 7647 1
* 51 6990
+ 232 7787
* 51 7013
+ 3482 7789
= 7790 1
+ 5 7787
+ 17 7789
= 7793 25
spec 56 6990 1497
refl 7792
law 7796
subst 7794 7787 6990 7795 7797
+ 1 7789
= 7790 7799
spec 56 5 1497
refl 7788
law 7802
subst 7800 232 5 7801 7803
subst 7791 7792 7053 7798 7804
* 51 25
+ 3482 55
= 7806 7807
* 51 8
+ 232 55
= 7809 7810
all 7811
spec 74 51 1497
spec 7812 5 7813
spec 7808 6990 7814
subst 7786 7788 7053 7805 7815
refl 7646
law 7817
subst 7785 7644 7053 7816 7818
subst 7650 7651 7512 7783 7819
* 7507 1
+ 55 7774
= 7821 7822
spec 6519 7503 6520
spec 7823 7053 7824
subst 7509 7646 7512 7820 7825
subst 7509 7512 7434 7643 7826
* 7504 1020
* 7507 6985
= 7829 7821
refl 7828
law 7831
subst 7830 1020 7053 7412 7832
* 1 6985
= 6986 7834
= 427 1
+ 7503 51
+ 7506 51
= 7838 1
+ 51 800
+ 1 7840
+ 5 223
+ 51 8
= 7842 7843
spec 34 1 1497
spec 33 51 7845
spec 7844 800 7846
+ 800 51
+ 1 7848
+ 457 51
+ 5 7850
= 7851 8
+ 1 457
= 2770 7853
spec 15 800 1497
spec 7854 51 7855
refl 7849
law 7857
subst 7852 7848 7840 7856 7858
+ 7506 1
+ 5 2770
= 7860 7861
spec 22 800 6295
spec 7862 51 7863
subst 7839 7849 7841 7859 7864
subst 7839 7841 7504 7847 7865
s 7503
= 1 7838
+ 7503 0
s 7869
+ 7506 0
s 7871
= 7872 193
add0 7503
law 7874
refl 7870
law 7876
subst 7873 7869 7503 7875 7877
addS 7503 0
law 7879
subst 7839 7870 7867 7878 7880
refl 7837
law 7882
subst 7868 7837 7867 7881 7883
= 427 193
= 426 1
* 7154 1
* 6496 5
= 7888 1
+ 55 884
+ 232 7210
= 7891 1
+ 1 884
+ 5 7210
= 7894 8
spec 7406 1 7407
refl 7893
law 7897
subst 7895 884 800 7896 7898
+ 1 7210
= 7891 7900
refl 7890
law 7902
subst 7901 55 1 6919 7903
subst 7892 7893 7503 7899 7904
* 6496 1
+ 55 6860
= 7906 7907
spec 6519 112 6520
spec 7908 1 7909
subst 7889 7890 7503 7905 7910
= 426 64
refl 618
law 7913
subst 7912 334 7154 7380 7914
subst 7886 7887 7503 7911 7915
refl 1019
law 7917
subst 7885 618 7503 7916 7918
subst 7836 7867 7837 7884 7919
subst 7836 7837 7504 7866 7920
refl 1021
law 7922
subst 7835 1019 7504 7921 7923
subst 7502 7828 7505 7833 7924
subst 7502 7505 7434 7827 7925
refl 1022
law 7927
subst 7501 1021 7434 7926 7928
subst 6988 7435 7000 7500 7929
subst 6988 7000 1026 7430 7930
gen 7931
gen 7932
gen 7933
gen 7934
mp 1031 6983 7935
intro 7936
imp 1000 5694
all 7938
imp 7939 89
all 7940
imp 7941 89
imp 204 7942
all 7943
spec 7943 1 1497
spec 92 1 1497
mp 92 7945 7946
intro 7947
imp 630 5694
all 7949
imp 7950 89
all 7951
imp 7952 89
imp 219 7953
imp 7943 7954
all 7955
= 7 0
imp 7957 89
all 7958
imp 7959 89
imp 7960 1009
all 7961
imp 7962 89
all 7963
imp 7964 89
imp 97 7965
ind 7943
* 6 112
s 7968
* 7969 1
* 252 0
s 7971
= 7970 7972
imp 7973 89
all 7974
imp 7975 89
imp 7960 7976
all 7977
spec 7963 0 1497
spec 181 1 1497
imp 97 186
imp 250 7981
= 335 17
imp 7983 89
all 7984
imp 7985 89
imp 108 3572
imp 7986 7987
all 7988
spec 125 193 1497
spec 7989 0 7990
spec 7982 1 7991
mp 7960 7992 1497
spec 97 1 1497
mp 97 7993 7994
mp 180 7980 7995
intro 7996
dne 7997
intro 7998
gen 7999
mp 7978 7979 8000
intro 8001
intro 8002
mp 7966 7967 8003
spec 5630 5 5631
mp 102 8005 5633
mp 219 8006 1497
mp 204 1497 8007
= 7 425
imp 8009 89
all 8010
imp 8011 89
* 5107 17
s 8013
= 5704 8014
imp 8015 89
all 8016
imp 8017 89
imp 8012 8018
all 8019
imp 8020 89
all 8021
imp 8022 89
* 961 5
= 8024 5918
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
all 8029
= 113 112
imp 8031 89
all 8032
imp 8033 89
* 1071 5
= 8035 5930
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
imp 1466 8042
imp 5860 8043
imp 5105 8044
imp 5098 8045
imp 4630 5155
imp 227 8047
all 8048
* 1148 5
s 5956
= 8050 8051
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 219 8058
imp 5236 8059
imp 8049 8060
imp 5151 8061
all 8062
= 223 314
imp 8064 89
all 8065
imp 8066 89
= 59 405
imp 8068 89
all 8069
imp 8070 89
imp 564 8071
imp 227 8072
all 8073
* 1180 5
* 4309 1
s 8076
= 8075 8077
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 219 8084
imp 956 8085
imp 8074 8086
imp 8067 8087
all 8088
all 8089
spec 977 112 1497
spec 8090 17 8091
spec 8063 17 8092
spec 8046 5 8093
mp 945 8094 1497
mp 952 8095 1497
spec 92 17 1497
mp 8034 8096 8097
mp 1201 8098 1497
= 7 533
imp 8100 89
all 8101
imp 8102 89
* 6061 17
s 8104
= 6089 8105
imp 8106 89
all 8107
imp 8108 89
imp 8103 8109
all 8110
imp 8111 89
all 8112
imp 8113 89
= 7 750
imp 8115 89
all 8116
imp 8117 89
* 5379 1
* 5410 17
s 8120
= 8119 8121
imp 8122 89
all 8123
imp 8124 89
imp 8118 8125
all 8126
imp 8127 89
all 8128
imp 8129 89
* 127 8105
+ 8131 17
* 6061 8132
s 8133
= 6089 8134
imp 8135 89
all 8136
imp 8137 89
imp 8103 8138
all 8139
* 17 5918
+ 8141 1
spec 8128 8142 1497
* 1180 1
= 8144 5
imp 8145 89
all 8146
imp 8147 89
s 6167
* 5758 8149
* 112 8149
+ 8151 5
* 5107 8152
s 8153
= 1 8134
* 6061 1
s 8156
* 127 8157
+ 8158 1
* 6061 8159
s 8160
* 6063 8157
= 8161 8162
* 5410 1
s 8164
* 5 8165
+ 8166 1
* 5410 8167
s 8168
* 5410 5
s 8170
* 8171 8165
= 8169 8172
all 8173
spec 988 5107 1497
spec 8174 112 8175
spec 8163 5 8176
refl 8154
law 8178
subst 8155 8154 8150 8177 8179
imp 2025 89
* 6063 8105
= 6089 8182
imp 8183 89
all 8184
imp 8185 89
* 5410 266
s 8187
= 8144 8188
imp 8189 89
all 8190
imp 8191 89
* 8188 5
= 8144 8193
imp 8194 89
all 8195
imp 8196 89
imp 8192 8197
= 6013 17
imp 8199 89
all 8200
imp 8201 89
= 6013 69
imp 8203 89
all 8204
imp 8205 89
imp 8202 8206
all 8207
* 193 400
s 8209
spec 895 8210 1497
spec 8208 5758 8211
spec 8198 8149 8212
= 8119 8188
imp 8214 89
all 8215
imp 8216 89
imp 1628 8217
spec 8218 1 1497
spec 210 1 1497
spec 209 127 8220
spec 898 1 1497
spec 897 127 8222
mp 8103 8223 1497
mp 4468 8221 8224
mp 8181 8225 1497
mp 1379 8219 8226
mp 6093 8213 8227
mp 8186 1497 8228
intro 8229
* 5410 112
s 8231
* 8188 8232
= 8119 8233
imp 8234 89
all 8235
imp 8236 89
subst 2380 1 127 1497 2382
* 750 405
s 8239
* 8240 1
= 8241 5
imp 8242 89
all 8243
imp 8244 89
* 8149 5758
= 1 8182
* 6063 1
* 1 6063
= 8248 8249
spec 66 5758 1497
spec 8250 8149 8251
refl 8150
law 8253
subst 8247 8150 8246 8252 8254
* 4279 1
= 8256 8105
imp 8257 89
all 8258
imp 8259 89
= 8241 8232
imp 8261 89
all 8262
imp 8263 89
* 8232 5
= 8241 8265
imp 8266 89
all 8267
imp 8268 89
imp 8264 8269
* 2663 513
s 8271
* 8272 1
= 8273 17
imp 8274 89
all 8275
imp 8276 89
= 8273 69
imp 8278 89
all 8279
imp 8280 89
imp 8277 8281
all 8282
spec 895 4250 1497
spec 8283 8149 8284
spec 8270 5758 8285
* 4250 17
= 8287 8149
spec 8258 17 1497
mp 8288 8289 1497
intro 8290
mp 8260 8286 8291
subst 8245 8246 8150 8255 8292
subst 8237 127 1 8238 8293
mp 8186 1497 8294
intro 8295
mp 8181 8230 8296
intro 8297
dne 8298
subst 8148 8150 8154 8180 8299
intro 8300
gen 8301
mp 8140 8143 8302
intro 8303
mp 8130 1497 8304
intro 8305
gen 8306
mp 8027 1497 8307
intro 8308
dne 8309
mp 8114 1497 8310
intro 8311
gen 8312
mp 8030 8099 8313
intro 8314
dne 8315
mp 8023 1497 8316
intro 8317
gen 8318
mp 7941 8008 8319
intro 8320
dne 8321
intro 8322
intro 8323
gen 8324
mp 7956 8004 8325
mp 7944 7948 8326
intro 8327
intro 8328
gen 8329
gen 8330
mp 1018 7937 8331
intro 8332
s 148
* 17 8334
+ 8335 5
* 112 8336
s 8337
= 8338 1
* 17 17
* 5 8340
* 1 8341
* 1 17
+ 8343 1307
+ 8342 8344
+ 51 8345
s 934
* 8347 8334
= 1 8348
= 8348 1
+ 51 1307
+ 51 8343
* 8351 8352
+ 51 6990
+ 51 360
* 8354 8355
= 8356 1
+ 8342 1307
+ 8352 8358
* 5 6993
+ 8360 6990
+ 8355 8361
= 8362 1
+ 8343 8358
+ 51 8364
+ 360 8361
+ 51 8366
= 8367 223
+ 8360 1
+ 360 8369
+ 360 1
+ 8360 8371
= 8370 8372
+ 3305 8
+ 3305 1
+ 5 8375
= 8374 8376
all 8377
spec 34 8343 1497
spec 8378 8342 8379
spec 8373 1307 8380
refl 8365
law 8382
subst 8368 8364 8345 8381 8383
+ 8355 1
+ 51 8371
= 8385 8386
+ 6515 1
= 8388 7843
all 8389
spec 23 51 1497
spec 8390 8343 8391
spec 8387 8358 8392
subst 8363 8365 8346 8384 8393
* 51 8352
* 1307 8352
+ 8395 8396
* 51 8355
* 6990 8355
+ 8398 8399
= 8400 1
+ 8352 8396
+ 8355 8399
= 8403 8385
= 8399 1
+ 1307 8342
+ 6990 1
+ 1 6990
= 8407 8408
spec 15 1307 1497
spec 8409 8342 8410
* 1307 8343
+ 7307 8412
* 6990 51
* 6990 360
+ 8414 8415
= 8416 1
+ 1307 8412
+ 6990 8415
= 8419 8407
= 8415 1
* 1 8340
* 5 8422
* 5 6992
* 17 8424
= 8425 1
* 64 8340
spec 7316 8340 7317
* 59 8340
* 69 6992
* 1 6992
= 8430 8431
= 70 8343
spec 66 5 1497
spec 8433 1 8434
refl 8429
law 8436
subst 8432 59 64 8435 8437
= 1 8430
* 148 1
* 112 59
= 8440 8441
all 8442
spec 86 5 1497
spec 8443 1 8444
spec 84 8340 8445
subst 8439 8429 8423 8446 8437
subst 8426 8429 8427 8438 8447
subst 8426 8427 8342 8428 8448
* 17 8343
* 5 8450
* 112 360
* 17 8452
= 8453 70
= 8452 1
* 8343 17
* 360 1
* 5 884
= 8457 8458
spec 85 17 6857
spec 8459 17 8460
* 70 17
* 148 112
= 8463 800
= 884 800
spec 66 17 1497
spec 8465 1 8466
refl 8462
law 8468
subst 8464 70 8343 8467 8469
= 1 8463
spec 7246 1 7247
spec 8442 17 8472
subst 8471 8462 8450 8473 8469
subst 8455 8462 8456 8470 8474
subst 8455 8456 8422 8461 8475
refl 8451
law 8477
subst 8454 8450 8422 8476 8478
* 17 884
= 7334 8480
spec 8443 17 8444
spec 8481 8343 8482
subst 8421 8451 8423 8479 8483
subst 8421 8423 8342 8449 8484
refl 8418
law 8486
subst 8420 8412 8342 8485 8487
+ 1 8415
= 8416 8489
spec 53 1307 1497
refl 8413
law 8492
subst 8490 7307 1307 8491 8493
subst 8417 8418 8406 8488 8494
* 6990 223
+ 8414 7334
= 8496 8497
* 7013 8
* 7013 5
+ 8500 7240
= 8499 8501
all 8502
spec 74 1307 1497
spec 8503 51 8504
spec 8498 8343 8505
subst 8405 8413 8406 8495 8506
subst 8405 8406 8358 8411 8507
refl 8402
law 8509
subst 8404 8396 8358 8508 8510
+ 1 8399
= 8400 8512
= 8398 1
* 51 51
* 51 8343
+ 8515 8516
* 51 360
+ 8515 8518
= 8519 1
+ 51 8516
+ 51 8518
= 8522 223
spec 56 8343 1497
refl 8521
law 8525
subst 8523 8516 8343 8524 8526
+ 1 8518
= 8519 8528
spec 56 51 1497
refl 8517
law 8531
subst 8529 8515 51 8530 8532
subst 8520 8521 8352 8527 8533
* 51 223
+ 8515 55
= 8535 8536
spec 7812 51 7813
spec 8537 8343 8538
subst 8514 8517 8352 8534 8539
refl 8397
law 8541
subst 8513 8395 8352 8540 8542
subst 8401 8402 8359 8511 8543
* 8354 1
+ 55 7334
= 8545 8546
spec 6519 1307 6520
spec 8547 8352 8548
subst 8357 8397 8359 8544 8549
subst 8357 8359 8346 8394 8550
* 8351 979
* 8354 8334
= 8553 8545
= 8334 1
+ 8343 51
+ 1 360
= 8371 8557
spec 15 8343 1497
spec 8558 51 8559
s 8343
+ 360 51
= 1 8562
= 8562 1
+ 8343 0
s 8565
+ 360 0
s 8567
= 8568 193
add0 8343
law 8570
refl 8566
law 8572
subst 8569 8565 8343 8571 8573
addS 8343 0
law 8575
subst 8564 8566 8561 8574 8576
refl 8556
law 8578
subst 8563 8556 8561 8577 8579
= 8334 193
refl 979
law 8582
subst 8581 70 8343 8467 8583
subst 8555 8561 8556 8580 8584
subst 8555 8556 8352 8560 8585
refl 8552
law 8587
subst 8554 979 8352 8586 8588
* 1 8334
= 8348 8590
= 8347 1
+ 1307 51
spec 8409 51 8410
s 1307
+ 6990 51
= 1 8596
= 8596 1
+ 1307 0
s 8599
+ 6990 0
s 8601
= 8602 193
add0 1307
law 8604
refl 8600
law 8606
subst 8603 8599 1307 8605 8607
addS 1307 0
law 8609
subst 8598 8600 8595 8608 8610
refl 8593
law 8612
subst 8597 8593 8595 8611 8613
= 8347 193
spec 8465 5 8466
refl 984
law 8617
subst 8615 69 1307 8616 8618
subst 8592 8595 8593 8614 8619
subst 8592 8593 8351 8594 8620
refl 985
law 8622
subst 8591 984 8351 8621 8623
subst 8350 8552 8353 8589 8624
subst 8350 8353 8346 8551 8625
subst 8349 985 8346 8626 8623
+ 8345 51
+ 360 6990
+ 8360 8629
+ 8630 51
= 8631 1
+ 51 8344
+ 8342 8633
+ 8360 223
+ 51 8369
= 8635 8636
* 17 7016
+ 8638 8
+ 8638 1
+ 5 8640
= 8639 8641
all 8642
spec 34 8342 1497
spec 8643 51 8644
spec 8637 8344 8645
+ 8344 51
+ 8342 8647
+ 8629 51
+ 8360 8649
= 8650 8369
= 8649 1
+ 8343 8351
+ 360 223
= 8654 8386
spec 8378 51 8379
spec 8655 1307 8656
+ 8343 8593
+ 360 8596
= 8659 8371
refl 8658
law 8661
subst 8660 8593 8351 8594 8662
+ 8629 1
+ 360 8407
= 8664 8665
+ 3305 5
+ 8667 1
= 8668 8374
all 8669
spec 23 8343 1497
spec 8670 1307 8671
spec 8666 51 8672
subst 8652 8658 8653 8663 8673
subst 8652 8653 8633 8657 8674
refl 8648
law 8676
subst 8651 8647 8633 8675 8677
+ 8630 1
+ 8360 8664
= 8679 8680
+ 8638 5
+ 8682 1
= 8683 8639
all 8684
spec 23 8342 1497
spec 8685 8344 8686
spec 8681 51 8687
subst 8632 8648 8634 8678 8688
subst 8632 8634 8346 8646 8689
s 8345
= 1 8631
+ 8345 0
s 8693
+ 8630 0
s 8695
= 8696 193
add0 8345
law 8698
refl 8694
law 8700
subst 8697 8693 8345 8699 8701
addS 8345 0
law 8703
subst 8632 8694 8691 8702 8704
refl 8628
law 8706
subst 8692 8628 8691 8705 8707
= 8338 193
= 8337 1
* 1 1307
+ 8711 5
+ 1 8712
* 17 8713
* 5 6990
+ 8715 17
+ 5 8716
* 112 8717
= 8718 1
* 17 8712
+ 70 8720
* 112 8716
+ 148 8722
= 8723 1
+ 8343 8720
+ 360 8722
= 8726 8371
= 8722 1
* 17 8711
+ 8729 69
* 112 8715
+ 8731 934
= 8732 1
+ 8342 69
+ 8360 934
= 8735 8369
refl 8734
law 8737
subst 8736 69 1307 8616 8738
+ 1 934
= 8732 8740
= 8731 1
* 17 1307
* 1 8743
* 5 7701
= 8745 59
= 7701 1
* 1307 17
spec 8481 17 8482
* 69 17
= 7707 800
refl 8750
law 8752
subst 8751 69 1307 8616 8753
= 1 7707
* 934 1
* 112 70
= 8756 8757
spec 7246 5 7247
spec 8758 17 8759
subst 8755 8750 8743 8760 8753
subst 8747 8750 8748 8754 8761
subst 8747 8748 8341 8749 8762
refl 8744
law 8764
subst 8746 8743 8341 8763 8765
* 8343 1307
spec 8459 1307 8460
* 70 1307
* 148 6990
= 8770 6991
refl 8769
law 8772
subst 8771 70 8343 8467 8773
= 1 8770
spec 8442 1307 8472
subst 8775 8769 8729 8776 8773
subst 8742 8769 8767 8774 8777
subst 8742 8767 8744 8768 8778
subst 8742 8744 8342 8766 8779
refl 8730
law 8781
subst 8741 8729 8342 8780 8782
subst 8733 8734 8358 8739 8783
+ 8715 1
* 112 8785
+ 8731 884
= 8786 8787
spec 7213 8711 7214
spec 8788 5 8789
subst 8728 8730 8358 8784 8790
refl 8725
law 8792
subst 8727 8720 8358 8791 8793
+ 1 8722
= 8723 8795
refl 8721
law 8797
subst 8796 70 8343 8467 8798
subst 8724 8725 8364 8794 8799
spec 7213 1 7214
spec 6363 8712 8801
subst 8719 8721 8364 8800 8802
subst 8719 8364 8345 8381 8803
= 8337 884
= 8336 1
+ 8712 1
+ 8716 5
= 8808 1
+ 8711 13
+ 8715 8
+ 5 8785
= 8811 8812
* 17 7013
+ 8814 8
+ 8814 1
+ 5 8816
= 8815 8817
all 8818
spec 34 8711 1497
spec 8819 1 8820
spec 8813 5 8821
+ 8711 8
+ 8715 18
= 8824 8785
refl 8823
law 8826
subst 8825 8 13 6565 8827
+ 8716 1
+ 8715 25
= 8829 8830
+ 8814 5
+ 8832 1
= 8833 8815
all 8834
spec 23 8711 1497
spec 8835 5 8836
spec 8831 1 8837
subst 8809 8823 8810 8828 8838
subst 8809 8810 8713 8822 8839
= 8336 13
= 8335 1
* 5 8352
* 17 8355
= 8844 1
+ 5 8711
spec 5667 8711 5668
* 5 8343
+ 6347 8848
* 17 360
+ 6350 8850
= 8851 1
+ 5 8848
+ 17 8850
= 8854 25
= 8850 1
* 64 17
spec 7316 17 7317
* 59 17
* 69 112
= 8860 800
refl 8859
law 8862
subst 8861 59 64 8435 8863
= 1 8860
spec 84 17 8445
subst 8865 8859 8848 8866 8863
subst 8856 8859 8857 8864 8867
subst 8856 8857 8711 8858 8868
refl 8853
law 8870
subst 8855 8848 8711 8869 8871
+ 1 8850
= 8851 8873
refl 8849
law 8875
subst 8874 6347 5 6373 8876
subst 8852 8853 8846 8872 8877
spec 6380 8343 6381
subst 8845 8849 8846 8878 8879
subst 8845 8846 8712 8847 8880
= 8335 70
refl 980
law 8883
subst 8882 979 8352 8586 8884
subst 8842 8843 8712 8881 8885
refl 981
law 8887
subst 8841 980 8712 8886 8888
subst 8806 8807 8713 8840 8889
refl 982
law 8891
subst 8805 981 8713 8890 8892
subst 8710 8714 8345 8804 8893
refl 983
law 8895
subst 8709 982 8345 8894 8896
subst 8339 8691 8628 8708 8897
subst 8339 8628 8346 8690 8898
subst 8339 8346 985 8627 8899
gen 8900
gen 8901
gen 8902
mp 989 8333 8903
intro 8904
* 3587 5
* 4250 1
s 8907
= 8906 8908
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
= 58 266
imp 8916 89
all 8917
spec 5104 193 1497
spec 488 1 1497
mp 488 8919 8920
= 113 127
imp 8922 89
all 8923
imp 8924 89
imp 1117 186
imp 4944 8926
spec 7989 17 7990
spec 8927 112 8928
+ 193 5
= 8930 17
spec 998 5 1497
+ 6 17
= 8933 1
+ 51 13
+ 168 5
= 1 8936
= 8936 1
+ 51 17
+ 8939 5
= 8940 1
+ 51 18
= 8942 223
refl 7843
law 8944
subst 8943 8 13 6565 8945
+ 8939 1
+ 51 25
= 8947 8948
spec 8390 5 8391
spec 8949 1 8950
subst 8941 7843 8935 8946 8951
= 8936 13
= 168 1
+ 5 51
spec 5667 51 5668
+ 17 51
= 1 8957
= 8957 1
+ 5 0
s 8960
+ 17 0
s 8962
= 8963 193
add0 5
law 8965
refl 8961
law 8967
subst 8964 8960 5 8966 8968
addS 5 0
law 8970
subst 8959 8961 6 8969 8971
refl 8955
law 8973
subst 8958 8955 6 8972 8974
subst 8954 8955 6515 8956 8975
refl 7
law 8977
subst 8953 6 6515 8976 8978
subst 8938 8388 8935 8952 8979
subst 8937 7 8935 8980 8978
+ 223 5
spec 8390 1 8391
spec 8389 5 8983
= 8933 42
= 6 1
+ 1 51
spec 15 1 1497
spec 14 51 8988
= 1 8955
= 8955 1
+ 1 0
s 8992
= 8961 193
add0 1
law 8995
refl 8993
law 8997
subst 8994 8992 1 8996 8998
addS 1 0
law 9000
subst 8991 8993 193 8999 9001
refl 8987
law 9003
subst 8990 8987 193 9002 9004
subst 8986 8987 223 8989 9005
refl 8930
law 9007
subst 8985 193 223 9006 9008
subst 8934 8982 8935 8984 9009
subst 8934 8935 7 8981 9010
subst 8934 7 17 1497 9011
mp 8931 8932 9012
intro 9013
mp 1000 8929 9014
mp 8925 9015 1497
mp 1466 8921 9016
* 5257 5
s 8256
= 9018 9019
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
* 3587 1
* 3586 3586
* 3586 9028
s 9029
= 9027 9030
imp 9031 89
all 9032
= 223 3586
imp 9034 89
all 9035
imp 9036 89
spec 932 957 1497
= 223 426
imp 9039 89
all 9040
imp 9041 89
imp 227 9042
imp 5864 9043
spec 818 168 1497
spec 9044 266 9045
mp 2583 9046 5895
mp 5151 9047 1497
mp 9037 9038 9048
* 533 405
s 9050
* 9051 5
s 8241
= 9052 9053
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
all 9058
imp 9059 89
* 425 17
* 425 5256
* 9061 9062
+ 9063 5
* 5257 9064
= 9065 9019
imp 9066 89
all 9067
imp 9068 89
* 334 5
* 334 3586
* 9070 9071
+ 9072 1
spec 9058 9073 1497
* 3587 9073
* 4250 9072
s 9076
= 9075 9077
spec 9067 9072 1497
= 9065 1
* 3587 9072
+ 9081 9027
* 5257 9063
+ 9083 9018
= 9084 1
+ 9081 9030
* 5256 5256
* 5256 9087
s 9088
+ 9083 9089
= 9090 1
* 1070 9072
s 9092
+ 9081 9093
* 4163 9063
s 9095
+ 9083 9096
= 9097 1
+ 3587 1070
* 9099 9072
s 9100
+ 5257 4163
* 9102 9063
s 9103
* 1 9063
s 9105
= 9104 9106
= 1 4279
= 4279 1
+ 334 168
* 9110 400
s 9111
+ 425 334
* 9113 314
s 9114
= 9115 1
+ 3586 1070
s 9117
= 1 9102
+ 5257 1
+ 5256 1
s 9121
= 9120 9122
spec 11 3586 1497
spec 9123 1070 9124
refl 9099
law 9126
subst 9119 9099 9118 9125 9127
= 9115 193
* 9113 1
+ 602 618
= 9130 9131
+ 533 5
* 9133 1
* 533 1
+ 9135 59
= 9134 9136
all 9137
spec 80 334 1497
spec 9138 168 9139
spec 9132 400 9140
refl 9112
law 9142
subst 9129 9111 9117 9141 9143
subst 9116 9118 9099 9128 9144
* 1 314
s 9146
= 4279 9147
+ 334 17
s 9149
= 1 9113
addS 334 17
law 9152
refl 9110
law 9154
subst 9151 9110 9150 9153 9155
= 533 193
+ 425 112
= 1 9158
refl 9149
law 9160
subst 9159 9149 127 1497 9161
refl 425
law 9163
subst 9157 127 9149 9162 9164
subst 6527 9150 9110 9156 9165
refl 4250
law 9167
subst 9148 425 9110 9166 9168
subst 9109 9112 9099 9145 9169
subst 9108 4250 9099 9170 9168
refl 9101
law 9172
subst 9107 9099 4250 9171 9173
+ 9081 9092
s 9175
+ 9083 9095
s 9177
= 9178 193
= 1 9103
* 9102 1
* 5257 1
* 4163 1
+ 9182 9183
= 9181 9184
+ 9051 5
* 9186 1
* 9051 1
+ 9188 59
= 9187 9189
all 9190
spec 80 3587 1497
spec 9191 1070 9192
spec 9185 9072 9193
refl 9100
law 9195
subst 9180 9100 9175 9194 9196
refl 9176
law 9198
subst 9179 9175 9100 9197 9199
addS 9081 9092
law 9201
subst 9098 9176 9101 9200 9202
subst 9098 9101 9077 9174 9203
+ 9083 193
= 9090 9205
= 1 9095
= 9095 1
* 168 9070
* 400 9071
* 9209 9210
* 314 9062
* 1 9212
= 9213 9088
* 334 9061
= 1 9215
= 9215 1
* 168 5
* 334 9218
* 334 17
* 425 9220
= 9221 602
refl 9219
law 9223
subst 9222 9218 400 1497 9224
+ 8715 360
+ 1307 9226
+ 5 9227
= 1 9221
= 9221 1
+ 5 1307
* 7154 9231
* 6496 6995
= 9233 1
+ 9231 9226
+ 6995 1
+ 17 8407
= 9236 9237
spec 6252 1307 6253
spec 9238 9226 9239
* 51 9231
* 112 9231
+ 9241 9242
* 51 6995
* 127 6995
+ 9244 9245
= 9246 1
+ 9231 9242
+ 6995 9245
= 9249 9236
= 9245 1
+ 360 8715
+ 1 3305
= 8375 9253
spec 15 360 1497
spec 9254 8715 9255
* 112 1307
+ 148 9257
* 127 6990
+ 146 9259
= 9260 1
+ 360 9257
+ 3305 9259
= 9263 8375
= 9259 1
* 5 934
* 17 6984
= 9267 70
refl 9266
law 9269
subst 9268 934 6990 7408 9270
* 360 17
* 3305 1
* 17 6860
= 9273 9274
spec 8443 112 8444
spec 9275 17 9276
* 148 17
* 146 112
= 9279 800
refl 9278
law 9281
subst 9280 148 360 7742 9282
= 1 9279
* 146 1
* 127 70
= 9285 9286
spec 7717 5 7718
spec 9287 17 9288
subst 9284 9278 9257 9289 9282
subst 9265 9278 9272 9283 9290
subst 9265 9272 9266 9277 9291
subst 9265 9266 8715 9271 9292
refl 9262
law 9294
subst 9264 9257 8715 9293 9295
+ 1 9259
= 9260 9297
refl 9258
law 9299
subst 9298 148 360 7742 9300
subst 9261 9262 9252 9296 9301
* 127 25
+ 146 6860
= 9303 9304
* 266 8
+ 6862 6512
= 9306 9307
all 9308
spec 74 112 1497
spec 9309 5 9310
spec 9305 1307 9311
subst 9251 9258 9252 9302 9312
subst 9251 9252 9226 9256 9313
refl 9248
law 9315
subst 9250 9242 9226 9314 9316
+ 1 9245
= 9246 9318
= 9244 1
* 51 1307
+ 232 9321
+ 3482 7787
= 9323 1
+ 5 9321
+ 17 7787
= 9326 25
spec 56 1307 1497
refl 9325
law 9329
subst 9327 9321 1307 9328 9330
+ 1 7787
= 9323 9332
refl 9322
law 9334
subst 9333 232 5 7801 9335
subst 9324 9325 9231 9331 9336
spec 7808 1307 7814
subst 9320 9322 9231 9337 9338
refl 9243
law 9340
subst 9319 9241 9231 9339 9341
subst 9247 9248 9235 9317 9342
spec 7908 9231 7909
subst 9234 9243 9235 9343 9344
subst 9234 9235 9228 9240 9345
* 7154 9218
* 6496 9220
= 9348 7906
= 9220 1
* 8939 5
* 7154 17
= 9352 1
+ 232 69
+ 3482 934
= 9355 1
+ 5 69
+ 17 934
= 9358 25
refl 9357
law 9360
subst 9359 69 1307 8616 9361
= 9355 8740
refl 9354
law 9364
subst 9363 232 5 7801 9365
subst 9356 9357 9231 9362 9366
= 7887 7890
spec 6519 17 6520
spec 9368 5 9369
subst 9353 9354 9231 9367 9370
= 9220 8343
= 334 1
spec 4747 51 4748
= 1 7362
= 7362 1
= 7367 193
add0 17
law 9378
refl 8963
law 9380
subst 9377 8962 17 9379 9381
addS 17 0
law 9383
subst 9376 8963 168 9382 9384
refl 8957
law 9386
subst 9375 8957 168 9385 9387
subst 9373 8957 8939 9374 9388
refl 9218
law 9390
subst 9372 168 8939 9389 9391
subst 9350 9351 9231 9371 9392
refl 9347
law 9394
subst 9349 9218 9231 9393 9395
* 1 9220
= 9221 9397
subst 9398 334 7154 7380 9224
subst 9230 9347 9232 9396 9399
subst 9230 9232 9228 9346 9400
subst 9229 9219 9228 9401 9224
+ 5 360
* 8939 9403
+ 17 3305
* 7154 9405
= 9406 1
+ 1307 8715
+ 9403 9408
+ 6990 8814
+ 9405 9410
= 9411 1
+ 360 9408
+ 5 9413
+ 3305 9410
+ 17 9415
= 9416 25
= 9415 1
+ 1307 9252
+ 3305 8814
+ 6990 9420
= 9421 8407
refl 9419
law 9423
subst 9422 9252 9226 9256 9424
+ 3305 8407
+ 6990 8375
= 9426 9427
+ 1219 8
+ 1219 1
+ 5 9430
= 9429 9431
all 9432
spec 34 360 1497
spec 9433 1307 9434
spec 9428 8715 9435
subst 9418 9419 9227 9425 9436
refl 9414
law 9438
subst 9417 9413 9227 9437 9439
+ 9405 1
+ 17 8375
= 9441 9442
spec 6252 360 6253
spec 9443 9408 9444
subst 9412 9414 9228 9440 9445
* 51 9403
* 17 9403
+ 9447 9448
* 51 9405
* 112 9405
+ 9450 9451
= 9452 1
+ 9403 9448
+ 9405 9451
= 9455 9441
= 9451 1
+ 69 8850
* 112 3305
+ 934 9459
= 9460 1
+ 1307 8850
+ 6990 9459
= 9463 8407
= 9459 1
* 1307 112
spec 8481 112 8482
* 934 127
= 9468 6852
refl 8860
law 9470
subst 9469 69 1307 8616 9471
= 1 9468
spec 8758 112 8759
subst 9473 8860 8850 9474 9471
subst 9465 8860 9466 9472 9475
subst 9465 9466 8715 9467 9476
refl 9462
law 9478
subst 9464 8850 8715 9477 9479
+ 1 9459
= 9460 9481
refl 9458
law 9483
subst 9482 69 1307 8616 9484
subst 9461 9462 9408 9480 9485
* 112 25
+ 934 884
= 9487 9488
spec 7213 5 7214
spec 9489 360 9490
subst 9457 9458 9408 9486 9491
refl 9454
law 9493
subst 9456 9448 9408 9492 9494
+ 1 9451
= 9452 9496
= 9450 1
+ 232 8518
* 51 3305
+ 3482 9500
= 9501 1
+ 5 8518
+ 17 9500
= 9504 25
spec 56 360 1497
refl 9503
law 9507
subst 9505 8518 360 9506 9508
+ 1 9500
= 9501 9510
refl 9499
law 9512
subst 9511 232 5 7801 9513
subst 9502 9503 9403 9509 9514
spec 7808 360 7814
subst 9498 9499 9403 9515 9516
refl 9449
law 9518
subst 9497 9447 9403 9517 9519
subst 9453 9454 9409 9495 9520
spec 9368 9403 9369
subst 9407 9449 9409 9521 9522
subst 9407 9409 9228 9446 9523
* 8939 9070
* 7154 9061
= 9526 7887
= 9061 1
* 7154 5
* 6496 17
= 9530 1
+ 232 148
+ 3482 146
= 9533 1
+ 5 148
+ 17 146
= 9536 25
refl 9535
law 9538
subst 9537 148 360 7742 9539
+ 1 146
= 9533 9541
refl 9532
law 9543
subst 9542 232 5 7801 9544
subst 9534 9535 9403 9540 9545
spec 7908 5 7909
subst 9531 9532 9403 9546 9547
= 9061 8343
refl 9070
law 9550
subst 9549 334 7154 7380 9551
subst 9528 9529 9403 9548 9552
refl 9525
law 9554
subst 9527 9070 9403 9553 9555
* 1 9061
= 9215 9557
refl 9209
law 9559
subst 9558 168 8939 9389 9560
subst 9217 9525 9404 9556 9561
subst 9217 9404 9228 9524 9562
subst 9217 9228 9219 9402 9563
subst 9217 9219 3586 9225 9564
subst 9216 9209 3586 9565 9560
* 5256 1
= 9567 9088
= 1 9212
= 9212 1
* 400 334
* 9571 3586
* 314 425
* 9573 5256
* 1 5256
= 9574 9575
* 314 1
= 9577 9146
spec 66 400 1497
spec 9578 334 9579
refl 9572
law 9581
subst 9576 9571 3586 9580 9582
= 1 9574
* 9573 1
* 314 602
= 9585 9586
* 405 5
* 9588 1
* 405 59
= 9589 9590
all 9591
spec 86 400 1497
spec 9592 334 9593
spec 9587 3586 9594
subst 9584 9572 9210 9595 9582
subst 9570 9572 9028 9583 9596
refl 9210
law 9598
subst 9569 9210 9028 9597 9599
refl 9029
law 9601
subst 9568 9028 9210 9600 9602
subst 9214 3586 9209 9566 9603
* 9061 1
* 4163 9605
* 9215 9577
= 9606 9607
* 4209 59
* 405 1
* 426 9610
= 9609 9611
all 9612
* 533 17
* 9614 59
* 534 70
= 9615 9616
all 9617
all 9618
spec 940 168 1497
spec 9619 400 9620
spec 9613 9070 9621
spec 9608 9071 9622
subst 9208 9211 9029 9604 9623
refl 9092
law 9625
subst 9207 9092 9029 9624 9626
refl 9086
law 9628
subst 9206 9029 9092 9627 9629
subst 9091 9094 9077 9204 9630
+ 9083 1
= 9084 9632
refl 9082
law 9634
subst 9633 9027 9030 1497 9635
subst 9085 9086 9077 9631 9636
+ 9063 1
* 5257 9638
+ 9083 9182
= 9639 9640
* 9051 8
+ 9052 9188
= 9642 9643
all 9644
spec 74 3587 1497
spec 9645 9072 9646
spec 9641 1 9647
subst 9080 9082 9077 9637 9648
mp 9078 9079 9649
intro 9650
mp 9069 9074 9651
intro 9652
mp 9060 1497 9653
intro 9654
gen 9655
mp 9033 9049 9656
intro 9657
dne 9658
mp 9026 1497 9659
intro 9660
gen 9661
mp 8918 9017 9662
intro 9663
dne 9664
mp 8915 1497 9665
intro 9666
gen 9667
mp 218 1497 9668
intro 9669
dne 9670
intro 9671
intro 9672
intro 9673
intro 9674
gen 9675
gen 9676
gen 9677
gen 9678
mp 978 8905 9679
intro 9680
* 6984 69
= 9682 1
* 112 83
* 112 69
* 127 9685
= 9686 1
* 112 7315
* 146 148
= 1 9689
spec 9287 70 9288
refl 936
law 9692
subst 9690 936 9688 9691 9693
= 9686 6860
= 9685 1
* 17 148
= 1 9697
= 9697 1
= 9697 70
refl 7315
law 9701
subst 9700 70 8343 8467 9702
subst 9699 8848 8711 8869 9703
subst 9698 7315 8711 9704 9702
* 17 64
= 9257 1
* 1 69
= 9266 59
refl 9708
law 9710
subst 9709 69 1307 8616 9711
* 8343 5
spec 8459 5 8460
* 70 5
= 9278 8343
refl 9715
law 9717
subst 9716 70 8343 8467 9718
= 1 9278
spec 8442 5 8472
subst 9720 9715 9706 9721 9718
subst 9707 9715 9713 9719 9722
subst 9707 9713 9708 9714 9723
subst 9707 9708 8711 9712 9724
= 9685 884
refl 83
law 9727
subst 9726 59 64 8435 9728
subst 9696 9706 8711 9725 9729
subst 9696 8711 7315 9705 9730
refl 9684
law 9732
subst 9695 83 7315 9731 9733
subst 9687 9688 936 9694 9734
spec 7716 59 7719
subst 9683 9684 936 9735 9736
gen 9737
gen 9738
gen 9739
gen 9740
mp 941 9681 9741
intro 9742
mp 227 1499 1497
* 168 1
* 17 8340
s 9746
= 9745 9747
imp 9748 89
all 9749
imp 9750 89
s 59
* 6 9752
= 9753 927
spec 9749 9752 1497
s 64
* 193 9756
* 1 1
* 1 9758
s 9759
= 9757 9760
* 6 5
s 9762
* 2445 9763
= 9764 1
+ 9758 9759
+ 9758 9766
+ 9758 9767
+ 1 9768
+ 1 9769
+ 1 9770
+ 51 9771
+ 51 9772
* 193 193
* 193 9774
s 9775
* 6 6
* 6 9777
s 9778
= 1 9779
= 9779 1
+ 9772 51
+ 925 926
+ 925 9783
+ 925 9784
+ 5 9785
+ 5 9786
+ 5 9787
+ 51 9788
+ 9789 51
= 9790 1
+ 9771 51
+ 51 9792
+ 9788 51
+ 51 9794
= 9795 223
= 9794 1
+ 51 9770
+ 1 9798
spec 7844 9770 7846
+ 9770 51
+ 1 9801
+ 9787 51
+ 5 9803
= 9804 8
= 9803 1
+ 51 9769
+ 1 9807
spec 7844 9769 7846
+ 9769 51
+ 1 9810
+ 9786 51
+ 5 9812
= 9813 8
= 9812 1
+ 51 9768
+ 1 9816
spec 7844 9768 7846
+ 9768 51
+ 1 9819
+ 9785 51
+ 5 9821
= 9822 8
= 9821 1
+ 51 9767
+ 9758 9825
+ 925 223
+ 925 1
+ 51 9828
= 9827 9829
+ 8340 8
+ 8340 1
+ 5 9832
= 9831 9833
all 9834
spec 34 9758 1497
spec 9835 51 9836
spec 9830 9767 9837
+ 9767 51
+ 9758 9839
+ 9784 51
+ 925 9841
= 9842 9828
= 9841 1
+ 51 9766
+ 9758 9845
spec 9830 9766 9837
+ 9766 51
+ 9758 9848
+ 9783 51
+ 925 9850
= 9851 9828
= 9850 1
+ 51 9759
+ 9758 9854
spec 9830 9759 9837
+ 9759 51
+ 9758 9857
+ 926 51
+ 925 9859
= 9860 9828
+ 926 1
+ 1 926
= 9862 9863
spec 15 9759 1497
spec 9864 51 9865
refl 9858
law 9867
subst 9861 9857 9854 9866 9868
+ 9783 1
+ 925 9862
= 9870 9871
+ 8340 5
+ 9873 1
= 9874 9831
all 9875
spec 23 9758 1497
spec 9876 9759 9877
spec 9872 51 9878
subst 9853 9858 9855 9869 9879
subst 9853 9855 9845 9856 9880
refl 9849
law 9882
subst 9852 9848 9845 9881 9883
+ 9784 1
+ 925 9870
= 9885 9886
spec 9876 9766 9877
spec 9887 51 9888
subst 9844 9849 9846 9884 9889
subst 9844 9846 9825 9847 9890
refl 9840
law 9892
subst 9843 9839 9825 9891 9893
+ 9785 1
+ 925 9885
= 9895 9896
spec 9876 9767 9877
spec 9897 51 9898
subst 9824 9840 9826 9894 9899
subst 9824 9826 9816 9838 9900
refl 9820
law 9902
subst 9823 9819 9816 9901 9903
+ 9786 1
+ 5 9895
= 9905 9906
spec 22 9768 6295
spec 9907 51 9908
subst 9815 9820 9817 9904 9909
subst 9815 9817 9807 9818 9910
refl 9811
law 9912
subst 9814 9810 9807 9911 9913
+ 9787 1
+ 5 9905
= 9915 9916
spec 22 9769 6295
spec 9917 51 9918
subst 9806 9811 9808 9914 9919
subst 9806 9808 9798 9809 9920
refl 9802
law 9922
subst 9805 9801 9798 9921 9923
+ 9788 1
+ 5 9915
= 9925 9926
spec 22 9770 6295
spec 9927 51 9928
subst 9797 9802 9799 9924 9929
subst 9797 9799 9772 9800 9930
refl 9793
law 9932
subst 9796 9792 9772 9931 9933
+ 9789 1
+ 51 9925
= 9935 9936
spec 8390 9771 8391
spec 9937 51 9938
subst 9791 9793 9773 9934 9939
s 9772
= 1 9790
+ 9772 0
s 9943
+ 9789 0
s 9945
= 9946 193
add0 9772
law 9948
refl 9944
law 9950
subst 9947 9943 9772 9949 9951
addS 9772 0
law 9953
subst 9791 9944 9941 9952 9954
refl 9782
law 9956
subst 9942 9782 9941 9955 9957
= 9779 193
= 9778 1
+ 1 9758
+ 1 9961
+ 51 9962
* 223 9963
+ 5 925
+ 5 9965
+ 51 9966
* 6515 9967
= 9968 1
+ 1 9767
+ 9963 9970
+ 5 9784
+ 9967 9972
= 9973 1
+ 9962 9970
+ 51 9975
+ 9966 9972
+ 51 9977
= 9978 223
= 9977 1
+ 9961 9970
+ 1 9981
+ 9965 9972
+ 5 9983
= 9984 8
= 9983 1
+ 9758 9970
+ 1 9987
+ 925 9972
+ 5 9989
= 9990 8
+ 925 8
+ 5 9828
= 9992 9993
spec 9835 1 9836
spec 9994 9767 9995
refl 9988
law 9997
subst 9991 9987 9769 9996 9998
+ 9965 1
= 10000 9993
spec 22 9758 6295
spec 10001 9970 10002
subst 9986 9988 9770 9999 10003
refl 9982
law 10005
subst 9985 9981 9770 10004 10006
+ 9966 1
+ 5 10000
= 10008 10009
spec 22 9961 6295
spec 10010 9970 10011
subst 9980 9982 9771 10007 10012
refl 9976
law 10014
subst 9979 9975 9771 10013 10015
+ 9967 1
+ 51 10008
= 10017 10018
spec 8390 9962 8391
spec 10019 9970 10020
subst 9974 9976 9772 10016 10021
* 51 9963
* 1 9963
+ 10023 10024
* 51 9967
* 5 9967
+ 10026 10027
= 10028 1
+ 9963 10024
+ 9967 10027
= 10031 10017
= 10027 1
* 1 9962
+ 52 10034
* 5 9966
+ 6347 10036
= 10037 1
+ 1 10034
+ 5 10036
= 10040 8
= 10036 1
* 1 9961
+ 9758 10043
* 5 9965
+ 925 10045
= 10046 9828
* 5 8
+ 925 59
= 10048 10049
spec 73 1 6401
spec 10050 9758 10051
refl 10044
law 10053
subst 10047 10043 9766 10052 10054
spec 10050 9961 10051
subst 10042 10044 9767 10055 10056
refl 10039
law 10058
subst 10041 10034 9767 10057 10059
+ 1 10036
= 10037 10061
refl 10035
law 10063
subst 10062 52 1 6409 10064
subst 10038 10039 9970 10060 10065
spec 6416 9962 6417
subst 10033 10035 9970 10066 10067
refl 10030
law 10069
subst 10032 10024 9970 10068 10070
+ 1 10027
= 10028 10072
= 10026 1
* 51 9962
+ 8515 10075
* 51 9966
+ 8515 10077
= 10078 1
+ 51 10075
+ 51 10077
= 10081 223
= 10077 1
* 51 9961
+ 55 10084
* 51 9965
+ 232 10086
= 10087 1
+ 1 10084
+ 5 10086
= 10090 8
= 10086 1
* 51 9758
+ 55 10093
* 51 925
+ 232 10095
= 10096 1
+ 1 10093
+ 5 10095
= 10099 8
spec 56 9758 1497
refl 10098
law 10102
subst 10100 10093 9758 10101 10103
+ 1 10095
= 10096 10105
refl 10094
law 10107
subst 10106 55 1 6919 10108
subst 10097 10098 9961 10104 10109
spec 7812 1 7813
spec 7811 9758 10111
subst 10092 10094 9961 10110 10112
refl 10089
law 10114
subst 10091 10084 9961 10113 10115
+ 1 10086
= 10087 10117
refl 10085
law 10119
subst 10118 55 1 6919 10120
subst 10088 10089 9962 10116 10121
spec 7811 9961 10111
subst 10083 10085 9962 10122 10123
refl 10080
law 10125
subst 10082 10075 9962 10124 10126
+ 1 10077
= 10078 10128
refl 10076
law 10130
subst 10129 8515 51 8530 10131
subst 10079 10080 9963 10127 10132
spec 8537 9962 8538
subst 10074 10076 9963 10133 10134
refl 10025
law 10136
subst 10073 10023 9963 10135 10137
subst 10029 10030 9971 10071 10138
spec 6519 1 6520
spec 6518 9963 10140
subst 9969 10025 9971 10139 10141
subst 9969 9971 9772 10022 10142
* 223 9774
* 6515 9777
= 10145 6516
= 9777 1
* 223 223
* 6515 6515
= 10149 1
+ 223 9961
spec 8389 9961 8983
* 1 223
+ 8535 10153
* 51 6515
* 5 6515
+ 10155 10156
= 10157 1
+ 223 10153
+ 6515 10156
= 10160 8388
= 10156 1
+ 52 9758
+ 6347 925
+ 1 925
= 10164 10165
refl 10163
law 10167
subst 10166 52 1 6409 10168
spec 6416 1 6417
subst 10162 10163 9961 10169 10170
refl 10159
law 10172
subst 10161 10153 9961 10171 10173
+ 1 10156
= 10157 10175
= 10155 1
+ 8515 232
= 10178 1
+ 51 55
+ 51 232
= 10181 223
refl 10180
law 10183
subst 10182 55 1 6919 10184
+ 1 232
= 10178 10186
refl 8536
law 10188
subst 10187 8515 51 8530 10189
subst 10179 10180 223 10185 10190
spec 8537 1 8538
subst 10177 8536 223 10191 10192
refl 10154
law 10194
subst 10176 8535 223 10193 10195
subst 10158 10159 10151 10174 10196
spec 6518 223 10140
subst 10150 10154 10151 10197 10198
subst 10150 10151 9963 10152 10199
* 223 193
* 6515 6
= 10202 6516
refl 10201
law 10204
subst 10203 193 223 9006 10205
* 1 6
= 9777 10207
refl 9774
law 10209
subst 10208 193 223 9006 10210
subst 10147 10201 10148 10206 10211
subst 10147 10148 9963 10200 10212
refl 10144
law 10214
subst 10146 9774 9963 10213 10215
* 1 9777
= 9778 10217
refl 9775
law 10219
subst 10218 193 223 9006 10220
subst 9960 10144 9964 10216 10221
subst 9960 9964 9772 10143 10222
refl 9776
law 10224
subst 9959 9775 9772 10223 10225
subst 9781 9941 9782 9958 10226
subst 9781 9782 9773 9940 10227
subst 9780 9776 9773 10228 10225
+ 51 223
+ 51 9961
* 10230 10231
+ 51 6515
+ 51 9965
* 10233 10234
= 10235 1
+ 1 9970
+ 51 10237
+ 10231 10238
+ 5 9972
+ 51 10240
+ 10234 10241
= 10242 1
+ 9961 10238
+ 51 10244
+ 9965 10241
+ 51 10246
= 10247 223
= 10246 1
+ 9758 10238
+ 1 10250
+ 925 10241
+ 5 10252
= 10253 8
= 10252 1
+ 9758 10237
+ 51 10256
+ 925 10240
+ 51 10258
= 10259 223
= 10258 1
spec 9994 9970 9995
subst 10261 9988 9770 9999 10262
refl 10257
law 10264
subst 10260 10256 9770 10263 10265
spec 9830 10237 9837
subst 10255 10257 9798 10266 10267
refl 10251
law 10269
subst 10254 10250 9798 10268 10270
spec 10001 10238 10002
subst 10249 10251 9799 10271 10272
subst 10249 9799 9772 9800 10273
refl 10245
law 10275
subst 10248 10244 9772 10274 10276
+ 10234 1
+ 51 10000
= 10278 10279
spec 8390 9961 8391
spec 10280 10238 10281
subst 10243 10245 9773 10277 10282
* 51 10231
* 223 10231
+ 10284 10285
* 51 10234
* 6515 10234
+ 10287 10288
= 10289 1
+ 10231 10285
+ 10234 10288
= 10292 10278
= 10288 1
+ 1 9766
+ 10231 10295
+ 5 9783
+ 10234 10297
= 10298 1
+ 9961 10295
+ 51 10300
+ 9965 10297
+ 51 10302
= 10303 223
= 10302 1
+ 9758 10295
+ 1 10306
+ 925 10297
+ 5 10308
= 10309 8
spec 9994 9766 9995
refl 10307
law 10312
subst 10310 10306 9970 10311 10313
spec 10001 10295 10002
subst 10305 10307 10237 10314 10315
refl 10301
law 10317
subst 10304 10300 10237 10316 10318
spec 10280 10295 10281
subst 10299 10301 10238 10319 10320
* 1 10231
+ 10284 10322
* 5 10234
+ 10287 10324
= 10325 1
+ 10231 10322
+ 10234 10324
= 10328 10278
= 10324 1
+ 52 10043
+ 6347 10045
= 10332 1
+ 1 10043
+ 5 10045
= 10335 8
refl 10334
law 10337
subst 10336 10043 9766 10052 10338
+ 1 10045
= 10332 10340
refl 10331
law 10342
subst 10341 52 1 6409 10343
subst 10333 10334 10295 10339 10344
spec 6416 9961 6417
subst 10330 10331 10295 10345 10346
refl 10327
law 10348
subst 10329 10322 10295 10347 10349
+ 1 10324
= 10325 10351
= 10287 1
+ 8515 10084
+ 8515 10086
= 10355 1
+ 51 10084
+ 51 10086
= 10358 223
refl 10357
law 10360
subst 10359 10084 9961 10113 10361
= 10355 10117
refl 10354
law 10364
subst 10363 8515 51 8530 10365
subst 10356 10357 10231 10362 10366
spec 8537 9961 8538
subst 10353 10354 10231 10367 10368
refl 10323
law 10370
subst 10352 10284 10231 10369 10371
subst 10326 10327 10296 10350 10372
spec 6518 10231 10140
subst 10294 10323 10296 10373 10374
subst 10294 10296 10238 10321 10375
refl 10291
law 10377
subst 10293 10285 10238 10376 10378
+ 1 10288
= 10289 10380
refl 10286
law 10382
subst 10381 10284 10231 10369 10383
subst 10290 10291 10239 10379 10384
* 10233 1
+ 55 6516
= 10386 10387
spec 6519 223 6520
spec 10388 10231 10389
subst 10236 10286 10239 10385 10390
subst 10236 10239 9773 10283 10391
* 193 1
s 10393
* 10230 10394
* 10233 9763
= 10396 10386
= 9763 1
+ 9961 51
+ 9965 51
= 10400 1
+ 51 9758
+ 1 10402
spec 7844 9758 7846
+ 9758 51
+ 1 10405
+ 925 51
+ 5 10407
= 10408 8
= 9828 10165
spec 15 9758 1497
spec 10410 51 10411
refl 10406
law 10413
subst 10409 10405 10402 10412 10414
spec 10001 51 10002
subst 10401 10406 10403 10415 10416
subst 10401 10403 10231 10404 10417
s 9961
= 1 10400
+ 9961 0
s 10421
+ 9965 0
s 10423
= 10424 193
add0 9961
law 10426
refl 10422
law 10428
subst 10425 10421 9961 10427 10429
addS 9961 0
law 10431
subst 10401 10422 10419 10430 10432
refl 10399
law 10434
subst 10420 10399 10419 10433 10435
= 9763 193
= 9762 1
* 223 1
* 6515 5
= 10440 1
+ 55 9758
+ 232 925
= 10443 10165
refl 10442
law 10445
subst 10444 55 1 6919 10446
spec 6518 1 10140
subst 10441 10442 9961 10447 10448
= 9762 64
refl 10393
law 10451
subst 10450 193 223 9006 10452
subst 10438 10439 9961 10449 10453
refl 10394
law 10455
subst 10437 10393 9961 10454 10456
subst 10398 10419 10399 10436 10457
subst 10398 10399 10231 10418 10458
refl 10395
law 10460
subst 10397 10394 10231 10459 10461
* 1 9763
= 9764 10463
s 193
= 2445 1
+ 223 51
+ 6515 51
= 10468 1
+ 51 8987
+ 51 8955
= 10471 223
refl 10470
law 10473
subst 10472 8987 223 8989 10474
spec 8389 51 8983
subst 10469 10470 10230 10475 10476
s 223
= 1 10468
+ 223 0
s 10480
+ 6515 0
s 10482
= 10483 193
add0 223
law 10485
refl 10481
law 10487
subst 10484 10480 223 10486 10488
addS 223 0
law 10490
subst 10469 10481 10478 10489 10491
refl 10467
law 10493
subst 10479 10467 10478 10492 10494
= 2445 193
refl 10465
law 10497
subst 10496 193 223 9006 10498
subst 10466 10478 10467 10495 10499
subst 10466 10467 10230 10477 10500
* 10465 10394
refl 10502
law 10503
subst 10464 10465 10230 10501 10504
subst 9765 10395 10232 10462 10505
subst 9765 10232 9773 10392 10506
subst 9765 9773 9776 10229 10507
subst 9761 193 5 2309 10508
mp 9754 9755 10509
intro 10510
mp 9751 1497 10511
intro 10512
gen 10513
mp 196 9744 10514
intro 10515
dne 10516
intro 10517
gen 10518
mp 933 9743 10519
intro 10520
imp 1263 910
imp 227 10522
all 10523
imp 10524 914
imp 10525 89
imp 10526 89
imp 227 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
imp 922 10532
all 10533
imp 1306 910
imp 227 10535
all 10536
imp 10537 200
imp 10538 89
imp 10539 89
imp 227 10540
imp 10541 89
imp 10542 89
all 10543
imp 10544 89
ind 922
= 59 168
imp 10547 89
all 10548
imp 10549 89
imp 1306 10550
imp 227 10551
all 10552
imp 102 89
imp 10553 10554
imp 10555 89
imp 10556 89
imp 488 10557
imp 10558 89
spec 10543 193 1497
mp 488 1497 8920
spec 1508 1 1509
spec 1507 0 10562
mp 227 10563 1497
mp 1306 10564 1497
mp 1302 2421 10565
intro 10566
dne 10567
intro 10568
intro 10569
gen 10570
mp 10553 1497 10571
mp 102 10572 5633
intro 10573
mp 10556 10561 10574
intro 10575
mp 10559 10560 10576
intro 10577
mp 10545 10546 10578
imp 2588 910
imp 227 10580
all 10581
imp 10582 2336
imp 10583 89
imp 10584 89
imp 227 10585
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
* 5 168
= 223 10591
imp 10592 89
all 10593
imp 10594 89
* 17 334
= 59 10596
imp 10597 89
all 10598
imp 10599 89
imp 1263 10600
imp 227 10601
all 10602
= 113 10591
imp 10604 89
all 10605
imp 10606 89
imp 10607 89
imp 10603 10608
imp 10609 89
imp 10610 89
imp 10595 10611
imp 10612 89
spec 10588 10207 1497
spec 818 1 1497
spec 817 6 10615
mp 227 10616 1497
mp 1259 10617 2622
mp 10595 1497 10618
= 1 168
imp 10620 89
= 70 112
imp 10622 89
all 10623
imp 10624 89
= 70 148
imp 10626 89
all 10627
imp 10628 89
imp 10625 10629
spec 895 1 1497
spec 894 5 10631
spec 10630 168 10632
imp 564 993
imp 227 10634
spec 10635 1 1497
mp 227 10636 1497
spec 897 17 8222
spec 209 168 8220
mp 1263 10639 1497
mp 10621 10640 1497
mp 630 10638 10641
mp 456 10637 10642
mp 910 10633 10643
mp 10600 1497 10644
intro 10645
= 64 10591
spec 10598 5 1497
= 8343 10596
subst 2380 1 168 1497 2382
* 1 334
= 618 10651
spec 66 168 1497
spec 10652 5 10653
subst 10649 168 1 10650 10654
mp 10647 10648 10655
intro 10656
mp 10600 1497 10657
intro 10658
mp 10621 10646 10659
intro 10660
dne 10661
intro 10662
intro 10663
gen 10664
mp 10603 1497 10665
= 8 10591
imp 10667 89
all 10668
imp 10669 89
spec 4739 1 4740
spec 5809 10207 10671
mp 121 10672 1497
spec 905 1 1497
spec 904 6 10674
mp 1259 10675 2622
mp 10670 10673 10676
mp 10607 10666 10677
intro 10678
mp 10610 10619 10679
intro 10680
mp 10613 10614 10681
intro 10682
intro 10683
mp 121 1497 1497
intro 10685
intro 10686
mp 915 1497 10687
intro 10688
dne 10689
mp 121 10684 10690
intro 10691
mp 913 1497 1497
intro 10693
intro 10694
mp 915 1497 10695
intro 10696
dne 10697
mp 913 10692 10698
intro 10699
mp 916 1497 1497
intro 10701
intro 10702
mp 918 1497 10703
intro 10704
dne 10705
mp 916 10700 10706
intro 10707
mp 918 1497 4922
intro 10709
dne 10710
mp 227 10708 10711
intro 10712
mp 919 10713 1497
mp 10590 1497 10714
intro 10715
gen 10716
mp 921 1497 10717
intro 10718
dne 10719
intro 10720
gen 10721
mp 10534 10579 10722
gen 10723
mp 924 10521 10724
intro 10725
+ 6350 1
= 10727 69
imp 10728 89
all 10729
imp 10730 89
= 25 6350
imp 10732 89
all 10733
imp 10734 89
= 113 7199
imp 10736 89
all 10737
imp 10738 89
+ 7199 1
= 10740 5
imp 10741 89
all 10742
imp 10743 89
imp 10744 121
imp 10739 10745
spec 5810 6347 5811
spec 10746 59 10747
= 5 6347
imp 3816 121
spec 110 5 1497
spec 10750 6347 10751
= 1 6350
refl 6347
law 10754
subst 10753 6347 5 6373 10755
mp 10749 10752 10756
mp 10735 10748 10757
= 10740 148
imp 10759 89
all 10760
imp 10761 89
imp 227 10762
imp 8034 10763
= 147 7210
imp 10765 89
all 10766
imp 10767 89
imp 108 10768
imp 5860 10769
all 10770
= 1380 112
imp 10772 89
all 10773
imp 10774 89
* 266 17
+ 10776 1
= 10777 148
imp 10778 89
all 10779
imp 10780 89
imp 108 10781
imp 10775 10782
all 10783
all 10784
spec 157 5 1497
spec 10785 5 10786
spec 10771 51 10787
spec 10764 1 10788
mp 4957 10789 4959
mp 227 10790 1497
mp 10731 10758 10791
intro 10792
gen 10793
gen 10794
mp 906 10726 10795
intro 10796
+ 8957 1
= 10798 8955
imp 10799 89
all 10800
imp 10801 89
= 7078 18
imp 10803 89
all 10804
imp 10805 89
imp 10806 5807
all 10807
spec 166 5 1497
spec 10808 1 10809
spec 164 51 10810
= 169 8955
imp 10812 89
all 10813
imp 10814 89
= 10798 168
imp 10816 89
all 10817
imp 10818 89
+ 7362 1
= 10820 334
imp 10821 89
all 10822
imp 10823 89
= 10820 5
imp 10825 89
all 10826
imp 10827 89
imp 3572 10828
imp 10824 10829
+ 6528 1
= 10831 17
imp 10832 89
all 10833
imp 10834 89
= 10831 5
imp 10836 89
all 10837
imp 10838 89
imp 108 10839
imp 10835 10840
all 10841
spec 125 8955 1497
spec 10842 6 10843
spec 10830 8987 10844
= 8955 6
imp 8959 10828
spec 110 8955 1497
spec 10847 6 10848
subst 10620 6 6515 8976 2257
subst 8959 6515 6 10850 8956
mp 10846 10849 10851
mp 10819 10845 10852
= 7 8955
imp 10854 89
all 10855
imp 10856 89
= 335 168
imp 10858 89
all 10859
imp 10860 89
imp 186 3572
imp 10861 10862
spec 5016 193 5017
spec 10863 8987 10864
mp 173 10865 1497
= 193 8987
imp 8986 186
spec 110 193 1497
spec 10868 8987 10869
subst 8990 8987 223 8989 9004
subst 8986 223 8987 10871 9006
mp 10867 10870 10872
mp 10857 10866 10873
mp 10815 10853 10874
mp 10802 10811 10875
intro 10876
gen 10877
gen 10878
mp 899 10797 10879
intro 10880
= 6860 934
imp 10882 89
all 10883
imp 10884 89
* 112 64
= 10886 69
spec 10883 64 1497
* 127 1307
= 10889 1
* 884 5
* 7210 17
= 10892 8343
refl 10891
law 10894
subst 10893 884 17 1497 10895
= 1 10892
spec 7717 1 7718
spec 7245 5 10898
subst 10897 10891 10886 10899 10895
subst 10890 10891 69 10896 10900
mp 10887 10888 10901
intro 10902
mp 10885 1497 10903
intro 10904
gen 10905
mp 887 1497 10906
intro 10907
dne 10908
intro 10909
gen 10910
gen 10911
gen 10912
mp 896 10881 10913
intro 10914
= 7 360
imp 10916 89
all 10917
imp 10918 89
imp 505 507
imp 398 507
imp 2966 529
all 10922
all 10923
imp 10924 2985
imp 10925 89
imp 10926 89
imp 246 10927
imp 10928 89
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
imp 10935 1543
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
imp 392 10940
imp 497 10941
imp 10942 89
imp 10921 10943
imp 10944 89
imp 10945 89
imp 10920 10946
imp 10947 89
imp 861 10948
imp 204 10949
imp 799 10950
imp 392 10951
imp 497 10952
imp 1562 398
imp 1835 1668
imp 10955 89
imp 10956 89
all 10957
imp 10958 89
imp 501 10959
imp 1567 10960
imp 10961 89
imp 508 10962
imp 10963 89
imp 10964 89
imp 10954 10965
imp 10966 89
imp 1539 10967
imp 456 10968
imp 1462 10969
imp 501 10970
imp 1567 10971
all 10972
= 565 315
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
imp 564 10978
imp 10979 89
imp 10980 89
imp 2847 10981
imp 10982 89
imp 10983 89
all 10984
imp 10985 89
imp 501 10986
imp 1688 10987
imp 10988 89
imp 508 10989
imp 10990 89
imp 10991 89
imp 2833 10992
imp 10993 89
imp 1571 10994
imp 456 10995
imp 1375 10996
imp 501 10997
imp 1688 10998
all 10999
all 11000
spec 594 17 1497
spec 11001 1 11002
spec 10973 5 11003
spec 10953 1 11004
mp 388 11005 1497
imp 799 227
imp 1462 227
all 11008
spec 837 17 1497
spec 1505 17 1510
mp 1503 11011 1512
mp 388 11012 1497
mp 501 11010 11013
spec 11009 5 11014
spec 11007 1 11015
mp 833 11016 1497
mp 227 11006 11017
mp 833 11018 1497
mp 92 11019 7946
+ 233 1
= 11021 360
imp 11022 89
all 11023
imp 11024 89
= 7 233
imp 11026 89
all 11027
imp 11028 89
= 169 3483
imp 11030 89
all 11031
imp 11032 89
+ 3483 1
= 11034 5
imp 11035 89
all 11036
imp 11037 89
imp 11038 186
imp 11033 11039
s 55
spec 7989 11041 7990
spec 11040 8343 11042
= 193 11041
spec 10868 11041 10869
= 1 233
= 233 1
= 233 193
refl 11041
law 11049
subst 11048 55 1 6919 11050
subst 11047 193 8987 9005 11051
subst 11047 8987 223 8989 11052
subst 11046 11041 223 11053 11050
subst 8986 223 11041 11054 9006
mp 11044 11045 11055
mp 11029 11043 11056
+ 148 1
= 11058 360
imp 11059 89
all 11060
imp 11061 89
= 11021 148
imp 11063 89
all 11064
imp 11065 89
= 11034 146
imp 11067 89
all 11068
imp 11069 89
= 147 5
imp 11071 89
all 11072
imp 11073 89
imp 11074 11038
imp 11070 11075
+ 3445 1
= 11077 17
imp 11078 89
all 11079
imp 11080 89
= 11077 5
imp 11082 89
all 11083
imp 11084 89
imp 108 11085
imp 11081 11086
all 11087
spec 125 11041 1497
spec 11088 70 11089
spec 11076 8343 11090
= 11034 7210
imp 11092 89
all 11093
imp 11094 89
imp 108 11095
imp 392 11096
imp 497 11097
= 11034 6862
imp 11099 89
all 11100
imp 11101 89
imp 108 11102
imp 392 11103
imp 1567 11104
all 11105
= 11034 148
imp 11107 89
all 11108
imp 11109 89
imp 108 11110
imp 392 11111
imp 388 11112
all 11113
all 11114
spec 854 51 1497
spec 11115 17 11116
spec 11106 1 11117
spec 11098 1 11118
mp 388 11119 1497
mp 227 11120 11017
mp 92 11121 7946
mp 11066 11091 11122
= 148 1
imp 11124 11074
spec 110 70 1497
spec 11125 8343 11126
mp 8433 11127 8467
mp 11062 11123 11128
mp 11025 11057 11129
mp 10919 11020 11130
intro 11131
intro 11132
gen 11133
gen 11134
gen 11135
mp 883 10915 11136
intro 11137
+ 9061 1
= 11139 148
imp 11140 89
all 11141
imp 11142 89
= 844 9061
imp 11144 89
all 11145
imp 11146 89
* 266 112
s 11148
+ 11149 1
= 11150 4586
imp 11151 89
all 11152
imp 11153 89
+ 4586 1
= 11155 5
imp 11156 89
all 11157
imp 11158 89
= 11150 5
imp 11160 89
all 11161
imp 11162 89
imp 11159 11163
imp 11154 11164
* 400 127
s 11166
+ 11167 1
= 11168 17
imp 11169 89
all 11170
imp 11171 89
= 11168 5
imp 11173 89
all 11174
imp 11175 89
imp 108 11176
imp 11172 11177
all 11178
spec 125 8334 1497
spec 11179 9070 11180
spec 11165 70 11181
+ 146 51
+ 11183 1
= 11184 9061
imp 11185 89
all 11186
imp 11187 89
= 844 11183
imp 11189 89
all 11190
imp 11191 89
+ 11148 51
= 11150 11193
imp 11194 89
all 11195
imp 11196 89
+ 11193 1
= 11198 5
imp 11199 89
all 11200
imp 11201 89
imp 11202 11163
imp 11197 11203
+ 148 51
spec 11179 11205 11180
spec 11204 9070 11206
= 8334 11205
= 843 1
imp 11209 11163
spec 110 8334 1497
spec 11210 11205 11211
= 1 11183
= 11183 1
spec 9254 51 9255
= 11183 8987
refl 11205
law 11217
subst 11216 148 360 7742 11218
subst 11214 8562 8355 11215 11219
subst 11213 11205 8355 11220 11218
s 360
+ 3305 51
= 1 11223
= 11223 1
+ 3305 0
s 11226
= 11227 193
add0 360
law 11229
refl 8568
law 11231
subst 11228 8567 360 11230 11232
addS 360 0
law 11234
subst 11225 8568 11222 11233 11235
refl 8562
law 11237
subst 11224 8562 11222 11236 11238
= 843 193
refl 8334
law 11241
subst 11240 148 360 7742 11242
subst 11209 11222 8562 11239 11243
subst 11209 8562 8355 11215 11244
subst 11209 8355 11205 11221 11245
mp 11208 11212 11246
mp 11192 11207 11247
+ 146 17
+ 11249 1
= 11250 9061
imp 11251 89
all 11252
imp 11253 89
= 11184 11249
imp 11255 89
all 11256
imp 11257 89
+ 11148 112
= 11198 11259
imp 11260 89
all 11261
imp 11262 89
+ 11259 1
= 11264 5
imp 11265 89
all 11266
imp 11267 89
imp 11268 11202
imp 11263 11269
+ 11166 51
+ 11271 1
= 11272 17
imp 11273 89
all 11274
imp 11275 89
= 11272 5
imp 11277 89
all 11278
imp 11279 89
imp 108 11280
imp 11276 11281
all 11282
+ 148 5
spec 125 11205 1497
spec 11283 11284 11285
spec 11270 9070 11286
= 147 146
imp 11288 89
all 11289
imp 11290 89
+ 11148 1
= 11292 11148
imp 11293 89
all 11294
imp 11295 89
+ 11148 5
= 11198 11297
imp 11298 89
all 11299
imp 11300 89
imp 227 11301
imp 11296 11302
+ 11166 1
= 11304 11166
imp 11305 89
all 11306
imp 11307 89
+ 11166 17
+ 11309 1
+ 11166 5
= 11310 11311
imp 11312 89
all 11313
imp 11314 89
imp 108 11315
imp 11308 11316
all 11317
* 314 266
+ 11319 1
= 11320 112
imp 11321 89
all 11322
imp 11323 89
+ 11319 17
+ 11325 1
= 11326 135
imp 11327 89
all 11328
imp 11329 89
imp 108 11330
imp 11324 11331
all 11332
all 11333
spec 144 148 1497
spec 11334 148 11335
spec 11318 51 11336
spec 11303 5 11337
spec 92 148 1497
mp 11291 11338 11339
mp 392 11340 1497
mp 11258 11287 11341
= 11284 9070
= 11249 1
imp 11344 11268
spec 110 11284 1497
spec 11345 9070 11346
= 1 9061
subst 11348 9070 9403 9553 9551
+ 360 5
spec 9254 5 9255
= 11249 42
refl 11284
law 11353
subst 11352 148 360 7742 11354
subst 11344 11350 9403 11351 11355
subst 11344 9403 9070 11349 11356
mp 11343 11347 11357
mp 11254 11342 11358
mp 11188 11248 11359
mp 11147 11182 11360
= 4560 127
imp 11362 89
all 11363
imp 11364 89
= 11155 7210
imp 11366 89
all 11367
imp 11368 89
imp 121 11369
imp 11365 11370
= 4755 266
imp 11372 89
all 11373
imp 11374 89
* 750 17
+ 11376 1
= 11377 6862
imp 11378 89
all 11379
imp 11380 89
imp 108 11381
imp 11375 11382
all 11383
= 3885 112
imp 11385 89
all 11386
imp 11387 89
* 2663 17
+ 11389 1
= 11390 148
imp 11391 89
all 11392
imp 11393 89
imp 108 11394
imp 11388 11395
all 11396
all 11397
spec 157 334 1497
spec 11398 17 11399
spec 11384 5 11400
spec 11371 1 11401
mp 842 11402 1497
mp 108 11403 1497
mp 11143 11361 11404
intro 11405
intro 11406
intro 11407
gen 11408
gen 11409
gen 11410
gen 11411
mp 855 11138 11412
intro 11413
imp 785 227
all 11415
imp 835 11416
all 11417
imp 722 227
all 11419
ind 835
imp 359 723
spec 725 5 1497
spec 11422 1 11423
mp 722 11424 1497
subst 2380 1 51 11425 2382
spec 92 51 1497
subst 227 51 1 11426 11427
intro 11428
gen 11429
mp 11420 11421 11430
imp 3188 2686
imp 11432 89
imp 11433 89
imp 246 11434
imp 11435 89
imp 11436 89
all 11437
imp 11438 89
imp 11439 89
all 11440
imp 11441 89
= 5 6852
imp 11443 89
imp 10935 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
imp 11442 11449
imp 754 529
all 11451
all 11452
imp 11453 774
imp 11454 89
imp 11455 89
imp 246 11456
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
= 5 6179
imp 11465 89
imp 1835 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
imp 11464 11471
all 11472
spec 810 17 1497
spec 11473 5 11474
spec 11450 1 11475
mp 785 11476 1497
mp 801 1497 1497
intro 11478
intro 11479
mp 803 1497 11480
intro 11481
dne 11482
subst 2306 5 800 11483 2308
spec 817 112 10615
imp 10935 227
spec 11486 1 1497
mp 799 1497 1497
intro 11488
intro 11489
mp 803 1497 11490
intro 11491
dne 11492
mp 799 11487 11493
mp 227 11485 11494
mp 945 11495 1497
subst 227 800 5 11484 11496
mp 392 1497 11497
intro 11498
gen 11499
mp 806 11477 11500
intro 11501
dne 11502
intro 11503
gen 11504
intro 11505
gen 11506
mp 11418 11431 11507
intro 11508
gen 11509
mp 838 11414 11510
intro 11511
+ 8515 1
= 11513 69
imp 11514 89
all 11515
imp 11516 89
= 223 8515
imp 11518 89
all 11519
imp 11520 89
= 11513 5
imp 11522 89
all 11523
imp 11524 89
imp 11525 227
imp 11521 11526
spec 1508 8515 1509
spec 11527 59 11528
= 51 8515
= 51 1
imp 11531 227
spec 110 51 1497
spec 11532 8515 11533
= 1 8515
refl 8515
law 11536
subst 11535 8515 51 8530 11537
mp 11530 11534 11538
mp 11521 11529 11539
= 11513 148
imp 11541 89
all 11542
imp 11543 89
imp 227 11544
imp 501 11545
= 5875 7210
imp 11547 89
all 11548
imp 11549 89
imp 108 11550
imp 945 11551
all 11552
spec 5890 5 5891
spec 11553 51 11554
spec 11546 1 11555
mp 392 11556 1497
mp 227 11557 1497
mp 11517 11540 11558
intro 11559
intro 11560
gen 11561
gen 11562
mp 819 11512 11563
intro 11564
= 17 6852
imp 11566 89
imp 10935 11567
imp 11568 89
imp 11569 89
all 11570
imp 11571 89
imp 4774 1361
all 11573
all 11574
= 335 4757
imp 11576 89
all 11577
imp 11578 89
+ 4762 112
= 17 11580
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
imp 11579 11585
imp 11586 89
imp 11587 89
imp 11575 11588
imp 11589 89
imp 11590 89
imp 246 11591
imp 11592 89
imp 11593 89
all 11594
imp 11595 89
imp 11596 89
all 11597
imp 11598 89
= 112 6179
imp 11600 89
imp 11599 11601
imp 11602 89
imp 11603 89
all 11604
imp 11605 89
s 9614
= 7 11607
imp 11608 89
all 11609
imp 11610 89
* 1 11607
+ 11612 5
= 112 11613
imp 11614 89
all 11615
imp 11616 89
imp 11617 89
imp 11611 11618
imp 11619 89
imp 11620 89
all 11621
imp 3414 89
all 11623
imp 11624 89
all 11625
spec 748 5 1497
spec 11626 1 11627
spec 746 112 11628
imp 3618 1610
all 11630
all 11631
* 2713 5
s 11633
= 335 11634
imp 11635 89
all 11636
imp 11637 89
* 1 11634
+ 11639 112
= 17 11640
imp 11641 89
all 11642
imp 11643 89
imp 11644 89
imp 11638 11645
imp 11646 89
imp 11647 89
imp 11632 11648
imp 11649 89
imp 11650 89
imp 246 11651
imp 11652 89
imp 11653 89
all 11654
imp 11655 89
imp 11656 89
all 11657
imp 11658 89
= 127 6525
imp 11660 89
imp 11659 11661
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
spec 11664 1 1497
= 127 239
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
imp 237 11672
imp 11673 89
= 400 258
imp 11675 89
all 11676
imp 11677 89
imp 11678 89
imp 256 11679
imp 11680 89
= 400 521
imp 11682 89
all 11683
imp 11684 89
imp 11685 89
imp 520 11686
imp 11687 89
imp 11681 11688
imp 2966 11689
all 11690
all 11691
= 169 2971
imp 11693 89
all 11694
imp 11695 89
+ 2976 17
= 127 11697
imp 11698 89
all 11699
imp 11700 89
imp 11701 89
imp 11696 11702
imp 11703 89
imp 11704 89
imp 11692 11705
imp 11706 89
imp 11707 89
imp 11674 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
spec 11597 17 1497
= 231 3483
imp 11715 89
all 11716
imp 11717 89
+ 3488 51
= 112 11719
imp 11720 89
all 11721
imp 11722 89
imp 11723 89
imp 11718 11724
imp 11725 89
* 270 127
s 11727
= 408 11728
imp 11729 89
all 11730
imp 11731 89
* 1 11728
+ 11733 406
= 266 11734
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
imp 11732 11739
imp 11740 89
imp 1208 11741
imp 512 11742
all 11743
all 11744
imp 11745 11621
imp 11746 89
imp 11747 89
imp 11726 11748
imp 11749 89
spec 11711 5 1497
mp 11726 1497 1497
= 335 2713
imp 11753 89
all 11754
imp 11755 89
* 1264 266
s 11757
= 516 11758
imp 11759 89
all 11760
imp 11761 89
* 1 11758
+ 11763 514
= 400 11764
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
imp 11762 11769
imp 11770 89
imp 4248 11771
imp 11756 11772
* 270 400
s 11774
= 1348 11775
imp 11776 89
all 11777
imp 11778 89
* 1 11775
+ 11780 1346
= 314 11781
imp 11782 89
all 11783
imp 11784 89
imp 11785 89
imp 11779 11786
imp 11787 89
imp 1084 11788
imp 3291 11789
all 11790
spec 11791 5 1497
spec 11773 1 11792
= 1773 2663
imp 11794 89
all 11795
imp 11796 89
imp 4504 3572
imp 4801 11798
spec 5016 400 5017
spec 11799 750 11800
mp 512 11801 1497
spec 102 400 1497
mp 11797 11802 11803
mp 2667 11793 11804
mp 1208 11805 1497
intro 11806
intro 11807
gen 11808
gen 11809
mp 11745 1497 11810
mp 11620 11811 1497
intro 11812
mp 11747 11752 11813
intro 11814
mp 11750 11751 11815
intro 11816
mp 11713 11714 11817
intro 11818
mp 11599 1497 11819
* 2631 17
s 11821
= 695 11822
imp 11823 89
all 11824
imp 11825 89
* 1 11822
+ 11827 693
= 112 11828
imp 11829 89
all 11830
imp 11831 89
imp 11832 89
imp 11826 11833
imp 11834 89
= 565 11822
imp 11836 89
all 11837
imp 11838 89
+ 11827 127
= 112 11840
imp 11841 89
all 11842
imp 11843 89
imp 11844 89
imp 11839 11845
imp 11846 89
* 2721 112
s 11848
= 4560 11849
imp 11850 89
all 11851
imp 11852 89
* 1 11849
+ 11854 266
= 127 11855
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
imp 11853 11860
imp 11861 89
= 7 11849
imp 11863 89
all 11864
imp 11865 89
+ 11854 5
= 127 11867
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
imp 11866 11872
imp 11873 89
imp 11874 5463
imp 11862 11875
* 3271 127
s 11877
= 169 11878
imp 11879 89
all 11880
imp 11881 89
* 1 11878
+ 11883 17
= 266 11884
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
imp 11882 11889
imp 11890 89
= 7 11878
imp 11892 89
all 11893
imp 11894 89
+ 11883 5
= 266 11896
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
imp 11895 11901
imp 11902 89
imp 11903 104
imp 11891 11904
all 11905
imp 4248 104
imp 4236 11907
all 11908
all 11909
= 314 666
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
imp 664 11915
imp 11916 89
= 314 678
imp 11918 89
all 11919
imp 11920 89
imp 11921 89
imp 677 11922
imp 11923 89
imp 11924 104
imp 11917 11925
all 11926
all 11927
all 11928
spec 691 17 1497
spec 11929 5 11930
spec 11910 425 11931
spec 11906 112 11932
spec 11876 6179 11933
mp 11847 11934 1497
= 4560 533
imp 11936 89
all 11937
imp 11938 89
= 4755 750
imp 11940 89
all 11941
imp 11942 89
* 750 112
s 11944
= 7 11945
imp 11946 89
all 11947
imp 11948 89
* 1 11945
+ 11950 5
= 127 11951
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
imp 11949 11956
imp 11957 89
= 317 11849
imp 11959 89
all 11960
imp 11961 89
+ 11854 315
= 127 11963
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
imp 11962 11968
imp 11969 89
imp 11958 11970
imp 11943 11971
imp 2667 11742
all 11973
spec 11974 127 1497
spec 11972 1 11975
spec 92 425 1497
mp 11939 11976 11977
mp 11620 11978 1497
mp 11835 11935 11979
mp 11600 11820 11980
intro 11981
mp 11603 11667 11982
intro 11983
mp 11666 1497 11984
intro 11985
gen 11986
mp 11622 11629 11987
intro 11988
dne 11989
intro 11990
mp 773 1497 1497
intro 11992
intro 11993
mp 775 1497 11994
intro 11995
dne 11996
mp 773 11991 11997
intro 11998
mp 757 1497 1497
intro 12000
intro 12001
mp 775 1497 12002
intro 12003
dne 12004
mp 757 11999 12005
intro 12006
mp 776 1497 1497
intro 12008
intro 12009
mp 778 1497 12010
intro 12011
dne 12012
mp 776 12007 12013
intro 12014
mp 778 1497 4138
intro 12016
dne 12017
mp 246 12015 12018
intro 12019
mp 779 12020 1497
mp 11606 1497 12021
intro 12022
gen 12023
mp 781 1497 12024
intro 12025
dne 12026
mp 11572 1497 12027
intro 12028
gen 12029
mp 784 1497 12030
intro 12031
dne 12032
intro 12033
gen 12034
gen 12035
gen 12036
mp 811 11565 12037
intro 12038
imp 653 89
all 12040
+ 1032 5
= 12042 17
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
imp 677 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
* 193 5
spec 737 12053 1497
spec 12052 17 12054
imp 685 89
all 12056
imp 12057 89
spec 12056 1 1497
= 12042 266
imp 12060 89
all 12061
imp 12062 89
imp 12063 89
imp 677 12064
imp 12065 89
imp 12066 685
* 958 1
+ 12068 5
= 12069 400
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
imp 3249 12074
imp 12075 89
imp 12076 3258
all 12077
= 646 314
imp 12079 89
all 12080
imp 12081 89
imp 12082 89
imp 256 12083
imp 12084 89
= 314 258
imp 12086 89
all 12087
imp 12088 89
imp 12089 89
imp 256 12090
imp 12091 89
imp 12085 12092
all 12093
all 12094
spec 742 112 1497
spec 12095 17 12096
spec 12078 5 12097
spec 12067 1 12098
mp 653 12099 1497
mp 265 12059 12100
intro 12101
mp 12058 1497 12102
intro 12103
gen 12104
mp 12041 12055 12105
intro 12106
dne 12107
gen 12108
gen 12109
gen 12110
mp 749 12039 12111
intro 12112
mp 256 1497 1497
intro 12114
intro 12115
mp 652 1497 12116
intro 12117
dne 12118
mp 256 1497 12119
mp 650 1497 1497
intro 12121
intro 12122
mp 652 1497 12123
intro 12124
dne 12125
spec 668 1 1497
= 266 1
+ 5744 17
= 12129 42
= 1032 665
spec 66 252 1497
spec 12131 1 12132
refl 646
law 12134
subst 12130 645 257 12133 12135
= 1 12129
subst 12137 646 127 1497 12135
subst 12128 646 258 12136 12138
mp 259 12127 12139
intro 12140
mp 670 1497 12141
intro 12142
gen 12143
mp 649 12126 12144
intro 12145
dne 12146
mp 262 12120 12147
intro 12148
intro 12149
gen 12150
gen 12151
gen 12152
gen 12153
mp 743 12113 12154
intro 12155
= 631 168
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
imp 630 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
imp 736 12166
all 12167
= 7 168
imp 12169 89
all 12170
imp 12171 89
+ 9745 5
= 12173 0
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
imp 12172 12178
imp 12179 89
imp 12180 89
all 12181
imp 12182 89
ind 736
+ 58 0
= 12185 0
imp 12186 89
all 12187
imp 12188 89
imp 12189 89
imp 488 12190
imp 12191 89
spec 12181 0 1497
* 193 0
+ 12194 0
= 12195 0
spec 12187 0 1497
* 6 0
+ 12198 0
= 12199 1
mul0 193
law 12201
add0 12194
law 12203
subst 12200 12194 0 12202 12204
mp 12196 12197 12205
intro 12206
mp 12189 10561 12207
intro 12208
mp 12192 12193 12209
intro 12210
mp 12183 12184 12211
+ 602 5
= 12213 334
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
imp 8012 12218
imp 12219 89
imp 12220 89
all 12221
imp 12222 89
mp 730 1497 1497
intro 12224
intro 12225
mp 732 1497 12226
intro 12227
dne 12228
+ 9135 5
= 12230 425
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
imp 8103 12235
imp 12236 89
imp 12237 89
all 12238
imp 12239 89
imp 1344 89
= 3522 425
imp 12242 89
all 12243
imp 12244 89
+ 602 168
= 12246 334
imp 12247 89
all 12248
imp 12249 89
imp 12250 89
imp 12245 12251
imp 12252 89
spec 12238 6 1497
imp 8954 89
= 1265 5
imp 12256 89
all 12257
imp 12258 89
imp 12255 12259
imp 3572 12260
spec 210 6 1497
spec 12261 334 12262
mp 4965 12263 1497
mp 12241 12264 1497
mp 12245 1497 12265
+ 618 6
= 12267 168
spec 12248 1 1497
+ 426 168
= 12270 1
s 631
+ 426 17
s 12273
= 12274 193
refl 12272
law 12276
subst 12275 631 17 1497 12277
addS 618 5
law 12279
subst 12271 12272 168 12278 12280
mp 12268 12269 12281
intro 12282
mp 12250 12266 12283
intro 12284
mp 12253 12254 12285
intro 12286
mp 12240 1497 12287
intro 12288
+ 602 0
= 12290 334
imp 12291 89
all 12292
imp 12293 89
imp 12294 89
imp 5864 12295
imp 12296 89
spec 12238 0 1497
spec 488 112 1497
mp 5864 1497 12299
* 334 193
+ 12301 0
= 12302 168
spec 12292 193 1497
* 425 6
+ 12305 0
= 12306 1
+ 618 334
+ 426 425
= 12309 1
+ 64 1
+ 64 168
= 12311 12312
= 1 425
subst 10620 6 334 1497 2257
refl 334
law 12316
subst 12314 334 6 12315 12317
+ 58 6
refl 12319
law 12320
subst 12313 6 334 12318 12321
subst 12310 12267 168 12281 12322
mulS 334 1
law 12324
add0 12301
law 12326
subst 12307 12301 12308 12325 12327
subst 12307 12308 168 12323 12328
mp 12303 12304 12329
intro 12330
mp 12294 12300 12331
intro 12332
mp 12297 12298 12333
intro 12334
mp 12240 1497 12335
intro 12336
mp 12241 12289 12337
intro 12338
dne 12339
mp 12240 1497 12340
intro 12341
gen 12342
mp 729 12229 12343
intro 12344
dne 12345
intro 12346
mp 630 1497 1497
intro 12348
intro 12349
mp 732 1497 12350
intro 12351
dne 12352
mp 630 12347 12353
mp 12223 1497 12354
intro 12355
gen 12356
mp 735 1497 12357
intro 12358
dne 12359
intro 12360
gen 12361
mp 12168 12212 12362
gen 12363
mp 738 12156 12364
intro 12365
= 5 51
= 17 51
= 565 3483
imp 12369 89
all 12370
imp 12371 89
+ 3488 127
= 112 12373
imp 12374 89
all 12375
imp 12376 89
imp 12377 89
imp 12372 12378
imp 12379 89
= 112 1
imp 3496 12381
imp 12380 12382
= 169 3445
imp 12384 89
all 12385
imp 12386 89
+ 3450 17
= 127 12388
imp 12389 89
all 12390
imp 12391 89
imp 12392 89
imp 12387 12393
imp 12394 89
= 7 3445
imp 12396 89
all 12397
imp 12398 89
+ 3450 5
= 127 12400
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
imp 12399 12405
imp 12406 89
imp 12407 104
imp 12395 12408
all 12409
= 400 666
imp 12411 89
all 12412
imp 12413 89
imp 12414 89
imp 664 12415
imp 12416 89
= 400 678
imp 12418 89
all 12419
imp 12420 89
imp 12421 89
imp 677 12422
imp 12423 89
imp 12424 104
imp 12417 12425
all 12426
all 12427
all 12428
spec 691 5 1497
spec 12429 1 12430
spec 689 0 12431
spec 12410 17 12432
spec 12383 51 12433
mp 347 12434 1497
mp 246 12435 1497
intro 12436
mp 347 1497 1497
intro 12438
intro 12439
mp 712 1497 12440
intro 12441
dne 12442
mp 347 12437 12443
intro 12444
mp 711 1497 1497
intro 12446
intro 12447
mp 712 1497 12448
intro 12449
dne 12450
mp 711 12445 12451
intro 12452
mp 713 1497 1497
intro 12454
intro 12455
mp 715 1497 12456
intro 12457
dne 12458
mp 713 12453 12459
intro 12460
mp 715 1497 4138
intro 12462
dne 12463
mp 246 12461 12464
intro 12465
mp 716 12466 1497
mp 12368 1497 12467
intro 12468
gen 12469
mp 718 1497 12470
intro 12471
dne 12472
mp 12367 1497 12473
intro 12474
gen 12475
mp 721 1497 12476
intro 12477
dne 12478
intro 12479
gen 12480
gen 12481
mp 726 12366 12482
intro 12483
+ 1032 17
= 12485 266
imp 12486 89
all 12487
imp 12488 89
imp 12489 89
imp 664 12490
imp 12491 89
+ 5917 112
= 12493 400
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
imp 5725 12498
imp 12499 89
= 7 5072
imp 12501 89
all 12502
imp 12503 89
+ 5917 5
= 12505 400
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
imp 12504 12510
imp 12511 89
imp 12512 3816
imp 12500 12513
+ 5929 17
= 12515 314
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
imp 5111 12520
imp 12521 89
= 7 5107
imp 12523 89
all 12524
imp 12525 89
+ 5929 5
= 12527 314
imp 12528 89
all 12529
imp 12530 89
imp 12531 89
imp 12526 12532
imp 12533 89
imp 12534 104
imp 12522 12535
all 12536
= 619 405
imp 12538 89
all 12539
imp 12540 89
imp 12541 89
imp 617 12542
imp 12543 89
= 631 405
imp 12545 89
all 12546
imp 12547 89
imp 12548 89
imp 630 12549
imp 12550 89
imp 12551 104
imp 12544 12552
all 12553
all 12554
spec 643 127 1497
spec 12555 251 12556
spec 12537 5 12557
spec 12514 1 12558
+ 5077 5
= 400 12560
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
imp 12504 12565
imp 12566 89
imp 12567 12512
+ 5951 5
= 12569 314
imp 12570 89
all 12571
imp 12572 89
imp 12573 89
imp 1075 12574
imp 12575 89
imp 1084 12576
all 12577
= 405 258
imp 12579 89
all 12580
imp 12581 89
imp 12582 89
imp 256 12583
imp 12584 89
= 646 405
imp 12586 89
all 12587
imp 12588 89
imp 12589 89
imp 256 12590
imp 12591 89
imp 12585 12592
all 12593
all 12594
spec 657 127 1497
spec 12595 112 12596
spec 12578 17 12597
spec 12568 5 12598
mp 673 12599 1497
mp 12492 12559 12600
spec 12568 1 12598
mp 685 12602 1497
mp 12066 12601 12603
intro 12604
intro 12605
gen 12606
gen 12607
gen 12608
gen 12609
gen 12610
mp 692 12484 12611
intro 12612
mp 264 1497 12116
intro 12614
dne 12615
mp 256 1497 12616
spec 12487 1 1497
= 12129 1
subst 12619 258 127 5666 12136
mp 647 12618 12620
intro 12621
mp 12489 1497 12622
intro 12623
gen 12624
mp 261 5656 12625
intro 12626
dne 12627
mp 650 12617 12628
intro 12629
intro 12630
gen 12631
gen 12632
gen 12633
gen 12634
mp 658 12613 12635
intro 12636
imp 604 89
all 12638
= 112 17
= 600 12273
= 6299 4746
= 127 112
imp 12642 12643
= 6529 13
= 266 5
imp 12645 12646
all 12647
spec 46 112 1497
spec 12648 17 12649
spec 12644 426 12650
+ 9614 127
= 12652 1
= 400 1
+ 9135 112
+ 9614 112
= 12655 12656
imp 456 3816
imp 121 12658
spec 214 5 1497
spec 12659 1 12660
= 335 533
imp 12662 89
all 12663
imp 12664 89
= 565 750
imp 12666 89
all 12667
imp 12668 89
+ 534 112
= 12670 400
+ 9135 127
= 12672 400
imp 12673 204
imp 12671 12674
imp 12669 12675
= 4560 2663
imp 12677 89
all 12678
imp 12679 89
+ 2970 127
= 12681 314
* 750 1
+ 12683 266
= 12684 314
imp 12685 204
imp 12682 12686
imp 12680 12687
all 12688
= 4755 2713
imp 12690 89
all 12691
imp 12692 89
+ 4756 266
= 12694 405
* 2663 1
+ 12696 17
= 12697 405
imp 12698 204
imp 12695 12699
imp 12693 12700
all 12701
all 12702
= 565 3287
imp 12704 89
all 12705
imp 12706 89
+ 11633 112
= 12708 513
* 2713 1
+ 12710 17
= 12711 513
imp 12712 204
imp 12709 12713
imp 12707 12714
all 12715
all 12716
all 12717
= 600 1345
= 603 1345
imp 12720 204
imp 12719 12721
imp 599 12722
all 12723
all 12724
all 12725
all 12726
spec 612 266 1497
spec 12727 127 12728
spec 12718 17 12729
spec 12703 112 12730
spec 12689 1 12731
spec 12676 5 12732
mp 12665 12733 1497
mp 604 12734 1497
mp 601 12735 1497
mp 108 12661 12736
= 4560 750
imp 12738 89
all 12739
imp 12740 89
= 12652 400
= 12655 400
imp 12743 456
imp 12742 12744
imp 12741 12745
= 4755 2663
imp 12747 89
all 12748
imp 12749 89
+ 2970 266
= 12751 314
+ 12683 127
= 12753 314
imp 12754 204
imp 12752 12755
imp 12750 12756
all 12757
= 3885 2713
imp 12759 89
all 12760
imp 12761 89
+ 4756 400
= 12763 405
imp 12764 12699
imp 12762 12765
all 12766
all 12767
spec 12718 112 12729
spec 12768 17 12769
spec 12758 5 12770
spec 12746 1 12771
mp 599 12772 1497
mp 601 12773 1497
mp 604 12774 1497
mp 204 12737 12775
subst 2306 5 1 12776 2308
subst 2380 1 5 12777 2382
refl 12273
law 12779
subst 12657 5 1 12778 12780
= 1 12670
refl 603
law 12783
subst 12782 603 266 1497 12784
subst 12654 603 12273 12781 12785
subst 12653 266 12273 12786 1497
mp 12641 12651 12787
mp 12640 1497 12788
intro 12789
gen 12790
mp 12639 1497 12791
intro 12792
dne 12793
mp 37 1497 12794
intro 12795
gen 12796
mp 622 1497 12797
intro 12798
dne 12799
intro 12800
mp 635 1497 1497
intro 12802
intro 12803
mp 637 1497 12804
intro 12805
dne 12806
mp 635 12801 12807
intro 12808
mp 637 1497 12350
intro 12810
dne 12811
mp 630 12809 12812
intro 12813
mp 638 12814 1497
intro 12815
mp 623 1497 1497
intro 12817
intro 12818
mp 625 1497 12819
intro 12820
dne 12821
mp 623 12816 12822
intro 12823
mp 617 1497 1497
intro 12825
intro 12826
mp 625 1497 12827
intro 12828
dne 12829
mp 617 12824 12830
intro 12831
mp 626 12832 1497
intro 12833
intro 12834
gen 12835
gen 12836
gen 12837
gen 12838
mp 644 12637 12839
intro 12840
s 12652
+ 12842 1
= 12843 12652
imp 12844 89
all 12845
imp 12846 89
spec 181 600 1497
+ 12670 1
= 12849 12652
imp 12850 89
all 12851
imp 12852 89
= 12843 12670
imp 12854 89
all 12855
imp 12856 89
+ 11944 266
s 12858
+ 12859 1
+ 11376 127
= 12860 12861
imp 12862 89
all 12863
imp 12864 89
+ 12861 1
= 12866 5
imp 12867 89
all 12868
imp 12869 89
= 12860 5
imp 12871 89
all 12872
imp 12873 89
imp 12870 12874
imp 12865 12875
* 2663 127
+ 12877 400
s 12878
+ 12879 1
= 12880 17
imp 12881 89
all 12882
imp 12883 89
= 12880 5
imp 12885 89
all 12886
imp 12887 89
imp 108 12888
imp 12884 12889
all 12890
s 600
spec 125 12892 1497
spec 12891 603 12893
spec 12876 600 12894
+ 9614 533
+ 12896 1
= 12897 12670
imp 12898 89
all 12899
imp 12900 89
= 12843 12896
imp 12902 89
all 12903
imp 12904 89
+ 11944 750
= 12860 12906
imp 12907 89
all 12908
imp 12909 89
+ 12906 1
= 12911 5
imp 12912 89
all 12913
imp 12914 89
imp 12915 12874
imp 12910 12916
spec 12891 12309 12893
spec 12917 603 12918
+ 9614 425
+ 12920 1
= 12921 12896
imp 12922 89
all 12923
imp 12924 89
= 12843 12920
imp 12926 89
all 12927
imp 12928 89
+ 11944 533
= 12860 12930
imp 12931 89
all 12932
imp 12933 89
+ 12930 1
= 12935 5
imp 12936 89
all 12937
imp 12938 89
imp 12939 12874
imp 12934 12940
+ 426 334
spec 12891 12942 12893
spec 12941 12309 12943
= 12892 12942
= 12842 1
imp 12946 12874
spec 110 12892 1497
spec 12947 12942 12948
= 1 12920
addS 426 112
law 12951
refl 12942
law 12953
subst 12950 12942 12892 12952 12954
mp 12945 12949 12955
mp 12929 12944 12956
+ 9614 1
= 12958 9614
imp 12959 89
all 12960
imp 12961 89
+ 11944 1
= 12963 11944
imp 12964 89
all 12965
imp 12966 89
= 4560 5
imp 12968 89
all 12969
imp 12970 89
+ 11944 5
= 12935 12972
imp 12973 89
all 12974
imp 12975 89
imp 12971 12976
imp 12967 12977
+ 12877 1
= 12979 12877
imp 12980 89
all 12981
imp 12982 89
+ 12877 17
+ 12984 1
+ 12877 5
= 12985 12986
imp 12987 89
all 12988
imp 12989 89
imp 108 12990
imp 12983 12991
all 12992
+ 3999 1
= 12994 112
imp 12995 89
all 12996
imp 12997 89
+ 3999 17
+ 12999 1
= 13000 135
imp 13001 89
all 13002
imp 13003 89
imp 108 13004
imp 12998 13005
all 13006
all 13007
spec 144 426 1497
spec 13008 426 13009
spec 12993 334 13010
spec 12978 425 13011
spec 92 426 1497
mp 12962 13012 13013
mp 599 13014 1497
mp 12925 12957 13015
mp 12905 12919 13016
+ 534 1
= 13018 12670
imp 13019 89
all 13020
imp 13021 89
= 12897 534
imp 13023 89
all 13024
imp 13025 89
= 12911 11376
imp 13027 89
all 13028
imp 13029 89
= 11377 5
imp 13031 89
all 13032
imp 13033 89
imp 13034 12915
imp 13030 13035
+ 12877 2663
+ 13037 1
= 13038 17
imp 13039 89
all 13040
imp 13041 89
= 13038 5
imp 13043 89
all 13044
imp 13045 89
imp 108 13046
imp 13042 13047
all 13048
spec 125 12309 1497
spec 13049 602 13050
spec 13036 603 13051
* 533 168
+ 13053 1
= 13054 534
imp 13055 89
all 13056
imp 13057 89
= 12897 13053
imp 13059 89
all 13060
imp 13061 89
* 750 334
= 12911 13063
imp 13064 89
all 13065
imp 13066 89
+ 13063 1
= 13068 5
imp 13069 89
all 13070
imp 13071 89
imp 13072 12915
imp 13067 13073
spec 13049 12305 13050
spec 13074 602 13075
= 12309 12305
= 12896 1
imp 13078 12915
spec 110 12309 1497
spec 13079 12305 13080
= 1 13053
mulS 425 5
law 13083
refl 12305
law 13085
subst 13082 12305 12309 13084 13086
mp 13077 13081 13087
mp 13062 13076 13088
= 13068 2970
imp 13090 89
all 13091
imp 13092 89
imp 3572 13093
imp 11943 13094
= 3885 2663
imp 13096 89
all 13097
imp 13098 89
= 11390 4756
imp 13100 89
all 13101
imp 13102 89
imp 108 13103
imp 13099 13104
all 13105
= 3898 112
imp 13107 89
all 13108
imp 13109 89
* 2713 17
+ 13111 1
= 13112 148
imp 13113 89
all 13114
imp 13115 89
imp 108 13116
imp 13110 13117
all 13118
all 13119
spec 157 425 1497
spec 13120 425 13121
spec 13106 6 13122
spec 13095 1 13123
mp 11939 13124 11977
mp 186 13125 1497
mp 13058 13089 13126
mp 13026 13052 13127
= 603 603
spec 13020 17 1497
mp 13129 13130 12784
intro 13131
mp 13022 13128 13132
mp 12901 13017 13133
mp 12857 12895 13134
= 603 600
= 12670 1
imp 13137 12870
spec 110 603 1497
spec 13138 600 13139
= 1 12652
refl 600
law 13142
subst 13141 600 266 1497 13143
subst 13137 266 600 13144 1497
mp 13136 13140 13145
mp 12853 13135 13146
mp 12847 12848 13147
intro 13148
imp 204 89
spec 220 5 2096
mp 13150 13151 1497
mp 186 13149 13152
intro 13153
dne 13154
intro 13155
intro 13156
intro 13157
gen 13158
gen 13159
gen 13160
gen 13161
gen 13162
gen 13163
mp 613 12841 13164
intro 13165
mp 506 1497 2229
= 113 0
imp 13168 89
all 13169
imp 13170 89
imp 1117 227
imp 945 13172
spec 1508 17 1509
spec 13173 0 13174
mp 501 13175 1497
imp 12381 1117
spec 110 17 1497
spec 13177 0 13178
mp 507 13179 1497
mp 13171 13176 13180
mp 1302 2421 13181
intro 13182
dne 13183
intro 13184
mp 508 1497 13185
spec 576 1 1497
mp 461 2052 1497
intro 13188
mp 464 2259 13189
intro 13190
mp 467 13187 13191
intro 13192
intro 13193
intro 13194
mp 580 13186 13195
intro 13196
mp 583 13167 13197
intro 13198
intro 13199
intro 13200
intro 13201
intro 13202
intro 13203
gen 13204
gen 13205
gen 13206
gen 13207
mp 595 13166 13208
intro 13209
mp 186 1497 13152
intro 13211
dne 13212
intro 13213
gen 13214
gen 13215
mp 493 13210 13216
intro 13217
imp 97 488
spec 175 0 1497
spec 13219 1 13220
mp 97 13221 7994
gen 13222
mp 489 13218 13223
intro 13224
mp 475 1497 1497
intro 13226
intro 13227
mp 477 1497 13228
intro 13229
dne 13230
mp 472 1497 1497
intro 13232
intro 13233
mp 474 13231 13234
intro 13235
dne 13236
mp 388 13237 1497
mp 392 13238 1497
intro 13239
intro 13240
intro 13241
gen 13242
gen 13243
gen 13244
mp 484 13225 13245
intro 13246
imp 711 290
imp 13248 89
imp 13249 89
imp 246 13250
imp 13251 89
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
all 13256
imp 13257 89
= 7 3482
imp 13259 89
all 13260
imp 13261 89
imp 13262 89
imp 227 13263
imp 13264 89
imp 13265 89
imp 13258 13266
imp 13267 89
spec 371 51 1497
spec 301 5 1497
mp 13258 1497 13270
= 1 3482
refl 232
law 13273
subst 13272 232 5 7801 13274
subst 186 5 232 13275 1497
mp 13262 4920 13276
intro 13277
mp 13265 13271 13278
intro 13279
mp 13268 13269 13280
intro 13281
intro 13282
intro 13283
mp 375 2410 13284
intro 13285
mp 378 2167 13286
intro 13287
intro 13288
gen 13289
gen 13290
mp 384 13247 13291
intro 13292
= 51 239
imp 13294 89
all 13295
imp 13296 89
imp 13297 89
imp 237 13298
imp 13299 89
= 51 258
imp 13301 89
all 13302
imp 13303 89
imp 13304 89
imp 256 13305
imp 13306 89
s 457
+ 13308 1
= 13309 272
imp 13310 89
all 13311
imp 13312 89
+ 277 457
= 51 13314
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
imp 13313 13319
imp 13320 89
imp 13307 13321
imp 250 13322
all 13323
all 13324
imp 13300 89
imp 13325 13326
imp 13327 89
imp 13328 89
imp 13300 13329
imp 13330 89
imp 13331 89
all 13332
imp 13333 89
spec 299 51 1497
s 8515
= 231 13336
imp 13337 89
all 13338
imp 13339 89
* 1 13336
+ 13341 51
= 51 13342
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
imp 13340 13347
imp 13348 89
* 168 51
s 13350
= 7 13351
imp 13352 89
all 13353
imp 13354 89
* 1 13351
+ 13356 5
= 51 13357
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
imp 13355 13362
imp 13363 89
+ 11222 1
* 270 51
s 13366
= 13365 13367
imp 13368 89
all 13369
imp 13370 89
* 1 13367
+ 13372 360
= 51 13373
imp 13374 89
all 13375
imp 13376 89
imp 13377 89
imp 13371 13378
imp 13379 89
imp 13364 13380
imp 250 13381
all 13382
all 13383
imp 13349 89
imp 13384 13385
imp 13386 89
imp 13387 89
imp 13349 13388
imp 13389 89
spec 13332 51 1497
+ 230 0
= 13392 13336
spec 13338 0 1497
= 13392 1
+ 51 51
= 1 13336
= 13336 1
= 1 13396
= 13396 1
+ 51 0
s 13401
= 13402 193
add0 51
law 13404
refl 13402
law 13406
subst 13403 13401 51 13405 13407
addS 51 0
law 13409
subst 13400 13402 230 13408 13410
refl 13396
law 13412
subst 13399 13396 230 13411 13413
= 13336 193
refl 13336
law 13416
subst 13415 8515 51 8530 13417
subst 13398 230 13396 13414 13418
subst 13397 13336 13396 13419 13417
+ 13396 0
add0 13396
law 13422
= 13392 8992
refl 13392
law 13425
subst 13424 230 13396 13414 13426
subst 13395 13421 13396 13423 13427
subst 13395 13396 13336 13420 13428
mp 13393 13394 13429
intro 13430
mp 13340 1497 13431
* 0 13336
+ 13433 51
= 51 13434
spec 13344 0 1497
= 1 13434
= 13434 1
+ 0 51
spec 3 51 1497
= 13434 8987
= 13433 1
* 0 13396
spec 49 13396 1497
= 13433 48
refl 13433
law 13446
subst 13445 13336 13396 13419 13447
subst 13442 13443 0 13444 13448
refl 13434
law 13450
subst 13441 13433 0 13449 13451
subst 13438 13439 51 13440 13452
subst 13437 13434 51 13453 13451
mp 13435 13436 13454
intro 13455
mp 13346 13432 13456
intro 13457
mp 13349 1497 13458
mp 13384 1497 5029
mp 13349 13460 13458
intro 13461
mp 13387 13459 13462
intro 13463
mp 13390 13391 13464
intro 13465
mp 13334 13335 13466
intro 13467
gen 13468
mp 302 13293 13469
intro 13470
= 0 1
imp 13472 89
imp 227 13473
spec 189 0 1497
spec 13474 1 13475
mp 227 13476 1497
mp 13472 13477 2383
intro 13478
mp 192 2288 13479
intro 13480
gen 13481
mp 229 13471 13482
intro 13483
imp 2380 89
spec 209 5 8220
imp 914 456
spec 206 5 1497
spec 13487 1 13488
mp 200 13489 1497
mp 204 13486 13490
spec 10750 1 10751
subst 2380 1 5 1497 2382
mp 104 13492 13493
mp 108 1497 13494
intro 13495
mp 13485 13491 13496
intro 13497
gen 13498
gen 13499
mp 222 13484 13500
intro 13501
spec 5016 1 5017
spec 7988 5 13503
spec 3819 1 3820
mp 108 13505 1497
mp 187 13506 1497
mp 186 13504 13507
mp 204 13508 1497
mp 5002 5003 13509
intro 13510
dne 13511
intro 13512
intro 13513
gen 13514
gen 13515
mp 215 13502 13516
intro 13517
spec 840 1 1497
+ 425 5
= 13520 1
= 1 133
refl 135
law 13523
subst 13522 135 17 1497 13524
subst 6166 17 135 13525 6173
= 13520 128
+ 51 4746
+ 112 193
+ 127 6
= 1 13530
= 13530 1
+ 112 223
+ 127 6515
= 13534 1
+ 51 113
+ 51 4547
= 13537 223
spec 6753 1 6754
refl 13536
law 13540
subst 13538 113 4746 13539 13541
+ 127 223
+ 51 128
= 13543 13544
spec 6765 51 6766
spec 13545 1 13546
subst 13535 13536 13528 13542 13547
= 13530 128
refl 13529
law 13550
subst 13549 193 223 9006 13551
subst 13532 13533 13528 13548 13552
subst 13531 13529 13528 13553 13551
+ 7154 1
+ 6496 5
= 13556 1
+ 6496 1
= 13558 13544
spec 8390 112 8391
spec 13559 1 13560
subst 13557 13536 13528 13542 13561
= 13520 13
refl 335
law 13564
subst 13563 334 7154 7380 13565
subst 13521 13555 13528 13562 13566
subst 13521 13528 13529 13554 13567
subst 13527 193 5 2309 13568
subst 13521 135 17 13526 13569
mp 7983 13519 13570
intro 13571
mp 842 1497 13572
intro 13573
gen 13574
mp 196 2289 13575
intro 13576
dne 13577
mp 7986 1497 13578
intro 13579
= 112 113
= 1 7366
refl 8962
law 13583
subst 13582 8962 17 9379 13584
subst 13581 0 1 2383 13585
subst 12381 25 5 1497 13586
mp 37 1497 13587
intro 13588
dne 13589
mp 7986 1497 13590
intro 13591
mp 192 13580 13592
intro 13593
dne 13594
mp 7986 1497 13595
intro 13596
gen 13597
mp 107 1497 13598
intro 13599
dne 13600
intro 13601
intro 13602
gen 13603
gen 13604
mp 211 13518 13605
intro 13606
= 8 168
imp 13608 89
all 13609
imp 13610 89
imp 490 13611
all 13612
imp 206 13613
all 13614
imp 97 89
imp 13616 1306
all 13617
ind 206
mp 97 1497 7994
intro 13620
dne 13621
intro 13622
gen 13623
mp 13618 13619 13624
= 25 334
imp 13626 89
all 13627
imp 13628 89
imp 2336 564
spec 13630 1 1497
= 565 6
imp 13632 89
all 13633
imp 13634 89
imp 1117 13635
spec 175 17 1497
spec 13636 1 13637
mp 121 13638 1497
subst 3116 193 5 2309 13639
mp 7986 1497 13640
intro 13641
mp 914 13631 13642
mp 456 2030 13643
subst 2588 193 5 2309 13644
mp 13629 1497 13645
intro 13646
gen 13647
mp 196 2289 13648
intro 13649
dne 13650
mp 13611 1497 13651
intro 13652
spec 97 6 1497
subst 1263 0 1 2383 13654
mp 13611 1497 13655
intro 13656
mp 192 13653 13657
intro 13658
dne 13659
intro 13660
gen 13661
intro 13662
gen 13663
mp 13615 13625 13664
mp 207 13607 13665
intro 13666
= 193 0
imp 13668 89
= 6 193
imp 13670 89
all 13671
imp 13672 89
imp 13669 13673
imp 198 13674
all 13675
imp 307 89
= 0 193
imp 13678 89
all 13679
imp 13680 89
imp 13677 13681
ind 198
mp 307 1497 2165
intro 13684
dne 13685
intro 13686
mp 13682 13683 13687
= 193 193
spec 13671 1 1497
refl 193
law 13691
mp 13689 13690 13692
intro 13693
intro 13694
intro 13695
gen 13696
mp 13676 13688 13697
mp 199 13667 13698
intro 13699
mp 186 13504 1497
spec 110 1 1497
spec 109 5 13702
subst 2306 5 1 1497 2308
mp 2380 13703 13704
mp 204 13701 13705
mp 5002 5003 13706
intro 13707
intro 13708
gen 13709
gen 13710
mp 190 13700 13711
intro 13712
nz 1
law 13714
+ 5 193
= 13716 8960
+ 1 6
= 13718 8992
imp 13719 1254
+ 1 168
= 13721 13
= 168 5
imp 13722 13723
all 13724
spec 46 193 1497
spec 13725 0 13726
spec 13720 5 13727
+ 17 6
= 13729 1
= 1 8962
refl 8960
law 13732
subst 13731 8960 5 8966 13733
subst 8938 5 8960 13734 1497
+ 17 6515
= 13736 1
+ 17 223
= 13738 8948
spec 6607 51 6608
spec 13739 1 13740
subst 13737 7843 8935 8946 13741
= 13729 25
refl 13716
law 13744
subst 13743 193 223 9006 13745
subst 13730 7842 8935 13742 13746
subst 13730 8935 7 8981 13747
subst 13730 7 8960 13735 13748
mp 13717 13728 13749
mp 13668 13715 13750
mp 89 1497 13751
intro 13752
gen 13753
mp 179 1497 13754
intro 13755
dne 13756
intro 13757
gen 13758
mp 182 13713 13759
intro 13760
spec 10859 1 1497
+ 334 5
= 13763 193
= 1 135
refl 25
law 13766
subst 13765 25 5 1497 13767
subst 2306 5 25 13768 2308
= 13763 1
+ 51 42
s 25
s 135
= 1 13773
= 13773 1
+ 42 51
+ 5 112
+ 13777 51
= 13778 1
+ 1 8939
spec 7844 17 7846
+ 1 8957
+ 5 7362
= 13783 8
refl 13782
law 13785
subst 13784 8957 8939 9374 13786
+ 13777 1
= 13788 6605
spec 22 17 6295
spec 13789 51 13790
subst 13779 13782 13780 13787 13791
subst 13779 13780 13771 13781 13792
s 42
= 1 13778
+ 42 0
s 13796
+ 13777 0
s 13798
= 13799 193
add0 42
law 13801
refl 13797
law 13803
subst 13800 13796 42 13802 13804
addS 42 0
law 13806
subst 13779 13797 13794 13805 13807
refl 13776
law 13809
subst 13795 13776 13794 13808 13810
= 13773 193
spec 4747 1 4748
refl 13772
law 13814
subst 13812 25 42 13813 13815
subst 13775 13794 13776 13811 13816
subst 13775 13776 13771 13793 13817
subst 13774 13772 13771 13818 13815
+ 7154 5
= 13820 1
+ 51 135
= 13822 223
refl 8948
law 13824
subst 13823 25 42 13813 13825
= 13555 13536
spec 8390 17 8391
spec 13827 1 13828
subst 13821 8948 13771 13826 13829
= 13763 13
refl 169
law 13832
subst 13831 168 8939 9389 13833
subst 13770 8947 13771 13830 13834
subst 13770 13771 13772 13819 13835
subst 13764 25 5 13769 13836
mp 170 13762 13837
intro 13838
mp 10861 1497 13839
intro 13840
gen 13841
mp 107 1497 13842
intro 13843
dne 13844
intro 13845
gen 13846
gen 13847
mp 176 13761 13848
intro 13849
spec 130 1 1497
+ 113 5
= 13852 18
= 7078 113
= 4547 112
imp 13854 13855
= 4404 8
= 4403 5
imp 13857 13858
all 13859
spec 40 113 1497
spec 13860 17 13861
spec 13856 5 13862
+ 4547 17
= 13864 1
+ 1 13777
+ 133 5
= 1 13867
= 13867 1
+ 17 127
+ 13870 5
= 13871 1
+ 5 4746
spec 32 112 6623
+ 17 4547
= 13875 25
refl 6605
law 13877
subst 13876 113 4746 13539 13878
+ 13870 1
+ 17 128
= 13880 13881
spec 6252 112 6253
spec 13882 1 13883
subst 13872 6605 13873 13879 13884
subst 13872 13873 13866 13874 13885
= 13867 13
spec 6753 5 6754
refl 159
law 13889
subst 13887 135 13777 13888 13890
subst 13869 13788 13866 13886 13891
subst 13868 159 13866 13892 13890
+ 4746 5
+ 5 127
+ 13895 17
= 13896 1
+ 1 135
+ 5 133
= 13899 8
refl 13898
law 13901
subst 13900 135 13777 13888 13902
+ 13895 1
= 13904 6774
spec 22 112 6295
spec 13905 5 13906
subst 13897 13898 13866 13903 13907
= 13864 42
refl 13852
law 13910
subst 13909 113 4746 13539 13911
subst 13865 13894 13866 13908 13912
subst 13865 13866 159 13893 13913
subst 13865 159 18 1497 13914
mp 13853 13863 13915
mp 114 13851 13916
intro 13917
mp 132 1497 13918
intro 13919
gen 13920
mp 162 1497 13921
intro 13922
dne 13923
intro 13924
gen 13925
gen 13926
gen 13927
mp 167 13850 13928
intro 13929
= 11292 146
imp 13931 89
all 13932
imp 13933 89
= 11304 11148
imp 13935 89
all 13936
imp 13937 89
+ 360 6860
+ 11148 13939
= 13940 146
spec 13936 13939 1497
+ 3305 64
+ 11166 13943
= 13944 800
= 1 6135
refl 1037
law 13947
subst 13946 1037 127 1497 13948
subst 5663 127 1037 13949 5665
* 6135 5
+ 3305 13951
+ 11166 13952
* 6135 1
= 13953 13954
= 1 4547
refl 113
law 13957
subst 13956 113 17 1497 13958
subst 6166 17 113 13959 6173
= 13953 1
+ 360 1219
+ 6179 13962
+ 64 13963
* 1037 113
* 6135 4547
= 1 13966
= 13966 1
+ 5 266
* 13969 4746
+ 17 400
* 13971 13895
= 13972 1
+ 64 360
+ 6179 1219
+ 13974 13975
+ 1307 3305
+ 693 3189
+ 13977 13978
= 13979 1
+ 360 13975
+ 64 13981
+ 3305 13978
+ 1307 13983
= 13984 7029
+ 3305 6222
+ 693 8375
= 13986 13987
spec 9433 6179 9434
spec 13988 1219 13989
refl 13982
law 13991
subst 13985 13981 13963 13990 13992
+ 13977 1
+ 1307 8375
= 13994 13995
spec 7145 360 7146
spec 13996 13975 13997
subst 13980 13982 13964 13993 13998
* 5 4746
* 266 4746
+ 14000 14001
* 17 13895
* 400 13895
+ 14003 14004
= 14005 1
+ 13974 14001
+ 13977 14004
= 14008 13994
= 14004 1
+ 6512 11148
+ 6833 11166
= 14012 1
+ 6179 11148
+ 693 11166
= 14015 6222
spec 6840 112 6841
refl 14014
law 14018
subst 14016 11148 1219 14017 14019
+ 1 11166
= 14012 14021
refl 14011
law 14023
subst 14022 6512 6179 6842 14024
subst 14013 14014 13975 14020 14025
* 400 8
+ 6833 6839
= 14027 14028
* 314 8
* 314 5
+ 14031 9577
= 14030 14032
all 14033
spec 74 266 1497
spec 14034 1 14035
spec 14029 112 14036
subst 14010 14011 13975 14026 14037
refl 14007
law 14039
subst 14009 14001 13975 14038 14040
+ 1 14004
= 14005 14042
= 14003 1
+ 59 360
+ 69 3305
= 14046 9253
refl 14045
law 14048
subst 14047 59 64 8435 14049
spec 6364 1 6365
spec 72 112 14051
subst 14044 14045 13974 14050 14052
refl 14002
law 14054
subst 14043 14000 13974 14053 14055
subst 14006 14007 13976 14041 14056
* 13971 1
+ 70 6839
= 14058 14059
* 135 1
+ 884 59
= 14061 14062
all 14063
spec 80 5 1497
spec 14064 266 14065
spec 14060 4746 14066
subst 13973 14002 13976 14057 14067
subst 13973 13976 13964 13999 14068
* 13969 113
* 13971 4547
= 14071 14058
refl 14070
law 14073
subst 14072 113 4746 13539 14074
* 1 4547
= 13966 14076
spec 6458 5 6459
refl 13965
law 14079
subst 14077 1037 13969 14078 14080
subst 13968 14070 13970 14075 14081
subst 13968 13970 13964 14069 14082
subst 13967 13965 13964 14083 14080
+ 6179 360
+ 64 14085
+ 1219 14086
+ 693 3305
+ 1307 14088
+ 3189 14089
= 14090 1
+ 1219 14085
+ 64 14092
+ 3189 14088
+ 1307 14094
= 14095 7029
= 14094 1
+ 1219 360
+ 6179 14098
+ 3189 3305
+ 693 14100
= 14101 6222
+ 3189 1
+ 1 3189
= 14103 14104
spec 15 1219 1497
spec 14105 360 14106
refl 14099
law 14108
subst 14102 14098 13962 14107 14109
+ 3189 6222
+ 693 14103
= 14111 14112
+ 3219 8
+ 3219 1
+ 5 14115
= 14114 14116
all 14117
spec 34 1219 1497
spec 14118 6179 14119
spec 14113 360 14120
subst 14097 14099 13963 14110 14121
refl 14093
law 14123
subst 14096 14092 13963 14122 14124
+ 3189 7029
+ 1307 14103
= 14126 14127
spec 14118 64 14119
spec 14128 14085 14129
subst 14091 14093 13964 14125 14130
* 1037 1
+ 360 14132
+ 1219 14133
+ 3189 13952
= 14135 14103
= 13952 1
+ 64 6179
+ 360 14138
+ 1307 693
+ 3305 14140
= 14141 1
+ 360 6179
+ 64 14143
+ 3305 693
+ 1307 14145
= 14146 7029
spec 9254 6179 9255
refl 14144
law 14149
subst 14147 14143 14085 14148 14150
+ 3305 7029
= 14152 13995
spec 9433 64 9434
spec 14153 6179 14154
subst 14142 14144 14086 14151 14155
= 13952 8375
= 13951 1
* 13969 1
* 13971 5
= 14160 1
+ 59 6512
+ 69 6833
= 14163 1
+ 64 6512
+ 1307 6833
= 14166 7029
refl 14165
law 14168
subst 14167 6512 6179 6842 14169
= 14163 6846
refl 14162
law 14172
subst 14171 59 64 8435 14173
subst 14164 14165 14138 14170 14174
spec 14060 1 14066
subst 14161 14162 14138 14175 14176
= 13951 64
refl 14132
law 14179
subst 14178 1037 13969 14078 14180
subst 14158 14159 14138 14177 14181
refl 14133
law 14183
subst 14157 14132 14138 14182 14184
subst 14137 14139 14086 14156 14185
refl 14134
law 14187
subst 14136 14133 14086 14186 14188
+ 1 13952
= 13953 14190
+ 11148 14133
refl 14192
law 14193
subst 14191 11148 1219 14017 14194
subst 13961 14134 14087 14189 14195
subst 13961 14087 13964 14131 14196
subst 13961 13964 13965 14084 14197
subst 13955 113 17 13960 14198
subst 13945 1037 127 13950 14199
mp 13941 13942 14200
intro 14201
mp 13938 1497 14202
intro 14203
gen 14204
mp 116 1497 14205
intro 14206
dne 14207
mp 13934 1497 14208
intro 14209
gen 14210
mp 131 1497 14211
intro 14212
dne 14213
intro 14214
intro 14215
gen 14216
gen 14217
gen 14218
gen 14219
mp 158 13930 14220
intro 14221
+ 266 112
+ 14223 1
= 14224 133
imp 14225 89
all 14226
imp 14227 89
+ 400 127
+ 14229 1
= 14230 14223
imp 14231 89
all 14232
imp 14233 89
+ 14223 8
= 14235 133
spec 14232 8 1497
+ 14229 18
= 14238 4746
+ 6135 1
= 14238 14240
= 14238 1
+ 112 266
+ 5 14243
+ 1 14244
+ 1037 113
+ 6135 4547
= 1 14247
= 14247 1
+ 13969 4746
+ 13971 13895
= 14251 1
+ 1 14243
+ 5 14253
spec 32 14243 6623
+ 266 4746
+ 5 14256
+ 400 13895
+ 17 14258
= 14259 25
= 14258 1
+ 1 14223
+ 5 14229
= 14263 8
spec 6458 112 6459
refl 14262
law 14266
subst 14264 14223 14243 14265 14267
+ 400 8
+ 5 1629
= 14269 14270
+ 314 8
+ 5 1773
= 14272 14273
all 14274
spec 34 266 1497
spec 14275 1 14276
spec 14271 112 14277
subst 14261 14262 14253 14268 14278
refl 14257
law 14280
subst 14260 14256 14253 14279 14281
+ 13971 1
+ 17 1629
= 14283 14284
spec 6252 266 6253
spec 14285 4746 14286
subst 14252 14257 14254 14282 14287
subst 14252 14254 14245 14255 14288
+ 13969 113
+ 13971 4547
= 14291 14283
refl 14290
law 14293
subst 14292 113 4746 13539 14294
+ 1 4547
= 14247 14296
refl 14246
law 14298
subst 14297 1037 13969 14078 14299
subst 14249 14290 14250 14295 14300
subst 14249 14250 14245 14289 14301
subst 14248 14246 14245 14302 14299
+ 14243 13
+ 127 400
+ 14305 6305
= 14306 1
+ 1 13969
+ 112 14308
+ 5 13971
+ 127 14310
= 14311 1
+ 112 13969
+ 1 14313
+ 127 13971
+ 5 14315
= 14316 8
+ 127 25
= 14318 13881
spec 6765 5 6766
spec 14319 266 14320
refl 14314
law 14322
subst 14317 14313 14244 14321 14323
spec 6775 13969 6776
subst 14312 14314 14245 14324 14325
+ 266 13
+ 112 14327
+ 400 6305
+ 127 14329
= 14330 128
= 14329 1
+ 1 1037
+ 5 6135
= 14334 8
refl 14333
law 14336
subst 14335 1037 13969 14078 14337
spec 14271 5 14277
subst 14332 14333 14308 14338 14339
refl 14328
law 14341
subst 14331 14327 14308 14340 14342
+ 14305 1
+ 127 1629
= 14344 14345
+ 1037 1
= 14347 6762
all 14348
spec 23 112 1497
spec 14349 266 14350
spec 14346 13 14351
subst 14307 14328 14309 14343 14352
subst 14307 14309 14245 14326 14353
+ 14243 8
+ 14305 18
= 14356 14344
refl 14355
law 14358
subst 14357 8 13 6565 14359
+ 1 18
= 14238 14361
refl 14235
law 14363
subst 14362 14223 14243 14265 14364
subst 14242 14355 14304 14360 14365
subst 14242 14304 14245 14354 14366
subst 14242 14245 14246 14303 14367
subst 14241 113 17 13960 14368
subst 14239 1037 127 13950 14369
mp 14236 14237 14370
intro 14371
mp 14234 1497 14372
intro 14373
gen 14374
mp 116 1497 14375
intro 14376
dne 14377
mp 14228 1497 14378
intro 14379
gen 14380
mp 131 1497 14381
intro 14382
dne 14383
intro 14384
intro 14385
gen 14386
gen 14387
gen 14388
gen 14389
mp 145 14222 14390
intro 14391
= 6773 17
spec 10773 8 1497
+ 266 18
= 14395 1
= 14395 13
= 1 4403
subst 14398 4547 112 1497 4554
subst 2025 112 4547 14399 2027
+ 1 13895
+ 4403 5
= 1 14402
= 14402 1
+ 4743 5
= 14405 1
+ 5 6299
spec 32 127 6623
+ 17 1037
= 14409 25
spec 6530 1 6531
refl 6774
law 14412
subst 14410 128 6299 14411 14413
+ 4743 1
+ 17 1380
= 14415 14416
spec 6252 127 6253
spec 14417 1 14418
subst 14406 6774 14407 14414 14419
subst 14406 14407 14401 14408 14420
= 14402 13
spec 6530 5 6531
refl 7078
law 14424
subst 14422 4547 13895 14423 14425
subst 14404 13904 14401 14421 14426
subst 14403 7078 14401 14427 14425
+ 127 13
+ 266 6305
= 14430 1
+ 5 4403
= 14432 8
refl 14296
law 14434
subst 14433 4547 13895 14423 14435
all 14271
spec 34 127 1497
spec 14437 1 14438
spec 6764 5 14439
subst 14431 14296 14401 14436 14440
= 14395 1380
refl 6773
law 14443
subst 14442 8 13 6565 14444
subst 14396 14429 14401 14441 14445
subst 14396 14401 7078 14428 14446
subst 14397 4547 112 14400 14447
subst 14396 113 17 13960 14448
mp 14393 14394 14449
intro 14450
mp 10775 1497 14451
intro 14452
gen 14453
mp 116 1497 14454
intro 14455
dne 14456
mp 5807 1497 14457
intro 14458
gen 14459
mp 116 1497 14460
intro 14461
dne 14462
intro 14463
intro 14464
gen 14465
gen 14466
gen 14467
mp 126 14392 14468
intro 14469
= 8960 1
spec 106 0 1497
= 8962 1
subst 14473 5 1 1497 8966
mp 14471 14472 14474
intro 14475
intro 14476
gen 14477
gen 14478
mp 111 14470 14479
intro 14480
= 8987 193
spec 100 51 1497
= 1 6
subst 14484 193 223 9006 13692
subst 8991 223 193 14485 8989
mp 14482 14483 14486
intro 14487
gen 14488
mp 103 14481 14489
intro 14490
spec 95 1 1497
spec 3 1 1497
mp 3 14492 14493
intro 14494
gen 14495
mp 98 14491 14496
intro 14497
= 8992 1
spec 90 0 1497
mp 14499 14500 8996
intro 14501
gen 14502
mp 93 14498 14503
intro 14504
* 69 193
* 5 193
* 17 14507
= 14506 14508
imp 84 14509
all 14510
* 59 0
* 1 0
* 5 14513
= 14512 14514
ind 84
* 69 0
= 14517 1
* 5 0
* 17 0
= 14520 70
= 1 14519
mul0 1
law 14523
refl 14513
law 14525
subst 14522 14513 0 14524 14526
refl 14519
law 14528
subst 14521 0 14513 14527 14529
= 1 14520
mul0 5
law 14532
subst 14531 14519 0 14533 14529
subst 13472 14519 14514 14530 14534
mul0 59
law 14536
subst 14518 0 14514 14535 14537
mp 14515 14516 14538
* 934 6
= 14540 1
+ 82 69
* 934 5
+ 14543 934
= 14544 1
+ 83 69
+ 9685 934
= 14547 1
+ 59 5
* 17 14549
+ 69 17
* 112 14551
= 14552 884
* 17 6
= 1 14554
mulS 5 1
law 14556
refl 14507
law 14558
subst 14555 14507 14549 14557 14559
refl 14550
law 14561
subst 14553 14549 14507 14560 14562
= 1 14552
+ 69 1
* 112 14565
+ 9685 884
= 14566 14567
spec 7213 59 7214
spec 14568 5 14569
subst 14564 14550 14546 14570 14562
subst 14548 14550 14508 14563 14571
= 14544 8740
refl 14542
law 14574
subst 14573 82 83 1497 14575
subst 14545 14546 14508 14572 14576
mulS 69 1
law 14578
subst 14541 14542 14508 14577 14579
intro 14580
gen 14581
mp 14511 14539 14582
gen 14583
gen 14584
mp 87 14505 14585
intro 14586
+ 112 17
* 14588 5
= 14589 1
* 1 18
* 5 14588
= 14592 1
+ 8343 64
+ 360 1307
= 14595 1
+ 70 64
+ 148 1307
= 14598 11058
spec 66 1 1497
spec 65 5 14600
refl 14597
law 14602
subst 14599 64 59 14601 14603
+ 1 1307
= 14595 14605
spec 65 17 14600
refl 14594
law 14608
subst 14606 8343 70 14607 14609
subst 14596 14597 77 14604 14610
* 5 113
+ 360 59
= 14612 14613
spec 73 17 6401
spec 14614 5 14615
subst 14593 14594 77 14611 14616
* 14588 1
* 1 14588
= 14618 14619
spec 66 18 1497
spec 14620 1 14621
subst 14590 14591 77 14617 14622
gen 14623
gen 14624
gen 14625
mp 81 14587 14626
intro 14627
* 17 13716
* 17 193
+ 69 14630
= 14629 14631
imp 72 14632
all 14633
* 5 8992
+ 59 14519
= 14635 14636
ind 72
* 17 8960
= 14639 1
= 69 1
+ 59 0
+ 69 0
= 14643 14565
refl 14642
law 14645
subst 14644 0 14519 14534 14646
= 1 14643
add0 59
law 14649
subst 14648 14642 59 14650 14646
subst 14641 14642 14636 14647 14651
= 14639 70
refl 14635
law 14654
subst 14653 8992 1 8996 14655
subst 14640 59 14636 14652 14656
mp 14637 14638 14657
* 112 13729
= 14659 1
* 17 9
s 18
* 112 14662
= 14663 1
+ 68 17
* 112 18
+ 14666 112
= 14667 1
+ 71 17
+ 934 148
+ 14670 112
= 14671 1
+ 70 17
+ 69 14673
+ 148 112
+ 934 14675
+ 934 1
= 14676 14677
* 112 6
= 1 14679
mulS 17 1
law 14681
refl 14630
law 14683
subst 14680 14630 14673 14682 14684
refl 14674
law 14686
subst 14678 14673 14630 14685 14687
+ 14670 1
+ 934 11058
= 14689 14690
+ 6984 5
+ 14692 1
+ 6984 8
= 14693 14694
all 14695
spec 23 69 1497
spec 14696 70 14697
spec 14691 17 14698
subst 14672 14674 14631 14688 14699
= 14667 4746
refl 14665
law 14702
subst 14701 68 71 1497 14703
subst 14668 14669 14631 14700 14704
mulS 17 8
law 14706
subst 14664 14665 14631 14705 14707
= 14659 884
addS 5 1
law 14710
refl 14629
law 14712
subst 14709 13716 9 14711 14713
subst 14660 14661 14631 14708 14714
intro 14715
gen 14716
mp 14634 14658 14717
gen 14718
gen 14719
mp 75 14628 14720
intro 14721
= 14507 12053
imp 65 14723
all 14724
= 14513 48
ind 65
= 14519 1
* 0 5
= 1 14729
spec 49 1 1497
refl 48
law 14732
subst 14730 48 0 14731 14733
subst 14728 0 48 14734 14524
mp 14726 14727 14735
= 14554 1
= 14551 1
+ 64 5
* 6 17
= 1 14740
spec 62 1 1497
spec 61 5 14742
refl 12053
law 14744
subst 14741 12053 14739 14743 14745
= 14551 42
refl 14549
law 14748
subst 14747 59 64 1497 14749
subst 14738 14739 12053 14746 14750
subst 14737 14549 12053 14751 14557
intro 14752
gen 14753
mp 14725 14736 14754
gen 14755
mp 67 14722 14756
intro 14757
* 6 193
+ 14507 193
= 14759 14760
imp 61 14761
all 14762
+ 14513 0
= 12194 14764
ind 61
= 12198 1
+ 14519 0
= 1 14768
add0 14513
law 14770
refl 14764
law 14772
subst 14769 14764 14513 14771 14773
subst 13472 14513 14764 14774 14527
subst 14767 0 14764 14775 12202
mp 14765 14766 14776
* 168 6
= 14778 1
+ 9218 168
= 14780 1
+ 60 6
+ 69 5
+ 14783 168
= 14784 1
+ 60 5
s 14786
+ 14783 17
s 14788
= 14789 1
+ 14549 1
s 14791
+ 14551 5
s 14793
= 14794 1
+ 14549 193
+ 14551 6
= 14797 13718
refl 14796
law 14799
subst 14798 14549 14507 14560 14800
= 1 14797
addS 14549 1
law 14803
subst 14802 14796 14792 14804 14800
subst 14795 14796 14760 14801 14805
= 14789 193
+ 14783 1
+ 14565 5
= 14808 14809
+ 1020 1
+ 14677 5
= 14811 14812
all 14813
spec 29 59 1497
spec 14814 1 14815
spec 14810 5 14816
refl 14787
law 14818
subst 14807 14786 14791 14817 14819
subst 14790 14792 14760 14806 14820
addS 60 5
law 14822
subst 14785 14787 14760 14821 14823
= 14780 13721
subst 14825 58 60 1497 12321
subst 14781 14782 14760 14824 14826
mulS 6 1
law 14828
subst 14779 12319 14760 14827 14829
intro 14830
gen 14831
mp 14763 14777 14832
gen 14833
mp 63 14758 14834
intro 14835
* 51 193
= 14837 193
imp 56 14838
all 14839
* 51 0
= 14841 0
ind 56
mul0 51
law 14844
mp 14842 14843 14845
* 51 6
= 14847 1
+ 55 51
+ 232 51
= 14850 1
+ 55 0
s 14852
+ 232 0
s 14854
= 14855 1
subst 11048 55 1 1497 11050
= 14855 193
add0 55
law 14859
refl 14853
law 14861
subst 14858 14852 55 14860 14862
subst 14856 11041 193 14857 14863
addS 55 0
law 14865
subst 14851 14853 193 14864 14866
mulS 51 1
law 14868
subst 14848 14849 193 14867 14869
intro 14870
gen 14871
mp 14840 14846 14872
mp 57 14836 14873
intro 14874
= 6347 1
+ 14513 1
+ 14519 5
= 14878 1
= 14878 13
refl 14877
law 14881
subst 14880 14513 0 14524 14882
subst 14879 2 1 14493 14883
mulS 1 0
law 14885
subst 14876 14877 1 14884 14886
gen 14887
mp 54 14875 14888
intro 14889
* 0 193
= 14891 0
imp 49 14892
all 14893
* 0 0
= 14895 0
ind 49
mul0 0
law 14898
mp 14896 14897 14899
* 0 6
= 14901 1
+ 48 0
+ 14729 0
= 14904 1
add0 48
law 14906
subst 14905 48 0 1497 14907
mulS 0 1
law 14909
subst 14902 14903 0 14908 14910
intro 14911
gen 14912
mp 14894 14900 14913
mp 50 14890 14914
intro 14915
= 113 25
imp 14917 12640
= 128 8
= 127 5
imp 14919 14920
all 14921
spec 40 17 1497
spec 14922 5 14923
spec 14918 1 14924
= 135 1
= 13777 1
spec 14 5 8988
subst 14927 13 8 14928 1497
subst 14926 42 8 14929 13813
mp 36 14925 14930
intro 14931
gen 14932
gen 14933
gen 14934
mp 47 14916 14935
intro 14936
+ 17 193
= 14938 13716
imp 14939 37
imp 38 14940
all 14941
= 8960 8992
imp 14943 104
ind 38
subst 14473 8992 1 8996 1497
subst 3816 8960 1 14946 13734
intro 14947
mp 14944 14945 14948
= 13772 9
inj 25 8
law 14951
+ 112 6
= 14953 1
subst 14954 13716 9 14711 1497
= 1 14953
addS 17 1
law 14957
refl 14938
law 14959
subst 14956 14938 13772 14958 14960
subst 13775 14938 9 14955 14961
mp 14950 14952 14962
mp 36 1497 14963
intro 14964
intro 14965
gen 14966
mp 14942 14949 14967
gen 14968
gen 14969
mp 41 14937 14970
intro 14971
+ 112 18
= 14973 1
+ 14588 5
= 14975 1
+ 6305 1
+ 17 112
+ 14978 1
= 14979 7056
spec 6252 17 6253
spec 14980 1 14981
= 14975 13
spec 4747 5 4748
refl 19
law 14985
subst 14983 18 6305 14984 14986
subst 14976 14977 31 14982 14987
= 1 14975
+ 14588 1
= 14990 7055
spec 7080 5 7081
spec 14991 1 14992
subst 14989 19 20 14993 14986
subst 14974 19 31 14988 14994
gen 14995
gen 14996
gen 14997
mp 35 14972 14998
intro 14999
+ 17 13
+ 135 17
= 1 15002
spec 7080 1 7081
spec 6251 5 15004
refl 26
law 15006
subst 15003 26 15001 15005 15007
= 14973 113
refl 20
law 15010
subst 15009 8 13 6565 15011
subst 14974 15001 26 15008 15012
subst 14976 20 26 15013 14993
gen 15014
gen 15015
gen 15016
mp 30 15000 15017
intro 15018
+ 18 193
+ 17 13716
= 15020 15021
imp 21 15022
all 15023
+ 8 0
+ 5 8992
= 15025 15026
ind 21
+ 18 0
= 15029 1
= 18 25
= 1 8960
refl 8992
law 15033
subst 15032 8992 1 8996 15034
refl 8
law 15036
subst 15031 1 8992 15035 15037
add0 8
law 15039
subst 15030 8 15026 15038 15040
mp 15027 15028 15041
+ 14588 6
= 15043 1
s 19
s 14975
= 15046 1
s 20
s 14973
= 15049 1
+ 17 9
+ 112 14662
= 15052 113
= 1 13729
subst 15054 13716 9 14711 13745
refl 15051
law 15056
subst 15053 9 13716 15055 15057
= 1 15052
addS 17 8
law 15060
subst 15059 15051 15048 15061 15057
subst 15050 15051 15021 15058 15062
= 15046 193
refl 15045
law 15065
subst 15064 19 20 1497 15066
subst 15047 15048 15021 15063 15067
addS 18 1
law 15069
subst 15044 15045 15021 15068 15070
intro 15071
gen 15072
mp 15024 15042 15073
gen 15074
gen 15075
mp 24 15019 15076
intro 15077
= 13716 8930
imp 14 15079
all 15080
= 8992 2
ind 14
+ 0 5
= 1 15084
refl 2
law 15086
subst 15085 2 1 14493 15087
subst 14471 1 2 15088 8996
mp 15082 15083 15089
= 14662 1
s 13
= 1 8933
spec 11 1 1497
spec 10 5 15094
subst 15093 8930 15092 15095 9008
= 14662 193
refl 9
law 15098
subst 15097 8 13 1497 15099
subst 15091 15092 8930 15096 15100
subst 13730 9 8930 15101 14711
intro 15102
gen 15103
mp 15081 15090 15104
gen 15105
mp 16 15078 15106
intro 15107
+ 6 193
s 13716
= 15109 15110
imp 10 15111
all 15112
+ 193 0
= 15114 8993
ind 10
+ 6 0
= 15117 1
subst 13670 1 8992 15035 13692
add0 193
law 15120
subst 15118 193 8993 15119 15121
mp 15115 15116 15122
+ 168 6
= 15124 1
s 7
s 8936
= 15127 1
s 9
s 14662
= 15130 193
refl 15129
law 15132
subst 15131 9 13716 15055 15133
= 15127 193
refl 15126
law 15136
subst 15135 7 9 1497 15137
subst 15128 15129 15110 15134 15138
addS 6 1
law 15140
subst 15125 15126 15110 15139 15141
intro 15142
gen 15143
mp 15113 15123 15144
gen 15145
mp 12 15108 15146
intro 15147
+ 0 193
= 15149 193
imp 3 15150
all 15151
+ 0 0
= 15153 0
ind 3
add0 0
law 15156
mp 15154 15155 15157
+ 0 6
= 15159 1
s 2
s 15084
= 15162 193
refl 15161
law 15164
subst 15163 2 1 1497 15165
addS 0 1
law 15167
subst 15160 15161 193 15166 15168
intro 15169
gen 15170
mp 15152 15158 15171
mp 4 15148 15172"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 6
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 6 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 7 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((∀ n3 : Nat, (((n1 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((Nat.succ n3) = n2) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((∃ n3 : Nat, ((n1 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → (∃ n3 : Nat, (∃ n4 : Nat, (((Nat.succ n3) = n2) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (∃ n5 : Nat, ((n1 + n5) = (n4 * n0))))))))))))))) :=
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
