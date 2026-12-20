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
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 10 3
imp 9 11
v n3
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
s 10
= 30 13
* 4 10
s 32
= 21 33
imp 34 6
all 35
imp 36 6
v n2
* 1 33
+ 39 4
= 38 40
imp 41 6
all 42
imp 43 6
imp 44 6
imp 37 45
imp 46 6
s 38
+ 48 1
v n6
= 49 50
imp 51 6
all 52
imp 53 6
+ 30 1
* 48 13
s 56
= 55 57
imp 58 6
all 59
imp 60 6
* 1 57
+ 62 10
= 0 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 61 68
imp 69 6
v n10
* 10 71
s 72
+ 73 1
s 48
* 75 13
s 76
= 74 77
imp 78 6
all 79
imp 80 6
* 1 77
+ 82 72
= 0 83
imp 84 6
all 85
imp 86 6
imp 87 6
imp 81 88
imp 89 6
imp 70 90
imp 54 91
all 92
all 93
s 13
+ 95 1
s 0
* 97 10
s 98
= 96 99
imp 100 6
all 101
imp 102 6
* 1 99
+ 104 13
= 38 105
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
imp 47 116
imp 117 6
imp 118 6
all 119
imp 120 6
imp 121 6
all 122
imp 123 6
v n5
= 55 125
imp 126 6
all 127
imp 128 6
+ 125 1
* 10 50
= 130 131
imp 132 6
all 133
imp 134 6
imp 135 6
imp 129 136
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
imp 29 150
imp 25 151
imp 152 6
imp 19 153
imp 154 6
imp 155 6
imp 12 156
imp 157 6
= 1 3
imp 9 159
imp 18 159
= 30 38
imp 162 142
imp 163 6
imp 164 6
all 165
imp 166 6
imp 167 6
all 168
imp 169 6
imp 29 170
imp 25 171
imp 172 6
imp 161 173
imp 174 6
imp 175 6
imp 160 176
imp 177 6
= 10 1
imp 178 179
imp 158 180
all 181
all 182
all 183
all 184"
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
* 51 5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 1 226
+ 231 51
= 17 232
imp 233 89
all 234
imp 235 89
imp 236 89
imp 230 237
imp 238 89
= 169 0
imp 240 89
all 241
imp 242 89
* 168 112
s 244
= 7 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 5
= 127 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
v n5
* 5 259
s 260
+ 261 1
s 168
* 263 112
s 264
= 262 265
imp 266 89
all 267
imp 268 89
* 1 265
+ 270 260
= 127 271
imp 272 89
all 273
imp 274 89
imp 275 89
imp 269 276
imp 277 89
imp 258 278
imp 243 279
all 280
all 281
imp 239 89
imp 282 283
imp 284 89
imp 285 89
imp 239 286
imp 287 89
imp 288 89
all 289
imp 290 89
imp 291 89
all 292
imp 293 89
all 294
+ 51 1
= 296 6
imp 297 89
all 298
imp 299 89
all 300
= 296 17
imp 302 89
all 303
imp 304 89
= 296 5
imp 306 89
all 307
imp 308 89
= 296 69
imp 310 89
all 311
imp 312 89
imp 309 313
imp 305 314
all 315
all 316
* 112 1
= 318 17
imp 319 89
all 320
imp 321 89
= 318 69
imp 323 89
all 324
imp 325 89
imp 322 326
all 327
all 328
all 329
imp 173 108
all 331
all 332
= 25 69
imp 334 89
all 335
imp 336 89
imp 309 337
all 338
all 339
= 8 112
imp 341 89
all 342
imp 343 89
= 59 17
imp 345 89
all 346
imp 347 89
imp 344 348
imp 309 349
all 350
imp 121 89
imp 351 352
imp 353 89
imp 354 89
imp 309 355
imp 356 89
imp 357 89
all 358
imp 359 89
all 360
all 361
s 112
= 7 363
imp 364 89
all 365
imp 366 89
* 363 1
+ 368 5
= 369 17
imp 370 89
all 371
imp 372 89
imp 373 89
imp 367 374
imp 375 89
imp 376 89
all 377
imp 378 89
all 379
all 380
* 245 1
+ 382 5
= 383 127
imp 384 89
all 385
imp 386 89
imp 387 89
imp 249 388
imp 389 89
imp 390 258
all 391
all 392
all 393
all 394
imp 258 89
all 396
imp 397 89
all 398
all 399
all 400
imp 309 197
all 402
* 5 5
* 5 404
s 405
= 58 406
imp 407 89
all 408
imp 409 89
imp 309 410
all 411
* 112 17
* 413 59
* 148 70
= 414 415
all 416
all 417
all 418
all 419
= 296 127
imp 421 89
all 422
imp 423 89
= 8 127
imp 425 89
all 426
imp 427 89
= 59 259
imp 429 89
all 430
imp 431 89
imp 428 432
imp 309 433
all 434
= 25 112
imp 436 89
all 437
imp 438 89
* 168 259
s 440
* 441 5
* 363 259
s 443
* 444 1
s 445
= 442 446
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
imp 219 453
imp 439 454
imp 435 455
imp 424 456
all 457
all 458
all 459
all 460
s 70
* 5 462
+ 463 1
* 17 464
s 465
s 69
* 467 462
= 466 468
all 469
all 470
all 471
= 59 112
imp 473 89
all 474
imp 475 89
imp 204 476
imp 309 477
all 478
= 7 112
imp 480 89
all 481
imp 482 89
* 6 127
s 484
* 485 1
* 363 127
s 487
* 488 17
s 489
= 486 490
imp 491 89
all 492
imp 493 89
imp 483 494
all 495
imp 496 89
all 497
imp 498 89
imp 479 499
imp 305 500
all 501
all 502
s 368
+ 413 5
* 504 505
+ 17 506
* 1 505
+ 508 17
* 509 363
+ 510 5
= 507 511
all 512
all 513
all 514
all 515
= 169 488
imp 517 89
all 518
imp 519 89
* 1 488
+ 521 17
= 259 522
imp 523 89
all 524
imp 525 89
imp 526 89
imp 520 527
imp 528 89
* 488 1
= 530 5
imp 531 89
all 532
imp 533 89
+ 259 5
= 535 522
imp 536 89
all 537
imp 538 89
imp 539 89
imp 520 540
imp 541 89
imp 534 542
imp 529 543
all 544
all 545
all 546
all 547
all 548
= 296 112
imp 550 89
all 551
imp 552 89
= 59 127
imp 554 89
all 555
imp 556 89
imp 344 557
imp 309 558
all 559
= 5 522
imp 561 89
all 562
imp 563 89
imp 564 89
imp 520 565
imp 566 89
= 169 259
imp 568 89
all 569
imp 570 89
v n6
* 168 572
s 573
= 7 574
imp 575 89
all 576
imp 577 89
v n7
* 1 574
+ 580 5
= 579 581
imp 582 89
all 583
imp 584 89
imp 585 89
imp 578 586
imp 587 89
= 112 581
imp 589 89
all 590
imp 591 89
imp 592 89
imp 578 593
imp 594 89
imp 588 595
imp 571 596
all 597
all 598
imp 599 89
imp 567 600
imp 601 89
imp 602 89
all 603
imp 604 89
imp 344 605
imp 560 606
imp 553 607
all 608
all 609
all 610
all 611
imp 258 428
all 613
all 614
all 615
all 616
s 127
+ 618 1
s 259
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 259
* 618 1
+ 628 17
= 629 259
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 363
imp 640 89
all 641
imp 642 89
+ 368 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 369 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 367 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 258 390
all 665
all 666
all 667
all 668
= 7 488
imp 670 89
all 671
imp 672 89
+ 521 5
= 259 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 529 682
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
imp 588 707
imp 571 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 351 715
imp 309 716
all 717
all 718
all 719
all 720
+ 363 1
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
= 169 572
imp 737 89
all 738
imp 739 89
* 168 579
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
imp 756 258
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
imp 789 588
imp 571 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 259 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 588
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 579
s 815
+ 816 1
= 817 265
imp 818 89
all 819
imp 820 89
+ 270 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 258 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 239 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 572
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 259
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
imp 239 876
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
= 224 112
imp 898 89
all 899
imp 900 89
= 224 17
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
= 919 265
imp 920 89
all 921
imp 922 89
+ 270 917
= 127 924
imp 925 89
all 926
imp 927 89
imp 928 89
imp 923 929
imp 930 89
imp 258 931
imp 740 932
all 933
all 934
imp 935 834
imp 936 89
imp 937 89
imp 239 938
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
= 128 260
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
* 5 572
s 992
+ 993 1
= 994 265
imp 995 89
all 996
imp 997 89
+ 270 992
= 127 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 998 1004
imp 1005 89
imp 258 1006
imp 243 1007
all 1008
all 1009
= 722 226
imp 1011 89
all 1012
imp 1013 89
+ 231 112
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
imp 239 1026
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
imp 239 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
= 169 579
imp 1063 89
all 1064
imp 1065 89
* 5 747
s 1067
+ 1068 1
= 1069 265
imp 1070 89
all 1071
imp 1072 89
+ 270 1067
= 127 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1073 1079
imp 1080 89
imp 258 1081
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
imp 239 1104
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
imp 239 1140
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
+ 747 572
= 169 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 932
all 1160
all 1161
* 259 112
s 1163
+ 1164 1
+ 572 127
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
imp 239 1186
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
imp 239 1227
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
imp 239 1241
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
imp 845 309
all 1258
all 1259
imp 309 1260
all 1261
= 296 259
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
+ 259 1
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
= 224 259
imp 1297 89
all 1298
imp 1299 89
= 224 127
imp 1301 89
all 1302
imp 1303 89
= 6 127
v n11
* 5 1306
s 1307
+ 1308 1
= 1309 265
imp 1310 89
all 1311
imp 1312 89
+ 270 1307
= 127 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1313 1319
imp 1320 89
imp 258 1321
imp 740 1322
all 1323
all 1324
imp 1325 834
imp 1326 89
imp 1327 89
imp 239 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
= 7 572
imp 1337 89
all 1338
imp 1339 89
+ 572 1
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
imp 1295 89
hyp
= 17 1
imp 344 1396
imp 121 1397
spec 214 5 1395
spec 1398 1 1399
imp 946 89
all 1401
v n10
* 5 1403
s 1404
+ 1405 1
= 1406 265
imp 1407 89
all 1408
imp 1409 89
+ 270 1404
= 127 1411
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
imp 1410 1416
imp 1417 89
imp 258 1418
imp 740 1419
all 1420
all 1421
imp 1422 834
imp 1423 89
imp 1424 89
imp 239 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
spec 892 112 1395
spec 1436 1 1437
= 1341 51
imp 1439 89
all 1440
imp 1441 89
= 112 0
imp 1442 1443
imp 1289 1443
= 224 572
imp 1446 89
all 1447
imp 1448 89
= 6 259
v n12
* 5 1451
s 1452
+ 1453 1
= 1454 265
imp 1455 89
all 1456
imp 1457 89
+ 270 1452
= 127 1459
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1458 1464
imp 1465 89
imp 258 1466
imp 740 1467
all 1468
all 1469
imp 1470 834
imp 1471 89
imp 1472 89
imp 239 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
= 7 579
imp 1482 89
all 1483
imp 1484 89
+ 579 1
= 1486 1067
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
imp 1485 1491
imp 1492 89
imp 1493 89
imp 1481 1494
imp 1495 89
imp 1496 89
imp 1450 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1300 1505
imp 1449 1506
imp 1507 89
imp 1445 1508
imp 1509 89
imp 1510 89
imp 1444 1511
imp 1512 89
imp 1066 1419
all 1514
all 1515
imp 1516 1101
imp 1517 89
imp 1518 89
imp 239 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
= 1285 5
imp 1528 89
all 1529
imp 1530 89
imp 1531 132
imp 1527 1532
imp 1513 1533
= 1486 51
imp 1535 89
all 1536
imp 1537 89
= 127 0
imp 1538 1539
imp 1442 1539
= 224 579
imp 1542 89
all 1543
imp 1544 89
= 6 572
v n13
* 5 1547
s 1548
+ 1549 1
= 1550 265
imp 1551 89
all 1552
imp 1553 89
+ 270 1548
= 127 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
imp 1554 1560
imp 1561 89
imp 258 1562
imp 740 1563
all 1564
all 1565
imp 1566 834
imp 1567 89
imp 1568 89
imp 239 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
= 7 747
imp 1578 89
all 1579
imp 1580 89
+ 747 1
= 1582 917
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
imp 1581 1587
imp 1588 89
imp 1589 89
imp 1577 1590
imp 1591 89
imp 1592 89
imp 1546 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1449 1601
imp 1545 1602
imp 1603 89
imp 1541 1604
imp 1605 89
imp 1606 89
imp 1540 1607
imp 1608 89
= 1341 5
imp 1610 89
all 1611
imp 1612 89
= 1285 17
imp 1614 89
all 1615
imp 1616 89
imp 1613 1617
imp 1336 1618
imp 1609 1619
all 1620
= 1582 51
imp 1622 89
all 1623
imp 1624 89
imp 1625 1290
imp 1538 1290
= 224 747
imp 1628 89
all 1629
imp 1630 89
v n14
* 5 1632
s 1633
+ 1634 1
= 1635 265
imp 1636 89
all 1637
imp 1638 89
+ 270 1633
= 127 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 1639 1645
imp 1646 89
imp 258 1647
imp 740 1648
all 1649
all 1650
imp 1651 834
imp 1652 89
imp 1653 89
imp 239 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
= 7 780
imp 1663 89
all 1664
imp 1665 89
+ 780 1
= 1667 1404
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1666 1672
imp 1673 89
imp 1674 89
imp 1662 1675
imp 1676 89
imp 1677 89
imp 1305 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1545 1686
imp 1631 1687
imp 1688 89
imp 1627 1689
imp 1690 89
imp 1691 89
imp 1626 1692
imp 1693 89
= 1486 5
imp 1695 89
all 1696
imp 1697 89
imp 1698 117
imp 1481 1699
imp 1694 1700
all 1701
all 1702
= 1667 51
imp 1704 89
all 1705
imp 1706 89
imp 1707 1290
= 224 780
imp 1709 89
all 1710
imp 1711 89
v n15
* 5 1713
s 1714
+ 1715 1
= 1716 265
imp 1717 89
all 1718
imp 1719 89
+ 270 1714
= 127 1721
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 1720 1726
imp 1727 89
imp 258 1728
imp 740 1729
all 1730
all 1731
imp 1732 834
imp 1733 89
imp 1734 89
imp 239 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
= 1341 1307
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
imp 1577 1377
imp 1770 1771
all 1772
all 1773
all 1774
spec 1383 127 1395
spec 1775 112 1776
spec 1703 17 1777
spec 1621 5 1778
spec 1534 1 1779
mp 1368 1780 1395
mp 946 1781 1395
= 25 17
imp 1783 89
all 1784
imp 1785 89
= 5 0
imp 1289 1787
imp 1295 1787
= 6 112
imp 1790 1352
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 1304 1798
imp 1300 1799
imp 1800 89
imp 1789 1801
imp 1802 89
imp 1803 89
imp 1788 1804
imp 1805 89
imp 1442 1290
imp 1305 1497
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1300 1815
imp 1449 1816
imp 1817 89
imp 1291 1818
imp 1819 89
imp 1820 89
imp 1807 1821
imp 1822 89
= 113 112
imp 1824 89
all 1825
imp 1826 89
imp 1527 1531
imp 1827 1828
imp 1823 1829
imp 1449 1830
imp 1538 1443
imp 1450 1593
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1449 1840
imp 1545 1841
imp 1842 89
imp 1444 1843
imp 1844 89
imp 1845 89
imp 1832 1846
imp 1847 89
= 128 17
imp 1849 89
all 1850
imp 1851 89
imp 1336 1613
imp 1852 1853
imp 1848 1854
imp 1545 1855
all 1856
imp 1481 1698
imp 117 1858
imp 1694 1859
imp 1631 1860
all 1861
all 1862
imp 1577 692
imp 117 1864
imp 1770 1865
imp 1712 1866
all 1867
all 1868
all 1869
spec 1392 127 1395
spec 1870 112 1871
spec 1863 5 1872
spec 1857 5 1873
spec 1831 1 1874
mp 1300 1875 1395
mp 1806 1876 1395
spec 92 5 1395
mp 1786 1877 1878
mp 946 1879 1395
mp 692 1782 1880
mp 117 1395 1881
intro 1882
gen 1883
mp 1402 1438 1884
intro 1885
dne 1886
mp 108 1400 1887
imp 1249 89
all 1889
spec 1436 5 1437
imp 1205 1419
all 1892
all 1893
= 722 1210
imp 1895 89
all 1896
imp 1897 89
+ 1215 112
= 17 1899
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1898 1904
imp 1905 89
imp 1906 89
imp 1894 1907
imp 1908 89
imp 1909 89
imp 239 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
= 113 127
imp 1919 89
all 1920
imp 1921 89
imp 1531 1922
imp 1918 1923
imp 1823 1924
imp 1613 1852
imp 1336 1926
imp 1848 1927
all 1928
spec 1703 5 1777
spec 1929 17 1930
spec 1925 1 1931
mp 1806 1932 1395
mp 1249 1933 1395
= 128 127
imp 1935 89
all 1936
imp 1937 89
imp 1918 1531
imp 1938 1939
imp 1513 1940
imp 1449 1941
imp 1617 1853
imp 1609 1943
imp 1545 1944
all 1945
spec 1863 17 1872
spec 1946 17 1947
spec 1942 1 1948
mp 1300 1949 1395
mp 1368 1950 1395
spec 92 17 1395
mp 1827 1951 1952
mp 1249 1953 1395
mp 692 1934 1954
mp 439 1395 1955
intro 1956
gen 1957
mp 1890 1891 1958
intro 1959
dne 1960
mp 204 1888 1961
intro 1962
imp 1531 89
= 7 259
imp 1965 89
all 1966
imp 1967 89
imp 1964 1968
spec 221 112 1395
spec 1969 51 1970
mp 1394 1971 1395
mp 1304 1963 1972
mp 104 1395 1973
intro 1974
= 1 5
imp 1295 191
= 1285 992
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1968 1982
imp 1983 89
imp 1984 89
imp 1433 1985
imp 1986 89
imp 1987 89
imp 916 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 901 1996
imp 1304 1997
imp 1998 89
imp 910 1999
imp 2000 89
imp 2001 89
imp 1977 2002
imp 2003 89
imp 1289 191
imp 916 1352
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 1304 2013
imp 1300 2014
imp 2015 89
imp 1977 2016
imp 2017 89
imp 2018 89
imp 2005 2019
imp 2020 89
imp 2021 191
imp 1289 2022
imp 1442 191
= 128 1067
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
imp 950 2029
imp 2030 89
imp 2031 89
imp 1481 2032
imp 2033 89
imp 2034 89
imp 916 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 905 2043
imp 1449 2044
imp 2045 89
imp 915 2046
imp 2047 89
imp 2048 89
imp 2024 2049
imp 2050 89
imp 2051 191
imp 1442 2052
all 2053
spec 1283 112 1395
spec 2054 17 2055
spec 2023 1 2056
mp 1295 2057 1395
mp 2004 2058 1395
refl 1
law 2060
subst 1976 1 0 2059 2061
imp 909 1787
imp 1790 1988
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 901 2071
imp 1304 2072
imp 2073 89
imp 2063 2074
imp 2075 89
imp 2076 89
imp 1789 2077
imp 2078 89
spec 2023 5 2056
mp 1295 2080 1395
mp 2079 2081 1395
subst 1396 0 1 2062 2082
mp 104 1395 2083
intro 2084
mp 1394 1975 2085
intro 2086
dne 2087
intro 2088
intro 2089
gen 2090
gen 2091
gen 2092
gen 2093
intro 2094
imp 916 1497
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 1300 2103
imp 1449 2104
imp 2105 89
imp 2005 2106
imp 2107 89
imp 2108 89
imp 2024 2109
imp 2110 89
imp 2111 2103
imp 1300 2112
imp 1449 2113
imp 1538 191
= 128 917
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 950 2120
imp 2121 89
imp 2122 89
imp 1577 2123
imp 2124 89
imp 2125 89
imp 916 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 905 2134
imp 1545 2135
imp 2136 89
imp 915 2137
imp 2138 89
imp 2139 89
imp 2115 2140
imp 2141 89
imp 2142 2134
imp 905 2143
imp 1545 2144
all 2145
spec 982 127 1395
spec 2146 112 2147
spec 2114 17 2148
mp 1300 2149 1395
mp 1304 2150 1972
mp 1368 2151 1395
= 1341 112
imp 2153 89
all 2154
imp 2155 89
+ 815 1
= 2157 112
imp 2158 89
all 2159
imp 2160 89
* 17 747
= 1486 2162
imp 2163 89
all 2164
imp 2165 89
+ 2162 1
= 2167 5
imp 2168 89
all 2169
imp 2170 89
imp 2171 1698
imp 2166 2172
= 1582 17
imp 2174 89
all 2175
imp 2176 89
= 1582 5
imp 2178 89
all 2179
imp 2180 89
imp 108 2181
imp 2177 2182
all 2183
* 1 572
spec 125 259 1395
spec 2184 2185 2186
spec 2173 17 2187
mp 1345 2188 1395
imp 1205 1322
all 2190
all 2191
+ 620 1
= 2193 1210
imp 2194 89
all 2195
imp 2196 89
+ 1215 259
= 17 2198
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 2197 2203
imp 2204 89
imp 2205 89
imp 2192 2206
imp 2207 89
imp 2208 89
imp 239 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 850 1322
all 2218
all 2219
* 112 780
s 2221
+ 2222 1
= 2223 859
imp 2224 89
all 2225
imp 2226 89
+ 864 2221
= 17 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 2227 2233
imp 2234 89
imp 2235 89
imp 2220 2236
imp 2237 89
imp 2238 89
imp 239 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
= 169 127
imp 2248 89
all 2249
imp 2250 89
= 296 579
imp 2252 89
all 2253
imp 2254 89
= 296 747
imp 2256 89
all 2257
imp 2258 89
= 722 259
imp 2260 89
all 2261
imp 2262 89
s 579
= 169 2264
imp 2265 89
all 2266
imp 2267 89
imp 2268 1467
all 2269
all 2270
* 127 1403
s 2272
+ 2273 1
s 620
* 2275 5
s 2276
= 2274 2277
imp 2278 89
all 2279
imp 2280 89
* 1 2277
+ 2282 2272
= 17 2283
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
imp 2281 2288
imp 2289 89
imp 2290 89
imp 2271 2291
imp 2292 89
imp 2293 89
imp 239 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
= 169 780
imp 2303 89
all 2304
imp 2305 89
imp 2306 1467
all 2307
all 2308
* 2264 5
s 2310
= 722 2311
imp 2312 89
all 2313
imp 2314 89
* 1 2311
+ 2316 112
= 17 2317
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
imp 2315 2322
imp 2323 89
imp 2324 89
imp 2309 2325
imp 2326 89
imp 2327 89
imp 239 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 2171
imp 2302 2337
imp 2263 2338
imp 2259 2339
= 296 780
imp 2341 89
all 2342
imp 2343 89
= 619 572
imp 2345 89
all 2346
imp 2347 89
s 747
= 169 2349
imp 2350 89
all 2351
imp 2352 89
imp 2353 1563
all 2354
all 2355
s 846
* 2357 5
s 2358
= 619 2359
imp 2360 89
all 2361
imp 2362 89
* 1 2359
+ 2364 127
= 17 2365
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
imp 2363 2370
imp 2371 89
imp 2372 89
imp 2356 2373
imp 2374 89
imp 2375 89
imp 239 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
= 169 1403
imp 2385 89
all 2386
imp 2387 89
imp 2388 1563
all 2389
all 2390
* 2349 5
s 2392
= 722 2393
imp 2394 89
all 2395
imp 2396 89
* 1 2393
+ 2398 112
= 17 2399
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
imp 2397 2404
imp 2405 89
imp 2406 89
imp 2391 2407
imp 2408 89
imp 2409 89
imp 239 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 108
imp 2384 2419
imp 2348 2420
imp 2344 2421
all 2422
= 296 1403
imp 2424 89
all 2425
imp 2426 89
= 2193 112
imp 2428 89
all 2429
imp 2430 89
s 780
= 169 2432
imp 2433 89
all 2434
imp 2435 89
imp 2436 1648
all 2437
all 2438
s 2264
* 2440 5
s 2441
= 619 2442
imp 2443 89
all 2444
imp 2445 89
* 1 2442
+ 2447 127
= 17 2448
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
imp 2446 2453
imp 2454 89
imp 2455 89
imp 2439 2456
imp 2457 89
imp 2458 89
imp 239 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 1066 1648
all 2468
all 2469
imp 2470 1101
imp 2471 89
imp 2472 89
imp 239 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 108
imp 2467 2482
imp 2431 2483
imp 2427 2484
all 2485
all 2486
= 296 1306
imp 2488 89
all 2489
imp 2490 89
imp 1205 1729
all 2492
all 2493
imp 2494 1224
imp 2495 89
imp 2496 89
imp 239 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 1066 1729
all 2506
all 2507
imp 2508 1101
imp 2509 89
imp 2510 89
imp 239 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 108
imp 2505 2520
imp 132 2521
imp 2491 2522
all 2523
all 2524
all 2525
spec 1274 572 1395
spec 2526 6 2527
spec 2487 112 2528
spec 2423 2185 2529
spec 2340 17 2530
= 296 223
imp 2532 89
all 2533
imp 2534 89
= 224 5
imp 2536 89
all 2537
imp 2538 89
imp 2539 309
imp 2535 2540
imp 108 309
imp 305 2542
all 2543
spec 125 51 1395
spec 2544 223 2545
spec 2541 572 2546
spec 102 51 1395
mp 2535 2547 2548
mp 1545 2549 1395
mp 2255 2531 2550
= 8 259
imp 2552 89
all 2553
imp 2554 89
= 1 168
refl 6
law 2557
subst 2556 6 127 1395 2558
subst 2555 127 6 2559 1395
mp 2251 2551 2560
imp 1066 1467
all 2562
all 2563
imp 2564 1101
imp 2565 89
imp 2566 89
imp 239 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
* 112 1403
s 2576
+ 2577 1
= 2578 2277
imp 2579 89
all 2580
imp 2581 89
+ 2282 2576
= 17 2583
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 2582 2588
imp 2589 89
imp 2590 89
imp 2271 2591
imp 2592 89
imp 2593 89
imp 239 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2575 2602
imp 850 1563
all 2604
all 2605
* 112 1306
s 2607
+ 2608 1
= 2609 859
imp 2610 89
all 2611
imp 2612 89
+ 864 2607
= 17 2614
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
imp 2613 2619
imp 2620 89
imp 2621 89
imp 2606 2622
imp 2623 89
imp 2624 89
imp 239 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 1577 2633
all 2634
spec 887 572 1395
spec 2635 5 2636
spec 2603 1 2637
mp 1336 2638 1395
mp 2247 2561 2639
mp 2217 2640 1395
mp 2161 2189 2641
intro 2642
mp 1345 1395 1395
intro 2644
intro 2645
mp 1347 1395 2646
intro 2647
dne 2648
mp 1345 2643 2649
intro 2650
mp 1340 1395 1395
intro 2652
intro 2653
mp 1347 1395 2654
intro 2655
dne 2656
mp 1340 2651 2657
intro 2658
mp 1348 1395 1395
intro 2660
intro 2661
mp 1350 1395 2662
intro 2663
dne 2664
mp 1348 2659 2665
intro 2666
mp 1336 1395 1395
intro 2668
intro 2669
mp 1350 1395 2670
intro 2671
dne 2672
mp 1336 2667 2673
intro 2674
mp 1351 1395 1395
intro 2676
intro 2677
mp 1353 1395 2678
intro 2679
dne 2680
mp 1351 2675 2681
intro 2682
mp 1305 1395 1395
intro 2684
intro 2685
mp 1353 1395 2686
intro 2687
dne 2688
mp 1305 2683 2689
intro 2690
mp 1354 2691 1395
mp 2156 1395 2692
intro 2693
gen 2694
mp 1356 1395 2695
intro 2696
dne 2697
mp 1617 1395 2698
intro 2699
gen 2700
mp 1359 2152 2701
intro 2702
dne 2703
mp 692 1395 2704
intro 2705
imp 309 1531
imp 1289 2707
= 1341 17
imp 2709 89
all 2710
imp 2711 89
imp 108 1613
imp 2712 2713
all 2714
spec 125 112 1395
spec 2715 51 2716
spec 2708 1 2717
mp 1295 2718 1395
imp 1527 309
imp 1336 309
all 2721
spec 1261 127 1395
spec 2541 127 2546
mp 2535 2724 2548
mp 1300 2725 1395
mp 1266 2723 2726
spec 2722 5 2727
spec 2720 1 2728
mp 946 2729 1395
mp 309 2719 2730
mp 692 1395 2731
intro 2732
mp 1394 2706 2733
intro 2734
dne 2735
intro 2736
intro 2737
intro 2738
intro 2739
gen 2740
gen 2741
gen 2742
gen 2743
gen 2744
mp 1393 2095 2745
intro 2746
imp 797 89
= 722 5
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 2753 344
spec 896 5 1395
spec 2754 17 2755
spec 181 1 1395
imp 1531 186
imp 571 2758
= 722 17
imp 2760 89
all 2761
imp 2762 89
imp 108 2752
imp 2763 2764
all 2765
spec 125 193 1395
spec 2766 112 2767
spec 2759 1 2768
= 722 127
imp 2770 89
all 2771
imp 2772 89
imp 1527 1968
imp 2773 2774
imp 1513 2775
imp 1336 1340
imp 571 2777
imp 1609 2778
all 2779
imp 1481 1485
imp 797 2781
imp 1694 2782
all 2783
all 2784
imp 1577 950
imp 797 2786
imp 1770 2787
all 2788
all 2789
all 2790
spec 1375 127 1395
spec 2791 112 2792
spec 2785 17 2793
spec 2780 5 2794
spec 2776 1 2795
mp 1368 2796 1395
mp 797 2797 1395
mp 946 2798 1395
mp 950 2769 2799
mp 692 2800 1395
mp 180 2757 2801
intro 2802
mp 2748 2756 2803
intro 2804
intro 2805
intro 2806
gen 2807
gen 2808
gen 2809
gen 2810
gen 2811
mp 1384 2747 2812
intro 2813
imp 1289 89
= 722 572
imp 2816 89
all 2817
imp 2818 89
= 722 6
imp 2820 89
all 2821
imp 2822 89
= 619 168
imp 2824 89
all 2825
imp 2826 89
= 619 5
imp 2828 89
all 2829
imp 2830 89
imp 186 2831
imp 2827 2832
= 2193 17
imp 2834 89
all 2835
imp 2836 89
= 2193 5
imp 2838 89
all 2839
imp 2840 89
imp 108 2841
imp 2837 2842
all 2843
spec 125 168 1395
spec 2844 193 2845
spec 2833 259 2846
= 619 6
imp 2848 89
all 2849
imp 2850 89
imp 692 2851
spec 175 17 1395
spec 2852 1 2853
= 1285 112
imp 2855 89
all 2856
imp 2857 89
+ 846 1
= 2859 2311
imp 2860 89
all 2861
imp 2862 89
+ 2316 572
= 17 2864
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 2863 2869
imp 2870 89
imp 2871 89
imp 2309 2872
imp 2873 89
imp 2874 89
imp 239 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2575 692
imp 2883 2884
imp 2858 2885
imp 2259 2886
= 1341 127
imp 2888 89
all 2889
imp 2890 89
= 619 2393
imp 2892 89
all 2893
imp 2894 89
+ 2398 127
= 17 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 2895 2901
imp 2902 89
imp 2903 89
imp 2391 2904
imp 2905 89
imp 2906 89
imp 239 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 1205 1563
all 2916
all 2917
imp 2918 1907
imp 2919 89
imp 2920 89
imp 239 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 108
imp 2915 2930
imp 2891 2931
imp 2344 2932
all 2933
= 1486 112
imp 2935 89
all 2936
imp 2937 89
= 169 1306
imp 2939 89
all 2940
imp 2941 89
imp 2942 1648
all 2943
all 2944
* 2432 5
s 2946
= 619 2947
imp 2948 89
all 2949
imp 2950 89
* 1 2947
+ 2952 127
= 17 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
imp 2951 2958
imp 2959 89
imp 2960 89
imp 2945 2961
imp 2962 89
imp 2963 89
imp 239 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 2482
imp 2938 2973
imp 2427 2974
all 2975
all 2976
spec 2526 112 2527
spec 2977 5 2978
spec 2934 17 2979
spec 2887 1 2980
mp 2255 2981 2550
= 2193 6
imp 2983 89
all 2984
imp 2985 89
imp 2986 1531
spec 332 112 1395
spec 2987 5 2988
subst 2841 127 6 2559 1395
mp 2827 2989 2990
mp 1852 2982 2991
mp 2217 2992 1395
mp 1336 2993 1395
mp 121 2854 2994
mp 2823 2847 2995
mp 1340 2996 1395
intro 2997
mp 1345 2998 2649
intro 2999
mp 1340 3000 2657
intro 3001
mp 1348 3002 2665
intro 3003
mp 1336 3004 2673
intro 3005
mp 1351 3006 2681
intro 3007
mp 1305 3008 2689
intro 3009
mp 1354 3010 1395
mp 2819 1395 3011
intro 3012
gen 3013
mp 1356 1395 3014
intro 3015
dne 3016
mp 571 1395 3017
intro 3018
gen 3019
mp 1359 2152 3020
intro 3021
dne 3022
intro 3023
imp 1613 89
imp 3025 1340
spec 221 127 1395
spec 3026 51 3027
mp 2815 3028 1395
mp 1300 3024 3029
mp 950 1395 3030
intro 3031
= 169 17
imp 3033 89
all 3034
imp 3035 89
spec 181 5 1395
imp 692 2752
imp 2773 3038
= 619 17
imp 3040 89
all 3041
imp 3042 89
imp 108 2831
imp 3043 3044
all 3045
spec 125 6 1395
spec 3046 17 3047
spec 3039 5 3048
mp 797 3049 1395
= 1 112
imp 2111 191
imp 1289 3052
imp 2142 191
imp 914 3054
all 3055
spec 1279 127 1395
spec 3056 112 3057
spec 3053 17 3058
mp 1295 3059 1395
mp 1368 3060 1395
refl 17
law 3062
subst 3051 17 0 3061 3063
spec 97 5 1395
subst 344 0 17 3064 3065
mp 117 3050 3066
mp 3036 3037 3067
intro 3068
dne 3069
mp 950 1395 3070
intro 3071
mp 1394 3032 3072
intro 3073
dne 3074
mp 950 1395 3075
intro 3076
imp 1442 3052
imp 1538 3054
all 3079
spec 1283 127 1395
spec 3080 112 3081
spec 3078 17 3082
mp 1289 3083 1395
mp 1368 3084 1395
subst 3051 17 0 3085 3063
subst 344 0 17 3086 3065
mp 117 3050 3087
mp 3036 3037 3088
intro 3089
dne 3090
mp 950 1395 3091
intro 3092
mp 2815 3077 3093
intro 3094
dne 3095
intro 3096
intro 3097
intro 3098
gen 3099
gen 3100
gen 3101
gen 3102
gen 3103
mp 1376 2814 3104
intro 3105
mp 910 1395 1395
intro 3107
intro 3108
mp 976 1395 3109
intro 3110
dne 3111
mp 909 3112 1395
intro 3113
intro 3114
gen 3115
gen 3116
gen 3117
mp 1284 3106 3118
intro 3119
mp 974 1395 1395
intro 3121
intro 3122
mp 976 1395 3123
intro 3124
dne 3125
mp 915 1395 1395
intro 3127
intro 3128
mp 973 3126 3129
intro 3130
dne 3131
mp 914 3132 1395
intro 3133
intro 3134
gen 3135
gen 3136
gen 3137
mp 1280 3120 3138
intro 3139
= 318 5
imp 3141 89
all 3142
imp 3143 89
imp 192 121
imp 3144 3145
spec 990 5 1395
spec 3146 1 3147
= 1285 127
imp 3149 89
all 3150
imp 3151 89
imp 2306 1419
all 3153
all 3154
= 2193 2311
imp 3156 89
all 3157
imp 3158 89
+ 2316 259
= 17 3160
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
imp 3159 3165
imp 3166 89
imp 3167 89
imp 3155 3168
imp 3169 89
imp 3170 89
imp 239 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 1918 3144
imp 3179 3180
imp 3152 3181
= 1341 259
imp 3183 89
all 3184
imp 3185 89
imp 2388 1322
all 3187
all 3188
imp 3189 2904
imp 3190 89
imp 3191 89
imp 239 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 2306 1322
all 3201
all 3202
imp 3203 2325
imp 3204 89
imp 3205 89
imp 239 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 987
imp 3200 3215
imp 3186 3216
all 3217
imp 2942 1467
all 3219
all 3220
imp 3221 2961
imp 3222 89
imp 3223 89
imp 239 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 2575 987
imp 3232 3233
imp 2938 3234
all 3235
all 3236
imp 2918 1224
imp 3238 89
imp 3239 89
imp 239 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 1066 1563
all 3249
all 3250
imp 3251 1101
imp 3252 89
imp 3253 89
imp 239 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 987
imp 3248 3263
imp 132 3264
all 3265
all 3266
all 3267
spec 1256 127 1395
spec 3268 112 3269
spec 3237 17 3270
spec 3218 5 3271
spec 3182 1 3272
mp 132 3273 1395
mp 1235 3274 1395
mp 1249 3275 1395
mp 987 3148 3276
= 0 1
imp 3278 89
imp 309 3279
spec 189 0 1395
spec 3280 1 3281
imp 1918 309
mp 1266 2723 1395
spec 2722 17 3284
spec 3283 1 3285
mp 1249 3286 1395
mp 309 3282 3287
subst 1976 1 0 1395 2061
mp 3278 3288 3289
intro 3290
mp 192 3277 3291
intro 3292
intro 3293
intro 3294
intro 3295
gen 3296
gen 3297
gen 3298
gen 3299
gen 3300
mp 1275 3140 3301
intro 3302
imp 1062 309
all 3304
imp 1259 3305
all 3306
imp 1034 309
all 3308
ind 1259
imp 243 830
all 3311
all 3312
imp 3313 1023
imp 3314 89
imp 3315 89
imp 239 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 1035
spec 1037 5 1395
spec 3325 1 3326
mp 1034 3327 1395
subst 1976 1 51 3328 2061
spec 92 51 1395
subst 309 51 1 3329 3330
intro 3331
gen 3332
mp 3309 3310 3333
imp 2268 1082
all 3335
all 3336
= 722 2277
imp 3338 89
all 3339
imp 3340 89
+ 2282 112
= 17 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3341 3347
imp 3348 89
imp 3349 89
imp 3337 3350
imp 3351 89
imp 3352 89
imp 239 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 1208 1907
imp 3362 89
imp 3363 89
imp 239 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
* 1 127
= 5 3373
imp 3374 89
imp 3372 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3361 3380
imp 850 932
all 3382
all 3383
imp 3384 1051
imp 3385 89
imp 3386 89
imp 239 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
* 1 259
= 5 3396
imp 3397 89
imp 1527 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3395 3403
all 3404
spec 1123 17 1395
spec 3405 5 3406
spec 3381 1 3407
mp 1062 3408 1395
= 1 17
mp 1114 1395 1395
intro 3411
intro 3412
mp 1116 1395 3413
intro 3414
dne 3415
refl 5
law 3417
subst 3410 5 1113 3416 3418
spec 316 1 1395
spec 315 112 3420
imp 3372 309
spec 3422 1 1395
mp 1112 1395 1395
intro 3424
intro 3425
mp 1116 1395 3426
intro 3427
dne 3428
mp 1112 3423 3429
mp 309 3421 3430
mp 424 3431 1395
subst 309 1113 5 3419 3432
mp 305 1395 3433
intro 3434
gen 3435
mp 1119 3409 3436
intro 3437
dne 3438
intro 3439
gen 3440
intro 3441
gen 3442
mp 3307 3334 3443
intro 3444
gen 3445
mp 1262 3303 3446
intro 3447
imp 1336 89
all 3449
imp 1481 89
all 3451
imp 3452 89
spec 892 259 1395
spec 3453 1 3454
* 127 1
= 3456 112
imp 3457 89
all 3458
imp 3459 89
* 259 1
= 3461 5
imp 3462 89
all 3463
imp 3464 89
imp 3203 3168
imp 3466 89
imp 3467 89
imp 239 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
* 572 112
s 3477
+ 3478 1
= 3479 2311
imp 3480 89
all 3481
imp 3482 89
+ 2316 3477
= 17 3484
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
imp 3483 3489
imp 3490 89
imp 3491 89
imp 3203 3492
imp 3493 89
imp 3494 89
imp 239 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 2388 1467
all 3504
all 3505
* 579 127
s 3507
+ 3508 1
= 3509 2393
imp 3510 89
all 3511
imp 3512 89
+ 2398 3507
= 17 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3513 3519
imp 3520 89
imp 3521 89
imp 3506 3522
imp 3523 89
imp 3524 89
imp 239 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3506 2407
imp 3534 89
imp 3535 89
imp 239 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
* 127 5
= 3545 1
imp 3544 3546
imp 3533 3547
imp 2942 1563
all 3549
all 3550
imp 3551 2961
imp 3552 89
imp 3553 89
imp 239 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
= 722 2947
imp 3563 89
all 3564
imp 3565 89
+ 2952 112
= 17 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3566 3572
imp 3573 89
imp 3574 89
imp 3551 3575
imp 3576 89
imp 3577 89
imp 239 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 104
imp 3562 3587
all 3588
imp 2470 1137
imp 3590 89
imp 3591 89
imp 239 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 2481 104
imp 3600 3601
all 3602
all 3603
spec 1153 572 1395
spec 3604 127 3605
spec 3589 318 3606
spec 3548 17 3607
imp 571 1467
all 3609
all 3610
* 363 5
s 3612
= 3509 3613
imp 3614 89
all 3615
imp 3616 89
* 1 3613
+ 3618 3507
= 17 3619
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
imp 3617 3624
imp 3625 89
imp 3626 89
imp 3611 3627
imp 3628 89
imp 3629 89
imp 239 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
+ 1306 579
= 169 3639
imp 3640 89
all 3641
imp 3642 89
imp 3643 1467
all 3644
all 3645
* 579 112
s 3647
+ 3648 1
+ 780 259
s 3650
* 3651 5
s 3652
= 3649 3653
imp 3654 89
all 3655
imp 3656 89
* 1 3653
+ 3658 3647
= 17 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 3657 3664
imp 3665 89
imp 3666 89
imp 3646 3667
imp 3668 89
imp 3669 89
imp 239 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 2575 3678
+ 1451 572
= 169 3680
imp 3681 89
all 3682
imp 3683 89
imp 3684 1563
all 3685
all 3686
* 747 112
s 3688
+ 3689 1
+ 1403 127
s 3691
* 3692 5
s 3693
= 3690 3694
imp 3695 89
all 3696
imp 3697 89
* 1 3694
+ 3699 3688
= 17 3700
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
imp 3698 3705
imp 3706 89
imp 3707 89
imp 3687 3708
imp 3709 89
imp 3710 89
imp 239 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 1577 3719
all 3720
= 2859 2393
imp 3722 89
all 3723
imp 3724 89
+ 2398 572
= 17 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 3725 3731
imp 3732 89
imp 3733 89
imp 3189 3734
imp 3735 89
imp 3736 89
imp 239 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3221 3575
imp 3746 89
imp 3747 89
imp 239 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
+ 1547 572
= 169 3757
imp 3758 89
all 3759
imp 3760 89
imp 3761 1648
all 3762
all 3763
+ 1306 127
s 3765
* 3766 5
s 3767
= 1165 3768
imp 3769 89
all 3770
imp 3771 89
* 1 3768
+ 3773 1163
= 17 3774
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
imp 3772 3779
imp 3780 89
imp 3781 89
imp 3764 3782
imp 3783 89
imp 3784 89
imp 239 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 1662 3793
all 3794
all 3795
imp 3756 3796
imp 1159 1729
all 3798
all 3799
imp 3800 1183
imp 3801 89
imp 3802 89
imp 239 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 1743 3811
all 3812
all 3813
imp 1577 3814
all 3815
spec 1200 572 1395
spec 3816 259 3817
spec 3797 112 3818
mp 3745 3819 1395
spec 3721 5 3820
spec 3679 1 3821
mp 1336 3822 1395
subst 3638 535 127 1395 3823
mp 3503 3608 3824
mp 3476 3825 1395
= 318 318
= 3456 3545
imp 3828 89
spec 3829 1 1395
refl 318
law 3831
mp 3827 3830 3832
intro 3833
subst 3465 318 17 3826 3834
mp 3460 1395 3835
intro 3836
gen 3837
mp 3450 3455 3838
intro 3839
dne 3840
mp 322 1395 3841
intro 3842
gen 3843
mp 131 1395 3844
intro 3845
dne 3846
intro 3847
intro 3848
intro 3849
gen 3850
gen 3851
gen 3852
gen 3853
gen 3854
mp 1257 3448 3855
intro 3856
+ 747 846
= 169 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 932
all 3863
all 3864
+ 572 618
s 3866
* 3867 5
s 3868
= 1165 3869
imp 3870 89
all 3871
imp 3872 89
* 1 3869
+ 3874 1163
= 17 3875
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
imp 3873 3880
imp 3881 89
imp 3882 89
imp 3865 3883
imp 3884 89
imp 3885 89
imp 239 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3395 3894
all 3895
imp 1196 3896
all 3897
imp 243 1082
all 3899
all 3900
imp 3901 1023
imp 3902 89
imp 3903 89
imp 239 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
+ 579 0
= 169 3913
imp 3914 89
all 3915
imp 3916 89
imp 3917 1082
all 3918
all 3919
* 127 112
s 3921
+ 3922 1
+ 259 0
s 3924
* 3925 5
s 3926
= 3923 3927
imp 3928 89
all 3929
imp 3930 89
* 1 3927
+ 3932 3921
= 17 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 3931 3938
imp 3939 89
imp 3940 89
imp 3920 3941
imp 3942 89
imp 3943 89
imp 239 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3912 3952
all 3953
ind 1196
+ 747 0
= 169 3956
imp 3957 89
all 3958
imp 3959 89
imp 3960 932
all 3961
all 3962
+ 572 0
s 3964
* 3965 5
s 3966
= 722 3967
imp 3968 89
all 3969
imp 3970 89
* 1 3967
+ 3972 112
= 17 3973
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3971 3978
imp 3979 89
imp 3980 89
imp 3963 3981
imp 3982 89
imp 3983 89
imp 239 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
= 1 69
= 70 17
imp 243 932
all 3995
all 3996
imp 3997 1023
imp 3998 89
imp 3999 89
imp 239 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 1035
spec 1037 112 1395
spec 4009 1 4010
mp 3912 4011 1395
subst 1976 1 51 4012 2061
spec 53 5 1395
subst 3994 51 1 4013 4014
refl 59
law 4016
subst 3993 59 5 4015 4017
imp 571 932
all 4019
all 4020
= 2193 3613
imp 4022 89
all 4023
imp 4024 89
+ 3618 259
= 17 4026
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
imp 4025 4031
imp 4032 89
imp 4033 89
imp 4021 4034
imp 4035 89
imp 4036 89
imp 239 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
+ 17 0
+ 112 0
= 1 4047
add0 17
law 4049
refl 4046
law 4051
subst 4048 4046 17 4050 4052
subst 4045 17 4046 4053 1395
subst 3992 5 59 4018 4054
intro 4055
gen 4056
mp 3954 3955 4057
imp 2268 1419
all 4059
all 4060
imp 4061 3350
imp 4062 89
imp 4063 89
imp 239 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 2192 1907
imp 4073 89
imp 4074 89
imp 239 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
= 5 2185
imp 4084 89
imp 4083 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4072 4090
imp 2220 1051
imp 4092 89
imp 4093 89
imp 239 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
* 1 579
= 5 4103
imp 4104 89
imp 2575 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4102 4110
all 4111
spec 1123 127 1395
spec 4112 5 4113
spec 4091 1 4114
mp 3395 4115 1395
+ 780 2264
= 169 4117
imp 4118 89
all 4119
imp 4120 89
imp 4121 1419
all 4122
all 4123
* 572 127
s 4125
+ 4126 1
+ 579 620
s 4128
* 4129 5
s 4130
= 4127 4131
imp 4132 89
all 4133
imp 4134 89
* 1 4131
+ 4136 4125
= 17 4137
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
imp 4135 4142
imp 4143 89
imp 4144 89
imp 4124 4145
imp 4146 89
imp 4147 89
imp 239 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
+ 1403 2349
= 169 4157
imp 4158 89
all 4159
imp 4160 89
imp 4161 1322
all 4162
all 4163
s 3858
* 4165 5
s 4166
= 722 4167
imp 4168 89
all 4169
imp 4170 89
* 1 4167
+ 4172 112
= 17 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 4171 4178
imp 4179 89
imp 4180 89
imp 4164 4181
imp 4182 89
imp 4183 89
imp 239 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
* 318 259
* 3545 572
= 4194 1
* 112 3396
* 127 992
= 4197 3456
subst 3410 5 3396 1395 3418
refl 4196
law 4200
subst 4198 3396 5 4199 4201
* 1 854
= 1 4197
= 4197 1
* 1113 259
* 5 127
* 4207 1
* 5 3456
= 4208 4209
spec 86 1 1395
spec 85 112 4211
spec 4210 259 4212
= 4194 2185
= 3456 3373
spec 66 112 1395
spec 4215 1 4216
refl 4193
law 4218
subst 4214 318 1113 4217 4219
= 1 4194
* 3545 1
* 127 59
= 4222 4223
* 259 5
* 4225 1
* 259 59
= 4226 4227
all 4228
spec 86 112 1395
spec 4229 1 4230
spec 4224 259 4231
subst 4221 4193 4196 4232 4219
subst 4205 4193 4206 4220 4233
subst 4205 4206 4203 4213 4234
subst 4204 4196 4203 4235 4201
subst 4195 4206 4203 4213 4220
subst 4195 4203 4196 4236 4237
subst 4195 4196 148 4202 4238
imp 571 1322
all 4240
all 4241
* 3507 780
s 4243
+ 4244 1
= 4245 3613
imp 4246 89
all 4247
imp 4248 89
+ 3618 4243
= 17 4250
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
imp 4249 4255
imp 4256 89
imp 4257 89
imp 4242 4258
imp 4259 89
imp 4260 89
imp 239 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
s 133
+ 127 168
+ 259 112
s 4272
= 4273 1
+ 17 127
+ 51 4275
+ 259 363
= 1 4277
= 4277 1
+ 51 17
+ 127 4280
+ 51 112
+ 259 4282
= 4283 1
+ 51 133
+ 51 4272
= 4286 296
+ 1 259
= 1285 4288
spec 15 127 1395
spec 4289 17 4290
refl 4285
law 4292
subst 4287 133 4275 4291 4293
+ 259 296
+ 51 1285
= 4295 4296
+ 572 8
+ 5 1341
= 4298 4299
all 4300
spec 34 127 1395
spec 4301 51 4302
spec 4297 17 4303
subst 4284 4285 4276 4294 4304
= 4277 1285
= 363 1
+ 17 51
+ 1 112
= 113 4309
spec 15 17 1395
spec 4310 51 4311
+ 112 51
= 1 4313
= 4313 1
s 4046
s 4047
= 4317 193
refl 4316
law 4319
subst 4318 4046 17 4050 4320
addS 17 0
law 4322
subst 4315 4316 168 4321 4323
refl 4308
law 4325
subst 4314 4308 168 4324 4326
subst 4307 4308 4280 4312 4327
refl 4271
law 4329
subst 4306 168 4280 4328 4330
subst 4279 4281 4276 4305 4331
subst 4278 4271 4276 4332 4330
+ 4275 51
+ 112 259
+ 4335 51
= 4336 1
+ 51 127
+ 17 4338
+ 112 296
+ 51 113
= 4340 4341
+ 127 8
+ 5 128
= 4343 4344
all 4345
spec 34 17 1395
spec 4346 51 4347
spec 4342 127 4348
+ 127 51
+ 17 4350
+ 259 51
+ 112 4352
= 4353 113
spec 4289 51 4290
refl 4351
law 4356
subst 4354 4350 4338 4355 4357
+ 4335 1
+ 112 1285
= 4359 4360
+ 127 5
+ 4362 1
= 4363 4343
all 4364
spec 23 17 1395
spec 4365 127 4366
spec 4361 51 4367
subst 4337 4351 4339 4358 4368
subst 4337 4339 4276 4349 4369
s 4275
= 1 4336
+ 4275 0
s 4373
+ 4335 0
s 4375
= 4376 193
add0 4275
law 4378
refl 4374
law 4380
subst 4377 4373 4275 4379 4381
addS 4275 0
law 4383
subst 4337 4374 4371 4382 4384
refl 4334
law 4386
subst 4372 4334 4371 4385 4387
= 4273 193
refl 4270
law 4390
subst 4389 133 4275 4291 4391
subst 4274 4371 4334 4388 4392
subst 4274 4334 4276 4370 4393
subst 4274 4276 4271 4333 4394
+ 780 579
= 169 4396
imp 4397 89
all 4398
imp 4399 89
imp 4400 1419
all 4401
all 4402
+ 579 259
s 4404
* 4405 5
s 4406
= 3479 4407
imp 4408 89
all 4409
imp 4410 89
* 1 4407
+ 4412 3477
= 17 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4411 4418
imp 4419 89
imp 4420 89
imp 4403 4421
imp 4422 89
imp 4423 89
imp 239 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
+ 1403 747
= 169 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 1322
all 4438
all 4439
s 1155
* 4441 5
s 4442
= 722 4443
imp 4444 89
all 4445
imp 4446 89
* 1 4443
+ 4448 112
= 17 4449
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 4447 4454
imp 4455 89
imp 4456 89
imp 4440 4457
imp 4458 89
imp 4459 89
imp 239 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
s 4433
= 169 4469
imp 4470 89
all 4471
imp 4472 89
imp 4473 1322
all 4474
all 4475
s 4441
* 4477 5
s 4478
= 2223 4479
imp 4480 89
all 4481
imp 4482 89
* 1 4479
+ 4484 2221
= 17 4485
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 4483 4490
imp 4491 89
imp 4492 89
imp 4476 4493
imp 4494 89
imp 4495 89
imp 239 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 4468 4504
imp 850 1467
all 4506
all 4507
= 2578 859
imp 4509 89
all 4510
imp 4511 89
+ 864 2576
= 17 4513
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
imp 4512 4518
imp 4519 89
imp 4520 89
imp 4508 4521
imp 4522 89
imp 4523 89
imp 239 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 1481 4532
all 4533
spec 887 259 1395
spec 4534 133 4535
spec 4505 318 4536
= 3649 4443
imp 4538 89
all 4539
imp 4540 89
+ 4448 3647
= 17 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 4541 4547
imp 4548 89
imp 4549 89
imp 4440 4550
imp 4551 89
imp 4552 89
imp 239 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4083 4561
spec 4562 1 1395
mp 1527 4563 1395
mp 4432 4537 4564
subst 4269 4270 4271 4395 4565
subst 4192 4193 148 4239 4566
intro 4567
mp 3397 1395 1395
intro 4569
intro 4570
mp 3399 1395 4571
intro 4572
dne 4573
mp 3397 4568 4574
intro 4575
mp 1527 1395 1395
intro 4577
intro 4578
mp 3399 1395 4579
intro 4580
dne 4581
mp 1527 4576 4582
intro 4583
mp 3400 4584 1395
mp 4156 1395 4585
intro 4586
gen 4587
mp 3402 4116 4588
intro 4589
dne 4590
intro 4591
gen 4592
intro 4593
gen 4594
mp 3898 4058 4595
intro 4596
gen 4597
gen 4598
gen 4599
mp 1201 3857 4600
intro 4601
= 619 2277
imp 4603 89
all 4604
imp 4605 89
+ 2282 127
= 17 4607
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
imp 4606 4612
imp 4613 89
imp 4614 89
imp 3337 4615
imp 4616 89
imp 4617 89
imp 239 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 3361 104
imp 4626 4627
all 4628
all 4629
imp 1152 4630
all 4631
= 619 226
imp 4633 89
all 4634
imp 4635 89
+ 231 127
= 17 4637
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 4636 4642
imp 4643 89
imp 4644 89
imp 3313 4645
imp 4646 89
imp 4647 89
imp 239 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 3324 104
imp 4656 4657
all 4658
all 4659
ind 1152
imp 3912 1035
spec 1037 17 1395
spec 4662 1 4663
mp 3324 4664 1395
subst 1976 1 51 4665 2061
spec 4662 5 4663
mp 4656 4667 1395
subst 1396 51 1 4666 4668
intro 4669
intro 4670
gen 4671
gen 4672
mp 4660 4661 4673
= 17 3373
imp 4675 89
imp 3372 4676
imp 4677 89
imp 4678 89
all 4679
imp 2353 932
all 4681
all 4682
= 722 2359
imp 4684 89
all 4685
imp 4686 89
+ 2364 112
= 17 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 4687 4693
imp 4694 89
imp 4695 89
imp 4683 4696
imp 4697 89
imp 4698 89
imp 239 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 3155 2325
imp 4708 89
imp 4709 89
imp 239 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 3398
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4707 4723
imp 850 1419
all 4725
all 4726
imp 4727 1051
imp 4728 89
imp 4729 89
imp 239 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 1066 1322
all 4739
all 4740
imp 4741 1101
imp 4742 89
imp 4743 89
imp 239 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 4752 4085
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4738 4757
all 4758
spec 1123 112 1395
spec 4759 17 4760
spec 4724 5 4761
mp 4626 4762 1395
= 17 3396
imp 4764 89
imp 4718 4765
imp 4766 89
imp 4767 89
all 4768
imp 4683 2373
imp 4770 89
imp 4771 89
imp 239 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
imp 2436 1419
all 4781
all 4782
= 722 2442
imp 4784 89
all 4785
imp 4786 89
+ 2447 112
= 17 4788
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
imp 4787 4793
imp 4794 89
imp 4795 89
imp 4783 4796
imp 4797 89
imp 4798 89
imp 239 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 3189 2407
imp 4808 89
imp 4809 89
imp 239 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4818 4085
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4807 4823
spec 4112 112 4113
spec 4824 5 4825
mp 4780 4826 1395
= 112 17
= 127 1
* 17 572
= 4830 1
mp 4764 1395 1395
intro 4832
intro 4833
mp 4766 1395 4834
intro 4835
dne 4836
subst 3051 17 3396 4837 3063
= 4830 2185
= 619 2311
imp 4840 89
all 4841
imp 4842 89
+ 2316 127
= 17 4844
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
imp 4843 4849
imp 4850 89
imp 4851 89
imp 3155 4852
imp 4853 89
imp 4854 89
imp 239 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
= 2193 2393
imp 4864 89
all 4865
imp 4866 89
+ 2398 259
= 17 4868
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
imp 4867 4873
imp 4874 89
imp 4875 89
imp 3189 4876
imp 4877 89
imp 4878 89
imp 239 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4818 1396
imp 4887 4888
imp 3756 104
imp 3232 4890
all 4891
spec 4892 5 1395
spec 4889 1 4893
= 112 260
imp 4895 89
imp 4863 4896
mp 4863 1395 1395
intro 4898
intro 4899
mp 4897 1395 4900
intro 4901
dne 4902
mp 4863 4894 4903
mp 4718 1395 1395
intro 4905
intro 4906
mp 4766 1395 4907
intro 4908
dne 4909
mp 4718 4904 4910
refl 260
law 4912
subst 4839 5 1 4911 4913
subst 4831 3396 17 4838 4914
mp 4895 1395 1395
intro 4916
intro 4917
mp 4897 1395 4918
intro 4919
dne 4920
subst 4829 260 17 4915 4921
mp 4828 1395 4922
intro 4923
gen 4924
mp 4769 4827 4925
intro 4926
dne 4927
mp 37 1395 4928
intro 4929
gen 4930
mp 4680 4763 4931
intro 4932
dne 4933
intro 4934
intro 4935
gen 4936
gen 4937
intro 4938
gen 4939
mp 4632 4674 4940
gen 4941
mp 1154 4602 4942
intro 4943
imp 4680 89
= 112 3396
imp 4946 89
imp 4718 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
* 620 17
s 4953
= 7 4954
imp 4955 89
all 4956
imp 4957 89
* 1 4954
+ 4959 5
= 112 4960
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
imp 4958 4965
imp 4966 89
imp 4967 89
all 4968
= 259 251
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
imp 249 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
all 4979
spec 400 5 1395
spec 4980 1 4981
spec 398 112 4982
= 127 2185
imp 4984 89
imp 4818 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
spec 4988 1 1395
= 127 232
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 230 4996
imp 4997 89
= 572 251
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 249 5003
imp 5004 89
= 572 924
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
imp 923 5010
imp 5011 89
imp 5005 5012
imp 1205 5013
all 5014
all 5015
= 169 1210
imp 5017 89
all 5018
imp 5019 89
+ 1215 17
= 127 5021
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
imp 5020 5026
imp 5027 89
imp 5028 89
imp 5016 5029
imp 5030 89
imp 5031 89
imp 4998 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
spec 4716 17 1395
* 51 17
s 5039
= 224 5040
imp 5041 89
all 5042
imp 5043 89
* 1 5040
+ 5045 51
= 112 5046
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
imp 5044 5051
imp 5052 89
* 263 127
s 5054
= 1069 5055
imp 5056 89
all 5057
imp 5058 89
* 1 5055
+ 5060 1067
= 259 5061
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
imp 5059 5066
imp 5067 89
imp 804 5068
imp 1066 5069
all 5070
all 5071
imp 5072 4968
imp 5073 89
imp 5074 89
imp 5053 5075
imp 5076 89
spec 5035 5 1395
mp 5053 1395 1395
= 722 2349
imp 5080 89
all 5081
imp 5082 89
= 7 444
imp 5084 89
all 5085
imp 5086 89
* 1 444
+ 5088 5
= 572 5089
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
imp 5087 5094
imp 5095 89
s 363
* 5097 259
s 5098
= 919 5099
imp 5100 89
all 5101
imp 5102 89
* 1 5099
+ 5104 917
= 572 5105
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
imp 5103 5110
imp 5111 89
imp 5096 5112
imp 5083 5113
* 263 572
s 5115
= 1406 5116
imp 5117 89
all 5118
imp 5119 89
* 1 5116
+ 5121 1404
= 579 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
imp 5120 5127
imp 5128 89
imp 588 5129
imp 2436 5130
all 5131
spec 5132 5 1395
spec 5114 1 5133
= 1486 2264
imp 5135 89
all 5136
imp 5137 89
= 722 747
imp 5139 89
all 5140
imp 5141 89
imp 2181 2752
imp 5142 5143
spec 3046 572 3047
spec 5144 846 5145
mp 1066 5146 1395
spec 102 572 1395
mp 5138 5147 5148
mp 2268 5134 5149
mp 804 5150 1395
intro 5151
intro 5152
gen 5153
gen 5154
mp 5072 1395 5155
mp 4967 5156 1395
intro 5157
mp 5074 5079 5158
intro 5159
mp 5077 5078 5160
intro 5161
mp 5037 5038 5162
intro 5163
mp 4718 1395 5164
* 2275 17
s 5166
= 994 5167
imp 5168 89
all 5169
imp 5170 89
* 1 5167
+ 5172 992
= 112 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5171 5178
imp 5179 89
= 619 5167
imp 5181 89
all 5182
imp 5183 89
+ 5172 127
= 112 5185
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
imp 5184 5190
imp 5191 89
* 2357 112
s 5193
= 2193 5194
imp 5195 89
all 5196
imp 5197 89
* 1 5194
+ 5199 259
= 127 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5198 5205
imp 5206 89
= 7 5194
imp 5208 89
all 5209
imp 5210 89
+ 5199 5
= 127 5212
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
imp 5211 5217
imp 5218 89
imp 5219 4829
imp 5207 5220
* 2440 127
s 5222
= 169 5223
imp 5224 89
all 5225
imp 5226 89
* 1 5223
+ 5228 17
= 259 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5227 5234
imp 5235 89
= 7 5223
imp 5237 89
all 5238
imp 5239 89
+ 5228 5
= 259 5241
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 5240 5246
imp 5247 89
imp 5248 104
imp 5236 5249
all 5250
= 169 444
imp 5252 89
all 5253
imp 5254 89
+ 5088 17
= 572 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5255 5261
imp 5262 89
imp 5096 104
imp 5263 5264
all 5265
all 5266
= 579 522
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
imp 520 5272
imp 5273 89
= 579 674
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 673 5279
imp 5280 89
imp 5281 104
imp 5274 5282
all 5283
all 5284
all 5285
spec 687 17 1395
spec 5286 5 5287
spec 5267 618 5288
spec 5251 112 5289
spec 5221 3396 5290
mp 5192 5291 1395
= 2193 620
imp 5293 89
all 5294
imp 5295 89
= 2859 846
imp 5297 89
all 5298
imp 5299 89
* 846 112
s 5301
= 7 5302
imp 5303 89
all 5304
imp 5305 89
* 1 5302
+ 5307 5
= 127 5308
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
imp 5306 5313
imp 5314 89
= 817 5194
imp 5316 89
all 5317
imp 5318 89
+ 5199 815
= 127 5320
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 5319 5325
imp 5326 89
imp 5315 5327
imp 5300 5328
imp 2268 5069
all 5330
spec 5331 127 1395
spec 5329 1 5332
spec 92 618 1395
mp 5296 5333 5334
mp 4967 5335 1395
mp 5180 5292 5336
mp 4946 5165 5337
intro 5338
mp 4949 4991 5339
intro 5340
mp 4990 1395 5341
intro 5342
gen 5343
mp 4969 4983 5344
intro 5345
dne 5346
intro 5347
mp 1050 1395 1395
intro 5349
intro 5350
mp 1052 1395 5351
intro 5352
dne 5353
mp 1050 5348 5354
intro 5355
mp 853 1395 1395
intro 5357
intro 5358
mp 1052 1395 5359
intro 5360
dne 5361
mp 853 5356 5362
intro 5363
mp 1053 1395 1395
intro 5365
intro 5366
mp 1055 1395 5367
intro 5368
dne 5369
mp 1053 5364 5370
intro 5371
mp 239 1395 1395
intro 5373
intro 5374
mp 1055 1395 5375
intro 5376
dne 5377
mp 239 5372 5378
intro 5379
mp 1056 5380 1395
mp 4952 1395 5381
intro 5382
gen 5383
mp 1058 1395 5384
intro 5385
dne 5386
mp 4945 1395 5387
intro 5388
gen 5389
mp 1061 1395 5390
intro 5391
dne 5392
intro 5393
gen 5394
gen 5395
gen 5396
mp 1124 4944 5397
intro 5398
= 5 51
= 17 51
= 619 5040
imp 5402 89
all 5403
imp 5404 89
+ 5045 127
= 112 5406
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
imp 5405 5411
imp 5412 89
= 7 5040
imp 5414 89
all 5415
imp 5416 89
+ 5045 5
= 112 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5417 5423
imp 5424 89
= 112 1
imp 5425 5426
imp 5413 5427
* 51 112
s 5429
= 169 5430
imp 5431 89
all 5432
imp 5433 89
* 1 5430
+ 5435 17
= 127 5436
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 5434 5441
imp 5442 89
= 7 5430
imp 5444 89
all 5445
imp 5446 89
+ 5435 5
= 127 5448
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 5447 5453
imp 5454 89
imp 5455 104
imp 5443 5456
all 5457
= 572 522
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
imp 520 5463
imp 5464 89
= 572 674
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
imp 673 5470
imp 5471 89
imp 5472 104
imp 5465 5473
all 5474
all 5475
all 5476
spec 687 5 1395
spec 5477 1 5478
spec 685 0 5479
spec 5458 17 5480
spec 5428 51 5481
mp 1022 5482 1395
mp 239 5483 1395
intro 5484
mp 1022 1395 1395
intro 5486
intro 5487
mp 1024 1395 5488
intro 5489
dne 5490
mp 1022 5485 5491
intro 5492
mp 1010 1395 1395
intro 5494
intro 5495
mp 1024 1395 5496
intro 5497
dne 5498
mp 1010 5493 5499
intro 5500
mp 1025 1395 1395
intro 5502
intro 5503
mp 1027 1395 5504
intro 5505
dne 5506
mp 1025 5501 5507
intro 5508
mp 1027 1395 5375
intro 5510
dne 5511
mp 239 5509 5512
intro 5513
mp 1028 5514 1395
mp 5401 1395 5515
intro 5516
gen 5517
mp 1030 1395 5518
intro 5519
dne 5520
mp 5400 1395 5521
intro 5522
gen 5523
mp 1033 1395 5524
intro 5525
dne 5526
intro 5527
gen 5528
gen 5529
mp 1038 5399 5530
intro 5531
+ 148 1
= 5533 17
imp 5534 89
all 5535
imp 5536 89
= 113 148
imp 5538 89
all 5539
imp 5540 89
= 128 146
imp 5542 89
all 5543
imp 5544 89
= 147 5
imp 5546 89
all 5547
imp 5548 89
imp 5549 692
imp 5545 5550
imp 108 1531
imp 1617 5552
all 5553
spec 125 17 1395
spec 5554 70 5555
spec 5551 5 5556
= 128 3545
imp 5558 89
all 5559
imp 5560 89
imp 309 5561
spec 339 17 1395
spec 5562 1 5563
imp 3279 309
imp 97 5565
spec 210 0 1395
spec 5566 1 5567
spec 97 1 1395
mp 97 5568 5569
refl 0
law 5571
subst 191 0 1 1395 5572
mp 191 1395 5573
intro 5574
mp 3279 5570 5575
mp 309 5564 5576
mp 5541 5557 5577
= 148 1
imp 5579 5549
spec 110 70 1395
spec 5580 5 5581
mp 984 5582 1395
mp 5537 5578 5583
intro 5584
* 17 0
mul0 17
law 5587
= 148 318
refl 70
law 5590
subst 5589 1 0 1395 5591
subst 5579 5586 0 5588 5592
= 1 148
subst 5594 70 5 1395 5591
subst 1396 70 0 5593 5595
mp 1787 1395 5596
intro 5597
mp 192 5585 5598
mp 117 1395 5599
intro 5600
gen 5601
mp 986 1395 5602
intro 5603
dne 5604
intro 5605
intro 5606
gen 5607
gen 5608
mp 991 5532 5609
intro 5610
mp 971 1395 1395
intro 5612
intro 5613
mp 973 3126 5614
intro 5615
dne 5616
mp 901 5617 1395
mp 905 5618 1395
intro 5619
intro 5620
intro 5621
gen 5622
gen 5623
gen 5624
mp 983 5611 5625
intro 5626
imp 204 89
spec 221 1 1395
spec 220 5 5629
mp 5628 5630 1395
mp 186 1395 5631
intro 5632
dne 5633
intro 5634
gen 5635
gen 5636
mp 897 5627 5637
intro 5638
imp 1062 89
all 5640
imp 5641 89
imp 891 5642
all 5643
imp 1034 89
all 5645
imp 5646 89
ind 891
spec 5645 51 1395
spec 294 1 1395
mp 294 5649 5650
intro 5651
mp 5647 5648 5652
imp 3361 89
all 5654
imp 5655 89
* 1 17
spec 5654 5657 1395
* 112 572
s 5659
+ 5660 1
= 5661 2277
imp 5662 89
all 5663
imp 5664 89
+ 2282 5659
= 17 5666
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
imp 5665 5671
imp 5672 89
imp 5673 89
imp 3337 5674
imp 5675 89
imp 5676 89
imp 239 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
imp 1112 5685
* 112 579
s 5687
+ 5688 1
= 5689 859
imp 5690 89
all 5691
imp 5692 89
+ 864 5687
= 17 5694
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
imp 5693 5699
imp 5700 89
imp 5701 89
imp 3384 5702
imp 5703 89
imp 5704 89
imp 239 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 946 5713
all 5714
spec 887 17 1395
spec 5715 5 5716
spec 5686 1 5717
mp 845 5718 1395
mp 884 5658 5719
intro 5720
mp 5656 1395 5721
intro 5722
gen 5723
mp 890 1395 5724
intro 5725
dne 5726
intro 5727
gen 5728
mp 5644 5653 5729
gen 5730
mp 893 5639 5731
intro 5732
* 127 572
s 5734
+ 5735 1
= 5736 2277
imp 5737 89
all 5738
imp 5739 89
+ 2282 5734
= 17 5741
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 5740 5746
imp 5747 89
imp 5748 89
imp 3337 5749
imp 5750 89
imp 5751 89
imp 239 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
* 259 579
s 5761
+ 5762 1
= 5763 2359
imp 5764 89
all 5765
imp 5766 89
+ 2364 5761
= 17 5768
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
imp 5767 5773
imp 5774 89
imp 5775 89
imp 4683 5776
imp 5777 89
imp 5778 89
imp 239 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
= 7 441
imp 5788 89
all 5789
imp 5790 89
* 1 441
+ 5792 5
= 572 5793
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
imp 5791 5798
imp 5799 89
imp 5800 258
imp 2353 5801
all 5802
all 5803
imp 5804 89
imp 5775 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 588 258
imp 2436 5813
all 5814
all 5815
imp 5816 89
imp 4795 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
* 17 127
= 780 749
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
imp 746 5831
imp 5832 89
imp 5833 258
imp 740 5834
all 5835
all 5836
imp 5837 89
imp 736 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
all 5846
all 5847
spec 772 5 1395
spec 5848 1 5849
spec 770 363 5850
spec 5825 5826 5851
* 572 747
s 5853
+ 5854 1
= 5855 2442
imp 5856 89
all 5857
imp 5858 89
+ 2447 5853
= 17 5860
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
imp 5859 5865
imp 5866 89
imp 5867 89
imp 4783 5868
imp 5869 89
imp 5870 89
imp 239 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
s 1403
= 169 5880
imp 5881 89
all 5882
imp 5883 89
imp 5884 1322
all 5885
all 5886
* 579 780
s 5888
+ 5889 1
s 2349
* 5891 5
s 5892
= 5890 5893
imp 5894 89
all 5895
imp 5896 89
* 1 5893
+ 5898 5888
= 17 5899
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
imp 5897 5904
imp 5905 89
imp 5906 89
imp 5887 5907
imp 5908 89
imp 5909 89
imp 239 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
= 112 232
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 230 5923
imp 5924 89
= 259 1411
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 1410 5930
imp 5931 89
imp 4976 5932
imp 2436 5933
all 5934
all 5935
= 112 5860
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
imp 5859 5941
imp 5942 89
imp 5943 89
imp 5936 5944
imp 5945 89
imp 5946 89
imp 5925 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
spec 5916 5 1395
spec 5950 1 1395
= 224 5430
imp 5955 89
all 5956
imp 5957 89
+ 5435 51
= 127 5959
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
imp 5958 5964
imp 5965 89
= 296 846
imp 5967 89
all 5968
imp 5969 89
= 296 2264
imp 5971 89
all 5972
imp 5973 89
* 51 127
s 5975
= 7 5976
imp 5977 89
all 5978
imp 5979 89
* 1 5976
+ 5981 5
= 259 5982
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5980 5987
imp 5988 89
imp 5989 5425
imp 5974 5990
spec 5803 0 1395
spec 5991 51 5992
spec 300 259 1395
mp 5970 5993 5994
mp 5966 5995 1395
mp 239 1395 5996
= 5 579
imp 5998 89
* 263 259
s 6000
= 919 6001
imp 6002 89
all 6003
imp 6004 89
* 1 6001
+ 6006 917
= 572 6007
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
imp 6005 6012
imp 6013 89
+ 263 1
= 6015 2349
imp 6016 89
all 6017
imp 6018 89
+ 5097 1
= 6020 2432
imp 6021 89
all 6022
imp 6023 89
* 5097 572
s 6025
= 7 6026
imp 6027 89
all 6028
imp 6029 89
* 1 6026
+ 6031 5
= 579 6032
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
imp 6030 6037
imp 6038 89
* 5097 127
s 6040
= 7 6041
imp 6042 89
all 6043
imp 6044 89
* 1 6041
+ 6046 5
= 259 6047
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
imp 6045 6052
imp 6053 89
imp 6039 6054
imp 6024 6055
* 1 747
imp 756 5800
imp 5884 6058
all 6059
spec 6060 6 1395
spec 6056 6057 6061
= 6020 6
imp 6063 89
all 6064
imp 6065 89
imp 2752 6066
spec 175 6 1395
spec 6067 579 6068
mp 1205 6069 1395
mp 6019 6062 6070
= 722 780
imp 6072 89
all 6073
imp 6074 89
* 363 572
s 6076
= 7 6077
imp 6078 89
all 6079
imp 6080 89
* 1 6077
+ 6082 5
= 579 6083
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
imp 6081 6088
imp 6089 89
= 1406 6026
imp 6091 89
all 6092
imp 6093 89
+ 6031 1404
= 579 6095
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
imp 6094 6100
imp 6101 89
imp 6090 6102
imp 6075 6103
* 263 579
s 6105
= 1309 6106
imp 6107 89
all 6108
imp 6109 89
* 1 6106
+ 6111 1307
= 747 6112
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
imp 6110 6117
imp 6118 89
imp 756 6119
imp 2388 6120
all 6121
spec 6122 5 1395
spec 6104 1 6123
mp 1205 6124 1395
all 6060
s 1306
= 169 6127
imp 6128 89
all 6129
imp 6130 89
imp 6131 790
all 6132
all 6133
= 722 2432
imp 6135 89
all 6136
imp 6137 89
imp 681 6090
imp 6138 6139
imp 6134 6140
s 1451
= 169 6142
imp 6143 89
all 6144
imp 6145 89
* 168 780
s 6147
= 7 6148
imp 6149 89
all 6150
imp 6151 89
* 1 6148
+ 6153 5
= 1403 6154
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 6152 6159
imp 6160 89
imp 6161 756
imp 6146 6162
all 6163
all 6164
imp 5800 756
imp 5884 6166
imp 6165 6167
all 6168
* 168 1403
s 6170
= 7 6171
imp 6172 89
all 6173
imp 6174 89
* 1 6171
+ 6176 5
= 1306 6177
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
imp 6175 6182
imp 6183 89
imp 6184 789
imp 571 6185
all 6186
all 6187
imp 588 789
imp 797 6189
imp 6188 6190
all 6191
all 6192
* 168 1306
s 6194
= 7 6195
imp 6196 89
all 6197
imp 6198 89
* 1 6195
+ 6200 5
= 1451 6201
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
imp 6199 6206
imp 6207 89
= 1403 581
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
imp 578 6213
imp 6214 89
imp 6208 6215
imp 571 6216
all 6217
all 6218
= 747 700
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
imp 698 6224
imp 6225 89
imp 6226 6161
imp 797 6227
imp 6219 6228
all 6229
all 6230
all 6231
* 168 1451
s 6233
= 7 6234
imp 6235 89
all 6236
imp 6237 89
* 1 6234
+ 6239 5
= 1547 6240
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
imp 6238 6245
imp 6246 89
imp 6247 588
imp 571 6248
all 6249
all 6250
imp 804 6184
imp 797 6252
imp 6251 6253
all 6254
all 6255
all 6256
all 6257
= 1632 782
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
imp 779 6263
imp 6264 89
imp 6265 588
imp 571 6266
all 6267
all 6268
= 1451 581
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 578 6274
imp 6275 89
imp 804 6276
imp 797 6277
imp 6269 6278
all 6279
all 6280
all 6281
all 6282
all 6283
spec 813 259 1395
spec 6284 127 6285
spec 6258 112 6286
spec 6232 17 6287
spec 6193 2264 6288
spec 6169 5 6289
spec 6141 1 6290
mp 6126 6291 1395
mp 2353 6292 1395
mp 258 6293 1395
mp 5800 6125 6294
mp 6014 6071 6295
intro 6296
= 25 747
imp 6298 89
all 6299
imp 6300 89
imp 1396 89
imp 6302 2752
imp 121 6303
spec 210 5 1395
spec 6304 579 6305
imp 2823 121
spec 332 5 1395
spec 6307 579 6308
mp 2353 6309 1395
mp 6301 6306 6310
mp 5999 6311 1395
mp 1205 6297 6312
mp 931 1395 6313
intro 6314
* 17 1403
s 6316
+ 6317 1
s 6
* 6319 127
s 6320
= 6318 6321
imp 6322 89
all 6323
imp 6324 89
* 1 6321
+ 6326 6316
= 259 6327
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
imp 6325 6332
imp 6333 89
subst 3410 5 579 1395 3418
s 2432
* 6336 127
s 6337
= 1406 6338
imp 6339 89
all 6340
imp 6341 89
* 1 6338
+ 6343 1404
= 259 6344
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 6342 6349
imp 6350 89
* 2349 112
s 6352
= 7 6353
imp 6354 89
all 6355
imp 6356 89
* 1 6353
+ 6358 5
= 127 6359
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
imp 6357 6364
imp 6365 89
+ 2264 1
= 6367 6353
imp 6368 89
all 6369
imp 6370 89
+ 6358 579
= 127 6372
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
imp 6371 6377
imp 6378 89
+ 2349 1
* 2432 127
s 6381
= 6380 6382
imp 6383 89
all 6384
imp 6385 89
* 1 6382
+ 6387 747
= 259 6388
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
imp 6386 6393
imp 6394 89
= 7 6382
imp 6396 89
all 6397
imp 6398 89
+ 6387 5
= 259 6400
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
imp 6399 6405
imp 6406 89
= 579 1
imp 6407 6408
imp 6395 6409
* 5880 259
s 6411
= 169 6412
imp 6413 89
all 6414
imp 6415 89
* 1 6412
+ 6417 17
= 572 6418
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
imp 6416 6423
imp 6424 89
= 7 6412
imp 6426 89
all 6427
imp 6428 89
+ 6417 5
= 572 6430
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
imp 6429 6435
imp 6436 89
imp 6437 104
imp 6425 6438
all 6439
= 169 6077
imp 6441 89
all 6442
imp 6443 89
+ 6082 17
= 579 6445
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
imp 6444 6450
imp 6451 89
imp 6090 104
imp 6452 6453
all 6454
all 6455
= 747 522
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
imp 520 6461
imp 6462 89
= 747 674
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
imp 673 6468
imp 6469 89
imp 6470 104
imp 6463 6471
all 6472
all 6473
all 6474
spec 687 112 1395
spec 6475 17 6476
spec 6456 579 6477
spec 6440 572 6478
spec 6410 1 6479
* 2349 259
s 6481
= 6367 6482
imp 6483 89
all 6484
imp 6485 89
* 1 6482
+ 6487 579
= 572 6488
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
imp 6486 6493
imp 6494 89
= 6380 2349
imp 6496 89
all 6497
imp 6498 89
+ 2432 1
= 6500 2432
imp 6501 89
all 6502
imp 6503 89
* 2432 572
s 6505
= 7 6506
imp 6507 89
all 6508
imp 6509 89
* 1 6506
+ 6511 5
= 579 6512
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
imp 6510 6517
imp 6518 89
imp 6519 6407
imp 6504 6520
spec 6060 579 1395
spec 6521 572 6522
spec 92 2264 1395
mp 6499 6523 6524
mp 6495 6525 1395
mp 6379 6480 6526
= 169 485
imp 6528 89
all 6529
imp 6530 89
* 1 485
+ 6532 17
= 259 6533
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 6531 6538
imp 6539 89
subst 6540 5 579 1395 1395
mp 6366 6527 6541
subst 6351 572 1 6542 1395
subst 6334 579 5 6335 6543
mp 931 1395 6544
intro 6545
mp 5999 6315 6546
intro 6547
dne 6548
intro 6549
intro 6550
gen 6551
gen 6552
mp 4683 1395 6553
mp 5775 6554 1395
intro 6555
mp 5778 5997 6556
intro 6557
mp 5781 5954 6558
intro 6559
mp 5952 5953 6560
intro 6561
intro 6562
mp 5804 1395 1395
intro 6564
intro 6565
mp 5806 1395 6566
intro 6567
dne 6568
mp 5804 6563 6569
intro 6570
mp 5775 1395 1395
intro 6572
intro 6573
mp 5806 1395 6574
intro 6575
dne 6576
mp 5775 6571 6577
intro 6578
mp 5807 6579 1395
mp 5918 1395 6580
intro 6581
gen 6582
mp 5809 1395 6583
intro 6584
dne 6585
mp 5879 1395 6586
intro 6587
gen 6588
mp 5812 5852 6589
intro 6590
dne 6591
intro 6592
mp 736 1395 1395
intro 6594
intro 6595
mp 835 1395 6596
intro 6597
dne 6598
mp 736 6593 6599
intro 6600
mp 833 1395 1395
intro 6602
intro 6603
mp 835 1395 6604
intro 6605
dne 6606
mp 833 6601 6607
intro 6608
mp 836 1395 1395
intro 6610
intro 6611
mp 838 1395 6612
intro 6613
dne 6614
mp 836 6609 6615
intro 6616
mp 838 1395 5375
intro 6618
dne 6619
mp 239 6617 6620
intro 6621
mp 839 6622 1395
mp 5787 1395 6623
intro 6624
gen 6625
mp 841 1395 6626
intro 6627
dne 6628
mp 5760 1395 6629
intro 6630
gen 6631
mp 844 1395 6632
intro 6633
dne 6634
intro 6635
gen 6636
gen 6637
gen 6638
mp 888 5733 6639
intro 6640
* 363 579
s 6642
= 7 6643
imp 6644 89
all 6645
imp 6646 89
* 1 6643
+ 6648 5
= 747 6649
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 6647 6654
imp 6655 89
imp 6656 89
all 6657
imp 789 89
all 6659
imp 6660 89
= 1403 251
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
imp 249 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
all 6671
spec 400 572 1395
spec 6672 259 6673
spec 6661 5 6674
= 169 6643
imp 6676 89
all 6677
imp 6678 89
+ 6648 17
= 747 6680
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
imp 6679 6685
imp 6686 89
* 618 747
s 6688
= 7 6689
imp 6690 89
all 6691
imp 6692 89
* 1 6689
+ 6694 5
= 780 6695
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
imp 6693 6700
imp 6701 89
* 618 572
s 6703
= 169 6704
imp 6705 89
all 6706
imp 6707 89
* 1 6704
+ 6709 17
= 579 6710
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 6708 6715
imp 6716 89
= 7 6704
imp 6718 89
all 6719
imp 6720 89
+ 6709 5
= 579 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
imp 6721 6727
imp 6728 89
imp 6729 104
imp 6717 6730
* 620 579
s 6732
= 169 6733
imp 6734 89
all 6735
imp 6736 89
* 1 6733
+ 6738 17
= 747 6739
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 6737 6744
imp 6745 89
= 7 6733
imp 6747 89
all 6748
imp 6749 89
+ 6738 5
= 747 6751
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
imp 6750 6756
imp 6757 89
imp 6758 104
imp 6746 6759
all 6760
* 363 747
s 6762
= 169 6763
imp 6764 89
all 6765
imp 6766 89
* 1 6763
+ 6768 17
= 780 6769
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
imp 6767 6774
imp 6775 89
= 7 6763
imp 6777 89
all 6778
imp 6779 89
+ 6768 5
= 780 6781
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
imp 6780 6786
imp 6787 89
imp 6788 104
imp 6776 6789
all 6790
all 6791
= 1403 522
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
imp 520 6797
imp 6798 89
= 1403 674
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
imp 673 6804
imp 6805 89
imp 6806 104
imp 6799 6807
all 6808
all 6809
all 6810
spec 687 259 1395
spec 6811 127 6812
spec 6792 17 6813
spec 6761 1 6814
spec 6731 5 6815
= 619 259
imp 6817 89
all 6818
imp 6819 89
imp 6702 6729
imp 6820 6821
imp 740 6162
all 6823
spec 6824 17 1395
spec 6822 1 6825
mp 2773 6826 1395
mp 6656 6827 1395
mp 5096 6816 6828
mp 5263 6829 1395
subst 6702 1 5 6830 1395
mp 6687 1395 6831
intro 6832
gen 6833
mp 6658 6675 6834
intro 6835
dne 6836
intro 6837
intro 6838
intro 6839
gen 6840
gen 6841
gen 6842
gen 6843
gen 6844
gen 6845
gen 6846
mp 814 6641 6847
intro 6848
imp 428 348
imp 309 6850
all 6851
+ 259 17
+ 6853 1
= 6854 5
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
imp 6852 6859
imp 6860 89
imp 6861 89
imp 309 6862
imp 6863 89
imp 6864 89
all 6865
+ 572 112
+ 6867 1
= 6868 5
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
imp 351 6873
imp 6874 89
imp 6875 89
imp 309 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
spec 361 113 1395
spec 6881 5 6882
imp 789 258
imp 1066 6884
all 6885
all 6886
imp 6887 89
imp 1136 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 756 707
imp 740 6897
all 6898
all 6899
imp 6900 89
all 6901
imp 2555 348
imp 309 6903
all 6904
imp 789 707
imp 1066 6906
all 6907
all 6908
imp 6909 89
all 6910
imp 6911 89
imp 1613 6912
imp 6905 6913
imp 309 6914
imp 6161 707
imp 571 6916
all 6917
all 6918
imp 6919 89
all 6920
imp 6921 89
imp 1698 6922
imp 351 6923
imp 309 6924
all 6925
= 1306 581
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 578 6931
imp 6932 89
imp 6933 707
imp 571 6934
all 6935
all 6936
imp 6937 89
all 6938
imp 6939 89
imp 2181 6940
imp 351 6941
imp 309 6942
all 6943
all 6944
spec 720 127 1395
spec 6945 112 6946
spec 6926 17 6947
spec 6915 1 6948
mp 309 6949 1395
mp 6852 6950 1395
= 1285 6853
imp 6952 89
all 6953
imp 6954 89
= 1341 6867
imp 6956 89
all 6957
imp 6958 89
imp 6872 1613
imp 6959 6960
= 1486 17
imp 6962 89
all 6963
imp 6964 89
imp 108 1698
imp 6965 6966
all 6967
spec 125 127 1395
spec 6968 4362 6969
spec 6961 1 6970
= 4362 4362
spec 6953 5 1395
refl 4362
law 6974
mp 6972 6973 6975
intro 6976
mp 6955 6971 6977
mp 6858 6978 1395
mp 1531 6951 6979
imp 6161 258
imp 1205 6981
all 6982
all 6983
imp 6984 89
imp 2205 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
* 620 112
s 6994
= 619 6995
imp 6996 89
all 6997
imp 6998 89
* 1 6995
+ 7000 127
= 5 7001
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 6999 7006
imp 7007 89
= 127 5793
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 5791 7013
imp 7014 89
= 112 5793
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
imp 5791 7020
imp 7021 89
imp 7015 7022
imp 1066 7023
all 7024
all 7025
imp 7026 89
imp 7008 7027
imp 7028 89
imp 7029 89
all 7030
imp 2555 476
imp 309 7032
all 7033
= 8 572
imp 7035 89
all 7036
imp 7037 89
imp 7038 557
imp 309 7039
all 7040
* 846 127
s 7042
= 169 7043
imp 7044 89
all 7045
imp 7046 89
* 1 7043
+ 7048 17
= 5 7049
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
imp 7047 7054
imp 7055 89
= 259 581
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
imp 578 7061
imp 7062 89
imp 7063 595
imp 1205 7064
all 7065
all 7066
imp 7067 89
imp 7056 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 344 7073
imp 7041 7074
imp 553 7075
imp 344 432
imp 309 7077
all 7078
= 5 5256
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 5255 7084
imp 7085 89
= 572 749
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
imp 746 7091
imp 7092 89
= 112 749
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
imp 746 7098
imp 7099 89
imp 7093 7100
imp 571 7101
all 7102
all 7103
imp 7104 89
imp 7086 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 428 7110
imp 7079 7111
imp 424 7112
all 7113
spec 611 1 1395
spec 610 5 7115
spec 7114 112 7116
spec 7076 17 7117
mp 305 7118 1395
mp 7034 7119 1395
= 6868 17
imp 7121 89
all 7122
imp 7123 89
= 113 6867
imp 7125 89
all 7126
imp 7127 89
+ 579 127
= 128 7129
imp 7130 89
all 7131
imp 7132 89
+ 7129 1
= 7134 5
imp 7135 89
all 7136
imp 7137 89
imp 7138 692
imp 7133 7139
spec 5554 6853 5555
spec 7140 5 7141
+ 17 259
= 7143 6853
spec 7126 259 1395
spec 4310 259 4311
mp 7144 7145 7146
intro 7147
mp 7128 7142 7148
mp 7124 7149 1395
mp 117 7120 7150
imp 6184 258
imp 2306 7152
all 7153
all 7154
imp 7155 89
imp 2871 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
spec 7162 1 1395
imp 789 7022
imp 1066 7166
all 7167
all 7168
imp 7169 89
imp 7008 7170
imp 7171 89
spec 6988 17 1395
mp 7008 1395 1395
= 259 6083
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
imp 6081 7179
imp 7180 89
= 127 6083
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
imp 6081 7186
imp 7187 89
imp 7181 7188
imp 5142 7189
= 259 749
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
imp 746 7195
imp 7196 89
imp 7093 7197
imp 2306 7198
all 7199
spec 7200 5 1395
spec 7190 1 7201
mp 1066 7202 1395
* 363 780
s 7204
= 7 7205
imp 7206 89
all 7207
imp 7208 89
* 1 7205
+ 7210 5
= 1403 7211
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
imp 7209 7216
imp 7217 89
imp 7218 7181
imp 5142 7219
imp 6184 7093
imp 2306 7221
all 7222
spec 7223 5 1395
spec 7220 1 7224
mp 1066 7225 1395
mp 789 7226 1395
mp 7015 7203 7227
intro 7228
intro 7229
gen 7230
gen 7231
mp 7169 7174 7232
intro 7233
mp 7172 7173 7234
intro 7235
mp 6990 7165 7236
intro 7237
intro 7238
mp 7026 1395 1395
intro 7240
intro 7241
mp 7028 1395 7242
intro 7243
dne 7244
mp 7026 7239 7245
intro 7246
intro 7174
intro 7248
mp 7028 1395 7249
intro 7250
dne 7251
mp 7008 7247 7252
intro 7253
mp 7029 7254 1395
mp 7164 1395 7255
intro 7256
gen 7257
mp 7031 7151 7258
intro 7259
dne 7260
mp 6993 1395 7261
intro 7262
gen 7263
mp 6902 6980 7264
intro 7265
dne 7266
intro 7267
mp 6858 1395 1395
intro 7269
intro 7270
mp 6860 1395 7271
intro 7272
dne 7273
mp 6858 7268 7274
intro 7275
mp 6852 1395 1395
intro 7277
intro 7278
mp 6860 1395 7279
intro 7280
dne 7281
mp 6852 7276 7282
intro 7283
mp 6861 1395 1395
intro 7285
intro 7286
mp 6863 1395 7287
intro 7288
dne 7289
mp 6861 7284 7290
intro 7291
mp 309 1395 1395
intro 7293
intro 7294
mp 6863 1395 7295
intro 7296
dne 7297
mp 309 7292 7298
intro 7299
mp 6864 7300 1395
mp 6896 1395 7301
intro 7302
gen 7303
mp 6866 6883 7304
intro 7305
dne 7306
gen 7307
gen 7308
gen 7309
gen 7310
mp 773 6849 7311
intro 7312
imp 756 7022
imp 2251 7314
all 7315
all 7316
imp 7317 89
all 7318
imp 7319 89
imp 344 7320
all 7321
spec 7321 5 1395
mp 1786 7323 1878
intro 7324
= 169 618
imp 7326 89
all 7327
imp 7328 89
imp 7329 7314
all 7330
all 7331
imp 7332 89
all 7333
imp 7334 89
imp 483 7335
imp 7321 7336
all 7337
= 2 17
imp 7339 89
all 7340
imp 7341 89
imp 243 708
all 7343
all 7344
imp 7345 89
all 7346
imp 7347 89
imp 7342 7348
ind 7321
= 0 251
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
imp 249 7355
imp 7356 89
imp 5800 7357
imp 243 7358
all 7359
all 7360
spec 7346 0 1395
= 722 0
imp 7363 89
all 7364
imp 7365 89
imp 97 2752
imp 7366 7367
spec 3046 0 3047
spec 7368 5 7369
mp 243 7370 1395
mp 7342 7371 3065
mp 3036 3037 7372
intro 7373
dne 7374
intro 7375
intro 7376
gen 7377
gen 7378
mp 7361 7362 7379
intro 7380
intro 7381
mp 7349 7350 7382
mp 344 1395 1395
= 169 620
imp 7385 89
all 7386
imp 7387 89
imp 789 595
imp 7388 7389
all 7390
all 7391
imp 7392 89
all 7393
imp 7394 89
imp 6090 89
all 7396
imp 756 89
all 7398
imp 7399 89
= 780 251
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
imp 249 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
all 7410
spec 400 259 1395
spec 7411 127 7412
spec 7400 5 7413
imp 6161 7100
imp 850 7415
all 7416
all 7417
imp 7418 89
all 7419
imp 7420 89
* 618 259
s 7422
= 169 7423
imp 7424 89
all 7425
imp 7426 89
* 1 7423
+ 7428 17
= 5 7429
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
imp 7427 7434
imp 7435 89
imp 7197 7100
imp 740 7437
all 7438
all 7439
imp 7440 89
imp 7436 7441
imp 7442 89
imp 7443 89
all 7444
= 59 572
imp 7446 89
all 7447
imp 7448 89
imp 2555 7449
imp 309 7450
all 7451
* 620 572
s 7453
= 169 7454
imp 7455 89
all 7456
imp 7457 89
* 1 7454
+ 7459 17
= 5 7460
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
imp 7458 7465
imp 7466 89
= 572 782
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
imp 779 7472
imp 7473 89
= 112 782
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
imp 779 7479
imp 7480 89
imp 7474 7481
imp 1066 7482
all 7483
all 7484
imp 7485 89
imp 7467 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 2555 7491
imp 7452 7492
imp 1266 7493
= 296 572
imp 7495 89
all 7496
imp 7497 89
= 59 579
imp 7499 89
all 7500
imp 7501 89
imp 344 7502
imp 309 7503
all 7504
= 5 6680
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
imp 6679 7510
imp 7511 89
= 579 6154
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
imp 6152 7517
imp 7518 89
= 112 6154
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
imp 6152 7524
imp 7525 89
imp 7519 7526
imp 571 7527
all 7528
all 7529
imp 7530 89
imp 7512 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 7038 7536
imp 7505 7537
imp 7498 7538
all 7539
= 747 581
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
imp 578 7545
imp 7546 89
imp 7547 595
imp 571 7548
all 7549
all 7550
imp 7551 89
imp 567 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 344 7557
imp 560 7558
imp 553 7559
all 7560
all 7561
spec 611 5 1395
spec 7562 112 7563
spec 7540 17 7564
spec 7494 1 7565
mp 424 7566 1395
= 8 579
imp 7568 89
all 7569
imp 7570 89
imp 7571 7449
imp 309 7572
spec 7573 1 1395
mp 309 7574 1395
= 128 572
imp 7576 89
all 7577
imp 7578 89
= 25 259
imp 7580 89
all 7581
imp 7582 89
imp 1531 108
imp 7583 7584
spec 125 1 1395
spec 124 112 7586
spec 7585 259 7587
mp 428 7588 1395
mp 7579 7589 1395
mp 7038 7575 7590
intro 7591
intro 7592
gen 7593
mp 435 7567 7594
= 1486 127
imp 7596 89
all 7597
imp 7598 89
imp 2181 108
imp 6301 7600
spec 124 572 7586
spec 7601 112 7602
* 618 579
s 7604
= 7 7605
imp 7606 89
all 7607
imp 7608 89
* 1 7605
+ 7610 5
= 747 7611
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 7609 7616
imp 7617 89
= 8 747
imp 7619 89
all 7620
imp 7621 89
imp 7618 7622
= 8 780
imp 7624 89
all 7625
imp 7626 89
imp 789 7627
all 7628
= 8 1403
imp 7630 89
all 7631
imp 7632 89
imp 6668 7633
all 7634
all 7635
spec 616 572 1395
spec 7636 259 7637
spec 7629 17 7638
spec 7623 1 7639
mp 6090 7640 1395
mp 7571 7603 7641
mp 7599 7642 1395
mp 428 7595 7643
imp 6184 7481
imp 2268 7645
all 7646
all 7647
imp 7648 89
all 7649
imp 7650 89
spec 7649 1 1395
= 5 259
imp 7653 89
= 722 579
imp 7655 89
all 7656
imp 7657 89
= 572 6781
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
imp 6780 7663
imp 7664 89
= 127 6781
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
imp 6780 7670
imp 7671 89
imp 7665 7672
imp 7658 7673
= 259 6154
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 6152 7679
imp 7680 89
imp 7519 7681
imp 1205 7682
all 7683
spec 7684 5 1395
spec 7674 1 7685
mp 740 7686 1395
* 363 1403
s 7688
= 7 7689
imp 7690 89
all 7691
imp 7692 89
* 1 7689
+ 7694 5
= 1306 7695
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
imp 7693 7700
imp 7701 89
imp 7702 7665
imp 7658 7703
imp 6208 7519
imp 1205 7705
all 7706
spec 7707 5 1395
spec 7704 1 7708
mp 740 7709 1395
mp 6161 7710 1395
mp 7197 7687 7711
intro 7712
= 25 572
imp 7714 89
all 7715
imp 7716 89
spec 6304 259 6305
spec 6307 259 6308
mp 850 7719 1395
mp 7717 7718 7720
mp 7654 7721 1395
mp 740 7713 7722
mp 7100 1395 7723
intro 7724
* 6 747
s 7726
= 169 7727
imp 7728 89
all 7729
imp 7730 89
* 1 7727
+ 7732 17
= 127 7733
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
imp 7731 7738
imp 7739 89
subst 3410 5 259 1395 3418
* 846 780
s 7742
= 7 7743
imp 7744 89
all 7745
imp 7746 89
* 1 7743
+ 7748 5
= 1403 7749
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
imp 7747 7754
imp 7755 89
* 2264 747
s 7757
= 7 7758
imp 7759 89
all 7760
imp 7761 89
* 1 7758
+ 7763 5
= 127 7764
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 7762 7769
imp 7770 89
= 619 7743
imp 7772 89
all 7773
imp 7774 89
+ 7748 127
= 1403 7776
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
imp 7775 7781
imp 7782 89
* 2264 1403
s 7784
= 2193 7785
imp 7786 89
all 7787
imp 7788 89
* 1 7785
+ 7790 259
= 1306 7791
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
imp 7789 7796
imp 7797 89
= 7 7785
imp 7799 89
all 7800
imp 7801 89
+ 7790 5
= 1306 7803
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
imp 7802 7808
imp 7809 89
imp 7810 4829
imp 7798 7811
* 2349 1306
s 7813
= 169 7814
imp 7815 89
all 7816
imp 7817 89
* 1 7814
+ 7819 17
= 1451 7820
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 7818 7825
imp 7826 89
= 7 7814
imp 7828 89
all 7829
imp 7830 89
+ 7819 5
= 1451 7832
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
imp 7831 7837
imp 7838 89
imp 7839 104
imp 7827 7840
all 7841
* 363 1451
s 7843
= 169 7844
imp 7845 89
all 7846
imp 7847 89
* 1 7844
+ 7849 17
= 1547 7850
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
imp 7848 7855
imp 7856 89
= 7 7844
imp 7858 89
all 7859
imp 7860 89
+ 7849 5
= 1547 7862
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
imp 7861 7867
imp 7868 89
imp 7869 104
imp 7857 7870
all 7871
all 7872
= 1632 522
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
imp 520 7878
imp 7879 89
= 1632 674
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
imp 673 7885
imp 7886 89
imp 7887 104
imp 7880 7888
all 7889
all 7890
all 7891
spec 687 780 1395
spec 7892 747 7893
spec 7873 259 7894
spec 7842 112 7895
spec 7812 1 7896
mp 7783 7897 1395
mp 7756 7898 1395
subst 7771 112 1 7899 1395
intro 7900
* 6 1403
s 7902
= 169 7903
imp 7904 89
all 7905
imp 7906 89
* 1 7903
+ 7908 17
= 1306 7909
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
imp 7907 7914
imp 7915 89
= 1 572
refl 259
law 7918
subst 7917 259 5 7741 7919
subst 7916 5 259 7920 1395
mp 7756 7901 7921
subst 7740 259 5 7741 7922
mp 7100 1395 7923
intro 7924
mp 7654 7725 7925
intro 7926
dne 7927
intro 7928
intro 7929
gen 7930
gen 7931
mp 7418 7652 7932
intro 7933
intro 7934
mp 7440 1395 1395
intro 7936
intro 7937
mp 7442 1395 7938
intro 7939
dne 7940
mp 7440 7935 7941
intro 7942
mp 7436 1395 1395
intro 7944
intro 7945
mp 7442 1395 7946
intro 7947
dne 7948
mp 7436 7943 7949
intro 7950
mp 7443 7951 1395
mp 7651 1395 7952
intro 7953
gen 7954
mp 7445 7644 7955
intro 7956
dne 7957
mp 7421 1395 7958
intro 7959
gen 7960
mp 7397 7414 7961
intro 7962
dne 7963
mp 7395 1395 7964
intro 7965
gen 7966
mp 7319 7384 7967
intro 7968
dne 7969
intro 7970
= 25 168
imp 7972 89
all 7973
imp 7974 89
imp 186 108
imp 7975 7976
spec 124 193 7586
spec 7977 17 7978
spec 102 1 1395
mp 102 7979 7980
mp 483 7981 1395
mp 344 7971 7982
intro 7983
intro 7984
gen 7985
mp 7338 7383 7986
mp 7322 7325 7987
intro 7988
intro 7989
intro 7990
gen 7991
gen 7992
gen 7993
gen 7994
mp 721 7313 7995
intro 7996
+ 530 5
= 7998 259
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
imp 673 8003
imp 8004 89
+ 530 17
= 8006 259
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
imp 520 8011
imp 8012 89
= 722 7423
imp 8014 89
all 8015
imp 8016 89
* 7423 1
+ 8018 112
= 8019 572
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
imp 8017 8024
imp 8025 89
= 7 7423
imp 8027 89
all 8028
imp 8029 89
+ 8018 5
= 8031 572
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
imp 8030 8036
imp 8037 89
imp 8038 1396
imp 8026 8039
* 7454 1
+ 8041 17
= 8042 579
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
imp 7458 8047
imp 8048 89
= 7 7454
imp 8050 89
all 8051
imp 8052 89
+ 8041 5
= 8054 579
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
imp 8053 8059
imp 8060 89
imp 8061 104
imp 8049 8062
all 8063
= 644 747
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
imp 643 8069
imp 8070 89
= 369 747
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
imp 367 8076
imp 8077 89
imp 8078 104
imp 8071 8079
all 8080
all 8081
spec 663 127 1395
spec 8082 244 8083
spec 8064 5 8084
spec 8040 1 8085
+ 7428 5
= 572 8087
imp 8088 89
all 8089
imp 8090 89
imp 8091 89
imp 8030 8092
imp 8093 89
imp 8094 8038
* 574 1
+ 8096 5
= 8097 579
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
imp 578 8102
imp 8103 89
imp 588 8104
all 8105
= 747 251
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
imp 249 8111
imp 8112 89
= 383 747
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
imp 249 8118
imp 8119 89
imp 8113 8120
all 8121
all 8122
spec 668 127 1395
spec 8123 112 8124
spec 8106 17 8125
spec 8095 5 8126
mp 529 8127 1395
mp 8013 8086 8128
spec 8095 1 8126
mp 681 8130 1395
mp 8005 8129 8131
intro 8132
intro 8133
gen 8134
gen 8135
gen 8136
gen 8137
gen 8138
mp 688 7997 8139
intro 8140
mp 249 1395 1395
intro 8142
intro 8143
mp 257 1395 8144
intro 8145
dne 8146
mp 249 1395 8147
mp 255 1395 1395
intro 8149
intro 8150
mp 257 1395 8151
intro 8152
dne 8153
spec 8008 1 1395
* 488 5
+ 8156 17
= 8157 1
= 1 259
refl 127
law 8160
subst 8159 127 251 1395 8161
= 8157 42
= 530 521
spec 66 245 1395
spec 8164 1 8165
refl 383
law 8167
subst 8163 382 250 8166 8168
subst 8158 251 127 8162 8169
mp 384 8155 8170
intro 8171
mp 8010 1395 8172
intro 8173
gen 8174
mp 254 8154 8175
intro 8176
dne 8177
mp 387 8148 8178
intro 8179
intro 8180
gen 8181
gen 8182
gen 8183
gen 8184
mp 669 8141 8185
intro 8186
imp 630 89
all 8188
+ 625 17
= 626 8190
+ 1 127
= 8192 4309
= 127 112
imp 8193 8194
= 4288 13
= 259 5
imp 8196 8197
all 8198
spec 46 112 1395
spec 8199 17 8200
spec 8195 625 8201
+ 4953 127
= 8203 1
= 572 1
* 620 1
+ 8206 112
+ 4953 112
= 8207 8208
= 722 620
imp 8210 89
all 8211
imp 8212 89
= 619 846
imp 8214 89
all 8215
imp 8216 89
+ 1086 112
= 8218 572
+ 8206 127
= 8220 572
imp 8221 204
imp 8219 8222
imp 8217 8223
= 2193 2264
imp 8225 89
all 8226
imp 8227 89
+ 1209 127
= 8229 579
* 846 1
+ 8231 259
= 8232 579
imp 8233 204
imp 8230 8234
imp 8228 8235
all 8236
= 2859 2349
imp 8238 89
all 8239
imp 8240 89
+ 2310 259
= 8242 747
* 2264 1
+ 8244 17
= 8245 747
imp 8246 204
imp 8243 8247
imp 8241 8248
all 8249
all 8250
= 619 2432
imp 8252 89
all 8253
imp 8254 89
+ 2392 112
= 8256 780
* 2349 1
+ 8258 17
= 8259 780
imp 8260 204
imp 8257 8261
imp 8255 8262
all 8263
all 8264
all 8265
= 626 1403
= 629 1403
imp 8268 204
imp 8267 8269
imp 624 8270
all 8271
all 8272
all 8273
all 8274
spec 638 259 1395
spec 8275 127 8276
spec 8266 17 8277
spec 8251 112 8278
spec 8237 1 8279
spec 8224 5 8280
mp 8213 8281 1395
mp 630 8282 1395
mp 627 8283 1395
mp 108 1400 8284
= 2193 846
imp 8286 89
all 8287
imp 8288 89
= 8203 572
= 8207 572
imp 8291 344
imp 8290 8292
imp 8289 8293
= 2859 2264
imp 8295 89
all 8296
imp 8297 89
+ 1209 259
= 8299 579
+ 8231 127
= 8301 579
imp 8302 204
imp 8300 8303
imp 8298 8304
all 8305
= 6367 2349
imp 8307 89
all 8308
imp 8309 89
+ 2310 572
= 8311 747
imp 8312 8247
imp 8310 8313
all 8314
all 8315
spec 8266 112 8277
spec 8316 17 8317
spec 8306 5 8318
spec 8294 1 8319
mp 624 8320 1395
mp 627 8321 1395
mp 630 8322 1395
mp 204 8285 8323
subst 3410 5 1 8324 3418
subst 1976 1 5 8325 2061
refl 8190
law 8327
subst 8209 5 1 8326 8328
= 1 8218
refl 629
law 8331
subst 8330 629 259 1395 8332
subst 8205 629 8190 8329 8333
subst 8204 259 8190 8334 1395
mp 8191 8202 8335
mp 4828 1395 8336
intro 8337
gen 8338
mp 8189 1395 8339
intro 8340
dne 8341
mp 37 1395 8342
intro 8343
gen 8344
mp 647 1395 8345
intro 8346
dne 8347
intro 8348
mp 655 1395 1395
intro 8350
intro 8351
mp 657 1395 8352
intro 8353
dne 8354
mp 655 8349 8355
intro 8356
mp 367 1395 1395
intro 8358
intro 8359
mp 657 1395 8360
intro 8361
dne 8362
mp 367 8357 8363
intro 8364
mp 658 8365 1395
intro 8366
mp 648 1395 1395
intro 8368
intro 8369
mp 650 1395 8370
intro 8371
dne 8372
mp 648 8367 8373
intro 8374
mp 643 1395 1395
intro 8376
intro 8377
mp 650 1395 8378
intro 8379
dne 8380
mp 643 8375 8381
intro 8382
mp 651 8383 1395
intro 8384
intro 8385
gen 8386
gen 8387
gen 8388
gen 8389
mp 664 8187 8390
intro 8391
s 8203
+ 8393 1
= 8394 8203
imp 8395 89
all 8396
imp 8397 89
spec 181 626 1395
+ 8218 1
= 8400 8203
imp 8401 89
all 8402
imp 8403 89
= 8394 8218
imp 8405 89
all 8406
imp 8407 89
+ 5301 259
s 8409
+ 8410 1
* 846 17
+ 8412 127
= 8411 8413
imp 8414 89
all 8415
imp 8416 89
+ 8413 1
= 8418 5
imp 8419 89
all 8420
imp 8421 89
= 8411 5
imp 8423 89
all 8424
imp 8425 89
imp 8422 8426
imp 8417 8427
* 2264 127
+ 8429 572
s 8430
+ 8431 1
= 8432 17
imp 8433 89
all 8434
imp 8435 89
= 8432 5
imp 8437 89
all 8438
imp 8439 89
imp 108 8440
imp 8436 8441
all 8442
s 626
spec 125 8444 1395
spec 8443 629 8445
spec 8428 626 8446
+ 4953 620
+ 8448 1
= 8449 8218
imp 8450 89
all 8451
imp 8452 89
= 8394 8448
imp 8454 89
all 8455
imp 8456 89
+ 5301 846
= 8411 8458
imp 8459 89
all 8460
imp 8461 89
+ 8458 1
= 8463 5
imp 8464 89
all 8465
imp 8466 89
imp 8467 8426
imp 8462 8468
+ 625 618
spec 8443 8470 8445
spec 8469 629 8471
+ 4953 618
+ 8473 1
= 8474 8448
imp 8475 89
all 8476
imp 8477 89
= 8394 8473
imp 8479 89
all 8480
imp 8481 89
+ 5301 620
= 8411 8483
imp 8484 89
all 8485
imp 8486 89
+ 8483 1
= 8488 5
imp 8489 89
all 8490
imp 8491 89
imp 8492 8426
imp 8487 8493
+ 625 363
spec 8443 8495 8445
spec 8494 8470 8496
= 8444 8495
= 8393 1
imp 8499 8426
spec 110 8444 1395
spec 8500 8495 8501
= 1 8473
addS 625 112
law 8504
refl 8495
law 8506
subst 8503 8495 8444 8505 8507
mp 8498 8502 8508
mp 8482 8497 8509
+ 4953 1
= 8511 4953
imp 8512 89
all 8513
imp 8514 89
+ 5301 1
= 8516 5301
imp 8517 89
all 8518
imp 8519 89
+ 5301 5
= 8488 8521
imp 8522 89
all 8523
imp 8524 89
imp 2841 8525
imp 8520 8526
+ 8429 1
= 8528 8429
imp 8529 89
all 8530
imp 8531 89
+ 8429 17
+ 8533 1
+ 8429 5
= 8534 8535
imp 8536 89
all 8537
imp 8538 89
imp 108 8539
imp 8532 8540
all 8541
+ 6481 1
= 8543 112
imp 8544 89
all 8545
imp 8546 89
+ 6481 17
+ 8548 1
= 8549 135
imp 8550 89
all 8551
imp 8552 89
imp 108 8553
imp 8547 8554
all 8555
all 8556
spec 144 625 1395
spec 8557 625 8558
spec 8542 363 8559
spec 8527 618 8560
spec 92 625 1395
mp 8515 8561 8562
mp 624 8563 1395
mp 8478 8510 8564
mp 8457 8472 8565
+ 1086 1
= 8567 8218
imp 8568 89
all 8569
imp 8570 89
= 8449 1086
imp 8572 89
all 8573
imp 8574 89
= 8463 8412
imp 8576 89
all 8577
imp 8578 89
+ 8412 1
= 8580 5
imp 8581 89
all 8582
imp 8583 89
imp 8584 8467
imp 8579 8585
+ 8429 2264
+ 8587 1
= 8588 17
imp 8589 89
all 8590
imp 8591 89
= 8588 5
imp 8593 89
all 8594
imp 8595 89
imp 108 8596
imp 8592 8597
all 8598
spec 125 8470 1395
spec 8599 628 8600
spec 8586 629 8601
* 620 168
+ 8603 1
= 8604 1086
imp 8605 89
all 8606
imp 8607 89
= 8449 8603
imp 8609 89
all 8610
imp 8611 89
* 846 363
= 8463 8613
imp 8614 89
all 8615
imp 8616 89
+ 8613 1
= 8618 5
imp 8619 89
all 8620
imp 8621 89
imp 8622 8467
imp 8617 8623
* 618 6
spec 8599 8625 8600
spec 8624 628 8626
= 8470 8625
= 8448 1
imp 8629 8467
spec 110 8470 1395
spec 8630 8625 8631
= 1 8603
mulS 618 5
law 8634
refl 8625
law 8636
subst 8633 8625 8470 8635 8637
mp 8628 8632 8638
mp 8612 8627 8639
= 8618 1209
imp 8641 89
all 8642
imp 8643 89
imp 2752 8644
imp 5300 8645
= 6367 2264
imp 8647 89
all 8648
imp 8649 89
* 2264 17
+ 8651 1
= 8652 2310
imp 8653 89
all 8654
imp 8655 89
imp 108 8656
imp 8650 8657
all 8658
= 6380 112
imp 8660 89
all 8661
imp 8662 89
* 2349 17
+ 8664 1
= 8665 148
imp 8666 89
all 8667
imp 8668 89
imp 108 8669
imp 8663 8670
all 8671
all 8672
spec 157 618 1395
spec 8673 618 8674
spec 8659 6 8675
spec 8646 1 8676
mp 5296 8677 5334
mp 186 8678 1395
mp 8608 8640 8679
mp 8575 8602 8680
= 629 629
spec 8569 17 1395
mp 8682 8683 8332
intro 8684
mp 8571 8681 8685
mp 8453 8566 8686
mp 8408 8447 8687
= 629 626
= 8218 1
imp 8690 8422
spec 110 629 1395
spec 8691 626 8692
= 1 8203
refl 626
law 8695
subst 8694 626 259 1395 8696
subst 8690 259 626 8697 1395
mp 8689 8693 8698
mp 8404 8688 8699
mp 8398 8399 8700
intro 8701
mp 186 8702 5631
intro 8703
dne 8704
intro 8705
intro 8706
intro 8707
gen 8708
gen 8709
gen 8710
gen 8711
gen 8712
gen 8713
mp 639 8392 8714
intro 8715
+ 5 250
= 8717 127
spec 7581 250 1395
* 5 488
+ 17 8720
= 8721 1
= 25 42
spec 15 5 1395
spec 8723 250 8724
subst 8722 251 127 8162 8725
mp 8718 8719 8726
intro 8727
mp 7583 1395 8728
intro 8729
gen 8730
mp 254 8154 8731
intro 8732
dne 8733
intro 8734
gen 8735
gen 8736
gen 8737
gen 8738
mp 617 8716 8739
intro 8740
* 6 259
s 8742
* 8743 1
* 7423 17
s 8745
= 8744 8746
imp 8747 89
all 8748
imp 8749 89
imp 950 8750
all 8751
imp 8752 89
all 8753
imp 204 432
imp 309 8755
all 8756
* 6 572
s 8758
* 8759 1
* 6077 17
s 8761
= 8760 8762
imp 8763 89
all 8764
imp 8765 89
imp 483 8766
all 8767
imp 8768 89
all 8769
imp 8770 89
imp 8757 8771
imp 424 8772
spec 502 17 1395
spec 8773 5 8774
mp 553 8775 1395
mp 560 8776 1395
+ 7428 112
= 5 8778
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
imp 8017 8783
imp 8784 89
imp 756 7100
imp 740 8786
all 8787
all 8788
imp 8789 89
imp 8785 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
s 8156
* 487 259
+ 8797 17
* 8796 8798
+ 259 8799
= 8800 522
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
imp 520 8805
imp 8806 89
* 7454 112
s 8808
* 7453 579
+ 8810 127
* 8809 8811
+ 579 8812
= 8813 581
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
imp 578 8818
imp 8819 89
imp 588 8820
imp 571 8821
all 8822
all 8823
imp 8824 89
imp 8807 8825
imp 8826 89
s 382
* 244 127
+ 8829 5
* 8828 8830
+ 127 8831
spec 8793 8832 1395
= 25 487
imp 8834 89
all 8835
imp 8836 89
imp 121 2823
spec 175 5 1395
spec 8838 244 8839
= 128 487
imp 8841 89
all 8842
imp 8843 89
= 25 127
imp 8845 89
all 8846
imp 8847 89
= 113 259
imp 8849 89
all 8850
imp 8851 89
imp 1531 121
imp 8852 8853
imp 108 692
imp 1852 8855
all 8856
spec 125 5 1395
spec 8857 112 8858
spec 8854 244 8859
mp 8848 8860 1395
+ 5975 1
= 8862 487
imp 8863 89
all 8864
imp 8865 89
= 128 5975
imp 8867 89
all 8868
imp 8869 89
* 51 259
= 1285 8871
imp 8872 89
all 8873
imp 8874 89
+ 8871 1
= 8876 5
imp 8877 89
all 8878
imp 8879 89
imp 8880 1531
imp 8875 8881
spec 2715 5429 2716
spec 8882 244 8883
= 112 5429
imp 4829 1531
spec 110 112 1395
spec 8886 5429 8887
= 1 5975
spec 56 112 1395
refl 5429
law 8891
subst 8889 5429 112 8890 8892
mp 8885 8888 8893
mp 8870 8884 8894
= 296 363
imp 8896 89
all 8897
imp 8898 89
= 296 618
imp 8900 89
all 8901
imp 8902 89
= 8876 625
imp 8904 89
all 8905
imp 8906 89
imp 1531 8907
imp 8903 8908
= 296 620
imp 8910 89
all 8911
imp 8912 89
+ 5039 1
= 8914 1086
imp 8915 89
all 8916
imp 8917 89
imp 108 8918
imp 8913 8919
all 8920
= 8914 148
imp 8922 89
all 8923
imp 8924 89
imp 108 8925
imp 553 8926
all 8927
all 8928
spec 157 51 1395
spec 8929 168 8930
spec 8921 112 8931
spec 8909 112 8932
spec 300 17 1395
mp 8899 8933 8934
spec 92 112 1395
mp 1938 8935 8936
mp 8866 8895 8937
mp 8844 8861 8938
mp 8837 8840 8939
mp 520 1395 8940
* 1 8830
+ 8942 127
* 8943 245
+ 8944 5
= 8832 8945
spec 8802 8943 1395
s 530
* 8948 8798
+ 259 8949
* 1 8798
+ 8951 259
* 8952 488
+ 8953 17
= 8950 8954
s 8018
* 7422 572
+ 8957 5
* 8956 8958
+ 572 8959
* 1 8958
+ 8961 572
* 8962 7423
+ 8963 5
= 8960 8964
all 8965
s 8041
* 7453 17
+ 8968 5
* 8967 8969
+ 17 8970
* 1 8969
+ 8972 17
* 8973 7454
+ 8974 5
= 8971 8975
all 8976
all 8977
spec 515 244 1395
spec 8978 127 8979
spec 8966 5 8980
spec 8955 1 8981
mp 8946 8947 8982
intro 8983
mp 8804 8941 8984
intro 8985
mp 8807 1395 8986
= 8096 8812
imp 8988 89
all 8989
imp 8990 89
* 6643 1
= 8992 5
imp 8993 89
all 8994
imp 8995 89
+ 747 5
= 8997 6680
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
imp 6679 9002
imp 9003 89
imp 8996 9004
imp 6687 9005
+ 8957 112
* 8746 9007
= 169 6689
imp 9009 89
all 9010
imp 9011 89
+ 6694 17
= 780 9013
imp 9014 89
all 9015
imp 9016 89
imp 9017 89
imp 9012 9018
imp 9019 89
* 6689 1
= 9021 5
imp 9022 89
all 9023
imp 9024 89
+ 780 5
= 9026 9013
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
imp 9012 9031
imp 9032 89
imp 9025 9033
imp 9020 9034
all 9035
= 169 7205
imp 9037 89
all 9038
imp 9039 89
+ 7210 17
= 1403 9041
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
imp 9040 9046
imp 9047 89
* 7205 1
= 9049 5
imp 9050 89
all 9051
imp 9052 89
+ 1403 5
= 9054 9041
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
imp 9040 9059
imp 9060 89
imp 9053 9061
imp 9048 9062
all 9063
all 9064
= 1306 522
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
imp 520 9070
imp 9071 89
+ 1306 5
= 9073 522
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
imp 520 9078
imp 9079 89
imp 534 9080
imp 9072 9081
all 9082
all 9083
all 9084
spec 548 572 1395
spec 9085 259 9086
spec 9065 5 9087
spec 9036 1 9088
spec 9006 9008 9089
mp 588 9090 1395
= 8096 8809
imp 9092 89
all 9093
imp 9094 89
* 846 579
s 9096
* 9097 127
s 9098
= 8992 9099
imp 9100 89
all 9101
imp 9102 89
* 9099 5
= 8992 9104
imp 9105 89
all 9106
imp 9107 89
imp 9103 9108
= 9021 17
imp 9110 89
all 9111
imp 9112 89
= 9021 69
imp 9114 89
all 9115
imp 9116 89
imp 9113 9117
all 9118
spec 329 8743 1395
spec 9119 8746 9120
spec 9109 9007 9121
* 6 579
s 9123
* 9124 1
= 9125 9099
imp 9126 89
all 9127
imp 9128 89
imp 1340 9129
spec 9130 5 1395
mp 571 9131 1395
mp 9095 9122 9132
mp 8991 9091 9133
intro 9134
intro 9135
gen 9136
gen 9137
mp 8824 8987 9138
intro 9139
mp 8827 8833 9140
intro 9141
mp 8795 1395 9142
intro 9143
gen 9144
mp 8754 8777 9145
intro 9146
dne 9147
intro 9148
intro 9149
intro 9150
gen 9151
gen 9152
gen 9153
gen 9154
mp 612 8741 9155
intro 9156
mp 520 1395 1395
intro 9158
intro 9159
mp 528 1395 9160
intro 9161
dne 9162
mp 520 1395 9163
mp 526 1395 1395
intro 9165
intro 9166
mp 528 1395 9167
intro 9168
dne 9169
+ 572 17
= 9171 8778
imp 9172 89
all 9173
imp 9174 89
= 8018 17
imp 9176 89
all 9177
+ 579 112
+ 7459 127
= 9179 9180
imp 9181 89
all 9182
imp 9183 89
* 8 7423
+ 9185 112
= 9171 9186
spec 9182 8 1395
* 18 7454
+ 9189 127
= 4309 9190
* 5 7423
+ 9192 112
= 1 579
refl 572
law 9195
subst 9194 572 9193 1395 9196
* 17 7454
+ 9198 127
+ 9199 1
= 9200 9190
* 7454 5
= 1 9202
refl 8018
law 9204
subst 9203 8018 17 1395 9205
subst 3051 17 8018 9206 3063
+ 9199 9202
= 9208 1
* 127 259
* 1 9210
* 5 9210
+ 260 112
+ 9212 9213
+ 5 9214
+ 3396 9215
+ 9211 9216
+ 1 9217
= 1 9190
= 9190 1
+ 9212 260
+ 5 9221
+ 3396 9222
+ 9211 9223
+ 1 9224
+ 9225 112
* 259 572
* 5 9227
* 17 9227
+ 9229 4830
+ 17 9230
+ 992 9231
+ 9228 9232
+ 5 9233
+ 9234 127
= 9235 1
+ 9224 112
+ 1 9237
+ 9233 127
+ 5 9239
= 9240 8
= 9239 1
+ 9223 112
+ 9211 9243
+ 9232 127
+ 9228 9245
+ 9228 1
= 9246 9247
= 9245 1
+ 9222 112
+ 3396 9250
+ 9231 127
+ 992 9252
+ 992 1
= 9253 9254
= 9252 1
+ 9221 112
+ 5 9257
+ 9230 127
+ 17 9259
= 9260 25
+ 9230 1
+ 4830 1
+ 9229 9263
= 9262 9264
* 572 579
* 112 9266
+ 9267 5
+ 9268 1
+ 9267 8
= 9269 9270
all 9271
spec 23 9212 1395
spec 9272 260 9273
spec 9265 112 9274
refl 9258
law 9276
subst 9261 9257 9214 9275 9277
+ 9231 1
+ 17 9262
= 9279 9280
+ 112 8
= 159 9282
all 9283
spec 23 5 1395
spec 9284 9221 9285
spec 9281 112 9286
subst 9256 9258 9215 9278 9287
refl 9251
law 9289
subst 9255 9250 9215 9288 9290
+ 9232 1
+ 992 9279
= 9292 9293
* 17 579
+ 9295 5
+ 9296 1
+ 9295 8
= 9297 9298
all 9299
spec 23 3396 1395
spec 9300 9222 9301
spec 9294 112 9302
subst 9249 9251 9216 9291 9303
refl 9244
law 9305
subst 9248 9243 9216 9304 9306
+ 9233 1
+ 9228 9292
= 9308 9309
* 17 9266
+ 9311 5
+ 9312 1
+ 9311 8
= 9313 9314
all 9315
spec 23 9211 1395
spec 9316 9223 9317
spec 9310 112 9318
subst 9242 9244 9217 9307 9319
refl 9238
law 9321
subst 9241 9237 9217 9320 9322
+ 9234 1
+ 5 9308
= 9324 9325
spec 23 1 1395
spec 22 9224 9327
spec 9326 112 9328
subst 9236 9238 9218 9323 9329
= 9190 8192
= 9189 1
+ 9210 259
+ 51 9333
* 13 9334
+ 5 17
+ 9227 572
+ 51 9337
* 9336 9338
= 9339 1
+ 9211 3396
+ 1 9341
+ 9342 9222
+ 9228 992
+ 5 9344
+ 9345 9231
= 9346 1
+ 9341 9222
+ 1 9348
+ 9344 9231
+ 5 9350
= 9351 8
+ 9344 1
+ 9228 9254
= 9353 9354
spec 9316 3396 9317
spec 9355 9222 9356
refl 9349
law 9358
subst 9352 9348 9224 9357 9359
+ 9345 1
+ 5 9353
= 9361 9362
spec 22 9341 9327
spec 9363 9222 9364
subst 9347 9349 9225 9360 9365
* 1 9334
* 5 9334
+ 9367 9368
* 5 9338
* 17 9338
+ 9370 9371
= 9372 1
+ 9342 9368
+ 9345 9371
= 9375 9361
= 9371 1
* 5 51
* 5 9333
+ 9378 9379
* 17 51
* 17 9337
+ 9381 9382
= 9383 1
+ 5 9379
+ 17 9382
= 9386 25
+ 9227 1
* 17 9388
+ 9229 70
= 9389 9390
* 112 8
+ 148 318
= 9392 9393
all 9394
spec 74 5 1395
spec 9395 9210 9396
spec 9391 259 9397
refl 9385
law 9399
subst 9387 9379 9221 9398 9400
+ 1 9382
= 9383 9402
refl 9380
law 9404
subst 9403 9378 5 4014 9405
subst 9384 9385 9222 9401 9406
* 17 296
+ 9381 70
= 9408 9409
spec 9395 51 9396
spec 9410 9333 9411
subst 9377 9380 9222 9407 9412
refl 9374
law 9414
subst 9376 9368 9222 9413 9415
+ 1 9371
= 9372 9417
= 9370 1
* 1 9333
+ 52 9420
* 5 9337
+ 9378 9422
= 9423 1
+ 1 9420
+ 5 9422
= 9426 8
* 5 9388
+ 9228 59
= 9428 9429
spec 74 1 1395
spec 73 9210 9431
spec 9430 259 9432
refl 9425
law 9434
subst 9427 9420 9341 9433 9435
+ 1 9422
= 9423 9437
spec 53 1 1395
refl 9421
law 9440
subst 9438 52 1 9439 9441
subst 9424 9425 9342 9436 9442
* 5 296
+ 9378 59
= 9444 9445
spec 73 51 9431
spec 9446 9333 9447
subst 9419 9421 9342 9443 9448
refl 9369
law 9450
subst 9418 9367 9342 9449 9451
subst 9373 9374 9343 9416 9452
* 9336 1
+ 59 70
= 9454 9455
spec 80 1 1395
spec 79 5 9457
spec 9456 9334 9458
subst 9340 9369 9343 9453 9459
subst 9340 9343 9225 9366 9460
* 13 7423
* 9336 7454
= 9463 9454
= 7454 1
+ 9333 51
+ 9337 51
= 9467 1
+ 51 259
+ 9210 9469
+ 9227 296
+ 51 9388
= 9471 9472
+ 9266 8
+ 9266 1
+ 5 9475
= 9474 9476
all 9477
spec 34 9210 1395
spec 9478 51 9479
spec 9473 259 9480
+ 9210 4352
+ 572 51
+ 9227 9483
= 9484 9388
+ 1 572
= 1341 9486
spec 15 259 1395
spec 9487 51 9488
refl 9482
law 9490
subst 9485 4352 9469 9489 9491
+ 9337 1
+ 9227 1341
= 9493 9494
+ 9266 5
+ 9496 1
= 9497 9474
all 9498
spec 23 9210 1395
spec 9499 259 9500
spec 9495 51 9501
subst 9468 9482 9470 9492 9502
subst 9468 9470 9334 9481 9503
s 9333
= 1 9467
+ 9333 0
s 9507
+ 9337 0
s 9509
= 9510 193
add0 9333
law 9512
refl 9508
law 9514
subst 9511 9507 9333 9513 9515
addS 9333 0
law 9517
subst 9468 9508 9505 9516 9518
refl 9466
law 9520
subst 9506 9466 9505 9519 9521
= 7454 193
= 7453 1
* 4338 259
* 9469 572
= 9526 1
+ 259 9210
spec 9487 9210 9488
+ 8871 9210
* 51 572
+ 9531 9227
+ 1 9227
= 9532 9533
spec 56 259 1395
refl 9530
law 9536
subst 9534 8871 259 9535 9537
* 9469 1
+ 55 3461
= 9539 9540
+ 51 5
* 9542 1
+ 55 59
= 9543 9544
all 9545
spec 80 51 1395
spec 9546 127 9547
spec 9541 259 9548
subst 9527 9530 9528 9538 9549
subst 9527 9528 9333 9529 9550
= 7453 2185
= 620 1
= 1 4352
= 4352 1
+ 127 0
s 9556
= 3925 193
add0 127
law 9559
refl 9557
law 9561
subst 9558 9556 127 9560 9562
addS 127 0
law 9564
subst 9555 9557 618 9563 9565
refl 4350
law 9567
subst 9554 4350 618 9566 9568
subst 9553 4350 4338 4355 9569
refl 7422
law 9571
subst 9552 618 4338 9570 9572
subst 9524 9525 9333 9551 9573
refl 7423
law 9575
subst 9523 7422 9333 9574 9576
subst 9465 9505 9466 9522 9577
subst 9465 9466 9334 9504 9578
refl 9462
law 9580
subst 9464 7423 9334 9579 9581
= 9189 7459
spec 8723 1 8724
refl 9185
law 9585
subst 9583 8 13 9584 9586
subst 9332 9462 9335 9582 9587
subst 9332 9335 9225 9461 9588
refl 9186
law 9590
subst 9331 9185 9225 9589 9591
subst 9220 9226 9218 9330 9592
subst 9219 9186 9218 9593 9591
+ 9215 9342
+ 4830 127
+ 9229 9596
+ 17 9597
+ 9598 9345
= 9599 1
+ 3396 9214
+ 9211 9601
+ 1 9602
+ 5 9603
+ 992 9597
+ 9228 9605
+ 5 9606
+ 17 9607
= 9608 1
+ 5 9602
+ 1 9610
+ 17 9606
+ 5 9612
= 9613 8
= 9612 1
+ 5 9601
+ 9211 9616
+ 17 9605
+ 9228 9618
= 9619 9247
+ 17 9254
+ 992 25
= 9621 9622
+ 5 113
= 9282 9624
all 9625
spec 34 5 1395
spec 9626 3396 9627
spec 9623 9214 9628
refl 9617
law 9630
subst 9620 9616 9216 9629 9631
+ 17 9247
+ 9228 25
= 9633 9634
spec 9626 9211 9627
spec 9635 9601 9636
subst 9615 9617 9217 9632 9637
refl 9611
law 9639
subst 9614 9610 9217 9638 9640
spec 9626 1 9627
spec 32 9602 9642
subst 9609 9611 9218 9641 9643
+ 9214 9342
+ 5 9645
+ 9597 9345
+ 17 9647
= 9648 25
= 9647 1
+ 3396 9213
+ 9211 9651
+ 1 9652
+ 9212 9653
+ 992 9596
+ 9228 9655
+ 5 9656
+ 9229 9657
= 9658 1
+ 9212 9652
+ 1 9660
+ 9229 9656
+ 5 9662
= 9663 8
= 9662 1
+ 9212 9651
+ 9211 9666
+ 9229 9655
+ 9228 9668
= 9669 9247
+ 9229 9254
+ 9229 1
+ 992 9672
= 9671 9673
+ 9267 1
+ 5 9675
= 9270 9676
all 9677
spec 34 9212 1395
spec 9678 3396 9679
spec 9674 9213 9680
refl 9667
law 9682
subst 9670 9666 9601 9681 9683
+ 9229 9247
+ 9228 9672
= 9685 9686
spec 9678 9211 9679
spec 9687 9651 9688
subst 9665 9667 9602 9684 9689
refl 9661
law 9691
subst 9664 9660 9602 9690 9692
+ 9229 8
+ 5 9672
= 9694 9695
spec 9678 1 9679
spec 9696 9652 9697
subst 9659 9661 9603 9693 9698
+ 9213 9342
+ 9212 9700
+ 9596 9345
+ 9229 9702
= 9703 9672
= 9702 1
+ 3396 112
+ 9211 9706
+ 1 9707
+ 260 9708
+ 992 127
+ 9228 9710
+ 5 9711
+ 4830 9712
= 9713 1
+ 260 9707
+ 1 9715
+ 4830 9711
+ 5 9717
= 9718 8
= 9717 1
+ 260 9706
+ 9211 9721
+ 4830 9710
+ 9228 9723
= 9724 9247
+ 4830 9254
+ 992 9263
= 9726 9727
+ 5687 8
+ 5687 1
+ 5 9730
= 9729 9731
all 9732
spec 34 260 1395
spec 9733 3396 9734
spec 9728 112 9735
refl 9722
law 9737
subst 9725 9721 9651 9736 9738
+ 4830 9247
+ 9228 9263
= 9740 9741
spec 9733 9211 9734
spec 9742 9706 9743
subst 9720 9722 9652 9739 9744
refl 9716
law 9746
subst 9719 9715 9652 9745 9747
+ 4830 8
+ 5 9263
= 9749 9750
spec 9733 1 9734
spec 9751 9707 9752
subst 9714 9716 9653 9748 9753
+ 112 9342
+ 260 9755
+ 127 9345
+ 4830 9757
= 9758 9263
= 9757 1
+ 112 9341
+ 1 9761
+ 127 9344
+ 5 9763
= 9764 8
= 9763 1
+ 112 3396
+ 9211 9767
+ 127 992
+ 9228 9769
= 9770 9247
= 128 8192
spec 15 112 1395
spec 9772 3396 9773
refl 9768
law 9775
subst 9771 9767 9706 9774 9776
+ 127 9247
+ 9228 128
= 9778 9779
+ 259 8
+ 5 1285
= 9781 9782
all 9783
spec 34 112 1395
spec 9784 9211 9785
spec 9780 3396 9786
subst 9766 9768 9707 9777 9787
refl 9762
law 9789
subst 9765 9761 9707 9788 9790
spec 9784 1 9785
spec 4345 9341 9792
subst 9760 9762 9708 9791 9793
refl 9756
law 9795
subst 9759 9755 9708 9794 9796
+ 9596 1
+ 4830 128
= 9798 9799
+ 5687 5
+ 9801 1
= 9802 9729
all 9803
spec 23 260 1395
spec 9804 112 9805
spec 9800 9342 9806
subst 9705 9756 9709 9797 9807
subst 9705 9709 9653 9754 9808
refl 9701
law 9810
subst 9704 9700 9653 9809 9811
+ 9597 1
+ 9229 9798
= 9813 9814
spec 9272 9213 9273
spec 9815 9342 9816
subst 9650 9701 9654 9812 9817
subst 9650 9654 9603 9699 9818
refl 9646
law 9820
subst 9649 9645 9603 9819 9821
+ 9598 1
+ 17 9813
= 9823 9824
spec 9284 9214 9285
spec 9825 9342 9826
subst 9600 9646 9604 9822 9827
subst 9600 9604 9218 9644 9828
+ 9215 8018
+ 9598 9202
= 9831 9823
= 9202 1
* 9334 1
* 9338 5
= 9835 1
* 9333 1
+ 55 9837
* 9337 5
+ 225 9839
= 9840 1
+ 1 9837
+ 5 9839
= 9843 8
= 9839 1
* 9210 1
+ 9846 3461
* 9227 5
* 572 5
+ 9848 9849
= 9850 1
+ 9211 3461
+ 9228 9849
= 9853 9247
* 572 1
= 9855 2185
spec 66 259 1395
spec 9856 1 9857
refl 9852
law 9859
subst 9854 3461 3396 9858 9860
+ 1 9849
= 9850 9862
= 9848 1
* 127 3396
* 259 992
= 9866 1
* 3373 259
* 260 1
* 5 3461
= 9869 9870
spec 85 127 4211
spec 9871 259 9872
* 3456 259
* 4225 572
= 9875 2185
= 3461 3396
spec 66 127 1395
spec 9877 1 9878
refl 9874
law 9880
subst 9876 3456 3373 9879 9881
= 1 9875
* 9849 1
* 572 59
= 9884 9885
all 9886
spec 86 127 1395
spec 9887 1 9888
spec 4228 259 9889
subst 9883 9874 9865 9890 9881
subst 9867 9874 9868 9882 9891
subst 9867 9868 9211 9873 9892
* 127 3461
* 259 9849
= 9895 3461
refl 9894
law 9897
subst 9896 3461 3396 9858 9898
* 9227 1
* 259 9855
= 9900 9901
spec 9887 259 9888
spec 9902 1 9903
subst 9864 9894 9865 9899 9904
subst 9864 9865 9211 9893 9905
refl 9847
law 9907
subst 9863 9846 9211 9906 9908
subst 9851 9852 9341 9861 9909
* 9337 1
+ 9900 9855
= 9911 9912
* 9496 1
* 9266 1
+ 9915 59
= 9914 9916
all 9917
spec 80 9210 1395
spec 9918 259 9919
spec 9913 1 9920
subst 9845 9847 9341 9910 9921
refl 9842
law 9923
subst 9844 9837 9341 9922 9924
+ 1 9839
= 9840 9926
spec 56 1 1395
refl 9838
law 9929
subst 9927 55 1 9928 9930
subst 9841 9842 9342 9925 9931
* 9338 1
+ 55 9911
= 9933 9934
spec 9546 9333 9547
spec 9935 1 9936
subst 9836 9838 9342 9932 9937
= 9202 64
subst 9939 7423 9334 9579 9205
subst 9833 9834 9342 9938 9940
refl 9830
law 9942
subst 9832 8018 9342 9941 9943
+ 1 9202
= 9208 9945
= 9199 1
= 9199 8192
= 9198 1
= 9198 70
refl 9192
law 9951
subst 9950 7423 9334 9579 9952
subst 9949 9368 9222 9413 9953
refl 9193
law 9955
subst 9948 9192 9222 9954 9956
subst 9947 9250 9215 9288 9957
+ 9193 8018
refl 9959
law 9960
subst 9946 9193 9215 9958 9961
subst 9209 9830 9595 9944 9962
subst 9209 9595 9218 9829 9963
subst 9209 9218 9186 9594 9964
subst 9201 8018 17 9207 9965
subst 9191 9193 572 9197 9966
mp 9187 9188 9967
intro 9968
mp 9184 1395 9969
intro 9970
gen 9971
mp 9178 1395 9972
intro 9973
dne 9974
mp 9175 1395 9975
intro 9976
gen 9977
mp 525 9170 9978
intro 9979
dne 9980
mp 539 9164 9981
intro 9982
intro 9983
intro 9984
gen 9985
gen 9986
gen 9987
gen 9988
gen 9989
mp 549 9157 9990
intro 9991
+ 3921 17
* 723 9993
+ 112 9994
= 9995 1
* 5 112
* 1 9997
* 17 112
* 1 9999
* 112 112
* 17 10001
* 1 10002
+ 17 9999
+ 5 10004
+ 10003 10005
+ 10000 10006
+ 9998 10007
+ 64 10008
* 5 9993
+ 10010 112
* 10011 618
+ 10012 17
= 1 10013
= 10013 1
+ 10003 10004
+ 10000 10016
+ 9998 10017
+ 64 10018
+ 10019 5
* 5 17
* 5 5826
* 112 127
* 5 10023
* 127 127
* 112 10025
* 5 10026
+ 112 10023
+ 10027 10028
+ 10024 10029
+ 10022 10030
+ 10021 10031
+ 10032 17
= 10033 1
+ 10018 5
+ 64 10035
+ 10031 17
+ 10021 10037
+ 10021 1
= 10038 10039
= 10037 1
+ 10017 5
+ 9998 10042
+ 10030 17
+ 10022 10044
+ 10022 1
= 10045 10046
= 10044 1
+ 10016 5
+ 10000 10049
+ 10029 17
+ 10024 10051
+ 10024 1
= 10052 10053
= 10051 1
+ 10004 5
+ 10003 10056
+ 10028 17
+ 10027 10058
+ 10027 1
= 10059 10060
= 10058 1
+ 5 9999
+ 17 10063
+ 112 25
+ 17 113
= 10065 10066
spec 4346 5 4347
spec 10067 9999 10068
+ 9999 5
+ 17 10070
+ 10023 17
+ 112 10072
= 10073 113
+ 10023 1
+ 1 10023
= 10075 10076
spec 15 9999 1395
spec 10077 5 10078
refl 10071
law 10080
subst 10074 10070 10063 10079 10081
+ 10028 1
+ 112 10075
= 10083 10084
spec 4365 9999 4366
spec 10085 5 10086
subst 10062 10071 10064 10082 10087
subst 10062 10064 10005 10069 10088
refl 10057
law 10090
subst 10061 10056 10005 10089 10091
+ 10029 1
+ 10027 10083
= 10093 10094
* 259 259
* 127 10096
* 17 10097
+ 10098 5
+ 10099 1
+ 10098 8
= 10100 10101
all 10102
spec 23 10003 1395
spec 10103 10004 10104
spec 10095 5 10105
subst 10055 10057 10006 10092 10106
refl 10050
law 10108
subst 10054 10049 10006 10107 10109
+ 10030 1
+ 10024 10093
= 10111 10112
* 17 9210
+ 10114 5
+ 10115 1
+ 10114 8
= 10116 10117
all 10118
spec 23 10000 1395
spec 10119 10016 10120
spec 10113 5 10121
subst 10048 10050 10007 10110 10122
refl 10043
law 10124
subst 10047 10042 10007 10123 10125
+ 10031 1
+ 10022 10111
= 10127 10128
* 17 854
+ 10130 5
+ 10131 1
+ 10130 8
= 10132 10133
all 10134
spec 23 9998 1395
spec 10135 10017 10136
spec 10129 5 10137
subst 10041 10043 10008 10126 10138
refl 10036
law 10140
subst 10040 10035 10008 10139 10141
+ 10032 1
+ 10021 10127
= 10143 10144
+ 10070 1
+ 9999 8
= 10146 10147
all 10148
spec 23 64 1395
spec 10149 10018 10150
spec 10145 5 10151
subst 10034 10036 10009 10142 10152
= 10013 42
= 10012 1
+ 10000 17
+ 64 10156
* 10157 4282
+ 10024 112
+ 10021 10159
* 10160 4338
= 10161 1
+ 64 9998
+ 10163 10017
+ 10021 10022
+ 10165 1
+ 10021 10046
= 10166 10167
spec 10149 9998 10150
spec 10168 10017 10169
* 64 4282
* 10156 4282
+ 10171 10172
* 10021 4338
* 10159 4338
+ 10174 10175
= 10176 1
+ 10163 10172
+ 10165 10175
= 10179 10166
= 10175 1
+ 10000 10003
+ 10182 10004
+ 10024 10027
+ 10184 1
+ 10024 10060
= 10185 10186
spec 10119 10003 10120
spec 10187 10004 10188
* 10000 4282
* 17 4282
+ 10190 10191
* 10024 4338
* 112 4338
+ 10193 10194
= 10195 1
+ 10182 10191
+ 10184 10194
= 10198 10185
= 10194 1
+ 9381 9999
* 112 51
+ 10202 10023
= 10203 10076
spec 53 17 1395
refl 10201
law 10206
subst 10204 9381 17 10205 10207
* 112 296
+ 10202 318
= 10209 10210
* 127 8
+ 3545 3456
= 10212 10213
all 10214
spec 74 17 1395
spec 10215 51 10216
spec 10211 112 10217
subst 10200 10201 10004 10208 10218
refl 10197
law 10220
subst 10199 10191 10004 10219 10221
+ 1 10194
= 10195 10223
= 10193 1
* 10000 51
* 10000 112
+ 10226 10227
* 10024 51
* 10024 127
+ 10229 10230
= 10231 1
+ 10000 10227
+ 10024 10230
= 10234 10053
= 10230 1
* 9999 112
* 1 10237
* 10023 127
* 5 10239
= 10240 59
* 10023 1
* 112 3456
= 10242 10243
all 4224
spec 86 17 1395
spec 10245 112 10246
spec 10244 112 10247
refl 10238
law 10249
subst 10241 10237 10002 10248 10250
* 10024 1
* 5 10242
= 10252 10253
spec 85 9999 4211
spec 10254 112 10255
subst 10236 10238 10003 10251 10256
refl 10233
law 10258
subst 10235 10227 10003 10257 10259
+ 1 10230
= 10231 10261
spec 53 10000 1395
refl 10228
law 10264
subst 10262 10226 10000 10263 10265
subst 10232 10233 10182 10260 10266
* 10024 296
+ 10229 10252
= 10268 10269
* 10114 8
* 10114 5
* 10114 1
+ 10272 10273
= 10271 10274
all 10275
spec 74 10000 1395
spec 10276 51 10277
spec 10270 112 10278
subst 10225 10228 10182 10267 10279
refl 10192
law 10281
subst 10224 10190 10182 10280 10282
subst 10196 10197 10183 10222 10283
* 10159 1
+ 10252 318
= 10285 10286
* 10115 1
+ 10273 59
= 10288 10289
all 10290
spec 80 10000 1395
spec 10291 17 10292
spec 10287 4282 10293
subst 10181 10192 10183 10284 10294
subst 10181 10183 10017 10189 10295
refl 10178
law 10297
subst 10180 10172 10017 10296 10298
+ 1 10175
= 10176 10300
= 10174 1
* 64 51
* 64 112
+ 10303 10304
* 10021 51
* 10021 127
+ 10306 10307
= 10308 1
+ 64 10304
+ 10021 10307
= 10311 10039
* 10021 1
* 5 70
= 10313 10314
spec 85 5 4211
spec 10315 112 10316
refl 10310
law 10318
subst 10312 10304 9998 10317 10319
+ 1 10307
= 10308 10321
spec 53 64 1395
refl 10305
law 10324
subst 10322 10303 64 10323 10325
subst 10309 10310 10163 10320 10326
* 10021 296
+ 10306 10313
= 10328 10329
* 9999 8
* 9999 5
* 9999 1
+ 10332 10333
= 10331 10334
all 10335
spec 74 64 1395
spec 10336 51 10337
spec 10330 112 10338
subst 10302 10305 10163 10327 10339
refl 10173
law 10341
subst 10301 10171 10163 10340 10342
subst 10177 10178 10164 10299 10343
* 10160 1
+ 10313 10285
= 10345 10346
* 10070 1
+ 10333 59
= 10348 10349
all 10350
spec 80 64 1395
spec 10351 10156 10352
spec 10347 4282 10353
subst 10162 10173 10164 10344 10354
subst 10162 10164 10019 10170 10355
* 10157 363
* 10160 618
= 10358 10345
= 618 1
spec 9772 51 9773
= 1 4350
= 4350 1
= 9557 193
add0 112
law 10365
refl 4317
law 10367
subst 10364 4047 112 10366 10368
addS 112 0
law 10370
subst 10363 4317 363 10369 10371
refl 4313
law 10373
subst 10362 4313 363 10372 10374
subst 10360 4313 4282 10361 10375
refl 10357
law 10377
subst 10359 363 4282 10376 10378
* 1 618
= 10012 10380
= 10011 1
+ 64 10000
+ 10383 17
+ 10021 10024
+ 10385 1
+ 10021 10053
= 10386 10387
spec 10149 10000 10150
spec 10388 17 10389
= 10011 4309
= 10010 1
* 1 10063
* 5 25
+ 10021 59
= 10394 10395
spec 73 5 9431
spec 10396 9999 10397
= 10010 59
= 9993 1
= 9993 42
spec 4215 17 4216
refl 505
law 10403
subst 10401 413 9999 10402 10404
subst 10400 10070 10063 10079 10405
refl 508
law 10407
subst 10399 505 10063 10406 10408
subst 10392 10393 10383 10398 10409
refl 509
law 10411
subst 10391 508 10383 10410 10412
subst 10382 10384 10157 10390 10413
refl 510
law 10415
subst 10381 509 10157 10414 10416
subst 10155 10357 10158 10379 10417
subst 10155 10158 10019 10356 10418
refl 511
law 10420
subst 10154 510 10019 10419 10421
subst 10015 10020 10009 10153 10422
subst 10014 511 10009 10423 10421
+ 10003 10063
+ 10000 10425
+ 9998 10426
+ 64 10427
+ 17 10428
+ 17 10023
+ 10027 10430
+ 10024 10431
+ 10022 10432
+ 10021 10433
+ 112 10434
= 10435 1
+ 17 10427
+ 64 10437
+ 112 10433
+ 10021 10439
= 10440 10039
= 10439 1
+ 17 10426
+ 9998 10443
+ 112 10432
+ 10022 10445
= 10446 10046
= 10445 1
+ 17 10425
+ 10000 10449
+ 112 10431
+ 10024 10451
= 10452 10053
= 10451 1
+ 10003 10064
+ 112 10430
+ 10027 10456
= 10457 10060
refl 10455
law 10459
subst 10458 10064 10005 10069 10460
+ 112 10060
+ 10027 113
= 10462 10463
spec 4346 10003 4347
spec 10464 10063 10465
subst 10454 10455 10006 10461 10466
refl 10450
law 10468
subst 10453 10449 10006 10467 10469
+ 112 10053
+ 10024 113
= 10471 10472
spec 4346 10000 4347
spec 10473 10425 10474
subst 10448 10450 10007 10470 10475
refl 10444
law 10477
subst 10447 10443 10007 10476 10478
+ 112 10046
+ 10022 113
= 10480 10481
spec 4346 9998 4347
spec 10482 10426 10483
subst 10442 10444 10008 10479 10484
refl 10438
law 10486
subst 10441 10437 10008 10485 10487
+ 112 10039
+ 10021 113
= 10489 10490
spec 4346 64 4347
spec 10491 10427 10492
subst 10436 10438 10009 10488 10493
= 9995 113
= 9994 1
+ 1 1113
+ 51 10497
* 10498 10063
+ 5 4207
+ 51 10500
* 10501 10430
= 10502 1
+ 9998 10182
+ 64 10504
+ 10063 10505
+ 10022 10184
+ 10021 10507
+ 10430 10508
= 10509 1
+ 10003 9999
+ 10000 10511
+ 9998 10512
+ 64 10513
+ 5 10514
+ 10027 10023
+ 10024 10516
+ 10022 10517
+ 10021 10518
+ 17 10519
= 10520 1
+ 5 10513
+ 64 10522
+ 17 10518
+ 10021 10524
= 10525 10039
= 10524 1
+ 5 10512
+ 9998 10528
+ 17 10517
+ 10022 10530
= 10531 10046
= 10530 1
+ 5 10511
+ 10000 10534
+ 17 10516
+ 10024 10536
= 10537 10053
+ 17 10060
+ 10027 25
= 10539 10540
spec 9626 10003 9627
spec 10541 9999 10542
refl 10535
law 10544
subst 10538 10534 10425 10543 10545
+ 17 10053
+ 10024 25
= 10547 10548
spec 9626 10000 9627
spec 10549 10511 10550
subst 10533 10535 10426 10546 10551
refl 10529
law 10553
subst 10532 10528 10426 10552 10554
+ 17 10046
+ 10022 25
= 10556 10557
spec 9626 9998 9627
spec 10558 10512 10559
subst 10527 10529 10427 10555 10560
refl 10523
law 10562
subst 10526 10522 10427 10561 10563
+ 17 10039
+ 10021 25
= 10565 10566
spec 9626 64 9627
spec 10567 10513 10568
subst 10521 10523 10428 10564 10569
+ 9999 10505
+ 5 10571
+ 10023 10508
+ 17 10573
= 10574 25
= 10573 1
+ 9999 10504
+ 64 10577
+ 10023 10507
+ 10021 10579
= 10580 10039
= 10579 1
+ 9999 10182
+ 9998 10583
+ 10023 10184
+ 10022 10585
= 10586 10046
= 10585 1
+ 9999 10003
+ 10000 10589
+ 10023 10027
+ 10024 10591
= 10592 10053
spec 10077 10003 10078
refl 10590
law 10595
subst 10593 10589 10511 10594 10596
+ 10023 10053
+ 10024 10075
= 10598 10599
+ 9210 8
+ 9210 1
+ 5 10602
= 10601 10603
all 10604
spec 34 9999 1395
spec 10605 10000 10606
spec 10600 10003 10607
subst 10588 10590 10512 10597 10608
refl 10584
law 10610
subst 10587 10583 10512 10609 10611
+ 10023 10046
+ 10022 10075
= 10613 10614
spec 10605 9998 10606
spec 10615 10182 10616
subst 10582 10584 10513 10612 10617
refl 10578
law 10619
subst 10581 10577 10513 10618 10620
+ 10023 10039
+ 10021 10075
= 10622 10623
spec 10605 64 10606
spec 10624 10504 10625
subst 10576 10578 10514 10621 10626
refl 10572
law 10628
subst 10575 10571 10514 10627 10629
+ 10430 1
+ 17 10075
= 10631 10632
spec 9284 9999 9285
spec 10633 10505 10634
subst 10510 10572 10515 10630 10635
subst 10510 10515 10428 10570 10636
* 51 10063
* 10497 10063
+ 10638 10639
* 51 10430
* 10500 10430
+ 10641 10642
= 10643 1
+ 10063 10639
+ 10430 10642
= 10646 10631
= 10642 1
+ 9998 10003
+ 10383 10649
+ 10022 10027
+ 10385 10651
= 10652 1
+ 10000 10649
+ 64 10654
+ 10024 10651
+ 10021 10656
= 10657 10039
+ 10024 10046
+ 10022 10053
= 10659 10660
+ 10114 1
+ 5 10662
= 10117 10663
all 10664
spec 34 10000 1395
spec 10665 9998 10666
spec 10661 10003 10667
refl 10655
law 10669
subst 10658 10654 10504 10668 10670
spec 10388 10649 10389
subst 10653 10655 10505 10671 10672
* 1113 10063
+ 10393 10674
* 5 10430
* 4207 10430
+ 10676 10677
= 10678 1
+ 10383 10674
+ 10385 10677
= 10681 10386
= 10677 1
* 1113 5
* 1113 9999
+ 10684 10685
* 4207 17
* 4207 10023
+ 10687 10688
= 10689 1
+ 9998 10685
+ 10022 10688
= 10692 10046
= 10688 1
* 112 9999
* 1 10695
* 127 10023
* 5 10697
= 10698 59
= 10697 1
* 413 112
* 3921 127
= 10702 3373
refl 10701
law 10704
subst 10703 413 9999 10402 10705
= 1 10702
* 3921 1
* 127 318
= 10708 10709
spec 4229 17 4230
spec 10710 112 10711
subst 10707 10701 10695 10712 10705
subst 10700 10701 10237 10706 10713
subst 10700 10237 10002 10248 10714
refl 10696
law 10716
subst 10699 10695 10002 10715 10717
spec 4210 9999 4212
subst 10694 10696 10003 10718 10719
refl 10691
law 10721
subst 10693 10685 10003 10720 10722
+ 1 10688
= 10689 10724
= 10687 1
* 1 148
* 5 146
= 10728 59
spec 4215 5 4216
refl 10727
law 10731
subst 10729 148 9997 10730 10732
spec 4210 5 4212
subst 10726 10727 9998 10733 10734
refl 10686
law 10736
subst 10725 10684 9998 10735 10737
subst 10690 10691 10649 10723 10738
* 4207 25
+ 10687 4208
= 10740 10741
* 17 259
* 10743 8
* 10743 5
* 10743 1
+ 10745 10746
= 10744 10747
all 10748
spec 74 1113 1395
spec 10749 5 10750
spec 10742 9999 10751
subst 10683 10686 10649 10739 10752
refl 10680
law 10754
subst 10682 10674 10649 10753 10755
+ 1 10677
= 10678 10757
refl 10675
law 10759
subst 10758 10393 10383 10398 10760
subst 10679 10680 10650 10756 10761
* 10500 1
+ 59 4208
= 10763 10764
spec 79 1113 9457
spec 10765 10063 10766
subst 10648 10675 10650 10762 10767
subst 10648 10650 10505 10673 10768
refl 10645
law 10770
subst 10647 10639 10505 10769 10771
+ 1 10642
= 10643 10773
= 10641 1
* 51 9999
+ 225 10776
* 51 10023
+ 5039 10778
= 10779 1
+ 5 10776
+ 17 10778
= 10782 25
spec 56 9999 1395
refl 10781
law 10785
subst 10783 10776 9999 10784 10786
+ 1 10778
= 10779 10788
spec 56 5 1395
refl 10777
law 10791
subst 10789 225 5 10790 10792
subst 10780 10781 10063 10787 10793
* 51 25
+ 5039 55
= 10795 10796
* 51 8
+ 225 55
= 10798 10799
all 10800
spec 74 51 1395
spec 10801 5 10802
spec 10797 9999 10803
subst 10775 10777 10063 10794 10804
refl 10640
law 10806
subst 10774 10638 10063 10805 10807
subst 10644 10645 10506 10772 10808
* 10501 1
+ 55 10763
= 10810 10811
spec 9546 10497 9547
spec 10812 10063 10813
subst 10503 10640 10506 10809 10814
subst 10503 10506 10428 10637 10815
* 10498 505
* 10501 9993
= 10818 10810
refl 10817
law 10820
subst 10819 505 10063 10406 10821
* 1 9993
= 9994 10823
= 723 1
+ 10497 51
+ 10500 51
= 10827 1
+ 51 1113
+ 1 10829
+ 5 296
+ 51 8
= 10831 10832
spec 34 1 1395
spec 33 51 10834
spec 10833 1113 10835
+ 1113 51
+ 1 10837
+ 4207 51
+ 5 10839
= 10840 8
+ 4207 1
+ 1 4207
= 10842 10843
spec 15 1113 1395
spec 10844 51 10845
refl 10838
law 10847
subst 10841 10837 10829 10846 10848
+ 10500 1
+ 5 10842
= 10850 10851
spec 22 1113 9327
spec 10852 51 10853
subst 10828 10838 10830 10849 10854
subst 10828 10830 10498 10836 10855
s 10497
= 1 10827
+ 10497 0
s 10859
+ 10500 0
s 10861
= 10862 193
add0 10497
law 10864
refl 10860
law 10866
subst 10863 10859 10497 10865 10867
addS 10497 0
law 10869
subst 10828 10860 10857 10868 10870
refl 10826
law 10872
subst 10858 10826 10857 10871 10873
= 723 193
= 625 1
* 4282 1
* 4338 5
= 10878 1
+ 55 318
+ 225 3545
= 10881 1
+ 1 318
+ 5 3545
= 10884 8
refl 10883
law 10886
subst 10885 318 1113 4217 10887
+ 1 3545
= 10881 10889
refl 10880
law 10891
subst 10890 55 1 9928 10892
subst 10882 10883 10497 10888 10893
* 4338 1
+ 55 3456
= 10895 10896
spec 9546 112 9547
spec 10897 1 10898
subst 10879 10880 10497 10894 10899
= 625 64
refl 368
law 10902
subst 10901 363 4282 10376 10903
subst 10876 10877 10497 10900 10904
refl 504
law 10906
subst 10875 368 10497 10905 10907
subst 10825 10857 10826 10874 10908
subst 10825 10826 10498 10856 10909
refl 506
law 10911
subst 10824 504 10498 10910 10912
subst 10496 10817 10499 10822 10913
subst 10496 10499 10428 10816 10914
refl 507
law 10916
subst 10495 506 10428 10915 10917
subst 9996 10429 10009 10494 10918
subst 9996 10009 511 10424 10919
gen 10920
gen 10921
gen 10922
gen 10923
mp 516 9992 10924
intro 10925
imp 483 8750
all 10927
imp 10928 89
all 10929
imp 10930 89
imp 204 10931
all 10932
spec 10932 1 1395
spec 92 1 1395
mp 92 10934 10935
intro 10936
imp 367 8750
all 10938
imp 10939 89
all 10940
imp 10941 89
imp 219 10942
imp 10932 10943
all 10944
= 7 0
imp 10946 89
all 10947
imp 10948 89
imp 10949 494
all 10950
imp 10951 89
all 10952
imp 10953 89
imp 97 10954
ind 10932
* 6 112
s 10957
* 10958 1
* 245 0
s 10960
= 10959 10961
imp 10962 89
all 10963
imp 10964 89
imp 10949 10965
all 10966
spec 10952 0 1395
imp 97 186
imp 243 10969
spec 2766 0 2767
spec 10970 1 10971
mp 10949 10972 1395
mp 97 10973 5569
mp 180 2757 10974
intro 10975
dne 10976
intro 10977
gen 10978
mp 10967 10968 10979
intro 10980
intro 10981
mp 10955 10956 10982
spec 7977 5 7978
mp 102 10984 7980
mp 219 10985 1395
mp 204 1395 10986
= 7 618
imp 10988 89
all 10989
imp 10990 89
* 7454 17
s 10992
= 8760 10993
imp 10994 89
all 10995
imp 10996 89
imp 10991 10997
all 10998
imp 10999 89
all 11000
imp 11001 89
* 444 5
= 11003 8956
imp 11004 89
all 11005
imp 11006 89
imp 11007 89
all 11008
* 574 5
= 11010 8967
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
imp 950 11017
imp 1938 11018
imp 7452 11019
imp 1266 11020
imp 7038 7502
imp 309 11022
all 11023
* 742 5
s 8992
= 11025 11026
imp 11027 89
all 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 219 11033
imp 7583 11034
imp 11024 11035
imp 7498 11036
all 11037
= 59 747
imp 11039 89
all 11040
imp 11041 89
imp 428 11042
imp 309 11043
all 11044
* 775 5
* 6763 1
s 11047
= 11046 11048
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
all 11053
imp 11054 89
imp 219 11055
imp 439 11056
imp 11045 11057
imp 2255 11058
all 11059
all 11060
spec 460 112 1395
spec 11061 17 11062
spec 11038 17 11063
spec 11021 5 11064
mp 424 11065 1395
mp 435 11066 1395
mp 1827 11067 1952
mp 797 11068 1395
= 7 620
imp 11070 89
all 11071
imp 11072 89
* 9097 17
s 11074
= 9125 11075
imp 11076 89
all 11077
imp 11078 89
imp 11073 11079
all 11080
imp 11081 89
all 11082
imp 11083 89
= 7 846
imp 11085 89
all 11086
imp 11087 89
* 7727 1
* 7758 17
s 11090
= 11089 11091
imp 11092 89
all 11093
imp 11094 89
imp 11088 11095
all 11096
imp 11097 89
all 11098
imp 11099 89
* 127 11075
+ 11101 17
* 9097 11102
s 11103
= 9125 11104
imp 11105 89
all 11106
imp 11107 89
imp 11073 11108
all 11109
* 17 8956
+ 11111 1
spec 11098 11112 1395
* 775 1
= 11114 5
imp 11115 89
all 11116
imp 11117 89
s 9202
* 8809 11119
* 112 11119
+ 11121 5
* 7454 11122
s 11123
= 1 11104
* 9097 1
s 11126
* 127 11127
+ 11128 1
* 9097 11129
s 11130
* 9099 11127
= 11131 11132
* 7758 1
s 11134
* 5 11135
+ 11136 1
* 7758 11137
s 11138
* 7758 5
s 11140
* 11141 11135
= 11139 11142
all 11143
spec 471 7454 1395
spec 11144 112 11145
spec 11133 5 11146
refl 11124
law 11148
subst 11125 11124 11120 11147 11149
= 1 127
imp 11151 89
* 9099 11075
= 9125 11153
imp 11154 89
all 11155
imp 11156 89
* 7758 259
s 11158
= 11114 11159
imp 11160 89
all 11161
imp 11162 89
* 11159 5
= 11114 11164
imp 11165 89
all 11166
imp 11167 89
imp 11163 11168
= 9049 17
imp 11170 89
all 11171
imp 11172 89
= 9049 69
imp 11174 89
all 11175
imp 11176 89
imp 11173 11177
all 11178
* 193 572
s 11180
spec 329 11181 1395
spec 11179 8809 11182
spec 11169 11119 11183
= 11089 11159
imp 11185 89
all 11186
imp 11187 89
imp 1340 11188
spec 11189 1 1395
spec 210 1 1395
spec 209 127 11191
spec 332 1 1395
spec 331 127 11193
mp 11073 11194 1395
mp 2555 11192 11195
mp 11152 11196 1395
mp 1968 11190 11197
mp 9129 11184 11198
mp 11157 1395 11199
intro 11200
* 7758 112
s 11202
* 11159 11203
= 11089 11204
imp 11205 89
all 11206
imp 11207 89
subst 1976 1 127 1395 2061
* 846 747
s 11210
* 11211 1
= 11212 5
imp 11213 89
all 11214
imp 11215 89
* 11119 8809
= 1 11153
* 9099 1
* 1 9099
= 11219 11220
spec 66 8809 1395
spec 11221 11119 11222
refl 11120
law 11224
subst 11218 11120 11217 11223 11225
* 6733 1
= 11227 11075
imp 11228 89
all 11229
imp 11230 89
= 11212 11203
imp 11232 89
all 11233
imp 11234 89
* 11203 5
= 11212 11236
imp 11237 89
all 11238
imp 11239 89
imp 11235 11240
* 2264 780
s 11242
* 11243 1
= 11244 17
imp 11245 89
all 11246
imp 11247 89
= 11244 69
imp 11249 89
all 11250
imp 11251 89
imp 11248 11252
all 11253
spec 329 6704 1395
spec 11254 11119 11255
spec 11241 8809 11256
* 6704 17
= 11258 11119
spec 11229 17 1395
mp 11259 11260 1395
intro 11261
mp 11231 11257 11262
subst 11216 11217 11120 11226 11263
subst 11208 127 1 11209 11264
mp 11157 1395 11265
intro 11266
mp 11152 11201 11267
intro 11268
dne 11269
subst 11118 11120 11124 11150 11270
intro 11271
gen 11272
mp 11110 11113 11273
intro 11274
mp 11100 1395 11275
intro 11276
gen 11277
mp 11006 1395 11278
intro 11279
dne 11280
mp 11084 1395 11281
intro 11282
gen 11283
mp 11009 11069 11284
intro 11285
dne 11286
mp 11002 1395 11287
intro 11288
gen 11289
mp 10930 10987 11290
intro 11291
dne 11292
intro 11293
intro 11294
gen 11295
mp 10945 10983 11296
mp 10933 10937 11297
intro 11298
intro 11299
gen 11300
gen 11301
mp 503 10926 11302
intro 11303
s 148
* 17 11305
+ 11306 5
* 112 11307
s 11308
= 11309 1
* 17 17
* 5 11311
* 1 11312
+ 5657 10021
+ 11313 11314
+ 51 11315
s 413
* 11317 11305
= 1 11318
= 11318 1
+ 51 10021
+ 51 5657
* 11321 11322
+ 51 9999
+ 51 9997
* 11324 11325
= 11326 1
+ 11313 10021
+ 11322 11328
* 5 10002
+ 11330 9999
+ 11325 11331
= 11332 1
+ 5657 11328
+ 51 11334
+ 9997 11331
+ 51 11336
= 11337 296
+ 11330 1
+ 9997 11339
+ 9997 1
+ 11330 11341
= 11340 11342
+ 5826 8
+ 5826 1
+ 5 11345
= 11344 11346
all 11347
spec 34 5657 1395
spec 11348 11313 11349
spec 11343 10021 11350
refl 11335
law 11352
subst 11338 11334 11315 11351 11353
+ 11325 1
+ 51 11341
= 11355 11356
+ 9542 1
= 11358 10832
all 11359
spec 23 51 1395
spec 11360 5657 11361
spec 11357 11328 11362
subst 11333 11335 11316 11354 11363
* 51 11322
* 10021 11322
+ 11365 11366
* 51 11325
* 9999 11325
+ 11368 11369
= 11370 1
+ 11322 11366
+ 11325 11369
= 11373 11355
= 11369 1
+ 10021 11313
+ 9999 1
+ 1 9999
= 11377 11378
spec 15 10021 1395
spec 11379 11313 11380
* 10021 5657
+ 10306 11382
* 9999 51
* 9999 9997
+ 11384 11385
= 11386 1
+ 10021 11382
+ 9999 11385
= 11389 11377
= 11385 1
* 1 11311
* 5 11392
* 5 10001
* 17 11394
= 11395 1
* 64 11311
spec 10315 11311 10316
* 59 11311
* 69 10001
* 1 10001
= 11400 11401
= 70 5657
spec 66 5 1395
spec 11403 1 11404
refl 11399
law 11406
subst 11402 59 64 11405 11407
= 1 11400
* 148 1
* 112 59
= 11410 11411
all 11412
spec 86 5 1395
spec 11413 1 11414
spec 84 11311 11415
subst 11409 11399 11393 11416 11407
subst 11396 11399 11397 11408 11417
subst 11396 11397 11313 11398 11418
* 17 5657
* 5 11420
* 112 9997
* 17 11422
= 11423 70
= 11422 1
* 5657 17
* 9997 1
* 5 318
= 11427 11428
spec 85 17 4211
spec 11429 17 11430
* 70 17
* 148 112
= 11433 1113
= 318 1113
spec 66 17 1395
spec 11435 1 11436
refl 11432
law 11438
subst 11434 70 5657 11437 11439
= 1 11433
spec 10245 1 10246
spec 11412 17 11442
subst 11441 11432 11420 11443 11439
subst 11425 11432 11426 11440 11444
subst 11425 11426 11392 11431 11445
refl 11421
law 11447
subst 11424 11420 11392 11446 11448
* 17 318
= 10333 11450
spec 11413 17 11414
spec 11451 5657 11452
subst 11391 11421 11393 11449 11453
subst 11391 11393 11313 11419 11454
refl 11388
law 11456
subst 11390 11382 11313 11455 11457
+ 1 11385
= 11386 11459
spec 53 10021 1395
refl 11383
law 11462
subst 11460 10306 10021 11461 11463
subst 11387 11388 11376 11458 11464
* 9999 296
+ 11384 10333
= 11466 11467
* 10023 8
* 10023 5
+ 11470 10242
= 11469 11471
all 11472
spec 74 10021 1395
spec 11473 51 11474
spec 11468 5657 11475
subst 11375 11383 11376 11465 11476
subst 11375 11376 11328 11381 11477
refl 11372
law 11479
subst 11374 11366 11328 11478 11480
+ 1 11369
= 11370 11482
= 11368 1
* 51 51
* 51 5657
+ 11485 11486
* 51 9997
+ 11485 11488
= 11489 1
+ 51 11486
+ 51 11488
= 11492 296
spec 56 5657 1395
refl 11491
law 11495
subst 11493 11486 5657 11494 11496
+ 1 11488
= 11489 11498
spec 56 51 1395
refl 11487
law 11501
subst 11499 11485 51 11500 11502
subst 11490 11491 11322 11497 11503
* 51 296
+ 11485 55
= 11505 11506
spec 10801 51 10802
spec 11507 5657 11508
subst 11484 11487 11322 11504 11509
refl 11367
law 11511
subst 11483 11365 11322 11510 11512
subst 11371 11372 11329 11481 11513
* 11324 1
+ 55 10333
= 11515 11516
spec 9546 10021 9547
spec 11517 11322 11518
subst 11327 11367 11329 11514 11519
subst 11327 11329 11316 11364 11520
* 11321 462
* 11324 11305
= 11523 11515
= 11305 1
+ 5657 51
+ 1 9997
= 11341 11527
spec 15 5657 1395
spec 11528 51 11529
s 5657
+ 9997 51
= 1 11532
= 11532 1
+ 5657 0
s 11535
+ 9997 0
s 11537
= 11538 193
add0 5657
law 11540
refl 11536
law 11542
subst 11539 11535 5657 11541 11543
addS 5657 0
law 11545
subst 11534 11536 11531 11544 11546
refl 11526
law 11548
subst 11533 11526 11531 11547 11549
= 11305 193
refl 462
law 11552
subst 11551 70 5657 11437 11553
subst 11525 11531 11526 11550 11554
subst 11525 11526 11322 11530 11555
refl 11522
law 11557
subst 11524 462 11322 11556 11558
* 1 11305
= 11318 11560
= 11317 1
+ 10021 51
spec 11379 51 11380
s 10021
+ 9999 51
= 1 11566
= 11566 1
+ 10021 0
s 11569
+ 9999 0
s 11571
= 11572 193
add0 10021
law 11574
refl 11570
law 11576
subst 11573 11569 10021 11575 11577
addS 10021 0
law 11579
subst 11568 11570 11565 11578 11580
refl 11563
law 11582
subst 11567 11563 11565 11581 11583
= 11317 193
spec 11435 5 11436
refl 467
law 11587
subst 11585 69 10021 11586 11588
subst 11562 11565 11563 11584 11589
subst 11562 11563 11321 11564 11590
refl 468
law 11592
subst 11561 467 11321 11591 11593
subst 11320 11522 11323 11559 11594
subst 11320 11323 11316 11521 11595
subst 11319 468 11316 11596 11593
+ 11315 51
+ 9997 9999
+ 11330 11599
+ 11600 51
= 11601 1
+ 51 11314
+ 11313 11603
+ 11330 296
+ 51 11339
= 11605 11606
* 17 10026
+ 11608 8
+ 11608 1
+ 5 11610
= 11609 11611
all 11612
spec 34 11313 1395
spec 11613 51 11614
spec 11607 11314 11615
+ 11314 51
+ 11313 11617
+ 11599 51
+ 11330 11619
= 11620 11339
= 11619 1
+ 5657 11321
+ 9997 296
= 11624 11356
spec 11348 51 11349
spec 11625 10021 11626
+ 5657 11563
+ 9997 11566
= 11629 11341
refl 11628
law 11631
subst 11630 11563 11321 11564 11632
+ 11599 1
+ 9997 11377
= 11634 11635
+ 5826 5
+ 11637 1
= 11638 11344
all 11639
spec 23 5657 1395
spec 11640 10021 11641
spec 11636 51 11642
subst 11622 11628 11623 11633 11643
subst 11622 11623 11603 11627 11644
refl 11618
law 11646
subst 11621 11617 11603 11645 11647
+ 11600 1
+ 11330 11634
= 11649 11650
+ 11608 5
+ 11652 1
= 11653 11609
all 11654
spec 23 11313 1395
spec 11655 11314 11656
spec 11651 51 11657
subst 11602 11618 11604 11648 11658
subst 11602 11604 11316 11616 11659
s 11315
= 1 11601
+ 11315 0
s 11663
+ 11600 0
s 11665
= 11666 193
add0 11315
law 11668
refl 11664
law 11670
subst 11667 11663 11315 11669 11671
addS 11315 0
law 11673
subst 11602 11664 11661 11672 11674
refl 11598
law 11676
subst 11662 11598 11661 11675 11677
= 11309 193
= 11308 1
* 1 10021
+ 11681 5
+ 1 11682
* 17 11683
* 5 9999
+ 11685 17
+ 5 11686
* 112 11687
= 11688 1
* 17 11682
+ 70 11690
* 112 11686
+ 148 11692
= 11693 1
+ 5657 11690
+ 9997 11692
= 11696 11341
= 11692 1
* 17 11681
+ 11699 69
* 112 11685
+ 11701 413
= 11702 1
+ 11313 69
+ 11330 413
= 11705 11339
refl 11704
law 11707
subst 11706 69 10021 11586 11708
+ 1 413
= 11702 11710
= 11701 1
* 17 10021
* 1 11713
* 5 10695
= 11715 59
= 10695 1
* 10021 17
spec 11451 17 11452
* 69 17
= 10701 1113
refl 11720
law 11722
subst 11721 69 10021 11586 11723
= 1 10701
* 413 1
* 112 70
= 11726 11727
spec 10245 5 10246
spec 11728 17 11729
subst 11725 11720 11713 11730 11723
subst 11717 11720 11718 11724 11731
subst 11717 11718 11312 11719 11732
refl 11714
law 11734
subst 11716 11713 11312 11733 11735
* 5657 10021
spec 11429 10021 11430
* 70 10021
* 148 9999
= 11740 10000
refl 11739
law 11742
subst 11741 70 5657 11437 11743
= 1 11740
spec 11412 10021 11442
subst 11745 11739 11699 11746 11743
subst 11712 11739 11737 11744 11747
subst 11712 11737 11714 11738 11748
subst 11712 11714 11313 11736 11749
refl 11700
law 11751
subst 11711 11699 11313 11750 11752
subst 11703 11704 11328 11709 11753
+ 11685 1
* 112 11755
+ 11701 318
= 11756 11757
spec 10215 11681 10216
spec 11758 5 11759
subst 11698 11700 11328 11754 11760
refl 11695
law 11762
subst 11697 11690 11328 11761 11763
+ 1 11692
= 11693 11765
refl 11691
law 11767
subst 11766 70 5657 11437 11768
subst 11694 11695 11334 11764 11769
spec 10215 1 10216
spec 9394 11682 11771
subst 11689 11691 11334 11770 11772
subst 11689 11334 11315 11351 11773
= 11308 318
= 11307 1
+ 11682 1
+ 11686 5
= 11778 1
+ 11681 13
+ 11685 8
+ 5 11755
= 11781 11782
* 17 10023
+ 11784 8
+ 11784 1
+ 5 11786
= 11785 11787
all 11788
spec 34 11681 1395
spec 11789 1 11790
spec 11783 5 11791
+ 11681 8
+ 11685 18
= 11794 11755
refl 11793
law 11796
subst 11795 8 13 9584 11797
+ 11686 1
+ 11685 25
= 11799 11800
+ 11784 5
+ 11802 1
= 11803 11785
all 11804
spec 23 11681 1395
spec 11805 5 11806
spec 11801 1 11807
subst 11779 11793 11780 11798 11808
subst 11779 11780 11683 11792 11809
= 11307 13
= 11306 1
* 5 11322
* 17 11325
= 11814 1
+ 5 11681
spec 8723 11681 8724
* 5 5657
+ 9378 11818
* 17 9997
+ 9381 11820
= 11821 1
+ 5 11818
+ 17 11820
= 11824 25
= 11820 1
* 64 17
spec 10315 17 10316
* 59 17
* 69 112
= 11830 1113
refl 11829
law 11832
subst 11831 59 64 11405 11833
= 1 11830
spec 84 17 11415
subst 11835 11829 11818 11836 11833
subst 11826 11829 11827 11834 11837
subst 11826 11827 11681 11828 11838
refl 11823
law 11840
subst 11825 11818 11681 11839 11841
+ 1 11820
= 11821 11843
refl 11819
law 11845
subst 11844 9378 5 4014 11846
subst 11822 11823 11816 11842 11847
spec 9410 5657 9411
subst 11815 11819 11816 11848 11849
subst 11815 11816 11682 11817 11850
= 11306 70
refl 463
law 11853
subst 11852 462 11322 11556 11854
subst 11812 11813 11682 11851 11855
refl 464
law 11857
subst 11811 463 11682 11856 11858
subst 11776 11777 11683 11810 11859
refl 465
law 11861
subst 11775 464 11683 11860 11862
subst 11680 11684 11315 11774 11863
refl 466
law 11865
subst 11679 465 11315 11864 11866
subst 11310 11661 11598 11678 11867
subst 11310 11598 11316 11660 11868
subst 11310 11316 468 11597 11869
gen 11870
gen 11871
gen 11872
mp 472 11304 11873
intro 11874
* 6077 5
* 6704 1
s 11877
= 11876 11878
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
= 58 259
imp 11886 89
all 11887
spec 7451 193 1395
spec 300 1 1395
mp 300 11889 11890
imp 692 186
imp 2251 11892
spec 2766 17 2767
spec 11893 112 11894
+ 193 5
= 11896 17
spec 481 5 1395
+ 6 17
= 11899 1
+ 51 13
+ 168 5
= 1 11902
= 11902 1
+ 4280 5
= 11905 1
+ 51 18
= 11907 296
refl 10832
law 11909
subst 11908 8 13 9584 11910
+ 4280 1
+ 51 25
= 11912 11913
spec 11360 5 11361
spec 11914 1 11915
subst 11906 10832 11901 11911 11916
= 11902 13
= 168 1
+ 5 51
spec 8723 51 8724
= 1 4308
= 4308 1
+ 5 0
s 11924
= 4316 193
add0 5
law 11927
refl 11925
law 11929
subst 11926 11924 5 11928 11930
addS 5 0
law 11932
subst 11923 11925 6 11931 11933
refl 11920
law 11935
subst 11922 11920 6 11934 11936
subst 11919 11920 9542 11921 11937
refl 7
law 11939
subst 11918 6 9542 11938 11940
subst 11904 11358 11901 11917 11941
subst 11903 7 11901 11942 11940
+ 296 5
spec 11360 1 11361
spec 11359 5 11945
= 11899 42
= 6 1
+ 1 51
spec 15 1 1395
spec 14 51 11950
= 1 11920
= 11920 1
+ 1 0
s 11954
= 11925 193
add0 1
law 11957
refl 11955
law 11959
subst 11956 11954 1 11958 11960
addS 1 0
law 11962
subst 11953 11955 193 11961 11963
refl 11949
law 11965
subst 11952 11949 193 11964 11966
subst 11948 11949 296 11951 11967
refl 11896
law 11969
subst 11947 193 296 11968 11970
subst 11900 11944 11901 11946 11971
subst 11900 11901 7 11943 11972
subst 11900 7 17 1395 11973
mp 11897 11898 11974
intro 11975
mp 483 11895 11976
mp 1922 11977 1395
mp 950 11891 11978
* 7605 5
s 11227
= 11980 11981
imp 11982 89
all 11983
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
* 6077 1
* 6076 6076
* 6076 11990
s 11991
= 11989 11992
imp 11993 89
all 11994
= 296 6076
imp 11996 89
all 11997
imp 11998 89
spec 411 440 1395
= 296 625
imp 12001 89
all 12002
imp 12003 89
imp 309 12004
imp 8903 12005
spec 316 168 1395
spec 12006 259 12007
mp 8899 12008 8934
mp 7498 12009 1395
mp 11999 12000 12010
* 620 747
s 12012
* 12013 5
s 11212
= 12014 12015
imp 12016 89
all 12017
imp 12018 89
imp 12019 89
all 12020
imp 12021 89
* 618 17
* 618 7604
* 12023 12024
+ 12025 5
* 7605 12026
= 12027 11981
imp 12028 89
all 12029
imp 12030 89
* 363 6076
* 3612 12032
+ 12033 1
spec 12020 12034 1395
* 6077 12034
* 6704 12033
s 12037
= 12036 12038
spec 12029 12033 1395
= 12027 1
* 6077 12033
+ 12042 11989
* 7605 12025
+ 12044 11980
= 12045 1
+ 12042 11992
* 7604 7604
* 7604 12048
s 12049
+ 12044 12050
= 12051 1
* 573 12033
s 12053
+ 12042 12054
* 6642 12025
s 12056
+ 12044 12057
= 12058 1
+ 6077 573
* 12060 12033
s 12061
+ 7605 6642
* 12063 12025
s 12064
* 1 12025
s 12066
= 12065 12067
= 1 6733
= 6733 1
+ 363 168
* 12071 572
s 12072
+ 618 363
* 12074 579
s 12075
= 12076 1
+ 6076 573
s 12078
= 1 12063
+ 7605 1
+ 7604 1
s 12082
= 12081 12083
spec 11 6076 1395
spec 12084 573 12085
refl 12060
law 12087
subst 12080 12060 12079 12086 12088
= 12076 193
* 12074 1
+ 628 368
= 12091 12092
+ 620 5
* 12094 1
+ 8206 59
= 12095 12096
all 12097
spec 80 363 1395
spec 12098 168 12099
spec 12093 572 12100
refl 12073
law 12102
subst 12090 12072 12078 12101 12103
subst 12077 12079 12060 12089 12104
s 4103
= 6733 12106
+ 363 17
s 12108
= 1 12074
addS 363 17
law 12111
refl 12071
law 12113
subst 12110 12071 12109 12112 12114
= 620 193
+ 618 112
= 1 12117
refl 12108
law 12119
subst 12118 12108 127 1395 12120
refl 618
law 12122
subst 12116 127 12108 12121 12123
subst 9553 12109 12071 12115 12124
refl 6704
law 12126
subst 12107 618 12071 12125 12127
subst 12070 12073 12060 12105 12128
subst 12069 6704 12060 12129 12127
refl 12062
law 12131
subst 12068 12060 6704 12130 12132
+ 12042 12053
s 12134
+ 12044 12056
s 12136
= 12137 193
= 1 12064
* 12063 1
* 7605 1
* 6642 1
+ 12141 12142
= 12140 12143
+ 12013 5
* 12145 1
* 12013 1
+ 12147 59
= 12146 12148
all 12149
spec 80 6077 1395
spec 12150 573 12151
spec 12144 12033 12152
refl 12061
law 12154
subst 12139 12061 12134 12153 12155
refl 12135
law 12157
subst 12138 12134 12061 12156 12158
addS 12042 12053
law 12160
subst 12059 12135 12062 12159 12161
subst 12059 12062 12038 12133 12162
+ 12044 193
= 12051 12164
= 1 12056
= 12056 1
* 168 3612
* 572 12032
* 12168 12169
* 579 12024
* 1 12171
= 12172 12049
* 363 12023
= 1 12174
= 12174 1
* 168 5
* 363 12177
* 363 17
* 618 12179
= 12180 628
refl 12178
law 12182
subst 12181 12177 572 1395 12183
+ 11685 9997
+ 10021 12185
+ 5 12186
= 1 12180
= 12180 1
+ 5 10021
* 4282 12190
* 4338 10004
= 12192 1
+ 12190 12185
+ 10004 1
+ 17 11377
= 12195 12196
spec 9284 10021 9285
spec 12197 12185 12198
* 51 12190
* 112 12190
+ 12200 12201
* 51 10004
* 127 10004
+ 12203 12204
= 12205 1
+ 12190 12201
+ 10004 12204
= 12208 12195
= 12204 1
+ 9997 11685
+ 1 5826
= 11345 12212
spec 15 9997 1395
spec 12213 11685 12214
* 112 10021
+ 148 12216
* 127 9999
+ 146 12218
= 12219 1
+ 9997 12216
+ 5826 12218
= 12222 11345
= 12218 1
* 5 413
* 17 3921
= 12226 70
refl 12225
law 12228
subst 12227 413 9999 10402 12229
* 9997 17
* 5826 1
* 17 3456
= 12232 12233
spec 11413 112 11414
spec 12234 17 12235
* 148 17
* 146 112
= 12238 1113
refl 12237
law 12240
subst 12239 148 9997 10730 12241
= 1 12238
* 146 1
* 127 70
= 12244 12245
spec 4229 5 4230
spec 12246 17 12247
subst 12243 12237 12216 12248 12241
subst 12224 12237 12231 12242 12249
subst 12224 12231 12225 12236 12250
subst 12224 12225 11685 12230 12251
refl 12221
law 12253
subst 12223 12216 11685 12252 12254
+ 1 12218
= 12219 12256
refl 12217
law 12258
subst 12257 148 9997 10730 12259
subst 12220 12221 12211 12255 12260
* 127 25
+ 146 3456
= 12262 12263
* 259 8
+ 4225 3461
= 12265 12266
all 12267
spec 74 112 1395
spec 12268 5 12269
spec 12264 10021 12270
subst 12210 12217 12211 12261 12271
subst 12210 12211 12185 12215 12272
refl 12207
law 12274
subst 12209 12201 12185 12273 12275
+ 1 12204
= 12205 12277
= 12203 1
* 51 10021
+ 225 12280
+ 5039 10776
= 12282 1
+ 5 12280
+ 17 10776
= 12285 25
spec 56 10021 1395
refl 12284
law 12288
subst 12286 12280 10021 12287 12289
+ 1 10776
= 12282 12291
refl 12281
law 12293
subst 12292 225 5 10790 12294
subst 12283 12284 12190 12290 12295
spec 10797 10021 10803
subst 12279 12281 12190 12296 12297
refl 12202
law 12299
subst 12278 12200 12190 12298 12300
subst 12206 12207 12194 12276 12301
spec 10897 12190 10898
subst 12193 12202 12194 12302 12303
subst 12193 12194 12187 12199 12304
* 4282 12177
* 4338 12179
= 12307 10895
= 12179 1
* 4280 5
* 4282 17
= 12311 1
+ 225 69
+ 5039 413
= 12314 1
+ 5 69
+ 17 413
= 12317 25
refl 12316
law 12319
subst 12318 69 10021 11586 12320
= 12314 11710
refl 12313
law 12323
subst 12322 225 5 10790 12324
subst 12315 12316 12190 12321 12325
= 10877 10880
spec 9546 17 9547
spec 12327 5 12328
subst 12312 12313 12190 12326 12329
= 12179 5657
refl 12177
law 12332
subst 12331 168 4280 4328 12333
subst 12309 12310 12190 12330 12334
refl 12306
law 12336
subst 12308 12177 12190 12335 12337
* 1 12179
= 12180 12339
subst 12340 363 4282 10376 12183
subst 12189 12306 12191 12338 12341
subst 12189 12191 12187 12305 12342
subst 12188 12178 12187 12343 12183
+ 5 9997
* 4280 12345
+ 17 5826
* 4282 12347
= 12348 1
+ 10021 11685
+ 12345 12350
+ 9999 11784
+ 12347 12352
= 12353 1
+ 9997 12350
+ 5 12355
+ 5826 12352
+ 17 12357
= 12358 25
= 12357 1
+ 10021 12211
+ 5826 11784
+ 9999 12362
= 12363 11377
refl 12361
law 12365
subst 12364 12211 12185 12215 12366
+ 5826 11377
+ 9999 11345
= 12368 12369
+ 854 8
+ 854 1
+ 5 12372
= 12371 12373
all 12374
spec 34 9997 1395
spec 12375 10021 12376
spec 12370 11685 12377
subst 12360 12361 12186 12367 12378
refl 12356
law 12380
subst 12359 12355 12186 12379 12381
+ 12347 1
+ 17 11345
= 12383 12384
spec 9284 9997 9285
spec 12385 12350 12386
subst 12354 12356 12187 12382 12387
* 51 12345
* 17 12345
+ 12389 12390
* 51 12347
* 112 12347
+ 12392 12393
= 12394 1
+ 12345 12390
+ 12347 12393
= 12397 12383
= 12393 1
+ 69 11820
* 112 5826
+ 413 12401
= 12402 1
+ 10021 11820
+ 9999 12401
= 12405 11377
= 12401 1
* 10021 112
spec 11451 112 11452
* 413 127
= 12410 3373
refl 11830
law 12412
subst 12411 69 10021 11586 12413
= 1 12410
spec 11728 112 11729
subst 12415 11830 11820 12416 12413
subst 12407 11830 12408 12414 12417
subst 12407 12408 11685 12409 12418
refl 12404
law 12420
subst 12406 11820 11685 12419 12421
+ 1 12401
= 12402 12423
refl 12400
law 12425
subst 12424 69 10021 11586 12426
subst 12403 12404 12350 12422 12427
* 112 25
+ 413 318
= 12429 12430
spec 10215 5 10216
spec 12431 9997 12432
subst 12399 12400 12350 12428 12433
refl 12396
law 12435
subst 12398 12390 12350 12434 12436
+ 1 12393
= 12394 12438
= 12392 1
+ 225 11488
* 51 5826
+ 5039 12442
= 12443 1
+ 5 11488
+ 17 12442
= 12446 25
spec 56 9997 1395
refl 12445
law 12449
subst 12447 11488 9997 12448 12450
+ 1 12442
= 12443 12452
refl 12441
law 12454
subst 12453 225 5 10790 12455
subst 12444 12445 12345 12451 12456
spec 10797 9997 10803
subst 12440 12441 12345 12457 12458
refl 12391
law 12460
subst 12439 12389 12345 12459 12461
subst 12395 12396 12351 12437 12462
spec 12327 12345 12328
subst 12349 12391 12351 12463 12464
subst 12349 12351 12187 12388 12465
* 4280 3612
* 4282 12023
= 12468 10877
= 12023 1
* 4282 5
* 4338 17
= 12472 1
+ 225 148
+ 5039 146
= 12475 1
+ 5 148
+ 17 146
= 12478 25
refl 12477
law 12480
subst 12479 148 9997 10730 12481
+ 1 146
= 12475 12483
refl 12474
law 12485
subst 12484 225 5 10790 12486
subst 12476 12477 12345 12482 12487
spec 10897 5 10898
subst 12473 12474 12345 12488 12489
= 12023 5657
refl 3612
law 12492
subst 12491 363 4282 10376 12493
subst 12470 12471 12345 12490 12494
refl 12467
law 12496
subst 12469 3612 12345 12495 12497
* 1 12023
= 12174 12499
refl 12168
law 12501
subst 12500 168 4280 4328 12502
subst 12176 12467 12346 12498 12503
subst 12176 12346 12187 12466 12504
subst 12176 12187 12178 12344 12505
subst 12176 12178 6076 12184 12506
subst 12175 12168 6076 12507 12502
* 7604 1
= 12509 12049
= 1 12171
= 12171 1
* 572 363
* 12513 6076
* 579 618
* 12515 7604
* 1 7604
= 12516 12517
* 579 1
= 12519 4103
spec 66 572 1395
spec 12520 363 12521
refl 12514
law 12523
subst 12518 12513 6076 12522 12524
= 1 12516
* 12515 1
* 579 628
= 12527 12528
* 747 5
* 12530 1
* 747 59
= 12531 12532
all 12533
spec 86 572 1395
spec 12534 363 12535
spec 12529 6076 12536
subst 12526 12514 12169 12537 12524
subst 12512 12514 11990 12525 12538
refl 12169
law 12540
subst 12511 12169 11990 12539 12541
refl 11991
law 12543
subst 12510 11990 12169 12542 12544
subst 12173 6076 12168 12508 12545
* 12023 1
* 6642 12547
* 12174 12519
= 12548 12549
* 6688 59
* 747 1
* 625 12552
= 12551 12553
all 12554
* 4953 59
* 1086 70
= 12556 12557
all 12558
all 12559
spec 419 168 1395
spec 12560 572 12561
spec 12555 3612 12562
spec 12550 12032 12563
subst 12167 12170 11991 12546 12564
refl 12053
law 12566
subst 12166 12053 11991 12565 12567
refl 12047
law 12569
subst 12165 11991 12053 12568 12570
subst 12052 12055 12038 12163 12571
+ 12044 1
= 12045 12573
refl 12043
law 12575
subst 12574 11989 11992 1395 12576
subst 12046 12047 12038 12572 12577
+ 12025 1
* 7605 12579
+ 12044 12141
= 12580 12581
* 12013 8
+ 12014 12147
= 12583 12584
all 12585
spec 74 6077 1395
spec 12586 12033 12587
spec 12582 1 12588
subst 12041 12043 12038 12578 12589
mp 12039 12040 12590
intro 12591
mp 12031 12035 12592
intro 12593
mp 12022 1395 12594
intro 12595
gen 12596
mp 11995 12011 12597
intro 12598
dne 12599
mp 11988 1395 12600
intro 12601
gen 12602
mp 11888 11979 12603
intro 12604
dne 12605
mp 11885 1395 12606
intro 12607
gen 12608
mp 218 1395 12609
intro 12610
dne 12611
intro 12612
intro 12613
intro 12614
intro 12615
gen 12616
gen 12617
gen 12618
gen 12619
mp 461 11875 12620
intro 12621
* 3921 69
= 12623 1
* 112 83
* 112 69
* 127 12626
= 12627 1
* 112 10314
* 146 148
= 1 12630
spec 12246 70 12247
refl 415
law 12633
subst 12631 415 12629 12632 12634
= 12627 3456
= 12626 1
* 17 148
= 1 12638
= 12638 1
= 12638 70
refl 10314
law 12642
subst 12641 70 5657 11437 12643
subst 12640 11818 11681 11839 12644
subst 12639 10314 11681 12645 12643
* 17 64
= 12216 1
* 1 69
= 12225 59
refl 12649
law 12651
subst 12650 69 10021 11586 12652
* 5657 5
spec 11429 5 11430
* 70 5
= 12237 5657
refl 12656
law 12658
subst 12657 70 5657 11437 12659
= 1 12237
spec 11412 5 11442
subst 12661 12656 12647 12662 12659
subst 12648 12656 12654 12660 12663
subst 12648 12654 12649 12655 12664
subst 12648 12649 11681 12653 12665
= 12626 318
refl 83
law 12668
subst 12667 59 64 11405 12669
subst 12637 12647 11681 12666 12670
subst 12637 11681 10314 12646 12671
refl 12625
law 12673
subst 12636 83 10314 12672 12674
subst 12628 12629 415 12635 12675
spec 10710 59 10711
subst 12624 12625 415 12676 12677
gen 12678
gen 12679
gen 12680
gen 12681
mp 420 12622 12682
intro 12683
spec 402 1 1395
mp 309 12685 1395
* 168 1
* 17 11311
s 12688
= 12687 12689
imp 12690 89
all 12691
imp 12692 89
s 59
* 6 12694
= 12695 406
spec 12691 12694 1395
s 64
* 193 12698
* 1 1
* 1 12700
s 12701
= 12699 12702
subst 3410 5 193 1395 3418
* 6 5
s 12705
* 6319 12706
= 12707 1
+ 12700 12701
+ 12700 12709
+ 12700 12710
+ 1 12711
+ 1 12712
+ 1 12713
+ 51 12714
+ 51 12715
* 193 193
* 193 12717
s 12718
* 6 6
* 6 12720
s 12721
= 1 12722
= 12722 1
+ 12715 51
+ 404 405
+ 404 12726
+ 404 12727
+ 5 12728
+ 5 12729
+ 5 12730
+ 51 12731
+ 12732 51
= 12733 1
+ 12714 51
+ 51 12735
+ 12731 51
+ 51 12737
= 12738 296
= 12737 1
+ 51 12713
+ 1 12741
spec 10833 12713 10835
+ 12713 51
+ 1 12744
+ 12730 51
+ 5 12746
= 12747 8
= 12746 1
+ 51 12712
+ 1 12750
spec 10833 12712 10835
+ 12712 51
+ 1 12753
+ 12729 51
+ 5 12755
= 12756 8
= 12755 1
+ 51 12711
+ 1 12759
spec 10833 12711 10835
+ 12711 51
+ 1 12762
+ 12728 51
+ 5 12764
= 12765 8
= 12764 1
+ 51 12710
+ 12700 12768
+ 404 296
+ 404 1
+ 51 12771
= 12770 12772
+ 11311 8
+ 11311 1
+ 5 12775
= 12774 12776
all 12777
spec 34 12700 1395
spec 12778 51 12779
spec 12773 12710 12780
+ 12710 51
+ 12700 12782
+ 12727 51
+ 404 12784
= 12785 12771
= 12784 1
+ 51 12709
+ 12700 12788
spec 12773 12709 12780
+ 12709 51
+ 12700 12791
+ 12726 51
+ 404 12793
= 12794 12771
= 12793 1
+ 51 12701
+ 12700 12797
spec 12773 12701 12780
+ 12701 51
+ 12700 12800
+ 405 51
+ 404 12802
= 12803 12771
+ 405 1
+ 1 405
= 12805 12806
spec 15 12701 1395
spec 12807 51 12808
refl 12801
law 12810
subst 12804 12800 12797 12809 12811
+ 12726 1
+ 404 12805
= 12813 12814
+ 11311 5
+ 12816 1
= 12817 12774
all 12818
spec 23 12700 1395
spec 12819 12701 12820
spec 12815 51 12821
subst 12796 12801 12798 12812 12822
subst 12796 12798 12788 12799 12823
refl 12792
law 12825
subst 12795 12791 12788 12824 12826
+ 12727 1
+ 404 12813
= 12828 12829
spec 12819 12709 12820
spec 12830 51 12831
subst 12787 12792 12789 12827 12832
subst 12787 12789 12768 12790 12833
refl 12783
law 12835
subst 12786 12782 12768 12834 12836
+ 12728 1
+ 404 12828
= 12838 12839
spec 12819 12710 12820
spec 12840 51 12841
subst 12767 12783 12769 12837 12842
subst 12767 12769 12759 12781 12843
refl 12763
law 12845
subst 12766 12762 12759 12844 12846
+ 12729 1
+ 5 12838
= 12848 12849
spec 22 12711 9327
spec 12850 51 12851
subst 12758 12763 12760 12847 12852
subst 12758 12760 12750 12761 12853
refl 12754
law 12855
subst 12757 12753 12750 12854 12856
+ 12730 1
+ 5 12848
= 12858 12859
spec 22 12712 9327
spec 12860 51 12861
subst 12749 12754 12751 12857 12862
subst 12749 12751 12741 12752 12863
refl 12745
law 12865
subst 12748 12744 12741 12864 12866
+ 12731 1
+ 5 12858
= 12868 12869
spec 22 12713 9327
spec 12870 51 12871
subst 12740 12745 12742 12867 12872
subst 12740 12742 12715 12743 12873
refl 12736
law 12875
subst 12739 12735 12715 12874 12876
+ 12732 1
+ 51 12868
= 12878 12879
spec 11360 12714 11361
spec 12880 51 12881
subst 12734 12736 12716 12877 12882
s 12715
= 1 12733
+ 12715 0
s 12886
+ 12732 0
s 12888
= 12889 193
add0 12715
law 12891
refl 12887
law 12893
subst 12890 12886 12715 12892 12894
addS 12715 0
law 12896
subst 12734 12887 12884 12895 12897
refl 12725
law 12899
subst 12885 12725 12884 12898 12900
= 12722 193
= 12721 1
+ 1 12700
+ 1 12904
+ 51 12905
* 296 12906
+ 5 404
+ 5 12908
+ 51 12909
* 9542 12910
= 12911 1
+ 1 12710
+ 12906 12913
+ 5 12727
+ 12910 12915
= 12916 1
+ 12905 12913
+ 51 12918
+ 12909 12915
+ 51 12920
= 12921 296
= 12920 1
+ 12904 12913
+ 1 12924
+ 12908 12915
+ 5 12926
= 12927 8
= 12926 1
+ 12700 12913
+ 1 12930
+ 404 12915
+ 5 12932
= 12933 8
+ 404 8
+ 5 12771
= 12935 12936
spec 12778 1 12779
spec 12937 12710 12938
refl 12931
law 12940
subst 12934 12930 12712 12939 12941
+ 12908 1
= 12943 12936
spec 22 12700 9327
spec 12944 12913 12945
subst 12929 12931 12713 12942 12946
refl 12925
law 12948
subst 12928 12924 12713 12947 12949
+ 12909 1
+ 5 12943
= 12951 12952
spec 22 12904 9327
spec 12953 12913 12954
subst 12923 12925 12714 12950 12955
refl 12919
law 12957
subst 12922 12918 12714 12956 12958
+ 12910 1
+ 51 12951
= 12960 12961
spec 11360 12905 11361
spec 12962 12913 12963
subst 12917 12919 12715 12959 12964
* 51 12906
* 1 12906
+ 12966 12967
* 51 12910
* 5 12910
+ 12969 12970
= 12971 1
+ 12906 12967
+ 12910 12970
= 12974 12960
= 12970 1
* 1 12905
+ 52 12977
* 5 12909
+ 9378 12979
= 12980 1
+ 1 12977
+ 5 12979
= 12983 8
= 12979 1
* 1 12904
+ 12700 12986
* 5 12908
+ 404 12988
= 12989 12771
* 5 8
+ 404 59
= 12991 12992
spec 73 1 9431
spec 12993 12700 12994
refl 12987
law 12996
subst 12990 12986 12709 12995 12997
spec 12993 12904 12994
subst 12985 12987 12710 12998 12999
refl 12982
law 13001
subst 12984 12977 12710 13000 13002
+ 1 12979
= 12980 13004
refl 12978
law 13006
subst 13005 52 1 9439 13007
subst 12981 12982 12913 13003 13008
spec 9446 12905 9447
subst 12976 12978 12913 13009 13010
refl 12973
law 13012
subst 12975 12967 12913 13011 13013
+ 1 12970
= 12971 13015
= 12969 1
* 51 12905
+ 11485 13018
* 51 12909
+ 11485 13020
= 13021 1
+ 51 13018
+ 51 13020
= 13024 296
= 13020 1
* 51 12904
+ 55 13027
* 51 12908
+ 225 13029
= 13030 1
+ 1 13027
+ 5 13029
= 13033 8
= 13029 1
* 51 12700
+ 55 13036
* 51 404
+ 225 13038
= 13039 1
+ 1 13036
+ 5 13038
= 13042 8
spec 56 12700 1395
refl 13041
law 13045
subst 13043 13036 12700 13044 13046
+ 1 13038
= 13039 13048
refl 13037
law 13050
subst 13049 55 1 9928 13051
subst 13040 13041 12904 13047 13052
spec 10801 1 10802
spec 10800 12700 13054
subst 13035 13037 12904 13053 13055
refl 13032
law 13057
subst 13034 13027 12904 13056 13058
+ 1 13029
= 13030 13060
refl 13028
law 13062
subst 13061 55 1 9928 13063
subst 13031 13032 12905 13059 13064
spec 10800 12904 13054
subst 13026 13028 12905 13065 13066
refl 13023
law 13068
subst 13025 13018 12905 13067 13069
+ 1 13020
= 13021 13071
refl 13019
law 13073
subst 13072 11485 51 11500 13074
subst 13022 13023 12906 13070 13075
spec 11507 12905 11508
subst 13017 13019 12906 13076 13077
refl 12968
law 13079
subst 13016 12966 12906 13078 13080
subst 12972 12973 12914 13014 13081
spec 9546 1 9547
spec 9545 12906 13083
subst 12912 12968 12914 13082 13084
subst 12912 12914 12715 12965 13085
* 296 12717
* 9542 12720
= 13088 9543
= 12720 1
* 296 296
* 9542 9542
= 13092 1
+ 296 12904
spec 11359 12904 11945
* 1 296
+ 11505 13096
* 51 9542
* 5 9542
+ 13098 13099
= 13100 1
+ 296 13096
+ 9542 13099
= 13103 11358
= 13099 1
+ 52 12700
+ 9378 404
+ 1 404
= 13107 13108
refl 13106
law 13110
subst 13109 52 1 9439 13111
spec 9446 1 9447
subst 13105 13106 12904 13112 13113
refl 13102
law 13115
subst 13104 13096 12904 13114 13116
+ 1 13099
= 13100 13118
= 13098 1
+ 11485 225
= 13121 1
+ 51 55
+ 51 225
= 13124 296
refl 13123
law 13126
subst 13125 55 1 9928 13127
+ 1 225
= 13121 13129
refl 11506
law 13131
subst 13130 11485 51 11500 13132
subst 13122 13123 296 13128 13133
spec 11507 1 11508
subst 13120 11506 296 13134 13135
refl 13097
law 13137
subst 13119 11505 296 13136 13138
subst 13101 13102 13094 13117 13139
spec 9545 296 13083
subst 13093 13097 13094 13140 13141
subst 13093 13094 12906 13095 13142
* 296 193
* 9542 6
= 13145 9543
refl 13144
law 13147
subst 13146 193 296 11968 13148
* 1 6
= 12720 13150
refl 12717
law 13152
subst 13151 193 296 11968 13153
subst 13090 13144 13091 13149 13154
subst 13090 13091 12906 13143 13155
refl 13087
law 13157
subst 13089 12717 12906 13156 13158
* 1 12720
= 12721 13160
refl 12718
law 13162
subst 13161 193 296 11968 13163
subst 12903 13087 12907 13159 13164
subst 12903 12907 12715 13086 13165
refl 12719
law 13167
subst 12902 12718 12715 13166 13168
subst 12724 12884 12725 12901 13169
subst 12724 12725 12716 12883 13170
subst 12723 12719 12716 13171 13168
+ 51 296
+ 51 12904
* 13173 13174
+ 51 9542
+ 51 12908
* 13176 13177
= 13178 1
+ 1 12913
+ 51 13180
+ 13174 13181
+ 5 12915
+ 51 13183
+ 13177 13184
= 13185 1
+ 12904 13181
+ 51 13187
+ 12908 13184
+ 51 13189
= 13190 296
= 13189 1
+ 12700 13181
+ 1 13193
+ 404 13184
+ 5 13195
= 13196 8
= 13195 1
+ 12700 13180
+ 51 13199
+ 404 13183
+ 51 13201
= 13202 296
= 13201 1
spec 12937 12913 12938
subst 13204 12931 12713 12942 13205
refl 13200
law 13207
subst 13203 13199 12713 13206 13208
spec 12773 13180 12780
subst 13198 13200 12741 13209 13210
refl 13194
law 13212
subst 13197 13193 12741 13211 13213
spec 12944 13181 12945
subst 13192 13194 12742 13214 13215
subst 13192 12742 12715 12743 13216
refl 13188
law 13218
subst 13191 13187 12715 13217 13219
+ 13177 1
+ 51 12943
= 13221 13222
spec 11360 12904 11361
spec 13223 13181 13224
subst 13186 13188 12716 13220 13225
* 51 13174
* 296 13174
+ 13227 13228
* 51 13177
* 9542 13177
+ 13230 13231
= 13232 1
+ 13174 13228
+ 13177 13231
= 13235 13221
= 13231 1
+ 1 12709
+ 13174 13238
+ 5 12726
+ 13177 13240
= 13241 1
+ 12904 13238
+ 51 13243
+ 12908 13240
+ 51 13245
= 13246 296
= 13245 1
+ 12700 13238
+ 1 13249
+ 404 13240
+ 5 13251
= 13252 8
spec 12937 12709 12938
refl 13250
law 13255
subst 13253 13249 12913 13254 13256
spec 12944 13238 12945
subst 13248 13250 13180 13257 13258
refl 13244
law 13260
subst 13247 13243 13180 13259 13261
spec 13223 13238 13224
subst 13242 13244 13181 13262 13263
* 1 13174
+ 13227 13265
* 5 13177
+ 13230 13267
= 13268 1
+ 13174 13265
+ 13177 13267
= 13271 13221
= 13267 1
+ 52 12986
+ 9378 12988
= 13275 1
+ 1 12986
+ 5 12988
= 13278 8
refl 13277
law 13280
subst 13279 12986 12709 12995 13281
+ 1 12988
= 13275 13283
refl 13274
law 13285
subst 13284 52 1 9439 13286
subst 13276 13277 13238 13282 13287
spec 9446 12904 9447
subst 13273 13274 13238 13288 13289
refl 13270
law 13291
subst 13272 13265 13238 13290 13292
+ 1 13267
= 13268 13294
= 13230 1
+ 11485 13027
+ 11485 13029
= 13298 1
+ 51 13027
+ 51 13029
= 13301 296
refl 13300
law 13303
subst 13302 13027 12904 13056 13304
= 13298 13060
refl 13297
law 13307
subst 13306 11485 51 11500 13308
subst 13299 13300 13174 13305 13309
spec 11507 12904 11508
subst 13296 13297 13174 13310 13311
refl 13266
law 13313
subst 13295 13227 13174 13312 13314
subst 13269 13270 13239 13293 13315
spec 9545 13174 13083
subst 13237 13266 13239 13316 13317
subst 13237 13239 13181 13264 13318
refl 13234
law 13320
subst 13236 13228 13181 13319 13321
+ 1 13231
= 13232 13323
refl 13229
law 13325
subst 13324 13227 13174 13312 13326
subst 13233 13234 13182 13322 13327
* 13176 1
+ 55 9543
= 13329 13330
spec 9546 296 9547
spec 13331 13174 13332
subst 13179 13229 13182 13328 13333
subst 13179 13182 12716 13226 13334
* 193 1
s 13336
* 13173 13337
* 13176 12706
= 13339 13329
= 12706 1
+ 12904 51
+ 12908 51
= 13343 1
+ 51 12700
+ 1 13345
spec 10833 12700 10835
+ 12700 51
+ 1 13348
+ 404 51
+ 5 13350
= 13351 8
= 12771 13108
spec 15 12700 1395
spec 13353 51 13354
refl 13349
law 13356
subst 13352 13348 13345 13355 13357
spec 12944 51 12945
subst 13344 13349 13346 13358 13359
subst 13344 13346 13174 13347 13360
s 12904
= 1 13343
+ 12904 0
s 13364
+ 12908 0
s 13366
= 13367 193
add0 12904
law 13369
refl 13365
law 13371
subst 13368 13364 12904 13370 13372
addS 12904 0
law 13374
subst 13344 13365 13362 13373 13375
refl 13342
law 13377
subst 13363 13342 13362 13376 13378
= 12706 193
= 12705 1
* 296 1
* 9542 5
= 13383 1
+ 55 12700
+ 225 404
= 13386 13108
refl 13385
law 13388
subst 13387 55 1 9928 13389
spec 9545 1 13083
subst 13384 13385 12904 13390 13391
= 12705 64
refl 13336
law 13394
subst 13393 193 296 11968 13395
subst 13381 13382 12904 13392 13396
refl 13337
law 13398
subst 13380 13336 12904 13397 13399
subst 13341 13362 13342 13379 13400
subst 13341 13342 13174 13361 13401
refl 13338
law 13403
subst 13340 13337 13174 13402 13404
* 1 12706
= 12707 13406
s 193
= 6319 1
+ 296 51
+ 9542 51
= 13411 1
+ 51 11949
+ 51 11920
= 13414 296
refl 13413
law 13416
subst 13415 11949 296 11951 13417
spec 11359 51 11945
subst 13412 13413 13173 13418 13419
s 296
= 1 13411
+ 296 0
s 13423
+ 9542 0
s 13425
= 13426 193
add0 296
law 13428
refl 13424
law 13430
subst 13427 13423 296 13429 13431
addS 296 0
law 13433
subst 13412 13424 13421 13432 13434
refl 13410
law 13436
subst 13422 13410 13421 13435 13437
= 6319 193
refl 13408
law 13440
subst 13439 193 296 11968 13441
subst 13409 13421 13410 13438 13442
subst 13409 13410 13173 13420 13443
* 13408 13337
refl 13445
law 13446
subst 13407 13408 13173 13444 13447
subst 12708 13338 13175 13405 13448
subst 12708 13175 12716 13335 13449
subst 12708 12716 12719 13172 13450
subst 12703 193 5 12704 13451
mp 12696 12697 13452
intro 13453
mp 12693 1395 13454
intro 13455
gen 13456
mp 196 12686 13457
intro 13458
dne 13459
intro 13460
gen 13461
mp 412 12684 13462
intro 13463
spec 198 1 1395
mp 309 3282 1395
mp 3278 13466 3289
intro 13467
mp 192 13465 13468
intro 13469
gen 13470
mp 403 13464 13471
intro 13472
imp 390 89
all 13474
= 7998 17
imp 13476 89
all 13477
imp 13478 89
imp 13479 89
imp 673 13480
imp 13481 89
imp 13482 89
all 13483
imp 13484 89
* 193 5
spec 380 13486 1395
spec 13485 17 13487
imp 681 89
all 13489
imp 13490 89
spec 13489 1 1395
imp 8005 681
* 441 1
+ 13494 5
= 13495 572
imp 13496 89
all 13497
imp 13498 89
imp 13499 89
imp 5791 13500
imp 13501 89
imp 13502 5800
all 13503
= 383 579
imp 13505 89
all 13506
imp 13507 89
imp 13508 89
imp 249 13509
imp 13510 89
= 579 251
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
imp 249 13516
imp 13517 89
imp 13511 13518
all 13519
all 13520
spec 394 112 1395
spec 13521 17 13522
spec 13504 5 13523
spec 13493 1 13524
mp 390 13525 1395
mp 258 13492 13526
intro 13527
mp 13491 1395 13528
intro 13529
gen 13530
mp 13475 13488 13531
intro 13532
dne 13533
gen 13534
gen 13535
gen 13536
mp 401 13473 13537
intro 13538
mp 389 1395 8144
intro 13540
dne 13541
mp 249 1395 13542
mp 387 1395 1395
intro 13544
intro 13545
mp 389 1395 13546
intro 13547
dne 13548
spec 524 1 1395
= 259 1
= 1 8157
subst 13552 383 127 1395 8168
subst 13551 383 251 8169 13553
mp 252 13550 13554
intro 13555
mp 526 1395 13556
intro 13557
gen 13558
mp 386 13549 13559
intro 13560
dne 13561
mp 255 13543 13562
intro 13563
intro 13564
gen 13565
gen 13566
gen 13567
gen 13568
mp 395 13539 13569
intro 13570
= 369 168
imp 13572 89
all 13573
imp 13574 89
imp 13575 89
imp 367 13576
imp 13577 89
imp 13578 89
all 13579
imp 13580 89
imp 379 13581
all 13582
= 7 168
imp 13584 89
all 13585
imp 13586 89
+ 12687 5
= 13588 0
imp 13589 89
all 13590
imp 13591 89
imp 13592 89
imp 13587 13593
imp 13594 89
imp 13595 89
all 13596
imp 13597 89
ind 379
+ 58 0
= 13600 0
imp 13601 89
all 13602
imp 13603 89
imp 13604 89
imp 300 13605
imp 13606 89
spec 13596 0 1395
mp 300 1395 11890
* 193 0
+ 13610 0
= 13611 0
spec 13602 0 1395
* 6 0
+ 13614 0
= 13615 1
mul0 193
law 13617
add0 13610
law 13619
subst 13616 13610 0 13618 13620
mp 13612 13613 13621
intro 13622
mp 13604 13609 13623
intro 13624
mp 13607 13608 13625
intro 13626
mp 13598 13599 13627
+ 628 5
= 13629 363
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
imp 10991 13634
imp 13635 89
imp 13636 89
all 13637
imp 13638 89
mp 373 1395 1395
intro 13640
intro 13641
mp 375 1395 13642
intro 13643
dne 13644
+ 8206 5
= 13646 618
imp 13647 89
all 13648
imp 13649 89
imp 13650 89
imp 11073 13651
imp 13652 89
imp 13653 89
all 13654
imp 13655 89
= 6 363
imp 13657 89
= 6015 618
imp 13659 89
all 13660
imp 13661 89
+ 628 168
= 13663 363
imp 13664 89
all 13665
imp 13666 89
imp 13667 89
imp 13662 13668
imp 13669 89
spec 13654 6 1395
imp 11919 89
= 6020 5
imp 13673 89
all 13674
imp 13675 89
imp 13672 13676
imp 2752 13677
spec 210 6 1395
spec 13678 363 13679
mp 7329 13680 1395
mp 13658 13681 1395
mp 13662 1395 13682
+ 368 6
= 13684 168
spec 13665 1 1395
+ 625 168
= 13687 1
s 369
s 8190
= 13690 193
refl 13689
law 13692
subst 13691 369 17 1395 13693
addS 368 5
law 13695
subst 13688 13689 168 13694 13696
mp 13685 13686 13697
intro 13698
mp 13667 13683 13699
intro 13700
mp 13670 13671 13701
intro 13702
mp 13656 1395 13703
intro 13704
+ 628 0
= 13706 363
imp 13707 89
all 13708
imp 13709 89
imp 13710 89
imp 8903 13711
imp 13712 89
spec 13654 0 1395
spec 300 112 1395
mp 8903 1395 13715
* 363 193
+ 13717 0
= 13718 168
spec 13708 193 1395
+ 8625 0
= 13721 1
+ 368 363
= 8470 1
+ 64 1
+ 64 168
= 13725 13726
= 1 618
subst 2556 6 363 1395 2558
refl 363
law 13730
subst 13728 363 6 13729 13731
+ 58 6
refl 13733
law 13734
subst 13727 6 363 13732 13735
subst 13724 13684 168 13697 13736
mulS 363 1
law 13738
add0 13717
law 13740
subst 13722 13717 13723 13739 13741
subst 13722 13723 168 13737 13742
mp 13719 13720 13743
intro 13744
mp 13710 13716 13745
intro 13746
mp 13713 13714 13747
intro 13748
mp 13656 1395 13749
intro 13750
mp 13658 13705 13751
intro 13752
dne 13753
mp 13656 1395 13754
intro 13755
gen 13756
mp 372 13645 13757
intro 13758
dne 13759
intro 13760
mp 375 1395 8360
intro 13762
dne 13763
mp 367 13761 13764
mp 13639 1395 13765
intro 13766
gen 13767
mp 378 1395 13768
intro 13769
dne 13770
intro 13771
gen 13772
mp 13583 13628 13773
gen 13774
mp 381 13571 13775
intro 13776
= 8 363
imp 13778 89
all 13779
imp 13780 89
imp 13781 348
imp 309 13782
all 13783
imp 13784 352
imp 13785 89
imp 13786 89
imp 309 13787
imp 13788 89
imp 13789 89
all 13790
imp 13791 89
imp 360 13792
all 13793
= 8 0
imp 13795 89
all 13796
imp 13797 89
imp 13798 348
imp 309 13799
all 13800
imp 13801 200
imp 13802 89
imp 13803 89
imp 309 13804
imp 13805 89
imp 13806 89
all 13807
imp 13808 89
ind 360
= 59 168
imp 13811 89
all 13812
imp 13813 89
imp 13798 13814
imp 309 13815
all 13816
imp 102 89
imp 13817 13818
imp 13819 89
imp 13820 89
imp 300 13821
imp 13822 89
spec 13807 193 1395
= 296 0
imp 13825 89
all 13826
imp 13827 89
spec 181 0 1395
spec 2544 1 2545
spec 2543 0 13830
mp 309 13831 1395
mp 13798 13832 1395
mp 13828 13829 13833
intro 13834
dne 13835
intro 13836
intro 13837
gen 13838
mp 13817 1395 13839
mp 102 13840 7980
intro 13841
mp 13820 13609 13842
intro 13843
mp 13823 13824 13844
intro 13845
mp 13809 13810 13846
= 8 618
imp 13848 89
all 13849
imp 13850 89
imp 13851 348
imp 309 13852
all 13853
imp 692 89
imp 13854 13855
imp 13856 89
imp 13857 89
imp 309 13858
imp 13859 89
imp 13860 89
all 13861
imp 13862 89
* 5 168
= 296 13864
imp 13865 89
all 13866
imp 13867 89
* 17 363
= 59 13869
imp 13870 89
all 13871
imp 13872 89
imp 13781 13873
imp 309 13874
all 13875
= 113 13864
imp 13877 89
all 13878
imp 13879 89
imp 13880 89
imp 13876 13881
imp 13882 89
imp 13883 89
imp 13868 13884
imp 13885 89
spec 13861 13150 1395
= 296 168
imp 13888 89
all 13889
imp 13890 89
spec 315 6 3420
mp 309 13892 1395
spec 300 5 1395
mp 13891 13893 13894
mp 13868 1395 13895
imp 2556 89
= 70 112
imp 13898 89
all 13899
imp 13900 89
= 70 148
imp 13902 89
all 13903
imp 13904 89
imp 13901 13905
spec 329 1 1395
spec 328 5 13907
spec 13906 168 13908
imp 428 476
imp 309 13910
spec 13911 1 1395
mp 309 13912 1395
spec 331 17 11193
spec 209 168 11191
mp 13781 13915 1395
mp 13897 13916 1395
mp 367 13914 13917
mp 344 13913 13918
mp 348 13909 13919
mp 13873 1395 13920
intro 13921
= 64 13864
spec 13871 5 1395
= 5657 13869
subst 1976 1 168 1395 2061
* 1 363
= 368 13927
spec 66 168 1395
spec 13928 5 13929
subst 13925 168 1 13926 13930
mp 13923 13924 13931
intro 13932
mp 13873 1395 13933
intro 13934
mp 13897 13922 13935
intro 13936
dne 13937
intro 13938
intro 13939
gen 13940
mp 13876 1395 13941
= 8 13864
imp 13943 89
all 13944
imp 13945 89
spec 5554 1 5555
spec 8856 13150 13947
mp 121 13948 1395
spec 339 1 1395
spec 338 6 13950
mp 13891 13951 13894
mp 13946 13949 13952
mp 13880 13942 13953
intro 13954
mp 13883 13896 13955
intro 13956
mp 13886 13887 13957
intro 13958
intro 13959
mp 121 1395 1395
intro 13961
intro 13962
mp 353 1395 13963
intro 13964
dne 13965
mp 121 13960 13966
intro 13967
mp 351 1395 1395
intro 13969
intro 13970
mp 353 1395 13971
intro 13972
dne 13973
mp 351 13968 13974
intro 13975
mp 354 1395 1395
intro 13977
intro 13978
mp 356 1395 13979
intro 13980
dne 13981
mp 354 13976 13982
intro 13983
mp 356 1395 7295
intro 13985
dne 13986
mp 309 13984 13987
intro 13988
mp 357 13989 1395
mp 13863 1395 13990
intro 13991
gen 13992
mp 359 1395 13993
intro 13994
dne 13995
intro 13996
gen 13997
mp 13794 13847 13998
gen 13999
mp 362 13777 14000
intro 14001
+ 9381 1
= 14003 69
imp 14004 89
all 14005
imp 14006 89
= 25 9381
imp 14008 89
all 14009
imp 14010 89
= 113 10202
imp 14012 89
all 14013
imp 14014 89
+ 10202 1
= 14016 5
imp 14017 89
all 14018
imp 14019 89
imp 14020 121
imp 14015 14021
spec 8857 9378 8858
spec 14022 59 14023
= 5 9378
imp 1396 121
spec 110 5 1395
spec 14026 9378 14027
= 1 9381
refl 9378
law 14030
subst 14029 9378 5 4014 14031
mp 14025 14028 14032
mp 14011 14024 14033
= 14016 148
imp 14035 89
all 14036
imp 14037 89
imp 309 14038
imp 1827 14039
= 147 3545
imp 14041 89
all 14042
imp 14043 89
imp 108 14044
imp 1938 14045
all 14046
* 259 17
+ 14048 1
= 14049 148
imp 14050 89
all 14051
imp 14052 89
imp 108 14053
imp 2858 14054
all 14055
all 14056
spec 157 5 1395
spec 14057 5 14058
spec 14047 51 14059
spec 14040 1 14060
mp 1786 14061 1878
mp 309 14062 1395
mp 14007 14034 14063
intro 14064
gen 14065
gen 14066
mp 340 14002 14067
intro 14068
+ 4308 1
= 14070 11920
imp 14071 89
all 14072
imp 14073 89
= 4363 18
imp 14075 89
all 14076
imp 14077 89
imp 14078 1852
all 14079
spec 166 5 1395
spec 14080 1 14081
spec 164 51 14082
= 169 11920
imp 14084 89
all 14085
imp 14086 89
= 14070 168
imp 14088 89
all 14089
imp 14090 89
+ 4313 1
= 14092 363
imp 14093 89
all 14094
imp 14095 89
= 14092 5
imp 14097 89
all 14098
imp 14099 89
imp 2752 14100
imp 14096 14101
+ 4350 1
= 14103 17
imp 14104 89
all 14105
imp 14106 89
= 14103 5
imp 14108 89
all 14109
imp 14110 89
imp 108 14111
imp 14107 14112
all 14113
spec 125 11920 1395
spec 14114 6 14115
spec 14102 11949 14116
= 11920 6
imp 11923 14100
spec 110 11920 1395
spec 14119 6 14120
subst 2556 6 9542 11938 2558
subst 11923 9542 6 14122 11921
mp 14118 14121 14123
mp 14091 14117 14124
= 7 11920
imp 14126 89
all 14127
imp 14128 89
= 722 168
imp 14130 89
all 14131
imp 14132 89
imp 186 2752
imp 14133 14134
spec 3046 193 3047
spec 14135 11949 14136
mp 173 14137 1395
= 193 11949
imp 11948 186
spec 110 193 1395
spec 14140 11949 14141
subst 11952 11949 296 11951 11966
subst 11948 296 11949 14143 11968
mp 14139 14142 14144
mp 14129 14138 14145
mp 14087 14125 14146
mp 14074 14083 14147
intro 14148
gen 14149
gen 14150
mp 333 14069 14151
intro 14152
= 3456 413
imp 14154 89
all 14155
imp 14156 89
* 112 64
= 14158 69
spec 14155 64 1395
* 127 10021
= 14161 1
* 318 5
* 3545 17
= 14164 5657
refl 14163
law 14166
subst 14165 318 17 1395 14167
= 1 14164
spec 4224 5 4231
subst 14169 14163 14158 14170 14167
subst 14162 14163 69 14168 14171
mp 14159 14160 14172
intro 14173
mp 14157 1395 14174
intro 14175
gen 14176
mp 321 1395 14177
intro 14178
dne 14179
intro 14180
gen 14181
gen 14182
gen 14183
mp 330 14153 14184
intro 14185
+ 11485 1
= 14187 69
imp 14188 89
all 14189
imp 14190 89
= 296 11485
imp 14192 89
all 14193
imp 14194 89
= 14187 5
imp 14196 89
all 14197
imp 14198 89
imp 14199 309
imp 14195 14200
spec 2544 11485 2545
spec 14201 59 14202
= 51 11485
= 51 1
imp 14205 309
spec 110 51 1395
spec 14206 11485 14207
= 1 11485
refl 11485
law 14210
subst 14209 11485 51 11500 14211
mp 14204 14208 14212
mp 14195 14203 14213
= 14187 148
imp 14215 89
all 14216
imp 14217 89
imp 309 14218
imp 553 14219
= 8914 3545
imp 14221 89
all 14222
imp 14223 89
imp 108 14224
imp 424 14225
all 14226
spec 8929 5 8930
spec 14227 51 14228
spec 14220 1 14229
mp 305 14230 1395
mp 309 14231 1395
mp 14191 14214 14232
intro 14233
intro 14234
gen 14235
gen 14236
mp 317 14186 14237
intro 14238
imp 97 300
spec 175 0 1395
spec 14240 1 14241
mp 97 14242 5569
gen 14243
mp 301 14239 14244
intro 14245
= 51 232
imp 14247 89
all 14248
imp 14249 89
imp 14250 89
imp 230 14251
imp 14252 89
= 51 251
imp 14254 89
all 14255
imp 14256 89
imp 14257 89
imp 249 14258
imp 14259 89
s 4207
+ 14261 1
= 14262 265
imp 14263 89
all 14264
imp 14265 89
+ 270 4207
= 51 14267
imp 14268 89
all 14269
imp 14270 89
imp 14271 89
imp 14266 14272
imp 14273 89
imp 14260 14274
imp 243 14275
all 14276
all 14277
imp 14253 89
imp 14278 14279
imp 14280 89
imp 14281 89
imp 14253 14282
imp 14283 89
imp 14284 89
all 14285
imp 14286 89
spec 292 51 1395
s 11485
= 224 14289
imp 14290 89
all 14291
imp 14292 89
* 1 14289
+ 14294 51
= 51 14295
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
imp 14293 14300
imp 14301 89
* 168 51
s 14303
= 7 14304
imp 14305 89
all 14306
imp 14307 89
* 1 14304
+ 14309 5
= 51 14310
imp 14311 89
all 14312
imp 14313 89
imp 14314 89
imp 14308 14315
imp 14316 89
s 9997
+ 14318 1
* 263 51
s 14320
= 14319 14321
imp 14322 89
all 14323
imp 14324 89
* 1 14321
+ 14326 9997
= 51 14327
imp 14328 89
all 14329
imp 14330 89
imp 14331 89
imp 14325 14332
imp 14333 89
imp 14317 14334
imp 243 14335
all 14336
all 14337
imp 14302 89
imp 14338 14339
imp 14340 89
imp 14341 89
imp 14302 14342
imp 14343 89
spec 14285 51 1395
+ 223 0
= 14346 14289
spec 14291 0 1395
= 14346 1
+ 51 51
= 1 14289
= 14289 1
= 1 14350
= 14350 1
+ 51 0
s 14355
= 14356 193
add0 51
law 14358
refl 14356
law 14360
subst 14357 14355 51 14359 14361
addS 51 0
law 14363
subst 14354 14356 223 14362 14364
refl 14350
law 14366
subst 14353 14350 223 14365 14367
= 14289 193
refl 14289
law 14370
subst 14369 11485 51 11500 14371
subst 14352 223 14350 14368 14372
subst 14351 14289 14350 14373 14371
+ 14350 0
add0 14350
law 14376
= 14346 11954
refl 14346
law 14379
subst 14378 223 14350 14368 14380
subst 14349 14375 14350 14377 14381
subst 14349 14350 14289 14374 14382
mp 14347 14348 14383
intro 14384
mp 14293 1395 14385
* 0 14289
+ 14387 51
= 51 14388
spec 14297 0 1395
= 1 14388
= 14388 1
+ 0 51
spec 3 51 1395
= 14388 11949
= 14387 1
* 0 14350
spec 49 14350 1395
= 14387 48
refl 14387
law 14400
subst 14399 14289 14350 14373 14401
subst 14396 14397 0 14398 14402
refl 14388
law 14404
subst 14395 14387 0 14403 14405
subst 14392 14393 51 14394 14406
subst 14391 14388 51 14407 14405
mp 14389 14390 14408
intro 14409
mp 14299 14386 14410
intro 14411
mp 14302 1395 14412
mp 14338 1395 7379
mp 14302 14414 14412
intro 14415
mp 14341 14413 14416
intro 14417
mp 14344 14345 14418
intro 14419
mp 14287 14288 14420
intro 14421
gen 14422
mp 295 14246 14423
intro 14424
imp 1976 89
spec 209 5 11191
imp 352 344
spec 206 5 1395
spec 14428 1 14429
mp 200 14430 1395
mp 204 14427 14431
spec 14026 1 14027
subst 1976 1 5 1395 2061
mp 104 14433 14434
mp 108 1395 14435
intro 14436
mp 14426 14432 14437
intro 14438
gen 14439
gen 14440
mp 222 14425 14441
intro 14442
spec 3046 1 3047
spec 2765 5 14444
spec 6304 1 6305
mp 108 14446 1395
mp 187 14447 1395
mp 186 14445 14448
mp 204 14449 1395
mp 3036 3037 14450
intro 14451
dne 14452
intro 14453
intro 14454
gen 14455
gen 14456
mp 215 14443 14457
intro 14458
mp 192 13465 1395
= 619 112
imp 14461 89
all 14462
imp 14463 89
spec 14462 1 1395
+ 618 5
= 14466 1
= 1 133
refl 135
law 14469
subst 14468 135 17 1395 14470
subst 3051 17 135 14471 3063
= 14466 128
+ 51 4309
+ 112 193
+ 127 6
= 1 14476
= 14476 1
+ 127 9542
= 14479 1
+ 51 4362
= 14481 296
spec 9772 1 9773
refl 4341
law 14484
subst 14482 113 4309 14483 14485
+ 127 296
+ 51 128
= 14487 14488
spec 9784 51 9785
spec 14489 1 14490
subst 14480 4341 14474 14486 14491
= 14476 128
refl 14475
law 14494
subst 14493 193 296 11968 14495
subst 14478 4340 14474 14492 14496
subst 14477 14475 14474 14497 14495
+ 4282 1
+ 4338 5
= 14500 1
+ 4338 1
= 14502 14488
spec 11360 112 11361
spec 14503 1 14504
subst 14501 4341 14474 14486 14505
= 14466 13
refl 722
law 14508
subst 14507 363 4282 10376 14509
subst 14467 14499 14474 14506 14510
subst 14467 14474 14475 14498 14511
subst 14473 193 5 12704 14512
subst 14467 135 17 14472 14513
mp 2760 14465 14514
intro 14515
mp 14464 1395 14516
intro 14517
gen 14518
mp 196 14460 14519
intro 14520
dne 14521
mp 2763 1395 14522
intro 14523
= 112 113
subst 14525 0 1 3289 4053
subst 5426 25 5 1395 14526
mp 37 1395 14527
intro 14528
dne 14529
mp 2763 1395 14530
intro 14531
mp 192 14524 14532
intro 14533
dne 14534
mp 2763 1395 14535
intro 14536
gen 14537
mp 107 1395 14538
intro 14539
dne 14540
intro 14541
intro 14542
gen 14543
gen 14544
mp 211 14459 14545
intro 14546
= 8 168
imp 14548 89
all 14549
imp 14550 89
imp 894 14551
all 14552
imp 206 14553
all 14554
imp 97 89
imp 14556 13798
all 14557
ind 206
mp 97 1395 5569
intro 14560
dne 14561
intro 14562
gen 14563
mp 14558 14559 14564
= 25 363
imp 14566 89
all 14567
imp 14568 89
spec 175 1 1395
spec 174 17 14570
imp 13855 428
spec 14572 1 1395
mp 121 2854 1395
subst 2831 193 5 12704 14574
mp 2763 1395 14575
intro 14576
mp 352 14573 14577
mp 344 14571 14578
subst 13851 193 5 12704 14579
mp 14569 1395 14580
intro 14581
gen 14582
mp 196 14460 14583
intro 14584
dne 14585
mp 14551 1395 14586
intro 14587
spec 97 6 1395
subst 13781 0 1 3289 14589
mp 14551 1395 14590
intro 14591
mp 192 14588 14592
intro 14593
dne 14594
intro 14595
gen 14596
intro 14597
gen 14598
mp 14555 14565 14599
mp 207 14547 14600
intro 14601
= 193 0
imp 14603 89
= 6 193
imp 14605 89
all 14606
imp 14607 89
imp 14604 14608
imp 198 14609
all 14610
= 0 0
imp 14612 89
= 0 193
imp 14614 89
all 14615
imp 14616 89
imp 14613 14617
ind 198
mp 14612 1395 5572
intro 14620
dne 14621
intro 14622
mp 14618 14619 14623
= 193 193
spec 14606 1 1395
refl 193
law 14627
mp 14625 14626 14628
intro 14629
intro 14630
intro 14631
gen 14632
mp 14611 14624 14633
mp 199 14602 14634
intro 14635
mp 186 14445 1395
spec 110 1 1395
spec 109 5 14638
subst 3410 5 1 1395 3418
mp 1976 14639 14640
mp 204 14637 14641
mp 3036 3037 14642
intro 14643
intro 14644
gen 14645
gen 14646
mp 190 14636 14647
intro 14648
nz 1
law 14650
+ 5 193
= 14652 11924
+ 1 6
= 14654 11954
= 6 0
imp 14655 14656
+ 1 168
= 14658 13
= 168 5
imp 14659 14660
all 14661
spec 46 193 1395
spec 14662 0 14663
spec 14657 5 14664
+ 17 6
= 14666 1
= 1 4046
refl 11924
law 14669
subst 14668 11924 5 11928 14670
subst 11904 5 11924 14671 1395
+ 17 9542
= 14673 1
+ 17 296
= 14675 11913
spec 9626 51 9627
spec 14676 1 14677
subst 14674 10832 11901 11911 14678
= 14666 25
refl 14652
law 14681
subst 14680 193 296 11968 14682
subst 14667 10831 11901 14679 14683
subst 14667 11901 7 11943 14684
subst 14667 7 11924 14672 14685
mp 14653 14665 14686
mp 14603 14651 14687
mp 89 1395 14688
intro 14689
gen 14690
mp 179 1395 14691
intro 14692
dne 14693
intro 14694
gen 14695
mp 182 14649 14696
intro 14697
spec 14131 1 1395
+ 363 5
= 14700 193
= 1 135
refl 25
law 14703
subst 14702 25 5 1395 14704
subst 3410 5 25 14705 3418
= 14700 1
+ 51 42
s 25
s 135
= 1 14710
= 14710 1
+ 42 51
+ 5 112
+ 14714 51
= 14715 1
+ 1 4280
spec 10833 17 10835
+ 1 4308
+ 5 4313
= 14720 8
refl 14719
law 14722
subst 14721 4308 4280 4312 14723
+ 14714 1
= 14725 9624
spec 22 17 9327
spec 14726 51 14727
subst 14716 14719 14717 14724 14728
subst 14716 14717 14708 14718 14729
s 42
= 1 14715
+ 42 0
s 14733
+ 14714 0
s 14735
= 14736 193
add0 42
law 14738
refl 14734
law 14740
subst 14737 14733 42 14739 14741
addS 42 0
law 14743
subst 14716 14734 14731 14742 14744
refl 14713
law 14746
subst 14732 14713 14731 14745 14747
= 14710 193
spec 4310 1 4311
refl 14709
law 14751
subst 14749 25 42 14750 14752
subst 14712 14731 14713 14748 14753
subst 14712 14713 14708 14730 14754
subst 14711 14709 14708 14755 14752
+ 4282 5
= 14757 1
+ 51 135
= 14759 296
refl 11913
law 14761
subst 14760 25 42 14750 14762
= 14499 4341
spec 11360 17 11361
spec 14764 1 14765
subst 14758 11913 14708 14763 14766
= 14700 13
refl 169
law 14769
subst 14768 168 4280 4328 14770
subst 14707 11912 14708 14767 14771
subst 14707 14708 14709 14756 14772
subst 14701 25 5 14706 14773
mp 170 14699 14774
intro 14775
mp 14133 1395 14776
intro 14777
gen 14778
mp 107 1395 14779
intro 14780
dne 14781
intro 14782
gen 14783
gen 14784
mp 176 14698 14785
intro 14786
spec 130 1 1395
+ 113 5
= 14789 18
= 4363 113
= 4362 112
imp 14791 14792
= 6854 8
= 6853 5
imp 14794 14795
all 14796
spec 40 113 1395
spec 14797 17 14798
spec 14793 5 14799
+ 4362 17
= 14801 1
+ 1 14714
+ 133 5
= 1 14804
= 14804 1
+ 4275 5
= 14807 1
+ 5 4309
spec 32 112 9642
+ 17 4362
= 14811 25
refl 9624
law 14813
subst 14812 113 4309 14483 14814
+ 4275 1
+ 17 128
= 14816 14817
spec 9284 112 9285
spec 14818 1 14819
subst 14808 9624 14809 14815 14820
subst 14808 14809 14803 14810 14821
= 14804 13
spec 9772 5 9773
refl 159
law 14825
subst 14823 135 14714 14824 14826
subst 14806 14725 14803 14822 14827
subst 14805 159 14803 14828 14826
+ 4309 5
+ 5 127
+ 14831 17
= 14832 1
+ 1 135
+ 5 133
= 14835 8
refl 14834
law 14837
subst 14836 135 14714 14824 14838
+ 14831 1
= 14840 4344
spec 22 112 9327
spec 14841 5 14842
subst 14833 14834 14803 14839 14843
= 14801 42
refl 14789
law 14846
subst 14845 113 4309 14483 14847
subst 14802 14830 14803 14844 14848
subst 14802 14803 159 14829 14849
subst 14802 159 18 1395 14850
mp 14790 14800 14851
mp 114 14788 14852
intro 14853
mp 132 1395 14854
intro 14855
gen 14856
mp 162 1395 14857
intro 14858
dne 14859
intro 14860
gen 14861
gen 14862
gen 14863
mp 167 14787 14864
intro 14865
+ 1163 1
= 14867 146
imp 14868 89
all 14869
imp 14870 89
+ 4125 1
= 14872 1163
imp 14873 89
all 14874
imp 14875 89
+ 9997 3456
+ 1163 14877
= 14878 146
spec 14874 14877 1395
+ 5826 64
+ 4125 14881
= 14882 1113
= 1 9171
refl 535
law 14885
subst 14884 535 127 1395 14886
subst 8159 127 535 14887 8161
* 9171 5
+ 5826 14889
+ 4125 14890
* 9171 1
= 14891 14892
= 1 4362
refl 113
law 14895
subst 14894 113 17 1395 14896
subst 3051 17 113 14897 3063
= 14891 1
+ 9997 854
+ 3396 14900
+ 64 14901
* 535 113
* 9171 4362
= 1 14904
= 14904 1
+ 5 259
* 14907 4309
+ 17 572
* 14909 14831
= 14910 1
+ 64 9997
+ 3396 854
+ 14912 14913
+ 10021 5826
+ 992 5734
+ 14915 14916
= 14917 1
+ 9997 14913
+ 64 14919
+ 5826 14916
+ 10021 14921
= 14922 10039
+ 5826 9254
+ 992 11345
= 14924 14925
spec 12375 3396 12376
spec 14926 854 14927
refl 14920
law 14929
subst 14923 14919 14901 14928 14930
+ 14915 1
+ 10021 11345
= 14932 14933
spec 10149 9997 10150
spec 14934 14913 14935
subst 14918 14920 14902 14931 14936
* 5 4309
* 259 4309
+ 14938 14939
* 17 14831
* 572 14831
+ 14941 14942
= 14943 1
+ 14912 14939
+ 14915 14942
= 14946 14932
= 14942 1
+ 3461 1163
+ 9849 4125
= 14950 1
+ 3396 1163
+ 992 4125
= 14953 9254
spec 9856 112 9857
refl 14952
law 14956
subst 14954 1163 854 14955 14957
+ 1 4125
= 14950 14959
refl 14949
law 14961
subst 14960 3461 3396 9858 14962
subst 14951 14952 14913 14958 14963
* 572 8
+ 9849 9855
= 14965 14966
* 579 8
* 579 5
+ 14969 12519
= 14968 14970
all 14971
spec 74 259 1395
spec 14972 1 14973
spec 14967 112 14974
subst 14948 14949 14913 14964 14975
refl 14945
law 14977
subst 14947 14939 14913 14976 14978
+ 1 14942
= 14943 14980
= 14941 1
+ 59 9997
+ 69 5826
= 14984 12212
refl 14983
law 14986
subst 14985 59 64 11405 14987
spec 9395 1 9396
spec 72 112 14989
subst 14982 14983 14912 14988 14990
refl 14940
law 14992
subst 14981 14938 14912 14991 14993
subst 14944 14945 14914 14979 14994
* 14909 1
+ 70 9855
= 14996 14997
* 135 1
+ 318 59
= 14999 15000
all 15001
spec 80 5 1395
spec 15002 259 15003
spec 14998 4309 15004
subst 14911 14940 14914 14995 15005
subst 14911 14914 14902 14937 15006
* 14907 113
* 14909 4362
= 15009 14996
refl 15008
law 15011
subst 15010 113 4309 14483 15012
* 1 4362
= 14904 15014
spec 9487 5 9488
refl 14903
law 15017
subst 15015 535 14907 15016 15018
subst 14906 15008 14908 15013 15019
subst 14906 14908 14902 15007 15020
subst 14905 14903 14902 15021 15018
+ 3396 9997
+ 64 15023
+ 854 15024
+ 992 5826
+ 10021 15026
+ 5734 15027
= 15028 1
+ 854 15023
+ 64 15030
+ 5734 15026
+ 10021 15032
= 15033 10039
= 15032 1
+ 854 9997
+ 3396 15036
+ 5734 5826
+ 992 15038
= 15039 9254
+ 5734 1
+ 1 5734
= 15041 15042
spec 15 854 1395
spec 15043 9997 15044
refl 15037
law 15046
subst 15040 15036 14900 15045 15047
+ 5734 9254
+ 992 15041
= 15049 15050
+ 5761 8
+ 5761 1
+ 5 15053
= 15052 15054
all 15055
spec 34 854 1395
spec 15056 3396 15057
spec 15051 9997 15058
subst 15035 15037 14901 15048 15059
refl 15031
law 15061
subst 15034 15030 14901 15060 15062
+ 5734 10039
+ 10021 15041
= 15064 15065
spec 15056 64 15057
spec 15066 15023 15067
subst 15029 15031 14902 15063 15068
* 535 1
+ 9997 15070
+ 854 15071
+ 5734 14890
= 15073 15041
= 14890 1
+ 64 3396
+ 9997 15076
+ 10021 992
+ 5826 15078
= 15079 1
+ 9997 3396
+ 64 15081
+ 5826 992
+ 10021 15083
= 15084 10039
spec 12213 3396 12214
refl 15082
law 15087
subst 15085 15081 15023 15086 15088
+ 5826 10039
= 15090 14933
spec 12375 64 12376
spec 15091 3396 15092
subst 15080 15082 15024 15089 15093
= 14890 11345
= 14889 1
* 14907 1
* 14909 5
= 15098 1
+ 59 3461
+ 69 9849
= 15101 1
+ 64 3461
+ 10021 9849
= 15104 10039
refl 15103
law 15106
subst 15105 3461 3396 9858 15107
= 15101 9862
refl 15100
law 15110
subst 15109 59 64 11405 15111
subst 15102 15103 15076 15108 15112
spec 14998 1 15004
subst 15099 15100 15076 15113 15114
= 14889 64
refl 15070
law 15117
subst 15116 535 14907 15016 15118
subst 15096 15097 15076 15115 15119
refl 15071
law 15121
subst 15095 15070 15076 15120 15122
subst 15075 15077 15024 15094 15123
refl 15072
law 15125
subst 15074 15071 15024 15124 15126
+ 1 14890
= 14891 15128
+ 1163 15071
refl 15130
law 15131
subst 15129 1163 854 14955 15132
subst 14899 15072 15025 15127 15133
subst 14899 15025 14902 15069 15134
subst 14899 14902 14903 15022 15135
subst 14893 113 17 14898 15136
subst 14883 535 127 14888 15137
mp 14879 14880 15138
intro 15139
mp 14876 1395 15140
intro 15141
gen 15142
mp 116 1395 15143
intro 15144
dne 15145
mp 14871 1395 15146
intro 15147
gen 15148
mp 131 1395 15149
intro 15150
dne 15151
intro 15152
intro 15153
gen 15154
gen 15155
gen 15156
gen 15157
mp 158 14866 15158
intro 15159
+ 4272 1
= 15161 133
imp 15162 89
all 15163
imp 15164 89
+ 1166 1
= 15166 4272
imp 15167 89
all 15168
imp 15169 89
+ 4272 8
= 15171 133
spec 15168 8 1395
+ 1166 18
= 15174 4309
+ 9171 1
= 15174 15176
= 15174 1
+ 5 4335
+ 1 15179
+ 535 113
+ 9171 4362
= 1 15182
= 15182 1
+ 14907 4309
+ 14909 14831
= 15186 1
+ 1 4335
+ 5 15188
spec 32 4335 9642
+ 259 4309
+ 5 15191
+ 572 14831
+ 17 15193
= 15194 25
= 15193 1
+ 1 4272
+ 5 1166
= 15198 8
spec 9487 112 9488
refl 15197
law 15201
subst 15199 4272 4335 15200 15202
+ 579 8
+ 5 1486
= 15204 15205
all 15206
spec 34 259 1395
spec 15207 1 15208
spec 4300 112 15209
subst 15196 15197 15188 15203 15210
refl 15192
law 15212
subst 15195 15191 15188 15211 15213
+ 14909 1
+ 17 1341
= 15215 15216
spec 9284 259 9285
spec 15217 4309 15218
subst 15187 15192 15189 15214 15219
subst 15187 15189 15180 15190 15220
+ 14907 113
+ 14909 4362
= 15223 15215
refl 15222
law 15225
subst 15224 113 4309 14483 15226
+ 1 4362
= 15182 15228
refl 15181
law 15230
subst 15229 535 14907 15016 15231
subst 15184 15222 15185 15227 15232
subst 15184 15185 15180 15221 15233
subst 15183 15181 15180 15234 15231
+ 4335 13
+ 127 572
+ 15237 9336
= 15238 1
+ 1 14907
+ 112 15240
+ 5 14909
+ 127 15242
= 15243 1
+ 112 14907
+ 1 15245
+ 127 14909
+ 5 15247
= 15248 8
+ 127 25
= 15250 14817
spec 9784 5 9785
spec 15251 259 15252
refl 15246
law 15254
subst 15249 15245 15179 15253 15255
spec 4345 14907 9792
subst 15244 15246 15180 15256 15257
+ 259 13
+ 112 15259
+ 572 9336
+ 127 15261
= 15262 128
= 15261 1
+ 1 535
+ 5 9171
= 15266 8
refl 15265
law 15268
subst 15267 535 14907 15016 15269
spec 4300 5 15209
subst 15264 15265 15240 15270 15271
refl 15260
law 15273
subst 15263 15259 15240 15272 15274
+ 15237 1
+ 127 1341
= 15276 15277
+ 535 1
= 15279 9781
all 15280
spec 23 112 1395
spec 15281 259 15282
spec 15278 13 15283
subst 15239 15260 15241 15275 15284
subst 15239 15241 15180 15258 15285
+ 4335 8
+ 15237 18
= 15288 15276
refl 15287
law 15290
subst 15289 8 13 9584 15291
+ 1 18
= 15174 15293
refl 15171
law 15295
subst 15294 4272 4335 15200 15296
subst 15178 15287 15236 15292 15297
subst 15178 15236 15180 15286 15298
subst 15178 15180 15181 15235 15299
subst 15177 113 17 14898 15300
subst 15175 535 127 14888 15301
mp 15172 15173 15302
intro 15303
mp 15170 1395 15304
intro 15305
gen 15306
mp 116 1395 15307
intro 15308
dne 15309
mp 15165 1395 15310
intro 15311
gen 15312
mp 131 1395 15313
intro 15314
dne 15315
intro 15316
intro 15317
gen 15318
gen 15319
gen 15320
gen 15321
mp 145 15160 15322
intro 15323
= 4343 17
spec 2856 8 1395
+ 259 18
= 15327 1
= 15327 13
= 1 6853
subst 15330 4362 112 1395 6975
refl 112
law 15332
subst 11151 112 4362 15331 15333
+ 1 14831
+ 6853 5
= 1 15336
= 15336 1
+ 7143 5
= 15339 1
+ 5 8192
spec 32 127 9642
+ 17 535
= 15343 25
spec 4289 1 4290
refl 4344
law 15346
subst 15344 128 8192 15345 15347
+ 7143 1
+ 17 1285
= 15349 15350
spec 9284 127 9285
spec 15351 1 15352
subst 15340 4344 15341 15348 15353
subst 15340 15341 15335 15342 15354
= 15336 13
spec 4289 5 4290
refl 4363
law 15358
subst 15356 4362 14831 15357 15359
subst 15338 14840 15335 15355 15360
subst 15337 4363 15335 15361 15359
+ 127 13
+ 259 9336
= 15364 1
+ 5 6853
= 15366 8
refl 15228
law 15368
subst 15367 4362 14831 15357 15369
spec 4301 1 4302
spec 9783 5 15371
subst 15365 15228 15335 15370 15372
= 15327 1285
refl 4343
law 15375
subst 15374 8 13 9584 15376
subst 15328 15363 15335 15373 15377
subst 15328 15335 4363 15362 15378
subst 15329 4362 112 15334 15379
subst 15328 113 17 14898 15380
mp 15325 15326 15381
intro 15382
mp 2858 1395 15383
intro 15384
gen 15385
mp 116 1395 15386
intro 15387
dne 15388
mp 1852 1395 15389
intro 15390
gen 15391
mp 116 1395 15392
intro 15393
dne 15394
intro 15395
intro 15396
gen 15397
gen 15398
gen 15399
mp 126 15324 15400
intro 15401
= 11924 1
spec 106 0 1395
= 4046 1
subst 15405 5 1 1395 11928
mp 15403 15404 15406
intro 15407
intro 15408
gen 15409
gen 15410
mp 111 15402 15411
intro 15412
= 11949 193
spec 100 51 1395
= 1 6
subst 15416 193 296 11968 14628
subst 11953 296 193 15417 11951
mp 15414 15415 15418
intro 15419
gen 15420
mp 103 15413 15421
intro 15422
spec 95 1 1395
spec 3 1 1395
mp 3 15424 15425
intro 15426
gen 15427
mp 98 15423 15428
intro 15429
= 11954 1
spec 90 0 1395
mp 15431 15432 11958
intro 15433
gen 15434
mp 93 15430 15435
intro 15436
* 69 193
* 5 193
* 17 15439
= 15438 15440
imp 84 15441
all 15442
* 59 0
* 1 0
* 5 15445
= 15444 15446
ind 84
* 69 0
= 15449 1
* 5 0
= 5586 70
= 1 15451
mul0 1
law 15454
refl 15445
law 15456
subst 15453 15445 0 15455 15457
refl 15451
law 15459
subst 15452 0 15445 15458 15460
= 1 5586
mul0 5
law 15463
subst 15462 15451 0 15464 15460
subst 3278 15451 15446 15461 15465
mul0 59
law 15467
subst 15450 0 15446 15466 15468
mp 15447 15448 15469
* 413 6
= 15471 1
+ 82 69
* 413 5
+ 15474 413
= 15475 1
+ 83 69
+ 12626 413
= 15478 1
+ 59 5
* 17 15480
+ 69 17
* 112 15482
= 15483 318
* 17 6
= 1 15485
mulS 5 1
law 15487
refl 15439
law 15489
subst 15486 15439 15480 15488 15490
refl 15481
law 15492
subst 15484 15480 15439 15491 15493
= 1 15483
+ 69 1
* 112 15496
+ 12626 318
= 15497 15498
spec 10215 59 10216
spec 15499 5 15500
subst 15495 15481 15477 15501 15493
subst 15479 15481 15440 15494 15502
= 15475 11710
refl 15473
law 15505
subst 15504 82 83 1395 15506
subst 15476 15477 15440 15503 15507
mulS 69 1
law 15509
subst 15472 15473 15440 15508 15510
intro 15511
gen 15512
mp 15443 15470 15513
gen 15514
gen 15515
mp 87 15437 15516
intro 15517
+ 112 17
* 15519 5
= 15520 1
* 1 18
* 5 15519
= 15523 1
+ 5657 64
+ 9997 10021
= 15526 1
+ 70 64
+ 148 10021
= 15529 5533
spec 66 1 1395
spec 65 5 15531
refl 15528
law 15533
subst 15530 64 59 15532 15534
+ 1 10021
= 15526 15536
spec 65 17 15531
refl 15525
law 15539
subst 15537 5657 70 15538 15540
subst 15527 15528 77 15535 15541
* 5 113
+ 9997 59
= 15543 15544
spec 73 17 9431
spec 15545 5 15546
subst 15524 15525 77 15542 15547
* 15519 1
* 1 15519
= 15549 15550
spec 66 18 1395
spec 15551 1 15552
subst 15521 15522 77 15548 15553
gen 15554
gen 15555
gen 15556
mp 81 15518 15557
intro 15558
* 17 14652
* 17 193
+ 69 15561
= 15560 15562
imp 72 15563
all 15564
* 5 11954
+ 59 15451
= 15566 15567
ind 72
* 17 11924
= 15570 1
= 69 1
+ 59 0
+ 69 0
= 15574 15496
refl 15573
law 15576
subst 15575 0 15451 15465 15577
= 1 15574
add0 59
law 15580
subst 15579 15573 59 15581 15577
subst 15572 15573 15567 15578 15582
= 15570 70
refl 15566
law 15585
subst 15584 11954 1 11958 15586
subst 15571 59 15567 15583 15587
mp 15568 15569 15588
* 112 14666
= 15590 1
* 17 9
s 18
* 112 15593
= 15594 1
+ 68 17
* 112 18
+ 15597 112
= 15598 1
+ 71 17
+ 413 148
+ 15601 112
= 15602 1
+ 70 17
+ 69 15604
+ 148 112
+ 413 15606
+ 413 1
= 15607 15608
* 112 6
= 1 15610
mulS 17 1
law 15612
refl 15561
law 15614
subst 15611 15561 15604 15613 15615
refl 15605
law 15617
subst 15609 15604 15561 15616 15618
+ 15601 1
+ 413 5533
= 15620 15621
+ 3921 5
+ 15623 1
+ 3921 8
= 15624 15625
all 15626
spec 23 69 1395
spec 15627 70 15628
spec 15622 17 15629
subst 15603 15605 15562 15619 15630
= 15598 4309
refl 15596
law 15633
subst 15632 68 71 1395 15634
subst 15599 15600 15562 15631 15635
mulS 17 8
law 15637
subst 15595 15596 15562 15636 15638
= 15590 318
addS 5 1
law 15641
refl 15560
law 15643
subst 15640 14652 9 15642 15644
subst 15591 15592 15562 15639 15645
intro 15646
gen 15647
mp 15565 15589 15648
gen 15649
gen 15650
mp 75 15559 15651
intro 15652
= 15439 13486
imp 65 15654
all 15655
= 15445 48
ind 65
= 15451 1
* 0 5
= 1 15660
spec 49 1 1395
refl 48
law 15663
subst 15661 48 0 15662 15664
subst 15659 0 48 15665 15455
mp 15657 15658 15666
= 15485 1
= 15482 1
+ 64 5
* 6 17
= 1 15671
spec 62 1 1395
spec 61 5 15673
refl 13486
law 15675
subst 15672 13486 15670 15674 15676
= 15482 42
refl 15480
law 15679
subst 15678 59 64 1395 15680
subst 15669 15670 13486 15677 15681
subst 15668 15480 13486 15682 15488
intro 15683
gen 15684
mp 15656 15667 15685
gen 15686
mp 67 15653 15687
intro 15688
* 6 193
+ 15439 193
= 15690 15691
imp 61 15692
all 15693
+ 15445 0
= 13610 15695
ind 61
= 13614 1
+ 15451 0
= 1 15699
add0 15445
law 15701
refl 15695
law 15703
subst 15700 15695 15445 15702 15704
subst 3278 15445 15695 15705 15458
subst 15698 0 15695 15706 13618
mp 15696 15697 15707
* 168 6
= 15709 1
+ 12177 168
= 15711 1
+ 60 6
+ 69 5
+ 15714 168
= 15715 1
+ 60 5
s 15717
+ 15714 17
s 15719
= 15720 1
+ 15480 1
s 15722
+ 15482 5
s 15724
= 15725 1
+ 15480 193
+ 15482 6
= 15728 14654
refl 15727
law 15730
subst 15729 15480 15439 15491 15731
= 1 15728
addS 15480 1
law 15734
subst 15733 15727 15723 15735 15731
subst 15726 15727 15691 15732 15736
= 15720 193
+ 15714 1
+ 15496 5
= 15739 15740
+ 505 1
+ 15608 5
= 15742 15743
all 15744
spec 29 59 1395
spec 15745 1 15746
spec 15741 5 15747
refl 15718
law 15749
subst 15738 15717 15722 15748 15750
subst 15721 15723 15691 15737 15751
addS 60 5
law 15753
subst 15716 15718 15691 15752 15754
= 15711 14658
subst 15756 58 60 1395 13735
subst 15712 15713 15691 15755 15757
mulS 6 1
law 15759
subst 15710 13733 15691 15758 15760
intro 15761
gen 15762
mp 15694 15708 15763
gen 15764
mp 63 15689 15765
intro 15766
* 51 193
= 15768 193
imp 56 15769
all 15770
* 51 0
= 15772 0
ind 56
mul0 51
law 15775
mp 15773 15774 15776
* 51 6
= 15778 1
+ 55 51
+ 225 51
= 15781 1
+ 55 0
s 15783
+ 225 0
s 15785
= 15786 1
s 55
= 226 193
refl 15788
law 15790
subst 15789 55 1 1395 15791
= 15786 193
add0 55
law 15794
refl 15784
law 15796
subst 15793 15783 55 15795 15797
subst 15787 15788 193 15792 15798
addS 55 0
law 15800
subst 15782 15784 193 15799 15801
mulS 51 1
law 15803
subst 15779 15780 193 15802 15804
intro 15805
gen 15806
mp 15771 15777 15807
mp 57 15767 15808
intro 15809
= 9378 1
+ 15445 1
+ 15451 5
= 15813 1
= 15813 13
refl 15812
law 15816
subst 15815 15445 0 15455 15817
subst 15814 2 1 15425 15818
mulS 1 0
law 15820
subst 15811 15812 1 15819 15821
gen 15822
mp 54 15810 15823
intro 15824
* 0 193
= 15826 0
imp 49 15827
all 15828
* 0 0
= 15830 0
ind 49
mul0 0
law 15833
mp 15831 15832 15834
* 0 6
= 15836 1
+ 48 0
+ 15660 0
= 15839 1
add0 48
law 15841
subst 15840 48 0 1395 15842
mulS 0 1
law 15844
subst 15837 15838 0 15843 15845
intro 15846
gen 15847
mp 15829 15835 15848
mp 50 15825 15849
intro 15850
= 113 25
imp 15852 4828
= 128 8
= 127 5
imp 15854 15855
all 15856
spec 40 17 1395
spec 15857 5 15858
spec 15853 1 15859
= 135 1
= 14714 1
spec 14 5 11950
subst 15862 13 8 15863 1395
subst 15861 42 8 15864 14750
mp 36 15860 15865
intro 15866
gen 15867
gen 15868
gen 15869
mp 47 15851 15870
intro 15871
+ 17 193
= 15873 14652
imp 15874 37
imp 38 15875
all 15876
= 11924 11954
imp 15878 104
ind 38
subst 15405 11954 1 11958 1395
subst 1396 11924 1 15881 14671
intro 15882
mp 15879 15880 15883
= 14709 9
inj 25 8
law 15886
+ 112 6
= 15888 1
subst 15889 14652 9 15642 1395
= 1 15888
addS 17 1
law 15892
refl 15873
law 15894
subst 15891 15873 14709 15893 15895
subst 14712 15873 9 15890 15896
mp 15885 15887 15897
mp 36 1395 15898
intro 15899
intro 15900
gen 15901
mp 15877 15884 15902
gen 15903
gen 15904
mp 41 15872 15905
intro 15906
+ 112 18
= 15908 1
+ 15519 5
= 15910 1
+ 9336 1
+ 17 112
+ 15913 1
= 15914 10066
spec 9284 17 9285
spec 15915 1 15916
= 15910 13
spec 4310 5 4311
refl 19
law 15920
subst 15918 18 9336 15919 15921
subst 15911 15912 31 15917 15922
= 1 15910
+ 15519 1
= 15925 10065
spec 4365 5 4366
spec 15926 1 15927
subst 15924 19 20 15928 15921
subst 15909 19 31 15923 15929
gen 15930
gen 15931
gen 15932
mp 35 15907 15933
intro 15934
+ 17 13
+ 135 17
= 1 15937
spec 4365 1 4366
spec 9283 5 15939
refl 26
law 15941
subst 15938 26 15936 15940 15942
= 15908 113
refl 20
law 15945
subst 15944 8 13 9584 15946
subst 15909 15936 26 15943 15947
subst 15911 20 26 15948 15928
gen 15949
gen 15950
gen 15951
mp 30 15935 15952
intro 15953
+ 18 193
+ 17 14652
= 15955 15956
imp 21 15957
all 15958
+ 8 0
+ 5 11954
= 15960 15961
ind 21
+ 18 0
= 15964 1
= 18 25
= 1 11924
refl 11954
law 15968
subst 15967 11954 1 11958 15969
refl 8
law 15971
subst 15966 1 11954 15970 15972
add0 8
law 15974
subst 15965 8 15961 15973 15975
mp 15962 15963 15976
+ 15519 6
= 15978 1
s 19
s 15910
= 15981 1
s 20
s 15908
= 15984 1
+ 17 9
+ 112 15593
= 15987 113
= 1 14666
subst 15989 14652 9 15642 14682
refl 15986
law 15991
subst 15988 9 14652 15990 15992
= 1 15987
addS 17 8
law 15995
subst 15994 15986 15983 15996 15992
subst 15985 15986 15956 15993 15997
= 15981 193
refl 15980
law 16000
subst 15999 19 20 1395 16001
subst 15982 15983 15956 15998 16002
addS 18 1
law 16004
subst 15979 15980 15956 16003 16005
intro 16006
gen 16007
mp 15959 15977 16008
gen 16009
gen 16010
mp 24 15954 16011
intro 16012
= 14652 11896
imp 14 16014
all 16015
= 11954 2
ind 14
+ 0 5
= 1 16019
refl 2
law 16021
subst 16020 2 1 15425 16022
subst 15403 1 2 16023 11958
mp 16017 16018 16024
= 15593 1
s 13
= 1 11899
spec 11 1 1395
spec 10 5 16029
subst 16028 11896 16027 16030 11970
= 15593 193
refl 9
law 16033
subst 16032 8 13 1395 16034
subst 16026 16027 11896 16031 16035
subst 14667 9 11896 16036 15642
intro 16037
gen 16038
mp 16016 16025 16039
gen 16040
mp 16 16013 16041
intro 16042
+ 6 193
s 14652
= 16044 16045
imp 10 16046
all 16047
+ 193 0
= 16049 11955
ind 10
+ 6 0
= 16052 1
subst 14605 1 11954 15970 14628
add0 193
law 16055
subst 16053 193 11955 16054 16056
mp 16050 16051 16057
+ 168 6
= 16059 1
s 7
s 11902
= 16062 1
s 9
s 15593
= 16065 193
refl 16064
law 16067
subst 16066 9 14652 15990 16068
= 16062 193
refl 16061
law 16071
subst 16070 7 9 1395 16072
subst 16063 16064 16045 16069 16073
addS 6 1
law 16075
subst 16060 16061 16045 16074 16076
intro 16077
gen 16078
mp 16048 16058 16079
gen 16080
mp 12 16043 16081
intro 16082
+ 0 193
= 16084 193
imp 3 16085
all 16086
+ 0 0
= 16088 0
ind 3
add0 0
law 16091
mp 16089 16090 16092
+ 0 6
= 16094 1
s 2
s 16019
= 16097 193
refl 16096
law 16099
subst 16098 2 1 1395 16100
addS 0 1
law 16102
subst 16095 16096 193 16101 16103
intro 16104
gen 16105
mp 16087 16093 16106
mp 4 16083 16107"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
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
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 1 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((Nat.succ n4) = n2) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n1 + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((Nat.succ n4) = n3) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n1 + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ n4) = n2) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (∃ n6 : Nat, ((n1 + n6) = (n5 * n0)))))))))))) → ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ n4) = n3) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (∃ n6 : Nat, ((n1 + n6) = (n5 * n0)))))))))))) → (n2 = n3))))))) :=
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
