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
z
s 1
s 2
v n1
* 3 4
+ 0 5
v n2
v n0
* 3 8
+ 7 9
= 6 10
bot
imp 11 12
all 13
imp 14 12
imp 15 12
all 16
imp 17 12
+ 8 8
= 7 19
imp 20 12
all 21
imp 22 12
= 4 19
imp 24 12
all 25
imp 26 12
imp 23 27
imp 27 23
imp 29 12
imp 28 30
imp 31 12
imp 18 32
imp 32 18
imp 34 12
imp 33 35
imp 36 12
all 37
all 38"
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
+ 1 1
= 5 215
imp 216 83
all 217
imp 218 83
s 51
* 220 1
= 221 5
imp 222 83
all 223
imp 224 83
imp 219 225
imp 225 219
imp 227 83
imp 226 228
imp 229 83
all 230
= 8 0
imp 232 83
all 233
imp 234 83
imp 235 190
all 236
* 111 1
= 238 17
imp 239 83
all 240
imp 241 83
= 238 18
imp 243 83
all 244
imp 245 83
= 238 5
imp 247 83
all 248
imp 249 83
imp 246 250
imp 242 251
all 252
all 253
all 254
imp 246 242
imp 250 256
all 257
all 258
all 259
+ 17 147
+ 0 238
= 261 262
imp 263 83
all 264
imp 265 83
imp 266 83
all 267
imp 268 83
= 70 5
imp 270 83
all 271
imp 272 83
imp 269 273
all 274
all 275
v n5
* 277 5
+ 126 278
* 277 1
+ 111 280
= 279 281
imp 282 83
all 283
imp 284 83
imp 285 83
all 286
imp 287 83
+ 111 278
+ 17 280
= 289 290
imp 291 83
all 292
imp 293 83
imp 294 83
all 295
imp 296 83
= 279 290
imp 298 83
all 299
imp 300 83
imp 301 83
all 302
imp 303 83
imp 297 304
imp 288 305
all 306
all 307
all 308
all 309
* 126 5
+ 111 311
* 126 1
+ 17 313
= 312 314
imp 315 83
all 316
imp 317 83
imp 318 83
all 319
imp 320 83
+ 17 311
+ 111 313
= 322 323
imp 324 83
all 325
imp 326 83
imp 327 83
all 328
imp 329 83
imp 321 330
all 331
all 332
all 333
imp 273 269
all 335
all 336
+ 51 1
= 338 5
imp 339 83
all 340
imp 341 83
imp 342 196
all 343
= 338 6
imp 345 83
all 346
imp 347 83
all 348
s 111
= 7 350
imp 351 83
all 352
imp 353 83
* 350 1
+ 355 5
= 356 17
imp 357 83
all 358
imp 359 83
imp 360 83
imp 354 361
imp 362 83
imp 363 83
all 364
imp 365 83
all 366
all 367
= 7 111
imp 369 83
all 370
imp 371 83
+ 69 1
= 373 111
imp 374 83
imp 372 375
imp 376 83
imp 377 83
all 378
imp 379 83
imp 380 83
all 381
imp 382 83
imp 342 383
all 384
all 385
= 17 0
= 1 111
imp 387 388
= 338 111
imp 390 83
all 391
imp 392 83
+ 238 5
= 394 126
imp 395 83
all 396
imp 397 83
imp 398 83
imp 372 399
imp 400 83
imp 393 401
imp 402 83
imp 389 403
imp 404 83
imp 377 405
all 406
all 407
all 408
all 409
= 5 0
= 1 17
imp 411 412
= 338 17
imp 414 83
all 415
imp 416 83
= 7 17
imp 418 83
all 419
imp 420 83
+ 70 5
= 422 111
imp 423 83
all 424
imp 425 83
imp 426 83
imp 421 427
imp 428 83
imp 417 429
imp 430 83
imp 413 431
imp 432 83
imp 433 83
all 434
imp 435 83
all 436
all 437
imp 172 107
all 439
all 440
= 220 0
= 1 5
imp 442 443
= 338 220
imp 445 83
all 446
imp 447 83
= 7 220
imp 449 83
all 450
imp 451 83
+ 221 5
= 453 17
imp 454 83
all 455
imp 456 83
imp 457 83
imp 452 458
imp 459 83
imp 448 460
imp 461 83
imp 444 462
imp 463 83
= 1 51
imp 191 465
imp 464 466
all 467
all 468
imp 387 411
= 7 126
imp 471 83
all 472
imp 473 83
* 111 17
+ 475 1
= 476 126
imp 477 83
imp 474 478
imp 479 83
imp 480 83
all 481
imp 482 83
imp 393 483
imp 484 83
imp 470 485
imp 486 83
imp 377 487
all 488
all 489
all 490
all 491
imp 411 190
imp 417 380
imp 494 83
imp 493 495
imp 496 83
imp 497 83
all 498
imp 499 83
all 500
all 501
imp 199 421
all 503
all 504
s 126
+ 506 1
s 277
= 507 508
imp 509 83
all 510
imp 511 83
* 506 5
+ 513 111
= 514 277
* 506 1
+ 516 17
= 517 277
imp 518 203
imp 515 519
imp 512 520
all 521
all 522
all 523
all 524
all 525
all 526
+ 350 1
= 528 277
imp 529 83
all 530
imp 531 83
* 126 111
+ 533 17
= 534 277
imp 535 83
imp 532 536
imp 537 83
= 7 277
imp 539 83
all 540
imp 541 83
+ 311 1
= 543 277
imp 544 83
imp 542 545
imp 546 83
= 111 5
= 17 1
imp 549 83
imp 548 550
imp 551 83
imp 547 552
imp 538 553
all 554
all 555
all 556
all 557
all 558
all 559
imp 405 377
imp 487 561
imp 393 562
all 563
all 564
all 565
all 566
imp 405 374
imp 487 568
all 569
all 570
all 571
all 572
+ 126 238
= 261 574
imp 575 83
all 576
imp 577 83
imp 578 83
all 579
imp 580 83
imp 433 581
all 582
all 583
all 584
= 25 69
imp 586 83
all 587
imp 588 83
imp 342 589
all 590
all 591
imp 191 107
imp 273 593
all 594
all 595
+ 17 126
+ 597 278
+ 17 111
+ 599 280
= 598 600
imp 601 83
all 602
imp 603 83
imp 604 83
all 605
imp 606 83
imp 607 288
all 608
all 609
all 610
all 611
imp 288 607
all 613
all 614
all 615
all 616
+ 111 17
+ 618 313
= 312 619
imp 620 83
all 621
imp 622 83
imp 623 83
all 624
imp 625 83
imp 626 250
imp 250 626
imp 628 83
imp 627 629
imp 630 83
all 631
all 632
all 633
+ 599 1
= 635 5
imp 636 83
all 637
imp 638 83
imp 185 639
imp 321 640
all 641
all 642
all 643
+ 5 111
= 168 645
imp 646 83
all 647
imp 648 83
imp 649 107
imp 321 650
all 651
all 652
all 653
= 168 111
imp 655 83
all 656
imp 657 83
imp 372 103
imp 658 659
imp 321 660
all 661
all 662
all 663
+ 17 238
= 261 665
imp 666 83
all 667
imp 668 83
imp 669 83
all 670
imp 671 83
all 672
all 673
* 0 5
+ 111 675
+ 17 48
= 676 677
imp 678 83
all 679
imp 680 83
imp 681 83
all 682
imp 683 83
imp 684 103
imp 103 684
imp 686 83
imp 685 687
imp 688 83
all 689
all 690
= 126 0
= 5 111
imp 692 693
= 338 277
imp 695 83
all 696
imp 697 83
= 168 277
imp 699 83
all 700
imp 701 83
+ 280 17
= 703 126
imp 704 83
all 705
imp 706 83
imp 707 83
imp 702 708
imp 709 83
imp 698 710
imp 711 83
imp 694 712
imp 713 83
imp 692 412
+ 280 5
= 716 111
imp 717 83
all 718
imp 719 83
imp 720 83
imp 542 721
imp 722 83
imp 698 723
imp 724 83
imp 715 725
imp 726 83
v n6
* 728 5
+ 277 729
* 728 1
+ 126 731
= 730 732
imp 733 83
all 734
imp 735 83
imp 736 83
all 737
imp 738 83
imp 739 103
imp 103 739
imp 741 83
imp 740 742
imp 743 83
imp 727 744
imp 714 745
all 746
all 747
all 748
all 749
all 750
imp 387 693
+ 238 17
= 753 126
imp 754 83
all 755
imp 756 83
imp 757 83
imp 658 758
imp 759 83
imp 393 760
imp 761 83
imp 752 762
imp 763 83
imp 405 103
imp 764 765
all 766
all 767
all 768
all 769
= 422 0
imp 771 83
all 772
imp 773 83
imp 774 83
imp 421 775
imp 776 83
imp 417 777
imp 778 83
imp 493 779
imp 780 83
imp 781 190
all 782
all 783
= 70 111
imp 785 83
all 786
imp 787 83
imp 190 788
imp 788 190
imp 790 83
imp 789 791
imp 792 83
imp 433 793
all 794
all 795
all 796
+ 126 69
+ 111 70
= 798 799
imp 800 83
all 801
imp 802 83
imp 803 83
all 804
imp 805 83
imp 411 388
= 422 126
imp 808 83
all 809
imp 810 83
imp 811 83
imp 421 812
imp 813 83
imp 417 814
imp 815 83
imp 807 816
imp 817 83
imp 818 412
all 819
imp 185 820
imp 806 821
all 822
all 823
all 824
imp 464 190
all 826
imp 219 827
imp 827 219
imp 829 83
imp 828 830
imp 831 83
all 832
imp 219 83
imp 464 465
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
= 17 215
imp 843 83
all 844
imp 845 83
imp 846 219
imp 219 846
imp 848 83
imp 847 849
imp 850 83
* 220 5
+ 111 852
+ 17 221
= 853 854
imp 855 83
all 856
imp 857 83
imp 858 83
all 859
imp 860 83
imp 851 861
imp 861 851
hyp
spec 230 1 864
mp 227 864 864
intro 866
intro 867
mp 229 865 868
intro 869
dne 870
+ 17 852
+ 0 221
= 872 873
imp 874 83
all 875
imp 876 83
imp 877 83
all 878
imp 879 83
imp 880 225
spec 275 220 864
spec 881 1 882
= 853 873
imp 884 83
all 885
imp 886 83
imp 887 83
all 888
imp 889 83
+ 111 221
= 872 891
imp 892 83
all 893
imp 894 83
imp 895 83
all 896
imp 897 83
+ 126 221
= 853 899
imp 900 83
all 901
imp 902 83
imp 903 83
all 904
imp 905 83
+ 126 852
= 907 854
imp 908 83
all 909
imp 910 83
imp 911 83
all 912
imp 913 83
imp 914 861
imp 906 915
= 907 891
imp 917 83
all 918
imp 919 83
imp 920 83
all 921
imp 922 83
imp 861 914
imp 923 924
all 925
all 926
spec 309 220 864
spec 927 1 928
spec 926 5 929
spec 916 0 930
= 872 899
imp 932 83
all 933
imp 934 83
imp 935 83
all 936
imp 937 83
imp 914 938
imp 861 898
all 940
spec 333 220 864
spec 941 5 942
spec 939 1 943
mp 861 944 864
mp 898 931 945
= 221 17
imp 947 83
all 948
imp 949 83
imp 225 880
spec 336 220 864
spec 951 5 952
imp 846 950
imp 950 846
imp 955 83
imp 954 956
spec 230 5 864
mp 954 864 864
intro 959
intro 960
mp 957 958 961
intro 962
dne 963
mp 846 964 864
mp 950 953 965
mp 890 946 966
mp 880 883 967
mp 225 871 968
intro 969
mp 847 864 970
mp 955 864 864
intro 972
intro 973
mp 957 958 974
intro 975
dne 976
spec 881 5 882
+ 277 852
= 979 891
imp 980 83
all 981
imp 982 83
imp 983 83
all 984
imp 985 83
= 979 854
imp 987 83
all 988
imp 989 83
imp 990 83
all 991
imp 992 83
imp 861 993
imp 986 994
all 995
spec 927 5 928
spec 996 1 997
spec 925 0 998
spec 941 1 942
spec 940 5 1000
mp 898 1001 945
mp 861 999 1002
spec 951 1 952
mp 226 864 864
intro 1005
intro 1006
mp 229 865 1007
intro 1008
dne 1009
mp 219 1010 864
mp 225 1004 1011
mp 880 1003 1012
mp 890 978 1013
mp 950 977 1014
intro 1015
mp 848 971 1016
intro 1017
intro 1018
mp 863 864 1019
imp 846 83
+ 51 852
= 1022 854
imp 1023 83
all 1024
imp 1025 83
imp 1026 83
all 1027
imp 1028 83
+ 51 221
= 853 1030
imp 1031 83
all 1032
imp 1033 83
imp 1034 83
all 1035
imp 1036 83
= 907 1030
imp 1038 83
all 1039
imp 1040 83
imp 1041 83
all 1042
imp 1043 83
imp 1029 914
imp 1044 1045
spec 996 51 997
spec 1046 1 1047
imp 442 412
= 453 111
imp 1050 83
all 1051
imp 1052 83
imp 1053 83
imp 452 1054
imp 1055 83
imp 448 1056
imp 1057 83
imp 1049 1058
imp 1059 83
imp 1060 83
all 1061
imp 818 83
all 1063
imp 1064 83
spec 437 5 864
spec 1065 220 1066
imp 442 388
= 453 126
imp 1069 83
all 1070
imp 1071 83
imp 1072 83
imp 452 1073
imp 1074 83
imp 448 1075
imp 1076 83
imp 1068 1077
imp 1078 83
imp 1079 465
= 111 215
imp 1081 83
all 1082
imp 1083 83
imp 1084 83
all 1080
imp 1085 1086
imp 1086 1085
imp 1088 83
imp 1087 1089
spec 841 17 864
mp 1087 864 864
intro 1092
intro 1093
mp 1090 1091 1094
intro 1095
dne 1096
mp 1085 1097 864
spec 1080 1 1098
mp 1060 1099 864
spec 940 17 1000
+ 277 221
= 872 1102
imp 1103 83
all 1104
imp 1105 83
imp 1106 83
all 1107
imp 1108 83
imp 1079 1109
= 1 126
imp 411 1111
= 422 277
imp 1113 83
all 1114
imp 1115 83
imp 1116 83
imp 421 1117
imp 1118 83
imp 417 1119
imp 1120 83
imp 1112 1121
imp 1122 83
+ 728 238
= 261 1124
imp 1125 83
all 1126
imp 1127 83
imp 1128 83
all 1129
imp 1130 83
imp 1123 1131
all 1132
spec 584 17 864
spec 1133 220 1134
spec 1110 1 1135
mp 1060 1136 864
mp 938 1101 1137
subst 993 1 51 1100 1138
mp 1044 864 1139
intro 1140
gen 1141
mp 1062 1067 1142
intro 1143
dne 1144
mp 1037 1048 1145
= 872 1030
imp 1147 83
all 1148
imp 1149 83
imp 1150 83
all 1151
imp 1152 83
spec 940 51 1000
imp 464 83
all 1155
spec 437 1 864
spec 436 220 1157
imp 1060 465
all 1159
imp 1021 1160
imp 1160 1021
imp 1162 83
imp 1161 1163
spec 841 5 864
mp 1161 864 864
intro 1166
intro 1167
mp 1164 1165 1168
intro 1169
dne 1170
imp 1084 846
imp 846 1084
imp 1173 83
imp 1172 1174
mp 1173 864 864
intro 1176
intro 1177
mp 1175 864 1178
intro 1179
dne 1180
mp 846 1181 864
mp 1084 864 1182
intro 1183
mp 1021 1171 1184
spec 1159 1 1185
mp 464 1186 864
imp 1060 938
+ 277 238
= 261 1189
imp 1190 83
all 1191
imp 1192 83
imp 1193 83
all 1194
imp 1195 83
imp 818 1196
all 1197
spec 584 5 864
spec 1198 220 1199
spec 1188 1 1200
mp 464 1201 864
mp 898 1001 1202
subst 914 1 51 1187 1203
mp 1037 864 1204
intro 1205
gen 1206
mp 1156 1158 1207
intro 1208
dne 1209
mp 1153 1154 1210
mp 1029 1146 1211
mp 861 864 1212
intro 1213
+ 0 852
= 1215 854
imp 1216 83
all 1217
imp 1218 83
imp 1219 83
all 1220
imp 1221 83
= 907 873
imp 1223 83
all 1224
imp 1225 83
imp 1226 83
all 1227
imp 1228 83
imp 1222 914
imp 1229 1230
spec 996 0 997
spec 1231 1 1232
mp 890 1233 966
spec 940 0 1000
mp 847 864 864
intro 1236
intro 1237
mp 850 864 1238
intro 1239
dne 1240
mp 846 1241 864
mp 219 1010 1242
mp 225 1004 1243
mp 880 1235 1244
mp 1222 1234 1245
mp 861 864 1246
intro 1247
mp 1021 1214 1248
intro 1249
dne 1250
intro 1251
mp 862 1020 1252
intro 1253
gen 1254
gen 1255
intro 1256
imp 1060 466
spec 468 5 864
spec 1258 1 1259
mp 464 1260 864
imp 190 950
imp 950 190
imp 1263 83
imp 1262 1264
= 221 111
imp 1266 83
all 1267
imp 1268 83
imp 190 1269
imp 1269 190
imp 1271 83
imp 1270 1272
imp 1273 83
imp 1060 1274
= 70 126
imp 1276 83
all 1277
imp 1278 83
imp 190 1279
imp 1279 190
imp 1281 83
imp 1280 1282
imp 1283 83
imp 818 1284
all 1285
spec 796 5 864
spec 1286 220 1287
spec 1275 1 1288
mp 464 1289 864
mp 1262 864 864
intro 1291
intro 1292
mp 1265 1290 1293
intro 1294
dne 1295
mp 190 1296 864
mp 950 977 1297
mp 846 864 1298
intro 1299
mp 191 1261 1300
intro 1301
gen 1302
intro 1303
mp 837 864 1304
= 0 51
= 338 51
imp 1307 83
all 1308
imp 1309 83
= 0 1
imp 1311 83
imp 342 1312
spec 188 0 864
spec 1313 51 1314
spec 348 0 864
mp 1310 1315 1316
spec 1159 1 864
mp 464 1318 864
imp 1060 190
all 1320
imp 846 1321
imp 1321 846
imp 1323 83
imp 1322 1324
spec 832 5 864
mp 1322 864 864
intro 1327
intro 1328
mp 1325 1326 1329
intro 1330
dne 1331
mp 846 1332 864
spec 1320 1 1333
mp 464 1334 864
refl 1
law 1336
subst 443 1 0 1335 1337
subst 1311 1 51 1319 1338
mp 1306 1317 1339
mp 83 864 1340
intro 1341
gen 1342
mp 1156 1158 1343
intro 1344
dne 1345
intro 1346
intro 1347
mp 838 1305 1348
intro 1349
gen 1350
mp 842 1257 1351
intro 1352
+ 111 69
+ 0 70
= 1354 1355
imp 1356 83
all 1357
imp 1358 83
imp 1359 83
all 1360
imp 1361 83
imp 433 190
all 1363
imp 342 1364
imp 1362 1365
spec 824 1 864
spec 823 0 1367
spec 1366 220 1368
mp 880 1369 1012
+ 51 51
= 1371 220
spec 446 51 864
= 1 220
= 1 1371
= 1371 1
+ 51 0
s 1377
= 1378 192
add0 51
law 1380
refl 1378
law 1382
subst 1379 1377 51 1381 1383
addS 51 0
law 1385
subst 1376 1378 220 1384 1386
refl 1371
law 1388
subst 1375 1371 220 1387 1389
refl 220
law 1391
subst 1374 220 1371 1390 1392
mp 1372 1373 1393
intro 1394
mp 448 1370 1395
intro 1396
mp 828 864 1397
spec 1320 1 864
mp 464 1399 864
subst 914 1 0 1400 1203
mp 890 864 1401
intro 1402
gen 1403
mp 1156 1158 1404
intro 1405
dne 1406
mp 880 883 1407
mp 225 871 1408
intro 1409
mp 829 1398 1410
intro 1411
gen 1412
mp 833 1353 1413
intro 1414
= 528 17
imp 1416 83
all 1417
imp 1418 83
= 168 126
imp 1420 83
all 1421
imp 1422 83
imp 474 103
imp 1423 1424
imp 297 1425
all 1426
spec 663 5 864
spec 1427 1 1428
spec 661 17 1429
+ 277 147
= 1431 574
imp 1432 83
all 1433
imp 1434 83
imp 1435 83
all 1436
imp 1437 83
+ 728 313
= 312 1439
imp 1440 83
all 1441
imp 1442 83
imp 1443 83
all 1444
imp 1445 83
+ 728 311
= 1447 314
imp 1448 83
all 1449
imp 1450 83
imp 1451 83
all 1452
imp 1453 83
imp 1454 321
imp 1446 1455
+ 126 729
+ 111 731
= 1457 1458
imp 1459 83
all 1460
imp 1461 83
imp 1462 83
all 1463
imp 1464 83
+ 111 729
+ 17 731
= 1466 1467
imp 1468 83
all 1469
imp 1470 83
imp 1471 83
all 1472
imp 1473 83
= 1457 1467
imp 1475 83
all 1476
imp 1477 83
imp 1478 83
all 1479
imp 1480 83
imp 1474 1481
imp 1465 1482
all 1483
all 1484
spec 309 5 864
spec 1485 1 1486
spec 307 111 1487
spec 1456 17 1488
imp 387 1111
= 394 277
imp 1491 83
all 1492
imp 1493 83
imp 1494 83
imp 372 1495
imp 1496 83
imp 393 1497
imp 1498 83
imp 1490 1499
imp 1500 83
= 322 1439
imp 1502 83
all 1503
imp 1504 83
imp 1505 83
all 1506
imp 1507 83
imp 1501 1508
= 1 277
imp 411 1510
= 422 728
imp 1512 83
all 1513
imp 1514 83
imp 1515 83
imp 421 1516
imp 1517 83
imp 417 1518
imp 1519 83
imp 1511 1520
imp 1521 83
v n7
+ 1523 238
= 261 1524
imp 1525 83
all 1526
imp 1527 83
imp 1528 83
all 1529
imp 1530 83
imp 1522 1531
all 1532
spec 584 111 864
spec 1533 5 1534
spec 1509 1 1535
mp 818 1536 864
mp 1196 1489 1537
mp 1438 1538 864
mp 581 1430 1539
mp 815 864 864
intro 1541
intro 1542
mp 817 864 1543
intro 1544
dne 1545
= 338 350
imp 1547 83
all 1548
imp 1549 83
= 338 506
imp 1551 83
all 1552
imp 1553 83
= 507 5
imp 1555 83
all 1556
imp 1557 83
imp 1558 342
imp 1554 1559
imp 107 342
imp 417 1561
all 1562
spec 124 51 864
spec 1563 167 1564
spec 1560 5 1565
= 2 111
imp 1567 83
all 1568
imp 1569 83
imp 96 348
spec 174 0 864
spec 1571 17 1572
spec 96 17 864
mp 1570 1573 1574
mp 1550 1566 1575
mp 1419 1576 864
mp 417 1546 1577
mp 421 864 864
intro 1579
intro 1580
mp 813 1578 1581
intro 1582
dne 1583
mp 421 1540 1584
mp 1419 1585 864
intro 1586
gen 1587
intro 1588
intro 1589
gen 1590
gen 1591
gen 1592
mp 825 1415 1593
intro 1594
+ 126 147
= 1596 262
imp 1597 83
all 1598
imp 1599 83
imp 1600 83
all 1601
imp 1602 83
+ 0 313
= 322 1604
imp 1605 83
all 1606
imp 1607 83
imp 1608 83
all 1609
imp 1610 83
imp 1611 250
spec 275 5 864
spec 1612 17 1613
+ 277 311
= 1615 314
imp 1616 83
all 1617
imp 1618 83
imp 1619 83
all 1620
imp 1621 83
+ 17 278
= 1623 281
imp 1624 83
all 1625
imp 1626 83
imp 1627 83
all 1628
imp 1629 83
imp 297 1630
all 1631
spec 333 5 864
spec 1632 1 1633
spec 331 17 1634
+ 277 313
= 322 1636
imp 1637 83
all 1638
imp 1639 83
imp 1640 83
all 1641
imp 1642 83
imp 405 1643
spec 1133 5 1134
spec 1644 1 1645
mp 433 1646 864
mp 581 1635 1647
subst 1622 1 0 864 1648
mp 1603 1614 1649
intro 1650
mp 789 864 1651
imp 387 190
= 394 0
imp 1654 83
all 1655
imp 1656 83
imp 1657 83
imp 372 1658
imp 1659 83
imp 393 1660
imp 1661 83
imp 1653 1662
imp 1663 83
imp 1664 83
all 1665
imp 781 83
all 1667
imp 1668 83
spec 437 0 864
spec 1669 5 1670
= 111 0
imp 1672 190
= 338 126
imp 1674 83
all 1675
imp 1676 83
+ 313 5
= 1678 0
imp 1679 83
all 1680
imp 1681 83
imp 1682 83
imp 474 1683
imp 1684 83
imp 1677 1685
imp 1686 83
imp 1673 1687
imp 1688 83
imp 1689 190
spec 783 17 864
spec 1690 1 1691
mp 1664 1692 864
= 1615 1604
imp 1694 83
all 1695
imp 1696 83
imp 1697 83
all 1698
imp 1699 83
imp 1700 103
imp 103 1700
imp 1702 83
imp 1701 1703
= 17 126
imp 1672 1705
= 528 126
imp 1707 83
all 1708
imp 1709 83
+ 313 111
= 1711 277
imp 1712 83
all 1713
imp 1714 83
imp 1715 83
imp 1710 1716
imp 1717 83
imp 1677 1718
imp 1719 83
imp 1706 1720
imp 1721 83
+ 728 278
+ 0 280
= 1723 1724
imp 1725 83
all 1726
imp 1727 83
imp 1728 83
all 1729
imp 1730 83
imp 1731 549
imp 549 1731
imp 1733 83
imp 1732 1734
imp 1735 83
imp 1689 1736
imp 1722 1737
= 5 277
imp 692 1739
= 703 728
imp 1741 83
all 1742
imp 1743 83
imp 1744 83
imp 702 1745
imp 1746 83
imp 698 1747
imp 1748 83
imp 1740 1749
imp 1750 83
imp 692 190
= 716 0
imp 1753 83
all 1754
imp 1755 83
imp 1756 83
imp 542 1757
imp 1758 83
imp 698 1759
imp 1760 83
imp 1752 1761
imp 1762 83
+ 1523 729
+ 0 731
= 1764 1765
imp 1766 83
all 1767
imp 1768 83
imp 1769 83
all 1770
imp 1771 83
imp 1772 103
imp 103 1772
imp 1774 83
imp 1773 1775
imp 1776 83
imp 1763 1777
imp 1751 1778
all 1779
= 277 0
= 5 728
imp 1781 1782
= 338 728
imp 1784 83
all 1785
imp 1786 83
= 168 728
imp 1788 83
all 1789
imp 1790 83
+ 731 17
= 1792 1523
imp 1793 83
all 1794
imp 1795 83
imp 1796 83
imp 1791 1797
imp 1798 83
imp 1787 1799
imp 1800 83
imp 1783 1801
imp 1802 83
imp 1781 412
= 7 728
imp 1805 83
all 1806
imp 1807 83
+ 731 5
= 1809 111
imp 1810 83
all 1811
imp 1812 83
imp 1813 83
imp 1808 1814
imp 1815 83
imp 1787 1816
imp 1817 83
imp 1804 1818
imp 1819 83
v n8
* 1523 5
+ 1821 1822
* 1523 1
+ 126 1824
= 1823 1825
imp 1826 83
all 1827
imp 1828 83
imp 1829 83
all 1830
imp 1831 83
imp 1832 103
imp 103 1832
imp 1834 83
imp 1833 1835
imp 1836 83
imp 1820 1837
imp 1803 1838
all 1839
all 1840
= 728 0
imp 1842 693
= 338 1523
imp 1844 83
all 1845
imp 1846 83
= 168 1523
imp 1848 83
all 1849
imp 1850 83
+ 1824 17
= 1852 126
imp 1853 83
all 1854
imp 1855 83
imp 1856 83
imp 1851 1857
imp 1858 83
imp 1847 1859
imp 1860 83
imp 1843 1861
imp 1862 83
imp 1842 412
= 7 1523
imp 1865 83
all 1866
imp 1867 83
+ 1824 5
= 1869 111
imp 1870 83
all 1871
imp 1872 83
imp 1873 83
imp 1868 1874
imp 1875 83
imp 1847 1876
imp 1877 83
imp 1864 1878
imp 1879 83
* 1821 5
+ 277 1881
* 1821 1
+ 126 1883
= 1882 1884
imp 1885 83
all 1886
imp 1887 83
imp 1888 83
all 1889
imp 1890 83
imp 1891 103
imp 103 1891
imp 1893 83
imp 1892 1894
imp 1895 83
imp 1880 1896
imp 1863 1897
all 1898
all 1899
all 1900
spec 750 17 864
spec 1901 111 1902
spec 1841 0 1903
spec 1780 5 1904
spec 1738 1 1905
mp 764 1906 864
mp 1664 1907 864
mp 1701 864 864
intro 1909
intro 1910
mp 1704 1908 1911
intro 1912
dne 1913
= 238 126
imp 1915 83
all 1916
imp 1917 83
= 313 5
imp 1919 83
all 1920
imp 1921 83
= 1623 1724
imp 1923 83
all 1924
imp 1925 83
imp 1926 83
all 1927
imp 1928 83
imp 1922 1929
spec 336 17 864
spec 1930 111 1931
mp 1918 1932 864
mp 1700 1914 1933
subst 549 1 0 1693 1934
mp 411 864 1935
intro 1936
gen 1937
mp 1666 1671 1938
intro 1939
dne 1940
intro 1941
mp 790 1652 1942
intro 1943
intro 1944
gen 1945
gen 1946
gen 1947
mp 797 1595 1948
intro 1949
= 0 0
imp 411 1951
+ 70 0
= 1953 0
imp 1954 83
all 1955
imp 1956 83
imp 1957 83
imp 417 1958
imp 1959 83
imp 417 1960
imp 1961 83
imp 1952 1962
imp 1963 83
= 753 0
imp 1965 83
all 1966
imp 1967 83
imp 1968 83
imp 658 1969
imp 1970 83
imp 393 1971
imp 1972 83
imp 470 1973
imp 1974 83
imp 1664 103
imp 1975 1976
imp 1672 411
+ 313 17
= 1979 0
imp 1980 83
all 1981
imp 1982 83
imp 1983 83
imp 1423 1984
imp 1985 83
imp 1677 1986
imp 1987 83
imp 1978 1988
imp 1989 83
imp 1689 103
imp 1990 1991
all 1992
all 1977
all 1994
spec 769 0 864
spec 1995 5 1996
spec 1993 1 1997
spec 1977 0 1998
mp 781 1999 864
refl 0
law 2001
intro 2002
mp 1952 864 2003
mp 417 864 864
* 5 0
+ 2006 0
= 2007 0
spec 1955 0 864
* 17 0
+ 2010 0
= 2011 1
+ 0 0
add0 0
law 2014
+ 1 0
= 2011 2016
mul0 5
law 2018
refl 2007
law 2020
subst 2017 2006 0 2019 2021
subst 2012 2013 0 2015 2022
mp 2008 2009 2023
intro 2024
mp 1957 2005 2025
intro 2026
intro 2027
mp 1961 2004 2028
intro 2029
mp 1964 2000 2030
intro 2031
gen 2032
gen 2033
mp 784 1950 2034
intro 2035
imp 387 83
imp 1710 755
imp 2038 83
= 1979 277
imp 2040 83
all 2041
imp 2042 83
imp 2043 83
imp 1423 2044
imp 2045 83
= 111 17
imp 532 2041
imp 2048 83
imp 2047 83
imp 103 2050
= 507 277
imp 2052 83
all 2053
imp 2054 83
+ 311 111
= 2056 277
imp 2057 83
imp 2055 2058
imp 2059 83
+ 508 1
= 2061 728
imp 2062 83
all 2063
imp 2064 83
* 277 17
+ 2066 126
= 2067 728
imp 2068 83
imp 2065 2069
imp 2070 83
+ 278 1
= 2072 728
imp 2073 83
imp 1808 2074
imp 2075 83
= 126 1
imp 2077 83
imp 37 2078
imp 2079 83
imp 2076 2080
imp 2071 2081
s 728
+ 2083 1
= 2084 1523
imp 2085 83
all 2086
imp 2087 83
* 728 111
+ 2089 277
= 2090 1523
imp 2091 83
imp 2088 2092
imp 2093 83
+ 729 1
= 2095 1523
imp 2096 83
imp 1868 2097
imp 2098 83
= 277 1
imp 2100 83
imp 548 2101
imp 2102 83
imp 2099 2103
imp 2094 2104
all 2105
= 528 1821
imp 2107 83
all 2108
imp 2109 83
* 1523 126
+ 2111 17
= 2112 1821
imp 2113 83
imp 2110 2114
imp 2115 83
= 7 1821
imp 2117 83
all 2118
imp 2119 83
+ 1822 1
= 2121 1821
imp 2122 83
imp 2120 2123
imp 2124 83
= 126 5
imp 2126 550
imp 2127 83
imp 2125 2128
imp 2116 2129
all 2130
all 2131
v n9
= 528 2133
imp 2134 83
all 2135
imp 2136 83
* 1821 111
+ 2138 17
= 2139 2133
imp 2140 83
imp 2137 2141
imp 2142 83
= 7 2133
imp 2144 83
all 2145
imp 2146 83
+ 1881 1
= 2148 2133
imp 2149 83
imp 2147 2150
imp 2151 83
imp 2152 552
imp 2143 2153
all 2154
all 2155
all 2156
v n10
= 534 2158
imp 2159 83
imp 532 2160
imp 2161 83
= 543 2158
imp 2163 83
imp 542 2164
imp 2165 83
imp 2166 552
imp 2162 2167
all 2168
all 2169
all 2170
all 2171
spec 559 277 864
spec 2172 126 2173
spec 2157 5 2174
spec 2132 111 2175
spec 2106 1 2176
spec 2082 17 2177
mp 2060 2178 864
mp 2049 2179 864
mp 2047 864 864
intro 2181
intro 2182
mp 2051 2180 2183
intro 2184
dne 2185
intro 2186
mp 532 864 864
mp 2040 2188 864
intro 2189
mp 2049 2187 2190
mp 2047 864 2191
intro 2192
gen 2193
mp 2042 864 2194
intro 2195
dne 2196
intro 2197
mp 2043 864 864
intro 2199
intro 2200
mp 2045 864 2201
intro 2202
dne 2203
mp 2043 2198 2204
intro 2205
mp 1423 864 864
intro 2207
intro 2208
mp 2045 864 2209
intro 2210
dne 2211
mp 1423 2206 2212
intro 2213
= 5 126
imp 1672 2215
imp 1677 2046
imp 2217 83
imp 2216 2218
mp 2217 864 864
intro 2220
intro 2221
mp 2219 864 2222
intro 2223
dne 2224
= 0 111
imp 2226 83
= 2 126
imp 2228 83
all 2229
imp 2230 83
imp 1312 342
imp 96 2232
spec 209 0 864
spec 2233 111 2234
spec 96 111 864
mp 2231 2235 2236
subst 190 0 111 864 2002
mp 1672 864 2238
intro 2239
mp 2227 2237 2240
mp 1677 2225 2241
mp 2046 2214 2242
intro 2243
mp 1710 864 864
mp 754 2245 864
intro 2246
mp 2039 2244 2247
mp 37 864 2248
intro 2249
gen 2250
mp 756 864 2251
intro 2252
dne 2253
intro 2254
mp 757 864 864
intro 2256
intro 2257
mp 759 864 2258
intro 2259
dne 2260
mp 757 2255 2261
intro 2262
mp 658 864 864
intro 2264
intro 2265
mp 759 864 2266
intro 2267
dne 2268
mp 658 2263 2269
intro 2270
mp 761 864 864
intro 2272
intro 2273
mp 763 864 2274
intro 2275
dne 2276
= 0 17
imp 2278 83
spec 2233 17 2234
mp 1570 2280 1574
subst 190 0 17 864 2002
mp 387 864 2282
intro 2283
mp 2279 2281 2284
mp 393 2277 2285
mp 760 2271 2286
mp 103 864 2287
intro 2288
mp 389 864 864
intro 2290
intro 2291
mp 404 864 2292
intro 2293
dne 2294
mp 387 2295 864
subst 443 1 111 2296 1337
mp 752 864 864
intro 2298
intro 2299
mp 763 864 2300
intro 2301
dne 2302
mp 387 2303 864
subst 549 111 1 2297 2304
mp 103 864 2305
intro 2306
mp 2037 2289 2307
intro 2308
dne 2309
intro 2310
intro 2311
gen 2312
gen 2313
gen 2314
gen 2315
mp 770 2036 2316
intro 2317
imp 692 83
+ 126 1822
+ 17 1824
= 2320 2321
imp 2322 83
all 2323
imp 2324 83
imp 2325 83
all 2326
imp 2327 83
= 528 728
imp 2329 83
all 2330
imp 2331 83
imp 1808 549
imp 2332 2333
imp 2328 2334
+ 111 1881
+ 17 1883
= 2336 2337
imp 2338 83
all 2339
imp 2340 83
imp 2341 83
all 2342
imp 2343 83
imp 1868 103
imp 1851 2345
imp 2344 2346
all 2347
spec 663 126 864
spec 2348 5 2349
spec 2335 1 2350
= 730 1467
imp 2352 83
all 2353
imp 2354 83
imp 2355 83
all 2356
imp 2357 83
+ 277 731
= 1466 2359
imp 2360 83
all 2361
imp 2362 83
imp 2363 83
all 2364
imp 2365 83
+ 728 1824
= 2320 2367
imp 2368 83
all 2369
imp 2370 83
imp 2371 83
all 2372
imp 2373 83
+ 728 1822
= 2375 2321
imp 2376 83
all 2377
imp 2378 83
imp 2379 83
all 2380
imp 2381 83
imp 2382 2328
imp 2374 2383
+ 111 1883
= 1882 2385
imp 2386 83
all 2387
imp 2388 83
imp 2389 83
all 2390
imp 2391 83
= 1882 2337
imp 2393 83
all 2394
imp 2395 83
imp 2396 83
all 2397
imp 2398 83
imp 2344 2399
imp 2392 2400
all 2401
* 2133 5
+ 126 2403
* 2133 1
+ 111 2405
= 2404 2406
imp 2407 83
all 2408
imp 2409 83
imp 2410 83
all 2411
imp 2412 83
+ 111 2403
+ 17 2405
= 2414 2415
imp 2416 83
all 2417
imp 2418 83
imp 2419 83
all 2420
imp 2421 83
= 2404 2415
imp 2423 83
all 2424
imp 2425 83
imp 2426 83
all 2427
imp 2428 83
imp 2422 2429
imp 2413 2430
all 2431
all 2432
spec 309 126 864
spec 2433 5 2434
spec 2402 111 2435
spec 2384 1 2436
imp 1781 1111
= 1809 277
imp 2439 83
all 2440
imp 2441 83
imp 2442 83
imp 1808 2443
imp 2444 83
imp 1787 2445
imp 2446 83
imp 2438 2447
imp 2448 83
+ 17 1822
= 2450 2367
imp 2451 83
all 2452
imp 2453 83
imp 2454 83
all 2455
imp 2456 83
imp 2449 2457
spec 1533 126 1534
spec 2458 5 2459
mp 714 2460 864
mp 2366 2437 2461
+ 277 1824
= 2375 2463
imp 2464 83
all 2465
imp 2466 83
imp 2467 83
all 2468
imp 2469 83
+ 277 1822
= 2471 2321
imp 2472 83
all 2473
imp 2474 83
imp 2475 83
all 2476
imp 2477 83
imp 2478 2382
imp 2470 2479
+ 1523 1881
= 2481 2385
imp 2482 83
all 2483
imp 2484 83
imp 2485 83
all 2486
imp 2487 83
= 2481 2337
imp 2489 83
all 2490
imp 2491 83
imp 2492 83
all 2493
imp 2494 83
imp 2344 2495
imp 2488 2496
all 2497
spec 2433 111 2434
spec 2498 17 2499
spec 2480 1 2500
mp 739 2501 864
+ 17 729
= 2503 732
imp 2504 83
all 2505
imp 2506 83
imp 2507 83
all 2508
imp 2509 83
+ 111 1822
= 2511 2321
imp 2512 83
all 2513
imp 2514 83
imp 2515 83
all 2516
imp 2517 83
+ 111 1824
= 2450 2519
imp 2520 83
all 2521
imp 2522 83
imp 2523 83
all 2524
imp 2525 83
imp 2518 2526
+ 17 1881
= 2528 2385
imp 2529 83
all 2530
imp 2531 83
imp 2532 83
all 2533
imp 2534 83
imp 2344 2535
all 2536
spec 333 126 864
spec 2537 1 2538
spec 2527 17 2539
imp 1781 388
= 1809 126
imp 2542 83
all 2543
imp 2544 83
imp 2545 83
imp 1808 2546
imp 2547 83
imp 1787 2548
imp 2549 83
imp 2541 2550
imp 2551 83
= 2450 2463
imp 2553 83
all 2554
imp 2555 83
imp 2556 83
all 2557
imp 2558 83
imp 2552 2559
spec 1133 126 1134
spec 2560 1 2561
mp 727 2562 864
mp 2510 2540 2563
mp 1481 2502 2564
mp 2358 2462 2565
mp 1474 2351 2566
mp 711 864 864
intro 2568
intro 2569
mp 713 864 2570
intro 2571
dne 2572
= 0 126
imp 2574 83
= 2 277
imp 2576 83
all 2577
imp 2578 83
spec 2233 126 2234
spec 96 126 864
mp 2579 2580 2581
subst 190 0 126 864 2002
mp 692 864 2583
intro 2584
mp 2575 2582 2585
mp 698 2573 2586
mp 702 864 864
intro 2588
intro 2589
mp 709 2587 2590
intro 2591
dne 2592
mp 702 2567 2593
mp 724 864 864
intro 2595
intro 2596
mp 726 864 2597
intro 2598
dne 2599
mp 698 2600 2586
mp 542 864 864
intro 2602
intro 2603
mp 722 2601 2604
intro 2605
dne 2606
mp 542 2594 2607
mp 103 864 2608
intro 2609
mp 715 864 864
intro 2611
intro 2612
mp 726 864 2613
intro 2614
dne 2615
mp 692 2616 864
subst 443 1 17 2617 1337
+ 277 675
+ 126 48
= 2619 2620
imp 2621 83
all 2622
imp 2623 83
imp 2624 83
all 2625
imp 2626 83
imp 2627 2047
imp 2047 2627
imp 2629 83
imp 2628 2630
+ 728 675
= 2632 677
imp 2633 83
all 2634
imp 2635 83
imp 2636 83
all 2637
imp 2638 83
imp 2639 2077
imp 2077 2639
imp 2641 83
imp 2640 2642
imp 2643 83
spec 690 111 864
spec 2644 17 2645
mp 2628 864 864
intro 2647
intro 2648
mp 2631 2646 2649
intro 2650
dne 2651
+ 728 69
+ 277 70
= 2653 2654
imp 2655 83
all 2656
imp 2657 83
imp 2658 83
all 2659
imp 2660 83
subst 2661 126 0 864 864
mp 2627 2652 2662
subst 2077 17 1 2618 2663
mp 694 864 864
intro 2665
intro 2666
mp 713 864 2667
intro 2668
dne 2669
mp 692 2670 864
subst 549 111 1 2664 2671
mp 103 864 2672
intro 2673
mp 2319 2610 2674
intro 2675
dne 2676
intro 2677
mp 740 864 2678
= 1466 732
imp 2680 83
all 2681
imp 2682 83
imp 2683 83
all 2684
imp 2685 83
= 730 1458
imp 2687 83
all 2688
imp 2689 83
imp 2690 83
all 2691
imp 2692 83
= 2375 1825
imp 2694 83
all 2695
imp 2696 83
imp 2697 83
all 2698
imp 2699 83
imp 2328 2382
imp 2700 2701
spec 2498 5 2499
spec 2702 17 2703
= 2450 1825
imp 2705 83
all 2706
imp 2707 83
imp 2708 83
all 2709
imp 2710 83
imp 2328 2711
spec 2537 5 2538
spec 2712 111 2713
mp 2366 2714 2461
mp 2693 2704 2715
refl 5
law 2717
subst 412 5 1 864 2718
subst 2559 1 5 2719 2563
mp 2686 2716 2720
intro 2721
mp 741 2679 2722
intro 2723
intro 2724
intro 2725
gen 2726
gen 2727
gen 2728
gen 2729
gen 2730
mp 751 2318 2731
intro 2732
* 0 17
+ 126 2734
= 2735 1
= 676 1
+ 17 0
add0 17
law 2739
= 676 112
spec 49 1 864
refl 677
law 2743
subst 2741 48 0 2742 2744
subst 2737 2738 17 2740 2745
subst 2736 677 17 2746 864
= 1 2735
+ 111 0
add0 111
law 2750
= 2735 127
spec 49 5 864
refl 676
law 2754
subst 2752 675 0 2753 2755
subst 2736 2749 111 2751 2756
subst 2748 676 111 2757 2755
subst 2077 676 17 2747 2758
mp 2047 864 2759
intro 2760
gen 2761
mp 680 864 2762
intro 2763
dne 2764
mp 37 864 2765
intro 2766
gen 2767
mp 683 864 2768
intro 2769
dne 2770
intro 2771
mp 685 864 2772
+ 126 675
= 2774 677
imp 2775 83
all 2776
imp 2777 83
imp 2778 83
all 2779
imp 2780 83
+ 17 675
= 2782 677
imp 2783 83
all 2784
imp 2785 83
imp 2786 83
all 2787
imp 2788 83
spec 673 0 864
spec 2789 5 2790
subst 2781 5 1 864 2791
intro 2792
mp 686 2773 2793
intro 2794
gen 2795
gen 2796
mp 691 2733 2797
intro 2798
+ 5 2010
+ 5 70
= 2800 2801
imp 2802 83
all 2803
imp 2804 83
spec 670 0 864
+ 1 2006
= 2807 2807
spec 2803 0 864
refl 2807
law 2810
mp 2808 2809 2811
intro 2812
mp 2805 2806 2813
intro 2814
gen 2815
gen 2816
mp 674 2799 2817
intro 2818
= 8 111
imp 2820 83
all 2821
imp 2822 83
imp 2823 549
imp 120 2824
spec 213 5 864
spec 2825 1 2826
+ 5 126
= 528 2828
imp 2829 83
all 2830
imp 2831 83
imp 2832 120
imp 304 2833
+ 5 277
= 168 2835
imp 2836 83
all 2837
imp 2838 83
imp 2839 107
imp 1474 2840
all 2841
spec 653 17 864
spec 2842 5 2843
spec 2834 1 2844
mp 321 2845 864
= 112 645
imp 2847 83
all 2848
imp 2849 83
= 127 5
imp 2851 83
all 2852
imp 2853 83
= 528 5
imp 2855 83
all 2856
imp 2857 83
imp 2854 2858
imp 1710 2859
= 507 17
imp 2861 83
all 2862
imp 2863 83
imp 107 1558
imp 2864 2865
all 2866
spec 124 6 864
spec 2867 17 2868
spec 2860 42 2869
mp 658 2870 864
= 25 42
spec 2848 1 864
+ 1 111
= 112 2874
spec 15 17 864
spec 2875 1 2876
mp 2872 2873 2877
intro 2878
mp 2850 2871 2879
mp 649 2846 2880
mp 107 2827 2881
= 7 599
imp 2883 83
all 2884
imp 2885 83
= 168 2828
imp 2887 83
all 2888
imp 2889 83
imp 2890 107
imp 297 2891
spec 2842 1 2843
spec 2892 5 2893
+ 126 280
= 1623 2895
imp 2896 83
all 2897
imp 2898 83
imp 2899 83
all 2900
imp 2901 83
imp 304 2902
= 2503 1458
imp 2904 83
all 2905
imp 2906 83
imp 2907 83
all 2908
imp 2909 83
imp 1474 2910
all 2911
spec 333 17 864
spec 2912 5 2913
spec 2903 1 2914
mp 321 2915 864
mp 330 2894 2916
= 112 599
imp 2918 83
all 2919
imp 2920 83
imp 2854 185
imp 1423 2922
+ 5 17
imp 107 2858
imp 1419 2925
all 2926
spec 124 192 864
spec 2927 17 2928
spec 2923 2924 2929
mp 372 2930 864
= 18 2924
spec 2919 5 864
spec 2875 5 2876
mp 2932 2933 2934
intro 2935
mp 2921 2931 2936
mp 2886 2917 2937
mp 203 2882 2938
intro 2939
intro 2940
intro 2941
gen 2942
gen 2943
gen 2944
mp 664 2819 2945
intro 2946
= 168 17
imp 2948 83
all 2949
imp 2950 83
spec 180 5 864
+ 645 1
= 2953 17
imp 2954 83
all 2955
imp 2956 83
= 528 597
imp 2958 83
all 2959
imp 2960 83
+ 597 1
= 2962 5
imp 2963 83
all 2964
imp 2965 83
imp 2966 2858
imp 2961 2967
spec 2867 42 2868
spec 2968 5 2969
mp 649 2970 864
imp 185 2966
imp 297 2972
+ 17 277
+ 2974 1
= 2975 5
imp 2976 83
all 2977
imp 2978 83
imp 185 2979
imp 1474 2980
all 2981
spec 643 17 864
spec 2982 1 2983
spec 2973 5 2984
mp 330 2985 2916
imp 120 83
imp 2987 372
spec 504 5 864
spec 2988 1 2989
mp 199 2990 864
mp 421 2986 2991
mp 2957 2971 2992
mp 2951 2952 2993
intro 2994
dne 2995
intro 2996
intro 2997
gen 2998
gen 2999
gen 3000
mp 654 2947 3001
intro 3002
= 25 167
imp 3004 83
all 3005
imp 3006 83
= 112 350
imp 3008 83
all 3009
imp 3010 83
imp 2858 120
imp 3011 3012
= 127 17
imp 3014 83
all 3015
imp 3016 83
imp 107 2854
imp 3017 3018
all 3019
spec 124 5 864
spec 3020 6 3021
spec 3013 1 3022
spec 101 5 864
mp 3007 3023 3024
mp 185 3025 864
+ 111 126
+ 3027 1
= 3028 17
imp 3029 83
all 3030
imp 3031 83
= 158 17
imp 3033 83
all 3034
imp 3035 83
= 3028 134
imp 3037 83
all 3038
imp 3039 83
+ 126 277
+ 3041 1
= 3042 132
imp 3043 83
all 3044
imp 3045 83
= 133 5
imp 3047 83
all 3048
imp 3049 83
= 3042 5
imp 3051 83
all 3052
imp 3053 83
imp 3050 3054
imp 3046 3055
+ 277 728
+ 3057 1
= 3058 17
imp 3059 83
all 3060
imp 3061 83
= 3058 5
imp 3063 83
all 3064
imp 3065 83
imp 107 3066
imp 3062 3067
all 3068
spec 124 599 864
spec 3069 25 3070
spec 3056 5 3071
= 112 111
imp 3073 83
all 3074
imp 3075 83
= 127 126
imp 3077 83
all 3078
imp 3079 83
+ 277 1
= 3081 5
imp 3082 83
all 3083
imp 3084 83
+ 126 5
= 3042 3086
imp 3087 83
all 3088
imp 3089 83
imp 3085 3090
imp 3080 3091
= 3081 277
imp 3093 83
all 3094
imp 3095 83
+ 277 17
+ 3097 1
+ 277 5
= 3098 3099
imp 3100 83
all 3101
imp 3102 83
imp 107 3103
imp 3096 3104
all 3105
+ 728 1
= 3107 111
imp 3108 83
all 3109
imp 3110 83
+ 728 17
+ 3112 1
= 3113 134
imp 3114 83
all 3115
imp 3116 83
imp 107 3117
imp 3111 3118
all 3119
all 3120
spec 143 17 864
spec 3121 17 3122
spec 3106 111 3123
spec 3092 1 3124
spec 91 17 864
mp 3076 3125 3126
= 280 5
imp 3128 83
all 3129
imp 3130 83
imp 191 3085
imp 3131 3132
spec 595 111 864
spec 3133 1 3134
+ 132 280
= 279 3136
imp 3137 83
all 3138
imp 3139 83
imp 3140 83
all 3141
imp 3142 83
imp 3143 1922
imp 1922 3143
imp 3145 83
imp 3144 3146
+ 3097 731
= 730 3148
imp 3149 83
all 3150
imp 3151 83
imp 3152 83
all 3153
imp 3154 83
imp 3155 3131
imp 3131 3155
imp 3157 83
imp 3156 3158
imp 3159 83
+ 618 1824
= 2511 3161
imp 3162 83
all 3163
imp 3164 83
imp 3165 83
all 3166
imp 3167 83
= 731 5
imp 3169 83
all 3170
imp 3171 83
imp 3168 3172
imp 3172 3168
imp 3174 83
imp 3173 3175
imp 3176 83
all 3177
spec 633 111 864
spec 3178 17 3179
spec 3160 1 3180
mp 3144 864 864
intro 3182
intro 3183
mp 3147 3181 3184
intro 3185
dne 3186
= 1 134
refl 25
law 3189
subst 3188 25 5 864 3190
subst 2358 5 25 3191 864
mp 3143 3187 3192
mp 1922 3135 3193
mp 191 3194 864
mp 2854 3127 3195
mp 3040 3072 3196
= 134 1
imp 3198 3050
spec 109 25 864
spec 3199 5 3200
mp 104 3201 864
mp 3036 3197 3202
intro 3203
= 111 1
imp 3205 83
imp 1558 3206
spec 188 17 864
spec 3207 5 3208
mp 1419 3209 864
= 2749 1
= 2749 112
subst 443 1 0 864 1337
refl 2738
law 3214
subst 3212 0 1 3213 3215
subst 3211 25 5 864 3216
= 1 2749
subst 3218 2738 17 2740 3215
subst 3205 2738 5 3217 3219
mp 37 3210 3220
intro 3221
mp 191 3204 3222
mp 3032 864 3223
intro 3224
gen 3225
mp 106 3026 3226
intro 3227
dne 3228
intro 3229
intro 3230
gen 3231
gen 3232
gen 3233
mp 644 3003 3234
intro 3235
imp 1929 1922
spec 275 17 864
spec 3237 1 3238
+ 618 311
+ 2749 313
= 3240 3241
imp 3242 83
all 3243
imp 3244 83
imp 3245 83
all 3246
imp 3247 83
+ 599 278
+ 2738 280
= 3249 3250
imp 3251 83
all 3252
imp 3253 83
imp 3254 83
all 3255
imp 3256 83
= 289 1724
imp 3258 83
all 3259
imp 3260 83
imp 3261 83
all 3262
imp 3263 83
imp 3257 3264
+ 597 729
+ 599 731
= 3266 3267
imp 3268 83
all 3269
imp 3270 83
imp 3271 83
all 3272
imp 3273 83
imp 3274 1465
all 3275
+ 597 1822
+ 599 1824
= 3277 3278
imp 3279 83
all 3280
imp 3281 83
imp 3282 83
all 3283
imp 3284 83
= 2320 2519
imp 3286 83
all 3287
imp 3288 83
imp 3289 83
all 3290
imp 3291 83
imp 3285 3292
all 3293
all 3294
spec 611 17 864
spec 3295 1 3296
spec 3276 0 3297
spec 3265 5 3298
+ 126 111
+ 3300 278
= 3301 290
imp 3302 83
all 3303
imp 3304 83
imp 3305 83
all 3306
imp 3307 83
+ 5 0
= 1 2738
add0 5
law 3311
refl 3309
law 3313
subst 3310 3309 5 3312 3314
refl 8
law 3316
spec 2903 8 2914
mp 626 3318 864
subst 2902 8 8 3317 3319
subst 3308 5 3309 3315 3320
mp 3248 3299 3321
mp 1611 3239 3322
intro 3323
mp 627 864 3324
= 3240 323
imp 3326 83
all 3327
imp 3328 83
imp 3329 83
all 3330
imp 3331 83
+ 3300 280
= 1623 3333
imp 3334 83
all 3335
imp 3336 83
imp 3337 83
all 3338
imp 3339 83
imp 3308 3340
spec 2912 8 2913
spec 3341 5 3342
+ 126 0
+ 3344 280
= 1623 3345
imp 3346 83
all 3347
imp 3348 83
imp 3349 83
all 3350
imp 3351 83
imp 3264 3257
imp 1465 3274
all 3354
imp 3292 3285
all 3356
all 3357
spec 616 17 864
spec 3358 1 3359
spec 3355 0 3360
spec 3353 5 3361
spec 1930 1 1931
mp 250 3363 864
mp 1611 3362 3364
subst 3352 8 8 3317 3365
subst 3308 3309 5 3312 3366
mp 3332 3343 3367
intro 3368
mp 628 3325 3369
intro 3370
gen 3371
gen 3372
gen 3373
mp 634 3236 3374
intro 3375
+ 111 277
+ 3377 729
+ 3027 731
= 3378 3379
imp 3380 83
all 3381
imp 3382 83
imp 3383 83
all 3384
imp 3385 83
+ 126 728
+ 3387 1822
+ 3041 1824
= 3388 3389
imp 3390 83
all 3391
imp 3392 83
imp 3393 83
all 3394
imp 3395 83
* 728 17
+ 3377 3397
= 3398 3379
imp 3399 83
all 3400
imp 3401 83
spec 3394 5 864
spec 3400 1 864
= 3398 1
+ 17 279
+ 277 3397
+ 111 3407
= 3408 1
+ 17 281
+ 111 1457
= 3411 1
* 1 277
+ 3413 599
+ 3027 729
= 1 3415
= 3415 1
+ 599 3413
* 5 728
+ 3027 3419
= 3420 1
+ 3413 111
+ 17 3422
+ 3419 1
+ 111 3424
+ 3419 112
= 3425 3426
+ 126 8
+ 5 127
= 3428 3429
all 3430
spec 34 17 864
spec 3431 3413 3432
spec 3427 111 3433
+ 111 3413
+ 17 3435
+ 126 3419
+ 111 3437
= 3438 112
+ 1 126
= 127 3440
spec 15 111 864
spec 3441 3413 3442
refl 3436
law 3444
subst 3439 3435 3422 3443 3445
+ 111 127
= 3028 3447
+ 3086 1
= 3449 3428
all 3450
spec 23 17 864
spec 3451 111 3452
spec 3448 3413 3453
subst 3421 3436 3423 3446 3454
subst 3421 3423 3414 3434 3455
= 3415 3028
* 1 728
= 731 3458
spec 66 277 864
spec 3459 1 3460
refl 600
law 3462
subst 3457 280 3413 3461 3463
subst 3417 3418 3414 3456 3464
subst 3416 600 3414 3465 3463
= 3411 112
= 1457 1
= 1457 127
refl 281
law 3470
subst 3469 280 3413 3461 3471
subst 3468 3435 3422 3443 3472
refl 3410
law 3474
subst 3467 281 3422 3473 3475
subst 3412 3423 3414 3434 3476
subst 3412 3414 600 3466 3477
= 3408 112
refl 3406
law 3480
subst 3479 279 281 864 3481
subst 3409 3410 600 3478 3482
* 5 277
+ 3484 597
= 1 3408
+ 3484 126
+ 17 3487
* 17 728
+ 3489 1
+ 111 3490
+ 3489 112
= 3491 3492
spec 3431 3484 3432
spec 3493 126 3494
= 3407 1
+ 126 3484
+ 1 277
= 3081 3498
spec 15 126 864
spec 3499 3484 3500
= 3407 3081
spec 3459 5 3460
refl 279
law 3504
subst 3502 278 3484 3503 3505
subst 3496 3497 3487 3501 3506
subst 3479 279 3487 3507 3481
subst 3409 3488 3485 3495 3508
subst 3486 3406 3485 3509 3481
+ 597 3484
+ 3377 3489
= 3512 1
+ 17 3497
+ 277 3489
+ 111 3515
= 3516 112
refl 3514
law 3518
subst 3517 3497 3487 3501 3519
+ 3377 1
+ 111 3081
= 3521 3522
spec 3451 126 3452
spec 3523 3484 3524
subst 3513 3514 3488 3520 3525
subst 3513 3488 3485 3495 3526
= 3398 3521
refl 598
law 3529
subst 3528 278 3484 3503 3530
subst 3405 3511 3485 3527 3531
subst 3405 3485 3406 3510 3532
subst 3405 3406 600 3483 3533
mp 601 3404 3534
intro 3535
mp 3402 3403 3536
intro 3537
mp 3396 864 3538
intro 3539
gen 3540
mp 284 864 3541
intro 3542
dne 3543
mp 3386 864 3544
intro 3545
gen 3546
mp 287 864 3547
intro 3548
dne 3549
intro 3550
gen 3551
gen 3552
gen 3553
gen 3554
mp 617 3376 3555
intro 3556
= 3407 732
imp 3558 83
all 3559
imp 3560 83
spec 2468 5 864
spec 3559 1 864
= 3406 3410
+ 1 3407
+ 1 1457
= 3565 3566
= 3407 1457
imp 3567 3568
* 1523 111
+ 728 3570
+ 1 3571
= 3572 13
= 3571 5
imp 3573 3574
all 3575
spec 46 279 864
spec 3576 281 3577
spec 3569 17 3578
= 1 3411
subst 3580 3410 3414 3477 3475
subst 3417 3414 3410 3581 3465
subst 3405 600 3410 3582 864
= 1 3398
subst 3584 598 3485 3532 3530
subst 3409 3485 598 3585 3509
subst 3409 598 3410 3583 3586
mp 3564 3579 3587
mp 282 3563 3588
intro 3589
mp 3561 3562 3590
intro 3591
mp 2470 864 3592
intro 3593
gen 3594
mp 603 864 3595
intro 3596
dne 3597
mp 739 864 3598
intro 3599
gen 3600
mp 606 864 3601
intro 3602
dne 3603
intro 3604
gen 3605
gen 3606
gen 3607
gen 3608
mp 612 3557 3609
intro 3610
+ 147 1
= 3612 17
imp 3613 83
all 3614
imp 3615 83
= 112 147
imp 3617 83
all 3618
imp 3619 83
= 127 145
imp 3621 83
all 3622
imp 3623 83
= 146 5
imp 3625 83
all 3626
imp 3627 83
imp 3628 2854
imp 3624 3629
= 3081 17
imp 3631 83
all 3632
imp 3633 83
imp 107 3085
imp 3634 3635
all 3636
spec 124 17 864
spec 3637 70 3638
spec 3630 5 3639
= 127 311
imp 3641 83
all 3642
imp 3643 83
imp 342 3644
spec 591 17 864
spec 3645 1 3646
spec 2233 1 2234
spec 96 1 864
mp 96 3648 3649
subst 190 0 1 864 2002
mp 190 864 3651
intro 3652
mp 1312 3650 3653
mp 342 3647 3654
mp 3620 3640 3655
= 147 1
imp 3657 3628
spec 109 70 864
spec 3658 5 3659
mp 270 3660 864
mp 3616 3656 3661
intro 3662
mul0 17
law 3664
= 147 238
refl 70
law 3667
subst 3666 1 0 864 3668
subst 3657 2010 0 3665 3669
= 1 147
subst 3671 70 5 864 3668
subst 549 70 0 3670 3672
mp 411 864 3673
intro 3674
mp 191 3663 3675
mp 116 864 3676
intro 3677
gen 3678
mp 272 864 3679
intro 3680
dne 3681
intro 3682
intro 3683
gen 3684
gen 3685
mp 596 3611 3686
intro 3687
* 17 51
+ 3689 1
= 3690 69
imp 3691 83
all 3692
imp 3693 83
= 25 3689
imp 3695 83
all 3696
imp 3697 83
* 111 51
= 112 3699
imp 3700 83
all 3701
imp 3702 83
+ 3699 1
= 3704 5
imp 3705 83
all 3706
imp 3707 83
imp 3708 120
imp 3703 3709
* 5 51
spec 3020 3711 3021
spec 3710 59 3712
= 5 3711
imp 549 120
spec 109 5 864
spec 3715 3711 3716
= 1 3689
spec 53 5 864
refl 3711
law 3720
subst 3718 3711 5 3719 3721
mp 3714 3717 3722
mp 3698 3713 3723
= 25 17
imp 3725 83
all 3726
imp 3727 83
= 3704 147
imp 3729 83
all 3730
imp 3731 83
imp 342 3732
imp 3076 3733
= 146 311
imp 3735 83
all 3736
imp 3737 83
imp 107 3738
imp 3080 3739
all 3740
= 3081 111
imp 3742 83
all 3743
imp 3744 83
+ 2066 1
= 3746 147
imp 3747 83
all 3748
imp 3749 83
imp 107 3750
imp 3745 3751
all 3752
all 3753
spec 156 5 864
spec 3754 5 3755
spec 3741 51 3756
spec 3734 1 3757
spec 91 5 864
mp 3728 3758 3759
mp 342 3760 864
mp 3694 3724 3761
intro 3762
gen 3763
gen 3764
mp 592 3688 3765
intro 3766
= 3612 126
imp 3768 83
imp 474 3769
imp 3770 83
imp 3771 83
all 3772
imp 3773 83
imp 393 3774
imp 3775 83
imp 1653 3776
imp 3777 83
imp 3778 83
all 3779
= 373 277
imp 3781 83
imp 372 3782
imp 3783 83
imp 3784 83
all 3785
imp 3786 83
imp 417 3787
imp 3788 83
imp 493 3789
imp 3790 83
imp 3791 83
all 3792
imp 3793 83
spec 501 17 864
spec 3794 5 3795
= 312 1636
imp 3797 83
all 3798
imp 3799 83
imp 3800 83
all 3801
imp 3802 83
spec 3801 1 864
+ 111 2010
= 2801 3805
spec 576 0 864
= 261 1
+ 147 17
= 3809 1
* 111 0
+ 126 3811
= 1 3812
= 3812 1
= 3812 127
refl 3805
law 3816
subst 3815 2010 0 3665 3817
subst 3814 2749 111 2751 3818
subst 3813 3805 111 3819 3817
= 146 277
imp 3821 83
imp 542 3822
imp 3823 83
imp 3824 83
all 3825
imp 3826 83
imp 1677 3827
imp 3828 83
imp 1978 3829
imp 3830 83
imp 1672 1111
= 1678 277
imp 3833 83
all 3834
imp 3835 83
imp 3836 83
imp 474 3837
imp 3838 83
imp 1677 3839
imp 3840 83
imp 3832 3841
imp 3842 83
imp 3843 3768
imp 3831 3844
imp 692 411
= 3746 728
imp 3847 83
imp 1808 3848
imp 3849 83
imp 3850 83
all 3851
imp 3852 83
imp 698 3853
imp 3854 83
imp 3846 3855
imp 3856 83
imp 692 1510
= 716 728
imp 3859 83
all 3860
imp 3861 83
imp 3862 83
imp 542 3863
imp 3864 83
imp 698 3865
imp 3866 83
imp 3858 3867
imp 3868 83
imp 3869 544
imp 3857 3870
all 3871
= 476 1523
imp 3873 83
imp 474 3874
imp 3875 83
imp 3876 83
all 3877
imp 3878 83
imp 393 3879
imp 3880 83
imp 470 3881
imp 3882 83
= 1 728
imp 387 3884
= 394 1523
imp 3886 83
all 3887
imp 3888 83
imp 3889 83
imp 372 3890
imp 3891 83
imp 393 3892
imp 3893 83
imp 3885 3894
imp 3895 83
= 373 728
imp 3896 3897
imp 3883 3898
all 3899
all 3900
spec 572 111 864
spec 3901 17 3902
spec 3872 1 3903
spec 3845 5 3904
mp 3778 3905 864
mp 764 3906 864
subst 3810 111 3805 3820 3907
* 1 17
+ 3909 5
= 1 3809
= 3809 42
* 1 111
= 238 3913
spec 66 17 864
spec 3914 1 3915
refl 422
law 3917
subst 3912 70 3909 3916 3918
subst 3911 422 3910 3919 3918
+ 5 3909
spec 15 5 864
spec 2872 3909 3922
= 261 25
refl 2801
law 3925
subst 3924 70 3909 3916 3926
subst 3808 3921 3910 3923 3927
subst 3808 3910 422 3920 3928
subst 3808 422 3805 3908 3929
mp 3806 3807 3930
intro 3931
mp 578 3804 3932
intro 3933
mp 3803 864 3934
intro 3935
gen 3936
mp 3780 3796 3937
intro 3938
dne 3939
intro 3940
gen 3941
gen 3942
gen 3943
mp 585 3767 3944
intro 3945
imp 1672 387
+ 533 1
= 3948 277
imp 3949 83
imp 542 3950
imp 3951 83
imp 3952 83
all 3953
imp 3954 83
imp 1677 3955
imp 3956 83
imp 3947 3957
imp 3958 83
imp 3843 480
imp 3959 3960
imp 1677 3961
imp 3869 547
imp 3857 3963
imp 698 3964
all 3965
imp 3897 83
imp 372 3967
imp 3968 83
imp 3896 3969
imp 3883 3970
imp 393 3971
all 3972
all 3973
spec 566 111 864
spec 3974 17 3975
spec 3966 5 3976
spec 3962 1 3977
mp 393 3978 2285
mp 487 3979 864
mp 405 3980 864
mp 374 864 864
intro 3982
intro 3983
mp 376 3981 3984
intro 3985
dne 3986
mp 374 864 3987
intro 3988
+ 475 5
= 3990 1
spec 3 1 864
= 3990 13
= 475 1
= 475 3909
refl 69
law 3996
subst 3995 17 0 864 3997
subst 3994 675 0 2753 3998
refl 373
law 4000
subst 3993 69 0 3999 4001
subst 3991 2 1 3992 4002
subst 3991 1 111 2296 4003
mp 374 864 4004
intro 4005
mp 2037 3989 4006
intro 4007
dne 4008
intro 4009
intro 4010
gen 4011
gen 4012
gen 4013
gen 4014
mp 573 3946 4015
intro 4016
mp 484 864 864
intro 4018
intro 4019
mp 486 864 4020
intro 4021
dne 4022
mp 393 4023 864
= 3990 126
imp 4025 83
imp 1423 4026
imp 4027 83
* 277 126
+ 4029 1
= 4030 728
imp 4031 83
imp 1808 4032
imp 4033 83
= 5 17
imp 4035 83
imp 3205 4036
+ 533 5
= 4038 277
imp 4039 83
imp 702 4040
imp 4041 83
+ 4029 17
= 4043 728
imp 4044 83
imp 2332 4045
imp 4046 83
imp 2076 2128
imp 4047 4048
= 507 1523
imp 4050 83
all 4051
imp 4052 83
* 728 277
+ 4054 111
= 4055 1523
imp 4056 83
imp 4053 4057
imp 4058 83
= 277 5
imp 4060 3206
imp 4061 83
imp 2099 4062
imp 4059 4063
all 4064
* 1523 728
+ 4066 17
= 4067 1821
imp 4068 83
imp 2110 4069
imp 4070 83
= 728 5
imp 4072 550
imp 4073 83
imp 2125 4074
imp 4071 4075
all 4076
all 4077
spec 2157 111 2174
spec 4078 5 4079
spec 4065 1 4080
spec 4049 17 4081
mp 4042 4082 864
mp 2049 4083 864
mp 4035 864 864
intro 4085
intro 4086
mp 4037 4084 4087
intro 4088
dne 4089
subst 4034 5 17 4090 864
intro 4091
mp 2049 4092 2190
mp 538 864 4093
intro 4094
gen 4095
mp 2042 864 4096
intro 4097
dne 4098
intro 4099
mp 2043 4100 2204
intro 4101
mp 1423 4102 2212
intro 4103
mp 1677 2225 864
mp 2046 4104 4105
intro 4106
mp 477 864 864
intro 4108
intro 4109
mp 479 864 4110
intro 4111
dne 4112
mp 477 4107 4113
intro 4114
mp 474 864 864
intro 4116
intro 4117
mp 479 864 4118
intro 4119
dne 4120
mp 474 4115 4121
intro 4122
mp 480 4123 864
mp 4028 864 4124
intro 4125
gen 4126
mp 482 4024 4127
intro 4128
dne 4129
intro 4130
intro 4131
intro 4132
gen 4133
gen 4134
gen 4135
gen 4136
mp 567 4017 4137
intro 4138
= 277 192
imp 4140 83
all 4141
spec 343 126 864
spec 1560 126 1565
mp 1550 4144 1575
intro 2188
intro 4146
mp 537 864 4147
intro 4148
dne 4149
mp 532 4145 4150
mp 698 4143 4151
= 126 17
imp 548 83
imp 4153 4154
imp 4155 83
= 507 6
imp 4157 83
all 4158
imp 4159 83
* 192 126
+ 4161 111
= 4162 728
imp 4163 83
imp 4160 4164
imp 4165 83
* 192 17
+ 4167 5
= 4168 728
imp 4169 83
imp 172 4170
imp 4171 83
= 112 277
imp 4173 83
all 4174
imp 4175 83
= 3107 5
imp 4177 83
all 4178
imp 4179 83
= 8 728
imp 4181 83
all 4182
imp 4183 83
imp 4184 2100
imp 4180 4185
spec 213 126 864
spec 4186 17 4187
= 528 167
imp 4189 83
all 4190
imp 4191 83
* 6 111
+ 4193 17
= 4194 1523
+ 58 126
= 4196 1523
= 8 126
imp 4198 83
all 4199
imp 4200 83
imp 4197 4201
imp 4195 4202
imp 4192 4203
= 507 350
imp 4205 83
all 4206
imp 4207 83
* 167 5
+ 4209 111
= 4210 1821
* 167 1
+ 4212 277
= 4213 1821
imp 4214 203
imp 4211 4215
imp 4208 4216
all 4217
= 2061 506
imp 4219 83
all 4220
imp 4221 83
* 350 5
+ 4223 126
= 4224 2133
+ 355 17
= 4226 2133
imp 4227 203
imp 4225 4228
imp 4222 4229
all 4230
all 4231
= 514 2158
= 517 2158
imp 4234 203
imp 4233 4235
imp 512 4236
all 4237
all 4238
all 4239
v n11
= 514 4241
= 517 4241
imp 4243 203
imp 4242 4244
imp 512 4245
all 4246
all 4247
all 4248
all 4249
spec 526 728 864
spec 4250 1 4251
spec 4240 5 4252
spec 4232 111 4253
spec 4218 17 4254
spec 4204 126 4255
mp 172 4256 864
mp 4169 4257 864
mp 4163 4258 864
mp 3745 4188 4259
= 2061 167
imp 4261 83
all 4262
imp 4263 83
* 6 277
+ 4265 126
= 4266 1523
+ 58 17
= 4268 1523
imp 4269 4184
imp 4267 4270
imp 4264 4271
= 2084 350
imp 4273 83
all 4274
imp 4275 83
+ 4209 277
= 4277 1821
+ 4212 111
= 4279 1821
imp 4280 203
imp 4278 4281
imp 4276 4282
all 4283
s 1523
+ 4285 1
= 4286 506
imp 4287 83
all 4288
imp 4289 83
+ 4223 728
= 4291 2133
imp 4292 4228
imp 4290 4293
all 4294
all 4295
spec 4240 111 4252
spec 4296 5 4297
spec 4284 126 4298
spec 4272 17 4299
mp 4160 4300 864
mp 4163 4301 864
mp 4169 4302 864
mp 4176 4260 4303
mp 4153 864 4304
+ 4161 5
= 4162 4306
= 3440 42
imp 4308 4153
= 3498 13
imp 4310 4060
all 4311
spec 46 111 864
spec 4312 5 4313
spec 4309 4161 4314
= 4266 1
= 1523 1
= 4194 4268
refl 126
law 4319
subst 1510 126 17 4304 4320
refl 4168
law 4322
subst 4318 17 126 4321 4323
= 1 4194
subst 4325 4168 728 864 4323
subst 4317 4168 4306 4324 4326
subst 4316 728 4306 4327 864
mp 4307 4315 4328
mp 548 4305 4329
intro 4330
intro 4331
mp 4169 864 864
intro 4333
intro 4334
mp 4171 864 4335
intro 4336
dne 4337
mp 4169 4332 4338
intro 4339
mp 172 864 864
intro 4341
intro 4342
mp 4171 864 4343
intro 4344
dne 4345
mp 172 4340 4346
intro 4347
+ 3913 17
= 4349 1523
imp 4350 83
imp 2858 4351
imp 4352 83
subst 4353 277 192 864 864
mp 4172 4348 4354
intro 4355
mp 4163 864 864
intro 4357
intro 4358
mp 4165 864 4359
intro 4360
dne 4361
mp 4163 4356 4362
intro 4363
mp 4160 864 864
intro 4365
intro 4366
mp 4165 864 4367
intro 4368
dne 4369
mp 4160 4364 4370
intro 4371
= 2061 5
imp 4373 83
all 4374
imp 4375 83
+ 3413 126
= 4377 1523
imp 4378 83
imp 4376 4379
imp 4380 83
subst 4381 277 192 864 864
mp 4166 4372 4382
mp 4156 864 4383
intro 4384
gen 4385
mp 4142 4152 4386
intro 4387
dne 4388
intro 4389
intro 4390
gen 4391
gen 4392
gen 4393
gen 4394
gen 4395
gen 4396
mp 560 4139 4397
intro 4398
* 508 17
+ 4400 126
s 4401
+ 4402 1
= 4403 4401
imp 4404 83
all 4405
imp 4406 83
spec 180 514 864
* 508 5
+ 4409 111
+ 4410 1
= 4411 4401
imp 4412 83
all 4413
imp 4414 83
= 4403 4410
imp 4416 83
all 4417
imp 4418 83
* 2083 111
+ 4420 277
s 4421
+ 4422 1
* 2083 17
+ 4424 126
= 4423 4425
imp 4426 83
all 4427
imp 4428 83
+ 4425 1
= 4430 5
imp 4431 83
all 4432
imp 4433 83
= 4423 5
imp 4435 83
all 4436
imp 4437 83
imp 4434 4438
imp 4429 4439
* 4285 126
+ 4441 728
s 4442
+ 4443 1
= 4444 17
imp 4445 83
all 4446
imp 4447 83
= 4444 5
imp 4449 83
all 4450
imp 4451 83
imp 107 4452
imp 4448 4453
all 4454
s 514
spec 124 4456 864
spec 4455 517 4457
spec 4440 514 4458
+ 4400 508
+ 4460 1
= 4461 4410
imp 4462 83
all 4463
imp 4464 83
= 4403 4460
imp 4466 83
all 4467
imp 4468 83
+ 4420 2083
= 4423 4470
imp 4471 83
all 4472
imp 4473 83
+ 4470 1
= 4475 5
imp 4476 83
all 4477
imp 4478 83
imp 4479 4438
imp 4474 4480
+ 513 506
spec 4455 4482 4457
spec 4481 517 4483
+ 4400 506
+ 4485 1
= 4486 4460
imp 4487 83
all 4488
imp 4489 83
= 4403 4485
imp 4491 83
all 4492
imp 4493 83
+ 4420 508
= 4423 4495
imp 4496 83
all 4497
imp 4498 83
+ 4495 1
= 4500 5
imp 4501 83
all 4502
imp 4503 83
imp 4504 4438
imp 4499 4505
+ 513 350
spec 4455 4507 4457
spec 4506 4482 4508
= 4456 4507
= 4402 1
imp 4511 4438
spec 109 4456 864
spec 4512 4507 4513
= 1 4485
addS 513 111
law 4516
refl 4507
law 4518
subst 4515 4507 4456 4517 4519
mp 4510 4514 4520
mp 4494 4509 4521
+ 4400 1
= 4523 4400
imp 4524 83
all 4525
imp 4526 83
+ 4420 1
= 4528 4420
imp 4529 83
all 4530
imp 4531 83
+ 4420 5
= 4500 4533
imp 4534 83
all 4535
imp 4536 83
imp 4376 4537
imp 4532 4538
+ 4441 1
= 4540 4441
imp 4541 83
all 4542
imp 4543 83
+ 4441 17
+ 4545 1
+ 4441 5
= 4546 4547
imp 4548 83
all 4549
imp 4550 83
imp 107 4551
imp 4544 4552
all 4553
s 1821
* 4555 277
+ 4556 1
= 4557 111
imp 4558 83
all 4559
imp 4560 83
+ 4556 17
+ 4562 1
= 4563 134
imp 4564 83
all 4565
imp 4566 83
imp 107 4567
imp 4561 4568
all 4569
all 4570
spec 143 513 864
spec 4571 513 4572
spec 4554 350 4573
spec 4539 506 4574
spec 91 513 864
mp 4527 4575 4576
mp 512 4577 864
mp 4490 4522 4578
mp 4469 4484 4579
+ 4409 1
= 4581 4410
imp 4582 83
all 4583
imp 4584 83
= 4461 4409
imp 4586 83
all 4587
imp 4588 83
= 4475 4424
imp 4590 83
all 4591
imp 4592 83
+ 4424 1
= 4594 5
imp 4595 83
all 4596
imp 4597 83
imp 4598 4479
imp 4593 4599
+ 4441 4285
+ 4601 1
= 4602 17
imp 4603 83
all 4604
imp 4605 83
= 4602 5
imp 4607 83
all 4608
imp 4609 83
imp 107 4610
imp 4606 4611
all 4612
spec 124 4482 864
spec 4613 516 4614
spec 4600 517 4615
* 508 167
+ 4617 1
= 4618 4409
imp 4619 83
all 4620
imp 4621 83
= 4461 4617
imp 4623 83
all 4624
imp 4625 83
* 2083 350
= 4475 4627
imp 4628 83
all 4629
imp 4630 83
+ 4627 1
= 4632 5
imp 4633 83
all 4634
imp 4635 83
imp 4636 4479
imp 4631 4637
* 506 6
spec 4613 4639 4614
spec 4638 516 4640
= 4482 4639
= 4460 1
imp 4643 4479
spec 109 4482 864
spec 4644 4639 4645
= 1 4617
mulS 506 5
law 4648
refl 4639
law 4650
subst 4647 4639 4482 4649 4651
mp 4642 4646 4652
mp 4626 4641 4653
= 2061 508
imp 4655 83
all 4656
imp 4657 83
= 2084 2083
imp 4659 83
all 4660
imp 4661 83
* 2083 5
= 4632 4663
imp 4664 83
all 4665
imp 4666 83
imp 2858 4667
imp 4662 4668
= 4286 4285
imp 4670 83
all 4671
imp 4672 83
* 4285 17
+ 4674 1
* 4285 5
= 4675 4676
imp 4677 83
all 4678
imp 4679 83
imp 107 4680
imp 4673 4681
all 4682
+ 4555 1
= 4684 111
imp 4685 83
all 4686
imp 4687 83
* 4555 17
+ 4689 1
= 4690 147
imp 4691 83
all 4692
imp 4693 83
imp 107 4694
imp 4688 4695
all 4696
all 4697
spec 156 506 864
spec 4698 506 4699
spec 4683 6 4700
spec 4669 1 4701
spec 91 506 864
mp 4658 4702 4703
mp 185 4704 864
mp 4622 4654 4705
mp 4589 4616 4706
= 517 517
spec 4583 17 864
refl 517
law 4710
mp 4708 4709 4711
intro 4712
mp 4585 4707 4713
mp 4465 4580 4714
mp 4419 4459 4715
= 517 514
= 4410 1
imp 4718 4434
spec 109 517 864
spec 4719 514 4720
= 1 4401
refl 514
law 4723
subst 4722 514 277 864 4724
subst 4718 277 514 4725 864
mp 4717 4721 4726
mp 4415 4716 4727
mp 4407 4408 4728
intro 4729
imp 203 83
spec 504 1 864
spec 503 5 4732
mp 4731 4733 864
mp 185 4730 4734
intro 4735
dne 4736
intro 4737
intro 4738
intro 4739
gen 4740
gen 4741
gen 4742
gen 4743
gen 4744
gen 4745
mp 527 4399 4746
intro 4747
imp 443 83
spec 209 1 864
spec 208 5 4750
imp 2987 2823
spec 205 5 864
spec 4752 1 4753
mp 199 4754 864
mp 203 4751 4755
spec 3715 1 3716
subst 443 1 5 864 1337
mp 103 4757 4758
mp 107 864 4759
intro 4760
mp 4749 4756 4761
intro 4762
gen 4763
gen 4764
mp 505 4748 4765
intro 4766
= 373 126
imp 4768 83
imp 372 4769
imp 4770 83
imp 4771 83
all 4772
imp 4773 83
imp 4774 83
all 4775
imp 4776 83
imp 342 4777
spec 385 5 864
spec 4778 1 4779
mp 342 4780 3654
imp 3780 83
imp 547 83
all 4783
imp 4784 83
imp 1677 4785
imp 4786 83
imp 1673 4787
imp 4788 83
imp 4789 83
all 4790
imp 4791 83
spec 4790 5 864
imp 480 3959
imp 547 3857
all 4795
imp 3969 3883
all 4797
all 4798
spec 491 111 864
spec 4799 17 4800
spec 4796 5 4801
spec 4794 1 4802
mp 377 4803 864
mp 487 4793 4804
intro 4805
mp 4792 864 4806
intro 4807
gen 4808
mp 379 864 4809
intro 4810
dne 4811
mp 4782 864 4812
intro 4813
gen 4814
mp 382 4781 4815
intro 4816
dne 4817
mp 500 864 4818
intro 4819
imp 190 1951
+ 2006 1
= 4822 17
imp 4823 83
imp 421 4824
imp 4825 83
imp 4826 83
all 4827
imp 4828 83
imp 342 4829
imp 4830 83
imp 4821 4831
imp 4832 83
spec 498 0 864
mp 4821 864 2003
spec 1313 1 1314
mp 342 4836 864
mp 1311 4837 3213
intro 4838
dne 4839
intro 4840
mp 4830 4835 4841
intro 4842
mp 4833 4834 4843
intro 4844
mp 500 864 4845
intro 4846
mp 191 4820 4847
intro 4848
dne 4849
gen 4850
gen 4851
mp 502 4767 4852
intro 4853
spec 1313 17 1314
= 338 167
imp 4856 83
all 4857
imp 4858 83
imp 185 342
imp 4859 4860
spec 1563 192 1564
spec 4861 17 4862
spec 1571 1 1572
mp 96 4864 3649
mp 348 4863 4865
mp 372 864 864
intro 4867
intro 4868
mp 376 864 4869
intro 4870
dne 4871
mp 372 4866 4872
mp 393 4855 4873
refl 17
law 4875
subst 388 17 0 864 4876
mp 2278 4874 4877
intro 4878
dne 4879
intro 4880
mp 470 864 4881
spec 481 1 864
mp 377 4883 864
intro 4884
intro 4885
mp 484 4882 4886
intro 4887
intro 4888
gen 4889
gen 4890
gen 4891
gen 4892
mp 492 4854 4893
intro 4894
= 8 51
imp 4896 83
all 4897
imp 4898 83
spec 213 1 864
spec 212 51 4900
spec 440 1 864
spec 439 51 4902
mp 461 864 864
intro 4904
intro 4905
mp 463 864 4906
intro 4907
dne 4908
spec 348 51 864
mp 448 4909 4910
mp 452 864 864
intro 4912
intro 4913
mp 459 4911 4914
intro 4915
dne 4916
mp 452 4903 4917
mp 4899 4901 4918
mp 342 4919 3654
intro 4920
intro 4921
gen 4922
gen 4923
mp 469 4895 4924
intro 4925
+ 17 51
+ 4927 1
+ 5 51
= 4928 4929
imp 4930 83
all 4931
imp 4932 83
= 3449 18
imp 4934 83
all 4935
imp 4936 83
imp 4937 3017
all 4938
spec 165 5 864
spec 4939 1 4940
spec 163 51 4941
= 168 4929
imp 4943 83
all 4944
imp 4945 83
= 4928 167
imp 4947 83
all 4948
imp 4949 83
+ 111 51
+ 4951 1
= 4952 350
imp 4953 83
all 4954
imp 4955 83
= 4952 5
imp 4957 83
all 4958
imp 4959 83
imp 2858 4960
imp 4956 4961
+ 1 51
+ 126 51
+ 4964 1
= 4965 17
imp 4966 83
all 4967
imp 4968 83
= 4965 5
imp 4970 83
all 4971
imp 4972 83
imp 107 4973
imp 4969 4974
all 4975
spec 124 4929 864
spec 4976 6 4977
spec 4962 4963 4978
= 4929 6
= 4927 1
imp 4981 4960
spec 109 4929 864
spec 4982 6 4983
+ 51 5
= 1 167
= 167 1
spec 2872 51 3922
= 1 4927
s 3309
s 2738
= 4991 192
refl 4990
law 4993
subst 4992 3309 5 3312 4994
addS 5 0
law 4996
subst 4981 4990 6 4995 4997
refl 4929
law 4999
subst 4989 4929 6 4998 5000
subst 4987 4929 4985 4988 5001
refl 6
law 5003
subst 4986 6 4985 5002 5004
subst 4981 4985 6 5005 4988
mp 4980 4984 5006
mp 4950 4979 5007
= 7 4929
imp 5009 83
all 5010
imp 5011 83
imp 185 2858
imp 4192 5013
spec 2867 192 2868
spec 5014 4963 5015
mp 172 5016 864
= 192 4963
= 6 1
imp 5019 185
spec 109 192 864
spec 5020 4963 5021
= 1 4929
spec 15 1 864
spec 14 51 5024
refl 4963
law 5026
subst 5023 4963 338 5025 5027
= 4929 1
s 2016
= 4990 192
add0 1
law 5032
refl 5030
law 5034
subst 5031 2016 1 5033 5035
addS 1 0
law 5037
subst 5029 5030 192 5036 5038
subst 5023 4963 192 5039 5027
subst 5019 4963 338 5025 5040
subst 5019 338 4963 5028 5041
mp 5018 5022 5042
mp 5012 5017 5043
mp 4946 5008 5044
mp 4933 4942 5045
intro 5046
gen 5047
gen 5048
mp 441 4926 5049
intro 5050
imp 405 83
all 5052
imp 5053 83
imp 3843 83
all 5055
imp 5056 83
spec 5055 1 864
imp 480 3843
imp 547 3869
all 5060
imp 3969 3896
all 5062
all 5063
spec 409 111 864
spec 5064 17 5065
spec 5061 5 5066
spec 5059 1 5067
mp 377 5068 864
mp 405 5058 5069
intro 5070
mp 5057 864 5071
intro 5072
gen 5073
mp 379 864 5074
intro 5075
dne 5076
mp 5054 864 5077
intro 5078
gen 5079
mp 382 4781 5080
intro 5081
dne 5082
mp 436 864 5083
intro 5084
= 5 5
imp 190 5086
+ 59 17
= 5088 17
imp 5089 83
all 5090
imp 5091 83
imp 5092 83
imp 185 5093
imp 5094 83
imp 342 5095
imp 5096 83
imp 5087 5097
imp 5098 83
spec 434 5 864
intro 2718
mp 5087 864 5101
mp 5096 5102 4841
intro 5103
mp 5099 5100 5104
intro 5105
mp 436 864 5106
intro 5107
mp 191 5085 5108
intro 5109
dne 5110
gen 5111
gen 5112
mp 438 5051 5113
intro 5114
mp 389 864 4881
mp 372 864 4872
spec 396 5 864
mp 376 864 3984
intro 5119
dne 5120
mp 374 5118 5121
intro 5122
mp 398 5117 5123
intro 5124
intro 5125
mp 402 5116 5126
intro 5127
intro 5128
gen 5129
gen 5130
gen 5131
gen 5132
mp 410 5115 5133
intro 5134
spec 343 1 864
mp 342 5136 864
imp 3774 83
all 5138
imp 5139 83
imp 3787 83
all 5141
imp 5142 83
subst 412 5 192 864 2718
= 7 167
imp 5145 83
all 5146
imp 5147 83
+ 4212 5
= 5149 126
imp 5150 83
all 5151
imp 5152 83
imp 5153 83
imp 5148 5154
imp 5155 83
imp 5156 83
all 5157
spec 367 1 864
spec 366 17 5159
= 7 506
imp 5161 83
all 5162
imp 5163 83
+ 4223 1
= 5165 277
imp 5166 83
imp 5164 5167
imp 5168 83
imp 5169 83
all 5170
imp 5171 83
imp 5172 83
all 5173
imp 5174 83
= 7 508
imp 5176 83
all 5177
imp 5178 83
+ 513 1
= 5180 728
imp 5181 83
imp 5179 5182
imp 5183 83
imp 5184 83
all 5185
imp 5186 83
imp 5187 83
all 5188
imp 5189 83
spec 5188 1 864
= 168 350
imp 5192 83
all 5193
imp 5194 83
imp 5195 5151
imp 5196 83
spec 5170 5 864
mp 5195 864 864
mp 5150 5199 864
intro 5200
mp 5197 5198 5201
intro 5202
mp 5172 5191 5203
intro 5204
mp 5190 864 5205
intro 5206
gen 5207
mp 5152 864 5208
intro 5209
dne 5210
intro 5211
mp 5153 864 864
intro 5213
intro 5214
mp 5155 864 5215
intro 5216
dne 5217
mp 5153 5212 5218
intro 5219
mp 5148 864 864
intro 5221
intro 5222
mp 5155 864 5223
intro 5224
dne 5225
mp 5148 5220 5226
intro 5227
mp 5156 5228 864
mp 5175 864 5229
intro 5230
gen 5231
mp 5158 5160 5232
intro 5233
dne 5234
subst 5143 192 5 5144 5235
mp 5140 864 5236
intro 5237
gen 5238
mp 195 5137 5239
intro 5240
dne 5241
intro 5242
gen 5243
gen 5244
mp 386 5135 5245
intro 5246
= 356 167
imp 5248 83
all 5249
imp 5250 83
imp 5251 83
imp 354 5252
imp 5253 83
imp 5254 83
all 5255
imp 5256 83
imp 366 5257
all 5258
= 5149 0
imp 5260 83
all 5261
imp 5262 83
imp 5263 83
imp 5148 5264
imp 5265 83
imp 5266 83
all 5267
imp 5268 83
ind 366
+ 58 0
= 5271 0
imp 5272 83
all 5273
imp 5274 83
imp 5275 83
imp 348 5276
imp 5277 83
spec 5267 0 864
spec 348 1 864
mp 348 864 5280
* 192 0
+ 5282 0
= 5283 0
spec 5273 0 864
* 6 0
+ 5286 0
= 5287 1
mul0 192
law 5289
add0 5282
law 5291
subst 5288 5282 0 5290 5292
mp 5284 5285 5293
intro 5294
mp 5275 5281 5295
intro 5296
mp 5278 5279 5297
intro 5298
mp 5269 5270 5299
+ 516 5
= 5301 350
imp 5302 83
all 5303
imp 5304 83
imp 5305 83
imp 5164 5306
imp 5307 83
imp 5308 83
all 5309
imp 5310 83
mp 360 864 864
intro 5312
intro 5313
mp 362 864 5314
intro 5315
dne 5316
* 508 1
+ 5318 5
= 5319 506
imp 5320 83
all 5321
imp 5322 83
imp 5323 83
imp 5179 5324
imp 5325 83
imp 5326 83
all 5327
imp 5328 83
= 6 350
imp 5330 83
s 167
+ 5332 1
= 5333 506
imp 5334 83
all 5335
imp 5336 83
+ 516 167
= 5338 350
imp 5339 83
all 5340
imp 5341 83
imp 5342 83
imp 5337 5343
imp 5344 83
spec 5327 6 864
= 168 506
imp 5347 83
all 5348
imp 5349 83
imp 4987 83
s 350
+ 5352 1
= 5353 5
imp 5354 83
all 5355
imp 5356 83
imp 5351 5357
imp 2858 5358
spec 209 6 864
spec 5359 350 5360
mp 5350 5361 864
mp 5331 5362 864
mp 5337 864 5363
+ 355 6
= 5365 167
spec 5340 1 864
+ 513 167
= 5368 1
s 356
+ 513 17
s 5371
= 5372 192
refl 5370
law 5374
subst 5373 356 17 864 5375
addS 355 5
law 5377
subst 5369 5370 167 5376 5378
mp 5366 5367 5379
intro 5380
mp 5342 5364 5381
intro 5382
mp 5345 5346 5383
intro 5384
mp 5329 864 5385
intro 5386
+ 516 0
= 5388 350
imp 5389 83
all 5390
imp 5391 83
imp 5392 83
imp 1554 5393
imp 5394 83
spec 5327 0 864
spec 348 111 864
mp 1554 864 5397
* 350 192
+ 5399 0
= 5400 167
spec 5390 192 864
+ 4639 0
= 5403 1
+ 355 350
= 4482 1
+ 64 1
+ 64 167
= 5407 5408
= 1 506
subst 4986 6 350 864 5004
refl 350
law 5412
subst 5410 350 6 5411 5413
+ 58 6
refl 5415
law 5416
subst 5409 6 350 5414 5417
subst 5406 5365 167 5379 5418
mulS 350 1
law 5420
add0 5399
law 5422
subst 5404 5399 5405 5421 5423
subst 5404 5405 167 5419 5424
mp 5401 5402 5425
intro 5426
mp 5392 5398 5427
intro 5428
mp 5395 5396 5429
intro 5430
mp 5329 864 5431
intro 5432
mp 5331 5387 5433
intro 5434
dne 5435
mp 5329 864 5436
intro 5437
gen 5438
mp 359 5317 5439
intro 5440
dne 5441
intro 5442
mp 354 864 864
intro 5444
intro 5445
mp 362 864 5446
intro 5447
dne 5448
mp 354 5443 5449
mp 5311 864 5450
intro 5451
gen 5452
mp 365 864 5453
intro 5454
dne 5455
intro 5456
gen 5457
mp 5259 5300 5458
gen 5459
mp 368 5247 5460
intro 5461
gen 4865
mp 349 5462 5463
intro 5464
spec 197 1 864
mp 191 5466 4839
intro 5467
gen 5468
mp 344 5465 5469
intro 5470
= 312 1604
imp 5472 83
all 5473
imp 5474 83
imp 5475 83
all 5476
imp 5477 83
+ 17 3811
= 5479 262
imp 5480 83
all 5481
imp 5482 83
spec 5476 0 864
= 2800 1355
spec 5481 1 864
= 5479 1
+ 0 147
= 1 5488
= 5488 1
+ 0 3909
spec 3 3909 864
= 5488 2
refl 1355
law 5494
subst 5493 70 3909 3916 5495
subst 5490 5491 3909 5492 5496
subst 5489 1355 3909 5497 5495
subst 3657 3909 1355 5498 3916
subst 549 70 1355 5499 3672
= 5479 25
refl 2800
law 5502
subst 5501 2010 0 3665 5503
subst 5487 3309 5 3312 5504
subst 5487 5 1355 5500 5505
mp 5485 5486 5506
intro 5507
mp 5483 5484 5508
intro 5509
mp 5478 864 5510
intro 5511
gen 5512
mp 272 864 5513
intro 5514
dne 5515
intro 5516
gen 5517
gen 5518
mp 337 5471 5519
intro 5520
= 289 2895
imp 5522 83
all 5523
imp 5524 83
imp 5525 83
all 5526
imp 5527 83
= 1457 2359
imp 5529 83
all 5530
imp 5531 83
imp 5532 83
all 5533
imp 5534 83
spec 5533 1 864
= 314 312
spec 5523 5 864
+ 126 2066
= 1 5539
refl 312
law 5541
subst 5540 312 314 864 5542
mp 5537 5538 5543
intro 5544
mp 5525 5536 5545
intro 5546
mp 5535 864 5547
intro 5548
gen 5549
mp 317 864 5550
intro 5551
dne 5552
mp 5528 864 5553
intro 5554
gen 5555
mp 320 864 5556
intro 5557
dne 5558
intro 5559
gen 5560
gen 5561
gen 5562
mp 334 5521 5563
intro 5564
= 2471 1825
imp 5566 83
all 5567
imp 5568 83
imp 5569 83
all 5570
+ 277 1883
= 2481 5572
imp 5573 83
all 5574
imp 5575 83
imp 5576 83
all 5577
imp 5578 83
+ 1821 2403
+ 728 2405
= 5580 5581
imp 5582 83
all 5583
imp 5584 83
imp 5585 83
all 5586
imp 5587 83
* 1821 132
+ 1523 5589
= 5590 5572
imp 5591 83
all 5592
imp 5593 83
spec 5586 134 864
* 1523 134
+ 728 5596
* 1523 25
+ 126 5598
= 5597 5599
spec 5592 25 864
= 5590 1
+ 3571 1822
* 1821 126
+ 1523 5604
* 1821 17
+ 5605 5606
= 5607 1
* 1523 17
+ 277 5609
+ 5610 1822
+ 728 2138
+ 5612 5606
= 5613 1
+ 2471 5609
+ 728 5606
+ 5616 2138
= 5617 1
+ 1825 5609
+ 1882 2138
= 5620 1
* 1 1523
* 17 1523
+ 5623 126
+ 5622 5624
* 1821 134
+ 277 5626
= 1 5627
= 5627 1
+ 5622 5623
+ 126 5630
* 5 1821
* 111 1821
+ 5632 5633
+ 277 5634
= 5635 1
+ 126 5623
+ 5622 5637
+ 277 5633
+ 5632 5639
+ 5632 1
= 5640 5641
spec 3499 5623 3500
refl 5638
law 5644
subst 5642 5637 5624 5643 5645
+ 277 5641
+ 5632 3081
= 5647 5648
+ 728 8
+ 5 3107
= 5650 5651
all 5652
spec 34 126 864
spec 5653 5622 5654
spec 5649 5623 5655
subst 5636 5638 5625 5646 5656
= 5627 3081
= 5626 1
* 1523 42
* 1821 645
= 5661 1
+ 1824 5609
+ 1881 2138
= 5664 1
+ 5622 5609
+ 5632 2138
= 5667 5641
* 1 1821
= 1883 5669
spec 66 1523 864
spec 5670 17 5671
refl 5666
law 5673
subst 5668 5609 5623 5672 5674
+ 1 2138
= 5664 5676
spec 5670 1 5671
refl 5663
law 5679
subst 5677 1824 5622 5678 5680
subst 5665 5666 5630 5675 5681
* 1821 8
+ 1881 1883
= 5683 5684
* 2133 8
+ 2403 2405
= 5686 5687
all 5688
spec 74 1523 864
spec 5689 1 5690
spec 5685 17 5691
subst 5662 5663 5630 5682 5692
= 5626 1883
refl 5598
law 5695
subst 5694 25 42 2877 5696
subst 5659 5660 5630 5693 5697
refl 5599
law 5699
subst 5658 5598 5630 5698 5700
subst 5629 5631 5625 5657 5701
subst 5628 5599 5625 5702 5700
+ 5622 126
+ 5704 5623
+ 5632 277
+ 5706 5633
= 5707 1
+ 5706 1
= 5709 5648
* 17 2133
+ 5711 5
+ 5712 1
+ 5711 8
= 5713 5714
all 5715
spec 23 5622 864
spec 5716 126 5717
spec 5710 5623 5718
subst 5708 5638 5625 5646 5719
+ 5704 5609
+ 5706 2138
= 5722 5709
refl 5721
law 5724
subst 5723 5609 5623 5672 5725
= 5620 5676
= 1882 1
+ 126 5622
spec 3499 5622 3500
= 1882 3081
refl 1825
law 5732
subst 5731 1824 5622 5678 5733
subst 5728 5729 5704 5730 5734
refl 5619
law 5736
subst 5727 1825 5704 5735 5737
subst 5621 5721 5705 5726 5738
subst 5621 5705 5625 5720 5739
subst 5621 5625 5599 5703 5740
= 5617 5676
refl 5615
law 5743
subst 5742 2471 1825 864 5744
subst 5618 5619 5599 5741 5745
* 5 1523
+ 5623 277
+ 5747 5748
= 1 5617
+ 5747 277
+ 5751 5623
* 17 1821
+ 5753 728
+ 5754 5633
= 5755 1
+ 277 5623
+ 5747 5757
+ 728 5633
+ 5753 5759
+ 5753 1
= 5760 5761
+ 1 728
= 3107 5763
spec 15 277 864
spec 5764 5623 5765
refl 5758
law 5767
subst 5762 5757 5748 5766 5768
+ 5754 1
+ 5753 3107
= 5770 5771
* 111 2133
+ 5773 5
+ 5774 1
+ 5773 8
= 5775 5776
all 5777
spec 23 5747 864
spec 5778 277 5779
spec 5772 5623 5780
subst 5756 5758 5749 5769 5781
+ 5751 5609
+ 5754 2138
= 5784 5770
refl 5783
law 5786
subst 5785 5609 5623 5672 5787
= 5616 1
+ 277 5747
spec 5764 5747 5765
= 5616 3107
spec 5670 5 5671
refl 2471
law 5794
subst 5792 1822 5747 5793 5795
subst 5789 5790 5751 5791 5796
subst 5742 2471 5751 5797 5744
subst 5618 5783 5752 5788 5798
subst 5618 5752 5749 5782 5799
subst 5750 5615 5749 5800 5744
+ 5748 5747
+ 5633 728
+ 5803 5753
= 5804 1
+ 5623 5751
+ 5633 5761
+ 5633 1
+ 5753 5808
= 5807 5809
* 126 2133
+ 5811 8
+ 5811 1
+ 5 5813
= 5812 5814
all 5815
spec 34 5623 864
spec 5816 5747 5817
spec 5810 277 5818
+ 5623 5790
+ 728 5753
+ 5633 5821
= 5822 5808
refl 5820
law 5824
subst 5823 5790 5751 5791 5825
+ 5803 1
+ 5633 3107
= 5827 5828
+ 5811 5
+ 5830 1
= 5831 5812
all 5832
spec 23 5623 864
spec 5833 277 5834
spec 5829 5747 5835
subst 5805 5820 5806 5826 5836
subst 5805 5806 5749 5819 5837
+ 5748 1822
+ 5803 5606
= 5840 5827
refl 5839
law 5842
subst 5841 1822 5747 5793 5843
+ 1 5606
= 5613 5845
= 5612 1
= 5612 3107
refl 5610
law 5849
subst 5848 5609 5623 5672 5850
subst 5847 5757 5748 5766 5851
refl 5611
law 5853
subst 5846 5610 5748 5852 5854
subst 5614 5839 5802 5844 5855
subst 5614 5802 5749 5838 5856
subst 5614 5749 5615 5801 5857
subst 5614 5615 5599 5746 5858
= 5607 5845
refl 5603
law 5861
subst 5860 3571 5610 864 5862
subst 5608 5611 5599 5859 5863
* 111 1523
+ 5865 728
+ 5747 5866
= 1 5607
+ 5866 5747
* 126 1821
+ 5870 1523
+ 5871 5753
= 5872 1
+ 5747 728
+ 5865 5874
+ 5870 5761
+ 5870 1
+ 5753 5877
= 5876 5878
* 277 2133
+ 5880 8
+ 5880 1
+ 5 5882
= 5881 5883
all 5884
spec 34 5865 864
spec 5885 5747 5886
spec 5879 728 5887
+ 728 5747
+ 5865 5889
+ 1523 5753
+ 5870 5891
= 5892 5877
+ 1523 1
+ 1 1523
= 5894 5895
spec 15 728 864
spec 5896 5747 5897
refl 5890
law 5899
subst 5893 5889 5874 5898 5900
+ 5871 1
+ 5870 5894
= 5902 5903
+ 5880 5
+ 5905 1
= 5906 5881
all 5907
spec 23 5865 864
spec 5908 728 5909
spec 5904 5747 5910
subst 5873 5890 5875 5901 5911
subst 5873 5875 5867 5888 5912
+ 5866 1822
+ 5871 5606
= 5915 5902
refl 5914
law 5917
subst 5916 1822 5747 5793 5918
= 5605 1
+ 728 5865
spec 5896 5865 5897
= 5605 5894
spec 5670 111 5671
refl 3571
law 5925
subst 5923 3570 5865 5924 5926
subst 5920 5921 5866 5922 5927
subst 5860 3571 5866 5928 5862
subst 5608 5914 5869 5919 5929
subst 5608 5869 5867 5913 5930
subst 5868 5603 5867 5931 5862
+ 5747 5865
+ 728 5933
+ 5753 5870
+ 1523 5935
= 5936 1
+ 5747 5921
+ 1523 5870
+ 5753 5939
= 5940 5761
refl 5938
law 5942
subst 5941 5921 5866 5922 5943
+ 1523 5761
+ 5753 5894
= 5945 5946
+ 1821 8
+ 1821 1
+ 5 5949
= 5948 5950
all 5951
spec 34 728 864
spec 5952 5747 5953
spec 5947 5865 5954
subst 5937 5938 5867 5944 5955
= 5590 5894
= 5589 1
* 1523 645
* 1821 597
= 5960 1
+ 1822 3570
+ 5606 5604
= 5963 1
+ 5747 3570
+ 5753 5604
= 5966 5761
refl 5965
law 5968
subst 5967 3570 5865 5924 5969
+ 1 5604
= 5963 5971
refl 5962
law 5973
subst 5972 1822 5747 5793 5974
subst 5964 5965 5933 5970 5975
* 1821 25
+ 5606 1883
= 5977 5978
spec 5689 5 5690
spec 5979 111 5980
subst 5961 5962 5933 5976 5981
= 5589 1883
spec 3441 5 3442
refl 5596
law 5985
subst 5983 134 645 5984 5986
subst 5958 5959 5933 5982 5987
refl 5597
law 5989
subst 5957 5596 5933 5988 5990
subst 5602 5934 5867 5956 5991
subst 5602 5867 5603 5932 5992
subst 5602 5603 5599 5864 5993
mp 5600 5601 5994
intro 5995
mp 5594 5595 5996
intro 5997
mp 5588 864 5998
intro 5999
gen 6000
mp 5568 864 6001
intro 6002
dne 6003
mp 5579 864 6004
intro 6005
gen 6006
mp 5571 864 6007
intro 6008
dne 6009
mp 2700 864 6010
intro 6011
gen 6012
mp 284 864 6013
intro 6014
dne 6015
mp 2693 864 6016
intro 6017
gen 6018
mp 287 864 6019
intro 6020
dne 6021
intro 6022
intro 6023
gen 6024
gen 6025
gen 6026
gen 6027
mp 310 5565 6028
intro 6029
= 313 111
imp 6031 83
all 6032
imp 6033 83
+ 111 145
= 313 6035
imp 6036 83
all 6037
imp 6038 83
= 313 145
imp 6040 83
all 6041
imp 6042 83
= 280 3086
imp 6044 83
all 6045
imp 6046 83
= 280 126
imp 6048 83
all 6049
imp 6050 83
imp 6047 6051
imp 3131 6052
= 731 18
imp 6054 83
all 6055
imp 6056 83
= 731 17
imp 6058 83
all 6059
imp 6060 83
imp 6057 6061
imp 3172 6062
all 6063
spec 259 111 864
spec 6064 17 6065
spec 6053 147 6066
= 147 147
spec 6041 5 864
refl 147
law 6070
mp 6068 6069 6071
intro 6072
mp 6043 6067 6073
= 238 261
spec 6037 1 864
= 311 1
= 1 6035
refl 261
law 6079
subst 6078 261 262 864 6080
+ 0 311
= 1 6082
= 6082 1
+ 0 3913
spec 3 3913 864
= 6082 2
* 1 126
= 313 6088
spec 66 111 864
spec 6089 1 6090
refl 262
law 6092
subst 6087 238 3913 6091 6093
subst 6084 6085 3913 6086 6094
subst 6083 262 3913 6095 6093
subst 6077 3913 262 6096 6091
subst 6077 262 261 6081 6097
mp 6075 6076 6098
intro 6099
mp 6039 6074 6100
mp 6034 864 6101
intro 6102
gen 6103
mp 265 864 6104
intro 6105
dne 6106
mp 242 864 6107
intro 6108
gen 6109
mp 268 864 6110
intro 6111
dne 6112
intro 6113
gen 6114
gen 6115
mp 276 6030 6116
intro 6117
= 238 2924
imp 6119 83
all 6120
imp 6121 83
= 313 17
imp 6123 83
all 6124
imp 6125 83
= 313 18
imp 6127 83
all 6128
imp 6129 83
imp 6130 1922
imp 6126 6131
= 280 17
imp 6133 83
all 6134
imp 6135 83
= 280 18
imp 6137 83
all 6138
imp 6139 83
imp 6140 3131
imp 6136 6141
all 6142
spec 254 17 864
spec 6143 1 6144
spec 6132 5 6145
mp 250 6146 864
spec 2872 1 3922
subst 1922 8 13 6148 864
mp 6122 6147 6149
intro 6150
intro 6151
gen 6152
gen 6153
gen 6154
mp 260 6118 6155
intro 6156
= 313 618
imp 6158 83
all 6159
= 280 111
imp 6161 83
all 6162
imp 6163 83
+ 3300 1
= 6165 126
imp 6166 83
all 6167
imp 6168 83
spec 86 126 864
subst 3172 0 17 4877 6170
intro 6171
= 112 0
imp 6173 83
all 6174
imp 6175 83
spec 236 17 864
+ 0 126
= 3028 6178
imp 6179 83
all 6180
imp 6181 83
+ 0 5
= 3449 6183
imp 6184 83
all 6185
imp 6186 83
= 127 0
imp 6188 83
all 6189
imp 6190 83
imp 6187 6191
+ 3099 1
= 6193 18
imp 6194 83
all 6195
imp 6196 83
imp 6197 3634
all 6198
spec 165 17 864
spec 6199 0 6200
spec 6192 111 6201
= 6165 6178
imp 6203 83
all 6204
imp 6205 83
= 3028 3300
imp 6207 83
all 6208
imp 6209 83
+ 277 126
= 3042 6211
imp 6212 83
all 6213
imp 6214 83
+ 6211 1
= 6216 5
imp 6217 83
all 6218
imp 6219 83
imp 6220 3054
imp 6215 6221
+ 0 111
spec 3069 618 3070
spec 6222 6223 6224
= 599 618
= 3027 1
imp 6227 3054
spec 109 599 864
spec 6228 618 6229
= 1 3300
spec 3441 17 3442
refl 618
law 6233
subst 6231 618 599 6232 6234
mp 6226 6230 6235
mp 6210 6225 6236
= 127 6178
imp 6238 83
all 6239
imp 6240 83
= 6216 277
imp 6242 83
all 6243
imp 6244 83
imp 3085 6220
imp 6245 6246
+ 728 277
+ 6248 1
= 6249 17
imp 6250 83
all 6251
imp 6252 83
= 6249 5
imp 6254 83
all 6255
imp 6256 83
imp 107 6257
imp 6253 6258
all 6259
spec 124 618 864
spec 6260 111 6261
spec 6247 6223 6262
mp 6169 6263 864
= 111 6223
imp 2077 3085
spec 109 111 864
spec 6266 6223 6267
= 1 6178
spec 3 111 864
refl 6223
law 6271
subst 6269 6223 111 6270 6272
mp 6265 6268 6273
mp 6241 6264 6274
mp 6206 6237 6275
mp 6182 6202 6276
mp 6176 6177 6277
mp 387 6172 6278
intro 6279
= 2072 126
imp 6281 83
all 6282
imp 6283 83
= 6165 278
imp 6285 83
all 6286
imp 6287 83
= 6216 3397
imp 6289 83
all 6290
imp 6291 83
+ 3397 1
= 6293 5
imp 6294 83
all 6295
imp 6296 83
imp 6297 6220
imp 6292 6298
spec 6260 313 6261
spec 6299 111 6300
= 618 313
= 3300 1
imp 6303 6220
spec 109 618 864
spec 6304 313 6305
= 1 278
refl 313
law 6308
subst 6307 313 618 864 6309
mp 6302 6306 6310
mp 6288 6301 6311
= 3746 126
imp 6313 83
all 6314
imp 6315 83
= 2072 2066
imp 6317 83
all 6318
imp 6319 83
= 6293 2089
imp 6321 83
all 6322
imp 6323 83
+ 2089 1
= 6325 5
imp 6326 83
all 6327
imp 6328 83
imp 6329 6297
imp 6324 6330
+ 3570 1
= 6332 17
imp 6333 83
all 6334
imp 6335 83
= 6332 5
imp 6337 83
all 6338
imp 6339 83
imp 107 6340
imp 6336 6341
all 6342
spec 124 313 864
spec 6343 311 6344
spec 6331 111 6345
= 3107 728
imp 6347 83
all 6348
imp 6349 83
= 6293 729
imp 6351 83
all 6352
imp 6353 83
imp 107 6354
imp 6350 6355
= 5894 1523
imp 6357 83
all 6358
imp 6359 83
+ 5609 1
= 6361 1822
imp 6362 83
all 6363
imp 6364 83
imp 107 6365
imp 6360 6366
all 6367
= 5949 111
imp 6369 83
all 6370
imp 6371 83
+ 5606 1
= 6373 147
imp 6374 83
all 6375
imp 6376 83
imp 107 6377
imp 6372 6378
all 6379
all 6380
spec 156 126 864
spec 6381 126 6382
spec 6368 1 6383
spec 6356 5 6384
spec 91 126 864
mp 3096 6385 6386
mp 203 6387 4755
mp 6320 6346 6388
= 311 111
= 2066 1
imp 6391 6329
spec 109 311 864
spec 6392 111 6393
mp 6390 6394 864
mp 6316 6389 6395
mp 6284 6312 6396
mp 6169 6280 6397
mp 6164 864 6398
intro 6399
= 731 126
imp 6401 83
all 6402
imp 6403 83
spec 6402 1 864
= 2895 3300
+ 1 729
= 6407 3440
= 729 126
imp 6408 6409
+ 1 5609
= 6411 13
= 5609 5
imp 6412 6413
all 6414
spec 46 280 864
spec 6415 111 6416
spec 6410 126 6417
= 730 1
+ 2066 280
+ 2089 729
= 6421 1
* 277 25
* 728 134
= 6424 1
= 6424 731
refl 6423
law 6427
subst 6426 25 5 864 6428
subst 6425 278 3300 864 6429
= 1 6424
* 728 112
+ 2089 731
= 6432 6433
* 1523 8
+ 1822 1824
= 6435 6436
all 6437
spec 74 277 864
spec 6438 17 6439
spec 6434 1 6440
subst 6431 6423 6420 6441 6428
subst 6422 6423 3300 6430 6442
= 730 6407
= 1 2089
refl 2066
law 6446
subst 6445 2066 126 864 6447
refl 2895
law 6449
subst 6444 126 2066 6448 6450
subst 6419 6420 3300 6443 6451
mp 6406 6418 6452
mp 6161 6405 6453
intro 6454
mp 6404 864 6455
intro 6456
gen 6457
mp 106 864 6458
intro 6459
dne 6460
mp 6164 864 6461
intro 6462
mp 199 6400 6463
intro 6464
dne 6465
mp 6164 864 6466
intro 6467
gen 6468
mp 6160 864 6469
intro 6470
dne 6471
mp 6126 864 6472
intro 6473
gen 6474
mp 241 864 6475
intro 6476
dne 6477
intro 6478
intro 6479
gen 6480
gen 6481
gen 6482
mp 255 6157 6483
intro 6484
spec 212 0 4900
mp 235 6486 864
mp 96 6487 3649
intro 6488
gen 6489
mp 237 6485 6490
intro 6491
spec 948 1 864
= 852 1
subst 412 5 215 864 2718
* 1371 1
* 1371 5
= 6497 1
+ 55 55
* 51 5
+ 6500 6500
= 6501 1
+ 1 55
+ 5 6500
= 6504 8
spec 56 1 864
refl 6503
law 6507
subst 6505 55 1 6506 6508
+ 1 6500
= 6501 6510
refl 6499
law 6512
subst 6511 55 1 6506 6513
subst 6502 6503 215 6509 6514
= 6496 6499
* 4985 1
+ 55 59
= 6517 6518
all 6519
spec 80 51 864
spec 6520 51 6521
spec 6516 1 6522
subst 6498 6499 215 6515 6523
= 852 64
refl 221
law 6526
subst 6525 220 1371 1390 6527
subst 6494 6496 215 6524 6528
subst 6494 215 5 6495 6529
mp 222 6493 6530
intro 6531
mp 950 864 6532
intro 6533
gen 6534
mp 218 864 6535
intro 6536
dne 6537
intro 6538
mp 226 864 6539
spec 844 1 864
= 1 852
subst 6542 221 5 864 6527
subst 549 221 215 6529 6543
mp 216 6541 6544
intro 6545
mp 846 864 6546
intro 6547
gen 6548
mp 224 864 6549
intro 6550
dne 6551
intro 6552
mp 227 6540 6553
intro 6554
gen 6555
mp 231 6492 6556
intro 6557
spec 2867 1 2868
spec 2926 5 6559
imp 550 2858
imp 120 6561
spec 209 5 864
spec 6562 1 6563
mp 107 6564 864
mp 186 6565 864
mp 185 6560 6566
mp 203 6567 864
mp 2951 2952 6568
intro 6569
dne 6570
intro 6571
intro 6572
gen 6573
gen 6574
mp 214 6558 6575
intro 6576
mp 191 5466 864
= 507 111
imp 6579 83
all 6580
imp 6581 83
spec 6580 1 864
+ 506 5
= 6584 1
= 1 132
refl 134
law 6587
subst 6586 134 17 864 6588
subst 388 17 134 6589 4876
= 6584 127
+ 51 2874
+ 111 192
+ 126 6
= 1 6594
= 6594 1
+ 111 338
+ 126 4985
= 6598 1
+ 51 112
+ 51 3086
= 6601 338
spec 3441 1 3442
refl 6600
law 6604
subst 6602 112 2874 6603 6605
+ 126 338
+ 51 127
= 6607 6608
+ 277 8
+ 5 3081
= 6610 6611
all 6612
spec 34 111 864
spec 6613 51 6614
spec 6609 1 6615
subst 6599 6600 6592 6606 6616
= 6594 127
refl 6593
law 6619
subst 6618 192 338 5041 6620
subst 6596 6597 6592 6617 6621
subst 6595 6593 6592 6622 6620
+ 51 111
+ 6624 1
+ 51 126
+ 6626 5
= 6627 1
+ 6626 1
= 6629 6608
+ 4985 1
+ 51 8
= 6631 6632
all 6633
spec 23 51 864
spec 6634 111 6635
spec 6630 1 6636
subst 6628 6600 6592 6606 6637
= 6584 13
= 506 1
spec 3441 51 3442
= 1 4964
= 4964 1
s 2749
s 3344
= 6645 192
refl 6644
law 6647
subst 6646 2749 111 2751 6648
addS 111 0
law 6650
subst 6643 6644 350 6649 6651
refl 4951
law 6653
subst 6642 4951 350 6652 6654
subst 6640 4951 6624 6641 6655
refl 528
law 6657
subst 6639 350 6624 6656 6658
subst 6585 6625 6592 6638 6659
subst 6585 6592 6593 6623 6660
subst 6591 192 5 5144 6661
subst 6585 134 17 6590 6662
mp 1416 6583 6663
intro 6664
mp 6582 864 6665
intro 6666
gen 6667
mp 195 6578 6668
intro 6669
dne 6670
mp 1419 864 6671
intro 6672
= 111 112
subst 6674 0 1 3213 3219
subst 3205 25 5 864 6675
mp 37 864 6676
intro 6677
dne 6678
mp 1419 864 6679
intro 6680
mp 191 6673 6681
intro 6682
dne 6683
mp 1419 864 6684
intro 6685
gen 6686
mp 106 864 6687
intro 6688
dne 6689
intro 6690
intro 6691
gen 6692
gen 6693
mp 210 6577 6694
intro 6695
imp 185 83
= 8 167
imp 6698 83
all 6699
imp 6700 83
imp 6697 6701
all 6702
imp 205 6703
all 6704
imp 96 83
imp 6706 235
all 6707
ind 205
mp 96 864 3649
intro 6710
dne 6711
intro 6712
gen 6713
mp 6708 6709 6714
= 25 350
imp 6716 83
all 6717
imp 6718 83
= 8 506
imp 6720 83
all 6721
imp 6722 83
spec 174 1 864
spec 173 17 6724
imp 2854 83
imp 6726 4201
spec 6727 1 864
imp 2854 4160
spec 174 17 864
spec 6729 1 6730
mp 120 6731 864
subst 1558 192 5 5144 6732
mp 1419 864 6733
intro 6734
mp 2987 6728 6735
mp 2823 6725 6736
subst 6723 192 5 5144 6737
mp 6719 864 6738
intro 6739
gen 6740
mp 195 6578 6741
intro 6742
dne 6743
mp 6701 864 6744
intro 6745
= 8 350
imp 6747 83
all 6748
imp 6749 83
spec 96 6 864
subst 6750 0 1 3213 6751
mp 6701 864 6752
intro 6753
mp 191 6746 6754
intro 6755
dne 6756
intro 6757
gen 6758
intro 6759
gen 6760
mp 6705 6715 6761
mp 206 6696 6762
intro 6763
= 192 0
imp 6765 83
= 6 192
imp 6767 83
all 6768
imp 6769 83
imp 6766 6770
imp 197 6771
all 6772
imp 1951 83
= 0 192
imp 6775 83
all 6776
imp 6777 83
imp 6774 6778
ind 197
mp 1951 864 2002
intro 6781
dne 6782
intro 6783
mp 6779 6780 6784
= 192 192
spec 6768 1 864
refl 192
law 6788
mp 6786 6787 6789
intro 6790
intro 6791
intro 6792
gen 6793
mp 6773 6785 6794
mp 198 6764 6795
intro 6796
mp 185 6560 864
spec 109 1 864
spec 108 5 6799
mp 443 6800 2719
mp 203 6798 6801
mp 2951 2952 6802
intro 6803
intro 6804
gen 6805
gen 6806
mp 189 6797 6807
intro 6808
nz 1
law 6810
+ 5 192
= 6812 3309
+ 1 6
= 6814 2016
= 6 0
imp 6815 6816
+ 1 167
= 6818 13
= 167 5
imp 6819 6820
all 6821
spec 46 192 864
spec 6822 0 6823
spec 6817 5 6824
+ 17 6
= 6826 1
+ 167 5
= 6828 1
subst 6829 5 3309 3315 864
+ 51 13
= 1 6828
+ 51 17
+ 6833 5
= 6834 1
+ 51 18
= 6836 338
refl 6632
law 6838
subst 6837 8 13 6148 6839
+ 6833 1
+ 51 25
= 6841 6842
spec 6634 5 6635
spec 6843 1 6844
subst 6835 6632 6831 6840 6845
= 6828 13
refl 7
law 6848
subst 6847 6 4985 5002 6849
subst 6829 6631 6831 6846 6850
subst 6832 7 6831 6851 6849
+ 5 338
+ 17 4985
= 6854 1
+ 17 338
= 6856 6842
+ 111 8
+ 5 112
= 6858 6859
all 6860
spec 34 5 864
spec 6861 51 6862
spec 6857 1 6863
subst 6855 6632 6831 6840 6864
= 6826 25
refl 6812
law 6867
subst 6866 192 338 5041 6868
subst 6827 6853 6831 6865 6869
subst 6827 6831 7 6852 6870
subst 6827 7 3309 6830 6871
mp 6813 6825 6872
mp 6765 6811 6873
mp 83 864 6874
intro 6875
gen 6876
mp 178 864 6877
intro 6878
dne 6879
intro 6880
gen 6881
mp 181 6809 6882
intro 6883
spec 4190 1 864
+ 350 5
= 6886 192
subst 412 5 25 3191 2718
= 6886 1
+ 51 42
s 25
s 134
= 1 6892
= 6892 1
+ 42 51
+ 645 51
= 6896 1
+ 1 6833
= 6853 6632
spec 34 1 864
spec 33 51 6900
spec 6899 17 6901
+ 1 4927
+ 5 4951
= 6904 8
spec 2875 51 2876
refl 6903
law 6907
subst 6905 4927 6833 6906 6908
= 2953 6859
spec 23 1 864
spec 22 17 6911
spec 6910 51 6912
subst 6897 6903 6898 6909 6913
subst 6897 6898 6890 6902 6914
s 42
= 1 6896
+ 42 0
s 6918
+ 645 0
s 6920
= 6921 192
add0 42
law 6923
refl 6919
law 6925
subst 6922 6918 42 6924 6926
addS 42 0
law 6928
subst 6897 6919 6916 6927 6929
refl 6895
law 6931
subst 6917 6895 6916 6930 6932
= 6892 192
refl 6891
law 6935
subst 6934 25 42 2877 6936
subst 6894 6916 6895 6933 6937
subst 6894 6895 6890 6915 6938
subst 6893 6891 6890 6939 6936
+ 6624 5
= 6941 1
+ 51 134
= 6943 338
refl 6842
law 6945
subst 6944 25 42 2877 6946
= 6625 6600
spec 6634 17 6635
spec 6948 1 6949
subst 6942 6842 6890 6947 6950
= 6886 13
= 350 1
= 1 4951
= 4951 1
= 6644 192
refl 4991
law 6957
subst 6956 2738 17 2740 6958
addS 17 0
law 6960
subst 6955 4991 167 6959 6961
refl 4927
law 6963
subst 6954 4927 167 6962 6964
subst 6953 4927 6833 6906 6965
refl 168
law 6967
subst 6952 167 6833 6966 6968
subst 6889 6841 6890 6951 6969
subst 6889 6890 6891 6940 6970
subst 6887 25 5 6888 6971
mp 169 6885 6972
intro 6973
mp 4192 864 6974
intro 6975
gen 6976
mp 106 864 6977
intro 6978
dne 6979
intro 6980
gen 6981
gen 6982
mp 175 6884 6983
intro 6984
spec 129 1 864
+ 112 5
= 6987 18
= 3449 112
= 3086 111
imp 6989 6990
= 3098 8
= 3097 5
imp 6992 6993
all 6994
spec 40 112 864
spec 6995 17 6996
spec 6991 5 6997
+ 3086 17
= 6999 1
+ 1 645
+ 132 5
= 1 7002
= 7002 1
+ 597 5
= 7005 1
+ 5 2874
spec 6861 1 6862
spec 32 111 7008
+ 17 3086
= 7010 25
refl 6859
law 7012
subst 7011 112 2874 6603 7013
+ 17 127
= 2962 7015
= 158 6858
all 7017
spec 23 5 864
spec 7018 111 7019
spec 7016 1 7020
subst 7006 6859 7007 7014 7021
subst 7006 7007 7001 7009 7022
= 7002 13
refl 158
law 7025
subst 7024 134 645 5984 7026
subst 7004 2953 7001 7023 7027
subst 7003 158 7001 7028 7026
+ 2874 5
+ 2828 17
= 7031 1
+ 1 134
+ 5 132
= 7034 8
refl 7033
law 7036
subst 7035 134 645 5984 7037
+ 2828 1
= 7039 3429
spec 22 111 6911
spec 7040 5 7041
subst 7032 7033 7001 7038 7042
= 6999 42
refl 6987
law 7045
subst 7044 112 2874 6603 7046
subst 7000 7030 7001 7043 7047
subst 7000 7001 158 7029 7048
subst 7000 158 18 864 7049
mp 6988 6998 7050
mp 113 6986 7051
intro 7052
mp 131 864 7053
intro 7054
gen 7055
mp 161 864 7056
intro 7057
dne 7058
intro 7059
gen 7060
gen 7061
gen 7062
mp 166 6985 7063
intro 7064
* 277 111
+ 7066 1
= 7067 145
imp 7068 83
all 7069
imp 7070 83
* 728 126
+ 7072 1
= 7073 7066
imp 7074 83
all 7075
imp 7076 83
* 5 111
+ 7078 313
+ 7066 7079
= 7080 145
spec 7075 7079 864
* 17 126
+ 7083 64
+ 7072 7084
= 7085 3913
= 1 3112
refl 3099
law 7088
subst 7087 3099 126 864 7089
subst 1510 126 3099 7090 4320
* 3112 5
+ 7083 7092
+ 7072 7093
* 3112 1
= 7094 7095
= 1 3086
refl 112
law 7098
subst 7097 112 17 864 7099
subst 388 17 112 7100 4876
= 7094 1
* 111 277
+ 7078 7103
+ 3413 7104
+ 64 7105
* 3099 112
* 3112 3086
= 1 7108
= 7108 1
* 2835 2874
+ 17 728
* 7112 2828
= 7113 1
+ 64 7078
+ 3413 7103
+ 7115 7116
* 5 17
+ 7118 7083
* 126 728
+ 3419 7120
+ 7119 7121
= 7122 1
+ 7078 7116
+ 64 7124
+ 7083 7121
+ 7118 7126
+ 7118 1
= 7127 7128
+ 7083 3424
+ 7083 1
+ 3419 7131
= 7130 7132
+ 7103 8
+ 7103 1
+ 5 7135
= 7134 7136
all 7137
spec 34 7078 864
spec 7138 3413 7139
spec 7133 7103 7140
refl 7125
law 7142
subst 7129 7124 7105 7141 7143
+ 7119 1
+ 7118 7131
= 7145 7146
* 17 111
+ 7148 5
+ 7149 1
+ 7148 8
= 7150 7151
all 7152
spec 23 64 864
spec 7153 7078 7154
spec 7147 7116 7155
subst 7123 7125 7106 7144 7156
* 5 2874
* 277 2874
+ 7158 7159
* 17 2828
* 728 2828
+ 7161 7162
= 7163 1
+ 7115 7159
+ 7119 7162
= 7166 7145
= 7162 1
+ 280 7066
+ 729 7072
= 7170 1
+ 3413 7066
+ 3419 7072
= 7173 3424
spec 3459 111 3460
refl 7172
law 7176
subst 7174 7066 7103 7175 7177
+ 1 7072
= 7170 7179
refl 7169
law 7181
subst 7180 280 3413 3461 7182
subst 7171 7172 7116 7178 7183
* 728 8
+ 729 731
= 7185 7186
spec 6438 1 6439
spec 7187 111 7188
subst 7168 7169 7116 7184 7189
refl 7165
law 7191
subst 7167 7159 7116 7190 7192
+ 1 7162
= 7163 7194
= 7161 1
+ 59 7078
+ 69 7083
+ 1 7083
= 7198 7199
= 70 3909
spec 66 5 864
spec 7201 1 7202
refl 7197
law 7204
subst 7200 59 64 7203 7205
* 111 8
+ 147 238
= 7207 7208
all 7209
spec 74 5 864
spec 7210 1 7211
spec 72 111 7212
subst 7196 7197 7115 7206 7213
refl 7160
law 7215
subst 7195 7158 7115 7214 7216
subst 7164 7165 7117 7193 7217
* 7112 1
+ 70 731
= 7219 7220
* 134 1
+ 238 59
= 7222 7223
all 7224
spec 80 5 864
spec 7225 277 7226
spec 7221 2874 7227
subst 7114 7160 7117 7218 7228
subst 7114 7117 7106 7157 7229
* 2835 112
* 7112 3086
= 7232 7219
refl 7231
law 7234
subst 7233 112 2874 6603 7235
* 1 3086
= 7108 7237
spec 5764 5 5765
refl 7107
law 7240
subst 7238 3099 2835 7239 7241
subst 7110 7231 7111 7236 7242
subst 7110 7111 7106 7230 7243
subst 7109 7107 7106 7244 7241
+ 3413 7078
+ 64 7246
+ 7103 7247
+ 3419 7083
+ 7118 7249
+ 7120 7250
= 7251 1
+ 7103 7246
+ 64 7253
+ 7120 7249
+ 7118 7255
= 7256 7128
= 7255 1
+ 7103 7078
+ 3413 7259
+ 7120 7083
+ 3419 7261
= 7262 3424
+ 7120 1
+ 1 7120
= 7264 7265
spec 15 7103 864
spec 7266 7078 7267
refl 7260
law 7269
subst 7263 7259 7104 7268 7270
+ 7120 3424
+ 3419 7264
= 7272 7273
* 277 1523
+ 7275 8
+ 7275 1
+ 5 7277
= 7276 7278
all 7279
spec 34 7103 864
spec 7280 3413 7281
spec 7274 7078 7282
subst 7258 7260 7105 7271 7283
refl 7254
law 7285
subst 7257 7253 7105 7284 7286
+ 7120 7128
+ 7118 7264
= 7288 7289
spec 7280 64 7281
spec 7290 7246 7291
subst 7252 7254 7106 7287 7292
* 3099 1
+ 7078 7294
+ 7103 7295
+ 7120 7093
= 7297 7264
= 7093 1
+ 64 3413
+ 7078 7300
+ 7118 3419
+ 7083 7302
= 7303 1
+ 7078 3413
+ 64 7305
+ 7083 3419
+ 7118 7307
= 7308 7128
= 7131 7199
spec 15 7078 864
spec 7310 3413 7311
refl 7306
law 7313
subst 7309 7305 7246 7312 7314
+ 7083 7128
= 7316 7146
spec 7138 64 7139
spec 7317 3413 7318
subst 7304 7306 7247 7315 7319
= 7093 7131
= 7092 1
* 2835 1
* 7112 5
= 7324 1
+ 59 280
+ 69 729
= 7327 1
+ 64 280
+ 7118 729
= 7330 7128
refl 7329
law 7332
subst 7331 280 3413 3461 7333
= 7327 6407
refl 7326
law 7336
subst 7335 59 64 7203 7337
subst 7328 7329 7300 7334 7338
spec 7221 1 7227
subst 7325 7326 7300 7339 7340
= 7092 64
refl 7294
law 7343
subst 7342 3099 2835 7239 7344
subst 7322 7323 7300 7341 7345
refl 7295
law 7347
subst 7321 7294 7300 7346 7348
subst 7299 7301 7247 7320 7349
refl 7296
law 7351
subst 7298 7295 7247 7350 7352
+ 1 7093
= 7094 7354
+ 7066 7295
refl 7356
law 7357
subst 7355 7066 7103 7175 7358
subst 7102 7296 7248 7353 7359
subst 7102 7248 7106 7293 7360
subst 7102 7106 7107 7245 7361
subst 7096 112 17 7101 7362
subst 7086 3099 126 7091 7363
mp 7081 7082 7364
intro 7365
mp 7077 864 7366
intro 7367
gen 7368
mp 115 864 7369
intro 7370
dne 7371
mp 7071 864 7372
intro 7373
gen 7374
mp 130 864 7375
intro 7376
dne 7377
intro 7378
intro 7379
gen 7380
gen 7381
gen 7382
gen 7383
mp 157 7065 7384
intro 7385
+ 277 111
+ 7387 1
= 7388 132
imp 7389 83
all 7390
imp 7391 83
+ 728 126
+ 7393 1
= 7394 7387
imp 7395 83
all 7396
imp 7397 83
+ 7387 8
= 7399 132
spec 7396 8 864
+ 7393 18
= 7402 2874
= 7402 3113
= 7402 1
+ 5 3377
+ 1 7406
+ 3099 112
+ 3112 3086
= 1 7409
= 7409 1
+ 2835 2874
+ 7112 2828
= 7413 1
+ 1 3377
+ 5 7415
spec 32 3377 7008
+ 277 2874
+ 5 7418
+ 728 2828
+ 17 7420
= 7421 25
= 7420 1
+ 1 7387
+ 5 7393
= 7425 8
spec 5764 111 5765
refl 7424
law 7428
subst 7426 7387 3377 7427 7429
+ 1523 8
+ 5 5894
= 7431 7432
all 7433
spec 34 277 864
spec 7434 1 7435
spec 5652 111 7436
subst 7423 7424 7415 7430 7437
refl 7419
law 7439
subst 7422 7418 7415 7438 7440
+ 7112 1
+ 17 3107
= 7442 7443
spec 7018 277 7019
spec 7444 2874 7445
subst 7414 7419 7416 7441 7446
subst 7414 7416 7407 7417 7447
+ 2835 112
+ 7112 3086
= 7450 7442
refl 7449
law 7452
subst 7451 112 2874 6603 7453
+ 1 3086
= 7409 7455
refl 7408
law 7457
subst 7456 3099 2835 7239 7458
subst 7411 7449 7412 7454 7459
subst 7411 7412 7407 7448 7460
subst 7410 7408 7407 7461 7458
+ 3377 13
+ 3387 2924
= 7464 1
+ 1 2835
+ 111 7466
+ 5 7112
+ 126 7468
= 7469 1
+ 111 2835
+ 1 7471
+ 126 7112
+ 5 7473
= 7474 8
+ 126 25
= 7476 7015
spec 6613 5 6614
spec 7477 277 7478
refl 7472
law 7480
subst 7475 7471 7406 7479 7481
spec 6613 1 6614
spec 3430 2835 7483
subst 7470 7472 7407 7482 7484
+ 277 13
+ 111 7486
+ 728 2924
+ 126 7488
= 7489 127
= 7488 1
+ 1 3099
+ 5 3112
= 7493 8
refl 7492
law 7495
subst 7494 3099 2835 7239 7496
spec 5652 5 7436
subst 7491 7492 7466 7497 7498
refl 7487
law 7500
subst 7490 7486 7466 7499 7501
+ 3387 1
+ 126 3107
= 7503 7504
= 6193 6610
all 7506
spec 23 111 864
spec 7507 277 7508
spec 7505 13 7509
subst 7465 7487 7467 7502 7510
subst 7465 7467 7407 7485 7511
+ 3377 8
+ 3387 18
= 7514 7503
refl 7513
law 7516
subst 7515 8 13 6148 7517
+ 1 18
= 7402 7519
refl 7399
law 7521
subst 7520 7387 3377 7427 7522
subst 7405 7513 7463 7518 7523
subst 7405 7463 7407 7512 7524
subst 7405 7407 7408 7462 7525
subst 7404 112 17 7101 7526
subst 7403 3099 126 7091 7527
mp 7400 7401 7528
intro 7529
mp 7398 864 7530
intro 7531
gen 7532
mp 115 864 7533
intro 7534
dne 7535
mp 7392 864 7536
intro 7537
gen 7538
mp 130 864 7539
intro 7540
dne 7541
intro 7542
intro 7543
gen 7544
gen 7545
gen 7546
gen 7547
mp 144 7386 7548
intro 7549
= 3428 17
spec 3743 8 864
+ 277 18
= 7553 1
= 7553 13
= 1 3097
refl 3086
law 7557
subst 7556 3086 111 864 7558
refl 111
law 7560
subst 1111 111 3086 7559 7561
+ 1 2828
+ 3097 5
= 1 7564
= 7564 1
+ 2974 5
= 7567 1
+ 5 3440
spec 32 126 7008
+ 17 3099
= 7571 25
spec 3499 1 3500
refl 3429
law 7574
subst 7572 127 3440 7573 7575
+ 17 3081
= 2975 7577
spec 7018 126 7019
spec 7578 1 7579
subst 7568 3429 7569 7576 7580
subst 7568 7569 7563 7570 7581
= 7564 13
spec 3499 5 3500
refl 3449
law 7585
subst 7583 3086 2828 7584 7586
subst 7566 7039 7563 7582 7587
subst 7565 3449 7563 7588 7586
+ 126 13
+ 277 2924
= 7591 1
+ 5 3097
= 7593 8
refl 7455
law 7595
subst 7594 3086 2828 7584 7596
spec 5653 1 5654
spec 6612 5 7598
subst 7592 7455 7563 7597 7599
= 7553 3081
refl 3428
law 7602
subst 7601 8 13 6148 7603
subst 7554 7590 7563 7600 7604
subst 7554 7563 3449 7589 7605
subst 7555 3086 111 7562 7606
subst 7554 112 17 7101 7607
mp 7551 7552 7608
intro 7609
mp 3745 864 7610
intro 7611
gen 7612
mp 115 864 7613
intro 7614
dne 7615
mp 3017 864 7616
intro 7617
gen 7618
mp 115 864 7619
intro 7620
dne 7621
intro 7622
intro 7623
gen 7624
gen 7625
gen 7626
mp 125 7550 7627
intro 7628
= 3309 1
spec 105 0 864
= 2738 1
subst 7632 5 1 864 3312
mp 7630 7631 7633
intro 7634
intro 7635
gen 7636
gen 7637
mp 110 7629 7638
intro 7639
= 4963 192
spec 99 51 864
= 1 6
subst 7643 192 338 5041 6789
subst 5029 338 192 7644 5025
mp 7641 7642 7645
intro 7646
gen 7647
mp 102 7640 7648
intro 7649
spec 94 1 864
mp 3 7651 3992
intro 7652
gen 7653
mp 97 7650 7654
intro 7655
= 2016 1
spec 89 0 864
mp 7657 7658 5033
intro 7659
gen 7660
mp 92 7656 7661
intro 7662
* 1 0
= 7664 0
spec 84 0 864
mul0 1
law 7667
mp 7665 7666 7668
intro 7669
gen 7670
mp 87 7663 7671
intro 7672
* 618 5
= 7674 1
* 1 18
* 5 618
= 7677 1
+ 3909 64
+ 7078 7118
= 7680 1
+ 70 64
+ 147 7118
= 7683 3612
spec 66 1 864
spec 65 5 7685
refl 7682
law 7687
subst 7684 64 59 7686 7688
+ 1 7118
= 7680 7690
spec 65 17 7685
refl 7679
law 7693
subst 7691 3909 70 7692 7694
subst 7681 7682 77 7689 7695
* 5 112
+ 7078 59
= 7697 7698
spec 74 1 864
spec 73 17 7700
spec 7699 5 7701
subst 7678 7679 77 7696 7702
* 618 1
* 1 618
= 7704 7705
spec 66 18 864
spec 7706 1 7707
subst 7675 7676 77 7703 7708
gen 7709
gen 7710
gen 7711
mp 81 7673 7712
intro 7713
* 17 6812
* 17 192
+ 69 7716
= 7715 7717
imp 72 7718
all 7719
* 5 2016
+ 59 2006
= 7721 7722
ind 72
* 17 3309
= 7725 1
= 69 1
+ 59 0
+ 69 0
= 7729 373
= 1 2010
refl 2006
law 7732
subst 7731 2006 0 2019 7733
refl 7728
law 7735
subst 7730 0 2006 7734 7736
= 1 7729
add0 59
law 7739
subst 7738 7728 59 7740 7736
subst 7727 7728 7722 7737 7741
= 7725 70
refl 7721
law 7744
subst 7743 2016 1 5033 7745
subst 7726 59 7722 7742 7746
mp 7723 7724 7747
* 111 6826
= 7749 1
* 17 9
s 18
* 111 7752
= 7753 1
+ 68 17
* 111 18
+ 7756 111
= 7757 1
+ 71 17
+ 475 147
+ 7760 111
= 7761 1
+ 70 17
+ 69 7763
+ 147 111
+ 475 7765
= 7766 476
* 111 6
= 1 7768
mulS 17 1
law 7770
refl 7716
law 7772
subst 7769 7716 7763 7771 7773
refl 7764
law 7775
subst 7767 7763 7716 7774 7776
+ 7760 1
+ 475 3612
= 7778 7779
+ 4038 1
+ 533 8
= 7781 7782
all 7783
spec 23 69 864
spec 7784 70 7785
spec 7780 17 7786
subst 7762 7764 7717 7777 7787
= 7757 2874
refl 7755
law 7790
subst 7789 68 71 864 7791
subst 7758 7759 7717 7788 7792
mulS 17 8
law 7794
subst 7754 7755 7717 7793 7795
= 7749 238
addS 5 1
law 7798
refl 7715
law 7800
subst 7797 6812 9 7799 7801
subst 7750 7751 7717 7796 7802
intro 7803
gen 7804
mp 7720 7748 7805
gen 7806
gen 7807
mp 75 7714 7808
intro 7809
* 5 192
* 192 5
= 7811 7812
imp 65 7813
all 7814
= 7664 48
ind 65
= 2006 1
= 1 675
refl 48
law 7820
subst 7819 48 0 2742 7821
subst 7818 0 48 7822 7668
mp 7816 7817 7823
* 17 6
= 7825 1
+ 59 5
+ 69 17
= 7828 1
+ 64 5
* 6 17
= 1 7831
spec 62 1 864
spec 61 5 7833
refl 7812
law 7835
subst 7832 7812 7830 7834 7836
= 7828 42
refl 7827
law 7839
subst 7838 59 64 864 7840
subst 7829 7830 7812 7837 7841
mulS 5 1
law 7843
subst 7826 7827 7812 7842 7844
intro 7845
gen 7846
mp 7815 7824 7847
gen 7848
mp 67 7810 7849
intro 7850
* 6 192
+ 7811 192
= 7852 7853
imp 61 7854
all 7855
+ 7664 0
= 5282 7857
ind 61
= 5286 1
= 1 2007
add0 7664
law 7862
refl 7857
law 7864
subst 7861 7857 7664 7863 7865
= 1 2006
refl 7664
law 7868
subst 7867 7664 0 7668 7869
subst 1311 7664 7857 7866 7870
subst 7860 0 7857 7871 5290
mp 7858 7859 7872
* 167 6
= 7874 1
+ 4209 167
= 7876 1
+ 60 6
+ 69 5
+ 7879 167
= 7880 1
+ 60 5
s 7882
+ 7879 17
s 7884
= 7885 1
+ 7827 1
s 7887
+ 7828 5
s 7889
= 7890 1
+ 7827 192
+ 7828 6
= 7893 6814
= 1 7825
refl 7811
law 7896
subst 7895 7811 7827 7844 7897
refl 7892
law 7899
subst 7894 7827 7811 7898 7900
= 1 7893
addS 7827 1
law 7903
subst 7902 7892 7888 7904 7900
subst 7891 7892 7853 7901 7905
= 7885 192
+ 7879 1
+ 373 5
= 7908 7909
+ 3990 1
+ 476 5
= 7911 7912
all 7913
spec 29 59 864
spec 7914 1 7915
spec 7910 5 7916
refl 7883
law 7918
subst 7907 7882 7887 7917 7919
subst 7886 7888 7853 7906 7920
addS 60 5
law 7922
subst 7881 7883 7853 7921 7923
= 7876 6818
subst 7925 58 60 864 5417
subst 7877 7878 7853 7924 7926
mulS 6 1
law 7928
subst 7875 5415 7853 7927 7929
intro 7930
gen 7931
mp 7856 7873 7932
gen 7933
mp 63 7851 7934
intro 7935
* 51 192
= 7937 192
imp 56 7938
all 7939
* 51 0
= 7941 0
ind 56
mul0 51
law 7944
mp 7942 7943 7945
* 51 6
= 7947 1
+ 55 51
+ 6500 51
= 7950 1
+ 55 0
s 7952
+ 6500 0
s 7954
= 7955 1
s 55
s 6500
= 7958 192
refl 7957
law 7960
subst 7959 55 1 864 7961
= 7955 192
add0 55
law 7964
refl 7953
law 7966
subst 7963 7952 55 7965 7967
subst 7956 7957 192 7962 7968
addS 55 0
law 7970
subst 7951 7953 192 7969 7971
mulS 51 1
law 7973
subst 7948 7949 192 7972 7974
intro 7975
gen 7976
mp 7940 7946 7977
mp 57 7936 7978
intro 7979
= 3711 1
+ 7664 1
+ 2006 5
= 7983 1
= 7983 13
refl 7982
law 7986
subst 7985 7664 0 7668 7987
subst 7984 2 1 3992 7988
mulS 1 0
law 7990
subst 7981 7982 1 7989 7991
gen 7992
mp 54 7980 7993
intro 7994
* 0 192
= 7996 0
imp 49 7997
all 7998
* 0 0
= 8000 0
ind 49
mul0 0
law 8003
mp 8001 8002 8004
* 0 6
= 8006 1
+ 48 0
+ 675 0
= 8009 1
add0 48
law 8011
subst 8010 48 0 864 8012
mulS 0 1
law 8014
subst 8007 8008 0 8013 8015
intro 8016
gen 8017
mp 7999 8005 8018
mp 50 7995 8019
intro 8020
= 112 25
imp 8022 2047
= 127 8
imp 8024 2126
all 8025
spec 40 17 864
spec 8026 5 8027
spec 8023 1 8028
= 645 1
spec 14 5 5024
subst 8030 13 8 8031 864
subst 3198 42 8 8032 2877
mp 36 8029 8033
intro 8034
gen 8035
gen 8036
gen 8037
mp 47 8021 8038
intro 8039
+ 17 192
= 8041 6812
imp 8042 37
imp 38 8043
all 8044
= 3309 2016
imp 8046 103
ind 38
subst 7632 2016 1 5033 864
subst 549 3309 1 8049 3315
intro 8050
mp 8047 8048 8051
= 6891 9
inj 25 8
law 8054
+ 111 6
= 8056 1
subst 8057 6812 9 7799 864
= 1 8056
addS 17 1
law 8060
refl 8041
law 8062
subst 8059 8041 6891 8061 8063
subst 6894 8041 9 8058 8064
mp 8053 8055 8065
mp 36 864 8066
intro 8067
intro 8068
gen 8069
mp 8045 8052 8070
gen 8071
gen 8072
mp 41 8040 8073
intro 8074
+ 111 18
= 8076 1
+ 618 5
= 8078 1
+ 2924 1
+ 17 112
= 635 8081
spec 7018 17 7019
spec 8082 1 8083
= 8078 13
refl 19
law 8086
subst 8085 18 2924 2934 8087
subst 8079 8080 31 8084 8088
= 1 8078
+ 618 1
+ 111 25
= 8091 8092
spec 3451 5 3452
spec 8093 1 8094
subst 8090 19 20 8095 8087
subst 8077 19 31 8089 8096
gen 8097
gen 8098
gen 8099
mp 35 8075 8100
intro 8101
+ 17 13
+ 134 17
= 1 8104
spec 3451 1 3452
spec 7017 5 8106
refl 26
law 8108
subst 8105 26 8103 8107 8109
= 8076 112
refl 20
law 8112
subst 8111 8 13 6148 8113
subst 8077 8103 26 8110 8114
subst 8079 20 26 8115 8095
gen 8116
gen 8117
gen 8118
mp 30 8102 8119
intro 8120
+ 18 192
+ 17 6812
= 8122 8123
imp 21 8124
all 8125
+ 8 0
+ 5 2016
= 8127 8128
ind 21
+ 18 0
= 8131 1
= 18 25
= 1 3309
refl 2016
law 8135
subst 8134 2016 1 5033 8136
subst 8133 1 2016 8137 3317
add0 8
law 8139
subst 8132 8 8128 8138 8140
mp 8129 8130 8141
+ 618 6
= 8143 1
s 19
s 8078
= 8146 1
s 20
s 8076
= 8149 1
+ 17 9
+ 111 7752
= 8152 112
= 1 6826
subst 8154 6812 9 7799 6868
refl 8151
law 8156
subst 8153 9 6812 8155 8157
= 1 8152
addS 17 8
law 8160
subst 8159 8151 8148 8161 8157
subst 8150 8151 8123 8158 8162
= 8146 192
refl 8145
law 8165
subst 8164 19 20 864 8166
subst 8147 8148 8123 8163 8167
addS 18 1
law 8169
subst 8144 8145 8123 8168 8170
intro 8171
gen 8172
mp 8126 8142 8173
gen 8174
gen 8175
mp 24 8121 8176
intro 8177
+ 192 5
= 6812 8179
imp 14 8180
all 8181
= 2016 2
ind 14
= 1 6183
refl 2
law 8186
subst 8185 2 1 3992 8187
subst 7630 1 2 8188 5033
mp 8183 8184 8189
= 7752 1
s 13
+ 6 17
= 1 8193
spec 11 1 864
spec 10 5 8195
refl 8179
law 8197
subst 8194 8179 8192 8196 8198
= 7752 192
refl 9
law 8201
subst 8200 8 13 864 8202
subst 8191 8192 8179 8199 8203
subst 6827 9 8179 8204 7799
intro 8205
gen 8206
mp 8182 8190 8207
gen 8208
mp 16 8178 8209
intro 8210
+ 6 192
s 6812
= 8212 8213
imp 10 8214
all 8215
+ 192 0
= 8217 5030
ind 10
+ 6 0
= 8220 1
subst 6767 1 2016 8137 6789
add0 192
law 8223
subst 8221 192 5030 8222 8224
mp 8218 8219 8225
+ 167 6
= 8227 1
s 7
s 6828
= 8230 1
s 9
s 7752
= 8233 192
refl 8232
law 8235
subst 8234 9 6812 8155 8236
= 8230 192
refl 8229
law 8239
subst 8238 7 9 864 8240
subst 8231 8232 8213 8237 8241
addS 6 1
law 8243
subst 8228 8229 8213 8242 8244
intro 8245
gen 8246
mp 8216 8226 8247
gen 8248
mp 12 8211 8249
intro 8250
+ 0 192
= 8252 192
imp 3 8253
all 8254
= 2013 0
ind 3
mp 8256 8257 2015
+ 0 6
= 8259 1
s 2
s 6183
= 8262 192
refl 8261
law 8264
subst 8263 2 1 864 8265
addS 0 1
law 8267
subst 8260 8261 192 8266 8268
intro 8269
gen 8270
mp 8255 8258 8271
mp 4 8251 8272"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 6
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 6 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((Nat.succ (Nat.succ 0)) * n2)) = (n1 + ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → False)) → False) → (((((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False)) → ((((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False)) → False)) → False)) → (((((((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False)) → ((((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((Nat.succ (Nat.succ 0)) * n2)) = (n1 + ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → False)) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (∃ n3 : Nat, ((n0 + ((Nat.succ (Nat.succ 0)) * n2)) = (n1 + ((Nat.succ (Nat.succ 0)) * n3))))) → (((∃ n2 : Nat, (n0 = (n2 + n2))) → (∃ n2 : Nat, (n1 = (n2 + n2)))) ∧ ((∃ n2 : Nat, (n1 = (n2 + n2))) → (∃ n2 : Nat, (n0 = (n2 + n2)))))) ∧ ((((∃ n2 : Nat, (n0 = (n2 + n2))) → (∃ n2 : Nat, (n1 = (n2 + n2)))) ∧ ((∃ n2 : Nat, (n1 = (n2 + n2))) → (∃ n2 : Nat, (n0 = (n2 + n2))))) → (∃ n2 : Nat, (∃ n3 : Nat, ((n0 + ((Nat.succ (Nat.succ 0)) * n2)) = (n1 + ((Nat.succ (Nat.succ 0)) * n3))))))))) :=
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
