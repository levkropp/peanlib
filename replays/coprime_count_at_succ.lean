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
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 12
+ 22 2
v n7
= 23 24
imp 25 8
all 26
imp 27 8
s 4
+ 29 2
v n3
* 22 31
s 32
= 30 33
imp 34 8
all 35
imp 36 8
v n4
* 2 33
+ 39 4
= 38 40
imp 41 8
all 42
imp 43 8
imp 44 8
imp 37 45
imp 46 8
* 4 2
v n9
= 48 49
imp 50 8
all 51
imp 52 8
= 48 31
imp 54 8
all 55
imp 56 8
= 2 1
imp 57 58
imp 53 59
all 60
s 29
+ 62 2
s 22
* 64 31
s 65
= 63 66
imp 67 8
all 68
imp 69 8
* 2 66
+ 71 29
= 38 72
imp 73 8
all 74
imp 75 8
imp 76 8
imp 70 77
imp 78 8
imp 61 79
imp 61 8
= 30 66
imp 82 8
all 83
imp 84 8
+ 71 4
= 38 86
imp 87 8
all 88
imp 89 8
imp 90 8
imp 85 91
imp 92 8
imp 81 93
imp 94 8
imp 80 95
imp 96 8
imp 47 97
imp 28 98
all 99
all 100
s 38
+ 102 2
v n5
s 104
* 105 4
s 106
= 103 107
imp 108 8
all 109
imp 110 8
* 2 107
+ 112 38
= 12 113
imp 114 8
all 115
imp 116 8
imp 117 8
imp 111 118
imp 119 8
imp 120 8
imp 101 121
imp 122 8
imp 123 8
imp 21 124
imp 125 8
imp 126 8
all 127
imp 128 8
imp 129 8
all 130
imp 131 8
s 24
= 23 133
imp 134 8
all 135
imp 136 8
imp 137 98
all 138
all 139
s 31
+ 141 2
s 105
* 143 4
s 144
= 142 145
imp 146 8
all 147
imp 148 8
* 2 145
+ 150 31
= 12 151
imp 152 8
all 153
imp 154 8
imp 155 8
imp 149 156
imp 157 8
imp 158 8
imp 140 159
imp 160 8
imp 161 8
imp 21 162
imp 163 8
imp 164 8
all 165
imp 166 8
imp 167 8
all 168
imp 169 8
= 48 104
imp 171 8
all 172
imp 173 8
= 48 38
imp 175 8
all 176
imp 177 8
imp 178 58
imp 174 179
all 180
= 2 29
imp 181 182
imp 181 8
= 2 4
imp 184 185
imp 186 8
imp 183 187
imp 188 8
imp 170 189
imp 132 190
all 191
all 192
all 193
all 194"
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
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
+ 51 1
* 51 5
s 342
= 341 343
imp 344 89
all 345
imp 346 89
* 1 343
+ 348 0
= 17 349
imp 350 89
all 351
imp 352 89
imp 353 89
imp 347 354
imp 355 89
= 169 0
imp 357 89
all 358
imp 359 89
v n7
= 59 361
imp 362 89
all 363
imp 364 89
= 59 112
imp 366 89
all 367
imp 368 89
= 1 51
imp 369 370
imp 365 371
all 372
s 6
+ 374 1
s 168
* 376 112
s 377
= 375 378
imp 379 89
all 380
imp 381 89
* 1 378
+ 383 6
= 127 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 382 389
imp 390 89
imp 373 391
imp 373 89
= 7 378
imp 394 89
all 395
imp 396 89
+ 383 5
= 127 398
imp 399 89
all 400
imp 401 89
imp 402 89
imp 397 403
imp 404 89
imp 393 405
imp 406 89
imp 392 407
imp 408 89
imp 292 409
imp 360 410
all 411
all 412
+ 246 1
= 414 343
imp 415 89
all 416
imp 417 89
+ 348 112
= 17 419
imp 420 89
all 421
imp 422 89
imp 423 89
imp 418 424
imp 425 89
imp 426 89
imp 413 427
imp 428 89
imp 429 89
imp 356 430
imp 431 89
imp 432 89
all 433
imp 434 89
imp 435 89
all 436
imp 437 89
imp 438 191
all 439
all 440
= 341 6
imp 442 89
all 443
imp 444 89
all 445
= 264 17
imp 447 89
all 448
imp 449 89
imp 450 89
imp 263 451
imp 452 89
imp 453 89
all 454
imp 455 89
all 456
all 457
imp 301 292
all 459
all 460
all 461
all 462
imp 292 89
all 464
imp 465 89
all 466
all 467
all 468
v n6
s 470
= 169 471
imp 472 89
all 473
imp 474 89
v n8
= 59 476
imp 477 89
all 478
imp 479 89
imp 480 371
all 481
imp 482 391
imp 482 89
imp 484 405
imp 485 89
imp 483 486
imp 487 89
imp 292 488
imp 475 489
all 490
all 491
s 223
* 493 5
s 494
= 414 495
imp 496 89
all 497
imp 498 89
* 1 495
+ 500 112
= 17 501
imp 502 89
all 503
imp 504 89
imp 505 89
imp 499 506
imp 507 89
imp 508 89
imp 492 509
imp 510 89
imp 511 89
imp 356 512
imp 513 89
imp 514 89
all 515
imp 516 89
imp 517 89
all 518
imp 519 89
= 169 361
imp 521 89
all 522
imp 523 89
v n9
= 59 525
imp 526 89
all 527
imp 528 89
imp 529 371
all 530
imp 531 391
imp 531 89
imp 533 405
imp 534 89
imp 532 535
imp 536 89
imp 292 537
imp 524 538
all 539
all 540
* 226 5
s 542
= 414 543
imp 544 89
all 545
imp 546 89
* 1 543
+ 548 112
= 17 549
imp 550 89
all 551
imp 552 89
imp 553 89
imp 547 554
imp 555 89
imp 556 89
imp 541 557
imp 558 89
imp 559 89
imp 356 560
imp 561 89
imp 562 89
all 563
imp 564 89
imp 565 89
all 566
imp 567 89
= 59 225
imp 569 89
all 570
imp 571 89
= 59 127
imp 573 89
all 574
imp 575 89
imp 576 370
imp 572 577
all 578
imp 579 194
imp 579 89
imp 581 104
imp 582 89
imp 580 583
imp 584 89
imp 585 89
imp 568 586
imp 587 89
imp 588 89
all 589
imp 590 89
imp 520 591
all 592
all 593
all 594
= 224 543
imp 596 89
all 597
imp 598 89
+ 548 127
= 17 600
imp 601 89
all 602
imp 603 89
imp 604 89
imp 599 605
imp 606 89
imp 607 89
imp 541 608
imp 609 89
imp 610 89
imp 356 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 616 89
all 617
imp 618 89
imp 568 104
imp 619 620
all 621
all 622
all 623
all 624
= 341 17
imp 626 89
all 627
imp 628 89
= 341 5
imp 630 89
all 631
imp 632 89
= 341 69
imp 634 89
all 635
imp 636 89
imp 633 637
imp 629 638
all 639
all 640
* 112 1
= 642 17
imp 643 89
all 644
imp 645 89
= 642 69
imp 647 89
all 648
imp 649 89
imp 646 650
all 651
all 652
all 653
imp 173 108
all 655
all 656
= 25 69
imp 658 89
all 659
imp 660 89
imp 633 661
all 662
all 663
= 8 112
imp 665 89
all 666
imp 667 89
= 59 17
imp 669 89
all 670
imp 671 89
imp 668 672
imp 633 673
all 674
imp 121 89
imp 675 676
imp 677 89
imp 678 89
imp 633 679
imp 680 89
imp 681 89
all 682
imp 683 89
all 684
all 685
imp 633 197
all 687
* 5 5
* 5 689
s 690
= 58 691
imp 692 89
all 693
imp 694 89
imp 633 695
all 696
* 112 17
* 698 59
* 148 70
= 699 700
all 701
all 702
all 703
all 704
= 341 127
imp 706 89
all 707
imp 708 89
= 8 127
imp 710 89
all 711
imp 712 89
imp 713 572
imp 633 714
all 715
= 25 112
imp 717 89
all 718
imp 719 89
* 168 225
s 721
* 722 5
* 246 225
s 724
* 725 1
s 726
= 723 727
imp 728 89
all 729
imp 730 89
imp 731 89
all 732
imp 733 89
imp 219 734
imp 720 735
imp 716 736
imp 709 737
all 738
all 739
all 740
all 741
s 70
* 5 743
+ 744 1
* 17 745
s 746
s 69
* 748 743
= 747 749
all 750
all 751
all 752
imp 204 369
imp 633 754
all 755
= 7 112
imp 757 89
all 758
imp 759 89
* 6 127
s 761
* 762 1
* 308 17
s 764
= 763 765
imp 766 89
all 767
imp 768 89
imp 760 769
all 770
imp 771 89
all 772
imp 773 89
imp 756 774
imp 629 775
all 776
all 777
s 251
+ 698 5
* 779 780
+ 17 781
* 1 780
+ 783 17
* 784 246
+ 785 5
= 782 786
all 787
all 788
all 789
all 790
* 308 1
= 792 5
imp 793 89
all 794
imp 795 89
+ 225 5
= 797 314
imp 798 89
all 799
imp 800 89
imp 801 89
imp 312 802
imp 803 89
imp 796 804
imp 321 805
all 806
all 807
all 808
all 809
all 810
= 341 112
imp 812 89
all 813
imp 814 89
imp 668 576
imp 633 816
all 817
= 5 314
imp 819 89
all 820
imp 821 89
imp 822 89
imp 312 823
imp 824 89
= 169 225
imp 826 89
all 827
imp 828 89
* 168 470
s 830
= 7 831
imp 832 89
all 833
imp 834 89
* 1 831
+ 836 5
= 361 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 835 842
imp 843 89
= 112 837
imp 845 89
all 846
imp 847 89
imp 848 89
imp 835 849
imp 850 89
imp 844 851
imp 829 852
all 853
all 854
imp 855 89
imp 825 856
imp 857 89
imp 858 89
all 859
imp 860 89
imp 668 861
imp 818 862
imp 815 863
all 864
all 865
all 866
all 867
imp 292 713
all 869
all 870
all 871
all 872
= 128 5
imp 874 89
all 875
imp 876 89
* 168 127
s 878
= 7 879
imp 880 89
all 881
imp 882 89
* 1 879
+ 884 5
= 112 885
imp 886 89
all 887
imp 888 89
imp 889 89
imp 883 890
imp 891 89
imp 844 892
imp 829 893
all 894
all 895
imp 896 89
all 897
imp 898 89
imp 877 899
imp 675 900
imp 633 901
all 902
all 903
all 904
all 905
s 231
= 414 907
imp 908 89
all 909
imp 910 89
* 1 907
+ 912 112
= 17 913
imp 914 89
all 915
imp 916 89
imp 917 89
imp 911 918
imp 919 89
= 169 470
imp 921 89
all 922
imp 923 89
* 168 361
s 925
= 7 926
imp 927 89
all 928
imp 929 89
* 1 926
+ 931 5
= 476 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 930 937
imp 938 89
imp 939 292
imp 924 940
all 941
all 942
imp 943 89
imp 920 944
imp 945 89
imp 946 89
all 947
imp 948 89
imp 949 89
all 950
imp 951 89
all 952
all 953
all 954
all 955
* 168 476
s 957
= 7 958
imp 959 89
all 960
imp 961 89
* 1 958
+ 963 5
= 525 964
imp 965 89
all 966
imp 967 89
imp 968 89
imp 962 969
imp 970 89
imp 971 844
imp 829 972
all 973
all 974
= 169 112
imp 976 89
all 977
imp 978 89
= 225 885
imp 980 89
all 981
imp 982 89
imp 983 89
imp 883 984
imp 985 89
imp 986 844
imp 979 987
imp 975 988
all 989
all 990
all 991
all 992
all 993
all 994
all 995
imp 924 489
all 997
all 998
imp 920 89
imp 999 1000
imp 1001 89
imp 1002 89
imp 356 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 576 371
all 1012
s 246
+ 1014 1
= 1015 495
imp 1016 89
all 1017
imp 1018 89
+ 500 246
= 17 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1019 1025
imp 1026 89
imp 1027 89
imp 492 1028
imp 1029 89
imp 1030 89
imp 356 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1013 1039
imp 1011 1040
all 1041
all 1042
all 1043
imp 1013 89
imp 1045 520
imp 1011 1046
all 1047
all 1048
all 1049
= 1 5
imp 581 1051
= 1 6
imp 579 1053
hyp
s 361
= 169 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 538
all 1061
all 1062
+ 493 1
s 226
* 1065 5
s 1066
= 1064 1067
imp 1068 89
all 1069
imp 1070 89
* 1 1067
+ 1072 223
= 17 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1071 1078
imp 1079 89
imp 1080 89
imp 1063 1081
imp 1082 89
imp 1083 89
imp 356 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
= 414 1067
imp 1093 89
all 1094
imp 1095 89
+ 1072 112
= 17 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1096 1102
imp 1103 89
imp 1104 89
imp 1063 1105
imp 1106 89
imp 1107 89
imp 356 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
s 476
= 169 1117
imp 1118 89
all 1119
imp 1120 89
v n10
= 59 1122
imp 1123 89
all 1124
imp 1125 89
imp 1126 371
all 1127
imp 1128 391
imp 1128 89
imp 1130 405
imp 1131 89
imp 1129 1132
imp 1133 89
imp 292 1134
imp 1121 1135
all 1136
all 1137
s 471
* 1139 5
s 1140
= 224 1141
imp 1142 89
all 1143
imp 1144 89
* 1 1141
+ 1146 127
= 17 1147
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
imp 1145 1152
imp 1153 89
imp 1154 89
imp 1138 1155
imp 1156 89
imp 1157 89
imp 356 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
= 414 1141
imp 1167 89
all 1168
imp 1169 89
+ 1146 112
= 17 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 1170 1176
imp 1177 89
imp 1178 89
imp 1138 1179
imp 1180 89
imp 1181 89
imp 356 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 1190 104
imp 1166 1191
s 525
= 169 1193
imp 1194 89
all 1195
imp 1196 89
v n11
= 59 1198
imp 1199 89
all 1200
imp 1201 89
imp 1202 371
all 1203
imp 1204 391
imp 1204 89
imp 1206 405
imp 1207 89
imp 1205 1208
imp 1209 89
imp 292 1210
imp 1197 1211
all 1212
all 1213
s 1056
* 1215 5
s 1216
= 224 1217
imp 1218 89
all 1219
imp 1220 89
* 1 1217
+ 1222 127
= 17 1223
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
imp 1221 1228
imp 1229 89
imp 1230 89
imp 1214 1231
imp 1232 89
imp 1233 89
imp 356 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
= 414 1217
imp 1243 89
all 1244
imp 1245 89
+ 1222 112
= 17 1247
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
imp 1246 1252
imp 1253 89
imp 1254 89
imp 1214 1255
imp 1256 89
imp 1257 89
imp 356 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 104
imp 1242 1267
all 1268
v n12
= 59 1270
imp 1271 89
all 1272
imp 1273 89
imp 1274 371
all 1275
imp 1276 391
imp 1276 89
imp 1278 405
imp 1279 89
imp 1277 1280
imp 1281 89
imp 292 1282
imp 524 1283
all 1284
all 1285
imp 1286 608
imp 1287 89
imp 1288 89
imp 356 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
imp 1286 557
imp 1298 89
imp 1299 89
imp 356 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 104
imp 1297 1309
all 1310
all 1311
spec 624 112 1055
spec 1312 168 1313
spec 1269 1 1314
spec 1192 6 1315
mp 1116 1316 1055
= 169 476
imp 1318 89
all 1319
imp 1320 89
imp 1321 1135
all 1322
all 1323
* 471 5
s 1325
= 414 1326
imp 1327 89
all 1328
imp 1329 89
* 1 1326
+ 1331 112
= 17 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1330 1337
imp 1338 89
imp 1339 89
imp 1324 1340
imp 1341 89
imp 1342 89
imp 356 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
= 59 470
imp 1352 89
all 1353
imp 1354 89
imp 572 370
imp 1355 1356
all 1357
= 1015 1141
imp 1359 89
all 1360
imp 1361 89
+ 1146 246
= 17 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1362 1368
imp 1369 89
imp 1370 89
imp 1138 1371
imp 1372 89
imp 1373 89
imp 356 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1358 1382
imp 1351 1383
imp 924 1211
all 1385
all 1386
imp 1387 1000
imp 1388 89
imp 1389 89
imp 356 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 475 1211
all 1399
all 1400
imp 1401 1028
imp 1402 89
imp 1403 89
imp 356 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 373 1412
imp 1398 1413
all 1414
spec 1043 112 1055
spec 1415 17 1416
spec 1384 5 1417
mp 619 1418 1055
mp 579 1419 1055
mp 1092 1317 1420
intro 1421
mp 1054 1055 1422
= 224 1067
imp 1424 89
all 1425
imp 1426 89
+ 1072 127
= 17 1428
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1427 1433
imp 1434 89
imp 1435 89
imp 1063 1436
imp 1437 89
imp 1438 89
imp 356 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
spec 1192 5 1315
mp 1116 1448 1055
imp 1358 89
imp 1450 1190
imp 1351 1451
imp 1401 509
imp 1453 89
imp 1454 89
imp 356 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 393 1463
imp 1398 1464
all 1465
spec 1049 112 1055
spec 1466 17 1467
spec 1452 5 1468
mp 619 1469 1055
mp 581 1470 1055
mp 1447 1449 1471
intro 1472
mp 1052 1423 1473
intro 1474
intro 1475
intro 1476
gen 1477
gen 1478
gen 1479
gen 1480
intro 1481
+ 226 1
= 1483 1141
imp 1484 89
all 1485
imp 1486 89
+ 1146 225
= 17 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
imp 1487 1493
imp 1494 89
imp 1495 89
imp 1138 1496
imp 1497 89
imp 1498 89
imp 356 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
= 7 722
imp 1508 89
all 1509
imp 1510 89
* 1 722
+ 1512 5
= 470 1513
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
imp 1511 1518
imp 1519 89
imp 1520 292
imp 1121 1521
all 1522
all 1523
imp 1524 89
imp 1495 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
all 1531
imp 844 292
imp 1197 1533
all 1534
all 1535
imp 1536 89
imp 1254 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
= 525 932
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
imp 930 1550
imp 1551 89
imp 1552 292
imp 924 1553
all 1554
all 1555
imp 1556 89
imp 920 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
all 1565
all 1566
spec 955 5 1055
spec 1567 1 1568
spec 953 246 1569
spec 1545 17 1570
+ 471 1
= 1572 1217
imp 1573 89
all 1574
imp 1575 89
+ 1222 470
= 17 1577
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1576 1582
imp 1583 89
imp 1584 89
imp 1214 1585
imp 1586 89
imp 1587 89
imp 356 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
s 1122
= 169 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 1283
all 1602
all 1603
+ 1056 1
s 1117
* 1606 5
s 1607
= 1605 1608
imp 1609 89
all 1610
imp 1611 89
* 1 1608
+ 1613 361
= 17 1614
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
imp 1612 1619
imp 1620 89
imp 1621 89
imp 1604 1622
imp 1623 89
imp 1624 89
imp 356 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 365 370
imp 480 1634
all 1635
+ 1065 1
= 1637 1141
imp 1638 89
all 1639
imp 1640 89
+ 1146 226
= 17 1642
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 1641 1647
imp 1648 89
imp 1636 1649
imp 1636 89
imp 1651 1495
imp 1652 89
imp 1650 1653
imp 1654 89
= 112 349
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 347 1660
imp 1661 89
= 225 285
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
imp 283 1667
imp 1668 89
= 225 384
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
imp 382 1674
imp 1675 89
imp 1204 1676
= 225 398
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
imp 397 1682
imp 1683 89
imp 1206 1684
imp 1685 89
imp 1677 1686
imp 1687 89
imp 1669 1688
imp 1197 1689
all 1690
all 1691
= 112 1577
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
imp 1576 1697
imp 1698 89
imp 1699 89
imp 1692 1700
imp 1701 89
imp 1702 89
imp 1662 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
spec 1631 5 1055
spec 1706 1 1055
* 51 112
s 1711
= 341 1712
imp 1713 89
all 1714
imp 1715 89
* 1 1712
+ 1717 0
= 127 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 1716 1723
imp 1724 89
= 341 471
imp 1726 89
all 1727
imp 1728 89
= 341 1056
imp 1730 89
all 1731
imp 1732 89
* 51 127
s 1734
= 7 1735
imp 1736 89
all 1737
imp 1738 89
* 1 1735
+ 1740 5
= 225 1741
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
imp 1739 1746
imp 1747 89
* 51 17
s 1749
= 7 1750
imp 1751 89
all 1752
imp 1753 89
* 1 1750
+ 1755 5
= 112 1756
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
imp 1754 1761
imp 1762 89
imp 1748 1763
imp 1733 1764
spec 1523 0 1055
spec 1765 0 1766
spec 445 225 1055
mp 1729 1767 1768
mp 1725 1769 1055
mp 356 1055 1770
= 5 361
imp 1772 89
* 376 225
s 1774
= 375 1775
imp 1776 89
all 1777
imp 1778 89
* 1 1775
+ 1780 6
= 470 1781
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
imp 1779 1786
imp 1787 89
+ 376 1
= 1789 1117
imp 1790 89
all 1791
imp 1792 89
= 1015 1193
imp 1794 89
all 1795
imp 1796 89
* 1014 470
s 1798
= 7 1799
imp 1800 89
all 1801
imp 1802 89
* 1 1799
+ 1804 5
= 361 1805
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
imp 1803 1810
imp 1811 89
* 1014 127
s 1813
= 7 1814
imp 1815 89
all 1816
imp 1817 89
* 1 1814
+ 1819 5
= 225 1820
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
imp 1818 1825
imp 1826 89
imp 1812 1827
imp 1797 1828
imp 939 1520
imp 1601 1830
all 1831
spec 1832 6 1055
spec 1829 193 1833
= 414 5
imp 1835 89
all 1836
imp 1837 89
= 1015 6
imp 1839 89
all 1840
imp 1841 89
imp 1838 1842
spec 175 6 1055
spec 1843 361 1844
mp 1321 1845 1055
mp 1793 1834 1846
imp 1128 1788
= 7 1775
imp 1849 89
all 1850
imp 1851 89
+ 1780 5
= 470 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1852 1858
imp 1859 89
imp 1130 1860
imp 1861 89
imp 1848 1862
= 414 525
imp 1864 89
all 1865
imp 1866 89
* 246 470
s 1868
= 7 1869
imp 1870 89
all 1871
imp 1872 89
* 1 1869
+ 1874 5
= 361 1875
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 1873 1880
imp 1881 89
imp 1202 577
all 1883
= 375 1799
imp 1885 89
all 1886
imp 1887 89
+ 1804 6
= 361 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1888 1894
imp 1895 89
imp 1884 1896
imp 1884 89
imp 1898 1812
imp 1899 89
imp 1897 1900
imp 1901 89
imp 1882 1902
imp 1867 1903
= 169 1122
imp 1905 89
all 1906
imp 1907 89
* 376 361
s 1909
= 375 1910
imp 1911 89
all 1912
imp 1913 89
* 1 1910
+ 1915 6
= 476 1916
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
imp 1914 1921
imp 1922 89
imp 1276 1923
= 7 1910
imp 1925 89
all 1926
imp 1927 89
+ 1915 5
= 476 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1928 1934
imp 1935 89
imp 1278 1936
imp 1937 89
imp 1924 1938
imp 1939 89
imp 939 1940
imp 1908 1941
all 1942
spec 1943 5 1055
spec 1904 1 1944
mp 1321 1945 1055
all 1832
s 1198
= 169 1948
imp 1949 89
all 1950
imp 1951 89
imp 1952 972
all 1953
all 1954
= 414 1193
imp 1956 89
all 1957
imp 1958 89
imp 333 1882
imp 1959 1960
imp 1955 1961
s 1270
= 169 1963
imp 1964 89
all 1965
imp 1966 89
* 168 525
s 1968
= 7 1969
imp 1970 89
all 1971
imp 1972 89
* 1 1969
+ 1974 5
= 1122 1975
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
imp 1973 1980
imp 1981 89
imp 1982 939
imp 1967 1983
all 1984
all 1985
imp 1520 939
imp 1601 1987
imp 1986 1988
all 1989
* 168 1122
s 1991
= 7 1992
imp 1993 89
all 1994
imp 1995 89
* 1 1992
+ 1997 5
= 1198 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1996 2003
imp 2004 89
imp 2005 971
imp 829 2006
all 2007
all 2008
imp 844 971
imp 979 2010
imp 2009 2011
all 2012
all 2013
* 168 1198
s 2015
= 7 2016
imp 2017 89
all 2018
imp 2019 89
* 1 2016
+ 2021 5
= 1270 2022
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 2020 2027
imp 2028 89
= 1122 837
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 835 2034
imp 2035 89
imp 2029 2036
imp 829 2037
all 2038
all 2039
= 476 885
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
imp 883 2045
imp 2046 89
imp 2047 1982
imp 979 2048
imp 2040 2049
all 2050
all 2051
all 2052
* 168 1270
s 2054
= 7 2055
imp 2056 89
all 2057
imp 2058 89
v n13
* 1 2055
+ 2061 5
= 2060 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
imp 2059 2067
imp 2068 89
imp 2069 844
imp 829 2070
all 2071
all 2072
imp 986 2005
imp 979 2074
imp 2073 2075
all 2076
all 2077
all 2078
all 2079
v n14
= 2081 964
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 962 2086
imp 2087 89
imp 2088 844
imp 829 2089
all 2090
all 2091
= 1270 837
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 835 2097
imp 2098 89
imp 986 2099
imp 979 2100
imp 2092 2101
all 2102
all 2103
all 2104
all 2105
all 2106
spec 995 225 1055
spec 2107 127 2108
spec 2080 112 2109
spec 2053 17 2110
spec 2014 1056 2111
spec 1990 5 2112
spec 1962 1 2113
mp 1947 2114 1055
mp 1121 2115 1055
mp 292 2116 1055
mp 1520 1946 2117
mp 1848 1055 1055
intro 2119
intro 2120
mp 1863 2118 2121
intro 2122
dne 2123
mp 1128 2124 1055
mp 1788 1847 2125
intro 2126
mp 1129 1055 2127
spec 1829 1 1833
mp 1793 2129 1846
mp 1861 1055 1055
intro 2131
intro 2132
mp 1863 2118 2133
intro 2134
dne 2135
mp 1130 2136 1055
mp 1860 2130 2137
intro 2138
mp 1131 2128 2139
intro 2140
intro 2141
= 25 476
imp 2143 89
all 2144
imp 2145 89
= 17 1
imp 2147 89
imp 2148 1838
imp 121 2149
spec 210 5 1055
spec 2150 361 2151
= 414 6
imp 2153 89
all 2154
imp 2155 89
imp 2156 121
spec 656 5 1055
spec 2157 361 2158
mp 1121 2159 1055
mp 2146 2152 2160
mp 1773 2161 1055
mp 1321 2142 2162
mp 1134 1055 2163
intro 2164
imp 672 370
imp 1202 2166
all 2167
* 374 127
s 2169
= 1789 2170
imp 2171 89
all 2172
imp 2173 89
* 1 2170
+ 2175 168
= 225 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2174 2181
imp 2182 89
imp 2168 2183
imp 2168 89
= 169 2170
imp 2186 89
all 2187
imp 2188 89
+ 2175 17
= 225 2190
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 2189 2195
imp 2196 89
imp 2185 2197
imp 2198 89
imp 2184 2199
imp 2200 89
= 1 17
refl 5
law 2203
subst 2202 5 361 1055 2204
imp 1126 370
imp 1202 2206
all 2207
s 1193
* 2209 127
s 2210
= 375 2211
imp 2212 89
all 2213
imp 2214 89
* 1 2211
+ 2216 6
= 225 2217
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
imp 2215 2222
imp 2223 89
imp 2208 2224
imp 2208 89
= 7 2211
imp 2227 89
all 2228
imp 2229 89
+ 2216 5
= 225 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2230 2236
imp 2237 89
imp 2226 2238
imp 2239 89
imp 2225 2240
imp 2241 89
* 1117 112
s 2243
= 7 2244
imp 2245 89
all 2246
imp 2247 89
* 1 2244
+ 2249 5
= 127 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
imp 2248 2255
imp 2256 89
= 1605 2244
imp 2258 89
all 2259
imp 2260 89
+ 2249 361
= 127 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2261 2267
imp 2268 89
+ 1117 1
* 1193 127
s 2271
= 2270 2272
imp 2273 89
all 2274
imp 2275 89
* 1 2272
+ 2277 476
= 225 2278
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 2276 2283
imp 2284 89
= 7 2272
imp 2286 89
all 2287
imp 2288 89
+ 2277 5
= 225 2290
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
imp 2289 2295
imp 2296 89
= 361 1
imp 2297 2298
imp 2285 2299
* 1597 225
s 2301
= 169 2302
imp 2303 89
all 2304
imp 2305 89
* 1 2302
+ 2307 17
= 470 2308
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
imp 2306 2313
imp 2314 89
= 7 2302
imp 2316 89
all 2317
imp 2318 89
+ 2307 5
= 470 2320
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
imp 2319 2325
imp 2326 89
imp 2327 104
imp 2315 2328
all 2329
= 169 1869
imp 2331 89
all 2332
imp 2333 89
+ 1874 17
= 361 2335
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
imp 2334 2340
imp 2341 89
imp 1882 104
imp 2342 2343
all 2344
all 2345
= 476 314
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 312 2351
imp 2352 89
= 476 326
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
imp 325 2358
imp 2359 89
imp 2360 104
imp 2353 2361
all 2362
all 2363
all 2364
spec 339 112 1055
spec 2365 17 2366
spec 2346 361 2367
spec 2330 470 2368
spec 2300 1 2369
* 1117 225
s 2371
= 1605 2372
imp 2373 89
all 2374
imp 2375 89
* 1 2372
+ 2377 361
= 470 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2376 2383
imp 2384 89
= 2270 1117
imp 2386 89
all 2387
imp 2388 89
+ 1193 1
= 2390 1193
imp 2391 89
all 2392
imp 2393 89
* 1193 470
s 2395
= 7 2396
imp 2397 89
all 2398
imp 2399 89
* 1 2396
+ 2401 5
= 361 2402
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
imp 2400 2407
imp 2408 89
imp 2409 2297
imp 2394 2410
spec 1832 361 1055
spec 2411 470 2412
spec 92 1056 1055
mp 2389 2413 2414
mp 2385 2415 1055
mp 2269 2370 2416
= 169 762
imp 2418 89
all 2419
imp 2420 89
* 1 762
+ 2422 17
= 225 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2421 2428
imp 2429 89
subst 2430 5 361 1055 1055
mp 2257 2417 2431
subst 2242 470 1 2432 1055
subst 2201 361 5 2205 2433
mp 1134 1055 2434
intro 2435
mp 1773 2165 2436
intro 2437
dne 2438
intro 2439
intro 2440
gen 2441
gen 2442
mp 1138 1055 2443
mp 1495 2444 1055
intro 2445
mp 1498 1771 2446
intro 2447
mp 1501 1710 2448
intro 2449
mp 1708 1709 2450
intro 2451
intro 2452
mp 1636 1055 1055
intro 2454
dne 2455
intro 2456
mp 1650 1055 2457
intro 1055
mp 1652 2458 2459
intro 2460
mp 1655 2453 2461
intro 2462
mp 1524 1055 1055
intro 2464
intro 2465
mp 1526 1055 2466
intro 2467
dne 2468
mp 1524 2463 2469
intro 2470
mp 1495 1055 1055
intro 2472
intro 2473
mp 1526 1055 2474
intro 2475
dne 2476
mp 1495 2471 2477
intro 2478
mp 1527 2479 1055
mp 1633 1055 2480
intro 2481
gen 2482
mp 1529 1055 2483
intro 2484
dne 2485
mp 1596 1055 2486
intro 2487
gen 2488
mp 1532 1571 2489
intro 2490
dne 2491
intro 2492
mp 920 1055 1055
intro 2494
intro 2495
mp 1001 1055 2496
intro 2497
dne 2498
mp 920 2493 2499
intro 2500
mp 999 1055 1055
intro 2502
intro 2503
mp 1001 1055 2504
intro 2505
dne 2506
mp 999 2501 2507
intro 2508
mp 1002 1055 1055
intro 2510
intro 2511
mp 1004 1055 2512
intro 2513
dne 2514
mp 1002 2509 2515
intro 2516
mp 356 1055 1055
intro 2518
intro 2519
mp 1004 1055 2520
intro 2521
dne 2522
mp 356 2517 2523
intro 2524
mp 1005 2525 1055
mp 1507 1055 2526
intro 2527
gen 2528
mp 1007 1055 2529
intro 2530
dne 2531
mp 1447 1055 2532
intro 2533
gen 2534
mp 1010 1055 2535
intro 2536
dne 2537
intro 2538
intro 2539
gen 2540
gen 2541
gen 2542
mp 1050 1482 2543
intro 2544
imp 1649 89
imp 1138 2546
imp 2547 89
imp 2548 89
imp 356 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 1649 1525
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
spec 1545 168 1570
+ 1139 1
= 2566 1217
imp 2567 89
all 2568
imp 2569 89
+ 1222 471
= 17 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 2570 2576
imp 2577 89
imp 2578 89
imp 1214 2579
imp 2580 89
imp 2581 89
imp 356 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
+ 1215 1
= 2591 1608
imp 2592 89
all 2593
imp 2594 89
+ 1613 1056
= 17 2596
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
imp 2595 2601
imp 2602 89
imp 2603 89
imp 1604 2604
imp 2605 89
imp 2606 89
imp 356 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
= 112 2571
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 2570 2620
imp 2621 89
imp 2622 89
imp 1692 2623
imp 2624 89
imp 2625 89
imp 1662 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
spec 2613 5 1055
spec 2629 1 1055
mp 1649 2444 1055
intro 2634
mp 2548 1771 2635
intro 2636
mp 2551 2633 2637
intro 2638
mp 2631 2632 2639
intro 2640
intro 2641
mp 1650 1055 2459
mp 1652 2643 2457
intro 2644
mp 1655 2642 2645
intro 2646
mp 2558 1055 2466
intro 2648
dne 2649
mp 1524 2647 2650
intro 2651
mp 1649 1055 1055
intro 2653
intro 2654
mp 2558 1055 2655
intro 2656
dne 2657
mp 1649 2652 2658
intro 2659
mp 2559 2660 1055
mp 2615 1055 2661
intro 2662
gen 2663
mp 2561 1055 2664
intro 2665
dne 2666
mp 2590 1055 2667
intro 2668
gen 2669
mp 2564 2565 2670
intro 2671
dne 2672
intro 2673
mp 920 2674 2499
intro 2675
mp 999 2676 2507
intro 2677
mp 1002 2678 2515
intro 2679
mp 356 2680 2523
intro 2681
mp 1005 2682 1055
mp 2557 1055 2683
intro 2684
gen 2685
mp 1007 1055 2686
intro 2687
dne 2688
mp 1092 1055 2689
intro 2690
gen 2691
mp 1010 1055 2692
intro 2693
dne 2694
intro 2695
intro 2696
gen 2697
gen 2698
gen 2699
mp 1044 2545 2700
intro 2701
* 246 361
s 2703
= 7 2704
imp 2705 89
all 2706
imp 2707 89
* 1 2704
+ 2709 5
= 476 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2708 2715
imp 2716 89
imp 2717 89
all 2718
imp 971 89
all 2720
imp 2721 89
= 1122 285
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 283 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
all 2732
spec 468 470 1055
spec 2733 225 2734
spec 2722 5 2735
= 169 2704
imp 2737 89
all 2738
imp 2739 89
+ 2709 17
= 476 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
imp 2740 2746
imp 2747 89
* 223 476
s 2749
= 7 2750
imp 2751 89
all 2752
imp 2753 89
* 1 2750
+ 2755 5
= 525 2756
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
imp 2754 2761
imp 2762 89
= 169 725
imp 2764 89
all 2765
imp 2766 89
* 1 725
+ 2768 17
= 470 2769
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
imp 2767 2774
imp 2775 89
= 7 725
imp 2777 89
all 2778
imp 2779 89
+ 2768 5
= 470 2781
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 2780 2786
imp 2787 89
* 223 470
s 2789
= 169 2790
imp 2791 89
all 2792
imp 2793 89
* 1 2790
+ 2795 17
= 361 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 2794 2801
imp 2802 89
= 7 2790
imp 2804 89
all 2805
imp 2806 89
+ 2795 5
= 361 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 2807 2813
imp 2814 89
imp 2815 104
imp 2803 2816
* 226 361
s 2818
= 169 2819
imp 2820 89
all 2821
imp 2822 89
* 1 2819
+ 2824 17
= 476 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 2823 2830
imp 2831 89
= 7 2819
imp 2833 89
all 2834
imp 2835 89
+ 2824 5
= 476 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
imp 2836 2842
imp 2843 89
imp 2844 104
imp 2832 2845
all 2846
* 246 476
s 2848
= 169 2849
imp 2850 89
all 2851
imp 2852 89
* 1 2849
+ 2854 17
= 525 2855
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 2853 2860
imp 2861 89
= 7 2849
imp 2863 89
all 2864
imp 2865 89
+ 2854 5
= 525 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2866 2872
imp 2873 89
imp 2874 104
imp 2862 2875
all 2876
all 2877
= 1122 314
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 312 2883
imp 2884 89
= 1122 326
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 325 2890
imp 2891 89
imp 2892 104
imp 2885 2893
all 2894
all 2895
all 2896
spec 339 225 1055
spec 2897 127 2898
spec 2878 17 2899
spec 2847 1 2900
spec 2817 5 2901
= 414 127
imp 2903 89
all 2904
imp 2905 89
= 224 225
imp 2907 89
all 2908
imp 2909 89
imp 2763 2815
imp 2910 2911
imp 924 1983
all 2913
spec 2914 17 1055
spec 2912 1 2915
mp 2906 2916 1055
mp 2717 2917 1055
mp 2788 2902 2918
mp 2776 2919 1055
subst 2763 1 5 2920 1055
mp 2748 1055 2921
intro 2922
gen 2923
mp 2719 2736 2924
intro 2925
dne 2926
intro 2927
intro 2928
intro 2929
gen 2930
gen 2931
gen 2932
gen 2933
gen 2934
gen 2935
gen 2936
mp 996 2702 2937
intro 2938
imp 713 672
imp 633 2940
all 2941
+ 225 17
+ 2943 1
= 2944 5
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 2942 2949
imp 2950 89
imp 2951 89
imp 633 2952
imp 2953 89
imp 2954 89
all 2955
+ 470 112
+ 2957 1
= 2958 5
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 675 2963
imp 2964 89
imp 2965 89
imp 633 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
spec 685 113 1055
spec 2971 5 2972
imp 971 292
imp 524 2974
all 2975
all 2976
imp 2977 89
imp 607 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 939 892
imp 924 2987
all 2988
all 2989
imp 2990 89
all 2991
+ 225 1
= 2993 5
imp 2994 89
all 2995
imp 2996 89
= 8 225
imp 2998 89
all 2999
imp 3000 89
imp 3001 672
imp 633 3002
all 3003
+ 470 1
= 3005 5
imp 3006 89
all 3007
imp 3008 89
imp 971 892
imp 524 3010
all 3011
all 3012
imp 3013 89
all 3014
imp 3015 89
imp 3009 3016
imp 3004 3017
imp 633 3018
+ 361 1
= 3020 5
imp 3021 89
all 3022
imp 3023 89
imp 1982 892
imp 829 3025
all 3026
all 3027
imp 3028 89
all 3029
imp 3030 89
imp 3024 3031
imp 675 3032
imp 633 3033
all 3034
+ 476 1
= 3036 5
imp 3037 89
all 3038
imp 3039 89
= 1198 837
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
imp 835 3045
imp 3046 89
imp 3047 892
imp 829 3048
all 3049
all 3050
imp 3051 89
all 3052
imp 3053 89
imp 3040 3054
imp 675 3055
imp 633 3056
all 3057
all 3058
spec 905 127 1055
spec 3059 112 3060
spec 3035 17 3061
spec 3019 1 3062
mp 633 3063 1055
mp 2942 3064 1055
= 2993 2943
imp 3066 89
all 3067
imp 3068 89
= 3005 2957
imp 3070 89
all 3071
imp 3072 89
imp 2962 3009
imp 3073 3074
= 3020 17
imp 3076 89
all 3077
imp 3078 89
imp 108 3024
imp 3079 3080
all 3081
+ 127 5
spec 125 127 1055
spec 3082 3083 3084
spec 3075 1 3085
= 3083 3083
spec 3067 5 1055
refl 3083
law 3089
mp 3087 3088 3090
intro 3091
mp 3069 3086 3092
mp 2948 3093 1055
mp 2997 3065 3094
= 1483 1326
imp 3096 89
all 3097
imp 3098 89
+ 1331 225
= 17 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
imp 3099 3105
imp 3106 89
imp 1982 292
imp 1321 3108
all 3109
all 3110
imp 3111 89
imp 3107 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
* 226 112
s 3121
= 224 3122
imp 3123 89
all 3124
imp 3125 89
* 1 3122
+ 3127 127
= 5 3128
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
imp 3126 3133
imp 3134 89
= 127 1513
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
imp 1511 3140
imp 3141 89
= 112 1513
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 1511 3147
imp 3148 89
imp 3142 3149
imp 524 3150
all 3151
all 3152
imp 3153 89
imp 3135 3154
imp 3155 89
imp 3156 89
all 3157
imp 3001 369
imp 633 3159
all 3160
= 8 470
imp 3162 89
all 3163
imp 3164 89
imp 3165 576
imp 633 3166
all 3167
* 471 127
s 3169
= 169 3170
imp 3171 89
all 3172
imp 3173 89
* 1 3170
+ 3175 17
= 5 3176
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
imp 3174 3181
imp 3182 89
= 225 837
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 835 3188
imp 3189 89
imp 3190 851
imp 1321 3191
all 3192
all 3193
imp 3194 89
imp 3183 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 668 3200
imp 3168 3201
imp 815 3202
imp 668 572
imp 633 3204
all 3205
= 5 2769
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 2767 3211
imp 3212 89
= 470 932
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 930 3218
imp 3219 89
= 112 932
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
imp 930 3225
imp 3226 89
imp 3220 3227
imp 829 3228
all 3229
all 3230
imp 3231 89
imp 3213 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 713 3237
imp 3206 3238
imp 709 3239
all 3240
spec 867 1 1055
spec 866 5 3242
spec 3241 112 3243
spec 3203 17 3244
mp 629 3245 1055
mp 3161 3246 1055
= 2958 17
imp 3248 89
all 3249
imp 3250 89
= 113 2957
imp 3252 89
all 3253
imp 3254 89
+ 361 127
= 128 3256
imp 3257 89
all 3258
imp 3259 89
+ 3256 1
= 3261 5
imp 3262 89
all 3263
imp 3264 89
imp 3265 877
imp 3260 3266
= 2993 17
imp 3268 89
all 3269
imp 3270 89
imp 108 2997
imp 3271 3272
all 3273
spec 125 17 1055
spec 3274 2943 3275
spec 3267 5 3276
+ 17 225
= 3278 2943
spec 3253 225 1055
+ 1 112
= 113 3281
spec 15 17 1055
spec 3282 225 3283
mp 3279 3280 3284
intro 3285
mp 3255 3277 3286
mp 3251 3287 1055
mp 117 3247 3288
* 1056 5
s 3290
= 1572 3291
imp 3292 89
all 3293
imp 3294 89
* 1 3291
+ 3296 470
= 17 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3295 3302
imp 3303 89
= 169 525
imp 3305 89
all 3306
imp 3307 89
imp 2005 292
imp 3308 3309
all 3310
all 3311
imp 3312 89
imp 3304 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
spec 3319 1 1055
imp 971 3149
imp 524 3323
all 3324
all 3325
imp 3326 89
imp 3135 3327
imp 3328 89
spec 3115 17 1055
mp 3135 1055 1055
= 414 476
imp 3332 89
all 3333
imp 3334 89
= 225 1875
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 1873 3340
imp 3341 89
= 127 1875
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 1873 3347
imp 3348 89
imp 3342 3349
imp 3335 3350
= 225 932
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
imp 930 3356
imp 3357 89
imp 3220 3358
imp 3308 3359
all 3360
spec 3361 5 1055
spec 3351 1 3362
mp 524 3363 1055
* 246 525
s 3365
= 7 3366
imp 3367 89
all 3368
imp 3369 89
* 1 3366
+ 3371 5
= 1122 3372
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
imp 3370 3377
imp 3378 89
imp 3379 3342
imp 3335 3380
imp 2005 3220
imp 3308 3382
all 3383
spec 3384 5 1055
spec 3381 1 3385
mp 524 3386 1055
mp 971 3387 1055
mp 3142 3364 3388
intro 3389
intro 3390
gen 3391
gen 3392
mp 3326 3331 3393
intro 3394
mp 3329 3330 3395
intro 3396
mp 3117 3322 3397
intro 3398
intro 3399
mp 3153 1055 1055
intro 3401
intro 3402
mp 3155 1055 3403
intro 3404
dne 3405
mp 3153 3400 3406
intro 3407
intro 3331
intro 3409
mp 3155 1055 3410
intro 3411
dne 3412
mp 3135 3408 3413
intro 3414
mp 3156 3415 1055
mp 3321 1055 3416
intro 3417
gen 3418
mp 3158 3289 3419
intro 3420
dne 3421
mp 3120 1055 3422
intro 3423
gen 3424
mp 2992 3095 3425
intro 3426
dne 3427
intro 3428
mp 2948 1055 1055
intro 3430
intro 3431
mp 2950 1055 3432
intro 3433
dne 3434
mp 2948 3429 3435
intro 3436
mp 2942 1055 1055
intro 3438
intro 3439
mp 2950 1055 3440
intro 3441
dne 3442
mp 2942 3437 3443
intro 3444
mp 2951 1055 1055
intro 3446
intro 3447
mp 2953 1055 3448
intro 3449
dne 3450
mp 2951 3445 3451
intro 3452
mp 633 1055 1055
intro 3454
intro 3455
mp 2953 1055 3456
intro 3457
dne 3458
mp 633 3453 3459
intro 3460
mp 2954 3461 1055
mp 2986 1055 3462
intro 3463
gen 3464
mp 2956 2973 3465
intro 3466
dne 3467
gen 3468
gen 3469
gen 3470
gen 3471
mp 956 2939 3472
intro 3473
= 169 127
imp 3475 89
all 3476
imp 3477 89
imp 939 3149
imp 3478 3479
all 3480
all 3481
imp 3482 89
all 3483
imp 3484 89
imp 668 3485
all 3486
= 25 17
imp 3488 89
all 3489
imp 3490 89
spec 3486 5 1055
spec 92 5 1055
mp 3491 3492 3493
intro 3494
= 169 223
imp 3496 89
all 3497
imp 3498 89
imp 3499 3479
all 3500
all 3501
imp 3502 89
all 3503
imp 3504 89
imp 760 3505
imp 3486 3506
all 3507
= 2 17
imp 3509 89
all 3510
imp 3511 89
imp 360 893
all 3513
all 3514
imp 3515 89
all 3516
imp 3517 89
imp 3512 3518
ind 3486
= 0 285
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
imp 283 3525
imp 3526 89
imp 1520 3527
imp 360 3528
all 3529
all 3530
spec 3516 0 1055
= 169 17
imp 3533 89
all 3534
imp 3535 89
spec 181 5 1055
= 414 0
imp 3538 89
all 3539
imp 3540 89
imp 97 1838
imp 3541 3542
= 224 17
imp 3544 89
all 3545
imp 3546 89
= 224 5
imp 3548 89
all 3549
imp 3550 89
imp 108 3551
imp 3547 3552
all 3553
spec 125 6 1055
spec 3554 0 3555
spec 3543 5 3556
mp 360 3557 1055
spec 97 5 1055
mp 3512 3558 3559
mp 3536 3537 3560
intro 3561
dne 3562
intro 3563
intro 3564
gen 3565
gen 3566
mp 3531 3532 3567
intro 3568
intro 3569
mp 3519 3520 3570
mp 668 1055 1055
= 169 226
imp 3573 89
all 3574
imp 3575 89
imp 971 851
imp 3576 3577
all 3578
all 3579
imp 3580 89
all 3581
imp 3582 89
imp 1882 89
all 3584
imp 939 89
all 3586
imp 3587 89
= 525 285
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
imp 283 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
all 3598
spec 468 225 1055
spec 3599 127 3600
spec 3588 5 3601
imp 1982 3227
imp 475 3603
all 3604
all 3605
imp 3606 89
all 3607
imp 3608 89
* 223 225
s 3610
= 169 3611
imp 3612 89
all 3613
imp 3614 89
* 1 3611
+ 3616 17
= 5 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 3615 3622
imp 3623 89
imp 3358 3227
imp 924 3625
all 3626
all 3627
imp 3628 89
imp 3624 3629
imp 3630 89
imp 3631 89
all 3632
= 341 225
imp 3634 89
all 3635
imp 3636 89
imp 3001 1355
imp 633 3638
all 3639
* 226 470
s 3641
= 169 3642
imp 3643 89
all 3644
imp 3645 89
* 1 3642
+ 3647 17
= 5 3648
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
imp 3646 3653
imp 3654 89
= 470 964
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 962 3660
imp 3661 89
= 112 964
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 962 3667
imp 3668 89
imp 3662 3669
imp 524 3670
all 3671
all 3672
imp 3673 89
imp 3655 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3001 3679
imp 3640 3680
imp 3637 3681
= 341 470
imp 3683 89
all 3684
imp 3685 89
imp 668 365
imp 633 3687
all 3688
= 5 2741
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 2740 3694
imp 3695 89
= 361 1975
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 1973 3701
imp 3702 89
= 112 1975
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
imp 1973 3708
imp 3709 89
imp 3703 3710
imp 829 3711
all 3712
all 3713
imp 3714 89
imp 3696 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3165 3720
imp 3689 3721
imp 3686 3722
all 3723
= 476 837
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
imp 835 3729
imp 3730 89
imp 3731 851
imp 829 3732
all 3733
all 3734
imp 3735 89
imp 825 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 668 3741
imp 818 3742
imp 815 3743
all 3744
all 3745
spec 867 5 1055
spec 3746 112 3747
spec 3724 17 3748
spec 3682 1 3749
mp 709 3750 1055
= 8 361
imp 3752 89
all 3753
imp 3754 89
imp 3755 1355
imp 633 3756
spec 3757 1 1055
mp 633 3758 1055
= 128 470
imp 3760 89
all 3761
imp 3762 89
= 25 225
imp 3764 89
all 3765
imp 3766 89
imp 2997 108
imp 3767 3768
spec 125 1 1055
spec 124 112 3770
spec 3769 225 3771
mp 713 3772 1055
mp 3763 3773 1055
mp 3165 3759 3774
intro 3775
intro 3776
gen 3777
mp 716 3751 3778
= 3020 127
imp 3780 89
all 3781
imp 3782 89
imp 3040 108
imp 2146 3784
spec 124 470 3770
spec 3785 112 3786
* 223 361
s 3788
= 7 3789
imp 3790 89
all 3791
imp 3792 89
* 1 3789
+ 3794 5
= 476 3795
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
imp 3793 3800
imp 3801 89
= 8 476
imp 3803 89
all 3804
imp 3805 89
imp 3802 3806
= 8 525
imp 3808 89
all 3809
imp 3810 89
imp 971 3811
all 3812
= 8 1122
imp 3814 89
all 3815
imp 3816 89
imp 2729 3817
all 3818
all 3819
spec 872 470 1055
spec 3820 225 3821
spec 3813 17 3822
spec 3807 1 3823
mp 1882 3824 1055
mp 3755 3787 3825
mp 3783 3826 1055
mp 713 3779 3827
imp 2005 3669
imp 1060 3829
all 3830
all 3831
imp 3832 89
all 3833
imp 3834 89
spec 3833 1 1055
= 5 225
imp 3837 89
= 414 361
imp 3839 89
all 3840
imp 3841 89
= 470 2867
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 2866 3847
imp 3848 89
= 127 2867
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 2866 3854
imp 3855 89
imp 3849 3856
imp 3842 3857
= 225 1975
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 1973 3863
imp 3864 89
imp 3703 3865
imp 1321 3866
all 3867
spec 3868 5 1055
spec 3858 1 3869
mp 924 3870 1055
* 246 1122
s 3872
= 7 3873
imp 3874 89
all 3875
imp 3876 89
* 1 3873
+ 3878 5
= 1198 3879
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
imp 3877 3884
imp 3885 89
imp 3886 3849
imp 3842 3887
imp 2029 3703
imp 1321 3889
all 3890
spec 3891 5 1055
spec 3888 1 3892
mp 924 3893 1055
mp 1982 3894 1055
mp 3358 3871 3895
intro 3896
= 25 470
imp 3898 89
all 3899
imp 3900 89
spec 2150 225 2151
spec 2157 225 2158
mp 475 3903 1055
mp 3901 3902 3904
mp 3838 3905 1055
mp 924 3897 3906
mp 3227 1055 3907
intro 3908
* 6 476
s 3910
= 169 3911
imp 3912 89
all 3913
imp 3914 89
* 1 3911
+ 3916 17
= 127 3917
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
imp 3915 3922
imp 3923 89
subst 2202 5 225 1055 2204
* 471 525
s 3926
= 7 3927
imp 3928 89
all 3929
imp 3930 89
* 1 3927
+ 3932 5
= 1122 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 3931 3938
imp 3939 89
* 1056 476
s 3941
= 7 3942
imp 3943 89
all 3944
imp 3945 89
* 1 3942
+ 3947 5
= 127 3948
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
imp 3946 3953
imp 3954 89
= 224 3927
imp 3956 89
all 3957
imp 3958 89
+ 3932 127
= 1122 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
imp 3959 3965
imp 3966 89
* 1056 1122
s 3968
= 1483 3969
imp 3970 89
all 3971
imp 3972 89
* 1 3969
+ 3974 225
= 1198 3975
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
imp 3973 3980
imp 3981 89
= 7 3969
imp 3983 89
all 3984
imp 3985 89
+ 3974 5
= 1198 3987
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
imp 3986 3992
imp 3993 89
= 127 1
imp 3994 3995
imp 3982 3996
* 1117 1198
s 3998
= 169 3999
imp 4000 89
all 4001
imp 4002 89
* 1 3999
+ 4004 17
= 1270 4005
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
imp 4003 4010
imp 4011 89
= 7 3999
imp 4013 89
all 4014
imp 4015 89
+ 4004 5
= 1270 4017
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
imp 4016 4022
imp 4023 89
imp 4024 104
imp 4012 4025
all 4026
* 246 1270
s 4028
= 169 4029
imp 4030 89
all 4031
imp 4032 89
* 1 4029
+ 4034 17
= 2060 4035
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
imp 4033 4040
imp 4041 89
= 7 4029
imp 4043 89
all 4044
imp 4045 89
+ 4034 5
= 2060 4047
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
imp 4046 4052
imp 4053 89
imp 4054 104
imp 4042 4055
all 4056
all 4057
= 2081 314
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
imp 312 4063
imp 4064 89
= 2081 326
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
imp 325 4070
imp 4071 89
imp 4072 104
imp 4065 4073
all 4074
all 4075
all 4076
spec 339 525 1055
spec 4077 476 4078
spec 4058 225 4079
spec 4027 112 4080
spec 3997 1 4081
mp 3967 4082 1055
mp 3940 4083 1055
subst 3955 112 1 4084 1055
intro 4085
* 6 1122
s 4087
= 169 4088
imp 4089 89
all 4090
imp 4091 89
* 1 4088
+ 4093 17
= 1198 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 4092 4099
imp 4100 89
= 1 470
refl 225
law 4103
subst 4102 225 5 3925 4104
subst 4101 5 225 4105 1055
mp 3940 4086 4106
subst 3924 225 5 3925 4107
mp 3227 1055 4108
intro 4109
mp 3838 3909 4110
intro 4111
dne 4112
intro 4113
intro 4114
gen 4115
gen 4116
mp 3606 3836 4117
intro 4118
intro 4119
mp 3628 1055 1055
intro 4121
intro 4122
mp 3630 1055 4123
intro 4124
dne 4125
mp 3628 4120 4126
intro 4127
mp 3624 1055 1055
intro 4129
intro 4130
mp 3630 1055 4131
intro 4132
dne 4133
mp 3624 4128 4134
intro 4135
mp 3631 4136 1055
mp 3835 1055 4137
intro 4138
gen 4139
mp 3633 3828 4140
intro 4141
dne 4142
mp 3609 1055 4143
intro 4144
gen 4145
mp 3585 3602 4146
intro 4147
dne 4148
mp 3583 1055 4149
intro 4150
gen 4151
mp 3484 3572 4152
intro 4153
dne 4154
intro 4155
= 25 168
imp 4157 89
all 4158
imp 4159 89
imp 186 108
imp 4160 4161
spec 124 193 3770
spec 4162 17 4163
spec 102 1 1055
mp 102 4164 4165
mp 760 4166 1055
mp 668 4156 4167
intro 4168
intro 4169
gen 4170
mp 3508 3571 4171
mp 3487 3495 4172
intro 4173
intro 4174
intro 4175
gen 4176
gen 4177
gen 4178
gen 4179
mp 906 3474 4180
intro 4181
mp 289 1055 1055
intro 4183
intro 4184
mp 291 1055 4185
intro 4186
dne 4187
+ 5 284
= 4189 127
spec 3765 284 1055
* 5 308
+ 17 4192
= 4193 1
= 1 225
refl 127
law 4196
subst 4195 127 285 1055 4197
= 25 42
spec 15 5 1055
spec 4199 284 4200
subst 4194 285 127 4198 4201
mp 4190 4191 4202
intro 4203
mp 3767 1055 4204
intro 4205
gen 4206
mp 288 4188 4207
intro 4208
dne 4209
intro 4210
gen 4211
gen 4212
gen 4213
gen 4214
mp 873 4182 4215
intro 4216
= 7 127
imp 4218 89
all 4219
imp 4220 89
* 6 225
s 4222
* 4223 1
* 3611 17
s 4225
= 4224 4226
imp 4227 89
all 4228
imp 4229 89
imp 4221 4230
all 4231
imp 4232 89
all 4233
imp 204 572
imp 633 4235
all 4236
* 6 470
s 4238
* 4239 1
* 1869 17
s 4241
= 4240 4242
imp 4243 89
all 4244
imp 4245 89
imp 760 4246
all 4247
imp 4248 89
all 4249
imp 4250 89
imp 4237 4251
imp 709 4252
spec 777 17 1055
spec 4253 5 4254
mp 815 4255 1055
mp 818 4256 1055
= 414 3611
imp 4258 89
all 4259
imp 4260 89
+ 3616 112
= 5 4262
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
imp 4261 4267
imp 4268 89
imp 939 3227
imp 924 4270
all 4271
all 4272
imp 4273 89
imp 4269 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
* 308 5
s 4280
* 307 225
+ 4282 17
* 4281 4283
+ 225 4284
= 4285 314
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 312 4290
imp 4291 89
* 3642 112
s 4293
* 3641 361
+ 4295 127
* 4294 4296
+ 361 4297
= 4298 837
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 835 4303
imp 4304 89
imp 844 4305
imp 829 4306
all 4307
all 4308
imp 4309 89
imp 4292 4310
imp 4311 89
s 293
* 278 127
+ 4314 5
* 4313 4315
+ 127 4316
spec 4277 4317 1055
= 25 307
imp 4319 89
all 4320
imp 4321 89
imp 121 2156
spec 175 5 1055
spec 4323 278 4324
= 128 307
imp 4326 89
all 4327
imp 4328 89
= 25 127
imp 4330 89
all 4331
imp 4332 89
= 113 225
imp 4334 89
all 4335
imp 4336 89
imp 2997 121
imp 4337 4338
= 128 17
imp 4340 89
all 4341
imp 4342 89
imp 108 877
imp 4343 4344
all 4345
spec 125 5 1055
spec 4346 112 4347
spec 4339 278 4348
mp 4333 4349 1055
+ 1734 1
= 4351 307
imp 4352 89
all 4353
imp 4354 89
= 128 1734
imp 4356 89
all 4357
imp 4358 89
* 51 225
= 2993 4360
imp 4361 89
all 4362
imp 4363 89
+ 4360 1
= 4365 5
imp 4366 89
all 4367
imp 4368 89
imp 4369 2997
imp 4364 4370
= 3005 17
imp 4372 89
all 4373
imp 4374 89
imp 108 3009
imp 4375 4376
all 4377
spec 125 112 1055
spec 4378 1711 4379
spec 4371 278 4380
= 112 1711
imp 3995 2997
spec 110 112 1055
spec 4383 1711 4384
= 1 1734
spec 56 112 1055
refl 1711
law 4388
subst 4386 1711 112 4387 4389
mp 4382 4385 4390
mp 4359 4381 4391
= 128 127
imp 4393 89
all 4394
imp 4395 89
= 341 246
imp 4397 89
all 4398
imp 4399 89
= 341 223
imp 4401 89
all 4402
imp 4403 89
= 4365 231
imp 4405 89
all 4406
imp 4407 89
imp 2997 4408
imp 4404 4409
= 341 226
imp 4411 89
all 4412
imp 4413 89
+ 1749 1
= 4415 542
imp 4416 89
all 4417
imp 4418 89
imp 108 4419
imp 4414 4420
all 4421
= 4415 148
imp 4423 89
all 4424
imp 4425 89
imp 108 4426
imp 815 4427
all 4428
all 4429
spec 157 51 1055
spec 4430 168 4431
spec 4422 112 4432
spec 4410 112 4433
spec 445 17 1055
mp 4400 4434 4435
spec 92 112 1055
mp 4396 4436 4437
mp 4355 4392 4438
mp 4329 4350 4439
mp 4322 4325 4440
mp 312 1055 4441
* 1 4315
+ 4443 127
* 4444 279
+ 4445 5
= 4317 4446
spec 4287 4444 1055
s 792
* 4449 4283
+ 225 4450
* 1 4283
+ 4452 225
* 4453 308
+ 4454 17
= 4451 4455
* 3611 1
s 4457
* 3610 470
+ 4459 5
* 4458 4460
+ 470 4461
* 1 4460
+ 4463 470
* 4464 3611
+ 4465 5
= 4462 4466
all 4467
* 3642 1
s 4469
* 3641 17
+ 4471 5
* 4470 4472
+ 17 4473
* 1 4472
+ 4475 17
* 4476 3642
+ 4477 5
= 4474 4478
all 4479
all 4480
spec 790 278 1055
spec 4481 127 4482
spec 4468 5 4483
spec 4456 1 4484
mp 4447 4448 4485
intro 4486
mp 4289 4442 4487
intro 4488
mp 4292 1055 4489
* 831 1
= 4491 4297
imp 4492 89
all 4493
imp 4494 89
* 2704 1
= 4496 5
imp 4497 89
all 4498
imp 4499 89
+ 476 5
= 4501 2741
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 2740 4506
imp 4507 89
imp 4500 4508
imp 2748 4509
+ 4459 112
* 4226 4511
= 169 2750
imp 4513 89
all 4514
imp 4515 89
+ 2755 17
= 525 4517
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
imp 4516 4522
imp 4523 89
* 2750 1
= 4525 5
imp 4526 89
all 4527
imp 4528 89
+ 525 5
= 4530 4517
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
imp 4516 4535
imp 4536 89
imp 4529 4537
imp 4524 4538
all 4539
= 169 3366
imp 4541 89
all 4542
imp 4543 89
+ 3371 17
= 1122 4545
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
imp 4544 4550
imp 4551 89
* 3366 1
= 4553 5
imp 4554 89
all 4555
imp 4556 89
+ 1122 5
= 4558 4545
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 4544 4563
imp 4564 89
imp 4557 4565
imp 4552 4566
all 4567
all 4568
= 1198 314
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
imp 312 4574
imp 4575 89
+ 1198 5
= 4577 314
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
imp 312 4582
imp 4583 89
imp 796 4584
imp 4576 4585
all 4586
all 4587
all 4588
spec 810 470 1055
spec 4589 225 4590
spec 4569 5 4591
spec 4540 1 4592
spec 4510 4512 4593
mp 844 4594 1055
= 4491 4294
imp 4596 89
all 4597
imp 4598 89
* 471 361
s 4600
* 4601 127
s 4602
= 4496 4603
imp 4604 89
all 4605
imp 4606 89
* 4603 5
= 4496 4608
imp 4609 89
all 4610
imp 4611 89
imp 4607 4612
= 4525 17
imp 4614 89
all 4615
imp 4616 89
= 4525 69
imp 4618 89
all 4619
imp 4620 89
imp 4617 4621
all 4622
spec 653 4223 1055
spec 4623 4226 4624
spec 4613 4511 4625
= 7 470
imp 4627 89
all 4628
imp 4629 89
* 6 361
s 4631
* 4632 1
= 4633 4603
imp 4634 89
all 4635
imp 4636 89
imp 4630 4637
spec 4638 5 1055
mp 829 4639 1055
mp 4599 4626 4640
mp 4495 4595 4641
intro 4642
intro 4643
gen 4644
gen 4645
mp 4309 4490 4646
intro 4647
mp 4312 4318 4648
intro 4649
mp 4279 1055 4650
intro 4651
gen 4652
mp 4234 4257 4653
intro 4654
dne 4655
intro 4656
intro 4657
intro 4658
gen 4659
gen 4660
gen 4661
gen 4662
mp 868 4217 4663
intro 4664
mp 312 1055 1055
intro 4666
intro 4667
mp 320 1055 4668
intro 4669
dne 4670
mp 312 1055 4671
mp 318 1055 1055
intro 4673
intro 4674
mp 320 1055 4675
intro 4676
dne 4677
+ 470 17
= 4679 4262
imp 4680 89
all 4681
imp 4682 89
= 4457 17
imp 4684 89
all 4685
+ 361 112
+ 3647 127
= 4687 4688
imp 4689 89
all 4690
imp 4691 89
* 8 3611
+ 4693 112
= 4679 4694
spec 4690 8 1055
* 18 3642
+ 4697 127
= 3281 4698
* 5 3611
+ 4700 112
= 1 361
refl 470
law 4703
subst 4702 470 4701 1055 4704
* 17 3642
+ 4706 127
+ 4707 1
= 4708 4698
= 1 112
* 3642 5
= 1 4711
refl 4457
law 4713
subst 4712 4457 17 1055 4714
refl 17
law 4716
subst 4710 17 4457 4715 4717
+ 4707 4711
= 4719 1
* 127 225
* 1 4721
* 1 225
* 5 4721
* 5 225
+ 4725 112
+ 4724 4726
+ 5 4727
+ 4723 4728
+ 4722 4729
+ 1 4730
= 1 4698
= 4698 1
+ 4724 4725
+ 5 4734
+ 4723 4735
+ 4722 4736
+ 1 4737
+ 4738 112
* 225 470
* 5 4740
* 5 470
* 17 4740
* 17 470
+ 4743 4744
+ 17 4745
+ 4742 4746
+ 4741 4747
+ 5 4748
+ 4749 127
= 4750 1
+ 4737 112
+ 1 4752
+ 4748 127
+ 5 4754
= 4755 8
= 4754 1
+ 4736 112
+ 4722 4758
+ 4747 127
+ 4741 4760
+ 4741 1
= 4761 4762
= 4760 1
+ 4735 112
+ 4723 4765
+ 4746 127
+ 4742 4767
+ 4742 1
= 4768 4769
= 4767 1
+ 4734 112
+ 5 4772
+ 4745 127
+ 17 4774
= 4775 25
+ 4745 1
+ 4744 1
+ 4743 4778
= 4777 4779
* 470 361
* 112 4781
+ 4782 5
+ 4783 1
+ 4782 8
= 4784 4785
all 4786
spec 23 4724 1055
spec 4787 4725 4788
spec 4780 112 4789
refl 4773
law 4791
subst 4776 4772 4727 4790 4792
+ 4746 1
+ 17 4777
= 4794 4795
+ 112 8
= 159 4797
all 4798
spec 23 5 1055
spec 4799 4734 4800
spec 4796 112 4801
subst 4771 4773 4728 4793 4802
refl 4766
law 4804
subst 4770 4765 4728 4803 4805
+ 4747 1
+ 4742 4794
= 4807 4808
* 17 361
+ 4810 5
+ 4811 1
+ 4810 8
= 4812 4813
all 4814
spec 23 4723 1055
spec 4815 4735 4816
spec 4809 112 4817
subst 4764 4766 4729 4806 4818
refl 4759
law 4820
subst 4763 4758 4729 4819 4821
+ 4748 1
+ 4741 4807
= 4823 4824
* 17 4781
+ 4826 5
+ 4827 1
+ 4826 8
= 4828 4829
all 4830
spec 23 4722 1055
spec 4831 4736 4832
spec 4825 112 4833
subst 4757 4759 4730 4822 4834
refl 4753
law 4836
subst 4756 4752 4730 4835 4837
+ 4749 1
+ 5 4823
= 4839 4840
spec 23 1 1055
spec 22 4737 4842
spec 4841 112 4843
subst 4751 4753 4731 4838 4844
+ 1 127
= 4698 4846
= 4697 1
+ 4721 225
+ 51 4849
* 13 4850
+ 5 17
+ 4740 470
+ 51 4853
* 4852 4854
= 4855 1
+ 4722 4723
+ 1 4857
+ 4858 4735
+ 4741 4742
+ 5 4860
+ 4861 4746
= 4862 1
+ 4857 4735
+ 1 4864
+ 4860 4746
+ 5 4866
= 4867 8
+ 4860 1
+ 4741 4769
= 4869 4870
spec 4831 4723 4832
spec 4871 4735 4872
refl 4865
law 4874
subst 4868 4864 4737 4873 4875
+ 4861 1
+ 5 4869
= 4877 4878
spec 22 4857 4842
spec 4879 4735 4880
subst 4863 4865 4738 4876 4881
* 1 4850
* 5 4850
+ 4883 4884
* 5 4854
* 17 4854
+ 4886 4887
= 4888 1
+ 4858 4884
+ 4861 4887
= 4891 4877
= 4887 1
* 5 51
* 5 4849
+ 4894 4895
* 17 51
* 17 4853
+ 4897 4898
= 4899 1
+ 5 4895
+ 17 4898
= 4902 25
+ 4740 1
* 17 4904
+ 4743 70
= 4905 4906
* 112 8
+ 148 642
= 4908 4909
all 4910
spec 74 5 1055
spec 4911 4721 4912
spec 4907 225 4913
refl 4901
law 4915
subst 4903 4895 4734 4914 4916
+ 1 4898
= 4899 4918
spec 53 5 1055
refl 4896
law 4921
subst 4919 4894 5 4920 4922
subst 4900 4901 4735 4917 4923
* 17 341
+ 4897 70
= 4925 4926
spec 4911 51 4912
spec 4927 4849 4928
subst 4893 4896 4735 4924 4929
refl 4890
law 4931
subst 4892 4884 4735 4930 4932
+ 1 4887
= 4888 4934
= 4886 1
* 1 4849
+ 52 4937
* 5 4853
+ 4894 4939
= 4940 1
+ 1 4937
+ 5 4939
= 4943 8
* 5 4904
+ 4741 59
= 4945 4946
spec 74 1 1055
spec 73 4721 4948
spec 4947 225 4949
refl 4942
law 4951
subst 4944 4937 4857 4950 4952
+ 1 4939
= 4940 4954
spec 53 1 1055
refl 4938
law 4957
subst 4955 52 1 4956 4958
subst 4941 4942 4858 4953 4959
* 5 341
+ 4894 59
= 4961 4962
spec 73 51 4948
spec 4963 4849 4964
subst 4936 4938 4858 4960 4965
refl 4885
law 4967
subst 4935 4883 4858 4966 4968
subst 4889 4890 4859 4933 4969
* 4852 1
+ 59 70
= 4971 4972
spec 80 1 1055
spec 79 5 4974
spec 4973 4850 4975
subst 4856 4885 4859 4970 4976
subst 4856 4859 4738 4882 4977
* 13 3611
* 4852 3642
= 4980 4971
= 3642 1
+ 4849 51
+ 4853 51
= 4984 1
+ 51 225
+ 4721 4986
+ 4740 341
+ 51 4904
= 4988 4989
+ 4781 8
+ 4781 1
+ 5 4992
= 4991 4993
all 4994
spec 34 4721 1055
spec 4995 51 4996
spec 4990 225 4997
+ 225 51
+ 4721 4999
+ 470 51
+ 4740 5001
= 5002 4904
+ 1 470
= 3005 5004
spec 15 225 1055
spec 5005 51 5006
refl 5000
law 5008
subst 5003 4999 4986 5007 5009
+ 4853 1
+ 4740 3005
= 5011 5012
+ 4781 5
+ 5014 1
= 5015 4991
all 5016
spec 23 4721 1055
spec 5017 225 5018
spec 5013 51 5019
subst 4985 5000 4987 5010 5020
subst 4985 4987 4850 4998 5021
s 4849
= 1 4984
+ 4849 0
s 5025
+ 4853 0
s 5027
= 5028 193
add0 4849
law 5030
refl 5026
law 5032
subst 5029 5025 4849 5031 5033
addS 4849 0
law 5035
subst 4985 5026 5023 5034 5036
refl 4983
law 5038
subst 5024 4983 5023 5037 5039
= 3642 193
= 3641 1
+ 51 127
* 5043 225
* 4986 470
= 5045 1
+ 225 4721
spec 5005 4721 5006
+ 4360 4721
* 51 470
+ 5050 4740
+ 1 4740
= 5051 5052
spec 56 225 1055
refl 5049
law 5055
subst 5053 4360 225 5054 5056
* 4986 1
* 225 1
+ 55 5059
= 5058 5060
+ 51 5
* 5062 1
+ 55 59
= 5063 5064
all 5065
spec 80 51 1055
spec 5066 127 5067
spec 5061 225 5068
subst 5046 5049 5047 5057 5069
subst 5046 5047 4849 5048 5070
* 1 470
= 3641 5072
= 226 1
+ 127 51
+ 1 225
= 2993 5076
spec 15 127 1055
spec 5077 51 5078
= 1 4999
= 4999 1
+ 127 0
s 5082
+ 225 0
s 5084
= 5085 193
add0 127
law 5087
refl 5083
law 5089
subst 5086 5082 127 5088 5090
addS 127 0
law 5092
subst 5081 5083 223 5091 5093
refl 5075
law 5095
subst 5080 5075 223 5094 5096
subst 5074 5075 5043 5079 5097
refl 3610
law 5099
subst 5073 223 5043 5098 5100
subst 5042 5044 4849 5071 5101
refl 3611
law 5103
subst 5041 3610 4849 5102 5104
subst 4982 5023 4983 5040 5105
subst 4982 4983 4850 5022 5106
refl 4979
law 5108
subst 4981 3611 4850 5107 5109
= 4697 3647
spec 4199 1 4200
refl 4693
law 5113
subst 5111 8 13 5112 5114
subst 4848 4979 4851 5110 5115
subst 4848 4851 4738 4978 5116
refl 4694
law 5118
subst 4847 4693 4738 5117 5119
subst 4733 4739 4731 4845 5120
subst 4732 4694 4731 5121 5119
+ 4728 4858
+ 4744 127
+ 4743 5124
+ 17 5125
+ 5126 4861
= 5127 1
+ 4723 4727
+ 4722 5129
+ 1 5130
+ 5 5131
+ 4742 5125
+ 4741 5133
+ 5 5134
+ 17 5135
= 5136 1
+ 5 5130
+ 1 5138
+ 17 5134
+ 5 5140
= 5141 8
= 5140 1
+ 5 5129
+ 4722 5144
+ 17 5133
+ 4741 5146
= 5147 4762
+ 17 4769
+ 4742 25
= 5149 5150
+ 5 113
= 4797 5152
all 5153
spec 34 5 1055
spec 5154 4723 5155
spec 5151 4727 5156
refl 5145
law 5158
subst 5148 5144 4729 5157 5159
+ 17 4762
+ 4741 25
= 5161 5162
spec 5154 4722 5155
spec 5163 5129 5164
subst 5143 5145 4730 5160 5165
refl 5139
law 5167
subst 5142 5138 4730 5166 5168
spec 5154 1 5155
spec 32 5130 5170
subst 5137 5139 4731 5169 5171
+ 4727 4858
+ 5 5173
+ 5125 4861
+ 17 5175
= 5176 25
= 5175 1
+ 4723 4726
+ 4722 5179
+ 1 5180
+ 4724 5181
+ 4742 5124
+ 4741 5183
+ 5 5184
+ 4743 5185
= 5186 1
+ 4724 5180
+ 1 5188
+ 4743 5184
+ 5 5190
= 5191 8
= 5190 1
+ 4724 5179
+ 4722 5194
+ 4743 5183
+ 4741 5196
= 5197 4762
+ 4743 4769
+ 4743 1
+ 4742 5200
= 5199 5201
+ 4782 1
+ 5 5203
= 4785 5204
all 5205
spec 34 4724 1055
spec 5206 4723 5207
spec 5202 4726 5208
refl 5195
law 5210
subst 5198 5194 5129 5209 5211
+ 4743 4762
+ 4741 5200
= 5213 5214
spec 5206 4722 5207
spec 5215 5179 5216
subst 5193 5195 5130 5212 5217
refl 5189
law 5219
subst 5192 5188 5130 5218 5220
+ 4743 8
+ 5 5200
= 5222 5223
spec 5206 1 5207
spec 5224 5180 5225
subst 5187 5189 5131 5221 5226
+ 4726 4858
+ 4724 5228
+ 5124 4861
+ 4743 5230
= 5231 5200
= 5230 1
+ 4723 112
+ 4722 5234
+ 1 5235
+ 4725 5236
+ 4742 127
+ 4741 5238
+ 5 5239
+ 4744 5240
= 5241 1
+ 4725 5235
+ 1 5243
+ 4744 5239
+ 5 5245
= 5246 8
= 5245 1
+ 4725 5234
+ 4722 5249
+ 4744 5238
+ 4741 5251
= 5252 4762
+ 4744 4769
+ 4742 4778
= 5254 5255
* 112 361
+ 5257 8
+ 5257 1
+ 5 5259
= 5258 5260
all 5261
spec 34 4725 1055
spec 5262 4723 5263
spec 5256 112 5264
refl 5250
law 5266
subst 5253 5249 5179 5265 5267
+ 4744 4762
+ 4741 4778
= 5269 5270
spec 5262 4722 5263
spec 5271 5234 5272
subst 5248 5250 5180 5268 5273
refl 5244
law 5275
subst 5247 5243 5180 5274 5276
+ 4744 8
+ 5 4778
= 5278 5279
spec 5262 1 5263
spec 5280 5235 5281
subst 5242 5244 5181 5277 5282
+ 112 4858
+ 4725 5284
+ 127 4861
+ 4744 5286
= 5287 4778
= 5286 1
+ 112 4857
+ 1 5290
+ 127 4860
+ 5 5292
= 5293 8
= 5292 1
+ 112 4723
+ 4722 5296
+ 127 4742
+ 4741 5298
= 5299 4762
= 128 4846
spec 15 112 1055
spec 5301 4723 5302
refl 5297
law 5304
subst 5300 5296 5234 5303 5305
+ 127 4762
+ 4741 128
= 5307 5308
+ 225 8
+ 5 2993
= 5310 5311
all 5312
spec 34 112 1055
spec 5313 4722 5314
spec 5309 4723 5315
subst 5295 5297 5235 5306 5316
refl 5291
law 5318
subst 5294 5290 5235 5317 5319
+ 127 8
+ 5 128
= 5321 5322
spec 5313 1 5314
spec 5323 4857 5324
subst 5289 5291 5236 5320 5325
refl 5285
law 5327
subst 5288 5284 5236 5326 5328
+ 5124 1
+ 4744 128
= 5330 5331
+ 5257 5
+ 5333 1
= 5334 5258
all 5335
spec 23 4725 1055
spec 5336 112 5337
spec 5332 4858 5338
subst 5233 5285 5237 5329 5339
subst 5233 5237 5181 5283 5340
refl 5229
law 5342
subst 5232 5228 5181 5341 5343
+ 5125 1
+ 4743 5330
= 5345 5346
spec 4787 4726 4788
spec 5347 4858 5348
subst 5178 5229 5182 5344 5349
subst 5178 5182 5131 5227 5350
refl 5174
law 5352
subst 5177 5173 5131 5351 5353
+ 5126 1
+ 17 5345
= 5355 5356
spec 4799 4727 4800
spec 5357 4858 5358
subst 5128 5174 5132 5354 5359
subst 5128 5132 4731 5172 5360
+ 4728 4457
+ 5126 4711
= 5363 5355
= 4711 1
* 4850 1
* 4854 5
= 5367 1
* 4849 1
+ 55 5369
* 4853 5
+ 342 5371
= 5372 1
+ 1 5369
+ 5 5371
= 5375 8
= 5371 1
* 4721 1
+ 5378 5059
* 4740 5
* 470 5
+ 5380 5381
= 5382 1
+ 4722 5059
+ 4741 5381
= 5385 4762
* 470 1
= 5387 5072
spec 66 225 1055
spec 5388 1 5389
refl 5384
law 5391
subst 5386 5059 4723 5390 5392
+ 1 5381
= 5382 5394
= 5380 1
* 127 4723
* 225 4742
= 5398 1
* 1 127
* 5400 225
* 4725 1
* 5 5059
= 5402 5403
spec 86 1 1055
spec 85 127 5405
spec 5404 225 5406
* 127 1
* 5408 225
* 225 5
* 5410 470
= 5411 5072
= 5059 4723
spec 66 127 1055
spec 5413 1 5414
refl 5409
law 5416
subst 5412 5408 5400 5415 5417
= 1 5411
* 5410 1
* 225 59
= 5420 5421
* 5381 1
* 470 59
= 5423 5424
all 5425
spec 86 127 1055
spec 5426 1 5427
spec 5422 225 5428
subst 5419 5409 5397 5429 5417
subst 5399 5409 5401 5418 5430
subst 5399 5401 4722 5407 5431
* 127 5059
* 225 5381
= 5434 5059
refl 5433
law 5436
subst 5435 5059 4723 5390 5437
* 4740 1
* 225 5387
= 5439 5440
spec 5426 225 5427
spec 5441 1 5442
subst 5396 5433 5397 5438 5443
subst 5396 5397 4722 5432 5444
refl 5379
law 5446
subst 5395 5378 4722 5445 5447
subst 5383 5384 4857 5393 5448
* 4853 1
+ 5439 5387
= 5450 5451
* 5014 1
* 4781 1
+ 5454 59
= 5453 5455
all 5456
spec 80 4721 1055
spec 5457 225 5458
spec 5452 1 5459
subst 5377 5379 4857 5449 5460
refl 5374
law 5462
subst 5376 5369 4857 5461 5463
+ 1 5371
= 5372 5465
spec 56 1 1055
refl 5370
law 5468
subst 5466 55 1 5467 5469
subst 5373 5374 4858 5464 5470
* 4854 1
+ 55 5450
= 5472 5473
spec 5066 4849 5067
spec 5474 1 5475
subst 5368 5370 4858 5471 5476
= 4711 64
subst 5478 3611 4850 5107 4714
subst 5365 5366 4858 5477 5479
refl 5362
law 5481
subst 5364 4457 4858 5480 5482
+ 1 4711
= 4719 5484
= 4707 1
= 4707 4846
= 4706 1
= 4706 70
refl 4700
law 5490
subst 5489 3611 4850 5107 5491
subst 5488 4884 4735 4930 5492
refl 4701
law 5494
subst 5487 4700 4735 5493 5495
subst 5486 4765 4728 4803 5496
+ 4701 4457
refl 5498
law 5499
subst 5485 4701 4728 5497 5500
subst 4720 5362 5123 5483 5501
subst 4720 5123 4731 5361 5502
subst 4720 4731 4694 5122 5503
subst 4709 4457 17 4718 5504
subst 4699 4701 470 4705 5505
mp 4695 4696 5506
intro 5507
mp 4692 1055 5508
intro 5509
gen 5510
mp 4686 1055 5511
intro 5512
dne 5513
mp 4683 1055 5514
intro 5515
gen 5516
mp 317 4678 5517
intro 5518
dne 5519
mp 801 4672 5520
intro 5521
intro 5522
intro 5523
gen 5524
gen 5525
gen 5526
gen 5527
gen 5528
mp 811 4665 5529
intro 5530
* 127 112
+ 5532 17
* 907 5533
+ 112 5534
= 5535 1
* 5 112
* 1 5537
* 17 112
* 1 5539
* 112 112
* 17 5541
* 1 5542
+ 17 5539
+ 5 5544
+ 5543 5545
+ 5540 5546
+ 5538 5547
+ 64 5548
* 5 5533
+ 5550 112
* 5551 223
+ 5552 17
= 1 5553
= 5553 1
+ 5543 5544
+ 5540 5556
+ 5538 5557
+ 64 5558
+ 5559 5
* 5 17
* 17 127
* 5 5562
* 112 127
* 5 5564
* 127 127
* 112 5566
* 5 5567
+ 112 5564
+ 5568 5569
+ 5565 5570
+ 5563 5571
+ 5561 5572
+ 5573 17
= 5574 1
+ 5558 5
+ 64 5576
+ 5572 17
+ 5561 5578
+ 5561 1
= 5579 5580
= 5578 1
+ 5557 5
+ 5538 5583
+ 5571 17
+ 5563 5585
+ 5563 1
= 5586 5587
= 5585 1
+ 5556 5
+ 5540 5590
+ 5570 17
+ 5565 5592
+ 5565 1
= 5593 5594
= 5592 1
+ 5544 5
+ 5543 5597
+ 5569 17
+ 5568 5599
+ 5568 1
= 5600 5601
= 5599 1
+ 5 5539
+ 17 5604
+ 112 25
+ 17 113
= 5606 5607
all 5323
spec 34 17 1055
spec 5609 5 5610
spec 5608 5539 5611
+ 5539 5
+ 17 5613
+ 5564 17
+ 112 5615
= 5616 113
+ 5564 1
+ 1 5564
= 5618 5619
spec 15 5539 1055
spec 5620 5 5621
refl 5614
law 5623
subst 5617 5613 5604 5622 5624
+ 5569 1
+ 112 5618
= 5626 5627
+ 3083 1
= 5629 5321
all 5630
spec 23 17 1055
spec 5631 5539 5632
spec 5628 5 5633
subst 5603 5614 5605 5625 5634
subst 5603 5605 5545 5612 5635
refl 5598
law 5637
subst 5602 5597 5545 5636 5638
+ 5570 1
+ 5568 5626
= 5640 5641
* 225 225
* 127 5643
* 17 5644
+ 5645 5
+ 5646 1
+ 5645 8
= 5647 5648
all 5649
spec 23 5543 1055
spec 5650 5544 5651
spec 5642 5 5652
subst 5596 5598 5546 5639 5653
refl 5591
law 5655
subst 5595 5590 5546 5654 5656
+ 5571 1
+ 5565 5640
= 5658 5659
* 17 4721
+ 5661 5
+ 5662 1
+ 5661 8
= 5663 5664
all 5665
spec 23 5540 1055
spec 5666 5556 5667
spec 5660 5 5668
subst 5589 5591 5547 5657 5669
refl 5584
law 5671
subst 5588 5583 5547 5670 5672
+ 5572 1
+ 5563 5658
= 5674 5675
* 112 225
* 17 5677
+ 5678 5
+ 5679 1
+ 5678 8
= 5680 5681
all 5682
spec 23 5538 1055
spec 5683 5557 5684
spec 5676 5 5685
subst 5582 5584 5548 5673 5686
refl 5577
law 5688
subst 5581 5576 5548 5687 5689
+ 5573 1
+ 5561 5674
= 5691 5692
+ 5613 1
+ 5539 8
= 5694 5695
all 5696
spec 23 64 1055
spec 5697 5558 5698
spec 5693 5 5699
subst 5575 5577 5549 5690 5700
= 5553 42
= 5552 1
+ 5540 17
+ 64 5704
+ 51 112
* 5705 5706
+ 5565 112
+ 5561 5708
* 5709 5043
= 5710 1
+ 64 5538
+ 5712 5557
+ 5561 5563
+ 5714 1
+ 5561 5587
= 5715 5716
spec 5697 5538 5698
spec 5717 5557 5718
* 64 5706
* 5704 5706
+ 5720 5721
* 5561 5043
* 5708 5043
+ 5723 5724
= 5725 1
+ 5712 5721
+ 5714 5724
= 5728 5715
= 5724 1
+ 5540 5543
+ 5731 5544
+ 5565 5568
+ 5733 1
+ 5565 5601
= 5734 5735
spec 5666 5543 5667
spec 5736 5544 5737
* 5540 5706
* 17 5706
+ 5739 5740
* 5565 5043
* 112 5043
+ 5742 5743
= 5744 1
+ 5731 5740
+ 5733 5743
= 5747 5734
= 5743 1
+ 4897 5539
* 112 51
+ 5751 5564
= 5752 5619
spec 53 17 1055
refl 5750
law 5755
subst 5753 4897 17 5754 5756
* 112 341
+ 5751 642
= 5758 5759
* 127 8
* 127 5
+ 5762 5408
= 5761 5763
all 5764
spec 74 17 1055
spec 5765 51 5766
spec 5760 112 5767
subst 5749 5750 5544 5757 5768
refl 5746
law 5770
subst 5748 5740 5544 5769 5771
+ 1 5743
= 5744 5773
= 5742 1
* 5540 51
* 5540 112
+ 5776 5777
* 5565 51
* 5565 127
+ 5779 5780
= 5781 1
+ 5540 5777
+ 5565 5780
= 5784 5594
= 5780 1
* 5539 112
* 1 5787
* 5564 127
* 5 5789
= 5790 59
* 5564 1
* 112 5408
= 5792 5793
* 5762 1
* 127 59
= 5795 5796
all 5797
spec 86 17 1055
spec 5798 112 5799
spec 5794 112 5800
refl 5788
law 5802
subst 5791 5787 5542 5801 5803
* 5565 1
* 5 5792
= 5805 5806
spec 85 5539 5405
spec 5807 112 5808
subst 5786 5788 5543 5804 5809
refl 5783
law 5811
subst 5785 5777 5543 5810 5812
+ 1 5780
= 5781 5814
spec 53 5540 1055
refl 5778
law 5817
subst 5815 5776 5540 5816 5818
subst 5782 5783 5731 5813 5819
* 5565 341
+ 5779 5805
= 5821 5822
* 5661 8
* 5661 5
* 5661 1
+ 5825 5826
= 5824 5827
all 5828
spec 74 5540 1055
spec 5829 51 5830
spec 5823 112 5831
subst 5775 5778 5731 5820 5832
refl 5741
law 5834
subst 5774 5739 5731 5833 5835
subst 5745 5746 5732 5772 5836
* 5708 1
+ 5805 642
= 5838 5839
* 5662 1
+ 5826 59
= 5841 5842
all 5843
spec 80 5540 1055
spec 5844 17 5845
spec 5840 5706 5846
subst 5730 5741 5732 5837 5847
subst 5730 5732 5557 5738 5848
refl 5727
law 5850
subst 5729 5721 5557 5849 5851
+ 1 5724
= 5725 5853
= 5723 1
* 64 51
* 64 112
+ 5856 5857
* 5561 51
* 5561 127
+ 5859 5860
= 5861 1
+ 64 5857
+ 5561 5860
= 5864 5580
* 5561 1
* 5 70
= 5866 5867
spec 85 5 5405
spec 5868 112 5869
refl 5863
law 5871
subst 5865 5857 5538 5870 5872
+ 1 5860
= 5861 5874
spec 53 64 1055
refl 5858
law 5877
subst 5875 5856 64 5876 5878
subst 5862 5863 5712 5873 5879
* 5561 341
+ 5859 5866
= 5881 5882
* 5539 8
* 5539 5
* 5539 1
+ 5885 5886
= 5884 5887
all 5888
spec 74 64 1055
spec 5889 51 5890
spec 5883 112 5891
subst 5855 5858 5712 5880 5892
refl 5722
law 5894
subst 5854 5720 5712 5893 5895
subst 5726 5727 5713 5852 5896
* 5709 1
+ 5866 5838
= 5898 5899
* 5613 1
+ 5886 59
= 5901 5902
all 5903
spec 80 64 1055
spec 5904 5704 5905
spec 5900 5706 5906
subst 5711 5722 5713 5897 5907
subst 5711 5713 5559 5719 5908
* 5705 246
* 5709 223
= 5911 5898
= 223 1
+ 112 51
spec 5301 51 5302
= 1 5075
= 5075 1
+ 112 0
s 5918
= 5083 193
add0 112
law 5921
refl 5919
law 5923
subst 5920 5918 112 5922 5924
addS 112 0
law 5926
subst 5917 5919 246 5925 5927
refl 5914
law 5929
subst 5916 5914 246 5928 5930
subst 5913 5914 5706 5915 5931
refl 5910
law 5933
subst 5912 246 5706 5932 5934
* 1 223
= 5552 5936
= 5551 1
+ 64 5540
+ 5939 17
+ 5561 5565
+ 5941 1
+ 5561 5594
= 5942 5943
spec 5697 5540 5698
spec 5944 17 5945
= 5551 3281
= 5550 1
* 1 5604
* 5 25
+ 5561 59
= 5950 5951
spec 73 5 4948
spec 5952 5539 5953
= 5550 59
= 5533 1
= 5533 42
= 5408 5400
spec 66 112 1055
spec 5958 17 5959
refl 780
law 5961
subst 5957 698 5539 5960 5962
subst 5956 5613 5604 5622 5963
refl 783
law 5965
subst 5955 780 5604 5964 5966
subst 5948 5949 5939 5954 5967
refl 784
law 5969
subst 5947 783 5939 5968 5970
subst 5938 5940 5705 5946 5971
refl 785
law 5973
subst 5937 784 5705 5972 5974
subst 5703 5910 5707 5935 5975
subst 5703 5707 5559 5909 5976
refl 786
law 5978
subst 5702 785 5559 5977 5979
subst 5555 5560 5549 5701 5980
subst 5554 786 5549 5981 5979
+ 5543 5604
+ 5540 5983
+ 5538 5984
+ 64 5985
+ 17 5986
+ 17 5564
+ 5568 5988
+ 5565 5989
+ 5563 5990
+ 5561 5991
+ 112 5992
= 5993 1
+ 17 5985
+ 64 5995
+ 112 5991
+ 5561 5997
= 5998 5580
= 5997 1
+ 17 5984
+ 5538 6001
+ 112 5990
+ 5563 6003
= 6004 5587
= 6003 1
+ 17 5983
+ 5540 6007
+ 112 5989
+ 5565 6009
= 6010 5594
= 6009 1
+ 5543 5605
+ 112 5988
+ 5568 6014
= 6015 5601
refl 6013
law 6017
subst 6016 5605 5545 5612 6018
+ 112 5601
+ 5568 113
= 6020 6021
spec 5609 5543 5610
spec 6022 5604 6023
subst 6012 6013 5546 6019 6024
refl 6008
law 6026
subst 6011 6007 5546 6025 6027
+ 112 5594
+ 5565 113
= 6029 6030
spec 5609 5540 5610
spec 6031 5983 6032
subst 6006 6008 5547 6028 6033
refl 6002
law 6035
subst 6005 6001 5547 6034 6036
+ 112 5587
+ 5563 113
= 6038 6039
spec 5609 5538 5610
spec 6040 5984 6041
subst 6000 6002 5548 6037 6042
refl 5996
law 6044
subst 5999 5995 5548 6043 6045
+ 112 5580
+ 5561 113
= 6047 6048
spec 5609 64 5610
spec 6049 5985 6050
subst 5994 5996 5549 6046 6051
= 5535 113
= 5534 1
* 1 112
+ 1 6055
+ 51 6056
* 6057 5604
* 5 127
+ 5 6059
+ 51 6060
* 6061 5988
= 6062 1
+ 5538 5731
+ 64 6064
+ 5604 6065
+ 5563 5733
+ 5561 6067
+ 5988 6068
= 6069 1
+ 5543 5539
+ 5540 6071
+ 5538 6072
+ 64 6073
+ 5 6074
+ 5568 5564
+ 5565 6076
+ 5563 6077
+ 5561 6078
+ 17 6079
= 6080 1
+ 5 6073
+ 64 6082
+ 17 6078
+ 5561 6084
= 6085 5580
= 6084 1
+ 5 6072
+ 5538 6088
+ 17 6077
+ 5563 6090
= 6091 5587
= 6090 1
+ 5 6071
+ 5540 6094
+ 17 6076
+ 5565 6096
= 6097 5594
+ 17 5601
+ 5568 25
= 6099 6100
spec 5154 5543 5155
spec 6101 5539 6102
refl 6095
law 6104
subst 6098 6094 5983 6103 6105
+ 17 5594
+ 5565 25
= 6107 6108
spec 5154 5540 5155
spec 6109 6071 6110
subst 6093 6095 5984 6106 6111
refl 6089
law 6113
subst 6092 6088 5984 6112 6114
+ 17 5587
+ 5563 25
= 6116 6117
spec 5154 5538 5155
spec 6118 6072 6119
subst 6087 6089 5985 6115 6120
refl 6083
law 6122
subst 6086 6082 5985 6121 6123
+ 17 5580
+ 5561 25
= 6125 6126
spec 5154 64 5155
spec 6127 6073 6128
subst 6081 6083 5986 6124 6129
+ 5539 6065
+ 5 6131
+ 5564 6068
+ 17 6133
= 6134 25
= 6133 1
+ 5539 6064
+ 64 6137
+ 5564 6067
+ 5561 6139
= 6140 5580
= 6139 1
+ 5539 5731
+ 5538 6143
+ 5564 5733
+ 5563 6145
= 6146 5587
= 6145 1
+ 5539 5543
+ 5540 6149
+ 5564 5568
+ 5565 6151
= 6152 5594
spec 5620 5543 5621
refl 6150
law 6155
subst 6153 6149 6071 6154 6156
+ 5564 5594
+ 5565 5618
= 6158 6159
+ 4721 8
+ 4721 1
+ 5 6162
= 6161 6163
all 6164
spec 34 5539 1055
spec 6165 5540 6166
spec 6160 5543 6167
subst 6148 6150 6072 6157 6168
refl 6144
law 6170
subst 6147 6143 6072 6169 6171
+ 5564 5587
+ 5563 5618
= 6173 6174
spec 6165 5538 6166
spec 6175 5731 6176
subst 6142 6144 6073 6172 6177
refl 6138
law 6179
subst 6141 6137 6073 6178 6180
+ 5564 5580
+ 5561 5618
= 6182 6183
spec 6165 64 6166
spec 6184 6064 6185
subst 6136 6138 6074 6181 6186
refl 6132
law 6188
subst 6135 6131 6074 6187 6189
+ 5988 1
+ 17 5618
= 6191 6192
spec 4799 5539 4800
spec 6193 6065 6194
subst 6070 6132 6075 6190 6195
subst 6070 6075 5986 6130 6196
* 51 5604
* 6056 5604
+ 6198 6199
* 51 5988
* 6060 5988
+ 6201 6202
= 6203 1
+ 5604 6199
+ 5988 6202
= 6206 6191
= 6202 1
+ 5538 5543
+ 5939 6209
+ 5563 5568
+ 5941 6211
= 6212 1
+ 5540 6209
+ 64 6214
+ 5565 6211
+ 5561 6216
= 6217 5580
+ 5565 5587
+ 5563 5594
= 6219 6220
+ 5661 1
+ 5 6222
= 5664 6223
all 6224
spec 34 5540 1055
spec 6225 5538 6226
spec 6221 5543 6227
refl 6215
law 6229
subst 6218 6214 6064 6228 6230
spec 5944 6209 5945
subst 6213 6215 6065 6231 6232
* 6055 5604
+ 5949 6234
* 5 5988
* 6059 5988
+ 6236 6237
= 6238 1
+ 5939 6234
+ 5941 6237
= 6241 5942
= 6237 1
* 6055 5
* 6055 5539
+ 6244 6245
* 6059 17
* 6059 5564
+ 6247 6248
= 6249 1
+ 5538 6245
+ 5563 6248
= 6252 5587
= 6248 1
* 112 5539
* 1 6255
* 127 5564
* 5 6257
= 6258 59
= 6257 1
* 698 112
* 5532 127
= 6262 5400
refl 6261
law 6264
subst 6263 698 5539 5960 6265
= 1 6262
* 5532 1
* 127 642
= 6268 6269
all 5422
spec 86 112 1055
spec 6271 17 6272
spec 6270 112 6273
subst 6267 6261 6255 6274 6265
subst 6260 6261 5787 6266 6275
subst 6260 5787 5542 5801 6276
refl 6256
law 6278
subst 6259 6255 5542 6277 6279
* 6059 1
* 5 5408
= 6281 6282
spec 85 112 5405
spec 6283 5539 6284
subst 6254 6256 5543 6280 6285
refl 6251
law 6287
subst 6253 6245 5543 6286 6288
+ 1 6248
= 6249 6290
= 6247 1
* 1 148
* 5 146
= 6294 59
spec 5958 5 5959
refl 6293
law 6297
subst 6295 148 5537 6296 6298
spec 6283 5 6284
subst 6292 6293 5538 6299 6300
refl 6246
law 6302
subst 6291 6244 5538 6301 6303
subst 6250 6251 6209 6289 6304
* 6059 25
+ 6247 6281
= 6306 6307
* 17 225
* 6309 8
* 6309 5
* 6309 1
+ 6311 6312
= 6310 6313
all 6314
spec 74 6055 1055
spec 6315 5 6316
spec 6308 5539 6317
subst 6243 6246 6209 6305 6318
refl 6240
law 6320
subst 6242 6234 6209 6319 6321
+ 1 6237
= 6238 6323
refl 6235
law 6325
subst 6324 5949 5939 5954 6326
subst 6239 6240 6210 6322 6327
* 6060 1
+ 59 6281
= 6329 6330
spec 79 6055 4974
spec 6331 5604 6332
subst 6208 6235 6210 6328 6333
subst 6208 6210 6065 6233 6334
refl 6205
law 6336
subst 6207 6199 6065 6335 6337
+ 1 6202
= 6203 6339
= 6201 1
* 51 5539
+ 342 6342
* 51 5564
+ 1749 6344
= 6345 1
+ 5 6342
+ 17 6344
= 6348 25
spec 56 5539 1055
refl 6347
law 6351
subst 6349 6342 5539 6350 6352
+ 1 6344
= 6345 6354
spec 56 5 1055
refl 6343
law 6357
subst 6355 342 5 6356 6358
subst 6346 6347 5604 6353 6359
* 51 25
+ 1749 55
= 6361 6362
* 51 8
+ 342 55
= 6364 6365
all 6366
spec 74 51 1055
spec 6367 5 6368
spec 6363 5539 6369
subst 6341 6343 5604 6360 6370
refl 6200
law 6372
subst 6340 6198 5604 6371 6373
subst 6204 6205 6066 6338 6374
* 6061 1
+ 55 6329
= 6376 6377
spec 5066 6056 5067
spec 6378 5604 6379
subst 6063 6200 6066 6375 6380
subst 6063 6066 5986 6197 6381
* 6057 780
* 6061 5533
= 6384 6376
refl 6383
law 6386
subst 6385 780 5604 5964 6387
* 1 5533
= 5534 6389
= 907 1
+ 6056 51
+ 6060 51
= 6393 1
+ 51 6055
+ 1 6395
+ 5 341
+ 51 8
= 6397 6398
spec 34 1 1055
spec 33 51 6400
spec 6399 6055 6401
+ 6055 51
+ 1 6403
+ 6059 51
+ 5 6405
= 6406 8
+ 6059 1
+ 1 6059
= 6408 6409
spec 15 6055 1055
spec 6410 51 6411
refl 6404
law 6413
subst 6407 6403 6395 6412 6414
+ 6060 1
+ 5 6408
= 6416 6417
spec 22 6055 4842
spec 6418 51 6419
subst 6394 6404 6396 6415 6420
subst 6394 6396 6057 6402 6421
s 6056
= 1 6393
+ 6056 0
s 6425
+ 6060 0
s 6427
= 6428 193
add0 6056
law 6430
refl 6426
law 6432
subst 6429 6425 6056 6431 6433
addS 6056 0
law 6435
subst 6394 6426 6423 6434 6436
refl 6392
law 6438
subst 6424 6392 6423 6437 6439
= 907 193
= 231 1
* 5706 1
* 5043 5
= 6444 1
+ 55 642
+ 342 5762
= 6447 1
+ 1 642
+ 5 5762
= 6450 8
spec 5958 1 5959
refl 6449
law 6453
subst 6451 642 6055 6452 6454
+ 1 5762
= 6447 6456
refl 6446
law 6458
subst 6457 55 1 5467 6459
subst 6448 6449 6056 6455 6460
* 5043 1
+ 55 5408
= 6462 6463
spec 5066 112 5067
spec 6464 1 6465
subst 6445 6446 6056 6461 6466
= 231 64
refl 251
law 6469
subst 6468 246 5706 5932 6470
subst 6442 6443 6056 6467 6471
refl 779
law 6473
subst 6441 251 6056 6472 6474
subst 6391 6423 6392 6440 6475
subst 6391 6392 6057 6422 6476
refl 781
law 6478
subst 6390 779 6057 6477 6479
subst 6054 6383 6058 6388 6480
subst 6054 6058 5986 6382 6481
refl 782
law 6483
subst 6053 781 5986 6482 6484
subst 5536 5987 5549 6052 6485
subst 5536 5549 786 5982 6486
gen 6487
gen 6488
gen 6489
gen 6490
mp 791 5531 6491
intro 6492
imp 760 4230
all 6494
imp 6495 89
all 6496
imp 6497 89
imp 204 6498
all 6499
spec 6499 1 1055
spec 92 1 1055
mp 92 6501 6502
intro 6503
imp 263 4230
all 6505
imp 6506 89
all 6507
imp 6508 89
imp 219 6509
imp 6499 6510
all 6511
= 7 0
imp 6513 89
all 6514
imp 6515 89
imp 6516 769
all 6517
imp 6518 89
all 6519
imp 6520 89
imp 97 6521
ind 6499
* 6 112
s 6524
* 6525 1
* 279 0
s 6527
= 6526 6528
imp 6529 89
all 6530
imp 6531 89
imp 6516 6532
all 6533
spec 6519 0 1055
spec 181 1 1055
imp 97 186
imp 360 6537
= 414 17
imp 6539 89
all 6540
imp 6541 89
imp 108 1838
imp 6542 6543
all 6544
spec 125 193 1055
spec 6545 0 6546
spec 6538 1 6547
mp 6516 6548 1055
spec 97 1 1055
mp 97 6549 6550
mp 180 6536 6551
intro 6552
dne 6553
intro 6554
gen 6555
mp 6534 6535 6556
intro 6557
intro 6558
mp 6522 6523 6559
spec 4162 5 4163
mp 102 6561 4165
mp 219 6562 1055
mp 204 1055 6563
= 7 223
imp 6565 89
all 6566
imp 6567 89
* 3642 17
s 6569
= 4240 6570
imp 6571 89
all 6572
imp 6573 89
imp 6568 6574
all 6575
imp 6576 89
all 6577
imp 6578 89
* 725 5
= 6580 4458
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
all 6585
= 113 112
imp 6587 89
all 6588
imp 6589 89
* 831 5
= 6591 4470
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 4221 6598
imp 4396 6599
imp 3640 6600
imp 3637 6601
imp 3165 365
imp 633 6603
all 6604
* 926 5
s 4496
= 6606 6607
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 219 6614
imp 3767 6615
imp 6605 6616
imp 3686 6617
all 6618
= 341 361
imp 6620 89
all 6621
imp 6622 89
imp 713 480
imp 633 6624
all 6625
* 958 5
* 2849 1
s 6628
= 6627 6629
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
imp 219 6636
imp 720 6637
imp 6626 6638
imp 6623 6639
all 6640
all 6641
spec 741 112 1055
spec 6642 17 6643
spec 6619 17 6644
spec 6602 5 6645
mp 709 6646 1055
mp 716 6647 1055
spec 92 17 1055
mp 6590 6648 6649
mp 979 6650 1055
= 7 226
imp 6652 89
all 6653
imp 6654 89
* 4601 17
s 6656
= 4633 6657
imp 6658 89
all 6659
imp 6660 89
imp 6655 6661
all 6662
imp 6663 89
all 6664
imp 6665 89
= 7 471
imp 6667 89
all 6668
imp 6669 89
* 3911 1
* 3942 17
s 6672
= 6671 6673
imp 6674 89
all 6675
imp 6676 89
imp 6670 6677
all 6678
imp 6679 89
all 6680
imp 6681 89
* 127 6657
+ 6683 17
* 4601 6684
s 6685
= 4633 6686
imp 6687 89
all 6688
imp 6689 89
imp 6655 6690
all 6691
* 17 4458
+ 6693 1
spec 6680 6694 1055
* 958 1
= 6696 5
imp 6697 89
all 6698
imp 6699 89
s 4711
* 4294 6701
* 112 6701
+ 6703 5
* 3642 6704
s 6705
= 1 6686
* 4601 1
s 6708
* 127 6709
+ 6710 1
* 4601 6711
s 6712
* 4603 6709
= 6713 6714
* 3942 1
s 6716
* 5 6717
+ 6718 1
* 3942 6719
s 6720
* 3942 5
s 6722
* 6723 6717
= 6721 6724
all 6725
spec 752 3642 1055
spec 6726 112 6727
spec 6715 5 6728
refl 6706
law 6730
subst 6707 6706 6702 6729 6731
= 1 127
imp 6733 89
* 4603 6657
= 4633 6735
imp 6736 89
all 6737
imp 6738 89
* 3942 225
s 6740
= 6696 6741
imp 6742 89
all 6743
imp 6744 89
* 6741 5
= 6696 6746
imp 6747 89
all 6748
imp 6749 89
imp 6745 6750
= 4553 17
imp 6752 89
all 6753
imp 6754 89
= 4553 69
imp 6756 89
all 6757
imp 6758 89
imp 6755 6759
all 6760
* 193 470
s 6762
spec 653 6763 1055
spec 6761 4294 6764
spec 6751 6701 6765
= 7 225
imp 6767 89
all 6768
imp 6769 89
= 6671 6741
imp 6771 89
all 6772
imp 6773 89
imp 4630 6774
spec 6775 1 1055
spec 210 1 1055
spec 209 127 6777
spec 656 1 1055
spec 655 127 6779
mp 6655 6780 1055
mp 3001 6778 6781
mp 6734 6782 1055
mp 6770 6776 6783
mp 4637 6766 6784
mp 6739 1055 6785
intro 6786
* 3942 112
s 6788
* 6741 6789
= 6671 6790
imp 6791 89
all 6792
imp 6793 89
refl 1
law 6795
subst 1051 1 127 1055 6796
* 471 476
s 6798
* 6799 1
= 6800 5
imp 6801 89
all 6802
imp 6803 89
* 6701 4294
= 1 6735
* 4603 1
* 1 4603
= 6807 6808
spec 66 4294 1055
spec 6809 6701 6810
refl 6702
law 6812
subst 6806 6702 6805 6811 6813
* 2819 1
= 6815 6657
imp 6816 89
all 6817
imp 6818 89
= 6800 6789
imp 6820 89
all 6821
imp 6822 89
* 6789 5
= 6800 6824
imp 6825 89
all 6826
imp 6827 89
imp 6823 6828
* 1056 525
s 6830
* 6831 1
= 6832 17
imp 6833 89
all 6834
imp 6835 89
= 6832 69
imp 6837 89
all 6838
imp 6839 89
imp 6836 6840
all 6841
spec 653 2790 1055
spec 6842 6701 6843
spec 6829 4294 6844
* 2790 17
= 6846 6701
spec 6817 17 1055
mp 6847 6848 1055
intro 6849
mp 6819 6845 6850
subst 6804 6805 6702 6814 6851
subst 6794 127 1 6797 6852
mp 6739 1055 6853
intro 6854
mp 6734 6787 6855
intro 6856
dne 6857
subst 6700 6702 6706 6732 6858
intro 6859
gen 6860
mp 6692 6695 6861
intro 6862
mp 6682 1055 6863
intro 6864
gen 6865
mp 6583 1055 6866
intro 6867
dne 6868
mp 6666 1055 6869
intro 6870
gen 6871
mp 6586 6651 6872
intro 6873
dne 6874
mp 6579 1055 6875
intro 6876
gen 6877
mp 6497 6564 6878
intro 6879
dne 6880
intro 6881
intro 6882
gen 6883
mp 6512 6560 6884
mp 6500 6504 6885
intro 6886
intro 6887
gen 6888
gen 6889
mp 778 6493 6890
intro 6891
s 148
* 17 6893
+ 6894 5
* 112 6895
s 6896
= 6897 1
* 17 17
* 5 6899
* 1 6900
* 1 17
+ 6902 5561
+ 6901 6903
+ 51 6904
s 698
* 6906 6893
= 1 6907
= 6907 1
+ 51 5561
+ 51 6902
* 6910 6911
+ 51 5539
+ 51 5537
* 6913 6914
= 6915 1
+ 6901 5561
+ 6911 6917
* 5 5542
+ 6919 5539
+ 6914 6920
= 6921 1
+ 6902 6917
+ 51 6923
+ 5537 6920
+ 51 6925
= 6926 341
+ 6919 1
+ 5537 6928
+ 5537 1
+ 6919 6930
= 6929 6931
+ 5562 8
+ 5562 1
+ 5 6934
= 6933 6935
all 6936
spec 34 6902 1055
spec 6937 6901 6938
spec 6932 5561 6939
refl 6924
law 6941
subst 6927 6923 6904 6940 6942
+ 6914 1
+ 51 6930
= 6944 6945
+ 5062 1
= 6947 6398
all 6948
spec 23 51 1055
spec 6949 6902 6950
spec 6946 6917 6951
subst 6922 6924 6905 6943 6952
* 51 6911
* 5561 6911
+ 6954 6955
* 51 6914
* 5539 6914
+ 6957 6958
= 6959 1
+ 6911 6955
+ 6914 6958
= 6962 6944
= 6958 1
+ 5561 6901
+ 5539 1
+ 1 5539
= 6966 6967
spec 15 5561 1055
spec 6968 6901 6969
* 5561 6902
+ 5859 6971
* 5539 51
* 5539 5537
+ 6973 6974
= 6975 1
+ 5561 6971
+ 5539 6974
= 6978 6966
= 6974 1
* 1 6899
* 5 6981
* 5 5541
* 17 6983
= 6984 1
* 64 6899
spec 5868 6899 5869
* 59 6899
* 69 5541
* 1 5541
= 6989 6990
= 70 6902
spec 66 5 1055
spec 6992 1 6993
refl 6988
law 6995
subst 6991 59 64 6994 6996
= 1 6989
* 148 1
* 112 59
= 6999 7000
all 7001
spec 86 5 1055
spec 7002 1 7003
spec 84 6899 7004
subst 6998 6988 6982 7005 6996
subst 6985 6988 6986 6997 7006
subst 6985 6986 6901 6987 7007
* 17 6902
* 5 7009
* 112 5537
* 17 7011
= 7012 70
= 7011 1
* 6902 17
* 5537 1
* 5 642
= 7016 7017
spec 85 17 5405
spec 7018 17 7019
* 70 17
* 148 112
= 7022 6055
= 642 6055
spec 66 17 1055
spec 7024 1 7025
refl 7021
law 7027
subst 7023 70 6902 7026 7028
= 1 7022
spec 5798 1 5799
spec 7001 17 7031
subst 7030 7021 7009 7032 7028
subst 7014 7021 7015 7029 7033
subst 7014 7015 6981 7020 7034
refl 7010
law 7036
subst 7013 7009 6981 7035 7037
* 17 642
= 5886 7039
spec 7002 17 7003
spec 7040 6902 7041
subst 6980 7010 6982 7038 7042
subst 6980 6982 6901 7008 7043
refl 6977
law 7045
subst 6979 6971 6901 7044 7046
+ 1 6974
= 6975 7048
spec 53 5561 1055
refl 6972
law 7051
subst 7049 5859 5561 7050 7052
subst 6976 6977 6965 7047 7053
* 5539 341
+ 6973 5886
= 7055 7056
* 5564 8
* 5564 5
+ 7059 5792
= 7058 7060
all 7061
spec 74 5561 1055
spec 7062 51 7063
spec 7057 6902 7064
subst 6964 6972 6965 7054 7065
subst 6964 6965 6917 6970 7066
refl 6961
law 7068
subst 6963 6955 6917 7067 7069
+ 1 6958
= 6959 7071
= 6957 1
* 51 51
* 51 6902
+ 7074 7075
* 51 5537
+ 7074 7077
= 7078 1
+ 51 7075
+ 51 7077
= 7081 341
spec 56 6902 1055
refl 7080
law 7084
subst 7082 7075 6902 7083 7085
+ 1 7077
= 7078 7087
spec 56 51 1055
refl 7076
law 7090
subst 7088 7074 51 7089 7091
subst 7079 7080 6911 7086 7092
* 51 341
+ 7074 55
= 7094 7095
spec 6367 51 6368
spec 7096 6902 7097
subst 7073 7076 6911 7093 7098
refl 6956
law 7100
subst 7072 6954 6911 7099 7101
subst 6960 6961 6918 7070 7102
* 6913 1
+ 55 5886
= 7104 7105
spec 5066 5561 5067
spec 7106 6911 7107
subst 6916 6956 6918 7103 7108
subst 6916 6918 6905 6953 7109
* 6910 743
* 6913 6893
= 7112 7104
= 6893 1
+ 6902 51
+ 1 5537
= 6930 7116
spec 15 6902 1055
spec 7117 51 7118
s 6902
+ 5537 51
= 1 7121
= 7121 1
+ 6902 0
s 7124
+ 5537 0
s 7126
= 7127 193
add0 6902
law 7129
refl 7125
law 7131
subst 7128 7124 6902 7130 7132
addS 6902 0
law 7134
subst 7123 7125 7120 7133 7135
refl 7115
law 7137
subst 7122 7115 7120 7136 7138
= 6893 193
refl 743
law 7141
subst 7140 70 6902 7026 7142
subst 7114 7120 7115 7139 7143
subst 7114 7115 6911 7119 7144
refl 7111
law 7146
subst 7113 743 6911 7145 7147
* 1 6893
= 6907 7149
= 6906 1
+ 5561 51
spec 6968 51 6969
s 5561
+ 5539 51
= 1 7155
= 7155 1
+ 5561 0
s 7158
+ 5539 0
s 7160
= 7161 193
add0 5561
law 7163
refl 7159
law 7165
subst 7162 7158 5561 7164 7166
addS 5561 0
law 7168
subst 7157 7159 7154 7167 7169
refl 7152
law 7171
subst 7156 7152 7154 7170 7172
= 6906 193
spec 7024 5 7025
refl 748
law 7176
subst 7174 69 5561 7175 7177
subst 7151 7154 7152 7173 7178
subst 7151 7152 6910 7153 7179
refl 749
law 7181
subst 7150 748 6910 7180 7182
subst 6909 7111 6912 7148 7183
subst 6909 6912 6905 7110 7184
subst 6908 749 6905 7185 7182
+ 6904 51
+ 5537 5539
+ 6919 7188
+ 7189 51
= 7190 1
+ 51 6903
+ 6901 7192
+ 6919 341
+ 51 6928
= 7194 7195
* 17 5567
+ 7197 8
+ 7197 1
+ 5 7199
= 7198 7200
all 7201
spec 34 6901 1055
spec 7202 51 7203
spec 7196 6903 7204
+ 6903 51
+ 6901 7206
+ 7188 51
+ 6919 7208
= 7209 6928
= 7208 1
+ 6902 6910
+ 5537 341
= 7213 6945
spec 6937 51 6938
spec 7214 5561 7215
+ 6902 7152
+ 5537 7155
= 7218 6930
refl 7217
law 7220
subst 7219 7152 6910 7153 7221
+ 7188 1
+ 5537 6966
= 7223 7224
+ 5562 5
+ 7226 1
= 7227 6933
all 7228
spec 23 6902 1055
spec 7229 5561 7230
spec 7225 51 7231
subst 7211 7217 7212 7222 7232
subst 7211 7212 7192 7216 7233
refl 7207
law 7235
subst 7210 7206 7192 7234 7236
+ 7189 1
+ 6919 7223
= 7238 7239
+ 7197 5
+ 7241 1
= 7242 7198
all 7243
spec 23 6901 1055
spec 7244 6903 7245
spec 7240 51 7246
subst 7191 7207 7193 7237 7247
subst 7191 7193 6905 7205 7248
s 6904
= 1 7190
+ 6904 0
s 7252
+ 7189 0
s 7254
= 7255 193
add0 6904
law 7257
refl 7253
law 7259
subst 7256 7252 6904 7258 7260
addS 6904 0
law 7262
subst 7191 7253 7250 7261 7263
refl 7187
law 7265
subst 7251 7187 7250 7264 7266
= 6897 193
= 6896 1
* 1 5561
+ 7270 5
+ 1 7271
* 17 7272
* 5 5539
+ 7274 17
+ 5 7275
* 112 7276
= 7277 1
* 17 7271
+ 70 7279
* 112 7275
+ 148 7281
= 7282 1
+ 6902 7279
+ 5537 7281
= 7285 6930
= 7281 1
* 17 7270
+ 7288 69
* 112 7274
+ 7290 698
= 7291 1
+ 6901 69
+ 6919 698
= 7294 6928
refl 7293
law 7296
subst 7295 69 5561 7175 7297
+ 1 698
= 7291 7299
= 7290 1
* 17 5561
* 1 7302
* 5 6255
= 7304 59
= 6255 1
* 5561 17
spec 7040 17 7041
* 69 17
= 6261 6055
refl 7309
law 7311
subst 7310 69 5561 7175 7312
= 1 6261
* 698 1
* 112 70
= 7315 7316
spec 5798 5 5799
spec 7317 17 7318
subst 7314 7309 7302 7319 7312
subst 7306 7309 7307 7313 7320
subst 7306 7307 6900 7308 7321
refl 7303
law 7323
subst 7305 7302 6900 7322 7324
* 6902 5561
spec 7018 5561 7019
* 70 5561
* 148 5539
= 7329 5540
refl 7328
law 7331
subst 7330 70 6902 7026 7332
= 1 7329
spec 7001 5561 7031
subst 7334 7328 7288 7335 7332
subst 7301 7328 7326 7333 7336
subst 7301 7326 7303 7327 7337
subst 7301 7303 6901 7325 7338
refl 7289
law 7340
subst 7300 7288 6901 7339 7341
subst 7292 7293 6917 7298 7342
+ 7274 1
* 112 7344
+ 7290 642
= 7345 7346
spec 5765 7270 5766
spec 7347 5 7348
subst 7287 7289 6917 7343 7349
refl 7284
law 7351
subst 7286 7279 6917 7350 7352
+ 1 7281
= 7282 7354
refl 7280
law 7356
subst 7355 70 6902 7026 7357
subst 7283 7284 6923 7353 7358
spec 5765 1 5766
spec 4910 7271 7360
subst 7278 7280 6923 7359 7361
subst 7278 6923 6904 6940 7362
= 6896 642
= 6895 1
+ 7271 1
+ 7275 5
= 7367 1
+ 7270 13
+ 7274 8
+ 5 7344
= 7370 7371
* 17 5564
+ 7373 8
+ 7373 1
+ 5 7375
= 7374 7376
all 7377
spec 34 7270 1055
spec 7378 1 7379
spec 7372 5 7380
+ 7270 8
+ 7274 18
= 7383 7344
refl 7382
law 7385
subst 7384 8 13 5112 7386
+ 7275 1
+ 7274 25
= 7388 7389
+ 7373 5
+ 7391 1
= 7392 7374
all 7393
spec 23 7270 1055
spec 7394 5 7395
spec 7390 1 7396
subst 7368 7382 7369 7387 7397
subst 7368 7369 7272 7381 7398
= 6895 13
= 6894 1
* 5 6911
* 17 6914
= 7403 1
+ 5 7270
spec 4199 7270 4200
* 5 6902
+ 4894 7407
* 17 5537
+ 4897 7409
= 7410 1
+ 5 7407
+ 17 7409
= 7413 25
= 7409 1
* 64 17
spec 5868 17 5869
* 59 17
* 69 112
= 7419 6055
refl 7418
law 7421
subst 7420 59 64 6994 7422
= 1 7419
spec 84 17 7004
subst 7424 7418 7407 7425 7422
subst 7415 7418 7416 7423 7426
subst 7415 7416 7270 7417 7427
refl 7412
law 7429
subst 7414 7407 7270 7428 7430
+ 1 7409
= 7410 7432
refl 7408
law 7434
subst 7433 4894 5 4920 7435
subst 7411 7412 7405 7431 7436
spec 4927 6902 4928
subst 7404 7408 7405 7437 7438
subst 7404 7405 7271 7406 7439
= 6894 70
refl 744
law 7442
subst 7441 743 6911 7145 7443
subst 7401 7402 7271 7440 7444
refl 745
law 7446
subst 7400 744 7271 7445 7447
subst 7365 7366 7272 7399 7448
refl 746
law 7450
subst 7364 745 7272 7449 7451
subst 7269 7273 6904 7363 7452
refl 747
law 7454
subst 7268 746 6904 7453 7455
subst 6898 7250 7187 7267 7456
subst 6898 7187 6905 7249 7457
subst 6898 6905 749 7186 7458
gen 7459
gen 7460
gen 7461
mp 753 6892 7462
intro 7463
* 1869 5
* 2790 1
s 7466
= 7465 7467
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
= 58 225
imp 7475 89
all 7476
spec 3639 193 1055
spec 445 1 1055
mp 445 7478 7479
= 113 127
imp 7481 89
all 7482
imp 7483 89
imp 877 186
imp 3478 7485
spec 6545 17 6546
spec 7486 112 7487
+ 193 5
= 7489 17
spec 758 5 1055
+ 6 17
= 7492 1
+ 51 13
+ 168 5
= 1 7495
= 7495 1
+ 51 17
+ 7498 5
= 7499 1
+ 51 18
= 7501 341
refl 6398
law 7503
subst 7502 8 13 5112 7504
+ 7498 1
+ 51 25
= 7506 7507
spec 6949 5 6950
spec 7508 1 7509
subst 7500 6398 7494 7505 7510
= 7495 13
= 168 1
+ 5 51
spec 4199 51 4200
+ 17 51
= 1 7516
= 7516 1
+ 5 0
s 7519
+ 17 0
s 7521
= 7522 193
add0 5
law 7524
refl 7520
law 7526
subst 7523 7519 5 7525 7527
addS 5 0
law 7529
subst 7518 7520 6 7528 7530
refl 7514
law 7532
subst 7517 7514 6 7531 7533
subst 7513 7514 5062 7515 7534
refl 7
law 7536
subst 7512 6 5062 7535 7537
subst 7497 6947 7494 7511 7538
subst 7496 7 7494 7539 7537
+ 341 5
spec 6949 1 6950
spec 6948 5 7542
= 7492 42
= 6 1
+ 1 51
spec 15 1 1055
spec 14 51 7547
= 1 7514
= 7514 1
+ 1 0
s 7551
= 7520 193
add0 1
law 7554
refl 7552
law 7556
subst 7553 7551 1 7555 7557
addS 1 0
law 7559
subst 7550 7552 193 7558 7560
refl 7546
law 7562
subst 7549 7546 193 7561 7563
subst 7545 7546 341 7548 7564
refl 7489
law 7566
subst 7544 193 341 7565 7567
subst 7493 7541 7494 7543 7568
subst 7493 7494 7 7540 7569
subst 7493 7 17 1055 7570
mp 7490 7491 7571
intro 7572
mp 760 7488 7573
mp 7484 7574 1055
mp 4221 7480 7575
* 3789 5
s 6815
= 7577 7578
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
* 1869 1
* 1868 1868
* 1868 7587
s 7588
= 7586 7589
imp 7590 89
all 7591
= 341 1868
imp 7593 89
all 7594
imp 7595 89
spec 696 721 1055
= 341 231
imp 7598 89
all 7599
imp 7600 89
imp 633 7601
imp 4404 7602
spec 640 168 1055
spec 7603 225 7604
mp 4400 7605 4435
mp 3686 7606 1055
mp 7596 7597 7607
* 226 476
s 7609
* 7610 5
s 6800
= 7611 7612
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
* 223 17
* 223 3788
* 7620 7621
+ 7622 5
* 3789 7623
= 7624 7578
imp 7625 89
all 7626
imp 7627 89
* 246 5
* 246 1868
* 7629 7630
+ 7631 1
spec 7617 7632 1055
* 1869 7632
* 2790 7631
s 7635
= 7634 7636
spec 7626 7631 1055
= 7624 1
* 1869 7631
+ 7640 7586
* 3789 7622
+ 7642 7577
= 7643 1
+ 7640 7589
* 3788 3788
* 3788 7646
s 7647
+ 7642 7648
= 7649 1
* 830 7631
s 7651
+ 7640 7652
* 2703 7622
s 7654
+ 7642 7655
= 7656 1
+ 1869 830
* 7658 7631
s 7659
+ 3789 2703
* 7661 7622
s 7662
* 1 7622
s 7664
= 7663 7665
= 1 2819
= 2819 1
+ 246 168
* 7669 470
s 7670
+ 223 246
* 7672 361
s 7673
= 7674 1
+ 1868 830
s 7676
= 1 7661
+ 3789 1
+ 3788 1
s 7680
= 7679 7681
spec 11 1868 1055
spec 7682 830 7683
refl 7658
law 7685
subst 7678 7658 7677 7684 7686
= 7674 193
* 7672 1
+ 234 251
= 7689 7690
+ 226 5
* 7692 1
* 226 1
+ 7694 59
= 7693 7695
all 7696
spec 80 246 1055
spec 7697 168 7698
spec 7691 470 7699
refl 7671
law 7701
subst 7688 7670 7676 7700 7702
subst 7675 7677 7658 7687 7703
* 1 361
s 7705
= 2819 7706
+ 246 17
s 7708
= 1 7672
addS 246 17
law 7711
refl 7669
law 7713
subst 7710 7669 7709 7712 7714
= 226 193
+ 223 112
= 1 7717
refl 7708
law 7719
subst 7718 7708 127 1055 7720
refl 223
law 7722
subst 7716 127 7708 7721 7723
subst 5074 7709 7669 7715 7724
refl 2790
law 7726
subst 7707 223 7669 7725 7727
subst 7668 7671 7658 7704 7728
subst 7667 2790 7658 7729 7727
refl 7660
law 7731
subst 7666 7658 2790 7730 7732
+ 7640 7651
s 7734
+ 7642 7654
s 7736
= 7737 193
= 1 7662
* 7661 1
* 3789 1
* 2703 1
+ 7741 7742
= 7740 7743
+ 7610 5
* 7745 1
* 7610 1
+ 7747 59
= 7746 7748
all 7749
spec 80 1869 1055
spec 7750 830 7751
spec 7744 7631 7752
refl 7659
law 7754
subst 7739 7659 7734 7753 7755
refl 7735
law 7757
subst 7738 7734 7659 7756 7758
addS 7640 7651
law 7760
subst 7657 7735 7660 7759 7761
subst 7657 7660 7636 7733 7762
+ 7642 193
= 7649 7764
= 1 7654
= 7654 1
* 168 7629
* 470 7630
* 7768 7769
* 361 7621
* 1 7771
= 7772 7647
* 246 7620
= 1 7774
= 7774 1
* 168 5
* 246 7777
* 246 17
* 223 7779
= 7780 234
refl 7778
law 7782
subst 7781 7777 470 1055 7783
+ 7274 5537
+ 5561 7785
+ 5 7786
= 1 7780
= 7780 1
+ 5 5561
* 5706 7790
* 5043 5544
= 7792 1
+ 7790 7785
+ 5544 1
+ 17 6966
= 7795 7796
spec 4799 5561 4800
spec 7797 7785 7798
* 51 7790
* 112 7790
+ 7800 7801
* 51 5544
* 127 5544
+ 7803 7804
= 7805 1
+ 7790 7801
+ 5544 7804
= 7808 7795
= 7804 1
+ 5537 7274
+ 1 5562
= 6934 7812
spec 15 5537 1055
spec 7813 7274 7814
* 112 5561
+ 148 7816
* 127 5539
+ 146 7818
= 7819 1
+ 5537 7816
+ 5562 7818
= 7822 6934
= 7818 1
* 5 698
* 17 5532
= 7826 70
refl 7825
law 7828
subst 7827 698 5539 5960 7829
* 5537 17
* 5562 1
* 17 5408
= 7832 7833
spec 7002 112 7003
spec 7834 17 7835
* 148 17
* 146 112
= 7838 6055
refl 7837
law 7840
subst 7839 148 5537 6296 7841
= 1 7838
* 146 1
* 127 70
= 7844 7845
spec 6271 5 6272
spec 7846 17 7847
subst 7843 7837 7816 7848 7841
subst 7824 7837 7831 7842 7849
subst 7824 7831 7825 7836 7850
subst 7824 7825 7274 7830 7851
refl 7821
law 7853
subst 7823 7816 7274 7852 7854
+ 1 7818
= 7819 7856
refl 7817
law 7858
subst 7857 148 5537 6296 7859
subst 7820 7821 7811 7855 7860
* 127 25
+ 146 5408
= 7862 7863
* 225 8
+ 5410 5059
= 7865 7866
all 7867
spec 74 112 1055
spec 7868 5 7869
spec 7864 5561 7870
subst 7810 7817 7811 7861 7871
subst 7810 7811 7785 7815 7872
refl 7807
law 7874
subst 7809 7801 7785 7873 7875
+ 1 7804
= 7805 7877
= 7803 1
* 51 5561
+ 342 7880
+ 1749 6342
= 7882 1
+ 5 7880
+ 17 6342
= 7885 25
spec 56 5561 1055
refl 7884
law 7888
subst 7886 7880 5561 7887 7889
+ 1 6342
= 7882 7891
refl 7881
law 7893
subst 7892 342 5 6356 7894
subst 7883 7884 7790 7890 7895
spec 6363 5561 6369
subst 7879 7881 7790 7896 7897
refl 7802
law 7899
subst 7878 7800 7790 7898 7900
subst 7806 7807 7794 7876 7901
spec 6464 7790 6465
subst 7793 7802 7794 7902 7903
subst 7793 7794 7787 7799 7904
* 5706 7777
* 5043 7779
= 7907 6462
= 7779 1
* 7498 5
* 5706 17
= 7911 1
+ 342 69
+ 1749 698
= 7914 1
+ 5 69
+ 17 698
= 7917 25
refl 7916
law 7919
subst 7918 69 5561 7175 7920
= 7914 7299
refl 7913
law 7923
subst 7922 342 5 6356 7924
subst 7915 7916 7790 7921 7925
= 6443 6446
spec 5066 17 5067
spec 7927 5 7928
subst 7912 7913 7790 7926 7929
= 7779 6902
= 246 1
spec 3282 51 3283
= 1 5914
= 5914 1
= 5919 193
add0 17
law 7937
refl 7522
law 7939
subst 7936 7521 17 7938 7940
addS 17 0
law 7942
subst 7935 7522 168 7941 7943
refl 7516
law 7945
subst 7934 7516 168 7944 7946
subst 7932 7516 7498 7933 7947
refl 7777
law 7949
subst 7931 168 7498 7948 7950
subst 7909 7910 7790 7930 7951
refl 7906
law 7953
subst 7908 7777 7790 7952 7954
* 1 7779
= 7780 7956
subst 7957 246 5706 5932 7783
subst 7789 7906 7791 7955 7958
subst 7789 7791 7787 7905 7959
subst 7788 7778 7787 7960 7783
+ 5 5537
* 7498 7962
+ 17 5562
* 5706 7964
= 7965 1
+ 5561 7274
+ 7962 7967
+ 5539 7373
+ 7964 7969
= 7970 1
+ 5537 7967
+ 5 7972
+ 5562 7969
+ 17 7974
= 7975 25
= 7974 1
+ 5561 7811
+ 5562 7373
+ 5539 7979
= 7980 6966
refl 7978
law 7982
subst 7981 7811 7785 7815 7983
+ 5562 6966
+ 5539 6934
= 7985 7986
+ 5677 8
+ 5677 1
+ 5 7989
= 7988 7990
all 7991
spec 34 5537 1055
spec 7992 5561 7993
spec 7987 7274 7994
subst 7977 7978 7786 7984 7995
refl 7973
law 7997
subst 7976 7972 7786 7996 7998
+ 7964 1
+ 17 6934
= 8000 8001
spec 4799 5537 4800
spec 8002 7967 8003
subst 7971 7973 7787 7999 8004
* 51 7962
* 17 7962
+ 8006 8007
* 51 7964
* 112 7964
+ 8009 8010
= 8011 1
+ 7962 8007
+ 7964 8010
= 8014 8000
= 8010 1
+ 69 7409
* 112 5562
+ 698 8018
= 8019 1
+ 5561 7409
+ 5539 8018
= 8022 6966
= 8018 1
* 5561 112
spec 7040 112 7041
* 698 127
= 8027 5400
refl 7419
law 8029
subst 8028 69 5561 7175 8030
= 1 8027
spec 7317 112 7318
subst 8032 7419 7409 8033 8030
subst 8024 7419 8025 8031 8034
subst 8024 8025 7274 8026 8035
refl 8021
law 8037
subst 8023 7409 7274 8036 8038
+ 1 8018
= 8019 8040
refl 8017
law 8042
subst 8041 69 5561 7175 8043
subst 8020 8021 7967 8039 8044
* 112 25
+ 698 642
= 8046 8047
spec 5765 5 5766
spec 8048 5537 8049
subst 8016 8017 7967 8045 8050
refl 8013
law 8052
subst 8015 8007 7967 8051 8053
+ 1 8010
= 8011 8055
= 8009 1
+ 342 7077
* 51 5562
+ 1749 8059
= 8060 1
+ 5 7077
+ 17 8059
= 8063 25
spec 56 5537 1055
refl 8062
law 8066
subst 8064 7077 5537 8065 8067
+ 1 8059
= 8060 8069
refl 8058
law 8071
subst 8070 342 5 6356 8072
subst 8061 8062 7962 8068 8073
spec 6363 5537 6369
subst 8057 8058 7962 8074 8075
refl 8008
law 8077
subst 8056 8006 7962 8076 8078
subst 8012 8013 7968 8054 8079
spec 7927 7962 7928
subst 7966 8008 7968 8080 8081
subst 7966 7968 7787 8005 8082
* 7498 7629
* 5706 7620
= 8085 6443
= 7620 1
* 5706 5
* 5043 17
= 8089 1
+ 342 148
+ 1749 146
= 8092 1
+ 5 148
+ 17 146
= 8095 25
refl 8094
law 8097
subst 8096 148 5537 6296 8098
+ 1 146
= 8092 8100
refl 8091
law 8102
subst 8101 342 5 6356 8103
subst 8093 8094 7962 8099 8104
spec 6464 5 6465
subst 8090 8091 7962 8105 8106
= 7620 6902
refl 7629
law 8109
subst 8108 246 5706 5932 8110
subst 8087 8088 7962 8107 8111
refl 8084
law 8113
subst 8086 7629 7962 8112 8114
* 1 7620
= 7774 8116
refl 7768
law 8118
subst 8117 168 7498 7948 8119
subst 7776 8084 7963 8115 8120
subst 7776 7963 7787 8083 8121
subst 7776 7787 7778 7961 8122
subst 7776 7778 1868 7784 8123
subst 7775 7768 1868 8124 8119
* 3788 1
= 8126 7647
= 1 7771
= 7771 1
* 470 246
* 8130 1868
* 361 223
* 8132 3788
* 1 3788
= 8133 8134
* 361 1
= 8136 7705
spec 66 470 1055
spec 8137 246 8138
refl 8131
law 8140
subst 8135 8130 1868 8139 8141
= 1 8133
* 8132 1
* 361 234
= 8144 8145
* 476 5
* 8147 1
* 476 59
= 8148 8149
all 8150
spec 86 470 1055
spec 8151 246 8152
spec 8146 1868 8153
subst 8143 8131 7769 8154 8141
subst 8129 8131 7587 8142 8155
refl 7769
law 8157
subst 8128 7769 7587 8156 8158
refl 7588
law 8160
subst 8127 7587 7769 8159 8161
subst 7773 1868 7768 8125 8162
* 7620 1
* 2703 8164
* 7774 8136
= 8165 8166
* 2749 59
* 476 1
* 231 8169
= 8168 8170
all 8171
* 226 17
* 8173 59
* 542 70
= 8174 8175
all 8176
all 8177
spec 704 168 1055
spec 8178 470 8179
spec 8172 7629 8180
spec 8167 7630 8181
subst 7767 7770 7588 8163 8182
refl 7651
law 8184
subst 7766 7651 7588 8183 8185
refl 7645
law 8187
subst 7765 7588 7651 8186 8188
subst 7650 7653 7636 7763 8189
+ 7642 1
= 7643 8191
refl 7641
law 8193
subst 8192 7586 7589 1055 8194
subst 7644 7645 7636 8190 8195
+ 7622 1
* 3789 8197
+ 7642 7741
= 8198 8199
* 7610 8
+ 7611 7747
= 8201 8202
all 8203
spec 74 1869 1055
spec 8204 7631 8205
spec 8200 1 8206
subst 7639 7641 7636 8196 8207
mp 7637 7638 8208
intro 8209
mp 7628 7633 8210
intro 8211
mp 7619 1055 8212
intro 8213
gen 8214
mp 7592 7608 8215
intro 8216
dne 8217
mp 7585 1055 8218
intro 8219
gen 8220
mp 7477 7576 8221
intro 8222
dne 8223
mp 7474 1055 8224
intro 8225
gen 8226
mp 218 1055 8227
intro 8228
dne 8229
intro 8230
intro 8231
intro 8232
intro 8233
gen 8234
gen 8235
gen 8236
gen 8237
mp 742 7464 8238
intro 8239
* 5532 69
= 8241 1
* 112 83
* 112 69
* 127 8244
= 8245 1
* 112 5867
* 146 148
= 1 8248
spec 7846 70 7847
refl 700
law 8251
subst 8249 700 8247 8250 8252
= 8245 5408
= 8244 1
* 17 148
= 1 8256
= 8256 1
= 8256 70
refl 5867
law 8260
subst 8259 70 6902 7026 8261
subst 8258 7407 7270 7428 8262
subst 8257 5867 7270 8263 8261
* 17 64
= 7816 1
* 1 69
= 7825 59
refl 8267
law 8269
subst 8268 69 5561 7175 8270
* 6902 5
spec 7018 5 7019
* 70 5
= 7837 6902
refl 8274
law 8276
subst 8275 70 6902 7026 8277
= 1 7837
spec 7001 5 7031
subst 8279 8274 8265 8280 8277
subst 8266 8274 8272 8278 8281
subst 8266 8272 8267 8273 8282
subst 8266 8267 7270 8271 8283
= 8244 642
refl 83
law 8286
subst 8285 59 64 6994 8287
subst 8255 8265 7270 8284 8288
subst 8255 7270 5867 8264 8289
refl 8243
law 8291
subst 8254 83 5867 8290 8292
subst 8246 8247 700 8253 8293
spec 6270 59 6273
subst 8242 8243 700 8294 8295
gen 8296
gen 8297
gen 8298
gen 8299
mp 705 8240 8300
intro 8301
spec 687 1 1055
mp 633 8303 1055
* 168 1
* 17 6899
s 8306
= 8305 8307
imp 8308 89
all 8309
imp 8310 89
s 59
* 6 8312
= 8313 691
spec 8309 8312 1055
s 64
* 193 8316
* 1 1
* 1 8318
s 8319
= 8317 8320
subst 2202 5 193 1055 2204
* 6 5
s 8323
* 374 8324
= 8325 1
+ 8318 8319
+ 8318 8327
+ 8318 8328
+ 1 8329
+ 1 8330
+ 1 8331
+ 51 8332
+ 51 8333
* 193 193
* 193 8335
s 8336
* 6 6
* 6 8338
s 8339
= 1 8340
= 8340 1
+ 8333 51
+ 689 690
+ 689 8344
+ 689 8345
+ 5 8346
+ 5 8347
+ 5 8348
+ 51 8349
+ 8350 51
= 8351 1
+ 8332 51
+ 51 8353
+ 8349 51
+ 51 8355
= 8356 341
= 8355 1
+ 51 8331
+ 1 8359
spec 6399 8331 6401
+ 8331 51
+ 1 8362
+ 8348 51
+ 5 8364
= 8365 8
= 8364 1
+ 51 8330
+ 1 8368
spec 6399 8330 6401
+ 8330 51
+ 1 8371
+ 8347 51
+ 5 8373
= 8374 8
= 8373 1
+ 51 8329
+ 1 8377
spec 6399 8329 6401
+ 8329 51
+ 1 8380
+ 8346 51
+ 5 8382
= 8383 8
= 8382 1
+ 51 8328
+ 8318 8386
+ 689 341
+ 689 1
+ 51 8389
= 8388 8390
+ 6899 8
+ 6899 1
+ 5 8393
= 8392 8394
all 8395
spec 34 8318 1055
spec 8396 51 8397
spec 8391 8328 8398
+ 8328 51
+ 8318 8400
+ 8345 51
+ 689 8402
= 8403 8389
= 8402 1
+ 51 8327
+ 8318 8406
spec 8391 8327 8398
+ 8327 51
+ 8318 8409
+ 8344 51
+ 689 8411
= 8412 8389
= 8411 1
+ 51 8319
+ 8318 8415
spec 8391 8319 8398
+ 8319 51
+ 8318 8418
+ 690 51
+ 689 8420
= 8421 8389
+ 690 1
+ 1 690
= 8423 8424
spec 15 8319 1055
spec 8425 51 8426
refl 8419
law 8428
subst 8422 8418 8415 8427 8429
+ 8344 1
+ 689 8423
= 8431 8432
+ 6899 5
+ 8434 1
= 8435 8392
all 8436
spec 23 8318 1055
spec 8437 8319 8438
spec 8433 51 8439
subst 8414 8419 8416 8430 8440
subst 8414 8416 8406 8417 8441
refl 8410
law 8443
subst 8413 8409 8406 8442 8444
+ 8345 1
+ 689 8431
= 8446 8447
spec 8437 8327 8438
spec 8448 51 8449
subst 8405 8410 8407 8445 8450
subst 8405 8407 8386 8408 8451
refl 8401
law 8453
subst 8404 8400 8386 8452 8454
+ 8346 1
+ 689 8446
= 8456 8457
spec 8437 8328 8438
spec 8458 51 8459
subst 8385 8401 8387 8455 8460
subst 8385 8387 8377 8399 8461
refl 8381
law 8463
subst 8384 8380 8377 8462 8464
+ 8347 1
+ 5 8456
= 8466 8467
spec 22 8329 4842
spec 8468 51 8469
subst 8376 8381 8378 8465 8470
subst 8376 8378 8368 8379 8471
refl 8372
law 8473
subst 8375 8371 8368 8472 8474
+ 8348 1
+ 5 8466
= 8476 8477
spec 22 8330 4842
spec 8478 51 8479
subst 8367 8372 8369 8475 8480
subst 8367 8369 8359 8370 8481
refl 8363
law 8483
subst 8366 8362 8359 8482 8484
+ 8349 1
+ 5 8476
= 8486 8487
spec 22 8331 4842
spec 8488 51 8489
subst 8358 8363 8360 8485 8490
subst 8358 8360 8333 8361 8491
refl 8354
law 8493
subst 8357 8353 8333 8492 8494
+ 8350 1
+ 51 8486
= 8496 8497
spec 6949 8332 6950
spec 8498 51 8499
subst 8352 8354 8334 8495 8500
s 8333
= 1 8351
+ 8333 0
s 8504
+ 8350 0
s 8506
= 8507 193
add0 8333
law 8509
refl 8505
law 8511
subst 8508 8504 8333 8510 8512
addS 8333 0
law 8514
subst 8352 8505 8502 8513 8515
refl 8343
law 8517
subst 8503 8343 8502 8516 8518
= 8340 193
= 8339 1
+ 1 8318
+ 1 8522
+ 51 8523
* 341 8524
+ 5 689
+ 5 8526
+ 51 8527
* 5062 8528
= 8529 1
+ 1 8328
+ 8524 8531
+ 5 8345
+ 8528 8533
= 8534 1
+ 8523 8531
+ 51 8536
+ 8527 8533
+ 51 8538
= 8539 341
= 8538 1
+ 8522 8531
+ 1 8542
+ 8526 8533
+ 5 8544
= 8545 8
= 8544 1
+ 8318 8531
+ 1 8548
+ 689 8533
+ 5 8550
= 8551 8
+ 689 8
+ 5 8389
= 8553 8554
spec 8396 1 8397
spec 8555 8328 8556
refl 8549
law 8558
subst 8552 8548 8330 8557 8559
+ 8526 1
= 8561 8554
spec 22 8318 4842
spec 8562 8531 8563
subst 8547 8549 8331 8560 8564
refl 8543
law 8566
subst 8546 8542 8331 8565 8567
+ 8527 1
+ 5 8561
= 8569 8570
spec 22 8522 4842
spec 8571 8531 8572
subst 8541 8543 8332 8568 8573
refl 8537
law 8575
subst 8540 8536 8332 8574 8576
+ 8528 1
+ 51 8569
= 8578 8579
spec 6949 8523 6950
spec 8580 8531 8581
subst 8535 8537 8333 8577 8582
* 51 8524
* 1 8524
+ 8584 8585
* 51 8528
* 5 8528
+ 8587 8588
= 8589 1
+ 8524 8585
+ 8528 8588
= 8592 8578
= 8588 1
* 1 8523
+ 52 8595
* 5 8527
+ 4894 8597
= 8598 1
+ 1 8595
+ 5 8597
= 8601 8
= 8597 1
* 1 8522
+ 8318 8604
* 5 8526
+ 689 8606
= 8607 8389
* 5 8
+ 689 59
= 8609 8610
spec 73 1 4948
spec 8611 8318 8612
refl 8605
law 8614
subst 8608 8604 8327 8613 8615
spec 8611 8522 8612
subst 8603 8605 8328 8616 8617
refl 8600
law 8619
subst 8602 8595 8328 8618 8620
+ 1 8597
= 8598 8622
refl 8596
law 8624
subst 8623 52 1 4956 8625
subst 8599 8600 8531 8621 8626
spec 4963 8523 4964
subst 8594 8596 8531 8627 8628
refl 8591
law 8630
subst 8593 8585 8531 8629 8631
+ 1 8588
= 8589 8633
= 8587 1
* 51 8523
+ 7074 8636
* 51 8527
+ 7074 8638
= 8639 1
+ 51 8636
+ 51 8638
= 8642 341
= 8638 1
* 51 8522
+ 55 8645
* 51 8526
+ 342 8647
= 8648 1
+ 1 8645
+ 5 8647
= 8651 8
= 8647 1
* 51 8318
+ 55 8654
* 51 689
+ 342 8656
= 8657 1
+ 1 8654
+ 5 8656
= 8660 8
spec 56 8318 1055
refl 8659
law 8663
subst 8661 8654 8318 8662 8664
+ 1 8656
= 8657 8666
refl 8655
law 8668
subst 8667 55 1 5467 8669
subst 8658 8659 8522 8665 8670
spec 6367 1 6368
spec 6366 8318 8672
subst 8653 8655 8522 8671 8673
refl 8650
law 8675
subst 8652 8645 8522 8674 8676
+ 1 8647
= 8648 8678
refl 8646
law 8680
subst 8679 55 1 5467 8681
subst 8649 8650 8523 8677 8682
spec 6366 8522 8672
subst 8644 8646 8523 8683 8684
refl 8641
law 8686
subst 8643 8636 8523 8685 8687
+ 1 8638
= 8639 8689
refl 8637
law 8691
subst 8690 7074 51 7089 8692
subst 8640 8641 8524 8688 8693
spec 7096 8523 7097
subst 8635 8637 8524 8694 8695
refl 8586
law 8697
subst 8634 8584 8524 8696 8698
subst 8590 8591 8532 8632 8699
spec 5066 1 5067
spec 5065 8524 8701
subst 8530 8586 8532 8700 8702
subst 8530 8532 8333 8583 8703
* 341 8335
* 5062 8338
= 8706 5063
= 8338 1
* 341 341
* 5062 5062
= 8710 1
+ 341 8522
spec 6948 8522 7542
* 1 341
+ 7094 8714
* 51 5062
* 5 5062
+ 8716 8717
= 8718 1
+ 341 8714
+ 5062 8717
= 8721 6947
= 8717 1
+ 52 8318
+ 4894 689
+ 1 689
= 8725 8726
refl 8724
law 8728
subst 8727 52 1 4956 8729
spec 4963 1 4964
subst 8723 8724 8522 8730 8731
refl 8720
law 8733
subst 8722 8714 8522 8732 8734
+ 1 8717
= 8718 8736
= 8716 1
+ 7074 342
= 8739 1
+ 51 55
+ 51 342
= 8742 341
refl 8741
law 8744
subst 8743 55 1 5467 8745
+ 1 342
= 8739 8747
refl 7095
law 8749
subst 8748 7074 51 7089 8750
subst 8740 8741 341 8746 8751
spec 7096 1 7097
subst 8738 7095 341 8752 8753
refl 8715
law 8755
subst 8737 7094 341 8754 8756
subst 8719 8720 8712 8735 8757
spec 5065 341 8701
subst 8711 8715 8712 8758 8759
subst 8711 8712 8524 8713 8760
* 341 193
* 5062 6
= 8763 5063
refl 8762
law 8765
subst 8764 193 341 7565 8766
* 1 6
= 8338 8768
refl 8335
law 8770
subst 8769 193 341 7565 8771
subst 8708 8762 8709 8767 8772
subst 8708 8709 8524 8761 8773
refl 8705
law 8775
subst 8707 8335 8524 8774 8776
* 1 8338
= 8339 8778
refl 8336
law 8780
subst 8779 193 341 7565 8781
subst 8521 8705 8525 8777 8782
subst 8521 8525 8333 8704 8783
refl 8337
law 8785
subst 8520 8336 8333 8784 8786
subst 8342 8502 8343 8519 8787
subst 8342 8343 8334 8501 8788
subst 8341 8337 8334 8789 8786
+ 51 341
+ 51 8522
* 8791 8792
+ 51 5062
+ 51 8526
* 8794 8795
= 8796 1
+ 1 8531
+ 51 8798
+ 8792 8799
+ 5 8533
+ 51 8801
+ 8795 8802
= 8803 1
+ 8522 8799
+ 51 8805
+ 8526 8802
+ 51 8807
= 8808 341
= 8807 1
+ 8318 8799
+ 1 8811
+ 689 8802
+ 5 8813
= 8814 8
= 8813 1
+ 8318 8798
+ 51 8817
+ 689 8801
+ 51 8819
= 8820 341
= 8819 1
spec 8555 8531 8556
subst 8822 8549 8331 8560 8823
refl 8818
law 8825
subst 8821 8817 8331 8824 8826
spec 8391 8798 8398
subst 8816 8818 8359 8827 8828
refl 8812
law 8830
subst 8815 8811 8359 8829 8831
spec 8562 8799 8563
subst 8810 8812 8360 8832 8833
subst 8810 8360 8333 8361 8834
refl 8806
law 8836
subst 8809 8805 8333 8835 8837
+ 8795 1
+ 51 8561
= 8839 8840
spec 6949 8522 6950
spec 8841 8799 8842
subst 8804 8806 8334 8838 8843
* 51 8792
* 341 8792
+ 8845 8846
* 51 8795
* 5062 8795
+ 8848 8849
= 8850 1
+ 8792 8846
+ 8795 8849
= 8853 8839
= 8849 1
+ 1 8327
+ 8792 8856
+ 5 8344
+ 8795 8858
= 8859 1
+ 8522 8856
+ 51 8861
+ 8526 8858
+ 51 8863
= 8864 341
= 8863 1
+ 8318 8856
+ 1 8867
+ 689 8858
+ 5 8869
= 8870 8
spec 8555 8327 8556
refl 8868
law 8873
subst 8871 8867 8531 8872 8874
spec 8562 8856 8563
subst 8866 8868 8798 8875 8876
refl 8862
law 8878
subst 8865 8861 8798 8877 8879
spec 8841 8856 8842
subst 8860 8862 8799 8880 8881
* 1 8792
+ 8845 8883
* 5 8795
+ 8848 8885
= 8886 1
+ 8792 8883
+ 8795 8885
= 8889 8839
= 8885 1
+ 52 8604
+ 4894 8606
= 8893 1
+ 1 8604
+ 5 8606
= 8896 8
refl 8895
law 8898
subst 8897 8604 8327 8613 8899
+ 1 8606
= 8893 8901
refl 8892
law 8903
subst 8902 52 1 4956 8904
subst 8894 8895 8856 8900 8905
spec 4963 8522 4964
subst 8891 8892 8856 8906 8907
refl 8888
law 8909
subst 8890 8883 8856 8908 8910
+ 1 8885
= 8886 8912
= 8848 1
+ 7074 8645
+ 7074 8647
= 8916 1
+ 51 8645
+ 51 8647
= 8919 341
refl 8918
law 8921
subst 8920 8645 8522 8674 8922
= 8916 8678
refl 8915
law 8925
subst 8924 7074 51 7089 8926
subst 8917 8918 8792 8923 8927
spec 7096 8522 7097
subst 8914 8915 8792 8928 8929
refl 8884
law 8931
subst 8913 8845 8792 8930 8932
subst 8887 8888 8857 8911 8933
spec 5065 8792 8701
subst 8855 8884 8857 8934 8935
subst 8855 8857 8799 8882 8936
refl 8852
law 8938
subst 8854 8846 8799 8937 8939
+ 1 8849
= 8850 8941
refl 8847
law 8943
subst 8942 8845 8792 8930 8944
subst 8851 8852 8800 8940 8945
* 8794 1
+ 55 5063
= 8947 8948
spec 5066 341 5067
spec 8949 8792 8950
subst 8797 8847 8800 8946 8951
subst 8797 8800 8334 8844 8952
* 193 1
s 8954
* 8791 8955
* 8794 8324
= 8957 8947
= 8324 1
+ 8522 51
+ 8526 51
= 8961 1
+ 51 8318
+ 1 8963
spec 6399 8318 6401
+ 8318 51
+ 1 8966
+ 689 51
+ 5 8968
= 8969 8
= 8389 8726
spec 15 8318 1055
spec 8971 51 8972
refl 8967
law 8974
subst 8970 8966 8963 8973 8975
spec 8562 51 8563
subst 8962 8967 8964 8976 8977
subst 8962 8964 8792 8965 8978
s 8522
= 1 8961
+ 8522 0
s 8982
+ 8526 0
s 8984
= 8985 193
add0 8522
law 8987
refl 8983
law 8989
subst 8986 8982 8522 8988 8990
addS 8522 0
law 8992
subst 8962 8983 8980 8991 8993
refl 8960
law 8995
subst 8981 8960 8980 8994 8996
= 8324 193
= 8323 1
* 341 1
* 5062 5
= 9001 1
+ 55 8318
+ 342 689
= 9004 8726
refl 9003
law 9006
subst 9005 55 1 5467 9007
spec 5065 1 8701
subst 9002 9003 8522 9008 9009
= 8323 64
refl 8954
law 9012
subst 9011 193 341 7565 9013
subst 8999 9000 8522 9010 9014
refl 8955
law 9016
subst 8998 8954 8522 9015 9017
subst 8959 8980 8960 8997 9018
subst 8959 8960 8792 8979 9019
refl 8956
law 9021
subst 8958 8955 8792 9020 9022
* 1 8324
= 8325 9024
s 193
= 374 1
+ 341 51
+ 5062 51
= 9029 1
+ 51 7546
+ 51 7514
= 9032 341
refl 9031
law 9034
subst 9033 7546 341 7548 9035
spec 6948 51 7542
subst 9030 9031 8791 9036 9037
s 341
= 1 9029
+ 341 0
s 9041
+ 5062 0
s 9043
= 9044 193
add0 341
law 9046
refl 9042
law 9048
subst 9045 9041 341 9047 9049
addS 341 0
law 9051
subst 9030 9042 9039 9050 9052
refl 9028
law 9054
subst 9040 9028 9039 9053 9055
= 374 193
refl 9026
law 9058
subst 9057 193 341 7565 9059
subst 9027 9039 9028 9056 9060
subst 9027 9028 8791 9038 9061
* 9026 8955
refl 9063
law 9064
subst 9025 9026 8791 9062 9065
subst 8326 8956 8793 9023 9066
subst 8326 8793 8334 8953 9067
subst 8326 8334 8337 8790 9068
subst 8321 193 5 8322 9069
mp 8314 8315 9070
intro 9071
mp 8311 1055 9072
intro 9073
gen 9074
mp 196 8304 9075
intro 9076
dne 9077
intro 9078
gen 9079
mp 697 8302 9080
intro 9081
spec 198 1 1055
= 0 1
imp 9084 89
imp 633 9085
spec 189 0 1055
spec 9086 1 9087
mp 633 9088 1055
subst 1051 1 0 1055 6796
mp 9084 9089 9090
intro 9091
mp 192 9083 9092
intro 9093
gen 9094
mp 688 9082 9095
intro 9096
= 8 246
imp 9098 89
all 9099
imp 9100 89
imp 9101 672
imp 633 9102
all 9103
imp 9104 676
imp 9105 89
imp 9106 89
imp 633 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
imp 684 9112
all 9113
= 8 0
imp 9115 89
all 9116
imp 9117 89
imp 9118 672
imp 633 9119
all 9120
imp 9121 200
imp 9122 89
imp 9123 89
imp 633 9124
imp 9125 89
imp 9126 89
all 9127
imp 9128 89
ind 684
= 59 168
imp 9131 89
all 9132
imp 9133 89
imp 9118 9134
imp 633 9135
all 9136
imp 102 89
imp 9137 9138
imp 9139 89
imp 9140 89
imp 445 9141
imp 9142 89
spec 9127 193 1055
mp 445 1055 7479
= 341 0
imp 9146 89
all 9147
imp 9148 89
spec 181 0 1055
imp 108 633
imp 629 9151
all 9152
spec 125 51 1055
spec 9153 1 9154
spec 9152 0 9155
mp 633 9156 1055
mp 9118 9157 1055
mp 9149 9150 9158
intro 9159
dne 9160
intro 9161
intro 9162
gen 9163
mp 9137 1055 9164
mp 102 9165 4165
intro 9166
mp 9140 9145 9167
intro 9168
mp 9143 9144 9169
intro 9170
mp 9129 9130 9171
= 8 223
imp 9173 89
all 9174
imp 9175 89
imp 9176 672
imp 633 9177
all 9178
imp 877 89
imp 9179 9180
imp 9181 89
imp 9182 89
imp 633 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
* 5 168
= 341 9189
imp 9190 89
all 9191
imp 9192 89
* 17 246
= 59 9194
imp 9195 89
all 9196
imp 9197 89
imp 9101 9198
imp 633 9199
all 9200
= 113 9189
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
imp 9201 9206
imp 9207 89
imp 9208 89
imp 9193 9209
imp 9210 89
spec 9186 8768 1055
= 341 168
imp 9213 89
all 9214
imp 9215 89
spec 640 1 1055
spec 639 6 9217
mp 633 9218 1055
spec 445 5 1055
mp 9216 9219 9220
mp 9193 1055 9221
= 1 168
imp 9223 89
= 70 112
imp 9225 89
all 9226
imp 9227 89
= 70 148
imp 9229 89
all 9230
imp 9231 89
imp 9228 9232
spec 653 1 1055
spec 652 5 9234
spec 9233 168 9235
imp 713 369
imp 633 9237
spec 9238 1 1055
mp 633 9239 1055
spec 655 17 6779
spec 209 168 6777
mp 9101 9242 1055
mp 9224 9243 1055
mp 263 9241 9244
mp 668 9240 9245
mp 672 9236 9246
mp 9198 1055 9247
intro 9248
= 64 9189
spec 9196 5 1055
= 6902 9194
subst 1051 1 168 1055 6796
* 1 246
= 251 9254
spec 66 168 1055
spec 9255 5 9256
subst 9252 168 1 9253 9257
mp 9250 9251 9258
intro 9259
mp 9198 1055 9260
intro 9261
mp 9224 9249 9262
intro 9263
dne 9264
intro 9265
intro 9266
gen 9267
mp 9201 1055 9268
= 8 9189
imp 9270 89
all 9271
imp 9272 89
spec 3274 1 3275
spec 4345 8768 9274
mp 121 9275 1055
spec 663 1 1055
spec 662 6 9277
mp 9216 9278 9220
mp 9273 9276 9279
mp 9205 9269 9280
intro 9281
mp 9208 9222 9282
intro 9283
mp 9211 9212 9284
intro 9285
intro 9286
mp 121 1055 1055
intro 9288
intro 9289
mp 677 1055 9290
intro 9291
dne 9292
mp 121 9287 9293
intro 9294
mp 675 1055 1055
intro 9296
intro 9297
mp 677 1055 9298
intro 9299
dne 9300
mp 675 9295 9301
intro 9302
mp 678 1055 1055
intro 9304
intro 9305
mp 680 1055 9306
intro 9307
dne 9308
mp 678 9303 9309
intro 9310
mp 680 1055 3456
intro 9312
dne 9313
mp 633 9311 9314
intro 9315
mp 681 9316 1055
mp 9188 1055 9317
intro 9318
gen 9319
mp 683 1055 9320
intro 9321
dne 9322
intro 9323
gen 9324
mp 9114 9172 9325
gen 9326
mp 686 9097 9327
intro 9328
+ 4897 1
= 9330 69
imp 9331 89
all 9332
imp 9333 89
= 25 4897
imp 9335 89
all 9336
imp 9337 89
= 113 5751
imp 9339 89
all 9340
imp 9341 89
+ 5751 1
= 9343 5
imp 9344 89
all 9345
imp 9346 89
imp 9347 121
imp 9342 9348
spec 4346 4894 4347
spec 9349 59 9350
= 5 4894
imp 2147 121
spec 110 5 1055
spec 9353 4894 9354
= 1 4897
refl 4894
law 9357
subst 9356 4894 5 4920 9358
mp 9352 9355 9359
mp 9338 9351 9360
= 9343 148
imp 9362 89
all 9363
imp 9364 89
imp 633 9365
imp 6590 9366
= 147 5762
imp 9368 89
all 9369
imp 9370 89
imp 108 9371
imp 4396 9372
all 9373
= 2993 112
imp 9375 89
all 9376
imp 9377 89
* 225 17
+ 9379 1
= 9380 148
imp 9381 89
all 9382
imp 9383 89
imp 108 9384
imp 9378 9385
all 9386
all 9387
spec 157 5 1055
spec 9388 5 9389
spec 9374 51 9390
spec 9367 1 9391
mp 3491 9392 3493
mp 633 9393 1055
mp 9334 9361 9394
intro 9395
gen 9396
gen 9397
mp 664 9329 9398
intro 9399
+ 7516 1
= 9401 7514
imp 9402 89
all 9403
imp 9404 89
= 5629 18
imp 9406 89
all 9407
imp 9408 89
imp 9409 4343
all 9410
spec 166 5 1055
spec 9411 1 9412
spec 164 51 9413
= 169 7514
imp 9415 89
all 9416
imp 9417 89
= 9401 168
imp 9419 89
all 9420
imp 9421 89
+ 5914 1
= 9423 246
imp 9424 89
all 9425
imp 9426 89
= 9423 5
imp 9428 89
all 9429
imp 9430 89
imp 1838 9431
imp 9427 9432
+ 5075 1
= 9434 17
imp 9435 89
all 9436
imp 9437 89
= 9434 5
imp 9439 89
all 9440
imp 9441 89
imp 108 9442
imp 9438 9443
all 9444
spec 125 7514 1055
spec 9445 6 9446
spec 9433 7546 9447
= 7514 6
imp 7518 9431
spec 110 7514 1055
spec 9450 6 9451
refl 6
law 9453
subst 9223 6 5062 7535 9454
subst 7518 5062 6 9455 7515
mp 9449 9452 9456
mp 9422 9448 9457
= 7 7514
imp 9459 89
all 9460
imp 9461 89
= 414 168
imp 9463 89
all 9464
imp 9465 89
imp 186 1838
imp 9466 9467
spec 3554 193 3555
spec 9468 7546 9469
mp 173 9470 1055
= 193 7546
imp 7545 186
spec 110 193 1055
spec 9473 7546 9474
subst 7549 7546 341 7548 7563
subst 7545 341 7546 9476 7565
mp 9472 9475 9477
mp 9462 9471 9478
mp 9418 9458 9479
mp 9405 9414 9480
intro 9481
gen 9482
gen 9483
mp 657 9400 9484
intro 9485
= 5408 698
imp 9487 89
all 9488
imp 9489 89
* 112 64
= 9491 69
spec 9488 64 1055
* 127 5561
= 9494 1
* 642 5
* 5762 17
= 9497 6902
refl 9496
law 9499
subst 9498 642 17 1055 9500
= 1 9497
spec 6271 1 6272
spec 5797 5 9503
subst 9502 9496 9491 9504 9500
subst 9495 9496 69 9501 9505
mp 9492 9493 9506
intro 9507
mp 9490 1055 9508
intro 9509
gen 9510
mp 645 1055 9511
intro 9512
dne 9513
intro 9514
gen 9515
gen 9516
gen 9517
mp 654 9486 9518
intro 9519
+ 7074 1
= 9521 69
imp 9522 89
all 9523
imp 9524 89
= 341 7074
imp 9526 89
all 9527
imp 9528 89
= 9521 5
imp 9530 89
all 9531
imp 9532 89
imp 9533 633
imp 9529 9534
spec 9153 7074 9154
spec 9535 59 9536
= 51 7074
= 51 1
imp 9539 633
spec 110 51 1055
spec 9540 7074 9541
= 1 7074
refl 7074
law 9544
subst 9543 7074 51 7089 9545
mp 9538 9542 9546
mp 9529 9537 9547
= 9521 148
imp 9549 89
all 9550
imp 9551 89
imp 633 9552
imp 815 9553
= 4415 5762
imp 9555 89
all 9556
imp 9557 89
imp 108 9558
imp 709 9559
all 9560
spec 4430 5 4431
spec 9561 51 9562
spec 9554 1 9563
mp 629 9564 1055
mp 633 9565 1055
mp 9525 9548 9566
intro 9567
intro 9568
gen 9569
gen 9570
mp 641 9520 9571
intro 9572
imp 1116 104
imp 1447 9574
all 9575
all 9576
imp 623 9577
all 9578
imp 360 489
all 9580
all 9581
= 224 343
imp 9583 89
all 9584
imp 9585 89
+ 348 127
= 17 9587
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
imp 9586 9592
imp 9593 89
imp 9594 89
imp 9582 9595
imp 9596 89
imp 9597 89
imp 356 9598
imp 9599 89
imp 9600 89
all 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
imp 9582 427
imp 9607 89
imp 9608 89
imp 356 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 9617 104
imp 9606 9618
all 9619
all 9620
ind 623
imp 360 538
all 9623
all 9624
imp 9625 427
imp 9626 89
imp 9627 89
imp 356 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
all 9634
imp 9635 89
imp 9636 191
spec 440 17 1055
spec 9637 1 9638
mp 9617 9639 1055
subst 1051 1 0 9640 6796
spec 9637 5 9638
mp 9606 9642 1055
subst 2147 0 1 9641 9643
intro 9644
intro 9645
gen 9646
gen 9647
mp 9621 9622 9648
= 17 193
imp 1358 9650
imp 1450 2147
imp 9652 89
imp 9651 9653
imp 9654 89
imp 9655 89
imp 1351 9656
imp 9657 89
imp 9658 89
all 9659
imp 3308 1211
all 9661
all 9662
= 414 3291
imp 9664 89
all 9665
imp 9666 89
+ 3296 112
= 17 9668
imp 9669 89
all 9670
imp 9671 89
imp 9672 89
imp 9667 9673
imp 9674 89
imp 9675 89
imp 9663 9676
imp 9677 89
imp 9678 89
imp 356 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
imp 9684 89
all 9685
imp 9686 89
imp 1355 370
imp 365 9688
all 9689
imp 9690 194
imp 9690 89
imp 9692 104
imp 9693 89
imp 9691 9694
imp 9695 89
imp 9696 89
imp 9687 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
imp 1190 9702
imp 480 577
all 9704
imp 9705 194
imp 9705 89
imp 9707 104
imp 9708 89
imp 9706 9709
imp 9710 89
imp 9711 89
imp 1308 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 1463 9717
all 9718
spec 594 112 1055
spec 9719 17 9720
spec 9703 5 9721
mp 1447 9722 1055
imp 9690 9650
imp 9692 2147
imp 9725 89
imp 9724 9726
imp 9727 89
imp 9728 89
imp 9687 9729
imp 9730 89
imp 9731 89
all 9732
imp 1908 1283
all 9734
all 9735
* 1117 5
s 9737
= 414 9738
imp 9739 89
all 9740
imp 9741 89
* 1 9738
+ 9743 112
= 17 9744
imp 9745 89
all 9746
imp 9747 89
imp 9748 89
imp 9742 9749
imp 9750 89
imp 9751 89
imp 9736 9752
imp 9753 89
imp 9754 89
imp 356 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
imp 1636 194
imp 1651 104
imp 9765 89
imp 9764 9766
imp 9767 89
imp 9768 89
imp 9763 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
imp 1266 9774
imp 475 1283
all 9776
all 9777
imp 9778 509
imp 9779 89
imp 9780 89
imp 356 9781
imp 9782 89
imp 9783 89
all 9784
imp 9785 89
imp 9786 89
all 9787
imp 9788 89
= 59 2060
imp 9790 89
all 9791
imp 9792 89
imp 9793 371
all 9794
imp 9795 391
imp 9795 89
imp 9797 405
imp 9798 89
imp 9796 9799
imp 9800 89
imp 292 9801
imp 524 9802
all 9803
all 9804
imp 9805 557
imp 9806 89
imp 9807 89
imp 356 9808
imp 9809 89
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
all 9814
imp 9815 89
imp 529 577
all 9817
imp 9818 194
imp 9818 89
imp 9820 104
imp 9821 89
imp 9819 9822
imp 9823 89
imp 9824 89
imp 9816 9825
imp 9826 89
imp 9827 89
all 9828
imp 9829 89
imp 9789 9830
all 9831
spec 594 127 1055
spec 9832 112 9833
spec 9775 5 9834
mp 1166 9835 1055
= 112 17
mp 9725 1055 1055
intro 9838
intro 9839
mp 9727 1055 9840
intro 9841
dne 9842
mp 9692 9843 1055
subst 4710 17 1 9844 4717
= 224 3291
imp 9846 89
all 9847
imp 9848 89
+ 3296 127
= 17 9850
imp 9851 89
all 9852
imp 9853 89
imp 9854 89
imp 9849 9855
imp 9856 89
imp 9857 89
imp 9663 9858
imp 9859 89
imp 9860 89
imp 356 9861
imp 9862 89
imp 9863 89
all 9864
imp 9865 89
imp 9866 89
all 9867
imp 9868 89
= 1483 9738
imp 9870 89
all 9871
imp 9872 89
+ 9743 225
= 17 9874
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
imp 9873 9879
imp 9880 89
imp 9881 89
imp 9736 9882
imp 9883 89
imp 9884 89
imp 356 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
all 9891
imp 9892 89
imp 9763 2147
imp 9893 9894
= 169 1198
imp 9896 89
all 9897
imp 9898 89
imp 9899 9802
all 9900
all 9901
* 1193 5
s 9903
= 224 9904
imp 9905 89
all 9906
imp 9907 89
* 1 9904
+ 9909 127
= 17 9910
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
imp 9908 9915
imp 9916 89
imp 9917 89
imp 9902 9918
imp 9919 89
imp 9920 89
imp 356 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
all 9927
imp 9928 89
= 414 9904
imp 9930 89
all 9931
imp 9932 89
+ 9909 112
= 17 9934
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
imp 9933 9939
imp 9940 89
imp 9941 89
imp 9902 9942
imp 9943 89
imp 9944 89
imp 356 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
imp 9953 104
imp 9929 9954
all 9955
spec 9956 5 1055
spec 9895 1 9957
mp 9869 9958 1055
mp 9687 9959 1055
subst 2147 1 17 9845 9960
= 112 6
imp 9690 9962
= 112 5
imp 9692 9964
imp 9965 89
imp 9963 9966
mp 9965 1055 1055
intro 9968
intro 9969
mp 9967 1055 9970
intro 9971
dne 9972
mp 9692 9973 1055
subst 3995 5 17 9961 9974
mp 9837 1055 9975
intro 9976
mp 9724 1055 1055
intro 9978
intro 9979
mp 9727 1055 9980
intro 9981
dne 9982
mp 9690 9983 1055
subst 4710 17 193 9984 4717
= 168 193
subst 9986 5 1 9960 9454
subst 7513 193 17 9985 9987
mp 9963 1055 1055
intro 9989
intro 9990
mp 9967 1055 9991
intro 9992
dne 9993
mp 9690 9994 1055
subst 3995 6 17 9988 9995
mp 9837 1055 9996
intro 9997
mp 9692 9977 9998
intro 9999
dne 10000
intro 10001
mp 9728 1055 1055
intro 10003
intro 10004
mp 9730 1055 10005
intro 10006
dne 10007
mp 9728 10002 10008
intro 10009
mp 9687 1055 1055
intro 10011
intro 10012
mp 9730 1055 10013
intro 10014
dne 10015
mp 9687 10010 10016
intro 10017
mp 9731 10018 1055
mp 9837 1055 10019
intro 10020
gen 10021
mp 9733 9836 10022
intro 10023
dne 10024
intro 10025
mp 9655 1055 1055
intro 10027
intro 10028
mp 9657 1055 10029
intro 10030
dne 10031
mp 9655 10026 10032
intro 10033
mp 1351 1055 1055
intro 10035
intro 10036
mp 9657 1055 10037
intro 10038
dne 10039
mp 1351 10034 10040
intro 10041
mp 9658 10042 1055
mp 37 1055 10043
intro 10044
gen 10045
mp 9660 9723 10046
intro 10047
dne 10048
intro 10049
intro 10050
gen 10051
gen 10052
intro 10053
gen 10054
mp 9579 9649 10055
gen 10056
mp 625 9573 10057
intro 10058
imp 9660 89
= 112 193
imp 9690 10061
= 112 1
imp 9692 10063
imp 10064 89
imp 10062 10065
imp 10066 89
imp 10067 89
imp 9687 10068
imp 10069 89
imp 10070 89
all 10071
imp 10072 89
s 8173
= 7 10074
imp 10075 89
all 10076
imp 10077 89
* 1 10074
+ 10079 5
= 112 10080
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
imp 10078 10085
imp 10086 89
imp 10087 89
all 10088
imp 1669 89
all 10090
imp 10091 89
all 10092
spec 468 5 1055
spec 10093 1 10094
spec 466 112 10095
= 127 193
imp 1636 10097
imp 1651 3995
imp 10099 89
imp 10098 10100
imp 10101 89
imp 10102 89
imp 9763 10103
imp 10104 89
imp 10105 89
all 10106
imp 10107 89
spec 10106 1 1055
= 127 349
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
imp 347 10114
imp 10115 89
= 470 285
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
imp 283 10121
imp 10122 89
= 470 384
imp 10124 89
all 10125
imp 10126 89
imp 10127 89
imp 382 10128
imp 10129 89
imp 1128 10130
= 470 398
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
imp 397 10136
imp 10137 89
imp 1130 10138
imp 10139 89
imp 10131 10140
imp 10141 89
imp 10123 10142
imp 1321 10143
all 10144
all 10145
= 169 1326
imp 10147 89
all 10148
imp 10149 89
+ 1331 17
= 127 10151
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
imp 10150 10156
imp 10157 89
imp 10158 89
imp 10146 10159
imp 10160 89
imp 10161 89
imp 10116 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
spec 9685 17 1055
= 341 1750
imp 10169 89
all 10170
imp 10171 89
+ 1755 0
= 112 10173
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
imp 10172 10178
imp 10179 89
* 376 127
s 10181
= 375 10182
imp 10183 89
all 10184
imp 10185 89
* 1 10182
+ 10187 6
= 225 10188
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
imp 10186 10193
imp 10194 89
imp 531 10195
= 7 10182
imp 10197 89
all 10198
imp 10199 89
+ 10187 5
= 225 10201
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
imp 10200 10206
imp 10207 89
imp 533 10208
imp 10209 89
imp 10196 10210
imp 10211 89
imp 986 10212
imp 524 10213
all 10214
all 10215
imp 10216 10088
imp 10217 89
imp 10218 89
imp 10180 10219
imp 10220 89
spec 10165 5 1055
mp 10180 1055 1055
= 414 1117
imp 10224 89
all 10225
imp 10226 89
imp 1126 577
all 10228
* 1014 225
s 10230
= 375 10231
imp 10232 89
all 10233
imp 10234 89
* 1 10231
+ 10236 6
= 470 10237
imp 10238 89
all 10239
imp 10240 89
imp 10241 89
imp 10235 10242
imp 10243 89
imp 10229 10244
imp 10229 89
= 7 10231
imp 10247 89
all 10248
imp 10249 89
+ 10236 5
= 470 10251
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
imp 10250 10256
imp 10257 89
imp 10246 10258
imp 10259 89
imp 10245 10260
imp 10261 89
imp 2788 10262
imp 10227 10263
* 376 470
s 10265
= 375 10266
imp 10267 89
all 10268
imp 10269 89
* 1 10266
+ 10271 6
= 361 10272
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
imp 10270 10277
imp 10278 89
imp 1204 10279
= 7 10266
imp 10281 89
all 10282
imp 10283 89
+ 10271 5
= 361 10285
imp 10286 89
all 10287
imp 10288 89
imp 10289 89
imp 10284 10290
imp 10291 89
imp 1206 10292
imp 10293 89
imp 10280 10294
imp 10295 89
imp 844 10296
imp 1197 10297
all 10298
spec 10299 5 1055
spec 10264 1 10300
= 3020 1056
imp 10302 89
all 10303
imp 10304 89
imp 3040 1838
imp 3335 10306
spec 3554 470 3555
spec 10307 471 10308
mp 524 10309 1055
spec 102 470 1055
mp 10305 10310 10311
mp 1060 10301 10312
mp 986 10313 1055
intro 10314
intro 10315
gen 10316
gen 10317
mp 10216 1055 10318
mp 10087 10319 1055
intro 10320
mp 10218 10223 10321
intro 10322
mp 10221 10222 10323
intro 10324
mp 10167 10168 10325
intro 10326
mp 9687 1055 10327
* 1065 17
s 10329
= 375 10330
imp 10331 89
all 10332
imp 10333 89
* 1 10330
+ 10335 6
= 112 10336
imp 10337 89
all 10338
imp 10339 89
imp 10340 89
imp 10334 10341
imp 10342 89
= 224 10330
imp 10344 89
all 10345
imp 10346 89
+ 10335 127
= 112 10348
imp 10349 89
all 10350
imp 10351 89
imp 10352 89
imp 10347 10353
imp 10354 89
* 1139 112
s 10356
= 1483 10357
imp 10358 89
all 10359
imp 10360 89
* 1 10357
+ 10362 225
= 127 10363
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
imp 10361 10368
imp 10369 89
= 7 10357
imp 10371 89
all 10372
imp 10373 89
+ 10362 5
= 127 10375
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
imp 10374 10380
imp 10381 89
imp 10382 3995
imp 10370 10383
* 1215 127
s 10385
= 169 10386
imp 10387 89
all 10388
imp 10389 89
* 1 10386
+ 10391 17
= 225 10392
imp 10393 89
all 10394
imp 10395 89
imp 10396 89
imp 10390 10397
imp 10398 89
= 7 10386
imp 10400 89
all 10401
imp 10402 89
+ 10391 5
= 225 10404
imp 10405 89
all 10406
imp 10407 89
imp 10408 89
imp 10403 10409
imp 10410 89
imp 10411 104
imp 10399 10412
all 10413
imp 2788 104
imp 2776 10415
all 10416
all 10417
= 361 314
imp 10419 89
all 10420
imp 10421 89
imp 10422 89
imp 312 10423
imp 10424 89
= 361 326
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
imp 325 10430
imp 10431 89
imp 10432 104
imp 10425 10433
all 10434
all 10435
all 10436
spec 339 17 1055
spec 10437 5 10438
spec 10418 223 10439
spec 10414 112 10440
spec 10384 193 10441
mp 10355 10442 1055
imp 9690 10343
= 7 10330
imp 10445 89
all 10446
imp 10447 89
+ 10335 5
= 112 10449
imp 10450 89
all 10451
imp 10452 89
imp 10453 89
imp 10448 10454
imp 10455 89
imp 9692 10456
imp 10457 89
imp 10444 10458
= 1483 226
imp 10460 89
all 10461
imp 10462 89
= 1572 471
imp 10464 89
all 10465
imp 10466 89
* 471 112
s 10468
= 7 10469
imp 10470 89
all 10471
imp 10472 89
* 1 10469
+ 10474 5
= 127 10475
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
imp 10473 10480
imp 10481 89
= 375 10357
imp 10483 89
all 10484
imp 10485 89
+ 10362 6
= 127 10487
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
imp 10486 10492
imp 10493 89
imp 1636 10494
imp 1651 10382
imp 10496 89
imp 10495 10497
imp 10498 89
imp 10482 10499
imp 10467 10500
imp 1060 10213
all 10502
spec 10503 127 1055
spec 10501 1 10504
spec 92 223 1055
mp 10463 10505 10506
mp 10087 10507 1055
mp 10444 1055 1055
intro 10509
intro 10510
mp 10459 10508 10511
intro 10512
dne 10513
mp 9690 10514 1055
mp 10343 10443 10515
intro 10516
mp 10062 1055 10517
spec 10384 1 10441
mp 10355 10519 1055
mp 10457 1055 1055
intro 10521
intro 10522
mp 10459 10508 10523
intro 10524
dne 10525
mp 9692 10526 1055
mp 10456 10520 10527
intro 10528
mp 10064 10518 10529
intro 10530
mp 10067 10328 10531
intro 10532
mp 10070 10109 10533
intro 10534
mp 10108 1055 10535
intro 10536
gen 10537
mp 10089 10096 10538
intro 10539
dne 10540
intro 10541
mp 508 1055 1055
intro 10543
intro 10544
mp 510 1055 10545
intro 10546
dne 10547
mp 508 10542 10548
intro 10549
mp 492 1055 1055
intro 10551
intro 10552
mp 510 1055 10553
intro 10554
dne 10555
mp 492 10550 10556
intro 10557
mp 511 1055 1055
intro 10559
intro 10560
mp 513 1055 10561
intro 10562
dne 10563
mp 511 10558 10564
intro 10565
mp 513 1055 2520
intro 10567
dne 10568
mp 356 10566 10569
intro 10570
mp 514 10571 1055
mp 10073 1055 10572
intro 10573
gen 10574
mp 516 1055 10575
intro 10576
dne 10577
mp 10060 1055 10578
intro 10579
gen 10580
mp 519 1055 10581
intro 10582
dne 10583
intro 10584
gen 10585
gen 10586
gen 10587
mp 595 10059 10588
intro 10589
imp 301 89
all 10591
+ 792 5
= 10593 17
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
imp 325 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
* 193 5
spec 457 10604 1055
spec 10603 17 10605
imp 333 89
all 10607
imp 10608 89
spec 10607 1 1055
= 10593 225
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
imp 325 10615
imp 10616 89
imp 10617 333
* 722 1
+ 10619 5
= 10620 470
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
imp 1511 10625
imp 10626 89
imp 10627 1520
all 10628
= 294 361
imp 10630 89
all 10631
imp 10632 89
imp 10633 89
imp 283 10634
imp 10635 89
= 361 285
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
imp 283 10641
imp 10642 89
imp 10636 10643
all 10644
all 10645
spec 462 112 1055
spec 10646 17 10647
spec 10629 5 10648
spec 10618 1 10649
mp 301 10650 1055
mp 292 10610 10651
intro 10652
mp 10609 1055 10653
intro 10654
gen 10655
mp 10592 10606 10656
intro 10657
dne 10658
gen 10659
gen 10660
gen 10661
mp 469 10590 10662
intro 10663
mp 283 1055 1055
intro 10665
intro 10666
mp 300 1055 10667
intro 10668
dne 10669
mp 283 1055 10670
mp 298 1055 1055
intro 10672
intro 10673
mp 300 1055 10674
intro 10675
dne 10676
spec 316 1 1055
= 225 1
+ 4280 17
= 10680 42
= 792 313
spec 66 279 1055
spec 10682 1 10683
refl 294
law 10685
subst 10681 293 284 10684 10686
= 1 10680
subst 10688 294 127 1055 10686
subst 10679 294 285 10687 10689
mp 286 10678 10690
intro 10691
mp 318 1055 10692
intro 10693
gen 10694
mp 297 10677 10695
intro 10696
dne 10697
mp 289 10671 10698
intro 10699
intro 10700
gen 10701
gen 10702
gen 10703
gen 10704
mp 463 10664 10705
intro 10706
= 264 168
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
imp 263 10712
imp 10713 89
imp 10714 89
all 10715
imp 10716 89
imp 456 10717
all 10718
= 7 168
imp 10720 89
all 10721
imp 10722 89
+ 8305 5
= 10724 0
imp 10725 89
all 10726
imp 10727 89
imp 10728 89
imp 10723 10729
imp 10730 89
imp 10731 89
all 10732
imp 10733 89
ind 456
+ 58 0
= 10736 0
imp 10737 89
all 10738
imp 10739 89
imp 10740 89
imp 445 10741
imp 10742 89
spec 10732 0 1055
* 193 0
+ 10745 0
= 10746 0
spec 10738 0 1055
* 6 0
+ 10749 0
= 10750 1
mul0 193
law 10752
add0 10745
law 10754
subst 10751 10745 0 10753 10755
mp 10747 10748 10756
intro 10757
mp 10740 9145 10758
intro 10759
mp 10743 10744 10760
intro 10761
mp 10734 10735 10762
+ 234 5
= 10764 246
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
imp 6568 10769
imp 10770 89
imp 10771 89
all 10772
imp 10773 89
mp 450 1055 1055
intro 10775
intro 10776
mp 452 1055 10777
intro 10778
dne 10779
+ 7694 5
= 10781 223
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
imp 6655 10786
imp 10787 89
imp 10788 89
all 10789
imp 10790 89
= 6 246
imp 10792 89
= 1789 223
imp 10794 89
all 10795
imp 10796 89
+ 234 168
= 10798 246
imp 10799 89
all 10800
imp 10801 89
imp 10802 89
imp 10797 10803
imp 10804 89
spec 10789 6 1055
imp 7513 89
= 1015 5
imp 10808 89
all 10809
imp 10810 89
imp 10807 10811
imp 1838 10812
spec 210 6 1055
spec 10813 246 10814
mp 3499 10815 1055
mp 10793 10816 1055
mp 10797 1055 10817
+ 251 6
= 10819 168
spec 10800 1 1055
+ 231 168
= 10822 1
s 264
+ 231 17
s 10825
= 10826 193
refl 10824
law 10828
subst 10827 264 17 1055 10829
addS 251 5
law 10831
subst 10823 10824 168 10830 10832
mp 10820 10821 10833
intro 10834
mp 10802 10818 10835
intro 10836
mp 10805 10806 10837
intro 10838
mp 10791 1055 10839
intro 10840
+ 234 0
= 10842 246
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
imp 4404 10847
imp 10848 89
spec 10789 0 1055
spec 445 112 1055
mp 4404 1055 10851
* 246 193
+ 10853 0
= 10854 168
spec 10844 193 1055
* 223 6
+ 10857 0
= 10858 1
+ 251 246
+ 231 223
= 10861 1
+ 64 1
+ 64 168
= 10863 10864
= 1 223
subst 9223 6 246 1055 9454
refl 246
law 10868
subst 10866 246 6 10867 10869
+ 58 6
refl 10871
law 10872
subst 10865 6 246 10870 10873
subst 10862 10819 168 10833 10874
mulS 246 1
law 10876
add0 10853
law 10878
subst 10859 10853 10860 10877 10879
subst 10859 10860 168 10875 10880
mp 10855 10856 10881
intro 10882
mp 10846 10852 10883
intro 10884
mp 10849 10850 10885
intro 10886
mp 10791 1055 10887
intro 10888
mp 10793 10841 10889
intro 10890
dne 10891
mp 10791 1055 10892
intro 10893
gen 10894
mp 449 10780 10895
intro 10896
dne 10897
intro 10898
mp 263 1055 1055
intro 10900
intro 10901
mp 452 1055 10902
intro 10903
dne 10904
mp 263 10899 10905
mp 10774 1055 10906
intro 10907
gen 10908
mp 455 1055 10909
intro 10910
dne 10911
intro 10912
gen 10913
mp 10719 10763 10914
gen 10915
mp 458 10707 10916
intro 10917
imp 97 445
spec 175 0 1055
spec 10919 1 10920
mp 97 10921 6550
gen 10922
mp 446 10918 10923
intro 10924
= 5 0
= 17 0
= 224 1750
imp 10928 89
all 10929
imp 10930 89
+ 1755 127
= 112 10932
imp 10933 89
all 10934
imp 10935 89
imp 10936 89
imp 10931 10937
imp 10938 89
imp 1763 10063
imp 10939 10940
= 169 1712
imp 10942 89
all 10943
imp 10944 89
+ 1717 17
= 127 10946
imp 10947 89
all 10948
imp 10949 89
imp 10950 89
imp 10945 10951
imp 10952 89
= 7 1712
imp 10954 89
all 10955
imp 10956 89
+ 1717 5
= 127 10958
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
imp 10957 10963
imp 10964 89
imp 10965 104
imp 10953 10966
all 10967
= 470 314
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
imp 312 10973
imp 10974 89
= 470 326
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
imp 325 10980
imp 10981 89
imp 10982 104
imp 10975 10983
all 10984
all 10985
all 10986
spec 339 5 1055
spec 10987 1 10988
spec 337 0 10989
spec 10968 17 10990
spec 10941 0 10991
mp 426 10992 1055
mp 356 10993 1055
intro 10994
mp 426 1055 1055
intro 10996
intro 10997
mp 428 1055 10998
intro 10999
dne 11000
mp 426 10995 11001
intro 11002
mp 413 1055 1055
intro 11004
intro 11005
mp 428 1055 11006
intro 11007
dne 11008
mp 413 11003 11009
intro 11010
mp 429 1055 1055
intro 11012
intro 11013
mp 431 1055 11014
intro 11015
dne 11016
mp 429 11011 11017
intro 11018
mp 431 1055 2520
intro 11020
dne 11021
mp 356 11019 11022
intro 11023
mp 432 11024 1055
mp 10927 1055 11025
intro 11026
gen 11027
mp 434 1055 11028
intro 11029
dne 11030
mp 10926 1055 11031
intro 11032
gen 11033
mp 437 1055 11034
intro 11035
dne 11036
intro 11037
gen 11038
gen 11039
mp 441 10925 11040
intro 11041
+ 792 17
= 11043 225
imp 11044 89
all 11045
imp 11046 89
imp 11047 89
imp 312 11048
imp 11049 89
+ 4457 112
= 11051 470
imp 11052 89
all 11053
imp 11054 89
imp 11055 89
imp 4261 11056
imp 11057 89
= 7 3611
imp 11059 89
all 11060
imp 11061 89
+ 4457 5
= 11063 470
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
imp 11062 11068
imp 11069 89
imp 11070 2147
imp 11058 11071
+ 4469 17
= 11073 361
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
imp 3646 11078
imp 11079 89
= 7 3642
imp 11081 89
all 11082
imp 11083 89
+ 4469 5
= 11085 361
imp 11086 89
all 11087
imp 11088 89
imp 11089 89
imp 11084 11090
imp 11091 89
imp 11092 104
imp 11080 11093
all 11094
= 252 476
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
imp 250 11100
imp 11101 89
= 264 476
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
imp 263 11107
imp 11108 89
imp 11109 104
imp 11102 11110
all 11111
all 11112
spec 276 127 1055
spec 11113 278 11114
spec 11095 5 11115
spec 11072 1 11116
+ 3616 5
= 470 11118
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
imp 11062 11123
imp 11124 89
imp 11125 11070
+ 4491 5
= 11127 361
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
imp 835 11132
imp 11133 89
imp 844 11134
all 11135
= 476 285
imp 11137 89
all 11138
imp 11139 89
imp 11140 89
imp 283 11141
imp 11142 89
= 294 476
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
imp 283 11148
imp 11149 89
imp 11143 11150
all 11151
all 11152
spec 305 127 1055
spec 11153 112 11154
spec 11136 17 11155
spec 11126 5 11156
mp 321 11157 1055
mp 11050 11117 11158
spec 11126 1 11156
mp 333 11160 1055
mp 10617 11159 11161
intro 11162
intro 11163
gen 11164
gen 11165
gen 11166
gen 11167
gen 11168
mp 340 11042 11169
intro 11170
mp 291 1055 10667
intro 11172
dne 11173
mp 283 1055 11174
spec 11045 1 1055
= 10680 1
subst 11177 285 127 4198 10687
mp 295 11176 11178
intro 11179
mp 11047 1055 11180
intro 11181
gen 11182
mp 288 4188 11183
intro 11184
dne 11185
mp 298 11175 11186
intro 11187
intro 11188
gen 11189
gen 11190
gen 11191
gen 11192
mp 306 11171 11193
intro 11194
imp 236 89
all 11196
= 232 10825
= 4846 3281
= 127 112
imp 11199 11200
= 5076 13
= 225 5
imp 11202 11203
all 11204
spec 46 112 1055
spec 11205 17 11206
spec 11201 231 11207
+ 8173 127
= 11209 1
= 470 1
+ 7694 112
+ 8173 112
= 11212 11213
imp 668 2147
imp 121 11215
spec 214 5 1055
spec 11216 1 11217
= 414 226
imp 11219 89
all 11220
imp 11221 89
= 224 471
imp 11223 89
all 11224
imp 11225 89
+ 542 112
= 11227 470
+ 7694 127
= 11229 470
imp 11230 204
imp 11228 11231
imp 11226 11232
= 1483 1056
imp 11234 89
all 11235
imp 11236 89
+ 1325 127
= 11238 361
* 471 1
+ 11240 225
= 11241 361
imp 11242 204
imp 11239 11243
imp 11237 11244
all 11245
= 1572 1117
imp 11247 89
all 11248
imp 11249 89
+ 3290 225
= 11251 476
* 1056 1
+ 11253 17
= 11254 476
imp 11255 204
imp 11252 11256
imp 11250 11257
all 11258
all 11259
= 224 1193
imp 11261 89
all 11262
imp 11263 89
+ 9737 112
= 11265 525
* 1117 1
+ 11267 17
= 11268 525
imp 11269 204
imp 11266 11270
imp 11264 11271
all 11272
all 11273
all 11274
= 232 1122
= 235 1122
imp 11277 204
imp 11276 11278
imp 230 11279
all 11280
all 11281
all 11282
all 11283
spec 244 225 1055
spec 11284 127 11285
spec 11275 17 11286
spec 11260 112 11287
spec 11246 1 11288
spec 11233 5 11289
mp 11222 11290 1055
mp 236 11291 1055
mp 233 11292 1055
mp 108 11218 11293
= 1483 471
imp 11295 89
all 11296
imp 11297 89
= 11209 470
= 11212 470
imp 11300 668
imp 11299 11301
imp 11298 11302
= 1572 1056
imp 11304 89
all 11305
imp 11306 89
+ 1325 225
= 11308 361
+ 11240 127
= 11310 361
imp 11311 204
imp 11309 11312
imp 11307 11313
all 11314
= 1605 1117
imp 11316 89
all 11317
imp 11318 89
+ 3290 470
= 11320 476
imp 11321 11256
imp 11319 11322
all 11323
all 11324
spec 11275 112 11286
spec 11325 17 11326
spec 11315 5 11327
spec 11303 1 11328
mp 230 11329 1055
mp 233 11330 1055
mp 236 11331 1055
mp 204 11294 11332
subst 2202 5 1 11333 2204
subst 1051 1 5 11334 6796
refl 10825
law 11336
subst 11214 5 1 11335 11337
= 1 11227
refl 235
law 11340
subst 11339 235 225 1055 11341
subst 11211 235 10825 11338 11342
subst 11210 225 10825 11343 1055
mp 11198 11208 11344
mp 9837 1055 11345
intro 11346
gen 11347
mp 11197 1055 11348
intro 11349
dne 11350
mp 37 1055 11351
intro 11352
gen 11353
mp 255 1055 11354
intro 11355
dne 11356
intro 11357
mp 268 1055 1055
intro 11359
intro 11360
mp 270 1055 11361
intro 11362
dne 11363
mp 268 11358 11364
intro 11365
mp 270 1055 10902
intro 11367
dne 11368
mp 263 11366 11369
intro 11370
mp 271 11371 1055
intro 11372
mp 256 1055 1055
intro 11374
intro 11375
mp 258 1055 11376
intro 11377
dne 11378
mp 256 11373 11379
intro 11380
mp 250 1055 1055
intro 11382
intro 11383
mp 258 1055 11384
intro 11385
dne 11386
mp 250 11381 11387
intro 11388
mp 259 11389 1055
intro 11390
intro 11391
gen 11392
gen 11393
gen 11394
gen 11395
mp 277 11195 11396
intro 11397
s 11209
+ 11399 1
= 11400 11209
imp 11401 89
all 11402
imp 11403 89
spec 181 232 1055
+ 11227 1
= 11406 11209
imp 11407 89
all 11408
imp 11409 89
= 11400 11227
imp 11411 89
all 11412
imp 11413 89
+ 10468 225
s 11415
+ 11416 1
* 471 17
+ 11418 127
= 11417 11419
imp 11420 89
all 11421
imp 11422 89
+ 11419 1
= 11424 5
imp 11425 89
all 11426
imp 11427 89
= 11417 5
imp 11429 89
all 11430
imp 11431 89
imp 11428 11432
imp 11423 11433
* 1056 127
+ 11435 470
s 11436
+ 11437 1
= 11438 17
imp 11439 89
all 11440
imp 11441 89
= 11438 5
imp 11443 89
all 11444
imp 11445 89
imp 108 11446
imp 11442 11447
all 11448
s 232
spec 125 11450 1055
spec 11449 235 11451
spec 11434 232 11452
+ 8173 226
+ 11454 1
= 11455 11227
imp 11456 89
all 11457
imp 11458 89
= 11400 11454
imp 11460 89
all 11461
imp 11462 89
+ 10468 471
= 11417 11464
imp 11465 89
all 11466
imp 11467 89
+ 11464 1
= 11469 5
imp 11470 89
all 11471
imp 11472 89
imp 11473 11432
imp 11468 11474
spec 11449 10861 11451
spec 11475 235 11476
+ 8173 223
+ 11478 1
= 11479 11454
imp 11480 89
all 11481
imp 11482 89
= 11400 11478
imp 11484 89
all 11485
imp 11486 89
+ 10468 226
= 11417 11488
imp 11489 89
all 11490
imp 11491 89
+ 11488 1
= 11493 5
imp 11494 89
all 11495
imp 11496 89
imp 11497 11432
imp 11492 11498
+ 231 246
spec 11449 11500 11451
spec 11499 10861 11501
= 11450 11500
= 11399 1
imp 11504 11432
spec 110 11450 1055
spec 11505 11500 11506
= 1 11478
addS 231 112
law 11509
refl 11500
law 11511
subst 11508 11500 11450 11510 11512
mp 11503 11507 11513
mp 11487 11502 11514
+ 8173 1
= 11516 8173
imp 11517 89
all 11518
imp 11519 89
+ 10468 1
= 11521 10468
imp 11522 89
all 11523
imp 11524 89
= 1483 5
imp 11526 89
all 11527
imp 11528 89
+ 10468 5
= 11493 11530
imp 11531 89
all 11532
imp 11533 89
imp 11529 11534
imp 11525 11535
+ 11435 1
= 11537 11435
imp 11538 89
all 11539
imp 11540 89
+ 11435 17
+ 11542 1
+ 11435 5
= 11543 11544
imp 11545 89
all 11546
imp 11547 89
imp 108 11548
imp 11541 11549
all 11550
+ 2371 1
= 11552 112
imp 11553 89
all 11554
imp 11555 89
+ 2371 17
+ 11557 1
= 11558 135
imp 11559 89
all 11560
imp 11561 89
imp 108 11562
imp 11556 11563
all 11564
all 11565
spec 144 231 1055
spec 11566 231 11567
spec 11551 246 11568
spec 11536 223 11569
spec 92 231 1055
mp 11520 11570 11571
mp 230 11572 1055
mp 11483 11515 11573
mp 11463 11477 11574
+ 542 1
= 11576 11227
imp 11577 89
all 11578
imp 11579 89
= 11455 542
imp 11581 89
all 11582
imp 11583 89
= 11469 11418
imp 11585 89
all 11586
imp 11587 89
+ 11418 1
= 11589 5
imp 11590 89
all 11591
imp 11592 89
imp 11593 11473
imp 11588 11594
+ 11435 1056
+ 11596 1
= 11597 17
imp 11598 89
all 11599
imp 11600 89
= 11597 5
imp 11602 89
all 11603
imp 11604 89
imp 108 11605
imp 11601 11606
all 11607
spec 125 10861 1055
spec 11608 234 11609
spec 11595 235 11610
* 226 168
+ 11612 1
= 11613 542
imp 11614 89
all 11615
imp 11616 89
= 11455 11612
imp 11618 89
all 11619
imp 11620 89
* 471 246
= 11469 11622
imp 11623 89
all 11624
imp 11625 89
+ 11622 1
= 11627 5
imp 11628 89
all 11629
imp 11630 89
imp 11631 11473
imp 11626 11632
spec 11608 10857 11609
spec 11633 234 11634
= 10861 10857
= 11454 1
imp 11637 11473
spec 110 10861 1055
spec 11638 10857 11639
= 1 11612
mulS 223 5
law 11642
refl 10857
law 11644
subst 11641 10857 10861 11643 11645
mp 11636 11640 11646
mp 11621 11635 11647
= 11627 1325
imp 11649 89
all 11650
imp 11651 89
imp 1838 11652
imp 10467 11653
= 1605 1056
imp 11655 89
all 11656
imp 11657 89
* 1056 17
+ 11659 1
= 11660 3290
imp 11661 89
all 11662
imp 11663 89
imp 108 11664
imp 11658 11665
all 11666
= 2270 112
imp 11668 89
all 11669
imp 11670 89
* 1117 17
+ 11672 1
= 11673 148
imp 11674 89
all 11675
imp 11676 89
imp 108 11677
imp 11671 11678
all 11679
all 11680
spec 157 223 1055
spec 11681 223 11682
spec 11667 6 11683
spec 11654 1 11684
mp 10463 11685 10506
mp 186 11686 1055
mp 11617 11648 11687
mp 11584 11611 11688
= 235 235
spec 11578 17 1055
mp 11690 11691 11341
intro 11692
mp 11580 11689 11693
mp 11459 11575 11694
mp 11414 11453 11695
= 235 232
= 11227 1
imp 11698 11428
spec 110 235 1055
spec 11699 232 11700
= 1 11209
refl 232
law 11703
subst 11702 232 225 1055 11704
subst 11698 225 232 11705 1055
mp 11697 11701 11706
mp 11410 11696 11707
mp 11404 11405 11708
intro 11709
imp 204 89
spec 221 1 1055
spec 220 5 11712
mp 11711 11713 1055
mp 186 11710 11714
intro 11715
dne 11716
intro 11717
intro 11718
intro 11719
gen 11720
gen 11721
gen 11722
gen 11723
gen 11724
gen 11725
mp 245 11398 11726
intro 11727
imp 1051 89
spec 209 5 6777
imp 676 668
spec 206 5 1055
spec 11731 1 11732
mp 200 11733 1055
mp 204 11730 11734
spec 9353 1 9354
subst 1051 1 5 1055 6796
mp 104 11736 11737
mp 108 1055 11738
intro 11739
mp 11729 11735 11740
intro 11741
gen 11742
gen 11743
mp 222 11728 11744
intro 11745
spec 3554 1 3555
spec 6544 5 11747
spec 2150 1 2151
mp 108 11749 1055
mp 187 11750 1055
mp 186 11748 11751
mp 204 11752 1055
mp 3536 3537 11753
intro 11754
dne 11755
intro 11756
intro 11757
gen 11758
gen 11759
mp 215 11746 11760
intro 11761
mp 192 9083 1055
= 224 112
imp 11764 89
all 11765
imp 11766 89
spec 11765 1 1055
+ 223 5
= 11769 1
= 1 133
refl 135
law 11772
subst 11771 135 17 1055 11773
subst 4710 17 135 11774 4717
= 11769 128
+ 51 3281
+ 112 193
+ 127 6
= 1 11779
= 11779 1
+ 112 341
+ 127 5062
= 11783 1
+ 51 113
+ 51 3083
= 11786 341
spec 5301 1 5302
refl 11785
law 11789
subst 11787 113 3281 11788 11790
+ 127 341
+ 51 128
= 11792 11793
spec 5313 51 5314
spec 11794 1 11795
subst 11784 11785 11777 11791 11796
= 11779 128
refl 11778
law 11799
subst 11798 193 341 7565 11800
subst 11781 11782 11777 11797 11801
subst 11780 11778 11777 11802 11800
+ 5706 1
+ 5043 5
= 11805 1
+ 5043 1
= 11807 11793
spec 6949 112 6950
spec 11808 1 11809
subst 11806 11785 11777 11791 11810
= 11769 13
refl 414
law 11813
subst 11812 246 5706 5932 11814
subst 11770 11804 11777 11811 11815
subst 11770 11777 11778 11803 11816
subst 11776 193 5 8322 11817
subst 11770 135 17 11775 11818
mp 6539 11768 11819
intro 11820
mp 11767 1055 11821
intro 11822
gen 11823
mp 196 11763 11824
intro 11825
dne 11826
mp 6542 1055 11827
intro 11828
= 112 113
= 1 5918
refl 7521
law 11832
subst 11831 7521 17 7938 11833
subst 11830 0 1 9090 11834
subst 10063 25 5 1055 11835
mp 37 1055 11836
intro 11837
dne 11838
mp 6542 1055 11839
intro 11840
mp 192 11829 11841
intro 11842
dne 11843
mp 6542 1055 11844
intro 11845
gen 11846
mp 107 1055 11847
intro 11848
dne 11849
intro 11850
intro 11851
gen 11852
gen 11853
mp 211 11762 11854
intro 11855
imp 186 89
= 8 168
imp 11858 89
all 11859
imp 11860 89
imp 11857 11861
all 11862
imp 206 11863
all 11864
imp 97 89
imp 11866 9118
all 11867
ind 206
mp 97 1055 6550
intro 11870
dne 11871
intro 11872
gen 11873
mp 11868 11869 11874
= 25 246
imp 11876 89
all 11877
imp 11878 89
spec 175 1 1055
spec 174 17 11880
imp 9180 713
spec 11882 1 1055
= 224 6
imp 11884 89
all 11885
imp 11886 89
imp 877 11887
spec 175 17 1055
spec 11888 1 11889
mp 121 11890 1055
subst 3551 193 5 8322 11891
mp 6542 1055 11892
intro 11893
mp 676 11883 11894
mp 668 11881 11895
subst 9176 193 5 8322 11896
mp 11879 1055 11897
intro 11898
gen 11899
mp 196 11763 11900
intro 11901
dne 11902
mp 11861 1055 11903
intro 11904
spec 97 6 1055
subst 9101 0 1 9090 11906
mp 11861 1055 11907
intro 11908
mp 192 11905 11909
intro 11910
dne 11911
intro 11912
gen 11913
intro 11914
gen 11915
mp 11865 11875 11916
mp 207 11856 11917
intro 11918
= 193 0
imp 11920 89
= 6 193
imp 11922 89
all 11923
imp 11924 89
imp 11921 11925
imp 198 11926
all 11927
= 0 0
imp 11929 89
= 0 193
imp 11931 89
all 11932
imp 11933 89
imp 11930 11934
ind 198
refl 0
law 11937
mp 11929 1055 11938
intro 11939
dne 11940
intro 11941
mp 11935 11936 11942
= 193 193
spec 11923 1 1055
refl 193
law 11946
mp 11944 11945 11947
intro 11948
intro 11949
intro 11950
gen 11951
mp 11928 11943 11952
mp 199 11919 11953
intro 11954
mp 186 11748 1055
spec 110 1 1055
spec 109 5 11957
subst 2202 5 1 1055 2204
mp 1051 11958 11959
mp 204 11956 11960
mp 3536 3537 11961
intro 11962
intro 11963
gen 11964
gen 11965
mp 190 11955 11966
intro 11967
nz 1
law 11969
+ 5 193
= 11971 7519
+ 1 6
= 11973 7551
= 6 0
imp 11974 11975
+ 1 168
= 11977 13
= 168 5
imp 11978 11979
all 11980
spec 46 193 1055
spec 11981 0 11982
spec 11976 5 11983
+ 17 6
= 11985 1
= 1 7521
refl 7519
law 11988
subst 11987 7519 5 7525 11989
subst 7497 5 7519 11990 1055
+ 17 5062
= 11992 1
+ 17 341
= 11994 7507
spec 5154 51 5155
spec 11995 1 11996
subst 11993 6398 7494 7505 11997
= 11985 25
refl 11971
law 12000
subst 11999 193 341 7565 12001
subst 11986 6397 7494 11998 12002
subst 11986 7494 7 7540 12003
subst 11986 7 7519 11991 12004
mp 11972 11984 12005
mp 11920 11970 12006
mp 89 1055 12007
intro 12008
gen 12009
mp 179 1055 12010
intro 12011
dne 12012
intro 12013
gen 12014
mp 182 11968 12015
intro 12016
spec 9464 1 1055
+ 246 5
= 12019 193
= 1 135
refl 25
law 12022
subst 12021 25 5 1055 12023
subst 2202 5 25 12024 2204
= 12019 1
+ 51 42
s 25
s 135
= 1 12029
= 12029 1
+ 42 51
+ 5 112
+ 12033 51
= 12034 1
+ 1 7498
spec 6399 17 6401
+ 1 7516
+ 5 5914
= 12039 8
refl 12038
law 12041
subst 12040 7516 7498 7933 12042
+ 12033 1
= 12044 5152
spec 22 17 4842
spec 12045 51 12046
subst 12035 12038 12036 12043 12047
subst 12035 12036 12027 12037 12048
s 42
= 1 12034
+ 42 0
s 12052
+ 12033 0
s 12054
= 12055 193
add0 42
law 12057
refl 12053
law 12059
subst 12056 12052 42 12058 12060
addS 42 0
law 12062
subst 12035 12053 12050 12061 12063
refl 12032
law 12065
subst 12051 12032 12050 12064 12066
= 12029 193
spec 3282 1 3283
refl 12028
law 12070
subst 12068 25 42 12069 12071
subst 12031 12050 12032 12067 12072
subst 12031 12032 12027 12049 12073
subst 12030 12028 12027 12074 12071
+ 5706 5
= 12076 1
+ 51 135
= 12078 341
refl 7507
law 12080
subst 12079 25 42 12069 12081
= 11804 11785
spec 6949 17 6950
spec 12083 1 12084
subst 12077 7507 12027 12082 12085
= 12019 13
refl 169
law 12088
subst 12087 168 7498 7948 12089
subst 12026 7506 12027 12086 12090
subst 12026 12027 12028 12075 12091
subst 12020 25 5 12025 12092
mp 170 12018 12093
intro 12094
mp 9466 1055 12095
intro 12096
gen 12097
mp 107 1055 12098
intro 12099
dne 12100
intro 12101
gen 12102
gen 12103
mp 176 12017 12104
intro 12105
spec 130 1 1055
+ 113 5
= 12108 18
= 5629 113
= 3083 112
imp 12110 12111
= 2944 8
= 2943 5
imp 12113 12114
all 12115
spec 40 113 1055
spec 12116 17 12117
spec 12112 5 12118
+ 3083 17
= 12120 1
+ 1 12033
+ 133 5
= 1 12123
= 12123 1
+ 17 127
+ 12126 5
= 12127 1
+ 5 3281
spec 32 112 5170
+ 17 3083
= 12131 25
refl 5152
law 12133
subst 12132 113 3281 11788 12134
+ 12126 1
+ 17 128
= 12136 12137
spec 4799 112 4800
spec 12138 1 12139
subst 12128 5152 12129 12135 12140
subst 12128 12129 12122 12130 12141
= 12123 13
spec 5301 5 5302
refl 159
law 12145
subst 12143 135 12033 12144 12146
subst 12125 12044 12122 12142 12147
subst 12124 159 12122 12148 12146
+ 3281 5
+ 5 127
+ 12151 17
= 12152 1
+ 1 135
+ 5 133
= 12155 8
refl 12154
law 12157
subst 12156 135 12033 12144 12158
+ 12151 1
= 12160 5322
spec 22 112 4842
spec 12161 5 12162
subst 12153 12154 12122 12159 12163
= 12120 42
refl 12108
law 12166
subst 12165 113 3281 11788 12167
subst 12121 12150 12122 12164 12168
subst 12121 12122 159 12149 12169
subst 12121 159 18 1055 12170
mp 12109 12119 12171
mp 114 12107 12172
intro 12173
mp 132 1055 12174
intro 12175
gen 12176
mp 162 1055 12177
intro 12178
dne 12179
intro 12180
gen 12181
gen 12182
gen 12183
mp 167 12106 12184
intro 12185
* 225 112
+ 12187 1
= 12188 146
imp 12189 89
all 12190
imp 12191 89
* 470 127
+ 12193 1
= 12194 12187
imp 12195 89
all 12196
imp 12197 89
+ 5537 5408
+ 12187 12199
= 12200 146
spec 12196 12199 1055
+ 5562 64
+ 12193 12203
= 12204 6055
= 1 4679
refl 797
law 12207
subst 12206 797 127 1055 12208
subst 4195 127 797 12209 4197
* 4679 5
+ 5562 12211
+ 12193 12212
* 4679 1
= 12213 12214
= 1 3083
refl 113
law 12217
subst 12216 113 17 1055 12218
subst 4710 17 113 12219 4717
= 12213 1
+ 5537 5677
+ 4723 12222
+ 64 12223
* 797 113
* 4679 3083
= 1 12226
= 12226 1
+ 5 225
* 12229 3281
+ 17 470
* 12231 12151
= 12232 1
+ 64 5537
+ 4723 5677
+ 12234 12235
+ 5561 5562
* 127 470
+ 4742 12238
+ 12237 12239
= 12240 1
+ 5537 12235
+ 64 12242
+ 5562 12239
+ 5561 12244
= 12245 5580
+ 5562 4769
+ 4742 6934
= 12247 12248
spec 7992 4723 7993
spec 12249 5677 12250
refl 12243
law 12252
subst 12246 12242 12223 12251 12253
+ 12237 1
+ 5561 6934
= 12255 12256
spec 5697 5537 5698
spec 12257 12235 12258
subst 12241 12243 12224 12254 12259
* 5 3281
* 225 3281
+ 12261 12262
* 17 12151
* 470 12151
+ 12264 12265
= 12266 1
+ 12234 12262
+ 12237 12265
= 12269 12255
= 12265 1
+ 5059 12187
+ 5381 12193
= 12273 1
+ 4723 12187
+ 4742 12193
= 12276 4769
spec 5388 112 5389
refl 12275
law 12279
subst 12277 12187 5677 12278 12280
+ 1 12193
= 12273 12282
refl 12272
law 12284
subst 12283 5059 4723 5390 12285
subst 12274 12275 12235 12281 12286
* 470 8
+ 5381 5387
= 12288 12289
* 361 8
* 361 5
+ 12292 8136
= 12291 12293
all 12294
spec 74 225 1055
spec 12295 1 12296
spec 12290 112 12297
subst 12271 12272 12235 12287 12298
refl 12268
law 12300
subst 12270 12262 12235 12299 12301
+ 1 12265
= 12266 12303
= 12264 1
+ 59 5537
+ 69 5562
= 12307 7812
refl 12306
law 12309
subst 12308 59 64 6994 12310
spec 4911 1 4912
spec 72 112 12312
subst 12305 12306 12234 12311 12313
refl 12263
law 12315
subst 12304 12261 12234 12314 12316
subst 12267 12268 12236 12302 12317
* 12231 1
+ 70 5387
= 12319 12320
* 135 1
+ 642 59
= 12322 12323
all 12324
spec 80 5 1055
spec 12325 225 12326
spec 12321 3281 12327
subst 12233 12263 12236 12318 12328
subst 12233 12236 12224 12260 12329
* 12229 113
* 12231 3083
= 12332 12319
refl 12331
law 12334
subst 12333 113 3281 11788 12335
* 1 3083
= 12226 12337
spec 5005 5 5006
refl 12225
law 12340
subst 12338 797 12229 12339 12341
subst 12228 12331 12230 12336 12342
subst 12228 12230 12224 12330 12343
subst 12227 12225 12224 12344 12341
+ 4723 5537
+ 64 12346
+ 5677 12347
+ 4742 5562
+ 5561 12349
+ 12238 12350
= 12351 1
+ 5677 12346
+ 64 12353
+ 12238 12349
+ 5561 12355
= 12356 5580
= 12355 1
+ 5677 5537
+ 4723 12359
+ 12238 5562
+ 4742 12361
= 12362 4769
+ 12238 1
+ 1 12238
= 12364 12365
spec 15 5677 1055
spec 12366 5537 12367
refl 12360
law 12369
subst 12363 12359 12222 12368 12370
+ 12238 4769
+ 4742 12364
= 12372 12373
* 225 361
+ 12375 8
+ 12375 1
+ 5 12377
= 12376 12378
all 12379
spec 34 5677 1055
spec 12380 4723 12381
spec 12374 5537 12382
subst 12358 12360 12223 12371 12383
refl 12354
law 12385
subst 12357 12353 12223 12384 12386
+ 12238 5580
+ 5561 12364
= 12388 12389
spec 12380 64 12381
spec 12390 12346 12391
subst 12352 12354 12224 12387 12392
* 797 1
+ 5537 12394
+ 5677 12395
+ 12238 12212
= 12397 12364
= 12212 1
+ 64 4723
+ 5537 12400
+ 5561 4742
+ 5562 12402
= 12403 1
+ 5537 4723
+ 64 12405
+ 5562 4742
+ 5561 12407
= 12408 5580
spec 7813 4723 7814
refl 12406
law 12411
subst 12409 12405 12346 12410 12412
+ 5562 5580
= 12414 12256
spec 7992 64 7993
spec 12415 4723 12416
subst 12404 12406 12347 12413 12417
= 12212 6934
= 12211 1
* 12229 1
* 12231 5
= 12422 1
+ 59 5059
+ 69 5381
= 12425 1
+ 64 5059
+ 5561 5381
= 12428 5580
refl 12427
law 12430
subst 12429 5059 4723 5390 12431
= 12425 5394
refl 12424
law 12434
subst 12433 59 64 6994 12435
subst 12426 12427 12400 12432 12436
spec 12321 1 12327
subst 12423 12424 12400 12437 12438
= 12211 64
refl 12394
law 12441
subst 12440 797 12229 12339 12442
subst 12420 12421 12400 12439 12443
refl 12395
law 12445
subst 12419 12394 12400 12444 12446
subst 12399 12401 12347 12418 12447
refl 12396
law 12449
subst 12398 12395 12347 12448 12450
+ 1 12212
= 12213 12452
+ 12187 12395
refl 12454
law 12455
subst 12453 12187 5677 12278 12456
subst 12221 12396 12348 12451 12457
subst 12221 12348 12224 12393 12458
subst 12221 12224 12225 12345 12459
subst 12215 113 17 12220 12460
subst 12205 797 127 12210 12461
mp 12201 12202 12462
intro 12463
mp 12198 1055 12464
intro 12465
gen 12466
mp 116 1055 12467
intro 12468
dne 12469
mp 12192 1055 12470
intro 12471
gen 12472
mp 131 1055 12473
intro 12474
dne 12475
intro 12476
intro 12477
gen 12478
gen 12479
gen 12480
gen 12481
mp 158 12186 12482
intro 12483
+ 225 112
+ 12485 1
= 12486 133
imp 12487 89
all 12488
imp 12489 89
+ 470 127
+ 12491 1
= 12492 12485
imp 12493 89
all 12494
imp 12495 89
+ 12485 8
= 12497 133
spec 12494 8 1055
+ 12491 18
= 12500 3281
+ 4679 1
= 12500 12502
= 12500 1
+ 112 225
+ 5 12505
+ 1 12506
+ 797 113
+ 4679 3083
= 1 12509
= 12509 1
+ 12229 3281
+ 12231 12151
= 12513 1
+ 1 12505
+ 5 12515
spec 32 12505 5170
+ 225 3281
+ 5 12518
+ 470 12151
+ 17 12520
= 12521 25
= 12520 1
+ 1 12485
+ 5 12491
= 12525 8
spec 5005 112 5006
refl 12524
law 12528
subst 12526 12485 12505 12527 12529
+ 470 8
+ 5 3005
= 12531 12532
+ 361 8
+ 5 3020
= 12534 12535
all 12536
spec 34 225 1055
spec 12537 1 12538
spec 12533 112 12539
subst 12523 12524 12515 12530 12540
refl 12519
law 12542
subst 12522 12518 12515 12541 12543
+ 12231 1
+ 17 3005
= 12545 12546
spec 4799 225 4800
spec 12547 3281 12548
subst 12514 12519 12516 12544 12549
subst 12514 12516 12507 12517 12550
+ 12229 113
+ 12231 3083
= 12553 12545
refl 12552
law 12555
subst 12554 113 3281 11788 12556
+ 1 3083
= 12509 12558
refl 12508
law 12560
subst 12559 797 12229 12339 12561
subst 12511 12552 12512 12557 12562
subst 12511 12512 12507 12551 12563
subst 12510 12508 12507 12564 12561
+ 12505 13
+ 127 470
+ 12567 4852
= 12568 1
+ 1 12229
+ 112 12570
+ 5 12231
+ 127 12572
= 12573 1
+ 112 12229
+ 1 12575
+ 127 12231
+ 5 12577
= 12578 8
+ 127 25
= 12580 12137
spec 5313 5 5314
spec 12581 225 12582
refl 12576
law 12584
subst 12579 12575 12506 12583 12585
spec 5323 12229 5324
subst 12574 12576 12507 12586 12587
+ 225 13
+ 112 12589
+ 470 4852
+ 127 12591
= 12592 128
= 12591 1
+ 1 797
+ 5 4679
= 12596 8
refl 12595
law 12598
subst 12597 797 12229 12339 12599
spec 12533 5 12539
subst 12594 12595 12570 12600 12601
refl 12590
law 12603
subst 12593 12589 12570 12602 12604
+ 12567 1
+ 127 3005
= 12606 12607
+ 797 1
= 12609 5310
all 12610
spec 23 112 1055
spec 12611 225 12612
spec 12608 13 12613
subst 12569 12590 12571 12605 12614
subst 12569 12571 12507 12588 12615
+ 12505 8
+ 12567 18
= 12618 12606
refl 12617
law 12620
subst 12619 8 13 5112 12621
+ 1 18
= 12500 12623
refl 12497
law 12625
subst 12624 12485 12505 12527 12626
subst 12504 12617 12566 12622 12627
subst 12504 12566 12507 12616 12628
subst 12504 12507 12508 12565 12629
subst 12503 113 17 12220 12630
subst 12501 797 127 12210 12631
mp 12498 12499 12632
intro 12633
mp 12496 1055 12634
intro 12635
gen 12636
mp 116 1055 12637
intro 12638
dne 12639
mp 12490 1055 12640
intro 12641
gen 12642
mp 131 1055 12643
intro 12644
dne 12645
intro 12646
intro 12647
gen 12648
gen 12649
gen 12650
gen 12651
mp 145 12484 12652
intro 12653
= 5321 17
spec 9376 8 1055
+ 225 18
= 12657 1
= 12657 13
= 1 2943
subst 12660 3083 112 1055 3090
refl 112
law 12662
subst 6733 112 3083 12661 12663
+ 1 12151
+ 2943 5
= 1 12666
= 12666 1
+ 3278 5
= 12669 1
+ 5 4846
spec 32 127 5170
+ 17 797
= 12673 25
spec 5077 1 5078
refl 5322
law 12676
subst 12674 128 4846 12675 12677
+ 3278 1
+ 17 2993
= 12679 12680
spec 4799 127 4800
spec 12681 1 12682
subst 12670 5322 12671 12678 12683
subst 12670 12671 12665 12672 12684
= 12666 13
spec 5077 5 5078
refl 5629
law 12688
subst 12686 3083 12151 12687 12689
subst 12668 12160 12665 12685 12690
subst 12667 5629 12665 12691 12689
+ 127 13
+ 225 4852
= 12694 1
+ 5 2943
= 12696 8
refl 12558
law 12698
subst 12697 3083 12151 12687 12699
all 12533
spec 34 127 1055
spec 12701 1 12702
spec 5312 5 12703
subst 12695 12558 12665 12700 12704
= 12657 2993
refl 5321
law 12707
subst 12706 8 13 5112 12708
subst 12658 12693 12665 12705 12709
subst 12658 12665 5629 12692 12710
subst 12659 3083 112 12664 12711
subst 12658 113 17 12220 12712
mp 12655 12656 12713
intro 12714
mp 9378 1055 12715
intro 12716
gen 12717
mp 116 1055 12718
intro 12719
dne 12720
mp 4343 1055 12721
intro 12722
gen 12723
mp 116 1055 12724
intro 12725
dne 12726
intro 12727
intro 12728
gen 12729
gen 12730
gen 12731
mp 126 12654 12732
intro 12733
= 7519 1
spec 106 0 1055
= 7521 1
subst 12737 5 1 1055 7525
mp 12735 12736 12738
intro 12739
intro 12740
gen 12741
gen 12742
mp 111 12734 12743
intro 12744
= 7546 193
spec 100 51 1055
subst 1053 193 341 7565 11947
subst 7550 341 193 12748 7548
mp 12746 12747 12749
intro 12750
gen 12751
mp 103 12745 12752
intro 12753
spec 95 1 1055
spec 3 1 1055
mp 3 12755 12756
intro 12757
gen 12758
mp 98 12754 12759
intro 12760
= 7551 1
spec 90 0 1055
mp 12762 12763 7555
intro 12764
gen 12765
mp 93 12761 12766
intro 12767
* 69 193
* 5 193
* 17 12770
= 12769 12771
imp 84 12772
all 12773
* 59 0
* 1 0
* 5 12776
= 12775 12777
ind 84
* 69 0
= 12780 1
* 5 0
* 17 0
= 12783 70
= 1 12782
mul0 1
law 12786
refl 12776
law 12788
subst 12785 12776 0 12787 12789
refl 12782
law 12791
subst 12784 0 12776 12790 12792
= 1 12783
mul0 5
law 12795
subst 12794 12782 0 12796 12792
subst 9084 12782 12777 12793 12797
mul0 59
law 12799
subst 12781 0 12777 12798 12800
mp 12778 12779 12801
* 698 6
= 12803 1
+ 82 69
* 698 5
+ 12806 698
= 12807 1
+ 83 69
+ 8244 698
= 12810 1
+ 59 5
* 17 12812
+ 69 17
* 112 12814
= 12815 642
* 17 6
= 1 12817
mulS 5 1
law 12819
refl 12770
law 12821
subst 12818 12770 12812 12820 12822
refl 12813
law 12824
subst 12816 12812 12770 12823 12825
= 1 12815
+ 69 1
* 112 12828
+ 8244 642
= 12829 12830
spec 5765 59 5766
spec 12831 5 12832
subst 12827 12813 12809 12833 12825
subst 12811 12813 12771 12826 12834
= 12807 7299
refl 12805
law 12837
subst 12836 82 83 1055 12838
subst 12808 12809 12771 12835 12839
mulS 69 1
law 12841
subst 12804 12805 12771 12840 12842
intro 12843
gen 12844
mp 12774 12802 12845
gen 12846
gen 12847
mp 87 12768 12848
intro 12849
+ 112 17
* 12851 5
= 12852 1
* 1 18
* 5 12851
= 12855 1
+ 6902 64
+ 5537 5561
= 12858 1
+ 70 64
+ 148 5561
+ 148 1
= 12861 12862
spec 66 1 1055
spec 65 5 12864
refl 12860
law 12866
subst 12863 64 59 12865 12867
+ 1 5561
= 12858 12869
spec 65 17 12864
refl 12857
law 12872
subst 12870 6902 70 12871 12873
subst 12859 12860 77 12868 12874
* 5 113
+ 5537 59
= 12876 12877
spec 73 17 4948
spec 12878 5 12879
subst 12856 12857 77 12875 12880
* 12851 1
* 1 12851
= 12882 12883
spec 66 18 1055
spec 12884 1 12885
subst 12853 12854 77 12881 12886
gen 12887
gen 12888
gen 12889
mp 81 12850 12890
intro 12891
* 17 11971
* 17 193
+ 69 12894
= 12893 12895
imp 72 12896
all 12897
* 5 7551
+ 59 12782
= 12899 12900
ind 72
* 17 7519
= 12903 1
= 69 1
+ 59 0
+ 69 0
= 12907 12828
refl 12906
law 12909
subst 12908 0 12782 12797 12910
= 1 12907
add0 59
law 12913
subst 12912 12906 59 12914 12910
subst 12905 12906 12900 12911 12915
= 12903 70
refl 12899
law 12918
subst 12917 7551 1 7555 12919
subst 12904 59 12900 12916 12920
mp 12901 12902 12921
* 112 11985
= 12923 1
* 17 9
s 18
* 112 12926
= 12927 1
+ 68 17
* 112 18
+ 12930 112
= 12931 1
+ 71 17
+ 698 148
+ 12934 112
= 12935 1
+ 70 17
+ 69 12937
+ 148 112
+ 698 12939
+ 698 1
= 12940 12941
* 112 6
= 1 12943
mulS 17 1
law 12945
refl 12894
law 12947
subst 12944 12894 12937 12946 12948
refl 12938
law 12950
subst 12942 12937 12894 12949 12951
+ 12934 1
+ 698 12862
= 12953 12954
+ 5532 5
+ 12956 1
+ 5532 8
= 12957 12958
all 12959
spec 23 69 1055
spec 12960 70 12961
spec 12955 17 12962
subst 12936 12938 12895 12952 12963
= 12931 3281
refl 12929
law 12966
subst 12965 68 71 1055 12967
subst 12932 12933 12895 12964 12968
mulS 17 8
law 12970
subst 12928 12929 12895 12969 12971
= 12923 642
addS 5 1
law 12974
refl 12893
law 12976
subst 12973 11971 9 12975 12977
subst 12924 12925 12895 12972 12978
intro 12979
gen 12980
mp 12898 12922 12981
gen 12982
gen 12983
mp 75 12892 12984
intro 12985
= 12770 10604
imp 65 12987
all 12988
= 12776 48
ind 65
= 12782 1
* 0 5
= 1 12993
spec 49 1 1055
refl 48
law 12996
subst 12994 48 0 12995 12997
subst 12992 0 48 12998 12787
mp 12990 12991 12999
= 12817 1
= 12814 1
+ 64 5
* 6 17
= 1 13004
spec 62 1 1055
spec 61 5 13006
refl 10604
law 13008
subst 13005 10604 13003 13007 13009
= 12814 42
refl 12812
law 13012
subst 13011 59 64 1055 13013
subst 13002 13003 10604 13010 13014
subst 13001 12812 10604 13015 12820
intro 13016
gen 13017
mp 12989 13000 13018
gen 13019
mp 67 12986 13020
intro 13021
* 6 193
+ 12770 193
= 13023 13024
imp 61 13025
all 13026
+ 12776 0
= 10745 13028
ind 61
= 10749 1
+ 12782 0
= 1 13032
add0 12776
law 13034
refl 13028
law 13036
subst 13033 13028 12776 13035 13037
subst 9084 12776 13028 13038 12790
subst 13031 0 13028 13039 10753
mp 13029 13030 13040
* 168 6
= 13042 1
+ 7777 168
= 13044 1
+ 60 6
+ 69 5
+ 13047 168
= 13048 1
+ 60 5
s 13050
+ 13047 17
s 13052
= 13053 1
+ 12812 1
s 13055
+ 12814 5
s 13057
= 13058 1
+ 12812 193
+ 12814 6
= 13061 11973
refl 13060
law 13063
subst 13062 12812 12770 12823 13064
= 1 13061
addS 12812 1
law 13067
subst 13066 13060 13056 13068 13064
subst 13059 13060 13024 13065 13069
= 13053 193
+ 13047 1
+ 12828 5
= 13072 13073
+ 780 1
+ 12941 5
= 13075 13076
all 13077
spec 29 59 1055
spec 13078 1 13079
spec 13074 5 13080
refl 13051
law 13082
subst 13071 13050 13055 13081 13083
subst 13054 13056 13024 13070 13084
addS 60 5
law 13086
subst 13049 13051 13024 13085 13087
= 13044 11977
subst 13089 58 60 1055 10873
subst 13045 13046 13024 13088 13090
mulS 6 1
law 13092
subst 13043 10871 13024 13091 13093
intro 13094
gen 13095
mp 13027 13041 13096
gen 13097
mp 63 13022 13098
intro 13099
* 51 193
= 13101 193
imp 56 13102
all 13103
* 51 0
= 13105 0
ind 56
mul0 51
law 13108
mp 13106 13107 13109
* 51 6
= 13111 1
+ 55 51
+ 342 51
= 13114 1
+ 55 0
s 13116
+ 342 0
s 13118
= 13119 1
s 55
= 343 193
refl 13121
law 13123
subst 13122 55 1 1055 13124
= 13119 193
add0 55
law 13127
refl 13117
law 13129
subst 13126 13116 55 13128 13130
subst 13120 13121 193 13125 13131
addS 55 0
law 13133
subst 13115 13117 193 13132 13134
mulS 51 1
law 13136
subst 13112 13113 193 13135 13137
intro 13138
gen 13139
mp 13104 13110 13140
mp 57 13100 13141
intro 13142
= 4894 1
+ 12776 1
+ 12782 5
= 13146 1
= 13146 13
refl 13145
law 13149
subst 13148 12776 0 12787 13150
subst 13147 2 1 12756 13151
mulS 1 0
law 13153
subst 13144 13145 1 13152 13154
gen 13155
mp 54 13143 13156
intro 13157
* 0 193
= 13159 0
imp 49 13160
all 13161
* 0 0
= 13163 0
ind 49
mul0 0
law 13166
mp 13164 13165 13167
* 0 6
= 13169 1
+ 48 0
+ 12993 0
= 13172 1
add0 48
law 13174
subst 13173 48 0 1055 13175
mulS 0 1
law 13177
subst 13170 13171 0 13176 13178
intro 13179
gen 13180
mp 13162 13168 13181
mp 50 13158 13182
intro 13183
= 113 25
imp 13185 9837
= 128 8
= 127 5
imp 13187 13188
all 13189
spec 40 17 1055
spec 13190 5 13191
spec 13186 1 13192
= 135 1
= 12033 1
spec 14 5 7547
subst 13195 13 8 13196 1055
subst 13194 42 8 13197 12069
mp 36 13193 13198
intro 13199
gen 13200
gen 13201
gen 13202
mp 47 13184 13203
intro 13204
+ 17 193
= 13206 11971
imp 13207 37
imp 38 13208
all 13209
= 7519 7551
imp 13211 104
ind 38
subst 12737 7551 1 7555 1055
subst 2147 7519 1 13214 11990
intro 13215
mp 13212 13213 13216
= 12028 9
inj 25 8
law 13219
+ 112 6
= 13221 1
subst 13222 11971 9 12975 1055
= 1 13221
addS 17 1
law 13225
refl 13206
law 13227
subst 13224 13206 12028 13226 13228
subst 12031 13206 9 13223 13229
mp 13218 13220 13230
mp 36 1055 13231
intro 13232
intro 13233
gen 13234
mp 13210 13217 13235
gen 13236
gen 13237
mp 41 13205 13238
intro 13239
+ 112 18
= 13241 1
+ 12851 5
= 13243 1
+ 4852 1
+ 17 112
+ 13246 1
= 13247 5607
spec 4799 17 4800
spec 13248 1 13249
= 13243 13
spec 3282 5 3283
refl 19
law 13253
subst 13251 18 4852 13252 13254
subst 13244 13245 31 13250 13255
= 1 13243
+ 12851 1
= 13258 5606
spec 5631 5 5632
spec 13259 1 13260
subst 13257 19 20 13261 13254
subst 13242 19 31 13256 13262
gen 13263
gen 13264
gen 13265
mp 35 13240 13266
intro 13267
+ 17 13
+ 135 17
= 1 13270
spec 5631 1 5632
spec 4798 5 13272
refl 26
law 13274
subst 13271 26 13269 13273 13275
= 13241 113
refl 20
law 13278
subst 13277 8 13 5112 13279
subst 13242 13269 26 13276 13280
subst 13244 20 26 13281 13261
gen 13282
gen 13283
gen 13284
mp 30 13268 13285
intro 13286
+ 18 193
+ 17 11971
= 13288 13289
imp 21 13290
all 13291
+ 8 0
+ 5 7551
= 13293 13294
ind 21
+ 18 0
= 13297 1
= 18 25
= 1 7519
refl 7551
law 13301
subst 13300 7551 1 7555 13302
refl 8
law 13304
subst 13299 1 7551 13303 13305
add0 8
law 13307
subst 13298 8 13294 13306 13308
mp 13295 13296 13309
+ 12851 6
= 13311 1
s 19
s 13243
= 13314 1
s 20
s 13241
= 13317 1
+ 17 9
+ 112 12926
= 13320 113
= 1 11985
subst 13322 11971 9 12975 12001
refl 13319
law 13324
subst 13321 9 11971 13323 13325
= 1 13320
addS 17 8
law 13328
subst 13327 13319 13316 13329 13325
subst 13318 13319 13289 13326 13330
= 13314 193
refl 13313
law 13333
subst 13332 19 20 1055 13334
subst 13315 13316 13289 13331 13335
addS 18 1
law 13337
subst 13312 13313 13289 13336 13338
intro 13339
gen 13340
mp 13292 13310 13341
gen 13342
gen 13343
mp 24 13287 13344
intro 13345
= 11971 7489
imp 14 13347
all 13348
= 7551 2
ind 14
+ 0 5
= 1 13352
refl 2
law 13354
subst 13353 2 1 12756 13355
subst 12735 1 2 13356 7555
mp 13350 13351 13357
= 12926 1
s 13
= 1 7492
spec 11 1 1055
spec 10 5 13362
subst 13361 7489 13360 13363 7567
= 12926 193
refl 9
law 13366
subst 13365 8 13 1055 13367
subst 13359 13360 7489 13364 13368
subst 11986 9 7489 13369 12975
intro 13370
gen 13371
mp 13349 13358 13372
gen 13373
mp 16 13346 13374
intro 13375
+ 6 193
s 11971
= 13377 13378
imp 10 13379
all 13380
+ 193 0
= 13382 7552
ind 10
+ 6 0
= 13385 1
subst 11922 1 7551 13303 11947
add0 193
law 13388
subst 13386 193 7552 13387 13389
mp 13383 13384 13390
+ 168 6
= 13392 1
s 7
s 7495
= 13395 1
s 9
s 12926
= 13398 193
refl 13397
law 13400
subst 13399 9 11971 13323 13401
= 13395 193
refl 13394
law 13404
subst 13403 7 9 1055 13405
subst 13396 13397 13378 13402 13406
addS 6 1
law 13408
subst 13393 13394 13378 13407 13409
intro 13410
gen 13411
mp 13381 13391 13412
gen 13413
mp 12 13376 13414
intro 13415
+ 0 193
= 13417 193
imp 3 13418
all 13419
+ 0 0
= 13421 0
ind 3
add0 0
law 13424
mp 13422 13423 13425
+ 0 6
= 13427 1
s 2
s 13352
= 13430 193
refl 13429
law 13432
subst 13431 2 1 1055 13433
addS 0 1
law 13435
subst 13428 13429 193 13434 13436
intro 13437
gen 13438
mp 13420 13426 13439
mp 4 13416 13440"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (n4 = (Nat.succ 0))))) → (n3 = (Nat.succ n2))) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (n4 = (Nat.succ 0))))) → False) → (n3 = n2)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)))))))) → (((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (n4 = (Nat.succ 0))))) → (n3 = (Nat.succ n2))) ∧ (((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (n4 = (Nat.succ 0))))) → False) → (n3 = n2))))))))) :=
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
