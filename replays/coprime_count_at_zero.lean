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
= 23 0
imp 24 8
all 25
imp 26 8
s 4
+ 28 2
v n3
* 22 30
s 31
= 29 32
imp 33 8
all 34
imp 35 8
v n4
* 2 32
+ 38 4
= 37 39
imp 40 8
all 41
imp 42 8
imp 43 8
imp 36 44
imp 45 8
* 4 2
v n7
= 47 48
imp 49 8
all 50
imp 51 8
= 47 30
imp 53 8
all 54
imp 55 8
= 2 1
imp 56 57
imp 52 58
all 59
s 28
+ 61 2
s 22
* 63 30
s 64
= 62 65
imp 66 8
all 67
imp 68 8
* 2 65
+ 70 28
= 37 71
imp 72 8
all 73
imp 74 8
imp 75 8
imp 69 76
imp 77 8
imp 60 78
imp 60 8
= 29 65
imp 81 8
all 82
imp 83 8
+ 70 4
= 37 85
imp 86 8
all 87
imp 88 8
imp 89 8
imp 84 90
imp 91 8
imp 80 92
imp 93 8
imp 79 94
imp 95 8
imp 46 96
imp 27 97
all 98
all 99
s 30
+ 101 2
= 102 6
imp 103 8
all 104
imp 105 8
+ 13 30
= 12 107
imp 108 8
all 109
imp 110 8
imp 111 8
imp 106 112
imp 113 8
imp 114 8
imp 100 115
imp 116 8
imp 117 8
imp 21 118
imp 119 8
imp 120 8
all 121
imp 122 8
imp 123 8
all 124
imp 125 8
= 2 0
imp 126 127
all 128
all 129"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 1 0
imp 169 89
s 1
= 5 171
imp 172 89
all 173
imp 174 89
imp 170 175
all 176
imp 103 89
= 8 17
imp 179 89
all 180
imp 181 89
imp 178 182
all 183
all 184
imp 99 89
= 155 5
imp 187 89
all 188
imp 189 89
imp 186 190
imp 103 191
all 192
all 193
imp 182 99
imp 103 195
all 196
all 197
= 7 17
imp 199 89
all 200
imp 201 89
imp 178 202
all 203
all 204
s 122
+ 206 1
v n5
s 208
= 207 209
imp 210 89
all 211
imp 212 89
* 206 5
+ 214 107
= 215 208
* 206 1
+ 217 17
= 218 208
imp 219 182
imp 216 220
imp 213 221
all 222
all 223
all 224
all 225
all 226
all 227
s 107
= 155 229
imp 230 89
all 231
imp 232 89
* 229 1
+ 234 17
= 235 122
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
= 7 229
imp 243 89
all 244
imp 245 89
+ 234 5
= 247 122
imp 248 89
all 249
imp 250 89
imp 251 89
imp 246 252
imp 253 89
imp 254 99
imp 242 255
all 256
all 257
all 258
all 259
* 154 107
s 261
= 7 262
imp 263 89
all 264
imp 265 89
* 1 262
+ 267 5
= 122 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 266 273
imp 274 89
* 262 1
+ 276 5
= 277 122
imp 278 89
all 279
imp 280 89
imp 281 89
imp 266 282
imp 283 89
imp 275 284
all 285
all 286
all 287
all 288
* 229 122
s 290
= 155 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 17
= 208 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
= 7 291
imp 305 89
all 306
imp 307 89
+ 296 5
= 208 309
imp 310 89
all 311
imp 312 89
imp 313 89
imp 308 314
imp 315 89
imp 316 99
imp 304 317
all 318
all 319
all 320
all 321
all 322
+ 51 1
* 51 5
s 325
= 324 326
imp 327 89
all 328
imp 329 89
* 1 326
+ 331 0
= 17 332
imp 333 89
all 334
imp 335 89
imp 336 89
imp 330 337
imp 338 89
= 155 0
imp 340 89
all 341
imp 342 89
v n7
= 59 344
imp 345 89
all 346
imp 347 89
= 59 107
imp 349 89
all 350
imp 351 89
= 1 51
imp 352 353
imp 348 354
all 355
s 6
+ 357 1
s 154
* 359 107
s 360
= 358 361
imp 362 89
all 363
imp 364 89
* 1 361
+ 366 6
= 122 367
imp 368 89
all 369
imp 370 89
imp 371 89
imp 365 372
imp 373 89
imp 356 374
imp 356 89
= 7 361
imp 377 89
all 378
imp 379 89
+ 366 5
= 122 381
imp 382 89
all 383
imp 384 89
imp 385 89
imp 380 386
imp 387 89
imp 376 388
imp 389 89
imp 375 390
imp 391 89
imp 275 392
imp 343 393
all 394
all 395
+ 229 1
= 397 326
imp 398 89
all 399
imp 400 89
+ 331 107
= 17 402
imp 403 89
all 404
imp 405 89
imp 406 89
imp 401 407
imp 408 89
imp 409 89
imp 396 410
imp 411 89
imp 412 89
imp 339 413
imp 414 89
imp 415 89
all 416
imp 417 89
imp 418 89
all 419
hyp
= 5 0
= 17 0
* 51 17
s 424
= 207 425
imp 426 89
all 427
imp 428 89
* 1 425
+ 430 122
= 107 431
imp 432 89
all 433
imp 434 89
imp 435 89
imp 429 436
imp 437 89
= 7 425
imp 439 89
all 440
imp 441 89
+ 430 5
= 107 443
imp 444 89
all 445
imp 446 89
imp 447 89
imp 442 448
imp 449 89
= 107 1
imp 450 451
imp 438 452
* 51 107
s 454
= 155 455
imp 456 89
all 457
imp 458 89
* 1 455
+ 460 17
= 122 461
imp 462 89
all 463
imp 464 89
imp 465 89
imp 459 466
imp 467 89
= 7 455
imp 469 89
all 470
imp 471 89
+ 460 5
= 122 473
imp 474 89
all 475
imp 476 89
imp 477 89
imp 472 478
imp 479 89
imp 480 99
imp 468 481
all 482
v n6
= 484 297
imp 485 89
all 486
imp 487 89
imp 488 89
imp 295 489
imp 490 89
= 484 309
imp 492 89
all 493
imp 494 89
imp 495 89
imp 308 496
imp 497 89
imp 498 99
imp 491 499
all 500
all 501
all 502
spec 322 5 421
spec 503 1 504
spec 320 0 505
spec 483 17 506
spec 453 0 507
mp 409 508 421
mp 339 509 421
intro 510
mp 409 421 421
intro 512
intro 513
mp 411 421 514
intro 515
dne 516
mp 409 511 517
intro 518
mp 396 421 421
intro 520
intro 521
mp 411 421 522
intro 523
dne 524
mp 396 519 525
intro 526
mp 412 421 421
intro 528
intro 529
mp 414 421 530
intro 531
dne 532
mp 412 527 533
intro 534
mp 339 421 421
intro 536
intro 537
mp 414 421 538
intro 539
dne 540
mp 339 535 541
intro 542
mp 415 543 421
mp 423 421 544
intro 545
gen 546
mp 417 421 547
intro 548
dne 549
mp 422 421 550
intro 551
gen 552
mp 420 421 553
intro 554
dne 555
intro 556
gen 557
gen 558
intro 559
* 291 1
+ 561 5
= 562 208
imp 563 89
all 564
imp 565 89
imp 566 89
imp 308 567
imp 568 89
+ 561 17
= 570 208
imp 571 89
all 572
imp 573 89
imp 574 89
imp 295 575
imp 576 89
* 206 208
s 578
= 397 579
imp 580 89
all 581
imp 582 89
* 579 1
+ 584 107
= 585 484
imp 586 89
all 587
imp 588 89
imp 589 89
imp 583 590
imp 591 89
= 7 579
imp 593 89
all 594
imp 595 89
+ 584 5
= 597 484
imp 598 89
all 599
imp 600 89
imp 601 89
imp 596 602
imp 603 89
= 17 1
imp 604 605
imp 592 606
* 209 484
s 608
= 155 609
imp 610 89
all 611
imp 612 89
* 609 1
+ 614 17
= 615 344
imp 616 89
all 617
imp 618 89
imp 619 89
imp 613 620
imp 621 89
= 7 609
imp 623 89
all 624
imp 625 89
+ 614 5
= 627 344
imp 628 89
all 629
imp 630 89
imp 631 89
imp 626 632
imp 633 89
imp 634 99
imp 622 635
all 636
v n8
= 235 638
imp 639 89
all 640
imp 641 89
imp 642 89
imp 233 643
imp 644 89
= 247 638
imp 646 89
all 647
imp 648 89
imp 649 89
imp 246 650
imp 651 89
imp 652 99
imp 645 653
all 654
all 655
spec 259 122 421
spec 656 261 657
spec 637 5 658
spec 607 1 659
* 1 579
+ 661 5
= 484 662
imp 663 89
all 664
imp 665 89
imp 666 89
imp 596 667
imp 668 89
imp 669 604
* 154 484
s 671
= 7 672
imp 673 89
all 674
imp 675 89
* 1 672
+ 677 5
= 344 678
imp 679 89
all 680
imp 681 89
imp 682 89
imp 676 683
imp 684 89
* 672 1
+ 686 5
= 687 344
imp 688 89
all 689
imp 690 89
imp 691 89
imp 676 692
imp 693 89
imp 685 694
all 695
= 638 268
imp 697 89
all 698
imp 699 89
imp 700 89
imp 266 701
imp 702 89
= 277 638
imp 704 89
all 705
imp 706 89
imp 707 89
imp 266 708
imp 709 89
imp 703 710
all 711
all 712
spec 288 122 421
spec 713 107 714
spec 696 17 715
spec 670 5 716
mp 304 717 421
mp 577 660 718
spec 670 1 716
mp 316 720 421
mp 569 719 721
intro 722
intro 723
gen 724
gen 725
gen 726
gen 727
gen 728
mp 323 560 729
intro 730
mp 266 421 421
intro 732
intro 733
mp 274 421 734
intro 735
dne 736
mp 266 421 737
mp 272 421 421
intro 739
intro 740
mp 274 421 741
intro 742
dne 743
spec 572 1 421
* 291 5
+ 746 17
= 747 1
= 1 208
refl 122
law 750
subst 749 122 268 421 751
= 747 42
= 561 296
spec 66 262 421
spec 754 1 755
refl 277
law 757
subst 753 276 267 756 758
subst 748 268 122 752 759
mp 278 745 760
intro 761
mp 574 421 762
intro 763
gen 764
mp 271 744 765
intro 766
dne 767
mp 281 738 768
intro 769
intro 770
gen 771
gen 772
gen 773
gen 774
mp 289 731 775
intro 776
imp 219 89
all 778
= 107 17
+ 214 17
= 215 781
+ 1 122
+ 1 107
= 783 784
= 122 107
imp 785 786
+ 1 208
= 788 13
= 208 5
imp 789 790
all 791
spec 46 107 421
spec 792 17 793
spec 787 214 794
* 209 17
+ 796 122
= 797 1
= 484 1
* 209 1
+ 800 107
+ 796 107
= 801 802
= 1 5
= 1 17
= 8 107
imp 806 89
all 807
imp 808 89
imp 809 605
imp 116 810
spec 197 5 421
spec 811 1 812
= 397 209
imp 814 89
all 815
imp 816 89
s 484
= 207 818
imp 819 89
all 820
imp 821 89
* 209 5
+ 823 107
= 824 484
+ 800 122
= 826 484
imp 827 182
imp 825 828
imp 822 829
+ 209 1
s 344
= 831 832
imp 833 89
all 834
imp 835 89
* 818 5
+ 837 122
= 838 344
* 818 1
+ 840 208
= 841 344
imp 842 182
imp 839 843
imp 836 844
all 845
+ 818 1
s 638
= 847 848
imp 849 89
all 850
imp 851 89
* 832 5
+ 853 208
= 854 638
* 832 1
+ 856 17
= 857 638
imp 858 182
imp 855 859
imp 852 860
all 861
all 862
v n9
s 864
= 207 865
imp 866 89
all 867
imp 868 89
* 848 5
+ 870 107
= 871 864
* 848 1
+ 873 17
= 874 864
imp 875 182
imp 872 876
imp 869 877
all 878
all 879
all 880
v n10
= 215 882
= 218 882
imp 884 182
imp 883 885
imp 213 886
all 887
all 888
all 889
all 890
spec 227 208 421
spec 891 122 892
spec 881 17 893
spec 863 107 894
spec 846 1 895
spec 830 5 896
mp 817 897 421
mp 219 898 421
mp 216 899 421
mp 103 813 900
= 831 818
imp 902 89
all 903
imp 904 89
= 797 484
= 801 484
imp 907 809
imp 906 908
imp 905 909
= 847 832
imp 911 89
all 912
imp 913 89
+ 837 208
= 915 344
+ 840 122
= 917 344
imp 918 182
imp 916 919
imp 914 920
all 921
+ 832 1
= 923 848
imp 924 89
all 925
imp 926 89
+ 853 484
= 928 638
imp 929 859
imp 927 930
all 931
all 932
spec 881 107 893
spec 933 17 934
spec 922 5 935
spec 910 1 936
mp 213 937 421
mp 216 938 421
mp 219 939 421
mp 182 901 940
refl 5
law 942
subst 805 5 1 941 943
refl 1
law 945
subst 804 1 5 944 946
refl 781
law 948
subst 803 5 1 947 949
= 1 824
refl 218
law 952
subst 951 218 208 421 953
subst 799 218 781 950 954
subst 798 208 781 955 421
mp 782 795 956
mp 780 421 957
intro 958
gen 959
mp 779 421 960
intro 961
dne 962
mp 37 421 963
intro 964
gen 965
mp 238 421 966
intro 967
dne 968
intro 969
mp 251 421 421
intro 971
intro 972
mp 253 421 973
intro 974
dne 975
mp 251 970 976
intro 977
mp 246 421 421
intro 979
intro 980
mp 253 421 981
intro 982
dne 983
mp 246 978 984
intro 985
mp 254 986 421
intro 987
mp 239 421 421
intro 989
intro 990
mp 241 421 991
intro 992
dne 993
mp 239 988 994
intro 995
mp 233 421 421
intro 997
intro 998
mp 241 421 999
intro 1000
dne 1001
mp 233 996 1002
intro 1003
mp 242 1004 421
intro 1005
intro 1006
gen 1007
gen 1008
gen 1009
gen 1010
mp 260 777 1011
intro 1012
s 797
+ 1014 1
= 1015 797
imp 1016 89
all 1017
imp 1018 89
spec 167 215 421
+ 824 1
= 1021 797
imp 1022 89
all 1023
imp 1024 89
= 1015 824
imp 1026 89
all 1027
imp 1028 89
* 818 107
+ 1030 208
s 1031
+ 1032 1
* 818 17
+ 1034 122
= 1033 1035
imp 1036 89
all 1037
imp 1038 89
+ 1035 1
= 1040 5
imp 1041 89
all 1042
imp 1043 89
= 1033 5
imp 1045 89
all 1046
imp 1047 89
imp 1044 1048
imp 1039 1049
* 832 122
+ 1051 484
s 1052
+ 1053 1
= 1054 17
imp 1055 89
all 1056
imp 1057 89
= 1054 5
imp 1059 89
all 1060
imp 1061 89
imp 103 1062
imp 1058 1063
all 1064
s 215
spec 120 1066 421
spec 1065 218 1067
spec 1050 215 1068
+ 796 209
+ 1070 1
= 1071 824
imp 1072 89
all 1073
imp 1074 89
= 1015 1070
imp 1076 89
all 1077
imp 1078 89
+ 1030 818
= 1033 1080
imp 1081 89
all 1082
imp 1083 89
+ 1080 1
= 1085 5
imp 1086 89
all 1087
imp 1088 89
imp 1089 1048
imp 1084 1090
+ 214 206
spec 1065 1092 1067
spec 1091 218 1093
+ 796 206
+ 1095 1
= 1096 1070
imp 1097 89
all 1098
imp 1099 89
= 1015 1095
imp 1101 89
all 1102
imp 1103 89
+ 1030 209
= 1033 1105
imp 1106 89
all 1107
imp 1108 89
+ 1105 1
= 1110 5
imp 1111 89
all 1112
imp 1113 89
imp 1114 1048
imp 1109 1115
+ 214 229
spec 1065 1117 1067
spec 1116 1092 1118
= 1066 1117
= 1014 1
imp 1121 1048
spec 105 1066 421
spec 1122 1117 1123
= 1 1095
addS 214 107
law 1126
refl 1117
law 1128
subst 1125 1117 1066 1127 1129
mp 1120 1124 1130
mp 1104 1119 1131
+ 796 1
= 1133 796
imp 1134 89
all 1135
imp 1136 89
+ 1030 1
= 1138 1030
imp 1139 89
all 1140
imp 1141 89
= 831 5
imp 1143 89
all 1144
imp 1145 89
+ 1030 5
= 1110 1147
imp 1148 89
all 1149
imp 1150 89
imp 1146 1151
imp 1142 1152
+ 1051 1
= 1154 1051
imp 1155 89
all 1156
imp 1157 89
+ 1051 17
+ 1159 1
+ 1051 5
= 1160 1161
imp 1162 89
all 1163
imp 1164 89
imp 103 1165
imp 1158 1166
all 1167
* 848 208
+ 1169 1
= 1170 107
imp 1171 89
all 1172
imp 1173 89
+ 1169 17
+ 1175 1
= 1176 130
imp 1177 89
all 1178
imp 1179 89
imp 103 1180
imp 1174 1181
all 1182
all 1183
spec 139 214 421
spec 1184 214 1185
spec 1168 229 1186
spec 1153 206 1187
spec 92 214 421
mp 1137 1188 1189
mp 213 1190 421
mp 1100 1132 1191
mp 1079 1094 1192
+ 823 1
= 1194 824
imp 1195 89
all 1196
imp 1197 89
= 1071 823
imp 1199 89
all 1200
imp 1201 89
= 1085 1034
imp 1203 89
all 1204
imp 1205 89
+ 1034 1
= 1207 5
imp 1208 89
all 1209
imp 1210 89
imp 1211 1089
imp 1206 1212
+ 1051 832
+ 1214 1
= 1215 17
imp 1216 89
all 1217
imp 1218 89
= 1215 5
imp 1220 89
all 1221
imp 1222 89
imp 103 1223
imp 1219 1224
all 1225
spec 120 1092 421
spec 1226 217 1227
spec 1213 218 1228
* 209 154
+ 1230 1
= 1231 823
imp 1232 89
all 1233
imp 1234 89
= 1071 1230
imp 1236 89
all 1237
imp 1238 89
* 818 229
= 1085 1240
imp 1241 89
all 1242
imp 1243 89
+ 1240 1
= 1245 5
imp 1246 89
all 1247
imp 1248 89
imp 1249 1089
imp 1244 1250
* 206 6
spec 1226 1252 1227
spec 1251 217 1253
= 1092 1252
= 1070 1
imp 1256 1089
spec 105 1092 421
spec 1257 1252 1258
= 1 1230
mulS 206 5
law 1261
refl 1252
law 1263
subst 1260 1252 1092 1262 1264
mp 1255 1259 1265
mp 1239 1254 1266
= 831 209
imp 1268 89
all 1269
imp 1270 89
= 847 818
imp 1272 89
all 1273
imp 1274 89
= 397 5
imp 1276 89
all 1277
imp 1278 89
= 1245 837
imp 1280 89
all 1281
imp 1282 89
imp 1279 1283
imp 1275 1284
= 923 832
imp 1286 89
all 1287
imp 1288 89
* 832 17
+ 1290 1
= 1291 853
imp 1292 89
all 1293
imp 1294 89
imp 103 1295
imp 1289 1296
all 1297
+ 848 1
= 1299 107
imp 1300 89
all 1301
imp 1302 89
* 848 17
+ 1304 1
= 1305 143
imp 1306 89
all 1307
imp 1308 89
imp 103 1309
imp 1303 1310
all 1311
all 1312
spec 152 206 421
spec 1313 206 1314
spec 1298 6 1315
spec 1285 1 1316
spec 92 206 421
mp 1271 1317 1318
mp 190 1319 421
mp 1235 1267 1320
mp 1202 1229 1321
= 218 218
spec 1196 17 421
mp 1323 1324 953
intro 1325
mp 1198 1322 1326
mp 1075 1193 1327
mp 1029 1069 1328
= 218 215
= 824 1
imp 1331 1044
spec 105 218 421
spec 1332 215 1333
= 1 797
refl 215
law 1336
subst 1335 215 208 421 1337
subst 1331 208 215 1338 421
mp 1330 1334 1339
mp 1025 1329 1340
mp 1019 1020 1341
intro 1342
imp 182 89
spec 204 1 421
spec 203 5 1345
mp 1344 1346 421
mp 190 1343 1347
intro 1348
dne 1349
intro 1350
intro 1351
intro 1352
gen 1353
gen 1354
gen 1355
gen 1356
gen 1357
gen 1358
mp 228 1013 1359
intro 1360
imp 804 89
spec 193 1 421
spec 192 5 1363
imp 116 89
imp 1365 809
spec 184 5 421
spec 1366 1 1367
mp 178 1368 421
mp 182 1364 1369
imp 605 116
spec 105 5 421
spec 1371 1 1372
subst 804 1 5 421 946
mp 99 1373 1374
mp 103 421 1375
intro 1376
mp 1362 1370 1377
intro 1378
gen 1379
gen 1380
mp 205 1361 1381
intro 1382
= 155 17
imp 1384 89
all 1385
imp 1386 89
spec 167 5 421
= 397 17
imp 1389 89
all 1390
imp 1391 89
imp 103 1279
imp 1392 1393
= 207 17
imp 1395 89
all 1396
imp 1397 89
= 207 5
imp 1399 89
all 1400
imp 1401 89
imp 103 1402
imp 1398 1403
all 1404
spec 120 6 421
spec 1405 1 1406
spec 1394 5 1407
imp 605 89
imp 1409 1279
imp 116 1410
spec 193 5 421
spec 1411 1 1412
mp 103 1413 421
mp 186 1414 421
mp 190 1408 1415
mp 182 1416 421
mp 1387 1388 1417
intro 1418
dne 1419
intro 1420
intro 1421
gen 1422
gen 1423
mp 198 1383 1424
intro 1425
spec 176 1 421
mp 170 1427 421
= 207 107
imp 1429 89
all 1430
imp 1431 89
spec 1430 1 421
+ 206 5
= 1434 1
= 1 107
= 1 128
refl 130
law 1438
subst 1437 130 17 421 1439
refl 17
law 1441
subst 1436 17 130 1440 1442
= 1434 123
subst 805 5 171 421 943
+ 51 784
+ 107 171
+ 122 6
= 1 1448
= 1448 1
+ 107 324
+ 51 5
+ 122 1452
= 1453 1
+ 51 108
+ 122 5
+ 51 1456
= 1457 324
= 123 783
spec 15 107 421
spec 1459 1 1460
refl 1455
law 1462
subst 1458 108 784 1461 1463
+ 122 324
+ 51 123
= 1465 1466
+ 208 8
+ 208 1
+ 5 1469
= 1468 1470
all 1471
spec 34 107 421
spec 1472 51 1473
spec 1467 1 1474
subst 1454 1455 1446 1464 1475
= 1448 123
= 6 1
+ 1 51
spec 15 1 421
spec 14 51 1480
+ 5 51
= 1 1482
= 1482 1
+ 1 0
s 1485
+ 5 0
s 1487
= 1488 171
add0 1
law 1490
refl 1486
law 1492
subst 1489 1485 1 1491 1493
addS 1 0
law 1495
subst 1484 1486 171 1494 1496
refl 1479
law 1498
subst 1483 1479 171 1497 1499
subst 1478 1479 324 1481 1500
refl 1447
law 1502
subst 1477 171 324 1501 1503
subst 1450 1451 1446 1476 1504
subst 1449 1447 1446 1505 1503
+ 51 107
+ 1507 1
+ 51 122
+ 1509 5
= 1510 1
+ 1509 1
= 1512 1466
+ 1452 1
+ 51 8
= 1514 1515
all 1516
spec 23 51 421
spec 1517 107 1518
spec 1513 1 1519
subst 1511 1455 1446 1464 1520
= 1434 13
= 206 1
+ 107 51
spec 1459 51 1460
+ 122 51
= 1 1526
= 1526 1
+ 107 0
s 1529
+ 122 0
s 1531
= 1532 171
add0 107
law 1534
refl 1530
law 1536
subst 1533 1529 107 1535 1537
addS 107 0
law 1539
subst 1528 1530 229 1538 1540
refl 1524
law 1542
subst 1527 1524 229 1541 1543
subst 1523 1524 1507 1525 1544
refl 397
law 1546
subst 1522 229 1507 1545 1547
subst 1435 1508 1446 1521 1548
subst 1435 1446 1447 1506 1549
subst 1444 171 5 1445 1550
subst 1435 130 17 1443 1551
mp 1389 1433 1552
intro 1553
mp 1432 421 1554
intro 1555
gen 1556
mp 174 1428 1557
intro 1558
dne 1559
mp 1392 421 1560
intro 1561
= 107 108
subst 804 1 0 421 946
= 1 1529
+ 17 0
add0 17
law 1567
refl 1566
law 1569
subst 1565 1566 17 1568 1570
subst 1563 0 1 1564 1571
subst 451 25 5 421 1572
mp 37 421 1573
intro 1574
dne 1575
mp 1392 421 1576
intro 1577
mp 170 1562 1578
intro 1579
dne 1580
mp 1392 421 1581
intro 1582
gen 1583
mp 102 421 1584
intro 1585
dne 1586
intro 1587
intro 1588
gen 1589
gen 1590
mp 194 1426 1591
intro 1592
imp 190 89
= 8 154
imp 1595 89
all 1596
imp 1597 89
imp 1594 1598
all 1599
imp 184 1600
all 1601
imp 97 89
= 8 0
imp 1604 89
all 1605
imp 1606 89
imp 1603 1607
all 1608
ind 184
spec 97 1 421
mp 97 421 1611
intro 1612
dne 1613
intro 1614
gen 1615
mp 1609 1610 1616
= 25 229
imp 1618 89
all 1619
imp 1620 89
= 8 206
imp 1622 89
all 1623
imp 1624 89
spec 161 1 421
spec 160 17 1626
= 123 5
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
= 8 122
imp 1633 89
all 1634
imp 1635 89
imp 1632 1636
spec 1637 1 421
= 207 6
imp 1639 89
all 1640
imp 1641 89
imp 1631 1642
spec 161 17 421
spec 1643 1 1644
mp 116 1645 421
subst 1402 171 5 1445 1646
mp 1392 421 1647
intro 1648
mp 1365 1638 1649
mp 809 1627 1650
subst 1625 171 5 1445 1651
mp 1621 421 1652
intro 1653
gen 1654
mp 174 1428 1655
intro 1656
dne 1657
mp 1598 421 1658
intro 1659
= 8 229
imp 1661 89
all 1662
imp 1663 89
spec 97 6 421
subst 1664 0 1 1564 1665
mp 1598 421 1666
intro 1667
mp 170 1660 1668
intro 1669
dne 1670
intro 1671
gen 1672
intro 1673
gen 1674
mp 1602 1617 1675
mp 185 1593 1676
intro 1677
= 171 0
imp 1679 89
= 6 171
imp 1681 89
all 1682
imp 1683 89
imp 1680 1684
imp 176 1685
all 1686
= 0 0
imp 1688 89
= 0 171
imp 1690 89
all 1691
imp 1692 89
imp 1689 1693
ind 176
refl 0
law 1696
mp 1688 421 1697
intro 1698
dne 1699
intro 1700
mp 1694 1695 1701
= 171 171
spec 1682 1 421
refl 171
law 1705
mp 1703 1704 1706
intro 1707
intro 1708
intro 1709
gen 1710
mp 1687 1702 1711
mp 177 1678 1712
intro 1713
nz 1
law 1715
+ 5 171
= 1717 1487
+ 1 6
= 1719 1485
= 6 0
imp 1720 1721
+ 1 154
= 1723 13
= 154 5
imp 1724 1725
all 1726
spec 46 171 421
spec 1727 0 1728
spec 1722 5 1729
+ 17 6
= 1731 1
+ 154 5
= 1733 1
= 1 1566
add0 5
law 1736
refl 1487
law 1738
subst 1735 1487 5 1737 1739
subst 1734 5 1487 1740 421
+ 51 13
= 1 1733
+ 51 17
+ 1744 5
= 1745 1
+ 51 18
= 1747 324
= 25 42
spec 15 5 421
spec 1749 1 1750
refl 1515
law 1752
subst 1748 8 13 1751 1753
+ 1744 1
+ 51 25
= 1755 1756
spec 1517 5 1518
spec 1757 1 1758
subst 1746 1515 1742 1754 1759
= 1733 13
= 154 1
spec 1749 51 1750
+ 17 51
= 1 1764
= 1764 1
s 1566
= 1767 171
refl 1488
law 1769
subst 1768 1487 5 1737 1770
addS 5 0
law 1772
subst 1766 1488 6 1771 1773
refl 1482
law 1775
subst 1765 1482 6 1774 1776
subst 1762 1482 1452 1763 1777
refl 7
law 1779
subst 1761 6 1452 1778 1780
subst 1734 1514 1742 1760 1781
subst 1743 7 1742 1782 1780
+ 5 324
+ 17 1452
= 1785 1
+ 17 324
= 1787 1756
+ 107 8
+ 5 108
= 1789 1790
all 1791
spec 34 5 421
spec 1792 51 1793
spec 1788 1 1794
subst 1786 1515 1742 1754 1795
= 1731 25
refl 1717
law 1798
subst 1797 171 324 1501 1799
subst 1732 1784 1742 1796 1800
subst 1732 1742 7 1783 1801
subst 1732 7 1487 1741 1802
mp 1718 1730 1803
mp 1679 1716 1804
mp 89 421 1805
intro 1806
gen 1807
mp 165 421 1808
intro 1809
dne 1810
intro 1811
gen 1812
mp 168 1714 1813
intro 1814
= 397 154
imp 1816 89
all 1817
imp 1818 89
spec 1817 1 421
+ 229 5
= 1821 171
= 1 130
refl 25
law 1824
subst 1823 25 5 421 1825
subst 805 5 25 1826 943
= 1821 1
+ 51 42
s 25
s 130
= 1 1831
= 1831 1
+ 42 51
+ 5 107
+ 1835 51
= 1836 1
+ 1 1744
= 1784 1515
spec 34 1 421
spec 33 51 1840
spec 1839 17 1841
+ 1 1764
+ 5 1524
= 1844 8
= 108 784
spec 15 17 421
spec 1846 51 1847
refl 1843
law 1849
subst 1845 1764 1744 1848 1850
+ 1835 1
= 1852 1790
spec 23 1 421
spec 22 17 1854
spec 1853 51 1855
subst 1837 1843 1838 1851 1856
subst 1837 1838 1829 1842 1857
s 42
= 1 1836
+ 42 0
s 1861
+ 1835 0
s 1863
= 1864 171
add0 42
law 1866
refl 1862
law 1868
subst 1865 1861 42 1867 1869
addS 42 0
law 1871
subst 1837 1862 1859 1870 1872
refl 1834
law 1874
subst 1860 1834 1859 1873 1875
= 1831 171
spec 1846 1 1847
refl 1830
law 1879
subst 1877 25 42 1878 1880
subst 1833 1859 1834 1876 1881
subst 1833 1834 1829 1858 1882
subst 1832 1830 1829 1883 1880
+ 1507 5
= 1885 1
+ 51 130
= 1887 324
refl 1756
law 1889
subst 1888 25 42 1878 1890
= 1508 1455
spec 1517 17 1518
spec 1892 1 1893
subst 1886 1756 1829 1891 1894
= 1821 13
= 229 1
= 1 1524
= 1524 1
= 1530 171
refl 1767
law 1901
subst 1900 1566 17 1568 1902
addS 17 0
law 1904
subst 1899 1767 154 1903 1905
refl 1764
law 1907
subst 1898 1764 154 1906 1908
subst 1897 1764 1744 1848 1909
refl 155
law 1911
subst 1896 154 1744 1910 1912
subst 1828 1755 1829 1895 1913
subst 1828 1829 1830 1884 1914
subst 1822 25 5 1827 1915
mp 156 1820 1916
intro 1917
mp 1819 421 1918
intro 1919
gen 1920
mp 102 421 1921
intro 1922
dne 1923
intro 1924
gen 1925
gen 1926
mp 162 1815 1927
intro 1928
* 208 107
+ 1930 1
= 1931 141
imp 1932 89
all 1933
imp 1934 89
* 484 122
+ 1936 1
= 1937 1930
imp 1938 89
all 1939
imp 1940 89
* 5 107
* 122 1
+ 1942 1943
+ 1930 1944
= 1945 141
spec 1939 1944 421
* 17 122
+ 1948 64
+ 1936 1949
* 1 107
= 1950 1951
+ 208 5
+ 484 17
= 1 1954
refl 1953
law 1956
subst 1955 1953 122 421 1957
subst 749 122 1953 1958 751
* 1954 5
+ 1948 1960
+ 1936 1961
* 1954 1
= 1962 1963
= 1 1456
refl 108
law 1966
subst 1965 108 17 421 1967
subst 1436 17 108 1968 1442
= 1962 1
* 1 208
* 107 208
+ 1942 1972
+ 1971 1973
+ 64 1974
* 1953 108
* 1954 1456
= 1 1977
= 1977 1
+ 5 208
* 1980 784
+ 17 484
+ 5 122
* 1982 1983
= 1984 1
+ 64 1942
+ 1971 1972
+ 1986 1987
* 5 17
+ 1989 1948
* 5 484
* 122 484
+ 1991 1992
+ 1990 1993
= 1994 1
+ 1942 1987
+ 64 1996
+ 1948 1993
+ 1989 1998
+ 1989 1
= 1999 2000
+ 1991 1
+ 1948 2002
+ 1948 1
+ 1991 2004
= 2003 2005
+ 1972 8
+ 1972 1
+ 5 2008
= 2007 2009
all 2010
spec 34 1942 421
spec 2011 1971 2012
spec 2006 1972 2013
refl 1997
law 2015
subst 2001 1996 1974 2014 2016
+ 1990 1
+ 1989 2004
= 2018 2019
* 17 107
+ 2021 5
+ 2022 1
+ 2021 8
= 2023 2024
all 2025
spec 23 64 421
spec 2026 1942 2027
spec 2020 1987 2028
subst 1995 1997 1975 2017 2029
* 5 784
* 208 784
+ 2031 2032
* 17 1983
* 484 1983
+ 2034 2035
= 2036 1
+ 1986 2032
+ 1990 2035
= 2039 2018
= 2035 1
* 208 1
+ 2042 1930
* 484 5
+ 2044 1936
= 2045 1
+ 1971 1930
+ 1991 1936
= 2048 2002
* 484 1
* 1 484
= 2050 2051
spec 66 208 421
spec 2052 107 2053
refl 2047
law 2055
subst 2049 1930 1972 2054 2056
+ 1 1936
= 2045 2058
spec 2052 1 2053
refl 2043
law 2061
subst 2059 2042 1971 2060 2062
subst 2046 2047 1987 2057 2063
* 484 8
+ 2044 2050
= 2065 2066
* 344 8
* 344 5
* 344 1
+ 2069 2070
= 2068 2071
all 2072
spec 74 208 421
spec 2073 1 2074
spec 2067 107 2075
subst 2041 2043 1987 2064 2076
refl 2038
law 2078
subst 2040 2032 1987 2077 2079
+ 1 2035
= 2036 2081
= 2034 1
+ 59 1942
+ 69 1948
+ 1 1948
= 2085 2086
* 1 17
= 70 2088
spec 66 5 421
spec 2089 1 2090
refl 2084
law 2092
subst 2087 59 64 2091 2093
* 107 8
* 107 1
+ 143 2096
= 2095 2097
all 2098
spec 74 5 421
spec 2099 1 2100
spec 72 107 2101
subst 2083 2084 1986 2094 2102
refl 2033
law 2104
subst 2082 2031 1986 2103 2105
subst 2037 2038 1988 2080 2106
* 1982 1
+ 70 2050
= 2108 2109
* 130 1
+ 2096 59
= 2111 2112
all 2113
spec 80 5 421
spec 2114 208 2115
spec 2110 784 2116
subst 1985 2033 1988 2107 2117
subst 1985 1988 1975 2030 2118
* 1980 108
* 1982 1456
= 2121 2108
refl 2120
law 2123
subst 2122 108 784 1461 2124
* 1 1456
= 1977 2126
+ 484 1
+ 1 484
= 2128 2129
spec 15 208 421
spec 2130 5 2131
refl 1976
law 2133
subst 2127 1953 1980 2132 2134
subst 1979 2120 1981 2125 2135
subst 1979 1981 1975 2119 2136
subst 1978 1976 1975 2137 2134
+ 1971 1942
+ 64 2139
+ 1972 2140
+ 1991 1948
+ 1989 2142
+ 1992 2143
= 2144 1
+ 1972 2139
+ 64 2146
+ 1992 2142
+ 1989 2148
= 2149 2000
= 2148 1
+ 1972 1942
+ 1971 2152
+ 1992 1948
+ 1991 2154
= 2155 2002
+ 1992 1
+ 1 1992
= 2157 2158
spec 15 1972 421
spec 2159 1942 2160
refl 2153
law 2162
subst 2156 2152 1973 2161 2163
+ 1992 2002
+ 1991 2157
= 2165 2166
* 208 344
+ 2168 8
+ 2168 1
+ 5 2170
= 2169 2171
all 2172
spec 34 1972 421
spec 2173 1971 2174
spec 2167 1942 2175
subst 2151 2153 1974 2164 2176
refl 2147
law 2178
subst 2150 2146 1974 2177 2179
+ 1992 2000
+ 1989 2157
= 2181 2182
spec 2173 64 2174
spec 2183 2139 2184
subst 2145 2147 1975 2180 2185
* 1953 1
+ 1942 2187
+ 1972 2188
+ 1992 1961
= 2190 2157
= 1961 1
+ 64 1971
+ 1942 2193
+ 1989 1991
+ 1948 2195
= 2196 1
+ 1942 1971
+ 64 2198
+ 1948 1991
+ 1989 2200
= 2201 2000
= 2004 2086
spec 15 1942 421
spec 2203 1971 2204
refl 2199
law 2206
subst 2202 2198 2139 2205 2207
+ 1948 2000
= 2209 2019
spec 2011 64 2012
spec 2210 1971 2211
subst 2197 2199 2140 2208 2212
= 1961 2004
= 1960 1
* 1980 1
* 1982 5
= 2217 1
+ 59 2042
+ 69 2044
= 2220 1
+ 64 2042
+ 1989 2044
= 2223 2000
refl 2222
law 2225
subst 2224 2042 1971 2060 2226
+ 1 2044
= 2220 2228
refl 2219
law 2230
subst 2229 59 64 2091 2231
subst 2221 2222 2193 2227 2232
spec 2110 1 2116
subst 2218 2219 2193 2233 2234
= 1960 64
refl 2187
law 2237
subst 2236 1953 1980 2132 2238
subst 2215 2216 2193 2235 2239
refl 2188
law 2241
subst 2214 2187 2193 2240 2242
subst 2192 2194 2140 2213 2243
refl 2189
law 2245
subst 2191 2188 2140 2244 2246
+ 1 1961
= 1962 2248
+ 1930 2188
refl 2250
law 2251
subst 2249 1930 1972 2054 2252
subst 1970 2189 2141 2247 2253
subst 1970 2141 1975 2186 2254
subst 1970 1975 1976 2138 2255
subst 1964 108 17 1969 2256
subst 1952 1953 122 1959 2257
mp 1946 1947 2258
intro 2259
mp 1941 421 2260
intro 2261
gen 2262
mp 111 421 2263
intro 2264
dne 2265
mp 1935 421 2266
intro 2267
gen 2268
mp 126 421 2269
intro 2270
dne 2271
intro 2272
intro 2273
gen 2274
gen 2275
gen 2276
gen 2277
mp 153 1929 2278
intro 2279
+ 208 107
+ 2281 1
= 2282 128
imp 2283 89
all 2284
imp 2285 89
+ 484 122
+ 2287 1
= 2288 2281
imp 2289 89
all 2290
imp 2291 89
+ 2281 8
= 2293 128
spec 2290 8 421
+ 2287 18
= 2296 784
+ 1954 1
= 2296 2298
= 2296 1
+ 107 208
+ 5 2301
+ 1 2302
+ 1953 108
+ 1954 1456
= 1 2305
= 2305 1
+ 1980 784
+ 1982 1983
= 2309 1
+ 1 2301
+ 5 2311
spec 1792 1 1793
spec 32 2301 2313
+ 208 784
+ 5 2315
+ 484 1983
+ 17 2317
= 2318 25
= 2317 1
+ 1 2281
+ 5 2287
= 2322 8
spec 2130 107 2131
refl 2321
law 2325
subst 2323 2281 2301 2324 2326
+ 484 8
+ 5 2128
= 2328 2329
+ 344 8
+ 344 1
+ 5 2332
= 2331 2333
all 2334
spec 34 208 421
spec 2335 1 2336
spec 2330 107 2337
subst 2320 2321 2311 2327 2338
refl 2316
law 2340
subst 2319 2315 2311 2339 2341
+ 1982 1
+ 17 2128
= 2343 2344
+ 130 1
= 2346 1789
all 2347
spec 23 5 421
spec 2348 208 2349
spec 2345 784 2350
subst 2310 2316 2312 2342 2351
subst 2310 2312 2303 2314 2352
+ 1980 108
+ 1982 1456
= 2355 2343
refl 2354
law 2357
subst 2356 108 784 1461 2358
+ 1 1456
= 2305 2360
refl 2304
law 2362
subst 2361 1953 1980 2132 2363
subst 2307 2354 2308 2359 2364
subst 2307 2308 2303 2353 2365
subst 2306 2304 2303 2366 2363
+ 2301 13
+ 122 484
+ 5 17
+ 2369 2370
= 2371 1
+ 1 1980
+ 107 2373
+ 5 1982
+ 122 2375
= 2376 1
+ 107 1980
+ 1 2378
+ 122 1982
+ 5 2380
= 2381 8
+ 122 25
+ 17 123
= 2383 2384
spec 1472 5 1473
spec 2385 208 2386
refl 2379
law 2388
subst 2382 2378 2302 2387 2389
+ 122 8
+ 5 123
= 2391 2392
spec 1472 1 1473
spec 2393 1980 2394
subst 2377 2379 2303 2390 2395
+ 208 13
+ 107 2397
+ 484 2370
+ 122 2399
= 2400 123
= 2399 1
+ 1 1953
+ 5 1954
= 2404 8
refl 2403
law 2406
subst 2405 1953 1980 2132 2407
spec 2330 5 2337
subst 2402 2403 2373 2408 2409
refl 2398
law 2411
subst 2401 2397 2373 2410 2412
+ 2369 1
+ 122 2128
= 2414 2415
+ 1953 1
= 2417 1468
all 2418
spec 23 107 421
spec 2419 208 2420
spec 2416 13 2421
subst 2372 2398 2374 2413 2422
subst 2372 2374 2303 2396 2423
+ 2301 8
+ 2369 18
= 2426 2414
refl 2425
law 2428
subst 2427 8 13 1751 2429
+ 1 18
= 2296 2431
refl 2293
law 2433
subst 2432 2281 2301 2324 2434
subst 2300 2425 2368 2430 2435
subst 2300 2368 2303 2424 2436
subst 2300 2303 2304 2367 2437
subst 2299 108 17 1969 2438
subst 2297 1953 122 1959 2439
mp 2294 2295 2440
intro 2441
mp 2292 421 2442
intro 2443
gen 2444
mp 111 421 2445
intro 2446
dne 2447
mp 2286 421 2448
intro 2449
gen 2450
mp 126 421 2451
intro 2452
dne 2453
intro 2454
intro 2455
gen 2456
gen 2457
gen 2458
gen 2459
mp 140 2280 2460
intro 2461
= 123 17
imp 2463 89
all 2464
imp 2465 89
= 1469 107
imp 2467 89
all 2468
imp 2469 89
= 2391 17
spec 2468 8 421
+ 208 18
= 2473 1
= 2473 13
= 1 122
+ 208 17
= 1 2477
refl 1456
law 2479
subst 2478 1456 107 421 2480
refl 107
law 2482
subst 2476 107 1456 2481 2483
+ 1 1983
+ 1456 1
+ 2477 5
= 1 2487
= 2487 1
+ 1983 1
+ 17 208
+ 2491 5
= 2492 1
+ 5 783
spec 32 122 2313
+ 17 1953
= 2496 25
= 1469 788
spec 15 122 421
spec 2498 1 2499
refl 2392
law 2501
subst 2497 123 783 2500 2502
+ 2491 1
+ 17 1469
= 2504 2505
spec 2348 122 2349
spec 2506 1 2507
subst 2493 2392 2494 2503 2508
subst 2493 2494 2485 2495 2509
= 2487 13
spec 2498 5 2499
refl 2486
law 2513
subst 2511 1456 1983 2512 2514
subst 2489 2490 2485 2510 2515
subst 2488 2486 2485 2516 2514
+ 122 13
+ 208 2370
= 2519 1
+ 5 2477
= 2521 8
refl 2360
law 2523
subst 2522 1456 1983 2512 2524
all 2330
spec 34 122 421
spec 2526 1 2527
spec 1471 5 2528
subst 2520 2360 2485 2525 2529
= 2473 1469
refl 2391
law 2532
subst 2531 8 13 1751 2533
subst 2474 2518 2485 2530 2534
subst 2474 2485 2486 2517 2535
subst 2475 1456 107 2484 2536
subst 2474 108 17 1969 2537
mp 2471 2472 2538
intro 2539
mp 2470 421 2540
intro 2541
gen 2542
mp 111 421 2543
intro 2544
dne 2545
mp 2466 421 2546
intro 2547
gen 2548
mp 111 421 2549
intro 2550
dne 2551
intro 2552
intro 2553
gen 2554
gen 2555
gen 2556
mp 121 2462 2557
intro 2558
= 1487 1
spec 101 0 421
= 1566 1
subst 2562 5 1 421 1737
mp 2560 2561 2563
intro 2564
intro 2565
gen 2566
gen 2567
mp 106 2559 2568
intro 2569
spec 95 1 421
spec 3 1 421
mp 3 2571 2572
intro 2573
gen 2574
mp 98 2570 2575
intro 2576
= 1485 1
spec 90 0 421
mp 2578 2579 1491
intro 2580
gen 2581
mp 93 2577 2582
intro 2583
* 69 171
* 5 171
* 17 2586
= 2585 2587
imp 84 2588
all 2589
* 59 0
* 1 0
* 5 2592
= 2591 2593
ind 84
* 69 0
= 2596 1
= 0 1
* 5 0
* 17 0
= 2600 70
= 1 2599
mul0 1
law 2603
refl 2592
law 2605
subst 2602 2592 0 2604 2606
refl 2599
law 2608
subst 2601 0 2592 2607 2609
= 1 2600
mul0 5
law 2612
subst 2611 2599 0 2613 2609
subst 2598 2599 2593 2610 2614
mul0 59
law 2616
subst 2597 0 2593 2615 2617
mp 2594 2595 2618
* 107 17
* 2620 6
= 2621 1
+ 82 69
* 2620 5
+ 2624 2620
= 2625 1
+ 83 69
* 107 69
+ 2628 2620
= 2629 1
+ 59 5
* 17 2631
+ 69 17
* 107 2633
= 2634 2096
* 17 6
= 1 2636
mulS 5 1
law 2638
refl 2586
law 2640
subst 2637 2586 2631 2639 2641
refl 2632
law 2643
subst 2635 2631 2586 2642 2644
= 1 2634
+ 69 1
* 107 2647
+ 2628 2096
= 2648 2649
* 122 8
* 122 5
+ 2652 1943
= 2651 2653
all 2654
spec 74 17 421
spec 2655 59 2656
spec 2650 5 2657
subst 2646 2632 2627 2658 2644
subst 2630 2632 2587 2645 2659
+ 1 2620
= 2625 2661
refl 2623
law 2663
subst 2662 82 83 421 2664
subst 2626 2627 2587 2660 2665
mulS 69 1
law 2667
subst 2622 2623 2587 2666 2668
intro 2669
gen 2670
mp 2590 2619 2671
gen 2672
gen 2673
mp 87 2584 2674
intro 2675
+ 107 17
* 2677 5
= 2678 1
* 1 18
* 5 2677
= 2681 1
+ 2088 64
+ 1942 1989
= 2684 1
+ 70 64
+ 143 1989
+ 143 1
= 2687 2688
spec 66 1 421
spec 65 5 2690
refl 2686
law 2692
subst 2689 64 59 2691 2693
+ 1 1989
= 2684 2695
spec 65 17 2690
refl 2683
law 2698
subst 2696 2088 70 2697 2699
subst 2685 2686 77 2694 2700
* 5 108
+ 1942 59
= 2702 2703
spec 74 1 421
spec 73 17 2705
spec 2704 5 2706
subst 2682 2683 77 2701 2707
* 2677 1
* 1 2677
= 2709 2710
spec 66 18 421
spec 2711 1 2712
subst 2679 2680 77 2708 2713
gen 2714
gen 2715
gen 2716
mp 81 2676 2717
intro 2718
* 17 1717
* 17 171
+ 69 2721
= 2720 2722
imp 72 2723
all 2724
* 5 1485
+ 59 2599
= 2726 2727
ind 72
* 17 1487
= 2730 1
= 69 1
+ 59 0
+ 69 0
= 2734 2647
refl 2733
law 2736
subst 2735 0 2599 2614 2737
= 1 2734
add0 59
law 2740
subst 2739 2733 59 2741 2737
subst 2732 2733 2727 2738 2742
= 2730 70
refl 2726
law 2745
subst 2744 1485 1 1491 2746
subst 2731 59 2727 2743 2747
mp 2728 2729 2748
* 107 1731
= 2750 1
* 17 9
s 18
* 107 2753
= 2754 1
+ 68 17
* 107 18
+ 2757 107
= 2758 1
+ 71 17
+ 2620 143
+ 2761 107
= 2762 1
+ 70 17
+ 69 2764
+ 143 107
+ 2620 2766
+ 2620 1
= 2767 2768
* 107 6
= 1 2770
mulS 17 1
law 2772
refl 2721
law 2774
subst 2771 2721 2764 2773 2775
refl 2765
law 2777
subst 2769 2764 2721 2776 2778
+ 2761 1
+ 2620 2688
= 2780 2781
* 122 107
+ 2783 5
+ 2784 1
+ 2783 8
= 2785 2786
all 2787
spec 23 69 421
spec 2788 70 2789
spec 2782 17 2790
subst 2763 2765 2722 2779 2791
= 2758 784
refl 2756
law 2794
subst 2793 68 71 421 2795
subst 2759 2760 2722 2792 2796
mulS 17 8
law 2798
subst 2755 2756 2722 2797 2799
= 2750 2096
addS 5 1
law 2802
refl 2720
law 2804
subst 2801 1717 9 2803 2805
subst 2751 2752 2722 2800 2806
intro 2807
gen 2808
mp 2725 2749 2809
gen 2810
gen 2811
mp 75 2719 2812
intro 2813
* 171 5
= 2586 2815
imp 65 2816
all 2817
= 2592 48
ind 65
= 2599 1
* 0 5
= 1 2822
spec 49 1 421
refl 48
law 2825
subst 2823 48 0 2824 2826
subst 2821 0 48 2827 2604
mp 2819 2820 2828
= 2636 1
= 2633 1
+ 64 5
* 6 17
= 1 2833
spec 62 1 421
spec 61 5 2835
refl 2815
law 2837
subst 2834 2815 2832 2836 2838
= 2633 42
refl 2631
law 2841
subst 2840 59 64 421 2842
subst 2831 2832 2815 2839 2843
subst 2830 2631 2815 2844 2639
intro 2845
gen 2846
mp 2818 2829 2847
gen 2848
mp 67 2814 2849
intro 2850
* 6 171
+ 2586 171
= 2852 2853
imp 61 2854
all 2855
* 171 0
+ 2592 0
= 2857 2858
ind 61
* 6 0
= 2861 1
+ 2599 0
= 1 2863
add0 2592
law 2865
refl 2858
law 2867
subst 2864 2858 2592 2866 2868
subst 2598 2592 2858 2869 2607
mul0 171
law 2871
subst 2862 0 2858 2870 2872
mp 2859 2860 2873
* 154 6
= 2875 1
+ 58 6
* 154 5
+ 2878 154
= 2879 1
+ 60 6
+ 69 5
+ 2882 154
= 2883 1
+ 60 5
s 2885
+ 2882 17
s 2887
= 2888 1
+ 2631 1
s 2890
+ 2633 5
s 2892
= 2893 1
+ 2631 171
+ 2633 6
= 2896 1719
refl 2895
law 2898
subst 2897 2631 2586 2642 2899
= 1 2896
addS 2631 1
law 2902
subst 2901 2895 2891 2903 2899
subst 2894 2895 2853 2900 2904
= 2888 171
+ 2882 1
+ 2647 5
= 2907 2908
+ 2620 5
+ 2910 1
+ 2768 5
= 2911 2912
all 2913
spec 29 59 421
spec 2914 1 2915
spec 2909 5 2916
refl 2886
law 2918
subst 2906 2885 2890 2917 2919
subst 2889 2891 2853 2905 2920
addS 60 5
law 2922
subst 2884 2886 2853 2921 2923
= 2879 1723
refl 2877
law 2926
subst 2925 58 60 421 2927
subst 2880 2881 2853 2924 2928
mulS 6 1
law 2930
subst 2876 2877 2853 2929 2931
intro 2932
gen 2933
mp 2856 2874 2934
gen 2935
mp 63 2851 2936
intro 2937
* 51 171
= 2939 171
imp 56 2940
all 2941
* 51 0
= 2943 0
ind 56
mul0 51
law 2946
mp 2944 2945 2947
* 51 6
= 2949 1
+ 55 51
+ 325 51
= 2952 1
+ 55 0
s 2954
+ 325 0
s 2956
= 2957 1
s 55
= 326 171
refl 2959
law 2961
subst 2960 55 1 421 2962
= 2957 171
add0 55
law 2965
refl 2955
law 2967
subst 2964 2954 55 2966 2968
subst 2958 2959 171 2963 2969
addS 55 0
law 2971
subst 2953 2955 171 2970 2972
mulS 51 1
law 2974
subst 2950 2951 171 2973 2975
intro 2976
gen 2977
mp 2942 2948 2978
mp 57 2938 2979
intro 2980
* 5 51
= 2982 1
+ 2592 1
+ 2599 5
= 2985 1
= 2985 13
refl 2984
law 2988
subst 2987 2592 0 2604 2989
subst 2986 2 1 2572 2990
mulS 1 0
law 2992
subst 2983 2984 1 2991 2993
gen 2994
mp 54 2981 2995
intro 2996
* 0 171
= 2998 0
imp 49 2999
all 3000
* 0 0
= 3002 0
ind 49
mul0 0
law 3005
mp 3003 3004 3006
* 0 6
= 3008 1
+ 48 0
+ 2822 0
= 3011 1
add0 48
law 3013
subst 3012 48 0 421 3014
mulS 0 1
law 3016
subst 3009 3010 0 3015 3017
intro 3018
gen 3019
mp 3001 3007 3020
mp 50 2997 3021
intro 3022
= 108 25
imp 3024 780
= 123 8
= 122 5
imp 3026 3027
all 3028
spec 40 17 421
spec 3029 5 3030
spec 3025 1 3031
= 130 1
= 1835 1
spec 14 5 1480
subst 3034 13 8 3035 421
subst 3033 42 8 3036 1878
mp 36 3032 3037
intro 3038
gen 3039
gen 3040
gen 3041
mp 47 3023 3042
intro 3043
+ 17 171
= 3045 1717
imp 3046 37
imp 38 3047
all 3048
= 1487 1485
imp 3050 99
ind 38
subst 2562 1485 1 1491 421
subst 605 1487 1 3053 1740
intro 3054
mp 3051 3052 3055
= 1830 9
inj 25 8
law 3058
+ 107 6
= 3060 1
subst 3061 1717 9 2803 421
= 1 3060
addS 17 1
law 3064
refl 3045
law 3066
subst 3063 3045 1830 3065 3067
subst 1833 3045 9 3062 3068
mp 3057 3059 3069
mp 36 421 3070
intro 3071
intro 3072
gen 3073
mp 3049 3056 3074
gen 3075
gen 3076
mp 41 3044 3077
intro 3078
+ 107 18
= 3080 1
+ 2677 5
= 3082 1
+ 2370 1
+ 17 107
+ 3085 1
+ 17 108
= 3086 3087
spec 2348 17 2349
spec 3088 1 3089
= 3082 13
spec 1846 5 1847
refl 19
law 3093
subst 3091 18 2370 3092 3094
subst 3083 3084 31 3090 3095
= 1 3082
+ 2677 1
+ 107 25
= 3098 3099
= 2486 2391
all 3101
spec 23 17 421
spec 3102 5 3103
spec 3100 1 3104
subst 3097 19 20 3105 3094
subst 3081 19 31 3096 3106
gen 3107
gen 3108
gen 3109
mp 35 3079 3110
intro 3111
+ 17 13
+ 130 17
= 1 3114
spec 3102 1 3103
spec 2347 5 3116
refl 26
law 3118
subst 3115 26 3113 3117 3119
= 3080 108
refl 20
law 3122
subst 3121 8 13 1751 3123
subst 3081 3113 26 3120 3124
subst 3083 20 26 3125 3105
gen 3126
gen 3127
gen 3128
mp 30 3112 3129
intro 3130
+ 18 171
+ 17 1717
= 3132 3133
imp 21 3134
all 3135
+ 8 0
+ 5 1485
= 3137 3138
ind 21
+ 18 0
= 3141 1
= 18 25
= 1 1487
refl 1485
law 3145
subst 3144 1485 1 1491 3146
refl 8
law 3148
subst 3143 1 1485 3147 3149
add0 8
law 3151
subst 3142 8 3138 3150 3152
mp 3139 3140 3153
+ 2677 6
= 3155 1
s 19
s 3082
= 3158 1
s 20
s 3080
= 3161 1
+ 17 9
+ 107 2753
= 3164 108
= 1 1731
subst 3166 1717 9 2803 1799
refl 3163
law 3168
subst 3165 9 1717 3167 3169
= 1 3164
addS 17 8
law 3172
subst 3171 3163 3160 3173 3169
subst 3162 3163 3133 3170 3174
= 3158 171
refl 3157
law 3177
subst 3176 19 20 421 3178
subst 3159 3160 3133 3175 3179
addS 18 1
law 3181
subst 3156 3157 3133 3180 3182
intro 3183
gen 3184
mp 3136 3154 3185
gen 3186
gen 3187
mp 24 3131 3188
intro 3189
+ 171 5
= 1717 3191
imp 14 3192
all 3193
= 1485 2
ind 14
+ 0 5
= 1 3197
refl 2
law 3199
subst 3198 2 1 2572 3200
subst 2560 1 2 3201 1491
mp 3195 3196 3202
= 2753 1
s 13
+ 6 17
= 1 3206
spec 11 1 421
spec 10 5 3208
refl 3191
law 3210
subst 3207 3191 3205 3209 3211
= 2753 171
refl 9
law 3214
subst 3213 8 13 421 3215
subst 3204 3205 3191 3212 3216
subst 1732 9 3191 3217 2803
intro 3218
gen 3219
mp 3194 3203 3220
gen 3221
mp 16 3190 3222
intro 3223
+ 6 171
s 1717
= 3225 3226
imp 10 3227
all 3228
+ 171 0
= 3230 1486
ind 10
+ 6 0
= 3233 1
subst 1681 1 1485 3147 1706
add0 171
law 3236
subst 3234 171 1486 3235 3237
mp 3231 3232 3238
+ 154 6
= 3240 1
s 7
s 1733
= 3243 1
s 9
s 2753
= 3246 171
refl 3245
law 3248
subst 3247 9 1717 3167 3249
= 3243 171
refl 3242
law 3252
subst 3251 7 9 421 3253
subst 3244 3245 3226 3250 3254
addS 6 1
law 3256
subst 3241 3242 3226 3255 3257
intro 3258
gen 3259
mp 3229 3239 3260
gen 3261
mp 12 3224 3262
intro 3263
+ 0 171
= 3265 171
imp 3 3266
all 3267
+ 0 0
= 3269 0
ind 3
add0 0
law 3272
mp 3270 3271 3273
+ 0 6
= 3275 1
s 2
s 3197
= 3278 171
refl 3277
law 3280
subst 3279 2 1 421 3281
addS 0 1
law 3283
subst 3276 3277 171 3282 3284
intro 3285
gen 3286
mp 3268 3274 3287
mp 4 3264 3288"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = 0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = 0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)))))))) → (n1 = 0)))) :=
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
