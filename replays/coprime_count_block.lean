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
v n1
* 11 3
v n4
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
* 5 3
v n2
= 27 28
imp 29 7
all 30
imp 31 7
imp 32 7
+ 1 3
* 1 11
s 35
= 34 36
imp 37 7
all 38
imp 39 7
* 3 36
+ 41 0
= 28 42
imp 43 7
all 44
imp 45 7
imp 46 7
imp 40 47
imp 48 7
s 28
+ 50 3
v n9
v n7
* 52 53
= 51 54
imp 55 7
all 56
imp 57 7
s 11
+ 59 3
* 50 5
s 61
= 60 62
imp 63 7
all 64
imp 65 7
* 3 62
+ 67 11
= 13 68
imp 69 7
all 70
imp 71 7
imp 72 7
imp 66 73
imp 74 7
v n10
* 76 52
= 12 77
imp 78 7
all 79
imp 80 7
= 12 5
imp 82 7
all 83
imp 84 7
imp 85 18
imp 81 86
all 87
s 59
+ 89 3
s 50
* 91 5
s 92
= 90 93
imp 94 7
all 95
imp 96 7
* 3 93
+ 98 59
= 13 99
imp 100 7
all 101
imp 102 7
imp 103 7
imp 97 104
imp 105 7
imp 88 106
imp 88 7
= 60 93
imp 109 7
all 110
imp 111 7
+ 98 11
= 13 113
imp 114 7
all 115
imp 116 7
imp 117 7
imp 112 118
imp 119 7
imp 108 120
imp 121 7
imp 107 122
imp 123 7
imp 75 124
imp 58 125
all 126
all 127
s 13
+ 129 3
v n5
* 53 131
s 132
* 133 11
s 134
= 130 135
imp 136 7
all 137
imp 138 7
* 3 135
+ 140 13
= 28 141
imp 142 7
all 143
imp 144 7
imp 145 7
imp 139 146
imp 147 7
imp 148 7
imp 128 149
imp 150 7
imp 151 7
imp 49 152
imp 153 7
imp 154 7
all 155
imp 156 7
imp 157 7
all 158
imp 159 7
= 51 53
imp 161 7
all 162
imp 163 7
= 12 52
imp 165 7
all 166
imp 167 7
imp 168 86
all 169
imp 170 106
imp 170 7
imp 172 120
imp 173 7
imp 171 174
imp 175 7
imp 75 176
imp 164 177
all 178
all 179
s 5
+ 181 3
s 131
* 183 11
s 184
= 182 185
imp 186 7
all 187
imp 188 7
* 3 185
+ 190 5
= 28 191
imp 192 7
all 193
imp 194 7
imp 195 7
imp 189 196
imp 197 7
imp 198 7
imp 180 199
imp 200 7
imp 201 7
imp 49 202
imp 203 7
imp 204 7
all 205
imp 206 7
imp 207 7
all 208
imp 209 7
imp 58 177
all 211
all 212
+ 13 5
s 214
+ 215 3
= 216 135
imp 217 7
all 218
imp 219 7
+ 140 214
= 28 221
imp 222 7
all 223
imp 224 7
imp 225 7
imp 220 226
imp 227 7
imp 228 7
imp 213 229
imp 230 7
imp 231 7
imp 49 232
imp 233 7
imp 234 7
all 235
imp 236 7
imp 237 7
all 238
imp 239 7
imp 210 240
imp 160 241
all 242
all 243
= 60 13
imp 245 7
all 246
imp 247 7
v n8
* 76 249
s 53
+ 250 251
= 51 252
imp 253 7
all 254
imp 255 7
v n11
* 257 76
= 12 258
imp 259 7
all 260
imp 261 7
imp 262 86
all 263
imp 264 106
imp 264 7
imp 266 120
imp 267 7
imp 265 268
imp 269 7
imp 75 270
imp 256 271
all 272
all 273
v n6
* 249 275
+ 276 183
s 277
* 278 11
s 279
= 130 280
imp 281 7
all 282
imp 283 7
* 3 280
+ 285 13
= 28 286
imp 287 7
all 288
imp 289 7
imp 290 7
imp 284 291
imp 292 7
imp 293 7
imp 274 294
imp 295 7
imp 296 7
imp 49 297
imp 298 7
imp 299 7
all 300
imp 301 7
imp 302 7
all 303
imp 304 7
s 249
= 51 306
imp 307 7
all 308
imp 309 7
= 12 76
imp 311 7
all 312
imp 313 7
imp 314 86
all 315
imp 316 106
imp 316 7
imp 318 120
imp 319 7
imp 317 320
imp 321 7
imp 75 322
imp 310 323
all 324
all 325
s 275
s 327
* 328 11
s 329
= 182 330
imp 331 7
all 332
imp 333 7
* 3 330
+ 335 5
= 28 336
imp 337 7
all 338
imp 339 7
imp 340 7
imp 334 341
imp 342 7
imp 343 7
imp 326 344
imp 345 7
imp 346 7
imp 49 347
imp 348 7
imp 349 7
all 350
imp 351 7
imp 352 7
all 353
imp 354 7
imp 256 323
all 356
all 357
= 216 280
imp 359 7
all 360
imp 361 7
+ 285 214
= 28 363
imp 364 7
all 365
imp 366 7
imp 367 7
imp 362 368
imp 369 7
imp 370 7
imp 358 371
imp 372 7
imp 373 7
imp 49 374
imp 375 7
imp 376 7
all 377
imp 378 7
imp 379 7
all 380
imp 381 7
imp 355 382
imp 305 383
all 384
all 385
imp 248 386
all 387
imp 244 388
imp 33 389
imp 26 390
all 391
all 392
all 393"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
+ 51 1
* 51 5
s 247
= 246 248
imp 249 89
all 250
imp 251 89
* 1 248
+ 253 0
= 17 254
imp 255 89
all 256
imp 257 89
imp 258 89
imp 252 259
imp 260 89
= 184 0
imp 262 89
all 263
imp 264 89
* 183 127
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 142 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
v n6
= 59 281
imp 282 89
all 283
imp 284 89
= 59 127
imp 286 89
all 287
imp 288 89
= 1 51
imp 289 290
imp 285 291
all 292
s 6
+ 294 1
s 183
* 296 127
s 297
= 295 298
imp 299 89
all 300
imp 301 89
* 1 298
+ 303 6
= 142 304
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 293 311
imp 293 89
= 7 298
imp 314 89
all 315
imp 316 89
+ 303 5
= 142 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 317 323
imp 324 89
imp 313 325
imp 326 89
imp 312 327
imp 328 89
imp 280 329
imp 265 330
all 331
all 332
imp 261 89
imp 333 334
imp 335 89
imp 336 89
imp 261 337
imp 338 89
imp 339 89
all 340
imp 341 89
imp 342 89
all 343
imp 344 89
all 345
= 246 6
imp 347 89
all 348
imp 349 89
all 350
= 246 17
imp 352 89
all 353
imp 354 89
= 246 5
imp 356 89
all 357
imp 358 89
= 246 69
imp 360 89
all 361
imp 362 89
imp 359 363
imp 355 364
all 365
all 366
* 127 1
= 368 17
imp 369 89
all 370
imp 371 89
= 368 69
imp 373 89
all 374
imp 375 89
imp 372 376
all 377
all 378
all 379
imp 188 123
all 381
all 382
= 25 69
imp 384 89
all 385
imp 386 89
imp 359 387
all 388
all 389
= 8 127
imp 391 89
all 392
imp 393 89
= 59 17
imp 395 89
all 396
imp 397 89
imp 394 398
imp 359 399
all 400
imp 136 89
imp 401 402
imp 403 89
imp 404 89
imp 359 405
imp 406 89
imp 407 89
all 408
imp 409 89
all 410
all 411
s 127
= 7 413
imp 414 89
all 415
imp 416 89
* 413 1
+ 418 5
= 419 17
imp 420 89
all 421
imp 422 89
imp 423 89
imp 417 424
imp 425 89
imp 426 89
all 427
imp 428 89
all 429
all 430
* 267 1
+ 432 5
= 433 142
imp 434 89
all 435
imp 436 89
imp 437 89
imp 271 438
imp 439 89
imp 440 280
all 441
all 442
all 443
all 444
imp 280 89
all 446
imp 447 89
all 448
all 449
all 450
imp 359 212
all 452
* 5 5
* 5 454
s 455
= 58 456
imp 457 89
all 458
imp 459 89
imp 359 460
all 461
* 127 17
* 463 59
* 163 70
= 464 465
all 466
all 467
all 468
all 469
= 246 142
imp 471 89
all 472
imp 473 89
= 8 142
imp 475 89
all 476
imp 477 89
v n5
= 59 479
imp 480 89
all 481
imp 482 89
imp 478 483
imp 359 484
all 485
= 25 127
imp 487 89
all 488
imp 489 89
= 7 17
imp 491 89
all 492
imp 493 89
* 183 479
s 495
* 496 5
* 413 479
s 498
* 499 1
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 505 89
all 506
imp 507 89
imp 494 508
imp 490 509
imp 486 510
imp 474 511
all 512
all 513
all 514
all 515
s 70
* 5 517
+ 518 1
* 17 519
s 520
s 69
* 522 517
= 521 523
all 524
all 525
all 526
imp 219 289
imp 359 528
all 529
= 7 127
imp 531 89
all 532
imp 533 89
* 6 142
s 535
* 536 1
* 413 142
s 538
* 539 17
s 540
= 537 541
imp 542 89
all 543
imp 544 89
imp 534 545
all 546
imp 547 89
all 548
imp 549 89
imp 530 550
imp 355 551
all 552
all 553
s 418
+ 463 5
* 555 556
+ 17 557
* 1 556
+ 559 17
* 560 413
+ 561 5
= 558 562
all 563
all 564
all 565
all 566
= 184 539
imp 568 89
all 569
imp 570 89
* 1 539
+ 572 17
= 479 573
imp 574 89
all 575
imp 576 89
imp 577 89
imp 571 578
imp 579 89
* 539 1
= 581 5
imp 582 89
all 583
imp 584 89
+ 479 5
= 586 573
imp 587 89
all 588
imp 589 89
imp 590 89
imp 571 591
imp 592 89
imp 585 593
imp 580 594
all 595
all 596
all 597
all 598
all 599
= 246 127
imp 601 89
all 602
imp 603 89
= 59 142
imp 605 89
all 606
imp 607 89
imp 394 608
imp 359 609
all 610
= 5 573
imp 612 89
all 613
imp 614 89
imp 615 89
imp 571 616
imp 617 89
= 184 479
imp 619 89
all 620
imp 621 89
* 183 281
s 623
= 7 624
imp 625 89
all 626
imp 627 89
v n7
* 1 624
+ 630 5
= 629 631
imp 632 89
all 633
imp 634 89
imp 635 89
imp 628 636
imp 637 89
= 127 631
imp 639 89
all 640
imp 641 89
imp 642 89
imp 628 643
imp 644 89
imp 638 645
imp 622 646
all 647
all 648
imp 649 89
imp 618 650
imp 651 89
imp 652 89
all 653
imp 654 89
imp 394 655
imp 611 656
imp 604 657
all 658
all 659
all 660
all 661
imp 280 478
all 663
all 664
all 665
all 666
imp 215 494
all 668
all 669
s 142
+ 671 1
s 479
= 672 673
imp 674 89
all 675
imp 676 89
* 671 5
+ 678 127
= 679 479
* 671 1
+ 681 17
= 682 479
imp 683 219
imp 680 684
imp 677 685
all 686
all 687
all 688
all 689
all 690
all 691
= 184 413
imp 693 89
all 694
imp 695 89
+ 418 17
= 697 142
imp 698 89
all 699
imp 700 89
imp 701 89
imp 696 702
imp 703 89
= 419 142
imp 705 89
all 706
imp 707 89
imp 708 89
imp 417 709
imp 710 89
imp 711 119
imp 704 712
all 713
all 714
all 715
all 716
imp 280 440
all 718
all 719
all 720
all 721
= 7 539
imp 723 89
all 724
imp 725 89
+ 572 5
= 479 727
imp 728 89
all 729
imp 730 89
imp 731 89
imp 726 732
imp 733 89
imp 734 119
imp 580 735
all 736
all 737
all 738
all 739
all 740
= 143 5
imp 742 89
all 743
imp 744 89
* 183 142
s 746
= 7 747
imp 748 89
all 749
imp 750 89
* 1 747
+ 752 5
= 127 753
imp 754 89
all 755
imp 756 89
imp 757 89
imp 751 758
imp 759 89
imp 638 760
imp 622 761
all 762
all 763
imp 764 89
all 765
imp 766 89
imp 745 767
imp 401 768
imp 359 769
all 770
all 771
all 772
all 773
+ 413 1
s 678
= 775 776
imp 777 89
all 778
imp 779 89
* 1 776
+ 781 127
= 17 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 780 787
imp 788 89
= 184 281
imp 790 89
all 791
imp 792 89
* 183 629
s 794
= 7 795
imp 796 89
all 797
imp 798 89
v n8
* 1 795
+ 801 5
= 800 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 799 807
imp 808 89
imp 809 280
imp 793 810
all 811
all 812
imp 813 89
imp 789 814
imp 815 89
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
imp 821 89
all 822
all 823
all 824
all 825
* 183 800
s 827
= 7 828
imp 829 89
all 830
imp 831 89
v n9
* 1 828
+ 834 5
= 833 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 832 840
imp 841 89
imp 842 638
imp 622 843
all 844
all 845
= 184 127
imp 847 89
all 848
imp 849 89
= 479 753
imp 851 89
all 852
imp 853 89
imp 854 89
imp 751 855
imp 856 89
imp 857 638
imp 850 858
imp 846 859
all 860
all 861
all 862
all 863
all 864
all 865
all 866
= 59 800
imp 868 89
all 869
imp 870 89
imp 871 291
all 872
imp 873 311
imp 873 89
imp 875 325
imp 876 89
imp 874 877
imp 878 89
imp 280 879
imp 793 880
all 881
all 882
imp 789 89
imp 883 884
imp 885 89
imp 886 89
imp 261 887
imp 888 89
imp 889 89
all 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 608 291
all 896
imp 897 89
s 281
= 184 899
imp 900 89
all 901
imp 902 89
imp 903 880
all 904
all 905
s 671
* 907 5
s 908
= 775 909
imp 910 89
all 911
imp 912 89
* 1 909
+ 914 127
= 17 915
imp 916 89
all 917
imp 918 89
imp 919 89
imp 913 920
imp 921 89
imp 922 89
imp 906 923
imp 924 89
imp 925 89
imp 261 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
imp 898 934
imp 895 935
all 936
all 937
all 938
s 413
+ 940 1
= 941 909
imp 942 89
all 943
imp 944 89
+ 914 413
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 945 951
imp 952 89
imp 953 89
imp 906 954
imp 955 89
imp 956 89
imp 261 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 897 965
imp 895 966
all 967
all 968
all 969
imp 895 89
all 971
imp 972 89
all 973
all 974
= 59 629
imp 976 89
all 977
imp 978 89
imp 979 291
all 980
imp 981 311
imp 981 89
imp 983 325
imp 984 89
imp 982 985
imp 986 89
imp 280 987
imp 265 988
all 989
all 990
= 775 248
imp 992 89
all 993
imp 994 89
+ 253 127
= 17 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 1002 89
imp 1003 89
imp 991 1004
imp 1005 89
imp 1006 89
imp 261 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 206
all 1016
all 1017
= 184 629
imp 1019 89
all 1020
imp 1021 89
= 59 833
imp 1023 89
all 1024
imp 1025 89
imp 1026 291
all 1027
imp 1028 311
imp 1028 89
imp 1030 325
imp 1031 89
imp 1029 1032
imp 1033 89
imp 280 1034
imp 1022 1035
all 1036
all 1037
* 673 5
s 1039
= 775 1040
imp 1041 89
all 1042
imp 1043 89
* 1 1040
+ 1045 127
= 17 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1044 1051
imp 1052 89
imp 1053 89
imp 1038 1054
imp 1055 89
imp 1056 89
imp 261 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 608 290
imp 483 1066
all 1067
imp 1068 209
imp 1068 89
imp 1070 119
imp 1071 89
imp 1069 1072
imp 1073 89
imp 1074 89
imp 1065 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 934 1080
all 1081
all 1082
all 1083
= 672 1040
imp 1085 89
all 1086
imp 1087 89
+ 1045 142
= 17 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 1088 1094
imp 1095 89
imp 1096 89
imp 1038 1097
imp 1098 89
imp 1099 89
imp 261 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1065 119
imp 1108 1109
all 1110
all 1111
all 1112
all 1113
s 629
= 184 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 1035
all 1120
all 1121
s 673
* 1123 5
s 1124
= 775 1125
imp 1126 89
all 1127
imp 1128 89
* 1 1125
+ 1130 127
= 17 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
imp 1129 1136
imp 1137 89
imp 1138 89
imp 1122 1139
imp 1140 89
imp 1141 89
imp 261 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
= 1 6
imp 1068 1151
= 1 5
imp 1070 1153
imp 1154 89
imp 1152 1155
imp 1156 89
imp 1150 1157
imp 1108 1158
all 1159
all 1160
all 1161
all 1162
= 70 5
imp 1164 89
all 1165
imp 1166 89
= 368 5
imp 1168 89
all 1169
imp 1170 89
imp 1167 1171
imp 372 1172
all 1173
all 1174
all 1175
imp 398 290
imp 289 1177
all 1178
imp 608 1177
all 1180
imp 1179 1181
imp 372 1182
all 1183
all 1184
all 1185
imp 398 291
all 1187
imp 1179 1188
all 1189
all 1190
imp 231 89
all 1192
imp 1193 89
imp 1194 206
all 1195
imp 398 398
imp 102 1197
all 1198
imp 1199 89
imp 92 1200
imp 1201 89
imp 1202 89
imp 102 1203
imp 1204 89
all 1205
+ 69 1
= 1207 127
imp 1208 89
imp 534 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 359 1217
all 1218
all 1219
= 17 0
= 1 127
imp 1221 1222
+ 368 5
= 1224 142
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 534 1229
imp 1230 89
imp 604 1231
imp 1232 89
imp 1223 1233
imp 1234 89
imp 1211 1235
all 1236
all 1237
all 1238
all 1239
= 5 0
= 1 17
imp 1241 1242
+ 70 5
= 1244 127
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
imp 494 1249
imp 1250 89
imp 355 1251
imp 1252 89
imp 1243 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
all 1258
all 1259
imp 289 398
imp 608 1261
all 1262
imp 1263 89
imp 398 1264
imp 1265 89
imp 1266 89
imp 289 1267
imp 1268 89
imp 608 398
imp 289 1270
all 1271
imp 1272 89
imp 289 1273
imp 1274 89
imp 1275 89
imp 398 1276
imp 1277 89
imp 1269 1278
all 1279
all 1280
all 1281
= 368 18
imp 1283 89
all 1284
imp 1285 89
imp 1286 1171
imp 372 1287
all 1288
all 1289
all 1290
imp 1286 372
imp 1171 1292
all 1293
all 1294
all 1295
+ 17 163
+ 0 368
= 1297 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 1167
all 1306
all 1307
* 479 5
+ 142 1309
* 479 1
+ 127 1311
= 1310 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
+ 127 1309
+ 17 1311
= 1320 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
= 1310 1321
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1328 1335
imp 1319 1336
all 1337
all 1338
all 1339
all 1340
* 142 5
+ 127 1342
* 142 1
+ 17 1344
= 1343 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
+ 17 1342
+ 127 1344
= 1353 1354
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1352 1361
all 1362
all 1363
all 1364
= 1344 127
imp 1366 89
all 1367
imp 1368 89
imp 1352 1328
imp 1369 1370
all 1371
all 1372
all 1373
all 1374
imp 1167 1305
all 1376
all 1377
imp 483 398
imp 608 1379
all 1380
imp 1381 89
imp 608 1382
imp 1383 89
imp 1384 89
imp 289 1385
imp 1386 89
imp 289 1379
all 1388
imp 1389 89
imp 608 1390
imp 1391 89
imp 1392 89
imp 398 1393
imp 1394 89
imp 1387 1395
imp 1319 1396
all 1397
all 1398
all 1399
all 1400
imp 1221 1241
= 7 142
imp 1403 89
all 1404
imp 1405 89
+ 463 1
= 1407 142
imp 1408 89
imp 1406 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 604 1414
imp 1415 89
imp 1402 1416
imp 1417 89
imp 1211 1418
all 1419
all 1420
all 1421
all 1422
imp 1241 206
imp 355 1214
imp 1425 89
imp 1424 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
all 1431
all 1432
= 775 479
imp 1434 89
all 1435
imp 1436 89
* 142 127
+ 1438 17
= 1439 479
imp 1440 89
imp 1437 1441
imp 1442 89
= 7 479
imp 1444 89
all 1445
imp 1446 89
+ 1342 1
= 1448 479
imp 1449 89
imp 1447 1450
imp 1451 89
= 127 5
= 17 1
imp 1454 89
imp 1453 1455
imp 1456 89
imp 1452 1457
imp 1443 1458
all 1459
all 1460
all 1461
all 1462
all 1463
all 1464
imp 1235 1211
imp 1418 1466
imp 604 1467
all 1468
all 1469
all 1470
all 1471
imp 1235 1208
imp 1418 1473
all 1474
all 1475
all 1476
all 1477
+ 142 368
= 1297 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1255 1486
all 1487
all 1488
all 1489
= 127 0
= 5 17
imp 1491 1492
= 184 142
imp 1494 89
all 1495
imp 1496 89
+ 1344 17
= 1498 127
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
imp 1497 1503
imp 1504 89
imp 474 1505
imp 1506 89
imp 1493 1507
imp 1508 89
imp 483 1270
all 1510
imp 1511 89
imp 289 1512
imp 1513 89
imp 1514 89
imp 608 1515
imp 1516 89
imp 1395 1517
imp 1509 1518
all 1519
all 1520
all 1521
all 1522
imp 1269 89
all 1524
imp 1525 89
imp 490 1526
all 1527
all 1528
all 1529
all 1526
all 1531
* 463 1
= 1533 163
imp 1534 89
all 1535
imp 1536 89
imp 1167 1537
all 1538
all 1539
all 1540
imp 1221 89
imp 1537 1167
imp 1542 1543
all 1544
all 1545
all 1546
= 368 479
imp 1548 89
all 1549
imp 1550 89
= 368 142
imp 1552 89
all 1553
imp 1554 89
imp 483 608
imp 285 1556
all 1557
imp 1558 89
imp 1555 1559
imp 1560 89
imp 1561 89
imp 1551 1562
imp 1563 89
* 17 479
= 59 1565
imp 1566 89
all 1567
imp 1568 89
* 17 142
= 59 1570
imp 1571 89
all 1572
imp 1573 89
* 17 127
= 59 1575
imp 1576 89
all 1577
imp 1578 89
imp 1574 1579
imp 1569 1580
imp 1564 1581
all 1582
all 1583
all 1584
all 1585
all 1586
imp 119 1167
all 1588
all 1589
= 55 17
imp 1591 89
all 1592
imp 1593 89
= 59 51
imp 1595 89
all 1596
imp 1597 89
imp 398 1598
imp 289 1599
all 1600
imp 1601 89
imp 97 1602
imp 1603 89
imp 1604 89
imp 1594 1605
imp 1606 89
imp 1179 1607
all 1608
all 1609
= 59 463
imp 1611 89
all 1612
imp 1613 89
imp 1614 289
imp 289 1614
imp 1616 89
imp 1615 1617
imp 1618 89
imp 1188 1619
all 1620
all 1621
all 1622
imp 398 1066
all 1624
imp 1614 398
imp 398 1614
imp 1627 89
imp 1626 1628
imp 1629 89
imp 1625 1630
all 1631
all 1632
all 1633
= 59 1438
imp 1635 89
all 1636
imp 1637 89
imp 1638 1177
all 1639
imp 1179 89
imp 1181 1641
imp 1642 89
imp 1640 1643
imp 1643 1640
imp 1645 89
imp 1644 1646
imp 1647 89
all 1648
all 1649
all 1650
s 51
+ 1652 1
= 1653 127
imp 1654 89
all 1655
imp 1656 89
imp 290 89
imp 1658 1222
imp 608 1659
all 1660
imp 1661 89
imp 1657 1662
imp 1663 89
imp 372 89
* 833 629
= 184 1666
imp 1667 89
all 1668
imp 1669 89
v n10
* 1671 833
= 59 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 291
all 1677
imp 1678 311
imp 1678 89
imp 1680 325
imp 1681 89
imp 1679 1682
imp 1683 89
imp 280 1684
imp 1670 1685
all 1686
all 1687
* 629 479
s 1689
* 1690 5
s 1691
= 672 1692
imp 1693 89
all 1694
imp 1695 89
* 1 1692
+ 1697 142
= 17 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 1696 1703
imp 1704 89
imp 1705 89
imp 1688 1706
imp 1707 89
imp 1708 89
imp 261 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1670 1035
all 1718
all 1719
+ 142 127
s 1721
+ 1722 1
= 1723 1692
imp 1724 89
all 1725
imp 1726 89
+ 1697 1721
= 17 1728
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 1727 1733
imp 1734 89
imp 1735 89
imp 1720 1736
imp 1737 89
imp 1738 89
imp 261 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1065 1747
imp 1717 1748
all 1749
all 1750
s 1666
= 184 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 1685
all 1757
all 1758
s 1690
* 1760 5
s 1761
= 672 1762
imp 1763 89
all 1764
imp 1765 89
* 1 1762
+ 1767 142
= 17 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1766 1773
imp 1774 89
imp 1775 89
imp 1759 1776
imp 1777 89
imp 1778 89
imp 261 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1756 1035
all 1788
all 1789
= 1723 1762
imp 1791 89
all 1792
imp 1793 89
+ 1767 1721
= 17 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1794 1800
imp 1801 89
imp 1802 89
imp 1790 1803
imp 1804 89
imp 1805 89
imp 261 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1150 1814
imp 1787 1815
all 1816
all 1817
imp 1751 1818
imp 1665 1819
imp 1664 1820
all 1821
all 1822
all 1823
imp 483 291
all 1825
= 184 800
imp 1827 89
all 1828
imp 1829 89
v n11
* 1831 1671
= 59 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 291
all 1837
imp 1838 311
imp 1838 89
imp 1840 325
imp 1841 89
imp 1839 1842
imp 1843 89
imp 280 1844
imp 1830 1845
all 1846
all 1847
* 899 5
s 1849
= 672 1850
imp 1851 89
all 1852
imp 1853 89
* 1 1850
+ 1855 142
= 17 1856
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 1854 1861
imp 1862 89
imp 1863 89
imp 1848 1864
imp 1865 89
imp 1866 89
imp 261 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
= 59 1671
imp 1876 89
all 1877
imp 1878 89
imp 1879 291
all 1880
imp 1881 311
imp 1881 89
imp 1883 325
imp 1884 89
imp 1882 1885
imp 1886 89
imp 280 1887
imp 1022 1888
all 1889
all 1890
imp 1891 1054
imp 1892 89
imp 1893 89
imp 261 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1830 1888
all 1903
all 1904
= 1723 1850
imp 1906 89
all 1907
imp 1908 89
+ 1855 1721
= 17 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1909 1915
imp 1916 89
imp 1917 89
imp 1905 1918
imp 1919 89
imp 1920 89
imp 261 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1902 1929
imp 1875 1930
all 1931
all 1932
s 800
= 184 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 1845
all 1939
all 1940
s 899
* 1942 5
s 1943
= 672 1944
imp 1945 89
all 1946
imp 1947 89
* 1 1944
+ 1949 142
= 17 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1948 1955
imp 1956 89
imp 1957 89
imp 1941 1958
imp 1959 89
imp 1960 89
imp 261 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1938 1888
all 1970
all 1971
= 1723 1944
imp 1973 89
all 1974
imp 1975 89
+ 1949 1721
= 17 1977
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1976 1982
imp 1983 89
imp 1984 89
imp 1972 1985
imp 1986 89
imp 1987 89
imp 261 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1902 1996
imp 1969 1997
all 1998
all 1999
imp 1933 2000
imp 1826 2001
all 2002
all 2003
all 2004
all 2005
imp 207 123
imp 1167 2007
all 2008
all 2009
* 1671 800
+ 2011 1115
= 184 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 1845
all 2017
all 2018
* 800 281
+ 2020 673
s 2021
* 2022 5
s 2023
= 672 2024
imp 2025 89
all 2026
imp 2027 89
* 1 2024
+ 2029 142
= 17 2030
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 2028 2035
imp 2036 89
imp 2037 89
imp 2019 2038
imp 2039 89
imp 2040 89
imp 261 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
= 775 1944
imp 2050 89
all 2051
imp 2052 89
+ 1949 127
= 17 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2053 2059
imp 2060 89
imp 2061 89
imp 1972 2062
imp 2063 89
imp 2064 89
imp 261 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2016 1888
all 2074
all 2075
= 1723 2024
imp 2077 89
all 2078
imp 2079 89
+ 2029 1721
= 17 2081
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 2080 2086
imp 2087 89
imp 2088 89
imp 2076 2089
imp 2090 89
imp 2091 89
imp 261 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2073 2100
imp 2049 2101
all 2102
all 2103
imp 1406 2104
= 295 142
imp 2106 89
all 2107
imp 2108 89
s 1115
+ 2011 2110
= 184 2111
imp 2112 89
all 2113
imp 2114 89
imp 2115 1845
all 2116
all 2117
+ 2020 1123
s 2119
* 2120 5
s 2121
= 672 2122
imp 2123 89
all 2124
imp 2125 89
* 1 2122
+ 2127 142
= 17 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
imp 2126 2133
imp 2134 89
imp 2135 89
imp 2118 2136
imp 2137 89
imp 2138 89
imp 261 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2115 1888
all 2148
all 2149
= 1723 2122
imp 2151 89
all 2152
imp 2153 89
+ 2127 1721
= 17 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2154 2160
imp 2161 89
imp 2162 89
imp 2150 2163
imp 2164 89
imp 2165 89
imp 261 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2073 2174
imp 2147 2175
all 2176
all 2177
imp 2109 2178
imp 2105 2179
all 2180
+ 1666 51
= 184 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 1685
all 2187
all 2188
+ 1689 51
s 2190
* 2191 5
s 2192
= 672 2193
imp 2194 89
all 2195
imp 2196 89
* 1 2193
+ 2198 142
= 17 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2197 2204
imp 2205 89
imp 2206 89
imp 2189 2207
imp 2208 89
imp 2209 89
imp 261 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2186 1035
all 2219
all 2220
= 1723 2193
imp 2222 89
all 2223
imp 2224 89
+ 2198 1721
= 17 2226
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
imp 2225 2231
imp 2232 89
imp 2233 89
imp 2221 2234
imp 2235 89
imp 2236 89
imp 261 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 1150 2245
imp 2218 2246
all 2247
all 2248
imp 604 2249
ind 2105
imp 1022 1845
all 2252
all 2253
imp 2254 1097
imp 2255 89
imp 2256 89
imp 261 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
= 1723 1040
imp 2266 89
all 2267
imp 2268 89
+ 1045 1721
= 17 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2269 2275
imp 2276 89
imp 2277 89
imp 1891 2278
imp 2279 89
imp 2280 89
imp 261 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2073 2289
imp 2265 2290
all 2291
all 2292
+ 70 51
s 163
= 2295 1
* 1 17
+ 51 2297
+ 163 51
= 1 2299
= 2299 1
+ 2297 51
* 5 127
+ 2303 1
+ 1 2303
= 2304 2305
hyp
spec 15 2297 2307
spec 2306 51 2308
+ 1 51
= 2299 2310
* 1 127
= 368 2312
spec 66 17 2307
spec 2313 1 2314
refl 2294
law 2316
subst 2311 70 2297 2315 2317
subst 2301 2302 2298 2309 2318
subst 2300 2294 2298 2319 2317
s 2297
+ 2303 51
= 1 2322
= 2322 1
+ 2297 0
s 2325
+ 2303 0
s 2327
= 2328 208
add0 2297
law 2330
refl 2326
law 2332
subst 2329 2325 2297 2331 2333
addS 2297 0
law 2335
subst 2324 2326 2321 2334 2336
refl 2302
law 2338
subst 2323 2302 2321 2337 2339
= 2295 208
refl 517
law 2342
subst 2341 70 2297 2315 2343
subst 2296 2321 2302 2340 2344
subst 2296 2302 2298 2309 2345
subst 2296 2298 2294 2320 2346
= 1653 142
imp 2348 89
all 2349
imp 2350 89
= 1 142
imp 1658 2352
imp 483 2353
all 2354
imp 2355 89
imp 2351 2356
imp 2357 89
imp 1369 89
* 1671 629
= 184 2360
imp 2361 89
all 2362
imp 2363 89
imp 2364 1845
all 2365
all 2366
* 800 479
s 2368
* 2369 5
s 2370
= 672 2371
imp 2372 89
all 2373
imp 2374 89
* 1 2371
+ 2376 142
= 17 2377
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 2375 2382
imp 2383 89
imp 2384 89
imp 2367 2385
imp 2386 89
imp 2387 89
imp 261 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2364 1888
all 2397
all 2398
= 1723 2371
imp 2400 89
all 2401
imp 2402 89
+ 2376 1721
= 17 2404
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 2403 2409
imp 2410 89
imp 2411 89
imp 2399 2412
imp 2413 89
imp 2414 89
imp 261 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 1902 2423
imp 2396 2424
all 2425
all 2426
s 2360
= 184 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 1845
all 2433
all 2434
s 2369
* 2436 5
s 2437
= 672 2438
imp 2439 89
all 2440
imp 2441 89
* 1 2438
+ 2443 142
= 17 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 2442 2449
imp 2450 89
imp 2451 89
imp 2435 2452
imp 2453 89
imp 2454 89
imp 261 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 1119 1888
all 2464
all 2465
imp 2466 1139
imp 2467 89
imp 2468 89
imp 261 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2432 1888
all 2478
all 2479
= 1723 2438
imp 2481 89
all 2482
imp 2483 89
+ 2443 1721
= 17 2485
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
imp 2484 2490
imp 2491 89
imp 2492 89
imp 2480 2493
imp 2494 89
imp 2495 89
imp 261 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2477 2504
imp 2463 2505
all 2506
all 2507
imp 2427 2508
imp 2359 2509
imp 2358 2510
= 1653 479
imp 2512 89
all 2513
imp 2514 89
= 1 479
imp 1658 2516
imp 285 2517
all 2518
imp 2519 89
imp 2515 2520
imp 2521 89
= 1311 17
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
* 1831 629
= 184 2528
imp 2529 89
all 2530
imp 2531 89
v n12
* 2533 833
= 59 2534
imp 2535 89
all 2536
imp 2537 89
imp 2538 291
all 2539
imp 2540 311
imp 2540 89
imp 2542 325
imp 2543 89
imp 2541 2544
imp 2545 89
imp 280 2546
imp 2532 2547
all 2548
all 2549
* 833 479
s 2551
* 2552 5
s 2553
= 672 2554
imp 2555 89
all 2556
imp 2557 89
* 1 2554
+ 2559 142
= 17 2560
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2558 2565
imp 2566 89
imp 2567 89
imp 2550 2568
imp 2569 89
imp 2570 89
imp 261 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 2532 1035
all 2580
all 2581
= 1723 2554
imp 2583 89
all 2584
imp 2585 89
+ 2559 1721
= 17 2587
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 2586 2592
imp 2593 89
imp 2594 89
imp 2582 2595
imp 2596 89
imp 2597 89
imp 261 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 1065 2606
imp 2579 2607
all 2608
all 2609
s 2528
= 184 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 2547
all 2616
all 2617
s 2552
* 2619 5
s 2620
= 672 2621
imp 2622 89
all 2623
imp 2624 89
* 1 2621
+ 2626 142
= 17 2627
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 2625 2632
imp 2633 89
imp 2634 89
imp 2618 2635
imp 2636 89
imp 2637 89
imp 261 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2615 1035
all 2647
all 2648
= 1723 2621
imp 2650 89
all 2651
imp 2652 89
+ 2626 1721
= 17 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 2653 2659
imp 2660 89
imp 2661 89
imp 2649 2662
imp 2663 89
imp 2664 89
imp 261 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 1150 2673
imp 2646 2674
all 2675
all 2676
imp 2610 2677
imp 2527 2678
imp 2522 2679
all 2680
spec 1823 17 2307
spec 2681 5 2682
spec 2511 1 2683
mp 1664 2684 2307
mp 1665 2685 2307
mp 1751 2686 2307
subst 2293 517 2294 2347 2687
intro 2688
mp 2250 2251 2689
* 2533 1831
= 59 2691
imp 2692 89
all 2693
imp 2694 89
imp 2695 291
all 2696
imp 2697 311
imp 2697 89
imp 2699 325
imp 2700 89
imp 2698 2701
imp 2702 89
imp 280 2703
imp 1022 2704
all 2705
all 2706
imp 2707 1097
imp 2708 89
imp 2709 89
imp 261 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
s 833
= 184 2719
imp 2720 89
all 2721
imp 2722 89
= 59 1831
imp 2724 89
all 2725
imp 2726 89
imp 2727 291
all 2728
imp 2729 311
imp 2729 89
imp 2731 325
imp 2732 89
imp 2730 2733
imp 2734 89
imp 280 2735
imp 2723 2736
all 2737
all 2738
* 2110 5
s 2740
= 775 2741
imp 2742 89
all 2743
imp 2744 89
* 1 2741
+ 2746 127
= 17 2747
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
imp 2745 2752
imp 2753 89
imp 2754 89
imp 2739 2755
imp 2756 89
imp 2757 89
imp 261 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 1022 2736
all 2767
all 2768
imp 2769 2278
imp 2770 89
imp 2771 89
imp 261 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2766 2780
imp 2718 2781
all 2782
all 2783
+ 163 208
s 2785
s 208
+ 163 2787
+ 161 6
s 2789
= 2790 1
+ 51 2305
+ 51 2792
+ 161 294
= 1 2794
= 2794 1
+ 51 246
+ 2303 2797
+ 51 5
+ 51 2799
+ 1570 2800
= 2801 1
+ 2303 246
+ 51 2803
+ 1570 2799
+ 51 2805
= 2806 246
= 2805 1
+ 51 2304
+ 1570 5
+ 51 2810
= 2811 246
+ 1570 1
+ 1 1570
= 2813 2814
spec 15 2303 2307
spec 2815 1 2816
refl 2809
law 2818
subst 2812 2304 2305 2817 2819
+ 1570 246
+ 51 2813
= 2821 2822
* 127 479
+ 2824 8
+ 2824 1
+ 5 2826
= 2825 2827
all 2828
spec 34 2303 2307
spec 2829 51 2830
spec 2823 1 2831
subst 2808 2809 2792 2820 2832
refl 2804
law 2834
subst 2807 2803 2792 2833 2835
spec 2823 246 2831
subst 2802 2804 2793 2836 2837
+ 2303 2787
+ 1570 294
= 2840 2813
= 294 1
+ 246 51
+ 2799 51
= 2844 1
+ 51 2310
+ 5 51
+ 51 2847
= 2848 246
spec 15 1 2307
spec 14 51 2850
refl 2846
law 2852
subst 2849 2310 246 2851 2853
+ 2799 1
+ 51 8
= 2855 2856
all 2857
spec 23 51 2307
spec 2858 1 2859
spec 2857 51 2860
subst 2845 2846 2797 2854 2861
s 246
= 1 2844
+ 246 0
s 2865
+ 2799 0
s 2867
= 2868 208
add0 246
law 2870
refl 2866
law 2872
subst 2869 2865 246 2871 2873
addS 246 0
law 2875
subst 2845 2866 2863 2874 2876
refl 2843
law 2878
subst 2864 2843 2863 2877 2879
= 294 208
= 6 1
= 1 2847
= 2847 1
+ 1 0
s 2885
+ 5 0
s 2887
= 2888 208
add0 1
law 2890
refl 2886
law 2892
subst 2889 2885 1 2891 2893
addS 1 0
law 2895
subst 2884 2886 208 2894 2896
refl 2310
law 2898
subst 2883 2310 208 2897 2899
subst 2882 2310 246 2851 2900
refl 2787
law 2902
subst 2881 208 246 2901 2903
subst 2842 2863 2843 2880 2904
subst 2842 2843 2797 2862 2905
refl 2839
law 2907
subst 2841 2787 2797 2906 2908
+ 1 294
= 2794 2910
* 1 142
= 1344 2912
spec 66 127 2307
spec 2913 5 2914
refl 2788
law 2916
subst 2911 163 2303 2915 2917
subst 2796 2839 2798 2909 2918
subst 2796 2798 2793 2838 2919
subst 2795 2788 2793 2920 2917
+ 2792 51
+ 5 1570
+ 51 2923
+ 2924 51
= 2925 1
+ 2305 51
+ 51 2927
+ 2923 51
+ 51 2929
= 2930 246
= 2929 1
+ 51 2303
+ 1 2933
+ 5 246
= 2935 2856
spec 34 1 2307
spec 33 51 2937
spec 2936 2303 2938
+ 1 2322
+ 1570 51
+ 5 2941
= 2942 8
spec 2815 51 2816
refl 2940
law 2945
subst 2943 2322 2933 2944 2946
+ 2923 1
+ 5 2813
= 2948 2949
spec 23 1 2307
spec 22 2303 2951
spec 2950 51 2952
subst 2932 2940 2934 2947 2953
subst 2932 2934 2792 2939 2954
refl 2928
law 2956
subst 2931 2927 2792 2955 2957
+ 2924 1
+ 51 2948
= 2959 2960
spec 2858 2305 2859
spec 2961 51 2962
subst 2926 2928 2793 2958 2963
s 2792
= 1 2925
+ 2792 0
s 2967
+ 2924 0
s 2969
= 2970 208
add0 2792
law 2972
refl 2968
law 2974
subst 2971 2967 2792 2973 2975
addS 2792 0
law 2977
subst 2926 2968 2965 2976 2978
refl 2922
law 2980
subst 2966 2922 2965 2979 2981
= 2790 208
= 2789 1
+ 2303 208
+ 1570 6
= 2986 2813
refl 2985
law 2988
subst 2987 208 246 2901 2989
+ 1 6
= 2789 2991
refl 2785
law 2993
subst 2992 163 2303 2915 2994
subst 2984 2985 2803 2990 2995
subst 2984 2803 2792 2833 2996
refl 2786
law 2998
subst 2983 2785 2792 2997 2999
subst 2791 2965 2922 2982 3000
subst 2791 2922 2793 2964 3001
subst 2791 2793 2788 2921 3002
* 479 127
+ 3004 183
= 59 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 290
imp 483 3010
all 3011
* 281 142
+ 3013 413
= 59 3014
imp 3015 89
all 3016
imp 3017 89
imp 3018 290
imp 285 3019
all 3020
* 1831 833
+ 3022 1934
= 184 3023
imp 3024 89
all 3025
imp 3026 89
imp 3027 2704
all 3028
all 3029
+ 1666 899
s 3031
* 3032 5
s 3033
= 672 3034
imp 3035 89
all 3036
imp 3037 89
* 1 3034
+ 3039 142
= 17 3040
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
imp 3038 3045
imp 3046 89
imp 3047 89
imp 3030 3048
imp 3049 89
imp 3050 89
imp 261 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 2769 1054
imp 3060 89
imp 3061 89
imp 261 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3027 2736
all 3071
all 3072
= 1723 3034
imp 3074 89
all 3075
imp 3076 89
+ 3039 1721
= 17 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3077 3083
imp 3084 89
imp 3085 89
imp 3073 3086
imp 3087 89
imp 3088 89
imp 261 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3070 3097
imp 3059 3098
all 3099
all 3100
s 3023
= 184 3102
imp 3103 89
all 3104
imp 3105 89
imp 3106 2704
all 3107
all 3108
s 3032
* 3110 5
s 3111
= 672 3112
imp 3113 89
all 3114
imp 3115 89
* 1 3112
+ 3117 142
= 17 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3116 3123
imp 3124 89
imp 3125 89
imp 3109 3126
imp 3127 89
imp 3128 89
imp 261 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3106 2736
all 3138
all 3139
= 1723 3112
imp 3141 89
all 3142
imp 3143 89
+ 3117 1721
= 17 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 3144 3150
imp 3151 89
imp 3152 89
imp 3140 3153
imp 3154 89
imp 3155 89
imp 261 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3070 3164
imp 3137 3165
all 3166
all 3167
imp 3101 3168
imp 3021 3169
v n13
* 3171 2533
= 59 3172
imp 3173 89
all 3174
imp 3175 89
imp 3176 291
all 3177
imp 3178 311
imp 3178 89
imp 3180 325
imp 3181 89
imp 3179 3182
imp 3183 89
imp 280 3184
imp 1830 3185
all 3186
all 3187
imp 3188 1864
imp 3189 89
imp 3190 89
imp 261 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
= 59 2533
imp 3200 89
all 3201
imp 3202 89
imp 3203 291
all 3204
imp 3205 311
imp 3205 89
imp 3207 325
imp 3208 89
imp 3206 3209
imp 3210 89
imp 280 3211
imp 1022 3212
all 3213
all 3214
imp 3215 1054
imp 3216 89
imp 3217 89
imp 261 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 1830 3212
all 3227
all 3228
imp 3229 1918
imp 3230 89
imp 3231 89
imp 261 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3226 3240
imp 3199 3241
all 3242
all 3243
imp 1938 3185
all 3245
all 3246
imp 3247 1958
imp 3248 89
imp 3249 89
imp 261 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 1938 3212
all 3259
all 3260
imp 3261 1985
imp 3262 89
imp 3263 89
imp 261 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3226 3272
imp 3258 3273
all 3274
all 3275
imp 3244 3276
imp 981 3277
all 3278
v n14
* 3280 1671
= 59 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 291
all 3286
imp 3287 311
imp 3287 89
imp 3289 325
imp 3290 89
imp 3288 3291
imp 3292 89
imp 280 3293
imp 1830 3294
all 3295
all 3296
imp 3297 1864
imp 3298 89
imp 3299 89
imp 261 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 1930
all 3309
all 3310
imp 1938 3294
all 3312
all 3313
imp 3314 1958
imp 3315 89
imp 3316 89
imp 261 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 1997
all 3326
all 3327
imp 3311 3328
imp 873 3329
all 3330
all 3331
spec 2005 127 2307
spec 3332 17 3333
spec 3279 2785 3334
spec 3170 6 3335
= 1311 3005
imp 3337 89
all 3338
imp 3339 89
+ 296 1
= 3341 183
imp 3342 89
all 3343
imp 3344 89
spec 196 6 2307
+ 479 1
= 3347 183
imp 3348 89
all 3349
imp 3350 89
= 3341 479
imp 3352 89
all 3353
imp 3354 89
= 941 281
imp 3356 89
all 3357
imp 3358 89
+ 281 1
= 3360 5
imp 3361 89
all 3362
imp 3363 89
= 941 5
imp 3365 89
all 3366
imp 3367 89
imp 3364 3368
imp 3359 3369
+ 907 1
= 3371 17
imp 3372 89
all 3373
imp 3374 89
= 3371 5
imp 3376 89
all 3377
imp 3378 89
imp 123 3379
imp 3375 3380
all 3381
spec 140 294 2307
spec 3382 142 3383
spec 3370 6 3384
mp 3355 3385 2307
= 6 0
imp 3387 89
= 1311 183
imp 3389 89
all 3390
imp 3391 89
* 281 1
= 3393 5
imp 3394 89
all 3395
imp 3396 89
imp 207 3364
imp 3397 3398
spec 2009 142 2307
spec 3399 6 3400
= 1311 3004
imp 3402 89
all 3403
imp 3404 89
= 3393 3013
imp 3406 89
all 3407
imp 3408 89
+ 3013 5
= 3393 3410
imp 3411 89
all 3412
imp 3413 89
imp 3414 3397
imp 3409 3415
* 629 1
= 3417 17
imp 3418 89
all 3419
imp 3420 89
= 3417 18
imp 3422 89
all 3423
imp 3424 89
= 3417 5
imp 3426 89
all 3427
imp 3428 89
imp 3425 3429
imp 3421 3430
all 3431
spec 1290 142 2307
spec 3432 161 3433
spec 3416 6 3434
= 161 161
spec 3403 17 2307
refl 161
law 3438
mp 3436 3437 3439
intro 3440
mp 3405 3435 3441
mp 3340 3442 2307
mp 3392 3401 3443
nz 5
law 3445
mp 3388 3444 3446
mp 3351 3386 3447
mp 3345 3346 3448
intro 3449
mp 2519 2307 2307
intro 3451
intro 3452
mp 2521 2307 3453
intro 3454
dne 3455
spec 2518 1 3456
mp 483 3457 2307
mp 1658 3458 2307
subst 3018 1 142 3459 2307
mp 3340 3450 3460
intro 3461
dne 3462
intro 3463
intro 3464
gen 3465
mp 3012 3336 3466
= 7 294
imp 3468 89
all 3469
imp 3470 89
= 184 296
imp 3472 89
all 3473
imp 3474 89
= 3341 5
imp 3476 89
all 3477
imp 3478 89
imp 3479 201
imp 3475 3480
= 775 17
imp 3482 89
all 3483
imp 3484 89
= 775 5
imp 3486 89
all 3487
imp 3488 89
imp 123 3489
imp 3485 3490
all 3491
spec 140 208 2307
spec 3492 2787 3493
spec 3481 127 3494
spec 190 1 2307
spec 189 208 3496
spec 117 1 2307
mp 117 3497 3498
mp 3471 3495 3499
mp 2109 3500 2307
mp 1406 2307 3501
mp 2104 3467 3502
subst 2784 2786 2788 3003 3503
intro 3504
intro 3505
gen 3506
mp 2181 2690 3507
intro 3508
intro 3509
intro 3510
gen 3511
gen 3512
gen 3513
intro 3514
+ 163 1
= 3516 17
imp 3517 89
all 3518
imp 3519 89
= 128 163
imp 3521 89
all 3522
imp 3523 89
= 143 161
imp 3525 89
all 3526
imp 3527 89
= 162 5
imp 3529 89
all 3530
imp 3531 89
imp 3532 745
imp 3528 3533
= 3347 17
imp 3535 89
all 3536
imp 3537 89
= 3347 5
imp 3539 89
all 3540
imp 3541 89
imp 123 3542
imp 3538 3543
all 3544
spec 140 17 2307
spec 3545 70 3546
spec 3534 5 3547
= 143 1342
imp 3549 89
all 3550
imp 3551 89
imp 359 3552
spec 389 17 2307
spec 3553 1 3554
= 0 1
imp 3556 89
imp 3557 359
imp 112 3558
spec 225 0 2307
spec 3559 1 3560
spec 112 1 2307
mp 112 3561 3562
refl 0
law 3564
subst 206 0 1 2307 3565
mp 206 2307 3566
intro 3567
mp 3557 3563 3568
mp 359 3555 3569
mp 3524 3548 3570
= 163 1
imp 3572 3532
spec 125 70 2307
spec 3573 5 3574
mp 1164 3575 2307
mp 3520 3571 3576
intro 3577
* 17 0
mul0 17
law 3580
= 163 368
refl 70
law 3583
subst 3582 1 0 2307 3584
subst 3572 3579 0 3581 3585
= 1 163
subst 3587 70 5 2307 3584
subst 1454 70 0 3586 3588
mp 1241 2307 3589
intro 3590
mp 207 3578 3591
mp 132 2307 3592
intro 3593
gen 3594
mp 1166 2307 3595
intro 3596
dne 3597
intro 3598
intro 3599
gen 3600
gen 3601
mp 2010 3515 3602
intro 3603
= 184 833
imp 3605 89
all 3606
imp 3607 89
imp 3608 2704
all 3609
all 3610
* 1115 5
s 3612
= 775 3613
imp 3614 89
all 3615
imp 3616 89
* 1 3613
+ 3618 127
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
imp 261 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 793 3185
all 3641
all 3642
imp 3643 884
imp 3644 89
imp 3645 89
imp 261 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
* 479 142
spec 974 3658 2307
spec 3657 127 3659
+ 479 142
s 3661
+ 3662 1
= 3663 2741
imp 3664 89
all 3665
imp 3666 89
+ 2746 3661
= 17 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 3667 3673
imp 3674 89
imp 3675 89
imp 2739 3676
imp 3677 89
imp 3678 89
imp 261 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3608 2736
all 3688
all 3689
+ 127 142
s 3691
+ 3692 1
= 3693 3613
imp 3694 89
all 3695
imp 3696 89
+ 3618 3691
= 17 3698
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
imp 3697 3703
imp 3704 89
imp 3705 89
imp 3690 3706
imp 3707 89
imp 3708 89
imp 261 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 285 290
imp 979 3718
all 3719
imp 3720 89
s 1671
= 184 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 3212
all 3727
all 3728
s 1934
* 3730 5
s 3731
= 775 3732
imp 3733 89
all 3734
imp 3735 89
* 1 3732
+ 3737 127
= 17 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 3736 3743
imp 3744 89
imp 3745 89
imp 3729 3746
imp 3747 89
imp 3748 89
imp 261 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
+ 5 17
= 3758 42
* 800 629
= 59 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 3718
all 3765
imp 3766 89
= 17 208
imp 3766 3768
imp 3767 1454
imp 3770 89
imp 3769 3771
imp 2723 2704
all 3773
all 3774
+ 673 1
= 3776 2741
imp 3777 89
all 3778
imp 3779 89
+ 2746 479
= 17 3781
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
imp 3780 3786
imp 3787 89
imp 3788 89
imp 3775 3789
imp 3790 89
imp 3791 89
imp 261 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
= 184 1671
imp 3801 89
all 3802
imp 3803 89
imp 3804 3185
all 3805
all 3806
* 1934 5
s 3808
= 672 3809
imp 3810 89
all 3811
imp 3812 89
* 1 3809
+ 3814 142
= 17 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3813 3820
imp 3821 89
imp 3822 89
imp 3807 3823
imp 3824 89
imp 3825 89
imp 261 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3726 3185
all 3835
all 3836
imp 3837 3746
imp 3838 89
imp 3839 89
imp 261 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
* 833 800
= 59 3849
imp 3850 89
all 3851
imp 3852 89
imp 979 290
imp 3853 3854
all 3855
imp 3856 1151
imp 3856 89
imp 3858 1153
imp 3859 89
imp 3857 3860
imp 3861 89
imp 3848 3862
imp 3834 3863
= 184 1831
imp 3865 89
all 3866
imp 3867 89
* 3280 3171
= 59 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 291
all 3874
imp 3875 311
imp 3875 89
imp 3877 325
imp 3878 89
imp 3876 3879
imp 3880 89
imp 280 3881
imp 3868 3882
all 3883
all 3884
* 2719 5
s 3886
= 672 3887
imp 3888 89
all 3889
imp 3890 89
* 1 3887
+ 3892 142
= 17 3893
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
imp 3891 3898
imp 3899 89
imp 3900 89
imp 3885 3901
imp 3902 89
imp 3903 89
imp 261 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
s 1831
= 184 3913
imp 3914 89
all 3915
imp 3916 89
imp 3917 3882
all 3918
all 3919
s 2719
* 3921 5
s 3922
= 775 3923
imp 3924 89
all 3925
imp 3926 89
* 1 3923
+ 3928 127
= 17 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 3927 3934
imp 3935 89
imp 3936 89
imp 3920 3937
imp 3938 89
imp 3939 89
imp 261 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 871 290
imp 1676 3949
all 3950
imp 3951 1151
imp 3951 89
imp 3953 1153
imp 3954 89
imp 3952 3955
imp 3956 89
imp 3948 3957
imp 3912 3958
all 3959
v n15
* 3961 3280
= 59 3962
imp 3963 89
all 3964
imp 3965 89
imp 3966 291
all 3967
imp 3968 311
imp 3968 89
imp 3970 325
imp 3971 89
imp 3969 3972
imp 3973 89
imp 280 3974
imp 1022 3975
all 3976
all 3977
imp 3978 1097
imp 3979 89
imp 3980 89
imp 261 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 1119 3975
all 3990
all 3991
imp 3992 1139
imp 3993 89
imp 3994 89
imp 261 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 1836 1066
all 4004
imp 4005 1151
imp 4005 89
imp 4007 1153
imp 4008 89
imp 4006 4009
imp 4010 89
imp 4003 4011
imp 3989 4012
all 4013
all 4014
* 281 479
spec 1162 4016 2307
spec 4015 142 4017
spec 3960 1 4018
spec 3864 17 4019
mp 3638 4020 2307
mp 3800 4021 2307
mp 3770 2307 2307
intro 4023
intro 4024
mp 3772 4022 4025
intro 4026
dne 4027
* 629 281
= 3393 4029
imp 4030 89
all 4031
imp 4032 89
= 3417 3760
imp 4034 89
all 4035
imp 4036 89
imp 3853 1177
all 4038
imp 871 1177
all 4040
imp 4039 4041
imp 4037 4042
* 800 1
= 4044 17
imp 4045 89
all 4046
imp 4047 89
imp 1026 1177
all 4049
imp 1179 4050
imp 4048 4051
all 4052
spec 1185 479 2307
spec 4053 4016 4054
spec 4043 142 4055
* 479 281
= 4057 4016
spec 4031 281 2307
= 1 4029
* 1 629
= 3417 4061
spec 66 281 2307
spec 4062 479 4063
refl 4016
law 4065
subst 4060 4016 4057 4064 4066
mp 4058 4059 4067
intro 4068
mp 4033 4056 4069
mp 3766 4070 2307
mp 3720 2307 4071
intro 4072
mp 3767 4028 4073
refl 17
law 4075
subst 1222 17 1 4074 4076
refl 13
law 4078
subst 3759 1 17 4077 4079
imp 3804 3212
all 4081
all 4082
= 775 3809
imp 4084 89
all 4085
imp 4086 89
+ 3814 127
= 17 4088
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
imp 4087 4093
imp 4094 89
imp 4095 89
imp 4083 4096
imp 4097 89
imp 4098 89
imp 261 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 871 3854
all 4108
imp 4109 89
imp 4110 3757
imp 4107 4111
= 59 3171
imp 4113 89
all 4114
imp 4115 89
imp 4116 291
all 4117
imp 4118 311
imp 4118 89
imp 4120 325
imp 4121 89
imp 4119 4122
imp 4123 89
imp 280 4124
imp 793 4125
all 4126
all 4127
imp 4128 884
imp 4129 89
imp 4130 89
imp 261 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 903 4125
all 4140
all 4141
imp 4142 923
imp 4143 89
imp 4144 89
imp 261 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 1030 4153
imp 4139 4154
all 4155
spec 938 479 2307
spec 4156 142 4157
spec 4112 13 4158
mp 3717 4159 2307
mp 3721 4160 2307
subst 3757 13 18 4080 4161
mp 3687 2307 4162
intro 4163
s 13
s 3758
= 4166 42
mp 3769 2307 2307
intro 4168
intro 4169
mp 3772 4022 4170
intro 4171
dne 4172
imp 871 3718
all 4174
imp 4175 3721
imp 4176 89
imp 3766 4177
imp 4177 3766
imp 4179 89
imp 4178 4180
imp 4041 89
imp 4050 4182
imp 4183 89
imp 4039 4184
imp 4184 4039
imp 4186 89
imp 4185 4187
imp 4188 89
* 1671 127
= 59 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 1177
all 4195
imp 1879 1177
all 4197
imp 4198 1641
imp 4199 89
imp 4196 4200
imp 4200 4196
imp 4202 89
imp 4201 4203
imp 4204 89
all 4205
spec 1650 281 2307
spec 4206 479 4207
spec 4189 142 4208
mp 4179 2307 2307
intro 4210
intro 4211
mp 4181 4209 4212
intro 4213
dne 4214
mp 4175 2307 2307
mp 3720 4216 2307
intro 4217
mp 4177 4215 4218
mp 3766 4173 4219
subst 1222 17 208 4220 4076
= 4166 1
+ 51 13
+ 208 5
+ 6 17
= 1 4225
= 4225 1
+ 246 5
spec 2857 5 2860
= 4225 42
refl 4224
law 4231
subst 4230 208 246 2901 4232
subst 4227 4228 4223 4229 4233
subst 4226 4224 4223 4234 4232
+ 13 51
+ 3758 51
= 4237 1
+ 1 2799
spec 2936 5 2938
+ 1 2847
+ 17 51
+ 5 4242
= 4243 8
= 25 42
spec 15 5 2307
spec 4245 51 4246
refl 4241
law 4248
subst 4244 2847 2799 4247 4249
+ 3758 1
= 4251 31
spec 22 5 2951
spec 4252 51 4253
subst 4238 4241 4239 4250 4254
subst 4238 4239 4223 4240 4255
= 1 4237
+ 13 0
s 4258
+ 3758 0
s 4260
= 4261 208
add0 13
law 4263
refl 4259
law 4265
subst 4262 4258 13 4264 4266
addS 13 0
law 4268
subst 4238 4259 4165 4267 4269
refl 4236
law 4271
subst 4257 4236 4165 4270 4272
subst 4222 4236 4223 4256 4273
subst 4222 4223 4224 4235 4274
subst 4167 208 17 4221 4275
= 941 3732
imp 4277 89
all 4278
imp 4279 89
+ 3737 413
= 17 4281
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
imp 4280 4286
imp 4287 89
imp 4288 89
imp 3729 4289
imp 4290 89
imp 4291 89
imp 261 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4109 4300
imp 4107 4301
imp 4142 954
imp 4303 89
imp 4304 89
imp 261 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 1028 4313
imp 4139 4314
all 4315
spec 969 479 2307
spec 4316 142 4317
spec 4302 13 4318
mp 3717 4319 2307
mp 3720 4320 2307
subst 3757 4165 18 4276 4321
mp 3687 2307 4322
intro 4323
mp 3721 4164 4324
intro 4325
dne 4326
intro 4327
imp 1830 2736
all 4329
all 4330
imp 4331 1864
imp 4332 89
imp 4333 89
imp 261 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 3608 3212
all 4343
all 4344
imp 4345 3627
imp 4346 89
imp 4347 89
imp 261 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
= 1723 3809
imp 4357 89
all 4358
imp 4359 89
+ 3814 1721
= 17 4361
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
imp 4360 4366
imp 4367 89
imp 4368 89
imp 4083 4369
imp 4370 89
imp 4371 89
imp 261 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4356 4380
imp 3834 4381
imp 3804 4125
all 4383
all 4384
imp 4385 4096
imp 4386 89
imp 4387 89
imp 261 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 3868 4125
all 4397
all 4398
= 1723 3887
imp 4400 89
all 4401
imp 4402 89
+ 3892 1721
= 17 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 4403 4409
imp 4410 89
imp 4411 89
imp 4399 4412
imp 4413 89
imp 4414 89
imp 261 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4396 4423
imp 3912 4424
all 4425
spec 4426 1 2307
spec 4382 5 4427
mp 3638 4428 2307
mp 4342 4429 2307
mp 3717 4328 4430
mp 3687 2307 4431
intro 4432
gen 4433
mp 3640 3660 4434
intro 4435
dne 4436
intro 4437
intro 4438
gen 4439
gen 4440
intro 4441
intro 4442
gen 4443
gen 4444
gen 4445
gen 4446
mp 2006 3604 4447
intro 4448
= 184 2011
imp 4450 89
all 4451
imp 4452 89
imp 4453 1845
all 4454
all 4455
s 2020
* 4457 5
s 4458
= 775 4459
imp 4460 89
all 4461
imp 4462 89
* 1 4459
+ 4464 127
= 17 4465
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 4463 4470
imp 4471 89
imp 4472 89
imp 4456 4473
imp 4474 89
imp 4475 89
imp 261 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
all 4485
imp 793 2704
all 4487
all 4488
imp 4489 884
imp 4490 89
imp 4491 89
imp 261 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
spec 974 1438 2307
spec 4503 161 4504
s 2011
= 184 4506
imp 4507 89
all 4508
imp 4509 89
imp 4510 1888
all 4511
all 4512
s 4457
* 4514 5
s 4515
= 3663 4516
imp 4517 89
all 4518
imp 4519 89
* 1 4516
+ 4521 3661
= 17 4522
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
imp 4520 4527
imp 4528 89
imp 4529 89
imp 4513 4530
imp 4531 89
imp 4532 89
imp 261 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 3690 3627
imp 4542 89
imp 4543 89
imp 261 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
all 4553
imp 793 3212
all 4555
all 4556
imp 4557 884
imp 4558 89
imp 4559 89
imp 261 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
spec 974 142 2307
spec 4571 127 4572
s 3022
= 184 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 2736
all 4579
all 4580
+ 281 479
s 4582
+ 4583 1
s 1752
* 4585 5
s 4586
= 4584 4587
imp 4588 89
all 4589
imp 4590 89
* 1 4587
+ 4592 4582
= 17 4593
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
imp 4591 4598
imp 4599 89
imp 4600 89
imp 4581 4601
imp 4602 89
imp 4603 89
imp 261 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
= 184 3022
imp 4613 89
all 4614
imp 4615 89
imp 4616 2736
all 4617
all 4618
* 1752 5
s 4620
= 1723 4621
imp 4622 89
all 4623
imp 4624 89
* 1 4621
+ 4626 1721
= 17 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 4625 4632
imp 4633 89
imp 4634 89
imp 4619 4635
imp 4636 89
imp 4637 89
imp 261 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
* 2533 1671
s 4647
= 184 4648
imp 4649 89
all 4650
imp 4651 89
imp 4652 3212
all 4653
all 4654
s 4506
* 4656 5
s 4657
= 775 4658
imp 4659 89
all 4660
imp 4661 89
* 1 4658
+ 4663 127
= 17 4664
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 4662 4669
imp 4670 89
imp 4671 89
imp 4655 4672
imp 4673 89
imp 4674 89
imp 261 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
+ 127 17
+ 1 127
= 18 4685
= 59 2020
imp 4687 89
all 4688
imp 4689 89
imp 4690 290
imp 3764 4691
all 4692
imp 4693 89
= 127 6
imp 4693 4695
imp 4694 1453
imp 4697 89
imp 4696 4698
imp 4578 2704
all 4700
all 4701
+ 899 1
= 4703 4587
imp 4704 89
all 4705
imp 4706 89
+ 4592 281
= 17 4708
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
imp 4707 4713
imp 4714 89
imp 4715 89
imp 4702 4716
imp 4717 89
imp 4718 89
imp 261 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4616 2704
all 4728
all 4729
= 672 4621
imp 4731 89
all 4732
imp 4733 89
+ 4626 142
= 17 4735
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
imp 4734 4740
imp 4741 89
imp 4742 89
imp 4730 4743
imp 4744 89
imp 4745 89
imp 261 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
= 184 4647
imp 4755 89
all 4756
imp 4757 89
imp 4758 3185
all 4759
all 4760
* 4506 5
s 4762
= 3776 4763
imp 4764 89
all 4765
imp 4766 89
* 1 4763
+ 4768 479
= 17 4769
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
imp 4767 4774
imp 4775 89
imp 4776 89
imp 4761 4777
imp 4778 89
imp 4779 89
imp 261 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4652 3185
all 4789
all 4790
imp 4791 4672
imp 4792 89
imp 4793 89
imp 261 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
= 59 1666
imp 4803 89
all 4804
imp 4805 89
imp 4806 290
imp 3853 4807
all 4808
= 1 183
imp 4809 4810
imp 4809 89
imp 4812 1242
imp 4813 89
imp 4811 4814
imp 4815 89
imp 4802 4816
imp 4788 4817
* 3171 1831
= 184 4819
imp 4820 89
all 4821
imp 4822 89
imp 4823 3882
all 4824
all 4825
* 4574 5
s 4827
= 672 4828
imp 4829 89
all 4830
imp 4831 89
* 1 4828
+ 4833 142
= 17 4834
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 4832 4839
imp 4840 89
imp 4841 89
imp 4826 4842
imp 4843 89
imp 4844 89
imp 261 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
s 4819
= 184 4854
imp 4855 89
all 4856
imp 4857 89
imp 4858 3882
all 4859
all 4860
s 4574
* 4862 5
s 4863
= 775 4864
imp 4865 89
all 4866
imp 4867 89
* 1 4864
+ 4869 127
= 17 4870
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
imp 4868 4875
imp 4876 89
imp 4877 89
imp 4861 4878
imp 4879 89
imp 4880 89
imp 261 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
= 59 2011
imp 4890 89
all 4891
imp 4892 89
imp 4893 290
imp 1676 4894
all 4895
imp 4896 1151
imp 4896 89
imp 4898 1153
imp 4899 89
imp 4897 4900
imp 4901 89
imp 4889 4902
imp 4853 4903
all 4904
spec 4015 3013 4017
spec 4905 5 4906
spec 4818 127 4907
mp 4754 4908 2307
mp 4727 4909 2307
mp 4697 2307 2307
intro 4911
intro 4912
mp 4699 4910 4913
intro 4914
dne 4915
= 3417 1689
imp 4917 89
all 4918
imp 4919 89
= 281 51
= 51 281
= 1653 629
imp 4923 89
all 4924
imp 4925 89
= 1653 5
imp 4927 89
all 4928
imp 4929 89
= 51 1
imp 4931 89
imp 4930 4932
spec 204 51 2307
spec 4933 281 4934
= 1 629
imp 1658 4936
imp 871 4937
all 4938
imp 4939 89
imp 4926 4940
mp 4926 2307 2307
intro 4942
intro 4943
mp 4941 2307 4944
intro 4945
dne 4946
mp 4926 4935 4947
refl 281
law 4949
subst 4936 281 51 2307 4950
mp 4922 4948 4951
intro 4952
= 3417 629
imp 4954 89
all 4955
imp 4956 89
imp 871 4691
= 3417 4029
imp 4959 89
all 4960
imp 4961 89
= 4044 3760
imp 4963 89
all 4964
imp 4965 89
imp 4039 4050
imp 4966 4967
* 833 1
= 4969 17
imp 4970 89
all 4971
imp 4972 89
imp 1179 4198
imp 4973 4974
all 4975
spec 1185 281 2307
spec 4976 4016 4977
spec 4968 3013 4978
= 4016 4016
spec 4960 479 2307
mp 4980 4981 4066
intro 4982
mp 4962 4979 4983
mp 4693 4984 2307
spec 4958 281 4985
spec 92 281 2307
mp 4957 4986 4987
mp 4920 4988 2307
mp 4921 4953 4989
intro 4990
= 3013 3013
spec 4918 142 2307
refl 3013
law 4994
mp 4992 4993 4995
intro 4996
mp 4920 4991 4997
intro 4998
mp 4694 4916 4999
refl 127
law 5001
subst 2352 127 5 5000 5002
= 18 25
imp 3720 3768
imp 3721 1454
imp 5006 89
imp 5005 5007
imp 2739 3789
imp 5009 89
imp 5010 89
imp 261 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 4083 3823
imp 5020 89
imp 5021 89
imp 261 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 4109 1151
imp 4110 1153
imp 5032 89
imp 5031 5033
imp 5034 89
imp 3757 5035
imp 5030 5036
imp 4399 3901
imp 5038 89
imp 5039 89
imp 261 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 3917 4125
all 5049
all 5050
imp 5051 3937
imp 5052 89
imp 5053 89
imp 261 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 1026 3949
all 5063
imp 5064 1151
imp 5064 89
imp 5066 1153
imp 5067 89
imp 5065 5068
imp 5069 89
imp 5062 5070
imp 5048 5071
all 5072
= 59 3280
imp 5074 89
all 5075
imp 5076 89
imp 5077 291
all 5078
imp 5079 311
imp 5079 89
imp 5081 325
imp 5082 89
imp 5080 5083
imp 5084 89
imp 280 5085
imp 1022 5086
all 5087
all 5088
imp 5089 1097
imp 5090 89
imp 5091 89
imp 261 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 1119 5086
all 5101
all 5102
imp 5103 1139
imp 5104 89
imp 5105 89
imp 261 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 1879 1066
all 5115
imp 5116 1151
imp 5116 89
imp 5118 1153
imp 5119 89
imp 5117 5120
imp 5121 89
imp 5114 5122
imp 5100 5123
all 5124
all 5125
spec 1162 479 2307
spec 5126 142 5127
spec 5073 1 5128
spec 5037 17 5129
mp 4552 5130 2307
mp 5019 5131 2307
mp 5006 2307 2307
intro 5133
intro 5134
mp 5008 5132 5135
intro 5136
dne 5137
mp 3721 5138 2307
subst 1222 17 1 5139 4076
refl 8
law 5141
subst 5004 1 17 5140 5142
subst 4686 5 127 5003 5143
imp 979 4691
all 5145
imp 5146 89
imp 4758 3212
all 5148
all 5149
= 775 4763
imp 5151 89
all 5152
imp 5153 89
+ 4768 127
= 17 5155
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 5154 5160
imp 5161 89
imp 5162 89
imp 5150 5163
imp 5164 89
imp 5165 89
imp 261 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 871 4807
all 5175
imp 5176 89
imp 5177 4683
imp 5174 5178
spec 4156 3013 4157
spec 5179 8 5180
mp 4646 5181 2307
imp 285 3854
all 5183
imp 979 1177
all 5185
imp 398 3854
all 5187
imp 5186 5188
spec 1190 142 2307
spec 5189 479 5190
imp 4690 3854
all 5192
= 1311 1689
imp 5194 89
all 5195
imp 5196 89
= 3393 2020
imp 5198 89
all 5199
imp 5200 89
imp 4806 1177
all 5202
imp 5203 5186
imp 5201 5204
imp 1179 4041
imp 3421 5206
all 5207
spec 1185 142 2307
spec 5208 3013 5209
spec 5205 479 5210
* 142 281
= 5212 3013
spec 5195 281 2307
= 1 1689
spec 4062 142 4063
subst 5215 3013 5212 5216 4995
mp 5213 5214 5217
intro 5218
mp 5197 5211 5219
imp 398 3949
all 5221
imp 4041 5222
spec 1190 479 2307
spec 5223 3013 5224
mp 5146 5225 2307
mp 5193 5220 5226
mp 5184 5191 5227
mp 3720 2307 5228
intro 5229
mp 5147 5182 5230
subst 4683 8 4684 5144 5231
mp 4612 2307 5232
intro 5233
s 18
= 5235 4685
= 5235 25
mp 5005 2307 2307
intro 5238
intro 5239
mp 5008 5132 5240
intro 5241
dne 5242
mp 3720 5243 2307
subst 1222 17 208 5244 4076
= 5235 1
+ 5 208
+ 17 6
= 1 5248
= 5248 1
+ 17 2799
= 5251 1
+ 51 18
= 5253 246
spec 4245 1 4246
refl 2856
law 5256
subst 5254 8 13 5255 5257
+ 17 246
+ 51 25
= 5259 5260
+ 127 8
+ 5 128
= 5262 5263
all 5264
spec 34 5 2307
spec 5265 51 5266
spec 5261 1 5267
subst 5252 2856 4223 5258 5268
= 5248 25
refl 5247
law 5271
subst 5270 208 246 2901 5272
subst 5250 2935 4223 5269 5273
subst 5249 5247 4223 5274 5272
= 5235 208
refl 9
law 5277
subst 5276 8 13 5255 5278
subst 5246 4165 4236 4273 5279
subst 5246 4236 4223 4256 5280
subst 5246 4223 5247 5275 5281
subst 5237 208 17 5245 5282
subst 5236 5 127 5003 5283
= 941 4658
imp 5285 89
all 5286
imp 5287 89
+ 4663 413
= 17 5289
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
imp 5288 5294
imp 5295 89
imp 5296 89
imp 4655 5297
imp 5298 89
imp 5299 89
imp 261 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5176 5308
imp 5174 5309
spec 4316 3013 4317
spec 5310 8 5311
mp 4646 5312 2307
imp 398 4807
all 5314
imp 5203 5315
spec 1190 3013 2307
spec 5316 479 5317
imp 5184 89
imp 4109 5319
imp 5320 89
imp 5193 5321
imp 5321 5193
imp 5323 89
imp 5322 5324
imp 5186 89
imp 4050 5326
imp 5327 89
imp 5203 5328
imp 5328 5203
imp 5330 89
imp 5329 5331
imp 5332 89
spec 4206 142 4207
spec 5333 479 5334
mp 5323 2307 2307
intro 5336
intro 5337
mp 5325 5335 5338
intro 5339
dne 5340
= 4044 629
imp 5342 89
all 5343
imp 5344 89
= 1 800
imp 1658 5346
imp 1026 5347
= 1653 800
imp 5349 89
all 5350
imp 5351 89
all 5348
imp 5353 89
imp 5352 5354
mp 5353 2307 2307
intro 5356
intro 5357
mp 5355 2307 5358
intro 5359
dne 5360
spec 5348 1 5361
mp 871 5362 2307
mp 1658 5363 2307
subst 871 1 629 5364 2307
mp 5345 2307 5365
intro 5366
dne 5367
intro 5368
intro 5369
gen 5370
mp 4109 2307 5371
spec 5223 142 5224
mp 3720 5373 2307
mp 5184 5372 5374
intro 5375
mp 5321 5341 5376
mp 5193 5318 5377
mp 5146 5313 5378
subst 4683 9 4684 5284 5379
mp 4612 2307 5380
intro 5381
mp 3721 5234 5382
intro 5383
dne 5384
intro 5385
+ 479 127
s 5387
+ 5388 1
= 5389 4763
imp 5390 89
all 5391
imp 5392 89
+ 4768 5387
= 17 5394
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
imp 5393 5399
imp 5400 89
imp 5401 89
imp 5150 5402
imp 5403 89
imp 5404 89
imp 261 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 4107 5413
imp 4788 5414
= 775 3887
imp 5416 89
all 5417
imp 5418 89
+ 3892 127
= 17 5420
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
imp 5419 5425
imp 5426 89
imp 5427 89
imp 4399 5428
imp 5429 89
imp 5430 89
imp 261 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 4823 4125
all 5440
all 5441
= 1723 4828
imp 5443 89
all 5444
imp 5445 89
+ 4833 1721
= 17 5447
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
imp 5446 5452
imp 5453 89
imp 5454 89
imp 5442 5455
imp 5456 89
imp 5457 89
imp 261 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 5439 5466
imp 4853 5467
all 5468
spec 5469 5 2307
spec 5415 1 5470
mp 4754 5471 2307
mp 4552 5472 2307
mp 4646 5386 5473
mp 4612 2307 5474
intro 5475
gen 5476
mp 4554 4573 5477
intro 5478
dne 5479
mp 4541 2307 5480
intro 5481
gen 5482
mp 4486 4505 5483
intro 5484
dne 5485
intro 5486
intro 5487
gen 5488
gen 5489
intro 5490
intro 5491
intro 5492
gen 5493
gen 5494
gen 5495
mp 1824 4449 5496
intro 5497
= 368 463
imp 5499 89
all 5500
imp 5501 89
= 1344 1438
imp 5503 89
all 5504
imp 5505 89
= 59 3658
imp 5507 89
all 5508
imp 5509 89
imp 5510 1177
all 5511
imp 483 1177
all 5513
imp 5512 5514
imp 5506 5515
imp 285 1177
all 5517
imp 1179 5518
imp 2526 5519
all 5520
spec 1185 17 2307
spec 5521 69 5522
spec 5516 1 5523
= 69 69
spec 5500 5 2307
refl 69
law 5527
mp 5525 5526 5528
intro 5529
mp 5502 5524 5530
mp 1640 5531 2307
mp 1181 2307 5532
= 70 463
imp 5534 89
all 5535
imp 5536 89
= 368 1438
imp 5538 89
all 5539
imp 5540 89
imp 5512 1181
imp 5541 5542
= 1344 17
imp 5544 89
all 5545
imp 5546 89
imp 1179 5514
imp 5547 5548
all 5549
spec 1185 5 2307
spec 5550 69 5551
spec 5543 1 5552
* 5 17
= 5554 69
spec 5535 17 2307
= 1 463
spec 2313 5 2314
subst 5557 69 5554 5558 5528
mp 5555 5556 5559
intro 5560
mp 5537 5553 5561
mp 1640 5562 2307
mp 1179 5533 5563
intro 5564
intro 5565
mp 1644 2307 5566
spec 896 1 2307
imp 1638 289
imp 289 1638
imp 5570 89
imp 5569 5571
imp 483 290
imp 398 5573
all 5574
imp 398 3718
all 5576
imp 5510 608
imp 608 5510
imp 5579 89
imp 5578 5580
imp 5581 89
imp 5577 5582
* 281 17
= 59 5584
imp 5585 89
all 5586
imp 5587 89
imp 5588 398
imp 398 5588
imp 5590 89
imp 5589 5591
imp 5592 89
imp 5188 5593
all 5594
spec 1633 127 2307
spec 5595 17 5596
spec 5583 1 5597
imp 289 5573
all 5599
= 70 127
imp 5601 89
all 5602
imp 5603 89
imp 1181 1179
imp 5604 5605
spec 1185 1 2307
spec 1184 5 5607
spec 5606 127 5608
mp 398 5609 2307
imp 5518 5577
spec 1190 127 2307
spec 5611 5 5612
mp 1826 5613 2307
mp 5600 5610 5614
mp 5575 5598 5615
mp 5569 2307 2307
intro 5617
intro 5618
mp 5572 5616 5619
intro 5620
dne 5621
mp 1638 5622 2307
mp 289 5568 5623
mp 398 5624 2307
intro 5625
intro 5626
gen 5627
intro 5628
mp 1179 2307 2307
intro 5630
intro 5631
mp 1642 2307 5632
intro 5633
dne 5634
mp 1179 5629 5635
intro 5636
mp 1181 2307 2307
intro 5638
intro 5639
mp 1642 2307 5640
intro 5641
dne 5642
mp 1181 5637 5643
intro 5644
mp 1643 5645 2307
intro 5646
mp 1645 5567 5647
intro 5648
gen 5649
gen 5650
gen 5651
mp 1651 5498 5652
intro 5653
imp 1579 398
imp 398 1579
imp 5656 89
imp 5655 5657
* 127 142
= 59 5659
imp 5660 89
all 5661
imp 5662 89
imp 5663 289
imp 289 5663
imp 5665 89
imp 5664 5666
imp 5667 89
imp 5575 5668
= 59 161
imp 5670 89
all 5671
imp 5672 89
imp 5673 608
imp 608 5673
imp 5675 89
imp 5674 5676
imp 5677 89
imp 1188 5678
all 5679
spec 1622 5 2307
spec 5680 17 5681
spec 5669 1 5682
mp 1625 5683 2307
mp 5655 2307 2307
intro 5685
intro 5686
mp 5658 5684 5687
intro 5688
dne 5689
subst 1167 69 5554 5558 2307
mp 1579 5690 5691
intro 5692
mp 1626 2307 5693
= 70 163
imp 5695 89
all 5696
imp 5697 89
imp 5604 5698
spec 379 1 2307
spec 378 5 5700
spec 5699 17 5701
mp 398 5702 2307
subst 1167 5554 69 5559 5703
intro 5704
mp 1627 5694 5705
intro 5706
intro 5707
gen 5708
gen 5709
gen 5710
mp 1634 5654 5711
intro 5712
* 17 51
spec 53 17 2307
= 59 163
imp 5716 89
all 5717
imp 5718 89
imp 289 1598
imp 398 5720
all 5721
imp 5722 89
imp 1594 5723
imp 5724 89
imp 5725 89
imp 97 5726
imp 5727 89
= 55 127
imp 5729 89
all 5730
imp 5731 89
imp 608 1598
imp 289 5733
all 5734
imp 5735 89
imp 5732 5736
imp 5737 89
imp 5738 89
imp 1594 5739
imp 5740 89
* 142 51
= 59 5742
imp 5743 89
all 5744
imp 5745 89
imp 1638 5746
imp 5673 5747
imp 5741 5748
= 55 142
imp 5750 89
all 5751
imp 5752 89
imp 483 1598
imp 608 5754
all 5755
imp 5756 89
imp 5753 5757
imp 5758 89
imp 5759 89
imp 5732 5760
imp 5761 89
= 59 5714
imp 5763 89
all 5764
imp 5765 89
imp 1574 5766
imp 1579 5767
imp 5762 5768
all 5769
imp 285 608
imp 483 5771
all 5772
imp 5773 89
imp 1551 5774
imp 5775 89
imp 5776 89
imp 1555 5777
imp 5778 89
imp 1569 1579
imp 1574 5780
imp 5779 5781
all 5782
all 5783
spec 1586 1 2307
spec 1585 5 5785
spec 5784 51 5786
spec 5770 17 5787
spec 5749 1 5788
spec 1609 1 2307
spec 1608 5 5790
mp 1188 5791 2307
mp 5728 5789 5792
= 2297 70
spec 5717 17 2307
subst 3587 70 2297 2315 3584
mp 5794 5795 5796
intro 5797
mp 5719 5793 5798
mp 1614 5799 2307
subst 1167 5714 17 5715 5800
intro 5801
mp 1615 2307 5802
= 70 142
imp 5804 89
all 5805
imp 5806 89
= 70 1342
imp 5808 89
all 5809
imp 5810 89
imp 5807 5811
spec 378 17 5700
spec 5812 5 5813
mp 289 5814 2307
intro 5815
mp 1616 5803 5816
intro 5817
intro 5818
gen 5819
gen 5820
gen 5821
mp 1623 5713 5822
intro 5823
spec 97 5 2307
mp 1594 2307 5825
spec 97 1 2307
mp 97 2307 5827
spec 1589 1 2307
spec 1588 51 5829
mp 289 5568 2307
mp 398 5831 2307
mp 290 5830 5832
intro 5833
intro 5834
gen 5835
mp 1601 5828 5836
intro 5837
mp 1604 5826 5838
intro 5839
intro 5840
gen 5841
gen 5842
mp 1610 5824 5843
intro 5844
spec 92 5 2307
subst 1171 5 1 2307 5846
intro 5847
gen 5848
gen 5849
mp 1590 5845 5850
intro 5851
imp 1241 89
* 127 281
= 59 5854
imp 5855 89
all 5856
imp 5857 89
= 59 2824
imp 5859 89
all 5860
imp 5861 89
* 142 629
= 59 5863
imp 5864 89
all 5865
imp 5866 89
= 59 5212
imp 5868 89
all 5869
imp 5870 89
imp 5871 398
imp 5867 5872
all 5873
imp 5874 89
imp 5862 5875
imp 5876 89
imp 5877 89
imp 5858 5878
imp 5879 89
imp 5880 89
all 5881
* 479 800
= 59 5883
imp 5884 89
all 5885
imp 5886 89
imp 5887 1261
all 5888
imp 5889 89
imp 398 5890
imp 5891 89
imp 5892 89
imp 5867 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
* 5 142
spec 1531 5899 2307
spec 5898 2303 5900
= 70 5659
imp 5902 89
all 5903
imp 5904 89
= 368 2824
imp 5906 89
all 5907
imp 5908 89
= 368 5854
imp 5910 89
all 5911
imp 5912 89
mp 5877 2307 2307
intro 5914
intro 5915
mp 5879 2307 5916
intro 5917
dne 5918
mp 5874 2307 2307
intro 5920
intro 5921
mp 5876 5919 5922
intro 5923
dne 5924
spec 5873 17 5925
= 1565 1565
spec 5911 479 2307
refl 1565
law 5929
mp 5927 5928 5930
intro 5931
mp 5913 5926 5932
= 1570 1570
spec 5907 142 2307
refl 1570
law 5936
mp 5934 5935 5937
intro 5938
mp 5909 5933 5939
* 142 479
= 368 5941
imp 5942 89
all 5943
imp 5944 89
= 70 5941
imp 5946 89
all 5947
imp 5948 89
= 1344 5
imp 5950 89
all 5951
imp 5952 89
imp 1171 5953
imp 1369 5954
= 1311 5
imp 5956 89
all 5957
imp 5958 89
imp 1167 5959
imp 2526 5960
all 5961
spec 1175 17 2307
spec 5962 5 5963
spec 5955 5659 5964
= 368 5212
imp 5966 89
all 5967
imp 5968 89
= 368 5863
imp 5970 89
all 5971
imp 5972 89
* 479 629
= 59 5974
imp 5975 89
all 5976
imp 5977 89
imp 5978 289
imp 5887 5979
= 70 5212
imp 5981 89
all 5982
imp 5983 89
all 5980
imp 5985 89
imp 5984 5986
= 70 5863
imp 5988 89
all 5989
imp 5990 89
imp 5987 89
imp 5992 89
imp 5991 5993
mp 5992 2307 2307
intro 5995
intro 5996
mp 5994 2307 5997
intro 5998
dne 5999
mp 5985 2307 2307
intro 6001
intro 6002
mp 5987 6000 6003
intro 6004
dne 6005
spec 5980 17 6006
mp 5973 6007 2307
mp 5969 6008 2307
mp 372 5965 6009
= 59 4057
imp 6011 89
all 6012
imp 6013 89
* 479 17
* 6015 1
= 6016 1309
imp 6017 89
all 6018
imp 6019 89
imp 1167 6020
* 5584 1
* 281 5
= 6022 6023
imp 6024 89
all 6025
imp 6026 89
imp 1167 6027
all 6028
spec 1540 127 2307
spec 6029 1 6030
spec 6021 142 6031
imp 979 285
imp 871 6033
= 1311 281
imp 6035 89
all 6036
imp 6037 89
all 6034
imp 6039 89
imp 6038 6040
= 1311 629
imp 6042 89
all 6043
imp 6044 89
imp 6041 89
imp 6046 89
imp 6045 6047
mp 6046 2307 2307
intro 6049
intro 6050
mp 6048 2307 6051
intro 6052
dne 6053
mp 6039 2307 2307
intro 6055
intro 6056
mp 6041 6054 6057
intro 6058
dne 6059
spec 6034 1 6060
* 1342 1
= 6062 5863
imp 6063 89
all 6064
imp 6065 89
imp 1491 89
= 142 0
imp 6068 89
imp 6020 1167
imp 6069 6070
= 479 0
imp 6072 89
imp 6027 1167
imp 6073 6074
all 6075
spec 1546 127 2307
spec 6076 1 6077
spec 6071 281 6078
mp 6067 6079 2307
= 1 1342
refl 368
law 6082
subst 6081 368 5 2307 6083
mp 5991 2307 2307
intro 6085
intro 6086
mp 5994 2307 6087
intro 6088
dne 6089
subst 5887 5 368 6084 6090
mp 6066 6080 6091
mp 979 6061 6092
= 6062 5212
imp 6094 89
all 6095
imp 6096 89
spec 6071 479 6078
mp 6067 6098 2307
mp 5984 2307 2307
intro 6100
intro 6101
mp 5987 6000 6102
intro 6103
dne 6104
subst 5978 5 368 6084 6105
mp 6097 6099 6106
mp 285 6093 6107
mp 483 6032 6108
subst 6014 368 5 2307 6109
mp 5949 6010 6110
mp 5945 2307 6111
intro 6112
gen 6113
mp 1170 5940 6114
intro 6115
dne 6116
mp 5905 2307 6117
intro 6118
gen 6119
mp 5882 5901 6120
intro 6121
dne 6122
mp 1579 2307 6123
intro 6124
= 1 1575
= 2312 0
refl 5
law 6128
subst 1242 5 0 2307 6129
spec 49 17 2307
subst 6127 0 5 6130 6131
refl 5554
law 6133
subst 6126 5554 0 6132 6134
spec 102 1 2307
subst 1167 0 5554 6135 6136
mp 1579 2307 6137
intro 6138
mp 5853 6125 6139
intro 6140
dne 6141
intro 6142
intro 6143
intro 6144
gen 6145
gen 6146
gen 6147
gen 6148
gen 6149
mp 1587 5852 6150
intro 6151
spec 370 1 2307
= 142 208
imp 6154 89
all 6155
spec 213 127 2307
mp 6067 6157 2307
= 163 17
* 163 208
= 6160 235
* 161 208
* 127 208
= 6162 6163
= 161 127
imp 6164 6165
* 3004 208
= 6167 236
= 3004 5
imp 6168 6169
all 6170
spec 244 163 2307
spec 6171 17 6172
spec 6166 1 6173
* 161 1
= 6175 368
* 161 479
= 6177 1
* 1438 5
* 3658 17
= 6180 1
* 1 479
= 1311 6182
spec 66 142 2307
spec 6183 17 6184
subst 6181 161 1570 6185 2307
* 5 5659
= 1 6180
* 5659 5
* 5941 17
= 6190 1
* 127 5899
* 142 1565
= 6193 1
* 2303 142
* 1570 1
* 17 1344
= 6196 6197
* 163 1
* 127 59
= 6199 6200
all 6201
spec 86 5 2307
spec 6202 127 6203
spec 6198 142 6204
* 163 142
= 6177 6182
refl 6206
law 6208
subst 6207 163 2303 2915 6209
= 1 6177
* 142 70
= 6175 6212
* 1309 1
* 479 59
= 6214 6215
all 6216
spec 86 127 2307
spec 6217 5 6218
spec 6213 142 6219
subst 6211 6206 6192 6220 6209
subst 6194 6206 6195 6210 6221
subst 6194 6195 6187 6205 6222
* 127 1342
* 142 6015
= 6225 1344
spec 6183 5 6184
refl 6224
law 6228
subst 6226 1342 5899 6227 6229
* 5941 1
* 142 1311
= 6231 6232
spec 6217 142 6218
spec 6233 5 6234
subst 6191 6224 6192 6230 6235
subst 6191 6192 6187 6223 6236
= 6180 2297
spec 6183 127 6184
refl 6179
law 6240
subst 6238 1438 5659 6239 6241
subst 6181 6189 6187 6237 6242
subst 6188 6179 6187 6243 6241
subst 6178 6195 6187 6205 6210
subst 6178 6187 6179 6244 6245
subst 6178 6179 1570 6186 6246
subst 6176 142 208 2307 6247
mp 6161 6174 6248
mp 6159 2307 6249
intro 6250
gen 6251
mp 6156 6158 6252
intro 6253
dne 6254
mp 1164 6153 6255
intro 6256
mp 372 2307 6257
intro 6258
gen 6259
mp 1536 2307 6260
intro 6261
dne 6262
intro 6263
intro 6264
gen 6265
gen 6266
gen 6267
mp 1547 6152 6268
intro 6269
* 1438 1
= 6271 161
imp 6272 89
all 6273
imp 6274 89
spec 6273 1 2307
= 6179 1
* 127 70
* 142 163
= 6279 1344
refl 6278
law 6281
subst 6280 70 5 2307 6282
* 1 1575
= 1 6279
= 6279 1
* 127 2297
* 142 2303
= 6288 1
* 1 463
* 5 1438
= 6291 59
spec 2913 17 2914
refl 6290
law 6294
subst 6292 463 1575 6293 6295
* 2312 17
* 5899 1
* 5 1344
= 6298 6299
spec 86 1 2307
spec 85 127 6301
spec 6300 17 6302
* 368 17
* 1342 127
= 6305 2312
spec 2913 1 2914
refl 6304
law 6308
subst 6306 368 2312 6307 6309
= 1 6305
* 142 59
= 6062 6312
spec 6217 1 6218
spec 6313 17 6314
subst 6311 6304 6287 6315 6309
subst 6289 6304 6297 6310 6316
subst 6289 6297 6290 6303 6317
subst 6289 6290 6284 6296 6318
subst 6280 70 2297 2315 6282
subst 6286 6287 6284 6319 6320
subst 6285 6278 6284 6321 6282
* 1575 1
= 6189 1
* 17 2312
= 6192 1
* 2297 127
* 2303 1
* 5 368
= 6328 6329
spec 85 17 6301
spec 6330 127 6331
* 70 127
= 6206 2912
refl 6333
law 6335
subst 6334 70 2297 2315 6336
= 1 6206
all 6313
spec 86 17 2307
spec 6339 1 6340
spec 6201 127 6341
subst 6338 6333 6325 6342 6336
subst 6326 6333 6327 6337 6343
subst 6326 6327 6284 6332 6344
* 17 368
= 6224 368
refl 6346
law 6348
subst 6347 368 2312 6307 6349
* 5659 1
* 127 1344
= 6351 6352
spec 6339 127 6340
spec 6353 1 6354
subst 6324 6346 6325 6350 6355
subst 6324 6325 6284 6345 6356
= 6179 64
refl 1533
law 6359
subst 6358 463 1575 6293 6360
subst 6277 6323 6284 6357 6361
subst 6277 6284 6278 6322 6362
subst 6277 6278 163 6283 6363
mp 1534 6276 6364
intro 6365
mp 6275 2307 6366
intro 6367
gen 6368
mp 1166 2307 6369
intro 6370
dne 6371
intro 6372
gen 6373
gen 6374
gen 6375
mp 1541 6270 6376
intro 6377
= 25 17
imp 6379 89
all 6380
imp 6381 89
= 128 127
imp 6383 89
all 6384
imp 6385 89
imp 483 1261
all 6387
imp 6388 89
imp 398 6389
imp 6390 89
imp 6391 89
imp 608 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6386 6397
= 25 142
imp 6399 89
all 6400
imp 6401 89
imp 6402 1526
all 6403
spec 1529 5 2307
spec 6404 5 6405
spec 6398 1 6406
spec 107 5 2307
mp 6382 6407 6408
gen 6409
gen 6410
mp 1532 6378 6411
intro 6412
= 25 413
imp 6414 89
all 6415
imp 6416 89
imp 6417 1526
all 6418
all 6419
imp 1529 6420
all 6421
= 25 0
imp 6423 89
all 6424
imp 6425 89
imp 6426 1526
all 6427
all 6428
ind 1529
imp 289 1197
all 6431
imp 6432 89
imp 92 6433
imp 6434 89
imp 6435 89
imp 398 6436
imp 6437 89
spec 1524 1 2307
= 70 17
imp 6440 89
all 6441
imp 6442 89
imp 289 289
imp 398 6444
all 6445
imp 6446 89
imp 6443 6447
imp 6448 89
imp 6449 89
imp 1167 6450
imp 6451 89
spec 1195 5 2307
mp 6426 6453 2307
subst 1242 5 0 6454 6129
spec 1205 1 2307
subst 6452 0 5 6455 6456
mp 6438 6439 6457
intro 6458
intro 6459
gen 6460
gen 6461
mp 6429 6430 6462
imp 1221 1153
= 1224 17
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 534 6469
imp 6470 89
imp 604 6471
imp 6472 89
imp 6464 6473
imp 6474 89
imp 6475 89
all 6476
spec 1259 1 2307
spec 1258 5 6478
imp 1517 89
all 6480
imp 6481 89
imp 1395 89
all 6483
= 25 479
imp 6485 89
all 6486
imp 6487 89
imp 6488 1526
= 25 281
imp 6490 89
all 6491
imp 6492 89
imp 6493 1526
all 6494
spec 6495 1 2307
spec 6489 17 6496
= 7 671
imp 6498 89
all 6499
imp 6500 89
spec 382 1 2307
spec 381 127 6502
= 128 671
imp 6504 89
all 6505
imp 6506 89
imp 745 201
imp 1497 6508
spec 3492 17 3493
spec 6509 413 6510
mp 6472 2307 2307
intro 6512
intro 6513
mp 6474 2307 6514
intro 6515
dne 6516
= 0 17
imp 6518 89
= 2 127
imp 6520 89
all 6521
imp 6522 89
spec 3559 17 3560
spec 112 17 2307
mp 6523 6524 6525
subst 206 0 17 2307 3565
mp 1221 2307 6527
intro 6528
mp 6519 6526 6529
mp 604 6517 6530
mp 534 2307 2307
intro 6532
intro 6533
mp 6470 6531 6534
intro 6535
dne 6536
mp 534 6511 6537
mp 6507 6538 2307
mp 6501 6503 6539
mp 478 6497 6540
imp 285 1379
all 6542
imp 6543 89
imp 608 6544
imp 6545 89
imp 6546 89
imp 483 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
spec 6550 1 2307
= 17 127
imp 6068 6554
= 246 479
imp 6556 89
all 6557
imp 6558 89
+ 1311 127
= 6560 142
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
imp 1437 6565
imp 6566 89
imp 6559 6567
imp 6568 89
imp 6555 6569
imp 6570 89
imp 285 398
imp 608 6572
all 6573
imp 6574 89
imp 483 6575
imp 6576 89
imp 6577 89
imp 289 6578
imp 6579 89
imp 6580 6549
imp 6571 6581
= 5 142
imp 6072 6583
= 246 281
imp 6585 89
all 6586
imp 6587 89
+ 3393 17
= 6589 479
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 793 6594
imp 6595 89
imp 6588 6596
imp 6597 89
imp 6584 6598
imp 6599 89
imp 979 398
imp 289 6601
all 6602
imp 6603 89
imp 285 6604
imp 6605 89
imp 6606 89
imp 398 6607
imp 6608 89
imp 979 6572
all 6610
imp 6611 89
imp 483 6612
imp 6613 89
imp 6614 89
imp 285 6615
imp 6616 89
imp 6609 6617
imp 6600 6618
all 6619
= 281 0
imp 6621 1492
= 246 629
imp 6623 89
all 6624
imp 6625 89
+ 3417 17
= 6627 127
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
imp 1022 6632
imp 6633 89
imp 6626 6634
imp 6635 89
imp 6622 6636
imp 6637 89
imp 871 398
imp 289 6639
all 6640
imp 6641 89
imp 979 6642
imp 6643 89
imp 6644 89
imp 398 6645
imp 6646 89
imp 871 1270
all 6648
imp 6649 89
imp 289 6650
imp 6651 89
imp 6652 89
imp 979 6653
imp 6654 89
imp 6647 6655
imp 6638 6656
all 6657
all 6658
spec 1522 127 2307
spec 6659 17 6660
spec 6620 5 6661
spec 6582 1 6662
mp 1509 6663 2307
mp 1395 6664 2307
mp 1517 6553 6665
intro 6666
mp 6552 2307 6667
intro 6668
gen 6669
mp 6484 6541 6670
intro 6671
dne 6672
mp 6482 2307 6673
intro 6674
gen 6675
mp 6477 6479 6676
intro 6677
dne 6678
mp 1526 2307 6679
intro 6680
subst 6452 0 5 6130 6456
mp 6438 6439 6682
intro 6683
mp 1526 2307 6684
intro 6685
mp 5853 6681 6686
intro 6687
dne 6688
intro 6689
gen 6690
gen 6691
intro 6692
gen 6693
mp 6422 6463 6694
mp 1530 6413 6695
intro 6696
imp 483 6572
all 6698
imp 6699 89
imp 483 6700
imp 6701 89
imp 6702 89
imp 608 6703
imp 6704 89
imp 6705 6549
imp 285 1261
all 6707
imp 6708 89
imp 398 6709
imp 6710 89
imp 6711 89
imp 483 6712
imp 6713 89
imp 289 6572
all 6715
imp 6716 89
imp 483 6717
imp 6718 89
imp 6719 89
imp 398 6720
imp 6721 89
imp 6714 6722
all 6723
spec 1281 17 2307
spec 6724 127 6725
spec 6706 1 6726
+ 142 1311
= 1320 6728
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
+ 142 6023
+ 479 3393
= 6736 6737
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 6580 6705
imp 6744 6745
* 629 5
+ 479 6747
+ 127 3417
= 6748 6749
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
imp 483 6601
all 6757
imp 6758 89
imp 285 6759
imp 6760 89
imp 6761 89
imp 608 6762
imp 6763 89
imp 6764 6609
imp 6756 6765
all 6766
* 800 5
+ 142 6768
+ 127 4044
= 6769 6770
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 608 6639
all 6778
imp 6779 89
imp 979 6780
imp 6781 89
imp 6782 89
imp 289 6783
imp 6784 89
imp 6785 6647
imp 6777 6786
all 6787
all 6788
spec 1400 127 2307
spec 6789 5 6790
spec 6767 17 6791
spec 6746 1 6792
imp 6068 1222
+ 1311 5
= 6795 142
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
imp 1447 6800
imp 6801 89
imp 6559 6802
imp 6803 89
imp 6794 6804
imp 6805 89
+ 17 6023
= 6807 6737
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6806 6814
imp 1241 2352
= 1244 479
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
imp 494 6821
imp 6822 89
imp 355 6823
imp 6824 89
imp 6816 6825
imp 6826 89
+ 281 368
= 1297 6828
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6827 6835
all 6836
spec 1489 17 2307
spec 6837 127 6838
spec 6815 5 6839
mp 1509 6840 2307
mp 6735 6793 6841
mp 1395 6842 2307
mp 1387 6727 6843
intro 6844
intro 6845
gen 6846
gen 6847
gen 6848
gen 6849
mp 1523 6697 6850
intro 6851
imp 1221 206
= 3516 142
imp 6854 89
imp 1406 6855
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
imp 604 6860
imp 6861 89
imp 6853 6862
imp 6863 89
imp 6864 89
all 6865
= 1207 479
imp 6867 89
imp 534 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 355 6873
imp 6874 89
imp 1424 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
spec 1432 17 2307
spec 6880 5 6881
+ 479 1344
= 1343 6883
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
spec 6888 1 2307
+ 5 70
+ 127 3579
= 6892 6893
spec 1481 0 2307
= 1297 1
+ 163 17
= 6897 1
* 127 0
+ 142 6899
= 1 6900
= 6900 1
+ 127 0
add0 127
law 6904
= 6900 143
refl 6893
law 6907
subst 6906 3579 0 3581 6908
subst 6902 6903 127 6905 6909
subst 6901 6893 127 6910 6908
= 5 127
imp 1221 6912
+ 368 17
= 6914 142
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
imp 850 6919
imp 6920 89
imp 604 6921
imp 6922 89
imp 6913 6923
imp 6924 89
imp 1491 1241
= 162 479
imp 6927 89
imp 1447 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 474 6933
imp 6934 89
imp 6926 6935
imp 6936 89
imp 1491 2352
+ 1344 5
= 6939 479
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
imp 1406 6944
imp 6945 89
imp 474 6946
imp 6947 89
imp 6938 6948
imp 6949 89
imp 6950 6854
imp 6937 6951
imp 6068 1241
= 7 281
imp 6954 89
all 6955
imp 6956 89
+ 6015 1
= 6958 281
imp 6959 89
imp 6957 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 6559 6965
imp 6966 89
imp 6953 6967
imp 6968 89
imp 6068 2516
= 6795 281
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
imp 1447 6975
imp 6976 89
imp 6559 6977
imp 6978 89
imp 6970 6979
imp 6980 89
imp 6981 1449
imp 6969 6982
all 6983
= 1407 629
imp 6985 89
imp 1406 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 604 6991
imp 6992 89
imp 1402 6993
imp 6994 89
= 1 281
imp 1221 6996
= 1224 629
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
imp 534 7002
imp 7003 89
imp 604 7004
imp 7005 89
imp 6997 7006
imp 7007 89
= 1207 281
imp 7008 7009
imp 6995 7010
all 7011
all 7012
spec 1477 127 2307
spec 7013 17 7014
spec 6984 1 7015
spec 6952 5 7016
mp 6864 7017 2307
mp 6925 7018 2307
subst 6898 127 6893 6911 7019
+ 2297 5
= 1 6897
= 6897 42
refl 1244
law 7024
subst 7023 70 2297 2315 7025
subst 7022 1244 7021 7026 7025
+ 5 2297
spec 4245 2297 4246
= 1297 25
refl 6892
law 7031
subst 7030 70 2297 2315 7032
subst 6896 7028 7021 7029 7033
subst 6896 7021 1244 7027 7034
subst 6896 1244 6893 7020 7035
mp 6894 6895 7036
intro 7037
mp 1483 6891 7038
intro 7039
mp 6890 2307 7040
intro 7041
gen 7042
mp 6866 6882 7043
intro 7044
dne 7045
intro 7046
gen 7047
gen 7048
gen 7049
mp 1490 6852 7050
intro 7051
imp 1491 1221
+ 1438 1
= 7054 479
imp 7055 89
imp 1447 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 474 7061
imp 7062 89
imp 7053 7063
imp 7064 89
imp 6950 1411
imp 7065 7066
imp 474 7067
imp 6981 1452
imp 6969 7069
imp 6559 7070
all 7071
imp 7009 89
imp 534 7073
imp 7074 89
imp 7008 7075
imp 6995 7076
imp 604 7077
all 7078
all 7079
spec 1471 127 2307
spec 7080 17 7081
spec 7072 5 7082
spec 7068 1 7083
mp 604 7084 6530
mp 1418 7085 2307
mp 1235 7086 2307
mp 1208 2307 2307
intro 7088
intro 7089
mp 1210 7087 7090
intro 7091
dne 7092
mp 1208 2307 7093
intro 7094
= 556 1
mp 1223 2307 2307
intro 7097
intro 7098
mp 1234 2307 7099
intro 7100
dne 7101
mp 1221 7102 2307
spec 3 1 2307
= 556 13
= 463 1
* 0 5
spec 49 5 2307
= 463 2297
subst 7109 17 0 2307 5528
subst 7106 7107 0 7108 7110
refl 1207
law 7112
subst 7105 69 0 7111 7113
subst 7096 2 1 7104 7114
subst 7096 1 127 7103 7115
mp 1208 2307 7116
intro 7117
mp 1542 7095 7118
intro 7119
dne 7120
intro 7121
intro 7122
gen 7123
gen 7124
gen 7125
gen 7126
mp 1478 7052 7127
intro 7128
mp 1415 2307 2307
intro 7130
intro 7131
mp 1417 2307 7132
intro 7133
dne 7134
mp 604 7135 2307
= 556 142
imp 7137 89
imp 1497 7138
imp 7139 89
= 1498 479
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
imp 1497 7145
imp 7146 89
imp 1437 7142
imp 7148 89
+ 3658 1
= 7150 281
imp 7151 89
imp 6957 7152
imp 7153 89
= 127 1
imp 1492 89
imp 7155 7156
+ 1438 5
= 7158 479
imp 7159 89
imp 622 7160
imp 7161 89
= 775 281
imp 7163 89
all 7164
imp 7165 89
+ 3658 17
= 7167 281
imp 7168 89
imp 7166 7169
imp 7170 89
+ 1309 1
= 7172 281
imp 7173 89
imp 6957 7174
imp 7175 89
= 142 5
imp 7177 1455
imp 7178 89
imp 7176 7179
imp 7171 7180
= 672 629
imp 7182 89
all 7183
imp 7184 89
+ 4016 127
= 7186 629
imp 7187 89
imp 7185 7188
imp 7189 89
= 7 629
imp 7191 89
all 7192
imp 7193 89
+ 6023 1
= 7195 629
imp 7196 89
imp 7194 7197
imp 7198 89
= 479 5
imp 7155 89
imp 7200 7201
imp 7202 89
imp 7199 7203
imp 7190 7204
all 7205
= 775 800
imp 7207 89
all 7208
imp 7209 89
+ 4029 17
= 7211 800
imp 7212 89
imp 7210 7213
imp 7214 89
= 7 800
imp 7216 89
all 7217
imp 7218 89
+ 6747 1
= 7220 800
imp 7221 89
imp 7219 7222
imp 7223 89
= 281 5
imp 7225 1455
imp 7226 89
imp 7224 7227
imp 7215 7228
all 7229
all 7230
= 775 833
imp 7232 89
all 7233
imp 7234 89
* 800 127
+ 7236 17
= 7237 833
imp 7238 89
imp 7235 7239
imp 7240 89
= 7 833
imp 7242 89
all 7243
imp 7244 89
+ 6768 1
= 7246 833
imp 7247 89
imp 7245 7248
imp 7249 89
imp 7250 1457
imp 7241 7251
all 7252
all 7253
all 7254
= 1439 1671
imp 7256 89
imp 1437 7257
imp 7258 89
= 1448 1671
imp 7260 89
imp 1447 7261
imp 7262 89
imp 7263 1457
imp 7259 7264
all 7265
all 7266
all 7267
all 7268
spec 1464 479 2307
spec 7269 142 7270
spec 7255 127 7271
spec 7231 5 7272
spec 7206 1 7273
spec 7181 17 7274
mp 7162 7275 2307
mp 7149 7276 2307
mp 1492 2307 2307
intro 7278
intro 7279
mp 7157 7277 7280
intro 7281
dne 7282
subst 7154 5 17 7283 2307
intro 7284
mp 1437 2307 2307
mp 7141 7286 2307
intro 7287
mp 7149 7285 7288
mp 1443 2307 7289
intro 7290
gen 7291
mp 7143 2307 7292
intro 7293
dne 7294
intro 7295
mp 7144 2307 2307
intro 7297
intro 7298
mp 7146 2307 7299
intro 7300
dne 7301
mp 7144 7296 7302
intro 7303
mp 1497 2307 2307
intro 7305
intro 7306
mp 7146 2307 7307
intro 7308
dne 7309
mp 1497 7304 7310
intro 7311
imp 1491 6583
imp 474 7147
imp 7314 89
imp 7313 7315
mp 7314 2307 2307
intro 7317
intro 7318
mp 7316 2307 7319
intro 7320
dne 7321
mp 474 7322 2307
mp 7147 7312 7323
intro 7324
mp 1408 2307 2307
intro 7326
intro 7327
mp 1410 2307 7328
intro 7329
dne 7330
mp 1408 7325 7331
intro 7332
mp 1406 2307 2307
intro 7334
intro 7335
mp 1410 2307 7336
intro 7337
dne 7338
mp 1406 7333 7339
intro 7340
mp 1411 7341 2307
mp 7140 2307 7342
intro 7343
gen 7344
mp 1413 7136 7345
intro 7346
dne 7347
intro 7348
intro 7349
intro 7350
gen 7351
gen 7352
gen 7353
gen 7354
mp 1472 7129 7355
intro 7356
= 479 208
imp 7358 89
all 7359
spec 452 142 2307
= 246 413
imp 7362 89
all 7363
imp 7364 89
= 246 671
imp 7366 89
all 7367
imp 7368 89
= 672 5
imp 7370 89
all 7371
imp 7372 89
imp 7373 359
imp 7369 7374
imp 123 359
imp 355 7376
all 7377
spec 140 51 2307
spec 7378 183 7379
spec 7375 142 7380
imp 112 350
spec 190 0 2307
spec 7382 17 7383
mp 6523 7384 6525
mp 7365 7381 7385
intro 7286
intro 7387
mp 1442 2307 7388
intro 7389
dne 7390
mp 1437 7386 7391
mp 6559 7361 7392
= 142 17
imp 1453 89
imp 7394 7395
imp 7396 89
= 672 6
imp 7398 89
all 7399
imp 7400 89
* 208 142
+ 7402 127
= 7403 281
imp 7404 89
imp 7401 7405
imp 7406 89
* 208 17
+ 7408 5
= 7409 281
imp 7410 89
imp 188 7411
imp 7412 89
= 128 479
imp 7414 89
all 7415
imp 7416 89
= 3347 127
imp 7418 89
all 7419
imp 7420 89
= 8 281
imp 7422 89
all 7423
imp 7424 89
= 479 1
imp 7425 7426
imp 3364 7427
spec 229 142 2307
spec 7428 17 7429
= 775 183
imp 7431 89
all 7432
imp 7433 89
* 6 127
+ 7435 17
= 7436 629
+ 58 142
= 7438 629
imp 7439 478
imp 7437 7440
imp 7434 7441
= 672 413
imp 7443 89
all 7444
imp 7445 89
* 183 5
+ 7447 127
= 7448 800
* 183 1
+ 7450 479
= 7451 800
imp 7452 219
imp 7449 7453
imp 7446 7454
all 7455
= 3776 671
imp 7457 89
all 7458
imp 7459 89
* 413 5
+ 7461 142
= 7462 833
= 697 833
imp 7464 219
imp 7463 7465
imp 7460 7466
all 7467
all 7468
= 679 1671
= 682 1671
imp 7471 219
imp 7470 7472
imp 677 7473
all 7474
all 7475
all 7476
= 679 1831
= 682 1831
imp 7479 219
imp 7478 7480
imp 677 7481
all 7482
all 7483
all 7484
all 7485
spec 691 281 2307
spec 7486 1 7487
spec 7477 5 7488
spec 7469 127 7489
spec 7456 17 7490
spec 7442 142 7491
mp 188 7492 2307
mp 7410 7493 2307
mp 7404 7494 2307
mp 7421 7430 7495
= 3776 183
imp 7497 89
all 7498
imp 7499 89
* 6 479
+ 7501 142
= 7502 629
+ 58 17
= 7504 629
imp 7505 7425
imp 7503 7506
imp 7500 7507
= 4703 413
imp 7509 89
all 7510
imp 7511 89
+ 7447 479
= 7513 800
+ 7450 127
= 7515 800
imp 7516 219
imp 7514 7517
imp 7512 7518
all 7519
+ 1115 1
= 7521 671
imp 7522 89
all 7523
imp 7524 89
+ 7461 281
= 7526 833
imp 7527 7465
imp 7525 7528
all 7529
all 7530
spec 7477 127 7488
spec 7531 5 7532
spec 7520 142 7533
spec 7508 17 7534
mp 7401 7535 2307
mp 7404 7536 2307
mp 7410 7537 2307
mp 7417 7496 7538
mp 7394 2307 7539
+ 7402 5
= 7403 7541
+ 1 142
= 7543 42
imp 7544 7394
+ 1 479
= 7546 13
imp 7547 7200
all 7548
spec 46 127 2307
spec 7549 5 7550
spec 7545 7402 7551
= 7502 1
= 629 1
= 7436 7504
refl 142
law 7556
subst 2516 142 17 7539 7557
refl 7409
law 7559
subst 7555 17 142 7558 7560
= 1 7436
subst 7562 7409 281 2307 7560
subst 7554 7409 7541 7561 7563
subst 7553 281 7541 7564 2307
mp 7542 7552 7565
mp 1453 7540 7566
intro 7567
intro 7568
mp 7410 2307 2307
intro 7570
intro 7571
mp 7412 2307 7572
intro 7573
dne 7574
mp 7410 7569 7575
intro 7576
mp 188 2307 2307
intro 7578
intro 7579
mp 7412 2307 7580
intro 7581
dne 7582
mp 188 7577 7583
intro 7584
+ 2312 17
= 7586 629
imp 7587 89
imp 3489 7588
imp 7589 89
subst 7590 479 208 2307 2307
mp 7413 7585 7591
intro 7592
mp 7404 2307 2307
intro 7594
intro 7595
mp 7406 2307 7596
intro 7597
dne 7598
mp 7404 7593 7599
intro 7600
mp 7401 2307 2307
intro 7602
intro 7603
mp 7406 2307 7604
intro 7605
dne 7606
mp 7401 7601 7607
intro 7608
= 3776 5
imp 7610 89
all 7611
imp 7612 89
+ 6182 142
= 7614 629
imp 7615 89
imp 7613 7616
imp 7617 89
subst 7618 479 208 2307 2307
mp 7407 7609 7619
mp 7397 2307 7620
intro 7621
gen 7622
mp 7360 7393 7623
intro 7624
dne 7625
intro 7626
intro 7627
gen 7628
gen 7629
gen 7630
gen 7631
gen 7632
gen 7633
mp 1465 7357 7634
intro 7635
= 1207 142
imp 7637 89
imp 534 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
imp 359 7646
spec 1219 5 2307
spec 7647 1 7648
mp 359 7649 3569
imp 6866 89
imp 1491 206
imp 1452 89
all 7653
imp 7654 89
imp 474 7655
imp 7656 89
imp 7652 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
spec 7660 5 2307
imp 1411 7065
imp 1452 6969
all 7665
imp 7075 6995
all 7667
all 7668
spec 1422 127 2307
spec 7669 17 7670
spec 7666 5 7671
spec 7664 1 7672
mp 1211 7673 2307
mp 1418 7663 7674
intro 7675
mp 7662 2307 7676
intro 7677
gen 7678
mp 1213 2307 7679
intro 7680
dne 7681
mp 7651 2307 7682
intro 7683
gen 7684
mp 1216 7650 7685
intro 7686
dne 7687
mp 1431 2307 7688
intro 7689
= 0 0
imp 206 7691
* 5 0
+ 7693 1
= 7694 17
imp 7695 89
imp 494 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 359 7701
imp 7702 89
imp 7692 7703
imp 7704 89
spec 1429 0 2307
intro 3565
mp 7692 2307 7707
imp 359 3557
spec 204 0 2307
spec 7709 1 7710
mp 359 7711 2307
refl 1
law 7713
subst 1153 1 0 2307 7714
mp 3556 7712 7715
intro 7716
dne 7717
intro 7718
mp 7702 7708 7719
intro 7720
mp 7705 7706 7721
intro 7722
mp 1431 2307 7723
intro 7724
mp 207 7690 7725
intro 7726
dne 7727
gen 7728
gen 7729
mp 1433 7636 7730
intro 7731
spec 7709 17 7710
= 246 183
imp 7734 89
all 7735
imp 7736 89
imp 201 359
imp 7737 7738
spec 7378 208 7379
spec 7739 17 7740
spec 7382 1 7383
mp 112 7742 3562
mp 350 7741 7743
mp 1210 2307 6534
intro 7745
dne 7746
mp 534 7744 7747
mp 604 7733 7748
subst 1222 17 0 2307 4076
mp 6518 7749 7750
intro 7751
dne 7752
intro 7753
mp 1402 2307 7754
spec 1412 1 2307
mp 1211 7756 2307
intro 7757
intro 7758
mp 1415 7755 7759
intro 7760
intro 7761
gen 7762
gen 7763
gen 7764
gen 7765
mp 1423 7732 7766
intro 7767
+ 127 69
+ 0 70
= 7769 7770
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
spec 1307 1 2307
spec 1306 5 7778
+ 142 69
= 7780 7770
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
+ 142 70
= 7769 7788
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
+ 142 163
+ 479 368
= 7796 7797
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
+ 479 163
+ 17 368
= 7805 7806
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
all 7811
imp 7812 89
= 7796 7806
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
imp 7813 7820
imp 7804 7821
+ 479 1342
= 7823 1354
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
all 7828
imp 7829 89
= 7823 1345
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
all 7835
imp 7836 89
imp 1352 7837
imp 7830 7838
all 7839
spec 1340 1 2307
spec 1339 5 7841
spec 7840 17 7842
spec 7822 0 7843
+ 127 70
= 7780 7845
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
= 1297 7797
imp 7853 89
all 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 7813 7859
spec 1364 1 2307
spec 1363 17 7861
spec 7860 5 7862
= 70 479
imp 7864 89
all 7865
imp 7866 89
+ 479 6023
+ 17 3393
= 7868 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
imp 7876 7813
imp 7867 7877
= 368 281
imp 7879 89
all 7880
imp 7881 89
+ 127 6747
+ 17 3417
= 7883 7884
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
imp 7891 1352
imp 7882 7892
all 7893
spec 1374 1 2307
spec 1373 127 7895
spec 7894 17 7896
spec 7878 5 7897
mp 1384 2307 2307
intro 7899
intro 7900
mp 1386 2307 7901
intro 7902
dne 7903
mp 608 2307 2307
intro 7905
intro 7906
mp 1383 7904 7907
intro 7908
dne 7909
mp 608 7898 7910
mp 1319 7911 2307
mp 7852 7863 7912
mp 7795 7844 7913
spec 1377 1 2307
spec 1376 17 7915
mp 289 2307 2307
intro 7917
intro 7918
mp 1386 2307 7919
intro 7920
dne 7921
mp 289 7916 7922
mp 7787 7914 7923
mp 7777 7779 7924
mp 398 2307 7925
mp 608 2307 7910
imp 285 289
imp 483 7928
all 7929
imp 7930 89
imp 7867 7931
imp 7932 89
imp 7933 89
imp 5807 7934
mp 7933 2307 2307
intro 7936
intro 7937
mp 7935 2307 7938
intro 7939
dne 7940
mp 7930 2307 2307
intro 7942
intro 7943
mp 7932 7941 7944
intro 7945
dne 7946
spec 7929 1 7947
+ 479 69
= 7949 7770
imp 7950 89
all 7951
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
spec 1306 127 7778
= 7949 7788
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
+ 281 163
= 7965 7797
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
= 7965 7806
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
all 7977
imp 7978 89
imp 7813 7979
imp 7972 7980
+ 629 1342
= 7982 1354
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
= 7982 1345
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 1352 7996
imp 7989 7997
all 7998
spec 1339 127 7841
spec 7999 17 8000
spec 7981 0 8001
+ 479 70
= 7780 8003
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
spec 7860 127 7862
= 70 281
imp 8012 89
all 8013
imp 8014 89
= 6748 7884
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 8022 7813
imp 8015 8023
= 368 629
imp 8025 89
all 8026
imp 8027 89
+ 127 6768
+ 17 4044
= 8029 8030
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 8037 1352
imp 8028 8038
all 8039
spec 1373 142 7895
spec 8040 17 8041
spec 8024 127 8042
mp 483 8043 2307
+ 142 3393
= 7868 8045
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
all 8050
imp 8051 89
+ 281 6747
= 8053 7884
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
+ 17 6747
+ 281 3417
= 8061 8062
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
imp 8060 8069
+ 17 6768
= 8071 6770
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 8037 8078
all 8079
spec 1364 142 2307
spec 8080 127 8081
spec 8070 17 8082
mp 8052 8083 2307
mp 6744 8044 8084
mp 8010 8011 8085
mp 7964 8002 8086
mp 289 7916 2307
mp 7787 8087 8088
mp 7956 7957 8089
mp 608 7948 8090
mp 483 8091 2307
intro 8092
intro 8093
gen 8094
mp 1389 7927 8095
intro 8096
mp 1392 7926 8097
intro 8098
intro 8099
intro 8100
gen 8101
gen 8102
gen 8103
gen 8104
mp 1401 7768 8105
intro 8106
+ 0 1344
= 1343 8108
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
+ 17 6899
= 8116 1298
imp 8117 89
all 8118
imp 8119 89
spec 8113 0 2307
+ 5 3579
= 8122 7770
spec 8118 1 2307
= 8116 1
+ 0 163
= 1 8126
= 8126 1
+ 0 2297
spec 3 2297 2307
= 8126 2
refl 7770
law 8132
subst 8131 70 2297 2315 8133
subst 8128 8129 2297 8130 8134
subst 8127 7770 2297 8135 8133
subst 3572 2297 7770 8136 2315
subst 1454 70 7770 8137 3588
add0 5
law 8139
= 8116 25
refl 8122
law 8142
subst 8141 3579 0 3581 8143
subst 8125 2887 5 8140 8144
subst 8125 5 7770 8138 8145
mp 8123 8124 8146
intro 8147
mp 8120 8121 8148
intro 8149
mp 8115 2307 8150
intro 8151
gen 8152
mp 1166 2307 8153
intro 8154
dne 8155
intro 8156
gen 8157
gen 8158
mp 1378 8107 8159
intro 8160
+ 127 3393
= 6736 8162
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
all 8167
imp 8168 89
+ 142 3417
= 6748 8170
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
+ 281 6768
+ 479 4044
= 8178 8179
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
* 629 463
+ 479 8187
= 8188 8170
imp 8189 89
all 8190
imp 8191 89
spec 8184 69 2307
* 281 69
+ 142 8194
* 281 70
+ 127 8196
= 8195 8197
spec 8190 70 2307
= 8188 1
* 5584 5
+ 142 8201
* 629 127
* 8203 17
+ 479 8204
= 8205 1
+ 479 5584
= 8207 1
= 6736 1
+ 127 6022
* 8203 5
+ 142 8211
= 8212 1
* 17 281
* 1 8214
+ 8215 127
* 629 163
+ 142 8217
= 1 8218
= 8218 1
+ 127 8215
= 143 7543
spec 15 127 2307
spec 8222 8215 8223
= 8218 143
= 8217 1
* 281 2297
* 629 2303
= 8228 1
* 1 5584
* 5 8203
= 8231 59
spec 4062 17 4063
refl 8230
law 8234
subst 8232 5584 8214 8233 8235
* 1 281
* 8237 17
* 5 629
* 8239 1
* 5 3417
= 8240 8241
spec 85 281 6301
spec 8242 17 8243
* 3393 17
* 6747 127
= 8246 2312
spec 4062 1 4063
refl 8245
law 8249
subst 8247 3393 8237 8248 8250
= 1 8246
* 6747 1
* 629 59
= 8253 8254
* 6768 1
* 800 59
= 8256 8257
all 8258
spec 86 281 2307
spec 8259 1 8260
spec 8255 17 8261
subst 8252 8245 8227 8262 8250
subst 8229 8245 8238 8251 8263
subst 8229 8238 8230 8244 8264
subst 8229 8230 8215 8236 8265
= 8217 3417
refl 8196
law 8268
subst 8267 70 2297 2315 8269
subst 8226 8227 8215 8266 8270
refl 8197
law 8272
subst 8225 8196 8215 8271 8273
subst 8220 8221 8216 8224 8274
subst 8219 8197 8216 8275 8273
= 8212 143
= 8211 1
* 8214 1
* 127 629
* 8280 5
= 8281 1
* 17 8237
* 127 8239
= 8284 1
* 2297 281
spec 6330 281 6331
* 70 281
* 163 629
= 8289 4061
refl 8288
law 8291
subst 8290 70 2297 2315 8292
= 1 8289
spec 6201 281 6341
subst 8294 8288 8283 8295 8292
subst 8285 8288 8286 8293 8296
subst 8285 8286 8215 8287 8297
* 17 3393
* 127 6747
= 8300 368
refl 8299
law 8302
subst 8301 3393 8237 8248 8303
* 8280 1
* 127 3417
= 8305 8306
spec 6339 281 6340
spec 8307 1 8308
subst 8282 8299 8283 8304 8309
subst 8282 8283 8215 8298 8310
= 8211 64
refl 6022
law 8313
subst 8312 5584 8214 8233 8314
subst 8278 8279 8215 8311 8315
refl 8210
law 8317
subst 8277 6022 8215 8316 8318
subst 8213 8221 8216 8224 8319
subst 8213 8216 8197 8276 8320
+ 142 64
= 6736 8322
= 1 8203
refl 5584
law 8325
subst 8324 5584 479 2307 8326
refl 1312
law 8328
subst 8323 479 5584 8327 8329
subst 8209 8210 8197 8321 8330
subst 8208 1312 8197 8331 2307
+ 479 2297
= 8205 8333
refl 8202
law 8335
subst 8334 5584 479 2307 8336
subst 8206 1310 8197 8332 8337
* 5 8214
+ 8339 142
= 1 8205
+ 142 8339
= 3347 7546
spec 15 142 2307
spec 8343 8339 8344
= 8205 3347
= 8204 1
* 8214 5
* 8280 17
= 8349 1
* 5 281
* 17 8351
* 17 629
* 127 8353
= 8354 1
* 5554 281
= 6323 6346
spec 6202 17 6203
spec 8357 281 8358
* 69 281
* 463 629
= 8361 4061
refl 8360
law 8363
subst 8362 69 5554 5558 8364
= 1 8361
= 1533 6278
spec 6339 5 6340
spec 8367 281 8368
subst 8366 8360 8352 8369 8364
subst 8355 8360 8356 8365 8370
subst 8355 8356 8339 8359 8371
* 17 6023
* 629 17
* 127 8374
= 8375 368
spec 4062 5 4063
refl 8373
law 8378
subst 8376 6023 8351 8377 8379
spec 8307 5 8308
subst 8350 8373 8352 8380 8381
subst 8350 8352 8339 8372 8382
= 8204 2297
refl 8201
law 8385
subst 8384 5584 8214 8233 8386
subst 8347 8348 8339 8383 8387
subst 8346 8201 8339 8388 8336
subst 8206 8342 8340 8345 8389
subst 8341 8202 8340 8390 8336
= 8188 3347
= 8187 1
* 281 5554
* 629 1575
= 8395 1
* 5 5584
* 17 8203
= 8398 70
refl 8397
law 8400
subst 8399 5584 8214 8233 8401
* 8351 17
* 8353 1
* 17 3417
= 8404 8405
spec 6202 281 6203
spec 8406 17 8407
* 6023 17
* 8374 127
= 8410 2312
refl 8409
law 8412
subst 8411 6023 8351 8377 8413
= 1 8410
* 8374 1
* 629 70
= 8416 8417
spec 8259 5 8260
spec 8418 17 8419
subst 8415 8409 8394 8420 8413
subst 8396 8409 8403 8414 8421
subst 8396 8403 8397 8408 8422
subst 8396 8397 8339 8402 8423
= 8187 3417
refl 8194
law 8426
subst 8425 69 5554 5558 8427
subst 8393 8394 8339 8424 8428
refl 8195
law 8430
subst 8392 8194 8339 8429 8431
subst 8200 8342 8340 8345 8432
subst 8200 8340 8202 8391 8433
subst 8200 8202 8197 8338 8434
mp 8198 8199 8435
intro 8436
mp 8192 8193 8437
intro 8438
mp 8186 2307 8439
intro 8440
gen 8441
mp 1315 2307 8442
intro 8443
dne 8444
mp 8177 2307 8445
intro 8446
gen 8447
mp 1318 2307 8448
intro 8449
dne 8450
mp 8169 2307 8451
intro 8452
gen 8453
mp 1368 2307 8454
intro 8455
dne 8456
intro 8457
intro 8458
gen 8459
gen 8460
gen 8461
gen 8462
mp 1375 8161 8463
intro 8464
spec 6742 1 2307
= 1345 1343
spec 6730 5 2307
+ 142 6015
= 1 8469
refl 1343
law 8471
subst 8470 1343 1345 2307 8472
mp 8467 8468 8473
intro 8474
mp 6732 8466 8475
intro 8476
mp 6744 2307 8477
intro 8478
gen 8479
mp 1348 2307 8480
intro 8481
dne 8482
mp 6735 2307 8483
intro 8484
gen 8485
mp 1351 2307 8486
intro 8487
dne 8488
intro 8489
gen 8490
gen 8491
gen 8492
mp 1365 8465 8493
intro 8494
= 7868 8162
imp 8496 89
all 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
= 8053 8170
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
+ 629 6768
= 8510 8179
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
* 833 5
+ 800 8518
+ 281 4969
= 8519 8520
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
* 800 148
+ 629 8528
= 8529 8179
imp 8530 89
all 8531
imp 8532 89
spec 8525 150 2307
* 629 150
+ 281 8535
* 629 25
+ 142 8537
= 8536 8538
spec 8531 25 2307
= 8529 1
+ 281 8203
+ 8542 6747
* 800 142
+ 629 8544
* 800 17
+ 8545 8546
= 8547 1
+ 479 8374
+ 8549 6747
+ 281 7236
+ 8551 8546
= 8552 1
+ 6748 8374
+ 281 8546
+ 8555 7236
= 8556 1
+ 8170 8374
+ 479 6768
+ 8559 7236
= 8560 1
+ 8353 142
+ 4061 8562
* 800 150
+ 479 8564
= 1 8565
= 8565 1
+ 4061 8353
+ 142 8568
* 5 800
* 127 800
+ 8570 8571
+ 479 8572
= 8573 1
+ 142 8353
+ 4061 8575
+ 479 8571
+ 8570 8577
+ 8570 1
= 8578 8579
spec 8343 8353 8344
refl 8576
law 8582
subst 8580 8575 8562 8581 8583
+ 479 8579
+ 8570 3347
= 8585 8586
+ 281 8
+ 5 3360
= 8588 8589
all 8590
spec 34 142 2307
spec 8591 4061 8592
spec 8587 8353 8593
subst 8574 8576 8563 8584 8594
= 8565 3347
= 8564 1
* 629 42
+ 5 127
* 800 8599
= 8600 1
+ 3417 8374
+ 6768 7236
= 8603 1
+ 4061 8374
+ 8570 7236
= 8606 8579
* 1 800
= 4044 8608
spec 66 629 2307
spec 8609 17 8610
refl 8605
law 8612
subst 8607 8374 8353 8611 8613
+ 1 7236
= 8603 8615
spec 8609 1 8610
refl 8602
law 8618
subst 8616 3417 4061 8617 8619
subst 8604 8605 8568 8614 8620
* 800 8
+ 6768 4044
= 8622 8623
* 833 8
+ 8518 4969
= 8625 8626
all 8627
spec 74 629 2307
spec 8628 1 8629
spec 8624 17 8630
subst 8601 8602 8568 8621 8631
= 8564 4044
= 128 4685
spec 15 17 2307
spec 8634 1 8635
refl 8537
law 8637
subst 8633 25 42 8636 8638
subst 8597 8598 8568 8632 8639
refl 8538
law 8641
subst 8596 8537 8568 8640 8642
subst 8567 8569 8563 8595 8643
subst 8566 8538 8563 8644 8642
+ 4061 142
+ 8646 8353
+ 8570 479
+ 8648 8571
= 8649 1
+ 8648 1
= 8651 8586
* 17 833
+ 8653 5
+ 8654 1
+ 8653 8
= 8655 8656
all 8657
spec 23 4061 2307
spec 8658 142 8659
spec 8652 8353 8660
subst 8650 8576 8563 8584 8661
+ 8646 8374
+ 8648 7236
= 8664 8651
refl 8663
law 8666
subst 8665 8374 8353 8611 8667
= 8560 8615
= 8559 1
+ 142 4061
spec 8343 4061 8344
= 8559 3347
refl 8170
law 8674
subst 8673 3417 4061 8617 8675
subst 8670 8671 8646 8672 8676
refl 8558
law 8678
subst 8669 8170 8646 8677 8679
subst 8561 8663 8647 8668 8680
subst 8561 8647 8563 8662 8681
subst 8561 8563 8538 8645 8682
= 8556 8615
refl 8554
law 8685
subst 8684 6748 8170 2307 8686
subst 8557 8558 8538 8683 8687
+ 8353 479
+ 8239 8689
= 1 8556
+ 8239 479
+ 8692 8353
* 17 800
+ 8694 281
+ 8695 8571
= 8696 1
+ 479 8353
+ 8239 8698
+ 281 8571
+ 8694 8700
+ 8694 1
= 8701 8702
+ 1 281
= 3360 8704
spec 15 479 2307
spec 8705 8353 8706
refl 8699
law 8708
subst 8703 8698 8689 8707 8709
+ 8695 1
+ 8694 3360
= 8711 8712
* 127 833
+ 8714 5
+ 8715 1
+ 8714 8
= 8716 8717
all 8718
spec 23 8239 2307
spec 8719 479 8720
spec 8713 8353 8721
subst 8697 8699 8690 8710 8722
+ 8692 8374
+ 8695 7236
= 8725 8711
refl 8724
law 8727
subst 8726 8374 8353 8611 8728
= 8555 1
+ 479 8239
spec 8705 8239 8706
= 8555 3360
spec 8609 5 8610
refl 6748
law 8735
subst 8733 6747 8239 8734 8736
subst 8730 8731 8692 8732 8737
subst 8684 6748 8692 8738 8686
subst 8557 8724 8693 8729 8739
subst 8557 8693 8690 8723 8740
subst 8691 8554 8690 8741 8686
+ 8689 8239
+ 8571 281
+ 8744 8694
= 8745 1
+ 8353 8692
+ 8571 8702
+ 8571 1
+ 8694 8749
= 8748 8750
* 142 833
+ 8752 8
+ 8752 1
+ 5 8754
= 8753 8755
all 8756
spec 34 8353 2307
spec 8757 8239 8758
spec 8751 479 8759
+ 8353 8731
+ 281 8694
+ 8571 8762
= 8763 8749
refl 8761
law 8765
subst 8764 8731 8692 8732 8766
+ 8744 1
+ 8571 3360
= 8768 8769
+ 8752 5
+ 8771 1
= 8772 8753
all 8773
spec 23 8353 2307
spec 8774 479 8775
spec 8770 8239 8776
subst 8746 8761 8747 8767 8777
subst 8746 8747 8690 8760 8778
+ 8689 6747
+ 8744 8546
= 8781 8768
refl 8780
law 8783
subst 8782 6747 8239 8734 8784
+ 1 8546
= 8552 8786
= 8551 1
= 8551 3360
refl 8549
law 8790
subst 8789 8374 8353 8611 8791
subst 8788 8698 8689 8707 8792
refl 8550
law 8794
subst 8787 8549 8689 8793 8795
subst 8553 8780 8743 8785 8796
subst 8553 8743 8690 8779 8797
subst 8553 8690 8554 8742 8798
subst 8553 8554 8538 8688 8799
= 8547 8786
refl 8543
law 8802
subst 8801 8542 8549 2307 8803
subst 8548 8550 8538 8800 8804
+ 8280 281
+ 8239 8806
= 1 8547
+ 8806 8239
* 142 800
+ 8810 629
+ 8811 8694
= 8812 1
+ 8239 281
+ 8280 8814
+ 8810 8702
+ 8810 1
+ 8694 8817
= 8816 8818
* 479 833
+ 8820 8
+ 8820 1
+ 5 8822
= 8821 8823
all 8824
spec 34 8280 2307
spec 8825 8239 8826
spec 8819 281 8827
+ 281 8239
+ 8280 8829
+ 629 8694
+ 8810 8831
= 8832 8817
+ 629 1
+ 1 629
= 8834 8835
spec 15 281 2307
spec 8836 8239 8837
refl 8830
law 8839
subst 8833 8829 8814 8838 8840
+ 8811 1
+ 8810 8834
= 8842 8843
+ 8820 5
+ 8845 1
= 8846 8821
all 8847
spec 23 8280 2307
spec 8848 281 8849
spec 8844 8239 8850
subst 8813 8830 8815 8841 8851
subst 8813 8815 8807 8828 8852
+ 8806 6747
+ 8811 8546
= 8855 8842
refl 8854
law 8857
subst 8856 6747 8239 8734 8858
= 8545 1
+ 281 8280
spec 8836 8280 8837
= 8545 8834
spec 8609 127 8610
refl 8542
law 8865
subst 8863 8203 8280 8864 8866
subst 8860 8861 8806 8862 8867
subst 8801 8542 8806 8868 8803
subst 8548 8854 8809 8859 8869
subst 8548 8809 8807 8853 8870
subst 8808 8543 8807 8871 8803
+ 8239 8280
+ 281 8873
+ 8694 8810
+ 629 8875
= 8876 1
+ 8239 8861
+ 629 8810
+ 8694 8879
= 8880 8702
refl 8878
law 8882
subst 8881 8861 8806 8862 8883
+ 629 8702
+ 8694 8834
= 8885 8886
+ 800 8
+ 800 1
+ 5 8889
= 8888 8890
all 8891
spec 34 281 2307
spec 8892 8239 8893
spec 8887 8280 8894
subst 8877 8878 8807 8884 8895
= 8529 8834
= 8528 1
* 629 8599
+ 17 142
* 800 8900
= 8901 1
+ 6747 8203
+ 8546 8544
= 8904 1
+ 8239 8203
+ 8694 8544
= 8907 8702
refl 8906
law 8909
subst 8908 8203 8280 8864 8910
+ 1 8544
= 8904 8912
refl 8903
law 8914
subst 8913 6747 8239 8734 8915
subst 8905 8906 8873 8911 8916
* 800 25
+ 8546 4044
= 8918 8919
spec 8628 5 8629
spec 8920 127 8921
subst 8902 8903 8873 8917 8922
= 8528 4044
spec 8222 5 8223
refl 8535
law 8926
subst 8924 150 8599 8925 8927
subst 8898 8899 8873 8923 8928
refl 8536
law 8930
subst 8897 8535 8873 8929 8931
subst 8541 8874 8807 8896 8932
subst 8541 8807 8543 8872 8933
subst 8541 8543 8538 8805 8934
mp 8539 8540 8935
intro 8936
mp 8533 8534 8937
intro 8938
mp 8527 2307 8939
intro 8940
gen 8941
mp 8173 2307 8942
intro 8943
dne 8944
mp 8517 2307 8945
intro 8946
gen 8947
mp 8176 2307 8948
intro 8949
dne 8950
mp 8509 2307 8951
intro 8952
gen 8953
mp 1315 2307 8954
intro 8955
dne 8956
mp 8502 2307 8957
intro 8958
gen 8959
mp 1318 2307 8960
intro 8961
dne 8962
intro 8963
intro 8964
gen 8965
gen 8966
gen 8967
gen 8968
mp 1341 8495 8969
intro 8970
+ 127 161
= 1344 8972
imp 8973 89
all 8974
imp 8975 89
= 1344 161
imp 8977 89
all 8978
imp 8979 89
+ 142 5
= 1311 8981
imp 8982 89
all 8983
imp 8984 89
= 1311 142
imp 8986 89
all 8987
imp 8988 89
imp 8985 8989
imp 5959 8990
= 3393 18
imp 8992 89
all 8993
imp 8994 89
= 3393 17
imp 8996 89
all 8997
imp 8998 89
imp 8995 8999
imp 3397 9000
all 9001
spec 1295 127 2307
spec 9002 17 9003
spec 8991 163 9004
= 163 163
spec 8978 5 2307
refl 163
law 9008
mp 9006 9007 9009
intro 9010
mp 8980 9005 9011
= 368 1297
spec 8974 1 2307
= 1342 1
= 1 8972
refl 1297
law 9017
subst 9016 1297 1298 2307 9018
+ 0 1342
= 1 9020
= 9020 1
+ 0 2312
spec 3 2312 2307
= 9020 2
refl 1298
law 9026
subst 9025 368 2312 6307 9027
subst 9022 9023 2312 9024 9028
subst 9021 1298 2312 9029 9027
subst 9015 2312 1298 9030 6307
subst 9015 1298 1297 9019 9031
mp 9013 9014 9032
intro 9033
mp 8976 9012 9034
mp 1369 2307 9035
intro 9036
gen 9037
mp 1301 2307 9038
intro 9039
dne 9040
mp 372 2307 9041
intro 9042
gen 9043
mp 1304 2307 9044
intro 9045
dne 9046
intro 9047
gen 9048
gen 9049
mp 1308 8971 9050
intro 9051
= 368 3758
imp 9053 89
all 9054
imp 9055 89
= 1344 18
imp 9057 89
all 9058
imp 9059 89
imp 9060 5953
imp 5547 9061
= 1311 18
imp 9063 89
all 9064
imp 9065 89
imp 9066 5959
imp 2526 9067
all 9068
spec 1290 17 2307
spec 9069 1 9070
spec 9062 5 9071
mp 1171 9072 2307
subst 5953 8 13 5255 2307
mp 9056 9073 9074
intro 9075
intro 9076
gen 9077
gen 9078
gen 9079
mp 1296 9052 9080
intro 9081
= 1344 4684
imp 9083 89
all 9084
= 1311 127
imp 9086 89
all 9087
imp 9088 89
+ 1721 1
= 9090 142
imp 9091 89
all 9092
imp 9093 89
spec 102 142 2307
subst 3397 0 17 7750 9095
intro 9096
= 128 0
imp 9098 89
all 9099
imp 9100 89
spec 1195 17 2307
+ 3691 1
+ 0 142
= 9103 9104
imp 9105 89
all 9106
imp 9107 89
+ 8981 1
+ 0 5
= 9109 9110
imp 9111 89
all 9112
imp 9113 89
= 143 0
imp 9115 89
all 9116
imp 9117 89
imp 9114 9118
+ 586 1
= 9120 18
imp 9121 89
all 9122
imp 9123 89
imp 9124 3538
all 9125
spec 181 17 2307
spec 9126 0 9127
spec 9119 127 9128
= 9090 9104
imp 9130 89
all 9131
imp 9132 89
= 9103 1721
imp 9134 89
all 9135
imp 9136 89
+ 142 479
+ 9138 1
= 9139 3661
imp 9140 89
all 9141
imp 9142 89
+ 3661 1
= 9144 5
imp 9145 89
all 9146
imp 9147 89
= 9139 5
imp 9149 89
all 9150
imp 9151 89
imp 9148 9152
imp 9143 9153
+ 0 127
+ 479 281
+ 9156 1
= 9157 17
imp 9158 89
all 9159
imp 9160 89
= 9157 5
imp 9162 89
all 9163
imp 9164 89
imp 123 9165
imp 9161 9166
all 9167
+ 17 127
spec 140 9169 2307
spec 9168 4684 9170
spec 9154 9155 9171
= 9169 4684
= 3691 1
imp 9174 9152
spec 125 9169 2307
spec 9175 4684 9176
= 1 1721
spec 8222 17 8223
refl 4684
law 9180
subst 9178 4684 9169 9179 9181
mp 9173 9177 9182
mp 9137 9172 9183
= 143 9104
imp 9185 89
all 9186
imp 9187 89
= 9144 479
imp 9189 89
all 9190
imp 9191 89
imp 3542 9148
imp 9192 9193
+ 4582 1
= 9195 17
imp 9196 89
all 9197
imp 9198 89
= 9195 5
imp 9200 89
all 9201
imp 9202 89
imp 123 9203
imp 9199 9204
all 9205
spec 140 4684 2307
spec 9206 127 9207
spec 9194 9155 9208
mp 9094 9209 2307
= 127 9155
= 142 1
imp 9212 3542
spec 125 127 2307
spec 9213 9155 9214
= 1 9104
spec 3 127 2307
refl 9155
law 9218
subst 9216 9155 127 9217 9219
mp 9211 9215 9220
mp 9188 9210 9221
mp 9133 9184 9222
mp 9108 9129 9223
mp 9101 9102 9224
mp 1221 9097 9225
intro 9226
= 7172 142
imp 9228 89
all 9229
imp 9230 89
= 9090 1309
imp 9232 89
all 9233
imp 9234 89
= 9144 5584
imp 9236 89
all 9237
imp 9238 89
+ 5584 1
= 9240 5
imp 9241 89
all 9242
imp 9243 89
imp 9244 9148
imp 9239 9245
spec 9206 1344 9207
spec 9246 127 9247
= 4684 1344
= 1721 1
imp 9250 9148
spec 125 4684 2307
spec 9251 1344 9252
= 1 1309
refl 1344
law 9255
subst 9254 1344 4684 2307 9256
mp 9249 9253 9257
mp 9235 9248 9258
= 6958 142
imp 9260 89
all 9261
imp 9262 89
= 7172 6015
imp 9264 89
all 9265
imp 9266 89
* 281 127
= 9240 9268
imp 9269 89
all 9270
imp 9271 89
+ 9268 1
= 9273 5
imp 9274 89
all 9275
imp 9276 89
imp 9277 9244
imp 9272 9278
+ 8203 1
= 9280 17
imp 9281 89
all 9282
imp 9283 89
= 9280 5
imp 9285 89
all 9286
imp 9287 89
imp 123 9288
imp 9284 9289
all 9290
spec 140 1344 2307
spec 9291 1342 9292
spec 9279 127 9293
= 3347 479
imp 9295 89
all 9296
imp 9297 89
= 3360 281
imp 9299 89
all 9300
imp 9301 89
= 9240 6023
imp 9303 89
all 9304
imp 9305 89
imp 123 9306
imp 9302 9307
= 8834 629
imp 9309 89
all 9310
imp 9311 89
+ 8374 1
= 9313 6747
imp 9314 89
all 9315
imp 9316 89
imp 123 9317
imp 9312 9318
all 9319
= 8889 127
imp 9321 89
all 9322
imp 9323 89
+ 8546 1
= 9325 163
imp 9326 89
all 9327
imp 9328 89
imp 123 9329
imp 9324 9330
all 9331
all 9332
spec 172 142 2307
spec 9333 142 9334
spec 9320 1 9335
spec 9308 5 9336
spec 107 142 2307
mp 9298 9337 9338
imp 402 394
spec 221 5 2307
spec 9340 1 9341
mp 215 9342 2307
mp 219 9339 9343
mp 9267 9294 9344
= 1342 127
= 6015 1
imp 9347 9277
spec 125 1342 2307
spec 9348 127 9349
mp 9346 9350 2307
mp 9263 9345 9351
mp 9231 9259 9352
mp 9094 9227 9353
mp 9089 2307 9354
intro 9355
= 3393 142
imp 9357 89
all 9358
imp 9359 89
spec 9358 1 2307
= 6728 1721
+ 1 6023
= 9363 7543
= 6023 142
imp 9364 9365
+ 1 8374
= 9367 13
= 8374 5
imp 9368 9369
all 9370
spec 46 1311 2307
spec 9371 127 9372
spec 9366 142 9373
= 7868 1
+ 6015 1311
+ 9268 6023
= 9377 1
* 479 25
* 281 150
= 9380 1
= 9380 3393
refl 9379
law 9383
subst 9382 25 5 2307 9384
subst 9381 1309 1721 2307 9385
= 1 9380
* 281 128
+ 9268 3393
= 9388 9389
* 629 8
+ 6747 3417
= 9391 9392
all 9393
spec 74 479 2307
spec 9394 17 9395
spec 9390 1 9396
subst 9387 9379 9376 9397 9384
subst 9378 9379 1721 9386 9398
= 7868 9363
= 1 9268
refl 6015
law 9402
subst 9401 6015 142 2307 9403
refl 6728
law 9405
subst 9400 142 6015 9404 9406
subst 9375 9376 1721 9399 9407
mp 9362 9374 9408
mp 9086 9361 9409
intro 9410
mp 9360 2307 9411
intro 9412
gen 9413
mp 122 2307 9414
intro 9415
dne 9416
mp 9089 2307 9417
intro 9418
mp 215 9356 9419
intro 9420
dne 9421
mp 9089 2307 9422
intro 9423
gen 9424
mp 9085 2307 9425
intro 9426
dne 9427
mp 5547 2307 9428
intro 9429
gen 9430
mp 371 2307 9431
intro 9432
dne 9433
intro 9434
intro 9435
gen 9436
gen 9437
gen 9438
mp 1291 9082 9439
intro 9440
mp 1266 2307 2307
intro 9442
intro 9443
mp 1268 2307 9444
intro 9445
dne 9446
mp 398 2307 2307
intro 9448
intro 9449
mp 1265 9447 9450
intro 9451
dne 9452
mp 398 2307 9453
mp 1268 2307 7919
intro 9455
dne 9456
mp 289 2307 9457
imp 608 289
imp 483 9459
all 9460
imp 9461 89
imp 5604 9462
imp 9463 89
imp 9464 89
imp 5807 9465
mp 9464 2307 2307
intro 9467
intro 9468
mp 9466 2307 9469
intro 9470
dne 9471
mp 9461 2307 2307
intro 9473
intro 9474
mp 9463 9472 9475
intro 9476
dne 9477
spec 9460 1 9478
mp 608 9479 2307
mp 289 9480 2307
intro 9481
intro 9482
gen 9483
mp 1272 9458 9484
intro 9485
mp 1275 9454 9486
intro 9487
intro 9488
gen 9489
gen 9490
gen 9491
mp 1282 9441 9492
intro 9493
imp 1235 89
all 9495
imp 9496 89
imp 6950 89
all 9498
imp 9499 89
spec 9498 1 2307
imp 1411 6950
imp 1452 6981
all 9503
imp 7075 7008
all 9505
all 9506
spec 1239 127 2307
spec 9507 17 9508
spec 9504 5 9509
spec 9502 1 9510
mp 1211 9511 2307
mp 1235 9501 9512
intro 9513
mp 9500 2307 9514
intro 9515
gen 9516
mp 1213 2307 9517
intro 9518
dne 9519
mp 9497 2307 9520
intro 9521
gen 9522
mp 1216 7650 9523
intro 9524
dne 9525
mp 1258 2307 9526
intro 9527
= 5 5
imp 206 9529
+ 59 17
= 9531 17
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
imp 201 9536
imp 9537 89
imp 359 9538
imp 9539 89
imp 9530 9540
imp 9541 89
spec 1256 5 2307
intro 6129
mp 9530 2307 9544
mp 9539 9545 7719
intro 9546
mp 9542 9543 9547
intro 9548
mp 1258 2307 9549
intro 9550
mp 207 9528 9551
intro 9552
dne 9553
gen 9554
gen 9555
mp 1260 9494 9556
intro 9557
mp 1223 2307 7754
mp 534 2307 7747
spec 1226 5 2307
mp 1210 2307 7090
intro 9562
dne 9563
mp 1208 9561 9564
intro 9565
mp 1228 9560 9566
intro 9567
intro 9568
mp 1232 9559 9569
intro 9570
intro 9571
gen 9572
gen 9573
gen 9574
gen 9575
mp 1240 9558 9576
intro 9577
spec 452 1 2307
mp 359 9579 2307
imp 6860 89
all 9581
imp 9582 89
imp 6873 89
all 9584
imp 9585 89
subst 1242 5 208 2307 6129
= 7 183
imp 9588 89
all 9589
imp 9590 89
+ 7450 5
= 9592 142
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
imp 9591 9597
imp 9598 89
imp 9599 89
all 9600
spec 430 1 2307
spec 429 17 9602
+ 7461 1
= 9604 479
imp 9605 89
imp 6501 9606
imp 9607 89
imp 9608 89
all 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
= 7 673
imp 9615 89
all 9616
imp 9617 89
+ 678 1
= 9619 281
imp 9620 89
imp 9618 9621
imp 9622 89
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
all 9627
imp 9628 89
spec 9627 1 2307
imp 696 9594
imp 9631 89
spec 9609 5 2307
mp 696 2307 2307
mp 9593 9634 2307
intro 9635
mp 9632 9633 9636
intro 9637
mp 9611 9630 9638
intro 9639
mp 9629 2307 9640
intro 9641
gen 9642
mp 9595 2307 9643
intro 9644
dne 9645
intro 9646
mp 9596 2307 2307
intro 9648
intro 9649
mp 9598 2307 9650
intro 9651
dne 9652
mp 9596 9647 9653
intro 9654
mp 9591 2307 2307
intro 9656
intro 9657
mp 9598 2307 9658
intro 9659
dne 9660
mp 9591 9655 9661
intro 9662
mp 9599 9663 2307
mp 9614 2307 9664
intro 9665
gen 9666
mp 9601 9603 9667
intro 9668
dne 9669
subst 9586 208 5 9587 9670
mp 9583 2307 9671
intro 9672
gen 9673
mp 211 9580 9674
intro 9675
dne 9676
intro 9677
gen 9678
gen 9679
mp 1220 9578 9680
intro 9681
mp 102 2307 6136
spec 92 1 2307
mp 92 2307 9684
intro 2307
intro 9686
gen 9687
mp 1199 9685 9688
intro 9689
mp 1202 9683 9690
intro 9691
gen 9692
mp 1206 9682 9693
intro 9694
spec 229 1 2307
spec 228 0 9696
mp 1194 9697 2307
mp 112 9698 3562
intro 9699
gen 9700
mp 1196 9695 9701
intro 9702
intro 5832
intro 9704
gen 9705
intro 9706
gen 9707
gen 9708
mp 1191 9703 9709
intro 9710
imp 5959 1167
imp 7867 9712
spec 1175 1 2307
spec 1174 127 9714
spec 9713 17 9715
mp 608 9716 2307
mp 1369 9717 2307
mp 289 5568 9718
mp 398 9719 2307
intro 9720
intro 9721
gen 9722
intro 9723
intro 9724
gen 9725
gen 9726
gen 9727
mp 1186 9711 9728
intro 9729
= 6312 17
spec 9087 59 2307
* 479 69
= 9733 1
* 6015 5
= 9735 1
= 9735 64
refl 6062
law 9738
subst 9737 1342 127 2307 9739
subst 9736 368 17 2307 9740
= 1 9735
* 479 70
= 6016 9743
* 6023 1
* 281 59
= 9745 9746
all 9747
spec 86 142 2307
spec 9748 5 9749
spec 9744 1 9750
subst 9742 6062 6312 9751 9739
subst 9734 6062 17 9741 9752
mp 9731 9732 9753
intro 9754
mp 9089 2307 9755
intro 9756
gen 9757
mp 371 2307 9758
intro 9759
dne 9760
mp 5547 2307 9761
intro 9762
gen 9763
mp 371 2307 9764
intro 9765
dne 9766
intro 9767
intro 9768
gen 9769
gen 9770
gen 9771
mp 1176 9730 9772
intro 9773
= 3371 1125
imp 9775 89
all 9776
imp 9777 89
+ 1130 671
= 17 9779
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
imp 9778 9784
imp 9785 89
imp 9786 89
imp 1122 9787
imp 9788 89
imp 9789 89
imp 261 9790
imp 9791 89
imp 9792 89
all 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 1972 1958
imp 9799 89
imp 9800 89
imp 261 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 2073 119
imp 9809 9810
= 672 2741
imp 9812 89
all 9813
imp 9814 89
+ 2746 142
= 17 9816
imp 9817 89
all 9818
imp 9819 89
imp 9820 89
imp 9815 9821
imp 9822 89
imp 9823 89
imp 2739 9824
imp 9825 89
imp 9826 89
imp 261 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
imp 2766 119
imp 9835 9836
all 9837
imp 3215 1097
imp 9839 89
imp 9840 89
imp 261 9841
imp 9842 89
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
all 9847
imp 9848 89
imp 3226 119
imp 9849 9850
all 9851
all 9852
spec 1113 127 2307
spec 9853 183 9854
spec 9838 1 9855
spec 9811 6 9856
mp 1150 9857 2307
= 775 1850
imp 9859 89
all 9860
imp 9861 89
+ 1855 127
= 17 9863
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
imp 9862 9868
imp 9869 89
imp 9870 89
imp 1905 9871
imp 9872 89
imp 9873 89
imp 261 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 285 5573
all 9883
= 941 1944
imp 9885 89
all 9886
imp 9887 89
+ 1949 413
= 17 9889
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
imp 9888 9894
imp 9895 89
imp 9896 89
imp 1972 9897
imp 9898 89
imp 9899 89
imp 261 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
all 9906
imp 9907 89
imp 9884 9908
imp 9882 9909
imp 793 2736
all 9911
all 9912
imp 9913 884
imp 9914 89
imp 9915 89
imp 261 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
imp 903 2736
all 9925
all 9926
imp 9927 954
imp 9928 89
imp 9929 89
imp 261 9930
imp 9931 89
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
imp 981 9938
imp 9924 9939
all 9940
spec 969 127 2307
spec 9941 17 9942
spec 9910 5 9943
mp 1108 9944 2307
mp 1068 9945 2307
mp 9798 9858 9946
intro 9947
mp 1152 2307 9948
= 672 1125
imp 9950 89
all 9951
imp 9952 89
+ 1130 142
= 17 9954
imp 9955 89
all 9956
imp 9957 89
imp 9958 89
imp 9953 9959
imp 9960 89
imp 9961 89
imp 1122 9962
imp 9963 89
imp 9964 89
imp 261 9965
imp 9966 89
imp 9967 89
all 9968
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
spec 9811 5 9856
mp 1150 9974 2307
imp 9884 89
imp 9976 2073
imp 9882 9977
imp 9927 923
imp 9979 89
imp 9980 89
imp 261 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 983 9989
imp 9924 9990
all 9991
spec 938 127 2307
spec 9992 17 9993
spec 9978 5 9994
mp 1108 9995 2307
mp 1070 9996 2307
mp 9973 9975 9997
intro 9998
mp 1154 9949 9999
intro 10000
intro 10001
intro 10002
gen 10003
gen 10004
gen 10005
gen 10006
mp 1163 9774 10007
intro 10008
imp 1150 119
imp 9973 10010
all 10011
all 10012
imp 1112 10013
all 10014
imp 265 880
all 10016
all 10017
= 672 248
imp 10019 89
all 10020
imp 10021 89
+ 253 142
= 17 10023
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
imp 10022 10028
imp 10029 89
imp 10030 89
imp 10018 10031
imp 10032 89
imp 10033 89
imp 261 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
imp 10018 1004
imp 10043 89
imp 10044 89
imp 261 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 10053 119
imp 10042 10054
all 10055
all 10056
ind 1112
imp 265 1035
all 10059
all 10060
imp 10061 1004
imp 10062 89
imp 10063 89
imp 261 10064
imp 10065 89
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
imp 10072 206
spec 1017 17 2307
spec 10073 1 10074
mp 10053 10075 2307
subst 1153 1 0 10076 7714
spec 10073 5 10074
mp 10042 10078 2307
subst 1454 0 1 10077 10079
intro 10080
intro 10081
gen 10082
gen 10083
mp 10057 10058 10084
imp 9884 3768
imp 9976 1454
imp 10087 89
imp 10086 10088
imp 10089 89
imp 10090 89
imp 9882 10091
imp 10092 89
imp 10093 89
all 10094
imp 3720 209
imp 3721 119
imp 10097 89
imp 10096 10098
imp 10099 89
imp 10100 89
imp 4552 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
imp 2073 10106
imp 871 1066
all 10108
imp 10109 209
imp 10109 89
imp 10111 119
imp 10112 89
imp 10110 10113
imp 10114 89
imp 10115 89
imp 3226 10116
imp 10117 89
imp 10118 89
all 10119
imp 10120 89
imp 9989 10121
all 10122
spec 1083 127 2307
spec 10123 17 10124
spec 10107 5 10125
mp 9973 10126 2307
imp 5008 89
imp 10128 89
imp 4552 10129
imp 10130 89
imp 10131 89
all 10132
imp 4109 209
imp 4110 119
imp 10135 89
imp 10134 10136
imp 10137 89
imp 10138 89
imp 4107 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 2766 10144
imp 903 3212
all 10146
all 10147
imp 10148 923
imp 10149 89
imp 10150 89
imp 261 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
all 10157
imp 10158 89
imp 1022 4125
all 10160
all 10161
imp 10162 1054
imp 10163 89
imp 10164 89
imp 261 10165
imp 10166 89
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
all 10171
imp 10172 89
imp 1026 1066
all 10174
imp 10175 209
imp 10175 89
imp 10177 119
imp 10178 89
imp 10176 10179
imp 10180 89
imp 10181 89
imp 10173 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
imp 10159 10187
all 10188
spec 1083 142 2307
spec 10189 127 10190
spec 10145 5 10191
mp 9809 10192 2307
= 127 17
mp 5008 2307 5135
intro 10195
dne 10196
mp 3721 10197 2307
subst 1222 17 1 10198 4076
= 672 3613
imp 10200 89
all 10201
imp 10202 89
+ 3618 142
= 17 10204
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
imp 10203 10209
imp 10210 89
imp 10211 89
imp 3690 10212
imp 10213 89
imp 10214 89
imp 261 10215
imp 10216 89
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
all 10221
imp 10222 89
= 3776 3809
imp 10224 89
all 10225
imp 10226 89
+ 3814 479
= 17 10228
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
imp 10227 10233
imp 10234 89
imp 10235 89
imp 4083 10236
imp 10237 89
imp 10238 89
imp 261 10239
imp 10240 89
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
imp 4107 1454
imp 10247 10248
imp 5439 119
imp 5048 10250
all 10251
spec 10252 5 2307
spec 10249 1 10253
mp 10223 10254 2307
mp 4552 10255 2307
subst 1454 1 17 10199 10256
imp 3720 4695
imp 3721 1453
imp 10259 89
imp 10258 10260
mp 10259 2307 2307
intro 10262
intro 10263
mp 10261 2307 10264
intro 10265
dne 10266
mp 3721 10267 2307
subst 9212 5 17 10257 10268
mp 10194 2307 10269
intro 10270
= 183 1
mp 5008 2307 5240
intro 10273
dne 10274
mp 3720 10275 2307
subst 1222 17 208 10276 4076
= 183 208
refl 6
law 10279
subst 10278 5 1 10256 10280
subst 10272 208 17 10277 10281
mp 10258 2307 2307
intro 10283
intro 10284
mp 10261 2307 10285
intro 10286
dne 10287
mp 3720 10288 2307
subst 9212 6 17 10282 10289
mp 10194 2307 10290
intro 10291
mp 3721 10271 10292
intro 10293
dne 10294
intro 10295
mp 10128 2307 2307
intro 10297
intro 10298
mp 10130 2307 10299
intro 10300
dne 10301
mp 10128 10296 10302
intro 10303
mp 4552 2307 2307
intro 10305
intro 10306
mp 10130 2307 10307
intro 10308
dne 10309
mp 4552 10304 10310
intro 10311
mp 10131 10312 2307
mp 10194 2307 10313
intro 10314
gen 10315
mp 10133 10193 10316
intro 10317
dne 10318
intro 10319
mp 10090 2307 2307
intro 10321
intro 10322
mp 10092 2307 10323
intro 10324
dne 10325
mp 10090 10320 10326
intro 10327
mp 9882 2307 2307
intro 10329
intro 10330
mp 10092 2307 10331
intro 10332
dne 10333
mp 9882 10328 10334
intro 10335
mp 10093 10336 2307
mp 37 2307 10337
intro 10338
gen 10339
mp 10095 10127 10340
intro 10341
dne 10342
intro 10343
intro 10344
gen 10345
gen 10346
intro 10347
gen 10348
mp 10015 10085 10349
gen 10350
mp 1114 10009 10351
intro 10352
imp 10095 89
= 127 208
imp 3720 10355
imp 3721 7155
imp 10357 89
imp 10356 10358
imp 10359 89
imp 10360 89
imp 4552 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
* 673 17
s 10367
= 7 10368
imp 10369 89
all 10370
imp 10371 89
* 1 10368
+ 10373 5
= 127 10374
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
imp 10372 10379
imp 10380 89
imp 10381 89
all 10382
= 479 273
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
imp 271 10388
imp 10389 89
imp 10390 89
all 10391
imp 10392 89
all 10393
spec 450 5 2307
spec 10394 1 10395
spec 448 127 10396
imp 4109 6154
imp 4110 9212
imp 10399 89
imp 10398 10400
imp 10401 89
imp 10402 89
imp 4107 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
spec 10406 1 2307
= 142 254
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
imp 252 10414
imp 10415 89
= 281 273
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
imp 271 10421
imp 10422 89
= 281 304
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
imp 302 10428
imp 10429 89
imp 1881 10430
= 281 318
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
imp 317 10436
imp 10437 89
imp 1883 10438
imp 10439 89
imp 10431 10440
imp 10441 89
imp 10423 10442
imp 1830 10443
all 10444
all 10445
= 184 1850
imp 10447 89
all 10448
imp 10449 89
+ 1855 17
= 142 10451
imp 10452 89
all 10453
imp 10454 89
imp 10455 89
imp 10450 10456
imp 10457 89
imp 10458 89
imp 10446 10459
imp 10460 89
imp 10461 89
imp 10416 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
spec 4550 17 2307
* 51 17
s 10469
= 246 10470
imp 10471 89
all 10472
imp 10473 89
* 1 10470
+ 10475 0
= 127 10476
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
imp 10474 10481
imp 10482 89
* 296 142
s 10484
= 295 10485
imp 10486 89
all 10487
imp 10488 89
* 1 10485
+ 10490 6
= 479 10491
imp 10492 89
all 10493
imp 10494 89
imp 10495 89
imp 10489 10496
imp 10497 89
imp 1028 10498
= 7 10485
imp 10500 89
all 10501
imp 10502 89
+ 10490 5
= 479 10504
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
imp 10503 10509
imp 10510 89
imp 1030 10511
imp 10512 89
imp 10499 10513
imp 10514 89
imp 857 10515
imp 1022 10516
all 10517
all 10518
imp 10519 10382
imp 10520 89
imp 10521 89
imp 10483 10522
imp 10523 89
spec 10465 5 2307
mp 10483 2307 2307
= 775 1934
imp 10527 89
all 10528
imp 10529 89
= 7 499
imp 10531 89
all 10532
imp 10533 89
* 1 499
+ 10535 5
= 281 10536
imp 10537 89
all 10538
imp 10539 89
imp 10540 89
imp 10534 10541
imp 10542 89
* 940 479
s 10544
= 295 10545
imp 10546 89
all 10547
imp 10548 89
* 1 10545
+ 10550 6
= 281 10551
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
imp 10549 10556
imp 10557 89
imp 5116 10558
= 7 10545
imp 10560 89
all 10561
imp 10562 89
+ 10550 5
= 281 10564
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
imp 10563 10569
imp 10570 89
imp 5118 10571
imp 10572 89
imp 10559 10573
imp 10574 89
imp 10543 10575
imp 10530 10576
* 296 281
s 10578
= 295 10579
imp 10580 89
all 10581
imp 10582 89
* 1 10579
+ 10584 6
= 629 10585
imp 10586 89
all 10587
imp 10588 89
imp 10589 89
imp 10583 10590
imp 10591 89
imp 2729 10592
= 7 10579
imp 10594 89
all 10595
imp 10596 89
+ 10584 5
= 629 10598
imp 10599 89
all 10600
imp 10601 89
imp 10602 89
imp 10597 10603
imp 10604 89
imp 2731 10605
imp 10606 89
imp 10593 10607
imp 10608 89
imp 638 10609
imp 2723 10610
all 10611
spec 10612 5 2307
spec 10577 1 10613
= 8834 1115
imp 10615 89
all 10616
imp 10617 89
= 8889 5
imp 10619 89
all 10620
imp 10621 89
imp 10622 3489
imp 7210 10623
= 672 17
imp 10625 89
all 10626
imp 10627 89
imp 123 7373
imp 10628 10629
all 10630
spec 140 6 2307
spec 10631 281 10632
spec 10624 899 10633
mp 1022 10634 2307
spec 117 281 2307
mp 10618 10635 10636
mp 1119 10614 10637
mp 857 10638 2307
intro 10639
intro 10640
gen 10641
gen 10642
mp 10519 2307 10643
mp 10381 10644 2307
intro 10645
mp 10521 10526 10646
intro 10647
mp 10524 10525 10648
intro 10649
mp 10467 10468 10650
intro 10651
mp 4552 2307 10652
* 1123 17
s 10654
= 295 10655
imp 10656 89
all 10657
imp 10658 89
* 1 10655
+ 10660 6
= 127 10661
imp 10662 89
all 10663
imp 10664 89
imp 10665 89
imp 10659 10666
imp 10667 89
= 672 10655
imp 10669 89
all 10670
imp 10671 89
+ 10660 142
= 127 10673
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
imp 10672 10678
imp 10679 89
* 1942 127
s 10681
= 3776 10682
imp 10683 89
all 10684
imp 10685 89
* 1 10682
+ 10687 479
= 142 10688
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
imp 10686 10693
imp 10694 89
= 7 10682
imp 10696 89
all 10697
imp 10698 89
+ 10687 5
= 142 10700
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
imp 10699 10705
imp 10706 89
imp 10707 9212
imp 10695 10708
* 2110 142
s 10710
= 184 10711
imp 10712 89
all 10713
imp 10714 89
* 1 10711
+ 10716 17
= 479 10717
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
imp 10715 10722
imp 10723 89
= 7 10711
imp 10725 89
all 10726
imp 10727 89
+ 10716 5
= 479 10729
imp 10730 89
all 10731
imp 10732 89
imp 10733 89
imp 10728 10734
imp 10735 89
imp 10736 119
imp 10724 10737
all 10738
= 184 499
imp 10740 89
all 10741
imp 10742 89
+ 10535 17
= 281 10744
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
imp 10743 10749
imp 10750 89
imp 10543 119
imp 10751 10752
all 10753
all 10754
= 629 573
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
imp 571 10760
imp 10761 89
= 629 727
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
imp 726 10767
imp 10768 89
imp 10769 119
imp 10762 10770
all 10771
all 10772
all 10773
spec 740 17 2307
spec 10774 5 10775
spec 10755 671 10776
spec 10739 127 10777
spec 10709 208 10778
mp 10680 10779 2307
imp 3720 10668
= 7 10655
imp 10782 89
all 10783
imp 10784 89
+ 10660 5
= 127 10786
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
imp 10785 10791
imp 10792 89
imp 3721 10793
imp 10794 89
imp 10781 10795
= 3776 673
imp 10797 89
all 10798
imp 10799 89
= 4703 899
imp 10801 89
all 10802
imp 10803 89
* 899 127
s 10805
= 7 10806
imp 10807 89
all 10808
imp 10809 89
* 1 10806
+ 10811 5
= 142 10812
imp 10813 89
all 10814
imp 10815 89
imp 10816 89
imp 10810 10817
imp 10818 89
= 295 10682
imp 10820 89
all 10821
imp 10822 89
+ 10687 6
= 142 10824
imp 10825 89
all 10826
imp 10827 89
imp 10828 89
imp 10823 10829
imp 10830 89
imp 4109 10831
imp 4110 10707
imp 10833 89
imp 10832 10834
imp 10835 89
imp 10819 10836
imp 10804 10837
imp 1119 10516
all 10839
spec 10840 142 2307
spec 10838 1 10841
spec 107 671 2307
mp 10800 10842 10843
mp 10381 10844 2307
mp 10781 2307 2307
intro 10846
intro 10847
mp 10796 10845 10848
intro 10849
dne 10850
mp 3720 10851 2307
mp 10668 10780 10852
intro 10853
mp 10356 2307 10854
spec 10709 1 10778
mp 10680 10856 2307
mp 10794 2307 2307
intro 10858
intro 10859
mp 10796 10845 10860
intro 10861
dne 10862
mp 3721 10863 2307
mp 10793 10857 10864
intro 10865
mp 10357 10855 10866
intro 10867
mp 10360 10653 10868
intro 10869
mp 10363 10409 10870
intro 10871
mp 10408 2307 10872
intro 10873
gen 10874
mp 10383 10397 10875
intro 10876
dne 10877
intro 10878
mp 922 2307 2307
intro 10880
intro 10881
mp 924 2307 10882
intro 10883
dne 10884
mp 922 10879 10885
intro 10886
mp 906 2307 2307
intro 10888
intro 10889
mp 924 2307 10890
intro 10891
dne 10892
mp 906 10887 10893
intro 10894
mp 925 2307 2307
intro 10896
intro 10897
mp 927 2307 10898
intro 10899
dne 10900
mp 925 10895 10901
intro 10902
mp 261 2307 2307
intro 10904
intro 10905
mp 927 2307 10906
intro 10907
dne 10908
mp 261 10903 10909
intro 10910
mp 928 10911 2307
mp 10366 2307 10912
intro 10913
gen 10914
mp 930 2307 10915
intro 10916
dne 10917
mp 10354 2307 10918
intro 10919
gen 10920
mp 933 2307 10921
intro 10922
dne 10923
intro 10924
gen 10925
gen 10926
gen 10927
mp 1084 10353 10928
intro 10929
= 672 10470
imp 10931 89
all 10932
imp 10933 89
+ 10475 142
= 127 10935
imp 10936 89
all 10937
imp 10938 89
imp 10939 89
imp 10934 10940
imp 10941 89
= 7 10470
imp 10943 89
all 10944
imp 10945 89
+ 10475 5
= 127 10947
imp 10948 89
all 10949
imp 10950 89
imp 10951 89
imp 10946 10952
imp 10953 89
imp 10954 7155
imp 10942 10955
* 51 127
s 10957
= 184 10958
imp 10959 89
all 10960
imp 10961 89
* 1 10958
+ 10963 17
= 142 10964
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
imp 10962 10969
imp 10970 89
= 7 10958
imp 10972 89
all 10973
imp 10974 89
+ 10963 5
= 142 10976
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
imp 10975 10981
imp 10982 89
imp 10983 119
imp 10971 10984
all 10985
= 281 573
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
imp 571 10991
imp 10992 89
= 281 727
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
imp 726 10998
imp 10999 89
imp 11000 119
imp 10993 11001
all 11002
all 11003
all 11004
spec 740 5 2307
spec 11005 1 11006
spec 738 0 11007
spec 10986 17 11008
spec 10956 0 11009
mp 1003 11010 2307
mp 261 11011 2307
intro 11012
mp 1003 2307 2307
intro 11014
intro 11015
mp 1005 2307 11016
intro 11017
dne 11018
mp 1003 11013 11019
intro 11020
mp 991 2307 2307
intro 11022
intro 11023
mp 1005 2307 11024
intro 11025
dne 11026
mp 991 11021 11027
intro 11028
mp 1006 2307 2307
intro 11030
intro 11031
mp 1008 2307 11032
intro 11033
dne 11034
mp 1006 11029 11035
intro 11036
mp 1008 2307 10906
intro 11038
dne 11039
mp 261 11037 11040
intro 11041
mp 1009 11042 2307
mp 1221 2307 11043
intro 11044
gen 11045
mp 1011 2307 11046
intro 11047
dne 11048
mp 1241 2307 11049
intro 11050
gen 11051
mp 1014 2307 11052
intro 11053
dne 11054
intro 11055
gen 11056
gen 11057
mp 1018 10930 11058
intro 11059
imp 934 89
all 11061
imp 11062 89
imp 973 11063
all 11064
imp 1015 89
all 11066
imp 11067 89
ind 973
spec 11066 0 2307
spec 345 1 2307
mp 345 11070 11071
intro 11072
mp 11068 11069 11073
imp 1150 89
all 11075
imp 11076 89
spec 11075 1 2307
imp 1070 1150
imp 1065 11079
imp 793 1888
all 11081
all 11082
imp 11083 884
imp 11084 89
imp 11085 89
imp 261 11086
imp 11087 89
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
all 11092
imp 11093 89
imp 903 1888
all 11095
all 11096
imp 11097 923
imp 11098 89
imp 11099 89
imp 261 11100
imp 11101 89
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
all 11106
imp 11107 89
imp 313 11108
imp 11094 11109
all 11110
spec 938 17 2307
spec 11111 5 11112
spec 11080 1 11113
mp 895 11114 2307
mp 898 11115 2307
mp 934 11078 11116
intro 11117
mp 11077 2307 11118
intro 11119
spec 11075 208 2307
= 941 1125
imp 11122 89
all 11123
imp 11124 89
+ 1130 413
= 17 11126
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
imp 11125 11131
imp 11132 89
imp 11133 89
imp 1122 11134
imp 11135 89
imp 11136 89
imp 261 11137
imp 11138 89
imp 11139 89
all 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
imp 1068 11145
imp 1065 11146
imp 11097 954
imp 11148 89
imp 11149 89
imp 261 11150
imp 11151 89
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
all 11156
imp 11157 89
imp 293 11158
imp 11094 11159
all 11160
spec 969 17 2307
spec 11161 5 11162
spec 11147 1 11163
mp 895 11164 2307
mp 897 11165 2307
mp 965 11121 11166
intro 11167
mp 11077 2307 11168
intro 11169
mp 898 11120 11170
intro 11171
dne 11172
mp 11077 2307 11173
intro 11174
gen 11175
mp 972 2307 11176
intro 11177
dne 11178
intro 11179
gen 11180
mp 11065 11074 11181
gen 11182
mp 975 11060 11183
intro 11184
+ 1123 1
= 11186 1944
imp 11187 89
all 11188
imp 11189 89
+ 1949 673
= 17 11191
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
imp 11190 11196
imp 11197 89
imp 11198 89
imp 1972 11199
imp 11200 89
imp 11201 89
imp 261 11202
imp 11203 89
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
all 11208
imp 11209 89
= 7 496
imp 11211 89
all 11212
imp 11213 89
* 1 496
+ 11215 5
= 281 11216
imp 11217 89
all 11218
imp 11219 89
imp 11220 89
imp 11214 11221
imp 11222 89
imp 11223 280
imp 1938 11224
all 11225
all 11226
imp 11227 89
imp 11198 11228
imp 11229 89
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
all 11234
imp 638 280
imp 2723 11236
all 11237
all 11238
imp 11239 89
imp 2754 11240
imp 11241 89
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
= 833 802
imp 11249 89
all 11250
imp 11251 89
imp 11252 89
imp 799 11253
imp 11254 89
imp 11255 280
imp 793 11256
all 11257
all 11258
imp 11259 89
imp 789 11260
imp 11261 89
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
all 11268
all 11269
spec 825 5 2307
spec 11270 1 11271
spec 823 413 11272
spec 11248 183 11273
+ 1942 1
= 11275 2741
imp 11276 89
all 11277
imp 11278 89
+ 2746 899
= 17 11280
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
imp 11279 11285
imp 11286 89
imp 11287 89
imp 2739 11288
imp 11289 89
imp 11290 89
imp 261 11291
imp 11292 89
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
all 11297
imp 11298 89
+ 2110 1
= 11300 3732
imp 11301 89
all 11302
imp 11303 89
+ 3737 1115
= 17 11305
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
imp 11304 11310
imp 11311 89
imp 11312 89
imp 3729 11313
imp 11314 89
imp 11315 89
imp 261 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 4109 11198
= 3776 1944
imp 11326 89
all 11327
imp 11328 89
+ 1949 479
= 17 11330
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
imp 11329 11335
imp 11336 89
imp 4110 11337
imp 11338 89
imp 11325 11339
imp 11340 89
= 127 254
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
imp 252 11346
imp 11347 89
= 479 304
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
imp 302 11353
imp 11354 89
imp 2729 11355
= 479 318
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
imp 317 11361
imp 11362 89
imp 2731 11363
imp 11364 89
imp 11356 11365
imp 11366 89
imp 10390 11367
imp 2723 11368
all 11369
all 11370
= 127 11280
imp 11372 89
all 11373
imp 11374 89
imp 11375 89
imp 11279 11376
imp 11377 89
imp 11378 89
imp 11371 11379
imp 11380 89
imp 11381 89
imp 11348 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
spec 11322 5 2307
spec 11385 1 2307
= 246 10958
imp 11390 89
all 11391
imp 11392 89
+ 10963 0
= 142 11394
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
imp 11393 11399
imp 11400 89
= 246 899
imp 11402 89
all 11403
imp 11404 89
= 246 1115
imp 11406 89
all 11407
imp 11408 89
* 51 142
s 11410
= 7 11411
imp 11412 89
all 11413
imp 11414 89
* 1 11411
+ 11416 5
= 479 11417
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
imp 11415 11422
imp 11423 89
imp 11424 10954
imp 11409 11425
spec 11226 0 2307
spec 11426 0 11427
spec 350 479 2307
mp 11405 11428 11429
mp 11401 11430 2307
mp 261 2307 11431
= 5 629
imp 11433 89
* 296 479
s 11435
= 295 11436
imp 11437 89
all 11438
imp 11439 89
* 1 11436
+ 11441 6
= 281 11442
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
imp 11440 11447
imp 11448 89
= 3341 1934
imp 11450 89
all 11451
imp 11452 89
= 941 2719
imp 11454 89
all 11455
imp 11456 89
* 940 281
s 11458
= 7 11459
imp 11460 89
all 11461
imp 11462 89
* 1 11459
+ 11464 5
= 629 11465
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
imp 11463 11470
imp 11471 89
* 940 142
s 11473
= 7 11474
imp 11475 89
all 11476
imp 11477 89
* 1 11474
+ 11479 5
= 479 11480
imp 11481 89
all 11482
imp 11483 89
imp 11484 89
imp 11478 11485
imp 11486 89
imp 11472 11487
imp 11457 11488
imp 809 11223
imp 3726 11490
all 11491
spec 11492 6 2307
spec 11489 208 11493
= 941 6
imp 11495 89
all 11496
imp 11497 89
imp 3489 11498
spec 190 6 2307
spec 11499 629 11500
mp 1830 11501 2307
mp 11453 11494 11502
imp 1881 11449
= 7 11436
imp 11505 89
all 11506
imp 11507 89
+ 11441 5
= 281 11509
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
imp 11508 11514
imp 11515 89
imp 1883 11516
imp 11517 89
imp 11504 11518
* 413 281
s 11520
= 7 11521
imp 11522 89
all 11523
imp 11524 89
* 1 11521
+ 11526 5
= 629 11527
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
imp 11525 11532
imp 11533 89
imp 2727 1066
all 11535
= 295 11459
imp 11537 89
all 11538
imp 11539 89
+ 11464 6
= 629 11541
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
imp 11540 11546
imp 11547 89
imp 11536 11548
imp 11536 89
imp 11550 11472
imp 11551 89
imp 11549 11552
imp 11553 89
imp 11534 11554
imp 7235 11555
* 296 629
s 11557
= 295 11558
imp 11559 89
all 11560
imp 11561 89
* 1 11558
+ 11563 6
= 800 11564
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
imp 11562 11569
imp 11570 89
imp 3205 11571
= 7 11558
imp 11573 89
all 11574
imp 11575 89
+ 11563 5
= 800 11577
imp 11578 89
all 11579
imp 11580 89
imp 11581 89
imp 11576 11582
imp 11583 89
imp 3207 11584
imp 11585 89
imp 11572 11586
imp 11587 89
imp 809 11588
imp 3804 11589
all 11590
spec 11591 5 2307
spec 11556 1 11592
mp 1830 11593 2307
all 11492
imp 3917 843
all 11596
all 11597
= 775 2719
imp 11599 89
all 11600
imp 11601 89
imp 734 11534
imp 11602 11603
imp 11598 11604
s 2533
= 184 11606
imp 11607 89
all 11608
imp 11609 89
* 183 833
s 11611
= 7 11612
imp 11613 89
all 11614
imp 11615 89
* 1 11612
+ 11617 5
= 1671 11618
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
imp 11616 11623
imp 11624 89
imp 11625 809
imp 11610 11626
all 11627
all 11628
imp 11223 809
imp 3726 11630
imp 11629 11631
all 11632
* 183 1671
s 11634
= 7 11635
imp 11636 89
all 11637
imp 11638 89
* 1 11635
+ 11640 5
= 1831 11641
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
imp 11639 11646
imp 11647 89
imp 11648 842
imp 622 11649
all 11650
all 11651
imp 638 842
imp 850 11653
imp 11652 11654
all 11655
all 11656
* 183 1831
s 11658
= 7 11659
imp 11660 89
all 11661
imp 11662 89
* 1 11659
+ 11664 5
= 2533 11665
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
imp 11663 11670
imp 11671 89
= 1671 631
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
imp 628 11677
imp 11678 89
imp 11672 11679
imp 622 11680
all 11681
all 11682
= 800 753
imp 11684 89
all 11685
imp 11686 89
imp 11687 89
imp 751 11688
imp 11689 89
imp 11690 11625
imp 850 11691
imp 11683 11692
all 11693
all 11694
all 11695
* 183 2533
s 11697
= 7 11698
imp 11699 89
all 11700
imp 11701 89
* 1 11698
+ 11703 5
= 3171 11704
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
imp 11702 11709
imp 11710 89
imp 11711 638
imp 622 11712
all 11713
all 11714
imp 857 11648
imp 850 11716
imp 11715 11717
all 11718
all 11719
all 11720
all 11721
= 3280 835
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
imp 832 11727
imp 11728 89
imp 11729 638
imp 622 11730
all 11731
all 11732
= 2533 631
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
imp 628 11738
imp 11739 89
imp 857 11740
imp 850 11741
imp 11733 11742
all 11743
all 11744
all 11745
all 11746
all 11747
spec 866 479 2307
spec 11748 142 11749
spec 11722 127 11750
spec 11696 17 11751
spec 11657 1115 11752
spec 11633 5 11753
spec 11605 1 11754
mp 11595 11755 2307
mp 1938 11756 2307
mp 280 11757 2307
mp 11223 11594 11758
mp 11504 2307 2307
intro 11760
intro 11761
mp 11519 11759 11762
intro 11763
dne 11764
mp 1881 11765 2307
mp 11449 11503 11766
intro 11767
mp 1882 2307 11768
spec 11489 1 11493
mp 11453 11770 11502
mp 11517 2307 2307
intro 11772
intro 11773
mp 11519 11759 11774
intro 11775
dne 11776
mp 1883 11777 2307
mp 11516 11771 11778
intro 11779
mp 1884 11769 11780
intro 11781
intro 11782
= 25 800
imp 11784 89
all 11785
imp 11786 89
imp 1455 3489
imp 136 11788
spec 225 5 2307
spec 11789 629 11790
= 775 6
imp 11792 89
all 11793
imp 11794 89
imp 11795 136
spec 382 5 2307
spec 11796 629 11797
mp 1938 11798 2307
mp 11787 11791 11799
mp 11434 11800 2307
mp 1830 11783 11801
mp 1887 2307 11802
intro 11803
imp 2727 1177
all 11805
* 294 142
s 11807
= 3341 11808
imp 11809 89
all 11810
imp 11811 89
* 1 11808
+ 11813 183
= 479 11814
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
imp 11812 11819
imp 11820 89
imp 11806 11821
imp 11806 89
= 184 11808
imp 11824 89
all 11825
imp 11826 89
+ 11813 17
= 479 11828
imp 11829 89
all 11830
imp 11831 89
imp 11832 89
imp 11827 11833
imp 11834 89
imp 11823 11835
imp 11836 89
imp 11822 11837
imp 11838 89
subst 1242 5 629 2307 6129
imp 1879 290
imp 2727 11841
all 11842
* 3921 142
s 11844
= 295 11845
imp 11846 89
all 11847
imp 11848 89
* 1 11845
+ 11850 6
= 479 11851
imp 11852 89
all 11853
imp 11854 89
imp 11855 89
imp 11849 11856
imp 11857 89
imp 11843 11858
imp 11843 89
= 7 11845
imp 11861 89
all 11862
imp 11863 89
+ 11850 5
= 479 11865
imp 11866 89
all 11867
imp 11868 89
imp 11869 89
imp 11864 11870
imp 11871 89
imp 11860 11872
imp 11873 89
imp 11859 11874
imp 11875 89
* 1934 127
s 11877
= 7 11878
imp 11879 89
all 11880
imp 11881 89
* 1 11878
+ 11883 5
= 142 11884
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
imp 11882 11889
imp 11890 89
= 7521 11878
imp 11892 89
all 11893
imp 11894 89
+ 11883 629
= 142 11896
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
imp 11895 11901
imp 11902 89
+ 1934 1
* 2719 142
s 11905
= 11904 11906
imp 11907 89
all 11908
imp 11909 89
* 1 11906
+ 11911 800
= 479 11912
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
imp 11910 11917
imp 11918 89
= 7 11906
imp 11920 89
all 11921
imp 11922 89
+ 11911 5
= 479 11924
imp 11925 89
all 11926
imp 11927 89
imp 11928 89
imp 11923 11929
imp 11930 89
imp 11931 7554
imp 11919 11932
* 3722 479
s 11934
= 184 11935
imp 11936 89
all 11937
imp 11938 89
* 1 11935
+ 11940 17
= 281 11941
imp 11942 89
all 11943
imp 11944 89
imp 11945 89
imp 11939 11946
imp 11947 89
= 7 11935
imp 11949 89
all 11950
imp 11951 89
+ 11940 5
= 281 11953
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
imp 11952 11958
imp 11959 89
imp 11960 119
imp 11948 11961
all 11962
= 184 11521
imp 11964 89
all 11965
imp 11966 89
+ 11526 17
= 629 11968
imp 11969 89
all 11970
imp 11971 89
imp 11972 89
imp 11967 11973
imp 11974 89
imp 11534 119
imp 11975 11976
all 11977
all 11978
= 800 573
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
imp 571 11984
imp 11985 89
= 800 727
imp 11987 89
all 11988
imp 11989 89
imp 11990 89
imp 726 11991
imp 11992 89
imp 11993 119
imp 11986 11994
all 11995
all 11996
all 11997
spec 740 127 2307
spec 11998 17 11999
spec 11979 629 12000
spec 11963 281 12001
spec 11933 1 12002
* 1934 479
s 12004
= 7521 12005
imp 12006 89
all 12007
imp 12008 89
* 1 12005
+ 12010 629
= 281 12011
imp 12012 89
all 12013
imp 12014 89
imp 12015 89
imp 12009 12016
imp 12017 89
= 11904 1934
imp 12019 89
all 12020
imp 12021 89
+ 2719 1
= 12023 2719
imp 12024 89
all 12025
imp 12026 89
* 2719 281
s 12028
= 7 12029
imp 12030 89
all 12031
imp 12032 89
* 1 12029
+ 12034 5
= 629 12035
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
imp 12033 12040
imp 12041 89
imp 12042 11931
imp 12027 12043
spec 11492 629 2307
spec 12044 281 12045
spec 107 1115 2307
mp 12022 12046 12047
mp 12018 12048 2307
mp 11903 12003 12049
= 184 536
imp 12051 89
all 12052
imp 12053 89
* 1 536
+ 12055 17
= 479 12056
imp 12057 89
all 12058
imp 12059 89
imp 12060 89
imp 12054 12061
imp 12062 89
subst 12063 5 629 2307 2307
mp 11891 12050 12064
subst 11876 281 1 12065 2307
subst 11839 629 5 11840 12066
mp 1887 2307 12067
intro 12068
mp 11434 11804 12069
intro 12070
dne 12071
intro 12072
intro 12073
gen 12074
gen 12075
mp 1972 2307 12076
mp 11198 12077 2307
intro 12078
mp 11201 11432 12079
intro 12080
mp 11204 11389 12081
intro 12082
mp 11387 11388 12083
intro 12084
intro 12085
mp 11325 2307 9686
mp 4109 2307 2307
intro 12088
dne 12089
intro 12090
mp 11338 12087 12091
intro 12092
mp 11341 12086 12093
intro 12094
mp 11227 2307 2307
intro 12096
intro 12097
mp 11229 2307 12098
intro 12099
dne 12100
mp 11227 12095 12101
intro 12102
mp 11198 2307 2307
intro 12104
intro 12105
mp 11229 2307 12106
intro 12107
dne 12108
mp 11198 12103 12109
intro 12110
mp 11230 12111 2307
mp 11324 2307 12112
intro 12113
gen 12114
mp 11232 2307 12115
intro 12116
dne 12117
mp 11299 2307 12118
intro 12119
gen 12120
mp 11235 11274 12121
intro 12122
dne 12123
intro 12124
mp 789 2307 2307
intro 12126
intro 12127
mp 885 2307 12128
intro 12129
dne 12130
mp 789 12125 12131
intro 12132
mp 883 2307 2307
intro 12134
intro 12135
mp 885 2307 12136
intro 12137
dne 12138
mp 883 12133 12139
intro 12140
mp 886 2307 2307
intro 12142
intro 12143
mp 888 2307 12144
intro 12145
dne 12146
mp 886 12141 12147
intro 12148
mp 888 2307 10906
intro 12150
dne 12151
mp 261 12149 12152
intro 12153
mp 889 12154 2307
mp 11210 2307 12155
intro 12156
gen 12157
mp 891 2307 12158
intro 12159
dne 12160
mp 9798 2307 12161
intro 12162
gen 12163
mp 894 2307 12164
intro 12165
dne 12166
intro 12167
intro 12168
gen 12169
gen 12170
gen 12171
mp 970 11185 12172
intro 12173
imp 11337 89
imp 1972 12175
imp 12176 89
imp 12177 89
imp 261 12178
imp 12179 89
imp 12180 89
all 12181
imp 12182 89
imp 12183 89
all 12184
imp 12185 89
imp 11337 11228
imp 12187 89
imp 12188 89
all 12189
imp 12190 89
imp 12191 89
all 12192
spec 11248 17 11273
= 4703 2741
imp 12195 89
all 12196
imp 12197 89
+ 2746 281
= 17 12199
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
imp 12198 12204
imp 12205 89
imp 12206 89
imp 2739 12207
imp 12208 89
imp 12209 89
imp 261 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
imp 12215 89
all 12216
imp 12217 89
= 7521 3732
imp 12219 89
all 12220
imp 12221 89
+ 3737 629
= 17 12223
imp 12224 89
all 12225
imp 12226 89
imp 12227 89
imp 12222 12228
imp 12229 89
imp 12230 89
imp 3729 12231
imp 12232 89
imp 12233 89
imp 261 12234
imp 12235 89
imp 12236 89
all 12237
imp 12238 89
imp 12239 89
all 12240
imp 12241 89
= 127 12199
imp 12243 89
all 12244
imp 12245 89
imp 12246 89
imp 12198 12247
imp 12248 89
imp 12249 89
imp 11371 12250
imp 12251 89
imp 12252 89
imp 11348 12253
imp 12254 89
imp 12255 89
all 12256
imp 12257 89
spec 12240 5 2307
spec 12256 1 2307
mp 11337 12077 2307
intro 12261
mp 12177 11432 12262
intro 12263
mp 12180 12260 12264
intro 12265
mp 12258 12259 12266
intro 12267
intro 12268
mp 11325 2307 12091
mp 11338 12270 9686
intro 12271
mp 11341 12269 12272
intro 12273
mp 12187 2307 12098
intro 12275
dne 12276
mp 11227 12274 12277
intro 12278
mp 11337 2307 2307
intro 12280
intro 12281
mp 12187 2307 12282
intro 12283
dne 12284
mp 11337 12279 12285
intro 12286
mp 12188 12287 2307
mp 12242 2307 12288
intro 12289
gen 12290
mp 12190 2307 12291
intro 12292
dne 12293
mp 12218 2307 12294
intro 12295
gen 12296
mp 12193 12194 12297
intro 12298
dne 12299
intro 12300
mp 789 12301 12131
intro 12302
mp 883 12303 12139
intro 12304
mp 886 12305 12147
intro 12306
mp 261 12307 12152
intro 12308
mp 889 12309 2307
mp 12186 2307 12310
intro 12311
gen 12312
mp 891 2307 12313
intro 12314
dne 12315
mp 9973 2307 12316
intro 12317
gen 12318
mp 894 2307 12319
intro 12320
dne 12321
intro 12322
intro 12323
gen 12324
gen 12325
gen 12326
mp 939 12174 12327
intro 12328
* 413 629
s 12330
= 7 12331
imp 12332 89
all 12333
imp 12334 89
* 1 12331
+ 12336 5
= 800 12337
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
imp 12335 12342
imp 12343 89
imp 12344 89
all 12345
imp 842 89
all 12347
imp 12348 89
= 1671 273
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
imp 271 12354
imp 12355 89
imp 12356 89
all 12357
imp 12358 89
all 12359
spec 450 281 2307
spec 12360 479 12361
spec 12349 5 12362
= 184 12331
imp 12364 89
all 12365
imp 12366 89
+ 12336 17
= 800 12368
imp 12369 89
all 12370
imp 12371 89
imp 12372 89
imp 12367 12373
imp 12374 89
* 671 800
s 12376
= 7 12377
imp 12378 89
all 12379
imp 12380 89
* 1 12377
+ 12382 5
= 833 12383
imp 12384 89
all 12385
imp 12386 89
imp 12387 89
imp 12381 12388
imp 12389 89
* 671 281
s 12391
= 184 12392
imp 12393 89
all 12394
imp 12395 89
* 1 12392
+ 12397 17
= 629 12398
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
imp 12396 12403
imp 12404 89
= 7 12392
imp 12406 89
all 12407
imp 12408 89
+ 12397 5
= 629 12410
imp 12411 89
all 12412
imp 12413 89
imp 12414 89
imp 12409 12415
imp 12416 89
imp 12417 119
imp 12405 12418
* 673 629
s 12420
= 184 12421
imp 12422 89
all 12423
imp 12424 89
* 1 12421
+ 12426 17
= 800 12427
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
imp 12425 12432
imp 12433 89
= 7 12421
imp 12435 89
all 12436
imp 12437 89
+ 12426 5
= 800 12439
imp 12440 89
all 12441
imp 12442 89
imp 12443 89
imp 12438 12444
imp 12445 89
imp 12446 119
imp 12434 12447
all 12448
* 413 800
s 12450
= 184 12451
imp 12452 89
all 12453
imp 12454 89
* 1 12451
+ 12456 17
= 833 12457
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
imp 12455 12462
imp 12463 89
= 7 12451
imp 12465 89
all 12466
imp 12467 89
+ 12456 5
= 833 12469
imp 12470 89
all 12471
imp 12472 89
imp 12473 89
imp 12468 12474
imp 12475 89
imp 12476 119
imp 12464 12477
all 12478
all 12479
= 1671 573
imp 12481 89
all 12482
imp 12483 89
imp 12484 89
imp 571 12485
imp 12486 89
= 1671 727
imp 12488 89
all 12489
imp 12490 89
imp 12491 89
imp 726 12492
imp 12493 89
imp 12494 119
imp 12487 12495
all 12496
all 12497
all 12498
spec 740 479 2307
spec 12499 142 12500
spec 12480 17 12501
spec 12449 1 12502
spec 12419 5 12503
= 775 142
imp 12505 89
all 12506
imp 12507 89
= 672 479
imp 12509 89
all 12510
imp 12511 89
imp 12390 12417
imp 12512 12513
imp 793 11626
all 12515
spec 12516 17 2307
spec 12514 1 12517
mp 12508 12518 2307
mp 12344 12519 2307
mp 10543 12504 12520
mp 10751 12521 2307
subst 12390 1 5 12522 2307
mp 12375 2307 12523
intro 12524
gen 12525
mp 12346 12363 12526
intro 12527
dne 12528
intro 12529
intro 12530
intro 12531
gen 12532
gen 12533
gen 12534
gen 12535
gen 12536
gen 12537
gen 12538
mp 867 12329 12539
intro 12540
imp 478 398
imp 359 12542
all 12543
+ 479 17
+ 12545 1
= 12546 5
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
imp 12544 12551
imp 12552 89
imp 12553 89
imp 359 12554
imp 12555 89
imp 12556 89
all 12557
+ 281 127
+ 12559 1
= 12560 5
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
imp 401 12565
imp 12566 89
imp 12567 89
imp 359 12568
imp 12569 89
imp 12570 89
all 12571
imp 12572 89
spec 411 128 2307
spec 12573 5 12574
imp 842 280
imp 1022 12576
all 12577
all 12578
imp 12579 89
imp 1096 12580
imp 12581 89
imp 12582 89
all 12583
imp 12584 89
imp 12585 89
all 12586
imp 12587 89
imp 809 760
imp 793 12589
all 12590
all 12591
imp 12592 89
all 12593
= 8 479
imp 12595 89
all 12596
imp 12597 89
imp 12598 398
imp 359 12599
all 12600
imp 842 760
imp 1022 12602
all 12603
all 12604
imp 12605 89
all 12606
imp 12607 89
imp 3364 12608
imp 12601 12609
imp 359 12610
= 8834 5
imp 12612 89
all 12613
imp 12614 89
imp 11625 760
imp 622 12616
all 12617
all 12618
imp 12619 89
all 12620
imp 12621 89
imp 12615 12622
imp 401 12623
imp 359 12624
all 12625
= 1831 631
imp 12627 89
all 12628
imp 12629 89
imp 12630 89
imp 628 12631
imp 12632 89
imp 12633 760
imp 622 12634
all 12635
all 12636
imp 12637 89
all 12638
imp 12639 89
imp 10622 12640
imp 401 12641
imp 359 12642
all 12643
all 12644
spec 773 142 2307
spec 12645 127 12646
spec 12626 17 12647
spec 12611 1 12648
mp 359 12649 2307
mp 12544 12650 2307
= 3347 12545
imp 12652 89
all 12653
imp 12654 89
= 3360 12559
imp 12656 89
all 12657
imp 12658 89
imp 12564 3364
imp 12659 12660
= 8834 17
imp 12662 89
all 12663
imp 12664 89
imp 123 12615
imp 12665 12666
all 12667
spec 140 142 2307
spec 12668 8981 12669
spec 12661 1 12670
= 8981 8981
spec 12653 5 2307
refl 8981
law 12674
mp 12672 12673 12675
intro 12676
mp 12655 12671 12677
mp 12550 12678 2307
mp 3542 12651 12679
= 3776 1850
imp 12681 89
all 12682
imp 12683 89
+ 1855 479
= 17 12685
imp 12686 89
all 12687
imp 12688 89
imp 12689 89
imp 12684 12690
imp 12691 89
imp 11625 280
imp 1830 12693
all 12694
all 12695
imp 12696 89
imp 12692 12697
imp 12698 89
imp 12699 89
all 12700
imp 12701 89
imp 12702 89
all 12703
imp 12704 89
* 673 127
s 12706
= 672 12707
imp 12708 89
all 12709
imp 12710 89
* 1 12707
+ 12712 142
= 5 12713
imp 12714 89
all 12715
imp 12716 89
imp 12717 89
imp 12711 12718
imp 12719 89
= 142 11216
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
imp 11214 12725
imp 12726 89
= 127 11216
imp 12728 89
all 12729
imp 12730 89
imp 12731 89
imp 11214 12732
imp 12733 89
imp 12727 12734
imp 1022 12735
all 12736
all 12737
imp 12738 89
imp 12720 12739
imp 12740 89
imp 12741 89
all 12742
imp 12598 289
imp 359 12744
all 12745
imp 7425 608
imp 359 12747
all 12748
* 899 142
s 12750
= 184 12751
imp 12752 89
all 12753
imp 12754 89
* 1 12751
+ 12756 17
= 5 12757
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
imp 12755 12762
imp 12763 89
= 479 631
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
imp 628 12769
imp 12770 89
imp 12771 645
imp 1830 12772
all 12773
all 12774
imp 12775 89
imp 12764 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
imp 394 12781
imp 12749 12782
imp 604 12783
imp 394 483
imp 359 12785
all 12786
= 5 10744
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
imp 10743 12792
imp 12793 89
= 281 802
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
imp 799 12799
imp 12800 89
= 127 802
imp 12802 89
all 12803
imp 12804 89
imp 12805 89
imp 799 12806
imp 12807 89
imp 12801 12808
imp 622 12809
all 12810
all 12811
imp 12812 89
imp 12794 12813
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
imp 478 12818
imp 12787 12819
imp 474 12820
all 12821
spec 661 1 2307
spec 660 5 12823
spec 12822 127 12824
spec 12784 17 12825
mp 355 12826 2307
mp 12746 12827 2307
= 12560 17
imp 12829 89
all 12830
imp 12831 89
= 128 12559
imp 12833 89
all 12834
imp 12835 89
+ 629 142
= 143 12837
imp 12838 89
all 12839
imp 12840 89
+ 12837 1
= 12842 5
imp 12843 89
all 12844
imp 12845 89
imp 12846 745
imp 12841 12847
spec 3545 12545 3546
spec 12848 5 12849
+ 17 479
= 12851 12545
spec 12834 479 2307
spec 8634 479 8635
mp 12852 12853 12854
intro 12855
mp 12836 12850 12856
mp 12832 12857 2307
mp 132 12828 12858
= 4703 3613
imp 12860 89
all 12861
imp 12862 89
+ 3618 281
= 17 12864
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
imp 12863 12869
imp 12870 89
imp 11648 280
imp 3608 12872
all 12873
all 12874
imp 12875 89
imp 12871 12876
imp 12877 89
imp 12878 89
all 12879
imp 12880 89
imp 12881 89
all 12882
imp 12883 89
spec 12882 1 2307
imp 842 12734
imp 1022 12886
all 12887
all 12888
imp 12889 89
imp 12720 12890
imp 12891 89
spec 12700 17 2307
mp 12720 2307 2307
= 479 11527
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
imp 11525 12899
imp 12900 89
= 142 11527
imp 12902 89
all 12903
imp 12904 89
imp 12905 89
imp 11525 12906
imp 12907 89
imp 12901 12908
imp 7210 12909
= 479 802
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
imp 799 12915
imp 12916 89
imp 12801 12917
imp 3608 12918
all 12919
spec 12920 5 2307
spec 12910 1 12921
mp 1022 12922 2307
* 413 833
s 12924
= 7 12925
imp 12926 89
all 12927
imp 12928 89
* 1 12925
+ 12930 5
= 1671 12931
imp 12932 89
all 12933
imp 12934 89
imp 12935 89
imp 12929 12936
imp 12937 89
imp 12938 12901
imp 7210 12939
imp 11648 12801
imp 3608 12941
all 12942
spec 12943 5 2307
spec 12940 1 12944
mp 1022 12945 2307
mp 842 12946 2307
mp 12727 12923 12947
intro 12948
intro 12949
gen 12950
gen 12951
mp 12889 12894 12952
intro 12953
mp 12892 12893 12954
intro 12955
mp 12702 12885 12956
intro 12957
intro 12958
mp 12738 2307 2307
intro 12960
intro 12961
mp 12740 2307 12962
intro 12963
dne 12964
mp 12738 12959 12965
intro 12966
intro 12894
intro 12968
mp 12740 2307 12969
intro 12970
dne 12971
mp 12720 12967 12972
intro 12973
mp 12741 12974 2307
mp 12884 2307 12975
intro 12976
gen 12977
mp 12743 12859 12978
intro 12979
dne 12980
mp 12705 2307 12981
intro 12982
gen 12983
mp 12594 12680 12984
intro 12985
dne 12986
intro 12987
mp 12550 2307 2307
intro 12989
intro 12990
mp 12552 2307 12991
intro 12992
dne 12993
mp 12550 12988 12994
intro 12995
mp 12544 2307 2307
intro 12997
intro 12998
mp 12552 2307 12999
intro 13000
dne 13001
mp 12544 12996 13002
intro 13003
mp 12553 2307 2307
intro 13005
intro 13006
mp 12555 2307 13007
intro 13008
dne 13009
mp 12553 13004 13010
intro 13011
mp 359 2307 2307
intro 13013
intro 13014
mp 12555 2307 13015
intro 13016
dne 13017
mp 359 13012 13018
intro 13019
mp 12556 13020 2307
mp 12588 2307 13021
intro 13022
gen 13023
mp 12558 12575 13024
intro 13025
dne 13026
gen 13027
gen 13028
gen 13029
gen 13030
mp 826 12541 13031
intro 13032
imp 809 12734
imp 1497 13034
all 13035
all 13036
imp 13037 89
all 13038
imp 13039 89
imp 394 13040
all 13041
spec 13041 5 2307
mp 6382 13043 6408
intro 13044
= 184 671
imp 13046 89
all 13047
imp 13048 89
imp 13049 13034
all 13050
all 13051
imp 13052 89
all 13053
imp 13054 89
imp 534 13055
imp 13041 13056
all 13057
= 2 17
imp 13059 89
all 13060
imp 13061 89
imp 265 761
all 13063
all 13064
imp 13065 89
all 13066
imp 13067 89
imp 13062 13068
ind 13041
= 0 273
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
imp 271 13075
imp 13076 89
imp 11223 13077
imp 265 13078
all 13079
all 13080
spec 13066 0 2307
= 184 17
imp 13083 89
all 13084
imp 13085 89
spec 196 5 2307
= 775 0
imp 13088 89
all 13089
imp 13090 89
imp 112 3489
imp 13091 13092
spec 10631 0 10632
spec 13093 5 13094
mp 265 13095 2307
spec 112 5 2307
mp 13062 13096 13097
mp 13086 13087 13098
intro 13099
dne 13100
intro 13101
intro 13102
gen 13103
gen 13104
mp 13081 13082 13105
intro 13106
intro 13107
mp 13069 13070 13108
mp 394 2307 2307
= 184 673
imp 13111 89
all 13112
imp 13113 89
imp 842 645
imp 13114 13115
all 13116
all 13117
imp 13118 89
all 13119
imp 13120 89
imp 11534 89
all 13122
imp 809 89
all 13124
imp 13125 89
= 833 273
imp 13127 89
all 13128
imp 13129 89
imp 13130 89
imp 271 13131
imp 13132 89
imp 13133 89
all 13134
imp 13135 89
all 13136
spec 450 479 2307
spec 13137 142 13138
spec 13126 5 13139
imp 11625 12808
imp 903 13141
all 13142
all 13143
imp 13144 89
all 13145
imp 13146 89
* 671 479
s 13148
= 184 13149
imp 13150 89
all 13151
imp 13152 89
* 1 13149
+ 13154 17
= 5 13155
imp 13156 89
all 13157
imp 13158 89
imp 13159 89
imp 13153 13160
imp 13161 89
imp 12917 12808
imp 793 13163
all 13164
all 13165
imp 13166 89
imp 13162 13167
imp 13168 89
imp 13169 89
all 13170
imp 12598 285
imp 359 13172
all 13173
* 673 281
s 13175
= 184 13176
imp 13177 89
all 13178
imp 13179 89
* 1 13176
+ 13181 17
= 5 13182
imp 13183 89
all 13184
imp 13185 89
imp 13186 89
imp 13180 13187
imp 13188 89
= 281 835
imp 13190 89
all 13191
imp 13192 89
imp 13193 89
imp 832 13194
imp 13195 89
= 127 835
imp 13197 89
all 13198
imp 13199 89
imp 13200 89
imp 832 13201
imp 13202 89
imp 13196 13203
imp 1022 13204
all 13205
all 13206
imp 13207 89
imp 13189 13208
imp 13209 89
imp 13210 89
all 13211
imp 13212 89
imp 12598 13213
imp 13174 13214
imp 6559 13215
imp 394 979
imp 359 13217
all 13218
= 5 12368
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
imp 12367 13224
imp 13225 89
= 629 11618
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
imp 11616 13231
imp 13232 89
= 127 11618
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
imp 11616 13238
imp 13239 89
imp 13233 13240
imp 622 13241
all 13242
all 13243
imp 13244 89
imp 13226 13245
imp 13246 89
imp 13247 89
all 13248
imp 13249 89
imp 7425 13250
imp 13219 13251
imp 6588 13252
all 13253
= 800 631
imp 13255 89
all 13256
imp 13257 89
imp 13258 89
imp 628 13259
imp 13260 89
imp 13261 645
imp 622 13262
all 13263
all 13264
imp 13265 89
imp 618 13266
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
imp 394 13271
imp 611 13272
imp 604 13273
all 13274
all 13275
spec 661 5 2307
spec 13276 127 13277
spec 13254 17 13278
spec 13216 1 13279
mp 474 13280 2307
= 8 629
imp 13282 89
all 13283
imp 13284 89
imp 13285 285
imp 359 13286
spec 13287 1 2307
mp 359 13288 2307
= 143 281
imp 13290 89
all 13291
imp 13292 89
imp 3542 123
imp 6488 13294
spec 140 1 2307
spec 139 127 13296
spec 13295 479 13297
mp 478 13298 2307
mp 13293 13299 2307
mp 7425 13289 13300
intro 13301
intro 13302
gen 13303
mp 486 13281 13304
= 8834 142
imp 13306 89
all 13307
imp 13308 89
imp 10622 123
imp 11787 13310
spec 139 281 13296
spec 13311 127 13312
* 671 629
s 13314
= 7 13315
imp 13316 89
all 13317
imp 13318 89
* 1 13315
+ 13320 5
= 800 13321
imp 13322 89
all 13323
imp 13324 89
imp 13325 89
imp 13319 13326
imp 13327 89
= 8 800
imp 13329 89
all 13330
imp 13331 89
imp 13328 13332
= 8 833
imp 13334 89
all 13335
imp 13336 89
imp 842 13337
all 13338
= 8 1671
imp 13340 89
all 13341
imp 13342 89
imp 12356 13343
all 13344
all 13345
spec 666 281 2307
spec 13346 479 13347
spec 13339 17 13348
spec 13333 1 13349
mp 11534 13350 2307
mp 13285 13313 13351
mp 13309 13352 2307
mp 478 13305 13353
imp 11648 13203
imp 1119 13355
all 13356
all 13357
imp 13358 89
all 13359
imp 13360 89
spec 13359 1 2307
= 5 479
imp 13363 89
= 775 629
imp 13365 89
all 13366
imp 13367 89
= 281 12469
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
imp 12468 13373
imp 13374 89
= 142 12469
imp 13376 89
all 13377
imp 13378 89
imp 13379 89
imp 12468 13380
imp 13381 89
imp 13375 13382
imp 13368 13383
= 479 11618
imp 13385 89
all 13386
imp 13387 89
imp 13388 89
imp 11616 13389
imp 13390 89
imp 13233 13391
imp 1830 13392
all 13393
spec 13394 5 2307
spec 13384 1 13395
mp 793 13396 2307
* 413 1671
s 13398
= 7 13399
imp 13400 89
all 13401
imp 13402 89
* 1 13399
+ 13404 5
= 1831 13405
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
imp 13403 13410
imp 13411 89
imp 13412 13375
imp 13368 13413
imp 11672 13233
imp 1830 13415
all 13416
spec 13417 5 2307
spec 13414 1 13418
mp 793 13419 2307
mp 11625 13420 2307
mp 12917 13397 13421
intro 13422
spec 11789 479 11790
spec 11796 479 11797
mp 903 13425 2307
mp 6493 13424 13426
mp 13364 13427 2307
mp 793 13423 13428
mp 12808 2307 13429
intro 13430
* 6 800
s 13432
= 184 13433
imp 13434 89
all 13435
imp 13436 89
* 1 13433
+ 13438 17
= 142 13439
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
imp 13437 13444
imp 13445 89
subst 1242 5 479 2307 6129
* 899 833
s 13448
= 7 13449
imp 13450 89
all 13451
imp 13452 89
* 1 13449
+ 13454 5
= 1671 13455
imp 13456 89
all 13457
imp 13458 89
imp 13459 89
imp 13453 13460
imp 13461 89
* 1115 800
s 13463
= 7 13464
imp 13465 89
all 13466
imp 13467 89
* 1 13464
+ 13469 5
= 142 13470
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
imp 13468 13475
imp 13476 89
= 672 13449
imp 13478 89
all 13479
imp 13480 89
+ 13454 142
= 1671 13482
imp 13483 89
all 13484
imp 13485 89
imp 13486 89
imp 13481 13487
imp 13488 89
* 1115 1671
s 13490
= 3776 13491
imp 13492 89
all 13493
imp 13494 89
* 1 13491
+ 13496 479
= 1831 13497
imp 13498 89
all 13499
imp 13500 89
imp 13501 89
imp 13495 13502
imp 13503 89
= 7 13491
imp 13505 89
all 13506
imp 13507 89
+ 13496 5
= 1831 13509
imp 13510 89
all 13511
imp 13512 89
imp 13513 89
imp 13508 13514
imp 13515 89
imp 13516 9212
imp 13504 13517
* 1934 1831
s 13519
= 184 13520
imp 13521 89
all 13522
imp 13523 89
* 1 13520
+ 13525 17
= 2533 13526
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
imp 13524 13531
imp 13532 89
= 7 13520
imp 13534 89
all 13535
imp 13536 89
+ 13525 5
= 2533 13538
imp 13539 89
all 13540
imp 13541 89
imp 13542 89
imp 13537 13543
imp 13544 89
imp 13545 119
imp 13533 13546
all 13547
* 413 2533
s 13549
= 184 13550
imp 13551 89
all 13552
imp 13553 89
* 1 13550
+ 13555 17
= 3171 13556
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
imp 13554 13561
imp 13562 89
= 7 13550
imp 13564 89
all 13565
imp 13566 89
+ 13555 5
= 3171 13568
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 13567 13573
imp 13574 89
imp 13575 119
imp 13563 13576
all 13577
all 13578
= 3280 573
imp 13580 89
all 13581
imp 13582 89
imp 13583 89
imp 571 13584
imp 13585 89
= 3280 727
imp 13587 89
all 13588
imp 13589 89
imp 13590 89
imp 726 13591
imp 13592 89
imp 13593 119
imp 13586 13594
all 13595
all 13596
all 13597
spec 740 833 2307
spec 13598 800 13599
spec 13579 479 13600
spec 13548 127 13601
spec 13518 1 13602
mp 13489 13603 2307
mp 13462 13604 2307
subst 13477 127 1 13605 2307
intro 13606
* 6 1671
s 13608
= 184 13609
imp 13610 89
all 13611
imp 13612 89
* 1 13609
+ 13614 17
= 1831 13615
imp 13616 89
all 13617
imp 13618 89
imp 13619 89
imp 13613 13620
imp 13621 89
refl 479
law 13623
subst 6996 479 5 13447 13624
subst 13622 5 479 13625 2307
mp 13462 13607 13626
subst 13446 479 5 13447 13627
mp 12808 2307 13628
intro 13629
mp 13364 13431 13630
intro 13631
dne 13632
intro 13633
intro 13634
gen 13635
gen 13636
mp 13144 13362 13637
intro 13638
intro 13639
mp 13166 2307 2307
intro 13641
intro 13642
mp 13168 2307 13643
intro 13644
dne 13645
mp 13166 13640 13646
intro 13647
mp 13162 2307 2307
intro 13649
intro 13650
mp 13168 2307 13651
intro 13652
dne 13653
mp 13162 13648 13654
intro 13655
mp 13169 13656 2307
mp 13361 2307 13657
intro 13658
gen 13659
mp 13171 13354 13660
intro 13661
dne 13662
mp 13147 2307 13663
intro 13664
gen 13665
mp 13123 13140 13666
intro 13667
dne 13668
mp 13121 2307 13669
intro 13670
gen 13671
mp 13039 13110 13672
intro 13673
dne 13674
intro 13675
= 25 183
imp 13677 89
all 13678
imp 13679 89
imp 201 123
imp 13680 13681
spec 139 208 13296
spec 13682 17 13683
mp 117 13684 3498
mp 534 13685 2307
mp 394 13676 13686
intro 13687
intro 13688
gen 13689
mp 13058 13109 13690
mp 13042 13045 13691
intro 13692
intro 13693
intro 13694
gen 13695
gen 13696
gen 13697
gen 13698
mp 774 13033 13699
intro 13700
+ 581 5
= 13702 479
imp 13703 89
all 13704
imp 13705 89
imp 13706 89
imp 726 13707
imp 13708 89
+ 581 17
= 13710 479
imp 13711 89
all 13712
imp 13713 89
imp 13714 89
imp 571 13715
imp 13716 89
= 775 13149
imp 13718 89
all 13719
imp 13720 89
* 13149 1
+ 13722 127
= 13723 281
imp 13724 89
all 13725
imp 13726 89
imp 13727 89
imp 13721 13728
imp 13729 89
= 7 13149
imp 13731 89
all 13732
imp 13733 89
+ 13722 5
= 13735 281
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
imp 13734 13740
imp 13741 89
imp 13742 1454
imp 13730 13743
* 13176 1
+ 13745 17
= 13746 629
imp 13747 89
all 13748
imp 13749 89
imp 13750 89
imp 13180 13751
imp 13752 89
= 7 13176
imp 13754 89
all 13755
imp 13756 89
+ 13745 5
= 13758 629
imp 13759 89
all 13760
imp 13761 89
imp 13762 89
imp 13757 13763
imp 13764 89
imp 13765 119
imp 13753 13766
all 13767
= 697 800
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
imp 696 13773
imp 13774 89
= 419 800
imp 13776 89
all 13777
imp 13778 89
imp 13779 89
imp 417 13780
imp 13781 89
imp 13782 119
imp 13775 13783
all 13784
all 13785
spec 716 142 2307
spec 13786 266 13787
spec 13768 5 13788
spec 13744 1 13789
+ 13154 5
= 281 13791
imp 13792 89
all 13793
imp 13794 89
imp 13795 89
imp 13734 13796
imp 13797 89
imp 13798 13742
* 624 1
+ 13800 5
= 13801 629
imp 13802 89
all 13803
imp 13804 89
imp 13805 89
imp 628 13806
imp 13807 89
imp 638 13808
all 13809
= 800 273
imp 13811 89
all 13812
imp 13813 89
imp 13814 89
imp 271 13815
imp 13816 89
= 433 800
imp 13818 89
all 13819
imp 13820 89
imp 13821 89
imp 271 13822
imp 13823 89
imp 13817 13824
all 13825
all 13826
spec 721 142 2307
spec 13827 127 13828
spec 13810 17 13829
spec 13799 5 13830
mp 580 13831 2307
mp 13717 13790 13832
spec 13799 1 13830
mp 734 13834 2307
mp 13709 13833 13835
intro 13836
intro 13837
gen 13838
gen 13839
gen 13840
gen 13841
gen 13842
mp 741 13701 13843
intro 13844
mp 271 2307 2307
intro 13846
intro 13847
mp 279 2307 13848
intro 13849
dne 13850
mp 271 2307 13851
mp 277 2307 2307
intro 13853
intro 13854
mp 279 2307 13855
intro 13856
dne 13857
spec 13712 1 2307
* 539 5
+ 13860 17
= 13861 1
subst 2516 142 273 2307 7557
= 13861 42
= 581 572
spec 66 267 2307
spec 13865 1 13866
refl 433
law 13868
subst 13864 432 272 13867 13869
subst 13862 273 142 13863 13870
mp 434 13859 13871
intro 13872
mp 13714 2307 13873
intro 13874
gen 13875
mp 276 13858 13876
intro 13877
dne 13878
mp 437 13852 13879
intro 13880
intro 13881
gen 13882
gen 13883
gen 13884
gen 13885
mp 722 13845 13886
intro 13887
imp 683 89
all 13889
+ 678 17
= 679 13891
= 7543 4685
= 142 127
imp 13893 13894
spec 7549 17 7550
spec 13895 678 13896
+ 10367 142
= 13898 1
= 281 1
* 673 1
+ 13901 127
+ 10367 127
= 13902 13903
imp 394 1454
imp 136 13905
spec 229 5 2307
spec 13906 1 13907
= 775 673
imp 13909 89
all 13910
imp 13911 89
= 672 899
imp 13913 89
all 13914
imp 13915 89
+ 1039 127
= 13917 281
+ 13901 142
= 13919 281
imp 13920 219
imp 13918 13921
imp 13916 13922
= 3776 1115
imp 13924 89
all 13925
imp 13926 89
+ 1849 142
= 13928 629
* 899 1
+ 13930 479
= 13931 629
imp 13932 219
imp 13929 13933
imp 13927 13934
all 13935
= 4703 1934
imp 13937 89
all 13938
imp 13939 89
+ 3612 479
= 13941 800
* 1115 1
+ 13943 17
= 13944 800
imp 13945 219
imp 13942 13946
imp 13940 13947
all 13948
all 13949
= 672 2719
imp 13951 89
all 13952
imp 13953 89
+ 3808 127
= 13955 833
* 1934 1
+ 13957 17
= 13958 833
imp 13959 219
imp 13956 13960
imp 13954 13961
all 13962
all 13963
all 13964
all 7477
spec 691 479 2307
spec 13966 142 13967
spec 13965 17 13968
spec 13950 127 13969
spec 13936 1 13970
spec 13923 5 13971
mp 13912 13972 2307
mp 683 13973 2307
mp 680 13974 2307
mp 123 13908 13975
= 3776 899
imp 13977 89
all 13978
imp 13979 89
= 13898 281
= 13902 281
imp 13982 394
imp 13981 13983
imp 13980 13984
= 4703 1115
imp 13986 89
all 13987
imp 13988 89
+ 1849 479
= 13990 629
+ 13930 142
= 13992 629
imp 13993 219
imp 13991 13994
imp 13989 13995
all 13996
= 7521 1934
imp 13998 89
all 13999
imp 14000 89
+ 3612 281
= 14002 800
imp 14003 13946
imp 14001 14004
all 14005
all 14006
spec 13965 127 13968
spec 14007 17 14008
spec 13997 5 14009
spec 13985 1 14010
mp 677 14011 2307
mp 680 14012 2307
mp 683 14013 2307
mp 219 13976 14014
subst 1242 5 1 14015 6129
subst 1153 1 5 14016 7714
refl 13891
law 14018
subst 13904 5 1 14017 14019
= 1 13917
refl 682
law 14022
subst 14021 682 479 2307 14023
subst 13900 682 13891 14020 14024
subst 13899 479 13891 14025 2307
mp 13892 13897 14026
mp 10194 2307 14027
intro 14028
gen 14029
mp 13890 2307 14030
intro 14031
dne 14032
mp 37 2307 14033
intro 14034
gen 14035
mp 700 2307 14036
intro 14037
dne 14038
intro 14039
mp 708 2307 2307
intro 14041
intro 14042
mp 710 2307 14043
intro 14044
dne 14045
mp 708 14040 14046
intro 14047
mp 417 2307 2307
intro 14049
intro 14050
mp 710 2307 14051
intro 14052
dne 14053
mp 417 14048 14054
intro 14055
mp 711 14056 2307
intro 14057
mp 701 2307 2307
intro 14059
intro 14060
mp 703 2307 14061
intro 14062
dne 14063
mp 701 14058 14064
intro 14065
intro 9634
intro 14067
mp 703 2307 14068
intro 14069
dne 14070
mp 696 14066 14071
intro 14072
mp 704 14073 2307
intro 14074
intro 14075
gen 14076
gen 14077
gen 14078
gen 14079
mp 717 13888 14080
intro 14081
s 13898
+ 14083 1
= 14084 13898
imp 14085 89
all 14086
imp 14087 89
spec 196 679 2307
+ 13917 1
= 14090 13898
imp 14091 89
all 14092
imp 14093 89
= 14084 13917
imp 14095 89
all 14096
imp 14097 89
+ 10805 479
s 14099
+ 14100 1
* 899 17
+ 14102 142
= 14101 14103
imp 14104 89
all 14105
imp 14106 89
+ 14103 1
= 14108 5
imp 14109 89
all 14110
imp 14111 89
= 14101 5
imp 14113 89
all 14114
imp 14115 89
imp 14112 14116
imp 14107 14117
* 1115 142
+ 14119 281
s 14120
+ 14121 1
= 14122 17
imp 14123 89
all 14124
imp 14125 89
= 14122 5
imp 14127 89
all 14128
imp 14129 89
imp 123 14130
imp 14126 14131
all 14132
s 679
spec 140 14134 2307
spec 14133 682 14135
spec 14118 679 14136
+ 10367 673
+ 14138 1
= 14139 13917
imp 14140 89
all 14141
imp 14142 89
= 14084 14138
imp 14144 89
all 14145
imp 14146 89
+ 10805 899
= 14101 14148
imp 14149 89
all 14150
imp 14151 89
+ 14148 1
= 14153 5
imp 14154 89
all 14155
imp 14156 89
imp 14157 14116
imp 14152 14158
+ 678 671
spec 14133 14160 14135
spec 14159 682 14161
+ 10367 671
+ 14163 1
= 14164 14138
imp 14165 89
all 14166
imp 14167 89
= 14084 14163
imp 14169 89
all 14170
imp 14171 89
+ 10805 673
= 14101 14173
imp 14174 89
all 14175
imp 14176 89
+ 14173 1
= 14178 5
imp 14179 89
all 14180
imp 14181 89
imp 14182 14116
imp 14177 14183
+ 678 413
spec 14133 14185 14135
spec 14184 14160 14186
= 14134 14185
= 14083 1
imp 14189 14116
spec 125 14134 2307
spec 14190 14185 14191
= 1 14163
addS 678 127
law 14194
refl 14185
law 14196
subst 14193 14185 14134 14195 14197
mp 14188 14192 14198
mp 14172 14187 14199
+ 10367 1
= 14201 10367
imp 14202 89
all 14203
imp 14204 89
+ 10805 1
= 14206 10805
imp 14207 89
all 14208
imp 14209 89
+ 10805 5
= 14178 14211
imp 14212 89
all 14213
imp 14214 89
imp 7613 14215
imp 14210 14216
+ 14119 1
= 14218 14119
imp 14219 89
all 14220
imp 14221 89
+ 14119 17
+ 14223 1
+ 14119 5
= 14224 14225
imp 14226 89
all 14227
imp 14228 89
imp 123 14229
imp 14222 14230
all 14231
+ 12004 1
= 14233 127
imp 14234 89
all 14235
imp 14236 89
+ 12004 17
+ 14238 1
= 14239 150
imp 14240 89
all 14241
imp 14242 89
imp 123 14243
imp 14237 14244
all 14245
all 14246
spec 159 678 2307
spec 14247 678 14248
spec 14232 413 14249
spec 14217 671 14250
spec 107 678 2307
mp 14205 14251 14252
mp 677 14253 2307
mp 14168 14200 14254
mp 14147 14162 14255
+ 1039 1
= 14257 13917
imp 14258 89
all 14259
imp 14260 89
= 14139 1039
imp 14262 89
all 14263
imp 14264 89
= 14153 14102
imp 14266 89
all 14267
imp 14268 89
+ 14102 1
= 14270 5
imp 14271 89
all 14272
imp 14273 89
imp 14274 14157
imp 14269 14275
+ 14119 1115
+ 14277 1
= 14278 17
imp 14279 89
all 14280
imp 14281 89
= 14278 5
imp 14283 89
all 14284
imp 14285 89
imp 123 14286
imp 14282 14287
all 14288
spec 140 14160 2307
spec 14289 681 14290
spec 14276 682 14291
* 673 183
+ 14293 1
= 14294 1039
imp 14295 89
all 14296
imp 14297 89
= 14139 14293
imp 14299 89
all 14300
imp 14301 89
* 899 413
= 14153 14303
imp 14304 89
all 14305
imp 14306 89
+ 14303 1
= 14308 5
imp 14309 89
all 14310
imp 14311 89
imp 14312 14157
imp 14307 14313
* 671 6
spec 14289 14315 14290
spec 14314 681 14316
= 14160 14315
= 14138 1
imp 14319 14157
spec 125 14160 2307
spec 14320 14315 14321
= 1 14293
mulS 671 5
law 14324
refl 14315
law 14326
subst 14323 14315 14160 14325 14327
mp 14318 14322 14328
mp 14302 14317 14329
= 14308 1849
imp 14331 89
all 14332
imp 14333 89
imp 3489 14334
imp 10804 14335
= 7521 1115
imp 14337 89
all 14338
imp 14339 89
* 1115 17
+ 14341 1
= 14342 3612
imp 14343 89
all 14344
imp 14345 89
imp 123 14346
imp 14340 14347
all 14348
= 11904 127
imp 14350 89
all 14351
imp 14352 89
* 1934 17
+ 14354 1
= 14355 163
imp 14356 89
all 14357
imp 14358 89
imp 123 14359
imp 14353 14360
all 14361
all 14362
spec 172 671 2307
spec 14363 671 14364
spec 14349 6 14365
spec 14336 1 14366
mp 10800 14367 10843
mp 201 14368 2307
mp 14298 14330 14369
mp 14265 14292 14370
= 682 682
spec 14259 17 2307
mp 14372 14373 14023
intro 14374
mp 14261 14371 14375
mp 14143 14256 14376
mp 14098 14137 14377
= 682 679
= 13917 1
imp 14380 14112
spec 125 682 2307
spec 14381 679 14382
= 1 13898
refl 679
law 14385
subst 14384 679 479 2307 14386
subst 14380 479 679 14387 2307
mp 14379 14383 14388
mp 14094 14378 14389
mp 14088 14089 14390
intro 14391
imp 219 89
spec 669 1 2307
spec 668 5 14394
mp 14393 14395 2307
mp 201 14392 14396
intro 14397
dne 14398
intro 14399
intro 14400
intro 14401
gen 14402
gen 14403
gen 14404
gen 14405
gen 14406
gen 14407
mp 692 14082 14408
intro 14409
imp 1153 89
spec 225 1 2307
spec 224 5 14412
mp 219 14413 9343
imp 1454 136
spec 125 5 2307
spec 14415 1 14416
subst 1153 1 5 2307 7714
mp 119 14417 14418
mp 123 2307 14419
intro 14420
mp 14411 14414 14421
intro 14422
gen 14423
gen 14424
mp 670 14410 14425
intro 14426
+ 5 272
= 14428 142
spec 6486 272 2307
* 5 539
+ 17 14431
= 14432 1
spec 4245 272 4246
subst 14433 273 142 13863 14434
mp 14429 14430 14435
intro 14436
mp 6488 2307 14437
intro 14438
gen 14439
mp 276 13858 14440
intro 14441
dne 14442
intro 14443
gen 14444
gen 14445
gen 14446
gen 14447
mp 667 14427 14448
intro 14449
s 7501
* 14451 1
* 13149 17
s 14453
= 14452 14454
imp 14455 89
all 14456
imp 14457 89
imp 1406 14458
all 14459
imp 14460 89
all 14461
imp 219 483
imp 359 14463
all 14464
* 6 281
s 14466
* 14467 1
* 11521 17
s 14469
= 14468 14470
imp 14471 89
all 14472
imp 14473 89
imp 534 14474
all 14475
imp 14476 89
all 14477
imp 14478 89
imp 14465 14479
imp 474 14480
spec 553 17 2307
spec 14481 5 14482
mp 604 14483 2307
mp 611 14484 2307
+ 13154 127
= 5 14486
imp 14487 89
all 14488
imp 14489 89
imp 14490 89
imp 13721 14491
imp 14492 89
imp 809 12808
imp 793 14494
all 14495
all 14496
imp 14497 89
imp 14493 14498
imp 14499 89
imp 14500 89
all 14501
imp 14502 89
s 13860
* 538 479
+ 14505 17
* 14504 14506
+ 479 14507
= 14508 573
imp 14509 89
all 14510
imp 14511 89
imp 14512 89
imp 571 14513
imp 14514 89
* 13176 127
s 14516
* 13175 629
+ 14518 142
* 14517 14519
+ 629 14520
= 14521 631
imp 14522 89
all 14523
imp 14524 89
imp 14525 89
imp 628 14526
imp 14527 89
imp 638 14528
imp 622 14529
all 14530
all 14531
imp 14532 89
imp 14515 14533
imp 14534 89
s 432
* 266 142
+ 14537 5
* 14536 14538
+ 142 14539
spec 14501 14540 2307
= 25 538
imp 14542 89
all 14543
imp 14544 89
imp 136 11795
spec 190 5 2307
spec 14546 266 14547
= 143 538
imp 14549 89
all 14550
imp 14551 89
imp 3542 136
imp 7417 14553
= 143 17
imp 14555 89
all 14556
imp 14557 89
imp 123 745
imp 14558 14559
all 14560
spec 140 5 2307
spec 14561 127 14562
spec 14554 266 14563
mp 6402 14564 2307
+ 11410 1
= 14566 538
imp 14567 89
all 14568
imp 14569 89
= 143 11410
imp 14571 89
all 14572
imp 14573 89
* 51 479
= 3347 14575
imp 14576 89
all 14577
imp 14578 89
+ 14575 1
= 14580 5
imp 14581 89
all 14582
imp 14583 89
imp 14584 3542
imp 14579 14585
= 3360 17
imp 14587 89
all 14588
imp 14589 89
imp 123 3364
imp 14590 14591
all 14592
spec 140 127 2307
spec 14593 10957 14594
spec 14586 266 14595
= 127 10957
spec 9213 10957 9214
= 1 11410
spec 56 127 2307
refl 10957
law 14601
subst 14599 10957 127 14600 14602
mp 14597 14598 14603
mp 14574 14596 14604
= 143 142
imp 14606 89
all 14607
imp 14608 89
= 14580 678
imp 14610 89
all 14611
imp 14612 89
imp 3542 14613
imp 7369 14614
= 246 673
imp 14616 89
all 14617
imp 14618 89
+ 10469 1
= 14620 1039
imp 14621 89
all 14622
imp 14623 89
imp 123 14624
imp 14619 14625
all 14626
= 14620 163
imp 14628 89
all 14629
imp 14630 89
imp 123 14631
imp 604 14632
all 14633
all 14634
spec 172 51 2307
spec 14635 183 14636
spec 14627 127 14637
spec 14615 127 14638
spec 350 17 2307
mp 7365 14639 14640
spec 107 127 2307
mp 14609 14641 14642
mp 14570 14605 14643
mp 14552 14565 14644
mp 14545 14548 14645
mp 571 2307 14646
* 1 14538
+ 14648 142
* 14649 267
+ 14650 5
= 14540 14651
spec 14510 14649 2307
s 581
* 14654 14506
+ 479 14655
* 1 14506
+ 14657 479
* 14658 539
+ 14659 17
= 14656 14660
s 13722
* 13148 281
+ 14663 5
* 14662 14664
+ 281 14665
* 1 14664
+ 14667 281
* 14668 13149
+ 14669 5
= 14666 14670
all 14671
s 13745
* 13175 17
+ 14674 5
* 14673 14675
+ 17 14676
* 1 14675
+ 14678 17
* 14679 13176
+ 14680 5
= 14677 14681
all 14682
all 14683
spec 566 266 2307
spec 14684 142 14685
spec 14672 5 14686
spec 14661 1 14687
mp 14652 14653 14688
intro 14689
mp 14512 14647 14690
intro 14691
mp 14515 2307 14692
= 13800 14520
imp 14694 89
all 14695
imp 14696 89
* 12331 1
= 14698 5
imp 14699 89
all 14700
imp 14701 89
+ 800 5
= 14703 12368
imp 14704 89
all 14705
imp 14706 89
imp 14707 89
imp 12367 14708
imp 14709 89
imp 14702 14710
imp 12375 14711
+ 14663 127
* 14454 14713
= 184 12377
imp 14715 89
all 14716
imp 14717 89
+ 12382 17
= 833 14719
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
imp 14718 14724
imp 14725 89
* 12377 1
= 14727 5
imp 14728 89
all 14729
imp 14730 89
+ 833 5
= 14732 14719
imp 14733 89
all 14734
imp 14735 89
imp 14736 89
imp 14718 14737
imp 14738 89
imp 14731 14739
imp 14726 14740
all 14741
= 184 12925
imp 14743 89
all 14744
imp 14745 89
+ 12930 17
= 1671 14747
imp 14748 89
all 14749
imp 14750 89
imp 14751 89
imp 14746 14752
imp 14753 89
* 12925 1
= 14755 5
imp 14756 89
all 14757
imp 14758 89
+ 1671 5
= 14760 14747
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
imp 14746 14765
imp 14766 89
imp 14759 14767
imp 14754 14768
all 14769
all 14770
= 1831 573
imp 14772 89
all 14773
imp 14774 89
imp 14775 89
imp 571 14776
imp 14777 89
+ 1831 5
= 14779 573
imp 14780 89
all 14781
imp 14782 89
imp 14783 89
imp 571 14784
imp 14785 89
imp 585 14786
imp 14778 14787
all 14788
all 14789
all 14790
spec 599 281 2307
spec 14791 479 14792
spec 14771 5 14793
spec 14742 1 14794
spec 14712 14714 14795
mp 638 14796 2307
= 13800 14517
imp 14798 89
all 14799
imp 14800 89
* 899 629
s 14802
* 14803 142
s 14804
= 14698 14805
imp 14806 89
all 14807
imp 14808 89
* 14805 5
= 14698 14810
imp 14811 89
all 14812
imp 14813 89
imp 14809 14814
= 14727 17
imp 14816 89
all 14817
imp 14818 89
= 14727 69
imp 14820 89
all 14821
imp 14822 89
imp 14819 14823
all 14824
spec 379 14451 2307
spec 14825 14454 14826
spec 14815 14713 14827
* 6 629
s 14829
* 14830 1
= 14831 14805
imp 14832 89
all 14833
imp 14834 89
imp 6957 14835
spec 14836 5 2307
mp 622 14837 2307
mp 14801 14828 14838
mp 14697 14797 14839
intro 14840
intro 14841
gen 14842
gen 14843
mp 14532 14693 14844
intro 14845
mp 14535 14541 14846
intro 14847
mp 14503 2307 14848
intro 14849
gen 14850
mp 14462 14485 14851
intro 14852
dne 14853
intro 14854
intro 14855
intro 14856
gen 14857
gen 14858
gen 14859
gen 14860
mp 662 14450 14861
intro 14862
mp 571 2307 2307
intro 14864
intro 14865
mp 579 2307 14866
intro 14867
dne 14868
mp 571 2307 14869
mp 577 2307 2307
intro 14871
intro 14872
mp 579 2307 14873
intro 14874
dne 14875
+ 281 17
= 14877 14486
imp 14878 89
all 14879
imp 14880 89
= 13722 17
imp 14882 89
all 14883
+ 629 127
+ 13181 142
= 14885 14886
imp 14887 89
all 14888
imp 14889 89
* 8 13149
+ 14891 127
= 14877 14892
spec 14888 8 2307
* 18 13176
+ 14895 142
= 4685 14896
* 5 13149
+ 14898 127
subst 4936 281 14899 2307 4950
* 17 13176
+ 14901 142
+ 14902 1
= 14903 14896
* 13176 5
= 1 14905
refl 13722
law 14907
subst 14906 13722 17 2307 14908
subst 1222 17 13722 14909 4076
+ 14902 14905
= 14911 1
* 1 5941
* 5 5941
* 5 479
+ 14915 127
+ 14914 14916
+ 5 14917
+ 6182 14918
+ 14913 14919
+ 1 14920
= 1 14896
= 14896 1
+ 14914 14915
+ 5 14924
+ 6182 14925
+ 14913 14926
+ 1 14927
+ 14928 127
* 5 4057
* 17 4057
+ 14931 8214
+ 17 14932
+ 8351 14933
+ 14930 14934
+ 5 14935
+ 14936 142
= 14937 1
+ 14927 127
+ 1 14939
+ 14935 142
+ 5 14941
= 14942 8
= 14941 1
+ 14926 127
+ 14913 14945
+ 14934 142
+ 14930 14947
+ 14930 1
= 14948 14949
= 14947 1
+ 14925 127
+ 6182 14952
+ 14933 142
+ 8351 14954
+ 8351 1
= 14955 14956
= 14954 1
+ 14924 127
+ 5 14959
+ 14932 142
+ 17 14961
= 14962 25
+ 14932 1
+ 8214 1
+ 14931 14965
= 14964 14966
* 281 629
* 127 14968
+ 14969 5
+ 14970 1
+ 14969 8
= 14971 14972
all 14973
spec 23 14914 2307
spec 14974 14915 14975
spec 14967 127 14976
refl 14960
law 14978
subst 14963 14959 14917 14977 14979
+ 14933 1
+ 17 14964
= 14981 14982
= 174 5262
all 14984
spec 23 5 2307
spec 14985 14924 14986
spec 14983 127 14987
subst 14958 14960 14918 14980 14988
refl 14953
law 14990
subst 14957 14952 14918 14989 14991
+ 14934 1
+ 8351 14981
= 14993 14994
+ 8353 5
+ 14996 1
+ 8353 8
= 14997 14998
all 14999
spec 23 6182 2307
spec 15000 14925 15001
spec 14995 127 15002
subst 14951 14953 14919 14992 15003
refl 14946
law 15005
subst 14950 14945 14919 15004 15006
+ 14935 1
+ 14930 14993
= 15008 15009
* 17 14968
+ 15011 5
+ 15012 1
+ 15011 8
= 15013 15014
all 15015
spec 23 14913 2307
spec 15016 14926 15017
spec 15010 127 15018
subst 14944 14946 14920 15007 15019
refl 14940
law 15021
subst 14943 14939 14920 15020 15022
+ 14936 1
+ 5 15008
= 15024 15025
spec 22 14927 2951
spec 15026 127 15027
subst 14938 14940 14921 15023 15028
= 14896 7543
= 14895 1
+ 5941 479
+ 51 15032
* 13 15033
+ 4057 281
+ 51 15035
* 3758 15036
= 15037 1
+ 14913 6182
+ 1 15039
+ 15040 14925
+ 14930 8351
+ 5 15042
+ 15043 14933
= 15044 1
+ 15039 14925
+ 1 15046
+ 15042 14933
+ 5 15048
= 15049 8
+ 15042 1
+ 14930 14956
= 15051 15052
spec 15016 6182 15017
spec 15053 14925 15054
refl 15047
law 15056
subst 15050 15046 14927 15055 15057
+ 15043 1
+ 5 15051
= 15059 15060
spec 22 15039 2951
spec 15061 14925 15062
subst 15045 15047 14928 15058 15063
* 1 15033
* 5 15033
+ 15065 15066
* 5 15036
* 17 15036
+ 15068 15069
= 15070 1
+ 15040 15066
+ 15043 15069
= 15073 15059
= 15069 1
* 5 51
* 5 15032
+ 15076 15077
* 17 15035
+ 5714 15079
= 15080 1
+ 5 15077
+ 17 15079
= 15083 25
+ 4057 1
* 17 15085
+ 14931 70
= 15086 15087
* 127 8
+ 163 368
= 15089 15090
all 15091
spec 74 5 2307
spec 15092 5941 15093
spec 15088 479 15094
refl 15082
law 15096
subst 15084 15077 14924 15095 15097
+ 1 15079
= 15080 15099
spec 53 5 2307
refl 15078
law 15102
subst 15100 15076 5 15101 15103
subst 15081 15082 14925 15098 15104
* 17 246
+ 5714 70
= 15106 15107
spec 15092 51 15093
spec 15108 15032 15109
subst 15075 15078 14925 15105 15110
refl 15072
law 15112
subst 15074 15066 14925 15111 15113
+ 1 15069
= 15070 15115
= 15068 1
* 1 15032
+ 52 15118
* 5 15035
+ 15076 15120
= 15121 1
+ 1 15118
+ 5 15120
= 15124 8
* 5 15085
+ 14930 59
= 15126 15127
spec 74 1 2307
spec 73 5941 15129
spec 15128 479 15130
refl 15123
law 15132
subst 15125 15118 15039 15131 15133
+ 1 15120
= 15121 15135
spec 53 1 2307
refl 15119
law 15138
subst 15136 52 1 15137 15139
subst 15122 15123 15040 15134 15140
* 5 246
+ 15076 59
= 15142 15143
spec 73 51 15129
spec 15144 15032 15145
subst 15117 15119 15040 15141 15146
refl 15067
law 15148
subst 15116 15065 15040 15147 15149
subst 15071 15072 15041 15114 15150
* 3758 1
+ 59 70
= 15152 15153
spec 80 1 2307
spec 79 5 15155
spec 15154 15033 15156
subst 15038 15067 15041 15151 15157
subst 15038 15041 14928 15064 15158
* 13 13149
* 3758 13176
= 15161 15152
= 13176 1
+ 15032 51
+ 15035 51
= 15165 1
+ 51 479
+ 5941 15167
+ 4057 246
+ 51 15085
= 15169 15170
+ 14968 8
+ 14968 1
+ 5 15173
= 15172 15174
all 15175
spec 34 5941 2307
spec 15176 51 15177
spec 15171 479 15178
+ 479 51
+ 5941 15180
+ 281 51
+ 4057 15182
= 15183 15085
spec 8705 51 8706
refl 15181
law 15186
subst 15184 15180 15167 15185 15187
+ 15035 1
+ 4057 3360
= 15189 15190
+ 14968 5
+ 15192 1
= 15193 15172
all 15194
spec 23 5941 2307
spec 15195 479 15196
spec 15191 51 15197
subst 15166 15181 15168 15188 15198
subst 15166 15168 15033 15179 15199
s 15032
= 1 15165
+ 15032 0
s 15203
+ 15035 0
s 15205
= 15206 208
add0 15032
law 15208
refl 15204
law 15210
subst 15207 15203 15032 15209 15211
addS 15032 0
law 15213
subst 15166 15204 15201 15212 15214
refl 15164
law 15216
subst 15202 15164 15201 15215 15217
= 13176 208
= 13175 1
+ 51 142
* 15221 479
* 15167 281
= 15223 1
+ 479 5941
spec 8705 5941 8706
+ 14575 5941
* 51 281
+ 15228 4057
+ 1 4057
= 15229 15230
spec 56 479 2307
refl 15227
law 15233
subst 15231 14575 479 15232 15234
* 15167 1
+ 55 1311
= 15236 15237
* 2799 1
+ 55 59
= 15239 15240
all 15241
spec 80 51 2307
spec 15242 142 15243
spec 15238 479 15244
subst 15224 15227 15225 15235 15245
subst 15224 15225 15032 15226 15246
= 13175 8237
= 673 1
+ 142 51
spec 8343 51 8344
= 1 15180
= 15180 1
+ 142 0
s 15254
+ 479 0
s 15256
= 15257 208
add0 142
law 15259
refl 15255
law 15261
subst 15258 15254 142 15260 15262
addS 142 0
law 15264
subst 15253 15255 671 15263 15265
refl 15250
law 15267
subst 15252 15250 671 15266 15268
subst 15249 15250 15221 15251 15269
refl 13148
law 15271
subst 15248 671 15221 15270 15272
subst 15220 15222 15032 15247 15273
refl 13149
law 15275
subst 15219 13148 15032 15274 15276
subst 15163 15201 15164 15218 15277
subst 15163 15164 15033 15200 15278
refl 15160
law 15280
subst 15162 13149 15033 15279 15281
= 14895 13181
refl 14891
law 15284
subst 15283 8 13 5255 15285
subst 15031 15160 15034 15282 15286
subst 15031 15034 14928 15159 15287
refl 14892
law 15289
subst 15030 14891 14928 15288 15290
subst 14923 14929 14921 15029 15291
subst 14922 14892 14921 15292 15290
+ 14918 15040
+ 8214 142
+ 14931 15295
+ 17 15296
+ 15297 15043
= 15298 1
+ 6182 14917
+ 14913 15300
+ 1 15301
+ 5 15302
+ 8351 15296
+ 14930 15304
+ 5 15305
+ 17 15306
= 15307 1
+ 5 15301
+ 1 15309
+ 17 15305
+ 5 15311
= 15312 8
= 15311 1
+ 5 15300
+ 14913 15315
+ 17 15304
+ 14930 15317
= 15318 14949
+ 17 14956
+ 8351 25
= 15320 15321
spec 5265 6182 5266
spec 15322 14917 15323
refl 15316
law 15325
subst 15319 15315 14919 15324 15326
+ 17 14949
+ 14930 25
= 15328 15329
spec 5265 14913 5266
spec 15330 15300 15331
subst 15314 15316 14920 15327 15332
refl 15310
law 15334
subst 15313 15309 14920 15333 15335
spec 5265 1 5266
spec 32 15301 15337
subst 15308 15310 14921 15336 15338
+ 14917 15040
+ 5 15340
+ 15296 15043
+ 17 15342
= 15343 25
= 15342 1
+ 6182 14916
+ 14913 15346
+ 1 15347
+ 14914 15348
+ 8351 15295
+ 14930 15350
+ 5 15351
+ 14931 15352
= 15353 1
+ 14914 15347
+ 1 15355
+ 14931 15351
+ 5 15357
= 15358 8
= 15357 1
+ 14914 15346
+ 14913 15361
+ 14931 15350
+ 14930 15363
= 15364 14949
+ 14931 14956
+ 14931 1
+ 8351 15367
= 15366 15368
+ 14969 1
+ 5 15370
= 14972 15371
all 15372
spec 34 14914 2307
spec 15373 6182 15374
spec 15369 14916 15375
refl 15362
law 15377
subst 15365 15361 15300 15376 15378
+ 14931 14949
+ 14930 15367
= 15380 15381
spec 15373 14913 15374
spec 15382 15346 15383
subst 15360 15362 15301 15379 15384
refl 15356
law 15386
subst 15359 15355 15301 15385 15387
+ 14931 8
+ 5 15367
= 15389 15390
spec 15373 1 15374
spec 15391 15347 15392
subst 15354 15356 15302 15388 15393
+ 14916 15040
+ 14914 15395
+ 15295 15043
+ 14931 15397
= 15398 15367
= 15397 1
+ 6182 127
+ 14913 15401
+ 1 15402
+ 14915 15403
+ 8351 142
+ 14930 15405
+ 5 15406
+ 8214 15407
= 15408 1
+ 14915 15402
+ 1 15410
+ 8214 15406
+ 5 15412
= 15413 8
= 15412 1
+ 14915 15401
+ 14913 15416
+ 8214 15405
+ 14930 15418
= 15419 14949
+ 8214 14956
+ 8351 14965
= 15421 15422
+ 8280 8
+ 8280 1
+ 5 15425
= 15424 15426
all 15427
spec 34 14915 2307
spec 15428 6182 15429
spec 15423 127 15430
refl 15417
law 15432
subst 15420 15416 15346 15431 15433
+ 8214 14949
+ 14930 14965
= 15435 15436
spec 15428 14913 15429
spec 15437 15401 15438
subst 15415 15417 15347 15434 15439
refl 15411
law 15441
subst 15414 15410 15347 15440 15442
+ 8214 8
+ 5 14965
= 15444 15445
spec 15428 1 15429
spec 15446 15402 15447
subst 15409 15411 15348 15443 15448
+ 127 15040
+ 14915 15450
+ 142 15043
+ 8214 15452
= 15453 14965
= 15452 1
+ 127 15039
+ 1 15456
+ 142 15042
+ 5 15458
= 15459 8
= 15458 1
+ 127 6182
+ 14913 15462
+ 142 8351
+ 14930 15464
= 15465 14949
spec 8222 6182 8223
refl 15463
law 15468
subst 15466 15462 15401 15467 15469
+ 142 14949
+ 14930 143
= 15471 15472
+ 479 8
+ 5 3347
= 15474 15475
all 15476
spec 34 127 2307
spec 15477 14913 15478
spec 15473 6182 15479
subst 15461 15463 15402 15470 15480
refl 15457
law 15482
subst 15460 15456 15402 15481 15483
+ 142 8
+ 5 143
= 15485 15486
spec 15477 1 15478
spec 15487 15039 15488
subst 15455 15457 15403 15484 15489
refl 15451
law 15491
subst 15454 15450 15403 15490 15492
+ 15295 1
+ 8214 143
= 15494 15495
+ 8280 5
+ 15497 1
= 15498 15424
all 15499
spec 23 14915 2307
spec 15500 127 15501
spec 15496 15040 15502
subst 15400 15451 15404 15493 15503
subst 15400 15404 15348 15449 15504
refl 15396
law 15506
subst 15399 15395 15348 15505 15507
+ 15296 1
+ 14931 15494
= 15509 15510
spec 14974 14916 14975
spec 15511 15040 15512
subst 15345 15396 15349 15508 15513
subst 15345 15349 15302 15394 15514
refl 15341
law 15516
subst 15344 15340 15302 15515 15517
+ 15297 1
+ 17 15509
= 15519 15520
spec 14985 14917 14986
spec 15521 15040 15522
subst 15299 15341 15303 15518 15523
subst 15299 15303 14921 15339 15524
+ 14918 13722
+ 15297 14905
= 15527 15519
= 14905 1
* 15033 1
* 15036 5
= 15531 1
* 15032 1
+ 55 15533
* 15035 5
+ 247 15535
= 15536 1
+ 1 15533
+ 5 15535
= 15539 8
= 15535 1
+ 6231 1311
* 4057 5
+ 15543 6023
= 15544 1
+ 14913 1311
+ 14930 6023
= 15547 14949
= 3393 8237
spec 66 479 2307
spec 15549 1 15550
refl 15546
law 15552
subst 15548 1311 6182 15551 15553
= 15544 9363
= 15543 1
* 142 6182
* 479 8351
= 15558 1
* 2912 479
* 14915 1
* 5 1311
= 15561 15562
spec 85 142 6301
spec 15563 479 15564
* 1344 479
* 1309 281
= 15567 8237
spec 6183 1 6184
refl 15566
law 15570
subst 15568 1344 2912 15569 15571
= 1 15567
spec 9748 1 9749
spec 6216 479 15574
subst 15573 15566 15557 15575 15571
subst 15559 15566 15560 15572 15576
subst 15559 15560 14913 15565 15577
* 479 6023
= 15579 1311
refl 6232
law 15581
subst 15580 1311 6182 15551 15582
* 4057 1
* 479 3393
= 15584 15585
spec 9748 479 9749
spec 15586 1 15587
subst 15556 6232 15557 15583 15588
subst 15556 15557 14913 15578 15589
refl 15542
law 15591
subst 15555 6231 14913 15590 15592
subst 15545 15546 15039 15554 15593
* 15035 1
+ 15584 3393
= 15595 15596
* 15192 1
* 14968 1
+ 15599 59
= 15598 15600
all 15601
spec 80 5941 2307
spec 15602 479 15603
spec 15597 1 15604
subst 15541 15542 15039 15594 15605
refl 15538
law 15607
subst 15540 15533 15039 15606 15608
+ 1 15535
= 15536 15610
spec 56 1 2307
refl 15534
law 15613
subst 15611 55 1 15612 15614
subst 15537 15538 15040 15609 15615
* 15036 1
+ 55 15595
= 15617 15618
spec 15242 15032 15243
spec 15619 1 15620
subst 15532 15534 15040 15616 15621
= 14905 64
subst 15623 13149 15033 15279 14908
subst 15529 15530 15040 15622 15624
refl 15526
law 15626
subst 15528 13722 15040 15625 15627
+ 1 14905
= 14911 15629
= 14902 1
= 14902 7543
= 14901 1
= 14901 70
refl 14898
law 15635
subst 15634 13149 15033 15279 15636
subst 15633 15066 14925 15111 15637
refl 14899
law 15639
subst 15632 14898 14925 15638 15640
subst 15631 14952 14918 14989 15641
+ 14899 13722
refl 15643
law 15644
subst 15630 14899 14918 15642 15645
subst 14912 15526 15294 15628 15646
subst 14912 15294 14921 15525 15647
subst 14912 14921 14892 15293 15648
subst 14904 13722 17 14910 15649
subst 14897 14899 281 14900 15650
mp 14893 14894 15651
intro 15652
mp 14890 2307 15653
intro 15654
gen 15655
mp 14884 2307 15656
intro 15657
dne 15658
mp 14881 2307 15659
intro 15660
gen 15661
mp 576 14876 15662
intro 15663
dne 15664
mp 590 14870 15665
intro 15666
intro 15667
intro 15668
gen 15669
gen 15670
gen 15671
gen 15672
gen 15673
mp 600 14863 15674
intro 15675
* 776 1439
+ 127 15677
= 15678 1
* 1 2303
* 127 127
* 17 15681
* 1 15682
+ 17 1575
+ 5 15684
+ 15683 15685
+ 6284 15686
+ 15680 15687
+ 64 15688
* 5 1439
+ 15690 127
* 15691 671
+ 15692 17
= 1 15693
= 15693 1
+ 15683 15684
+ 6284 15696
+ 15680 15697
+ 64 15698
+ 15699 5
* 5 1570
* 142 142
* 127 15702
* 5 15703
+ 127 5659
+ 15704 15705
+ 6187 15706
+ 15701 15707
+ 5554 15708
+ 15709 17
= 15710 1
+ 15698 5
+ 64 15712
+ 15708 17
+ 5554 15714
+ 5554 1
= 15715 15716
= 15714 1
+ 15697 5
+ 15680 15719
+ 15707 17
+ 15701 15721
+ 15701 1
= 15722 15723
= 15721 1
+ 15696 5
+ 6284 15726
+ 15706 17
+ 6187 15728
+ 6187 1
= 15729 15730
= 15728 1
+ 15684 5
+ 15683 15733
+ 15705 17
+ 15704 15735
+ 15704 1
= 15736 15737
= 15735 1
+ 5 1575
+ 17 15740
+ 127 25
+ 17 128
= 15742 15743
all 15487
spec 34 17 2307
spec 15745 5 15746
spec 15744 1575 15747
+ 1575 5
+ 17 15749
+ 5659 17
+ 127 15751
= 15752 128
+ 5659 1
+ 1 5659
= 15754 15755
spec 15 1575 2307
spec 15756 5 15757
refl 15750
law 15759
subst 15753 15749 15740 15758 15760
+ 15705 1
+ 127 15754
= 15762 15763
= 9109 15485
all 15765
spec 23 17 2307
spec 15766 1575 15767
spec 15764 5 15768
subst 15739 15750 15741 15761 15769
subst 15739 15741 15685 15748 15770
refl 15734
law 15772
subst 15738 15733 15685 15771 15773
+ 15706 1
+ 15704 15762
= 15775 15776
* 479 479
* 142 15778
* 17 15779
+ 15780 5
+ 15781 1
+ 15780 8
= 15782 15783
all 15784
spec 23 15683 2307
spec 15785 15684 15786
spec 15777 5 15787
subst 15732 15734 15686 15774 15788
refl 15727
law 15790
subst 15731 15726 15686 15789 15791
+ 15707 1
+ 6187 15775
= 15793 15794
* 17 5941
+ 15796 5
+ 15797 1
+ 15796 8
= 15798 15799
all 15800
spec 23 6284 2307
spec 15801 15696 15802
spec 15795 5 15803
subst 15725 15727 15687 15792 15804
refl 15720
law 15806
subst 15724 15719 15687 15805 15807
+ 15708 1
+ 15701 15793
= 15809 15810
* 17 2824
+ 15812 5
+ 15813 1
+ 15812 8
= 15814 15815
all 15816
spec 23 15680 2307
spec 15817 15697 15818
spec 15811 5 15819
subst 15718 15720 15688 15808 15820
refl 15713
law 15822
subst 15717 15712 15688 15821 15823
+ 15709 1
+ 5554 15809
= 15825 15826
+ 15749 1
+ 1575 8
= 15828 15829
all 15830
spec 23 64 2307
spec 15831 15698 15832
spec 15827 5 15833
subst 15711 15713 15689 15824 15834
= 15693 42
= 15692 1
+ 6284 17
+ 64 15838
+ 51 127
* 15839 15840
+ 6187 127
+ 5554 15842
* 15843 15221
= 15844 1
+ 64 15680
+ 15846 15697
+ 5554 15701
+ 15848 1
+ 5554 15723
= 15849 15850
spec 15831 15680 15832
spec 15851 15697 15852
* 64 15840
* 15838 15840
+ 15854 15855
* 5554 15221
* 15842 15221
+ 15857 15858
= 15859 1
+ 15846 15855
+ 15848 15858
= 15862 15849
= 15858 1
+ 6284 15683
+ 15865 15684
+ 6187 15704
+ 15867 1
+ 6187 15737
= 15868 15869
spec 15801 15683 15802
spec 15870 15684 15871
* 6284 15840
* 17 15840
+ 15873 15874
* 6187 15221
* 127 15221
+ 15876 15877
= 15878 1
+ 15865 15874
+ 15867 15877
= 15881 15868
= 15877 1
+ 5714 1575
* 127 51
+ 15885 5659
= 15886 15755
refl 15884
law 15888
subst 15887 5714 17 5715 15889
* 127 246
+ 15885 368
= 15891 15892
* 142 8
+ 1342 1344
= 15894 15895
all 15896
spec 74 17 2307
spec 15897 51 15898
spec 15893 127 15899
subst 15883 15884 15684 15890 15900
refl 15880
law 15902
subst 15882 15874 15684 15901 15903
+ 1 15877
= 15878 15905
= 15876 1
* 6284 51
* 6284 127
+ 15908 15909
* 6187 51
* 6187 142
+ 15911 15912
= 15913 1
+ 6284 15909
+ 6187 15912
= 15916 15730
= 15912 1
* 1575 127
* 1 15919
* 5659 142
* 5 15921
= 15922 59
spec 6353 127 6354
refl 15920
law 15925
subst 15923 15919 15682 15924 15926
* 6187 1
* 5 6351
= 15928 15929
spec 85 1575 6301
spec 15930 127 15931
subst 15918 15920 15683 15927 15932
refl 15915
law 15934
subst 15917 15909 15683 15933 15935
+ 1 15912
= 15913 15937
spec 53 6284 2307
refl 15910
law 15940
subst 15938 15908 6284 15939 15941
subst 15914 15915 15865 15936 15942
* 6187 246
+ 15911 15928
= 15944 15945
* 15796 8
* 15796 5
* 15796 1
+ 15948 15949
= 15947 15950
all 15951
spec 74 6284 2307
spec 15952 51 15953
spec 15946 127 15954
subst 15907 15910 15865 15943 15955
refl 15875
law 15957
subst 15906 15873 15865 15956 15958
subst 15879 15880 15866 15904 15959
* 15842 1
+ 15928 368
= 15961 15962
* 15797 1
+ 15949 59
= 15964 15965
all 15966
spec 80 6284 2307
spec 15967 17 15968
spec 15963 15840 15969
subst 15864 15875 15866 15960 15970
subst 15864 15866 15697 15872 15971
refl 15861
law 15973
subst 15863 15855 15697 15972 15974
+ 1 15858
= 15859 15976
= 15857 1
* 64 51
* 64 127
+ 15979 15980
* 5554 51
* 5554 142
+ 15982 15983
= 15984 1
+ 64 15980
+ 5554 15983
= 15987 15716
* 5554 1
* 5 70
= 15989 15990
spec 85 5 6301
spec 15991 127 15992
refl 15986
law 15994
subst 15988 15980 15680 15993 15995
+ 1 15983
= 15984 15997
spec 53 64 2307
refl 15981
law 16000
subst 15998 15979 64 15999 16001
subst 15985 15986 15846 15996 16002
* 5554 246
+ 15982 15989
= 16004 16005
* 1575 8
* 1575 5
+ 16008 6323
= 16007 16009
all 16010
spec 74 64 2307
spec 16011 51 16012
spec 16006 127 16013
subst 15978 15981 15846 16003 16014
refl 15856
law 16016
subst 15977 15854 15846 16015 16017
subst 15860 15861 15847 15975 16018
* 15843 1
+ 15989 15961
= 16020 16021
* 15749 1
+ 6323 59
= 16023 16024
all 16025
spec 80 64 2307
spec 16026 15838 16027
spec 16022 15840 16028
subst 15845 15856 15847 16019 16029
subst 15845 15847 15699 15853 16030
* 15839 413
* 15843 671
= 16033 16020
= 671 1
+ 127 51
spec 8222 51 8223
= 1 15250
= 15250 1
s 6903
= 15255 208
refl 16040
law 16042
subst 16041 6903 127 6905 16043
addS 127 0
law 16045
subst 16039 16040 413 16044 16046
refl 16036
law 16048
subst 16038 16036 413 16047 16049
subst 16035 16036 15840 16037 16050
refl 16032
law 16052
subst 16034 413 15840 16051 16053
* 1 671
= 15692 16055
= 15691 1
+ 64 6284
+ 16058 17
+ 5554 6187
+ 16060 1
+ 5554 15730
= 16061 16062
spec 15831 6284 15832
spec 16063 17 16064
= 15691 4685
= 15690 1
* 1 15740
* 5 25
+ 5554 59
= 16069 16070
spec 73 5 15129
spec 16071 1575 16072
= 15690 59
= 1439 1
= 1439 42
refl 556
law 16077
subst 16076 463 1575 6293 16078
subst 16075 15749 15740 15758 16079
refl 559
law 16081
subst 16074 556 15740 16080 16082
subst 16067 16068 16058 16073 16083
refl 560
law 16085
subst 16066 559 16058 16084 16086
subst 16057 16059 15839 16065 16087
refl 561
law 16089
subst 16056 560 15839 16088 16090
subst 15837 16032 15841 16054 16091
subst 15837 15841 15699 16031 16092
refl 562
law 16094
subst 15836 561 15699 16093 16095
subst 15695 15700 15689 15835 16096
subst 15694 562 15689 16097 16095
+ 15683 15740
+ 6284 16099
+ 15680 16100
+ 64 16101
+ 17 16102
+ 17 5659
+ 15704 16104
+ 6187 16105
+ 15701 16106
+ 5554 16107
+ 127 16108
= 16109 1
+ 17 16101
+ 64 16111
+ 127 16107
+ 5554 16113
= 16114 15716
= 16113 1
+ 17 16100
+ 15680 16117
+ 127 16106
+ 15701 16119
= 16120 15723
= 16119 1
+ 17 16099
+ 6284 16123
+ 127 16105
+ 6187 16125
= 16126 15730
= 16125 1
+ 15683 15741
+ 127 16104
+ 15704 16130
= 16131 15737
refl 16129
law 16133
subst 16132 15741 15685 15748 16134
+ 127 15737
+ 15704 128
= 16136 16137
spec 15745 15683 15746
spec 16138 15740 16139
subst 16128 16129 15686 16135 16140
refl 16124
law 16142
subst 16127 16123 15686 16141 16143
+ 127 15730
+ 6187 128
= 16145 16146
spec 15745 6284 15746
spec 16147 16099 16148
subst 16122 16124 15687 16144 16149
refl 16118
law 16151
subst 16121 16117 15687 16150 16152
+ 127 15723
+ 15701 128
= 16154 16155
spec 15745 15680 15746
spec 16156 16100 16157
subst 16116 16118 15688 16153 16158
refl 16112
law 16160
subst 16115 16111 15688 16159 16161
+ 127 15716
+ 5554 128
= 16163 16164
spec 15745 64 15746
spec 16165 16101 16166
subst 16110 16112 15689 16162 16167
= 15678 128
= 15677 1
+ 1 2312
+ 51 16171
* 16172 15740
+ 5 5899
+ 51 16174
* 16175 16104
= 16176 1
+ 15680 15865
+ 64 16178
+ 15740 16179
+ 15701 15867
+ 5554 16181
+ 16104 16182
= 16183 1
+ 15683 1575
+ 6284 16185
+ 15680 16186
+ 64 16187
+ 5 16188
+ 15704 5659
+ 6187 16190
+ 15701 16191
+ 5554 16192
+ 17 16193
= 16194 1
+ 5 16187
+ 64 16196
+ 17 16192
+ 5554 16198
= 16199 15716
= 16198 1
+ 5 16186
+ 15680 16202
+ 17 16191
+ 15701 16204
= 16205 15723
= 16204 1
+ 5 16185
+ 6284 16208
+ 17 16190
+ 6187 16210
= 16211 15730
+ 17 15737
+ 15704 25
= 16213 16214
spec 5265 15683 5266
spec 16215 1575 16216
refl 16209
law 16218
subst 16212 16208 16099 16217 16219
+ 17 15730
+ 6187 25
= 16221 16222
spec 5265 6284 5266
spec 16223 16185 16224
subst 16207 16209 16100 16220 16225
refl 16203
law 16227
subst 16206 16202 16100 16226 16228
+ 17 15723
+ 15701 25
= 16230 16231
spec 5265 15680 5266
spec 16232 16186 16233
subst 16201 16203 16101 16229 16234
refl 16197
law 16236
subst 16200 16196 16101 16235 16237
+ 17 15716
+ 5554 25
= 16239 16240
spec 5265 64 5266
spec 16241 16187 16242
subst 16195 16197 16102 16238 16243
+ 1575 16179
+ 5 16245
+ 5659 16182
+ 17 16247
= 16248 25
= 16247 1
+ 1575 16178
+ 64 16251
+ 5659 16181
+ 5554 16253
= 16254 15716
= 16253 1
+ 1575 15865
+ 15680 16257
+ 5659 15867
+ 15701 16259
= 16260 15723
= 16259 1
+ 1575 15683
+ 6284 16263
+ 5659 15704
+ 6187 16265
= 16266 15730
spec 15756 15683 15757
refl 16264
law 16269
subst 16267 16263 16185 16268 16270
+ 5659 15730
+ 6187 15754
= 16272 16273
+ 5941 8
+ 5941 1
+ 5 16276
= 16275 16277
all 16278
spec 34 1575 2307
spec 16279 6284 16280
spec 16274 15683 16281
subst 16262 16264 16186 16271 16282
refl 16258
law 16284
subst 16261 16257 16186 16283 16285
+ 5659 15723
+ 15701 15754
= 16287 16288
spec 16279 15680 16280
spec 16289 15865 16290
subst 16256 16258 16187 16286 16291
refl 16252
law 16293
subst 16255 16251 16187 16292 16294
+ 5659 15716
+ 5554 15754
= 16296 16297
spec 16279 64 16280
spec 16298 16178 16299
subst 16250 16252 16188 16295 16300
refl 16246
law 16302
subst 16249 16245 16188 16301 16303
+ 16104 1
+ 17 15754
= 16305 16306
spec 14985 1575 14986
spec 16307 16179 16308
subst 16184 16246 16189 16304 16309
subst 16184 16189 16102 16244 16310
* 51 15740
* 16171 15740
+ 16312 16313
* 51 16104
* 16174 16104
+ 16315 16316
= 16317 1
+ 15740 16313
+ 16104 16316
= 16320 16305
= 16316 1
+ 15680 15683
+ 16058 16323
+ 15701 15704
+ 16060 16325
= 16326 1
+ 6284 16323
+ 64 16328
+ 6187 16325
+ 5554 16330
= 16331 15716
+ 6187 15723
+ 15701 15730
= 16333 16334
+ 15796 1
+ 5 16336
= 15799 16337
all 16338
spec 34 6284 2307
spec 16339 15680 16340
spec 16335 15683 16341
refl 16329
law 16343
subst 16332 16328 16178 16342 16344
spec 16063 16323 16064
subst 16327 16329 16179 16345 16346
* 2312 15740
+ 16068 16348
* 5 16104
* 5899 16104
+ 16350 16351
= 16352 1
+ 16058 16348
+ 16060 16351
= 16355 16061
= 16351 1
* 2312 5
* 2312 1575
+ 16358 16359
* 5899 17
* 5899 5659
+ 16361 16362
= 16363 1
+ 15680 16359
+ 15701 16362
= 16366 15723
= 16362 1
* 127 1575
* 1 16369
* 142 5659
* 5 16371
= 16372 59
= 16371 1
* 463 127
* 1438 142
= 16376 2912
refl 16375
law 16378
subst 16377 463 1575 6293 16379
= 1 16376
* 142 368
= 6271 16382
spec 6217 17 6218
spec 16383 127 16384
subst 16381 16375 16369 16385 16379
subst 16374 16375 15919 16380 16386
subst 16374 15919 15682 15924 16387
refl 16370
law 16389
subst 16373 16369 15682 16388 16390
spec 6300 1575 6302
subst 16368 16370 15683 16391 16392
refl 16365
law 16394
subst 16367 16359 15683 16393 16395
+ 1 16362
= 16363 16397
= 16361 1
* 1 163
* 5 161
= 16401 59
refl 16400
law 16403
subst 16402 163 2303 2915 16404
spec 6300 5 6302
subst 16399 16400 15680 16405 16406
refl 16360
law 16408
subst 16398 16358 15680 16407 16409
subst 16364 16365 16323 16396 16410
* 5899 25
+ 16361 6298
= 16412 16413
* 1565 8
* 1565 5
* 1565 1
+ 16416 16417
= 16415 16418
all 16419
spec 74 2312 2307
spec 16420 5 16421
spec 16414 1575 16422
subst 16357 16360 16323 16411 16423
refl 16354
law 16425
subst 16356 16348 16323 16424 16426
+ 1 16351
= 16352 16428
refl 16349
law 16430
subst 16429 16068 16058 16073 16431
subst 16353 16354 16324 16427 16432
* 16174 1
+ 59 6298
= 16434 16435
spec 79 2312 15155
spec 16436 15740 16437
subst 16322 16349 16324 16433 16438
subst 16322 16324 16179 16347 16439
refl 16319
law 16441
subst 16321 16313 16179 16440 16442
+ 1 16316
= 16317 16444
= 16315 1
* 51 1575
+ 247 16447
* 51 5659
+ 10469 16449
= 16450 1
+ 5 16447
+ 17 16449
= 16453 25
spec 56 1575 2307
refl 16452
law 16456
subst 16454 16447 1575 16455 16457
+ 1 16449
= 16450 16459
spec 56 5 2307
refl 16448
law 16462
subst 16460 247 5 16461 16463
subst 16451 16452 15740 16458 16464
* 51 25
+ 10469 55
= 16466 16467
* 51 8
+ 247 55
= 16469 16470
all 16471
spec 74 51 2307
spec 16472 5 16473
spec 16468 1575 16474
subst 16446 16448 15740 16465 16475
refl 16314
law 16477
subst 16445 16312 15740 16476 16478
subst 16318 16319 16180 16443 16479
* 16175 1
+ 55 16434
= 16481 16482
spec 15242 16171 15243
spec 16483 15740 16484
subst 16177 16314 16180 16480 16485
subst 16177 16180 16102 16311 16486
* 16172 556
* 16175 1439
= 16489 16481
refl 16488
law 16491
subst 16490 556 15740 16080 16492
* 1 1439
= 15677 16494
= 776 1
+ 16171 51
+ 16174 51
= 16498 1
+ 51 2312
+ 1 16500
spec 2936 2312 2938
+ 2312 51
+ 1 16503
+ 5899 51
+ 5 16505
= 16506 8
+ 5899 1
+ 1 5899
= 16508 16509
spec 15 2312 2307
spec 16510 51 16511
refl 16504
law 16513
subst 16507 16503 16500 16512 16514
+ 16174 1
+ 5 16508
= 16516 16517
spec 22 2312 2951
spec 16518 51 16519
subst 16499 16504 16501 16515 16520
subst 16499 16501 16172 16502 16521
s 16171
= 1 16498
+ 16171 0
s 16525
+ 16174 0
s 16527
= 16528 208
add0 16171
law 16530
refl 16526
law 16532
subst 16529 16525 16171 16531 16533
addS 16171 0
law 16535
subst 16499 16526 16523 16534 16536
refl 16497
law 16538
subst 16524 16497 16523 16537 16539
= 776 208
= 678 1
* 15840 1
* 15221 5
= 16544 1
+ 55 368
+ 247 1342
= 16547 1
+ 1 368
+ 5 1342
= 16550 8
refl 16549
law 16552
subst 16551 368 2312 6307 16553
+ 1 1342
= 16547 16555
refl 16546
law 16557
subst 16556 55 1 15612 16558
subst 16548 16549 16171 16554 16559
* 15221 1
+ 55 1344
= 16561 16562
spec 15242 127 15243
spec 16563 1 16564
subst 16545 16546 16171 16560 16565
= 678 64
refl 418
law 16568
subst 16567 413 15840 16051 16569
subst 16542 16543 16171 16566 16570
refl 555
law 16572
subst 16541 418 16171 16571 16573
subst 16496 16523 16497 16540 16574
subst 16496 16497 16172 16522 16575
refl 557
law 16577
subst 16495 555 16172 16576 16578
subst 16170 16488 16173 16493 16579
subst 16170 16173 16102 16487 16580
refl 558
law 16582
subst 16169 557 16102 16581 16583
subst 15679 16103 15689 16168 16584
subst 15679 15689 562 16098 16585
gen 16586
gen 16587
gen 16588
gen 16589
mp 567 15676 16590
intro 16591
imp 534 14458
all 16593
imp 16594 89
all 16595
imp 16596 89
imp 219 16597
all 16598
spec 16598 1 2307
spec 107 1 2307
mp 107 16600 16601
intro 16602
imp 417 14458
all 16604
imp 16605 89
all 16606
imp 16607 89
imp 494 16608
imp 16598 16609
all 16610
= 7 0
imp 16612 89
all 16613
imp 16614 89
imp 16615 545
all 16616
imp 16617 89
all 16618
imp 16619 89
imp 112 16620
ind 16598
s 7435
* 16623 1
* 267 0
s 16625
= 16624 16626
imp 16627 89
all 16628
imp 16629 89
imp 16615 16630
all 16631
spec 16618 0 2307
spec 196 1 2307
imp 112 201
imp 265 16635
spec 3492 0 3493
spec 16636 1 16637
mp 16615 16638 2307
mp 112 16639 3562
mp 195 16634 16640
intro 16641
dne 16642
intro 16643
gen 16644
mp 16632 16633 16645
intro 16646
intro 16647
mp 16621 16622 16648
spec 13682 5 13683
mp 117 16650 3498
mp 494 16651 2307
mp 219 2307 16652
* 13176 17
s 16654
= 14468 16655
imp 16656 89
all 16657
imp 16658 89
imp 6501 16659
all 16660
imp 16661 89
all 16662
imp 16663 89
* 499 5
= 16665 14662
imp 16666 89
all 16667
imp 16668 89
imp 16669 89
all 16670
* 624 5
= 16672 14673
imp 16673 89
all 16674
imp 16675 89
imp 16676 89
all 16677
imp 16678 89
imp 1406 16679
imp 14609 16680
imp 13174 16681
imp 6559 16682
imp 7425 979
imp 359 16684
all 16685
* 795 5
s 14698
= 16687 16688
imp 16689 89
all 16690
imp 16691 89
imp 16692 89
all 16693
imp 16694 89
imp 494 16695
imp 6488 16696
imp 16686 16697
imp 6588 16698
all 16699
imp 478 871
imp 359 16701
all 16702
* 828 5
* 12451 1
s 16705
= 16704 16706
imp 16707 89
all 16708
imp 16709 89
imp 16710 89
all 16711
imp 16712 89
imp 494 16713
imp 490 16714
imp 16703 16715
imp 6626 16716
all 16717
all 16718
spec 515 127 2307
spec 16719 17 16720
spec 16700 17 16721
spec 16683 5 16722
mp 474 16723 2307
mp 486 16724 2307
spec 107 17 2307
mp 6386 16725 16726
mp 850 16727 2307
* 14803 17
s 16729
= 14831 16730
imp 16731 89
all 16732
imp 16733 89
imp 9618 16734
all 16735
imp 16736 89
all 16737
imp 16738 89
= 7 899
imp 16740 89
all 16741
imp 16742 89
* 13433 1
* 13464 17
s 16745
= 16744 16746
imp 16747 89
all 16748
imp 16749 89
imp 16743 16750
all 16751
imp 16752 89
all 16753
imp 16754 89
* 142 16730
+ 16756 17
* 14803 16757
s 16758
= 14831 16759
imp 16760 89
all 16761
imp 16762 89
imp 9618 16763
all 16764
* 17 14662
+ 16766 1
spec 16753 16767 2307
* 828 1
= 16769 5
imp 16770 89
all 16771
imp 16772 89
s 14905
* 14517 16774
* 127 16774
+ 16776 5
* 13176 16777
s 16778
= 1 16759
* 14803 1
s 16781
* 142 16782
+ 16783 1
* 14803 16784
s 16785
* 14805 16782
= 16786 16787
* 13464 1
s 16789
* 5 16790
+ 16791 1
* 13464 16792
s 16793
* 13464 5
s 16795
* 16796 16790
= 16794 16797
all 16798
spec 526 13176 2307
spec 16799 127 16800
spec 16788 5 16801
refl 16779
law 16803
subst 16780 16779 16775 16802 16804
imp 2352 89
* 14805 16730
= 14831 16807
imp 16808 89
all 16809
imp 16810 89
* 13464 479
s 16812
= 16769 16813
imp 16814 89
all 16815
imp 16816 89
* 16813 5
= 16769 16818
imp 16819 89
all 16820
imp 16821 89
imp 16817 16822
= 14755 17
imp 16824 89
all 16825
imp 16826 89
= 14755 69
imp 16828 89
all 16829
imp 16830 89
imp 16827 16831
all 16832
* 208 281
s 16834
spec 379 16835 2307
spec 16833 14517 16836
spec 16823 16774 16837
= 16744 16813
imp 16839 89
all 16840
imp 16841 89
imp 6957 16842
spec 16843 1 2307
spec 224 142 14412
spec 381 142 6502
mp 9618 16846 2307
mp 12598 16845 16847
mp 16806 16848 2307
mp 1447 16844 16849
mp 14835 16838 16850
mp 16811 2307 16851
intro 16852
* 13464 127
s 16854
* 16813 16855
= 16744 16856
imp 16857 89
all 16858
imp 16859 89
subst 1153 1 142 2307 7714
* 899 800
s 16862
* 16863 1
= 16864 5
imp 16865 89
all 16866
imp 16867 89
* 16774 14517
= 1 16807
* 14805 1
* 1 14805
= 16871 16872
spec 66 14517 2307
spec 16873 16774 16874
refl 16775
law 16876
subst 16870 16775 16869 16875 16877
* 12421 1
= 16879 16730
imp 16880 89
all 16881
imp 16882 89
= 16864 16855
imp 16884 89
all 16885
imp 16886 89
* 16855 5
= 16864 16888
imp 16889 89
all 16890
imp 16891 89
imp 16887 16892
* 1115 833
s 16894
* 16895 1
= 16896 17
imp 16897 89
all 16898
imp 16899 89
= 16896 69
imp 16901 89
all 16902
imp 16903 89
imp 16900 16904
all 16905
spec 379 12392 2307
spec 16906 16774 16907
spec 16893 14517 16908
* 12392 17
= 16910 16774
spec 16881 17 2307
mp 16911 16912 2307
intro 16913
mp 16883 16909 16914
subst 16868 16869 16775 16878 16915
subst 16860 142 1 16861 16916
mp 16811 2307 16917
intro 16918
mp 16806 16853 16919
intro 16920
dne 16921
subst 16773 16775 16779 16805 16922
intro 16923
gen 16924
mp 16765 16768 16925
intro 16926
mp 16755 2307 16927
intro 16928
gen 16929
mp 16668 2307 16930
intro 16931
dne 16932
mp 16739 2307 16933
intro 16934
gen 16935
mp 16671 16728 16936
intro 16937
dne 16938
mp 16664 2307 16939
intro 16940
gen 16941
mp 16596 16653 16942
intro 16943
dne 16944
intro 16945
intro 16946
gen 16947
mp 16611 16649 16948
mp 16599 16603 16949
intro 16950
intro 16951
gen 16952
gen 16953
mp 554 16592 16954
intro 16955
* 17 2295
+ 16957 5
* 127 16958
s 16959
= 16960 1
* 17 17
* 5 16962
* 1 16963
+ 2297 5554
+ 16964 16965
+ 51 16966
s 463
* 16968 2295
= 1 16969
= 16969 1
+ 51 5554
* 16972 2298
+ 51 1575
* 16974 2933
= 16975 1
+ 16964 5554
+ 2298 16977
* 5 15682
+ 16979 1575
+ 2933 16980
= 16981 1
+ 2297 16977
+ 51 16983
+ 2303 16980
+ 51 16985
= 16986 246
+ 16979 1
+ 2303 16988
+ 16979 2304
= 16989 16990
+ 1570 8
= 16992 2949
all 16993
spec 34 2297 2307
spec 16994 16964 16995
spec 16991 5554 16996
refl 16984
law 16998
subst 16987 16983 16966 16997 16999
+ 2933 1
= 17001 2809
spec 2858 2297 2859
spec 17002 16977 17003
subst 16982 16984 16967 17000 17004
* 51 2298
* 5554 2298
+ 17006 17007
* 51 2933
* 1575 2933
+ 17009 17010
= 17011 1
+ 2298 17007
+ 2933 17010
= 17014 17001
= 17010 1
+ 5554 16964
+ 1575 1
+ 1 1575
= 17018 17019
spec 15 5554 2307
spec 17020 16964 17021
* 5554 2297
+ 15982 17023
* 1575 51
* 1575 2303
+ 17025 17026
= 17027 1
+ 5554 17023
+ 1575 17026
= 17030 17018
= 17026 1
* 1 16962
* 5 17033
* 5 15681
* 17 17035
= 17036 1
* 64 16962
spec 15991 16962 15992
* 59 16962
* 69 15681
* 1 15681
= 17041 17042
= 70 2297
spec 66 5 2307
spec 17044 1 17045
refl 17040
law 17047
subst 17043 59 64 17046 17048
= 1 17041
spec 6202 1 6203
spec 84 16962 17051
subst 17050 17040 17034 17052 17048
subst 17037 17040 17038 17049 17053
subst 17037 17038 16964 17039 17054
* 17 2297
* 5 17056
* 127 2303
* 17 17058
= 17059 70
= 17058 1
* 2297 17
spec 6330 17 6331
* 70 17
* 163 127
= 17065 2312
refl 17064
law 17067
subst 17066 70 2297 2315 17068
= 1 17065
spec 6201 17 6341
subst 17070 17064 17056 17071 17068
subst 17061 17064 17062 17069 17072
subst 17061 17062 17033 17063 17073
refl 17057
law 17075
subst 17060 17056 17033 17074 17076
spec 8357 2297 8358
subst 17032 17057 17034 17077 17078
subst 17032 17034 16964 17055 17079
refl 17029
law 17081
subst 17031 17023 16964 17080 17082
+ 1 17026
= 17027 17084
spec 53 5554 2307
refl 17024
law 17087
subst 17085 15982 5554 17086 17088
subst 17028 17029 17017 17083 17089
* 1575 246
+ 17025 6323
= 17091 17092
* 5659 8
+ 6189 6351
= 17094 17095
all 17096
spec 74 5554 2307
spec 17097 51 17098
spec 17093 2297 17099
subst 17016 17024 17017 17090 17100
subst 17016 17017 16977 17022 17101
refl 17013
law 17103
subst 17015 17007 16977 17102 17104
+ 1 17010
= 17011 17106
= 17009 1
* 51 51
* 51 2297
+ 17109 17110
* 51 2303
+ 17109 17112
= 17113 1
+ 51 17110
+ 51 17112
= 17116 246
spec 56 2297 2307
refl 17115
law 17119
subst 17117 17110 2297 17118 17120
+ 1 17112
= 17113 17122
spec 56 51 2307
refl 17111
law 17125
subst 17123 17109 51 17124 17126
subst 17114 17115 2298 17121 17127
* 51 246
+ 17109 55
= 17129 17130
spec 16472 51 16473
spec 17131 2297 17132
subst 17108 17111 2298 17128 17133
refl 17008
law 17135
subst 17107 17006 2298 17134 17136
subst 17012 17013 16978 17105 17137
* 16974 1
+ 55 6323
= 17139 17140
spec 15242 5554 15243
spec 17141 2298 17142
subst 16976 17008 16978 17138 17143
subst 16976 16978 16967 17005 17144
* 16972 517
* 16974 2295
= 17147 17139
refl 17146
law 17149
subst 17148 517 2298 2346 17150
* 1 2295
= 16969 17152
= 16968 1
+ 5554 51
spec 17020 51 17021
s 5554
+ 1575 51
= 1 17158
= 17158 1
+ 5554 0
s 17161
+ 1575 0
s 17163
= 17164 208
add0 5554
law 17166
refl 17162
law 17168
subst 17165 17161 5554 17167 17169
addS 5554 0
law 17171
subst 17160 17162 17157 17170 17172
refl 17155
law 17174
subst 17159 17155 17157 17173 17175
= 16968 208
refl 522
law 17178
subst 17177 69 5554 5558 17179
subst 17154 17157 17155 17176 17180
subst 17154 17155 16972 17156 17181
refl 523
law 17183
subst 17153 522 16972 17182 17184
subst 16971 17146 16973 17151 17185
subst 16971 16973 16967 17145 17186
subst 16970 523 16967 17187 17184
+ 16966 51
+ 2303 1575
+ 16979 17190
+ 17191 51
= 17192 1
+ 51 16965
+ 16964 17194
+ 16979 246
+ 51 16988
= 17196 17197
* 17 15703
+ 17199 8
+ 17199 1
+ 5 17201
= 17200 17202
all 17203
spec 34 16964 2307
spec 17204 51 17205
spec 17198 16965 17206
+ 16965 51
+ 16964 17208
+ 17190 51
+ 16979 17210
= 17211 16988
= 17210 1
+ 2297 16972
= 2803 2809
spec 16994 51 16995
spec 17215 5554 17216
+ 2297 17155
+ 2303 17158
= 17219 2304
refl 17218
law 17221
subst 17220 17155 16972 17156 17222
+ 17190 1
+ 2303 17018
= 17224 17225
+ 2810 1
= 17227 16992
all 17228
spec 23 2297 2307
spec 17229 5554 17230
spec 17226 51 17231
subst 17213 17218 17214 17223 17232
subst 17213 17214 17194 17217 17233
refl 17209
law 17235
subst 17212 17208 17194 17234 17236
+ 17191 1
+ 16979 17224
= 17238 17239
+ 17199 5
+ 17241 1
= 17242 17200
all 17243
spec 23 16964 2307
spec 17244 16965 17245
spec 17240 51 17246
subst 17193 17209 17195 17237 17247
subst 17193 17195 16967 17207 17248
s 16966
= 1 17192
+ 16966 0
s 17252
+ 17191 0
s 17254
= 17255 208
add0 16966
law 17257
refl 17253
law 17259
subst 17256 17252 16966 17258 17260
addS 16966 0
law 17262
subst 17193 17253 17250 17261 17263
refl 17189
law 17265
subst 17251 17189 17250 17264 17266
= 16960 208
= 16959 1
* 1 5554
+ 17270 5
+ 1 17271
* 17 17272
* 5 1575
+ 17274 17
+ 5 17275
* 127 17276
= 17277 1
* 17 17271
+ 70 17279
* 127 17275
+ 163 17281
= 17282 1
+ 2297 17279
+ 2303 17281
= 17285 2304
= 17281 1
* 17 17270
+ 17288 69
* 127 17274
+ 17290 463
= 17291 1
+ 16964 69
+ 16979 463
= 17294 16988
refl 17293
law 17296
subst 17295 69 5554 5558 17297
+ 1 463
= 17291 17299
= 17290 1
* 17 5554
* 1 17302
* 5 16369
= 17304 59
= 16369 1
* 5554 17
spec 8357 17 8358
* 69 17
= 16375 2312
refl 17309
law 17311
subst 17310 69 5554 5558 17312
= 1 16375
spec 8367 17 8368
subst 17314 17309 17302 17315 17312
subst 17306 17309 17307 17313 17316
subst 17306 17307 16963 17308 17317
refl 17303
law 17319
subst 17305 17302 16963 17318 17320
* 2297 5554
spec 6330 5554 6331
* 70 5554
* 163 1575
= 17325 6284
refl 17324
law 17327
subst 17326 70 2297 2315 17328
= 1 17325
spec 6201 5554 6341
subst 17330 17324 17288 17331 17328
subst 17301 17324 17322 17329 17332
subst 17301 17322 17303 17323 17333
subst 17301 17303 16964 17321 17334
refl 17289
law 17336
subst 17300 17288 16964 17335 17337
subst 17292 17293 16977 17298 17338
+ 17274 1
* 127 17340
+ 17290 368
= 17341 17342
spec 15897 17270 15898
spec 17343 5 17344
subst 17287 17289 16977 17339 17345
refl 17284
law 17347
subst 17286 17279 16977 17346 17348
+ 1 17281
= 17282 17350
refl 17280
law 17352
subst 17351 70 2297 2315 17353
subst 17283 17284 16983 17349 17354
spec 15897 1 15898
spec 15091 17271 17356
subst 17278 17280 16983 17355 17357
subst 17278 16983 16966 16997 17358
= 16959 368
= 16958 1
+ 17271 1
+ 17275 5
= 17363 1
+ 17270 13
+ 17274 8
+ 5 17340
= 17366 17367
* 17 5659
+ 17369 8
+ 17369 1
+ 5 17371
= 17370 17372
all 17373
spec 34 17270 2307
spec 17374 1 17375
spec 17368 5 17376
+ 17270 8
+ 17274 18
= 17379 17340
refl 17378
law 17381
subst 17380 8 13 5255 17382
+ 17275 1
+ 17274 25
= 17384 17385
+ 17369 5
+ 17387 1
= 17388 17370
all 17389
spec 23 17270 2307
spec 17390 5 17391
spec 17386 1 17392
subst 17364 17378 17365 17383 17393
subst 17364 17365 17272 17377 17394
= 16958 13
= 16957 1
* 5 2298
* 17 2933
= 17399 1
+ 5 17270
spec 4245 17270 4246
* 5 2297
+ 15076 17403
* 17 2303
+ 5714 17405
= 17406 1
+ 5 17403
+ 17 17405
= 17409 25
= 17405 1
* 64 17
spec 15991 17 15992
* 59 17
* 69 127
= 17415 2312
refl 17414
law 17417
subst 17416 59 64 17046 17418
= 1 17415
spec 84 17 17051
subst 17420 17414 17403 17421 17418
subst 17411 17414 17412 17419 17422
subst 17411 17412 17270 17413 17423
refl 17408
law 17425
subst 17410 17403 17270 17424 17426
+ 1 17405
= 17406 17428
refl 17404
law 17430
subst 17429 15076 5 15101 17431
subst 17407 17408 17401 17427 17432
spec 15108 2297 15109
subst 17400 17404 17401 17433 17434
subst 17400 17401 17271 17402 17435
= 16957 70
refl 518
law 17438
subst 17437 517 2298 2346 17439
subst 17397 17398 17271 17436 17440
refl 519
law 17442
subst 17396 518 17271 17441 17443
subst 17361 17362 17272 17395 17444
refl 520
law 17446
subst 17360 519 17272 17445 17447
subst 17269 17273 16966 17359 17448
refl 521
law 17450
subst 17268 520 16966 17449 17451
subst 16961 17250 17189 17267 17452
subst 16961 17189 16967 17249 17453
subst 16961 16967 523 17188 17454
gen 17455
gen 17456
gen 17457
mp 527 16956 17458
intro 17459
* 11521 5
* 12392 1
s 17462
= 17461 17463
imp 17464 89
all 17465
imp 17466 89
imp 17467 89
all 17468
imp 17469 89
= 58 479
imp 17471 89
all 17472
spec 13173 208 2307
spec 350 1 2307
mp 350 17474 17475
= 128 142
imp 17477 89
all 17478
imp 17479 89
spec 6509 127 6510
= 4224 17
spec 532 5 2307
+ 183 5
= 1 17484
= 17484 1
+ 51 17
+ 17487 5
= 17488 1
+ 17487 1
= 17490 5260
spec 2858 5 2859
spec 17491 1 17492
subst 17489 2856 4223 5258 17493
= 17484 13
= 1 4242
= 4242 1
+ 17 0
s 17498
= 17499 208
refl 2888
law 17501
subst 17500 2887 5 8140 17502
addS 5 0
law 17504
subst 17497 2888 6 17503 17505
refl 2847
law 17507
subst 17496 2847 6 17506 17508
subst 10272 2847 2799 4247 17509
refl 7
law 17511
subst 17495 6 2799 17510 17512
subst 17486 2855 4223 17494 17513
subst 17485 7 4223 17514 17512
subst 4227 4223 7 17515 4234
subst 4227 7 17 2307 17516
mp 17482 17483 17517
intro 17518
mp 534 17481 17519
mp 17480 17520 2307
mp 1406 17476 17521
* 13315 5
s 16879
= 17523 17524
imp 17525 89
all 17526
imp 17527 89
imp 17528 89
all 17529
imp 17530 89
* 11521 1
* 11520 11520
* 11520 17533
s 17534
= 17532 17535
imp 17536 89
all 17537
= 246 11520
imp 17539 89
all 17540
imp 17541 89
spec 461 495 2307
= 246 678
imp 17544 89
all 17545
imp 17546 89
imp 359 17547
imp 7369 17548
spec 366 183 2307
spec 17549 479 17550
mp 7365 17551 14640
mp 6588 17552 2307
mp 17542 17543 17553
* 673 800
s 17555
* 17556 5
s 16864
= 17557 17558
imp 17559 89
all 17560
imp 17561 89
imp 17562 89
all 17563
imp 17564 89
* 671 17
* 671 13314
* 17566 17567
+ 17568 5
* 13315 17569
= 17570 17524
imp 17571 89
all 17572
imp 17573 89
* 413 11520
* 7461 17575
+ 17576 1
spec 17563 17577 2307
* 11521 17577
* 12392 17576
s 17580
= 17579 17581
spec 17572 17576 2307
= 17570 1
* 11521 17576
+ 17585 17532
* 13315 17568
+ 17587 17523
= 17588 1
+ 17585 17535
* 13314 13314
* 13314 17591
s 17592
+ 17587 17593
= 17594 1
* 623 17576
s 17596
+ 17585 17597
* 12330 17568
s 17599
+ 17587 17600
= 17601 1
+ 11521 623
* 17603 17576
s 17604
+ 13315 12330
* 17606 17568
s 17607
* 1 17568
s 17609
= 17608 17610
= 1 12421
= 12421 1
+ 413 183
* 17614 281
s 17615
+ 671 413
* 17617 629
s 17618
= 17619 1
+ 11520 623
s 17621
= 1 17606
+ 13315 1
+ 13314 1
s 17625
= 17624 17626
spec 11 11520 2307
spec 17627 623 17628
refl 17603
law 17630
subst 17623 17603 17622 17629 17631
= 17619 208
* 17617 1
+ 681 418
= 17634 17635
+ 673 5
* 17637 1
+ 13901 59
= 17638 17639
all 17640
spec 80 413 2307
spec 17641 183 17642
spec 17636 281 17643
refl 17616
law 17645
subst 17633 17615 17621 17644 17646
subst 17620 17622 17603 17632 17647
s 4061
= 12421 17649
+ 413 17
s 17651
= 1 17617
addS 413 17
law 17654
refl 17614
law 17656
subst 17653 17614 17652 17655 17657
= 673 208
+ 671 127
= 1 17660
refl 17651
law 17662
subst 17661 17651 142 2307 17663
refl 671
law 17665
subst 17659 142 17651 17664 17666
subst 15249 17652 17614 17658 17667
refl 12392
law 17669
subst 17650 671 17614 17668 17670
subst 17613 17616 17603 17648 17671
subst 17612 12392 17603 17672 17670
refl 17605
law 17674
subst 17611 17603 12392 17673 17675
+ 17585 17596
s 17677
+ 17587 17599
s 17679
= 17680 208
= 1 17607
* 17606 1
* 13315 1
* 12330 1
+ 17684 17685
= 17683 17686
+ 17556 5
* 17688 1
* 17556 1
+ 17690 59
= 17689 17691
all 17692
spec 80 11521 2307
spec 17693 623 17694
spec 17687 17576 17695
refl 17604
law 17697
subst 17682 17604 17677 17696 17698
refl 17678
law 17700
subst 17681 17677 17604 17699 17701
addS 17585 17596
law 17703
subst 17602 17678 17605 17702 17704
subst 17602 17605 17581 17676 17705
+ 17587 208
= 17594 17707
= 1 17599
= 17599 1
* 183 7461
* 281 17575
* 17711 17712
* 629 17567
* 1 17714
= 17715 17592
* 413 17566
= 1 17717
= 17717 1
* 413 7447
* 413 17
* 671 17721
= 17722 681
refl 17720
law 17724
subst 17723 7447 281 2307 17725
+ 17274 2303
+ 5554 17727
+ 5 17728
= 1 17722
= 17722 1
+ 5 5554
* 15840 17732
* 15221 15684
= 17734 1
+ 17732 17727
+ 15684 1
+ 17 17018
= 17737 17738
spec 14985 5554 14986
spec 17739 17727 17740
* 51 17732
* 127 17732
+ 17742 17743
* 51 15684
* 142 15684
+ 17745 17746
= 17747 1
+ 17732 17743
+ 15684 17746
= 17750 17737
= 17746 1
+ 2303 17274
spec 2815 17274 2816
* 127 5554
+ 163 17755
* 142 1575
+ 161 17757
= 17758 1
+ 2303 17755
+ 1570 17757
= 17761 2813
= 17757 1
* 5 463
* 17 1438
= 17765 70
refl 17764
law 17767
subst 17766 463 1575 6293 17768
* 2303 17
spec 6198 17 6204
* 163 17
* 161 127
= 17773 2312
refl 17772
law 17775
subst 17774 163 2303 2915 17776
= 1 17773
spec 6213 17 6219
subst 17778 17772 17755 17779 17776
subst 17763 17772 17770 17777 17780
subst 17763 17770 17764 17771 17781
subst 17763 17764 17274 17769 17782
refl 17760
law 17784
subst 17762 17755 17274 17783 17785
+ 1 17757
= 17758 17787
refl 17756
law 17789
subst 17788 163 2303 2915 17790
subst 17759 17760 17753 17786 17791
* 142 25
+ 161 1344
= 17793 17794
* 479 8
+ 1309 1311
= 17796 17797
all 17798
spec 74 127 2307
spec 17799 5 17800
spec 17795 5554 17801
subst 17752 17756 17753 17792 17802
subst 17752 17753 17727 17754 17803
refl 17749
law 17805
subst 17751 17743 17727 17804 17806
+ 1 17746
= 17747 17808
= 17745 1
* 51 5554
+ 247 17811
+ 10469 16447
= 17813 1
+ 5 17811
+ 17 16447
= 17816 25
spec 56 5554 2307
refl 17815
law 17819
subst 17817 17811 5554 17818 17820
+ 1 16447
= 17813 17822
refl 17812
law 17824
subst 17823 247 5 16461 17825
subst 17814 17815 17732 17821 17826
spec 16468 5554 16474
subst 17810 17812 17732 17827 17828
refl 17744
law 17830
subst 17809 17742 17732 17829 17831
subst 17748 17749 17736 17807 17832
spec 16563 17732 16564
subst 17735 17744 17736 17833 17834
subst 17735 17736 17729 17741 17835
* 15840 7447
* 15221 17721
= 17838 16561
= 17721 1
* 17487 5
* 15840 17
= 17842 1
+ 247 69
+ 10469 463
= 17845 1
+ 5 69
+ 17 463
= 17848 25
refl 17847
law 17850
subst 17849 69 5554 5558 17851
= 17845 17299
refl 17844
law 17854
subst 17853 247 5 16461 17855
subst 17846 17847 17732 17852 17856
= 16543 16546
spec 15242 17 15243
spec 17858 5 17859
subst 17843 17844 17732 17857 17860
= 17721 2297
= 413 1
spec 8634 51 8635
= 1 16036
= 16036 1
= 16040 208
add0 17
law 17868
refl 17499
law 17870
subst 17867 17498 17 17869 17871
addS 17 0
law 17873
subst 17866 17499 183 17872 17874
refl 4242
law 17876
subst 17865 4242 183 17875 17877
subst 17863 4242 17487 17864 17878
refl 7447
law 17880
subst 17862 183 17487 17879 17881
subst 17840 17841 17732 17861 17882
refl 17837
law 17884
subst 17839 7447 17732 17883 17885
* 1 17721
= 17722 17887
subst 17888 413 15840 16051 17725
subst 17731 17837 17733 17886 17889
subst 17731 17733 17729 17836 17890
subst 17730 17720 17729 17891 17725
+ 5 2303
* 17487 17893
+ 17 1570
* 15840 17895
= 17896 1
+ 5554 17274
+ 17893 17898
+ 1575 17369
+ 17895 17900
= 17901 1
+ 2303 17898
+ 5 17903
+ 1570 17900
+ 17 17905
= 17906 25
= 17905 1
+ 5554 17753
+ 1570 17369
+ 1575 17910
= 17911 17018
refl 17909
law 17913
subst 17912 17753 17727 17754 17914
+ 1570 17018
+ 1575 2813
= 17916 17917
spec 2829 5554 2830
spec 17918 17274 17919
subst 17908 17909 17728 17915 17920
refl 17904
law 17922
subst 17907 17903 17728 17921 17923
+ 17895 1
+ 17 2813
= 17925 17926
spec 14985 2303 14986
spec 17927 17898 17928
subst 17902 17904 17729 17924 17929
* 51 17893
* 17 17893
+ 17931 17932
* 51 17895
* 127 17895
+ 17934 17935
= 17936 1
+ 17893 17932
+ 17895 17935
= 17939 17925
= 17935 1
+ 69 17405
* 127 1570
+ 463 17943
= 17944 1
+ 5554 17405
+ 1575 17943
= 17947 17018
= 17943 1
* 5554 127
spec 8357 127 8358
* 463 142
= 17952 2912
refl 17415
law 17954
subst 17953 69 5554 5558 17955
= 1 17952
spec 8367 127 8368
subst 17957 17415 17405 17958 17955
subst 17949 17415 17950 17956 17959
subst 17949 17950 17274 17951 17960
refl 17946
law 17962
subst 17948 17405 17274 17961 17963
+ 1 17943
= 17944 17965
refl 17942
law 17967
subst 17966 69 5554 5558 17968
subst 17945 17946 17898 17964 17969
* 127 25
+ 463 368
= 17971 17972
spec 15897 5 15898
spec 17973 2303 17974
subst 17941 17942 17898 17970 17975
refl 17938
law 17977
subst 17940 17932 17898 17976 17978
+ 1 17935
= 17936 17980
= 17934 1
+ 247 17112
* 51 1570
+ 10469 17984
= 17985 1
+ 5 17112
+ 17 17984
= 17988 25
spec 56 2303 2307
refl 17987
law 17991
subst 17989 17112 2303 17990 17992
+ 1 17984
= 17985 17994
refl 17983
law 17996
subst 17995 247 5 16461 17997
subst 17986 17987 17893 17993 17998
spec 16468 2303 16474
subst 17982 17983 17893 17999 18000
refl 17933
law 18002
subst 17981 17931 17893 18001 18003
subst 17937 17938 17899 17979 18004
spec 17858 17893 17859
subst 17897 17933 17899 18005 18006
subst 17897 17899 17729 17930 18007
* 17487 7461
* 15840 17566
= 18010 16543
= 17566 1
* 15840 5
* 15221 17
= 18014 1
+ 247 163
+ 10469 161
= 18017 1
+ 5 163
+ 17 161
= 18020 25
refl 18019
law 18022
subst 18021 163 2303 2915 18023
+ 1 161
= 18017 18025
refl 18016
law 18027
subst 18026 247 5 16461 18028
subst 18018 18019 17893 18024 18029
spec 16563 5 16564
subst 18015 18016 17893 18030 18031
= 17566 2297
refl 7461
law 18034
subst 18033 413 15840 16051 18035
subst 18012 18013 17893 18032 18036
refl 18009
law 18038
subst 18011 7461 17893 18037 18039
* 1 17566
= 17717 18041
refl 17711
law 18043
subst 18042 183 17487 17879 18044
subst 17719 18009 17894 18040 18045
subst 17719 17894 17729 18008 18046
subst 17719 17729 17720 17892 18047
subst 17719 17720 11520 17726 18048
subst 17718 17711 11520 18049 18044
* 13314 1
= 18051 17592
= 1 17714
= 17714 1
* 281 413
* 18055 11520
* 629 671
* 18057 13314
* 1 13314
= 18058 18059
spec 4062 413 4063
refl 18056
law 18062
subst 18060 18055 11520 18061 18063
= 1 18058
* 18057 1
* 629 681
= 18066 18067
spec 8259 413 8260
spec 18068 11520 18069
subst 18065 18056 17712 18070 18063
subst 18054 18056 17533 18064 18071
refl 17712
law 18073
subst 18053 17712 17533 18072 18074
refl 17534
law 18076
subst 18052 17533 17712 18075 18077
subst 17716 11520 17711 18050 18078
* 17566 1
* 12330 18080
* 17717 3417
= 18081 18082
* 12376 59
* 678 4044
= 18084 18085
all 18086
* 10367 59
* 1039 70
= 18088 18089
all 18090
all 18091
spec 469 183 2307
spec 18092 281 18093
spec 18087 7461 18094
spec 18083 17575 18095
subst 17710 17713 17534 18079 18096
refl 17596
law 18098
subst 17709 17596 17534 18097 18099
refl 17590
law 18101
subst 17708 17534 17596 18100 18102
subst 17595 17598 17581 17706 18103
+ 17587 1
= 17588 18105
refl 17586
law 18107
subst 18106 17532 17535 2307 18108
subst 17589 17590 17581 18104 18109
+ 17568 1
* 13315 18111
+ 17587 17684
= 18112 18113
* 17556 8
+ 17557 17690
= 18115 18116
all 18117
spec 74 11521 2307
spec 18118 17576 18119
spec 18114 1 18120
subst 17584 17586 17581 18110 18121
mp 17582 17583 18122
intro 18123
mp 17574 17578 18124
intro 18125
mp 17565 2307 18126
intro 18127
gen 18128
mp 17538 17554 18129
intro 18130
dne 18131
mp 17531 2307 18132
intro 18133
gen 18134
mp 17473 17522 18135
intro 18136
dne 18137
mp 17470 2307 18138
intro 18139
gen 18140
mp 493 2307 18141
intro 18142
dne 18143
intro 18144
intro 18145
intro 18146
intro 18147
gen 18148
gen 18149
gen 18150
gen 18151
mp 516 17460 18152
intro 18153
* 1438 69
= 18155 1
* 127 83
* 127 69
* 142 18158
= 18159 1
* 127 15990
* 161 163
= 1 18162
spec 6213 70 6219
refl 465
law 18165
subst 18163 465 18161 18164 18166
= 18159 1344
= 18158 1
* 17 163
= 1 18170
= 18170 1
= 18170 70
refl 15990
law 18174
subst 18173 70 2297 2315 18175
subst 18172 17403 17270 17424 18176
subst 18171 15990 17270 18177 18175
* 17 64
= 17755 1
* 1 69
= 17764 59
refl 18181
law 18183
subst 18182 69 5554 5558 18184
* 2297 5
spec 6330 5 6331
* 70 5
= 17772 2297
refl 18188
law 18190
subst 18189 70 2297 2315 18191
= 1 17772
spec 6201 5 6341
subst 18193 18188 18179 18194 18191
subst 18180 18188 18186 18192 18195
subst 18180 18186 18181 18187 18196
subst 18180 18181 17270 18185 18197
= 18158 368
refl 83
law 18200
subst 18199 59 64 17046 18201
subst 18169 18179 17270 18198 18202
subst 18169 17270 15990 18178 18203
refl 18157
law 18205
subst 18168 83 15990 18204 18206
subst 18160 18161 465 18167 18207
spec 16383 59 16384
subst 18156 18157 465 18208 18209
gen 18210
gen 18211
gen 18212
gen 18213
mp 470 18154 18214
intro 18215
* 17 16962
s 18217
= 7450 18218
imp 18219 89
all 18220
imp 18221 89
s 59
* 6 18223
= 18224 456
spec 18220 18223 2307
s 64
* 208 18227
* 1 1
* 1 18229
s 18230
= 18228 18231
* 6 5
s 18233
* 294 18234
= 18235 1
+ 18229 18230
+ 18229 18237
+ 18229 18238
+ 1 18239
+ 1 18240
+ 1 18241
+ 51 18242
+ 51 18243
* 208 208
* 208 18245
s 18246
* 6 6
* 6 18248
s 18249
= 1 18250
= 18250 1
+ 18243 51
+ 454 455
+ 454 18254
+ 454 18255
+ 5 18256
+ 5 18257
+ 5 18258
+ 51 18259
+ 18260 51
= 18261 1
+ 18242 51
+ 51 18263
+ 18259 51
+ 51 18265
= 18266 246
= 18265 1
+ 51 18241
+ 1 18269
spec 2936 18241 2938
+ 18241 51
+ 1 18272
+ 18258 51
+ 5 18274
= 18275 8
= 18274 1
+ 51 18240
+ 1 18278
spec 2936 18240 2938
+ 18240 51
+ 1 18281
+ 18257 51
+ 5 18283
= 18284 8
= 18283 1
+ 51 18239
+ 1 18287
spec 2936 18239 2938
+ 18239 51
+ 1 18290
+ 18256 51
+ 5 18292
= 18293 8
= 18292 1
+ 51 18238
+ 18229 18296
+ 454 246
+ 454 1
+ 51 18299
= 18298 18300
+ 16962 8
+ 16962 1
+ 5 18303
= 18302 18304
all 18305
spec 34 18229 2307
spec 18306 51 18307
spec 18301 18238 18308
+ 18238 51
+ 18229 18310
+ 18255 51
+ 454 18312
= 18313 18299
= 18312 1
+ 51 18237
+ 18229 18316
spec 18301 18237 18308
+ 18237 51
+ 18229 18319
+ 18254 51
+ 454 18321
= 18322 18299
= 18321 1
+ 51 18230
+ 18229 18325
spec 18301 18230 18308
+ 18230 51
+ 18229 18328
+ 455 51
+ 454 18330
= 18331 18299
+ 455 1
+ 1 455
= 18333 18334
spec 15 18230 2307
spec 18335 51 18336
refl 18329
law 18338
subst 18332 18328 18325 18337 18339
+ 18254 1
+ 454 18333
= 18341 18342
+ 16962 5
+ 18344 1
= 18345 18302
all 18346
spec 23 18229 2307
spec 18347 18230 18348
spec 18343 51 18349
subst 18324 18329 18326 18340 18350
subst 18324 18326 18316 18327 18351
refl 18320
law 18353
subst 18323 18319 18316 18352 18354
+ 18255 1
+ 454 18341
= 18356 18357
spec 18347 18237 18348
spec 18358 51 18359
subst 18315 18320 18317 18355 18360
subst 18315 18317 18296 18318 18361
refl 18311
law 18363
subst 18314 18310 18296 18362 18364
+ 18256 1
+ 454 18356
= 18366 18367
spec 18347 18238 18348
spec 18368 51 18369
subst 18295 18311 18297 18365 18370
subst 18295 18297 18287 18309 18371
refl 18291
law 18373
subst 18294 18290 18287 18372 18374
+ 18257 1
+ 5 18366
= 18376 18377
spec 22 18239 2951
spec 18378 51 18379
subst 18286 18291 18288 18375 18380
subst 18286 18288 18278 18289 18381
refl 18282
law 18383
subst 18285 18281 18278 18382 18384
+ 18258 1
+ 5 18376
= 18386 18387
spec 22 18240 2951
spec 18388 51 18389
subst 18277 18282 18279 18385 18390
subst 18277 18279 18269 18280 18391
refl 18273
law 18393
subst 18276 18272 18269 18392 18394
+ 18259 1
+ 5 18386
= 18396 18397
spec 22 18241 2951
spec 18398 51 18399
subst 18268 18273 18270 18395 18400
subst 18268 18270 18243 18271 18401
refl 18264
law 18403
subst 18267 18263 18243 18402 18404
+ 18260 1
+ 51 18396
= 18406 18407
spec 2858 18242 2859
spec 18408 51 18409
subst 18262 18264 18244 18405 18410
s 18243
= 1 18261
+ 18243 0
s 18414
+ 18260 0
s 18416
= 18417 208
add0 18243
law 18419
refl 18415
law 18421
subst 18418 18414 18243 18420 18422
addS 18243 0
law 18424
subst 18262 18415 18412 18423 18425
refl 18253
law 18427
subst 18413 18253 18412 18426 18428
= 18250 208
= 18249 1
+ 1 18229
+ 1 18432
+ 51 18433
* 246 18434
+ 5 454
+ 5 18436
+ 51 18437
* 2799 18438
= 18439 1
+ 1 18238
+ 18434 18441
+ 5 18255
+ 18438 18443
= 18444 1
+ 18433 18441
+ 51 18446
+ 18437 18443
+ 51 18448
= 18449 246
= 18448 1
+ 18432 18441
+ 1 18452
+ 18436 18443
+ 5 18454
= 18455 8
= 18454 1
+ 18229 18441
+ 1 18458
+ 454 18443
+ 5 18460
= 18461 8
+ 454 8
+ 5 18299
= 18463 18464
spec 18306 1 18307
spec 18465 18238 18466
refl 18459
law 18468
subst 18462 18458 18240 18467 18469
+ 18436 1
= 18471 18464
spec 22 18229 2951
spec 18472 18441 18473
subst 18457 18459 18241 18470 18474
refl 18453
law 18476
subst 18456 18452 18241 18475 18477
+ 18437 1
+ 5 18471
= 18479 18480
spec 22 18432 2951
spec 18481 18441 18482
subst 18451 18453 18242 18478 18483
refl 18447
law 18485
subst 18450 18446 18242 18484 18486
+ 18438 1
+ 51 18479
= 18488 18489
spec 2858 18433 2859
spec 18490 18441 18491
subst 18445 18447 18243 18487 18492
* 51 18434
* 1 18434
+ 18494 18495
* 51 18438
* 5 18438
+ 18497 18498
= 18499 1
+ 18434 18495
+ 18438 18498
= 18502 18488
= 18498 1
* 1 18433
+ 52 18505
* 5 18437
+ 15076 18507
= 18508 1
+ 1 18505
+ 5 18507
= 18511 8
= 18507 1
* 1 18432
+ 18229 18514
* 5 18436
+ 454 18516
= 18517 18299
* 5 8
+ 454 59
= 18519 18520
spec 73 1 15129
spec 18521 18229 18522
refl 18515
law 18524
subst 18518 18514 18237 18523 18525
spec 18521 18432 18522
subst 18513 18515 18238 18526 18527
refl 18510
law 18529
subst 18512 18505 18238 18528 18530
+ 1 18507
= 18508 18532
refl 18506
law 18534
subst 18533 52 1 15137 18535
subst 18509 18510 18441 18531 18536
spec 15144 18433 15145
subst 18504 18506 18441 18537 18538
refl 18501
law 18540
subst 18503 18495 18441 18539 18541
+ 1 18498
= 18499 18543
= 18497 1
* 51 18433
+ 17109 18546
* 51 18437
+ 17109 18548
= 18549 1
+ 51 18546
+ 51 18548
= 18552 246
= 18548 1
* 51 18432
+ 55 18555
* 51 18436
+ 247 18557
= 18558 1
+ 1 18555
+ 5 18557
= 18561 8
= 18557 1
* 51 18229
+ 55 18564
* 51 454
+ 247 18566
= 18567 1
+ 1 18564
+ 5 18566
= 18570 8
spec 56 18229 2307
refl 18569
law 18573
subst 18571 18564 18229 18572 18574
+ 1 18566
= 18567 18576
refl 18565
law 18578
subst 18577 55 1 15612 18579
subst 18568 18569 18432 18575 18580
spec 16472 1 16473
spec 16471 18229 18582
subst 18563 18565 18432 18581 18583
refl 18560
law 18585
subst 18562 18555 18432 18584 18586
+ 1 18557
= 18558 18588
refl 18556
law 18590
subst 18589 55 1 15612 18591
subst 18559 18560 18433 18587 18592
spec 16471 18432 18582
subst 18554 18556 18433 18593 18594
refl 18551
law 18596
subst 18553 18546 18433 18595 18597
+ 1 18548
= 18549 18599
refl 18547
law 18601
subst 18600 17109 51 17124 18602
subst 18550 18551 18434 18598 18603
spec 17131 18433 17132
subst 18545 18547 18434 18604 18605
refl 18496
law 18607
subst 18544 18494 18434 18606 18608
subst 18500 18501 18442 18542 18609
spec 15242 1 15243
spec 15241 18434 18611
subst 18440 18496 18442 18610 18612
subst 18440 18442 18243 18493 18613
* 246 18245
* 2799 18248
= 18616 15239
= 18248 1
* 246 246
* 2799 2799
= 18620 1
+ 246 18432
spec 2857 18432 2860
* 1 246
+ 17129 18624
* 51 2799
* 5 2799
+ 18626 18627
= 18628 1
+ 246 18624
+ 2799 18627
= 18631 2855
= 18627 1
+ 52 18229
+ 15076 454
+ 1 454
= 18635 18636
refl 18634
law 18638
subst 18637 52 1 15137 18639
spec 15144 1 15145
subst 18633 18634 18432 18640 18641
refl 18630
law 18643
subst 18632 18624 18432 18642 18644
+ 1 18627
= 18628 18646
= 18626 1
+ 17109 247
= 18649 1
+ 51 55
+ 51 247
= 18652 246
refl 18651
law 18654
subst 18653 55 1 15612 18655
+ 1 247
= 18649 18657
refl 17130
law 18659
subst 18658 17109 51 17124 18660
subst 18650 18651 246 18656 18661
spec 17131 1 17132
subst 18648 17130 246 18662 18663
refl 18625
law 18665
subst 18647 17129 246 18664 18666
subst 18629 18630 18622 18645 18667
spec 15241 246 18611
subst 18621 18625 18622 18668 18669
subst 18621 18622 18434 18623 18670
* 246 208
* 2799 6
= 18673 15239
refl 18672
law 18675
subst 18674 208 246 2901 18676
* 1 6
= 18248 18678
refl 18245
law 18680
subst 18679 208 246 2901 18681
subst 18618 18672 18619 18677 18682
subst 18618 18619 18434 18671 18683
refl 18615
law 18685
subst 18617 18245 18434 18684 18686
* 1 18248
= 18249 18688
refl 18246
law 18690
subst 18689 208 246 2901 18691
subst 18431 18615 18435 18687 18692
subst 18431 18435 18243 18614 18693
refl 18247
law 18695
subst 18430 18246 18243 18694 18696
subst 18252 18412 18253 18429 18697
subst 18252 18253 18244 18411 18698
subst 18251 18247 18244 18699 18696
+ 51 18432
* 2797 18701
+ 51 18436
* 2800 18703
= 18704 1
+ 1 18441
+ 51 18706
+ 18701 18707
+ 5 18443
+ 51 18709
+ 18703 18710
= 18711 1
+ 18432 18707
+ 51 18713
+ 18436 18710
+ 51 18715
= 18716 246
= 18715 1
+ 18229 18707
+ 1 18719
+ 454 18710
+ 5 18721
= 18722 8
= 18721 1
+ 18229 18706
+ 51 18725
+ 454 18709
+ 51 18727
= 18728 246
= 18727 1
spec 18465 18441 18466
subst 18730 18459 18241 18470 18731
refl 18726
law 18733
subst 18729 18725 18241 18732 18734
spec 18301 18706 18308
subst 18724 18726 18269 18735 18736
refl 18720
law 18738
subst 18723 18719 18269 18737 18739
spec 18472 18707 18473
subst 18718 18720 18270 18740 18741
subst 18718 18270 18243 18271 18742
refl 18714
law 18744
subst 18717 18713 18243 18743 18745
+ 18703 1
+ 51 18471
= 18747 18748
spec 2858 18432 2859
spec 18749 18707 18750
subst 18712 18714 18244 18746 18751
* 51 18701
* 246 18701
+ 18753 18754
* 51 18703
* 2799 18703
+ 18756 18757
= 18758 1
+ 18701 18754
+ 18703 18757
= 18761 18747
= 18757 1
+ 1 18237
+ 18701 18764
+ 5 18254
+ 18703 18766
= 18767 1
+ 18432 18764
+ 51 18769
+ 18436 18766
+ 51 18771
= 18772 246
= 18771 1
+ 18229 18764
+ 1 18775
+ 454 18766
+ 5 18777
= 18778 8
spec 18465 18237 18466
refl 18776
law 18781
subst 18779 18775 18441 18780 18782
spec 18472 18764 18473
subst 18774 18776 18706 18783 18784
refl 18770
law 18786
subst 18773 18769 18706 18785 18787
spec 18749 18764 18750
subst 18768 18770 18707 18788 18789
* 1 18701
+ 18753 18791
* 5 18703
+ 18756 18793
= 18794 1
+ 18701 18791
+ 18703 18793
= 18797 18747
= 18793 1
+ 52 18514
+ 15076 18516
= 18801 1
+ 1 18514
+ 5 18516
= 18804 8
refl 18803
law 18806
subst 18805 18514 18237 18523 18807
+ 1 18516
= 18801 18809
refl 18800
law 18811
subst 18810 52 1 15137 18812
subst 18802 18803 18764 18808 18813
spec 15144 18432 15145
subst 18799 18800 18764 18814 18815
refl 18796
law 18817
subst 18798 18791 18764 18816 18818
+ 1 18793
= 18794 18820
= 18756 1
+ 17109 18555
+ 17109 18557
= 18824 1
+ 51 18555
+ 51 18557
= 18827 246
refl 18826
law 18829
subst 18828 18555 18432 18584 18830
= 18824 18588
refl 18823
law 18833
subst 18832 17109 51 17124 18834
subst 18825 18826 18701 18831 18835
spec 17131 18432 17132
subst 18822 18823 18701 18836 18837
refl 18792
law 18839
subst 18821 18753 18701 18838 18840
subst 18795 18796 18765 18819 18841
spec 15241 18701 18611
subst 18763 18792 18765 18842 18843
subst 18763 18765 18707 18790 18844
refl 18760
law 18846
subst 18762 18754 18707 18845 18847
+ 1 18757
= 18758 18849
refl 18755
law 18851
subst 18850 18753 18701 18838 18852
subst 18759 18760 18708 18848 18853
* 2800 1
+ 55 15239
= 18855 18856
spec 15242 246 15243
spec 18857 18701 18858
subst 18705 18755 18708 18854 18859
subst 18705 18708 18244 18752 18860
* 208 1
s 18862
* 2797 18863
* 2800 18234
= 18865 18855
= 18234 1
+ 18432 51
+ 18436 51
= 18869 1
+ 51 18229
+ 1 18871
spec 2936 18229 2938
+ 18229 51
+ 1 18874
+ 454 51
+ 5 18876
= 18877 8
= 18299 18636
spec 15 18229 2307
spec 18879 51 18880
refl 18875
law 18882
subst 18878 18874 18871 18881 18883
spec 18472 51 18473
subst 18870 18875 18872 18884 18885
subst 18870 18872 18701 18873 18886
s 18432
= 1 18869
+ 18432 0
s 18890
+ 18436 0
s 18892
= 18893 208
add0 18432
law 18895
refl 18891
law 18897
subst 18894 18890 18432 18896 18898
addS 18432 0
law 18900
subst 18870 18891 18888 18899 18901
refl 18868
law 18903
subst 18889 18868 18888 18902 18904
= 18234 208
= 18233 1
* 246 1
* 2799 5
= 18909 1
+ 55 18229
+ 247 454
= 18912 18636
refl 18911
law 18914
subst 18913 55 1 15612 18915
spec 15241 1 18611
subst 18910 18911 18432 18916 18917
= 18233 64
refl 18862
law 18920
subst 18919 208 246 2901 18921
subst 18907 18908 18432 18918 18922
refl 18863
law 18924
subst 18906 18862 18432 18923 18925
subst 18867 18888 18868 18905 18926
subst 18867 18868 18701 18887 18927
refl 18864
law 18929
subst 18866 18863 18701 18928 18930
* 1 18234
= 18235 18932
* 2787 18863
refl 18934
law 18935
subst 18933 2787 2797 2906 18936
subst 18236 18864 18702 18931 18937
subst 18236 18702 18244 18861 18938
subst 18236 18244 18247 18700 18939
subst 18232 208 5 9587 18940
mp 18225 18226 18941
intro 18942
mp 18222 2307 18943
intro 18944
gen 18945
mp 211 9580 18946
intro 18947
dne 18948
intro 18949
gen 18950
mp 462 18216 18951
intro 18952
spec 213 1 2307
mp 207 18954 7717
intro 18955
gen 18956
mp 453 18953 18957
intro 18958
imp 440 89
all 18960
= 13702 17
imp 18962 89
all 18963
imp 18964 89
imp 18965 89
imp 726 18966
imp 18967 89
imp 18968 89
all 18969
imp 18970 89
* 208 5
spec 430 18972 2307
spec 18971 17 18973
imp 734 89
all 18975
imp 18976 89
spec 18975 1 2307
imp 13709 734
* 496 1
+ 18980 5
= 18981 281
imp 18982 89
all 18983
imp 18984 89
imp 18985 89
imp 11214 18986
imp 18987 89
imp 18988 11223
all 18989
= 433 629
imp 18991 89
all 18992
imp 18993 89
imp 18994 89
imp 271 18995
imp 18996 89
= 629 273
imp 18998 89
all 18999
imp 19000 89
imp 19001 89
imp 271 19002
imp 19003 89
imp 18997 19004
all 19005
all 19006
spec 444 127 2307
spec 19007 17 19008
spec 18990 5 19009
spec 18979 1 19010
mp 440 19011 2307
mp 280 18978 19012
intro 19013
mp 18977 2307 19014
intro 19015
gen 19016
mp 18961 18974 19017
intro 19018
dne 19019
gen 19020
gen 19021
gen 19022
mp 451 18959 19023
intro 19024
mp 439 2307 13848
intro 19026
dne 19027
mp 271 2307 19028
mp 437 2307 2307
intro 19030
intro 19031
mp 439 2307 19032
intro 19033
dne 19034
spec 575 1 2307
= 1 13861
subst 19037 433 142 2307 13869
subst 7426 433 273 13870 19038
mp 274 19036 19039
intro 19040
mp 577 2307 19041
intro 19042
gen 19043
mp 436 19035 19044
intro 19045
dne 19046
mp 277 19029 19047
intro 19048
intro 19049
gen 19050
gen 19051
gen 19052
gen 19053
mp 445 19025 19054
intro 19055
= 419 183
imp 19057 89
all 19058
imp 19059 89
imp 19060 89
imp 417 19061
imp 19062 89
imp 19063 89
all 19064
imp 19065 89
imp 429 19066
all 19067
= 9592 0
imp 19069 89
all 19070
imp 19071 89
imp 19072 89
imp 9591 19073
imp 19074 89
imp 19075 89
all 19076
imp 19077 89
ind 429
+ 58 0
= 19080 0
imp 19081 89
all 19082
imp 19083 89
imp 19084 89
imp 350 19085
imp 19086 89
spec 19076 0 2307
mp 350 2307 17475
* 208 0
+ 19090 0
= 19091 0
spec 19082 0 2307
* 6 0
+ 19094 0
= 19095 1
mul0 208
law 19097
add0 19090
law 19099
subst 19096 19090 0 19098 19100
mp 19092 19093 19101
intro 19102
mp 19084 19089 19103
intro 19104
mp 19087 19088 19105
intro 19106
mp 19078 19079 19107
+ 681 5
= 19109 413
imp 19110 89
all 19111
imp 19112 89
imp 19113 89
imp 6501 19114
imp 19115 89
imp 19116 89
all 19117
imp 19118 89
mp 423 2307 2307
intro 19120
intro 19121
mp 425 2307 19122
intro 19123
dne 19124
+ 13901 5
= 19126 671
imp 19127 89
all 19128
imp 19129 89
imp 19130 89
imp 9618 19131
imp 19132 89
imp 19133 89
all 19134
imp 19135 89
= 6 413
imp 19137 89
= 3341 671
imp 19139 89
all 19140
imp 19141 89
+ 681 183
= 19143 413
imp 19144 89
all 19145
imp 19146 89
imp 19147 89
imp 19142 19148
imp 19149 89
spec 19134 6 2307
imp 10272 89
imp 19152 3368
imp 3489 19153
spec 225 6 2307
spec 19154 413 19155
mp 13049 19156 2307
mp 19138 19157 2307
mp 19142 2307 19158
+ 418 6
= 19160 183
spec 19145 1 2307
+ 678 183
= 19163 1
s 419
s 13891
= 19166 208
refl 19165
law 19168
subst 19167 419 17 2307 19169
addS 418 5
law 19171
subst 19164 19165 183 19170 19172
mp 19161 19162 19173
intro 19174
mp 19147 19159 19175
intro 19176
mp 19150 19151 19177
intro 19178
mp 19136 2307 19179
intro 19180
+ 681 0
= 19182 413
imp 19183 89
all 19184
imp 19185 89
imp 19186 89
imp 7369 19187
imp 19188 89
spec 19134 0 2307
spec 350 127 2307
mp 7369 2307 19191
* 413 208
+ 19193 0
= 19194 183
spec 19184 208 2307
+ 14315 0
= 19197 1
+ 418 413
= 14160 1
+ 64 1
+ 64 183
= 19201 19202
= 1 671
subst 4810 6 413 2307 10280
refl 413
law 19206
subst 19204 413 6 19205 19207
+ 58 6
refl 19209
law 19210
subst 19203 6 413 19208 19211
subst 19200 19160 183 19173 19212
mulS 413 1
law 19214
add0 19193
law 19216
subst 19198 19193 19199 19215 19217
subst 19198 19199 183 19213 19218
mp 19195 19196 19219
intro 19220
mp 19186 19192 19221
intro 19222
mp 19189 19190 19223
intro 19224
mp 19136 2307 19225
intro 19226
mp 19138 19181 19227
intro 19228
dne 19229
mp 19136 2307 19230
intro 19231
gen 19232
mp 422 19125 19233
intro 19234
dne 19235
intro 19236
mp 425 2307 14051
intro 19238
dne 19239
mp 417 19237 19240
mp 19119 2307 19241
intro 19242
gen 19243
mp 428 2307 19244
intro 19245
dne 19246
intro 19247
gen 19248
mp 19068 19108 19249
gen 19250
mp 431 19056 19251
intro 19252
= 8 413
imp 19254 89
all 19255
imp 19256 89
imp 19257 398
imp 359 19258
all 19259
imp 19260 402
imp 19261 89
imp 19262 89
imp 359 19263
imp 19264 89
imp 19265 89
all 19266
imp 19267 89
imp 410 19268
all 19269
imp 1194 398
imp 359 19271
all 19272
imp 19273 215
imp 19274 89
imp 19275 89
imp 359 19276
imp 19277 89
imp 19278 89
all 19279
imp 19280 89
ind 410
= 59 183
imp 19283 89
all 19284
imp 19285 89
imp 1194 19286
imp 359 19287
all 19288
imp 117 89
imp 19289 19290
imp 19291 89
imp 19292 89
imp 350 19293
imp 19294 89
spec 19279 208 2307
= 246 0
imp 19297 89
all 19298
imp 19299 89
spec 196 0 2307
spec 7378 1 7379
spec 7377 0 19302
mp 359 19303 2307
mp 1194 19304 2307
mp 19300 19301 19305
intro 19306
dne 19307
intro 19308
intro 19309
gen 19310
mp 19289 2307 19311
mp 117 19312 3498
intro 19313
mp 19292 19089 19314
intro 19315
mp 19295 19296 19316
intro 19317
mp 19281 19282 19318
= 8 671
imp 19320 89
all 19321
imp 19322 89
imp 19323 398
imp 359 19324
all 19325
imp 745 89
imp 19326 19327
imp 19328 89
imp 19329 89
imp 359 19330
imp 19331 89
imp 19332 89
all 19333
imp 19334 89
* 5 183
= 246 19336
imp 19337 89
all 19338
imp 19339 89
* 17 413
= 59 19341
imp 19342 89
all 19343
imp 19344 89
imp 19257 19345
imp 359 19346
all 19347
= 128 19336
imp 19349 89
all 19350
imp 19351 89
imp 19352 89
imp 19348 19353
imp 19354 89
imp 19355 89
imp 19340 19356
imp 19357 89
spec 19333 18678 2307
spec 366 1 2307
spec 365 6 19360
mp 359 19361 2307
spec 350 5 2307
mp 7737 19362 19363
mp 19340 2307 19364
imp 4810 89
spec 5699 183 5701
imp 478 289
imp 359 19368
spec 19369 1 2307
mp 359 19370 2307
spec 381 17 6502
spec 224 183 14412
mp 19257 19373 2307
mp 19366 19374 2307
mp 417 19372 19375
mp 394 19371 19376
mp 398 19367 19377
mp 19345 2307 19378
intro 19379
= 64 19336
spec 19343 5 2307
= 2297 19341
subst 1153 1 183 2307 7714
* 1 413
= 418 19385
spec 66 183 2307
spec 19386 5 19387
subst 19383 183 1 19384 19388
mp 19381 19382 19389
intro 19390
mp 19345 2307 19391
intro 19392
mp 19366 19380 19393
intro 19394
dne 19395
intro 19396
intro 19397
gen 19398
mp 19348 2307 19399
= 8 19336
imp 19401 89
all 19402
imp 19403 89
spec 3545 1 3546
spec 14560 18678 19405
mp 136 19406 2307
spec 389 1 2307
spec 388 6 19408
mp 7737 19409 19363
mp 19404 19407 19410
mp 19352 19400 19411
intro 19412
mp 19355 19365 19413
intro 19414
mp 19358 19359 19415
intro 19416
intro 19417
mp 136 2307 2307
intro 19419
intro 19420
mp 403 2307 19421
intro 19422
dne 19423
mp 136 19418 19424
intro 19425
mp 401 2307 2307
intro 19427
intro 19428
mp 403 2307 19429
intro 19430
dne 19431
mp 401 19426 19432
intro 19433
mp 404 2307 2307
intro 19435
intro 19436
mp 406 2307 19437
intro 19438
dne 19439
mp 404 19434 19440
intro 19441
mp 406 2307 13015
intro 19443
dne 19444
mp 359 19442 19445
intro 19446
mp 407 19447 2307
mp 19335 2307 19448
intro 19449
gen 19450
mp 409 2307 19451
intro 19452
dne 19453
intro 19454
gen 19455
mp 19270 19319 19456
gen 19457
mp 412 19253 19458
intro 19459
+ 5714 1
= 19461 69
imp 19462 89
all 19463
imp 19464 89
= 25 5714
imp 19466 89
all 19467
imp 19468 89
= 128 15885
imp 19470 89
all 19471
imp 19472 89
+ 15885 1
= 19474 5
imp 19475 89
all 19476
imp 19477 89
imp 19478 136
imp 19473 19479
spec 14561 15076 14562
spec 19480 59 19481
= 5 15076
spec 14415 15076 14416
= 1 5714
refl 15076
law 19486
subst 19485 15076 5 15101 19487
mp 19483 19484 19488
mp 19469 19482 19489
= 19474 163
imp 19491 89
all 19492
imp 19493 89
imp 359 19494
imp 6386 19495
= 162 1342
imp 19497 89
all 19498
imp 19499 89
imp 123 19500
imp 14609 19501
all 19502
= 6958 163
imp 19504 89
all 19505
imp 19506 89
imp 123 19507
imp 7421 19508
all 19509
all 19510
spec 172 5 2307
spec 19511 5 19512
spec 19503 51 19513
spec 19496 1 19514
mp 6382 19515 6408
mp 359 19516 2307
mp 19465 19490 19517
intro 19518
gen 19519
gen 19520
mp 390 19460 19521
intro 19522
+ 4242 1
= 19524 2847
imp 19525 89
all 19526
imp 19527 89
= 9109 18
imp 19529 89
all 19530
imp 19531 89
imp 19532 14558
all 19533
spec 181 5 2307
spec 19534 1 19535
spec 179 51 19536
= 184 2847
imp 19538 89
all 19539
imp 19540 89
= 19524 183
imp 19542 89
all 19543
imp 19544 89
+ 16036 1
= 19546 413
imp 19547 89
all 19548
imp 19549 89
= 19546 5
imp 19551 89
all 19552
imp 19553 89
imp 3489 19554
imp 19550 19555
+ 15250 1
= 19557 17
imp 19558 89
all 19559
imp 19560 89
= 19557 5
imp 19562 89
all 19563
imp 19564 89
imp 123 19565
imp 19561 19566
all 19567
spec 140 2847 2307
spec 19568 6 19569
spec 19556 2310 19570
= 2847 6
imp 17497 19554
spec 125 2847 2307
spec 19573 6 19574
subst 4810 6 2799 17510 10280
subst 17497 2799 6 19576 4247
mp 19572 19575 19577
mp 19545 19571 19578
= 7 2847
imp 19580 89
all 19581
imp 19582 89
imp 201 3489
imp 7434 19584
spec 10631 208 10632
spec 19585 2310 19586
mp 188 19587 2307
= 208 2310
imp 2882 201
spec 125 208 2307
spec 19590 2310 19591
subst 2883 2310 246 2851 2899
subst 2882 246 2310 19593 2901
mp 19589 19592 19594
mp 19583 19588 19595
mp 19541 19579 19596
mp 19528 19537 19597
intro 19598
gen 19599
gen 19600
mp 383 19523 19601
intro 19602
= 1344 463
imp 19604 89
all 19605
imp 19606 89
* 127 64
= 19608 69
spec 19605 64 2307
* 142 5554
= 19611 1
* 368 5
* 1342 17
= 19614 2297
refl 19613
law 19616
subst 19615 368 17 2307 19617
= 1 19614
spec 6313 5 6314
subst 19619 19613 19608 19620 19617
subst 19612 19613 69 19618 19621
mp 19609 19610 19622
intro 19623
mp 19607 2307 19624
intro 19625
gen 19626
mp 371 2307 19627
intro 19628
dne 19629
intro 19630
gen 19631
gen 19632
gen 19633
mp 380 19603 19634
intro 19635
+ 17109 1
= 19637 69
imp 19638 89
all 19639
imp 19640 89
= 246 17109
imp 19642 89
all 19643
imp 19644 89
= 19637 5
imp 19646 89
all 19647
imp 19648 89
imp 19649 359
imp 19645 19650
spec 7378 17109 7379
spec 19651 59 19652
= 51 17109
imp 4931 359
spec 125 51 2307
spec 19655 17109 19656
= 1 17109
refl 17109
law 19659
subst 19658 17109 51 17124 19660
mp 19654 19657 19661
mp 19645 19653 19662
= 19637 163
imp 19664 89
all 19665
imp 19666 89
imp 359 19667
imp 604 19668
= 14620 1342
imp 19670 89
all 19671
imp 19672 89
imp 123 19673
imp 474 19674
all 19675
spec 14635 5 14636
spec 19676 51 19677
spec 19669 1 19678
mp 355 19679 2307
mp 359 19680 2307
mp 19641 19663 19681
intro 19682
intro 19683
gen 19684
gen 19685
mp 367 19636 19686
intro 19687
gen 7743
mp 351 19688 19689
intro 19690
= 0 254
imp 19692 89
all 19693
imp 19694 89
imp 19695 89
imp 252 19696
imp 19697 89
= 0 304
imp 19699 89
all 19700
imp 19701 89
imp 19702 89
imp 302 19703
imp 19704 89
imp 1826 19705
imp 1826 89
= 0 318
imp 19708 89
all 19709
imp 19710 89
imp 19711 89
imp 317 19712
imp 19713 89
imp 19707 19714
imp 19715 89
imp 19706 19716
imp 19717 89
imp 13077 19718
imp 265 19719
all 19720
all 19721
imp 19698 89
imp 19722 19723
imp 19724 89
imp 19725 89
imp 19698 19726
imp 19727 89
imp 19728 89
all 19729
imp 19730 89
spec 343 0 2307
* 51 0
s 19733
= 246 19734
imp 19735 89
all 19736
imp 19737 89
* 1 19734
+ 19739 0
= 0 19740
imp 19741 89
all 19742
imp 19743 89
imp 19744 89
imp 19738 19745
imp 19746 89
* 183 0
s 19748
= 7 19749
imp 19750 89
all 19751
imp 19752 89
* 1 19749
+ 19754 5
= 0 19755
imp 19756 89
all 19757
imp 19758 89
imp 19759 89
imp 19753 19760
imp 19761 89
* 296 0
s 19763
= 295 19764
imp 19765 89
all 19766
imp 19767 89
* 1 19764
+ 19769 6
= 0 19770
imp 19771 89
all 19772
imp 19773 89
imp 19774 89
imp 19768 19775
imp 19776 89
imp 897 19777
= 7 19764
imp 19779 89
all 19780
imp 19781 89
+ 19769 5
= 0 19783
imp 19784 89
all 19785
imp 19786 89
imp 19787 89
imp 19782 19788
imp 19789 89
imp 898 19790
imp 19791 89
imp 19778 19792
imp 19793 89
imp 19762 19794
imp 265 19795
all 19796
all 19797
imp 19747 89
imp 19798 19799
imp 19800 89
imp 19801 89
imp 19747 19802
imp 19803 89
spec 19729 0 2307
+ 51 0
= 19806 19734
spec 19736 0 2307
= 19806 1
= 1 19734
= 19734 208
mul0 51
law 19812
refl 19734
law 19814
subst 19811 19733 0 19813 19815
subst 19810 19734 51 19816 19815
add0 51
law 19818
subst 19809 51 19734 19817 19819
mp 19807 19808 19820
intro 19821
mp 19738 2307 19822
* 0 19734
+ 19824 0
= 0 19825
spec 19742 0 2307
= 1 19825
= 19825 1
+ 0 0
add0 0
law 19831
= 19825 2885
= 19824 1
* 0 51
spec 49 51 2307
= 19824 48
refl 19824
law 19838
subst 19837 19734 51 19816 19839
subst 19834 19835 0 19836 19840
refl 19825
law 19842
subst 19833 19824 0 19841 19843
subst 19829 19830 0 19832 19844
subst 19828 19825 0 19845 19843
mp 19826 19827 19846
intro 19847
mp 19744 19823 19848
intro 19849
mp 19747 2307 19850
mp 19798 2307 13105
mp 19747 19852 19850
intro 19853
mp 19801 19851 19854
intro 19855
mp 19804 19805 19856
intro 19857
mp 19731 19732 19858
intro 19859
gen 19860
mp 346 19691 19861
intro 19862
imp 132 89
= 236 235
= 235 6163
imp 19866 6554
imp 17480 19867
= 6163 236
imp 19869 1453
imp 14558 19870
all 19871
spec 241 5 2307
spec 19872 17 19873
spec 19868 1 19874
imp 19327 478
spec 221 17 2307
spec 19876 5 19877
mp 19864 19878 2307
mp 490 19875 19879
* 127 6
= 1 19881
refl 235
law 19883
subst 19882 235 236 2307 19884
mp 19865 19880 19885
subst 1242 5 17 19886 6129
mp 37 2307 19887
intro 19888
= 6163 235
imp 19890 10194
imp 147 19891
* 142 208
= 19893 236
imp 19894 7177
imp 3538 19895
all 19896
spec 241 17 2307
spec 19897 5 19898
spec 19892 1 19899
mp 132 19900 2307
mp 237 19901 2307
mp 37 2307 19902
intro 19903
mp 19864 19889 19904
intro 19905
dne 19906
intro 19907
gen 19908
gen 19909
gen 19910
mp 245 19863 19911
intro 19912
= 18678 0
= 142 143
= 1 15254
refl 6903
law 19917
subst 19916 6903 127 6905 19918
subst 19915 0 1 7715 19919
subst 9212 128 17 2307 19920
intro 19921
= 19201 0
= 15716 0
imp 19924 206
spec 233 64 2307
spec 19925 1 19926
+ 5554 5
= 19928 1
= 1 19336
mulS 1 5
law 19931
refl 18678
law 19933
subst 19930 18678 19201 19932 19934
subst 19929 18678 0 2307 19935
mp 19923 19927 19936
mp 206 19922 19937
intro 19938
+ 19881 18678
+ 19881 0
= 19940 19941
+ 1 19336
= 19943 2885
= 19336 0
imp 19944 19945
+ 1 19341
= 19947 13
= 19341 5
imp 19948 19949
all 19950
spec 46 18678 2307
spec 19951 0 19952
spec 19946 19881 19953
* 142 183
+ 19955 19336
= 19956 1
* 128 6
* 8981 183
= 19959 1
* 17 6
* 127 183
= 19962 1
+ 19955 0
= 1 19964
add0 19881
law 19966
refl 19941
law 19968
subst 19965 19941 19881 19967 19969
= 1 19955
refl 19881
law 19972
subst 19971 19881 19961 2307 19973
subst 19963 19881 19941 19970 19974
* 1 183
= 19959 19976
refl 19958
law 19978
subst 19977 128 17 2307 19979
subst 19960 19961 19941 19975 19980
+ 2303 127
+ 64 19982
+ 1 19983
= 1 19959
* 4685 2799
+ 5 142
* 19987 17487
= 19988 1
+ 1 64
+ 19990 19982
+ 17732 1
+ 5 15716
= 19992 19993
spec 22 64 2951
spec 19994 19982 19995
* 1 2799
* 127 2799
+ 19997 19998
* 5 17487
* 142 17487
+ 20000 20001
= 20002 1
+ 19990 19998
+ 17732 20001
= 20005 19992
= 20001 1
+ 127 2303
spec 8222 2303 8223
+ 15885 163
+ 5742 161
= 20011 1
+ 127 163
+ 142 161
= 20014 143
refl 20013
law 20016
subst 20015 163 2303 2915 20017
= 20011 18025
spec 53 127 2307
refl 20010
law 20021
subst 20019 15885 127 20020 20022
subst 20012 20013 20008 20018 20023
* 142 246
+ 5742 1344
= 20025 20026
spec 17799 51 17800
spec 20027 5 20028
subst 20007 20010 20008 20024 20029
subst 20007 20008 19982 20009 20030
refl 20004
law 20032
subst 20006 19998 19982 20031 20033
+ 1 20001
= 20002 20035
= 20000 1
+ 52 64
+ 15076 5554
+ 1 5554
= 20039 20040
refl 20038
law 20042
subst 20041 52 1 15137 20043
spec 15144 5 15145
subst 20037 20038 19990 20044 20045
refl 19999
law 20047
subst 20036 19997 19990 20046 20048
subst 20003 20004 19991 20034 20049
* 19987 1
+ 59 1344
= 20051 20052
spec 79 127 15155
spec 20053 2799 20054
subst 19989 19999 19991 20050 20055
subst 19989 19991 19984 19996 20056
* 4685 6
* 19987 183
= 20059 20051
refl 20058
law 20061
subst 20060 6 2799 17510 20062
spec 8222 1 8223
subst 19977 128 4685 20064 19979
subst 19960 20058 19986 20063 20065
subst 19960 19986 19984 20057 20066
subst 19985 19958 19984 20067 19979
+ 19982 19990
+ 1570 142
+ 20070 17732
= 20071 1
+ 64 127
+ 1 20073
+ 2303 20074
+ 5554 142
+ 5 20076
+ 1570 20077
= 20078 1
+ 2303 20073
+ 1 20080
+ 1570 20076
+ 5 20082
= 20083 8
+ 1570 15716
+ 5554 2813
= 20085 20086
spec 2829 64 2830
spec 20087 127 20088
refl 20081
law 20090
subst 20084 20080 19983 20089 20091
spec 2829 1 2830
spec 16993 20073 20093
subst 20079 20081 19984 20092 20094
+ 127 19990
+ 2303 20096
+ 142 17732
+ 1570 20098
= 20099 2813
= 20098 1
+ 127 64
+ 1 20102
+ 142 5554
+ 5 20104
= 20105 8
spec 8222 64 8223
refl 20103
law 20108
subst 20106 20102 20073 20107 20109
spec 15487 64 15488
subst 20101 20103 20074 20110 20111
refl 20097
law 20113
subst 20100 20096 20074 20112 20114
+ 20070 1
+ 1570 143
= 20116 20117
+ 2824 5
+ 20119 1
= 20120 2825
all 20121
spec 23 2303 2307
spec 20122 127 20123
spec 20118 19990 20124
subst 20072 20097 20075 20115 20125
subst 20072 20075 19984 20095 20126
+ 19982 18678
+ 20070 19336
= 20129 20116
= 19336 1
= 19336 59
subst 20132 6 2799 17510 19934
subst 20131 19997 19990 20046 20133
refl 20128
law 20135
subst 20130 18678 19990 20134 20136
= 19956 19943
= 19955 1
= 19955 1344
subst 20140 6 2799 17510 19973
subst 20139 19998 19982 20031 20141
refl 19940
law 20143
subst 20138 19881 19982 20142 20144
subst 19957 20128 20069 20137 20145
subst 19957 20069 19984 20127 20146
subst 19957 19984 19958 20068 20147
subst 19957 19958 19941 19981 20148
mp 19942 19954 20149
mp 19914 19939 20150
mp 10194 2307 20151
intro 20152
gen 20153
mp 131 2307 20154
intro 20155
dne 20156
intro 20157
intro 20158
gen 20159
gen 20160
gen 20161
mp 242 19913 20162
intro 20163
= 5247 0
= 208 0
imp 20165 20166
imp 232 20167
all 20168
= 2885 0
imp 20170 7691
ind 232
mp 20171 20172 7707
= 9 0
nz 8
law 20175
addS 5 1
law 20177
subst 5249 5247 9 20178 5272
subst 5246 5247 0 2307 20179
mp 20174 20176 20180
intro 20181
dne 20182
intro 20183
intro 20184
gen 20185
mp 20169 20173 20186
gen 20187
mp 234 20164 20188
intro 20189
spec 10631 1 10632
spec 3491 5 20191
spec 11789 1 11790
mp 123 20193 2307
mp 202 20194 2307
mp 201 20192 20195
mp 219 20196 2307
mp 13086 13087 20197
intro 20198
dne 20199
intro 20200
intro 20201
gen 20202
gen 20203
mp 230 20190 20204
intro 20205
mp 207 18954 2307
= 672 127
imp 20208 89
all 20209
imp 20210 89
spec 20209 1 2307
+ 671 5
= 20213 1
= 1 148
refl 150
law 20216
subst 20215 150 17 2307 20217
subst 1222 17 150 20218 4076
= 20213 143
+ 51 4685
+ 127 208
+ 142 6
= 1 20223
= 20223 1
+ 127 246
+ 142 2799
= 20227 1
+ 51 128
+ 51 8981
= 20230 246
refl 20229
law 20232
subst 20231 128 4685 20064 20233
+ 142 246
+ 51 143
= 20235 20236
spec 15477 51 15478
spec 20237 1 20238
subst 20228 20229 20221 20234 20239
= 20223 143
refl 20222
law 20242
subst 20241 208 246 2901 20243
subst 20225 20226 20221 20240 20244
subst 20224 20222 20221 20245 20243
+ 15840 1
+ 15221 5
= 20248 1
+ 15221 1
= 20250 20236
spec 2858 127 2859
spec 20251 1 20252
subst 20249 20229 20221 20234 20253
= 20213 13
refl 775
law 20256
subst 20255 413 15840 16051 20257
subst 20214 20247 20221 20254 20258
subst 20214 20221 20222 20246 20259
subst 20220 208 5 9587 20260
subst 20214 150 17 20219 20261
mp 3482 20212 20262
intro 20263
mp 20211 2307 20264
intro 20265
gen 20266
mp 211 20207 20267
intro 20268
dne 20269
mp 3485 2307 20270
intro 20271
= 127 128
= 1 6903
refl 17498
law 20275
subst 20274 17498 17 17869 20276
subst 20273 0 1 7715 20277
subst 7155 25 5 2307 20278
mp 37 2307 20279
intro 20280
dne 20281
mp 3485 2307 20282
intro 20283
mp 207 20272 20284
intro 20285
dne 20286
mp 3485 2307 20287
intro 20288
gen 20289
mp 122 2307 20290
intro 20291
dne 20292
intro 20293
intro 20294
gen 20295
gen 20296
mp 226 20206 20297
intro 20298
imp 201 89
= 8 183
imp 20301 89
all 20302
imp 20303 89
imp 20300 20304
all 20305
imp 221 20306
all 20307
imp 112 89
imp 20309 1194
all 20310
ind 221
mp 112 2307 3562
intro 20313
dne 20314
intro 20315
gen 20316
mp 20311 20312 20317
spec 189 17 3496
spec 19876 1 2307
imp 745 7401
spec 190 17 2307
spec 20321 1 20322
mp 136 20323 2307
subst 7373 208 5 9587 20324
mp 3485 2307 20325
intro 20326
mp 402 20320 20327
mp 394 20319 20328
subst 19323 208 5 9587 20329
mp 6417 2307 20330
intro 20331
gen 20332
mp 211 20207 20333
intro 20334
dne 20335
mp 20304 2307 20336
intro 20337
spec 112 6 2307
subst 19257 0 1 7715 20339
mp 20304 2307 20340
intro 20341
mp 207 20338 20342
intro 20343
dne 20344
intro 20345
gen 20346
intro 20347
gen 20348
mp 20308 20318 20349
mp 222 20299 20350
intro 20351
imp 20166 89
= 6 208
imp 20354 89
all 20355
imp 20356 89
imp 20353 20357
imp 213 20358
all 20359
imp 7691 89
= 0 208
imp 20362 89
all 20363
imp 20364 89
imp 20361 20365
ind 213
mp 7691 2307 3565
intro 20368
dne 20369
intro 20370
mp 20366 20367 20371
= 208 208
spec 20355 1 2307
refl 208
law 20375
mp 20373 20374 20376
intro 20377
intro 20378
intro 20379
gen 20380
mp 20360 20372 20381
mp 214 20352 20382
intro 20383
mp 201 20192 2307
spec 125 1 2307
spec 124 5 20386
subst 1242 5 1 2307 6129
mp 1153 20387 20388
mp 219 20385 20389
mp 13086 13087 20390
intro 20391
intro 20392
gen 20393
gen 20394
mp 205 20384 20395
intro 20396
nz 1
law 20398
= 5247 2887
= 2991 2885
imp 20401 3387
+ 1 183
= 20403 13
= 183 5
imp 20404 20405
all 20406
spec 46 208 2307
spec 20407 0 20408
spec 20402 5 20409
= 1 17498
refl 2887
law 20412
subst 20411 2887 5 8140 20413
subst 17486 5 2887 20414 2307
subst 5250 4223 7 17515 5274
subst 5250 7 2887 20415 20416
mp 20400 20410 20417
mp 20166 20399 20418
mp 89 2307 20419
intro 20420
gen 20421
mp 194 2307 20422
intro 20423
dne 20424
intro 20425
gen 20426
mp 197 20397 20427
intro 20428
spec 7432 1 2307
+ 413 5
= 20431 208
= 1 150
refl 25
law 20434
subst 20433 25 5 2307 20435
subst 1242 5 25 20436 6129
= 20431 1
+ 51 42
s 25
s 150
= 1 20441
= 20441 1
+ 42 51
+ 8599 51
= 20445 1
+ 1 17487
spec 2936 17 2938
+ 1 4242
+ 5 16036
= 20450 8
refl 20449
law 20452
subst 20451 4242 17487 17864 20453
+ 8599 1
= 20455 5263
spec 22 17 2951
spec 20456 51 20457
subst 20446 20449 20447 20454 20458
subst 20446 20447 20439 20448 20459
s 42
= 1 20445
+ 42 0
s 20463
+ 8599 0
s 20465
= 20466 208
add0 42
law 20468
refl 20464
law 20470
subst 20467 20463 42 20469 20471
addS 42 0
law 20473
subst 20446 20464 20461 20472 20474
refl 20444
law 20476
subst 20462 20444 20461 20475 20477
= 20441 208
refl 20440
law 20480
subst 20479 25 42 8636 20481
subst 20443 20461 20444 20478 20482
subst 20443 20444 20439 20460 20483
subst 20442 20440 20439 20484 20481
+ 15840 5
= 20486 1
+ 51 150
= 20488 246
refl 5260
law 20490
subst 20489 25 42 8636 20491
= 20247 20229
spec 2858 17 2859
spec 20493 1 20494
subst 20487 5260 20439 20492 20495
= 20431 13
refl 184
law 20498
subst 20497 183 17487 17879 20499
subst 20438 17490 20439 20496 20500
subst 20438 20439 20440 20485 20501
subst 20432 25 5 20437 20502
mp 185 20430 20503
intro 20504
mp 7434 2307 20505
intro 20506
gen 20507
mp 122 2307 20508
intro 20509
dne 20510
intro 20511
gen 20512
gen 20513
mp 191 20429 20514
intro 20515
spec 145 1 2307
+ 128 5
= 20518 18
= 9109 128
= 8981 127
imp 20520 20521
= 12546 8
= 12545 5
imp 20523 20524
all 20525
spec 40 128 2307
spec 20526 17 20527
spec 20522 5 20528
+ 8981 17
= 20530 1
+ 1 8599
+ 148 5
= 1 20533
= 20533 1
+ 8900 5
= 20536 1
+ 5 4685
spec 32 127 15337
+ 17 8981
= 20540 25
refl 5263
law 20542
subst 20541 128 4685 20064 20543
+ 8900 1
+ 17 143
= 20545 20546
spec 14985 127 14986
spec 20547 1 20548
subst 20537 5263 20538 20544 20549
subst 20537 20538 20532 20539 20550
= 20533 13
refl 174
law 20553
subst 20552 150 8599 8925 20554
subst 20535 20455 20532 20551 20555
subst 20534 174 20532 20556 20554
+ 4685 5
+ 19987 17
= 20559 1
+ 1 150
+ 5 148
= 20562 8
refl 20561
law 20564
subst 20563 150 8599 8925 20565
+ 19987 1
= 20567 15486
spec 22 127 2951
spec 20568 5 20569
subst 20560 20561 20532 20566 20570
= 20530 42
refl 20518
law 20573
subst 20572 128 4685 20064 20574
subst 20531 20558 20532 20571 20575
subst 20531 20532 174 20557 20576
subst 20531 174 18 2307 20577
mp 20519 20529 20578
mp 129 20517 20579
intro 20580
mp 147 2307 20581
intro 20582
gen 20583
mp 177 2307 20584
intro 20585
dne 20586
intro 20587
gen 20588
gen 20589
gen 20590
mp 182 20516 20591
intro 20592
+ 3004 1
= 20594 161
imp 20595 89
all 20596
imp 20597 89
+ 3013 1
= 20599 3004
imp 20600 89
all 20601
imp 20602 89
+ 2303 1344
+ 3004 20604
= 20605 161
spec 20601 20604 2307
+ 1570 64
+ 3013 20608
= 20609 2312
= 1 14877
refl 586
law 20612
subst 20611 586 142 2307 20613
subst 2516 142 586 20614 7557
* 14877 5
+ 1570 20616
+ 3013 20617
* 14877 1
= 20618 20619
= 1 8981
refl 128
law 20622
subst 20621 128 17 2307 20623
subst 1222 17 128 20624 4076
= 20618 1
+ 2303 2824
+ 6182 20627
+ 64 20628
* 586 128
* 14877 8981
= 1 20631
= 20631 1
+ 5 479
* 20634 4685
+ 17 281
* 20636 19987
= 20637 1
+ 64 2303
+ 6182 2824
+ 20639 20640
+ 5554 1570
+ 8351 5212
+ 20642 20643
= 20644 1
+ 2303 20640
+ 64 20646
+ 1570 20643
+ 5554 20648
= 20649 15716
+ 1570 14956
+ 8351 2813
= 20651 20652
spec 2829 6182 2830
spec 20653 2824 20654
refl 20647
law 20656
subst 20650 20646 20628 20655 20657
+ 20642 1
= 20659 20086
spec 15831 2303 15832
spec 20660 20640 20661
subst 20645 20647 20629 20658 20662
* 5 4685
* 479 4685
+ 20664 20665
* 17 19987
* 281 19987
+ 20667 20668
= 20669 1
+ 20639 20665
+ 20642 20668
= 20672 20659
= 20668 1
+ 1311 3004
+ 6023 3013
= 20676 1
+ 6182 3004
+ 8351 3013
= 20679 14956
spec 15549 127 15550
refl 20678
law 20682
subst 20680 3004 2824 20681 20683
+ 1 3013
= 20676 20685
refl 20675
law 20687
subst 20686 1311 6182 15551 20688
subst 20677 20678 20640 20684 20689
* 281 8
+ 6023 3393
= 20691 20692
spec 9394 1 9395
spec 20693 127 20694
subst 20674 20675 20640 20690 20695
refl 20671
law 20697
subst 20673 20665 20640 20696 20698
+ 1 20668
= 20669 20700
= 20667 1
+ 59 2303
+ 69 1570
= 20704 2814
refl 20703
law 20706
subst 20705 59 64 17046 20707
spec 15092 1 15093
spec 72 127 20709
subst 20702 20703 20639 20708 20710
refl 20666
law 20712
subst 20701 20664 20639 20711 20713
subst 20670 20671 20641 20699 20714
* 20636 1
+ 70 3393
= 20716 20717
* 150 1
+ 368 59
= 20719 20720
all 20721
spec 80 5 2307
spec 20722 479 20723
spec 20718 4685 20724
subst 20638 20666 20641 20715 20725
subst 20638 20641 20629 20663 20726
* 20634 128
* 20636 8981
= 20729 20716
refl 20728
law 20731
subst 20730 128 4685 20064 20732
* 1 8981
= 20631 20734
spec 8705 5 8706
refl 20630
law 20737
subst 20735 586 20634 20736 20738
subst 20633 20728 20635 20733 20739
subst 20633 20635 20629 20727 20740
subst 20632 20630 20629 20741 20738
+ 6182 2303
+ 64 20743
+ 2824 20744
+ 8351 1570
+ 5554 20746
+ 5212 20747
= 20748 1
+ 2824 20743
+ 64 20750
+ 5212 20746
+ 5554 20752
= 20753 15716
= 20752 1
+ 2824 2303
+ 6182 20756
+ 5212 1570
+ 8351 20758
= 20759 14956
+ 5212 1
+ 1 5212
= 20761 20762
spec 15 2824 2307
spec 20763 2303 20764
refl 20757
law 20766
subst 20760 20756 20627 20765 20767
+ 5212 14956
+ 8351 20761
= 20769 20770
+ 5974 8
+ 5974 1
+ 5 20773
= 20772 20774
all 20775
spec 34 2824 2307
spec 20776 6182 20777
spec 20771 2303 20778
subst 20755 20757 20628 20768 20779
refl 20751
law 20781
subst 20754 20750 20628 20780 20782
+ 5212 15716
+ 5554 20761
= 20784 20785
spec 20776 64 20777
spec 20786 20743 20787
subst 20749 20751 20629 20783 20788
* 586 1
+ 2303 20790
+ 2824 20791
+ 5212 20617
= 20793 20761
= 20617 1
+ 64 6182
+ 2303 20796
+ 5554 8351
+ 1570 20798
= 20799 1
+ 2303 6182
+ 64 20801
+ 1570 8351
+ 5554 20803
= 20804 15716
spec 2815 6182 2816
refl 20802
law 20807
subst 20805 20801 20743 20806 20808
spec 20087 6182 20088
subst 20800 20802 20744 20809 20810
= 20617 2813
= 20616 1
* 20634 1
* 20636 5
= 20815 1
+ 59 1311
+ 69 6023
= 20818 1
+ 64 1311
+ 5554 6023
= 20821 15716
refl 20820
law 20823
subst 20822 1311 6182 15551 20824
= 20818 9363
refl 20817
law 20827
subst 20826 59 64 17046 20828
subst 20819 20820 20796 20825 20829
spec 20718 1 20724
subst 20816 20817 20796 20830 20831
= 20616 64
refl 20790
law 20834
subst 20833 586 20634 20736 20835
subst 20813 20814 20796 20832 20836
refl 20791
law 20838
subst 20812 20790 20796 20837 20839
subst 20795 20797 20744 20811 20840
refl 20792
law 20842
subst 20794 20791 20744 20841 20843
+ 1 20617
= 20618 20845
+ 3004 20791
refl 20847
law 20848
subst 20846 3004 2824 20681 20849
subst 20626 20792 20745 20844 20850
subst 20626 20745 20629 20789 20851
subst 20626 20629 20630 20742 20852
subst 20620 128 17 20625 20853
subst 20610 586 142 20615 20854
mp 20606 20607 20855
intro 20856
mp 20603 2307 20857
intro 20858
gen 20859
mp 131 2307 20860
intro 20861
dne 20862
mp 20598 2307 20863
intro 20864
gen 20865
mp 146 2307 20866
intro 20867
dne 20868
intro 20869
intro 20870
gen 20871
gen 20872
gen 20873
gen 20874
mp 173 20593 20875
intro 20876
+ 5387 1
= 20878 148
imp 20879 89
all 20880
imp 20881 89
+ 281 142
+ 20883 1
= 20884 5387
imp 20885 89
all 20886
imp 20887 89
+ 5387 8
= 20889 148
spec 20886 8 2307
+ 20883 18
= 20892 4685
+ 14877 1
= 20892 20894
= 20892 1
+ 127 479
+ 5 20897
+ 1 20898
+ 586 128
+ 14877 8981
= 1 20901
= 20901 1
+ 20634 4685
+ 20636 19987
= 20905 1
+ 1 20897
+ 5 20907
spec 32 20897 15337
+ 479 4685
+ 5 20910
+ 281 19987
+ 17 20912
= 20913 25
= 20912 1
+ 1 5387
+ 5 20883
= 20917 8
spec 8705 127 8706
refl 20916
law 20920
subst 20918 5387 20897 20919 20921
+ 629 8
+ 5 8834
= 20923 20924
all 20925
spec 34 479 2307
spec 20926 1 20927
spec 8590 127 20928
subst 20915 20916 20907 20922 20929
refl 20911
law 20931
subst 20914 20910 20907 20930 20932
+ 20636 1
+ 17 3360
= 20934 20935
spec 14985 479 14986
spec 20936 4685 20937
subst 20906 20911 20908 20933 20938
subst 20906 20908 20899 20909 20939
+ 20634 128
+ 20636 8981
= 20942 20934
refl 20941
law 20944
subst 20943 128 4685 20064 20945
+ 1 8981
= 20901 20947
refl 20900
law 20949
subst 20948 586 20634 20736 20950
subst 20903 20941 20904 20946 20951
subst 20903 20904 20899 20940 20952
subst 20902 20900 20899 20953 20950
+ 20897 13
+ 142 281
+ 20956 3758
= 20957 1
+ 1 20634
+ 127 20959
+ 5 20636
+ 142 20961
= 20962 1
+ 127 20634
+ 1 20964
+ 142 20636
+ 5 20966
= 20967 8
+ 142 25
= 20969 20546
spec 15477 5 15478
spec 20970 479 20971
refl 20965
law 20973
subst 20968 20964 20898 20972 20974
spec 15487 20634 15488
subst 20963 20965 20899 20975 20976
+ 479 13
+ 127 20978
+ 281 3758
+ 142 20980
= 20981 143
= 20980 1
+ 1 586
+ 5 14877
= 20985 8
refl 20984
law 20987
subst 20986 586 20634 20736 20988
spec 8590 5 20928
subst 20983 20984 20959 20989 20990
refl 20979
law 20992
subst 20982 20978 20959 20991 20993
+ 20956 1
+ 142 3360
= 20995 20996
= 9120 15474
all 20998
spec 23 127 2307
spec 20999 479 21000
spec 20997 13 21001
subst 20958 20979 20960 20994 21002
subst 20958 20960 20899 20977 21003
+ 20897 8
+ 20956 18
= 21006 20995
refl 21005
law 21008
subst 21007 8 13 5255 21009
+ 1 18
= 20892 21011
refl 20889
law 21013
subst 21012 5387 20897 20919 21014
subst 20896 21005 20955 21010 21015
subst 20896 20955 20899 21004 21016
subst 20896 20899 20900 20954 21017
subst 20895 128 17 20625 21018
subst 20893 586 142 20615 21019
mp 20890 20891 21020
intro 21021
mp 20888 2307 21022
intro 21023
gen 21024
mp 131 2307 21025
intro 21026
dne 21027
mp 20882 2307 21028
intro 21029
gen 21030
mp 146 2307 21031
intro 21032
dne 21033
intro 21034
intro 21035
gen 21036
gen 21037
gen 21038
gen 21039
mp 160 20877 21040
intro 21041
= 15485 17
spec 7419 8 2307
+ 479 18
= 21045 1
= 21045 13
= 1 12545
subst 21048 8981 127 2307 12675
subst 2352 127 8981 21049 5002
+ 1 19987
+ 12545 5
= 1 21052
= 21052 1
+ 12851 5
= 21055 1
+ 5 7543
spec 32 142 15337
+ 17 586
= 21059 25
spec 8343 1 8344
refl 15486
law 21062
subst 21060 143 7543 21061 21063
+ 12851 1
+ 17 3347
= 21065 21066
spec 14985 142 14986
spec 21067 1 21068
subst 21056 15486 21057 21064 21069
subst 21056 21057 21051 21058 21070
= 21052 13
spec 8343 5 8344
refl 9109
law 21074
subst 21072 8981 19987 21073 21075
subst 21054 20567 21051 21071 21076
subst 21053 9109 21051 21077 21075
+ 142 13
+ 479 3758
= 21080 1
+ 5 12545
= 21082 8
refl 20947
law 21084
subst 21083 8981 19987 21073 21085
spec 8591 1 8592
spec 15476 5 21087
subst 21081 20947 21051 21086 21088
= 21045 3347
refl 15485
law 21091
subst 21090 8 13 5255 21092
subst 21046 21079 21051 21089 21093
subst 21046 21051 9109 21078 21094
subst 21047 8981 127 21050 21095
subst 21046 128 17 20625 21096
mp 21043 21044 21097
intro 21098
mp 7421 2307 21099
intro 21100
gen 21101
mp 131 2307 21102
intro 21103
dne 21104
mp 14558 2307 21105
intro 21106
gen 21107
mp 131 2307 21108
intro 21109
dne 21110
intro 21111
intro 21112
gen 21113
gen 21114
gen 21115
mp 141 21042 21116
intro 21117
= 2887 1
spec 121 0 2307
= 17498 1
subst 21121 5 1 2307 8140
mp 21119 21120 21122
intro 21123
intro 21124
gen 21125
gen 21126
mp 126 21118 21127
intro 21128
= 2310 208
spec 115 51 2307
subst 1151 208 246 2901 20376
subst 2884 246 208 21132 2851
mp 21130 21131 21133
intro 21134
gen 21135
mp 118 21129 21136
intro 21137
spec 110 1 2307
mp 3 21139 7104
intro 21140
gen 21141
mp 113 21138 21142
intro 21143
= 2885 1
spec 105 0 2307
mp 21145 21146 2891
intro 21147
gen 21148
mp 108 21144 21149
intro 21150
* 1 0
= 21152 0
spec 100 0 2307
mul0 1
law 21155
mp 21153 21154 21156
intro 21157
gen 21158
mp 103 21151 21159
intro 21160
spec 95 1 2307
mp 56 21162 15612
intro 21163
gen 21164
mp 98 21161 21165
intro 21166
spec 90 51 2307
mp 53 21168 15137
intro 21169
gen 21170
mp 93 21167 21171
intro 21172
* 69 208
* 17 236
= 21174 21175
imp 84 21176
all 21177
* 59 0
* 5 21152
= 21179 21180
ind 84
* 69 0
= 21183 1
= 3579 70
= 1 7693
refl 21152
law 21187
subst 21186 21152 0 21156 21188
refl 7693
law 21190
subst 21185 0 21152 21189 21191
= 1 3579
mul0 5
law 21194
subst 21193 7693 0 21195 21191
subst 3556 7693 21180 21192 21196
mul0 59
law 21198
subst 21184 0 21180 21197 21199
mp 21181 21182 21200
* 463 6
= 21202 1
+ 82 69
* 463 5
+ 21205 463
= 21206 1
+ 83 69
+ 18158 463
= 21209 1
+ 59 5
* 17 21211
+ 69 17
* 127 21213
= 21214 368
= 1 19961
mulS 5 1
law 21217
refl 236
law 21219
subst 21216 236 21211 21218 21220
refl 21212
law 21222
subst 21215 21211 236 21221 21223
= 1 21214
* 127 1207
+ 18158 368
= 21226 21227
spec 15897 59 15898
spec 21228 5 21229
subst 21225 21212 21208 21230 21223
subst 21210 21212 21175 21224 21231
= 21206 17299
refl 21204
law 21234
subst 21233 82 83 2307 21235
subst 21207 21208 21175 21232 21236
mulS 69 1
law 21238
subst 21203 21204 21175 21237 21239
intro 21240
gen 21241
mp 21178 21201 21242
gen 21243
gen 21244
mp 87 21173 21245
intro 21246
* 4684 5
= 21248 1
* 1 18
* 5 4684
= 21251 1
+ 2297 64
+ 2303 5554
= 21254 1
+ 70 64
+ 163 5554
= 21257 3516
spec 66 1 2307
spec 65 5 21259
refl 21256
law 21261
subst 21258 64 59 21260 21262
= 21254 20040
spec 65 17 21259
refl 21253
law 21266
subst 21264 2297 70 21265 21267
subst 21255 21256 77 21263 21268
* 5 128
+ 2303 59
= 21270 21271
spec 73 17 15129
spec 21272 5 21273
subst 21252 21253 77 21269 21274
* 4684 1
* 1 4684
= 21276 21277
spec 66 18 2307
spec 21278 1 21279
subst 21249 21250 77 21275 21280
gen 21281
gen 21282
gen 21283
mp 81 21247 21284
intro 21285
* 17 5247
+ 69 235
= 21287 21288
imp 72 21289
all 21290
* 5 2885
+ 59 7693
= 21292 21293
ind 72
* 17 2887
= 21296 1
= 69 1
+ 59 0
+ 69 0
= 21300 1207
refl 21299
law 21302
subst 21301 0 7693 21196 21303
= 1 21300
add0 59
law 21306
subst 21305 21299 59 21307 21303
subst 21298 21299 21293 21304 21308
= 21296 70
refl 21292
law 21311
subst 21310 2885 1 2891 21312
subst 21297 59 21293 21309 21313
mp 21294 21295 21314
* 127 5248
= 21316 1
* 17 9
* 127 5235
= 21319 1
+ 68 17
* 127 18
+ 21322 127
= 21323 1
+ 71 17
+ 463 163
+ 21326 127
= 21327 1
+ 70 17
+ 69 21329
+ 163 127
+ 463 21331
= 21332 1407
mulS 17 1
law 21334
subst 19882 235 21329 21335 19884
refl 21330
law 21337
subst 21333 21329 235 21336 21338
+ 21326 1
+ 463 3516
= 21340 21341
+ 7158 1
+ 1438 8
= 21343 21344
all 21345
spec 23 69 2307
spec 21346 70 21347
spec 21342 17 21348
subst 21328 21330 21288 21339 21349
= 21323 4685
refl 21321
law 21352
subst 21351 68 71 2307 21353
subst 21324 21325 21288 21350 21354
mulS 17 8
law 21356
subst 21320 21321 21288 21355 21357
= 21316 368
refl 21287
law 21360
subst 21359 5247 9 20178 21361
subst 21317 21318 21288 21358 21362
intro 21363
gen 21364
mp 21291 21315 21365
gen 21366
gen 21367
mp 75 21286 21368
intro 21369
= 236 18972
imp 65 21371
all 21372
= 21152 48
ind 65
= 7693 1
= 1 7107
spec 49 1 2307
refl 48
law 21379
subst 21377 48 0 21378 21380
subst 21376 0 48 21381 21156
mp 21374 21375 21382
= 19961 1
= 21213 1
+ 64 5
* 6 17
= 1 21387
spec 62 1 2307
spec 61 5 21389
refl 18972
law 21391
subst 21388 18972 21386 21390 21392
= 21213 42
refl 21211
law 21395
subst 21394 59 64 2307 21396
subst 21385 21386 18972 21393 21397
subst 21384 21211 18972 21398 21218
intro 21399
gen 21400
mp 21373 21383 21401
gen 21402
mp 67 21370 21403
intro 21404
* 6 208
+ 236 208
= 21406 21407
imp 61 21408
all 21409
+ 21152 0
= 19090 21411
ind 61
= 19094 1
+ 7693 0
= 1 21415
add0 21152
law 21417
refl 21411
law 21419
subst 21416 21411 21152 21418 21420
subst 3556 21152 21411 21421 21189
subst 21414 0 21411 21422 19098
mp 21412 21413 21423
* 183 6
= 21425 1
+ 7447 183
= 21427 1
+ 60 6
+ 69 5
+ 21430 183
= 21431 1
+ 60 5
s 21433
+ 21430 17
s 21435
= 21436 1
+ 21211 1
s 21438
+ 21213 5
s 21440
= 21441 1
+ 21211 208
+ 21213 6
= 21444 2991
refl 21443
law 21446
subst 21445 21211 236 21221 21447
= 1 21444
addS 21211 1
law 21450
subst 21449 21443 21439 21451 21447
subst 21442 21443 21407 21448 21452
= 21436 208
+ 21430 1
+ 1207 5
= 21455 21456
+ 556 1
+ 1407 5
= 21458 21459
all 21460
spec 29 59 2307
spec 21461 1 21462
spec 21457 5 21463
refl 21434
law 21465
subst 21454 21433 21438 21464 21466
subst 21437 21439 21407 21453 21467
addS 60 5
law 21469
subst 21432 21434 21407 21468 21470
= 21427 20403
subst 21472 58 60 2307 19211
subst 21428 21429 21407 21471 21473
mulS 6 1
law 21475
subst 21426 19209 21407 21474 21476
intro 21477
gen 21478
mp 21410 21424 21479
gen 21480
mp 63 21405 21481
intro 21482
* 51 208
= 21484 208
imp 56 21485
all 21486
= 19733 0
ind 56
mp 21488 21489 19813
* 51 6
= 21491 1
+ 55 51
+ 247 51
= 21494 1
+ 55 0
s 21496
+ 247 0
s 21498
= 21499 1
s 55
= 248 208
refl 21501
law 21503
subst 21502 55 1 2307 21504
= 21499 208
add0 55
law 21507
refl 21497
law 21509
subst 21506 21496 55 21508 21510
subst 21500 21501 208 21505 21511
addS 55 0
law 21513
subst 21495 21497 208 21512 21514
mulS 51 1
law 21516
subst 21492 21493 208 21515 21517
intro 21518
gen 21519
mp 21487 21490 21520
mp 57 21483 21521
intro 21522
= 15076 1
+ 21152 1
+ 7693 5
= 21526 1
= 21526 13
refl 21525
law 21529
subst 21528 21152 0 21156 21530
subst 21527 2 1 7104 21531
mulS 1 0
law 21533
subst 21524 21525 1 21532 21534
gen 21535
mp 54 21523 21536
intro 21537
* 0 208
= 21539 0
imp 49 21540
all 21541
* 0 0
= 21543 0
ind 49
mul0 0
law 21546
mp 21544 21545 21547
* 0 6
= 21549 1
+ 48 0
+ 7107 0
= 21552 1
add0 48
law 21554
subst 21553 48 0 2307 21555
mulS 0 1
law 21557
subst 21550 21551 0 21556 21558
intro 21559
gen 21560
mp 21542 21548 21561
mp 50 21538 21562
intro 21563
= 128 25
imp 21565 10194
= 143 8
imp 21567 7177
all 21568
spec 40 17 2307
spec 21569 5 21570
spec 21566 1 21571
= 150 1
= 8599 1
spec 14 5 2850
subst 21574 13 8 21575 2307
subst 21573 42 8 21576 8636
mp 36 21572 21577
intro 21578
gen 21579
gen 21580
gen 21581
mp 47 21564 21582
intro 21583
+ 17 208
= 21585 5247
imp 21586 37
imp 38 21587
all 21588
= 2887 2885
imp 21590 119
ind 38
subst 21121 2885 1 2891 2307
subst 1454 2887 1 21593 20414
intro 21594
mp 21591 21592 21595
= 20440 9
inj 25 8
law 21598
+ 127 6
= 21600 1
subst 21601 5247 9 20178 2307
= 1 21600
addS 17 1
law 21604
refl 21585
law 21606
subst 21603 21585 20440 21605 21607
subst 20443 21585 9 21602 21608
mp 21597 21599 21609
mp 36 2307 21610
intro 21611
intro 21612
gen 21613
mp 21589 21596 21614
gen 21615
gen 21616
mp 41 21584 21617
intro 21618
+ 127 18
= 21620 1
+ 4684 5
= 21622 1
+ 9169 1
= 21624 15743
spec 14985 17 14986
spec 21625 1 21626
= 21622 13
spec 8634 5 8635
refl 19
law 21630
subst 21628 18 3758 21629 21631
subst 21623 4251 31 21627 21632
= 1 21622
+ 4684 1
= 21635 15742
spec 15766 5 15767
spec 21636 1 21637
subst 21634 19 20 21638 21631
subst 21621 19 31 21633 21639
gen 21640
gen 21641
gen 21642
mp 35 21619 21643
intro 21644
+ 17 13
+ 150 17
= 1 21647
spec 15766 1 15767
spec 14984 5 21649
refl 26
law 21651
subst 21648 26 21646 21650 21652
= 21620 128
refl 20
law 21655
subst 21654 8 13 5255 21656
subst 21621 21646 26 21653 21657
subst 21623 20 26 21658 21638
gen 21659
gen 21660
gen 21661
mp 30 21645 21662
intro 21663
+ 18 208
+ 17 5247
= 21665 21666
imp 21 21667
all 21668
+ 8 0
+ 5 2885
= 21670 21671
ind 21
+ 18 0
= 21674 1
= 1 2887
refl 2885
law 21677
subst 21676 2885 1 2891 21678
subst 5004 1 2885 21679 5142
add0 8
law 21681
subst 21675 8 21671 21680 21682
mp 21672 21673 21683
+ 4684 6
= 21685 1
s 19
s 21622
= 21688 1
s 20
s 21620
= 21691 1
+ 17 9
+ 127 5235
= 21694 128
refl 21693
law 21696
subst 21695 9 5247 20179 21697
= 1 21694
addS 17 8
law 21700
subst 21699 21693 21690 21701 21697
subst 21692 21693 21666 21698 21702
= 21688 208
refl 21687
law 21705
subst 21704 19 20 2307 21706
subst 21689 21690 21666 21703 21707
addS 18 1
law 21709
subst 21686 21687 21666 21708 21710
intro 21711
gen 21712
mp 21669 21684 21713
gen 21714
gen 21715
mp 24 21664 21716
intro 21717
= 5247 4224
imp 14 21719
all 21720
= 2885 2
ind 14
= 1 9110
refl 2
law 21725
subst 21724 2 1 7104 21726
subst 21119 1 2 21727 2891
mp 21722 21723 21728
spec 11 1 2307
spec 10 5 21730
subst 4226 4224 4165 21731 4232
subst 5276 8 13 2307 5278
subst 5246 4165 4224 21732 21733
subst 5250 9 4224 21734 20178
intro 21735
gen 21736
mp 21721 21729 21737
gen 21738
mp 16 21718 21739
intro 21740
+ 6 208
s 5247
= 21742 21743
imp 10 21744
all 21745
+ 208 0
= 21747 2886
ind 10
+ 6 0
= 21750 1
subst 20354 1 2885 21679 20376
add0 208
law 21753
subst 21751 208 2886 21752 21754
mp 21748 21749 21755
+ 183 6
= 21757 1
s 7
s 17484
= 21760 1
s 9
s 5235
= 21763 208
refl 21762
law 21765
subst 21764 9 5247 20179 21766
= 21760 208
refl 21759
law 21769
subst 21768 7 9 2307 21770
subst 21761 21762 21743 21767 21771
addS 6 1
law 21773
subst 21758 21759 21743 21772 21774
intro 21775
gen 21776
mp 21746 21756 21777
gen 21778
mp 12 21741 21779
intro 21780
+ 0 208
= 21782 208
imp 3 21783
all 21784
= 19830 0
ind 3
mp 21786 21787 19832
+ 0 6
= 21789 1
s 2
s 9110
= 21792 208
refl 21791
law 21794
subst 21793 2 1 2307 21795
addS 0 1
law 21797
subst 21790 21791 208 21796 21798
intro 21799
gen 21800
mp 21785 21788 21801
mp 4 21781 21802"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 12
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 10
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 12 result9
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 10 result12
    (link Peanis.Theory.pa target part12.rest 3 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → ((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n0 * n2)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = (n0 * n1)) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = (n0 * n1)) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (n0 * n2)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n0 * n2)) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n0 * n2)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ (n3 + n4)) + n7) = (Nat.succ ((Nat.succ (n0 * n2)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n0 * n2)) * n6))) + (n3 + n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = ((n0 * n2) + (Nat.succ n3))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n0 * n1)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n8) → False)) → False) → (n10 = (Nat.succ 0))))) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9))) → False)) → False) → False)) → False)) → ((((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n0 * n1)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n8) → False)) → False) → (n10 = (Nat.succ 0))))) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ ((n0 * n2) + (Nat.succ n3))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ ((n0 * n2) + (Nat.succ n3))) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n2)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n8) → False)) → False) → (n10 = (Nat.succ 0))))) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9))) → False)) → False) → False)) → False)) → ((((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n8) → False)) → False) → (n10 = (Nat.succ 0))))) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = ((n0 * n2) + (Nat.succ n3))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n8) → False)) → False) → (n10 = (Nat.succ 0))))) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9))) → False)) → False) → False)) → False)) → ((((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n8) → False)) → False) → (n10 = (Nat.succ 0))))) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ (n4 + n5)) + n8) = (Nat.succ ((Nat.succ ((n0 * n2) + (Nat.succ n3))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ ((n0 * n2) + (Nat.succ n3))) * n7))) + (n4 + n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n0 * n2))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = (n0 * n1))) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = (n0 * n1))) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (n0 * n2)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n0 * n2)) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n0 * n2))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ (n3 + n4)) + n7) = (Nat.succ ((Nat.succ (n0 * n2)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n0 * n2)) * n6))) + (n3 + n4))))))))))))) → (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = ((n0 * n2) + (Nat.succ n3)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n0 * n1))) → ((∃ n11 : Nat, ((n10 * n11) = n8)) → (n10 = (Nat.succ 0))))) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9)))))) ∧ (((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n0 * n1))) → ((∃ n11 : Nat, ((n10 * n11) = n8)) → (n10 = (Nat.succ 0))))) → False) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ ((n0 * n2) + (Nat.succ n3))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ ((n0 * n2) + (Nat.succ n3))) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n2))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n8)) → (n10 = (Nat.succ 0))))) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9)))))) ∧ (((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n8)) → (n10 = (Nat.succ 0))))) → False) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) + n5)))))))) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = ((n0 * n2) + (Nat.succ n3)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n8)) → (n10 = (Nat.succ 0))))) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9)))))) ∧ (((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n8)) → (n10 = (Nat.succ 0))))) → False) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ (n4 + n5)) + n8) = (Nat.succ ((Nat.succ ((n0 * n2) + (Nat.succ n3))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ ((n0 * n2) + (Nat.succ n3))) * n7))) + (n4 + n5))))))))))))))))))))) :=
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
