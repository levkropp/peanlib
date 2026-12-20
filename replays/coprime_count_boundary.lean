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
s 54
= 51 245
imp 246 7
all 247
imp 248 7
imp 249 125
all 250
all 251
s 133
* 253 11
s 254
= 130 255
imp 256 7
all 257
imp 258 7
* 3 255
+ 260 13
= 28 261
imp 262 7
all 263
imp 264 7
imp 265 7
imp 259 266
imp 267 7
imp 268 7
imp 252 269
imp 270 7
imp 271 7
imp 49 272
imp 273 7
imp 274 7
all 275
imp 276 7
imp 277 7
all 278
imp 279 7
s 53
= 51 281
imp 282 7
all 283
imp 284 7
imp 285 177
all 286
all 287
s 183
* 289 11
s 290
= 182 291
imp 292 7
all 293
imp 294 7
* 3 291
+ 296 5
= 28 297
imp 298 7
all 299
imp 300 7
imp 301 7
imp 295 302
imp 303 7
imp 304 7
imp 288 305
imp 306 7
imp 307 7
imp 49 308
imp 309 7
imp 310 7
all 311
imp 312 7
imp 313 7
all 314
imp 315 7
imp 249 177
all 317
all 318
= 216 255
imp 320 7
all 321
imp 322 7
+ 260 214
= 28 324
imp 325 7
all 326
imp 327 7
imp 328 7
imp 323 329
imp 330 7
imp 331 7
imp 319 332
imp 333 7
imp 334 7
imp 49 335
imp 336 7
imp 337 7
all 338
imp 339 7
imp 340 7
all 341
imp 342 7
imp 316 343
imp 280 344
all 345
all 346
imp 244 347
imp 33 348
imp 26 349
all 350
all 351
all 352"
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
v n10
* 1652 800
= 184 1653
imp 1654 89
all 1655
imp 1656 89
v n11
* 1658 1652
= 59 1659
imp 1660 89
all 1661
imp 1662 89
imp 1663 291
all 1664
imp 1665 311
imp 1665 89
imp 1667 325
imp 1668 89
imp 1666 1669
imp 1670 89
imp 280 1671
imp 1657 1672
all 1673
all 1674
* 800 281
s 1676
* 1677 5
s 1678
= 775 1679
imp 1680 89
all 1681
imp 1682 89
* 1 1679
+ 1684 127
= 17 1685
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
imp 1683 1690
imp 1691 89
imp 1692 89
imp 1675 1693
imp 1694 89
imp 1695 89
imp 261 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
all 1705
v n12
* 1707 1658
= 59 1708
imp 1709 89
all 1710
imp 1711 89
imp 1712 291
all 1713
imp 1714 311
imp 1714 89
imp 1716 325
imp 1717 89
imp 1715 1718
imp 1719 89
imp 280 1720
imp 793 1721
all 1722
all 1723
imp 1724 884
imp 1725 89
imp 1726 89
imp 261 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
hyp
spec 974 1438 1739
spec 1738 161 1740
s 1653
= 184 1742
imp 1743 89
all 1744
imp 1745 89
= 59 1652
imp 1747 89
all 1748
imp 1749 89
imp 1750 291
all 1751
imp 1752 311
imp 1752 89
imp 1754 325
imp 1755 89
imp 1753 1756
imp 1757 89
imp 280 1758
imp 1746 1759
all 1760
all 1761
+ 479 142
s 1763
+ 1764 1
s 1677
* 1766 5
s 1767
= 1765 1768
imp 1769 89
all 1770
imp 1771 89
* 1 1768
+ 1773 1763
= 17 1774
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
imp 1772 1779
imp 1780 89
imp 1781 89
imp 1762 1782
imp 1783 89
imp 1784 89
imp 261 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
= 184 833
imp 1794 89
all 1795
imp 1796 89
= 59 1658
imp 1798 89
all 1799
imp 1800 89
imp 1801 291
all 1802
imp 1803 311
imp 1803 89
imp 1805 325
imp 1806 89
imp 1804 1807
imp 1808 89
imp 280 1809
imp 1797 1810
all 1811
all 1812
* 1115 5
s 1814
= 775 1815
imp 1816 89
all 1817
imp 1818 89
* 1 1815
+ 1820 127
= 17 1821
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
imp 1819 1826
imp 1827 89
imp 1828 89
imp 1813 1829
imp 1830 89
imp 1831 89
imp 261 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
all 1841
= 59 1707
imp 1843 89
all 1844
imp 1845 89
imp 1846 291
all 1847
imp 1848 311
imp 1848 89
imp 1850 325
imp 1851 89
imp 1849 1852
imp 1853 89
imp 280 1854
imp 793 1855
all 1856
all 1857
imp 1858 884
imp 1859 89
imp 1860 89
imp 261 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
spec 974 142 1739
spec 1872 127 1873
* 1658 833
s 1875
= 184 1876
imp 1877 89
all 1878
imp 1879 89
imp 1880 1810
all 1881
all 1882
+ 281 479
s 1884
+ 1885 1
* 833 629
s 1887
s 1888
* 1889 5
s 1890
= 1886 1891
imp 1892 89
all 1893
imp 1894 89
* 1 1891
+ 1896 1884
= 17 1897
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
imp 1895 1902
imp 1903 89
imp 1904 89
imp 1883 1905
imp 1906 89
imp 1907 89
imp 261 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
= 184 1875
imp 1917 89
all 1918
imp 1919 89
imp 1920 1810
all 1921
all 1922
+ 142 127
s 1924
+ 1925 1
* 1888 5
s 1927
= 1926 1928
imp 1929 89
all 1930
imp 1931 89
* 1 1928
+ 1933 1924
= 17 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
imp 1932 1939
imp 1940 89
imp 1941 89
imp 1923 1942
imp 1943 89
imp 1944 89
imp 261 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 285 290
imp 979 1954
all 1955
imp 1956 89
* 1707 1652
s 1958
= 184 1959
imp 1960 89
all 1961
imp 1962 89
imp 1963 1855
all 1964
all 1965
s 1742
* 1967 5
s 1968
= 775 1969
imp 1970 89
all 1971
imp 1972 89
* 1 1969
+ 1974 127
= 17 1975
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
imp 1973 1980
imp 1981 89
imp 1982 89
imp 1966 1983
imp 1984 89
imp 1985 89
imp 261 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
+ 127 17
+ 1 127
= 18 1996
= 1 142
* 800 629
= 59 1999
imp 2000 89
all 2001
imp 2002 89
= 59 1676
imp 2004 89
all 2005
imp 2006 89
imp 2007 290
imp 2003 2008
all 2009
imp 2010 89
= 127 6
imp 2010 2012
imp 2011 1453
imp 2014 89
imp 2013 2015
imp 1880 1721
all 2017
all 2018
+ 899 1
= 2020 1891
imp 2021 89
all 2022
imp 2023 89
+ 1896 281
= 17 2025
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
imp 2024 2030
imp 2031 89
imp 2032 89
imp 2019 2033
imp 2034 89
imp 2035 89
imp 261 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 1920 1721
all 2045
all 2046
= 672 1928
imp 2048 89
all 2049
imp 2050 89
+ 1933 142
= 17 2052
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
imp 2051 2057
imp 2058 89
imp 2059 89
imp 2047 2060
imp 2061 89
imp 2062 89
imp 261 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
= 184 1958
imp 2072 89
all 2073
imp 2074 89
v n13
* 2076 1707
= 59 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 291
all 2082
imp 2083 311
imp 2083 89
imp 2085 325
imp 2086 89
imp 2084 2087
imp 2088 89
imp 280 2089
imp 2075 2090
all 2091
all 2092
+ 673 1
* 1742 5
s 2095
= 2094 2096
imp 2097 89
all 2098
imp 2099 89
* 1 2096
+ 2101 479
= 17 2102
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
imp 2100 2107
imp 2108 89
imp 2109 89
imp 2093 2110
imp 2111 89
imp 2112 89
imp 261 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 1963 2090
all 2122
all 2123
imp 2124 1983
imp 2125 89
imp 2126 89
imp 261 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
* 833 800
= 59 2136
imp 2137 89
all 2138
imp 2139 89
= 59 1887
imp 2141 89
all 2142
imp 2143 89
imp 2144 290
imp 2140 2145
all 2146
= 1 183
imp 2147 2148
imp 2147 89
imp 2150 1242
imp 2151 89
imp 2149 2152
imp 2153 89
imp 2135 2154
imp 2121 2155
* 2076 1658
= 184 2157
imp 2158 89
all 2159
imp 2160 89
v n14
* 2162 2076
= 59 2163
imp 2164 89
all 2165
imp 2166 89
imp 2167 291
all 2168
imp 2169 311
imp 2169 89
imp 2171 325
imp 2172 89
imp 2170 2173
imp 2174 89
imp 280 2175
imp 2161 2176
all 2177
all 2178
* 1876 5
s 2180
= 672 2181
imp 2182 89
all 2183
imp 2184 89
* 1 2181
+ 2186 142
= 17 2187
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 2185 2192
imp 2193 89
imp 2194 89
imp 2179 2195
imp 2196 89
imp 2197 89
imp 261 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
s 2157
= 184 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 2176
all 2212
all 2213
s 1876
* 2215 5
s 2216
= 775 2217
imp 2218 89
all 2219
imp 2220 89
* 1 2217
+ 2222 127
= 17 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 2221 2228
imp 2229 89
imp 2230 89
imp 2214 2231
imp 2232 89
imp 2233 89
imp 261 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
* 1652 833
= 59 2243
imp 2244 89
all 2245
imp 2246 89
= 59 1653
imp 2248 89
all 2249
imp 2250 89
imp 2251 290
imp 2247 2252
all 2253
imp 2254 1151
imp 2254 89
imp 2256 1153
imp 2257 89
imp 2255 2258
imp 2259 89
imp 2242 2260
imp 2206 2261
all 2262
v n15
* 2264 2162
= 59 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 291
all 2270
imp 2271 311
imp 2271 89
imp 2273 325
imp 2274 89
imp 2272 2275
imp 2276 89
imp 280 2277
imp 1022 2278
all 2279
all 2280
imp 2281 1097
imp 2282 89
imp 2283 89
imp 261 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 1119 2278
all 2293
all 2294
imp 2295 1139
imp 2296 89
imp 2297 89
imp 261 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 1663 1066
all 2307
imp 2308 1151
imp 2308 89
imp 2310 1153
imp 2311 89
imp 2309 2312
imp 2313 89
imp 2306 2314
imp 2292 2315
all 2316
all 2317
* 281 142
* 281 479
spec 1162 2320 1739
spec 2318 2319 2321
spec 2263 5 2322
spec 2156 127 2323
mp 2071 2324 1739
mp 2044 2325 1739
mp 2014 1739 1739
intro 2327
intro 2328
mp 2016 2326 2329
intro 2330
dne 2331
* 629 1
* 629 479
= 2333 2334
imp 2335 89
all 2336
imp 2337 89
= 281 51
= 51 281
s 51
+ 2341 1
= 2342 629
imp 2343 89
all 2344
imp 2345 89
= 2342 5
imp 2347 89
all 2348
imp 2349 89
= 51 1
imp 2351 89
imp 2350 2352
spec 204 51 1739
spec 2353 281 2354
imp 290 89
= 1 629
imp 2356 2357
imp 871 2358
all 2359
imp 2360 89
imp 2346 2361
mp 2346 1739 1739
intro 2363
intro 2364
mp 2362 1739 2365
intro 2366
dne 2367
mp 2346 2355 2368
refl 281
law 2370
subst 2357 281 51 1739 2371
mp 2340 2369 2372
intro 2373
= 2333 629
imp 2375 89
all 2376
imp 2377 89
imp 871 2008
* 629 281
= 2333 2380
imp 2381 89
all 2382
imp 2383 89
* 800 1
= 2385 1999
imp 2386 89
all 2387
imp 2388 89
imp 2140 1177
all 2390
imp 1026 1177
all 2392
imp 2391 2393
imp 2389 2394
* 833 1
= 2396 17
imp 2397 89
all 2398
imp 2399 89
imp 1750 1177
all 2401
imp 1179 2402
imp 2400 2403
all 2404
spec 1185 281 1739
spec 2405 2320 2406
spec 2395 2319 2407
= 2320 2320
spec 2382 479 1739
refl 2320
law 2411
mp 2409 2410 2412
intro 2413
mp 2384 2408 2414
mp 2010 2415 1739
spec 2379 281 2416
spec 92 281 1739
mp 2378 2417 2418
mp 2338 2419 1739
mp 2339 2374 2420
intro 2421
= 2319 2319
spec 2336 142 1739
refl 2319
law 2425
mp 2423 2424 2426
intro 2427
mp 2338 2422 2428
intro 2429
mp 2011 2332 2430
refl 127
law 2432
subst 1998 127 5 2431 2433
= 18 25
= 17 208
imp 1956 2436
imp 1957 1454
imp 2438 89
imp 2437 2439
s 833
= 184 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 1810
all 2446
all 2447
s 1115
* 2449 5
s 2450
= 2094 2451
imp 2452 89
all 2453
imp 2454 89
* 1 2451
+ 2456 479
= 17 2457
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 2455 2462
imp 2463 89
imp 2464 89
imp 2448 2465
imp 2466 89
imp 2467 89
imp 261 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
= 184 1652
imp 2477 89
all 2478
imp 2479 89
imp 2480 1855
all 2481
all 2482
s 800
* 2484 5
s 2485
= 672 2486
imp 2487 89
all 2488
imp 2489 89
* 1 2486
+ 2491 142
= 17 2492
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 2490 2497
imp 2498 89
imp 2499 89
imp 2483 2500
imp 2501 89
imp 2502 89
imp 261 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
s 1652
= 184 2512
imp 2513 89
all 2514
imp 2515 89
imp 2516 1855
all 2517
all 2518
s 2484
* 2520 5
s 2521
= 775 2522
imp 2523 89
all 2524
imp 2525 89
* 1 2522
+ 2527 127
= 17 2528
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2526 2533
imp 2534 89
imp 2535 89
imp 2519 2536
imp 2537 89
imp 2538 89
imp 261 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 979 290
imp 871 2548
all 2549
imp 2550 1151
imp 2550 89
imp 2552 1153
imp 2553 89
imp 2551 2554
imp 2555 89
imp 2547 2556
imp 2511 2557
= 184 1658
imp 2559 89
all 2560
imp 2561 89
= 59 2076
imp 2563 89
all 2564
imp 2565 89
imp 2566 291
all 2567
imp 2568 311
imp 2568 89
imp 2570 325
imp 2571 89
imp 2569 2572
imp 2573 89
imp 280 2574
imp 2562 2575
all 2576
all 2577
* 2441 5
s 2579
= 672 2580
imp 2581 89
all 2582
imp 2583 89
* 1 2580
+ 2585 142
= 17 2586
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2584 2591
imp 2592 89
imp 2593 89
imp 2578 2594
imp 2595 89
imp 2596 89
imp 261 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
s 1658
= 184 2606
imp 2607 89
all 2608
imp 2609 89
imp 2610 2575
all 2611
all 2612
s 2441
* 2614 5
s 2615
= 775 2616
imp 2617 89
all 2618
imp 2619 89
* 1 2616
+ 2621 127
= 17 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 2620 2627
imp 2628 89
imp 2629 89
imp 2613 2630
imp 2631 89
imp 2632 89
imp 261 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 871 290
imp 1026 2642
all 2643
imp 2644 1151
imp 2644 89
imp 2646 1153
imp 2647 89
imp 2645 2648
imp 2649 89
imp 2641 2650
imp 2605 2651
all 2652
= 59 2162
imp 2654 89
all 2655
imp 2656 89
imp 2657 291
all 2658
imp 2659 311
imp 2659 89
imp 2661 325
imp 2662 89
imp 2660 2663
imp 2664 89
imp 280 2665
imp 1022 2666
all 2667
all 2668
imp 2669 1097
imp 2670 89
imp 2671 89
imp 261 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 1119 2666
all 2681
all 2682
imp 2683 1139
imp 2684 89
imp 2685 89
imp 261 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 1750 1066
all 2695
imp 2696 1151
imp 2696 89
imp 2698 1153
imp 2699 89
imp 2697 2700
imp 2701 89
imp 2694 2702
imp 2680 2703
all 2704
all 2705
spec 1162 479 1739
spec 2706 142 2707
spec 2653 1 2708
spec 2558 17 2709
mp 1840 2710 1739
mp 2476 2711 1739
mp 2438 1739 1739
intro 2713
intro 2714
mp 2440 2712 2715
intro 2716
dne 2717
mp 1957 2718 1739
refl 17
law 2720
subst 1222 17 1 2719 2721
refl 8
law 2723
subst 2435 1 17 2722 2724
subst 1997 5 127 2434 2725
imp 979 2008
all 2727
imp 2728 89
imp 2075 1855
all 2730
all 2731
= 775 2096
imp 2733 89
all 2734
imp 2735 89
+ 2101 127
= 17 2737
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
imp 2736 2742
imp 2743 89
imp 2744 89
imp 2732 2745
imp 2746 89
imp 2747 89
imp 261 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 871 2145
all 2757
imp 2758 89
imp 2759 1994
imp 2756 2760
imp 793 2575
all 2762
all 2763
imp 2764 884
imp 2765 89
imp 2766 89
imp 261 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 903 2575
all 2776
all 2777
imp 2778 923
imp 2779 89
imp 2780 89
imp 261 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 1030 2789
imp 2775 2790
all 2791
spec 938 479 1739
spec 2792 2319 2793
spec 2761 8 2794
mp 1953 2795 1739
imp 285 2548
all 2797
imp 979 1177
all 2799
imp 398 2548
all 2801
imp 2800 2802
spec 1190 142 1739
spec 2803 479 2804
imp 2007 2548
all 2806
= 1311 2334
imp 2808 89
all 2809
imp 2810 89
* 281 1
= 2812 1676
imp 2813 89
all 2814
imp 2815 89
imp 2144 1177
all 2817
imp 2818 2800
imp 2816 2819
= 2333 17
imp 2821 89
all 2822
imp 2823 89
imp 871 1177
all 2825
imp 1179 2826
imp 2824 2827
all 2828
spec 1185 142 1739
spec 2829 2319 2830
spec 2820 479 2831
* 142 281
= 2833 2319
spec 2809 281 1739
= 1 2334
* 1 629
= 2333 2837
spec 66 281 1739
spec 2838 142 2839
subst 2836 2319 2833 2840 2426
mp 2834 2835 2841
intro 2842
mp 2811 2832 2843
imp 398 2642
all 2845
imp 2826 2846
spec 1190 479 1739
spec 2847 2319 2848
mp 2728 2849 1739
mp 2807 2844 2850
mp 2798 2805 2851
mp 1956 1739 2852
intro 2853
mp 2729 2796 2854
subst 1994 8 1995 2726 2855
mp 1916 1739 2856
intro 2857
s 18
= 2859 1996
= 2859 25
mp 2437 1739 1739
intro 2862
intro 2863
mp 2440 2712 2864
intro 2865
dne 2866
mp 1956 2867 1739
subst 1222 17 208 2868 2721
= 2859 1
+ 51 13
+ 5 208
+ 17 6
= 1 2873
= 2873 1
+ 5 246
+ 51 5
+ 17 2877
= 2878 1
+ 51 8
+ 51 18
= 2881 246
= 25 42
spec 15 5 1739
spec 2883 1 2884
refl 2880
law 2886
subst 2882 8 13 2885 2887
+ 17 246
+ 51 25
= 2889 2890
+ 127 8
+ 5 128
= 2892 2893
all 2894
spec 34 5 1739
spec 2895 51 2896
spec 2891 1 2897
subst 2879 2880 2871 2888 2898
= 2873 25
= 6 1
+ 1 51
spec 15 1 1739
spec 14 51 2903
+ 5 51
= 1 2905
= 2905 1
+ 1 0
s 2908
+ 5 0
s 2910
= 2911 208
add0 1
law 2913
refl 2909
law 2915
subst 2912 2908 1 2914 2916
addS 1 0
law 2918
subst 2907 2909 208 2917 2919
refl 2902
law 2921
subst 2906 2902 208 2920 2922
subst 2901 2902 246 2904 2923
refl 2872
law 2925
subst 2900 208 246 2924 2926
subst 2875 2876 2871 2899 2927
subst 2874 2872 2871 2928 2926
+ 13 51
+ 5 17
+ 2931 51
= 2932 1
+ 1 2877
= 2876 2880
spec 34 1 1739
spec 33 51 2936
spec 2935 5 2937
+ 1 2905
+ 17 51
+ 5 2940
= 2941 8
spec 2883 51 2884
refl 2939
law 2944
subst 2942 2905 2877 2943 2945
+ 2931 1
= 2947 31
spec 23 1 1739
spec 22 5 2949
spec 2948 51 2950
subst 2933 2939 2934 2946 2951
subst 2933 2934 2871 2938 2952
s 13
= 1 2932
+ 13 0
s 2956
+ 2931 0
s 2958
= 2959 208
add0 13
law 2961
refl 2957
law 2963
subst 2960 2956 13 2962 2964
addS 13 0
law 2966
subst 2933 2957 2954 2965 2967
refl 2930
law 2969
subst 2955 2930 2954 2968 2970
= 2859 208
refl 9
law 2973
subst 2972 8 13 2885 2974
subst 2870 2954 2930 2971 2975
subst 2870 2930 2871 2953 2976
subst 2870 2871 2872 2929 2977
subst 2861 208 17 2869 2978
subst 2860 5 127 2434 2979
= 941 1969
imp 2981 89
all 2982
imp 2983 89
+ 1974 413
= 17 2985
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
imp 2984 2990
imp 2991 89
imp 2992 89
imp 1966 2993
imp 2994 89
imp 2995 89
imp 261 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 2758 3004
imp 2756 3005
imp 2778 954
imp 3007 89
imp 3008 89
imp 261 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 1028 3017
imp 2775 3018
all 3019
spec 969 479 1739
spec 3020 2319 3021
spec 3006 8 3022
mp 1953 3023 1739
imp 398 2145
all 3025
imp 2818 3026
spec 1190 2319 1739
spec 3027 479 3028
imp 2798 89
imp 2550 3030
imp 3031 89
imp 2807 3032
imp 3032 2807
imp 3034 89
imp 3033 3035
imp 2800 89
imp 2393 3037
imp 3038 89
imp 2818 3039
imp 3039 2818
imp 3041 89
imp 3040 3042
imp 3043 89
* 1652 127
= 59 3045
imp 3046 89
all 3047
imp 3048 89
imp 3049 1177
all 3050
imp 2402 1641
imp 3052 89
imp 3051 3053
imp 3053 3051
imp 3055 89
imp 3054 3056
imp 3057 89
all 3058
spec 1650 281 1739
spec 3059 142 3060
spec 3044 479 3061
mp 3034 1739 1739
intro 3063
intro 3064
mp 3036 3062 3065
intro 3066
dne 3067
= 2385 629
imp 3069 89
all 3070
imp 3071 89
= 1 800
imp 2356 3073
imp 1026 3074
= 2342 800
imp 3076 89
all 3077
imp 3078 89
all 3075
imp 3080 89
imp 3079 3081
mp 3080 1739 1739
intro 3083
intro 3084
mp 3082 1739 3085
intro 3086
dne 3087
spec 3075 1 3088
mp 871 3089 1739
mp 2356 3090 1739
subst 871 1 629 3091 1739
mp 3072 1739 3092
intro 3093
dne 3094
intro 3095
intro 3096
gen 3097
mp 2550 1739 3098
spec 2847 142 2848
mp 1956 3100 1739
mp 2798 3099 3101
intro 3102
mp 3032 3068 3103
mp 2807 3029 3104
mp 2728 3024 3105
subst 1994 9 1995 2980 3106
mp 1916 1739 3107
intro 3108
mp 1957 2858 3109
intro 3110
dne 3111
intro 3112
= 775 2486
imp 3114 89
all 3115
imp 3116 89
+ 2491 127
= 17 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3117 3123
imp 3124 89
imp 3125 89
imp 2483 3126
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
+ 479 127
s 3138
+ 3139 1
= 3140 2096
imp 3141 89
all 3142
imp 3143 89
+ 2101 3138
= 17 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 3144 3150
imp 3151 89
imp 3152 89
imp 2732 3153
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
imp 3137 3164
imp 2121 3165
= 775 2580
imp 3167 89
all 3168
imp 3169 89
+ 2585 127
= 17 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 3170 3176
imp 3177 89
imp 3178 89
imp 2578 3179
imp 3180 89
imp 3181 89
imp 261 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 2161 2575
all 3191
all 3192
= 1926 2181
imp 3194 89
all 3195
imp 3196 89
+ 2186 1924
= 17 3198
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
imp 3197 3203
imp 3204 89
imp 3205 89
imp 3193 3206
imp 3207 89
imp 3208 89
imp 261 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3190 3217
imp 2206 3218
all 3219
spec 3220 5 1739
spec 3166 1 3221
mp 2071 3222 1739
mp 1840 3223 1739
mp 1953 3113 3224
mp 1916 1739 3225
intro 3226
gen 3227
mp 1842 1874 3228
intro 3229
dne 3230
mp 1793 1739 3231
intro 3232
gen 3233
mp 1706 1741 3234
intro 3235
dne 3236
intro 3237
intro 3238
gen 3239
gen 3240
intro 3241
intro 3242
intro 3243
gen 3244
gen 3245
gen 3246
intro 3247
= 368 463
imp 3249 89
all 3250
imp 3251 89
= 1344 1438
imp 3253 89
all 3254
imp 3255 89
* 479 142
= 59 3257
imp 3258 89
all 3259
imp 3260 89
imp 3261 1177
all 3262
imp 483 1177
all 3264
imp 3263 3265
imp 3256 3266
= 1311 17
imp 3268 89
all 3269
imp 3270 89
imp 285 1177
all 3272
imp 1179 3273
imp 3271 3274
all 3275
spec 1185 17 1739
spec 3276 69 3277
spec 3267 1 3278
= 69 69
spec 3250 5 1739
refl 69
law 3282
mp 3280 3281 3283
intro 3284
mp 3252 3279 3285
mp 1640 3286 1739
mp 1181 1739 3287
= 70 463
imp 3289 89
all 3290
imp 3291 89
= 368 1438
imp 3293 89
all 3294
imp 3295 89
imp 3263 1181
imp 3296 3297
= 1344 17
imp 3299 89
all 3300
imp 3301 89
imp 1179 3265
imp 3302 3303
all 3304
spec 1185 5 1739
spec 3305 69 3306
spec 3298 1 3307
* 5 17
= 3309 69
spec 3290 17 1739
= 1 463
* 1 127
= 368 3313
spec 66 17 1739
spec 3314 5 3315
subst 3312 69 3309 3316 3283
mp 3310 3311 3317
intro 3318
mp 3292 3308 3319
mp 1640 3320 1739
mp 1179 3288 3321
intro 3322
intro 3323
mp 1644 1739 3324
spec 896 1 1739
imp 1638 289
imp 289 1638
imp 3328 89
imp 3327 3329
imp 483 290
imp 398 3331
all 3332
imp 398 1954
all 3334
imp 3261 608
imp 608 3261
imp 3337 89
imp 3336 3338
imp 3339 89
imp 3335 3340
* 281 17
= 59 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 398
imp 398 3346
imp 3348 89
imp 3347 3349
imp 3350 89
imp 2802 3351
all 3352
spec 1633 127 1739
spec 3353 17 3354
spec 3341 1 3355
imp 289 3331
all 3357
= 70 127
imp 3359 89
all 3360
imp 3361 89
imp 1181 1179
imp 3362 3363
spec 1185 1 1739
spec 1184 5 3365
spec 3364 127 3366
mp 398 3367 1739
imp 483 291
all 3369
imp 3273 3335
spec 1190 127 1739
spec 3371 5 3372
mp 3370 3373 1739
mp 3358 3368 3374
mp 3333 3356 3375
mp 3327 1739 1739
intro 3377
intro 3378
mp 3330 3376 3379
intro 3380
dne 3381
mp 1638 3382 1739
mp 289 3326 3383
mp 398 3384 1739
intro 3385
intro 3386
gen 3387
intro 3388
mp 1179 1739 1739
intro 3390
intro 3391
mp 1642 1739 3392
intro 3393
dne 3394
mp 1179 3389 3395
intro 3396
mp 1181 1739 1739
intro 3398
intro 3399
mp 1642 1739 3400
intro 3401
dne 3402
mp 1181 3397 3403
intro 3404
mp 1643 3405 1739
intro 3406
mp 1645 3325 3407
intro 3408
gen 3409
gen 3410
gen 3411
mp 1651 3248 3412
intro 3413
imp 1579 398
imp 398 1579
imp 3416 89
imp 3415 3417
* 127 142
= 59 3419
imp 3420 89
all 3421
imp 3422 89
imp 3423 289
imp 289 3423
imp 3425 89
imp 3424 3426
imp 3427 89
imp 3333 3428
= 59 161
imp 3430 89
all 3431
imp 3432 89
imp 3433 608
imp 608 3433
imp 3435 89
imp 3434 3436
imp 3437 89
imp 1188 3438
all 3439
spec 1622 5 1739
spec 3440 17 3441
spec 3429 1 3442
mp 1625 3443 1739
mp 3415 1739 1739
intro 3445
intro 3446
mp 3418 3444 3447
intro 3448
dne 3449
subst 1167 69 3309 3316 1739
mp 1579 3450 3451
intro 3452
mp 1626 1739 3453
= 70 163
imp 3455 89
all 3456
imp 3457 89
imp 3362 3458
spec 379 1 1739
spec 378 5 3460
spec 3459 17 3461
mp 398 3462 1739
subst 1167 3309 69 3317 3463
intro 3464
mp 1627 3454 3465
intro 3466
intro 3467
gen 3468
gen 3469
gen 3470
mp 1634 3414 3471
intro 3472
* 17 51
spec 53 17 1739
= 59 163
imp 3476 89
all 3477
imp 3478 89
imp 289 1598
imp 398 3480
all 3481
imp 3482 89
imp 1594 3483
imp 3484 89
imp 3485 89
imp 97 3486
imp 3487 89
= 55 127
imp 3489 89
all 3490
imp 3491 89
imp 608 1598
imp 289 3493
all 3494
imp 3495 89
imp 3492 3496
imp 3497 89
imp 3498 89
imp 1594 3499
imp 3500 89
* 142 51
= 59 3502
imp 3503 89
all 3504
imp 3505 89
imp 1638 3506
imp 3433 3507
imp 3501 3508
= 55 142
imp 3510 89
all 3511
imp 3512 89
imp 483 1598
imp 608 3514
all 3515
imp 3516 89
imp 3513 3517
imp 3518 89
imp 3519 89
imp 3492 3520
imp 3521 89
= 59 3474
imp 3523 89
all 3524
imp 3525 89
imp 1574 3526
imp 1579 3527
imp 3522 3528
all 3529
imp 285 608
imp 483 3531
all 3532
imp 3533 89
imp 1551 3534
imp 3535 89
imp 3536 89
imp 1555 3537
imp 3538 89
imp 1569 1579
imp 1574 3540
imp 3539 3541
all 3542
all 3543
spec 1586 1 1739
spec 1585 5 3545
spec 3544 51 3546
spec 3530 17 3547
spec 3509 1 3548
spec 1609 1 1739
spec 1608 5 3550
mp 1188 3551 1739
mp 3488 3549 3552
* 1 17
= 3554 70
spec 3477 17 1739
= 1 163
spec 3314 1 3315
refl 70
law 3559
subst 3557 70 3554 3558 3560
mp 3555 3556 3561
intro 3562
mp 3479 3553 3563
mp 1614 3564 1739
subst 1167 3474 17 3475 3565
intro 3566
mp 1615 1739 3567
= 70 142
imp 3569 89
all 3570
imp 3571 89
= 70 1342
imp 3573 89
all 3574
imp 3575 89
imp 3572 3576
spec 378 17 3460
spec 3577 5 3578
mp 289 3579 1739
intro 3580
mp 1616 3568 3581
intro 3582
intro 3583
gen 3584
gen 3585
gen 3586
mp 1623 3473 3587
intro 3588
spec 97 5 1739
mp 1594 1739 3590
spec 97 1 1739
mp 97 1739 3592
spec 1589 1 1739
spec 1588 51 3594
mp 289 3326 1739
mp 398 3596 1739
mp 290 3595 3597
intro 3598
intro 3599
gen 3600
mp 1601 3593 3601
intro 3602
mp 1604 3591 3603
intro 3604
intro 3605
gen 3606
gen 3607
mp 1610 3589 3608
intro 3609
spec 92 5 1739
subst 1171 5 1 1739 3611
intro 3612
gen 3613
gen 3614
mp 1590 3610 3615
intro 3616
imp 1241 89
* 127 281
= 59 3619
imp 3620 89
all 3621
imp 3622 89
* 127 479
= 59 3624
imp 3625 89
all 3626
imp 3627 89
* 142 629
= 59 3629
imp 3630 89
all 3631
imp 3632 89
= 59 2833
imp 3634 89
all 3635
imp 3636 89
imp 3637 398
imp 3633 3638
all 3639
imp 3640 89
imp 3628 3641
imp 3642 89
imp 3643 89
imp 3623 3644
imp 3645 89
imp 3646 89
all 3647
* 479 800
= 59 3649
imp 3650 89
all 3651
imp 3652 89
imp 3653 1261
all 3654
imp 3655 89
imp 398 3656
imp 3657 89
imp 3658 89
imp 3633 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
* 5 127
* 5 142
spec 1531 3666 1739
spec 3664 3665 3667
= 70 3419
imp 3669 89
all 3670
imp 3671 89
= 368 3624
imp 3673 89
all 3674
imp 3675 89
= 368 3619
imp 3677 89
all 3678
imp 3679 89
mp 3643 1739 1739
intro 3681
intro 3682
mp 3645 1739 3683
intro 3684
dne 3685
mp 3640 1739 1739
intro 3687
intro 3688
mp 3642 3686 3689
intro 3690
dne 3691
spec 3639 17 3692
= 1565 1565
spec 3678 479 1739
refl 1565
law 3696
mp 3694 3695 3697
intro 3698
mp 3680 3693 3699
= 1570 1570
spec 3674 142 1739
refl 1570
law 3703
mp 3701 3702 3704
intro 3705
mp 3676 3700 3706
* 142 479
= 368 3708
imp 3709 89
all 3710
imp 3711 89
= 70 3708
imp 3713 89
all 3714
imp 3715 89
= 1344 5
imp 3717 89
all 3718
imp 3719 89
imp 1171 3720
imp 1369 3721
= 1311 5
imp 3723 89
all 3724
imp 3725 89
imp 1167 3726
imp 3271 3727
all 3728
spec 1175 17 1739
spec 3729 5 3730
spec 3722 3419 3731
= 368 2833
imp 3733 89
all 3734
imp 3735 89
= 368 3629
imp 3737 89
all 3738
imp 3739 89
* 479 629
= 59 3741
imp 3742 89
all 3743
imp 3744 89
imp 3745 289
imp 3653 3746
= 70 2833
imp 3748 89
all 3749
imp 3750 89
all 3747
imp 3752 89
imp 3751 3753
= 70 3629
imp 3755 89
all 3756
imp 3757 89
imp 3754 89
imp 3759 89
imp 3758 3760
mp 3759 1739 1739
intro 3762
intro 3763
mp 3761 1739 3764
intro 3765
dne 3766
mp 3752 1739 1739
intro 3768
intro 3769
mp 3754 3767 3770
intro 3771
dne 3772
spec 3747 17 3773
mp 3740 3774 1739
mp 3736 3775 1739
mp 372 3732 3776
* 479 281
= 59 3778
imp 3779 89
all 3780
imp 3781 89
* 479 17
* 3783 1
= 3784 1309
imp 3785 89
all 3786
imp 3787 89
imp 1167 3788
* 3342 1
* 281 5
= 3790 3791
imp 3792 89
all 3793
imp 3794 89
imp 1167 3795
all 3796
spec 1540 127 1739
spec 3797 1 3798
spec 3789 142 3799
imp 979 285
imp 871 3801
= 1311 281
imp 3803 89
all 3804
imp 3805 89
all 3802
imp 3807 89
imp 3806 3808
= 1311 629
imp 3810 89
all 3811
imp 3812 89
imp 3809 89
imp 3814 89
imp 3813 3815
mp 3814 1739 1739
intro 3817
intro 3818
mp 3816 1739 3819
intro 3820
dne 3821
mp 3807 1739 1739
intro 3823
intro 3824
mp 3809 3822 3825
intro 3826
dne 3827
spec 3802 1 3828
* 1342 1
= 3830 3629
imp 3831 89
all 3832
imp 3833 89
imp 1491 89
= 142 0
imp 3836 89
imp 3788 1167
imp 3837 3838
= 479 0
imp 3840 89
imp 3795 1167
imp 3841 3842
all 3843
spec 1546 127 1739
spec 3844 1 3845
spec 3839 281 3846
mp 3835 3847 1739
= 1 1342
refl 368
law 3850
subst 3849 368 5 1739 3851
mp 3758 1739 1739
intro 3853
intro 3854
mp 3761 1739 3855
intro 3856
dne 3857
subst 3653 5 368 3852 3858
mp 3834 3848 3859
mp 979 3829 3860
= 3830 2833
imp 3862 89
all 3863
imp 3864 89
spec 3839 479 3846
mp 3835 3866 1739
mp 3751 1739 1739
intro 3868
intro 3869
mp 3754 3767 3870
intro 3871
dne 3872
subst 3745 5 368 3852 3873
mp 3865 3867 3874
mp 285 3861 3875
mp 483 3800 3876
subst 3782 368 5 1739 3877
mp 3716 3777 3878
mp 3712 1739 3879
intro 3880
gen 3881
mp 1170 3707 3882
intro 3883
dne 3884
mp 3672 1739 3885
intro 3886
gen 3887
mp 3648 3668 3888
intro 3889
dne 3890
mp 1579 1739 3891
intro 3892
= 1 1575
= 3313 0
refl 5
law 3896
subst 1242 5 0 1739 3897
spec 49 17 1739
subst 3895 0 5 3898 3899
refl 3309
law 3901
subst 3894 3309 0 3900 3902
spec 102 1 1739
subst 1167 0 3309 3903 3904
mp 1579 1739 3905
intro 3906
mp 3618 3893 3907
intro 3908
dne 3909
intro 3910
intro 3911
intro 3912
gen 3913
gen 3914
gen 3915
gen 3916
gen 3917
mp 1587 3617 3918
intro 3919
spec 370 1 1739
= 142 208
imp 3922 89
all 3923
spec 213 127 1739
mp 3835 3925 1739
= 163 17
* 163 208
= 3928 235
* 161 208
* 127 208
= 3930 3931
= 161 127
imp 3932 3933
* 479 127
* 3935 208
= 3936 236
= 3935 5
imp 3937 3938
all 3939
spec 244 163 1739
spec 3940 17 3941
spec 3934 1 3942
* 161 1
= 3944 368
* 161 479
= 3946 1
* 1438 5
* 3257 17
= 3949 1
* 1 479
= 1311 3951
spec 66 142 1739
spec 3952 17 3953
subst 3950 161 1570 3954 1739
* 5 3419
= 1 3949
* 3419 5
* 3708 17
= 3959 1
* 127 3666
* 142 1565
= 3962 1
* 3665 142
* 1570 1
* 17 1344
= 3965 3966
* 163 1
* 127 59
= 3968 3969
all 3970
spec 86 5 1739
spec 3971 127 3972
spec 3967 142 3973
* 163 142
= 3946 3951
* 1 142
= 1344 3977
spec 66 127 1739
spec 3978 5 3979
refl 3975
law 3981
subst 3976 163 3665 3980 3982
= 1 3946
* 142 70
= 3944 3985
* 1309 1
* 479 59
= 3987 3988
all 3989
spec 86 127 1739
spec 3990 5 3991
spec 3986 142 3992
subst 3984 3975 3961 3993 3982
subst 3963 3975 3964 3983 3994
subst 3963 3964 3956 3974 3995
* 127 1342
* 142 3783
= 3998 1344
spec 3952 5 3953
refl 3997
law 4001
subst 3999 1342 3666 4000 4002
* 3708 1
* 142 1311
= 4004 4005
spec 3990 142 3991
spec 4006 5 4007
subst 3960 3997 3961 4003 4008
subst 3960 3961 3956 3996 4009
= 3949 3554
spec 3952 127 3953
refl 3948
law 4013
subst 4011 1438 3419 4012 4014
subst 3950 3958 3956 4010 4015
subst 3957 3948 3956 4016 4014
subst 3947 3964 3956 3974 3983
subst 3947 3956 3948 4017 4018
subst 3947 3948 1570 3955 4019
subst 3945 142 208 1739 4020
mp 3929 3943 4021
mp 3927 1739 4022
intro 4023
gen 4024
mp 3924 3926 4025
intro 4026
dne 4027
mp 1164 3921 4028
intro 4029
mp 372 1739 4030
intro 4031
gen 4032
mp 1536 1739 4033
intro 4034
dne 4035
intro 4036
intro 4037
gen 4038
gen 4039
gen 4040
mp 1547 3920 4041
intro 4042
* 1438 1
= 4044 161
imp 4045 89
all 4046
imp 4047 89
spec 4046 1 1739
= 3948 1
* 127 70
* 142 163
= 4052 1344
refl 4051
law 4054
subst 4053 70 5 1739 4055
* 1 1575
= 1 4052
= 4052 1
* 127 3554
* 142 3665
= 4061 1
* 1 463
* 5 1438
= 4064 59
spec 3978 17 3979
refl 4063
law 4067
subst 4065 463 1575 4066 4068
* 3313 17
* 3666 1
* 5 1344
= 4071 4072
spec 86 1 1739
spec 85 127 4074
spec 4073 17 4075
* 368 17
* 1342 127
= 4078 3313
spec 3978 1 3979
refl 4077
law 4081
subst 4079 368 3313 4080 4082
= 1 4078
* 142 59
= 3830 4085
spec 3990 1 3991
spec 4086 17 4087
subst 4084 4077 4060 4088 4082
subst 4062 4077 4070 4083 4089
subst 4062 4070 4063 4076 4090
subst 4062 4063 4057 4069 4091
subst 4053 70 3554 3558 4055
subst 4059 4060 4057 4092 4093
subst 4058 4051 4057 4094 4055
* 1575 1
= 3958 1
* 17 3313
= 3961 1
* 3554 127
* 3665 1
* 5 368
= 4101 4102
spec 85 17 4074
spec 4103 127 4104
* 70 127
= 3975 3977
refl 4106
law 4108
subst 4107 70 3554 3558 4109
= 1 3975
all 4086
spec 86 17 1739
spec 4112 1 4113
spec 3970 127 4114
subst 4111 4106 4098 4115 4109
subst 4099 4106 4100 4110 4116
subst 4099 4100 4057 4105 4117
* 17 368
= 3997 368
refl 4119
law 4121
subst 4120 368 3313 4080 4122
* 3419 1
* 127 1344
= 4124 4125
spec 4112 127 4113
spec 4126 1 4127
subst 4097 4119 4098 4123 4128
subst 4097 4098 4057 4118 4129
= 3948 64
refl 1533
law 4132
subst 4131 463 1575 4066 4133
subst 4050 4096 4057 4130 4134
subst 4050 4057 4051 4095 4135
subst 4050 4051 163 4056 4136
mp 1534 4049 4137
intro 4138
mp 4048 1739 4139
intro 4140
gen 4141
mp 1166 1739 4142
intro 4143
dne 4144
intro 4145
gen 4146
gen 4147
gen 4148
mp 1541 4043 4149
intro 4150
= 25 17
imp 4152 89
all 4153
imp 4154 89
= 128 127
imp 4156 89
all 4157
imp 4158 89
imp 483 1261
all 4160
imp 4161 89
imp 398 4162
imp 4163 89
imp 4164 89
imp 608 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4159 4170
= 25 142
imp 4172 89
all 4173
imp 4174 89
imp 4175 1526
all 4176
spec 1529 5 1739
spec 4177 5 4178
spec 4171 1 4179
spec 107 5 1739
mp 4155 4180 4181
gen 4182
gen 4183
mp 1532 4151 4184
intro 4185
= 25 413
imp 4187 89
all 4188
imp 4189 89
imp 4190 1526
all 4191
all 4192
imp 1529 4193
all 4194
= 25 0
imp 4196 89
all 4197
imp 4198 89
imp 4199 1526
all 4200
all 4201
ind 1529
imp 289 1197
all 4204
imp 4205 89
imp 92 4206
imp 4207 89
imp 4208 89
imp 398 4209
imp 4210 89
spec 1524 1 1739
= 70 17
imp 4213 89
all 4214
imp 4215 89
imp 289 289
imp 398 4217
all 4218
imp 4219 89
imp 4216 4220
imp 4221 89
imp 4222 89
imp 1167 4223
imp 4224 89
spec 1195 5 1739
mp 4199 4226 1739
subst 1242 5 0 4227 3897
spec 1205 1 1739
subst 4225 0 5 4228 4229
mp 4211 4212 4230
intro 4231
intro 4232
gen 4233
gen 4234
mp 4202 4203 4235
imp 1221 1153
= 1224 17
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
imp 534 4242
imp 4243 89
imp 604 4244
imp 4245 89
imp 4237 4246
imp 4247 89
imp 4248 89
all 4249
spec 1259 1 1739
spec 1258 5 4251
imp 1517 89
all 4253
imp 4254 89
imp 1395 89
all 4256
= 25 479
imp 4258 89
all 4259
imp 4260 89
imp 4261 1526
= 25 281
imp 4263 89
all 4264
imp 4265 89
imp 4266 1526
all 4267
spec 4268 1 1739
spec 4262 17 4269
= 7 671
imp 4271 89
all 4272
imp 4273 89
spec 382 1 1739
spec 381 127 4275
= 128 671
imp 4277 89
all 4278
imp 4279 89
imp 745 201
imp 1497 4281
= 775 17
imp 4283 89
all 4284
imp 4285 89
= 775 5
imp 4287 89
all 4288
imp 4289 89
imp 123 4290
imp 4286 4291
all 4292
spec 140 208 1739
spec 4293 17 4294
spec 4282 413 4295
mp 4245 1739 1739
intro 4297
intro 4298
mp 4247 1739 4299
intro 4300
dne 4301
= 0 17
imp 4303 89
= 2 127
imp 4305 89
all 4306
imp 4307 89
= 0 1
imp 4309 89
imp 4310 359
imp 112 4311
spec 225 0 1739
spec 4312 17 4313
spec 112 17 1739
mp 4308 4314 4315
refl 0
law 4317
subst 206 0 17 1739 4318
mp 1221 1739 4319
intro 4320
mp 4304 4316 4321
mp 604 4302 4322
mp 534 1739 1739
intro 4324
intro 4325
mp 4243 4323 4326
intro 4327
dne 4328
mp 534 4296 4329
mp 4280 4330 1739
mp 4274 4276 4331
mp 478 4270 4332
imp 285 1379
all 4334
imp 4335 89
imp 608 4336
imp 4337 89
imp 4338 89
imp 483 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
spec 4342 1 1739
= 17 127
imp 3836 4346
= 246 479
imp 4348 89
all 4349
imp 4350 89
+ 1311 127
= 4352 142
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
imp 1437 4357
imp 4358 89
imp 4351 4359
imp 4360 89
imp 4347 4361
imp 4362 89
imp 285 398
imp 608 4364
all 4365
imp 4366 89
imp 483 4367
imp 4368 89
imp 4369 89
imp 289 4370
imp 4371 89
imp 4372 4341
imp 4363 4373
= 5 142
imp 3840 4375
= 246 281
imp 4377 89
all 4378
imp 4379 89
+ 2812 17
= 4381 479
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 793 4386
imp 4387 89
imp 4380 4388
imp 4389 89
imp 4376 4390
imp 4391 89
imp 979 398
imp 289 4393
all 4394
imp 4395 89
imp 285 4396
imp 4397 89
imp 4398 89
imp 398 4399
imp 4400 89
imp 979 4364
all 4402
imp 4403 89
imp 483 4404
imp 4405 89
imp 4406 89
imp 285 4407
imp 4408 89
imp 4401 4409
imp 4392 4410
all 4411
= 281 0
imp 4413 1492
= 246 629
imp 4415 89
all 4416
imp 4417 89
+ 2333 17
= 4419 127
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 1022 4424
imp 4425 89
imp 4418 4426
imp 4427 89
imp 4414 4428
imp 4429 89
imp 871 398
imp 289 4431
all 4432
imp 4433 89
imp 979 4434
imp 4435 89
imp 4436 89
imp 398 4437
imp 4438 89
imp 871 1270
all 4440
imp 4441 89
imp 289 4442
imp 4443 89
imp 4444 89
imp 979 4445
imp 4446 89
imp 4439 4447
imp 4430 4448
all 4449
all 4450
spec 1522 127 1739
spec 4451 17 4452
spec 4412 5 4453
spec 4374 1 4454
mp 1509 4455 1739
mp 1395 4456 1739
mp 1517 4345 4457
intro 4458
mp 4344 1739 4459
intro 4460
gen 4461
mp 4257 4333 4462
intro 4463
dne 4464
mp 4255 1739 4465
intro 4466
gen 4467
mp 4250 4252 4468
intro 4469
dne 4470
mp 1526 1739 4471
intro 4472
subst 4225 0 5 3898 4229
mp 4211 4212 4474
intro 4475
mp 1526 1739 4476
intro 4477
mp 3618 4473 4478
intro 4479
dne 4480
intro 4481
gen 4482
gen 4483
intro 4484
gen 4485
mp 4195 4236 4486
mp 1530 4186 4487
intro 4488
imp 483 4364
all 4490
imp 4491 89
imp 483 4492
imp 4493 89
imp 4494 89
imp 608 4495
imp 4496 89
imp 4497 4341
imp 285 1261
all 4499
imp 4500 89
imp 398 4501
imp 4502 89
imp 4503 89
imp 483 4504
imp 4505 89
imp 289 4364
all 4507
imp 4508 89
imp 483 4509
imp 4510 89
imp 4511 89
imp 398 4512
imp 4513 89
imp 4506 4514
all 4515
spec 1281 17 1739
spec 4516 127 4517
spec 4498 1 4518
+ 142 1311
= 1320 4520
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
+ 142 3791
+ 479 2812
= 4528 4529
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4372 4497
imp 4536 4537
* 629 5
+ 479 4539
+ 127 2333
= 4540 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 483 4393
all 4549
imp 4550 89
imp 285 4551
imp 4552 89
imp 4553 89
imp 608 4554
imp 4555 89
imp 4556 4401
imp 4548 4557
all 4558
* 800 5
+ 142 4560
+ 127 2385
= 4561 4562
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 608 4431
all 4570
imp 4571 89
imp 979 4572
imp 4573 89
imp 4574 89
imp 289 4575
imp 4576 89
imp 4577 4439
imp 4569 4578
all 4579
all 4580
spec 1400 127 1739
spec 4581 5 4582
spec 4559 17 4583
spec 4538 1 4584
imp 3836 1222
+ 1311 5
= 4587 142
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 1447 4592
imp 4593 89
imp 4351 4594
imp 4595 89
imp 4586 4596
imp 4597 89
+ 17 3791
= 4599 4529
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4598 4606
imp 1241 1998
= 1244 479
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
imp 494 4613
imp 4614 89
imp 355 4615
imp 4616 89
imp 4608 4617
imp 4618 89
+ 281 368
= 1297 4620
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4619 4627
all 4628
spec 1489 17 1739
spec 4629 127 4630
spec 4607 5 4631
mp 1509 4632 1739
mp 4527 4585 4633
mp 1395 4634 1739
mp 1387 4519 4635
intro 4636
intro 4637
gen 4638
gen 4639
gen 4640
gen 4641
mp 1523 4489 4642
intro 4643
imp 1221 206
+ 163 1
= 4646 142
imp 4647 89
imp 1406 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 604 4653
imp 4654 89
imp 4645 4655
imp 4656 89
imp 4657 89
all 4658
= 1207 479
imp 4660 89
imp 534 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 355 4666
imp 4667 89
imp 1424 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
spec 1432 17 1739
spec 4673 5 4674
+ 479 1344
= 1343 4676
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
spec 4681 1 1739
+ 5 70
* 17 0
+ 127 4686
= 4685 4687
spec 1481 0 1739
= 1297 1
+ 163 17
= 4691 1
* 127 0
+ 142 4693
= 1 4694
= 4694 1
+ 127 0
add0 127
law 4698
= 4694 143
mul0 17
law 4701
refl 4687
law 4703
subst 4700 4686 0 4702 4704
subst 4696 4697 127 4699 4705
subst 4695 4687 127 4706 4704
= 5 127
imp 1221 4708
+ 368 17
= 4710 142
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
imp 850 4715
imp 4716 89
imp 604 4717
imp 4718 89
imp 4709 4719
imp 4720 89
imp 1491 1241
= 162 479
imp 4723 89
imp 1447 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 474 4729
imp 4730 89
imp 4722 4731
imp 4732 89
imp 1491 1998
+ 1344 5
= 4735 479
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
imp 1406 4740
imp 4741 89
imp 474 4742
imp 4743 89
imp 4734 4744
imp 4745 89
imp 4746 4647
imp 4733 4747
imp 3836 1241
= 7 281
imp 4750 89
all 4751
imp 4752 89
+ 3783 1
= 4754 281
imp 4755 89
imp 4753 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4351 4761
imp 4762 89
imp 4749 4763
imp 4764 89
= 1 479
imp 3836 4766
= 4587 281
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 1447 4772
imp 4773 89
imp 4351 4774
imp 4775 89
imp 4767 4776
imp 4777 89
imp 4778 1449
imp 4765 4779
all 4780
= 1407 629
imp 4782 89
imp 1406 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 604 4788
imp 4789 89
imp 1402 4790
imp 4791 89
= 1 281
imp 1221 4793
= 1224 629
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 534 4799
imp 4800 89
imp 604 4801
imp 4802 89
imp 4794 4803
imp 4804 89
= 1207 281
imp 4805 4806
imp 4792 4807
all 4808
all 4809
spec 1477 127 1739
spec 4810 17 4811
spec 4781 1 4812
spec 4748 5 4813
mp 4657 4814 1739
mp 4721 4815 1739
subst 4692 127 4687 4707 4816
+ 3554 5
= 1 4691
= 4691 42
refl 1244
law 4821
subst 4820 70 3554 3558 4822
subst 4819 1244 4818 4823 4822
+ 5 3554
spec 2883 3554 2884
= 1297 25
refl 4685
law 4828
subst 4827 70 3554 3558 4829
subst 4690 4825 4818 4826 4830
subst 4690 4818 1244 4824 4831
subst 4690 1244 4687 4817 4832
mp 4688 4689 4833
intro 4834
mp 1483 4684 4835
intro 4836
mp 4683 1739 4837
intro 4838
gen 4839
mp 4659 4675 4840
intro 4841
dne 4842
intro 4843
gen 4844
gen 4845
gen 4846
mp 1490 4644 4847
intro 4848
imp 1491 1221
+ 1438 1
= 4851 479
imp 4852 89
imp 1447 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 474 4858
imp 4859 89
imp 4850 4860
imp 4861 89
imp 4746 1411
imp 4862 4863
imp 474 4864
imp 4778 1452
imp 4765 4866
imp 4351 4867
all 4868
imp 4806 89
imp 534 4870
imp 4871 89
imp 4805 4872
imp 4792 4873
imp 604 4874
all 4875
all 4876
spec 1471 127 1739
spec 4877 17 4878
spec 4869 5 4879
spec 4865 1 4880
mp 604 4881 4322
mp 1418 4882 1739
mp 1235 4883 1739
mp 1208 1739 1739
intro 4885
intro 4886
mp 1210 4884 4887
intro 4888
dne 4889
mp 1208 1739 4890
intro 4891
= 556 1
mp 1223 1739 1739
intro 4894
intro 4895
mp 1234 1739 4896
intro 4897
dne 4898
mp 1221 4899 1739
spec 3 1 1739
= 556 13
= 463 1
* 0 5
spec 49 5 1739
= 463 3554
subst 4906 17 0 1739 3283
subst 4903 4904 0 4905 4907
refl 1207
law 4909
subst 4902 69 0 4908 4910
subst 4893 2 1 4901 4911
subst 4893 1 127 4900 4912
mp 1208 1739 4913
intro 4914
mp 1542 4892 4915
intro 4916
dne 4917
intro 4918
intro 4919
gen 4920
gen 4921
gen 4922
gen 4923
mp 1478 4849 4924
intro 4925
mp 1415 1739 1739
intro 4927
intro 4928
mp 1417 1739 4929
intro 4930
dne 4931
mp 604 4932 1739
= 556 142
imp 4934 89
imp 1497 4935
imp 4936 89
= 1498 479
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
imp 1497 4942
imp 4943 89
imp 1437 4939
imp 4945 89
+ 3257 1
= 4947 281
imp 4948 89
imp 4753 4949
imp 4950 89
= 127 1
imp 1492 89
imp 4952 4953
+ 1438 5
= 4955 479
imp 4956 89
imp 622 4957
imp 4958 89
= 775 281
imp 4960 89
all 4961
imp 4962 89
+ 3257 17
= 4964 281
imp 4965 89
imp 4963 4966
imp 4967 89
+ 1309 1
= 4969 281
imp 4970 89
imp 4753 4971
imp 4972 89
= 142 5
imp 4974 1455
imp 4975 89
imp 4973 4976
imp 4968 4977
= 672 629
imp 4979 89
all 4980
imp 4981 89
+ 2320 127
= 4983 629
imp 4984 89
imp 4982 4985
imp 4986 89
= 7 629
imp 4988 89
all 4989
imp 4990 89
+ 3791 1
= 4992 629
imp 4993 89
imp 4991 4994
imp 4995 89
= 479 5
imp 4952 89
imp 4997 4998
imp 4999 89
imp 4996 5000
imp 4987 5001
all 5002
= 775 800
imp 5004 89
all 5005
imp 5006 89
+ 2380 17
= 5008 800
imp 5009 89
imp 5007 5010
imp 5011 89
= 7 800
imp 5013 89
all 5014
imp 5015 89
+ 4539 1
= 5017 800
imp 5018 89
imp 5016 5019
imp 5020 89
= 281 5
imp 5022 1455
imp 5023 89
imp 5021 5024
imp 5012 5025
all 5026
all 5027
= 775 833
imp 5029 89
all 5030
imp 5031 89
* 800 127
+ 5033 17
= 5034 833
imp 5035 89
imp 5032 5036
imp 5037 89
= 7 833
imp 5039 89
all 5040
imp 5041 89
+ 4560 1
= 5043 833
imp 5044 89
imp 5042 5045
imp 5046 89
imp 5047 1457
imp 5038 5048
all 5049
all 5050
all 5051
= 1439 1652
imp 5053 89
imp 1437 5054
imp 5055 89
= 1448 1652
imp 5057 89
imp 1447 5058
imp 5059 89
imp 5060 1457
imp 5056 5061
all 5062
all 5063
all 5064
all 5065
spec 1464 479 1739
spec 5066 142 5067
spec 5052 127 5068
spec 5028 5 5069
spec 5003 1 5070
spec 4978 17 5071
mp 4959 5072 1739
mp 4946 5073 1739
mp 1492 1739 1739
intro 5075
intro 5076
mp 4954 5074 5077
intro 5078
dne 5079
subst 4951 5 17 5080 1739
intro 5081
mp 1437 1739 1739
mp 4938 5083 1739
intro 5084
mp 4946 5082 5085
mp 1443 1739 5086
intro 5087
gen 5088
mp 4940 1739 5089
intro 5090
dne 5091
intro 5092
mp 4941 1739 1739
intro 5094
intro 5095
mp 4943 1739 5096
intro 5097
dne 5098
mp 4941 5093 5099
intro 5100
mp 1497 1739 1739
intro 5102
intro 5103
mp 4943 1739 5104
intro 5105
dne 5106
mp 1497 5101 5107
intro 5108
imp 1491 4375
imp 474 4944
imp 5111 89
imp 5110 5112
mp 5111 1739 1739
intro 5114
intro 5115
mp 5113 1739 5116
intro 5117
dne 5118
mp 474 5119 1739
mp 4944 5109 5120
intro 5121
mp 1408 1739 1739
intro 5123
intro 5124
mp 1410 1739 5125
intro 5126
dne 5127
mp 1408 5122 5128
intro 5129
mp 1406 1739 1739
intro 5131
intro 5132
mp 1410 1739 5133
intro 5134
dne 5135
mp 1406 5130 5136
intro 5137
mp 1411 5138 1739
mp 4937 1739 5139
intro 5140
gen 5141
mp 1413 4933 5142
intro 5143
dne 5144
intro 5145
intro 5146
intro 5147
gen 5148
gen 5149
gen 5150
gen 5151
mp 1472 4926 5152
intro 5153
= 479 208
imp 5155 89
all 5156
spec 452 142 1739
= 246 413
imp 5159 89
all 5160
imp 5161 89
= 246 671
imp 5163 89
all 5164
imp 5165 89
= 672 5
imp 5167 89
all 5168
imp 5169 89
imp 5170 359
imp 5166 5171
imp 123 359
imp 355 5173
all 5174
spec 140 51 1739
spec 5175 183 5176
spec 5172 142 5177
imp 112 350
spec 190 0 1739
spec 5179 17 5180
mp 4308 5181 4315
mp 5162 5178 5182
intro 5083
intro 5184
mp 1442 1739 5185
intro 5186
dne 5187
mp 1437 5183 5188
mp 4351 5158 5189
= 142 17
imp 1453 89
imp 5191 5192
imp 5193 89
= 672 6
imp 5195 89
all 5196
imp 5197 89
* 208 142
+ 5199 127
= 5200 281
imp 5201 89
imp 5198 5202
imp 5203 89
* 208 17
+ 5205 5
= 5206 281
imp 5207 89
imp 188 5208
imp 5209 89
= 128 479
imp 5211 89
all 5212
imp 5213 89
+ 479 1
= 5215 127
imp 5216 89
all 5217
imp 5218 89
+ 281 1
= 5220 5
imp 5221 89
all 5222
imp 5223 89
= 8 281
imp 5225 89
all 5226
imp 5227 89
= 479 1
imp 5228 5229
imp 5224 5230
spec 229 142 1739
spec 5231 17 5232
= 775 183
imp 5234 89
all 5235
imp 5236 89
* 6 127
+ 5238 17
= 5239 629
+ 58 142
= 5241 629
imp 5242 478
imp 5240 5243
imp 5237 5244
= 672 413
imp 5246 89
all 5247
imp 5248 89
* 183 5
+ 5250 127
= 5251 800
* 183 1
+ 5253 479
= 5254 800
imp 5255 219
imp 5252 5256
imp 5249 5257
all 5258
= 2094 671
imp 5260 89
all 5261
imp 5262 89
* 413 5
+ 5264 142
= 5265 833
= 697 833
imp 5267 219
imp 5266 5268
imp 5263 5269
all 5270
all 5271
= 679 1652
= 682 1652
imp 5274 219
imp 5273 5275
imp 677 5276
all 5277
all 5278
all 5279
= 679 1658
= 682 1658
imp 5282 219
imp 5281 5283
imp 677 5284
all 5285
all 5286
all 5287
all 5288
spec 691 281 1739
spec 5289 1 5290
spec 5280 5 5291
spec 5272 127 5292
spec 5259 17 5293
spec 5245 142 5294
mp 188 5295 1739
mp 5207 5296 1739
mp 5201 5297 1739
mp 5219 5233 5298
= 2094 183
imp 5300 89
all 5301
imp 5302 89
* 6 479
+ 5304 142
= 5305 629
+ 58 17
= 5307 629
imp 5308 5228
imp 5306 5309
imp 5303 5310
= 2020 413
imp 5312 89
all 5313
imp 5314 89
+ 5250 479
= 5316 800
+ 5253 127
= 5318 800
imp 5319 219
imp 5317 5320
imp 5315 5321
all 5322
+ 1115 1
= 5324 671
imp 5325 89
all 5326
imp 5327 89
+ 5264 281
= 5329 833
imp 5330 5268
imp 5328 5331
all 5332
all 5333
spec 5280 127 5291
spec 5334 5 5335
spec 5323 142 5336
spec 5311 17 5337
mp 5198 5338 1739
mp 5201 5339 1739
mp 5207 5340 1739
mp 5214 5299 5341
mp 5191 1739 5342
+ 5199 5
= 5200 5344
+ 1 142
= 5346 42
imp 5347 5191
+ 1 479
= 5349 13
imp 5350 4997
all 5351
spec 46 127 1739
spec 5352 5 5353
spec 5348 5199 5354
= 5305 1
= 629 1
= 5239 5307
refl 142
law 5359
subst 4766 142 17 5342 5360
refl 5206
law 5362
subst 5358 17 142 5361 5363
= 1 5239
subst 5365 5206 281 1739 5363
subst 5357 5206 5344 5364 5366
subst 5356 281 5344 5367 1739
mp 5345 5355 5368
mp 1453 5343 5369
intro 5370
intro 5371
mp 5207 1739 1739
intro 5373
intro 5374
mp 5209 1739 5375
intro 5376
dne 5377
mp 5207 5372 5378
intro 5379
mp 188 1739 1739
intro 5381
intro 5382
mp 5209 1739 5383
intro 5384
dne 5385
mp 188 5380 5386
intro 5387
+ 3313 17
= 5389 629
imp 5390 89
imp 4290 5391
imp 5392 89
subst 5393 479 208 1739 1739
mp 5210 5388 5394
intro 5395
mp 5201 1739 1739
intro 5397
intro 5398
mp 5203 1739 5399
intro 5400
dne 5401
mp 5201 5396 5402
intro 5403
mp 5198 1739 1739
intro 5405
intro 5406
mp 5203 1739 5407
intro 5408
dne 5409
mp 5198 5404 5410
intro 5411
= 2094 5
imp 5413 89
all 5414
imp 5415 89
+ 3951 142
= 5417 629
imp 5418 89
imp 5416 5419
imp 5420 89
subst 5421 479 208 1739 1739
mp 5204 5412 5422
mp 5194 1739 5423
intro 5424
gen 5425
mp 5157 5190 5426
intro 5427
dne 5428
intro 5429
intro 5430
gen 5431
gen 5432
gen 5433
gen 5434
gen 5435
gen 5436
mp 1465 5154 5437
intro 5438
= 1207 142
imp 5440 89
imp 534 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 359 5449
spec 1219 5 1739
spec 5450 1 5451
spec 4312 1 4313
spec 112 1 1739
mp 112 5453 5454
subst 206 0 1 1739 4318
mp 206 1739 5456
intro 5457
mp 4310 5455 5458
mp 359 5452 5459
imp 4659 89
imp 1491 206
imp 1452 89
all 5463
imp 5464 89
imp 474 5465
imp 5466 89
imp 5462 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
spec 5470 5 1739
imp 1411 4862
imp 1452 4765
all 5475
imp 4872 4792
all 5477
all 5478
spec 1422 127 1739
spec 5479 17 5480
spec 5476 5 5481
spec 5474 1 5482
mp 1211 5483 1739
mp 1418 5473 5484
intro 5485
mp 5472 1739 5486
intro 5487
gen 5488
mp 1213 1739 5489
intro 5490
dne 5491
mp 5461 1739 5492
intro 5493
gen 5494
mp 1216 5460 5495
intro 5496
dne 5497
mp 1431 1739 5498
intro 5499
= 0 0
imp 206 5501
* 5 0
+ 5503 1
= 5504 17
imp 5505 89
imp 494 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 359 5511
imp 5512 89
imp 5502 5513
imp 5514 89
spec 1429 0 1739
intro 4318
mp 5502 1739 5517
imp 359 4310
spec 204 0 1739
spec 5519 1 5520
mp 359 5521 1739
refl 1
law 5523
subst 1153 1 0 1739 5524
mp 4309 5522 5525
intro 5526
dne 5527
intro 5528
mp 5512 5518 5529
intro 5530
mp 5515 5516 5531
intro 5532
mp 1431 1739 5533
intro 5534
mp 207 5500 5535
intro 5536
dne 5537
gen 5538
gen 5539
mp 1433 5439 5540
intro 5541
spec 5519 17 5520
= 246 183
imp 5544 89
all 5545
imp 5546 89
imp 201 359
imp 5547 5548
spec 5175 208 5176
spec 5549 17 5550
spec 5179 1 5180
mp 112 5552 5454
mp 350 5551 5553
mp 1210 1739 4326
intro 5555
dne 5556
mp 534 5554 5557
mp 604 5543 5558
subst 1222 17 0 1739 2721
mp 4303 5559 5560
intro 5561
dne 5562
intro 5563
mp 1402 1739 5564
spec 1412 1 1739
mp 1211 5566 1739
intro 5567
intro 5568
mp 1415 5565 5569
intro 5570
intro 5571
gen 5572
gen 5573
gen 5574
gen 5575
mp 1423 5542 5576
intro 5577
+ 127 69
+ 0 70
= 5579 5580
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
spec 1307 1 1739
spec 1306 5 5588
+ 142 69
= 5590 5580
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
+ 142 70
= 5579 5598
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
+ 142 163
+ 479 368
= 5606 5607
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
+ 479 163
+ 17 368
= 5615 5616
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
= 5606 5616
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5623 5630
imp 5614 5631
+ 479 1342
= 5633 1354
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
= 5633 1345
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 1352 5647
imp 5640 5648
all 5649
spec 1340 1 1739
spec 1339 5 5651
spec 5650 17 5652
spec 5632 0 5653
+ 127 70
= 5590 5655
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
= 1297 5607
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5623 5669
spec 1364 1 1739
spec 1363 17 5671
spec 5670 5 5672
= 70 479
imp 5674 89
all 5675
imp 5676 89
+ 479 3791
+ 17 2812
= 5678 5679
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5686 5623
imp 5677 5687
= 368 281
imp 5689 89
all 5690
imp 5691 89
+ 127 4539
+ 17 2333
= 5693 5694
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 1352
imp 5692 5702
all 5703
spec 1374 1 1739
spec 1373 127 5705
spec 5704 17 5706
spec 5688 5 5707
mp 1384 1739 1739
intro 5709
intro 5710
mp 1386 1739 5711
intro 5712
dne 5713
mp 608 1739 1739
intro 5715
intro 5716
mp 1383 5714 5717
intro 5718
dne 5719
mp 608 5708 5720
mp 1319 5721 1739
mp 5662 5673 5722
mp 5605 5654 5723
spec 1377 1 1739
spec 1376 17 5725
mp 289 1739 1739
intro 5727
intro 5728
mp 1386 1739 5729
intro 5730
dne 5731
mp 289 5726 5732
mp 5597 5724 5733
mp 5587 5589 5734
mp 398 1739 5735
mp 608 1739 5720
imp 285 289
imp 483 5738
all 5739
imp 5740 89
imp 5677 5741
imp 5742 89
imp 5743 89
imp 3572 5744
mp 5743 1739 1739
intro 5746
intro 5747
mp 5745 1739 5748
intro 5749
dne 5750
mp 5740 1739 1739
intro 5752
intro 5753
mp 5742 5751 5754
intro 5755
dne 5756
spec 5739 1 5757
+ 479 69
= 5759 5580
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
spec 1306 127 5588
= 5759 5598
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
+ 281 163
= 5775 5607
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
= 5775 5616
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5623 5789
imp 5782 5790
+ 629 1342
= 5792 1354
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
= 5792 1345
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 1352 5806
imp 5799 5807
all 5808
spec 1339 127 5651
spec 5809 17 5810
spec 5791 0 5811
+ 479 70
= 5590 5813
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
spec 5670 127 5672
= 70 281
imp 5822 89
all 5823
imp 5824 89
= 4540 5694
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 5623
imp 5825 5833
= 368 629
imp 5835 89
all 5836
imp 5837 89
+ 127 4560
+ 17 2385
= 5839 5840
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5847 1352
imp 5838 5848
all 5849
spec 1373 142 5705
spec 5850 17 5851
spec 5834 127 5852
mp 483 5853 1739
+ 142 2812
= 5678 5855
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
+ 281 4539
= 5863 5694
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
+ 17 4539
+ 281 2333
= 5871 5872
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5870 5879
+ 17 4560
= 5881 4562
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5847 5888
all 5889
spec 1364 142 1739
spec 5890 127 5891
spec 5880 17 5892
mp 5862 5893 1739
mp 4536 5854 5894
mp 5820 5821 5895
mp 5774 5812 5896
mp 289 5726 1739
mp 5597 5897 5898
mp 5766 5767 5899
mp 608 5758 5900
mp 483 5901 1739
intro 5902
intro 5903
gen 5904
mp 1389 5737 5905
intro 5906
mp 1392 5736 5907
intro 5908
intro 5909
intro 5910
gen 5911
gen 5912
gen 5913
gen 5914
mp 1401 5578 5915
intro 5916
+ 0 1344
= 1343 5918
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
+ 17 4693
= 5926 1298
imp 5927 89
all 5928
imp 5929 89
spec 5923 0 1739
+ 5 4686
= 5932 5580
spec 5928 1 1739
= 5926 1
= 163 1
+ 0 163
= 1 5937
= 5937 1
+ 0 3554
spec 3 3554 1739
= 5937 2
refl 5580
law 5943
subst 5942 70 3554 3558 5944
subst 5939 5940 3554 5941 5945
subst 5938 5580 3554 5946 5944
subst 5936 3554 5580 5947 3558
subst 3557 70 5 1739 3560
subst 1454 70 5580 5948 5949
add0 5
law 5951
= 5926 25
refl 5932
law 5954
subst 5953 4686 0 4702 5955
subst 5935 2910 5 5952 5956
subst 5935 5 5580 5950 5957
mp 5933 5934 5958
intro 5959
mp 5930 5931 5960
intro 5961
mp 5925 1739 5962
intro 5963
gen 5964
mp 1166 1739 5965
intro 5966
dne 5967
intro 5968
gen 5969
gen 5970
mp 1378 5917 5971
intro 5972
+ 127 2812
= 4528 5974
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
+ 142 2333
= 4540 5982
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
+ 281 4560
+ 479 2385
= 5990 5991
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
* 629 463
+ 479 5999
= 6000 5982
imp 6001 89
all 6002
imp 6003 89
spec 5996 69 1739
* 281 69
+ 142 6006
* 281 70
+ 127 6008
= 6007 6009
spec 6002 70 1739
= 6000 1
* 3342 5
+ 142 6013
* 629 127
* 6015 17
+ 479 6016
= 6017 1
+ 479 3342
= 6019 1
= 4528 1
+ 127 3790
* 6015 5
+ 142 6023
= 6024 1
* 17 281
* 1 6026
+ 6027 127
* 629 163
+ 142 6029
= 1 6030
= 6030 1
+ 127 6027
= 143 5346
spec 15 127 1739
spec 6034 6027 6035
= 6030 143
= 6029 1
* 281 3554
* 629 3665
= 6040 1
* 1 3342
* 5 6015
= 6043 59
spec 2838 17 2839
refl 6042
law 6046
subst 6044 3342 6026 6045 6047
* 1 281
* 6049 17
* 5 629
* 6051 1
* 5 2333
= 6052 6053
spec 85 281 4074
spec 6054 17 6055
* 2812 17
* 4539 127
= 6058 3313
spec 2838 1 2839
refl 6057
law 6061
subst 6059 2812 6049 6060 6062
= 1 6058
* 4539 1
* 629 59
= 6065 6066
* 4560 1
* 800 59
= 6068 6069
all 6070
spec 86 281 1739
spec 6071 1 6072
spec 6067 17 6073
subst 6064 6057 6039 6074 6062
subst 6041 6057 6050 6063 6075
subst 6041 6050 6042 6056 6076
subst 6041 6042 6027 6048 6077
= 6029 2333
refl 6008
law 6080
subst 6079 70 3554 3558 6081
subst 6038 6039 6027 6078 6082
refl 6009
law 6084
subst 6037 6008 6027 6083 6085
subst 6032 6033 6028 6036 6086
subst 6031 6009 6028 6087 6085
= 6024 143
= 6023 1
* 6026 1
* 127 629
* 6092 5
= 6093 1
* 17 6049
* 127 6051
= 6096 1
* 3554 281
spec 4103 281 4104
* 70 281
* 163 629
= 6101 2837
refl 6100
law 6103
subst 6102 70 3554 3558 6104
= 1 6101
spec 3970 281 4114
subst 6106 6100 6095 6107 6104
subst 6097 6100 6098 6105 6108
subst 6097 6098 6027 6099 6109
* 17 2812
* 127 4539
= 6112 368
refl 6111
law 6114
subst 6113 2812 6049 6060 6115
* 6092 1
* 127 2333
= 6117 6118
spec 4112 281 4113
spec 6119 1 6120
subst 6094 6111 6095 6116 6121
subst 6094 6095 6027 6110 6122
= 6023 64
refl 3790
law 6125
subst 6124 3342 6026 6045 6126
subst 6090 6091 6027 6123 6127
refl 6022
law 6129
subst 6089 3790 6027 6128 6130
subst 6025 6033 6028 6036 6131
subst 6025 6028 6009 6088 6132
+ 142 64
= 4528 6134
= 1 6015
refl 3342
law 6137
subst 6136 3342 479 1739 6138
refl 1312
law 6140
subst 6135 479 3342 6139 6141
subst 6021 6022 6009 6133 6142
subst 6020 1312 6009 6143 1739
+ 479 3554
= 6017 6145
refl 6014
law 6147
subst 6146 3342 479 1739 6148
subst 6018 1310 6009 6144 6149
* 5 6026
+ 6151 142
= 1 6017
+ 142 6151
= 5215 5349
spec 15 142 1739
spec 6155 6151 6156
= 6017 5215
= 6016 1
* 6026 5
* 6092 17
= 6161 1
* 5 281
* 17 6163
* 17 629
* 127 6165
= 6166 1
* 3309 281
= 4096 4119
spec 3971 17 3972
spec 6169 281 6170
* 69 281
* 463 629
= 6173 2837
refl 6172
law 6175
subst 6174 69 3309 3316 6176
= 1 6173
= 1533 4051
spec 4112 5 4113
spec 6179 281 6180
subst 6178 6172 6164 6181 6176
subst 6167 6172 6168 6177 6182
subst 6167 6168 6151 6171 6183
* 17 3791
* 629 17
* 127 6186
= 6187 368
spec 2838 5 2839
refl 6185
law 6190
subst 6188 3791 6163 6189 6191
spec 6119 5 6120
subst 6162 6185 6164 6192 6193
subst 6162 6164 6151 6184 6194
= 6016 3554
refl 6013
law 6197
subst 6196 3342 6026 6045 6198
subst 6159 6160 6151 6195 6199
subst 6158 6013 6151 6200 6148
subst 6018 6154 6152 6157 6201
subst 6153 6014 6152 6202 6148
= 6000 5215
= 5999 1
* 281 3309
* 629 1575
= 6207 1
* 5 3342
* 17 6015
= 6210 70
refl 6209
law 6212
subst 6211 3342 6026 6045 6213
* 6163 17
* 6165 1
* 17 2333
= 6216 6217
spec 3971 281 3972
spec 6218 17 6219
* 3791 17
* 6186 127
= 6222 3313
refl 6221
law 6224
subst 6223 3791 6163 6189 6225
= 1 6222
* 6186 1
* 629 70
= 6228 6229
spec 6071 5 6072
spec 6230 17 6231
subst 6227 6221 6206 6232 6225
subst 6208 6221 6215 6226 6233
subst 6208 6215 6209 6220 6234
subst 6208 6209 6151 6214 6235
= 5999 2333
refl 6006
law 6238
subst 6237 69 3309 3316 6239
subst 6205 6206 6151 6236 6240
refl 6007
law 6242
subst 6204 6006 6151 6241 6243
subst 6012 6154 6152 6157 6244
subst 6012 6152 6014 6203 6245
subst 6012 6014 6009 6150 6246
mp 6010 6011 6247
intro 6248
mp 6004 6005 6249
intro 6250
mp 5998 1739 6251
intro 6252
gen 6253
mp 1315 1739 6254
intro 6255
dne 6256
mp 5989 1739 6257
intro 6258
gen 6259
mp 1318 1739 6260
intro 6261
dne 6262
mp 5981 1739 6263
intro 6264
gen 6265
mp 1368 1739 6266
intro 6267
dne 6268
intro 6269
intro 6270
gen 6271
gen 6272
gen 6273
gen 6274
mp 1375 5973 6275
intro 6276
spec 4534 1 1739
= 1345 1343
spec 4522 5 1739
+ 142 3783
= 1 6281
refl 1343
law 6283
subst 6282 1343 1345 1739 6284
mp 6279 6280 6285
intro 6286
mp 4524 6278 6287
intro 6288
mp 4536 1739 6289
intro 6290
gen 6291
mp 1348 1739 6292
intro 6293
dne 6294
mp 4527 1739 6295
intro 6296
gen 6297
mp 1351 1739 6298
intro 6299
dne 6300
intro 6301
gen 6302
gen 6303
gen 6304
mp 1365 6277 6305
intro 6306
= 5678 5974
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
= 5863 5982
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
+ 629 4560
= 6322 5991
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
* 833 5
+ 800 6330
+ 281 2396
= 6331 6332
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
* 800 148
+ 629 6340
= 6341 5991
imp 6342 89
all 6343
imp 6344 89
spec 6337 150 1739
* 629 150
+ 281 6347
* 629 25
+ 142 6349
= 6348 6350
spec 6343 25 1739
= 6341 1
+ 281 6015
+ 6354 4539
* 800 142
+ 629 6356
* 800 17
+ 6357 6358
= 6359 1
+ 479 6186
+ 6361 4539
+ 281 5033
+ 6363 6358
= 6364 1
+ 4540 6186
+ 281 6358
+ 6367 5033
= 6368 1
+ 5982 6186
+ 479 4560
+ 6371 5033
= 6372 1
+ 6165 142
+ 2837 6374
* 800 150
+ 479 6376
= 1 6377
= 6377 1
+ 2837 6165
+ 142 6380
* 5 800
* 127 800
+ 6382 6383
+ 479 6384
= 6385 1
+ 142 6165
+ 2837 6387
+ 479 6383
+ 6382 6389
+ 6382 1
= 6390 6391
spec 6155 6165 6156
refl 6388
law 6394
subst 6392 6387 6374 6393 6395
+ 479 6391
+ 6382 5215
= 6397 6398
+ 281 8
+ 5 5220
= 6400 6401
all 6402
spec 34 142 1739
spec 6403 2837 6404
spec 6399 6165 6405
subst 6386 6388 6375 6396 6406
= 6377 5215
= 6376 1
* 629 42
+ 5 127
* 800 6411
= 6412 1
+ 2333 6186
+ 4560 5033
= 6415 1
+ 2837 6186
+ 6382 5033
= 6418 6391
* 1 800
= 2385 6420
spec 66 629 1739
spec 6421 17 6422
refl 6417
law 6424
subst 6419 6186 6165 6423 6425
+ 1 5033
= 6415 6427
spec 6421 1 6422
refl 6414
law 6430
subst 6428 2333 2837 6429 6431
subst 6416 6417 6380 6426 6432
* 800 8
+ 4560 2385
= 6434 6435
* 833 8
+ 6330 2396
= 6437 6438
all 6439
spec 74 629 1739
spec 6440 1 6441
spec 6436 17 6442
subst 6413 6414 6380 6433 6443
= 6376 2385
= 128 1996
spec 15 17 1739
spec 6446 1 6447
refl 6349
law 6449
subst 6445 25 42 6448 6450
subst 6409 6410 6380 6444 6451
refl 6350
law 6453
subst 6408 6349 6380 6452 6454
subst 6379 6381 6375 6407 6455
subst 6378 6350 6375 6456 6454
+ 2837 142
+ 6458 6165
+ 6382 479
+ 6460 6383
= 6461 1
+ 6460 1
= 6463 6398
* 17 833
+ 6465 5
+ 6466 1
+ 6465 8
= 6467 6468
all 6469
spec 23 2837 1739
spec 6470 142 6471
spec 6464 6165 6472
subst 6462 6388 6375 6396 6473
+ 6458 6186
+ 6460 5033
= 6476 6463
refl 6475
law 6478
subst 6477 6186 6165 6423 6479
= 6372 6427
= 6371 1
+ 142 2837
spec 6155 2837 6156
= 6371 5215
refl 5982
law 6486
subst 6485 2333 2837 6429 6487
subst 6482 6483 6458 6484 6488
refl 6370
law 6490
subst 6481 5982 6458 6489 6491
subst 6373 6475 6459 6480 6492
subst 6373 6459 6375 6474 6493
subst 6373 6375 6350 6457 6494
= 6368 6427
refl 6366
law 6497
subst 6496 4540 5982 1739 6498
subst 6369 6370 6350 6495 6499
+ 6165 479
+ 6051 6501
= 1 6368
+ 6051 479
+ 6504 6165
* 17 800
+ 6506 281
+ 6507 6383
= 6508 1
+ 479 6165
+ 6051 6510
+ 281 6383
+ 6506 6512
+ 6506 1
= 6513 6514
+ 1 281
= 5220 6516
spec 15 479 1739
spec 6517 6165 6518
refl 6511
law 6520
subst 6515 6510 6501 6519 6521
+ 6507 1
+ 6506 5220
= 6523 6524
* 127 833
+ 6526 5
+ 6527 1
+ 6526 8
= 6528 6529
all 6530
spec 23 6051 1739
spec 6531 479 6532
spec 6525 6165 6533
subst 6509 6511 6502 6522 6534
+ 6504 6186
+ 6507 5033
= 6537 6523
refl 6536
law 6539
subst 6538 6186 6165 6423 6540
= 6367 1
+ 479 6051
spec 6517 6051 6518
= 6367 5220
spec 6421 5 6422
refl 4540
law 6547
subst 6545 4539 6051 6546 6548
subst 6542 6543 6504 6544 6549
subst 6496 4540 6504 6550 6498
subst 6369 6536 6505 6541 6551
subst 6369 6505 6502 6535 6552
subst 6503 6366 6502 6553 6498
+ 6501 6051
+ 6383 281
+ 6556 6506
= 6557 1
+ 6165 6504
+ 6383 6514
+ 6383 1
+ 6506 6561
= 6560 6562
* 142 833
+ 6564 8
+ 6564 1
+ 5 6566
= 6565 6567
all 6568
spec 34 6165 1739
spec 6569 6051 6570
spec 6563 479 6571
+ 6165 6543
+ 281 6506
+ 6383 6574
= 6575 6561
refl 6573
law 6577
subst 6576 6543 6504 6544 6578
+ 6556 1
+ 6383 5220
= 6580 6581
+ 6564 5
+ 6583 1
= 6584 6565
all 6585
spec 23 6165 1739
spec 6586 479 6587
spec 6582 6051 6588
subst 6558 6573 6559 6579 6589
subst 6558 6559 6502 6572 6590
+ 6501 4539
+ 6556 6358
= 6593 6580
refl 6592
law 6595
subst 6594 4539 6051 6546 6596
+ 1 6358
= 6364 6598
= 6363 1
= 6363 5220
refl 6361
law 6602
subst 6601 6186 6165 6423 6603
subst 6600 6510 6501 6519 6604
refl 6362
law 6606
subst 6599 6361 6501 6605 6607
subst 6365 6592 6555 6597 6608
subst 6365 6555 6502 6591 6609
subst 6365 6502 6366 6554 6610
subst 6365 6366 6350 6500 6611
= 6359 6598
refl 6355
law 6614
subst 6613 6354 6361 1739 6615
subst 6360 6362 6350 6612 6616
+ 6092 281
+ 6051 6618
= 1 6359
+ 6618 6051
* 142 800
+ 6622 629
+ 6623 6506
= 6624 1
+ 6051 281
+ 6092 6626
+ 6622 6514
+ 6622 1
+ 6506 6629
= 6628 6630
* 479 833
+ 6632 8
+ 6632 1
+ 5 6634
= 6633 6635
all 6636
spec 34 6092 1739
spec 6637 6051 6638
spec 6631 281 6639
+ 281 6051
+ 6092 6641
+ 629 6506
+ 6622 6643
= 6644 6629
+ 629 1
+ 1 629
= 6646 6647
spec 15 281 1739
spec 6648 6051 6649
refl 6642
law 6651
subst 6645 6641 6626 6650 6652
+ 6623 1
+ 6622 6646
= 6654 6655
+ 6632 5
+ 6657 1
= 6658 6633
all 6659
spec 23 6092 1739
spec 6660 281 6661
spec 6656 6051 6662
subst 6625 6642 6627 6653 6663
subst 6625 6627 6619 6640 6664
+ 6618 4539
+ 6623 6358
= 6667 6654
refl 6666
law 6669
subst 6668 4539 6051 6546 6670
= 6357 1
+ 281 6092
spec 6648 6092 6649
= 6357 6646
spec 6421 127 6422
refl 6354
law 6677
subst 6675 6015 6092 6676 6678
subst 6672 6673 6618 6674 6679
subst 6613 6354 6618 6680 6615
subst 6360 6666 6621 6671 6681
subst 6360 6621 6619 6665 6682
subst 6620 6355 6619 6683 6615
+ 6051 6092
+ 281 6685
+ 6506 6622
+ 629 6687
= 6688 1
+ 6051 6673
+ 629 6622
+ 6506 6691
= 6692 6514
refl 6690
law 6694
subst 6693 6673 6618 6674 6695
+ 629 6514
+ 6506 6646
= 6697 6698
+ 800 8
+ 800 1
+ 5 6701
= 6700 6702
all 6703
spec 34 281 1739
spec 6704 6051 6705
spec 6699 6092 6706
subst 6689 6690 6619 6696 6707
= 6341 6646
= 6340 1
* 629 6411
+ 17 142
* 800 6712
= 6713 1
+ 4539 6015
+ 6358 6356
= 6716 1
+ 6051 6015
+ 6506 6356
= 6719 6514
refl 6718
law 6721
subst 6720 6015 6092 6676 6722
+ 1 6356
= 6716 6724
refl 6715
law 6726
subst 6725 4539 6051 6546 6727
subst 6717 6718 6685 6723 6728
* 800 25
+ 6358 2385
= 6730 6731
spec 6440 5 6441
spec 6732 127 6733
subst 6714 6715 6685 6729 6734
= 6340 2385
spec 6034 5 6035
refl 6347
law 6738
subst 6736 150 6411 6737 6739
subst 6710 6711 6685 6735 6740
refl 6348
law 6742
subst 6709 6347 6685 6741 6743
subst 6353 6686 6619 6708 6744
subst 6353 6619 6355 6684 6745
subst 6353 6355 6350 6617 6746
mp 6351 6352 6747
intro 6748
mp 6345 6346 6749
intro 6750
mp 6339 1739 6751
intro 6752
gen 6753
mp 5985 1739 6754
intro 6755
dne 6756
mp 6329 1739 6757
intro 6758
gen 6759
mp 5988 1739 6760
intro 6761
dne 6762
mp 6321 1739 6763
intro 6764
gen 6765
mp 1315 1739 6766
intro 6767
dne 6768
mp 6314 1739 6769
intro 6770
gen 6771
mp 1318 1739 6772
intro 6773
dne 6774
intro 6775
intro 6776
gen 6777
gen 6778
gen 6779
gen 6780
mp 1341 6307 6781
intro 6782
+ 127 161
= 1344 6784
imp 6785 89
all 6786
imp 6787 89
= 1344 161
imp 6789 89
all 6790
imp 6791 89
+ 142 5
= 1311 6793
imp 6794 89
all 6795
imp 6796 89
= 1311 142
imp 6798 89
all 6799
imp 6800 89
imp 6797 6801
imp 3726 6802
= 2812 5
imp 6804 89
all 6805
imp 6806 89
= 2812 18
imp 6808 89
all 6809
imp 6810 89
= 2812 17
imp 6812 89
all 6813
imp 6814 89
imp 6811 6815
imp 6807 6816
all 6817
spec 1295 127 1739
spec 6818 17 6819
spec 6803 163 6820
= 163 163
spec 6790 5 1739
refl 163
law 6824
mp 6822 6823 6825
intro 6826
mp 6792 6821 6827
= 368 1297
spec 6786 1 1739
= 1342 1
= 1 6784
refl 1297
law 6833
subst 6832 1297 1298 1739 6834
+ 0 1342
= 1 6836
= 6836 1
+ 0 3313
spec 3 3313 1739
= 6836 2
refl 1298
law 6842
subst 6841 368 3313 4080 6843
subst 6838 6839 3313 6840 6844
subst 6837 1298 3313 6845 6843
subst 6831 3313 1298 6846 4080
subst 6831 1298 1297 6835 6847
mp 6829 6830 6848
intro 6849
mp 6788 6828 6850
mp 1369 1739 6851
intro 6852
gen 6853
mp 1301 1739 6854
intro 6855
dne 6856
mp 372 1739 6857
intro 6858
gen 6859
mp 1304 1739 6860
intro 6861
dne 6862
intro 6863
gen 6864
gen 6865
mp 1308 6783 6866
intro 6867
= 368 2931
imp 6869 89
all 6870
imp 6871 89
= 1344 18
imp 6873 89
all 6874
imp 6875 89
imp 6876 3720
imp 3302 6877
= 1311 18
imp 6879 89
all 6880
imp 6881 89
imp 6882 3726
imp 3271 6883
all 6884
spec 1290 17 1739
spec 6885 1 6886
spec 6878 5 6887
mp 1171 6888 1739
subst 3720 8 13 2885 1739
mp 6872 6889 6890
intro 6891
intro 6892
gen 6893
gen 6894
gen 6895
mp 1296 6868 6896
intro 6897
= 1344 1995
imp 6899 89
all 6900
= 1311 127
imp 6902 89
all 6903
imp 6904 89
+ 1924 1
= 6906 142
imp 6907 89
all 6908
imp 6909 89
spec 102 142 1739
subst 6807 0 17 5560 6911
intro 6912
= 128 0
imp 6914 89
all 6915
imp 6916 89
spec 1195 17 1739
+ 127 142
+ 6919 1
+ 0 142
= 6920 6921
imp 6922 89
all 6923
imp 6924 89
+ 6793 1
+ 0 5
= 6926 6927
imp 6928 89
all 6929
imp 6930 89
= 143 0
imp 6932 89
all 6933
imp 6934 89
imp 6931 6935
+ 586 1
= 6937 18
imp 6938 89
all 6939
imp 6940 89
= 5215 17
imp 6942 89
all 6943
imp 6944 89
imp 6941 6945
all 6946
spec 181 17 1739
spec 6947 0 6948
spec 6936 127 6949
= 6906 6921
imp 6951 89
all 6952
imp 6953 89
= 6920 1924
imp 6955 89
all 6956
imp 6957 89
+ 142 479
+ 6959 1
= 6960 1763
imp 6961 89
all 6962
imp 6963 89
+ 1763 1
= 6965 5
imp 6966 89
all 6967
imp 6968 89
= 6960 5
imp 6970 89
all 6971
imp 6972 89
imp 6969 6973
imp 6964 6974
+ 0 127
+ 479 281
+ 6977 1
= 6978 17
imp 6979 89
all 6980
imp 6981 89
= 6978 5
imp 6983 89
all 6984
imp 6985 89
imp 123 6986
imp 6982 6987
all 6988
+ 17 127
spec 140 6990 1739
spec 6989 1995 6991
spec 6975 6976 6992
= 6990 1995
= 6919 1
imp 6995 6973
spec 125 6990 1739
spec 6996 1995 6997
= 1 1924
spec 6034 17 6035
refl 1995
law 7001
subst 6999 1995 6990 7000 7002
mp 6994 6998 7003
mp 6958 6993 7004
= 143 6921
imp 7006 89
all 7007
imp 7008 89
= 6965 479
imp 7010 89
all 7011
imp 7012 89
= 5215 5
imp 7014 89
all 7015
imp 7016 89
imp 7017 6969
imp 7013 7018
+ 1884 1
= 7020 17
imp 7021 89
all 7022
imp 7023 89
= 7020 5
imp 7025 89
all 7026
imp 7027 89
imp 123 7028
imp 7024 7029
all 7030
spec 140 1995 1739
spec 7031 127 7032
spec 7019 6976 7033
mp 6910 7034 1739
= 127 6976
= 142 1
imp 7037 7017
spec 125 127 1739
spec 7038 6976 7039
= 1 6921
spec 3 127 1739
refl 6976
law 7043
subst 7041 6976 127 7042 7044
mp 7036 7040 7045
mp 7009 7035 7046
mp 6954 7005 7047
mp 6925 6950 7048
mp 6917 6918 7049
mp 1221 6913 7050
intro 7051
= 4969 142
imp 7053 89
all 7054
imp 7055 89
= 6906 1309
imp 7057 89
all 7058
imp 7059 89
= 6965 3342
imp 7061 89
all 7062
imp 7063 89
+ 3342 1
= 7065 5
imp 7066 89
all 7067
imp 7068 89
imp 7069 6969
imp 7064 7070
spec 7031 1344 7032
spec 7071 127 7072
= 1995 1344
= 1924 1
imp 7075 6969
spec 125 1995 1739
spec 7076 1344 7077
= 1 1309
refl 1344
law 7080
subst 7079 1344 1995 1739 7081
mp 7074 7078 7082
mp 7060 7073 7083
= 4754 142
imp 7085 89
all 7086
imp 7087 89
= 4969 3783
imp 7089 89
all 7090
imp 7091 89
* 281 127
= 7065 7093
imp 7094 89
all 7095
imp 7096 89
+ 7093 1
= 7098 5
imp 7099 89
all 7100
imp 7101 89
imp 7102 7069
imp 7097 7103
+ 6015 1
= 7105 17
imp 7106 89
all 7107
imp 7108 89
= 7105 5
imp 7110 89
all 7111
imp 7112 89
imp 123 7113
imp 7109 7114
all 7115
spec 140 1344 1739
spec 7116 1342 7117
spec 7104 127 7118
= 5215 479
imp 7120 89
all 7121
imp 7122 89
= 5220 281
imp 7124 89
all 7125
imp 7126 89
= 7065 3791
imp 7128 89
all 7129
imp 7130 89
imp 123 7131
imp 7127 7132
= 6646 629
imp 7134 89
all 7135
imp 7136 89
+ 6186 1
= 7138 4539
imp 7139 89
all 7140
imp 7141 89
imp 123 7142
imp 7137 7143
all 7144
= 6701 127
imp 7146 89
all 7147
imp 7148 89
+ 6358 1
= 7150 163
imp 7151 89
all 7152
imp 7153 89
imp 123 7154
imp 7149 7155
all 7156
all 7157
spec 172 142 1739
spec 7158 142 7159
spec 7145 1 7160
spec 7133 5 7161
spec 107 142 1739
mp 7123 7162 7163
imp 402 394
spec 221 5 1739
spec 7165 1 7166
mp 215 7167 1739
mp 219 7164 7168
mp 7092 7119 7169
= 1342 127
= 3783 1
imp 7172 7102
spec 125 1342 1739
spec 7173 127 7174
mp 7171 7175 1739
mp 7088 7170 7176
mp 7056 7084 7177
mp 6910 7052 7178
mp 6905 1739 7179
intro 7180
= 2812 142
imp 7182 89
all 7183
imp 7184 89
spec 7183 1 1739
= 4520 1924
+ 1 3791
= 7188 5346
= 3791 142
imp 7189 7190
+ 1 6186
= 7192 13
= 6186 5
imp 7193 7194
all 7195
spec 46 1311 1739
spec 7196 127 7197
spec 7191 142 7198
= 5678 1
+ 3783 1311
+ 7093 3791
= 7202 1
* 479 25
* 281 150
= 7205 1
= 7205 2812
refl 7204
law 7208
subst 7207 25 5 1739 7209
subst 7206 1309 1924 1739 7210
= 1 7205
* 281 128
+ 7093 2812
= 7213 7214
* 629 8
+ 4539 2333
= 7216 7217
all 7218
spec 74 479 1739
spec 7219 17 7220
spec 7215 1 7221
subst 7212 7204 7201 7222 7209
subst 7203 7204 1924 7211 7223
= 5678 7188
= 1 7093
refl 3783
law 7227
subst 7226 3783 142 1739 7228
refl 4520
law 7230
subst 7225 142 3783 7229 7231
subst 7200 7201 1924 7224 7232
mp 7187 7199 7233
mp 6902 7186 7234
intro 7235
mp 7185 1739 7236
intro 7237
gen 7238
mp 122 1739 7239
intro 7240
dne 7241
mp 6905 1739 7242
intro 7243
mp 215 7181 7244
intro 7245
dne 7246
mp 6905 1739 7247
intro 7248
gen 7249
mp 6901 1739 7250
intro 7251
dne 7252
mp 3302 1739 7253
intro 7254
gen 7255
mp 371 1739 7256
intro 7257
dne 7258
intro 7259
intro 7260
gen 7261
gen 7262
gen 7263
mp 1291 6898 7264
intro 7265
mp 1266 1739 1739
intro 7267
intro 7268
mp 1268 1739 7269
intro 7270
dne 7271
mp 398 1739 1739
intro 7273
intro 7274
mp 1265 7272 7275
intro 7276
dne 7277
mp 398 1739 7278
mp 1268 1739 5729
intro 7280
dne 7281
mp 289 1739 7282
imp 608 289
imp 483 7284
all 7285
imp 7286 89
imp 3362 7287
imp 7288 89
imp 7289 89
imp 3572 7290
mp 7289 1739 1739
intro 7292
intro 7293
mp 7291 1739 7294
intro 7295
dne 7296
mp 7286 1739 1739
intro 7298
intro 7299
mp 7288 7297 7300
intro 7301
dne 7302
spec 7285 1 7303
mp 608 7304 1739
mp 289 7305 1739
intro 7306
intro 7307
gen 7308
mp 1272 7283 7309
intro 7310
mp 1275 7279 7311
intro 7312
intro 7313
gen 7314
gen 7315
gen 7316
mp 1282 7266 7317
intro 7318
imp 1235 89
all 7320
imp 7321 89
imp 4746 89
all 7323
imp 7324 89
spec 7323 1 1739
imp 1411 4746
imp 1452 4778
all 7328
imp 4872 4805
all 7330
all 7331
spec 1239 127 1739
spec 7332 17 7333
spec 7329 5 7334
spec 7327 1 7335
mp 1211 7336 1739
mp 1235 7326 7337
intro 7338
mp 7325 1739 7339
intro 7340
gen 7341
mp 1213 1739 7342
intro 7343
dne 7344
mp 7322 1739 7345
intro 7346
gen 7347
mp 1216 5460 7348
intro 7349
dne 7350
mp 1258 1739 7351
intro 7352
= 5 5
imp 206 7354
+ 59 17
= 7356 17
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
imp 201 7361
imp 7362 89
imp 359 7363
imp 7364 89
imp 7355 7365
imp 7366 89
spec 1256 5 1739
intro 3897
mp 7355 1739 7369
mp 7364 7370 5529
intro 7371
mp 7367 7368 7372
intro 7373
mp 1258 1739 7374
intro 7375
mp 207 7353 7376
intro 7377
dne 7378
gen 7379
gen 7380
mp 1260 7319 7381
intro 7382
mp 1223 1739 5564
mp 534 1739 5557
spec 1226 5 1739
mp 1210 1739 4887
intro 7387
dne 7388
mp 1208 7386 7389
intro 7390
mp 1228 7385 7391
intro 7392
intro 7393
mp 1232 7384 7394
intro 7395
intro 7396
gen 7397
gen 7398
gen 7399
gen 7400
mp 1240 7383 7401
intro 7402
spec 452 1 1739
mp 359 7404 1739
imp 4653 89
all 7406
imp 7407 89
imp 4666 89
all 7409
imp 7410 89
subst 1242 5 208 1739 3897
= 7 183
imp 7413 89
all 7414
imp 7415 89
+ 5253 5
= 7417 142
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
imp 7416 7422
imp 7423 89
imp 7424 89
all 7425
spec 430 1 1739
spec 429 17 7427
+ 5264 1
= 7429 479
imp 7430 89
imp 4274 7431
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
= 7 673
imp 7440 89
all 7441
imp 7442 89
+ 678 1
= 7444 281
imp 7445 89
imp 7443 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
spec 7452 1 1739
imp 696 7419
imp 7456 89
spec 7434 5 1739
mp 696 1739 1739
mp 7418 7459 1739
intro 7460
mp 7457 7458 7461
intro 7462
mp 7436 7455 7463
intro 7464
mp 7454 1739 7465
intro 7466
gen 7467
mp 7420 1739 7468
intro 7469
dne 7470
intro 7471
mp 7421 1739 1739
intro 7473
intro 7474
mp 7423 1739 7475
intro 7476
dne 7477
mp 7421 7472 7478
intro 7479
mp 7416 1739 1739
intro 7481
intro 7482
mp 7423 1739 7483
intro 7484
dne 7485
mp 7416 7480 7486
intro 7487
mp 7424 7488 1739
mp 7439 1739 7489
intro 7490
gen 7491
mp 7426 7428 7492
intro 7493
dne 7494
subst 7411 208 5 7412 7495
mp 7408 1739 7496
intro 7497
gen 7498
mp 211 7405 7499
intro 7500
dne 7501
intro 7502
gen 7503
gen 7504
mp 1220 7403 7505
intro 7506
mp 102 1739 3904
spec 92 1 1739
mp 92 1739 7509
intro 1739
intro 7511
gen 7512
mp 1199 7510 7513
intro 7514
mp 1202 7508 7515
intro 7516
gen 7517
mp 1206 7507 7518
intro 7519
spec 229 1 1739
spec 228 0 7521
mp 1194 7522 1739
mp 112 7523 5454
intro 7524
gen 7525
mp 1196 7520 7526
intro 7527
intro 3597
intro 7529
gen 7530
intro 7531
gen 7532
gen 7533
mp 1191 7528 7534
intro 7535
imp 3726 1167
imp 5677 7537
spec 1175 1 1739
spec 1174 127 7539
spec 7538 17 7540
mp 608 7541 1739
mp 1369 7542 1739
mp 289 3326 7543
mp 398 7544 1739
intro 7545
intro 7546
gen 7547
intro 7548
intro 7549
gen 7550
gen 7551
gen 7552
mp 1186 7536 7553
intro 7554
= 4085 17
spec 6903 59 1739
* 479 69
= 7558 1
* 3783 5
= 7560 1
= 7560 64
refl 3830
law 7563
subst 7562 1342 127 1739 7564
subst 7561 368 17 1739 7565
= 1 7560
* 479 70
= 3784 7568
* 3791 1
* 281 59
= 7570 7571
all 7572
spec 86 142 1739
spec 7573 5 7574
spec 7569 1 7575
subst 7567 3830 4085 7576 7564
subst 7559 3830 17 7566 7577
mp 7556 7557 7578
intro 7579
mp 6905 1739 7580
intro 7581
gen 7582
mp 371 1739 7583
intro 7584
dne 7585
mp 3302 1739 7586
intro 7587
gen 7588
mp 371 1739 7589
intro 7590
dne 7591
intro 7592
intro 7593
gen 7594
gen 7595
gen 7596
mp 1176 7555 7597
intro 7598
+ 907 1
= 7600 1125
imp 7601 89
all 7602
imp 7603 89
+ 1130 671
= 17 7605
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
imp 7604 7610
imp 7611 89
imp 7612 89
imp 1122 7613
imp 7614 89
imp 7615 89
imp 261 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
= 184 2484
imp 7625 89
all 7626
imp 7627 89
imp 7628 1759
all 7629
all 7630
s 899
* 7632 5
s 7633
= 672 7634
imp 7635 89
all 7636
imp 7637 89
* 1 7634
+ 7639 142
= 17 7640
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
imp 7638 7645
imp 7646 89
imp 7647 89
imp 7631 7648
imp 7649 89
imp 7650 89
imp 261 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
= 775 7634
imp 7660 89
all 7661
imp 7662 89
+ 7639 127
= 17 7664
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
imp 7663 7669
imp 7670 89
imp 7671 89
imp 7631 7672
imp 7673 89
imp 7674 89
imp 261 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 7683 119
imp 7659 7684
= 672 2451
imp 7686 89
all 7687
imp 7688 89
+ 2456 142
= 17 7690
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
imp 7689 7695
imp 7696 89
imp 7697 89
imp 2448 7698
imp 7699 89
imp 7700 89
imp 261 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
= 775 2451
imp 7710 89
all 7711
imp 7712 89
+ 2456 127
= 17 7714
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
imp 7713 7719
imp 7720 89
imp 7721 89
imp 2448 7722
imp 7723 89
imp 7724 89
imp 261 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7733 119
imp 7709 7734
all 7735
imp 1022 1855
all 7737
all 7738
imp 7739 1097
imp 7740 89
imp 7741 89
imp 261 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 7739 1054
imp 7751 89
imp 7752 89
imp 261 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7761 119
imp 7750 7762
all 7763
all 7764
spec 1113 127 1739
spec 7765 183 7766
spec 7736 1 7767
spec 7685 6 7768
mp 1150 7769 1739
= 184 800
imp 7771 89
all 7772
imp 7773 89
imp 7774 1759
all 7775
all 7776
* 899 5
s 7778
= 775 7779
imp 7780 89
all 7781
imp 7782 89
* 1 7779
+ 7784 127
= 17 7785
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
imp 7783 7790
imp 7791 89
imp 7792 89
imp 7777 7793
imp 7794 89
imp 7795 89
imp 261 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 285 3331
all 7805
= 941 7634
imp 7807 89
all 7808
imp 7809 89
+ 7639 413
= 17 7811
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
imp 7810 7816
imp 7817 89
imp 7818 89
imp 7631 7819
imp 7820 89
imp 7821 89
imp 261 7822
imp 7823 89
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
all 7828
imp 7829 89
imp 7806 7830
imp 7804 7831
imp 793 1810
all 7833
all 7834
imp 7835 884
imp 7836 89
imp 7837 89
imp 261 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
imp 903 1810
all 7847
all 7848
imp 7849 954
imp 7850 89
imp 7851 89
imp 261 7852
imp 7853 89
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
all 7858
imp 7859 89
imp 981 7860
imp 7846 7861
all 7862
spec 969 127 1739
spec 7863 17 7864
spec 7832 5 7865
mp 1108 7866 1739
mp 1068 7867 1739
mp 7624 7770 7868
intro 7869
mp 1152 1739 7870
= 672 1125
imp 7872 89
all 7873
imp 7874 89
+ 1130 142
= 17 7876
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
imp 7875 7881
imp 7882 89
imp 7883 89
imp 1122 7884
imp 7885 89
imp 7886 89
imp 261 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
spec 7685 5 7768
mp 1150 7896 1739
imp 7806 89
imp 7898 7683
imp 7804 7899
imp 7849 923
imp 7901 89
imp 7902 89
imp 261 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 983 7911
imp 7846 7912
all 7913
spec 938 127 1739
spec 7914 17 7915
spec 7900 5 7916
mp 1108 7917 1739
mp 1070 7918 1739
mp 7895 7897 7919
intro 7920
mp 1154 7871 7921
intro 7922
intro 7923
intro 7924
gen 7925
gen 7926
gen 7927
gen 7928
mp 1163 7599 7929
intro 7930
imp 1150 119
imp 7895 7932
all 7933
all 7934
imp 1112 7935
all 7936
imp 265 880
all 7938
all 7939
= 672 248
imp 7941 89
all 7942
imp 7943 89
+ 253 142
= 17 7945
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
imp 7944 7950
imp 7951 89
imp 7952 89
imp 7940 7953
imp 7954 89
imp 7955 89
imp 261 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 7940 1004
imp 7965 89
imp 7966 89
imp 261 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 7975 119
imp 7964 7976
all 7977
all 7978
ind 1112
imp 265 1035
all 7981
all 7982
imp 7983 1004
imp 7984 89
imp 7985 89
imp 261 7986
imp 7987 89
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
all 7992
imp 7993 89
imp 7994 206
spec 1017 17 1739
spec 7995 1 7996
mp 7975 7997 1739
subst 1153 1 0 7998 5524
spec 7995 5 7996
mp 7964 8000 1739
subst 1454 0 1 7999 8001
intro 8002
intro 8003
gen 8004
gen 8005
mp 7979 7980 8006
imp 7806 2436
imp 7898 1454
imp 8009 89
imp 8008 8010
imp 8011 89
imp 8012 89
imp 7804 8013
imp 8014 89
imp 8015 89
all 8016
imp 1956 209
imp 1957 119
imp 8019 89
imp 8018 8020
imp 8021 89
imp 8022 89
imp 1840 8023
imp 8024 89
imp 8025 89
all 8026
imp 8027 89
imp 7683 8028
imp 871 1066
all 8030
imp 8031 209
imp 8031 89
imp 8033 119
imp 8034 89
imp 8032 8035
imp 8036 89
imp 8037 89
imp 7761 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
imp 7911 8043
all 8044
spec 1083 127 1739
spec 8045 17 8046
spec 8029 5 8047
mp 7895 8048 1739
imp 2440 89
imp 8050 89
imp 1840 8051
imp 8052 89
imp 8053 89
all 8054
imp 2550 209
imp 2552 119
imp 8057 89
imp 8056 8058
imp 8059 89
imp 8060 89
imp 3137 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 7733 8066
imp 903 1855
all 8068
all 8069
imp 8070 923
imp 8071 89
imp 8072 89
imp 261 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
imp 1022 2575
all 8082
all 8083
imp 8084 1054
imp 8085 89
imp 8086 89
imp 261 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
imp 1026 1066
all 8096
imp 8097 209
imp 8097 89
imp 8099 119
imp 8100 89
imp 8098 8101
imp 8102 89
imp 8103 89
imp 8095 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
imp 8081 8109
all 8110
spec 1083 142 1739
spec 8111 127 8112
spec 8067 5 8113
mp 7659 8114 1739
= 127 17
mp 2440 1739 2715
intro 8117
dne 8118
mp 1957 8119 1739
subst 1222 17 1 8120 2721
= 672 1815
imp 8122 89
all 8123
imp 8124 89
+ 1820 142
= 17 8126
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
imp 8125 8131
imp 8132 89
imp 8133 89
imp 1813 8134
imp 8135 89
imp 8136 89
imp 261 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
= 2094 2486
imp 8146 89
all 8147
imp 8148 89
+ 2491 479
= 17 8150
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
imp 8149 8155
imp 8156 89
imp 8157 89
imp 2483 8158
imp 8159 89
imp 8160 89
imp 261 8161
imp 8162 89
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
all 8167
imp 8168 89
imp 3137 1454
imp 8169 8170
imp 3190 119
imp 2605 8172
all 8173
spec 8174 5 1739
spec 8171 1 8175
mp 8145 8176 1739
mp 1840 8177 1739
subst 1454 1 17 8121 8178
imp 1956 2012
imp 1957 1453
imp 8181 89
imp 8180 8182
mp 8181 1739 1739
intro 8184
intro 8185
mp 8183 1739 8186
intro 8187
dne 8188
mp 1957 8189 1739
subst 7037 5 17 8179 8190
mp 8116 1739 8191
intro 8192
= 183 1
mp 2440 1739 2864
intro 8195
dne 8196
mp 1956 8197 1739
subst 1222 17 208 8198 2721
= 183 208
refl 6
law 8201
subst 8200 5 1 8178 8202
subst 8194 208 17 8199 8203
mp 8180 1739 1739
intro 8205
intro 8206
mp 8183 1739 8207
intro 8208
dne 8209
mp 1956 8210 1739
subst 7037 6 17 8204 8211
mp 8116 1739 8212
intro 8213
mp 1957 8193 8214
intro 8215
dne 8216
intro 8217
mp 8050 1739 1739
intro 8219
intro 8220
mp 8052 1739 8221
intro 8222
dne 8223
mp 8050 8218 8224
intro 8225
mp 1840 1739 1739
intro 8227
intro 8228
mp 8052 1739 8229
intro 8230
dne 8231
mp 1840 8226 8232
intro 8233
mp 8053 8234 1739
mp 8116 1739 8235
intro 8236
gen 8237
mp 8055 8115 8238
intro 8239
dne 8240
intro 8241
mp 8012 1739 1739
intro 8243
intro 8244
mp 8014 1739 8245
intro 8246
dne 8247
mp 8012 8242 8248
intro 8249
mp 7804 1739 1739
intro 8251
intro 8252
mp 8014 1739 8253
intro 8254
dne 8255
mp 7804 8250 8256
intro 8257
mp 8015 8258 1739
mp 37 1739 8259
intro 8260
gen 8261
mp 8017 8049 8262
intro 8263
dne 8264
intro 8265
intro 8266
gen 8267
gen 8268
intro 8269
gen 8270
mp 7937 8007 8271
gen 8272
mp 1114 7931 8273
intro 8274
imp 8017 89
= 127 208
imp 1956 8277
imp 1957 4952
imp 8279 89
imp 8278 8280
imp 8281 89
imp 8282 89
imp 1840 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
* 673 17
s 8289
= 7 8290
imp 8291 89
all 8292
imp 8293 89
* 1 8290
+ 8295 5
= 127 8296
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
imp 8294 8301
imp 8302 89
imp 8303 89
all 8304
= 479 273
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
imp 271 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
all 8315
spec 450 5 1739
spec 8316 1 8317
spec 448 127 8318
imp 2550 3922
imp 2552 7037
imp 8321 89
imp 8320 8322
imp 8323 89
imp 8324 89
imp 3137 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
spec 8328 1 1739
= 142 254
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 252 8336
imp 8337 89
= 281 273
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
imp 271 8343
imp 8344 89
= 281 304
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
imp 302 8350
imp 8351 89
imp 1752 8352
= 281 318
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
imp 317 8358
imp 8359 89
imp 1754 8360
imp 8361 89
imp 8353 8362
imp 8363 89
imp 8345 8364
imp 7774 8365
all 8366
all 8367
= 184 7779
imp 8369 89
all 8370
imp 8371 89
+ 7784 17
= 142 8373
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
imp 8372 8378
imp 8379 89
imp 8380 89
imp 8368 8381
imp 8382 89
imp 8383 89
imp 8338 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
spec 1838 17 1739
* 51 17
s 8391
= 246 8392
imp 8393 89
all 8394
imp 8395 89
* 1 8392
+ 8397 0
= 127 8398
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
imp 8396 8403
imp 8404 89
* 296 142
s 8406
= 295 8407
imp 8408 89
all 8409
imp 8410 89
* 1 8407
+ 8412 6
= 479 8413
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 8411 8418
imp 8419 89
imp 1028 8420
= 7 8407
imp 8422 89
all 8423
imp 8424 89
+ 8412 5
= 479 8426
imp 8427 89
all 8428
imp 8429 89
imp 8430 89
imp 8425 8431
imp 8432 89
imp 1030 8433
imp 8434 89
imp 8421 8435
imp 8436 89
imp 857 8437
imp 1022 8438
all 8439
all 8440
imp 8441 8304
imp 8442 89
imp 8443 89
imp 8405 8444
imp 8445 89
spec 8387 5 1739
mp 8405 1739 1739
= 775 2484
imp 8449 89
all 8450
imp 8451 89
= 7 499
imp 8453 89
all 8454
imp 8455 89
* 1 499
+ 8457 5
= 281 8458
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
imp 8456 8463
imp 8464 89
* 940 479
s 8466
= 295 8467
imp 8468 89
all 8469
imp 8470 89
* 1 8467
+ 8472 6
= 281 8473
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
imp 8471 8478
imp 8479 89
imp 2696 8480
= 7 8467
imp 8482 89
all 8483
imp 8484 89
+ 8472 5
= 281 8486
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
imp 8485 8491
imp 8492 89
imp 2698 8493
imp 8494 89
imp 8481 8495
imp 8496 89
imp 8465 8497
imp 8452 8498
* 296 281
s 8500
= 295 8501
imp 8502 89
all 8503
imp 8504 89
* 1 8501
+ 8506 6
= 629 8507
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
imp 8505 8512
imp 8513 89
imp 1803 8514
= 7 8501
imp 8516 89
all 8517
imp 8518 89
+ 8506 5
= 629 8520
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
imp 8519 8525
imp 8526 89
imp 1805 8527
imp 8528 89
imp 8515 8529
imp 8530 89
imp 638 8531
imp 2445 8532
all 8533
spec 8534 5 1739
spec 8499 1 8535
= 6646 1115
imp 8537 89
all 8538
imp 8539 89
= 6701 5
imp 8541 89
all 8542
imp 8543 89
imp 8544 4290
imp 5007 8545
= 672 17
imp 8547 89
all 8548
imp 8549 89
imp 123 5170
imp 8550 8551
all 8552
spec 140 6 1739
spec 8553 281 8554
spec 8546 899 8555
mp 1022 8556 1739
spec 117 281 1739
mp 8540 8557 8558
mp 1119 8536 8559
mp 857 8560 1739
intro 8561
intro 8562
gen 8563
gen 8564
mp 8441 1739 8565
mp 8303 8566 1739
intro 8567
mp 8443 8448 8568
intro 8569
mp 8446 8447 8570
intro 8571
mp 8389 8390 8572
intro 8573
mp 1840 1739 8574
* 1123 17
s 8576
= 295 8577
imp 8578 89
all 8579
imp 8580 89
* 1 8577
+ 8582 6
= 127 8583
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
imp 8581 8588
imp 8589 89
= 672 8577
imp 8591 89
all 8592
imp 8593 89
+ 8582 142
= 127 8595
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
imp 8594 8600
imp 8601 89
* 7632 127
s 8603
= 2094 8604
imp 8605 89
all 8606
imp 8607 89
* 1 8604
+ 8609 479
= 142 8610
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
imp 8608 8615
imp 8616 89
= 7 8604
imp 8618 89
all 8619
imp 8620 89
+ 8609 5
= 142 8622
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
imp 8621 8627
imp 8628 89
imp 8629 7037
imp 8617 8630
* 2449 142
s 8632
= 184 8633
imp 8634 89
all 8635
imp 8636 89
* 1 8633
+ 8638 17
= 479 8639
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
imp 8637 8644
imp 8645 89
= 7 8633
imp 8647 89
all 8648
imp 8649 89
+ 8638 5
= 479 8651
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
imp 8650 8656
imp 8657 89
imp 8658 119
imp 8646 8659
all 8660
= 184 499
imp 8662 89
all 8663
imp 8664 89
+ 8457 17
= 281 8666
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
imp 8665 8671
imp 8672 89
imp 8465 119
imp 8673 8674
all 8675
all 8676
= 629 573
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
imp 571 8682
imp 8683 89
= 629 727
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
imp 726 8689
imp 8690 89
imp 8691 119
imp 8684 8692
all 8693
all 8694
all 8695
spec 740 17 1739
spec 8696 5 8697
spec 8677 671 8698
spec 8661 127 8699
spec 8631 208 8700
mp 8602 8701 1739
imp 1956 8590
= 7 8577
imp 8704 89
all 8705
imp 8706 89
+ 8582 5
= 127 8708
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
imp 8707 8713
imp 8714 89
imp 1957 8715
imp 8716 89
imp 8703 8717
= 2094 673
imp 8719 89
all 8720
imp 8721 89
= 2020 899
imp 8723 89
all 8724
imp 8725 89
* 899 127
s 8727
= 7 8728
imp 8729 89
all 8730
imp 8731 89
* 1 8728
+ 8733 5
= 142 8734
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
imp 8732 8739
imp 8740 89
= 295 8604
imp 8742 89
all 8743
imp 8744 89
+ 8609 6
= 142 8746
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
imp 8745 8751
imp 8752 89
imp 2550 8753
imp 2552 8629
imp 8755 89
imp 8754 8756
imp 8757 89
imp 8741 8758
imp 8726 8759
imp 1119 8438
all 8761
spec 8762 142 1739
spec 8760 1 8763
spec 107 671 1739
mp 8722 8764 8765
mp 8303 8766 1739
mp 8703 1739 1739
intro 8768
intro 8769
mp 8718 8767 8770
intro 8771
dne 8772
mp 1956 8773 1739
mp 8590 8702 8774
intro 8775
mp 8278 1739 8776
spec 8631 1 8700
mp 8602 8778 1739
mp 8716 1739 1739
intro 8780
intro 8781
mp 8718 8767 8782
intro 8783
dne 8784
mp 1957 8785 1739
mp 8715 8779 8786
intro 8787
mp 8279 8777 8788
intro 8789
mp 8282 8575 8790
intro 8791
mp 8285 8331 8792
intro 8793
mp 8330 1739 8794
intro 8795
gen 8796
mp 8305 8319 8797
intro 8798
dne 8799
intro 8800
mp 922 1739 1739
intro 8802
intro 8803
mp 924 1739 8804
intro 8805
dne 8806
mp 922 8801 8807
intro 8808
mp 906 1739 1739
intro 8810
intro 8811
mp 924 1739 8812
intro 8813
dne 8814
mp 906 8809 8815
intro 8816
mp 925 1739 1739
intro 8818
intro 8819
mp 927 1739 8820
intro 8821
dne 8822
mp 925 8817 8823
intro 8824
mp 261 1739 1739
intro 8826
intro 8827
mp 927 1739 8828
intro 8829
dne 8830
mp 261 8825 8831
intro 8832
mp 928 8833 1739
mp 8288 1739 8834
intro 8835
gen 8836
mp 930 1739 8837
intro 8838
dne 8839
mp 8276 1739 8840
intro 8841
gen 8842
mp 933 1739 8843
intro 8844
dne 8845
intro 8846
gen 8847
gen 8848
gen 8849
mp 1084 8275 8850
intro 8851
= 672 8392
imp 8853 89
all 8854
imp 8855 89
+ 8397 142
= 127 8857
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
imp 8856 8862
imp 8863 89
= 7 8392
imp 8865 89
all 8866
imp 8867 89
+ 8397 5
= 127 8869
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
imp 8868 8874
imp 8875 89
imp 8876 4952
imp 8864 8877
* 51 127
s 8879
= 184 8880
imp 8881 89
all 8882
imp 8883 89
* 1 8880
+ 8885 17
= 142 8886
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
imp 8884 8891
imp 8892 89
= 7 8880
imp 8894 89
all 8895
imp 8896 89
+ 8885 5
= 142 8898
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
imp 8897 8903
imp 8904 89
imp 8905 119
imp 8893 8906
all 8907
= 281 573
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
imp 571 8913
imp 8914 89
= 281 727
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
imp 726 8920
imp 8921 89
imp 8922 119
imp 8915 8923
all 8924
all 8925
all 8926
spec 740 5 1739
spec 8927 1 8928
spec 738 0 8929
spec 8908 17 8930
spec 8878 0 8931
mp 1003 8932 1739
mp 261 8933 1739
intro 8934
mp 1003 1739 1739
intro 8936
intro 8937
mp 1005 1739 8938
intro 8939
dne 8940
mp 1003 8935 8941
intro 8942
mp 991 1739 1739
intro 8944
intro 8945
mp 1005 1739 8946
intro 8947
dne 8948
mp 991 8943 8949
intro 8950
mp 1006 1739 1739
intro 8952
intro 8953
mp 1008 1739 8954
intro 8955
dne 8956
mp 1006 8951 8957
intro 8958
mp 1008 1739 8828
intro 8960
dne 8961
mp 261 8959 8962
intro 8963
mp 1009 8964 1739
mp 1221 1739 8965
intro 8966
gen 8967
mp 1011 1739 8968
intro 8969
dne 8970
mp 1241 1739 8971
intro 8972
gen 8973
mp 1014 1739 8974
intro 8975
dne 8976
intro 8977
gen 8978
gen 8979
mp 1018 8852 8980
intro 8981
imp 934 89
all 8983
imp 8984 89
imp 973 8985
all 8986
imp 1015 89
all 8988
imp 8989 89
ind 973
spec 8988 0 1739
spec 345 1 1739
mp 345 8992 8993
intro 8994
mp 8990 8991 8995
imp 1150 89
all 8997
imp 8998 89
spec 8997 1 1739
imp 1070 1150
imp 1065 9001
imp 793 1759
all 9003
all 9004
imp 9005 884
imp 9006 89
imp 9007 89
imp 261 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
imp 903 1759
all 9017
all 9018
imp 9019 923
imp 9020 89
imp 9021 89
imp 261 9022
imp 9023 89
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
all 9028
imp 9029 89
imp 313 9030
imp 9016 9031
all 9032
spec 938 17 1739
spec 9033 5 9034
spec 9002 1 9035
mp 895 9036 1739
mp 898 9037 1739
mp 934 9000 9038
intro 9039
mp 8999 1739 9040
intro 9041
spec 8997 208 1739
= 941 1125
imp 9044 89
all 9045
imp 9046 89
+ 1130 413
= 17 9048
imp 9049 89
all 9050
imp 9051 89
imp 9052 89
imp 9047 9053
imp 9054 89
imp 9055 89
imp 1122 9056
imp 9057 89
imp 9058 89
imp 261 9059
imp 9060 89
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
all 9065
imp 9066 89
imp 1068 9067
imp 1065 9068
imp 9019 954
imp 9070 89
imp 9071 89
imp 261 9072
imp 9073 89
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
imp 293 9080
imp 9016 9081
all 9082
spec 969 17 1739
spec 9083 5 9084
spec 9069 1 9085
mp 895 9086 1739
mp 897 9087 1739
mp 965 9043 9088
intro 9089
mp 8999 1739 9090
intro 9091
mp 898 9042 9092
intro 9093
dne 9094
mp 8999 1739 9095
intro 9096
gen 9097
mp 972 1739 9098
intro 9099
dne 9100
intro 9101
gen 9102
mp 8987 8996 9103
gen 9104
mp 975 8982 9105
intro 9106
+ 1123 1
= 9108 7634
imp 9109 89
all 9110
imp 9111 89
+ 7639 673
= 17 9113
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
imp 9112 9118
imp 9119 89
imp 9120 89
imp 7631 9121
imp 9122 89
imp 9123 89
imp 261 9124
imp 9125 89
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
= 7 496
imp 9133 89
all 9134
imp 9135 89
* 1 496
+ 9137 5
= 281 9138
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
imp 9136 9143
imp 9144 89
imp 9145 280
imp 7628 9146
all 9147
all 9148
imp 9149 89
imp 9120 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
imp 9155 89
all 9156
imp 638 280
imp 2445 9158
all 9159
all 9160
imp 9161 89
imp 7721 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
= 833 802
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
imp 799 9175
imp 9176 89
imp 9177 280
imp 793 9178
all 9179
all 9180
imp 9181 89
imp 789 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
all 9188
imp 9189 89
all 9190
all 9191
spec 825 5 1739
spec 9192 1 9193
spec 823 413 9194
spec 9170 183 9195
+ 7632 1
= 9197 2451
imp 9198 89
all 9199
imp 9200 89
+ 2456 899
= 17 9202
imp 9203 89
all 9204
imp 9205 89
imp 9206 89
imp 9201 9207
imp 9208 89
imp 9209 89
imp 2448 9210
imp 9211 89
imp 9212 89
imp 261 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
+ 2449 1
= 9222 2522
imp 9223 89
all 9224
imp 9225 89
+ 2527 1115
= 17 9227
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
imp 9226 9232
imp 9233 89
imp 9234 89
imp 2519 9235
imp 9236 89
imp 9237 89
imp 261 9238
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
all 9244
imp 9245 89
imp 2550 9120
= 2094 7634
imp 9248 89
all 9249
imp 9250 89
+ 7639 479
= 17 9252
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 9251 9257
imp 9258 89
imp 2552 9259
imp 9260 89
imp 9247 9261
imp 9262 89
= 127 254
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
imp 252 9268
imp 9269 89
= 479 304
imp 9271 89
all 9272
imp 9273 89
imp 9274 89
imp 302 9275
imp 9276 89
imp 1803 9277
= 479 318
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
imp 317 9283
imp 9284 89
imp 1805 9285
imp 9286 89
imp 9278 9287
imp 9288 89
imp 8312 9289
imp 2445 9290
all 9291
all 9292
= 127 9202
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
imp 9201 9298
imp 9299 89
imp 9300 89
imp 9293 9301
imp 9302 89
imp 9303 89
imp 9270 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
spec 9244 5 1739
spec 9307 1 1739
= 246 8880
imp 9312 89
all 9313
imp 9314 89
+ 8885 0
= 142 9316
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
imp 9315 9321
imp 9322 89
= 246 899
imp 9324 89
all 9325
imp 9326 89
= 246 1115
imp 9328 89
all 9329
imp 9330 89
* 51 142
s 9332
= 7 9333
imp 9334 89
all 9335
imp 9336 89
* 1 9333
+ 9338 5
= 479 9339
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
imp 9337 9344
imp 9345 89
imp 9346 8876
imp 9331 9347
spec 9148 0 1739
spec 9348 0 9349
spec 350 479 1739
mp 9327 9350 9351
mp 9323 9352 1739
mp 261 1739 9353
= 5 629
imp 9355 89
* 296 479
s 9357
= 295 9358
imp 9359 89
all 9360
imp 9361 89
* 1 9358
+ 9363 6
= 281 9364
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
imp 9362 9369
imp 9370 89
+ 296 1
= 9372 2484
imp 9373 89
all 9374
imp 9375 89
= 941 2441
imp 9377 89
all 9378
imp 9379 89
* 940 281
s 9381
= 7 9382
imp 9383 89
all 9384
imp 9385 89
* 1 9382
+ 9387 5
= 629 9388
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
imp 9386 9393
imp 9394 89
* 940 142
s 9396
= 7 9397
imp 9398 89
all 9399
imp 9400 89
* 1 9397
+ 9402 5
= 479 9403
imp 9404 89
all 9405
imp 9406 89
imp 9407 89
imp 9401 9408
imp 9409 89
imp 9395 9410
imp 9380 9411
imp 809 9145
imp 2516 9413
all 9414
spec 9415 6 1739
spec 9412 208 9416
= 941 6
imp 9418 89
all 9419
imp 9420 89
imp 4290 9421
spec 190 6 1739
spec 9422 629 9423
mp 7774 9424 1739
mp 9376 9417 9425
imp 1752 9371
= 7 9358
imp 9428 89
all 9429
imp 9430 89
+ 9363 5
= 281 9432
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
imp 9431 9437
imp 9438 89
imp 1754 9439
imp 9440 89
imp 9427 9441
* 413 281
s 9443
= 7 9444
imp 9445 89
all 9446
imp 9447 89
* 1 9444
+ 9449 5
= 629 9450
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
imp 9448 9455
imp 9456 89
imp 1801 1066
all 9458
= 295 9382
imp 9460 89
all 9461
imp 9462 89
+ 9387 6
= 629 9464
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
imp 9463 9469
imp 9470 89
imp 9459 9471
imp 9459 89
imp 9473 9395
imp 9474 89
imp 9472 9475
imp 9476 89
imp 9457 9477
imp 5032 9478
* 296 629
s 9480
= 295 9481
imp 9482 89
all 9483
imp 9484 89
* 1 9481
+ 9486 6
= 800 9487
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
imp 9485 9492
imp 9493 89
imp 1848 9494
= 7 9481
imp 9496 89
all 9497
imp 9498 89
+ 9486 5
= 800 9500
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
imp 9499 9505
imp 9506 89
imp 1850 9507
imp 9508 89
imp 9495 9509
imp 9510 89
imp 809 9511
imp 2480 9512
all 9513
spec 9514 5 1739
spec 9479 1 9515
mp 7774 9516 1739
all 9415
imp 2610 843
all 9519
all 9520
= 775 2441
imp 9522 89
all 9523
imp 9524 89
imp 734 9457
imp 9525 9526
imp 9521 9527
s 1707
= 184 9529
imp 9530 89
all 9531
imp 9532 89
* 183 833
s 9534
= 7 9535
imp 9536 89
all 9537
imp 9538 89
* 1 9535
+ 9540 5
= 1652 9541
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
imp 9539 9546
imp 9547 89
imp 9548 809
imp 9533 9549
all 9550
all 9551
imp 9145 809
imp 2516 9553
imp 9552 9554
all 9555
* 183 1652
s 9557
= 7 9558
imp 9559 89
all 9560
imp 9561 89
* 1 9558
+ 9563 5
= 1658 9564
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
imp 9562 9569
imp 9570 89
imp 9571 842
imp 622 9572
all 9573
all 9574
imp 638 842
imp 850 9576
imp 9575 9577
all 9578
all 9579
* 183 1658
s 9581
= 7 9582
imp 9583 89
all 9584
imp 9585 89
* 1 9582
+ 9587 5
= 1707 9588
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
imp 9586 9593
imp 9594 89
= 1652 631
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
imp 628 9600
imp 9601 89
imp 9595 9602
imp 622 9603
all 9604
all 9605
= 800 753
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
imp 751 9611
imp 9612 89
imp 9613 9548
imp 850 9614
imp 9606 9615
all 9616
all 9617
all 9618
* 183 1707
s 9620
= 7 9621
imp 9622 89
all 9623
imp 9624 89
* 1 9621
+ 9626 5
= 2076 9627
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
imp 9625 9632
imp 9633 89
imp 9634 638
imp 622 9635
all 9636
all 9637
imp 857 9571
imp 850 9639
imp 9638 9640
all 9641
all 9642
all 9643
all 9644
= 2162 835
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
imp 832 9650
imp 9651 89
imp 9652 638
imp 622 9653
all 9654
all 9655
= 1707 631
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
imp 628 9661
imp 9662 89
imp 857 9663
imp 850 9664
imp 9656 9665
all 9666
all 9667
all 9668
all 9669
all 9670
spec 866 479 1739
spec 9671 142 9672
spec 9645 127 9673
spec 9619 17 9674
spec 9580 1115 9675
spec 9556 5 9676
spec 9528 1 9677
mp 9518 9678 1739
mp 7628 9679 1739
mp 280 9680 1739
mp 9145 9517 9681
mp 9427 1739 1739
intro 9683
intro 9684
mp 9442 9682 9685
intro 9686
dne 9687
mp 1752 9688 1739
mp 9371 9426 9689
intro 9690
mp 1753 1739 9691
spec 9412 1 9416
mp 9376 9693 9425
mp 9440 1739 1739
intro 9695
intro 9696
mp 9442 9682 9697
intro 9698
dne 9699
mp 1754 9700 1739
mp 9439 9694 9701
intro 9702
mp 1755 9692 9703
intro 9704
intro 9705
= 25 800
imp 9707 89
all 9708
imp 9709 89
imp 1455 4290
imp 136 9711
spec 225 5 1739
spec 9712 629 9713
= 775 6
imp 9715 89
all 9716
imp 9717 89
imp 9718 136
spec 382 5 1739
spec 9719 629 9720
mp 7628 9721 1739
mp 9710 9714 9722
mp 9356 9723 1739
mp 7774 9706 9724
mp 1758 1739 9725
intro 9726
imp 1801 1177
all 9728
* 294 142
s 9730
= 9372 9731
imp 9732 89
all 9733
imp 9734 89
* 1 9731
+ 9736 183
= 479 9737
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
imp 9735 9742
imp 9743 89
imp 9729 9744
imp 9729 89
= 184 9731
imp 9747 89
all 9748
imp 9749 89
+ 9736 17
= 479 9751
imp 9752 89
all 9753
imp 9754 89
imp 9755 89
imp 9750 9756
imp 9757 89
imp 9746 9758
imp 9759 89
imp 9745 9760
imp 9761 89
subst 1242 5 629 1739 3897
imp 1750 290
imp 1801 9764
all 9765
* 2614 142
s 9767
= 295 9768
imp 9769 89
all 9770
imp 9771 89
* 1 9768
+ 9773 6
= 479 9774
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
imp 9772 9779
imp 9780 89
imp 9766 9781
imp 9766 89
= 7 9768
imp 9784 89
all 9785
imp 9786 89
+ 9773 5
= 479 9788
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
imp 9787 9793
imp 9794 89
imp 9783 9795
imp 9796 89
imp 9782 9797
imp 9798 89
* 2484 127
s 9800
= 7 9801
imp 9802 89
all 9803
imp 9804 89
* 1 9801
+ 9806 5
= 142 9807
imp 9808 89
all 9809
imp 9810 89
imp 9811 89
imp 9805 9812
imp 9813 89
= 5324 9801
imp 9815 89
all 9816
imp 9817 89
+ 9806 629
= 142 9819
imp 9820 89
all 9821
imp 9822 89
imp 9823 89
imp 9818 9824
imp 9825 89
+ 2484 1
* 2441 142
s 9828
= 9827 9829
imp 9830 89
all 9831
imp 9832 89
* 1 9829
+ 9834 800
= 479 9835
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
imp 9833 9840
imp 9841 89
= 7 9829
imp 9843 89
all 9844
imp 9845 89
+ 9834 5
= 479 9847
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
imp 9846 9852
imp 9853 89
imp 9854 5357
imp 9842 9855
* 2512 479
s 9857
= 184 9858
imp 9859 89
all 9860
imp 9861 89
* 1 9858
+ 9863 17
= 281 9864
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
imp 9862 9869
imp 9870 89
= 7 9858
imp 9872 89
all 9873
imp 9874 89
+ 9863 5
= 281 9876
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
imp 9875 9881
imp 9882 89
imp 9883 119
imp 9871 9884
all 9885
= 184 9444
imp 9887 89
all 9888
imp 9889 89
+ 9449 17
= 629 9891
imp 9892 89
all 9893
imp 9894 89
imp 9895 89
imp 9890 9896
imp 9897 89
imp 9457 119
imp 9898 9899
all 9900
all 9901
= 800 573
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
imp 571 9907
imp 9908 89
= 800 727
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
imp 726 9914
imp 9915 89
imp 9916 119
imp 9909 9917
all 9918
all 9919
all 9920
spec 740 127 1739
spec 9921 17 9922
spec 9902 629 9923
spec 9886 281 9924
spec 9856 1 9925
* 2484 479
s 9927
= 5324 9928
imp 9929 89
all 9930
imp 9931 89
* 1 9928
+ 9933 629
= 281 9934
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
imp 9932 9939
imp 9940 89
= 9827 2484
imp 9942 89
all 9943
imp 9944 89
+ 2441 1
= 9946 2441
imp 9947 89
all 9948
imp 9949 89
* 2441 281
s 9951
= 7 9952
imp 9953 89
all 9954
imp 9955 89
* 1 9952
+ 9957 5
= 629 9958
imp 9959 89
all 9960
imp 9961 89
imp 9962 89
imp 9956 9963
imp 9964 89
imp 9965 9854
imp 9950 9966
spec 9415 629 1739
spec 9967 281 9968
spec 107 1115 1739
mp 9945 9969 9970
mp 9941 9971 1739
mp 9826 9926 9972
= 184 536
imp 9974 89
all 9975
imp 9976 89
* 1 536
+ 9978 17
= 479 9979
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
imp 9977 9984
imp 9985 89
subst 9986 5 629 1739 1739
mp 9814 9973 9987
subst 9799 281 1 9988 1739
subst 9762 629 5 9763 9989
mp 1758 1739 9990
intro 9991
mp 9356 9727 9992
intro 9993
dne 9994
intro 9995
intro 9996
gen 9997
gen 9998
mp 7631 1739 9999
mp 9120 10000 1739
intro 10001
mp 9123 9354 10002
intro 10003
mp 9126 9311 10004
intro 10005
mp 9309 9310 10006
intro 10007
intro 10008
mp 9247 1739 7511
mp 2550 1739 1739
intro 10011
dne 10012
intro 10013
mp 9260 10010 10014
intro 10015
mp 9263 10009 10016
intro 10017
mp 9149 1739 1739
intro 10019
intro 10020
mp 9151 1739 10021
intro 10022
dne 10023
mp 9149 10018 10024
intro 10025
mp 9120 1739 1739
intro 10027
intro 10028
mp 9151 1739 10029
intro 10030
dne 10031
mp 9120 10026 10032
intro 10033
mp 9152 10034 1739
mp 9246 1739 10035
intro 10036
gen 10037
mp 9154 1739 10038
intro 10039
dne 10040
mp 9221 1739 10041
intro 10042
gen 10043
mp 9157 9196 10044
intro 10045
dne 10046
intro 10047
mp 789 1739 1739
intro 10049
intro 10050
mp 885 1739 10051
intro 10052
dne 10053
mp 789 10048 10054
intro 10055
mp 883 1739 1739
intro 10057
intro 10058
mp 885 1739 10059
intro 10060
dne 10061
mp 883 10056 10062
intro 10063
mp 886 1739 1739
intro 10065
intro 10066
mp 888 1739 10067
intro 10068
dne 10069
mp 886 10064 10070
intro 10071
mp 888 1739 8828
intro 10073
dne 10074
mp 261 10072 10075
intro 10076
mp 889 10077 1739
mp 9132 1739 10078
intro 10079
gen 10080
mp 891 1739 10081
intro 10082
dne 10083
mp 7624 1739 10084
intro 10085
gen 10086
mp 894 1739 10087
intro 10088
dne 10089
intro 10090
intro 10091
gen 10092
gen 10093
gen 10094
mp 970 9107 10095
intro 10096
imp 9259 89
imp 7631 10098
imp 10099 89
imp 10100 89
imp 261 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 9259 9150
imp 10110 89
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
all 10115
spec 9170 17 9195
= 2020 2451
imp 10118 89
all 10119
imp 10120 89
+ 2456 281
= 17 10122
imp 10123 89
all 10124
imp 10125 89
imp 10126 89
imp 10121 10127
imp 10128 89
imp 10129 89
imp 2448 10130
imp 10131 89
imp 10132 89
imp 261 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
= 5324 2522
imp 10142 89
all 10143
imp 10144 89
+ 2527 629
= 17 10146
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
imp 10145 10151
imp 10152 89
imp 10153 89
imp 2519 10154
imp 10155 89
imp 10156 89
imp 261 10157
imp 10158 89
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
= 127 10122
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
imp 10121 10170
imp 10171 89
imp 10172 89
imp 9293 10173
imp 10174 89
imp 10175 89
imp 9270 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
spec 10163 5 1739
spec 10179 1 1739
mp 9259 10000 1739
intro 10184
mp 10100 9354 10185
intro 10186
mp 10103 10183 10187
intro 10188
mp 10181 10182 10189
intro 10190
intro 10191
mp 9247 1739 10014
mp 9260 10193 7511
intro 10194
mp 9263 10192 10195
intro 10196
mp 10110 1739 10021
intro 10198
dne 10199
mp 9149 10197 10200
intro 10201
mp 9259 1739 1739
intro 10203
intro 10204
mp 10110 1739 10205
intro 10206
dne 10207
mp 9259 10202 10208
intro 10209
mp 10111 10210 1739
mp 10165 1739 10211
intro 10212
gen 10213
mp 10113 1739 10214
intro 10215
dne 10216
mp 10141 1739 10217
intro 10218
gen 10219
mp 10116 10117 10220
intro 10221
dne 10222
intro 10223
mp 789 10224 10054
intro 10225
mp 883 10226 10062
intro 10227
mp 886 10228 10070
intro 10229
mp 261 10230 10075
intro 10231
mp 889 10232 1739
mp 10109 1739 10233
intro 10234
gen 10235
mp 891 1739 10236
intro 10237
dne 10238
mp 7895 1739 10239
intro 10240
gen 10241
mp 894 1739 10242
intro 10243
dne 10244
intro 10245
intro 10246
gen 10247
gen 10248
gen 10249
mp 939 10097 10250
intro 10251
* 413 629
s 10253
= 7 10254
imp 10255 89
all 10256
imp 10257 89
* 1 10254
+ 10259 5
= 800 10260
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
imp 10258 10265
imp 10266 89
imp 10267 89
all 10268
imp 842 89
all 10270
imp 10271 89
= 1652 273
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
imp 271 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
all 10282
spec 450 281 1739
spec 10283 479 10284
spec 10272 5 10285
= 184 10254
imp 10287 89
all 10288
imp 10289 89
+ 10259 17
= 800 10291
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
imp 10290 10296
imp 10297 89
* 671 800
s 10299
= 7 10300
imp 10301 89
all 10302
imp 10303 89
* 1 10300
+ 10305 5
= 833 10306
imp 10307 89
all 10308
imp 10309 89
imp 10310 89
imp 10304 10311
imp 10312 89
* 671 281
s 10314
= 184 10315
imp 10316 89
all 10317
imp 10318 89
* 1 10315
+ 10320 17
= 629 10321
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
imp 10319 10326
imp 10327 89
= 7 10315
imp 10329 89
all 10330
imp 10331 89
+ 10320 5
= 629 10333
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
imp 10332 10338
imp 10339 89
imp 10340 119
imp 10328 10341
* 673 629
s 10343
= 184 10344
imp 10345 89
all 10346
imp 10347 89
* 1 10344
+ 10349 17
= 800 10350
imp 10351 89
all 10352
imp 10353 89
imp 10354 89
imp 10348 10355
imp 10356 89
= 7 10344
imp 10358 89
all 10359
imp 10360 89
+ 10349 5
= 800 10362
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
imp 10361 10367
imp 10368 89
imp 10369 119
imp 10357 10370
all 10371
* 413 800
s 10373
= 184 10374
imp 10375 89
all 10376
imp 10377 89
* 1 10374
+ 10379 17
= 833 10380
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
imp 10378 10385
imp 10386 89
= 7 10374
imp 10388 89
all 10389
imp 10390 89
+ 10379 5
= 833 10392
imp 10393 89
all 10394
imp 10395 89
imp 10396 89
imp 10391 10397
imp 10398 89
imp 10399 119
imp 10387 10400
all 10401
all 10402
= 1652 573
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
imp 571 10408
imp 10409 89
= 1652 727
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
imp 726 10415
imp 10416 89
imp 10417 119
imp 10410 10418
all 10419
all 10420
all 10421
spec 740 479 1739
spec 10422 142 10423
spec 10403 17 10424
spec 10372 1 10425
spec 10342 5 10426
= 775 142
imp 10428 89
all 10429
imp 10430 89
= 672 479
imp 10432 89
all 10433
imp 10434 89
imp 10313 10340
imp 10435 10436
imp 793 9549
all 10438
spec 10439 17 1739
spec 10437 1 10440
mp 10431 10441 1739
mp 10267 10442 1739
mp 8465 10427 10443
mp 8673 10444 1739
subst 10313 1 5 10445 1739
mp 10298 1739 10446
intro 10447
gen 10448
mp 10269 10286 10449
intro 10450
dne 10451
intro 10452
intro 10453
intro 10454
gen 10455
gen 10456
gen 10457
gen 10458
gen 10459
gen 10460
gen 10461
mp 867 10252 10462
intro 10463
imp 478 398
imp 359 10465
all 10466
+ 479 17
+ 10468 1
= 10469 5
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
imp 10467 10474
imp 10475 89
imp 10476 89
imp 359 10477
imp 10478 89
imp 10479 89
all 10480
+ 281 127
+ 10482 1
= 10483 5
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
imp 401 10488
imp 10489 89
imp 10490 89
imp 359 10491
imp 10492 89
imp 10493 89
all 10494
imp 10495 89
spec 411 128 1739
spec 10496 5 10497
imp 842 280
imp 1022 10499
all 10500
all 10501
imp 10502 89
imp 1096 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
all 10509
imp 10510 89
imp 809 760
imp 793 10512
all 10513
all 10514
imp 10515 89
all 10516
= 8 479
imp 10518 89
all 10519
imp 10520 89
imp 10521 398
imp 359 10522
all 10523
imp 842 760
imp 1022 10525
all 10526
all 10527
imp 10528 89
all 10529
imp 10530 89
imp 5224 10531
imp 10524 10532
imp 359 10533
= 6646 5
imp 10535 89
all 10536
imp 10537 89
imp 9548 760
imp 622 10539
all 10540
all 10541
imp 10542 89
all 10543
imp 10544 89
imp 10538 10545
imp 401 10546
imp 359 10547
all 10548
= 1658 631
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
imp 628 10554
imp 10555 89
imp 10556 760
imp 622 10557
all 10558
all 10559
imp 10560 89
all 10561
imp 10562 89
imp 8544 10563
imp 401 10564
imp 359 10565
all 10566
all 10567
spec 773 142 1739
spec 10568 127 10569
spec 10549 17 10570
spec 10534 1 10571
mp 359 10572 1739
mp 10467 10573 1739
= 5215 10468
imp 10575 89
all 10576
imp 10577 89
= 5220 10482
imp 10579 89
all 10580
imp 10581 89
imp 10487 5224
imp 10582 10583
= 6646 17
imp 10585 89
all 10586
imp 10587 89
imp 123 10538
imp 10588 10589
all 10590
spec 140 142 1739
spec 10591 6793 10592
spec 10584 1 10593
= 6793 6793
spec 10576 5 1739
refl 6793
law 10597
mp 10595 10596 10598
intro 10599
mp 10578 10594 10600
mp 10473 10601 1739
mp 7017 10574 10602
= 2094 7779
imp 10604 89
all 10605
imp 10606 89
+ 7784 479
= 17 10608
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
imp 10607 10613
imp 10614 89
imp 9548 280
imp 7774 10616
all 10617
all 10618
imp 10619 89
imp 10615 10620
imp 10621 89
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
all 10626
imp 10627 89
* 673 127
s 10629
= 672 10630
imp 10631 89
all 10632
imp 10633 89
* 1 10630
+ 10635 142
= 5 10636
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
imp 10634 10641
imp 10642 89
= 142 9138
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
imp 9136 10648
imp 10649 89
= 127 9138
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
imp 9136 10655
imp 10656 89
imp 10650 10657
imp 1022 10658
all 10659
all 10660
imp 10661 89
imp 10643 10662
imp 10663 89
imp 10664 89
all 10665
imp 10521 289
imp 359 10667
all 10668
imp 5228 608
imp 359 10670
all 10671
* 899 142
s 10673
= 184 10674
imp 10675 89
all 10676
imp 10677 89
* 1 10674
+ 10679 17
= 5 10680
imp 10681 89
all 10682
imp 10683 89
imp 10684 89
imp 10678 10685
imp 10686 89
= 479 631
imp 10688 89
all 10689
imp 10690 89
imp 10691 89
imp 628 10692
imp 10693 89
imp 10694 645
imp 7774 10695
all 10696
all 10697
imp 10698 89
imp 10687 10699
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
imp 394 10704
imp 10672 10705
imp 604 10706
imp 394 483
imp 359 10708
all 10709
= 5 8666
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
imp 8665 10715
imp 10716 89
= 281 802
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
imp 799 10722
imp 10723 89
= 127 802
imp 10725 89
all 10726
imp 10727 89
imp 10728 89
imp 799 10729
imp 10730 89
imp 10724 10731
imp 622 10732
all 10733
all 10734
imp 10735 89
imp 10717 10736
imp 10737 89
imp 10738 89
all 10739
imp 10740 89
imp 478 10741
imp 10710 10742
imp 474 10743
all 10744
spec 661 1 1739
spec 660 5 10746
spec 10745 127 10747
spec 10707 17 10748
mp 355 10749 1739
mp 10669 10750 1739
= 10483 17
imp 10752 89
all 10753
imp 10754 89
= 128 10482
imp 10756 89
all 10757
imp 10758 89
+ 629 142
= 143 10760
imp 10761 89
all 10762
imp 10763 89
+ 10760 1
= 10765 5
imp 10766 89
all 10767
imp 10768 89
imp 10769 745
imp 10764 10770
imp 123 7017
imp 6945 10772
all 10773
spec 140 17 1739
spec 10774 10468 10775
spec 10771 5 10776
+ 17 479
= 10778 10468
spec 10757 479 1739
spec 6446 479 6447
mp 10779 10780 10781
intro 10782
mp 10759 10777 10783
mp 10755 10784 1739
mp 132 10751 10785
= 2020 1815
imp 10787 89
all 10788
imp 10789 89
+ 1820 281
= 17 10791
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
imp 10790 10796
imp 10797 89
imp 9571 280
imp 1797 10799
all 10800
all 10801
imp 10802 89
imp 10798 10803
imp 10804 89
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
all 10809
imp 10810 89
spec 10809 1 1739
imp 842 10657
imp 1022 10813
all 10814
all 10815
imp 10816 89
imp 10643 10817
imp 10818 89
spec 10623 17 1739
mp 10643 1739 1739
= 479 9450
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
imp 9448 10826
imp 10827 89
= 142 9450
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
imp 9448 10833
imp 10834 89
imp 10828 10835
imp 5007 10836
= 479 802
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
imp 799 10842
imp 10843 89
imp 10724 10844
imp 1797 10845
all 10846
spec 10847 5 1739
spec 10837 1 10848
mp 1022 10849 1739
* 413 833
s 10851
= 7 10852
imp 10853 89
all 10854
imp 10855 89
* 1 10852
+ 10857 5
= 1652 10858
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
imp 10856 10863
imp 10864 89
imp 10865 10828
imp 5007 10866
imp 9571 10724
imp 1797 10868
all 10869
spec 10870 5 1739
spec 10867 1 10871
mp 1022 10872 1739
mp 842 10873 1739
mp 10650 10850 10874
intro 10875
intro 10876
gen 10877
gen 10878
mp 10816 10821 10879
intro 10880
mp 10819 10820 10881
intro 10882
mp 10625 10812 10883
intro 10884
intro 10885
mp 10661 1739 1739
intro 10887
intro 10888
mp 10663 1739 10889
intro 10890
dne 10891
mp 10661 10886 10892
intro 10893
intro 10821
intro 10895
mp 10663 1739 10896
intro 10897
dne 10898
mp 10643 10894 10899
intro 10900
mp 10664 10901 1739
mp 10811 1739 10902
intro 10903
gen 10904
mp 10666 10786 10905
intro 10906
dne 10907
mp 10628 1739 10908
intro 10909
gen 10910
mp 10517 10603 10911
intro 10912
dne 10913
intro 10914
mp 10473 1739 1739
intro 10916
intro 10917
mp 10475 1739 10918
intro 10919
dne 10920
mp 10473 10915 10921
intro 10922
mp 10467 1739 1739
intro 10924
intro 10925
mp 10475 1739 10926
intro 10927
dne 10928
mp 10467 10923 10929
intro 10930
mp 10476 1739 1739
intro 10932
intro 10933
mp 10478 1739 10934
intro 10935
dne 10936
mp 10476 10931 10937
intro 10938
mp 359 1739 1739
intro 10940
intro 10941
mp 10478 1739 10942
intro 10943
dne 10944
mp 359 10939 10945
intro 10946
mp 10479 10947 1739
mp 10511 1739 10948
intro 10949
gen 10950
mp 10481 10498 10951
intro 10952
dne 10953
gen 10954
gen 10955
gen 10956
gen 10957
mp 826 10464 10958
intro 10959
imp 809 10657
imp 1497 10961
all 10962
all 10963
imp 10964 89
all 10965
imp 10966 89
imp 394 10967
all 10968
spec 10968 5 1739
mp 4155 10970 4181
intro 10971
= 184 671
imp 10973 89
all 10974
imp 10975 89
imp 10976 10961
all 10977
all 10978
imp 10979 89
all 10980
imp 10981 89
imp 534 10982
imp 10968 10983
all 10984
= 2 17
imp 10986 89
all 10987
imp 10988 89
imp 265 761
all 10990
all 10991
imp 10992 89
all 10993
imp 10994 89
imp 10989 10995
ind 10968
= 0 273
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
imp 271 11002
imp 11003 89
imp 9145 11004
imp 265 11005
all 11006
all 11007
spec 10993 0 1739
= 184 17
imp 11010 89
all 11011
imp 11012 89
spec 196 5 1739
= 775 0
imp 11015 89
all 11016
imp 11017 89
imp 112 4290
imp 11018 11019
spec 8553 0 8554
spec 11020 5 11021
mp 265 11022 1739
spec 112 5 1739
mp 10989 11023 11024
mp 11013 11014 11025
intro 11026
dne 11027
intro 11028
intro 11029
gen 11030
gen 11031
mp 11008 11009 11032
intro 11033
intro 11034
mp 10996 10997 11035
mp 394 1739 1739
= 184 673
imp 11038 89
all 11039
imp 11040 89
imp 842 645
imp 11041 11042
all 11043
all 11044
imp 11045 89
all 11046
imp 11047 89
imp 9457 89
all 11049
imp 809 89
all 11051
imp 11052 89
= 833 273
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
imp 271 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
all 11063
spec 450 479 1739
spec 11064 142 11065
spec 11053 5 11066
imp 9548 10731
imp 903 11068
all 11069
all 11070
imp 11071 89
all 11072
imp 11073 89
* 671 479
s 11075
= 184 11076
imp 11077 89
all 11078
imp 11079 89
* 1 11076
+ 11081 17
= 5 11082
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
imp 11080 11087
imp 11088 89
imp 10844 10731
imp 793 11090
all 11091
all 11092
imp 11093 89
imp 11089 11094
imp 11095 89
imp 11096 89
all 11097
imp 10521 285
imp 359 11099
all 11100
* 673 281
s 11102
= 184 11103
imp 11104 89
all 11105
imp 11106 89
* 1 11103
+ 11108 17
= 5 11109
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
imp 11107 11114
imp 11115 89
= 281 835
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
imp 832 11121
imp 11122 89
= 127 835
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
imp 832 11128
imp 11129 89
imp 11123 11130
imp 1022 11131
all 11132
all 11133
imp 11134 89
imp 11116 11135
imp 11136 89
imp 11137 89
all 11138
imp 11139 89
imp 10521 11140
imp 11101 11141
imp 4351 11142
imp 394 979
imp 359 11144
all 11145
= 5 10291
imp 11147 89
all 11148
imp 11149 89
imp 11150 89
imp 10290 11151
imp 11152 89
= 629 9541
imp 11154 89
all 11155
imp 11156 89
imp 11157 89
imp 9539 11158
imp 11159 89
= 127 9541
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
imp 9539 11165
imp 11166 89
imp 11160 11167
imp 622 11168
all 11169
all 11170
imp 11171 89
imp 11153 11172
imp 11173 89
imp 11174 89
all 11175
imp 11176 89
imp 5228 11177
imp 11146 11178
imp 4380 11179
all 11180
= 800 631
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
imp 628 11186
imp 11187 89
imp 11188 645
imp 622 11189
all 11190
all 11191
imp 11192 89
imp 618 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
imp 394 11198
imp 611 11199
imp 604 11200
all 11201
all 11202
spec 661 5 1739
spec 11203 127 11204
spec 11181 17 11205
spec 11143 1 11206
mp 474 11207 1739
= 8 629
imp 11209 89
all 11210
imp 11211 89
imp 11212 285
imp 359 11213
spec 11214 1 1739
mp 359 11215 1739
= 143 281
imp 11217 89
all 11218
imp 11219 89
imp 7017 123
imp 4261 11221
spec 140 1 1739
spec 139 127 11223
spec 11222 479 11224
mp 478 11225 1739
mp 11220 11226 1739
mp 5228 11216 11227
intro 11228
intro 11229
gen 11230
mp 486 11208 11231
= 6646 142
imp 11233 89
all 11234
imp 11235 89
imp 8544 123
imp 9710 11237
spec 139 281 11223
spec 11238 127 11239
* 671 629
s 11241
= 7 11242
imp 11243 89
all 11244
imp 11245 89
* 1 11242
+ 11247 5
= 800 11248
imp 11249 89
all 11250
imp 11251 89
imp 11252 89
imp 11246 11253
imp 11254 89
= 8 800
imp 11256 89
all 11257
imp 11258 89
imp 11255 11259
= 8 833
imp 11261 89
all 11262
imp 11263 89
imp 842 11264
all 11265
= 8 1652
imp 11267 89
all 11268
imp 11269 89
imp 10279 11270
all 11271
all 11272
spec 666 281 1739
spec 11273 479 11274
spec 11266 17 11275
spec 11260 1 11276
mp 9457 11277 1739
mp 11212 11240 11278
mp 11236 11279 1739
mp 478 11232 11280
imp 9571 11130
imp 1119 11282
all 11283
all 11284
imp 11285 89
all 11286
imp 11287 89
spec 11286 1 1739
= 5 479
imp 11290 89
= 775 629
imp 11292 89
all 11293
imp 11294 89
= 281 10392
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
imp 10391 11300
imp 11301 89
= 142 10392
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
imp 10391 11307
imp 11308 89
imp 11302 11309
imp 11295 11310
= 479 9541
imp 11312 89
all 11313
imp 11314 89
imp 11315 89
imp 9539 11316
imp 11317 89
imp 11160 11318
imp 7774 11319
all 11320
spec 11321 5 1739
spec 11311 1 11322
mp 793 11323 1739
* 413 1652
s 11325
= 7 11326
imp 11327 89
all 11328
imp 11329 89
* 1 11326
+ 11331 5
= 1658 11332
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
imp 11330 11337
imp 11338 89
imp 11339 11302
imp 11295 11340
imp 9595 11160
imp 7774 11342
all 11343
spec 11344 5 1739
spec 11341 1 11345
mp 793 11346 1739
mp 9548 11347 1739
mp 10844 11324 11348
intro 11349
spec 9712 479 9713
spec 9719 479 9720
mp 903 11352 1739
mp 4266 11351 11353
mp 11291 11354 1739
mp 793 11350 11355
mp 10731 1739 11356
intro 11357
* 6 800
s 11359
= 184 11360
imp 11361 89
all 11362
imp 11363 89
* 1 11360
+ 11365 17
= 142 11366
imp 11367 89
all 11368
imp 11369 89
imp 11370 89
imp 11364 11371
imp 11372 89
subst 1242 5 479 1739 3897
* 899 833
s 11375
= 7 11376
imp 11377 89
all 11378
imp 11379 89
* 1 11376
+ 11381 5
= 1652 11382
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
imp 11380 11387
imp 11388 89
* 1115 800
s 11390
= 7 11391
imp 11392 89
all 11393
imp 11394 89
* 1 11391
+ 11396 5
= 142 11397
imp 11398 89
all 11399
imp 11400 89
imp 11401 89
imp 11395 11402
imp 11403 89
= 672 11376
imp 11405 89
all 11406
imp 11407 89
+ 11381 142
= 1652 11409
imp 11410 89
all 11411
imp 11412 89
imp 11413 89
imp 11408 11414
imp 11415 89
* 1115 1652
s 11417
= 2094 11418
imp 11419 89
all 11420
imp 11421 89
* 1 11418
+ 11423 479
= 1658 11424
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
imp 11422 11429
imp 11430 89
= 7 11418
imp 11432 89
all 11433
imp 11434 89
+ 11423 5
= 1658 11436
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
imp 11435 11441
imp 11442 89
imp 11443 7037
imp 11431 11444
* 2484 1658
s 11446
= 184 11447
imp 11448 89
all 11449
imp 11450 89
* 1 11447
+ 11452 17
= 1707 11453
imp 11454 89
all 11455
imp 11456 89
imp 11457 89
imp 11451 11458
imp 11459 89
= 7 11447
imp 11461 89
all 11462
imp 11463 89
+ 11452 5
= 1707 11465
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
imp 11464 11470
imp 11471 89
imp 11472 119
imp 11460 11473
all 11474
* 413 1707
s 11476
= 184 11477
imp 11478 89
all 11479
imp 11480 89
* 1 11477
+ 11482 17
= 2076 11483
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
imp 11481 11488
imp 11489 89
= 7 11477
imp 11491 89
all 11492
imp 11493 89
+ 11482 5
= 2076 11495
imp 11496 89
all 11497
imp 11498 89
imp 11499 89
imp 11494 11500
imp 11501 89
imp 11502 119
imp 11490 11503
all 11504
all 11505
= 2162 573
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
imp 571 11511
imp 11512 89
= 2162 727
imp 11514 89
all 11515
imp 11516 89
imp 11517 89
imp 726 11518
imp 11519 89
imp 11520 119
imp 11513 11521
all 11522
all 11523
all 11524
spec 740 833 1739
spec 11525 800 11526
spec 11506 479 11527
spec 11475 127 11528
spec 11445 1 11529
mp 11416 11530 1739
mp 11389 11531 1739
subst 11404 127 1 11532 1739
intro 11533
* 6 1652
s 11535
= 184 11536
imp 11537 89
all 11538
imp 11539 89
* 1 11536
+ 11541 17
= 1658 11542
imp 11543 89
all 11544
imp 11545 89
imp 11546 89
imp 11540 11547
imp 11548 89
refl 479
law 11550
subst 4793 479 5 11374 11551
subst 11549 5 479 11552 1739
mp 11389 11534 11553
subst 11373 479 5 11374 11554
mp 10731 1739 11555
intro 11556
mp 11291 11358 11557
intro 11558
dne 11559
intro 11560
intro 11561
gen 11562
gen 11563
mp 11071 11289 11564
intro 11565
intro 11566
mp 11093 1739 1739
intro 11568
intro 11569
mp 11095 1739 11570
intro 11571
dne 11572
mp 11093 11567 11573
intro 11574
mp 11089 1739 1739
intro 11576
intro 11577
mp 11095 1739 11578
intro 11579
dne 11580
mp 11089 11575 11581
intro 11582
mp 11096 11583 1739
mp 11288 1739 11584
intro 11585
gen 11586
mp 11098 11281 11587
intro 11588
dne 11589
mp 11074 1739 11590
intro 11591
gen 11592
mp 11050 11067 11593
intro 11594
dne 11595
mp 11048 1739 11596
intro 11597
gen 11598
mp 10966 11037 11599
intro 11600
dne 11601
intro 11602
= 25 183
imp 11604 89
all 11605
imp 11606 89
imp 201 123
imp 11607 11608
spec 139 208 11223
spec 11609 17 11610
spec 117 1 1739
mp 117 11611 11612
mp 534 11613 1739
mp 394 11603 11614
intro 11615
intro 11616
gen 11617
mp 10985 11036 11618
mp 10969 10972 11619
intro 11620
intro 11621
intro 11622
gen 11623
gen 11624
gen 11625
gen 11626
mp 774 10960 11627
intro 11628
+ 581 5
= 11630 479
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
imp 726 11635
imp 11636 89
+ 581 17
= 11638 479
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
imp 571 11643
imp 11644 89
= 775 11076
imp 11646 89
all 11647
imp 11648 89
* 11076 1
+ 11650 127
= 11651 281
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
imp 11649 11656
imp 11657 89
= 7 11076
imp 11659 89
all 11660
imp 11661 89
+ 11650 5
= 11663 281
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
imp 11662 11668
imp 11669 89
imp 11670 1454
imp 11658 11671
* 11103 1
+ 11673 17
= 11674 629
imp 11675 89
all 11676
imp 11677 89
imp 11678 89
imp 11107 11679
imp 11680 89
= 7 11103
imp 11682 89
all 11683
imp 11684 89
+ 11673 5
= 11686 629
imp 11687 89
all 11688
imp 11689 89
imp 11690 89
imp 11685 11691
imp 11692 89
imp 11693 119
imp 11681 11694
all 11695
= 697 800
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
imp 696 11701
imp 11702 89
= 419 800
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
imp 417 11708
imp 11709 89
imp 11710 119
imp 11703 11711
all 11712
all 11713
spec 716 142 1739
spec 11714 266 11715
spec 11696 5 11716
spec 11672 1 11717
+ 11081 5
= 281 11719
imp 11720 89
all 11721
imp 11722 89
imp 11723 89
imp 11662 11724
imp 11725 89
imp 11726 11670
* 624 1
+ 11728 5
= 11729 629
imp 11730 89
all 11731
imp 11732 89
imp 11733 89
imp 628 11734
imp 11735 89
imp 638 11736
all 11737
= 800 273
imp 11739 89
all 11740
imp 11741 89
imp 11742 89
imp 271 11743
imp 11744 89
= 433 800
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
imp 271 11750
imp 11751 89
imp 11745 11752
all 11753
all 11754
spec 721 142 1739
spec 11755 127 11756
spec 11738 17 11757
spec 11727 5 11758
mp 580 11759 1739
mp 11645 11718 11760
spec 11727 1 11758
mp 734 11762 1739
mp 11637 11761 11763
intro 11764
intro 11765
gen 11766
gen 11767
gen 11768
gen 11769
gen 11770
mp 741 11629 11771
intro 11772
mp 271 1739 1739
intro 11774
intro 11775
mp 279 1739 11776
intro 11777
dne 11778
mp 271 1739 11779
mp 277 1739 1739
intro 11781
intro 11782
mp 279 1739 11783
intro 11784
dne 11785
spec 11640 1 1739
* 539 5
+ 11788 17
= 11789 1
subst 4766 142 273 1739 5360
= 11789 42
= 581 572
spec 66 267 1739
spec 11793 1 11794
refl 433
law 11796
subst 11792 432 272 11795 11797
subst 11790 273 142 11791 11798
mp 434 11787 11799
intro 11800
mp 11642 1739 11801
intro 11802
gen 11803
mp 276 11786 11804
intro 11805
dne 11806
mp 437 11780 11807
intro 11808
intro 11809
gen 11810
gen 11811
gen 11812
gen 11813
mp 722 11773 11814
intro 11815
imp 683 89
all 11817
+ 678 17
= 679 11819
= 5346 1996
= 142 127
imp 11821 11822
spec 5352 17 5353
spec 11823 678 11824
+ 8289 142
= 11826 1
= 281 1
* 673 1
+ 11829 127
+ 8289 127
= 11830 11831
imp 394 1454
imp 136 11833
spec 229 5 1739
spec 11834 1 11835
= 775 673
imp 11837 89
all 11838
imp 11839 89
= 672 899
imp 11841 89
all 11842
imp 11843 89
+ 1039 127
= 11845 281
+ 11829 142
= 11847 281
imp 11848 219
imp 11846 11849
imp 11844 11850
= 2094 1115
imp 11852 89
all 11853
imp 11854 89
+ 7778 142
= 11856 629
* 899 1
+ 11858 479
= 11859 629
imp 11860 219
imp 11857 11861
imp 11855 11862
all 11863
= 2020 2484
imp 11865 89
all 11866
imp 11867 89
+ 1814 479
= 11869 800
* 1115 1
+ 11871 17
= 11872 800
imp 11873 219
imp 11870 11874
imp 11868 11875
all 11876
all 11877
= 672 2441
imp 11879 89
all 11880
imp 11881 89
+ 2485 127
= 11883 833
* 2484 1
+ 11885 17
= 11886 833
imp 11887 219
imp 11884 11888
imp 11882 11889
all 11890
all 11891
all 11892
all 5280
spec 691 479 1739
spec 11894 142 11895
spec 11893 17 11896
spec 11878 127 11897
spec 11864 1 11898
spec 11851 5 11899
mp 11840 11900 1739
mp 683 11901 1739
mp 680 11902 1739
mp 123 11836 11903
= 2094 899
imp 11905 89
all 11906
imp 11907 89
= 11826 281
= 11830 281
imp 11910 394
imp 11909 11911
imp 11908 11912
= 2020 1115
imp 11914 89
all 11915
imp 11916 89
+ 7778 479
= 11918 629
+ 11858 142
= 11920 629
imp 11921 219
imp 11919 11922
imp 11917 11923
all 11924
= 5324 2484
imp 11926 89
all 11927
imp 11928 89
+ 1814 281
= 11930 800
imp 11931 11874
imp 11929 11932
all 11933
all 11934
spec 11893 127 11896
spec 11935 17 11936
spec 11925 5 11937
spec 11913 1 11938
mp 677 11939 1739
mp 680 11940 1739
mp 683 11941 1739
mp 219 11904 11942
subst 1242 5 1 11943 3897
subst 1153 1 5 11944 5524
refl 11819
law 11946
subst 11832 5 1 11945 11947
= 1 11845
refl 682
law 11950
subst 11949 682 479 1739 11951
subst 11828 682 11819 11948 11952
subst 11827 479 11819 11953 1739
mp 11820 11825 11954
mp 8116 1739 11955
intro 11956
gen 11957
mp 11818 1739 11958
intro 11959
dne 11960
mp 37 1739 11961
intro 11962
gen 11963
mp 700 1739 11964
intro 11965
dne 11966
intro 11967
mp 708 1739 1739
intro 11969
intro 11970
mp 710 1739 11971
intro 11972
dne 11973
mp 708 11968 11974
intro 11975
mp 417 1739 1739
intro 11977
intro 11978
mp 710 1739 11979
intro 11980
dne 11981
mp 417 11976 11982
intro 11983
mp 711 11984 1739
intro 11985
mp 701 1739 1739
intro 11987
intro 11988
mp 703 1739 11989
intro 11990
dne 11991
mp 701 11986 11992
intro 11993
intro 7459
intro 11995
mp 703 1739 11996
intro 11997
dne 11998
mp 696 11994 11999
intro 12000
mp 704 12001 1739
intro 12002
intro 12003
gen 12004
gen 12005
gen 12006
gen 12007
mp 717 11816 12008
intro 12009
s 11826
+ 12011 1
= 12012 11826
imp 12013 89
all 12014
imp 12015 89
spec 196 679 1739
+ 11845 1
= 12018 11826
imp 12019 89
all 12020
imp 12021 89
= 12012 11845
imp 12023 89
all 12024
imp 12025 89
+ 8727 479
s 12027
+ 12028 1
* 899 17
+ 12030 142
= 12029 12031
imp 12032 89
all 12033
imp 12034 89
+ 12031 1
= 12036 5
imp 12037 89
all 12038
imp 12039 89
= 12029 5
imp 12041 89
all 12042
imp 12043 89
imp 12040 12044
imp 12035 12045
* 1115 142
+ 12047 281
s 12048
+ 12049 1
= 12050 17
imp 12051 89
all 12052
imp 12053 89
= 12050 5
imp 12055 89
all 12056
imp 12057 89
imp 123 12058
imp 12054 12059
all 12060
s 679
spec 140 12062 1739
spec 12061 682 12063
spec 12046 679 12064
+ 8289 673
+ 12066 1
= 12067 11845
imp 12068 89
all 12069
imp 12070 89
= 12012 12066
imp 12072 89
all 12073
imp 12074 89
+ 8727 899
= 12029 12076
imp 12077 89
all 12078
imp 12079 89
+ 12076 1
= 12081 5
imp 12082 89
all 12083
imp 12084 89
imp 12085 12044
imp 12080 12086
+ 678 671
spec 12061 12088 12063
spec 12087 682 12089
+ 8289 671
+ 12091 1
= 12092 12066
imp 12093 89
all 12094
imp 12095 89
= 12012 12091
imp 12097 89
all 12098
imp 12099 89
+ 8727 673
= 12029 12101
imp 12102 89
all 12103
imp 12104 89
+ 12101 1
= 12106 5
imp 12107 89
all 12108
imp 12109 89
imp 12110 12044
imp 12105 12111
+ 678 413
spec 12061 12113 12063
spec 12112 12088 12114
= 12062 12113
= 12011 1
imp 12117 12044
spec 125 12062 1739
spec 12118 12113 12119
= 1 12091
addS 678 127
law 12122
refl 12113
law 12124
subst 12121 12113 12062 12123 12125
mp 12116 12120 12126
mp 12100 12115 12127
+ 8289 1
= 12129 8289
imp 12130 89
all 12131
imp 12132 89
+ 8727 1
= 12134 8727
imp 12135 89
all 12136
imp 12137 89
+ 8727 5
= 12106 12139
imp 12140 89
all 12141
imp 12142 89
imp 5416 12143
imp 12138 12144
+ 12047 1
= 12146 12047
imp 12147 89
all 12148
imp 12149 89
+ 12047 17
+ 12151 1
+ 12047 5
= 12152 12153
imp 12154 89
all 12155
imp 12156 89
imp 123 12157
imp 12150 12158
all 12159
+ 9927 1
= 12161 127
imp 12162 89
all 12163
imp 12164 89
+ 9927 17
+ 12166 1
= 12167 150
imp 12168 89
all 12169
imp 12170 89
imp 123 12171
imp 12165 12172
all 12173
all 12174
spec 159 678 1739
spec 12175 678 12176
spec 12160 413 12177
spec 12145 671 12178
spec 107 678 1739
mp 12133 12179 12180
mp 677 12181 1739
mp 12096 12128 12182
mp 12075 12090 12183
+ 1039 1
= 12185 11845
imp 12186 89
all 12187
imp 12188 89
= 12067 1039
imp 12190 89
all 12191
imp 12192 89
= 12081 12030
imp 12194 89
all 12195
imp 12196 89
+ 12030 1
= 12198 5
imp 12199 89
all 12200
imp 12201 89
imp 12202 12085
imp 12197 12203
+ 12047 1115
+ 12205 1
= 12206 17
imp 12207 89
all 12208
imp 12209 89
= 12206 5
imp 12211 89
all 12212
imp 12213 89
imp 123 12214
imp 12210 12215
all 12216
spec 140 12088 1739
spec 12217 681 12218
spec 12204 682 12219
* 673 183
+ 12221 1
= 12222 1039
imp 12223 89
all 12224
imp 12225 89
= 12067 12221
imp 12227 89
all 12228
imp 12229 89
* 899 413
= 12081 12231
imp 12232 89
all 12233
imp 12234 89
+ 12231 1
= 12236 5
imp 12237 89
all 12238
imp 12239 89
imp 12240 12085
imp 12235 12241
* 671 6
spec 12217 12243 12218
spec 12242 681 12244
= 12088 12243
= 12066 1
imp 12247 12085
spec 125 12088 1739
spec 12248 12243 12249
= 1 12221
mulS 671 5
law 12252
refl 12243
law 12254
subst 12251 12243 12088 12253 12255
mp 12246 12250 12256
mp 12230 12245 12257
= 12236 7778
imp 12259 89
all 12260
imp 12261 89
imp 4290 12262
imp 8726 12263
= 5324 1115
imp 12265 89
all 12266
imp 12267 89
* 1115 17
+ 12269 1
= 12270 1814
imp 12271 89
all 12272
imp 12273 89
imp 123 12274
imp 12268 12275
all 12276
= 9827 127
imp 12278 89
all 12279
imp 12280 89
* 2484 17
+ 12282 1
= 12283 163
imp 12284 89
all 12285
imp 12286 89
imp 123 12287
imp 12281 12288
all 12289
all 12290
spec 172 671 1739
spec 12291 671 12292
spec 12277 6 12293
spec 12264 1 12294
mp 8722 12295 8765
mp 201 12296 1739
mp 12226 12258 12297
mp 12193 12220 12298
= 682 682
spec 12187 17 1739
mp 12300 12301 11951
intro 12302
mp 12189 12299 12303
mp 12071 12184 12304
mp 12026 12065 12305
= 682 679
= 11845 1
imp 12308 12040
spec 125 682 1739
spec 12309 679 12310
= 1 11826
refl 679
law 12313
subst 12312 679 479 1739 12314
subst 12308 479 679 12315 1739
mp 12307 12311 12316
mp 12022 12306 12317
mp 12016 12017 12318
intro 12319
imp 219 89
spec 669 1 1739
spec 668 5 12322
mp 12321 12323 1739
mp 201 12320 12324
intro 12325
dne 12326
intro 12327
intro 12328
intro 12329
gen 12330
gen 12331
gen 12332
gen 12333
gen 12334
gen 12335
mp 692 12010 12336
intro 12337
imp 1153 89
spec 225 1 1739
spec 224 5 12340
mp 219 12341 7168
imp 1454 136
spec 125 5 1739
spec 12343 1 12344
subst 1153 1 5 1739 5524
mp 119 12345 12346
mp 123 1739 12347
intro 12348
mp 12339 12342 12349
intro 12350
gen 12351
gen 12352
mp 670 12338 12353
intro 12354
+ 5 272
= 12356 142
spec 4259 272 1739
* 5 539
+ 17 12359
= 12360 1
spec 2883 272 2884
subst 12361 273 142 11791 12362
mp 12357 12358 12363
intro 12364
mp 4261 1739 12365
intro 12366
gen 12367
mp 276 11786 12368
intro 12369
dne 12370
intro 12371
gen 12372
gen 12373
gen 12374
gen 12375
mp 667 12355 12376
intro 12377
s 5304
* 12379 1
* 11076 17
s 12381
= 12380 12382
imp 12383 89
all 12384
imp 12385 89
imp 1406 12386
all 12387
imp 12388 89
all 12389
imp 219 483
imp 359 12391
all 12392
* 6 281
s 12394
* 12395 1
* 9444 17
s 12397
= 12396 12398
imp 12399 89
all 12400
imp 12401 89
imp 534 12402
all 12403
imp 12404 89
all 12405
imp 12406 89
imp 12393 12407
imp 474 12408
spec 553 17 1739
spec 12409 5 12410
mp 604 12411 1739
mp 611 12412 1739
+ 11081 127
= 5 12414
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
imp 11649 12419
imp 12420 89
imp 809 10731
imp 793 12422
all 12423
all 12424
imp 12425 89
imp 12421 12426
imp 12427 89
imp 12428 89
all 12429
imp 12430 89
s 11788
* 538 479
+ 12433 17
* 12432 12434
+ 479 12435
= 12436 573
imp 12437 89
all 12438
imp 12439 89
imp 12440 89
imp 571 12441
imp 12442 89
* 11103 127
s 12444
* 11102 629
+ 12446 142
* 12445 12447
+ 629 12448
= 12449 631
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
imp 628 12454
imp 12455 89
imp 638 12456
imp 622 12457
all 12458
all 12459
imp 12460 89
imp 12443 12461
imp 12462 89
s 432
* 266 142
+ 12465 5
* 12464 12466
+ 142 12467
spec 12429 12468 1739
= 25 538
imp 12470 89
all 12471
imp 12472 89
imp 136 9718
spec 190 5 1739
spec 12474 266 12475
= 143 538
imp 12477 89
all 12478
imp 12479 89
imp 7017 136
imp 5214 12481
= 143 17
imp 12483 89
all 12484
imp 12485 89
imp 123 745
imp 12486 12487
all 12488
spec 140 5 1739
spec 12489 127 12490
spec 12482 266 12491
mp 4175 12492 1739
+ 9332 1
= 12494 538
imp 12495 89
all 12496
imp 12497 89
= 143 9332
imp 12499 89
all 12500
imp 12501 89
* 51 479
= 5215 12503
imp 12504 89
all 12505
imp 12506 89
+ 12503 1
= 12508 5
imp 12509 89
all 12510
imp 12511 89
imp 12512 7017
imp 12507 12513
= 5220 17
imp 12515 89
all 12516
imp 12517 89
imp 123 5224
imp 12518 12519
all 12520
spec 140 127 1739
spec 12521 8879 12522
spec 12514 266 12523
= 127 8879
spec 7038 8879 7039
= 1 9332
spec 56 127 1739
refl 8879
law 12529
subst 12527 8879 127 12528 12530
mp 12525 12526 12531
mp 12502 12524 12532
= 143 142
imp 12534 89
all 12535
imp 12536 89
= 12508 678
imp 12538 89
all 12539
imp 12540 89
imp 7017 12541
imp 5166 12542
= 246 673
imp 12544 89
all 12545
imp 12546 89
+ 8391 1
= 12548 1039
imp 12549 89
all 12550
imp 12551 89
imp 123 12552
imp 12547 12553
all 12554
= 12548 163
imp 12556 89
all 12557
imp 12558 89
imp 123 12559
imp 604 12560
all 12561
all 12562
spec 172 51 1739
spec 12563 183 12564
spec 12555 127 12565
spec 12543 127 12566
spec 350 17 1739
mp 5162 12567 12568
spec 107 127 1739
mp 12537 12569 12570
mp 12498 12533 12571
mp 12480 12493 12572
mp 12473 12476 12573
mp 571 1739 12574
* 1 12466
+ 12576 142
* 12577 267
+ 12578 5
= 12468 12579
spec 12438 12577 1739
s 581
* 12582 12434
+ 479 12583
* 1 12434
+ 12585 479
* 12586 539
+ 12587 17
= 12584 12588
s 11650
* 11075 281
+ 12591 5
* 12590 12592
+ 281 12593
* 1 12592
+ 12595 281
* 12596 11076
+ 12597 5
= 12594 12598
all 12599
s 11673
* 11102 17
+ 12602 5
* 12601 12603
+ 17 12604
* 1 12603
+ 12606 17
* 12607 11103
+ 12608 5
= 12605 12609
all 12610
all 12611
spec 566 266 1739
spec 12612 142 12613
spec 12600 5 12614
spec 12589 1 12615
mp 12580 12581 12616
intro 12617
mp 12440 12575 12618
intro 12619
mp 12443 1739 12620
= 11728 12448
imp 12622 89
all 12623
imp 12624 89
* 10254 1
= 12626 5
imp 12627 89
all 12628
imp 12629 89
+ 800 5
= 12631 10291
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
imp 10290 12636
imp 12637 89
imp 12630 12638
imp 10298 12639
+ 12591 127
* 12382 12641
= 184 10300
imp 12643 89
all 12644
imp 12645 89
+ 10305 17
= 833 12647
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
imp 12646 12652
imp 12653 89
* 10300 1
= 12655 5
imp 12656 89
all 12657
imp 12658 89
+ 833 5
= 12660 12647
imp 12661 89
all 12662
imp 12663 89
imp 12664 89
imp 12646 12665
imp 12666 89
imp 12659 12667
imp 12654 12668
all 12669
= 184 10852
imp 12671 89
all 12672
imp 12673 89
+ 10857 17
= 1652 12675
imp 12676 89
all 12677
imp 12678 89
imp 12679 89
imp 12674 12680
imp 12681 89
* 10852 1
= 12683 5
imp 12684 89
all 12685
imp 12686 89
+ 1652 5
= 12688 12675
imp 12689 89
all 12690
imp 12691 89
imp 12692 89
imp 12674 12693
imp 12694 89
imp 12687 12695
imp 12682 12696
all 12697
all 12698
= 1658 573
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
imp 571 12704
imp 12705 89
+ 1658 5
= 12707 573
imp 12708 89
all 12709
imp 12710 89
imp 12711 89
imp 571 12712
imp 12713 89
imp 585 12714
imp 12706 12715
all 12716
all 12717
all 12718
spec 599 281 1739
spec 12719 479 12720
spec 12699 5 12721
spec 12670 1 12722
spec 12640 12642 12723
mp 638 12724 1739
= 11728 12445
imp 12726 89
all 12727
imp 12728 89
* 899 629
s 12730
* 12731 142
s 12732
= 12626 12733
imp 12734 89
all 12735
imp 12736 89
* 12733 5
= 12626 12738
imp 12739 89
all 12740
imp 12741 89
imp 12737 12742
= 12655 17
imp 12744 89
all 12745
imp 12746 89
= 12655 69
imp 12748 89
all 12749
imp 12750 89
imp 12747 12751
all 12752
spec 379 12379 1739
spec 12753 12382 12754
spec 12743 12641 12755
* 6 629
s 12757
* 12758 1
= 12759 12733
imp 12760 89
all 12761
imp 12762 89
imp 4753 12763
spec 12764 5 1739
mp 622 12765 1739
mp 12729 12756 12766
mp 12625 12725 12767
intro 12768
intro 12769
gen 12770
gen 12771
mp 12460 12621 12772
intro 12773
mp 12463 12469 12774
intro 12775
mp 12431 1739 12776
intro 12777
gen 12778
mp 12390 12413 12779
intro 12780
dne 12781
intro 12782
intro 12783
intro 12784
gen 12785
gen 12786
gen 12787
gen 12788
mp 662 12378 12789
intro 12790
mp 571 1739 1739
intro 12792
intro 12793
mp 579 1739 12794
intro 12795
dne 12796
mp 571 1739 12797
mp 577 1739 1739
intro 12799
intro 12800
mp 579 1739 12801
intro 12802
dne 12803
+ 281 17
= 12805 12414
imp 12806 89
all 12807
imp 12808 89
= 11650 17
imp 12810 89
all 12811
+ 629 127
+ 11108 142
= 12813 12814
imp 12815 89
all 12816
imp 12817 89
* 8 11076
+ 12819 127
= 12805 12820
spec 12816 8 1739
* 18 11103
+ 12823 142
= 1996 12824
* 5 11076
+ 12826 127
subst 2357 281 12827 1739 2371
* 17 11103
+ 12829 142
+ 12830 1
= 12831 12824
* 11103 5
= 1 12833
refl 11650
law 12835
subst 12834 11650 17 1739 12836
subst 1222 17 11650 12837 2721
+ 12830 12833
= 12839 1
* 1 3708
* 5 3708
* 5 479
+ 12843 127
+ 12842 12844
+ 5 12845
+ 3951 12846
+ 12841 12847
+ 1 12848
= 1 12824
= 12824 1
+ 12842 12843
+ 5 12852
+ 3951 12853
+ 12841 12854
+ 1 12855
+ 12856 127
* 5 3778
* 17 3778
+ 12859 6026
+ 17 12860
+ 6163 12861
+ 12858 12862
+ 5 12863
+ 12864 142
= 12865 1
+ 12855 127
+ 1 12867
+ 12863 142
+ 5 12869
= 12870 8
= 12869 1
+ 12854 127
+ 12841 12873
+ 12862 142
+ 12858 12875
+ 12858 1
= 12876 12877
= 12875 1
+ 12853 127
+ 3951 12880
+ 12861 142
+ 6163 12882
+ 6163 1
= 12883 12884
= 12882 1
+ 12852 127
+ 5 12887
+ 12860 142
+ 17 12889
= 12890 25
+ 12860 1
+ 6026 1
+ 12859 12893
= 12892 12894
* 281 629
* 127 12896
+ 12897 5
+ 12898 1
+ 12897 8
= 12899 12900
all 12901
spec 23 12842 1739
spec 12902 12843 12903
spec 12895 127 12904
refl 12888
law 12906
subst 12891 12887 12845 12905 12907
+ 12861 1
+ 17 12892
= 12909 12910
= 174 2892
all 12912
spec 23 5 1739
spec 12913 12852 12914
spec 12911 127 12915
subst 12886 12888 12846 12908 12916
refl 12881
law 12918
subst 12885 12880 12846 12917 12919
+ 12862 1
+ 6163 12909
= 12921 12922
+ 6165 5
+ 12924 1
+ 6165 8
= 12925 12926
all 12927
spec 23 3951 1739
spec 12928 12853 12929
spec 12923 127 12930
subst 12879 12881 12847 12920 12931
refl 12874
law 12933
subst 12878 12873 12847 12932 12934
+ 12863 1
+ 12858 12921
= 12936 12937
* 17 12896
+ 12939 5
+ 12940 1
+ 12939 8
= 12941 12942
all 12943
spec 23 12841 1739
spec 12944 12854 12945
spec 12938 127 12946
subst 12872 12874 12848 12935 12947
refl 12868
law 12949
subst 12871 12867 12848 12948 12950
+ 12864 1
+ 5 12936
= 12952 12953
spec 22 12855 2949
spec 12954 127 12955
subst 12866 12868 12849 12951 12956
= 12824 5346
= 12823 1
+ 3708 479
+ 51 12960
* 13 12961
+ 3778 281
+ 51 12963
* 2931 12964
= 12965 1
+ 12841 3951
+ 1 12967
+ 12968 12853
+ 12858 6163
+ 5 12970
+ 12971 12861
= 12972 1
+ 12967 12853
+ 1 12974
+ 12970 12861
+ 5 12976
= 12977 8
+ 12970 1
+ 12858 12884
= 12979 12980
spec 12944 3951 12945
spec 12981 12853 12982
refl 12975
law 12984
subst 12978 12974 12855 12983 12985
+ 12971 1
+ 5 12979
= 12987 12988
spec 22 12967 2949
spec 12989 12853 12990
subst 12973 12975 12856 12986 12991
* 1 12961
* 5 12961
+ 12993 12994
* 5 12964
* 17 12964
+ 12996 12997
= 12998 1
+ 12968 12994
+ 12971 12997
= 13001 12987
= 12997 1
* 5 51
* 5 12960
+ 13004 13005
* 17 12963
+ 3474 13007
= 13008 1
+ 5 13005
+ 17 13007
= 13011 25
+ 3778 1
* 17 13013
+ 12859 70
= 13014 13015
* 127 8
+ 163 368
= 13017 13018
all 13019
spec 74 5 1739
spec 13020 3708 13021
spec 13016 479 13022
refl 13010
law 13024
subst 13012 13005 12852 13023 13025
+ 1 13007
= 13008 13027
spec 53 5 1739
refl 13006
law 13030
subst 13028 13004 5 13029 13031
subst 13009 13010 12853 13026 13032
* 17 246
+ 3474 70
= 13034 13035
spec 13020 51 13021
spec 13036 12960 13037
subst 13003 13006 12853 13033 13038
refl 13000
law 13040
subst 13002 12994 12853 13039 13041
+ 1 12997
= 12998 13043
= 12996 1
* 1 12960
+ 52 13046
* 5 12963
+ 13004 13048
= 13049 1
+ 1 13046
+ 5 13048
= 13052 8
* 5 13013
+ 12858 59
= 13054 13055
spec 74 1 1739
spec 73 3708 13057
spec 13056 479 13058
refl 13051
law 13060
subst 13053 13046 12967 13059 13061
+ 1 13048
= 13049 13063
spec 53 1 1739
refl 13047
law 13066
subst 13064 52 1 13065 13067
subst 13050 13051 12968 13062 13068
* 5 246
+ 13004 59
= 13070 13071
spec 73 51 13057
spec 13072 12960 13073
subst 13045 13047 12968 13069 13074
refl 12995
law 13076
subst 13044 12993 12968 13075 13077
subst 12999 13000 12969 13042 13078
* 2931 1
+ 59 70
= 13080 13081
spec 80 1 1739
spec 79 5 13083
spec 13082 12961 13084
subst 12966 12995 12969 13079 13085
subst 12966 12969 12856 12992 13086
* 13 11076
* 2931 11103
= 13089 13080
= 11103 1
+ 12960 51
+ 12963 51
= 13093 1
+ 51 479
+ 3708 13095
+ 3778 246
+ 51 13013
= 13097 13098
+ 12896 8
+ 12896 1
+ 5 13101
= 13100 13102
all 13103
spec 34 3708 1739
spec 13104 51 13105
spec 13099 479 13106
+ 479 51
+ 3708 13108
+ 281 51
+ 3778 13110
= 13111 13013
spec 6517 51 6518
refl 13109
law 13114
subst 13112 13108 13095 13113 13115
+ 12963 1
+ 3778 5220
= 13117 13118
+ 12896 5
+ 13120 1
= 13121 13100
all 13122
spec 23 3708 1739
spec 13123 479 13124
spec 13119 51 13125
subst 13094 13109 13096 13116 13126
subst 13094 13096 12961 13107 13127
s 12960
= 1 13093
+ 12960 0
s 13131
+ 12963 0
s 13133
= 13134 208
add0 12960
law 13136
refl 13132
law 13138
subst 13135 13131 12960 13137 13139
addS 12960 0
law 13141
subst 13094 13132 13129 13140 13142
refl 13092
law 13144
subst 13130 13092 13129 13143 13145
= 11103 208
= 11102 1
+ 51 142
* 13149 479
* 13095 281
= 13151 1
+ 479 3708
spec 6517 3708 6518
+ 12503 3708
* 51 281
+ 13156 3778
+ 1 3778
= 13157 13158
spec 56 479 1739
refl 13155
law 13161
subst 13159 12503 479 13160 13162
* 13095 1
+ 55 1311
= 13164 13165
* 2877 1
+ 55 59
= 13167 13168
all 13169
spec 80 51 1739
spec 13170 142 13171
spec 13166 479 13172
subst 13152 13155 13153 13163 13173
subst 13152 13153 12960 13154 13174
= 11102 6049
= 673 1
+ 142 51
spec 6155 51 6156
= 1 13108
= 13108 1
+ 142 0
s 13182
+ 479 0
s 13184
= 13185 208
add0 142
law 13187
refl 13183
law 13189
subst 13186 13182 142 13188 13190
addS 142 0
law 13192
subst 13181 13183 671 13191 13193
refl 13178
law 13195
subst 13180 13178 671 13194 13196
subst 13177 13178 13149 13179 13197
refl 11075
law 13199
subst 13176 671 13149 13198 13200
subst 13148 13150 12960 13175 13201
refl 11076
law 13203
subst 13147 11075 12960 13202 13204
subst 13091 13129 13092 13146 13205
subst 13091 13092 12961 13128 13206
refl 13088
law 13208
subst 13090 11076 12961 13207 13209
= 12823 11108
refl 12819
law 13212
subst 13211 8 13 2885 13213
subst 12959 13088 12962 13210 13214
subst 12959 12962 12856 13087 13215
refl 12820
law 13217
subst 12958 12819 12856 13216 13218
subst 12851 12857 12849 12957 13219
subst 12850 12820 12849 13220 13218
+ 12846 12968
+ 6026 142
+ 12859 13223
+ 17 13224
+ 13225 12971
= 13226 1
+ 3951 12845
+ 12841 13228
+ 1 13229
+ 5 13230
+ 6163 13224
+ 12858 13232
+ 5 13233
+ 17 13234
= 13235 1
+ 5 13229
+ 1 13237
+ 17 13233
+ 5 13239
= 13240 8
= 13239 1
+ 5 13228
+ 12841 13243
+ 17 13232
+ 12858 13245
= 13246 12877
+ 17 12884
+ 6163 25
= 13248 13249
spec 2895 3951 2896
spec 13250 12845 13251
refl 13244
law 13253
subst 13247 13243 12847 13252 13254
+ 17 12877
+ 12858 25
= 13256 13257
spec 2895 12841 2896
spec 13258 13228 13259
subst 13242 13244 12848 13255 13260
refl 13238
law 13262
subst 13241 13237 12848 13261 13263
spec 2895 1 2896
spec 32 13229 13265
subst 13236 13238 12849 13264 13266
+ 12845 12968
+ 5 13268
+ 13224 12971
+ 17 13270
= 13271 25
= 13270 1
+ 3951 12844
+ 12841 13274
+ 1 13275
+ 12842 13276
+ 6163 13223
+ 12858 13278
+ 5 13279
+ 12859 13280
= 13281 1
+ 12842 13275
+ 1 13283
+ 12859 13279
+ 5 13285
= 13286 8
= 13285 1
+ 12842 13274
+ 12841 13289
+ 12859 13278
+ 12858 13291
= 13292 12877
+ 12859 12884
+ 12859 1
+ 6163 13295
= 13294 13296
+ 12897 1
+ 5 13298
= 12900 13299
all 13300
spec 34 12842 1739
spec 13301 3951 13302
spec 13297 12844 13303
refl 13290
law 13305
subst 13293 13289 13228 13304 13306
+ 12859 12877
+ 12858 13295
= 13308 13309
spec 13301 12841 13302
spec 13310 13274 13311
subst 13288 13290 13229 13307 13312
refl 13284
law 13314
subst 13287 13283 13229 13313 13315
+ 12859 8
+ 5 13295
= 13317 13318
spec 13301 1 13302
spec 13319 13275 13320
subst 13282 13284 13230 13316 13321
+ 12844 12968
+ 12842 13323
+ 13223 12971
+ 12859 13325
= 13326 13295
= 13325 1
+ 3951 127
+ 12841 13329
+ 1 13330
+ 12843 13331
+ 6163 142
+ 12858 13333
+ 5 13334
+ 6026 13335
= 13336 1
+ 12843 13330
+ 1 13338
+ 6026 13334
+ 5 13340
= 13341 8
= 13340 1
+ 12843 13329
+ 12841 13344
+ 6026 13333
+ 12858 13346
= 13347 12877
+ 6026 12884
+ 6163 12893
= 13349 13350
+ 6092 8
+ 6092 1
+ 5 13353
= 13352 13354
all 13355
spec 34 12843 1739
spec 13356 3951 13357
spec 13351 127 13358
refl 13345
law 13360
subst 13348 13344 13274 13359 13361
+ 6026 12877
+ 12858 12893
= 13363 13364
spec 13356 12841 13357
spec 13365 13329 13366
subst 13343 13345 13275 13362 13367
refl 13339
law 13369
subst 13342 13338 13275 13368 13370
+ 6026 8
+ 5 12893
= 13372 13373
spec 13356 1 13357
spec 13374 13330 13375
subst 13337 13339 13276 13371 13376
+ 127 12968
+ 12843 13378
+ 142 12971
+ 6026 13380
= 13381 12893
= 13380 1
+ 127 12967
+ 1 13384
+ 142 12970
+ 5 13386
= 13387 8
= 13386 1
+ 127 3951
+ 12841 13390
+ 142 6163
+ 12858 13392
= 13393 12877
spec 6034 3951 6035
refl 13391
law 13396
subst 13394 13390 13329 13395 13397
+ 142 12877
+ 12858 143
= 13399 13400
+ 479 8
+ 5 5215
= 13402 13403
all 13404
spec 34 127 1739
spec 13405 12841 13406
spec 13401 3951 13407
subst 13389 13391 13330 13398 13408
refl 13385
law 13410
subst 13388 13384 13330 13409 13411
+ 142 8
+ 5 143
= 13413 13414
spec 13405 1 13406
spec 13415 12967 13416
subst 13383 13385 13331 13412 13417
refl 13379
law 13419
subst 13382 13378 13331 13418 13420
+ 13223 1
+ 6026 143
= 13422 13423
+ 6092 5
+ 13425 1
= 13426 13352
all 13427
spec 23 12843 1739
spec 13428 127 13429
spec 13424 12968 13430
subst 13328 13379 13332 13421 13431
subst 13328 13332 13276 13377 13432
refl 13324
law 13434
subst 13327 13323 13276 13433 13435
+ 13224 1
+ 12859 13422
= 13437 13438
spec 12902 12844 12903
spec 13439 12968 13440
subst 13273 13324 13277 13436 13441
subst 13273 13277 13230 13322 13442
refl 13269
law 13444
subst 13272 13268 13230 13443 13445
+ 13225 1
+ 17 13437
= 13447 13448
spec 12913 12845 12914
spec 13449 12968 13450
subst 13227 13269 13231 13446 13451
subst 13227 13231 12849 13267 13452
+ 12846 11650
+ 13225 12833
= 13455 13447
= 12833 1
* 12961 1
* 12964 5
= 13459 1
* 12960 1
+ 55 13461
* 12963 5
+ 247 13463
= 13464 1
+ 1 13461
+ 5 13463
= 13467 8
= 13463 1
+ 4004 1311
* 3778 5
+ 13471 3791
= 13472 1
+ 12841 1311
+ 12858 3791
= 13475 12877
= 2812 6049
spec 66 479 1739
spec 13477 1 13478
refl 13474
law 13480
subst 13476 1311 3951 13479 13481
= 13472 7188
= 13471 1
* 142 3951
* 479 6163
= 13486 1
* 3977 479
* 12843 1
* 5 1311
= 13489 13490
spec 85 142 4074
spec 13491 479 13492
* 1344 479
* 1309 281
= 13495 6049
spec 3952 1 3953
refl 13494
law 13498
subst 13496 1344 3977 13497 13499
= 1 13495
spec 7573 1 7574
spec 3989 479 13502
subst 13501 13494 13485 13503 13499
subst 13487 13494 13488 13500 13504
subst 13487 13488 12841 13493 13505
* 479 3791
= 13507 1311
refl 4005
law 13509
subst 13508 1311 3951 13479 13510
* 3778 1
* 479 2812
= 13512 13513
spec 7573 479 7574
spec 13514 1 13515
subst 13484 4005 13485 13511 13516
subst 13484 13485 12841 13506 13517
refl 13470
law 13519
subst 13483 4004 12841 13518 13520
subst 13473 13474 12967 13482 13521
* 12963 1
+ 13512 2812
= 13523 13524
* 13120 1
* 12896 1
+ 13527 59
= 13526 13528
all 13529
spec 80 3708 1739
spec 13530 479 13531
spec 13525 1 13532
subst 13469 13470 12967 13522 13533
refl 13466
law 13535
subst 13468 13461 12967 13534 13536
+ 1 13463
= 13464 13538
spec 56 1 1739
refl 13462
law 13541
subst 13539 55 1 13540 13542
subst 13465 13466 12968 13537 13543
* 12964 1
+ 55 13523
= 13545 13546
spec 13170 12960 13171
spec 13547 1 13548
subst 13460 13462 12968 13544 13549
= 12833 64
subst 13551 11076 12961 13207 12836
subst 13457 13458 12968 13550 13552
refl 13454
law 13554
subst 13456 11650 12968 13553 13555
+ 1 12833
= 12839 13557
= 12830 1
= 12830 5346
= 12829 1
= 12829 70
refl 12826
law 13563
subst 13562 11076 12961 13207 13564
subst 13561 12994 12853 13039 13565
refl 12827
law 13567
subst 13560 12826 12853 13566 13568
subst 13559 12880 12846 12917 13569
+ 12827 11650
refl 13571
law 13572
subst 13558 12827 12846 13570 13573
subst 12840 13454 13222 13556 13574
subst 12840 13222 12849 13453 13575
subst 12840 12849 12820 13221 13576
subst 12832 11650 17 12838 13577
subst 12825 12827 281 12828 13578
mp 12821 12822 13579
intro 13580
mp 12818 1739 13581
intro 13582
gen 13583
mp 12812 1739 13584
intro 13585
dne 13586
mp 12809 1739 13587
intro 13588
gen 13589
mp 576 12804 13590
intro 13591
dne 13592
mp 590 12798 13593
intro 13594
intro 13595
intro 13596
gen 13597
gen 13598
gen 13599
gen 13600
gen 13601
mp 600 12791 13602
intro 13603
* 776 1439
+ 127 13605
= 13606 1
* 1 3665
* 127 127
* 17 13609
* 1 13610
+ 17 1575
+ 5 13612
+ 13611 13613
+ 4057 13614
+ 13608 13615
+ 64 13616
* 5 1439
+ 13618 127
* 13619 671
+ 13620 17
= 1 13621
= 13621 1
+ 13611 13612
+ 4057 13624
+ 13608 13625
+ 64 13626
+ 13627 5
* 5 1570
* 142 142
* 127 13630
* 5 13631
+ 127 3419
+ 13632 13633
+ 3956 13634
+ 13629 13635
+ 3309 13636
+ 13637 17
= 13638 1
+ 13626 5
+ 64 13640
+ 13636 17
+ 3309 13642
+ 3309 1
= 13643 13644
= 13642 1
+ 13625 5
+ 13608 13647
+ 13635 17
+ 13629 13649
+ 13629 1
= 13650 13651
= 13649 1
+ 13624 5
+ 4057 13654
+ 13634 17
+ 3956 13656
+ 3956 1
= 13657 13658
= 13656 1
+ 13612 5
+ 13611 13661
+ 13633 17
+ 13632 13663
+ 13632 1
= 13664 13665
= 13663 1
+ 5 1575
+ 17 13668
+ 127 25
+ 17 128
= 13670 13671
all 13415
spec 34 17 1739
spec 13673 5 13674
spec 13672 1575 13675
+ 1575 5
+ 17 13677
+ 3419 17
+ 127 13679
= 13680 128
+ 3419 1
+ 1 3419
= 13682 13683
spec 15 1575 1739
spec 13684 5 13685
refl 13678
law 13687
subst 13681 13677 13668 13686 13688
+ 13633 1
+ 127 13682
= 13690 13691
= 6926 13413
all 13693
spec 23 17 1739
spec 13694 1575 13695
spec 13692 5 13696
subst 13667 13678 13669 13689 13697
subst 13667 13669 13613 13676 13698
refl 13662
law 13700
subst 13666 13661 13613 13699 13701
+ 13634 1
+ 13632 13690
= 13703 13704
* 479 479
* 142 13706
* 17 13707
+ 13708 5
+ 13709 1
+ 13708 8
= 13710 13711
all 13712
spec 23 13611 1739
spec 13713 13612 13714
spec 13705 5 13715
subst 13660 13662 13614 13702 13716
refl 13655
law 13718
subst 13659 13654 13614 13717 13719
+ 13635 1
+ 3956 13703
= 13721 13722
* 17 3708
+ 13724 5
+ 13725 1
+ 13724 8
= 13726 13727
all 13728
spec 23 4057 1739
spec 13729 13624 13730
spec 13723 5 13731
subst 13653 13655 13615 13720 13732
refl 13648
law 13734
subst 13652 13647 13615 13733 13735
+ 13636 1
+ 13629 13721
= 13737 13738
* 17 3624
+ 13740 5
+ 13741 1
+ 13740 8
= 13742 13743
all 13744
spec 23 13608 1739
spec 13745 13625 13746
spec 13739 5 13747
subst 13646 13648 13616 13736 13748
refl 13641
law 13750
subst 13645 13640 13616 13749 13751
+ 13637 1
+ 3309 13737
= 13753 13754
+ 13677 1
+ 1575 8
= 13756 13757
all 13758
spec 23 64 1739
spec 13759 13626 13760
spec 13755 5 13761
subst 13639 13641 13617 13752 13762
= 13621 42
= 13620 1
+ 4057 17
+ 64 13766
+ 51 127
* 13767 13768
+ 3956 127
+ 3309 13770
* 13771 13149
= 13772 1
+ 64 13608
+ 13774 13625
+ 3309 13629
+ 13776 1
+ 3309 13651
= 13777 13778
spec 13759 13608 13760
spec 13779 13625 13780
* 64 13768
* 13766 13768
+ 13782 13783
* 3309 13149
* 13770 13149
+ 13785 13786
= 13787 1
+ 13774 13783
+ 13776 13786
= 13790 13777
= 13786 1
+ 4057 13611
+ 13793 13612
+ 3956 13632
+ 13795 1
+ 3956 13665
= 13796 13797
spec 13729 13611 13730
spec 13798 13612 13799
* 4057 13768
* 17 13768
+ 13801 13802
* 3956 13149
* 127 13149
+ 13804 13805
= 13806 1
+ 13793 13802
+ 13795 13805
= 13809 13796
= 13805 1
+ 3474 1575
* 127 51
+ 13813 3419
= 13814 13683
refl 13812
law 13816
subst 13815 3474 17 3475 13817
* 127 246
+ 13813 368
= 13819 13820
* 142 8
+ 1342 1344
= 13822 13823
all 13824
spec 74 17 1739
spec 13825 51 13826
spec 13821 127 13827
subst 13811 13812 13612 13818 13828
refl 13808
law 13830
subst 13810 13802 13612 13829 13831
+ 1 13805
= 13806 13833
= 13804 1
* 4057 51
* 4057 127
+ 13836 13837
* 3956 51
* 3956 142
+ 13839 13840
= 13841 1
+ 4057 13837
+ 3956 13840
= 13844 13658
= 13840 1
* 1575 127
* 1 13847
* 3419 142
* 5 13849
= 13850 59
spec 4126 127 4127
refl 13848
law 13853
subst 13851 13847 13610 13852 13854
* 3956 1
* 5 4124
= 13856 13857
spec 85 1575 4074
spec 13858 127 13859
subst 13846 13848 13611 13855 13860
refl 13843
law 13862
subst 13845 13837 13611 13861 13863
+ 1 13840
= 13841 13865
spec 53 4057 1739
refl 13838
law 13868
subst 13866 13836 4057 13867 13869
subst 13842 13843 13793 13864 13870
* 3956 246
+ 13839 13856
= 13872 13873
* 13724 8
* 13724 5
* 13724 1
+ 13876 13877
= 13875 13878
all 13879
spec 74 4057 1739
spec 13880 51 13881
spec 13874 127 13882
subst 13835 13838 13793 13871 13883
refl 13803
law 13885
subst 13834 13801 13793 13884 13886
subst 13807 13808 13794 13832 13887
* 13770 1
+ 13856 368
= 13889 13890
* 13725 1
+ 13877 59
= 13892 13893
all 13894
spec 80 4057 1739
spec 13895 17 13896
spec 13891 13768 13897
subst 13792 13803 13794 13888 13898
subst 13792 13794 13625 13800 13899
refl 13789
law 13901
subst 13791 13783 13625 13900 13902
+ 1 13786
= 13787 13904
= 13785 1
* 64 51
* 64 127
+ 13907 13908
* 3309 51
* 3309 142
+ 13910 13911
= 13912 1
+ 64 13908
+ 3309 13911
= 13915 13644
* 3309 1
* 5 70
= 13917 13918
spec 85 5 4074
spec 13919 127 13920
refl 13914
law 13922
subst 13916 13908 13608 13921 13923
+ 1 13911
= 13912 13925
spec 53 64 1739
refl 13909
law 13928
subst 13926 13907 64 13927 13929
subst 13913 13914 13774 13924 13930
* 3309 246
+ 13910 13917
= 13932 13933
* 1575 8
* 1575 5
+ 13936 4096
= 13935 13937
all 13938
spec 74 64 1739
spec 13939 51 13940
spec 13934 127 13941
subst 13906 13909 13774 13931 13942
refl 13784
law 13944
subst 13905 13782 13774 13943 13945
subst 13788 13789 13775 13903 13946
* 13771 1
+ 13917 13889
= 13948 13949
* 13677 1
+ 4096 59
= 13951 13952
all 13953
spec 80 64 1739
spec 13954 13766 13955
spec 13950 13768 13956
subst 13773 13784 13775 13947 13957
subst 13773 13775 13627 13781 13958
* 13767 413
* 13771 671
= 13961 13948
= 671 1
+ 127 51
spec 6034 51 6035
= 1 13178
= 13178 1
s 4697
= 13183 208
refl 13968
law 13970
subst 13969 4697 127 4699 13971
addS 127 0
law 13973
subst 13967 13968 413 13972 13974
refl 13964
law 13976
subst 13966 13964 413 13975 13977
subst 13963 13964 13768 13965 13978
refl 13960
law 13980
subst 13962 413 13768 13979 13981
* 1 671
= 13620 13983
= 13619 1
+ 64 4057
+ 13986 17
+ 3309 3956
+ 13988 1
+ 3309 13658
= 13989 13990
spec 13759 4057 13760
spec 13991 17 13992
= 13619 1996
= 13618 1
* 1 13668
* 5 25
+ 3309 59
= 13997 13998
spec 73 5 13057
spec 13999 1575 14000
= 13618 59
= 1439 1
= 1439 42
refl 556
law 14005
subst 14004 463 1575 4066 14006
subst 14003 13677 13668 13686 14007
refl 559
law 14009
subst 14002 556 13668 14008 14010
subst 13995 13996 13986 14001 14011
refl 560
law 14013
subst 13994 559 13986 14012 14014
subst 13985 13987 13767 13993 14015
refl 561
law 14017
subst 13984 560 13767 14016 14018
subst 13765 13960 13769 13982 14019
subst 13765 13769 13627 13959 14020
refl 562
law 14022
subst 13764 561 13627 14021 14023
subst 13623 13628 13617 13763 14024
subst 13622 562 13617 14025 14023
+ 13611 13668
+ 4057 14027
+ 13608 14028
+ 64 14029
+ 17 14030
+ 17 3419
+ 13632 14032
+ 3956 14033
+ 13629 14034
+ 3309 14035
+ 127 14036
= 14037 1
+ 17 14029
+ 64 14039
+ 127 14035
+ 3309 14041
= 14042 13644
= 14041 1
+ 17 14028
+ 13608 14045
+ 127 14034
+ 13629 14047
= 14048 13651
= 14047 1
+ 17 14027
+ 4057 14051
+ 127 14033
+ 3956 14053
= 14054 13658
= 14053 1
+ 13611 13669
+ 127 14032
+ 13632 14058
= 14059 13665
refl 14057
law 14061
subst 14060 13669 13613 13676 14062
+ 127 13665
+ 13632 128
= 14064 14065
spec 13673 13611 13674
spec 14066 13668 14067
subst 14056 14057 13614 14063 14068
refl 14052
law 14070
subst 14055 14051 13614 14069 14071
+ 127 13658
+ 3956 128
= 14073 14074
spec 13673 4057 13674
spec 14075 14027 14076
subst 14050 14052 13615 14072 14077
refl 14046
law 14079
subst 14049 14045 13615 14078 14080
+ 127 13651
+ 13629 128
= 14082 14083
spec 13673 13608 13674
spec 14084 14028 14085
subst 14044 14046 13616 14081 14086
refl 14040
law 14088
subst 14043 14039 13616 14087 14089
+ 127 13644
+ 3309 128
= 14091 14092
spec 13673 64 13674
spec 14093 14029 14094
subst 14038 14040 13617 14090 14095
= 13606 128
= 13605 1
+ 1 3313
+ 51 14099
* 14100 13668
+ 5 3666
+ 51 14102
* 14103 14032
= 14104 1
+ 13608 13793
+ 64 14106
+ 13668 14107
+ 13629 13795
+ 3309 14109
+ 14032 14110
= 14111 1
+ 13611 1575
+ 4057 14113
+ 13608 14114
+ 64 14115
+ 5 14116
+ 13632 3419
+ 3956 14118
+ 13629 14119
+ 3309 14120
+ 17 14121
= 14122 1
+ 5 14115
+ 64 14124
+ 17 14120
+ 3309 14126
= 14127 13644
= 14126 1
+ 5 14114
+ 13608 14130
+ 17 14119
+ 13629 14132
= 14133 13651
= 14132 1
+ 5 14113
+ 4057 14136
+ 17 14118
+ 3956 14138
= 14139 13658
+ 17 13665
+ 13632 25
= 14141 14142
spec 2895 13611 2896
spec 14143 1575 14144
refl 14137
law 14146
subst 14140 14136 14027 14145 14147
+ 17 13658
+ 3956 25
= 14149 14150
spec 2895 4057 2896
spec 14151 14113 14152
subst 14135 14137 14028 14148 14153
refl 14131
law 14155
subst 14134 14130 14028 14154 14156
+ 17 13651
+ 13629 25
= 14158 14159
spec 2895 13608 2896
spec 14160 14114 14161
subst 14129 14131 14029 14157 14162
refl 14125
law 14164
subst 14128 14124 14029 14163 14165
+ 17 13644
+ 3309 25
= 14167 14168
spec 2895 64 2896
spec 14169 14115 14170
subst 14123 14125 14030 14166 14171
+ 1575 14107
+ 5 14173
+ 3419 14110
+ 17 14175
= 14176 25
= 14175 1
+ 1575 14106
+ 64 14179
+ 3419 14109
+ 3309 14181
= 14182 13644
= 14181 1
+ 1575 13793
+ 13608 14185
+ 3419 13795
+ 13629 14187
= 14188 13651
= 14187 1
+ 1575 13611
+ 4057 14191
+ 3419 13632
+ 3956 14193
= 14194 13658
spec 13684 13611 13685
refl 14192
law 14197
subst 14195 14191 14113 14196 14198
+ 3419 13658
+ 3956 13682
= 14200 14201
+ 3708 8
+ 3708 1
+ 5 14204
= 14203 14205
all 14206
spec 34 1575 1739
spec 14207 4057 14208
spec 14202 13611 14209
subst 14190 14192 14114 14199 14210
refl 14186
law 14212
subst 14189 14185 14114 14211 14213
+ 3419 13651
+ 13629 13682
= 14215 14216
spec 14207 13608 14208
spec 14217 13793 14218
subst 14184 14186 14115 14214 14219
refl 14180
law 14221
subst 14183 14179 14115 14220 14222
+ 3419 13644
+ 3309 13682
= 14224 14225
spec 14207 64 14208
spec 14226 14106 14227
subst 14178 14180 14116 14223 14228
refl 14174
law 14230
subst 14177 14173 14116 14229 14231
+ 14032 1
+ 17 13682
= 14233 14234
spec 12913 1575 12914
spec 14235 14107 14236
subst 14112 14174 14117 14232 14237
subst 14112 14117 14030 14172 14238
* 51 13668
* 14099 13668
+ 14240 14241
* 51 14032
* 14102 14032
+ 14243 14244
= 14245 1
+ 13668 14241
+ 14032 14244
= 14248 14233
= 14244 1
+ 13608 13611
+ 13986 14251
+ 13629 13632
+ 13988 14253
= 14254 1
+ 4057 14251
+ 64 14256
+ 3956 14253
+ 3309 14258
= 14259 13644
+ 3956 13651
+ 13629 13658
= 14261 14262
+ 13724 1
+ 5 14264
= 13727 14265
all 14266
spec 34 4057 1739
spec 14267 13608 14268
spec 14263 13611 14269
refl 14257
law 14271
subst 14260 14256 14106 14270 14272
spec 13991 14251 13992
subst 14255 14257 14107 14273 14274
* 3313 13668
+ 13996 14276
* 5 14032
* 3666 14032
+ 14278 14279
= 14280 1
+ 13986 14276
+ 13988 14279
= 14283 13989
= 14279 1
* 3313 5
* 3313 1575
+ 14286 14287
* 3666 17
* 3666 3419
+ 14289 14290
= 14291 1
+ 13608 14287
+ 13629 14290
= 14294 13651
= 14290 1
* 127 1575
* 1 14297
* 142 3419
* 5 14299
= 14300 59
= 14299 1
* 463 127
* 1438 142
= 14304 3977
refl 14303
law 14306
subst 14305 463 1575 4066 14307
= 1 14304
* 142 368
= 4044 14310
spec 3990 17 3991
spec 14311 127 14312
subst 14309 14303 14297 14313 14307
subst 14302 14303 13847 14308 14314
subst 14302 13847 13610 13852 14315
refl 14298
law 14317
subst 14301 14297 13610 14316 14318
spec 4073 1575 4075
subst 14296 14298 13611 14319 14320
refl 14293
law 14322
subst 14295 14287 13611 14321 14323
+ 1 14290
= 14291 14325
= 14289 1
* 1 163
* 5 161
= 14329 59
refl 14328
law 14331
subst 14330 163 3665 3980 14332
spec 4073 5 4075
subst 14327 14328 13608 14333 14334
refl 14288
law 14336
subst 14326 14286 13608 14335 14337
subst 14292 14293 14251 14324 14338
* 3666 25
+ 14289 4071
= 14340 14341
* 1565 8
* 1565 5
* 1565 1
+ 14344 14345
= 14343 14346
all 14347
spec 74 3313 1739
spec 14348 5 14349
spec 14342 1575 14350
subst 14285 14288 14251 14339 14351
refl 14282
law 14353
subst 14284 14276 14251 14352 14354
+ 1 14279
= 14280 14356
refl 14277
law 14358
subst 14357 13996 13986 14001 14359
subst 14281 14282 14252 14355 14360
* 14102 1
+ 59 4071
= 14362 14363
spec 79 3313 13083
spec 14364 13668 14365
subst 14250 14277 14252 14361 14366
subst 14250 14252 14107 14275 14367
refl 14247
law 14369
subst 14249 14241 14107 14368 14370
+ 1 14244
= 14245 14372
= 14243 1
* 51 1575
+ 247 14375
* 51 3419
+ 8391 14377
= 14378 1
+ 5 14375
+ 17 14377
= 14381 25
spec 56 1575 1739
refl 14380
law 14384
subst 14382 14375 1575 14383 14385
+ 1 14377
= 14378 14387
spec 56 5 1739
refl 14376
law 14390
subst 14388 247 5 14389 14391
subst 14379 14380 13668 14386 14392
* 51 25
+ 8391 55
= 14394 14395
* 51 8
+ 247 55
= 14397 14398
all 14399
spec 74 51 1739
spec 14400 5 14401
spec 14396 1575 14402
subst 14374 14376 13668 14393 14403
refl 14242
law 14405
subst 14373 14240 13668 14404 14406
subst 14246 14247 14108 14371 14407
* 14103 1
+ 55 14362
= 14409 14410
spec 13170 14099 13171
spec 14411 13668 14412
subst 14105 14242 14108 14408 14413
subst 14105 14108 14030 14239 14414
* 14100 556
* 14103 1439
= 14417 14409
refl 14416
law 14419
subst 14418 556 13668 14008 14420
* 1 1439
= 13605 14422
= 776 1
+ 14099 51
+ 14102 51
= 14426 1
+ 51 3313
+ 1 14428
spec 2935 3313 2937
+ 3313 51
+ 1 14431
+ 3666 51
+ 5 14433
= 14434 8
+ 3666 1
+ 1 3666
= 14436 14437
spec 15 3313 1739
spec 14438 51 14439
refl 14432
law 14441
subst 14435 14431 14428 14440 14442
+ 14102 1
+ 5 14436
= 14444 14445
spec 22 3313 2949
spec 14446 51 14447
subst 14427 14432 14429 14443 14448
subst 14427 14429 14100 14430 14449
s 14099
= 1 14426
+ 14099 0
s 14453
+ 14102 0
s 14455
= 14456 208
add0 14099
law 14458
refl 14454
law 14460
subst 14457 14453 14099 14459 14461
addS 14099 0
law 14463
subst 14427 14454 14451 14462 14464
refl 14425
law 14466
subst 14452 14425 14451 14465 14467
= 776 208
= 678 1
* 13768 1
* 13149 5
= 14472 1
+ 55 368
+ 247 1342
= 14475 1
+ 1 368
+ 5 1342
= 14478 8
refl 14477
law 14480
subst 14479 368 3313 4080 14481
+ 1 1342
= 14475 14483
refl 14474
law 14485
subst 14484 55 1 13540 14486
subst 14476 14477 14099 14482 14487
* 13149 1
+ 55 1344
= 14489 14490
spec 13170 127 13171
spec 14491 1 14492
subst 14473 14474 14099 14488 14493
= 678 64
refl 418
law 14496
subst 14495 413 13768 13979 14497
subst 14470 14471 14099 14494 14498
refl 555
law 14500
subst 14469 418 14099 14499 14501
subst 14424 14451 14425 14468 14502
subst 14424 14425 14100 14450 14503
refl 557
law 14505
subst 14423 555 14100 14504 14506
subst 14098 14416 14101 14421 14507
subst 14098 14101 14030 14415 14508
refl 558
law 14510
subst 14097 557 14030 14509 14511
subst 13607 14031 13617 14096 14512
subst 13607 13617 562 14026 14513
gen 14514
gen 14515
gen 14516
gen 14517
mp 567 13604 14518
intro 14519
imp 534 12386
all 14521
imp 14522 89
all 14523
imp 14524 89
imp 219 14525
all 14526
spec 14526 1 1739
spec 107 1 1739
mp 107 14528 14529
intro 14530
imp 417 12386
all 14532
imp 14533 89
all 14534
imp 14535 89
imp 494 14536
imp 14526 14537
all 14538
= 7 0
imp 14540 89
all 14541
imp 14542 89
imp 14543 545
all 14544
imp 14545 89
all 14546
imp 14547 89
imp 112 14548
ind 14526
s 5238
* 14551 1
* 267 0
s 14553
= 14552 14554
imp 14555 89
all 14556
imp 14557 89
imp 14543 14558
all 14559
spec 14546 0 1739
spec 196 1 1739
imp 112 201
imp 265 14563
spec 4293 0 4294
spec 14564 1 14565
mp 14543 14566 1739
mp 112 14567 5454
mp 195 14562 14568
intro 14569
dne 14570
intro 14571
gen 14572
mp 14560 14561 14573
intro 14574
intro 14575
mp 14549 14550 14576
spec 11609 5 11610
mp 117 14578 11612
mp 494 14579 1739
mp 219 1739 14580
* 11103 17
s 14582
= 12396 14583
imp 14584 89
all 14585
imp 14586 89
imp 4274 14587
all 14588
imp 14589 89
all 14590
imp 14591 89
* 499 5
= 14593 12590
imp 14594 89
all 14595
imp 14596 89
imp 14597 89
all 14598
* 624 5
= 14600 12601
imp 14601 89
all 14602
imp 14603 89
imp 14604 89
all 14605
imp 14606 89
imp 1406 14607
imp 12537 14608
imp 11101 14609
imp 4351 14610
imp 5228 979
imp 359 14612
all 14613
* 795 5
s 12626
= 14615 14616
imp 14617 89
all 14618
imp 14619 89
imp 14620 89
all 14621
imp 14622 89
imp 494 14623
imp 4261 14624
imp 14614 14625
imp 4380 14626
all 14627
imp 478 871
imp 359 14629
all 14630
* 828 5
* 10374 1
s 14633
= 14632 14634
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
all 14639
imp 14640 89
imp 494 14641
imp 490 14642
imp 14631 14643
imp 4418 14644
all 14645
all 14646
spec 515 127 1739
spec 14647 17 14648
spec 14628 17 14649
spec 14611 5 14650
mp 474 14651 1739
mp 486 14652 1739
spec 107 17 1739
mp 4159 14653 14654
mp 850 14655 1739
* 12731 17
s 14657
= 12759 14658
imp 14659 89
all 14660
imp 14661 89
imp 7443 14662
all 14663
imp 14664 89
all 14665
imp 14666 89
= 7 899
imp 14668 89
all 14669
imp 14670 89
* 11360 1
* 11391 17
s 14673
= 14672 14674
imp 14675 89
all 14676
imp 14677 89
imp 14671 14678
all 14679
imp 14680 89
all 14681
imp 14682 89
* 142 14658
+ 14684 17
* 12731 14685
s 14686
= 12759 14687
imp 14688 89
all 14689
imp 14690 89
imp 7443 14691
all 14692
* 17 12590
+ 14694 1
spec 14681 14695 1739
* 828 1
= 14697 5
imp 14698 89
all 14699
imp 14700 89
s 12833
* 12445 14702
* 127 14702
+ 14704 5
* 11103 14705
s 14706
= 1 14687
* 12731 1
s 14709
* 142 14710
+ 14711 1
* 12731 14712
s 14713
* 12733 14710
= 14714 14715
* 11391 1
s 14717
* 5 14718
+ 14719 1
* 11391 14720
s 14721
* 11391 5
s 14723
* 14724 14718
= 14722 14725
all 14726
spec 526 11103 1739
spec 14727 127 14728
spec 14716 5 14729
refl 14707
law 14731
subst 14708 14707 14703 14730 14732
imp 1998 89
* 12733 14658
= 12759 14735
imp 14736 89
all 14737
imp 14738 89
* 11391 479
s 14740
= 14697 14741
imp 14742 89
all 14743
imp 14744 89
* 14741 5
= 14697 14746
imp 14747 89
all 14748
imp 14749 89
imp 14745 14750
= 12683 17
imp 14752 89
all 14753
imp 14754 89
= 12683 69
imp 14756 89
all 14757
imp 14758 89
imp 14755 14759
all 14760
* 208 281
s 14762
spec 379 14763 1739
spec 14761 12445 14764
spec 14751 14702 14765
= 14672 14741
imp 14767 89
all 14768
imp 14769 89
imp 4753 14770
spec 14771 1 1739
spec 224 142 12340
spec 381 142 4275
mp 7443 14774 1739
mp 10521 14773 14775
mp 14734 14776 1739
mp 1447 14772 14777
mp 12763 14766 14778
mp 14739 1739 14779
intro 14780
* 11391 127
s 14782
* 14741 14783
= 14672 14784
imp 14785 89
all 14786
imp 14787 89
subst 1153 1 142 1739 5524
* 899 800
s 14790
* 14791 1
= 14792 5
imp 14793 89
all 14794
imp 14795 89
* 14702 12445
= 1 14735
* 12733 1
* 1 12733
= 14799 14800
spec 66 12445 1739
spec 14801 14702 14802
refl 14703
law 14804
subst 14798 14703 14797 14803 14805
* 10344 1
= 14807 14658
imp 14808 89
all 14809
imp 14810 89
= 14792 14783
imp 14812 89
all 14813
imp 14814 89
* 14783 5
= 14792 14816
imp 14817 89
all 14818
imp 14819 89
imp 14815 14820
* 1115 833
s 14822
* 14823 1
= 14824 17
imp 14825 89
all 14826
imp 14827 89
= 14824 69
imp 14829 89
all 14830
imp 14831 89
imp 14828 14832
all 14833
spec 379 10315 1739
spec 14834 14702 14835
spec 14821 12445 14836
* 10315 17
= 14838 14702
spec 14809 17 1739
mp 14839 14840 1739
intro 14841
mp 14811 14837 14842
subst 14796 14797 14703 14806 14843
subst 14788 142 1 14789 14844
mp 14739 1739 14845
intro 14846
mp 14734 14781 14847
intro 14848
dne 14849
subst 14701 14703 14707 14733 14850
intro 14851
gen 14852
mp 14693 14696 14853
intro 14854
mp 14683 1739 14855
intro 14856
gen 14857
mp 14596 1739 14858
intro 14859
dne 14860
mp 14667 1739 14861
intro 14862
gen 14863
mp 14599 14656 14864
intro 14865
dne 14866
mp 14592 1739 14867
intro 14868
gen 14869
mp 14524 14581 14870
intro 14871
dne 14872
intro 14873
intro 14874
gen 14875
mp 14539 14577 14876
mp 14527 14531 14877
intro 14878
intro 14879
gen 14880
gen 14881
mp 554 14520 14882
intro 14883
s 163
* 17 14885
+ 14886 5
* 127 14887
s 14888
= 14889 1
* 17 17
* 5 14891
* 1 14892
+ 3554 3309
+ 14893 14894
+ 51 14895
s 463
* 14897 14885
= 1 14898
= 14898 1
+ 51 3309
+ 51 3554
* 14901 14902
+ 51 1575
+ 51 3665
* 14904 14905
= 14906 1
+ 14893 3309
+ 14902 14908
* 5 13610
+ 14910 1575
+ 14905 14911
= 14912 1
+ 3554 14908
+ 51 14914
+ 3665 14911
+ 51 14916
= 14917 246
+ 14910 1
+ 3665 14919
+ 3665 1
+ 14910 14921
= 14920 14922
+ 1570 8
+ 1570 1
+ 5 14925
= 14924 14926
all 14927
spec 34 3554 1739
spec 14928 14893 14929
spec 14923 3309 14930
refl 14915
law 14932
subst 14918 14914 14895 14931 14933
+ 14905 1
+ 51 14921
= 14935 14936
+ 2877 1
= 14938 2880
all 14939
spec 23 51 1739
spec 14940 3554 14941
spec 14937 14908 14942
subst 14913 14915 14896 14934 14943
* 51 14902
* 3309 14902
+ 14945 14946
* 51 14905
* 1575 14905
+ 14948 14949
= 14950 1
+ 14902 14946
+ 14905 14949
= 14953 14935
= 14949 1
+ 3309 14893
+ 1575 1
+ 1 1575
= 14957 14958
spec 15 3309 1739
spec 14959 14893 14960
* 3309 3554
+ 13910 14962
* 1575 51
* 1575 3665
+ 14964 14965
= 14966 1
+ 3309 14962
+ 1575 14965
= 14969 14957
= 14965 1
* 1 14891
* 5 14972
* 5 13609
* 17 14974
= 14975 1
* 64 14891
spec 13919 14891 13920
* 59 14891
* 69 13609
* 1 13609
= 14980 14981
= 70 3554
spec 66 5 1739
spec 14983 1 14984
refl 14979
law 14986
subst 14982 59 64 14985 14987
= 1 14980
spec 3971 1 3972
spec 84 14891 14990
subst 14989 14979 14973 14991 14987
subst 14976 14979 14977 14988 14992
subst 14976 14977 14893 14978 14993
* 17 3554
* 5 14995
* 127 3665
* 17 14997
= 14998 70
= 14997 1
* 3554 17
spec 4103 17 4104
* 70 17
* 163 127
= 15004 3313
refl 15003
law 15006
subst 15005 70 3554 3558 15007
= 1 15004
spec 3970 17 4114
subst 15009 15003 14995 15010 15007
subst 15000 15003 15001 15008 15011
subst 15000 15001 14972 15002 15012
refl 14996
law 15014
subst 14999 14995 14972 15013 15015
spec 6169 3554 6170
subst 14971 14996 14973 15016 15017
subst 14971 14973 14893 14994 15018
refl 14968
law 15020
subst 14970 14962 14893 15019 15021
+ 1 14965
= 14966 15023
spec 53 3309 1739
refl 14963
law 15026
subst 15024 13910 3309 15025 15027
subst 14967 14968 14956 15022 15028
* 1575 246
+ 14964 4096
= 15030 15031
* 3419 8
+ 3958 4124
= 15033 15034
all 15035
spec 74 3309 1739
spec 15036 51 15037
spec 15032 3554 15038
subst 14955 14963 14956 15029 15039
subst 14955 14956 14908 14961 15040
refl 14952
law 15042
subst 14954 14946 14908 15041 15043
+ 1 14949
= 14950 15045
= 14948 1
* 51 51
* 51 3554
+ 15048 15049
* 51 3665
+ 15048 15051
= 15052 1
+ 51 15049
+ 51 15051
= 15055 246
spec 56 3554 1739
refl 15054
law 15058
subst 15056 15049 3554 15057 15059
+ 1 15051
= 15052 15061
spec 56 51 1739
refl 15050
law 15064
subst 15062 15048 51 15063 15065
subst 15053 15054 14902 15060 15066
* 51 246
+ 15048 55
= 15068 15069
spec 14400 51 14401
spec 15070 3554 15071
subst 15047 15050 14902 15067 15072
refl 14947
law 15074
subst 15046 14945 14902 15073 15075
subst 14951 14952 14909 15044 15076
* 14904 1
+ 55 4096
= 15078 15079
spec 13170 3309 13171
spec 15080 14902 15081
subst 14907 14947 14909 15077 15082
subst 14907 14909 14896 14944 15083
* 14901 517
* 14904 14885
= 15086 15078
= 14885 1
+ 3554 51
+ 1 3665
= 14921 15090
spec 15 3554 1739
spec 15091 51 15092
s 3554
+ 3665 51
= 1 15095
= 15095 1
+ 3554 0
s 15098
+ 3665 0
s 15100
= 15101 208
add0 3554
law 15103
refl 15099
law 15105
subst 15102 15098 3554 15104 15106
addS 3554 0
law 15108
subst 15097 15099 15094 15107 15109
refl 15089
law 15111
subst 15096 15089 15094 15110 15112
= 14885 208
refl 517
law 15115
subst 15114 70 3554 3558 15116
subst 15088 15094 15089 15113 15117
subst 15088 15089 14902 15093 15118
refl 15085
law 15120
subst 15087 517 14902 15119 15121
* 1 14885
= 14898 15123
= 14897 1
+ 3309 51
spec 14959 51 14960
s 3309
+ 1575 51
= 1 15129
= 15129 1
+ 3309 0
s 15132
+ 1575 0
s 15134
= 15135 208
add0 3309
law 15137
refl 15133
law 15139
subst 15136 15132 3309 15138 15140
addS 3309 0
law 15142
subst 15131 15133 15128 15141 15143
refl 15126
law 15145
subst 15130 15126 15128 15144 15146
= 14897 208
refl 522
law 15149
subst 15148 69 3309 3316 15150
subst 15125 15128 15126 15147 15151
subst 15125 15126 14901 15127 15152
refl 523
law 15154
subst 15124 522 14901 15153 15155
subst 14900 15085 14903 15122 15156
subst 14900 14903 14896 15084 15157
subst 14899 523 14896 15158 15155
+ 14895 51
+ 3665 1575
+ 14910 15161
+ 15162 51
= 15163 1
+ 51 14894
+ 14893 15165
+ 14910 246
+ 51 14919
= 15167 15168
* 17 13631
+ 15170 8
+ 15170 1
+ 5 15172
= 15171 15173
all 15174
spec 34 14893 1739
spec 15175 51 15176
spec 15169 14894 15177
+ 14894 51
+ 14893 15179
+ 15161 51
+ 14910 15181
= 15182 14919
= 15181 1
+ 3554 14901
+ 3665 246
= 15186 14936
spec 14928 51 14929
spec 15187 3309 15188
+ 3554 15126
+ 3665 15129
= 15191 14921
refl 15190
law 15193
subst 15192 15126 14901 15127 15194
+ 15161 1
+ 3665 14957
= 15196 15197
+ 1570 5
+ 15199 1
= 15200 14924
all 15201
spec 23 3554 1739
spec 15202 3309 15203
spec 15198 51 15204
subst 15184 15190 15185 15195 15205
subst 15184 15185 15165 15189 15206
refl 15180
law 15208
subst 15183 15179 15165 15207 15209
+ 15162 1
+ 14910 15196
= 15211 15212
+ 15170 5
+ 15214 1
= 15215 15171
all 15216
spec 23 14893 1739
spec 15217 14894 15218
spec 15213 51 15219
subst 15164 15180 15166 15210 15220
subst 15164 15166 14896 15178 15221
s 14895
= 1 15163
+ 14895 0
s 15225
+ 15162 0
s 15227
= 15228 208
add0 14895
law 15230
refl 15226
law 15232
subst 15229 15225 14895 15231 15233
addS 14895 0
law 15235
subst 15164 15226 15223 15234 15236
refl 15160
law 15238
subst 15224 15160 15223 15237 15239
= 14889 208
= 14888 1
* 1 3309
+ 15243 5
+ 1 15244
* 17 15245
* 5 1575
+ 15247 17
+ 5 15248
* 127 15249
= 15250 1
* 17 15244
+ 70 15252
* 127 15248
+ 163 15254
= 15255 1
+ 3554 15252
+ 3665 15254
= 15258 14921
= 15254 1
* 17 15243
+ 15261 69
* 127 15247
+ 15263 463
= 15264 1
+ 14893 69
+ 14910 463
= 15267 14919
refl 15266
law 15269
subst 15268 69 3309 3316 15270
+ 1 463
= 15264 15272
= 15263 1
* 17 3309
* 1 15275
* 5 14297
= 15277 59
= 14297 1
* 3309 17
spec 6169 17 6170
* 69 17
= 14303 3313
refl 15282
law 15284
subst 15283 69 3309 3316 15285
= 1 14303
spec 6179 17 6180
subst 15287 15282 15275 15288 15285
subst 15279 15282 15280 15286 15289
subst 15279 15280 14892 15281 15290
refl 15276
law 15292
subst 15278 15275 14892 15291 15293
* 3554 3309
spec 4103 3309 4104
* 70 3309
* 163 1575
= 15298 4057
refl 15297
law 15300
subst 15299 70 3554 3558 15301
= 1 15298
spec 3970 3309 4114
subst 15303 15297 15261 15304 15301
subst 15274 15297 15295 15302 15305
subst 15274 15295 15276 15296 15306
subst 15274 15276 14893 15294 15307
refl 15262
law 15309
subst 15273 15261 14893 15308 15310
subst 15265 15266 14908 15271 15311
+ 15247 1
* 127 15313
+ 15263 368
= 15314 15315
spec 13825 15243 13826
spec 15316 5 15317
subst 15260 15262 14908 15312 15318
refl 15257
law 15320
subst 15259 15252 14908 15319 15321
+ 1 15254
= 15255 15323
refl 15253
law 15325
subst 15324 70 3554 3558 15326
subst 15256 15257 14914 15322 15327
spec 13825 1 13826
spec 13019 15244 15329
subst 15251 15253 14914 15328 15330
subst 15251 14914 14895 14931 15331
= 14888 368
= 14887 1
+ 15244 1
+ 15248 5
= 15336 1
+ 15243 13
+ 15247 8
+ 5 15313
= 15339 15340
* 17 3419
+ 15342 8
+ 15342 1
+ 5 15344
= 15343 15345
all 15346
spec 34 15243 1739
spec 15347 1 15348
spec 15341 5 15349
+ 15243 8
+ 15247 18
= 15352 15313
refl 15351
law 15354
subst 15353 8 13 2885 15355
+ 15248 1
+ 15247 25
= 15357 15358
+ 15342 5
+ 15360 1
= 15361 15343
all 15362
spec 23 15243 1739
spec 15363 5 15364
spec 15359 1 15365
subst 15337 15351 15338 15356 15366
subst 15337 15338 15245 15350 15367
= 14887 13
= 14886 1
* 5 14902
* 17 14905
= 15372 1
+ 5 15243
spec 2883 15243 2884
* 5 3554
+ 13004 15376
* 17 3665
+ 3474 15378
= 15379 1
+ 5 15376
+ 17 15378
= 15382 25
= 15378 1
* 64 17
spec 13919 17 13920
* 59 17
* 69 127
= 15388 3313
refl 15387
law 15390
subst 15389 59 64 14985 15391
= 1 15388
spec 84 17 14990
subst 15393 15387 15376 15394 15391
subst 15384 15387 15385 15392 15395
subst 15384 15385 15243 15386 15396
refl 15381
law 15398
subst 15383 15376 15243 15397 15399
+ 1 15378
= 15379 15401
refl 15377
law 15403
subst 15402 13004 5 13029 15404
subst 15380 15381 15374 15400 15405
spec 13036 3554 13037
subst 15373 15377 15374 15406 15407
subst 15373 15374 15244 15375 15408
= 14886 70
refl 518
law 15411
subst 15410 517 14902 15119 15412
subst 15370 15371 15244 15409 15413
refl 519
law 15415
subst 15369 518 15244 15414 15416
subst 15334 15335 15245 15368 15417
refl 520
law 15419
subst 15333 519 15245 15418 15420
subst 15242 15246 14895 15332 15421
refl 521
law 15423
subst 15241 520 14895 15422 15424
subst 14890 15223 15160 15240 15425
subst 14890 15160 14896 15222 15426
subst 14890 14896 523 15159 15427
gen 15428
gen 15429
gen 15430
mp 527 14884 15431
intro 15432
* 9444 5
* 10315 1
s 15435
= 15434 15436
imp 15437 89
all 15438
imp 15439 89
imp 15440 89
all 15441
imp 15442 89
= 58 479
imp 15444 89
all 15445
spec 11100 208 1739
spec 350 1 1739
mp 350 15447 15448
= 128 142
imp 15450 89
all 15451
imp 15452 89
spec 4282 127 4295
+ 208 5
= 15455 17
spec 532 5 1739
+ 6 17
= 15458 1
+ 183 5
= 1 15460
= 15460 1
+ 51 17
+ 15463 5
= 15464 1
+ 15463 1
= 15466 2890
spec 14940 5 14941
spec 15467 1 15468
subst 15465 2880 2871 2888 15469
= 15460 13
= 1 2940
= 2940 1
+ 17 0
s 15474
= 15475 208
refl 2911
law 15477
subst 15476 2910 5 5952 15478
addS 5 0
law 15480
subst 15473 2911 6 15479 15481
refl 2905
law 15483
subst 15472 2905 6 15482 15484
subst 8194 2905 2877 2943 15485
refl 7
law 15487
subst 15471 6 2877 15486 15488
subst 15462 14938 2871 15470 15489
subst 15461 7 2871 15490 15488
+ 246 5
spec 14940 1 14941
spec 14939 5 15493
= 15458 42
refl 15455
law 15496
subst 15495 208 246 2924 15497
subst 15459 15492 2871 15494 15498
subst 15459 2871 7 15491 15499
subst 15459 7 17 1739 15500
mp 15456 15457 15501
intro 15502
mp 534 15454 15503
mp 15453 15504 1739
mp 1406 15449 15505
* 11242 5
s 14807
= 15507 15508
imp 15509 89
all 15510
imp 15511 89
imp 15512 89
all 15513
imp 15514 89
* 9444 1
* 9443 9443
* 9443 15517
s 15518
= 15516 15519
imp 15520 89
all 15521
= 246 9443
imp 15523 89
all 15524
imp 15525 89
spec 461 495 1739
= 246 678
imp 15528 89
all 15529
imp 15530 89
imp 359 15531
imp 5166 15532
spec 366 183 1739
spec 15533 479 15534
mp 5162 15535 12568
mp 4380 15536 1739
mp 15526 15527 15537
* 673 800
s 15539
* 15540 5
s 14792
= 15541 15542
imp 15543 89
all 15544
imp 15545 89
imp 15546 89
all 15547
imp 15548 89
* 671 17
* 671 11241
* 15550 15551
+ 15552 5
* 11242 15553
= 15554 15508
imp 15555 89
all 15556
imp 15557 89
* 413 9443
* 5264 15559
+ 15560 1
spec 15547 15561 1739
* 9444 15561
* 10315 15560
s 15564
= 15563 15565
spec 15556 15560 1739
= 15554 1
* 9444 15560
+ 15569 15516
* 11242 15552
+ 15571 15507
= 15572 1
+ 15569 15519
* 11241 11241
* 11241 15575
s 15576
+ 15571 15577
= 15578 1
* 623 15560
s 15580
+ 15569 15581
* 10253 15552
s 15583
+ 15571 15584
= 15585 1
+ 9444 623
* 15587 15560
s 15588
+ 11242 10253
* 15590 15552
s 15591
* 1 15552
s 15593
= 15592 15594
= 1 10344
= 10344 1
+ 413 183
* 15598 281
s 15599
+ 671 413
* 15601 629
s 15602
= 15603 1
+ 9443 623
s 15605
= 1 15590
+ 11242 1
+ 11241 1
s 15609
= 15608 15610
spec 11 9443 1739
spec 15611 623 15612
refl 15587
law 15614
subst 15607 15587 15606 15613 15615
= 15603 208
* 15601 1
+ 681 418
= 15618 15619
+ 673 5
* 15621 1
+ 11829 59
= 15622 15623
all 15624
spec 80 413 1739
spec 15625 183 15626
spec 15620 281 15627
refl 15600
law 15629
subst 15617 15599 15605 15628 15630
subst 15604 15606 15587 15616 15631
s 2837
= 10344 15633
+ 413 17
s 15635
= 1 15601
addS 413 17
law 15638
refl 15598
law 15640
subst 15637 15598 15636 15639 15641
= 673 208
+ 671 127
= 1 15644
refl 15635
law 15646
subst 15645 15635 142 1739 15647
refl 671
law 15649
subst 15643 142 15635 15648 15650
subst 13177 15636 15598 15642 15651
refl 10315
law 15653
subst 15634 671 15598 15652 15654
subst 15597 15600 15587 15632 15655
subst 15596 10315 15587 15656 15654
refl 15589
law 15658
subst 15595 15587 10315 15657 15659
+ 15569 15580
s 15661
+ 15571 15583
s 15663
= 15664 208
= 1 15591
* 15590 1
* 11242 1
* 10253 1
+ 15668 15669
= 15667 15670
+ 15540 5
* 15672 1
* 15540 1
+ 15674 59
= 15673 15675
all 15676
spec 80 9444 1739
spec 15677 623 15678
spec 15671 15560 15679
refl 15588
law 15681
subst 15666 15588 15661 15680 15682
refl 15662
law 15684
subst 15665 15661 15588 15683 15685
addS 15569 15580
law 15687
subst 15586 15662 15589 15686 15688
subst 15586 15589 15565 15660 15689
+ 15571 208
= 15578 15691
= 1 15583
= 15583 1
* 183 5264
* 281 15559
* 15695 15696
* 629 15551
* 1 15698
= 15699 15576
* 413 15550
= 1 15701
= 15701 1
* 413 5250
* 413 17
* 671 15705
= 15706 681
refl 15704
law 15708
subst 15707 5250 281 1739 15709
+ 15247 3665
+ 3309 15711
+ 5 15712
= 1 15706
= 15706 1
+ 5 3309
* 13768 15716
* 13149 13612
= 15718 1
+ 15716 15711
+ 13612 1
+ 17 14957
= 15721 15722
spec 12913 3309 12914
spec 15723 15711 15724
* 51 15716
* 127 15716
+ 15726 15727
* 51 13612
* 142 13612
+ 15729 15730
= 15731 1
+ 15716 15727
+ 13612 15730
= 15734 15721
= 15730 1
+ 3665 15247
+ 1 1570
= 14925 15738
spec 15 3665 1739
spec 15739 15247 15740
* 127 3309
+ 163 15742
* 142 1575
+ 161 15744
= 15745 1
+ 3665 15742
+ 1570 15744
= 15748 14925
= 15744 1
* 5 463
* 17 1438
= 15752 70
refl 15751
law 15754
subst 15753 463 1575 4066 15755
* 3665 17
spec 3967 17 3973
* 163 17
* 161 127
= 15760 3313
refl 15759
law 15762
subst 15761 163 3665 3980 15763
= 1 15760
spec 3986 17 3992
subst 15765 15759 15742 15766 15763
subst 15750 15759 15757 15764 15767
subst 15750 15757 15751 15758 15768
subst 15750 15751 15247 15756 15769
refl 15747
law 15771
subst 15749 15742 15247 15770 15772
+ 1 15744
= 15745 15774
refl 15743
law 15776
subst 15775 163 3665 3980 15777
subst 15746 15747 15737 15773 15778
* 142 25
+ 161 1344
= 15780 15781
* 479 8
+ 1309 1311
= 15783 15784
all 15785
spec 74 127 1739
spec 15786 5 15787
spec 15782 3309 15788
subst 15736 15743 15737 15779 15789
subst 15736 15737 15711 15741 15790
refl 15733
law 15792
subst 15735 15727 15711 15791 15793
+ 1 15730
= 15731 15795
= 15729 1
* 51 3309
+ 247 15798
+ 8391 14375
= 15800 1
+ 5 15798
+ 17 14375
= 15803 25
spec 56 3309 1739
refl 15802
law 15806
subst 15804 15798 3309 15805 15807
+ 1 14375
= 15800 15809
refl 15799
law 15811
subst 15810 247 5 14389 15812
subst 15801 15802 15716 15808 15813
spec 14396 3309 14402
subst 15797 15799 15716 15814 15815
refl 15728
law 15817
subst 15796 15726 15716 15816 15818
subst 15732 15733 15720 15794 15819
spec 14491 15716 14492
subst 15719 15728 15720 15820 15821
subst 15719 15720 15713 15725 15822
* 13768 5250
* 13149 15705
= 15825 14489
= 15705 1
* 15463 5
* 13768 17
= 15829 1
+ 247 69
+ 8391 463
= 15832 1
+ 5 69
+ 17 463
= 15835 25
refl 15834
law 15837
subst 15836 69 3309 3316 15838
= 15832 15272
refl 15831
law 15841
subst 15840 247 5 14389 15842
subst 15833 15834 15716 15839 15843
= 14471 14474
spec 13170 17 13171
spec 15845 5 15846
subst 15830 15831 15716 15844 15847
= 15705 3554
= 413 1
spec 6446 51 6447
= 1 13964
= 13964 1
= 13968 208
add0 17
law 15855
refl 15475
law 15857
subst 15854 15474 17 15856 15858
addS 17 0
law 15860
subst 15853 15475 183 15859 15861
refl 2940
law 15863
subst 15852 2940 183 15862 15864
subst 15850 2940 15463 15851 15865
refl 5250
law 15867
subst 15849 183 15463 15866 15868
subst 15827 15828 15716 15848 15869
refl 15824
law 15871
subst 15826 5250 15716 15870 15872
* 1 15705
= 15706 15874
subst 15875 413 13768 13979 15709
subst 15715 15824 15717 15873 15876
subst 15715 15717 15713 15823 15877
subst 15714 15704 15713 15878 15709
+ 5 3665
* 15463 15880
+ 17 1570
* 13768 15882
= 15883 1
+ 3309 15247
+ 15880 15885
+ 1575 15342
+ 15882 15887
= 15888 1
+ 3665 15885
+ 5 15890
+ 1570 15887
+ 17 15892
= 15893 25
= 15892 1
+ 3309 15737
+ 1570 15342
+ 1575 15897
= 15898 14957
refl 15896
law 15900
subst 15899 15737 15711 15741 15901
+ 1570 14957
+ 1575 14925
= 15903 15904
+ 3624 8
+ 3624 1
+ 5 15907
= 15906 15908
all 15909
spec 34 3665 1739
spec 15910 3309 15911
spec 15905 15247 15912
subst 15895 15896 15712 15902 15913
refl 15891
law 15915
subst 15894 15890 15712 15914 15916
+ 15882 1
+ 17 14925
= 15918 15919
spec 12913 3665 12914
spec 15920 15885 15921
subst 15889 15891 15713 15917 15922
* 51 15880
* 17 15880
+ 15924 15925
* 51 15882
* 127 15882
+ 15927 15928
= 15929 1
+ 15880 15925
+ 15882 15928
= 15932 15918
= 15928 1
+ 69 15378
* 127 1570
+ 463 15936
= 15937 1
+ 3309 15378
+ 1575 15936
= 15940 14957
= 15936 1
* 3309 127
spec 6169 127 6170
* 463 142
= 15945 3977
refl 15388
law 15947
subst 15946 69 3309 3316 15948
= 1 15945
spec 6179 127 6180
subst 15950 15388 15378 15951 15948
subst 15942 15388 15943 15949 15952
subst 15942 15943 15247 15944 15953
refl 15939
law 15955
subst 15941 15378 15247 15954 15956
+ 1 15936
= 15937 15958
refl 15935
law 15960
subst 15959 69 3309 3316 15961
subst 15938 15939 15885 15957 15962
* 127 25
+ 463 368
= 15964 15965
spec 13825 5 13826
spec 15966 3665 15967
subst 15934 15935 15885 15963 15968
refl 15931
law 15970
subst 15933 15925 15885 15969 15971
+ 1 15928
= 15929 15973
= 15927 1
+ 247 15051
* 51 1570
+ 8391 15977
= 15978 1
+ 5 15051
+ 17 15977
= 15981 25
spec 56 3665 1739
refl 15980
law 15984
subst 15982 15051 3665 15983 15985
+ 1 15977
= 15978 15987
refl 15976
law 15989
subst 15988 247 5 14389 15990
subst 15979 15980 15880 15986 15991
spec 14396 3665 14402
subst 15975 15976 15880 15992 15993
refl 15926
law 15995
subst 15974 15924 15880 15994 15996
subst 15930 15931 15886 15972 15997
spec 15845 15880 15846
subst 15884 15926 15886 15998 15999
subst 15884 15886 15713 15923 16000
* 15463 5264
* 13768 15550
= 16003 14471
= 15550 1
* 13768 5
* 13149 17
= 16007 1
+ 247 163
+ 8391 161
= 16010 1
+ 5 163
+ 17 161
= 16013 25
refl 16012
law 16015
subst 16014 163 3665 3980 16016
+ 1 161
= 16010 16018
refl 16009
law 16020
subst 16019 247 5 14389 16021
subst 16011 16012 15880 16017 16022
spec 14491 5 14492
subst 16008 16009 15880 16023 16024
= 15550 3554
refl 5264
law 16027
subst 16026 413 13768 13979 16028
subst 16005 16006 15880 16025 16029
refl 16002
law 16031
subst 16004 5264 15880 16030 16032
* 1 15550
= 15701 16034
refl 15695
law 16036
subst 16035 183 15463 15866 16037
subst 15703 16002 15881 16033 16038
subst 15703 15881 15713 16001 16039
subst 15703 15713 15704 15879 16040
subst 15703 15704 9443 15710 16041
subst 15702 15695 9443 16042 16037
* 11241 1
= 16044 15576
= 1 15698
= 15698 1
* 281 413
* 16048 9443
* 629 671
* 16050 11241
* 1 11241
= 16051 16052
spec 2838 413 2839
refl 16049
law 16055
subst 16053 16048 9443 16054 16056
= 1 16051
* 16050 1
* 629 681
= 16059 16060
spec 6071 413 6072
spec 16061 9443 16062
subst 16058 16049 15696 16063 16056
subst 16047 16049 15517 16057 16064
refl 15696
law 16066
subst 16046 15696 15517 16065 16067
refl 15518
law 16069
subst 16045 15517 15696 16068 16070
subst 15700 9443 15695 16043 16071
* 15550 1
* 10253 16073
* 15701 2333
= 16074 16075
* 10299 59
* 678 2385
= 16077 16078
all 16079
* 8289 59
* 1039 70
= 16081 16082
all 16083
all 16084
spec 469 183 1739
spec 16085 281 16086
spec 16080 5264 16087
spec 16076 15559 16088
subst 15694 15697 15518 16072 16089
refl 15580
law 16091
subst 15693 15580 15518 16090 16092
refl 15574
law 16094
subst 15692 15518 15580 16093 16095
subst 15579 15582 15565 15690 16096
+ 15571 1
= 15572 16098
refl 15570
law 16100
subst 16099 15516 15519 1739 16101
subst 15573 15574 15565 16097 16102
+ 15552 1
* 11242 16104
+ 15571 15668
= 16105 16106
* 15540 8
+ 15541 15674
= 16108 16109
all 16110
spec 74 9444 1739
spec 16111 15560 16112
spec 16107 1 16113
subst 15568 15570 15565 16103 16114
mp 15566 15567 16115
intro 16116
mp 15558 15562 16117
intro 16118
mp 15549 1739 16119
intro 16120
gen 16121
mp 15522 15538 16122
intro 16123
dne 16124
mp 15515 1739 16125
intro 16126
gen 16127
mp 15446 15506 16128
intro 16129
dne 16130
mp 15443 1739 16131
intro 16132
gen 16133
mp 493 1739 16134
intro 16135
dne 16136
intro 16137
intro 16138
intro 16139
intro 16140
gen 16141
gen 16142
gen 16143
gen 16144
mp 516 15433 16145
intro 16146
* 1438 69
= 16148 1
* 127 83
* 127 69
* 142 16151
= 16152 1
* 127 13918
* 161 163
= 1 16155
spec 3986 70 3992
refl 465
law 16158
subst 16156 465 16154 16157 16159
= 16152 1344
= 16151 1
* 17 163
= 1 16163
= 16163 1
= 16163 70
refl 13918
law 16167
subst 16166 70 3554 3558 16168
subst 16165 15376 15243 15397 16169
subst 16164 13918 15243 16170 16168
* 17 64
= 15742 1
* 1 69
= 15751 59
refl 16174
law 16176
subst 16175 69 3309 3316 16177
* 3554 5
spec 4103 5 4104
* 70 5
= 15759 3554
refl 16181
law 16183
subst 16182 70 3554 3558 16184
= 1 15759
spec 3970 5 4114
subst 16186 16181 16172 16187 16184
subst 16173 16181 16179 16185 16188
subst 16173 16179 16174 16180 16189
subst 16173 16174 15243 16178 16190
= 16151 368
refl 83
law 16193
subst 16192 59 64 14985 16194
subst 16162 16172 15243 16191 16195
subst 16162 15243 13918 16171 16196
refl 16150
law 16198
subst 16161 83 13918 16197 16199
subst 16153 16154 465 16160 16200
spec 14311 59 14312
subst 16149 16150 465 16201 16202
gen 16203
gen 16204
gen 16205
gen 16206
mp 470 16147 16207
intro 16208
* 17 14891
s 16210
= 5253 16211
imp 16212 89
all 16213
imp 16214 89
s 59
* 6 16216
= 16217 456
spec 16213 16216 1739
s 64
* 208 16220
* 1 1
* 1 16222
s 16223
= 16221 16224
* 6 5
s 16226
* 294 16227
= 16228 1
+ 16222 16223
+ 16222 16230
+ 16222 16231
+ 1 16232
+ 1 16233
+ 1 16234
+ 51 16235
+ 51 16236
* 208 208
* 208 16238
s 16239
* 6 6
* 6 16241
s 16242
= 1 16243
= 16243 1
+ 16236 51
+ 454 455
+ 454 16247
+ 454 16248
+ 5 16249
+ 5 16250
+ 5 16251
+ 51 16252
+ 16253 51
= 16254 1
+ 16235 51
+ 51 16256
+ 16252 51
+ 51 16258
= 16259 246
= 16258 1
+ 51 16234
+ 1 16262
spec 2935 16234 2937
+ 16234 51
+ 1 16265
+ 16251 51
+ 5 16267
= 16268 8
= 16267 1
+ 51 16233
+ 1 16271
spec 2935 16233 2937
+ 16233 51
+ 1 16274
+ 16250 51
+ 5 16276
= 16277 8
= 16276 1
+ 51 16232
+ 1 16280
spec 2935 16232 2937
+ 16232 51
+ 1 16283
+ 16249 51
+ 5 16285
= 16286 8
= 16285 1
+ 51 16231
+ 16222 16289
+ 454 246
+ 454 1
+ 51 16292
= 16291 16293
+ 14891 8
+ 14891 1
+ 5 16296
= 16295 16297
all 16298
spec 34 16222 1739
spec 16299 51 16300
spec 16294 16231 16301
+ 16231 51
+ 16222 16303
+ 16248 51
+ 454 16305
= 16306 16292
= 16305 1
+ 51 16230
+ 16222 16309
spec 16294 16230 16301
+ 16230 51
+ 16222 16312
+ 16247 51
+ 454 16314
= 16315 16292
= 16314 1
+ 51 16223
+ 16222 16318
spec 16294 16223 16301
+ 16223 51
+ 16222 16321
+ 455 51
+ 454 16323
= 16324 16292
+ 455 1
+ 1 455
= 16326 16327
spec 15 16223 1739
spec 16328 51 16329
refl 16322
law 16331
subst 16325 16321 16318 16330 16332
+ 16247 1
+ 454 16326
= 16334 16335
+ 14891 5
+ 16337 1
= 16338 16295
all 16339
spec 23 16222 1739
spec 16340 16223 16341
spec 16336 51 16342
subst 16317 16322 16319 16333 16343
subst 16317 16319 16309 16320 16344
refl 16313
law 16346
subst 16316 16312 16309 16345 16347
+ 16248 1
+ 454 16334
= 16349 16350
spec 16340 16230 16341
spec 16351 51 16352
subst 16308 16313 16310 16348 16353
subst 16308 16310 16289 16311 16354
refl 16304
law 16356
subst 16307 16303 16289 16355 16357
+ 16249 1
+ 454 16349
= 16359 16360
spec 16340 16231 16341
spec 16361 51 16362
subst 16288 16304 16290 16358 16363
subst 16288 16290 16280 16302 16364
refl 16284
law 16366
subst 16287 16283 16280 16365 16367
+ 16250 1
+ 5 16359
= 16369 16370
spec 22 16232 2949
spec 16371 51 16372
subst 16279 16284 16281 16368 16373
subst 16279 16281 16271 16282 16374
refl 16275
law 16376
subst 16278 16274 16271 16375 16377
+ 16251 1
+ 5 16369
= 16379 16380
spec 22 16233 2949
spec 16381 51 16382
subst 16270 16275 16272 16378 16383
subst 16270 16272 16262 16273 16384
refl 16266
law 16386
subst 16269 16265 16262 16385 16387
+ 16252 1
+ 5 16379
= 16389 16390
spec 22 16234 2949
spec 16391 51 16392
subst 16261 16266 16263 16388 16393
subst 16261 16263 16236 16264 16394
refl 16257
law 16396
subst 16260 16256 16236 16395 16397
+ 16253 1
+ 51 16389
= 16399 16400
spec 14940 16235 14941
spec 16401 51 16402
subst 16255 16257 16237 16398 16403
s 16236
= 1 16254
+ 16236 0
s 16407
+ 16253 0
s 16409
= 16410 208
add0 16236
law 16412
refl 16408
law 16414
subst 16411 16407 16236 16413 16415
addS 16236 0
law 16417
subst 16255 16408 16405 16416 16418
refl 16246
law 16420
subst 16406 16246 16405 16419 16421
= 16243 208
= 16242 1
+ 1 16222
+ 1 16425
+ 51 16426
* 246 16427
+ 5 454
+ 5 16429
+ 51 16430
* 2877 16431
= 16432 1
+ 1 16231
+ 16427 16434
+ 5 16248
+ 16431 16436
= 16437 1
+ 16426 16434
+ 51 16439
+ 16430 16436
+ 51 16441
= 16442 246
= 16441 1
+ 16425 16434
+ 1 16445
+ 16429 16436
+ 5 16447
= 16448 8
= 16447 1
+ 16222 16434
+ 1 16451
+ 454 16436
+ 5 16453
= 16454 8
+ 454 8
+ 5 16292
= 16456 16457
spec 16299 1 16300
spec 16458 16231 16459
refl 16452
law 16461
subst 16455 16451 16233 16460 16462
+ 16429 1
= 16464 16457
spec 22 16222 2949
spec 16465 16434 16466
subst 16450 16452 16234 16463 16467
refl 16446
law 16469
subst 16449 16445 16234 16468 16470
+ 16430 1
+ 5 16464
= 16472 16473
spec 22 16425 2949
spec 16474 16434 16475
subst 16444 16446 16235 16471 16476
refl 16440
law 16478
subst 16443 16439 16235 16477 16479
+ 16431 1
+ 51 16472
= 16481 16482
spec 14940 16426 14941
spec 16483 16434 16484
subst 16438 16440 16236 16480 16485
* 51 16427
* 1 16427
+ 16487 16488
* 51 16431
* 5 16431
+ 16490 16491
= 16492 1
+ 16427 16488
+ 16431 16491
= 16495 16481
= 16491 1
* 1 16426
+ 52 16498
* 5 16430
+ 13004 16500
= 16501 1
+ 1 16498
+ 5 16500
= 16504 8
= 16500 1
* 1 16425
+ 16222 16507
* 5 16429
+ 454 16509
= 16510 16292
* 5 8
+ 454 59
= 16512 16513
spec 73 1 13057
spec 16514 16222 16515
refl 16508
law 16517
subst 16511 16507 16230 16516 16518
spec 16514 16425 16515
subst 16506 16508 16231 16519 16520
refl 16503
law 16522
subst 16505 16498 16231 16521 16523
+ 1 16500
= 16501 16525
refl 16499
law 16527
subst 16526 52 1 13065 16528
subst 16502 16503 16434 16524 16529
spec 13072 16426 13073
subst 16497 16499 16434 16530 16531
refl 16494
law 16533
subst 16496 16488 16434 16532 16534
+ 1 16491
= 16492 16536
= 16490 1
* 51 16426
+ 15048 16539
* 51 16430
+ 15048 16541
= 16542 1
+ 51 16539
+ 51 16541
= 16545 246
= 16541 1
* 51 16425
+ 55 16548
* 51 16429
+ 247 16550
= 16551 1
+ 1 16548
+ 5 16550
= 16554 8
= 16550 1
* 51 16222
+ 55 16557
* 51 454
+ 247 16559
= 16560 1
+ 1 16557
+ 5 16559
= 16563 8
spec 56 16222 1739
refl 16562
law 16566
subst 16564 16557 16222 16565 16567
+ 1 16559
= 16560 16569
refl 16558
law 16571
subst 16570 55 1 13540 16572
subst 16561 16562 16425 16568 16573
spec 14400 1 14401
spec 14399 16222 16575
subst 16556 16558 16425 16574 16576
refl 16553
law 16578
subst 16555 16548 16425 16577 16579
+ 1 16550
= 16551 16581
refl 16549
law 16583
subst 16582 55 1 13540 16584
subst 16552 16553 16426 16580 16585
spec 14399 16425 16575
subst 16547 16549 16426 16586 16587
refl 16544
law 16589
subst 16546 16539 16426 16588 16590
+ 1 16541
= 16542 16592
refl 16540
law 16594
subst 16593 15048 51 15063 16595
subst 16543 16544 16427 16591 16596
spec 15070 16426 15071
subst 16538 16540 16427 16597 16598
refl 16489
law 16600
subst 16537 16487 16427 16599 16601
subst 16493 16494 16435 16535 16602
spec 13170 1 13171
spec 13169 16427 16604
subst 16433 16489 16435 16603 16605
subst 16433 16435 16236 16486 16606
* 246 16238
* 2877 16241
= 16609 13167
= 16241 1
* 246 246
* 2877 2877
= 16613 1
+ 246 16425
spec 14939 16425 15493
* 1 246
+ 15068 16617
* 51 2877
* 5 2877
+ 16619 16620
= 16621 1
+ 246 16617
+ 2877 16620
= 16624 14938
= 16620 1
+ 52 16222
+ 13004 454
+ 1 454
= 16628 16629
refl 16627
law 16631
subst 16630 52 1 13065 16632
spec 13072 1 13073
subst 16626 16627 16425 16633 16634
refl 16623
law 16636
subst 16625 16617 16425 16635 16637
+ 1 16620
= 16621 16639
= 16619 1
+ 15048 247
= 16642 1
+ 51 55
+ 51 247
= 16645 246
refl 16644
law 16647
subst 16646 55 1 13540 16648
+ 1 247
= 16642 16650
refl 15069
law 16652
subst 16651 15048 51 15063 16653
subst 16643 16644 246 16649 16654
spec 15070 1 15071
subst 16641 15069 246 16655 16656
refl 16618
law 16658
subst 16640 15068 246 16657 16659
subst 16622 16623 16615 16638 16660
spec 13169 246 16604
subst 16614 16618 16615 16661 16662
subst 16614 16615 16427 16616 16663
* 246 208
* 2877 6
= 16666 13167
refl 16665
law 16668
subst 16667 208 246 2924 16669
* 1 6
= 16241 16671
refl 16238
law 16673
subst 16672 208 246 2924 16674
subst 16611 16665 16612 16670 16675
subst 16611 16612 16427 16664 16676
refl 16608
law 16678
subst 16610 16238 16427 16677 16679
* 1 16241
= 16242 16681
refl 16239
law 16683
subst 16682 208 246 2924 16684
subst 16424 16608 16428 16680 16685
subst 16424 16428 16236 16607 16686
refl 16240
law 16688
subst 16423 16239 16236 16687 16689
subst 16245 16405 16246 16422 16690
subst 16245 16246 16237 16404 16691
subst 16244 16240 16237 16692 16689
+ 51 246
+ 51 16425
* 16694 16695
+ 51 2877
+ 51 16429
* 16697 16698
= 16699 1
+ 1 16434
+ 51 16701
+ 16695 16702
+ 5 16436
+ 51 16704
+ 16698 16705
= 16706 1
+ 16425 16702
+ 51 16708
+ 16429 16705
+ 51 16710
= 16711 246
= 16710 1
+ 16222 16702
+ 1 16714
+ 454 16705
+ 5 16716
= 16717 8
= 16716 1
+ 16222 16701
+ 51 16720
+ 454 16704
+ 51 16722
= 16723 246
= 16722 1
spec 16458 16434 16459
subst 16725 16452 16234 16463 16726
refl 16721
law 16728
subst 16724 16720 16234 16727 16729
spec 16294 16701 16301
subst 16719 16721 16262 16730 16731
refl 16715
law 16733
subst 16718 16714 16262 16732 16734
spec 16465 16702 16466
subst 16713 16715 16263 16735 16736
subst 16713 16263 16236 16264 16737
refl 16709
law 16739
subst 16712 16708 16236 16738 16740
+ 16698 1
+ 51 16464
= 16742 16743
spec 14940 16425 14941
spec 16744 16702 16745
subst 16707 16709 16237 16741 16746
* 51 16695
* 246 16695
+ 16748 16749
* 51 16698
* 2877 16698
+ 16751 16752
= 16753 1
+ 16695 16749
+ 16698 16752
= 16756 16742
= 16752 1
+ 1 16230
+ 16695 16759
+ 5 16247
+ 16698 16761
= 16762 1
+ 16425 16759
+ 51 16764
+ 16429 16761
+ 51 16766
= 16767 246
= 16766 1
+ 16222 16759
+ 1 16770
+ 454 16761
+ 5 16772
= 16773 8
spec 16458 16230 16459
refl 16771
law 16776
subst 16774 16770 16434 16775 16777
spec 16465 16759 16466
subst 16769 16771 16701 16778 16779
refl 16765
law 16781
subst 16768 16764 16701 16780 16782
spec 16744 16759 16745
subst 16763 16765 16702 16783 16784
* 1 16695
+ 16748 16786
* 5 16698
+ 16751 16788
= 16789 1
+ 16695 16786
+ 16698 16788
= 16792 16742
= 16788 1
+ 52 16507
+ 13004 16509
= 16796 1
+ 1 16507
+ 5 16509
= 16799 8
refl 16798
law 16801
subst 16800 16507 16230 16516 16802
+ 1 16509
= 16796 16804
refl 16795
law 16806
subst 16805 52 1 13065 16807
subst 16797 16798 16759 16803 16808
spec 13072 16425 13073
subst 16794 16795 16759 16809 16810
refl 16791
law 16812
subst 16793 16786 16759 16811 16813
+ 1 16788
= 16789 16815
= 16751 1
+ 15048 16548
+ 15048 16550
= 16819 1
+ 51 16548
+ 51 16550
= 16822 246
refl 16821
law 16824
subst 16823 16548 16425 16577 16825
= 16819 16581
refl 16818
law 16828
subst 16827 15048 51 15063 16829
subst 16820 16821 16695 16826 16830
spec 15070 16425 15071
subst 16817 16818 16695 16831 16832
refl 16787
law 16834
subst 16816 16748 16695 16833 16835
subst 16790 16791 16760 16814 16836
spec 13169 16695 16604
subst 16758 16787 16760 16837 16838
subst 16758 16760 16702 16785 16839
refl 16755
law 16841
subst 16757 16749 16702 16840 16842
+ 1 16752
= 16753 16844
refl 16750
law 16846
subst 16845 16748 16695 16833 16847
subst 16754 16755 16703 16843 16848
* 16697 1
+ 55 13167
= 16850 16851
spec 13170 246 13171
spec 16852 16695 16853
subst 16700 16750 16703 16849 16854
subst 16700 16703 16237 16747 16855
* 208 1
s 16857
* 16694 16858
* 16697 16227
= 16860 16850
= 16227 1
+ 16425 51
+ 16429 51
= 16864 1
+ 51 16222
+ 1 16866
spec 2935 16222 2937
+ 16222 51
+ 1 16869
+ 454 51
+ 5 16871
= 16872 8
= 16292 16629
spec 15 16222 1739
spec 16874 51 16875
refl 16870
law 16877
subst 16873 16869 16866 16876 16878
spec 16465 51 16466
subst 16865 16870 16867 16879 16880
subst 16865 16867 16695 16868 16881
s 16425
= 1 16864
+ 16425 0
s 16885
+ 16429 0
s 16887
= 16888 208
add0 16425
law 16890
refl 16886
law 16892
subst 16889 16885 16425 16891 16893
addS 16425 0
law 16895
subst 16865 16886 16883 16894 16896
refl 16863
law 16898
subst 16884 16863 16883 16897 16899
= 16227 208
= 16226 1
* 246 1
* 2877 5
= 16904 1
+ 55 16222
+ 247 454
= 16907 16629
refl 16906
law 16909
subst 16908 55 1 13540 16910
spec 13169 1 16604
subst 16905 16906 16425 16911 16912
= 16226 64
refl 16857
law 16915
subst 16914 208 246 2924 16916
subst 16902 16903 16425 16913 16917
refl 16858
law 16919
subst 16901 16857 16425 16918 16920
subst 16862 16883 16863 16900 16921
subst 16862 16863 16695 16882 16922
refl 16859
law 16924
subst 16861 16858 16695 16923 16925
* 1 16227
= 16228 16927
s 208
= 294 1
+ 246 51
+ 2877 51
= 16932 1
+ 51 2902
+ 51 2905
= 16935 246
refl 16934
law 16937
subst 16936 2902 246 2904 16938
spec 14939 51 15493
subst 16933 16934 16694 16939 16940
s 246
= 1 16932
+ 246 0
s 16944
+ 2877 0
s 16946
= 16947 208
add0 246
law 16949
refl 16945
law 16951
subst 16948 16944 246 16950 16952
addS 246 0
law 16954
subst 16933 16945 16942 16953 16955
refl 16931
law 16957
subst 16943 16931 16942 16956 16958
= 294 208
refl 16929
law 16961
subst 16960 208 246 2924 16962
subst 16930 16942 16931 16959 16963
subst 16930 16931 16694 16941 16964
* 16929 16858
refl 16966
law 16967
subst 16928 16929 16694 16965 16968
subst 16229 16859 16696 16926 16969
subst 16229 16696 16237 16856 16970
subst 16229 16237 16240 16693 16971
subst 16225 208 5 7412 16972
mp 16218 16219 16973
intro 16974
mp 16215 1739 16975
intro 16976
gen 16977
mp 211 7405 16978
intro 16979
dne 16980
intro 16981
gen 16982
mp 462 16209 16983
intro 16984
spec 213 1 1739
mp 207 16986 5527
intro 16987
gen 16988
mp 453 16985 16989
intro 16990
imp 440 89
all 16992
= 11630 17
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
imp 726 16998
imp 16999 89
imp 17000 89
all 17001
imp 17002 89
* 208 5
spec 430 17004 1739
spec 17003 17 17005
imp 734 89
all 17007
imp 17008 89
spec 17007 1 1739
imp 11637 734
* 496 1
+ 17012 5
= 17013 281
imp 17014 89
all 17015
imp 17016 89
imp 17017 89
imp 9136 17018
imp 17019 89
imp 17020 9145
all 17021
= 433 629
imp 17023 89
all 17024
imp 17025 89
imp 17026 89
imp 271 17027
imp 17028 89
= 629 273
imp 17030 89
all 17031
imp 17032 89
imp 17033 89
imp 271 17034
imp 17035 89
imp 17029 17036
all 17037
all 17038
spec 444 127 1739
spec 17039 17 17040
spec 17022 5 17041
spec 17011 1 17042
mp 440 17043 1739
mp 280 17010 17044
intro 17045
mp 17009 1739 17046
intro 17047
gen 17048
mp 16993 17006 17049
intro 17050
dne 17051
gen 17052
gen 17053
gen 17054
mp 451 16991 17055
intro 17056
mp 439 1739 11776
intro 17058
dne 17059
mp 271 1739 17060
mp 437 1739 1739
intro 17062
intro 17063
mp 439 1739 17064
intro 17065
dne 17066
spec 575 1 1739
= 1 11789
subst 17069 433 142 1739 11797
subst 5229 433 273 11798 17070
mp 274 17068 17071
intro 17072
mp 577 1739 17073
intro 17074
gen 17075
mp 436 17067 17076
intro 17077
dne 17078
mp 277 17061 17079
intro 17080
intro 17081
gen 17082
gen 17083
gen 17084
gen 17085
mp 445 17057 17086
intro 17087
= 419 183
imp 17089 89
all 17090
imp 17091 89
imp 17092 89
imp 417 17093
imp 17094 89
imp 17095 89
all 17096
imp 17097 89
imp 429 17098
all 17099
= 7417 0
imp 17101 89
all 17102
imp 17103 89
imp 17104 89
imp 7416 17105
imp 17106 89
imp 17107 89
all 17108
imp 17109 89
ind 429
+ 58 0
= 17112 0
imp 17113 89
all 17114
imp 17115 89
imp 17116 89
imp 350 17117
imp 17118 89
spec 17108 0 1739
mp 350 1739 15448
* 208 0
+ 17122 0
= 17123 0
spec 17114 0 1739
* 6 0
+ 17126 0
= 17127 1
mul0 208
law 17129
add0 17122
law 17131
subst 17128 17122 0 17130 17132
mp 17124 17125 17133
intro 17134
mp 17116 17121 17135
intro 17136
mp 17119 17120 17137
intro 17138
mp 17110 17111 17139
+ 681 5
= 17141 413
imp 17142 89
all 17143
imp 17144 89
imp 17145 89
imp 4274 17146
imp 17147 89
imp 17148 89
all 17149
imp 17150 89
mp 423 1739 1739
intro 17152
intro 17153
mp 425 1739 17154
intro 17155
dne 17156
+ 11829 5
= 17158 671
imp 17159 89
all 17160
imp 17161 89
imp 17162 89
imp 7443 17163
imp 17164 89
imp 17165 89
all 17166
imp 17167 89
= 6 413
imp 17169 89
= 9372 671
imp 17171 89
all 17172
imp 17173 89
+ 681 183
= 17175 413
imp 17176 89
all 17177
imp 17178 89
imp 17179 89
imp 17174 17180
imp 17181 89
spec 17166 6 1739
imp 8194 89
= 941 5
imp 17185 89
all 17186
imp 17187 89
imp 17184 17188
imp 4290 17189
spec 225 6 1739
spec 17190 413 17191
mp 10976 17192 1739
mp 17170 17193 1739
mp 17174 1739 17194
+ 418 6
= 17196 183
spec 17177 1 1739
+ 678 183
= 17199 1
s 419
s 11819
= 17202 208
refl 17201
law 17204
subst 17203 419 17 1739 17205
addS 418 5
law 17207
subst 17200 17201 183 17206 17208
mp 17197 17198 17209
intro 17210
mp 17179 17195 17211
intro 17212
mp 17182 17183 17213
intro 17214
mp 17168 1739 17215
intro 17216
+ 681 0
= 17218 413
imp 17219 89
all 17220
imp 17221 89
imp 17222 89
imp 5166 17223
imp 17224 89
spec 17166 0 1739
spec 350 127 1739
mp 5166 1739 17227
* 413 208
+ 17229 0
= 17230 183
spec 17220 208 1739
+ 12243 0
= 17233 1
+ 418 413
= 12088 1
+ 64 1
+ 64 183
= 17237 17238
= 1 671
subst 2148 6 413 1739 8202
refl 413
law 17242
subst 17240 413 6 17241 17243
+ 58 6
refl 17245
law 17246
subst 17239 6 413 17244 17247
subst 17236 17196 183 17209 17248
mulS 413 1
law 17250
add0 17229
law 17252
subst 17234 17229 17235 17251 17253
subst 17234 17235 183 17249 17254
mp 17231 17232 17255
intro 17256
mp 17222 17228 17257
intro 17258
mp 17225 17226 17259
intro 17260
mp 17168 1739 17261
intro 17262
mp 17170 17217 17263
intro 17264
dne 17265
mp 17168 1739 17266
intro 17267
gen 17268
mp 422 17157 17269
intro 17270
dne 17271
intro 17272
mp 425 1739 11979
intro 17274
dne 17275
mp 417 17273 17276
mp 17151 1739 17277
intro 17278
gen 17279
mp 428 1739 17280
intro 17281
dne 17282
intro 17283
gen 17284
mp 17100 17140 17285
gen 17286
mp 431 17088 17287
intro 17288
= 8 413
imp 17290 89
all 17291
imp 17292 89
imp 17293 398
imp 359 17294
all 17295
imp 17296 402
imp 17297 89
imp 17298 89
imp 359 17299
imp 17300 89
imp 17301 89
all 17302
imp 17303 89
imp 410 17304
all 17305
imp 1194 398
imp 359 17307
all 17308
imp 17309 215
imp 17310 89
imp 17311 89
imp 359 17312
imp 17313 89
imp 17314 89
all 17315
imp 17316 89
ind 410
= 59 183
imp 17319 89
all 17320
imp 17321 89
imp 1194 17322
imp 359 17323
all 17324
imp 117 89
imp 17325 17326
imp 17327 89
imp 17328 89
imp 350 17329
imp 17330 89
spec 17315 208 1739
= 246 0
imp 17333 89
all 17334
imp 17335 89
spec 196 0 1739
spec 5175 1 5176
spec 5174 0 17338
mp 359 17339 1739
mp 1194 17340 1739
mp 17336 17337 17341
intro 17342
dne 17343
intro 17344
intro 17345
gen 17346
mp 17325 1739 17347
mp 117 17348 11612
intro 17349
mp 17328 17121 17350
intro 17351
mp 17331 17332 17352
intro 17353
mp 17317 17318 17354
= 8 671
imp 17356 89
all 17357
imp 17358 89
imp 17359 398
imp 359 17360
all 17361
imp 745 89
imp 17362 17363
imp 17364 89
imp 17365 89
imp 359 17366
imp 17367 89
imp 17368 89
all 17369
imp 17370 89
* 5 183
= 246 17372
imp 17373 89
all 17374
imp 17375 89
* 17 413
= 59 17377
imp 17378 89
all 17379
imp 17380 89
imp 17293 17381
imp 359 17382
all 17383
= 128 17372
imp 17385 89
all 17386
imp 17387 89
imp 17388 89
imp 17384 17389
imp 17390 89
imp 17391 89
imp 17376 17392
imp 17393 89
spec 17369 16671 1739
spec 366 1 1739
spec 365 6 17396
mp 359 17397 1739
spec 350 5 1739
mp 5547 17398 17399
mp 17376 1739 17400
imp 2148 89
spec 3459 183 3461
imp 478 289
imp 359 17404
spec 17405 1 1739
mp 359 17406 1739
spec 381 17 4275
spec 224 183 12340
mp 17293 17409 1739
mp 17402 17410 1739
mp 417 17408 17411
mp 394 17407 17412
mp 398 17403 17413
mp 17381 1739 17414
intro 17415
= 64 17372
spec 17379 5 1739
= 3554 17377
subst 1153 1 183 1739 5524
* 1 413
= 418 17421
spec 66 183 1739
spec 17422 5 17423
subst 17419 183 1 17420 17424
mp 17417 17418 17425
intro 17426
mp 17381 1739 17427
intro 17428
mp 17402 17416 17429
intro 17430
dne 17431
intro 17432
intro 17433
gen 17434
mp 17384 1739 17435
= 8 17372
imp 17437 89
all 17438
imp 17439 89
spec 10774 1 10775
spec 12488 16671 17441
mp 136 17442 1739
spec 389 1 1739
spec 388 6 17444
mp 5547 17445 17399
mp 17440 17443 17446
mp 17388 17436 17447
intro 17448
mp 17391 17401 17449
intro 17450
mp 17394 17395 17451
intro 17452
intro 17453
mp 136 1739 1739
intro 17455
intro 17456
mp 403 1739 17457
intro 17458
dne 17459
mp 136 17454 17460
intro 17461
mp 401 1739 1739
intro 17463
intro 17464
mp 403 1739 17465
intro 17466
dne 17467
mp 401 17462 17468
intro 17469
mp 404 1739 1739
intro 17471
intro 17472
mp 406 1739 17473
intro 17474
dne 17475
mp 404 17470 17476
intro 17477
mp 406 1739 10942
intro 17479
dne 17480
mp 359 17478 17481
intro 17482
mp 407 17483 1739
mp 17371 1739 17484
intro 17485
gen 17486
mp 409 1739 17487
intro 17488
dne 17489
intro 17490
gen 17491
mp 17306 17355 17492
gen 17493
mp 412 17289 17494
intro 17495
+ 3474 1
= 17497 69
imp 17498 89
all 17499
imp 17500 89
= 25 3474
imp 17502 89
all 17503
imp 17504 89
= 128 13813
imp 17506 89
all 17507
imp 17508 89
+ 13813 1
= 17510 5
imp 17511 89
all 17512
imp 17513 89
imp 17514 136
imp 17509 17515
spec 12489 13004 12490
spec 17516 59 17517
= 5 13004
spec 12343 13004 12344
= 1 3474
refl 13004
law 17522
subst 17521 13004 5 13029 17523
mp 17519 17520 17524
mp 17505 17518 17525
= 17510 163
imp 17527 89
all 17528
imp 17529 89
imp 359 17530
imp 4159 17531
= 162 1342
imp 17533 89
all 17534
imp 17535 89
imp 123 17536
imp 12537 17537
all 17538
= 4754 163
imp 17540 89
all 17541
imp 17542 89
imp 123 17543
imp 5219 17544
all 17545
all 17546
spec 172 5 1739
spec 17547 5 17548
spec 17539 51 17549
spec 17532 1 17550
mp 4155 17551 4181
mp 359 17552 1739
mp 17501 17526 17553
intro 17554
gen 17555
gen 17556
mp 390 17496 17557
intro 17558
+ 2940 1
= 17560 2905
imp 17561 89
all 17562
imp 17563 89
= 6926 18
imp 17565 89
all 17566
imp 17567 89
imp 17568 12486
all 17569
spec 181 5 1739
spec 17570 1 17571
spec 179 51 17572
= 184 2905
imp 17574 89
all 17575
imp 17576 89
= 17560 183
imp 17578 89
all 17579
imp 17580 89
+ 13964 1
= 17582 413
imp 17583 89
all 17584
imp 17585 89
= 17582 5
imp 17587 89
all 17588
imp 17589 89
imp 4290 17590
imp 17586 17591
+ 13178 1
= 17593 17
imp 17594 89
all 17595
imp 17596 89
= 17593 5
imp 17598 89
all 17599
imp 17600 89
imp 123 17601
imp 17597 17602
all 17603
spec 140 2905 1739
spec 17604 6 17605
spec 17592 2902 17606
= 2905 6
imp 15473 17590
spec 125 2905 1739
spec 17609 6 17610
subst 2148 6 2877 15486 8202
subst 15473 2877 6 17612 2943
mp 17608 17611 17613
mp 17581 17607 17614
= 7 2905
imp 17616 89
all 17617
imp 17618 89
imp 201 4290
imp 5237 17620
spec 8553 208 8554
spec 17621 2902 17622
mp 188 17623 1739
= 208 2902
imp 2901 201
spec 125 208 1739
spec 17626 2902 17627
subst 2906 2902 246 2904 2922
subst 2901 246 2902 17629 2924
mp 17625 17628 17630
mp 17619 17624 17631
mp 17577 17615 17632
mp 17564 17573 17633
intro 17634
gen 17635
gen 17636
mp 383 17559 17637
intro 17638
= 1344 463
imp 17640 89
all 17641
imp 17642 89
* 127 64
= 17644 69
spec 17641 64 1739
* 142 3309
= 17647 1
* 368 5
* 1342 17
= 17650 3554
refl 17649
law 17652
subst 17651 368 17 1739 17653
= 1 17650
spec 4086 5 4087
subst 17655 17649 17644 17656 17653
subst 17648 17649 69 17654 17657
mp 17645 17646 17658
intro 17659
mp 17643 1739 17660
intro 17661
gen 17662
mp 371 1739 17663
intro 17664
dne 17665
intro 17666
gen 17667
gen 17668
gen 17669
mp 380 17639 17670
intro 17671
+ 15048 1
= 17673 69
imp 17674 89
all 17675
imp 17676 89
= 246 15048
imp 17678 89
all 17679
imp 17680 89
= 17673 5
imp 17682 89
all 17683
imp 17684 89
imp 17685 359
imp 17681 17686
spec 5175 15048 5176
spec 17687 59 17688
= 51 15048
imp 2351 359
spec 125 51 1739
spec 17691 15048 17692
= 1 15048
refl 15048
law 17695
subst 17694 15048 51 15063 17696
mp 17690 17693 17697
mp 17681 17689 17698
= 17673 163
imp 17700 89
all 17701
imp 17702 89
imp 359 17703
imp 604 17704
= 12548 1342
imp 17706 89
all 17707
imp 17708 89
imp 123 17709
imp 474 17710
all 17711
spec 12563 5 12564
spec 17712 51 17713
spec 17705 1 17714
mp 355 17715 1739
mp 359 17716 1739
mp 17677 17699 17717
intro 17718
intro 17719
gen 17720
gen 17721
mp 367 17672 17722
intro 17723
gen 5553
mp 351 17724 17725
intro 17726
= 0 254
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
imp 252 17732
imp 17733 89
= 0 304
imp 17735 89
all 17736
imp 17737 89
imp 17738 89
imp 302 17739
imp 17740 89
imp 3370 17741
imp 3370 89
= 0 318
imp 17744 89
all 17745
imp 17746 89
imp 17747 89
imp 317 17748
imp 17749 89
imp 17743 17750
imp 17751 89
imp 17742 17752
imp 17753 89
imp 11004 17754
imp 265 17755
all 17756
all 17757
imp 17734 89
imp 17758 17759
imp 17760 89
imp 17761 89
imp 17734 17762
imp 17763 89
imp 17764 89
all 17765
imp 17766 89
spec 343 0 1739
* 51 0
s 17769
= 246 17770
imp 17771 89
all 17772
imp 17773 89
* 1 17770
+ 17775 0
= 0 17776
imp 17777 89
all 17778
imp 17779 89
imp 17780 89
imp 17774 17781
imp 17782 89
* 183 0
s 17784
= 7 17785
imp 17786 89
all 17787
imp 17788 89
* 1 17785
+ 17790 5
= 0 17791
imp 17792 89
all 17793
imp 17794 89
imp 17795 89
imp 17789 17796
imp 17797 89
* 296 0
s 17799
= 295 17800
imp 17801 89
all 17802
imp 17803 89
* 1 17800
+ 17805 6
= 0 17806
imp 17807 89
all 17808
imp 17809 89
imp 17810 89
imp 17804 17811
imp 17812 89
imp 897 17813
= 7 17800
imp 17815 89
all 17816
imp 17817 89
+ 17805 5
= 0 17819
imp 17820 89
all 17821
imp 17822 89
imp 17823 89
imp 17818 17824
imp 17825 89
imp 898 17826
imp 17827 89
imp 17814 17828
imp 17829 89
imp 17798 17830
imp 265 17831
all 17832
all 17833
imp 17783 89
imp 17834 17835
imp 17836 89
imp 17837 89
imp 17783 17838
imp 17839 89
spec 17765 0 1739
+ 51 0
= 17842 17770
spec 17772 0 1739
= 17842 1
= 1 17770
= 17770 208
mul0 51
law 17848
refl 17770
law 17850
subst 17847 17769 0 17849 17851
subst 17846 17770 51 17852 17851
add0 51
law 17854
subst 17845 51 17770 17853 17855
mp 17843 17844 17856
intro 17857
mp 17774 1739 17858
* 0 17770
+ 17860 0
= 0 17861
spec 17778 0 1739
= 1 17861
= 17861 1
+ 0 0
add0 0
law 17867
= 17861 2908
= 17860 1
* 0 51
spec 49 51 1739
= 17860 48
refl 17860
law 17874
subst 17873 17770 51 17852 17875
subst 17870 17871 0 17872 17876
refl 17861
law 17878
subst 17869 17860 0 17877 17879
subst 17865 17866 0 17868 17880
subst 17864 17861 0 17881 17879
mp 17862 17863 17882
intro 17883
mp 17780 17859 17884
intro 17885
mp 17783 1739 17886
mp 17834 1739 11032
mp 17783 17888 17886
intro 17889
mp 17837 17887 17890
intro 17891
mp 17840 17841 17892
intro 17893
mp 17767 17768 17894
intro 17895
gen 17896
mp 346 17727 17897
intro 17898
imp 132 89
= 236 235
= 235 3931
imp 17902 4346
imp 15453 17903
= 3931 236
imp 17905 1453
imp 12486 17906
all 17907
spec 241 5 1739
spec 17908 17 17909
spec 17904 1 17910
imp 17363 478
spec 221 17 1739
spec 17912 5 17913
mp 17900 17914 1739
mp 490 17911 17915
* 127 6
= 1 17917
refl 235
law 17919
subst 17918 235 236 1739 17920
mp 17901 17916 17921
subst 1242 5 17 17922 3897
mp 37 1739 17923
intro 17924
= 3931 235
imp 17926 8116
imp 147 17927
* 142 208
= 17929 236
imp 17930 4974
imp 6945 17931
all 17932
spec 241 17 1739
spec 17933 5 17934
spec 17928 1 17935
mp 132 17936 1739
mp 237 17937 1739
mp 37 1739 17938
intro 17939
mp 17900 17925 17940
intro 17941
dne 17942
intro 17943
gen 17944
gen 17945
gen 17946
mp 245 17899 17947
intro 17948
= 16671 0
= 142 143
= 1 13182
refl 4697
law 17953
subst 17952 4697 127 4699 17954
subst 17951 0 1 5525 17955
subst 7037 128 17 1739 17956
intro 17957
= 17237 0
= 13644 0
imp 17960 206
spec 233 64 1739
spec 17961 1 17962
+ 3309 5
= 17964 1
= 1 17372
mulS 1 5
law 17967
refl 16671
law 17969
subst 17966 16671 17237 17968 17970
subst 17965 16671 0 1739 17971
mp 17959 17963 17972
mp 206 17958 17973
intro 17974
+ 17917 16671
+ 17917 0
= 17976 17977
+ 1 17372
= 17979 2908
= 17372 0
imp 17980 17981
+ 1 17377
= 17983 13
= 17377 5
imp 17984 17985
all 17986
spec 46 16671 1739
spec 17987 0 17988
spec 17982 17917 17989
* 142 183
+ 17991 17372
= 17992 1
* 128 6
* 6793 183
= 17995 1
* 17 6
* 127 183
= 17998 1
+ 17991 0
= 1 18000
add0 17917
law 18002
refl 17977
law 18004
subst 18001 17977 17917 18003 18005
= 1 17991
refl 17917
law 18008
subst 18007 17917 17997 1739 18009
subst 17999 17917 17977 18006 18010
* 1 183
= 17995 18012
refl 17994
law 18014
subst 18013 128 17 1739 18015
subst 17996 17997 17977 18011 18016
+ 3665 127
+ 64 18018
+ 1 18019
= 1 17995
* 1996 2877
+ 5 142
* 18023 15463
= 18024 1
+ 1 64
+ 18026 18018
+ 15716 1
+ 5 13644
= 18028 18029
spec 22 64 2949
spec 18030 18018 18031
* 1 2877
* 127 2877
+ 18033 18034
* 5 15463
* 142 15463
+ 18036 18037
= 18038 1
+ 18026 18034
+ 15716 18037
= 18041 18028
= 18037 1
+ 127 3665
spec 6034 3665 6035
+ 13813 163
+ 3502 161
= 18047 1
+ 127 163
+ 142 161
= 18050 143
refl 18049
law 18052
subst 18051 163 3665 3980 18053
= 18047 16018
spec 53 127 1739
refl 18046
law 18057
subst 18055 13813 127 18056 18058
subst 18048 18049 18044 18054 18059
* 142 246
+ 3502 1344
= 18061 18062
spec 15786 51 15787
spec 18063 5 18064
subst 18043 18046 18044 18060 18065
subst 18043 18044 18018 18045 18066
refl 18040
law 18068
subst 18042 18034 18018 18067 18069
+ 1 18037
= 18038 18071
= 18036 1
+ 52 64
+ 13004 3309
+ 1 3309
= 18075 18076
refl 18074
law 18078
subst 18077 52 1 13065 18079
spec 13072 5 13073
subst 18073 18074 18026 18080 18081
refl 18035
law 18083
subst 18072 18033 18026 18082 18084
subst 18039 18040 18027 18070 18085
* 18023 1
+ 59 1344
= 18087 18088
spec 79 127 13083
spec 18089 2877 18090
subst 18025 18035 18027 18086 18091
subst 18025 18027 18020 18032 18092
* 1996 6
* 18023 183
= 18095 18087
refl 18094
law 18097
subst 18096 6 2877 15486 18098
spec 6034 1 6035
subst 18013 128 1996 18100 18015
subst 17996 18094 18022 18099 18101
subst 17996 18022 18020 18093 18102
subst 18021 17994 18020 18103 18015
+ 18018 18026
+ 1570 142
+ 18106 15716
= 18107 1
+ 64 127
+ 1 18109
+ 3665 18110
+ 3309 142
+ 5 18112
+ 1570 18113
= 18114 1
+ 3665 18109
+ 1 18116
+ 1570 18112
+ 5 18118
= 18119 8
+ 1570 13644
+ 3309 14925
= 18121 18122
spec 15910 64 15911
spec 18123 127 18124
refl 18117
law 18126
subst 18120 18116 18019 18125 18127
spec 15910 1 15911
spec 14927 18109 18129
subst 18115 18117 18020 18128 18130
+ 127 18026
+ 3665 18132
+ 142 15716
+ 1570 18134
= 18135 14925
= 18134 1
+ 127 64
+ 1 18138
+ 142 3309
+ 5 18140
= 18141 8
spec 6034 64 6035
refl 18139
law 18144
subst 18142 18138 18109 18143 18145
spec 13415 64 13416
subst 18137 18139 18110 18146 18147
refl 18133
law 18149
subst 18136 18132 18110 18148 18150
+ 18106 1
+ 1570 143
= 18152 18153
+ 3624 5
+ 18155 1
= 18156 15906
all 18157
spec 23 3665 1739
spec 18158 127 18159
spec 18154 18026 18160
subst 18108 18133 18111 18151 18161
subst 18108 18111 18020 18131 18162
+ 18018 16671
+ 18106 17372
= 18165 18152
= 17372 1
= 17372 59
subst 18168 6 2877 15486 17970
subst 18167 18033 18026 18082 18169
refl 18164
law 18171
subst 18166 16671 18026 18170 18172
= 17992 17979
= 17991 1
= 17991 1344
subst 18176 6 2877 15486 18009
subst 18175 18034 18018 18067 18177
refl 17976
law 18179
subst 18174 17917 18018 18178 18180
subst 17993 18164 18105 18173 18181
subst 17993 18105 18020 18163 18182
subst 17993 18020 17994 18104 18183
subst 17993 17994 17977 18017 18184
mp 17978 17990 18185
mp 17950 17975 18186
mp 8116 1739 18187
intro 18188
gen 18189
mp 131 1739 18190
intro 18191
dne 18192
intro 18193
intro 18194
gen 18195
gen 18196
gen 18197
mp 242 17949 18198
intro 18199
= 2872 0
= 208 0
imp 18201 18202
imp 232 18203
all 18204
= 2908 0
imp 18206 5501
ind 232
mp 18207 18208 5517
= 9 0
nz 8
law 18211
addS 5 1
law 18213
subst 2874 2872 9 18214 2926
subst 2870 2872 0 1739 18215
mp 18210 18212 18216
intro 18217
dne 18218
intro 18219
intro 18220
gen 18221
mp 18205 18209 18222
gen 18223
mp 234 18200 18224
intro 18225
spec 8553 1 8554
spec 4292 5 18227
spec 9712 1 9713
mp 123 18229 1739
mp 202 18230 1739
mp 201 18228 18231
mp 219 18232 1739
mp 11013 11014 18233
intro 18234
dne 18235
intro 18236
intro 18237
gen 18238
gen 18239
mp 230 18226 18240
intro 18241
mp 207 16986 1739
= 672 127
imp 18244 89
all 18245
imp 18246 89
spec 18245 1 1739
+ 671 5
= 18249 1
= 1 148
refl 150
law 18252
subst 18251 150 17 1739 18253
subst 1222 17 150 18254 2721
= 18249 143
+ 51 1996
+ 127 208
+ 142 6
= 1 18259
= 18259 1
+ 127 246
+ 142 2877
= 18263 1
+ 51 128
+ 51 6793
= 18266 246
refl 18265
law 18268
subst 18267 128 1996 18100 18269
+ 142 246
+ 51 143
= 18271 18272
spec 13405 51 13406
spec 18273 1 18274
subst 18264 18265 18257 18270 18275
= 18259 143
refl 18258
law 18278
subst 18277 208 246 2924 18279
subst 18261 18262 18257 18276 18280
subst 18260 18258 18257 18281 18279
+ 13768 1
+ 13149 5
= 18284 1
+ 13149 1
= 18286 18272
spec 14940 127 14941
spec 18287 1 18288
subst 18285 18265 18257 18270 18289
= 18249 13
refl 775
law 18292
subst 18291 413 13768 13979 18293
subst 18250 18283 18257 18290 18294
subst 18250 18257 18258 18282 18295
subst 18256 208 5 7412 18296
subst 18250 150 17 18255 18297
mp 4283 18248 18298
intro 18299
mp 18247 1739 18300
intro 18301
gen 18302
mp 211 18243 18303
intro 18304
dne 18305
mp 4286 1739 18306
intro 18307
= 127 128
= 1 4697
refl 15474
law 18311
subst 18310 15474 17 15856 18312
subst 18309 0 1 5525 18313
subst 4952 25 5 1739 18314
mp 37 1739 18315
intro 18316
dne 18317
mp 4286 1739 18318
intro 18319
mp 207 18308 18320
intro 18321
dne 18322
mp 4286 1739 18323
intro 18324
gen 18325
mp 122 1739 18326
intro 18327
dne 18328
intro 18329
intro 18330
gen 18331
gen 18332
mp 226 18242 18333
intro 18334
imp 201 89
= 8 183
imp 18337 89
all 18338
imp 18339 89
imp 18336 18340
all 18341
imp 221 18342
all 18343
imp 112 89
imp 18345 1194
all 18346
ind 221
mp 112 1739 5454
intro 18349
dne 18350
intro 18351
gen 18352
mp 18347 18348 18353
spec 190 1 1739
spec 189 17 18355
spec 17912 1 1739
imp 745 5198
spec 190 17 1739
spec 18358 1 18359
mp 136 18360 1739
subst 5170 208 5 7412 18361
mp 4286 1739 18362
intro 18363
mp 402 18357 18364
mp 394 18356 18365
subst 17359 208 5 7412 18366
mp 4190 1739 18367
intro 18368
gen 18369
mp 211 18243 18370
intro 18371
dne 18372
mp 18340 1739 18373
intro 18374
spec 112 6 1739
subst 17293 0 1 5525 18376
mp 18340 1739 18377
intro 18378
mp 207 18375 18379
intro 18380
dne 18381
intro 18382
gen 18383
intro 18384
gen 18385
mp 18344 18354 18386
mp 222 18335 18387
intro 18388
imp 18202 89
= 6 208
imp 18391 89
all 18392
imp 18393 89
imp 18390 18394
imp 213 18395
all 18396
imp 5501 89
= 0 208
imp 18399 89
all 18400
imp 18401 89
imp 18398 18402
ind 213
mp 5501 1739 4318
intro 18405
dne 18406
intro 18407
mp 18403 18404 18408
= 208 208
spec 18392 1 1739
refl 208
law 18412
mp 18410 18411 18413
intro 18414
intro 18415
intro 18416
gen 18417
mp 18397 18409 18418
mp 214 18389 18419
intro 18420
mp 201 18228 1739
spec 125 1 1739
spec 124 5 18423
subst 1242 5 1 1739 3897
mp 1153 18424 18425
mp 219 18422 18426
mp 11013 11014 18427
intro 18428
intro 18429
gen 18430
gen 18431
mp 205 18421 18432
intro 18433
nz 1
law 18435
= 2872 2910
+ 1 6
= 18438 2908
= 6 0
imp 18439 18440
+ 1 183
= 18442 13
= 183 5
imp 18443 18444
all 18445
spec 46 208 1739
spec 18446 0 18447
spec 18441 5 18448
= 1 15474
refl 2910
law 18451
subst 18450 2910 5 5952 18452
subst 15462 5 2910 18453 1739
subst 2875 2871 7 15491 2928
subst 2875 7 2910 18454 18455
mp 18437 18449 18456
mp 18202 18436 18457
mp 89 1739 18458
intro 18459
gen 18460
mp 194 1739 18461
intro 18462
dne 18463
intro 18464
gen 18465
mp 197 18434 18466
intro 18467
spec 5235 1 1739
+ 413 5
= 18470 208
= 1 150
refl 25
law 18473
subst 18472 25 5 1739 18474
subst 1242 5 25 18475 3897
= 18470 1
+ 51 42
s 25
s 150
= 1 18480
= 18480 1
+ 42 51
+ 6411 51
= 18484 1
+ 1 15463
spec 2935 17 2937
+ 1 2940
+ 5 13964
= 18489 8
refl 18488
law 18491
subst 18490 2940 15463 15851 18492
+ 6411 1
= 18494 2893
spec 22 17 2949
spec 18495 51 18496
subst 18485 18488 18486 18493 18497
subst 18485 18486 18478 18487 18498
s 42
= 1 18484
+ 42 0
s 18502
+ 6411 0
s 18504
= 18505 208
add0 42
law 18507
refl 18503
law 18509
subst 18506 18502 42 18508 18510
addS 42 0
law 18512
subst 18485 18503 18500 18511 18513
refl 18483
law 18515
subst 18501 18483 18500 18514 18516
= 18480 208
refl 18479
law 18519
subst 18518 25 42 6448 18520
subst 18482 18500 18483 18517 18521
subst 18482 18483 18478 18499 18522
subst 18481 18479 18478 18523 18520
+ 13768 5
= 18525 1
+ 51 150
= 18527 246
refl 2890
law 18529
subst 18528 25 42 6448 18530
= 18283 18265
spec 14940 17 14941
spec 18532 1 18533
subst 18526 2890 18478 18531 18534
= 18470 13
refl 184
law 18537
subst 18536 183 15463 15866 18538
subst 18477 15466 18478 18535 18539
subst 18477 18478 18479 18524 18540
subst 18471 25 5 18476 18541
mp 185 18469 18542
intro 18543
mp 5237 1739 18544
intro 18545
gen 18546
mp 122 1739 18547
intro 18548
dne 18549
intro 18550
gen 18551
gen 18552
mp 191 18468 18553
intro 18554
spec 145 1 1739
+ 128 5
= 18557 18
= 6926 128
= 6793 127
imp 18559 18560
= 10469 8
= 10468 5
imp 18562 18563
all 18564
spec 40 128 1739
spec 18565 17 18566
spec 18561 5 18567
+ 6793 17
= 18569 1
+ 1 6411
+ 148 5
= 1 18572
= 18572 1
+ 6712 5
= 18575 1
+ 5 1996
spec 32 127 13265
+ 17 6793
= 18579 25
refl 2893
law 18581
subst 18580 128 1996 18100 18582
+ 6712 1
+ 17 143
= 18584 18585
spec 12913 127 12914
spec 18586 1 18587
subst 18576 2893 18577 18583 18588
subst 18576 18577 18571 18578 18589
= 18572 13
refl 174
law 18592
subst 18591 150 6411 6737 18593
subst 18574 18494 18571 18590 18594
subst 18573 174 18571 18595 18593
+ 1996 5
+ 18023 17
= 18598 1
+ 1 150
+ 5 148
= 18601 8
refl 18600
law 18603
subst 18602 150 6411 6737 18604
+ 18023 1
= 18606 13414
spec 22 127 2949
spec 18607 5 18608
subst 18599 18600 18571 18605 18609
= 18569 42
refl 18557
law 18612
subst 18611 128 1996 18100 18613
subst 18570 18597 18571 18610 18614
subst 18570 18571 174 18596 18615
subst 18570 174 18 1739 18616
mp 18558 18568 18617
mp 129 18556 18618
intro 18619
mp 147 1739 18620
intro 18621
gen 18622
mp 177 1739 18623
intro 18624
dne 18625
intro 18626
gen 18627
gen 18628
gen 18629
mp 182 18555 18630
intro 18631
+ 3935 1
= 18633 161
imp 18634 89
all 18635
imp 18636 89
+ 2319 1
= 18638 3935
imp 18639 89
all 18640
imp 18641 89
+ 3665 1344
+ 3935 18643
= 18644 161
spec 18640 18643 1739
+ 1570 64
+ 2319 18647
= 18648 3313
= 1 12805
refl 586
law 18651
subst 18650 586 142 1739 18652
subst 4766 142 586 18653 5360
* 12805 5
+ 1570 18655
+ 2319 18656
* 12805 1
= 18657 18658
= 1 6793
refl 128
law 18661
subst 18660 128 17 1739 18662
subst 1222 17 128 18663 2721
= 18657 1
+ 3665 3624
+ 3951 18666
+ 64 18667
* 586 128
* 12805 6793
= 1 18670
= 18670 1
+ 5 479
* 18673 1996
+ 17 281
* 18675 18023
= 18676 1
+ 64 3665
+ 3951 3624
+ 18678 18679
+ 3309 1570
+ 6163 2833
+ 18681 18682
= 18683 1
+ 3665 18679
+ 64 18685
+ 1570 18682
+ 3309 18687
= 18688 13644
+ 1570 12884
+ 6163 14925
= 18690 18691
spec 15910 3951 15911
spec 18692 3624 18693
refl 18686
law 18695
subst 18689 18685 18667 18694 18696
+ 18681 1
= 18698 18122
spec 13759 3665 13760
spec 18699 18679 18700
subst 18684 18686 18668 18697 18701
* 5 1996
* 479 1996
+ 18703 18704
* 17 18023
* 281 18023
+ 18706 18707
= 18708 1
+ 18678 18704
+ 18681 18707
= 18711 18698
= 18707 1
+ 1311 3935
+ 3791 2319
= 18715 1
+ 3951 3935
+ 6163 2319
= 18718 12884
spec 13477 127 13478
refl 18717
law 18721
subst 18719 3935 3624 18720 18722
+ 1 2319
= 18715 18724
refl 18714
law 18726
subst 18725 1311 3951 13479 18727
subst 18716 18717 18679 18723 18728
* 281 8
+ 3791 2812
= 18730 18731
spec 7219 1 7220
spec 18732 127 18733
subst 18713 18714 18679 18729 18734
refl 18710
law 18736
subst 18712 18704 18679 18735 18737
+ 1 18707
= 18708 18739
= 18706 1
+ 59 3665
+ 69 1570
= 18743 15738
refl 18742
law 18745
subst 18744 59 64 14985 18746
spec 13020 1 13021
spec 72 127 18748
subst 18741 18742 18678 18747 18749
refl 18705
law 18751
subst 18740 18703 18678 18750 18752
subst 18709 18710 18680 18738 18753
* 18675 1
+ 70 2812
= 18755 18756
* 150 1
+ 368 59
= 18758 18759
all 18760
spec 80 5 1739
spec 18761 479 18762
spec 18757 1996 18763
subst 18677 18705 18680 18754 18764
subst 18677 18680 18668 18702 18765
* 18673 128
* 18675 6793
= 18768 18755
refl 18767
law 18770
subst 18769 128 1996 18100 18771
* 1 6793
= 18670 18773
spec 6517 5 6518
refl 18669
law 18776
subst 18774 586 18673 18775 18777
subst 18672 18767 18674 18772 18778
subst 18672 18674 18668 18766 18779
subst 18671 18669 18668 18780 18777
+ 3951 3665
+ 64 18782
+ 3624 18783
+ 6163 1570
+ 3309 18785
+ 2833 18786
= 18787 1
+ 3624 18782
+ 64 18789
+ 2833 18785
+ 3309 18791
= 18792 13644
= 18791 1
+ 3624 3665
+ 3951 18795
+ 2833 1570
+ 6163 18797
= 18798 12884
+ 2833 1
+ 1 2833
= 18800 18801
spec 15 3624 1739
spec 18802 3665 18803
refl 18796
law 18805
subst 18799 18795 18666 18804 18806
+ 2833 12884
+ 6163 18800
= 18808 18809
+ 3741 8
+ 3741 1
+ 5 18812
= 18811 18813
all 18814
spec 34 3624 1739
spec 18815 3951 18816
spec 18810 3665 18817
subst 18794 18796 18667 18807 18818
refl 18790
law 18820
subst 18793 18789 18667 18819 18821
+ 2833 13644
+ 3309 18800
= 18823 18824
spec 18815 64 18816
spec 18825 18782 18826
subst 18788 18790 18668 18822 18827
* 586 1
+ 3665 18829
+ 3624 18830
+ 2833 18656
= 18832 18800
= 18656 1
+ 64 3951
+ 3665 18835
+ 3309 6163
+ 1570 18837
= 18838 1
+ 3665 3951
+ 64 18840
+ 1570 6163
+ 3309 18842
= 18843 13644
spec 15739 3951 15740
refl 18841
law 18846
subst 18844 18840 18782 18845 18847
spec 18123 3951 18124
subst 18839 18841 18783 18848 18849
= 18656 14925
= 18655 1
* 18673 1
* 18675 5
= 18854 1
+ 59 1311
+ 69 3791
= 18857 1
+ 64 1311
+ 3309 3791
= 18860 13644
refl 18859
law 18862
subst 18861 1311 3951 13479 18863
= 18857 7188
refl 18856
law 18866
subst 18865 59 64 14985 18867
subst 18858 18859 18835 18864 18868
spec 18757 1 18763
subst 18855 18856 18835 18869 18870
= 18655 64
refl 18829
law 18873
subst 18872 586 18673 18775 18874
subst 18852 18853 18835 18871 18875
refl 18830
law 18877
subst 18851 18829 18835 18876 18878
subst 18834 18836 18783 18850 18879
refl 18831
law 18881
subst 18833 18830 18783 18880 18882
+ 1 18656
= 18657 18884
+ 3935 18830
refl 18886
law 18887
subst 18885 3935 3624 18720 18888
subst 18665 18831 18784 18883 18889
subst 18665 18784 18668 18828 18890
subst 18665 18668 18669 18781 18891
subst 18659 128 17 18664 18892
subst 18649 586 142 18654 18893
mp 18645 18646 18894
intro 18895
mp 18642 1739 18896
intro 18897
gen 18898
mp 131 1739 18899
intro 18900
dne 18901
mp 18637 1739 18902
intro 18903
gen 18904
mp 146 1739 18905
intro 18906
dne 18907
intro 18908
intro 18909
gen 18910
gen 18911
gen 18912
gen 18913
mp 173 18632 18914
intro 18915
+ 3138 1
= 18917 148
imp 18918 89
all 18919
imp 18920 89
+ 281 142
+ 18922 1
= 18923 3138
imp 18924 89
all 18925
imp 18926 89
+ 3138 8
= 18928 148
spec 18925 8 1739
+ 18922 18
= 18931 1996
+ 12805 1
= 18931 18933
= 18931 1
+ 127 479
+ 5 18936
+ 1 18937
+ 586 128
+ 12805 6793
= 1 18940
= 18940 1
+ 18673 1996
+ 18675 18023
= 18944 1
+ 1 18936
+ 5 18946
spec 32 18936 13265
+ 479 1996
+ 5 18949
+ 281 18023
+ 17 18951
= 18952 25
= 18951 1
+ 1 3138
+ 5 18922
= 18956 8
spec 6517 127 6518
refl 18955
law 18959
subst 18957 3138 18936 18958 18960
+ 629 8
+ 5 6646
= 18962 18963
all 18964
spec 34 479 1739
spec 18965 1 18966
spec 6402 127 18967
subst 18954 18955 18946 18961 18968
refl 18950
law 18970
subst 18953 18949 18946 18969 18971
+ 18675 1
+ 17 5220
= 18973 18974
spec 12913 479 12914
spec 18975 1996 18976
subst 18945 18950 18947 18972 18977
subst 18945 18947 18938 18948 18978
+ 18673 128
+ 18675 6793
= 18981 18973
refl 18980
law 18983
subst 18982 128 1996 18100 18984
+ 1 6793
= 18940 18986
refl 18939
law 18988
subst 18987 586 18673 18775 18989
subst 18942 18980 18943 18985 18990
subst 18942 18943 18938 18979 18991
subst 18941 18939 18938 18992 18989
+ 18936 13
+ 142 281
+ 18995 2931
= 18996 1
+ 1 18673
+ 127 18998
+ 5 18675
+ 142 19000
= 19001 1
+ 127 18673
+ 1 19003
+ 142 18675
+ 5 19005
= 19006 8
+ 142 25
= 19008 18585
spec 13405 5 13406
spec 19009 479 19010
refl 19004
law 19012
subst 19007 19003 18937 19011 19013
spec 13415 18673 13416
subst 19002 19004 18938 19014 19015
+ 479 13
+ 127 19017
+ 281 2931
+ 142 19019
= 19020 143
= 19019 1
+ 1 586
+ 5 12805
= 19024 8
refl 19023
law 19026
subst 19025 586 18673 18775 19027
spec 6402 5 18967
subst 19022 19023 18998 19028 19029
refl 19018
law 19031
subst 19021 19017 18998 19030 19032
+ 18995 1
+ 142 5220
= 19034 19035
= 6937 13402
all 19037
spec 23 127 1739
spec 19038 479 19039
spec 19036 13 19040
subst 18997 19018 18999 19033 19041
subst 18997 18999 18938 19016 19042
+ 18936 8
+ 18995 18
= 19045 19034
refl 19044
law 19047
subst 19046 8 13 2885 19048
+ 1 18
= 18931 19050
refl 18928
law 19052
subst 19051 3138 18936 18958 19053
subst 18935 19044 18994 19049 19054
subst 18935 18994 18938 19043 19055
subst 18935 18938 18939 18993 19056
subst 18934 128 17 18664 19057
subst 18932 586 142 18654 19058
mp 18929 18930 19059
intro 19060
mp 18927 1739 19061
intro 19062
gen 19063
mp 131 1739 19064
intro 19065
dne 19066
mp 18921 1739 19067
intro 19068
gen 19069
mp 146 1739 19070
intro 19071
dne 19072
intro 19073
intro 19074
gen 19075
gen 19076
gen 19077
gen 19078
mp 160 18916 19079
intro 19080
= 13413 17
spec 5217 8 1739
+ 479 18
= 19084 1
= 19084 13
= 1 10468
subst 19087 6793 127 1739 10598
subst 1998 127 6793 19088 2433
+ 1 18023
+ 10468 5
= 1 19091
= 19091 1
+ 10778 5
= 19094 1
+ 5 5346
spec 32 142 13265
+ 17 586
= 19098 25
spec 6155 1 6156
refl 13414
law 19101
subst 19099 143 5346 19100 19102
+ 10778 1
+ 17 5215
= 19104 19105
spec 12913 142 12914
spec 19106 1 19107
subst 19095 13414 19096 19103 19108
subst 19095 19096 19090 19097 19109
= 19091 13
spec 6155 5 6156
refl 6926
law 19113
subst 19111 6793 18023 19112 19114
subst 19093 18606 19090 19110 19115
subst 19092 6926 19090 19116 19114
+ 142 13
+ 479 2931
= 19119 1
+ 5 10468
= 19121 8
refl 18986
law 19123
subst 19122 6793 18023 19112 19124
spec 6403 1 6404
spec 13404 5 19126
subst 19120 18986 19090 19125 19127
= 19084 5215
refl 13413
law 19130
subst 19129 8 13 2885 19131
subst 19085 19118 19090 19128 19132
subst 19085 19090 6926 19117 19133
subst 19086 6793 127 19089 19134
subst 19085 128 17 18664 19135
mp 19082 19083 19136
intro 19137
mp 5219 1739 19138
intro 19139
gen 19140
mp 131 1739 19141
intro 19142
dne 19143
mp 12486 1739 19144
intro 19145
gen 19146
mp 131 1739 19147
intro 19148
dne 19149
intro 19150
intro 19151
gen 19152
gen 19153
gen 19154
mp 141 19081 19155
intro 19156
= 2910 1
spec 121 0 1739
= 15474 1
subst 19160 5 1 1739 5952
mp 19158 19159 19161
intro 19162
intro 19163
gen 19164
gen 19165
mp 126 19157 19166
intro 19167
= 2902 208
spec 115 51 1739
subst 1151 208 246 2924 18413
subst 2907 246 208 19171 2904
mp 19169 19170 19172
intro 19173
gen 19174
mp 118 19168 19175
intro 19176
spec 110 1 1739
mp 3 19178 4901
intro 19179
gen 19180
mp 113 19177 19181
intro 19182
= 2908 1
spec 105 0 1739
mp 19184 19185 2914
intro 19186
gen 19187
mp 108 19183 19188
intro 19189
* 1 0
= 19191 0
spec 100 0 1739
mul0 1
law 19194
mp 19192 19193 19195
intro 19196
gen 19197
mp 103 19190 19198
intro 19199
spec 95 1 1739
mp 56 19201 13540
intro 19202
gen 19203
mp 98 19200 19204
intro 19205
spec 90 51 1739
mp 53 19207 13065
intro 19208
gen 19209
mp 93 19206 19210
intro 19211
* 69 208
* 17 236
= 19213 19214
imp 84 19215
all 19216
* 59 0
* 5 19191
= 19218 19219
ind 84
* 69 0
= 19222 1
= 4686 70
= 1 5503
refl 19191
law 19226
subst 19225 19191 0 19195 19227
refl 5503
law 19229
subst 19224 0 19191 19228 19230
= 1 4686
mul0 5
law 19233
subst 19232 5503 0 19234 19230
subst 4309 5503 19219 19231 19235
mul0 59
law 19237
subst 19223 0 19219 19236 19238
mp 19220 19221 19239
* 463 6
= 19241 1
+ 82 69
* 463 5
+ 19244 463
= 19245 1
+ 83 69
+ 16151 463
= 19248 1
+ 59 5
* 17 19250
+ 69 17
* 127 19252
= 19253 368
= 1 17997
mulS 5 1
law 19256
refl 236
law 19258
subst 19255 236 19250 19257 19259
refl 19251
law 19261
subst 19254 19250 236 19260 19262
= 1 19253
* 127 1207
+ 16151 368
= 19265 19266
spec 13825 59 13826
spec 19267 5 19268
subst 19264 19251 19247 19269 19262
subst 19249 19251 19214 19263 19270
= 19245 15272
refl 19243
law 19273
subst 19272 82 83 1739 19274
subst 19246 19247 19214 19271 19275
mulS 69 1
law 19277
subst 19242 19243 19214 19276 19278
intro 19279
gen 19280
mp 19217 19240 19281
gen 19282
gen 19283
mp 87 19212 19284
intro 19285
* 1995 5
= 19287 1
* 1 18
* 5 1995
= 19290 1
+ 3554 64
+ 3665 3309
= 19293 1
+ 70 64
+ 163 3309
= 19296 4646
spec 66 1 1739
spec 65 5 19298
refl 19295
law 19300
subst 19297 64 59 19299 19301
= 19293 18076
spec 65 17 19298
refl 19292
law 19305
subst 19303 3554 70 19304 19306
subst 19294 19295 77 19302 19307
* 5 128
+ 3665 59
= 19309 19310
spec 73 17 13057
spec 19311 5 19312
subst 19291 19292 77 19308 19313
* 1995 1
* 1 1995
= 19315 19316
spec 66 18 1739
spec 19317 1 19318
subst 19288 19289 77 19314 19319
gen 19320
gen 19321
gen 19322
mp 81 19286 19323
intro 19324
* 17 2872
+ 69 235
= 19326 19327
imp 72 19328
all 19329
* 5 2908
+ 59 5503
= 19331 19332
ind 72
* 17 2910
= 19335 1
= 69 1
+ 59 0
+ 69 0
= 19339 1207
refl 19338
law 19341
subst 19340 0 5503 19235 19342
= 1 19339
add0 59
law 19345
subst 19344 19338 59 19346 19342
subst 19337 19338 19332 19343 19347
= 19335 70
refl 19331
law 19350
subst 19349 2908 1 2914 19351
subst 19336 59 19332 19348 19352
mp 19333 19334 19353
* 127 2873
= 19355 1
* 17 9
* 127 2859
= 19358 1
+ 68 17
* 127 18
+ 19361 127
= 19362 1
+ 71 17
+ 463 163
+ 19365 127
= 19366 1
+ 70 17
+ 69 19368
+ 163 127
+ 463 19370
= 19371 1407
mulS 17 1
law 19373
subst 17918 235 19368 19374 17920
refl 19369
law 19376
subst 19372 19368 235 19375 19377
+ 19365 1
+ 463 4646
= 19379 19380
+ 4955 1
+ 1438 8
= 19382 19383
all 19384
spec 23 69 1739
spec 19385 70 19386
spec 19381 17 19387
subst 19367 19369 19327 19378 19388
= 19362 1996
refl 19360
law 19391
subst 19390 68 71 1739 19392
subst 19363 19364 19327 19389 19393
mulS 17 8
law 19395
subst 19359 19360 19327 19394 19396
= 19355 368
refl 19326
law 19399
subst 19398 2872 9 18214 19400
subst 19356 19357 19327 19397 19401
intro 19402
gen 19403
mp 19330 19354 19404
gen 19405
gen 19406
mp 75 19325 19407
intro 19408
= 236 17004
imp 65 19410
all 19411
= 19191 48
ind 65
= 5503 1
= 1 4904
spec 49 1 1739
refl 48
law 19418
subst 19416 48 0 19417 19419
subst 19415 0 48 19420 19195
mp 19413 19414 19421
= 17997 1
= 19252 1
+ 64 5
* 6 17
= 1 19426
spec 62 1 1739
spec 61 5 19428
refl 17004
law 19430
subst 19427 17004 19425 19429 19431
= 19252 42
refl 19250
law 19434
subst 19433 59 64 1739 19435
subst 19424 19425 17004 19432 19436
subst 19423 19250 17004 19437 19257
intro 19438
gen 19439
mp 19412 19422 19440
gen 19441
mp 67 19409 19442
intro 19443
* 6 208
+ 236 208
= 19445 19446
imp 61 19447
all 19448
+ 19191 0
= 17122 19450
ind 61
= 17126 1
+ 5503 0
= 1 19454
add0 19191
law 19456
refl 19450
law 19458
subst 19455 19450 19191 19457 19459
subst 4309 19191 19450 19460 19228
subst 19453 0 19450 19461 17130
mp 19451 19452 19462
* 183 6
= 19464 1
+ 5250 183
= 19466 1
+ 60 6
+ 69 5
+ 19469 183
= 19470 1
+ 60 5
s 19472
+ 19469 17
s 19474
= 19475 1
+ 19250 1
s 19477
+ 19252 5
s 19479
= 19480 1
+ 19250 208
+ 19252 6
= 19483 18438
refl 19482
law 19485
subst 19484 19250 236 19260 19486
= 1 19483
addS 19250 1
law 19489
subst 19488 19482 19478 19490 19486
subst 19481 19482 19446 19487 19491
= 19475 208
+ 19469 1
+ 1207 5
= 19494 19495
+ 556 1
+ 1407 5
= 19497 19498
all 19499
spec 29 59 1739
spec 19500 1 19501
spec 19496 5 19502
refl 19473
law 19504
subst 19493 19472 19477 19503 19505
subst 19476 19478 19446 19492 19506
addS 60 5
law 19508
subst 19471 19473 19446 19507 19509
= 19466 18442
subst 19511 58 60 1739 17247
subst 19467 19468 19446 19510 19512
mulS 6 1
law 19514
subst 19465 17245 19446 19513 19515
intro 19516
gen 19517
mp 19449 19463 19518
gen 19519
mp 63 19444 19520
intro 19521
* 51 208
= 19523 208
imp 56 19524
all 19525
= 17769 0
ind 56
mp 19527 19528 17849
* 51 6
= 19530 1
+ 55 51
+ 247 51
= 19533 1
+ 55 0
s 19535
+ 247 0
s 19537
= 19538 1
s 55
= 248 208
refl 19540
law 19542
subst 19541 55 1 1739 19543
= 19538 208
add0 55
law 19546
refl 19536
law 19548
subst 19545 19535 55 19547 19549
subst 19539 19540 208 19544 19550
addS 55 0
law 19552
subst 19534 19536 208 19551 19553
mulS 51 1
law 19555
subst 19531 19532 208 19554 19556
intro 19557
gen 19558
mp 19526 19529 19559
mp 57 19522 19560
intro 19561
= 13004 1
+ 19191 1
+ 5503 5
= 19565 1
= 19565 13
refl 19564
law 19568
subst 19567 19191 0 19195 19569
subst 19566 2 1 4901 19570
mulS 1 0
law 19572
subst 19563 19564 1 19571 19573
gen 19574
mp 54 19562 19575
intro 19576
* 0 208
= 19578 0
imp 49 19579
all 19580
* 0 0
= 19582 0
ind 49
mul0 0
law 19585
mp 19583 19584 19586
* 0 6
= 19588 1
+ 48 0
+ 4904 0
= 19591 1
add0 48
law 19593
subst 19592 48 0 1739 19594
mulS 0 1
law 19596
subst 19589 19590 0 19595 19597
intro 19598
gen 19599
mp 19581 19587 19600
mp 50 19577 19601
intro 19602
= 128 25
imp 19604 8116
= 143 8
imp 19606 4974
all 19607
spec 40 17 1739
spec 19608 5 19609
spec 19605 1 19610
= 150 1
= 6411 1
spec 14 5 2903
subst 19613 13 8 19614 1739
subst 19612 42 8 19615 6448
mp 36 19611 19616
intro 19617
gen 19618
gen 19619
gen 19620
mp 47 19603 19621
intro 19622
+ 17 208
= 19624 2872
imp 19625 37
imp 38 19626
all 19627
= 2910 2908
imp 19629 119
ind 38
subst 19160 2908 1 2914 1739
subst 1454 2910 1 19632 18453
intro 19633
mp 19630 19631 19634
= 18479 9
inj 25 8
law 19637
+ 127 6
= 19639 1
subst 19640 2872 9 18214 1739
= 1 19639
addS 17 1
law 19643
refl 19624
law 19645
subst 19642 19624 18479 19644 19646
subst 18482 19624 9 19641 19647
mp 19636 19638 19648
mp 36 1739 19649
intro 19650
intro 19651
gen 19652
mp 19628 19635 19653
gen 19654
gen 19655
mp 41 19623 19656
intro 19657
+ 127 18
= 19659 1
+ 1995 5
= 19661 1
+ 6990 1
= 19663 13671
spec 12913 17 12914
spec 19664 1 19665
= 19661 13
spec 6446 5 6447
refl 19
law 19669
subst 19667 18 2931 19668 19670
subst 19662 2947 31 19666 19671
= 1 19661
+ 1995 1
= 19674 13670
spec 13694 5 13695
spec 19675 1 19676
subst 19673 19 20 19677 19670
subst 19660 19 31 19672 19678
gen 19679
gen 19680
gen 19681
mp 35 19658 19682
intro 19683
+ 17 13
+ 150 17
= 1 19686
spec 13694 1 13695
spec 12912 5 19688
refl 26
law 19690
subst 19687 26 19685 19689 19691
= 19659 128
refl 20
law 19694
subst 19693 8 13 2885 19695
subst 19660 19685 26 19692 19696
subst 19662 20 26 19697 19677
gen 19698
gen 19699
gen 19700
mp 30 19684 19701
intro 19702
+ 18 208
+ 17 2872
= 19704 19705
imp 21 19706
all 19707
+ 8 0
+ 5 2908
= 19709 19710
ind 21
+ 18 0
= 19713 1
= 1 2910
refl 2908
law 19716
subst 19715 2908 1 2914 19717
subst 2435 1 2908 19718 2724
add0 8
law 19720
subst 19714 8 19710 19719 19721
mp 19711 19712 19722
+ 1995 6
= 19724 1
s 19
s 19661
= 19727 1
s 20
s 19659
= 19730 1
+ 17 9
+ 127 2859
= 19733 128
refl 19732
law 19735
subst 19734 9 2872 18215 19736
= 1 19733
addS 17 8
law 19739
subst 19738 19732 19729 19740 19736
subst 19731 19732 19705 19737 19741
= 19727 208
refl 19726
law 19744
subst 19743 19 20 1739 19745
subst 19728 19729 19705 19742 19746
addS 18 1
law 19748
subst 19725 19726 19705 19747 19749
intro 19750
gen 19751
mp 19708 19723 19752
gen 19753
gen 19754
mp 24 19703 19755
intro 19756
= 2872 15455
imp 14 19758
all 19759
= 2908 2
ind 14
= 1 6927
refl 2
law 19764
subst 19763 2 1 4901 19765
subst 19158 1 2 19766 2914
mp 19761 19762 19767
= 1 15458
spec 11 1 1739
spec 10 5 19770
subst 19769 15455 2954 19771 15497
subst 2972 8 13 1739 2974
subst 2870 2954 15455 19772 19773
subst 2875 9 15455 19774 18214
intro 19775
gen 19776
mp 19760 19768 19777
gen 19778
mp 16 19757 19779
intro 19780
+ 6 208
s 2872
= 19782 19783
imp 10 19784
all 19785
+ 208 0
= 19787 2909
ind 10
+ 6 0
= 19790 1
subst 18391 1 2908 19718 18413
add0 208
law 19793
subst 19791 208 2909 19792 19794
mp 19788 19789 19795
+ 183 6
= 19797 1
s 7
s 15460
= 19800 1
s 9
s 2859
= 19803 208
refl 19802
law 19805
subst 19804 9 2872 18215 19806
= 19800 208
refl 19799
law 19809
subst 19808 7 9 1739 19810
subst 19801 19802 19783 19807 19811
addS 6 1
law 19813
subst 19798 19799 19783 19812 19814
intro 19815
gen 19816
mp 19786 19796 19817
gen 19818
mp 12 19781 19819
intro 19820
+ 0 208
= 19822 208
imp 3 19823
all 19824
= 17866 0
ind 3
mp 19826 19827 17868
+ 0 6
= 19829 1
s 2
s 6927
= 19832 208
refl 19831
law 19834
subst 19833 2 1 1739 19835
addS 0 1
law 19837
subst 19830 19831 208 19836 19838
intro 19839
gen 19840
mp 19825 19828 19841
mp 4 19821 19842"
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
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part11.rest 10 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → ((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n0 * n2)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = (n0 * n1)) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = (n0 * n1)) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (n0 * n2)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n0 * n2)) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n0 * n2)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ (n3 + n4)) + n7) = (Nat.succ ((Nat.succ (n0 * n2)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n0 * n2)) * n6))) + (n3 + n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ (n0 * n2))) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = (n0 * n1)) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = (n0 * n1)) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ (n0 * n2))) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (n0 * n2))) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n2)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ (n0 * n2))) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ (n3 + n4)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (n0 * n2))) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (n0 * n2))) * n6))) + (n3 + n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n0 * n2))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = (n0 * n1))) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = (n0 * n1))) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (n0 * n2)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n0 * n2)) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n0 * n2))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ (n3 + n4)) + n7) = (Nat.succ ((Nat.succ (n0 * n2)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n0 * n2)) * n6))) + (n3 + n4))))))))))))) → (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ (n0 * n2)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = (n0 * n1))) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = (n0 * n1))) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ (n0 * n2))) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (n0 * n2))) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n2))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ (n0 * n2)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ (n3 + n4)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (n0 * n2))) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (n0 * n2))) * n6))) + (n3 + n4))))))))))))))))))) :=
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
