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
v n6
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
v n8
* 49 50
= 48 51
imp 52 8
all 53
imp 54 8
= 48 31
imp 56 8
all 57
imp 58 8
= 2 1
imp 59 60
imp 55 61
all 62
s 29
+ 64 2
s 22
* 66 31
s 67
= 65 68
imp 69 8
all 70
imp 71 8
* 2 68
+ 73 29
= 38 74
imp 75 8
all 76
imp 77 8
imp 78 8
imp 72 79
imp 80 8
imp 63 81
imp 63 8
= 30 68
imp 84 8
all 85
imp 86 8
+ 73 4
= 38 88
imp 89 8
all 90
imp 91 8
imp 92 8
imp 87 93
imp 94 8
imp 83 95
imp 96 8
imp 82 97
imp 98 8
imp 47 99
imp 28 100
all 101
all 102
s 31
+ 104 2
s 38
* 106 4
s 107
= 105 108
imp 109 8
all 110
imp 111 8
* 2 108
+ 113 31
= 12 114
imp 115 8
all 116
imp 117 8
imp 118 8
imp 112 119
imp 120 8
imp 121 8
imp 103 122
imp 123 8
imp 124 8
imp 21 125
imp 126 8
imp 127 8
all 128
imp 129 8
imp 130 8
all 131
imp 132 8
v n7
= 23 134
imp 135 8
all 136
imp 137 8
= 48 49
imp 139 8
all 140
imp 141 8
imp 142 61
all 143
imp 144 81
imp 144 8
imp 146 95
imp 147 8
imp 145 148
imp 149 8
imp 47 150
imp 138 151
all 152
all 153
v n5
s 155
* 156 4
s 157
= 105 158
imp 159 8
all 160
imp 161 8
* 2 158
+ 163 31
= 12 164
imp 165 8
all 166
imp 167 8
imp 168 8
imp 162 169
imp 170 8
imp 171 8
imp 154 172
imp 173 8
imp 174 8
imp 21 175
imp 176 8
imp 177 8
all 178
imp 179 8
imp 180 8
all 181
imp 182 8
+ 12 2
= 184 4
imp 185 8
all 186
imp 187 8
imp 183 188
all 189
imp 133 190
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
= 59 470
imp 626 89
all 627
imp 628 89
imp 629 371
all 630
imp 631 391
imp 631 89
imp 633 405
imp 634 89
imp 632 635
imp 636 89
imp 292 637
imp 360 638
all 639
all 640
imp 356 89
imp 641 642
imp 643 89
imp 644 89
imp 356 645
imp 646 89
imp 647 89
all 648
imp 649 89
imp 650 89
all 651
imp 652 89
all 653
= 341 17
imp 655 89
all 656
imp 657 89
= 341 5
imp 659 89
all 660
imp 661 89
= 341 69
imp 663 89
all 664
imp 665 89
imp 662 666
imp 658 667
all 668
all 669
* 112 1
= 671 17
imp 672 89
all 673
imp 674 89
= 671 69
imp 676 89
all 677
imp 678 89
imp 675 679
all 680
all 681
all 682
imp 173 108
all 684
all 685
= 25 69
imp 687 89
all 688
imp 689 89
imp 662 690
all 691
all 692
= 8 112
imp 694 89
all 695
imp 696 89
= 59 17
imp 698 89
all 699
imp 700 89
imp 697 701
imp 662 702
all 703
imp 121 89
imp 704 705
imp 706 89
imp 707 89
imp 662 708
imp 709 89
imp 710 89
all 711
imp 712 89
all 713
all 714
imp 662 197
all 716
* 5 5
* 5 718
s 719
= 58 720
imp 721 89
all 722
imp 723 89
imp 662 724
all 725
* 112 17
* 727 59
* 148 70
= 728 729
all 730
all 731
all 732
all 733
= 341 127
imp 735 89
all 736
imp 737 89
= 8 127
imp 739 89
all 740
imp 741 89
imp 742 572
imp 662 743
all 744
= 25 112
imp 746 89
all 747
imp 748 89
* 168 225
s 750
* 751 5
* 246 225
s 753
* 754 1
s 755
= 752 756
imp 757 89
all 758
imp 759 89
imp 760 89
all 761
imp 762 89
imp 219 763
imp 749 764
imp 745 765
imp 738 766
all 767
all 768
all 769
all 770
s 70
* 5 772
+ 773 1
* 17 774
s 775
s 69
* 777 772
= 776 778
all 779
all 780
all 781
imp 204 369
imp 662 783
all 784
= 7 112
imp 786 89
all 787
imp 788 89
* 6 127
s 790
* 791 1
* 308 17
s 793
= 792 794
imp 795 89
all 796
imp 797 89
imp 789 798
all 799
imp 800 89
all 801
imp 802 89
imp 785 803
imp 658 804
all 805
all 806
s 251
+ 727 5
* 808 809
+ 17 810
* 1 809
+ 812 17
* 813 246
+ 814 5
= 811 815
all 816
all 817
all 818
all 819
* 308 1
= 821 5
imp 822 89
all 823
imp 824 89
+ 225 5
= 826 314
imp 827 89
all 828
imp 829 89
imp 830 89
imp 312 831
imp 832 89
imp 825 833
imp 321 834
all 835
all 836
all 837
all 838
all 839
= 341 112
imp 841 89
all 842
imp 843 89
imp 697 576
imp 662 845
all 846
= 5 314
imp 848 89
all 849
imp 850 89
imp 851 89
imp 312 852
imp 853 89
= 169 225
imp 855 89
all 856
imp 857 89
* 168 470
s 859
= 7 860
imp 861 89
all 862
imp 863 89
* 1 860
+ 865 5
= 361 866
imp 867 89
all 868
imp 869 89
imp 870 89
imp 864 871
imp 872 89
= 112 866
imp 874 89
all 875
imp 876 89
imp 877 89
imp 864 878
imp 879 89
imp 873 880
imp 858 881
all 882
all 883
imp 884 89
imp 854 885
imp 886 89
imp 887 89
all 888
imp 889 89
imp 697 890
imp 847 891
imp 844 892
all 893
all 894
all 895
all 896
imp 292 742
all 898
all 899
all 900
all 901
= 128 5
imp 903 89
all 904
imp 905 89
* 168 127
s 907
= 7 908
imp 909 89
all 910
imp 911 89
* 1 908
+ 913 5
= 112 914
imp 915 89
all 916
imp 917 89
imp 918 89
imp 912 919
imp 920 89
imp 873 921
imp 858 922
all 923
all 924
imp 925 89
all 926
imp 927 89
imp 906 928
imp 704 929
imp 662 930
all 931
all 932
all 933
all 934
s 231
= 414 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 112
= 17 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
= 169 470
imp 950 89
all 951
imp 952 89
* 168 361
s 954
= 7 955
imp 956 89
all 957
imp 958 89
* 1 955
+ 960 5
= 476 961
imp 962 89
all 963
imp 964 89
imp 965 89
imp 959 966
imp 967 89
imp 968 292
imp 953 969
all 970
all 971
imp 972 89
imp 949 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 978 89
all 979
imp 980 89
all 981
all 982
all 983
all 984
* 168 476
s 986
= 7 987
imp 988 89
all 989
imp 990 89
* 1 987
+ 992 5
= 525 993
imp 994 89
all 995
imp 996 89
imp 997 89
imp 991 998
imp 999 89
imp 1000 873
imp 858 1001
all 1002
all 1003
= 169 112
imp 1005 89
all 1006
imp 1007 89
= 225 914
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
imp 912 1013
imp 1014 89
imp 1015 873
imp 1008 1016
imp 1004 1017
all 1018
all 1019
all 1020
all 1021
all 1022
all 1023
all 1024
imp 953 489
all 1026
all 1027
imp 949 89
imp 1028 1029
imp 1030 89
imp 1031 89
imp 356 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 576 371
all 1041
imp 1042 89
imp 1043 520
imp 1040 1044
all 1045
all 1046
all 1047
s 246
+ 1049 1
= 1050 495
imp 1051 89
all 1052
imp 1053 89
+ 500 246
= 17 1055
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
imp 1054 1060
imp 1061 89
imp 1062 89
imp 492 1063
imp 1064 89
imp 1065 89
imp 356 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
imp 1042 1074
imp 1040 1075
all 1076
all 1077
all 1078
imp 1040 89
all 1080
imp 1081 89
all 1082
all 1083
s 361
= 169 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 538
all 1090
all 1091
s 226
* 1093 5
s 1094
= 414 1095
imp 1096 89
all 1097
imp 1098 89
* 1 1095
+ 1100 112
= 17 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 1099 1106
imp 1107 89
imp 1108 89
imp 1092 1109
imp 1110 89
imp 1111 89
imp 356 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
= 1 6
imp 579 1121
= 1 5
imp 581 1123
imp 1124 89
imp 1122 1125
imp 1126 89
imp 1120 1127
imp 619 1128
all 1129
all 1130
all 1131
all 1132
+ 476 470
= 169 1134
imp 1135 89
all 1136
imp 1137 89
v n10
= 59 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 371
all 1144
imp 1145 391
imp 1145 89
imp 1147 405
imp 1148 89
imp 1146 1149
imp 1150 89
imp 292 1151
imp 1138 1152
all 1153
all 1154
+ 470 127
s 1156
* 1157 5
s 1158
= 414 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 112
= 17 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 1172 89
imp 1155 1173
imp 1174 89
imp 1175 89
imp 356 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
+ 112 17
= 8 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 121 1190
imp 1191 89
imp 1184 1192
all 1193
all 1194
imp 1040 1195
all 1196
all 1197
all 1198
= 169 476
imp 1200 89
all 1201
imp 1202 89
imp 1203 1152
all 1204
all 1205
* 471 5
s 1207
= 224 1208
imp 1209 89
all 1210
imp 1211 89
* 1 1208
+ 1213 127
= 17 1214
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
imp 1212 1219
imp 1220 89
imp 1221 89
imp 1206 1222
imp 1223 89
imp 1224 89
imp 356 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
imp 524 1152
all 1234
all 1235
imp 1236 557
imp 1237 89
imp 1238 89
imp 356 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1247 108
imp 1233 1248
imp 132 1249
all 1250
all 1251
all 1252
all 1253
all 1254
= 70 5
imp 1256 89
all 1257
imp 1258 89
= 671 5
imp 1260 89
all 1261
imp 1262 89
imp 1259 1263
imp 675 1264
all 1265
all 1266
all 1267
imp 701 370
imp 369 1269
all 1270
imp 576 1269
all 1272
imp 1271 1273
imp 675 1274
all 1275
all 1276
all 1277
* 525 476
= 59 1279
imp 1280 89
all 1281
imp 1282 89
imp 1283 371
all 1284
imp 1285 391
imp 1285 89
imp 1287 405
imp 1288 89
imp 1286 1289
imp 1290 89
imp 292 1291
imp 953 1292
all 1293
all 1294
imp 1295 1029
imp 1296 89
imp 1297 89
imp 356 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 568 108
all 1307
imp 1306 1308
all 1309
imp 475 1292
all 1311
all 1312
imp 1313 509
imp 1314 89
imp 1315 89
imp 356 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
imp 1120 108
all 1325
imp 1324 1326
all 1327
imp 1310 1328
all 1329
* 476 361
= 59 1331
imp 1332 89
all 1333
imp 1334 89
imp 1335 371
all 1336
imp 1337 391
imp 1337 89
imp 1339 405
imp 1340 89
imp 1338 1341
imp 1342 89
imp 292 1343
imp 360 1344
all 1345
all 1346
imp 1347 427
imp 1348 89
imp 1349 89
imp 356 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
imp 360 489
all 1359
all 1360
imp 1361 427
imp 1362 89
imp 1363 89
imp 356 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1372 108
all 1373
imp 1358 1374
all 1375
ind 1310
imp 360 538
all 1378
all 1379
imp 1380 427
imp 1381 89
imp 1382 89
imp 356 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1391 108
all 1392
imp 1347 642
imp 1394 89
imp 1395 89
imp 356 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 360 1292
all 1405
all 1406
imp 1407 642
imp 1408 89
imp 1409 89
imp 356 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1407 427
imp 1419 89
imp 1420 89
imp 356 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
= 0 1
imp 1429 1430
imp 1418 1431
* 1139 525
= 59 1433
imp 1434 89
all 1435
imp 1436 89
imp 1437 371
all 1438
imp 1439 391
imp 1439 89
imp 1441 405
imp 1442 89
imp 1440 1443
imp 1444 89
imp 292 1445
imp 360 1446
all 1447
all 1448
= 224 343
imp 1450 89
all 1451
imp 1452 89
+ 348 127
= 17 1454
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
imp 1453 1459
imp 1460 89
imp 1461 89
imp 1449 1462
imp 1463 89
imp 1464 89
imp 356 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1449 427
imp 1474 89
imp 1475 89
imp 356 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 104
imp 1473 1485
all 1486
v n11
* 1488 1139
= 59 1489
imp 1490 89
all 1491
imp 1492 89
imp 1493 371
all 1494
imp 1495 391
imp 1495 89
imp 1497 405
imp 1498 89
imp 1496 1499
imp 1500 89
imp 292 1501
imp 524 1502
all 1503
all 1504
imp 1505 608
imp 1506 89
imp 1507 89
imp 356 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
imp 1505 557
imp 1517 89
imp 1518 89
imp 356 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 104
imp 1516 1528
all 1529
all 1530
hyp
spec 624 69 1532
spec 1531 0 1533
spec 1487 0 1534
spec 1432 1 1535
spec 653 69 1532
mp 1404 1536 1537
mp 1358 1538 1532
spec 97 1 1532
intro 1540
gen 1541
subst 1393 0 1 1539 1542
intro 1543
gen 1544
mp 1376 1377 1545
imp 524 1446
all 1547
all 1548
imp 1549 557
imp 1550 89
imp 1551 89
imp 356 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
all 1561
imp 953 1502
all 1563
all 1564
imp 1565 1029
imp 1566 89
imp 1567 89
imp 356 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
spec 1083 727 1532
spec 1579 5 1580
s 476
= 169 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 1152
all 1587
all 1588
s 471
* 1590 5
s 1591
= 414 1592
imp 1593 89
all 1594
imp 1595 89
* 1 1592
+ 1597 112
= 17 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
imp 1596 1603
imp 1604 89
imp 1605 89
imp 1589 1606
imp 1607 89
imp 1608 89
imp 356 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1617 121
all 1618
= 414 1208
imp 1620 89
all 1621
imp 1622 89
+ 1213 112
= 17 1624
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
imp 1623 1629
imp 1630 89
imp 1631 89
imp 1206 1632
imp 1633 89
imp 1634 89
imp 356 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 1643 108
all 1644
* 470 225
= 59 1646
imp 1647 89
all 1648
imp 1649 89
imp 1650 577
all 1651
imp 1652 89
s 525
= 169 1654
imp 1655 89
all 1656
imp 1657 89
= 59 1488
imp 1659 89
all 1660
imp 1661 89
imp 1662 371
all 1663
imp 1664 391
imp 1664 89
imp 1666 405
imp 1667 89
imp 1665 1668
imp 1669 89
imp 292 1670
imp 1658 1671
all 1672
all 1673
s 1085
* 1675 5
s 1676
= 414 1677
imp 1678 89
all 1679
imp 1680 89
* 1 1677
+ 1682 112
= 17 1683
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 1681 1688
imp 1689 89
imp 1690 89
imp 1674 1691
imp 1692 89
imp 1693 89
imp 356 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1702 108
all 1703
= 1 17
imp 1652 194
imp 1653 104
imp 1707 89
imp 1706 1708
imp 1089 1446
all 1710
all 1711
= 224 1095
imp 1713 89
all 1714
imp 1715 89
+ 1100 127
= 17 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1716 1722
imp 1723 89
imp 1724 89
imp 1712 1725
imp 1726 89
imp 1727 89
imp 356 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 1203 1502
all 1737
all 1738
imp 1739 1222
imp 1740 89
imp 1741 89
imp 356 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1586 1502
all 1751
all 1752
imp 1753 1606
imp 1754 89
imp 1755 89
imp 356 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
* 361 470
= 59 1765
imp 1766 89
all 1767
imp 1768 89
imp 572 370
imp 1769 1770
all 1771
imp 1772 1121
imp 1772 89
imp 1774 1123
imp 1775 89
imp 1773 1776
imp 1777 89
imp 1764 1778
imp 1750 1779
= 169 525
imp 1781 89
all 1782
imp 1783 89
v n12
* 1785 1488
= 59 1786
imp 1787 89
all 1788
imp 1789 89
imp 1790 371
all 1791
imp 1792 391
imp 1792 89
imp 1794 405
imp 1795 89
imp 1793 1796
imp 1797 89
imp 292 1798
imp 1784 1799
all 1800
all 1801
* 1085 5
s 1803
= 224 1804
imp 1805 89
all 1806
imp 1807 89
* 1 1804
+ 1809 127
= 17 1810
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
imp 1808 1815
imp 1816 89
imp 1817 89
imp 1802 1818
imp 1819 89
imp 1820 89
imp 356 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 1658 1799
all 1830
all 1831
imp 1832 1691
imp 1833 89
imp 1834 89
imp 356 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 629 370
imp 1335 1844
all 1845
imp 1846 1121
imp 1846 89
imp 1848 1123
imp 1849 89
imp 1847 1850
imp 1851 89
imp 1843 1852
imp 1829 1853
all 1854
v n13
* 1856 1785
= 59 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 371
all 1862
imp 1863 391
imp 1863 89
imp 1865 405
imp 1866 89
imp 1864 1867
imp 1868 89
imp 292 1869
imp 524 1870
all 1871
all 1872
imp 1873 608
imp 1874 89
imp 1875 89
imp 356 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
imp 1089 1870
all 1885
all 1886
imp 1887 1109
imp 1888 89
imp 1889 89
imp 356 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1283 577
all 1899
imp 1900 1121
imp 1900 89
imp 1902 1123
imp 1903 89
imp 1901 1904
imp 1905 89
imp 1898 1906
imp 1884 1907
all 1908
all 1909
* 127 112
spec 1132 1911 1532
spec 1910 17 1912
spec 1855 1 1913
spec 1780 5 1914
mp 1560 1915 1532
mp 1736 1916 1532
mp 1707 1532 1532
intro 1918
intro 1919
mp 1709 1917 1920
intro 1921
dne 1922
mp 1653 1923 1532
refl 5
law 1925
subst 1705 5 1 1924 1926
imp 1784 1671
all 1928
all 1929
= 414 1804
imp 1931 89
all 1932
imp 1933 89
+ 1809 112
= 17 1935
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
imp 1934 1940
imp 1941 89
imp 1942 89
imp 1930 1943
imp 1944 89
imp 1945 89
imp 356 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
= 59 1785
imp 1957 89
all 1958
imp 1959 89
imp 1960 371
all 1961
imp 1962 391
imp 1962 89
imp 1964 405
imp 1965 89
imp 1963 1966
imp 1967 89
imp 292 1968
imp 953 1969
all 1970
all 1971
imp 1972 1029
imp 1973 89
imp 1974 89
imp 356 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
spec 1083 127 1532
spec 1986 112 1987
= 128 17
imp 1989 89
all 1990
imp 1991 89
imp 108 906
imp 1992 1993
+ 225 1
= 1995 17
imp 1996 89
all 1997
imp 1998 89
= 1995 5
imp 2000 89
all 2001
imp 2002 89
imp 108 2003
imp 1999 2004
all 2005
spec 125 17 1532
spec 2006 1 2007
spec 1994 5 2008
= 169 1139
imp 2010 89
all 2011
imp 2012 89
imp 2013 1969
all 2014
all 2015
* 1582 5
s 2017
= 414 2018
imp 2019 89
all 2020
imp 2021 89
* 1 2018
+ 2023 112
= 17 2024
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
imp 2022 2029
imp 2030 89
imp 2031 89
imp 2016 2032
imp 2033 89
imp 2034 89
imp 356 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 906
spec 2044 1 1532
mp 1954 2045 1532
mp 121 2009 2046
= 224 1677
imp 2048 89
all 2049
imp 2050 89
+ 1682 127
= 17 2052
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
imp 2051 2057
imp 2058 89
imp 2059 89
imp 1674 2060
imp 2061 89
imp 2062 89
imp 356 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
= 1995 226
imp 2072 89
all 2073
imp 2074 89
+ 470 1
= 2076 471
imp 2077 89
all 2078
imp 2079 89
= 224 2018
imp 2081 89
all 2082
imp 2083 89
+ 2023 127
= 17 2085
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 2084 2090
imp 2091 89
imp 2092 89
imp 2016 2093
imp 2094 89
imp 2095 89
imp 356 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
s 1139
= 169 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 1969
all 2110
all 2111
s 1582
* 2113 5
s 2114
= 414 2115
imp 2116 89
all 2117
imp 2118 89
* 1 2115
+ 2120 112
= 17 2121
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
imp 2119 2126
imp 2127 89
imp 2128 89
imp 2112 2129
imp 2130 89
imp 2131 89
imp 356 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 108
imp 2104 2141
imp 2080 2142
+ 361 1
= 2144 1085
imp 2145 89
all 2146
imp 2147 89
= 169 1488
imp 2149 89
all 2150
imp 2151 89
= 59 1856
imp 2153 89
all 2154
imp 2155 89
imp 2156 371
all 2157
imp 2158 391
imp 2158 89
imp 2160 405
imp 2161 89
imp 2159 2162
imp 2163 89
imp 292 2164
imp 2152 2165
all 2166
all 2167
* 1654 5
s 2169
= 224 2170
imp 2171 89
all 2172
imp 2173 89
* 1 2170
+ 2175 127
= 17 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2174 2181
imp 2182 89
imp 2183 89
imp 2168 2184
imp 2185 89
imp 2186 89
imp 356 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
s 1488
= 169 2196
imp 2197 89
all 2198
imp 2199 89
imp 2200 2165
all 2201
all 2202
s 1654
* 2204 5
s 2205
= 414 2206
imp 2207 89
all 2208
imp 2209 89
* 1 2206
+ 2211 112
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
imp 356 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 108
imp 2195 2232
imp 2148 2233
all 2234
+ 476 1
= 2236 112
imp 2237 89
all 2238
imp 2239 89
= 169 1785
imp 2241 89
all 2242
imp 2243 89
v n14
= 59 2245
imp 2246 89
all 2247
imp 2248 89
imp 2249 371
all 2250
imp 2251 391
imp 2251 89
imp 2253 405
imp 2254 89
imp 2252 2255
imp 2256 89
imp 292 2257
imp 2244 2258
all 2259
all 2260
* 2105 5
s 2262
= 224 2263
imp 2264 89
all 2265
imp 2266 89
* 1 2263
+ 2268 127
= 17 2269
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 2267 2274
imp 2275 89
imp 2276 89
imp 2261 2277
imp 2278 89
imp 2279 89
imp 356 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 524 2258
all 2289
all 2290
imp 2291 557
imp 2292 89
imp 2293 89
imp 356 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 108
imp 2288 2303
imp 2240 2304
all 2305
all 2306
v n15
= 59 2308
imp 2309 89
all 2310
imp 2311 89
imp 2312 371
all 2313
imp 2314 391
imp 2314 89
imp 2316 405
imp 2317 89
imp 2315 2318
imp 2319 89
imp 292 2320
imp 1203 2321
all 2322
all 2323
imp 2324 1222
imp 2325 89
imp 2326 89
imp 356 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 524 2321
all 2336
all 2337
imp 2338 557
imp 2339 89
imp 2340 89
imp 356 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 108
imp 2335 2350
imp 132 2351
all 2352
all 2353
all 2354
spec 1254 225 1532
spec 2355 127 2356
spec 2307 223 2357
spec 2235 1 2358
spec 2143 5 2359
spec 102 127 1532
mp 2075 2360 2361
mp 1954 2362 1532
mp 2071 2363 1532
mp 204 2047 2364
mp 117 1532 2365
intro 2366
gen 2367
mp 1956 1988 2368
intro 2369
dne 2370
intro 2371
gen 2372
subst 1704 1 5 1927 2373
mp 1619 1532 2374
intro 2375
mp 1706 1532 1532
intro 2377
intro 2378
mp 1709 1917 2379
intro 2380
dne 2381
mp 1652 2382 1532
subst 1705 5 193 2383 1926
= 414 17
imp 2385 89
all 2386
imp 2387 89
= 224 5
imp 2389 89
all 2390
imp 2391 89
imp 365 1844
all 2393
imp 2394 194
imp 2394 89
imp 2396 104
imp 2397 89
imp 2395 2398
imp 365 370
imp 480 2400
all 2401
imp 2402 1121
imp 2402 89
imp 2404 1123
imp 2405 89
imp 2403 2406
imp 2407 89
imp 2140 2408
imp 2104 2409
imp 480 370
imp 529 2411
all 2412
imp 2413 1121
imp 2413 89
imp 2415 1123
imp 2416 89
imp 2414 2417
imp 2418 89
imp 2231 2419
imp 2195 2420
all 2421
imp 2291 608
imp 2423 89
imp 2424 89
imp 356 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 1089 2258
all 2434
all 2435
imp 2436 1109
imp 2437 89
imp 2438 89
imp 356 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 1143 577
all 2448
imp 2449 1121
imp 2449 89
imp 2451 1123
imp 2452 89
imp 2450 2453
imp 2454 89
imp 2447 2455
imp 2433 2456
all 2457
all 2458
spec 1132 225 1532
spec 2459 127 2460
spec 2422 1 2461
spec 2410 5 2462
mp 1954 2463 1532
mp 2071 2464 1532
mp 2395 1532 1532
intro 2466
intro 2467
mp 2399 2465 2468
intro 2469
dne 2470
* 470 1
= 2472 1765
imp 2473 89
all 2474
imp 2475 89
* 361 1
= 2477 1331
imp 2478 89
all 2479
imp 2480 89
imp 1283 1269
all 2482
imp 480 1269
all 2484
imp 2483 2485
imp 2481 2486
* 476 1
= 2488 17
imp 2489 89
all 2490
imp 2491 89
imp 529 1269
all 2493
imp 1271 2494
imp 2492 2495
all 2496
spec 1277 225 1532
spec 2497 1646 2498
spec 2487 127 2499
* 225 470
= 2501 1646
spec 2474 470 1532
= 1 1765
* 1 361
= 2477 2505
spec 66 470 1532
spec 2506 225 2507
refl 1646
law 2509
subst 2504 1646 2501 2508 2510
mp 2502 2503 2511
intro 2512
mp 2476 2500 2513
mp 1846 2514 1532
mp 2394 2471 2515
subst 1705 5 193 2516 1926
= 224 6
imp 2518 89
all 2519
imp 2520 89
imp 906 2521
spec 175 17 1532
spec 2522 1 2523
mp 121 2524 2046
subst 2392 193 5 2517 2525
mp 2388 1532 2526
intro 2527
gen 2528
mp 1956 1988 2529
intro 2530
dne 2531
intro 2532
gen 2533
subst 1704 193 5 2384 2534
mp 1619 1532 2535
intro 2536
mp 1653 2376 2537
intro 2538
dne 2539
intro 2540
imp 1739 1632
imp 2542 89
imp 2543 89
imp 356 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 1954 108
all 2553
imp 2552 2554
spec 2555 1 1532
mp 1560 2556 1532
mp 1645 2541 2557
mp 1619 1532 2558
intro 2559
gen 2560
mp 1562 1581 2561
intro 2562
dne 2563
intro 2564
gen 2565
intro 2566
gen 2567
mp 1330 1546 2568
gen 2569
gen 2570
intro 2571
spec 1041 1 1532
* 127 1
= 2574 112
imp 2575 89
all 2576
imp 2577 89
= 70 225
imp 2579 89
all 2580
imp 2581 89
* 225 1
= 2583 5
imp 2584 89
all 2585
imp 2586 89
imp 2587 1259
imp 2582 2588
spec 1267 1 1532
spec 1266 112 2590
spec 2589 17 2591
mp 576 2592 1532
mp 2578 2593 1532
mp 369 2573 2594
mp 701 2595 1532
intro 2596
intro 2597
gen 2598
intro 2599
intro 2600
gen 2601
gen 2602
gen 2603
mp 1278 2572 2604
intro 2605
= 2574 17
imp 2607 89
all 2608
imp 2609 89
= 2583 112
imp 2611 89
all 2612
imp 2613 89
* 127 59
= 2615 17
spec 2612 59 1532
* 225 69
= 2618 1
* 127 5
* 2620 1
* 225 17
* 2622 5
= 2623 1
= 2623 64
refl 2621
law 2626
subst 2625 2620 112 1532 2627
subst 2624 671 17 1532 2628
= 1 2623
* 2622 1
* 225 70
= 2631 2632
* 470 5
* 2634 1
* 470 59
= 2635 2636
all 2637
spec 86 127 1532
spec 2638 5 2639
spec 2633 1 2640
subst 2630 2621 2615 2641 2627
subst 2619 2621 17 2629 2642
mp 2616 2617 2643
intro 2644
mp 2614 1532 2645
intro 2646
gen 2647
mp 674 1532 2648
intro 2649
dne 2650
mp 2610 1532 2651
intro 2652
gen 2653
mp 674 1532 2654
intro 2655
dne 2656
intro 2657
intro 2658
gen 2659
gen 2660
gen 2661
mp 1268 2606 2662
intro 2663
= 25 135
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 117 2669
+ 525 225
= 169 2671
imp 2672 89
all 2673
imp 2674 89
imp 2675 1671
all 2676
all 2677
+ 361 112
s 2679
* 2680 5
s 2681
= 224 2682
imp 2683 89
all 2684
imp 2685 89
* 1 2682
+ 2687 127
= 17 2688
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 2686 2693
imp 2694 89
imp 2695 89
imp 2678 2696
imp 2697 89
imp 2698 89
imp 356 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
+ 1139 470
= 169 2708
imp 2709 89
all 2710
imp 2711 89
imp 2712 1969
all 2713
all 2714
+ 476 127
s 2716
* 2717 5
s 2718
= 414 2719
imp 2720 89
all 2721
imp 2722 89
* 1 2719
+ 2724 112
= 17 2725
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 2723 2730
imp 2731 89
imp 2732 89
imp 2715 2733
imp 2734 89
imp 2735 89
imp 356 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
= 8 133
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 906 2749
imp 2750 89
imp 2744 2751
+ 1488 470
= 169 2753
imp 2754 89
all 2755
imp 2756 89
imp 2757 2165
all 2758
all 2759
+ 525 127
s 2761
* 2762 5
s 2763
= 414 2764
imp 2765 89
all 2766
imp 2767 89
* 1 2764
+ 2769 112
= 17 2770
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
imp 2768 2775
imp 2776 89
imp 2777 89
imp 2760 2778
imp 2779 89
imp 2780 89
imp 356 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
+ 225 17
= 8 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
imp 2003 2795
imp 2796 89
imp 2789 2797
all 2798
+ 226 1
= 2800 1804
imp 2801 89
all 2802
imp 2803 89
+ 1809 225
= 17 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2804 2810
imp 2811 89
imp 2812 89
imp 1930 2813
imp 2814 89
imp 2815 89
imp 356 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
+ 1785 470
= 169 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 2258
all 2830
all 2831
+ 1139 127
s 2833
* 2834 5
s 2835
= 414 2836
imp 2837 89
all 2838
imp 2839 89
* 1 2836
+ 2841 112
= 17 2842
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 2840 2847
imp 2848 89
imp 2849 89
imp 2832 2850
imp 2851 89
imp 2852 89
imp 356 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 1192
all 2862
all 2863
imp 2043 2864
imp 953 2165
all 2866
all 2867
imp 2868 1029
imp 2869 89
imp 2870 89
imp 356 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 1138 2321
all 2880
all 2881
imp 2882 1173
imp 2883 89
imp 2884 89
imp 356 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 1192
all 2894
all 2895
imp 2879 2896
all 2897
spec 1198 225 1532
spec 2898 127 2899
spec 2865 17 2900
mp 2824 2901 1532
spec 2799 1 2902
spec 2752 5 2903
imp 858 1969
all 2905
all 2906
* 246 5
s 2908
= 2800 2909
imp 2910 89
all 2911
imp 2912 89
* 1 2909
+ 2914 225
= 17 2915
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 2913 2920
imp 2921 89
imp 2922 89
imp 2907 2923
imp 2924 89
imp 2925 89
imp 356 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
= 1 826
refl 128
law 2936
subst 2935 128 112 1532 2937
subst 2934 112 128 2938 1532
mp 2707 2904 2939
mp 117 1532 1532
intro 2941
intro 2942
mp 2670 2940 2943
intro 2944
dne 2945
mp 117 1532 2946
intro 2947
gen 2948
mp 131 1532 2949
intro 2950
dne 2951
intro 2952
intro 2953
intro 2954
gen 2955
gen 2956
gen 2957
gen 2958
gen 2959
mp 1255 2664 2960
intro 2961
+ 476 471
= 169 2963
imp 2964 89
all 2965
imp 2966 89
imp 2967 1152
all 2968
all 2969
+ 470 223
s 2971
* 2972 5
s 2973
= 414 2974
imp 2975 89
all 2976
imp 2977 89
* 1 2974
+ 2979 112
= 17 2980
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 2978 2985
imp 2986 89
imp 2987 89
imp 2970 2988
imp 2989 89
imp 2990 89
imp 356 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
+ 112 168
= 8 3000
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
imp 121 3005
imp 3006 89
imp 2999 3007
all 3008
imp 1194 3009
all 3010
+ 361 0
= 169 3012
imp 3013 89
all 3014
imp 3015 89
imp 3016 538
all 3017
all 3018
+ 225 0
s 3020
* 3021 5
s 3022
= 414 3023
imp 3024 89
all 3025
imp 3026 89
* 1 3023
+ 3028 112
= 17 3029
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 3027 3034
imp 3035 89
imp 3036 89
imp 3019 3037
imp 3038 89
imp 3039 89
imp 356 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
+ 17 0
= 8 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
imp 108 3054
imp 3055 89
imp 3048 3056
all 3057
ind 1194
= 17 1
imp 3060 121
spec 110 5 1532
spec 3061 1 3062
= 2800 1208
imp 3064 89
all 3065
imp 3066 89
+ 1213 225
= 17 3068
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
imp 3067 3073
imp 3074 89
imp 3075 89
imp 1206 3076
imp 3077 89
imp 3078 89
imp 356 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 1643 3060
imp 3087 3088
imp 1930 1818
imp 3090 89
imp 3091 89
imp 356 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 1954 104
imp 3100 3101
all 3102
imp 524 1969
all 3104
all 3105
imp 3106 608
imp 3107 89
imp 3108 89
imp 356 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3106 557
imp 3118 89
imp 3119 89
imp 356 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 104
imp 3117 3129
all 3130
all 3131
spec 624 112 1532
spec 3132 17 3133
spec 3103 5 3134
spec 3089 1 3135
mp 619 3136 1532
imp 858 1152
all 3138
all 3139
= 224 2909
imp 3141 89
all 3142
imp 3143 89
+ 2914 127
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
imp 356 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
add0 17
law 3165
subst 3164 3049 17 3166 1532
mp 568 3137 3167
mp 104 3063 3168
mp 108 1532 3169
+ 5 0
= 1 3171
spec 110 1 1532
spec 109 3171 3173
= 1 3049
add0 5
law 3176
refl 3171
law 3178
subst 3175 3171 5 3177 3179
subst 1705 5 1 3168 1926
subst 104 5 3171 3180 3181
mp 3172 3174 3182
mp 3053 3170 3183
intro 3184
intro 3185
gen 3186
mp 3058 3059 3187
+ 525 361
= 169 3189
imp 3190 89
all 3191
imp 3192 89
imp 3193 1671
all 3194
all 3195
+ 361 225
s 3197
* 3198 5
s 3199
= 414 3200
imp 3201 89
all 3202
imp 3203 89
* 1 3200
+ 3205 112
= 17 3206
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 3204 3211
imp 3212 89
imp 3213 89
imp 3196 3214
imp 3215 89
imp 3216 89
imp 356 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
spec 1986 135 1987
+ 127 246
= 25 3229
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 1992 3234
imp 3235 89
+ 127 112
= 8 3237
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
imp 906 3242
imp 3243 89
= 59 1156
imp 3245 89
all 3246
imp 3247 89
imp 3248 370
imp 365 3249
all 3250
imp 3251 89
+ 225 223
= 8 3253
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
imp 2003 3258
imp 3259 89
imp 3251 194
imp 3252 104
imp 3262 89
imp 3261 3263
s 3189
= 169 3265
imp 3266 89
all 3267
imp 3268 89
imp 3269 1671
all 3270
all 3271
s 3198
* 3273 5
s 3274
= 224 3275
imp 3276 89
all 3277
imp 3278 89
* 1 3275
+ 3280 127
= 17 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 3279 3286
imp 3287 89
imp 3288 89
imp 3272 3289
imp 3290 89
imp 3291 89
imp 356 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
+ 1139 476
= 169 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 1969
all 3306
all 3307
s 1134
* 3309 5
s 3310
= 224 3311
imp 3312 89
all 3313
imp 3314 89
* 1 3311
+ 3316 127
= 17 3317
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
imp 3315 3322
imp 3323 89
imp 3324 89
imp 3308 3325
imp 3326 89
imp 3327 89
imp 356 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
s 3301
= 169 3337
imp 3338 89
all 3339
imp 3340 89
imp 3341 1969
all 3342
all 3343
s 3309
* 3345 5
s 3346
= 414 3347
imp 3348 89
all 3349
imp 3350 89
* 1 3347
+ 3352 112
= 17 3353
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
imp 3351 3358
imp 3359 89
imp 3360 89
imp 3344 3361
imp 3362 89
imp 3363 89
imp 356 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
= 59 3197
imp 3373 89
all 3374
imp 3375 89
imp 3376 370
imp 480 3377
all 3378
imp 3379 1121
imp 3379 89
imp 3381 1123
imp 3382 89
imp 3380 3383
imp 3384 89
imp 3372 3385
imp 3336 3386
+ 1488 525
= 169 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 2165
all 3393
all 3394
* 3265 5
s 3396
= 224 3397
imp 3398 89
all 3399
imp 3400 89
* 1 3397
+ 3402 127
= 17 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 3401 3408
imp 3409 89
imp 3410 89
imp 3395 3411
imp 3412 89
imp 3413 89
imp 356 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
s 3388
= 169 3423
imp 3424 89
all 3425
imp 3426 89
imp 3427 2165
all 3428
all 3429
s 3265
* 3431 5
s 3432
= 414 3433
imp 3434 89
all 3435
imp 3436 89
* 1 3433
+ 3438 112
= 17 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3437 3444
imp 3445 89
imp 3446 89
imp 3430 3447
imp 3448 89
imp 3449 89
imp 356 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
= 59 1134
imp 3459 89
all 3460
imp 3461 89
imp 3462 370
imp 529 3463
all 3464
imp 3465 1121
imp 3465 89
imp 3467 1123
imp 3468 89
imp 3466 3469
imp 3470 89
imp 3458 3471
imp 3422 3472
all 3473
spec 2459 133 2460
spec 3474 1 3475
spec 3387 5 3476
mp 3225 3477 1532
+ 127 168
s 133
+ 225 246
= 3481 1
+ 17 127
+ 51 3483
+ 225 112
s 3485
= 1 3486
= 3486 1
+ 3483 51
+ 112 225
+ 3490 51
= 3491 1
+ 51 127
+ 17 3493
+ 112 341
+ 51 113
= 3495 3496
+ 127 8
+ 5 128
= 3498 3499
all 3500
spec 34 17 1532
spec 3501 51 3502
spec 3497 127 3503
+ 127 51
+ 17 3505
+ 225 51
+ 112 3507
= 3508 113
+ 1 225
= 1995 3510
spec 15 127 1532
spec 3511 51 3512
refl 3506
law 3514
subst 3509 3505 3493 3513 3515
+ 3490 1
+ 112 1995
= 3517 3518
+ 127 5
+ 3520 1
= 3521 3498
all 3522
spec 23 17 1532
spec 3523 127 3524
spec 3519 51 3525
subst 3492 3506 3494 3516 3526
subst 3492 3494 3484 3504 3527
s 3483
= 1 3491
+ 3483 0
s 3531
+ 3490 0
s 3533
= 3534 193
add0 3483
law 3536
refl 3532
law 3538
subst 3535 3531 3483 3537 3539
addS 3483 0
law 3541
subst 3492 3532 3529 3540 3542
refl 3489
law 3544
subst 3530 3489 3529 3543 3545
= 3486 193
spec 3511 17 3512
refl 3480
law 3549
subst 3547 133 3483 3548 3550
subst 3488 3529 3489 3546 3551
subst 3488 3489 3484 3528 3552
subst 3487 3480 3484 3553 3550
+ 51 17
+ 127 3555
+ 51 112
+ 225 3557
= 3558 1
+ 51 133
+ 51 3485
= 3561 341
refl 3560
law 3563
subst 3562 133 3483 3548 3564
+ 225 341
+ 51 1995
= 3566 3567
+ 470 8
+ 5 2076
= 3569 3570
all 3571
spec 34 127 1532
spec 3572 51 3573
spec 3568 17 3574
subst 3559 3560 3484 3565 3575
= 3481 1995
= 246 1
+ 17 51
+ 1 112
= 113 3580
spec 15 17 1532
spec 3581 51 3582
+ 112 51
= 1 3584
= 3584 1
s 3049
+ 112 0
s 3588
= 3589 193
refl 3587
law 3591
subst 3590 3049 17 3166 3592
addS 17 0
law 3594
subst 3586 3587 168 3593 3595
refl 3579
law 3597
subst 3585 3579 168 3596 3598
subst 3578 3579 3555 3583 3599
refl 3479
law 3601
subst 3577 168 3555 3600 3602
subst 3482 3556 3484 3576 3603
subst 3482 3484 3480 3554 3604
subst 2934 3479 3480 3605 1532
mp 3300 3478 3606
mp 3262 1532 1532
intro 3608
intro 3609
mp 3264 3607 3610
intro 3611
dne 3612
mp 3252 3613 1532
subst 1705 5 1 3614 1926
= 8 3229
imp 3616 89
all 3617
imp 3618 89
mp 906 1532 1532
+ 3237 1
= 3621 3229
imp 3622 89
all 3623
imp 3624 89
+ 225 127
= 25 3626
imp 3627 89
all 3628
imp 3629 89
+ 3626 1
= 3631 5
imp 3632 89
all 3633
imp 3634 89
imp 3635 108
imp 3630 3636
spec 125 1 1532
spec 124 1185 3638
spec 3637 3000 3639
mp 3241 3640 1532
= 113 246
imp 3642 89
all 3643
imp 3644 89
= 128 127
imp 3646 89
all 3647
imp 3648 89
= 1995 225
imp 3650 89
all 3651
imp 3652 89
= 3631 826
imp 3654 89
all 3655
imp 3656 89
imp 906 3657
imp 3653 3658
= 2076 470
imp 3660 89
all 3661
imp 3662 89
+ 470 17
+ 3664 1
+ 470 5
= 3665 3666
imp 3667 89
all 3668
imp 3669 89
imp 108 3670
imp 3663 3671
all 3672
= 2144 112
imp 3674 89
all 3675
imp 3676 89
+ 361 17
+ 3678 1
= 3679 135
imp 3680 89
all 3681
imp 3682 89
imp 108 3683
imp 3677 3684
all 3685
all 3686
spec 144 112 1532
spec 3687 112 3688
spec 3673 17 3689
spec 3659 168 3690
spec 92 112 1532
mp 3649 3691 3692
spec 102 17 1532
mp 3645 3693 3694
mp 3625 3641 3695
mp 3619 3620 3696
intro 3697
subst 3260 1 5 3615 3698
mp 3236 1532 3699
intro 3700
mp 3261 1532 1532
intro 3702
intro 3703
mp 3264 3607 3704
intro 3705
dne 3706
mp 3251 3707 1532
subst 1705 5 193 3708 1926
= 7 3229
imp 3710 89
all 3711
imp 3712 89
= 128 6
imp 3714 89
all 3715
imp 3716 89
= 2076 17
imp 3718 89
all 3719
imp 3720 89
= 2076 5
imp 3722 89
all 3723
imp 3724 89
imp 108 3725
imp 3721 3726
all 3727
spec 125 112 1532
spec 3728 1 3729
spec 2005 193 3730
mp 906 3731 1532
spec 102 1 1532
mp 102 3732 3733
mp 3717 1532 3734
= 7 6
imp 3736 89
all 3737
imp 3738 89
= 169 168
imp 3740 89
all 3741
imp 3742 89
imp 186 186
imp 3743 3744
= 414 5
imp 3746 89
all 3747
imp 3748 89
imp 108 3749
imp 2388 3750
all 3751
spec 125 193 1532
spec 3752 193 3753
spec 3745 3000 3754
= 193 193
= 6 1
imp 3757 186
spec 110 193 1532
spec 3758 193 3759
refl 193
law 3761
mp 3756 3760 3762
mp 3739 3755 3763
s 3237
+ 3765 1
= 3766 3229
imp 3767 89
all 3768
imp 3769 89
= 7 3765
imp 3771 89
all 3772
imp 3773 89
s 3626
= 169 3775
imp 3776 89
all 3777
imp 3778 89
+ 3775 1
= 3780 5
imp 3781 89
all 3782
imp 3783 89
imp 3784 186
imp 3779 3785
s 1185
spec 3752 3787 3753
spec 3786 3000 3788
spec 175 1 1532
spec 174 1185 3790
mp 3241 3791 1532
mp 3774 3789 3792
= 3787 3000
= 3765 1
imp 3795 3784
spec 110 3787 1532
spec 3796 3000 3797
+ 17 112
+ 51 3799
= 1 3229
= 3229 1
+ 112 3555
+ 127 3557
= 3804 1
+ 51 1185
+ 51 3237
= 3807 341
+ 1 127
= 128 3809
spec 15 112 1532
spec 3810 17 3811
refl 3806
law 3813
subst 3808 1185 3799 3812 3814
+ 127 341
+ 51 128
= 3816 3817
+ 225 8
+ 5 1995
= 3819 3820
all 3821
spec 34 112 1532
spec 3822 51 3823
spec 3818 17 3824
subst 3805 3806 3800 3815 3825
= 3229 128
refl 3000
law 3828
subst 3827 168 3555 3600 3829
subst 3802 3803 3800 3826 3830
subst 3801 3000 3800 3831 3829
+ 3799 51
+ 112 127
+ 3834 51
= 3835 1
+ 17 3557
spec 3497 112 3503
+ 17 3584
+ 112 3505
= 3840 113
spec 3810 51 3811
refl 3839
law 3843
subst 3841 3584 3557 3842 3844
+ 3834 1
+ 112 128
= 3846 3847
spec 3523 112 3524
spec 3848 51 3849
subst 3836 3839 3837 3845 3850
subst 3836 3837 3800 3838 3851
s 3799
= 1 3835
+ 3799 0
s 3855
+ 3834 0
s 3857
= 3858 193
add0 3799
law 3860
refl 3856
law 3862
subst 3859 3855 3799 3861 3863
addS 3799 0
law 3865
subst 3836 3856 3853 3864 3866
refl 3833
law 3868
subst 3854 3833 3853 3867 3869
= 3765 193
refl 3787
law 3872
subst 3871 1185 3799 3812 3873
subst 3795 3853 3833 3870 3874
subst 3795 3833 3800 3852 3875
subst 3795 3800 3000 3832 3876
mp 3794 3798 3877
mp 3770 3793 3878
mp 3713 3764 3879
mp 3713 3735 3880
intro 3881
subst 3260 193 5 3709 3882
mp 3236 1532 3883
intro 3884
mp 3252 3701 3885
intro 3886
dne 3887
intro 3888
mp 3241 1532 1532
intro 3890
intro 3891
mp 3243 1532 3892
intro 3893
dne 3894
mp 3241 3889 3895
intro 3896
intro 3620
intro 3898
mp 3243 1532 3899
intro 3900
dne 3901
mp 906 3897 3902
intro 3903
= 414 3311
imp 3905 89
all 3906
imp 3907 89
+ 3316 112
= 17 3909
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
imp 3908 3914
imp 3915 89
imp 3916 89
imp 3308 3917
imp 3918 89
imp 3919 89
imp 356 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
= 8 3626
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
imp 2003 3933
imp 3934 89
imp 3928 3935
spec 3936 1 1532
mp 3225 3937 1532
mp 3244 3904 3938
mp 3236 1532 3939
intro 3940
gen 3941
mp 3227 3228 3942
intro 3943
dne 3944
intro 3945
gen 3946
intro 3947
gen 3948
mp 3011 3188 3949
intro 3950
gen 3951
gen 3952
gen 3953
mp 1199 2962 3954
intro 3955
+ 493 1
= 3957 1095
imp 3958 89
all 3959
imp 3960 89
+ 1100 223
= 17 3962
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
imp 3961 3967
imp 3968 89
imp 3969 89
imp 1092 3970
imp 3971 89
imp 3972 89
imp 356 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
= 224 1592
imp 3982 89
all 3983
imp 3984 89
+ 1597 127
= 17 3986
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
imp 3985 3991
imp 3992 89
imp 3993 89
imp 1589 3994
imp 3995 89
imp 3996 89
imp 356 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 1617 104
imp 4005 4006
imp 1702 104
imp 2071 4008
all 4009
spec 3132 168 3133
spec 4010 1 4011
spec 4007 6 4012
mp 1120 4013 1532
imp 629 1770
all 4015
= 1050 1592
imp 4017 89
all 4018
imp 4019 89
+ 1597 246
= 17 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4020 4026
imp 4027 89
imp 4028 89
imp 1589 4029
imp 4030 89
imp 4031 89
imp 356 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4016 4040
imp 1643 4041
imp 953 1671
all 4043
all 4044
imp 4045 1029
imp 4046 89
imp 4047 89
imp 356 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 475 1671
all 4057
all 4058
imp 4059 1063
imp 4060 89
imp 4061 89
imp 356 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 373 4070
imp 4056 4071
all 4072
spec 1078 112 1532
spec 4073 17 4074
spec 4042 5 4075
mp 619 4076 1532
mp 579 4077 1532
mp 3981 4014 4078
intro 4079
mp 1122 1532 4080
imp 1092 1725
imp 4082 89
imp 4083 89
imp 356 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
spec 4007 5 4012
mp 1120 4093 1532
imp 4016 89
imp 4095 1617
imp 1643 4096
imp 4059 509
imp 4098 89
imp 4099 89
imp 356 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 393 4108
imp 4056 4109
all 4110
spec 1047 112 1532
spec 4111 17 4112
spec 4097 5 4113
mp 619 4114 1532
mp 581 4115 1532
mp 4092 4094 4116
intro 4117
mp 1124 4081 4118
intro 4119
intro 4120
intro 4121
gen 4122
gen 4123
gen 4124
gen 4125
mp 1133 3956 4126
intro 4127
imp 520 89
all 4129
imp 4130 89
imp 1082 4131
all 4132
imp 438 89
all 4134
imp 4135 89
ind 1082
spec 4134 0 1532
spec 653 1 1532
mp 653 4138 4139
intro 4140
mp 4136 4137 4141
imp 1120 89
all 4143
imp 4144 89
spec 4143 1 1532
imp 581 1120
imp 568 4147
imp 953 1152
all 4149
all 4150
imp 4151 1029
imp 4152 89
imp 4153 89
imp 356 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 475 1152
all 4163
all 4164
imp 4165 509
imp 4166 89
imp 4167 89
imp 356 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 633 4176
imp 4162 4177
all 4178
spec 1047 17 1532
spec 4179 5 4180
spec 4148 1 4181
mp 1040 4182 1532
mp 1043 4183 1532
mp 520 4146 4184
intro 4185
mp 4145 1532 4186
intro 4187
spec 4143 193 1532
= 1050 1095
imp 4190 89
all 4191
imp 4192 89
+ 1100 246
= 17 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 4193 4199
imp 4200 89
imp 4201 89
imp 1092 4202
imp 4203 89
imp 4204 89
imp 356 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 579 4213
imp 568 4214
imp 4165 1063
imp 4216 89
imp 4217 89
imp 356 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 631 4226
imp 4162 4227
all 4228
spec 1078 17 1532
spec 4229 5 4230
spec 4215 1 4231
mp 1040 4232 1532
mp 1042 4233 1532
mp 1074 4189 4234
intro 4235
mp 4145 1532 4236
intro 4237
mp 1043 4188 4238
intro 4239
dne 4240
mp 4145 1532 4241
intro 4242
gen 4243
mp 1081 1532 4244
intro 4245
dne 4246
intro 4247
gen 4248
mp 4133 4142 4249
gen 4250
mp 1084 4128 4251
intro 4252
+ 1093 1
= 4254 1592
imp 4255 89
all 4256
imp 4257 89
+ 1597 226
= 17 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
imp 4258 4264
imp 4265 89
imp 4266 89
imp 1589 4267
imp 4268 89
imp 4269 89
imp 356 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
= 7 751
imp 4279 89
all 4280
imp 4281 89
* 1 751
+ 4283 5
= 470 4284
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 4282 4289
imp 4290 89
imp 4291 292
imp 1586 4292
all 4293
all 4294
imp 4295 89
imp 4266 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 873 292
imp 1658 4304
all 4305
all 4306
imp 4307 89
imp 1690 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
= 525 961
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
imp 959 4321
imp 4322 89
imp 4323 292
imp 953 4324
all 4325
all 4326
imp 4327 89
imp 949 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
all 4336
all 4337
spec 984 5 1532
spec 4338 1 4339
spec 982 246 4340
spec 4316 168 4341
+ 1590 1
= 4343 1677
imp 4344 89
all 4345
imp 4346 89
+ 1682 471
= 17 4348
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 4347 4353
imp 4354 89
imp 4355 89
imp 1674 4356
imp 4357 89
imp 4358 89
imp 356 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
+ 1675 1
= 4368 2115
imp 4369 89
all 4370
imp 4371 89
+ 2120 1085
= 17 4373
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
imp 4372 4378
imp 4379 89
imp 4380 89
imp 2112 4381
imp 4382 89
imp 4383 89
imp 356 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 2402 4266
= 2800 1592
imp 4394 89
all 4395
imp 4396 89
+ 1597 225
= 17 4398
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
imp 4397 4403
imp 4404 89
imp 2404 4405
imp 4406 89
imp 4393 4407
imp 4408 89
= 112 349
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
imp 347 4414
imp 4415 89
= 225 285
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
imp 283 4421
imp 4422 89
= 225 384
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
imp 382 4428
imp 4429 89
imp 1664 4430
= 225 398
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
imp 397 4436
imp 4437 89
imp 1666 4438
imp 4439 89
imp 4431 4440
imp 4441 89
imp 4423 4442
imp 1658 4443
all 4444
all 4445
= 112 4348
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 4347 4451
imp 4452 89
imp 4453 89
imp 4446 4454
imp 4455 89
imp 4456 89
imp 4416 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
spec 4390 5 1532
spec 4460 1 1532
* 51 112
s 4465
= 341 4466
imp 4467 89
all 4468
imp 4469 89
* 1 4466
+ 4471 0
= 127 4472
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
imp 4470 4477
imp 4478 89
= 341 471
imp 4480 89
all 4481
imp 4482 89
= 341 1085
imp 4484 89
all 4485
imp 4486 89
* 51 127
s 4488
= 7 4489
imp 4490 89
all 4491
imp 4492 89
* 1 4489
+ 4494 5
= 225 4495
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
imp 4493 4500
imp 4501 89
* 51 17
s 4503
= 7 4504
imp 4505 89
all 4506
imp 4507 89
* 1 4504
+ 4509 5
= 112 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 4508 4515
imp 4516 89
imp 4502 4517
imp 4487 4518
spec 4294 0 1532
spec 4519 0 4520
spec 445 225 1532
mp 4483 4521 4522
mp 4479 4523 1532
mp 356 1532 4524
= 5 361
imp 4526 89
* 376 225
s 4528
= 375 4529
imp 4530 89
all 4531
imp 4532 89
* 1 4529
+ 4534 6
= 470 4535
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 4533 4540
imp 4541 89
+ 376 1
= 4543 1582
imp 4544 89
all 4545
imp 4546 89
= 1050 1654
imp 4548 89
all 4549
imp 4550 89
* 1049 470
s 4552
= 7 4553
imp 4554 89
all 4555
imp 4556 89
* 1 4553
+ 4558 5
= 361 4559
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 4557 4564
imp 4565 89
* 1049 127
s 4567
= 7 4568
imp 4569 89
all 4570
imp 4571 89
* 1 4568
+ 4573 5
= 225 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 4572 4579
imp 4580 89
imp 4566 4581
imp 4551 4582
imp 968 4291
imp 2109 4584
all 4585
spec 4586 6 1532
spec 4583 193 4587
= 1050 6
imp 4589 89
all 4590
imp 4591 89
imp 3749 4592
spec 175 6 1532
spec 4593 361 4594
mp 1203 4595 1532
mp 4547 4588 4596
imp 1145 4542
= 7 4529
imp 4599 89
all 4600
imp 4601 89
+ 4534 5
= 470 4603
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
imp 4602 4608
imp 4609 89
imp 1147 4610
imp 4611 89
imp 4598 4612
= 414 525
imp 4614 89
all 4615
imp 4616 89
* 246 470
s 4618
= 7 4619
imp 4620 89
all 4621
imp 4622 89
* 1 4619
+ 4624 5
= 361 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 4623 4630
imp 4631 89
imp 1662 577
all 4633
= 375 4553
imp 4635 89
all 4636
imp 4637 89
+ 4558 6
= 361 4639
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 4638 4644
imp 4645 89
imp 4634 4646
imp 4634 89
imp 4648 4566
imp 4649 89
imp 4647 4650
imp 4651 89
imp 4632 4652
imp 4617 4653
* 376 361
s 4655
= 375 4656
imp 4657 89
all 4658
imp 4659 89
* 1 4656
+ 4661 6
= 476 4662
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
imp 4660 4667
imp 4668 89
imp 1962 4669
= 7 4656
imp 4671 89
all 4672
imp 4673 89
+ 4661 5
= 476 4675
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 4674 4680
imp 4681 89
imp 1964 4682
imp 4683 89
imp 4670 4684
imp 4685 89
imp 968 4686
imp 2013 4687
all 4688
spec 4689 5 1532
spec 4654 1 4690
mp 1203 4691 1532
all 4586
imp 2200 1001
all 4694
all 4695
= 414 1654
imp 4697 89
all 4698
imp 4699 89
imp 333 4632
imp 4700 4701
imp 4696 4702
s 1785
= 169 4704
imp 4705 89
all 4706
imp 4707 89
* 168 525
s 4709
= 7 4710
imp 4711 89
all 4712
imp 4713 89
* 1 4710
+ 4715 5
= 1139 4716
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
imp 4714 4721
imp 4722 89
imp 4723 968
imp 4708 4724
all 4725
all 4726
imp 4291 968
imp 2109 4728
imp 4727 4729
all 4730
* 168 1139
s 4732
= 7 4733
imp 4734 89
all 4735
imp 4736 89
* 1 4733
+ 4738 5
= 1488 4739
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
imp 4737 4744
imp 4745 89
imp 4746 1000
imp 858 4747
all 4748
all 4749
imp 873 1000
imp 1008 4751
imp 4750 4752
all 4753
all 4754
* 168 1488
s 4756
= 7 4757
imp 4758 89
all 4759
imp 4760 89
* 1 4757
+ 4762 5
= 1785 4763
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
imp 4761 4768
imp 4769 89
= 1139 866
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
imp 864 4775
imp 4776 89
imp 4770 4777
imp 858 4778
all 4779
all 4780
= 476 914
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
imp 912 4786
imp 4787 89
imp 4788 4723
imp 1008 4789
imp 4781 4790
all 4791
all 4792
all 4793
* 168 1785
s 4795
= 7 4796
imp 4797 89
all 4798
imp 4799 89
* 1 4796
+ 4801 5
= 1856 4802
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
imp 4800 4807
imp 4808 89
imp 4809 873
imp 858 4810
all 4811
all 4812
imp 1015 4746
imp 1008 4814
imp 4813 4815
all 4816
all 4817
all 4818
all 4819
= 2245 993
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 991 4825
imp 4826 89
imp 4827 873
imp 858 4828
all 4829
all 4830
= 1785 866
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
imp 864 4836
imp 4837 89
imp 1015 4838
imp 1008 4839
imp 4831 4840
all 4841
all 4842
all 4843
all 4844
all 4845
spec 1024 225 1532
spec 4846 127 4847
spec 4820 112 4848
spec 4794 17 4849
spec 4755 1085 4850
spec 4731 5 4851
spec 4703 1 4852
mp 4693 4853 1532
mp 1586 4854 1532
mp 292 4855 1532
mp 4291 4692 4856
mp 4598 1532 1532
intro 4858
intro 4859
mp 4613 4857 4860
intro 4861
dne 4862
mp 1145 4863 1532
mp 4542 4597 4864
intro 4865
mp 1146 1532 4866
spec 4583 1 4587
mp 4547 4868 4596
mp 4611 1532 1532
intro 4870
intro 4871
mp 4613 4857 4872
intro 4873
dne 4874
mp 1147 4875 1532
mp 4610 4869 4876
intro 4877
mp 1148 4867 4878
intro 4879
intro 4880
= 25 476
imp 4882 89
all 4883
imp 4884 89
imp 3060 89
imp 4886 3749
imp 121 4887
spec 210 5 1532
spec 4888 361 4889
= 414 6
imp 4891 89
all 4892
imp 4893 89
imp 4894 121
spec 685 5 1532
spec 4895 361 4896
mp 1586 4897 1532
mp 4885 4890 4898
mp 4527 4899 1532
mp 1203 4881 4900
mp 1151 1532 4901
intro 4902
imp 1662 1269
all 4904
* 374 127
s 4906
= 4543 4907
imp 4908 89
all 4909
imp 4910 89
* 1 4907
+ 4912 168
= 225 4913
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
imp 4911 4918
imp 4919 89
imp 4905 4920
imp 4905 89
= 169 4907
imp 4923 89
all 4924
imp 4925 89
+ 4912 17
= 225 4927
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
imp 4926 4932
imp 4933 89
imp 4922 4934
imp 4935 89
imp 4921 4936
imp 4937 89
subst 1705 5 361 1532 1926
imp 1143 370
imp 1662 4940
all 4941
* 2204 127
s 4943
= 375 4944
imp 4945 89
all 4946
imp 4947 89
* 1 4944
+ 4949 6
= 225 4950
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
imp 4948 4955
imp 4956 89
imp 4942 4957
imp 4942 89
= 7 4944
imp 4960 89
all 4961
imp 4962 89
+ 4949 5
= 225 4964
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 4963 4969
imp 4970 89
imp 4959 4971
imp 4972 89
imp 4958 4973
imp 4974 89
* 1582 112
s 4976
= 7 4977
imp 4978 89
all 4979
imp 4980 89
* 1 4977
+ 4982 5
= 127 4983
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
imp 4981 4988
imp 4989 89
+ 1085 1
= 4991 4977
imp 4992 89
all 4993
imp 4994 89
+ 4982 361
= 127 4996
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
imp 4995 5001
imp 5002 89
+ 1582 1
* 1654 127
s 5005
= 5004 5006
imp 5007 89
all 5008
imp 5009 89
* 1 5006
+ 5011 476
= 225 5012
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 5010 5017
imp 5018 89
= 7 5006
imp 5020 89
all 5021
imp 5022 89
+ 5011 5
= 225 5024
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
imp 5023 5029
imp 5030 89
= 361 1
imp 5031 5032
imp 5019 5033
* 2105 225
s 5035
= 169 5036
imp 5037 89
all 5038
imp 5039 89
* 1 5036
+ 5041 17
= 470 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 5040 5047
imp 5048 89
= 7 5036
imp 5050 89
all 5051
imp 5052 89
+ 5041 5
= 470 5054
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
imp 5053 5059
imp 5060 89
imp 5061 104
imp 5049 5062
all 5063
= 169 4619
imp 5065 89
all 5066
imp 5067 89
+ 4624 17
= 361 5069
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
imp 5068 5074
imp 5075 89
imp 4632 104
imp 5076 5077
all 5078
all 5079
= 476 314
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
imp 312 5085
imp 5086 89
= 476 326
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
imp 325 5092
imp 5093 89
imp 5094 104
imp 5087 5095
all 5096
all 5097
all 5098
spec 339 112 1532
spec 5099 17 5100
spec 5080 361 5101
spec 5064 470 5102
spec 5034 1 5103
* 1582 225
s 5105
= 4991 5106
imp 5107 89
all 5108
imp 5109 89
* 1 5106
+ 5111 361
= 470 5112
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 5110 5117
imp 5118 89
= 5004 1582
imp 5120 89
all 5121
imp 5122 89
+ 1654 1
= 5124 1654
imp 5125 89
all 5126
imp 5127 89
* 1654 470
s 5129
= 7 5130
imp 5131 89
all 5132
imp 5133 89
* 1 5130
+ 5135 5
= 361 5136
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
imp 5134 5141
imp 5142 89
imp 5143 5031
imp 5128 5144
spec 4586 361 1532
spec 5145 470 5146
spec 92 1085 1532
mp 5123 5147 5148
mp 5119 5149 1532
mp 5003 5104 5150
= 169 791
imp 5152 89
all 5153
imp 5154 89
* 1 791
+ 5156 17
= 225 5157
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
imp 5155 5162
imp 5163 89
subst 5164 5 361 1532 1532
mp 4990 5151 5165
subst 4975 470 1 5166 1532
subst 4938 361 5 4939 5167
mp 1151 1532 5168
intro 5169
mp 4527 4903 5170
intro 5171
dne 5172
intro 5173
intro 5174
gen 5175
gen 5176
mp 1589 1532 5177
mp 4266 5178 1532
intro 5179
mp 4269 4525 5180
intro 5181
mp 4272 4464 5182
intro 5183
mp 4462 4463 5184
intro 5185
intro 5186
intro 1532
mp 4393 1532 5188
mp 2402 1532 1532
intro 5190
dne 5191
intro 5192
mp 4406 5189 5193
intro 5194
mp 4409 5187 5195
intro 5196
mp 4295 1532 1532
intro 5198
intro 5199
mp 4297 1532 5200
intro 5201
dne 5202
mp 4295 5197 5203
intro 5204
mp 4266 1532 1532
intro 5206
intro 5207
mp 4297 1532 5208
intro 5209
dne 5210
mp 4266 5205 5211
intro 5212
mp 4298 5213 1532
mp 4392 1532 5214
intro 5215
gen 5216
mp 4300 1532 5217
intro 5218
dne 5219
mp 4367 1532 5220
intro 5221
gen 5222
mp 4303 4342 5223
intro 5224
dne 5225
intro 5226
mp 949 1532 1532
intro 5228
intro 5229
mp 1030 1532 5230
intro 5231
dne 5232
mp 949 5227 5233
intro 5234
mp 1028 1532 1532
intro 5236
intro 5237
mp 1030 1532 5238
intro 5239
dne 5240
mp 1028 5235 5241
intro 5242
mp 1031 1532 1532
intro 5244
intro 5245
mp 1033 1532 5246
intro 5247
dne 5248
mp 1031 5243 5249
intro 5250
mp 356 1532 1532
intro 5252
intro 5253
mp 1033 1532 5254
intro 5255
dne 5256
mp 356 5251 5257
intro 5258
mp 1034 5259 1532
mp 4278 1532 5260
intro 5261
gen 5262
mp 1036 1532 5263
intro 5264
dne 5265
mp 3981 1532 5266
intro 5267
gen 5268
mp 1039 1532 5269
intro 5270
dne 5271
intro 5272
intro 5273
gen 5274
gen 5275
gen 5276
mp 1079 4253 5277
intro 5278
imp 4405 89
imp 1589 5280
imp 5281 89
imp 5282 89
imp 356 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 4405 4296
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
spec 4316 17 4341
+ 471 1
= 5300 1677
imp 5301 89
all 5302
imp 5303 89
+ 1682 470
= 17 5305
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 5304 5310
imp 5311 89
imp 5312 89
imp 1674 5313
imp 5314 89
imp 5315 89
imp 356 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
= 4991 2115
imp 5325 89
all 5326
imp 5327 89
+ 2120 361
= 17 5329
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
imp 5328 5334
imp 5335 89
imp 5336 89
imp 2112 5337
imp 5338 89
imp 5339 89
imp 356 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
= 112 5305
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
imp 5304 5353
imp 5354 89
imp 5355 89
imp 4446 5356
imp 5357 89
imp 5358 89
imp 4416 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
spec 5346 5 1532
spec 5362 1 1532
mp 4405 5178 1532
intro 5367
mp 5282 4525 5368
intro 5369
mp 5285 5366 5370
intro 5371
mp 5364 5365 5372
intro 5373
intro 5374
mp 4393 1532 5193
mp 4406 5376 5188
intro 5377
mp 4409 5375 5378
intro 5379
mp 5292 1532 5200
intro 5381
dne 5382
mp 4295 5380 5383
intro 5384
mp 4405 1532 1532
intro 5386
intro 5387
mp 5292 1532 5388
intro 5389
dne 5390
mp 4405 5385 5391
intro 5392
mp 5293 5393 1532
mp 5348 1532 5394
intro 5395
gen 5396
mp 5295 1532 5397
intro 5398
dne 5399
mp 5324 1532 5400
intro 5401
gen 5402
mp 5298 5299 5403
intro 5404
dne 5405
intro 5406
mp 949 5407 5233
intro 5408
mp 1028 5409 5241
intro 5410
mp 1031 5411 5249
intro 5412
mp 356 5413 5257
intro 5414
mp 1034 5415 1532
mp 5291 1532 5416
intro 5417
gen 5418
mp 1036 1532 5419
intro 5420
dne 5421
mp 4092 1532 5422
intro 5423
gen 5424
mp 1039 1532 5425
intro 5426
dne 5427
intro 5428
intro 5429
gen 5430
gen 5431
gen 5432
mp 1048 5279 5433
intro 5434
* 246 361
s 5436
= 7 5437
imp 5438 89
all 5439
imp 5440 89
* 1 5437
+ 5442 5
= 476 5443
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
imp 5441 5448
imp 5449 89
imp 5450 89
all 5451
imp 1000 89
all 5453
imp 5454 89
= 1139 285
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
imp 283 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
all 5465
spec 468 470 1532
spec 5466 225 5467
spec 5455 5 5468
= 169 5437
imp 5470 89
all 5471
imp 5472 89
+ 5442 17
= 476 5474
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
imp 5473 5479
imp 5480 89
* 223 476
s 5482
= 7 5483
imp 5484 89
all 5485
imp 5486 89
* 1 5483
+ 5488 5
= 525 5489
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 5487 5494
imp 5495 89
= 169 754
imp 5497 89
all 5498
imp 5499 89
* 1 754
+ 5501 17
= 470 5502
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
imp 5500 5507
imp 5508 89
= 7 754
imp 5510 89
all 5511
imp 5512 89
+ 5501 5
= 470 5514
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 5513 5519
imp 5520 89
* 223 470
s 5522
= 169 5523
imp 5524 89
all 5525
imp 5526 89
* 1 5523
+ 5528 17
= 361 5529
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
imp 5527 5534
imp 5535 89
= 7 5523
imp 5537 89
all 5538
imp 5539 89
+ 5528 5
= 361 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
imp 5540 5546
imp 5547 89
imp 5548 104
imp 5536 5549
* 226 361
s 5551
= 169 5552
imp 5553 89
all 5554
imp 5555 89
* 1 5552
+ 5557 17
= 476 5558
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
imp 5556 5563
imp 5564 89
= 7 5552
imp 5566 89
all 5567
imp 5568 89
+ 5557 5
= 476 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
imp 5569 5575
imp 5576 89
imp 5577 104
imp 5565 5578
all 5579
* 246 476
s 5581
= 169 5582
imp 5583 89
all 5584
imp 5585 89
* 1 5582
+ 5587 17
= 525 5588
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
imp 5586 5593
imp 5594 89
= 7 5582
imp 5596 89
all 5597
imp 5598 89
+ 5587 5
= 525 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
imp 5599 5605
imp 5606 89
imp 5607 104
imp 5595 5608
all 5609
all 5610
= 1139 314
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
imp 312 5616
imp 5617 89
= 1139 326
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
imp 325 5623
imp 5624 89
imp 5625 104
imp 5618 5626
all 5627
all 5628
all 5629
spec 339 225 1532
spec 5630 127 5631
spec 5611 17 5632
spec 5580 1 5633
spec 5550 5 5634
= 414 127
imp 5636 89
all 5637
imp 5638 89
= 224 225
imp 5640 89
all 5641
imp 5642 89
imp 5496 5548
imp 5643 5644
imp 953 4724
all 5646
spec 5647 17 1532
spec 5645 1 5648
mp 5639 5649 1532
mp 5450 5650 1532
mp 5521 5635 5651
mp 5509 5652 1532
subst 5496 1 5 5653 1532
mp 5481 1532 5654
intro 5655
gen 5656
mp 5452 5469 5657
intro 5658
dne 5659
intro 5660
intro 5661
intro 5662
gen 5663
gen 5664
gen 5665
gen 5666
gen 5667
gen 5668
gen 5669
mp 1025 5435 5670
intro 5671
imp 742 701
imp 662 5673
all 5674
+ 2790 1
= 5676 5
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
imp 5675 5681
imp 5682 89
imp 5683 89
imp 662 5684
imp 5685 89
imp 5686 89
all 5687
+ 470 112
+ 5689 1
= 5690 5
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 704 5695
imp 5696 89
imp 5697 89
imp 662 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
spec 714 113 1532
spec 5703 5 5704
imp 1000 292
imp 524 5706
all 5707
all 5708
imp 5709 89
imp 607 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 968 921
imp 953 5719
all 5720
all 5721
imp 5722 89
all 5723
= 8 225
imp 5725 89
all 5726
imp 5727 89
imp 5728 701
imp 662 5729
all 5730
imp 1000 921
imp 524 5732
all 5733
all 5734
imp 5735 89
all 5736
imp 5737 89
imp 3725 5738
imp 5731 5739
imp 662 5740
= 2144 5
imp 5742 89
all 5743
imp 5744 89
imp 4723 921
imp 858 5746
all 5747
all 5748
imp 5749 89
all 5750
imp 5751 89
imp 5745 5752
imp 704 5753
imp 662 5754
all 5755
= 2236 5
imp 5757 89
all 5758
imp 5759 89
= 1488 866
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
imp 864 5765
imp 5766 89
imp 5767 921
imp 858 5768
all 5769
all 5770
imp 5771 89
all 5772
imp 5773 89
imp 5760 5774
imp 704 5775
imp 662 5776
all 5777
all 5778
spec 934 127 1532
spec 5779 112 5780
spec 5756 17 5781
spec 5741 1 5782
mp 662 5783 1532
mp 5675 5784 1532
= 1995 2790
imp 5786 89
all 5787
imp 5788 89
= 2076 5689
imp 5790 89
all 5791
imp 5792 89
imp 5694 3725
imp 5793 5794
= 2144 17
imp 5796 89
all 5797
imp 5798 89
imp 108 5745
imp 5799 5800
all 5801
spec 125 127 1532
spec 5802 3520 5803
spec 5795 1 5804
= 3520 3520
spec 5787 5 1532
refl 3520
law 5808
mp 5806 5807 5809
intro 5810
mp 5789 5805 5811
mp 5680 5812 1532
mp 2003 5785 5813
imp 4723 292
imp 1203 5815
all 5816
all 5817
imp 5818 89
imp 3075 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
* 226 112
s 5828
= 224 5829
imp 5830 89
all 5831
imp 5832 89
* 1 5829
+ 5834 127
= 5 5835
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
imp 5833 5840
imp 5841 89
= 127 4284
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
imp 4282 5847
imp 5848 89
= 112 4284
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 4282 5854
imp 5855 89
imp 5849 5856
imp 524 5857
all 5858
all 5859
imp 5860 89
imp 5842 5861
imp 5862 89
imp 5863 89
all 5864
imp 5728 369
imp 662 5866
all 5867
= 8 470
imp 5869 89
all 5870
imp 5871 89
imp 5872 576
imp 662 5873
all 5874
* 471 127
s 5876
= 169 5877
imp 5878 89
all 5879
imp 5880 89
* 1 5877
+ 5882 17
= 5 5883
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 5881 5888
imp 5889 89
= 225 866
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
imp 864 5895
imp 5896 89
imp 5897 880
imp 1203 5898
all 5899
all 5900
imp 5901 89
imp 5890 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 697 5907
imp 5875 5908
imp 844 5909
imp 697 572
imp 662 5911
all 5912
= 5 5502
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
imp 5500 5918
imp 5919 89
= 470 961
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
imp 959 5925
imp 5926 89
= 112 961
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
imp 959 5932
imp 5933 89
imp 5927 5934
imp 858 5935
all 5936
all 5937
imp 5938 89
imp 5920 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 742 5944
imp 5913 5945
imp 738 5946
all 5947
spec 896 1 1532
spec 895 5 5949
spec 5948 112 5950
spec 5910 17 5951
mp 658 5952 1532
mp 5868 5953 1532
= 5690 17
imp 5955 89
all 5956
imp 5957 89
= 113 5689
imp 5959 89
all 5960
imp 5961 89
+ 361 127
= 128 5963
imp 5964 89
all 5965
imp 5966 89
+ 5963 1
= 5968 5
imp 5969 89
all 5970
imp 5971 89
imp 5972 906
imp 5967 5973
spec 2006 2790 2007
spec 5974 5 5975
+ 17 225
= 5977 2790
spec 5960 225 1532
spec 3581 225 3582
mp 5978 5979 5980
intro 5981
mp 5962 5976 5982
mp 5958 5983 1532
mp 117 5954 5984
= 5300 1804
imp 5986 89
all 5987
imp 5988 89
+ 1809 470
= 17 5990
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
imp 5989 5995
imp 5996 89
imp 4746 292
imp 1784 5998
all 5999
all 6000
imp 6001 89
imp 5997 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
spec 6008 1 1532
imp 1000 5856
imp 524 6012
all 6013
all 6014
imp 6015 89
imp 5842 6016
imp 6017 89
spec 5822 17 1532
mp 5842 1532 1532
= 414 476
imp 6021 89
all 6022
imp 6023 89
= 225 4625
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
imp 4623 6029
imp 6030 89
= 127 4625
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
imp 4623 6036
imp 6037 89
imp 6031 6038
imp 6024 6039
= 225 961
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
imp 959 6045
imp 6046 89
imp 5927 6047
imp 1784 6048
all 6049
spec 6050 5 1532
spec 6040 1 6051
mp 524 6052 1532
* 246 525
s 6054
= 7 6055
imp 6056 89
all 6057
imp 6058 89
* 1 6055
+ 6060 5
= 1139 6061
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
imp 6059 6066
imp 6067 89
imp 6068 6031
imp 6024 6069
imp 4746 5927
imp 1784 6071
all 6072
spec 6073 5 1532
spec 6070 1 6074
mp 524 6075 1532
mp 1000 6076 1532
mp 5849 6053 6077
intro 6078
intro 6079
gen 6080
gen 6081
mp 6015 6020 6082
intro 6083
mp 6018 6019 6084
intro 6085
mp 5824 6011 6086
intro 6087
intro 6088
mp 5860 1532 1532
intro 6090
intro 6091
mp 5862 1532 6092
intro 6093
dne 6094
mp 5860 6089 6095
intro 6096
intro 6020
intro 6098
mp 5862 1532 6099
intro 6100
dne 6101
mp 5842 6097 6102
intro 6103
mp 5863 6104 1532
mp 6010 1532 6105
intro 6106
gen 6107
mp 5865 5985 6108
intro 6109
dne 6110
mp 5827 1532 6111
intro 6112
gen 6113
mp 5724 5814 6114
intro 6115
dne 6116
intro 6117
mp 5680 1532 1532
intro 6119
intro 6120
mp 5682 1532 6121
intro 6122
dne 6123
mp 5680 6118 6124
intro 6125
mp 5675 1532 1532
intro 6127
intro 6128
mp 5682 1532 6129
intro 6130
dne 6131
mp 5675 6126 6132
intro 6133
mp 5683 1532 1532
intro 6135
intro 6136
mp 5685 1532 6137
intro 6138
dne 6139
mp 5683 6134 6140
intro 6141
mp 662 1532 1532
intro 6143
intro 6144
mp 5685 1532 6145
intro 6146
dne 6147
mp 662 6142 6148
intro 6149
mp 5686 6150 1532
mp 5718 1532 6151
intro 6152
gen 6153
mp 5688 5705 6154
intro 6155
dne 6156
gen 6157
gen 6158
gen 6159
gen 6160
mp 985 5672 6161
intro 6162
= 169 127
imp 6164 89
all 6165
imp 6166 89
imp 968 5856
imp 6167 6168
all 6169
all 6170
imp 6171 89
all 6172
imp 6173 89
imp 697 6174
all 6175
= 25 17
imp 6177 89
all 6178
imp 6179 89
spec 6175 5 1532
spec 92 5 1532
mp 6180 6181 6182
intro 6183
= 169 223
imp 6185 89
all 6186
imp 6187 89
imp 6188 6168
all 6189
all 6190
imp 6191 89
all 6192
imp 6193 89
imp 789 6194
imp 6175 6195
all 6196
= 2 17
imp 6198 89
all 6199
imp 6200 89
imp 360 922
all 6202
all 6203
imp 6204 89
all 6205
imp 6206 89
imp 6201 6207
ind 6175
= 0 285
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
imp 283 6214
imp 6215 89
imp 4291 6216
imp 360 6217
all 6218
all 6219
spec 6205 0 1532
= 169 17
imp 6222 89
all 6223
imp 6224 89
spec 181 5 1532
= 414 0
imp 6227 89
all 6228
imp 6229 89
imp 97 3749
imp 6230 6231
= 224 17
imp 6233 89
all 6234
imp 6235 89
imp 108 2392
imp 6236 6237
all 6238
spec 125 6 1532
spec 6239 0 6240
spec 6232 5 6241
mp 360 6242 1532
spec 97 5 1532
mp 6201 6243 6244
mp 6225 6226 6245
intro 6246
dne 6247
intro 6248
intro 6249
gen 6250
gen 6251
mp 6220 6221 6252
intro 6253
intro 6254
mp 6208 6209 6255
mp 697 1532 1532
= 169 226
imp 6258 89
all 6259
imp 6260 89
imp 1000 880
imp 6261 6262
all 6263
all 6264
imp 6265 89
all 6266
imp 6267 89
imp 4632 89
all 6269
imp 968 89
all 6271
imp 6272 89
= 525 285
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
imp 283 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
all 6283
spec 468 225 1532
spec 6284 127 6285
spec 6273 5 6286
imp 4723 5934
imp 475 6288
all 6289
all 6290
imp 6291 89
all 6292
imp 6293 89
* 223 225
s 6295
= 169 6296
imp 6297 89
all 6298
imp 6299 89
* 1 6296
+ 6301 17
= 5 6302
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
imp 6300 6307
imp 6308 89
imp 6047 5934
imp 953 6310
all 6311
all 6312
imp 6313 89
imp 6309 6314
imp 6315 89
imp 6316 89
all 6317
= 341 225
imp 6319 89
all 6320
imp 6321 89
imp 5728 629
imp 662 6323
all 6324
* 226 470
s 6326
= 169 6327
imp 6328 89
all 6329
imp 6330 89
* 1 6327
+ 6332 17
= 5 6333
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 6331 6338
imp 6339 89
= 470 993
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 991 6345
imp 6346 89
= 112 993
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 991 6352
imp 6353 89
imp 6347 6354
imp 524 6355
all 6356
all 6357
imp 6358 89
imp 6340 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 5728 6364
imp 6325 6365
imp 6322 6366
= 341 470
imp 6368 89
all 6369
imp 6370 89
imp 697 365
imp 662 6372
all 6373
= 5 5474
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
imp 5473 6379
imp 6380 89
= 361 4716
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
imp 4714 6386
imp 6387 89
= 112 4716
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
imp 4714 6393
imp 6394 89
imp 6388 6395
imp 858 6396
all 6397
all 6398
imp 6399 89
imp 6381 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 5872 6405
imp 6374 6406
imp 6371 6407
all 6408
= 476 866
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
imp 864 6414
imp 6415 89
imp 6416 880
imp 858 6417
all 6418
all 6419
imp 6420 89
imp 854 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 697 6426
imp 847 6427
imp 844 6428
all 6429
all 6430
spec 896 5 1532
spec 6431 112 6432
spec 6409 17 6433
spec 6367 1 6434
mp 738 6435 1532
= 8 361
imp 6437 89
all 6438
imp 6439 89
imp 6440 629
imp 662 6441
spec 6442 1 1532
mp 662 6443 1532
= 128 470
imp 6445 89
all 6446
imp 6447 89
= 25 225
imp 6449 89
all 6450
imp 6451 89
imp 2003 108
imp 6452 6453
spec 124 112 3638
spec 6454 225 6455
mp 742 6456 1532
mp 6448 6457 1532
mp 5872 6444 6458
intro 6459
intro 6460
gen 6461
mp 745 6436 6462
= 2144 127
imp 6464 89
all 6465
imp 6466 89
imp 5760 108
imp 4885 6468
spec 124 470 3638
spec 6469 112 6470
* 223 361
s 6472
= 7 6473
imp 6474 89
all 6475
imp 6476 89
* 1 6473
+ 6478 5
= 476 6479
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
imp 6477 6484
imp 6485 89
= 8 476
imp 6487 89
all 6488
imp 6489 89
imp 6486 6490
= 8 525
imp 6492 89
all 6493
imp 6494 89
imp 1000 6495
all 6496
= 8 1139
imp 6498 89
all 6499
imp 6500 89
imp 5462 6501
all 6502
all 6503
spec 901 470 1532
spec 6504 225 6505
spec 6497 17 6506
spec 6491 1 6507
mp 4632 6508 1532
mp 6440 6471 6509
mp 6467 6510 1532
mp 742 6463 6511
imp 4746 6354
imp 1089 6513
all 6514
all 6515
imp 6516 89
all 6517
imp 6518 89
spec 6517 1 1532
= 5 225
imp 6521 89
= 414 361
imp 6523 89
all 6524
imp 6525 89
= 470 5600
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
imp 5599 6531
imp 6532 89
= 127 5600
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 5599 6538
imp 6539 89
imp 6533 6540
imp 6526 6541
= 225 4716
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
imp 4714 6547
imp 6548 89
imp 6388 6549
imp 1203 6550
all 6551
spec 6552 5 1532
spec 6542 1 6553
mp 953 6554 1532
* 246 1139
s 6556
= 7 6557
imp 6558 89
all 6559
imp 6560 89
* 1 6557
+ 6562 5
= 1488 6563
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
imp 6561 6568
imp 6569 89
imp 6570 6533
imp 6526 6571
imp 4770 6388
imp 1203 6573
all 6574
spec 6575 5 1532
spec 6572 1 6576
mp 953 6577 1532
mp 4723 6578 1532
mp 6047 6555 6579
intro 6580
= 25 470
imp 6582 89
all 6583
imp 6584 89
spec 4888 225 4889
spec 4895 225 4896
mp 475 6587 1532
mp 6585 6586 6588
mp 6522 6589 1532
mp 953 6581 6590
mp 5934 1532 6591
intro 6592
* 6 476
s 6594
= 169 6595
imp 6596 89
all 6597
imp 6598 89
* 1 6595
+ 6600 17
= 127 6601
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
imp 6599 6606
imp 6607 89
subst 1705 5 225 1532 1926
* 471 525
s 6610
= 7 6611
imp 6612 89
all 6613
imp 6614 89
* 1 6611
+ 6616 5
= 1139 6617
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
imp 6615 6622
imp 6623 89
* 1085 476
s 6625
= 7 6626
imp 6627 89
all 6628
imp 6629 89
* 1 6626
+ 6631 5
= 127 6632
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
imp 6630 6637
imp 6638 89
= 224 6611
imp 6640 89
all 6641
imp 6642 89
+ 6616 127
= 1139 6644
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
imp 6643 6649
imp 6650 89
* 1085 1139
s 6652
= 2800 6653
imp 6654 89
all 6655
imp 6656 89
* 1 6653
+ 6658 225
= 1488 6659
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
imp 6657 6664
imp 6665 89
= 7 6653
imp 6667 89
all 6668
imp 6669 89
+ 6658 5
= 1488 6671
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
imp 6670 6676
imp 6677 89
= 127 1
imp 6678 6679
imp 6666 6680
* 1582 1488
s 6682
= 169 6683
imp 6684 89
all 6685
imp 6686 89
* 1 6683
+ 6688 17
= 1785 6689
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
imp 6687 6694
imp 6695 89
= 7 6683
imp 6697 89
all 6698
imp 6699 89
+ 6688 5
= 1785 6701
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
imp 6700 6706
imp 6707 89
imp 6708 104
imp 6696 6709
all 6710
* 246 1785
s 6712
= 169 6713
imp 6714 89
all 6715
imp 6716 89
* 1 6713
+ 6718 17
= 1856 6719
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 6717 6724
imp 6725 89
= 7 6713
imp 6727 89
all 6728
imp 6729 89
+ 6718 5
= 1856 6731
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 6730 6736
imp 6737 89
imp 6738 104
imp 6726 6739
all 6740
all 6741
= 2245 314
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
imp 312 6747
imp 6748 89
= 2245 326
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
imp 325 6754
imp 6755 89
imp 6756 104
imp 6749 6757
all 6758
all 6759
all 6760
spec 339 525 1532
spec 6761 476 6762
spec 6742 225 6763
spec 6711 112 6764
spec 6681 1 6765
mp 6651 6766 1532
mp 6624 6767 1532
subst 6639 112 1 6768 1532
intro 6769
* 6 1139
s 6771
= 169 6772
imp 6773 89
all 6774
imp 6775 89
* 1 6772
+ 6777 17
= 1488 6778
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
imp 6776 6783
imp 6784 89
= 1 470
refl 225
law 6787
subst 6786 225 5 6609 6788
subst 6785 5 225 6789 1532
mp 6624 6770 6790
subst 6608 225 5 6609 6791
mp 5934 1532 6792
intro 6793
mp 6522 6593 6794
intro 6795
dne 6796
intro 6797
intro 6798
gen 6799
gen 6800
mp 6291 6520 6801
intro 6802
intro 6803
mp 6313 1532 1532
intro 6805
intro 6806
mp 6315 1532 6807
intro 6808
dne 6809
mp 6313 6804 6810
intro 6811
mp 6309 1532 1532
intro 6813
intro 6814
mp 6315 1532 6815
intro 6816
dne 6817
mp 6309 6812 6818
intro 6819
mp 6316 6820 1532
mp 6519 1532 6821
intro 6822
gen 6823
mp 6318 6512 6824
intro 6825
dne 6826
mp 6294 1532 6827
intro 6828
gen 6829
mp 6270 6287 6830
intro 6831
dne 6832
mp 6268 1532 6833
intro 6834
gen 6835
mp 6173 6257 6836
intro 6837
dne 6838
intro 6839
= 25 168
imp 6841 89
all 6842
imp 6843 89
imp 186 108
imp 6844 6845
spec 124 193 3638
spec 6846 17 6847
mp 102 6848 3733
mp 789 6849 1532
mp 697 6840 6850
intro 6851
intro 6852
gen 6853
mp 6197 6256 6854
mp 6176 6184 6855
intro 6856
intro 6857
intro 6858
gen 6859
gen 6860
gen 6861
gen 6862
mp 935 6163 6863
intro 6864
mp 289 1532 1532
intro 6866
intro 6867
mp 291 1532 6868
intro 6869
dne 6870
+ 5 284
= 6872 127
spec 6450 284 1532
* 5 308
+ 17 6875
= 6876 1
= 1 225
refl 127
law 6879
subst 6878 127 285 1532 6880
= 25 42
spec 15 5 1532
spec 6882 284 6883
subst 6877 285 127 6881 6884
mp 6873 6874 6885
intro 6886
mp 6452 1532 6887
intro 6888
gen 6889
mp 288 6871 6890
intro 6891
dne 6892
intro 6893
gen 6894
gen 6895
gen 6896
gen 6897
mp 902 6865 6898
intro 6899
= 7 127
imp 6901 89
all 6902
imp 6903 89
* 6 225
s 6905
* 6906 1
* 6296 17
s 6908
= 6907 6909
imp 6910 89
all 6911
imp 6912 89
imp 6904 6913
all 6914
imp 6915 89
all 6916
imp 204 572
imp 662 6918
all 6919
* 6 470
s 6921
* 6922 1
* 4619 17
s 6924
= 6923 6925
imp 6926 89
all 6927
imp 6928 89
imp 789 6929
all 6930
imp 6931 89
all 6932
imp 6933 89
imp 6920 6934
imp 738 6935
spec 806 17 1532
spec 6936 5 6937
mp 844 6938 1532
mp 847 6939 1532
= 414 6296
imp 6941 89
all 6942
imp 6943 89
+ 6301 112
= 5 6945
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
imp 6944 6950
imp 6951 89
imp 968 5934
imp 953 6953
all 6954
all 6955
imp 6956 89
imp 6952 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
* 308 5
s 6963
* 307 225
+ 6965 17
* 6964 6966
+ 225 6967
= 6968 314
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
imp 312 6973
imp 6974 89
* 6327 112
s 6976
* 6326 361
+ 6978 127
* 6977 6979
+ 361 6980
= 6981 866
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
imp 864 6986
imp 6987 89
imp 873 6988
imp 858 6989
all 6990
all 6991
imp 6992 89
imp 6975 6993
imp 6994 89
s 293
* 278 127
+ 6997 5
* 6996 6998
+ 127 6999
spec 6960 7000 1532
= 25 307
imp 7002 89
all 7003
imp 7004 89
imp 121 4894
spec 175 5 1532
spec 7006 278 7007
= 128 307
imp 7009 89
all 7010
imp 7011 89
= 25 127
imp 7013 89
all 7014
imp 7015 89
= 113 225
imp 7017 89
all 7018
imp 7019 89
imp 2003 121
imp 7020 7021
all 1994
spec 125 5 1532
spec 7023 112 7024
spec 7022 278 7025
mp 7016 7026 1532
+ 4488 1
= 7028 307
imp 7029 89
all 7030
imp 7031 89
= 128 4488
imp 7033 89
all 7034
imp 7035 89
* 51 225
= 1995 7037
imp 7038 89
all 7039
imp 7040 89
+ 7037 1
= 7042 5
imp 7043 89
all 7044
imp 7045 89
imp 7046 2003
imp 7041 7047
spec 3728 4465 3729
spec 7048 278 7049
= 112 4465
imp 6679 2003
spec 110 112 1532
spec 7052 4465 7053
= 1 4488
spec 56 112 1532
refl 4465
law 7057
subst 7055 4465 112 7056 7058
mp 7051 7054 7059
mp 7036 7050 7060
= 341 246
imp 7062 89
all 7063
imp 7064 89
= 341 223
imp 7066 89
all 7067
imp 7068 89
= 7042 231
imp 7070 89
all 7071
imp 7072 89
imp 2003 7073
imp 7069 7074
= 341 226
imp 7076 89
all 7077
imp 7078 89
+ 4503 1
= 7080 542
imp 7081 89
all 7082
imp 7083 89
imp 108 7084
imp 7079 7085
all 7086
= 7080 148
imp 7088 89
all 7089
imp 7090 89
imp 108 7091
imp 844 7092
all 7093
all 7094
spec 157 51 1532
spec 7095 168 7096
spec 7087 112 7097
spec 7075 112 7098
spec 445 17 1532
mp 7065 7099 7100
mp 3649 7101 3692
mp 7032 7061 7102
mp 7012 7027 7103
mp 7005 7008 7104
mp 312 1532 7105
* 1 6998
+ 7107 127
* 7108 279
+ 7109 5
= 7000 7110
spec 6970 7108 1532
s 821
* 7113 6966
+ 225 7114
* 1 6966
+ 7116 225
* 7117 308
+ 7118 17
= 7115 7119
* 6296 1
s 7121
* 6295 470
+ 7123 5
* 7122 7124
+ 470 7125
* 1 7124
+ 7127 470
* 7128 6296
+ 7129 5
= 7126 7130
all 7131
* 6327 1
s 7133
* 6326 17
+ 7135 5
* 7134 7136
+ 17 7137
* 1 7136
+ 7139 17
* 7140 6327
+ 7141 5
= 7138 7142
all 7143
all 7144
spec 819 278 1532
spec 7145 127 7146
spec 7132 5 7147
spec 7120 1 7148
mp 7111 7112 7149
intro 7150
mp 6972 7106 7151
intro 7152
mp 6975 1532 7153
* 860 1
= 7155 6980
imp 7156 89
all 7157
imp 7158 89
* 5437 1
= 7160 5
imp 7161 89
all 7162
imp 7163 89
+ 476 5
= 7165 5474
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
imp 5473 7170
imp 7171 89
imp 7164 7172
imp 5481 7173
+ 7123 112
* 6909 7175
= 169 5483
imp 7177 89
all 7178
imp 7179 89
+ 5488 17
= 525 7181
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
imp 7180 7186
imp 7187 89
* 5483 1
= 7189 5
imp 7190 89
all 7191
imp 7192 89
+ 525 5
= 7194 7181
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
imp 7180 7199
imp 7200 89
imp 7193 7201
imp 7188 7202
all 7203
= 169 6055
imp 7205 89
all 7206
imp 7207 89
+ 6060 17
= 1139 7209
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
imp 7208 7214
imp 7215 89
* 6055 1
= 7217 5
imp 7218 89
all 7219
imp 7220 89
+ 1139 5
= 7222 7209
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
imp 7208 7227
imp 7228 89
imp 7221 7229
imp 7216 7230
all 7231
all 7232
= 1488 314
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
imp 312 7238
imp 7239 89
+ 1488 5
= 7241 314
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
imp 312 7246
imp 7247 89
imp 825 7248
imp 7240 7249
all 7250
all 7251
all 7252
spec 839 470 1532
spec 7253 225 7254
spec 7233 5 7255
spec 7204 1 7256
spec 7174 7176 7257
mp 873 7258 1532
= 7155 6977
imp 7260 89
all 7261
imp 7262 89
* 471 361
s 7264
* 7265 127
s 7266
= 7160 7267
imp 7268 89
all 7269
imp 7270 89
* 7267 5
= 7160 7272
imp 7273 89
all 7274
imp 7275 89
imp 7271 7276
= 7189 17
imp 7278 89
all 7279
imp 7280 89
= 7189 69
imp 7282 89
all 7283
imp 7284 89
imp 7281 7285
all 7286
spec 682 6906 1532
spec 7287 6909 7288
spec 7277 7175 7289
= 7 470
imp 7291 89
all 7292
imp 7293 89
* 6 361
s 7295
* 7296 1
= 7297 7267
imp 7298 89
all 7299
imp 7300 89
imp 7294 7301
spec 7302 5 1532
mp 858 7303 1532
mp 7263 7290 7304
mp 7159 7259 7305
intro 7306
intro 7307
gen 7308
gen 7309
mp 6992 7154 7310
intro 7311
mp 6995 7001 7312
intro 7313
mp 6962 1532 7314
intro 7315
gen 7316
mp 6917 6940 7317
intro 7318
dne 7319
intro 7320
intro 7321
intro 7322
gen 7323
gen 7324
gen 7325
gen 7326
mp 897 6900 7327
intro 7328
mp 312 1532 1532
intro 7330
intro 7331
mp 320 1532 7332
intro 7333
dne 7334
mp 312 1532 7335
mp 318 1532 1532
intro 7337
intro 7338
mp 320 1532 7339
intro 7340
dne 7341
= 3664 6945
imp 7343 89
all 7344
imp 7345 89
= 7121 17
imp 7347 89
all 7348
+ 6332 127
= 2679 7350
imp 7351 89
all 7352
imp 7353 89
* 8 6296
+ 7355 112
= 3664 7356
spec 7352 8 1532
* 18 6327
+ 7359 127
= 3580 7360
* 5 6296
+ 7362 112
= 1 361
refl 470
law 7365
subst 7364 470 7363 1532 7366
* 17 6327
+ 7368 127
+ 7369 1
= 7370 7360
= 1 112
* 6327 5
= 1 7373
refl 7121
law 7375
subst 7374 7121 17 1532 7376
refl 17
law 7378
subst 7372 17 7121 7377 7379
+ 7369 7373
= 7381 1
* 127 225
* 1 7383
* 1 225
* 5 7383
* 5 225
+ 7387 112
+ 7386 7388
+ 5 7389
+ 7385 7390
+ 7384 7391
+ 1 7392
= 1 7360
= 7360 1
+ 7386 7387
+ 5 7396
+ 7385 7397
+ 7384 7398
+ 1 7399
+ 7400 112
* 5 2501
* 5 470
* 17 2501
* 17 470
+ 7404 7405
+ 17 7406
+ 7403 7407
+ 7402 7408
+ 5 7409
+ 7410 127
= 7411 1
+ 7399 112
+ 1 7413
+ 7409 127
+ 5 7415
= 7416 8
= 7415 1
+ 7398 112
+ 7384 7419
+ 7408 127
+ 7402 7421
+ 7402 1
= 7422 7423
= 7421 1
+ 7397 112
+ 7385 7426
+ 7407 127
+ 7403 7428
+ 7403 1
= 7429 7430
= 7428 1
+ 7396 112
+ 5 7433
+ 7406 127
+ 17 7435
= 7436 25
+ 7406 1
+ 7405 1
+ 7404 7439
= 7438 7440
* 470 361
* 112 7442
+ 7443 5
+ 7444 1
+ 7443 8
= 7445 7446
all 7447
spec 23 7386 1532
spec 7448 7387 7449
spec 7441 112 7450
refl 7434
law 7452
subst 7437 7433 7389 7451 7453
+ 7407 1
+ 17 7438
= 7455 7456
+ 112 8
= 159 7458
all 7459
spec 23 5 1532
spec 7460 7396 7461
spec 7457 112 7462
subst 7432 7434 7390 7454 7463
refl 7427
law 7465
subst 7431 7426 7390 7464 7466
+ 7408 1
+ 7403 7455
= 7468 7469
* 17 361
+ 7471 5
+ 7472 1
+ 7471 8
= 7473 7474
all 7475
spec 23 7385 1532
spec 7476 7397 7477
spec 7470 112 7478
subst 7425 7427 7391 7467 7479
refl 7420
law 7481
subst 7424 7419 7391 7480 7482
+ 7409 1
+ 7402 7468
= 7484 7485
* 17 7442
+ 7487 5
+ 7488 1
+ 7487 8
= 7489 7490
all 7491
spec 23 7384 1532
spec 7492 7398 7493
spec 7486 112 7494
subst 7418 7420 7392 7483 7495
refl 7414
law 7497
subst 7417 7413 7392 7496 7498
+ 7410 1
+ 5 7484
= 7500 7501
spec 23 1 1532
spec 22 7399 7503
spec 7502 112 7504
subst 7412 7414 7393 7499 7505
= 7360 3809
= 7359 1
+ 7383 225
+ 51 7509
* 13 7510
+ 5 17
+ 2501 470
+ 51 7513
* 7512 7514
= 7515 1
+ 7384 7385
+ 1 7517
+ 7518 7397
+ 7402 7403
+ 5 7520
+ 7521 7407
= 7522 1
+ 7517 7397
+ 1 7524
+ 7520 7407
+ 5 7526
= 7527 8
+ 7520 1
+ 7402 7430
= 7529 7530
spec 7492 7385 7493
spec 7531 7397 7532
refl 7525
law 7534
subst 7528 7524 7399 7533 7535
+ 7521 1
+ 5 7529
= 7537 7538
spec 22 7517 7503
spec 7539 7397 7540
subst 7523 7525 7400 7536 7541
* 1 7510
* 5 7510
+ 7543 7544
* 5 7514
* 17 7514
+ 7546 7547
= 7548 1
+ 7518 7544
+ 7521 7547
= 7551 7537
= 7547 1
* 5 51
* 5 7509
+ 7554 7555
* 17 51
* 17 7513
+ 7557 7558
= 7559 1
+ 5 7555
+ 17 7558
= 7562 25
+ 2501 1
* 17 7564
+ 7404 70
= 7565 7566
* 112 8
+ 148 671
= 7568 7569
all 7570
spec 74 5 1532
spec 7571 7383 7572
spec 7567 225 7573
refl 7561
law 7575
subst 7563 7555 7396 7574 7576
+ 1 7558
= 7559 7578
spec 53 5 1532
refl 7556
law 7581
subst 7579 7554 5 7580 7582
subst 7560 7561 7397 7577 7583
* 17 341
+ 7557 70
= 7585 7586
spec 7571 51 7572
spec 7587 7509 7588
subst 7553 7556 7397 7584 7589
refl 7550
law 7591
subst 7552 7544 7397 7590 7592
+ 1 7547
= 7548 7594
= 7546 1
* 1 7509
+ 52 7597
* 5 7513
+ 7554 7599
= 7600 1
+ 1 7597
+ 5 7599
= 7603 8
* 5 7564
+ 7402 59
= 7605 7606
spec 74 1 1532
spec 73 7383 7608
spec 7607 225 7609
refl 7602
law 7611
subst 7604 7597 7517 7610 7612
+ 1 7599
= 7600 7614
spec 53 1 1532
refl 7598
law 7617
subst 7615 52 1 7616 7618
subst 7601 7602 7518 7613 7619
* 5 341
+ 7554 59
= 7621 7622
spec 73 51 7608
spec 7623 7509 7624
subst 7596 7598 7518 7620 7625
refl 7545
law 7627
subst 7595 7543 7518 7626 7628
subst 7549 7550 7519 7593 7629
* 7512 1
+ 59 70
= 7631 7632
spec 80 1 1532
spec 79 5 7634
spec 7633 7510 7635
subst 7516 7545 7519 7630 7636
subst 7516 7519 7400 7542 7637
* 13 6296
* 7512 6327
= 7640 7631
= 6327 1
+ 7509 51
+ 7513 51
= 7644 1
+ 51 225
+ 7383 7646
+ 2501 341
+ 51 7564
= 7648 7649
+ 7442 8
+ 7442 1
+ 5 7652
= 7651 7653
all 7654
spec 34 7383 1532
spec 7655 51 7656
spec 7650 225 7657
+ 7383 3507
+ 470 51
+ 2501 7660
= 7661 7564
+ 1 470
= 2076 7663
spec 15 225 1532
spec 7664 51 7665
refl 7659
law 7667
subst 7662 3507 7646 7666 7668
+ 7513 1
+ 2501 2076
= 7670 7671
+ 7442 5
+ 7673 1
= 7674 7651
all 7675
spec 23 7383 1532
spec 7676 225 7677
spec 7672 51 7678
subst 7645 7659 7647 7669 7679
subst 7645 7647 7510 7658 7680
s 7509
= 1 7644
+ 7509 0
s 7684
+ 7513 0
s 7686
= 7687 193
add0 7509
law 7689
refl 7685
law 7691
subst 7688 7684 7509 7690 7692
addS 7509 0
law 7694
subst 7645 7685 7682 7693 7695
refl 7643
law 7697
subst 7683 7643 7682 7696 7698
= 6327 193
= 6326 1
* 3493 225
* 7646 470
= 7703 1
+ 225 7383
spec 7664 7383 7665
+ 7037 7383
* 51 470
+ 7708 2501
+ 1 2501
= 7709 7710
spec 56 225 1532
refl 7707
law 7713
subst 7711 7037 225 7712 7714
* 7646 1
+ 55 2583
= 7716 7717
+ 51 5
* 7719 1
+ 55 59
= 7720 7721
all 7722
spec 80 51 1532
spec 7723 127 7724
spec 7718 225 7725
subst 7704 7707 7705 7715 7726
subst 7704 7705 7509 7706 7727
* 1 470
= 6326 7729
= 226 1
= 1 3507
= 3507 1
+ 127 0
s 7734
= 3021 193
add0 127
law 7737
refl 7735
law 7739
subst 7736 7734 127 7738 7740
addS 127 0
law 7742
subst 7733 7735 223 7741 7743
refl 3505
law 7745
subst 7732 3505 223 7744 7746
subst 7731 3505 3493 3513 7747
refl 6295
law 7749
subst 7730 223 3493 7748 7750
subst 7701 7702 7509 7728 7751
refl 6296
law 7753
subst 7700 6295 7509 7752 7754
subst 7642 7682 7643 7699 7755
subst 7642 7643 7510 7681 7756
refl 7639
law 7758
subst 7641 6296 7510 7757 7759
= 7359 6332
spec 6882 1 6883
refl 7355
law 7763
subst 7761 8 13 7762 7764
subst 7508 7639 7511 7760 7765
subst 7508 7511 7400 7638 7766
refl 7356
law 7768
subst 7507 7355 7400 7767 7769
subst 7395 7401 7393 7506 7770
subst 7394 7356 7393 7771 7769
+ 7390 7518
+ 7405 127
+ 7404 7774
+ 17 7775
+ 7776 7521
= 7777 1
+ 7385 7389
+ 7384 7779
+ 1 7780
+ 5 7781
+ 7403 7775
+ 7402 7783
+ 5 7784
+ 17 7785
= 7786 1
+ 5 7780
+ 1 7788
+ 17 7784
+ 5 7790
= 7791 8
= 7790 1
+ 5 7779
+ 7384 7794
+ 17 7783
+ 7402 7796
= 7797 7423
+ 17 7430
+ 7403 25
= 7799 7800
+ 5 113
= 7458 7802
all 7803
spec 34 5 1532
spec 7804 7385 7805
spec 7801 7389 7806
refl 7795
law 7808
subst 7798 7794 7391 7807 7809
+ 17 7423
+ 7402 25
= 7811 7812
spec 7804 7384 7805
spec 7813 7779 7814
subst 7793 7795 7392 7810 7815
refl 7789
law 7817
subst 7792 7788 7392 7816 7818
spec 7804 1 7805
spec 32 7780 7820
subst 7787 7789 7393 7819 7821
+ 7389 7518
+ 5 7823
+ 7775 7521
+ 17 7825
= 7826 25
= 7825 1
+ 7385 7388
+ 7384 7829
+ 1 7830
+ 7386 7831
+ 7403 7774
+ 7402 7833
+ 5 7834
+ 7404 7835
= 7836 1
+ 7386 7830
+ 1 7838
+ 7404 7834
+ 5 7840
= 7841 8
= 7840 1
+ 7386 7829
+ 7384 7844
+ 7404 7833
+ 7402 7846
= 7847 7423
+ 7404 7430
+ 7404 1
+ 7403 7850
= 7849 7851
+ 7443 1
+ 5 7853
= 7446 7854
all 7855
spec 34 7386 1532
spec 7856 7385 7857
spec 7852 7388 7858
refl 7845
law 7860
subst 7848 7844 7779 7859 7861
+ 7404 7423
+ 7402 7850
= 7863 7864
spec 7856 7384 7857
spec 7865 7829 7866
subst 7843 7845 7780 7862 7867
refl 7839
law 7869
subst 7842 7838 7780 7868 7870
+ 7404 8
+ 5 7850
= 7872 7873
spec 7856 1 7857
spec 7874 7830 7875
subst 7837 7839 7781 7871 7876
+ 7388 7518
+ 7386 7878
+ 7774 7521
+ 7404 7880
= 7881 7850
= 7880 1
+ 7385 112
+ 7384 7884
+ 1 7885
+ 7387 7886
+ 7403 127
+ 7402 7888
+ 5 7889
+ 7405 7890
= 7891 1
+ 7387 7885
+ 1 7893
+ 7405 7889
+ 5 7895
= 7896 8
= 7895 1
+ 7387 7884
+ 7384 7899
+ 7405 7888
+ 7402 7901
= 7902 7423
+ 7405 7430
+ 7403 7439
= 7904 7905
* 112 361
+ 7907 8
+ 7907 1
+ 5 7909
= 7908 7910
all 7911
spec 34 7387 1532
spec 7912 7385 7913
spec 7906 112 7914
refl 7900
law 7916
subst 7903 7899 7829 7915 7917
+ 7405 7423
+ 7402 7439
= 7919 7920
spec 7912 7384 7913
spec 7921 7884 7922
subst 7898 7900 7830 7918 7923
refl 7894
law 7925
subst 7897 7893 7830 7924 7926
+ 7405 8
+ 5 7439
= 7928 7929
spec 7912 1 7913
spec 7930 7885 7931
subst 7892 7894 7831 7927 7932
+ 112 7518
+ 7387 7934
+ 127 7521
+ 7405 7936
= 7937 7439
= 7936 1
+ 112 7517
+ 1 7940
+ 127 7520
+ 5 7942
= 7943 8
= 7942 1
+ 112 7385
+ 7384 7946
+ 127 7403
+ 7402 7948
= 7949 7423
spec 3810 7385 3811
refl 7947
law 7952
subst 7950 7946 7884 7951 7953
+ 127 7423
+ 7402 128
= 7955 7956
spec 3822 7384 3823
spec 7957 7385 7958
subst 7945 7947 7885 7954 7959
refl 7941
law 7961
subst 7944 7940 7885 7960 7962
spec 3822 1 3823
spec 3500 7517 7964
subst 7939 7941 7886 7963 7965
refl 7935
law 7967
subst 7938 7934 7886 7966 7968
+ 7774 1
+ 7405 128
= 7970 7971
+ 7907 5
+ 7973 1
= 7974 7908
all 7975
spec 23 7387 1532
spec 7976 112 7977
spec 7972 7518 7978
subst 7883 7935 7887 7969 7979
subst 7883 7887 7831 7933 7980
refl 7879
law 7982
subst 7882 7878 7831 7981 7983
+ 7775 1
+ 7404 7970
= 7985 7986
spec 7448 7388 7449
spec 7987 7518 7988
subst 7828 7879 7832 7984 7989
subst 7828 7832 7781 7877 7990
refl 7824
law 7992
subst 7827 7823 7781 7991 7993
+ 7776 1
+ 17 7985
= 7995 7996
spec 7460 7389 7461
spec 7997 7518 7998
subst 7778 7824 7782 7994 7999
subst 7778 7782 7393 7822 8000
+ 7390 7121
+ 7776 7373
= 8003 7995
= 7373 1
* 7510 1
* 7514 5
= 8007 1
* 7509 1
+ 55 8009
* 7513 5
+ 342 8011
= 8012 1
+ 1 8009
+ 5 8011
= 8015 8
= 8011 1
* 7383 1
+ 8018 2583
* 2501 5
+ 8020 2634
= 8021 1
+ 7384 2583
+ 7402 2634
= 8024 7423
= 2472 7729
spec 66 225 1532
spec 8026 1 8027
refl 8023
law 8029
subst 8025 2583 7385 8028 8030
+ 1 2634
= 8021 8032
= 8020 1
* 127 7385
* 225 7403
= 8036 1
* 1 127
* 8038 225
* 7387 1
* 5 2583
= 8040 8041
spec 86 1 1532
spec 85 127 8043
spec 8042 225 8044
* 2574 225
* 225 5
* 8047 470
= 8048 7729
= 2583 7385
spec 66 127 1532
spec 8050 1 8051
refl 8046
law 8053
subst 8049 2574 8038 8052 8054
= 1 8048
* 8047 1
* 225 59
= 8057 8058
spec 2638 1 2639
spec 8059 225 8060
subst 8056 8046 8035 8061 8054
subst 8037 8046 8039 8055 8062
subst 8037 8039 7384 8045 8063
* 127 2583
* 225 2634
= 8066 2583
refl 8065
law 8068
subst 8067 2583 7385 8028 8069
* 2501 1
* 225 2472
= 8071 8072
spec 2638 225 2639
spec 8073 1 8074
subst 8034 8065 8035 8070 8075
subst 8034 8035 7384 8064 8076
refl 8019
law 8078
subst 8033 8018 7384 8077 8079
subst 8022 8023 7517 8031 8080
* 7513 1
+ 8071 2472
= 8082 8083
* 7673 1
* 7442 1
+ 8086 59
= 8085 8087
all 8088
spec 80 7383 1532
spec 8089 225 8090
spec 8084 1 8091
subst 8017 8019 7517 8081 8092
refl 8014
law 8094
subst 8016 8009 7517 8093 8095
+ 1 8011
= 8012 8097
spec 56 1 1532
refl 8010
law 8100
subst 8098 55 1 8099 8101
subst 8013 8014 7518 8096 8102
* 7514 1
+ 55 8082
= 8104 8105
spec 7723 7509 7724
spec 8106 1 8107
subst 8008 8010 7518 8103 8108
= 7373 64
subst 8110 6296 7510 7757 7376
subst 8005 8006 7518 8109 8111
refl 8002
law 8113
subst 8004 7121 7518 8112 8114
+ 1 7373
= 7381 8116
= 7369 1
= 7369 3809
= 7368 1
= 7368 70
refl 7362
law 8122
subst 8121 6296 7510 7757 8123
subst 8120 7544 7397 7590 8124
refl 7363
law 8126
subst 8119 7362 7397 8125 8127
subst 8118 7426 7390 7464 8128
+ 7363 7121
refl 8130
law 8131
subst 8117 7363 7390 8129 8132
subst 7382 8002 7773 8115 8133
subst 7382 7773 7393 8001 8134
subst 7382 7393 7356 7772 8135
subst 7371 7121 17 7380 8136
subst 7361 7363 470 7367 8137
mp 7357 7358 8138
intro 8139
mp 7354 1532 8140
intro 8141
gen 8142
mp 7349 1532 8143
intro 8144
dne 8145
mp 7346 1532 8146
intro 8147
gen 8148
mp 317 7342 8149
intro 8150
dne 8151
mp 830 7336 8152
intro 8153
intro 8154
intro 8155
gen 8156
gen 8157
gen 8158
gen 8159
gen 8160
mp 840 7329 8161
intro 8162
+ 1911 17
* 936 8164
+ 112 8165
= 8166 1
* 5 112
* 1 8168
* 17 112
* 1 8170
* 112 112
* 17 8172
* 1 8173
+ 17 8170
+ 5 8175
+ 8174 8176
+ 8171 8177
+ 8169 8178
+ 64 8179
* 5 8164
+ 8181 112
* 8182 223
+ 8183 17
= 1 8184
= 8184 1
+ 8174 8175
+ 8171 8187
+ 8169 8188
+ 64 8189
+ 8190 5
* 5 17
* 17 127
* 5 8193
* 112 127
* 5 8195
* 127 127
* 112 8197
* 5 8198
+ 112 8195
+ 8199 8200
+ 8196 8201
+ 8194 8202
+ 8192 8203
+ 8204 17
= 8205 1
+ 8189 5
+ 64 8207
+ 8203 17
+ 8192 8209
+ 8192 1
= 8210 8211
= 8209 1
+ 8188 5
+ 8169 8214
+ 8202 17
+ 8194 8216
+ 8194 1
= 8217 8218
= 8216 1
+ 8187 5
+ 8171 8221
+ 8201 17
+ 8196 8223
+ 8196 1
= 8224 8225
= 8223 1
+ 8175 5
+ 8174 8228
+ 8200 17
+ 8199 8230
+ 8199 1
= 8231 8232
= 8230 1
+ 5 8170
+ 17 8235
+ 112 25
+ 17 113
= 8237 8238
spec 3501 5 3502
spec 8239 8170 8240
+ 8170 5
+ 17 8242
+ 8195 17
+ 112 8244
= 8245 113
+ 8195 1
+ 1 8195
= 8247 8248
spec 15 8170 1532
spec 8249 5 8250
refl 8243
law 8252
subst 8246 8242 8235 8251 8253
+ 8200 1
+ 112 8247
= 8255 8256
spec 3523 8170 3524
spec 8257 5 8258
subst 8234 8243 8236 8254 8259
subst 8234 8236 8176 8241 8260
refl 8229
law 8262
subst 8233 8228 8176 8261 8263
+ 8201 1
+ 8199 8255
= 8265 8266
* 225 225
* 127 8268
* 17 8269
+ 8270 5
+ 8271 1
+ 8270 8
= 8272 8273
all 8274
spec 23 8174 1532
spec 8275 8175 8276
spec 8267 5 8277
subst 8227 8229 8177 8264 8278
refl 8222
law 8280
subst 8226 8221 8177 8279 8281
+ 8202 1
+ 8196 8265
= 8283 8284
* 17 7383
+ 8286 5
+ 8287 1
+ 8286 8
= 8288 8289
all 8290
spec 23 8171 1532
spec 8291 8187 8292
spec 8285 5 8293
subst 8220 8222 8178 8282 8294
refl 8215
law 8296
subst 8219 8214 8178 8295 8297
+ 8203 1
+ 8194 8283
= 8299 8300
* 112 225
* 17 8302
+ 8303 5
+ 8304 1
+ 8303 8
= 8305 8306
all 8307
spec 23 8169 1532
spec 8308 8188 8309
spec 8301 5 8310
subst 8213 8215 8179 8298 8311
refl 8208
law 8313
subst 8212 8207 8179 8312 8314
+ 8204 1
+ 8192 8299
= 8316 8317
+ 8242 1
+ 8170 8
= 8319 8320
all 8321
spec 23 64 1532
spec 8322 8189 8323
spec 8318 5 8324
subst 8206 8208 8180 8315 8325
= 8184 42
= 8183 1
+ 8171 17
+ 64 8329
* 8330 3557
+ 8196 112
+ 8192 8332
* 8333 3493
= 8334 1
+ 64 8169
+ 8336 8188
+ 8192 8194
+ 8338 1
+ 8192 8218
= 8339 8340
spec 8322 8169 8323
spec 8341 8188 8342
* 64 3557
* 8329 3557
+ 8344 8345
* 8192 3493
* 8332 3493
+ 8347 8348
= 8349 1
+ 8336 8345
+ 8338 8348
= 8352 8339
= 8348 1
+ 8171 8174
+ 8355 8175
+ 8196 8199
+ 8357 1
+ 8196 8232
= 8358 8359
spec 8291 8174 8292
spec 8360 8175 8361
* 8171 3557
* 17 3557
+ 8363 8364
* 8196 3493
* 112 3493
+ 8366 8367
= 8368 1
+ 8355 8364
+ 8357 8367
= 8371 8358
= 8367 1
+ 7557 8170
* 112 51
+ 8375 8195
= 8376 8248
spec 53 17 1532
refl 8374
law 8379
subst 8377 7557 17 8378 8380
* 112 341
+ 8375 671
= 8382 8383
* 127 8
+ 2620 2574
= 8385 8386
all 8387
spec 74 17 1532
spec 8388 51 8389
spec 8384 112 8390
subst 8373 8374 8175 8381 8391
refl 8370
law 8393
subst 8372 8364 8175 8392 8394
+ 1 8367
= 8368 8396
= 8366 1
* 8171 51
* 8171 112
+ 8399 8400
* 8196 51
* 8196 127
+ 8402 8403
= 8404 1
+ 8171 8400
+ 8196 8403
= 8407 8225
= 8403 1
* 8170 112
* 1 8410
* 8195 127
* 5 8412
= 8413 59
* 8195 1
* 112 2574
= 8415 8416
= 2621 2615
all 8418
spec 86 17 1532
spec 8419 112 8420
spec 8417 112 8421
refl 8411
law 8423
subst 8414 8410 8173 8422 8424
* 8196 1
* 5 8415
= 8426 8427
spec 85 8170 8043
spec 8428 112 8429
subst 8409 8411 8174 8425 8430
refl 8406
law 8432
subst 8408 8400 8174 8431 8433
+ 1 8403
= 8404 8435
spec 53 8171 1532
refl 8401
law 8438
subst 8436 8399 8171 8437 8439
subst 8405 8406 8355 8434 8440
* 8196 341
+ 8402 8426
= 8442 8443
* 8286 8
* 8286 5
* 8286 1
+ 8446 8447
= 8445 8448
all 8449
spec 74 8171 1532
spec 8450 51 8451
spec 8444 112 8452
subst 8398 8401 8355 8441 8453
refl 8365
law 8455
subst 8397 8363 8355 8454 8456
subst 8369 8370 8356 8395 8457
* 8332 1
+ 8426 671
= 8459 8460
* 8287 1
+ 8447 59
= 8462 8463
all 8464
spec 80 8171 1532
spec 8465 17 8466
spec 8461 3557 8467
subst 8354 8365 8356 8458 8468
subst 8354 8356 8188 8362 8469
refl 8351
law 8471
subst 8353 8345 8188 8470 8472
+ 1 8348
= 8349 8474
= 8347 1
* 64 51
* 64 112
+ 8477 8478
* 8192 51
* 8192 127
+ 8480 8481
= 8482 1
+ 64 8478
+ 8192 8481
= 8485 8211
* 8192 1
* 5 70
= 8487 8488
spec 85 5 8043
spec 8489 112 8490
refl 8484
law 8492
subst 8486 8478 8169 8491 8493
+ 1 8481
= 8482 8495
spec 53 64 1532
refl 8479
law 8498
subst 8496 8477 64 8497 8499
subst 8483 8484 8336 8494 8500
* 8192 341
+ 8480 8487
= 8502 8503
* 8170 8
* 8170 5
* 8170 1
+ 8506 8507
= 8505 8508
all 8509
spec 74 64 1532
spec 8510 51 8511
spec 8504 112 8512
subst 8476 8479 8336 8501 8513
refl 8346
law 8515
subst 8475 8344 8336 8514 8516
subst 8350 8351 8337 8473 8517
* 8333 1
+ 8487 8459
= 8519 8520
* 8242 1
+ 8507 59
= 8522 8523
all 8524
spec 80 64 1532
spec 8525 8329 8526
spec 8521 3557 8527
subst 8335 8346 8337 8518 8528
subst 8335 8337 8190 8343 8529
* 8330 246
* 8333 223
= 8532 8519
= 223 1
= 1 3505
= 3505 1
= 7735 193
add0 112
law 8538
refl 3589
law 8540
subst 8537 3588 112 8539 8541
addS 112 0
law 8543
subst 8536 3589 246 8542 8544
refl 3584
law 8546
subst 8535 3584 246 8545 8547
subst 8534 3584 3557 3842 8548
refl 8531
law 8550
subst 8533 246 3557 8549 8551
* 1 223
= 8183 8553
= 8182 1
+ 64 8171
+ 8556 17
+ 8192 8196
+ 8558 1
+ 8192 8225
= 8559 8560
spec 8322 8171 8323
spec 8561 17 8562
= 8182 3580
= 8181 1
* 1 8235
* 5 25
+ 8192 59
= 8567 8568
spec 73 5 7608
spec 8569 8170 8570
= 8181 59
= 8164 1
= 8164 42
= 2574 8038
spec 66 112 1532
spec 8575 17 8576
refl 809
law 8578
subst 8574 727 8170 8577 8579
subst 8573 8242 8235 8251 8580
refl 812
law 8582
subst 8572 809 8235 8581 8583
subst 8565 8566 8556 8571 8584
refl 813
law 8586
subst 8564 812 8556 8585 8587
subst 8555 8557 8330 8563 8588
refl 814
law 8590
subst 8554 813 8330 8589 8591
subst 8328 8531 8331 8552 8592
subst 8328 8331 8190 8530 8593
refl 815
law 8595
subst 8327 814 8190 8594 8596
subst 8186 8191 8180 8326 8597
subst 8185 815 8180 8598 8596
+ 8174 8235
+ 8171 8600
+ 8169 8601
+ 64 8602
+ 17 8603
+ 17 8195
+ 8199 8605
+ 8196 8606
+ 8194 8607
+ 8192 8608
+ 112 8609
= 8610 1
+ 17 8602
+ 64 8612
+ 112 8608
+ 8192 8614
= 8615 8211
= 8614 1
+ 17 8601
+ 8169 8618
+ 112 8607
+ 8194 8620
= 8621 8218
= 8620 1
+ 17 8600
+ 8171 8624
+ 112 8606
+ 8196 8626
= 8627 8225
= 8626 1
+ 8174 8236
+ 112 8605
+ 8199 8631
= 8632 8232
refl 8630
law 8634
subst 8633 8236 8176 8241 8635
+ 112 8232
+ 8199 113
= 8637 8638
spec 3501 8174 3502
spec 8639 8235 8640
subst 8629 8630 8177 8636 8641
refl 8625
law 8643
subst 8628 8624 8177 8642 8644
+ 112 8225
+ 8196 113
= 8646 8647
spec 3501 8171 3502
spec 8648 8600 8649
subst 8623 8625 8178 8645 8650
refl 8619
law 8652
subst 8622 8618 8178 8651 8653
+ 112 8218
+ 8194 113
= 8655 8656
spec 3501 8169 3502
spec 8657 8601 8658
subst 8617 8619 8179 8654 8659
refl 8613
law 8661
subst 8616 8612 8179 8660 8662
+ 112 8211
+ 8192 113
= 8664 8665
spec 3501 64 3502
spec 8666 8602 8667
subst 8611 8613 8180 8663 8668
= 8166 113
= 8165 1
* 1 112
+ 1 8672
+ 51 8673
* 8674 8235
* 5 127
+ 5 8676
+ 51 8677
* 8678 8605
= 8679 1
+ 8169 8355
+ 64 8681
+ 8235 8682
+ 8194 8357
+ 8192 8684
+ 8605 8685
= 8686 1
+ 8174 8170
+ 8171 8688
+ 8169 8689
+ 64 8690
+ 5 8691
+ 8199 8195
+ 8196 8693
+ 8194 8694
+ 8192 8695
+ 17 8696
= 8697 1
+ 5 8690
+ 64 8699
+ 17 8695
+ 8192 8701
= 8702 8211
= 8701 1
+ 5 8689
+ 8169 8705
+ 17 8694
+ 8194 8707
= 8708 8218
= 8707 1
+ 5 8688
+ 8171 8711
+ 17 8693
+ 8196 8713
= 8714 8225
+ 17 8232
+ 8199 25
= 8716 8717
spec 7804 8174 7805
spec 8718 8170 8719
refl 8712
law 8721
subst 8715 8711 8600 8720 8722
+ 17 8225
+ 8196 25
= 8724 8725
spec 7804 8171 7805
spec 8726 8688 8727
subst 8710 8712 8601 8723 8728
refl 8706
law 8730
subst 8709 8705 8601 8729 8731
+ 17 8218
+ 8194 25
= 8733 8734
spec 7804 8169 7805
spec 8735 8689 8736
subst 8704 8706 8602 8732 8737
refl 8700
law 8739
subst 8703 8699 8602 8738 8740
+ 17 8211
+ 8192 25
= 8742 8743
spec 7804 64 7805
spec 8744 8690 8745
subst 8698 8700 8603 8741 8746
+ 8170 8682
+ 5 8748
+ 8195 8685
+ 17 8750
= 8751 25
= 8750 1
+ 8170 8681
+ 64 8754
+ 8195 8684
+ 8192 8756
= 8757 8211
= 8756 1
+ 8170 8355
+ 8169 8760
+ 8195 8357
+ 8194 8762
= 8763 8218
= 8762 1
+ 8170 8174
+ 8171 8766
+ 8195 8199
+ 8196 8768
= 8769 8225
spec 8249 8174 8250
refl 8767
law 8772
subst 8770 8766 8688 8771 8773
+ 8195 8225
+ 8196 8247
= 8775 8776
+ 7383 8
+ 7383 1
+ 5 8779
= 8778 8780
all 8781
spec 34 8170 1532
spec 8782 8171 8783
spec 8777 8174 8784
subst 8765 8767 8689 8774 8785
refl 8761
law 8787
subst 8764 8760 8689 8786 8788
+ 8195 8218
+ 8194 8247
= 8790 8791
spec 8782 8169 8783
spec 8792 8355 8793
subst 8759 8761 8690 8789 8794
refl 8755
law 8796
subst 8758 8754 8690 8795 8797
+ 8195 8211
+ 8192 8247
= 8799 8800
spec 8782 64 8783
spec 8801 8681 8802
subst 8753 8755 8691 8798 8803
refl 8749
law 8805
subst 8752 8748 8691 8804 8806
+ 8605 1
+ 17 8247
= 8808 8809
spec 7460 8170 7461
spec 8810 8682 8811
subst 8687 8749 8692 8807 8812
subst 8687 8692 8603 8747 8813
* 51 8235
* 8673 8235
+ 8815 8816
* 51 8605
* 8677 8605
+ 8818 8819
= 8820 1
+ 8235 8816
+ 8605 8819
= 8823 8808
= 8819 1
+ 8169 8174
+ 8556 8826
+ 8194 8199
+ 8558 8828
= 8829 1
+ 8171 8826
+ 64 8831
+ 8196 8828
+ 8192 8833
= 8834 8211
+ 8196 8218
+ 8194 8225
= 8836 8837
+ 8286 1
+ 5 8839
= 8289 8840
all 8841
spec 34 8171 1532
spec 8842 8169 8843
spec 8838 8174 8844
refl 8832
law 8846
subst 8835 8831 8681 8845 8847
spec 8561 8826 8562
subst 8830 8832 8682 8848 8849
* 8672 8235
+ 8566 8851
* 5 8605
* 8676 8605
+ 8853 8854
= 8855 1
+ 8556 8851
+ 8558 8854
= 8858 8559
= 8854 1
* 8672 5
* 8672 8170
+ 8861 8862
* 8676 17
* 8676 8195
+ 8864 8865
= 8866 1
+ 8169 8862
+ 8194 8865
= 8869 8218
= 8865 1
* 112 8170
* 1 8872
* 127 8195
* 5 8874
= 8875 59
= 8874 1
* 727 112
* 1911 127
= 8879 8038
refl 8878
law 8881
subst 8880 727 8170 8577 8882
= 1 8879
* 1911 1
* 127 671
= 8885 8886
all 8059
spec 86 112 1532
spec 8888 17 8889
spec 8887 112 8890
subst 8884 8878 8872 8891 8882
subst 8877 8878 8410 8883 8892
subst 8877 8410 8173 8422 8893
refl 8873
law 8895
subst 8876 8872 8173 8894 8896
* 8676 1
* 5 2574
= 8898 8899
spec 85 112 8043
spec 8900 8170 8901
subst 8871 8873 8174 8897 8902
refl 8868
law 8904
subst 8870 8862 8174 8903 8905
+ 1 8865
= 8866 8907
= 8864 1
* 1 148
* 5 146
= 8911 59
spec 8575 5 8576
refl 8910
law 8914
subst 8912 148 8168 8913 8915
spec 8900 5 8901
subst 8909 8910 8169 8916 8917
refl 8863
law 8919
subst 8908 8861 8169 8918 8920
subst 8867 8868 8826 8906 8921
* 8676 25
+ 8864 8898
= 8923 8924
* 17 225
* 8926 8
* 8926 5
* 8926 1
+ 8928 8929
= 8927 8930
all 8931
spec 74 8672 1532
spec 8932 5 8933
spec 8925 8170 8934
subst 8860 8863 8826 8922 8935
refl 8857
law 8937
subst 8859 8851 8826 8936 8938
+ 1 8854
= 8855 8940
refl 8852
law 8942
subst 8941 8566 8556 8571 8943
subst 8856 8857 8827 8939 8944
* 8677 1
+ 59 8898
= 8946 8947
spec 79 8672 7634
spec 8948 8235 8949
subst 8825 8852 8827 8945 8950
subst 8825 8827 8682 8850 8951
refl 8822
law 8953
subst 8824 8816 8682 8952 8954
+ 1 8819
= 8820 8956
= 8818 1
* 51 8170
+ 342 8959
* 51 8195
+ 4503 8961
= 8962 1
+ 5 8959
+ 17 8961
= 8965 25
spec 56 8170 1532
refl 8964
law 8968
subst 8966 8959 8170 8967 8969
+ 1 8961
= 8962 8971
spec 56 5 1532
refl 8960
law 8974
subst 8972 342 5 8973 8975
subst 8963 8964 8235 8970 8976
* 51 25
+ 4503 55
= 8978 8979
* 51 8
+ 342 55
= 8981 8982
all 8983
spec 74 51 1532
spec 8984 5 8985
spec 8980 8170 8986
subst 8958 8960 8235 8977 8987
refl 8817
law 8989
subst 8957 8815 8235 8988 8990
subst 8821 8822 8683 8955 8991
* 8678 1
+ 55 8946
= 8993 8994
spec 7723 8673 7724
spec 8995 8235 8996
subst 8680 8817 8683 8992 8997
subst 8680 8683 8603 8814 8998
* 8674 809
* 8678 8164
= 9001 8993
refl 9000
law 9003
subst 9002 809 8235 8581 9004
* 1 8164
= 8165 9006
= 936 1
+ 8673 51
+ 8677 51
= 9010 1
+ 51 8672
+ 1 9012
+ 5 341
+ 51 8
= 9014 9015
spec 34 1 1532
spec 33 51 9017
spec 9016 8672 9018
+ 8672 51
+ 1 9020
+ 8676 51
+ 5 9022
= 9023 8
+ 8676 1
+ 1 8676
= 9025 9026
spec 15 8672 1532
spec 9027 51 9028
refl 9021
law 9030
subst 9024 9020 9012 9029 9031
+ 8677 1
+ 5 9025
= 9033 9034
spec 22 8672 7503
spec 9035 51 9036
subst 9011 9021 9013 9032 9037
subst 9011 9013 8674 9019 9038
s 8673
= 1 9010
+ 8673 0
s 9042
+ 8677 0
s 9044
= 9045 193
add0 8673
law 9047
refl 9043
law 9049
subst 9046 9042 8673 9048 9050
addS 8673 0
law 9052
subst 9011 9043 9040 9051 9053
refl 9009
law 9055
subst 9041 9009 9040 9054 9056
= 936 193
= 231 1
* 3557 1
* 3493 5
= 9061 1
+ 55 671
+ 342 2620
= 9064 1
+ 1 671
+ 5 2620
= 9067 8
spec 8575 1 8576
refl 9066
law 9070
subst 9068 671 8672 9069 9071
+ 1 2620
= 9064 9073
refl 9063
law 9075
subst 9074 55 1 8099 9076
subst 9065 9066 8673 9072 9077
* 3493 1
+ 55 2574
= 9079 9080
spec 7723 112 7724
spec 9081 1 9082
subst 9062 9063 8673 9078 9083
= 231 64
refl 251
law 9086
subst 9085 246 3557 8549 9087
subst 9059 9060 8673 9084 9088
refl 808
law 9090
subst 9058 251 8673 9089 9091
subst 9008 9040 9009 9057 9092
subst 9008 9009 8674 9039 9093
refl 810
law 9095
subst 9007 808 8674 9094 9096
subst 8671 9000 8675 9005 9097
subst 8671 8675 8603 8999 9098
refl 811
law 9100
subst 8670 810 8603 9099 9101
subst 8167 8604 8180 8669 9102
subst 8167 8180 815 8599 9103
gen 9104
gen 9105
gen 9106
gen 9107
mp 820 8163 9108
intro 9109
imp 789 6913
all 9111
imp 9112 89
all 9113
imp 9114 89
imp 204 9115
all 9116
spec 9116 1 1532
spec 92 1 1532
mp 92 9118 9119
intro 9120
imp 263 6913
all 9122
imp 9123 89
all 9124
imp 9125 89
imp 219 9126
imp 9116 9127
all 9128
= 7 0
imp 9130 89
all 9131
imp 9132 89
imp 9133 798
all 9134
imp 9135 89
all 9136
imp 9137 89
imp 97 9138
ind 9116
* 6 112
s 9141
* 9142 1
* 279 0
s 9144
= 9143 9145
imp 9146 89
all 9147
imp 9148 89
imp 9133 9149
all 9150
spec 9136 0 1532
spec 181 1 1532
imp 97 186
imp 360 9154
spec 3752 0 3753
spec 9155 1 9156
mp 9133 9157 1532
mp 97 9158 1540
mp 180 9153 9159
intro 9160
dne 9161
intro 9162
gen 9163
mp 9151 9152 9164
intro 9165
intro 9166
mp 9139 9140 9167
spec 6846 5 6847
mp 102 9169 3733
mp 219 9170 1532
mp 204 1532 9171
= 7 223
imp 9173 89
all 9174
imp 9175 89
* 6327 17
s 9177
= 6923 9178
imp 9179 89
all 9180
imp 9181 89
imp 9176 9182
all 9183
imp 9184 89
all 9185
imp 9186 89
* 754 5
= 9188 7122
imp 9189 89
all 9190
imp 9191 89
imp 9192 89
all 9193
= 113 112
imp 9195 89
all 9196
imp 9197 89
* 860 5
= 9199 7134
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
all 9204
imp 9205 89
imp 6904 9206
imp 3649 9207
imp 6325 9208
imp 6322 9209
imp 5872 365
imp 662 9211
all 9212
* 955 5
s 7160
= 9214 9215
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
all 9220
imp 9221 89
imp 219 9222
imp 6452 9223
imp 9213 9224
imp 6371 9225
all 9226
= 341 361
imp 9228 89
all 9229
imp 9230 89
imp 742 480
imp 662 9232
all 9233
* 987 5
* 5582 1
s 9236
= 9235 9237
imp 9238 89
all 9239
imp 9240 89
imp 9241 89
all 9242
imp 9243 89
imp 219 9244
imp 749 9245
imp 9234 9246
imp 9231 9247
all 9248
all 9249
spec 770 112 1532
spec 9250 17 9251
spec 9227 17 9252
spec 9210 5 9253
mp 738 9254 1532
mp 745 9255 1532
spec 92 17 1532
mp 9198 9256 9257
mp 1008 9258 1532
= 7 226
imp 9260 89
all 9261
imp 9262 89
* 7265 17
s 9264
= 7297 9265
imp 9266 89
all 9267
imp 9268 89
imp 9263 9269
all 9270
imp 9271 89
all 9272
imp 9273 89
= 7 471
imp 9275 89
all 9276
imp 9277 89
* 6595 1
* 6626 17
s 9280
= 9279 9281
imp 9282 89
all 9283
imp 9284 89
imp 9278 9285
all 9286
imp 9287 89
all 9288
imp 9289 89
* 127 9265
+ 9291 17
* 7265 9292
s 9293
= 7297 9294
imp 9295 89
all 9296
imp 9297 89
imp 9263 9298
all 9299
* 17 7122
+ 9301 1
spec 9288 9302 1532
* 987 1
= 9304 5
imp 9305 89
all 9306
imp 9307 89
s 7373
* 6977 9309
* 112 9309
+ 9311 5
* 6327 9312
s 9313
= 1 9294
* 7265 1
s 9316
* 127 9317
+ 9318 1
* 7265 9319
s 9320
* 7267 9317
= 9321 9322
* 6626 1
s 9324
* 5 9325
+ 9326 1
* 6626 9327
s 9328
* 6626 5
s 9330
* 9331 9325
= 9329 9332
all 9333
spec 781 6327 1532
spec 9334 112 9335
spec 9323 5 9336
refl 9314
law 9338
subst 9315 9314 9310 9337 9339
= 1 127
imp 9341 89
* 7267 9265
= 7297 9343
imp 9344 89
all 9345
imp 9346 89
* 6626 225
s 9348
= 9304 9349
imp 9350 89
all 9351
imp 9352 89
* 9349 5
= 9304 9354
imp 9355 89
all 9356
imp 9357 89
imp 9353 9358
= 7217 17
imp 9360 89
all 9361
imp 9362 89
= 7217 69
imp 9364 89
all 9365
imp 9366 89
imp 9363 9367
all 9368
* 193 470
s 9370
spec 682 9371 1532
spec 9369 6977 9372
spec 9359 9309 9373
= 7 225
imp 9375 89
all 9376
imp 9377 89
= 9279 9349
imp 9379 89
all 9380
imp 9381 89
imp 7294 9382
spec 9383 1 1532
spec 210 1 1532
spec 209 127 9385
spec 685 1 1532
spec 684 127 9387
mp 9263 9388 1532
mp 5728 9386 9389
mp 9342 9390 1532
mp 9378 9384 9391
mp 7301 9374 9392
mp 9347 1532 9393
intro 9394
* 6626 112
s 9396
* 9349 9397
= 9279 9398
imp 9399 89
all 9400
imp 9401 89
refl 1
law 9403
subst 1123 1 127 1532 9404
* 471 476
s 9406
* 9407 1
= 9408 5
imp 9409 89
all 9410
imp 9411 89
* 9309 6977
= 1 9343
* 7267 1
* 1 7267
= 9415 9416
spec 66 6977 1532
spec 9417 9309 9418
refl 9310
law 9420
subst 9414 9310 9413 9419 9421
* 5552 1
= 9423 9265
imp 9424 89
all 9425
imp 9426 89
= 9408 9397
imp 9428 89
all 9429
imp 9430 89
* 9397 5
= 9408 9432
imp 9433 89
all 9434
imp 9435 89
imp 9431 9436
* 1085 525
s 9438
* 9439 1
= 9440 17
imp 9441 89
all 9442
imp 9443 89
= 9440 69
imp 9445 89
all 9446
imp 9447 89
imp 9444 9448
all 9449
spec 682 5523 1532
spec 9450 9309 9451
spec 9437 6977 9452
* 5523 17
= 9454 9309
spec 9425 17 1532
mp 9455 9456 1532
intro 9457
mp 9427 9453 9458
subst 9412 9413 9310 9422 9459
subst 9402 127 1 9405 9460
mp 9347 1532 9461
intro 9462
mp 9342 9395 9463
intro 9464
dne 9465
subst 9308 9310 9314 9340 9466
intro 9467
gen 9468
mp 9300 9303 9469
intro 9470
mp 9290 1532 9471
intro 9472
gen 9473
mp 9191 1532 9474
intro 9475
dne 9476
mp 9274 1532 9477
intro 9478
gen 9479
mp 9194 9259 9480
intro 9481
dne 9482
mp 9187 1532 9483
intro 9484
gen 9485
mp 9114 9172 9486
intro 9487
dne 9488
intro 9489
intro 9490
gen 9491
mp 9129 9168 9492
mp 9117 9121 9493
intro 9494
intro 9495
gen 9496
gen 9497
mp 807 9110 9498
intro 9499
s 148
* 17 9501
+ 9502 5
* 112 9503
s 9504
= 9505 1
* 17 17
* 5 9507
* 1 9508
* 1 17
+ 9510 8192
+ 9509 9511
+ 51 9512
s 727
* 9514 9501
= 1 9515
= 9515 1
+ 51 8192
+ 51 9510
* 9518 9519
+ 51 8170
+ 51 8168
* 9521 9522
= 9523 1
+ 9509 8192
+ 9519 9525
* 5 8173
+ 9527 8170
+ 9522 9528
= 9529 1
+ 9510 9525
+ 51 9531
+ 8168 9528
+ 51 9533
= 9534 341
+ 9527 1
+ 8168 9536
+ 8168 1
+ 9527 9538
= 9537 9539
+ 8193 8
+ 8193 1
+ 5 9542
= 9541 9543
all 9544
spec 34 9510 1532
spec 9545 9509 9546
spec 9540 8192 9547
refl 9532
law 9549
subst 9535 9531 9512 9548 9550
+ 9522 1
+ 51 9538
= 9552 9553
+ 7719 1
= 9555 9015
all 9556
spec 23 51 1532
spec 9557 9510 9558
spec 9554 9525 9559
subst 9530 9532 9513 9551 9560
* 51 9519
* 8192 9519
+ 9562 9563
* 51 9522
* 8170 9522
+ 9565 9566
= 9567 1
+ 9519 9563
+ 9522 9566
= 9570 9552
= 9566 1
+ 8192 9509
+ 8170 1
+ 1 8170
= 9574 9575
spec 15 8192 1532
spec 9576 9509 9577
* 8192 9510
+ 8480 9579
* 8170 51
* 8170 8168
+ 9581 9582
= 9583 1
+ 8192 9579
+ 8170 9582
= 9586 9574
= 9582 1
* 1 9507
* 5 9589
* 5 8172
* 17 9591
= 9592 1
* 64 9507
spec 8489 9507 8490
* 59 9507
* 69 8172
* 1 8172
= 9597 9598
= 70 9510
spec 66 5 1532
spec 9600 1 9601
refl 9596
law 9603
subst 9599 59 64 9602 9604
= 1 9597
* 148 1
* 112 59
= 9607 9608
all 9609
spec 86 5 1532
spec 9610 1 9611
spec 84 9507 9612
subst 9606 9596 9590 9613 9604
subst 9593 9596 9594 9605 9614
subst 9593 9594 9509 9595 9615
* 17 9510
* 5 9617
* 112 8168
* 17 9619
= 9620 70
= 9619 1
* 9510 17
* 8168 1
* 5 671
= 9624 9625
spec 85 17 8043
spec 9626 17 9627
* 70 17
* 148 112
= 9630 8672
= 671 8672
spec 66 17 1532
spec 9632 1 9633
refl 9629
law 9635
subst 9631 70 9510 9634 9636
= 1 9630
spec 8419 1 8420
spec 9609 17 9639
subst 9638 9629 9617 9640 9636
subst 9622 9629 9623 9637 9641
subst 9622 9623 9589 9628 9642
refl 9618
law 9644
subst 9621 9617 9589 9643 9645
* 17 671
= 8507 9647
spec 9610 17 9611
spec 9648 9510 9649
subst 9588 9618 9590 9646 9650
subst 9588 9590 9509 9616 9651
refl 9585
law 9653
subst 9587 9579 9509 9652 9654
+ 1 9582
= 9583 9656
spec 53 8192 1532
refl 9580
law 9659
subst 9657 8480 8192 9658 9660
subst 9584 9585 9573 9655 9661
* 8170 341
+ 9581 8507
= 9663 9664
* 8195 8
* 8195 5
+ 9667 8415
= 9666 9668
all 9669
spec 74 8192 1532
spec 9670 51 9671
spec 9665 9510 9672
subst 9572 9580 9573 9662 9673
subst 9572 9573 9525 9578 9674
refl 9569
law 9676
subst 9571 9563 9525 9675 9677
+ 1 9566
= 9567 9679
= 9565 1
* 51 51
* 51 9510
+ 9682 9683
* 51 8168
+ 9682 9685
= 9686 1
+ 51 9683
+ 51 9685
= 9689 341
spec 56 9510 1532
refl 9688
law 9692
subst 9690 9683 9510 9691 9693
+ 1 9685
= 9686 9695
spec 56 51 1532
refl 9684
law 9698
subst 9696 9682 51 9697 9699
subst 9687 9688 9519 9694 9700
* 51 341
+ 9682 55
= 9702 9703
spec 8984 51 8985
spec 9704 9510 9705
subst 9681 9684 9519 9701 9706
refl 9564
law 9708
subst 9680 9562 9519 9707 9709
subst 9568 9569 9526 9678 9710
* 9521 1
+ 55 8507
= 9712 9713
spec 7723 8192 7724
spec 9714 9519 9715
subst 9524 9564 9526 9711 9716
subst 9524 9526 9513 9561 9717
* 9518 772
* 9521 9501
= 9720 9712
= 9501 1
+ 9510 51
+ 1 8168
= 9538 9724
spec 15 9510 1532
spec 9725 51 9726
s 9510
+ 8168 51
= 1 9729
= 9729 1
+ 9510 0
s 9732
+ 8168 0
s 9734
= 9735 193
add0 9510
law 9737
refl 9733
law 9739
subst 9736 9732 9510 9738 9740
addS 9510 0
law 9742
subst 9731 9733 9728 9741 9743
refl 9723
law 9745
subst 9730 9723 9728 9744 9746
= 9501 193
refl 772
law 9749
subst 9748 70 9510 9634 9750
subst 9722 9728 9723 9747 9751
subst 9722 9723 9519 9727 9752
refl 9719
law 9754
subst 9721 772 9519 9753 9755
* 1 9501
= 9515 9757
= 9514 1
+ 8192 51
spec 9576 51 9577
s 8192
+ 8170 51
= 1 9763
= 9763 1
+ 8192 0
s 9766
+ 8170 0
s 9768
= 9769 193
add0 8192
law 9771
refl 9767
law 9773
subst 9770 9766 8192 9772 9774
addS 8192 0
law 9776
subst 9765 9767 9762 9775 9777
refl 9760
law 9779
subst 9764 9760 9762 9778 9780
= 9514 193
spec 9632 5 9633
refl 777
law 9784
subst 9782 69 8192 9783 9785
subst 9759 9762 9760 9781 9786
subst 9759 9760 9518 9761 9787
refl 778
law 9789
subst 9758 777 9518 9788 9790
subst 9517 9719 9520 9756 9791
subst 9517 9520 9513 9718 9792
subst 9516 778 9513 9793 9790
+ 9512 51
+ 8168 8170
+ 9527 9796
+ 9797 51
= 9798 1
+ 51 9511
+ 9509 9800
+ 9527 341
+ 51 9536
= 9802 9803
* 17 8198
+ 9805 8
+ 9805 1
+ 5 9807
= 9806 9808
all 9809
spec 34 9509 1532
spec 9810 51 9811
spec 9804 9511 9812
+ 9511 51
+ 9509 9814
+ 9796 51
+ 9527 9816
= 9817 9536
= 9816 1
+ 9510 9518
+ 8168 341
= 9821 9553
spec 9545 51 9546
spec 9822 8192 9823
+ 9510 9760
+ 8168 9763
= 9826 9538
refl 9825
law 9828
subst 9827 9760 9518 9761 9829
+ 9796 1
+ 8168 9574
= 9831 9832
+ 8193 5
+ 9834 1
= 9835 9541
all 9836
spec 23 9510 1532
spec 9837 8192 9838
spec 9833 51 9839
subst 9819 9825 9820 9830 9840
subst 9819 9820 9800 9824 9841
refl 9815
law 9843
subst 9818 9814 9800 9842 9844
+ 9797 1
+ 9527 9831
= 9846 9847
+ 9805 5
+ 9849 1
= 9850 9806
all 9851
spec 23 9509 1532
spec 9852 9511 9853
spec 9848 51 9854
subst 9799 9815 9801 9845 9855
subst 9799 9801 9513 9813 9856
s 9512
= 1 9798
+ 9512 0
s 9860
+ 9797 0
s 9862
= 9863 193
add0 9512
law 9865
refl 9861
law 9867
subst 9864 9860 9512 9866 9868
addS 9512 0
law 9870
subst 9799 9861 9858 9869 9871
refl 9795
law 9873
subst 9859 9795 9858 9872 9874
= 9505 193
= 9504 1
* 1 8192
+ 9878 5
+ 1 9879
* 17 9880
* 5 8170
+ 9882 17
+ 5 9883
* 112 9884
= 9885 1
* 17 9879
+ 70 9887
* 112 9883
+ 148 9889
= 9890 1
+ 9510 9887
+ 8168 9889
= 9893 9538
= 9889 1
* 17 9878
+ 9896 69
* 112 9882
+ 9898 727
= 9899 1
+ 9509 69
+ 9527 727
= 9902 9536
refl 9901
law 9904
subst 9903 69 8192 9783 9905
+ 1 727
= 9899 9907
= 9898 1
* 17 8192
* 1 9910
* 5 8872
= 9912 59
= 8872 1
* 8192 17
spec 9648 17 9649
* 69 17
= 8878 8672
refl 9917
law 9919
subst 9918 69 8192 9783 9920
= 1 8878
* 727 1
* 112 70
= 9923 9924
spec 8419 5 8420
spec 9925 17 9926
subst 9922 9917 9910 9927 9920
subst 9914 9917 9915 9921 9928
subst 9914 9915 9508 9916 9929
refl 9911
law 9931
subst 9913 9910 9508 9930 9932
* 9510 8192
spec 9626 8192 9627
* 70 8192
* 148 8170
= 9937 8171
refl 9936
law 9939
subst 9938 70 9510 9634 9940
= 1 9937
spec 9609 8192 9639
subst 9942 9936 9896 9943 9940
subst 9909 9936 9934 9941 9944
subst 9909 9934 9911 9935 9945
subst 9909 9911 9509 9933 9946
refl 9897
law 9948
subst 9908 9896 9509 9947 9949
subst 9900 9901 9525 9906 9950
+ 9882 1
* 112 9952
+ 9898 671
= 9953 9954
spec 8388 9878 8389
spec 9955 5 9956
subst 9895 9897 9525 9951 9957
refl 9892
law 9959
subst 9894 9887 9525 9958 9960
+ 1 9889
= 9890 9962
refl 9888
law 9964
subst 9963 70 9510 9634 9965
subst 9891 9892 9531 9961 9966
spec 8388 1 8389
spec 7570 9879 9968
subst 9886 9888 9531 9967 9969
subst 9886 9531 9512 9548 9970
= 9504 671
= 9503 1
+ 9879 1
+ 9883 5
= 9975 1
+ 9878 13
+ 9882 8
+ 5 9952
= 9978 9979
* 17 8195
+ 9981 8
+ 9981 1
+ 5 9983
= 9982 9984
all 9985
spec 34 9878 1532
spec 9986 1 9987
spec 9980 5 9988
+ 9878 8
+ 9882 18
= 9991 9952
refl 9990
law 9993
subst 9992 8 13 7762 9994
+ 9883 1
+ 9882 25
= 9996 9997
+ 9981 5
+ 9999 1
= 10000 9982
all 10001
spec 23 9878 1532
spec 10002 5 10003
spec 9998 1 10004
subst 9976 9990 9977 9995 10005
subst 9976 9977 9880 9989 10006
= 9503 13
= 9502 1
* 5 9519
* 17 9522
= 10011 1
+ 5 9878
spec 6882 9878 6883
* 5 9510
+ 7554 10015
* 17 8168
+ 7557 10017
= 10018 1
+ 5 10015
+ 17 10017
= 10021 25
= 10017 1
* 64 17
spec 8489 17 8490
* 59 17
* 69 112
= 10027 8672
refl 10026
law 10029
subst 10028 59 64 9602 10030
= 1 10027
spec 84 17 9612
subst 10032 10026 10015 10033 10030
subst 10023 10026 10024 10031 10034
subst 10023 10024 9878 10025 10035
refl 10020
law 10037
subst 10022 10015 9878 10036 10038
+ 1 10017
= 10018 10040
refl 10016
law 10042
subst 10041 7554 5 7580 10043
subst 10019 10020 10013 10039 10044
spec 7587 9510 7588
subst 10012 10016 10013 10045 10046
subst 10012 10013 9879 10014 10047
= 9502 70
refl 773
law 10050
subst 10049 772 9519 9753 10051
subst 10009 10010 9879 10048 10052
refl 774
law 10054
subst 10008 773 9879 10053 10055
subst 9973 9974 9880 10007 10056
refl 775
law 10058
subst 9972 774 9880 10057 10059
subst 9877 9881 9512 9971 10060
refl 776
law 10062
subst 9876 775 9512 10061 10063
subst 9506 9858 9795 9875 10064
subst 9506 9795 9513 9857 10065
subst 9506 9513 778 9794 10066
gen 10067
gen 10068
gen 10069
mp 782 9500 10070
intro 10071
* 4619 5
* 5523 1
s 10074
= 10073 10075
imp 10076 89
all 10077
imp 10078 89
imp 10079 89
all 10080
imp 10081 89
= 58 225
imp 10083 89
all 10084
spec 6324 193 1532
spec 445 1 1532
mp 445 10086 10087
= 113 127
imp 10089 89
all 10090
imp 10091 89
imp 906 186
imp 6167 10093
spec 3752 17 3753
spec 10094 112 10095
+ 193 5
= 10097 17
spec 787 5 1532
+ 6 17
= 10100 1
+ 51 13
+ 168 5
= 1 10103
= 10103 1
+ 3555 5
= 10106 1
+ 51 18
= 10108 341
refl 9015
law 10110
subst 10109 8 13 7762 10111
+ 3555 1
+ 51 25
= 10113 10114
spec 9557 5 9558
spec 10115 1 10116
subst 10107 9015 10102 10112 10117
= 10103 13
= 168 1
+ 5 51
spec 6882 51 6883
= 1 3579
= 3579 1
s 3171
= 3587 193
refl 10125
law 10127
subst 10126 3171 5 3177 10128
addS 5 0
law 10130
subst 10124 10125 6 10129 10131
refl 10121
law 10133
subst 10123 10121 6 10132 10134
subst 10120 10121 7719 10122 10135
refl 7
law 10137
subst 10119 6 7719 10136 10138
subst 10105 9555 10102 10118 10139
subst 10104 7 10102 10140 10138
+ 341 5
spec 9557 1 9558
spec 9556 5 10143
= 10100 42
+ 1 51
spec 15 1 1532
spec 14 51 10147
= 1 10121
= 10121 1
+ 1 0
s 10151
= 10125 193
add0 1
law 10154
refl 10152
law 10156
subst 10153 10151 1 10155 10157
addS 1 0
law 10159
subst 10150 10152 193 10158 10160
refl 10146
law 10162
subst 10149 10146 193 10161 10163
subst 3757 10146 341 10148 10164
refl 10097
law 10166
subst 10145 193 341 10165 10167
subst 10101 10142 10102 10144 10168
subst 10101 10102 7 10141 10169
subst 10101 7 17 1532 10170
mp 10098 10099 10171
intro 10172
mp 789 10096 10173
mp 10092 10174 1532
mp 6904 10088 10175
* 6473 5
s 9423
= 10177 10178
imp 10179 89
all 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
* 4619 1
* 4618 4618
* 4618 10187
s 10188
= 10186 10189
imp 10190 89
all 10191
= 341 4618
imp 10193 89
all 10194
imp 10195 89
spec 725 750 1532
= 341 231
imp 10198 89
all 10199
imp 10200 89
imp 662 10201
imp 7069 10202
spec 669 168 1532
spec 10203 225 10204
mp 7065 10205 7100
mp 6371 10206 1532
mp 10196 10197 10207
* 226 476
s 10209
* 10210 5
s 9408
= 10211 10212
imp 10213 89
all 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
* 223 17
* 223 6472
* 10220 10221
+ 10222 5
* 6473 10223
= 10224 10178
imp 10225 89
all 10226
imp 10227 89
* 246 4618
* 2908 10229
+ 10230 1
spec 10217 10231 1532
* 4619 10231
* 5523 10230
s 10234
= 10233 10235
spec 10226 10230 1532
= 10224 1
* 4619 10230
+ 10239 10186
* 6473 10222
+ 10241 10177
= 10242 1
+ 10239 10189
* 6472 6472
* 6472 10245
s 10246
+ 10241 10247
= 10248 1
* 859 10230
s 10250
+ 10239 10251
* 5436 10222
s 10253
+ 10241 10254
= 10255 1
+ 4619 859
* 10257 10230
s 10258
+ 6473 5436
* 10260 10222
s 10261
* 1 10222
s 10263
= 10262 10264
= 1 5552
= 5552 1
+ 246 168
* 10268 470
s 10269
+ 223 246
* 10271 361
s 10272
= 10273 1
+ 4618 859
s 10275
= 1 10260
+ 6473 1
+ 6472 1
s 10279
= 10278 10280
spec 11 4618 1532
spec 10281 859 10282
refl 10257
law 10284
subst 10277 10257 10276 10283 10285
= 10273 193
* 10271 1
+ 234 251
= 10288 10289
+ 226 5
* 10291 1
* 226 1
+ 10293 59
= 10292 10294
all 10295
spec 80 246 1532
spec 10296 168 10297
spec 10290 470 10298
refl 10270
law 10300
subst 10287 10269 10275 10299 10301
subst 10274 10276 10257 10286 10302
s 2505
= 5552 10304
+ 246 17
s 10306
= 1 10271
addS 246 17
law 10309
refl 10268
law 10311
subst 10308 10268 10307 10310 10312
= 226 193
+ 223 112
= 1 10315
refl 10306
law 10317
subst 10316 10306 127 1532 10318
refl 223
law 10320
subst 10314 127 10306 10319 10321
subst 7731 10307 10268 10313 10322
refl 5523
law 10324
subst 10305 223 10268 10323 10325
subst 10267 10270 10257 10303 10326
subst 10266 5523 10257 10327 10325
refl 10259
law 10329
subst 10265 10257 5523 10328 10330
+ 10239 10250
s 10332
+ 10241 10253
s 10334
= 10335 193
= 1 10261
* 10260 1
* 6473 1
* 5436 1
+ 10339 10340
= 10338 10341
+ 10210 5
* 10343 1
* 10210 1
+ 10345 59
= 10344 10346
all 10347
spec 80 4619 1532
spec 10348 859 10349
spec 10342 10230 10350
refl 10258
law 10352
subst 10337 10258 10332 10351 10353
refl 10333
law 10355
subst 10336 10332 10258 10354 10356
addS 10239 10250
law 10358
subst 10256 10333 10259 10357 10359
subst 10256 10259 10235 10331 10360
+ 10241 193
= 10248 10362
= 1 10253
= 10253 1
* 168 2908
* 470 10229
* 10366 10367
* 361 10221
* 1 10369
= 10370 10246
* 246 10220
= 1 10372
= 10372 1
* 168 5
* 246 10375
* 246 17
* 223 10377
= 10378 234
refl 10376
law 10380
subst 10379 10375 470 1532 10381
+ 9882 8168
+ 8192 10383
+ 5 10384
= 1 10378
= 10378 1
+ 5 8192
* 3557 10388
* 3493 8175
= 10390 1
+ 10388 10383
+ 8175 1
+ 17 9574
= 10393 10394
spec 7460 8192 7461
spec 10395 10383 10396
* 51 10388
* 112 10388
+ 10398 10399
* 51 8175
* 127 8175
+ 10401 10402
= 10403 1
+ 10388 10399
+ 8175 10402
= 10406 10393
= 10402 1
+ 8168 9882
+ 1 8193
= 9542 10410
spec 15 8168 1532
spec 10411 9882 10412
* 112 8192
+ 148 10414
* 127 8170
+ 146 10416
= 10417 1
+ 8168 10414
+ 8193 10416
= 10420 9542
= 10416 1
* 5 727
* 17 1911
= 10424 70
refl 10423
law 10426
subst 10425 727 8170 8577 10427
* 8168 17
* 8193 1
* 17 2574
= 10430 10431
spec 9610 112 9611
spec 10432 17 10433
* 148 17
* 146 112
= 10436 8672
refl 10435
law 10438
subst 10437 148 8168 8913 10439
= 1 10436
* 146 1
* 127 70
= 10442 10443
spec 8888 5 8889
spec 10444 17 10445
subst 10441 10435 10414 10446 10439
subst 10422 10435 10429 10440 10447
subst 10422 10429 10423 10434 10448
subst 10422 10423 9882 10428 10449
refl 10419
law 10451
subst 10421 10414 9882 10450 10452
+ 1 10416
= 10417 10454
refl 10415
law 10456
subst 10455 148 8168 8913 10457
subst 10418 10419 10409 10453 10458
* 127 25
+ 146 2574
= 10460 10461
* 225 8
+ 8047 2583
= 10463 10464
all 10465
spec 74 112 1532
spec 10466 5 10467
spec 10462 8192 10468
subst 10408 10415 10409 10459 10469
subst 10408 10409 10383 10413 10470
refl 10405
law 10472
subst 10407 10399 10383 10471 10473
+ 1 10402
= 10403 10475
= 10401 1
* 51 8192
+ 342 10478
+ 4503 8959
= 10480 1
+ 5 10478
+ 17 8959
= 10483 25
spec 56 8192 1532
refl 10482
law 10486
subst 10484 10478 8192 10485 10487
+ 1 8959
= 10480 10489
refl 10479
law 10491
subst 10490 342 5 8973 10492
subst 10481 10482 10388 10488 10493
spec 8980 8192 8986
subst 10477 10479 10388 10494 10495
refl 10400
law 10497
subst 10476 10398 10388 10496 10498
subst 10404 10405 10392 10474 10499
spec 9081 10388 9082
subst 10391 10400 10392 10500 10501
subst 10391 10392 10385 10397 10502
* 3557 10375
* 3493 10377
= 10505 9079
= 10377 1
* 3555 5
* 3557 17
= 10509 1
+ 342 69
+ 4503 727
= 10512 1
+ 5 69
+ 17 727
= 10515 25
refl 10514
law 10517
subst 10516 69 8192 9783 10518
= 10512 9907
refl 10511
law 10521
subst 10520 342 5 8973 10522
subst 10513 10514 10388 10519 10523
= 9060 9063
spec 7723 17 7724
spec 10525 5 10526
subst 10510 10511 10388 10524 10527
= 10377 9510
refl 10375
law 10530
subst 10529 168 3555 3600 10531
subst 10507 10508 10388 10528 10532
refl 10504
law 10534
subst 10506 10375 10388 10533 10535
* 1 10377
= 10378 10537
subst 10538 246 3557 8549 10381
subst 10387 10504 10389 10536 10539
subst 10387 10389 10385 10503 10540
subst 10386 10376 10385 10541 10381
+ 5 8168
* 3555 10543
+ 17 8193
* 3557 10545
= 10546 1
+ 8192 9882
+ 10543 10548
+ 8170 9981
+ 10545 10550
= 10551 1
+ 8168 10548
+ 5 10553
+ 8193 10550
+ 17 10555
= 10556 25
= 10555 1
+ 8192 10409
+ 8193 9981
+ 8170 10560
= 10561 9574
refl 10559
law 10563
subst 10562 10409 10383 10413 10564
+ 8193 9574
+ 8170 9542
= 10566 10567
+ 8302 8
+ 8302 1
+ 5 10570
= 10569 10571
all 10572
spec 34 8168 1532
spec 10573 8192 10574
spec 10568 9882 10575
subst 10558 10559 10384 10565 10576
refl 10554
law 10578
subst 10557 10553 10384 10577 10579
+ 10545 1
+ 17 9542
= 10581 10582
spec 7460 8168 7461
spec 10583 10548 10584
subst 10552 10554 10385 10580 10585
* 51 10543
* 17 10543
+ 10587 10588
* 51 10545
* 112 10545
+ 10590 10591
= 10592 1
+ 10543 10588
+ 10545 10591
= 10595 10581
= 10591 1
+ 69 10017
* 112 8193
+ 727 10599
= 10600 1
+ 8192 10017
+ 8170 10599
= 10603 9574
= 10599 1
* 8192 112
spec 9648 112 9649
* 727 127
= 10608 8038
refl 10027
law 10610
subst 10609 69 8192 9783 10611
= 1 10608
spec 9925 112 9926
subst 10613 10027 10017 10614 10611
subst 10605 10027 10606 10612 10615
subst 10605 10606 9882 10607 10616
refl 10602
law 10618
subst 10604 10017 9882 10617 10619
+ 1 10599
= 10600 10621
refl 10598
law 10623
subst 10622 69 8192 9783 10624
subst 10601 10602 10548 10620 10625
* 112 25
+ 727 671
= 10627 10628
spec 8388 5 8389
spec 10629 8168 10630
subst 10597 10598 10548 10626 10631
refl 10594
law 10633
subst 10596 10588 10548 10632 10634
+ 1 10591
= 10592 10636
= 10590 1
+ 342 9685
* 51 8193
+ 4503 10640
= 10641 1
+ 5 9685
+ 17 10640
= 10644 25
spec 56 8168 1532
refl 10643
law 10647
subst 10645 9685 8168 10646 10648
+ 1 10640
= 10641 10650
refl 10639
law 10652
subst 10651 342 5 8973 10653
subst 10642 10643 10543 10649 10654
spec 8980 8168 8986
subst 10638 10639 10543 10655 10656
refl 10589
law 10658
subst 10637 10587 10543 10657 10659
subst 10593 10594 10549 10635 10660
spec 10525 10543 10526
subst 10547 10589 10549 10661 10662
subst 10547 10549 10385 10586 10663
* 3555 2908
* 3557 10220
= 10666 9060
= 10220 1
* 3557 5
* 3493 17
= 10670 1
+ 342 148
+ 4503 146
= 10673 1
+ 5 148
+ 17 146
= 10676 25
refl 10675
law 10678
subst 10677 148 8168 8913 10679
+ 1 146
= 10673 10681
refl 10672
law 10683
subst 10682 342 5 8973 10684
subst 10674 10675 10543 10680 10685
spec 9081 5 9082
subst 10671 10672 10543 10686 10687
= 10220 9510
refl 2908
law 10690
subst 10689 246 3557 8549 10691
subst 10668 10669 10543 10688 10692
refl 10665
law 10694
subst 10667 2908 10543 10693 10695
* 1 10220
= 10372 10697
refl 10366
law 10699
subst 10698 168 3555 3600 10700
subst 10374 10665 10544 10696 10701
subst 10374 10544 10385 10664 10702
subst 10374 10385 10376 10542 10703
subst 10374 10376 4618 10382 10704
subst 10373 10366 4618 10705 10700
* 6472 1
= 10707 10246
= 1 10369
= 10369 1
* 470 246
* 10711 4618
* 361 223
* 10713 6472
* 1 6472
= 10714 10715
spec 2506 246 2507
refl 10712
law 10718
subst 10716 10711 4618 10717 10719
= 1 10714
* 10713 1
* 361 234
= 10722 10723
* 476 5
* 10725 1
* 476 59
= 10726 10727
all 10728
spec 86 470 1532
spec 10729 246 10730
spec 10724 4618 10731
subst 10721 10712 10367 10732 10719
subst 10710 10712 10187 10720 10733
refl 10367
law 10735
subst 10709 10367 10187 10734 10736
refl 10188
law 10738
subst 10708 10187 10367 10737 10739
subst 10371 4618 10366 10706 10740
* 10220 1
* 5436 10742
* 10372 2477
= 10743 10744
* 5482 59
* 231 2488
= 10746 10747
all 10748
* 226 17
* 10750 59
* 542 70
= 10751 10752
all 10753
all 10754
spec 733 168 1532
spec 10755 470 10756
spec 10749 2908 10757
spec 10745 10229 10758
subst 10365 10368 10188 10741 10759
refl 10250
law 10761
subst 10364 10250 10188 10760 10762
refl 10244
law 10764
subst 10363 10188 10250 10763 10765
subst 10249 10252 10235 10361 10766
+ 10241 1
= 10242 10768
refl 10240
law 10770
subst 10769 10186 10189 1532 10771
subst 10243 10244 10235 10767 10772
+ 10222 1
* 6473 10774
+ 10241 10339
= 10775 10776
* 10210 8
+ 10211 10345
= 10778 10779
all 10780
spec 74 4619 1532
spec 10781 10230 10782
spec 10777 1 10783
subst 10238 10240 10235 10773 10784
mp 10236 10237 10785
intro 10786
mp 10228 10232 10787
intro 10788
mp 10219 1532 10789
intro 10790
gen 10791
mp 10192 10208 10792
intro 10793
dne 10794
mp 10185 1532 10795
intro 10796
gen 10797
mp 10085 10176 10798
intro 10799
dne 10800
mp 10082 1532 10801
intro 10802
gen 10803
mp 218 1532 10804
intro 10805
dne 10806
intro 10807
intro 10808
intro 10809
intro 10810
gen 10811
gen 10812
gen 10813
gen 10814
mp 771 10072 10815
intro 10816
* 1911 69
= 10818 1
* 112 83
* 112 69
* 127 10821
= 10822 1
* 112 8488
* 146 148
= 1 10825
spec 10444 70 10445
refl 729
law 10828
subst 10826 729 10824 10827 10829
= 10822 2574
= 10821 1
* 17 148
= 1 10833
= 10833 1
= 10833 70
refl 8488
law 10837
subst 10836 70 9510 9634 10838
subst 10835 10015 9878 10036 10839
subst 10834 8488 9878 10840 10838
* 17 64
= 10414 1
* 1 69
= 10423 59
refl 10844
law 10846
subst 10845 69 8192 9783 10847
* 9510 5
spec 9626 5 9627
* 70 5
= 10435 9510
refl 10851
law 10853
subst 10852 70 9510 9634 10854
= 1 10435
spec 9609 5 9639
subst 10856 10851 10842 10857 10854
subst 10843 10851 10849 10855 10858
subst 10843 10849 10844 10850 10859
subst 10843 10844 9878 10848 10860
= 10821 671
refl 83
law 10863
subst 10862 59 64 9602 10864
subst 10832 10842 9878 10861 10865
subst 10832 9878 8488 10841 10866
refl 10820
law 10868
subst 10831 83 8488 10867 10869
subst 10823 10824 729 10830 10870
spec 8887 59 8890
subst 10819 10820 729 10871 10872
gen 10873
gen 10874
gen 10875
gen 10876
mp 734 10817 10877
intro 10878
spec 716 1 1532
mp 662 10880 1532
* 168 1
* 17 9507
s 10883
= 10882 10884
imp 10885 89
all 10886
imp 10887 89
s 59
* 6 10889
= 10890 720
spec 10886 10889 1532
s 64
* 193 10893
* 1 1
* 1 10895
s 10896
= 10894 10897
subst 1705 5 193 1532 1926
* 6 5
s 10900
* 374 10901
= 10902 1
+ 10895 10896
+ 10895 10904
+ 10895 10905
+ 1 10906
+ 1 10907
+ 1 10908
+ 51 10909
+ 51 10910
* 193 193
* 193 10912
s 10913
* 6 6
* 6 10915
s 10916
= 1 10917
= 10917 1
+ 10910 51
+ 718 719
+ 718 10921
+ 718 10922
+ 5 10923
+ 5 10924
+ 5 10925
+ 51 10926
+ 10927 51
= 10928 1
+ 10909 51
+ 51 10930
+ 10926 51
+ 51 10932
= 10933 341
= 10932 1
+ 51 10908
+ 1 10936
spec 9016 10908 9018
+ 10908 51
+ 1 10939
+ 10925 51
+ 5 10941
= 10942 8
= 10941 1
+ 51 10907
+ 1 10945
spec 9016 10907 9018
+ 10907 51
+ 1 10948
+ 10924 51
+ 5 10950
= 10951 8
= 10950 1
+ 51 10906
+ 1 10954
spec 9016 10906 9018
+ 10906 51
+ 1 10957
+ 10923 51
+ 5 10959
= 10960 8
= 10959 1
+ 51 10905
+ 10895 10963
+ 718 341
+ 718 1
+ 51 10966
= 10965 10967
+ 9507 8
+ 9507 1
+ 5 10970
= 10969 10971
all 10972
spec 34 10895 1532
spec 10973 51 10974
spec 10968 10905 10975
+ 10905 51
+ 10895 10977
+ 10922 51
+ 718 10979
= 10980 10966
= 10979 1
+ 51 10904
+ 10895 10983
spec 10968 10904 10975
+ 10904 51
+ 10895 10986
+ 10921 51
+ 718 10988
= 10989 10966
= 10988 1
+ 51 10896
+ 10895 10992
spec 10968 10896 10975
+ 10896 51
+ 10895 10995
+ 719 51
+ 718 10997
= 10998 10966
+ 719 1
+ 1 719
= 11000 11001
spec 15 10896 1532
spec 11002 51 11003
refl 10996
law 11005
subst 10999 10995 10992 11004 11006
+ 10921 1
+ 718 11000
= 11008 11009
+ 9507 5
+ 11011 1
= 11012 10969
all 11013
spec 23 10895 1532
spec 11014 10896 11015
spec 11010 51 11016
subst 10991 10996 10993 11007 11017
subst 10991 10993 10983 10994 11018
refl 10987
law 11020
subst 10990 10986 10983 11019 11021
+ 10922 1
+ 718 11008
= 11023 11024
spec 11014 10904 11015
spec 11025 51 11026
subst 10982 10987 10984 11022 11027
subst 10982 10984 10963 10985 11028
refl 10978
law 11030
subst 10981 10977 10963 11029 11031
+ 10923 1
+ 718 11023
= 11033 11034
spec 11014 10905 11015
spec 11035 51 11036
subst 10962 10978 10964 11032 11037
subst 10962 10964 10954 10976 11038
refl 10958
law 11040
subst 10961 10957 10954 11039 11041
+ 10924 1
+ 5 11033
= 11043 11044
spec 22 10906 7503
spec 11045 51 11046
subst 10953 10958 10955 11042 11047
subst 10953 10955 10945 10956 11048
refl 10949
law 11050
subst 10952 10948 10945 11049 11051
+ 10925 1
+ 5 11043
= 11053 11054
spec 22 10907 7503
spec 11055 51 11056
subst 10944 10949 10946 11052 11057
subst 10944 10946 10936 10947 11058
refl 10940
law 11060
subst 10943 10939 10936 11059 11061
+ 10926 1
+ 5 11053
= 11063 11064
spec 22 10908 7503
spec 11065 51 11066
subst 10935 10940 10937 11062 11067
subst 10935 10937 10910 10938 11068
refl 10931
law 11070
subst 10934 10930 10910 11069 11071
+ 10927 1
+ 51 11063
= 11073 11074
spec 9557 10909 9558
spec 11075 51 11076
subst 10929 10931 10911 11072 11077
s 10910
= 1 10928
+ 10910 0
s 11081
+ 10927 0
s 11083
= 11084 193
add0 10910
law 11086
refl 11082
law 11088
subst 11085 11081 10910 11087 11089
addS 10910 0
law 11091
subst 10929 11082 11079 11090 11092
refl 10920
law 11094
subst 11080 10920 11079 11093 11095
= 10917 193
= 10916 1
+ 1 10895
+ 1 11099
+ 51 11100
* 341 11101
+ 5 718
+ 5 11103
+ 51 11104
* 7719 11105
= 11106 1
+ 1 10905
+ 11101 11108
+ 5 10922
+ 11105 11110
= 11111 1
+ 11100 11108
+ 51 11113
+ 11104 11110
+ 51 11115
= 11116 341
= 11115 1
+ 11099 11108
+ 1 11119
+ 11103 11110
+ 5 11121
= 11122 8
= 11121 1
+ 10895 11108
+ 1 11125
+ 718 11110
+ 5 11127
= 11128 8
+ 718 8
+ 5 10966
= 11130 11131
spec 10973 1 10974
spec 11132 10905 11133
refl 11126
law 11135
subst 11129 11125 10907 11134 11136
+ 11103 1
= 11138 11131
spec 22 10895 7503
spec 11139 11108 11140
subst 11124 11126 10908 11137 11141
refl 11120
law 11143
subst 11123 11119 10908 11142 11144
+ 11104 1
+ 5 11138
= 11146 11147
spec 22 11099 7503
spec 11148 11108 11149
subst 11118 11120 10909 11145 11150
refl 11114
law 11152
subst 11117 11113 10909 11151 11153
+ 11105 1
+ 51 11146
= 11155 11156
spec 9557 11100 9558
spec 11157 11108 11158
subst 11112 11114 10910 11154 11159
* 51 11101
* 1 11101
+ 11161 11162
* 51 11105
* 5 11105
+ 11164 11165
= 11166 1
+ 11101 11162
+ 11105 11165
= 11169 11155
= 11165 1
* 1 11100
+ 52 11172
* 5 11104
+ 7554 11174
= 11175 1
+ 1 11172
+ 5 11174
= 11178 8
= 11174 1
* 1 11099
+ 10895 11181
* 5 11103
+ 718 11183
= 11184 10966
* 5 8
+ 718 59
= 11186 11187
spec 73 1 7608
spec 11188 10895 11189
refl 11182
law 11191
subst 11185 11181 10904 11190 11192
spec 11188 11099 11189
subst 11180 11182 10905 11193 11194
refl 11177
law 11196
subst 11179 11172 10905 11195 11197
+ 1 11174
= 11175 11199
refl 11173
law 11201
subst 11200 52 1 7616 11202
subst 11176 11177 11108 11198 11203
spec 7623 11100 7624
subst 11171 11173 11108 11204 11205
refl 11168
law 11207
subst 11170 11162 11108 11206 11208
+ 1 11165
= 11166 11210
= 11164 1
* 51 11100
+ 9682 11213
* 51 11104
+ 9682 11215
= 11216 1
+ 51 11213
+ 51 11215
= 11219 341
= 11215 1
* 51 11099
+ 55 11222
* 51 11103
+ 342 11224
= 11225 1
+ 1 11222
+ 5 11224
= 11228 8
= 11224 1
* 51 10895
+ 55 11231
* 51 718
+ 342 11233
= 11234 1
+ 1 11231
+ 5 11233
= 11237 8
spec 56 10895 1532
refl 11236
law 11240
subst 11238 11231 10895 11239 11241
+ 1 11233
= 11234 11243
refl 11232
law 11245
subst 11244 55 1 8099 11246
subst 11235 11236 11099 11242 11247
spec 8984 1 8985
spec 8983 10895 11249
subst 11230 11232 11099 11248 11250
refl 11227
law 11252
subst 11229 11222 11099 11251 11253
+ 1 11224
= 11225 11255
refl 11223
law 11257
subst 11256 55 1 8099 11258
subst 11226 11227 11100 11254 11259
spec 8983 11099 11249
subst 11221 11223 11100 11260 11261
refl 11218
law 11263
subst 11220 11213 11100 11262 11264
+ 1 11215
= 11216 11266
refl 11214
law 11268
subst 11267 9682 51 9697 11269
subst 11217 11218 11101 11265 11270
spec 9704 11100 9705
subst 11212 11214 11101 11271 11272
refl 11163
law 11274
subst 11211 11161 11101 11273 11275
subst 11167 11168 11109 11209 11276
spec 7723 1 7724
spec 7722 11101 11278
subst 11107 11163 11109 11277 11279
subst 11107 11109 10910 11160 11280
* 341 10912
* 7719 10915
= 11283 7720
= 10915 1
* 341 341
* 7719 7719
= 11287 1
+ 341 11099
spec 9556 11099 10143
* 1 341
+ 9702 11291
* 51 7719
* 5 7719
+ 11293 11294
= 11295 1
+ 341 11291
+ 7719 11294
= 11298 9555
= 11294 1
+ 52 10895
+ 7554 718
+ 1 718
= 11302 11303
refl 11301
law 11305
subst 11304 52 1 7616 11306
spec 7623 1 7624
subst 11300 11301 11099 11307 11308
refl 11297
law 11310
subst 11299 11291 11099 11309 11311
+ 1 11294
= 11295 11313
= 11293 1
+ 9682 342
= 11316 1
+ 51 55
+ 51 342
= 11319 341
refl 11318
law 11321
subst 11320 55 1 8099 11322
+ 1 342
= 11316 11324
refl 9703
law 11326
subst 11325 9682 51 9697 11327
subst 11317 11318 341 11323 11328
spec 9704 1 9705
subst 11315 9703 341 11329 11330
refl 11292
law 11332
subst 11314 9702 341 11331 11333
subst 11296 11297 11289 11312 11334
spec 7722 341 11278
subst 11288 11292 11289 11335 11336
subst 11288 11289 11101 11290 11337
* 341 193
* 7719 6
= 11340 7720
refl 11339
law 11342
subst 11341 193 341 10165 11343
* 1 6
= 10915 11345
refl 10912
law 11347
subst 11346 193 341 10165 11348
subst 11285 11339 11286 11344 11349
subst 11285 11286 11101 11338 11350
refl 11282
law 11352
subst 11284 10912 11101 11351 11353
* 1 10915
= 10916 11355
refl 10913
law 11357
subst 11356 193 341 10165 11358
subst 11098 11282 11102 11354 11359
subst 11098 11102 10910 11281 11360
refl 10914
law 11362
subst 11097 10913 10910 11361 11363
subst 10919 11079 10920 11096 11364
subst 10919 10920 10911 11078 11365
subst 10918 10914 10911 11366 11363
+ 51 341
+ 51 11099
* 11368 11369
+ 51 7719
+ 51 11103
* 11371 11372
= 11373 1
+ 1 11108
+ 51 11375
+ 11369 11376
+ 5 11110
+ 51 11378
+ 11372 11379
= 11380 1
+ 11099 11376
+ 51 11382
+ 11103 11379
+ 51 11384
= 11385 341
= 11384 1
+ 10895 11376
+ 1 11388
+ 718 11379
+ 5 11390
= 11391 8
= 11390 1
+ 10895 11375
+ 51 11394
+ 718 11378
+ 51 11396
= 11397 341
= 11396 1
spec 11132 11108 11133
subst 11399 11126 10908 11137 11400
refl 11395
law 11402
subst 11398 11394 10908 11401 11403
spec 10968 11375 10975
subst 11393 11395 10936 11404 11405
refl 11389
law 11407
subst 11392 11388 10936 11406 11408
spec 11139 11376 11140
subst 11387 11389 10937 11409 11410
subst 11387 10937 10910 10938 11411
refl 11383
law 11413
subst 11386 11382 10910 11412 11414
+ 11372 1
+ 51 11138
= 11416 11417
spec 9557 11099 9558
spec 11418 11376 11419
subst 11381 11383 10911 11415 11420
* 51 11369
* 341 11369
+ 11422 11423
* 51 11372
* 7719 11372
+ 11425 11426
= 11427 1
+ 11369 11423
+ 11372 11426
= 11430 11416
= 11426 1
+ 1 10904
+ 11369 11433
+ 5 10921
+ 11372 11435
= 11436 1
+ 11099 11433
+ 51 11438
+ 11103 11435
+ 51 11440
= 11441 341
= 11440 1
+ 10895 11433
+ 1 11444
+ 718 11435
+ 5 11446
= 11447 8
spec 11132 10904 11133
refl 11445
law 11450
subst 11448 11444 11108 11449 11451
spec 11139 11433 11140
subst 11443 11445 11375 11452 11453
refl 11439
law 11455
subst 11442 11438 11375 11454 11456
spec 11418 11433 11419
subst 11437 11439 11376 11457 11458
* 1 11369
+ 11422 11460
* 5 11372
+ 11425 11462
= 11463 1
+ 11369 11460
+ 11372 11462
= 11466 11416
= 11462 1
+ 52 11181
+ 7554 11183
= 11470 1
+ 1 11181
+ 5 11183
= 11473 8
refl 11472
law 11475
subst 11474 11181 10904 11190 11476
+ 1 11183
= 11470 11478
refl 11469
law 11480
subst 11479 52 1 7616 11481
subst 11471 11472 11433 11477 11482
spec 7623 11099 7624
subst 11468 11469 11433 11483 11484
refl 11465
law 11486
subst 11467 11460 11433 11485 11487
+ 1 11462
= 11463 11489
= 11425 1
+ 9682 11222
+ 9682 11224
= 11493 1
+ 51 11222
+ 51 11224
= 11496 341
refl 11495
law 11498
subst 11497 11222 11099 11251 11499
= 11493 11255
refl 11492
law 11502
subst 11501 9682 51 9697 11503
subst 11494 11495 11369 11500 11504
spec 9704 11099 9705
subst 11491 11492 11369 11505 11506
refl 11461
law 11508
subst 11490 11422 11369 11507 11509
subst 11464 11465 11434 11488 11510
spec 7722 11369 11278
subst 11432 11461 11434 11511 11512
subst 11432 11434 11376 11459 11513
refl 11429
law 11515
subst 11431 11423 11376 11514 11516
+ 1 11426
= 11427 11518
refl 11424
law 11520
subst 11519 11422 11369 11507 11521
subst 11428 11429 11377 11517 11522
* 11371 1
+ 55 7720
= 11524 11525
spec 7723 341 7724
spec 11526 11369 11527
subst 11374 11424 11377 11523 11528
subst 11374 11377 10911 11421 11529
* 193 1
s 11531
* 11368 11532
* 11371 10901
= 11534 11524
= 10901 1
+ 11099 51
+ 11103 51
= 11538 1
+ 51 10895
+ 1 11540
spec 9016 10895 9018
+ 10895 51
+ 1 11543
+ 718 51
+ 5 11545
= 11546 8
= 10966 11303
spec 15 10895 1532
spec 11548 51 11549
refl 11544
law 11551
subst 11547 11543 11540 11550 11552
spec 11139 51 11140
subst 11539 11544 11541 11553 11554
subst 11539 11541 11369 11542 11555
s 11099
= 1 11538
+ 11099 0
s 11559
+ 11103 0
s 11561
= 11562 193
add0 11099
law 11564
refl 11560
law 11566
subst 11563 11559 11099 11565 11567
addS 11099 0
law 11569
subst 11539 11560 11557 11568 11570
refl 11537
law 11572
subst 11558 11537 11557 11571 11573
= 10901 193
= 10900 1
* 341 1
* 7719 5
= 11578 1
+ 55 10895
+ 342 718
= 11581 11303
refl 11580
law 11583
subst 11582 55 1 8099 11584
spec 7722 1 11278
subst 11579 11580 11099 11585 11586
= 10900 64
refl 11531
law 11589
subst 11588 193 341 10165 11590
subst 11576 11577 11099 11587 11591
refl 11532
law 11593
subst 11575 11531 11099 11592 11594
subst 11536 11557 11537 11574 11595
subst 11536 11537 11369 11556 11596
refl 11533
law 11598
subst 11535 11532 11369 11597 11599
* 1 10901
= 10902 11601
s 193
= 374 1
+ 341 51
+ 7719 51
= 11606 1
+ 51 10146
+ 51 10121
= 11609 341
refl 11608
law 11611
subst 11610 10146 341 10148 11612
spec 9556 51 10143
subst 11607 11608 11368 11613 11614
s 341
= 1 11606
+ 341 0
s 11618
+ 7719 0
s 11620
= 11621 193
add0 341
law 11623
refl 11619
law 11625
subst 11622 11618 341 11624 11626
addS 341 0
law 11628
subst 11607 11619 11616 11627 11629
refl 11605
law 11631
subst 11617 11605 11616 11630 11632
= 374 193
refl 11603
law 11635
subst 11634 193 341 10165 11636
subst 11604 11616 11605 11633 11637
subst 11604 11605 11368 11615 11638
* 11603 11532
refl 11640
law 11641
subst 11602 11603 11368 11639 11642
subst 10903 11533 11370 11600 11643
subst 10903 11370 10911 11530 11644
subst 10903 10911 10914 11367 11645
subst 10898 193 5 10899 11646
mp 10891 10892 11647
intro 11648
mp 10888 1532 11649
intro 11650
gen 11651
mp 196 10881 11652
intro 11653
dne 11654
intro 11655
gen 11656
mp 726 10879 11657
intro 11658
spec 198 1 1532
imp 1430 89
imp 662 11661
spec 189 0 1532
spec 11662 1 11663
mp 662 11664 1532
subst 1123 1 0 1532 9404
mp 1430 11665 11666
intro 11667
mp 192 11660 11668
intro 11669
gen 11670
mp 717 11659 11671
intro 11672
= 8 246
imp 11674 89
all 11675
imp 11676 89
imp 11677 701
imp 662 11678
all 11679
imp 11680 705
imp 11681 89
imp 11682 89
imp 662 11683
imp 11684 89
imp 11685 89
all 11686
imp 11687 89
imp 713 11688
all 11689
= 8 0
imp 11691 89
all 11692
imp 11693 89
imp 11694 701
imp 662 11695
all 11696
imp 11697 200
imp 11698 89
imp 11699 89
imp 662 11700
imp 11701 89
imp 11702 89
all 11703
imp 11704 89
ind 713
= 59 168
imp 11707 89
all 11708
imp 11709 89
imp 11694 11710
imp 662 11711
all 11712
imp 102 89
imp 11713 11714
imp 11715 89
imp 11716 89
imp 445 11717
imp 11718 89
spec 11703 193 1532
mp 445 1532 10087
= 341 0
imp 11722 89
all 11723
imp 11724 89
spec 181 0 1532
imp 108 662
imp 658 11727
all 11728
spec 125 51 1532
spec 11729 1 11730
spec 11728 0 11731
mp 662 11732 1532
mp 11694 11733 1532
mp 11725 11726 11734
intro 11735
dne 11736
intro 11737
intro 11738
gen 11739
mp 11713 1532 11740
mp 102 11741 3733
intro 11742
mp 11716 11721 11743
intro 11744
mp 11719 11720 11745
intro 11746
mp 11705 11706 11747
= 8 223
imp 11749 89
all 11750
imp 11751 89
imp 11752 701
imp 662 11753
all 11754
imp 906 89
imp 11755 11756
imp 11757 89
imp 11758 89
imp 662 11759
imp 11760 89
imp 11761 89
all 11762
imp 11763 89
* 5 168
= 341 11765
imp 11766 89
all 11767
imp 11768 89
* 17 246
= 59 11770
imp 11771 89
all 11772
imp 11773 89
imp 11677 11774
imp 662 11775
all 11776
= 113 11765
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
imp 11777 11782
imp 11783 89
imp 11784 89
imp 11769 11785
imp 11786 89
spec 11762 11345 1532
= 341 168
imp 11789 89
all 11790
imp 11791 89
spec 669 1 1532
spec 668 6 11793
mp 662 11794 1532
spec 445 5 1532
mp 11792 11795 11796
mp 11769 1532 11797
= 1 168
imp 11799 89
= 70 112
imp 11801 89
all 11802
imp 11803 89
= 70 148
imp 11805 89
all 11806
imp 11807 89
imp 11804 11808
spec 682 1 1532
spec 681 5 11810
spec 11809 168 11811
imp 742 369
imp 662 11813
spec 11814 1 1532
mp 662 11815 1532
spec 684 17 9387
spec 209 168 9385
mp 11677 11818 1532
mp 11800 11819 1532
mp 263 11817 11820
mp 697 11816 11821
mp 701 11812 11822
mp 11774 1532 11823
intro 11824
= 64 11765
spec 11772 5 1532
= 9510 11770
subst 1123 1 168 1532 9404
* 1 246
= 251 11830
spec 66 168 1532
spec 11831 5 11832
subst 11828 168 1 11829 11833
mp 11826 11827 11834
intro 11835
mp 11774 1532 11836
intro 11837
mp 11800 11825 11838
intro 11839
dne 11840
intro 11841
intro 11842
gen 11843
mp 11777 1532 11844
= 8 11765
imp 11846 89
all 11847
imp 11848 89
spec 1994 11345 2008
mp 121 11850 1532
spec 692 1 1532
spec 691 6 11852
mp 11792 11853 11796
mp 11849 11851 11854
mp 11781 11845 11855
intro 11856
mp 11784 11798 11857
intro 11858
mp 11787 11788 11859
intro 11860
intro 11861
mp 121 1532 1532
intro 11863
intro 11864
mp 706 1532 11865
intro 11866
dne 11867
mp 121 11862 11868
intro 11869
mp 704 1532 1532
intro 11871
intro 11872
mp 706 1532 11873
intro 11874
dne 11875
mp 704 11870 11876
intro 11877
mp 707 1532 1532
intro 11879
intro 11880
mp 709 1532 11881
intro 11882
dne 11883
mp 707 11878 11884
intro 11885
mp 709 1532 6145
intro 11887
dne 11888
mp 662 11886 11889
intro 11890
mp 710 11891 1532
mp 11764 1532 11892
intro 11893
gen 11894
mp 712 1532 11895
intro 11896
dne 11897
intro 11898
gen 11899
mp 11690 11748 11900
gen 11901
mp 715 11673 11902
intro 11903
+ 7557 1
= 11905 69
imp 11906 89
all 11907
imp 11908 89
= 25 7557
imp 11910 89
all 11911
imp 11912 89
= 113 8375
imp 11914 89
all 11915
imp 11916 89
+ 8375 1
= 11918 5
imp 11919 89
all 11920
imp 11921 89
imp 11922 121
imp 11917 11923
spec 7023 7554 7024
spec 11924 59 11925
= 5 7554
spec 3061 7554 3062
= 1 7557
refl 7554
law 11930
subst 11929 7554 5 7580 11931
mp 11927 11928 11932
mp 11913 11926 11933
= 11918 148
imp 11935 89
all 11936
imp 11937 89
imp 662 11938
imp 9198 11939
= 147 2620
imp 11941 89
all 11942
imp 11943 89
imp 108 11944
imp 3649 11945
all 11946
= 1995 112
imp 11948 89
all 11949
imp 11950 89
+ 2622 1
= 11952 148
imp 11953 89
all 11954
imp 11955 89
imp 108 11956
imp 11951 11957
all 11958
all 11959
spec 157 5 1532
spec 11960 5 11961
spec 11947 51 11962
spec 11940 1 11963
mp 6180 11964 6182
mp 662 11965 1532
mp 11909 11934 11966
intro 11967
gen 11968
gen 11969
mp 693 11904 11970
intro 11971
+ 3579 1
= 11973 10121
imp 11974 89
all 11975
imp 11976 89
= 3521 18
imp 11978 89
all 11979
imp 11980 89
imp 11981 1992
all 11982
spec 166 5 1532
spec 11983 1 11984
spec 164 51 11985
= 169 10121
imp 11987 89
all 11988
imp 11989 89
= 11973 168
imp 11991 89
all 11992
imp 11993 89
+ 3584 1
= 11995 246
imp 11996 89
all 11997
imp 11998 89
= 11995 5
imp 12000 89
all 12001
imp 12002 89
imp 3749 12003
imp 11999 12004
+ 3505 1
= 12006 17
imp 12007 89
all 12008
imp 12009 89
= 12006 5
imp 12011 89
all 12012
imp 12013 89
imp 108 12014
imp 12010 12015
all 12016
spec 125 10121 1532
spec 12017 6 12018
spec 12005 10146 12019
= 10121 6
imp 10124 12003
spec 110 10121 1532
spec 12022 6 12023
refl 6
law 12025
subst 11799 6 7719 10136 12026
subst 10124 7719 6 12027 10122
mp 12021 12024 12028
mp 11994 12020 12029
= 7 10121
imp 12031 89
all 12032
imp 12033 89
= 414 168
imp 12035 89
all 12036
imp 12037 89
imp 186 3749
imp 12038 12039
spec 6239 193 6240
spec 12040 10146 12041
mp 173 12042 1532
= 193 10146
spec 3758 10146 3759
subst 10149 10146 341 10148 10163
subst 3757 341 10146 12046 10165
mp 12044 12045 12047
mp 12034 12043 12048
mp 11990 12030 12049
mp 11977 11986 12050
intro 12051
gen 12052
gen 12053
mp 686 11972 12054
intro 12055
= 2574 727
imp 12057 89
all 12058
imp 12059 89
* 112 64
= 12061 69
spec 12058 64 1532
* 127 8192
= 12064 1
* 671 5
* 2620 17
= 12067 9510
refl 12066
law 12069
subst 12068 671 17 1532 12070
= 1 12067
spec 8888 1 8889
spec 8418 5 12073
subst 12072 12066 12061 12074 12070
subst 12065 12066 69 12071 12075
mp 12062 12063 12076
intro 12077
mp 12060 1532 12078
intro 12079
gen 12080
mp 674 1532 12081
intro 12082
dne 12083
intro 12084
gen 12085
gen 12086
gen 12087
mp 683 12056 12088
intro 12089
+ 9682 1
= 12091 69
imp 12092 89
all 12093
imp 12094 89
= 341 9682
imp 12096 89
all 12097
imp 12098 89
= 12091 5
imp 12100 89
all 12101
imp 12102 89
imp 12103 662
imp 12099 12104
spec 11729 9682 11730
spec 12105 59 12106
= 51 9682
= 51 1
imp 12109 662
spec 110 51 1532
spec 12110 9682 12111
= 1 9682
refl 9682
law 12114
subst 12113 9682 51 9697 12115
mp 12108 12112 12116
mp 12099 12107 12117
= 12091 148
imp 12119 89
all 12120
imp 12121 89
imp 662 12122
imp 844 12123
= 7080 2620
imp 12125 89
all 12126
imp 12127 89
imp 108 12128
imp 738 12129
all 12130
spec 7095 5 7096
spec 12131 51 12132
spec 12124 1 12133
mp 658 12134 1532
mp 662 12135 1532
mp 12095 12118 12136
intro 12137
intro 12138
gen 12139
gen 12140
mp 670 12090 12141
intro 12142
= 0 349
imp 12144 89
all 12145
imp 12146 89
imp 12147 89
imp 347 12148
imp 12149 89
imp 572 371
all 12151
= 0 384
imp 12153 89
all 12154
imp 12155 89
imp 12156 89
imp 382 12157
imp 12158 89
imp 12152 12159
imp 12152 89
= 0 398
imp 12162 89
all 12163
imp 12164 89
imp 12165 89
imp 397 12166
imp 12167 89
imp 12161 12168
imp 12169 89
imp 12160 12170
imp 12171 89
imp 6216 12172
imp 360 12173
all 12174
all 12175
imp 12150 89
imp 12176 12177
imp 12178 89
imp 12179 89
imp 12150 12180
imp 12181 89
imp 12182 89
all 12183
imp 12184 89
spec 651 0 1532
* 51 0
s 12187
= 341 12188
imp 12189 89
all 12190
imp 12191 89
* 1 12188
+ 12193 0
= 0 12194
imp 12195 89
all 12196
imp 12197 89
imp 12198 89
imp 12192 12199
imp 12200 89
* 168 0
s 12202
= 7 12203
imp 12204 89
all 12205
imp 12206 89
* 1 12203
+ 12208 5
= 0 12209
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
imp 12207 12214
imp 12215 89
* 376 0
s 12217
= 375 12218
imp 12219 89
all 12220
imp 12221 89
* 1 12218
+ 12223 6
= 0 12224
imp 12225 89
all 12226
imp 12227 89
imp 12228 89
imp 12222 12229
imp 12230 89
imp 1042 12231
= 7 12218
imp 12233 89
all 12234
imp 12235 89
+ 12223 5
= 0 12237
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
imp 12236 12242
imp 12243 89
imp 1043 12244
imp 12245 89
imp 12232 12246
imp 12247 89
imp 12216 12248
imp 360 12249
all 12250
all 12251
imp 12201 89
imp 12252 12253
imp 12254 89
imp 12255 89
imp 12201 12256
imp 12257 89
spec 12183 0 1532
+ 51 0
= 12260 12188
spec 12190 0 1532
= 12260 1
= 1 12188
= 12188 193
mul0 51
law 12266
refl 12188
law 12268
subst 12265 12187 0 12267 12269
subst 12264 12188 51 12270 12269
add0 51
law 12272
subst 12263 51 12188 12271 12273
mp 12261 12262 12274
intro 12275
mp 12192 1532 12276
* 0 12188
+ 12278 0
= 0 12279
spec 12196 0 1532
= 1 12279
= 12279 1
+ 0 0
add0 0
law 12285
= 12279 10151
= 12278 1
* 0 51
spec 49 51 1532
= 12278 48
refl 12278
law 12292
subst 12291 12188 51 12270 12293
subst 12288 12289 0 12290 12294
refl 12279
law 12296
subst 12287 12278 0 12295 12297
subst 12283 12284 0 12286 12298
subst 12282 12279 0 12299 12297
mp 12280 12281 12300
intro 12301
mp 12198 12277 12302
intro 12303
mp 12201 1532 12304
mp 12252 1532 6252
mp 12201 12306 12304
intro 12307
mp 12255 12305 12308
intro 12309
mp 12258 12259 12310
intro 12311
mp 12185 12186 12312
intro 12313
gen 12314
mp 654 12143 12315
intro 12316
imp 1120 104
imp 4092 12318
all 12319
all 12320
imp 623 12321
all 12322
imp 1361 1462
imp 12324 89
imp 12325 89
imp 356 12326
imp 12327 89
imp 12328 89
all 12329
imp 12330 89
imp 12331 89
all 12332
imp 12333 89
imp 1372 104
imp 12334 12335
all 12336
all 12337
ind 623
imp 1391 191
spec 440 17 1532
spec 12340 1 12341
mp 1372 12342 1532
subst 1123 1 0 12343 9404
spec 12340 5 12341
mp 12334 12345 1532
subst 3060 0 1 12344 12346
intro 12347
intro 12348
gen 12349
gen 12350
mp 12338 12339 12351
= 17 193
imp 4016 12353
imp 4095 3060
imp 12355 89
imp 12354 12356
imp 12357 89
imp 12358 89
imp 1643 12359
imp 12360 89
imp 12361 89
all 12362
imp 2399 89
imp 12364 89
imp 1954 12365
imp 12366 89
imp 12367 89
all 12368
imp 12369 89
imp 1617 12370
imp 480 577
all 12372
imp 12373 194
imp 12373 89
imp 12375 104
imp 12376 89
imp 12374 12377
imp 12378 89
imp 12379 89
imp 3128 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
imp 4108 12385
all 12386
spec 594 112 1532
spec 12387 17 12388
spec 12371 5 12389
mp 4092 12390 1532
imp 2394 12353
imp 2396 3060
imp 12393 89
imp 12392 12394
imp 12395 89
imp 12396 89
imp 1954 12397
imp 12398 89
imp 12399 89
all 12400
imp 2402 194
imp 2404 104
imp 12403 89
imp 12402 12404
imp 12405 89
imp 12406 89
imp 2043 12407
imp 12408 89
imp 12409 89
all 12410
imp 12411 89
imp 1702 12412
imp 475 1969
all 12414
all 12415
imp 12416 509
imp 12417 89
imp 12418 89
imp 356 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
all 12425
imp 12426 89
imp 524 2165
all 12428
all 12429
imp 12430 557
imp 12431 89
imp 12432 89
imp 356 12433
imp 12434 89
imp 12435 89
all 12436
imp 12437 89
imp 12438 89
all 12439
imp 12440 89
imp 529 577
all 12442
imp 12443 194
imp 12443 89
imp 12445 104
imp 12446 89
imp 12444 12447
imp 12448 89
imp 12449 89
imp 12441 12450
imp 12451 89
imp 12452 89
all 12453
imp 12454 89
imp 12427 12455
all 12456
spec 594 127 1532
spec 12457 112 12458
spec 12413 5 12459
mp 4005 12460 1532
= 112 17
mp 12393 1532 1532
intro 12463
intro 12464
mp 12395 1532 12465
intro 12466
dne 12467
mp 2396 12468 1532
subst 7372 17 1 12469 7379
= 2800 2018
imp 12471 89
all 12472
imp 12473 89
+ 2023 225
= 17 12475
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
imp 12474 12480
imp 12481 89
imp 12482 89
imp 2016 12483
imp 12484 89
imp 12485 89
imp 356 12486
imp 12487 89
imp 12488 89
all 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
imp 2043 3060
imp 12494 12495
= 414 2170
imp 12497 89
all 12498
imp 12499 89
+ 2175 112
= 17 12501
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
imp 12500 12506
imp 12507 89
imp 12508 89
imp 2168 12509
imp 12510 89
imp 12511 89
imp 356 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
all 12518
imp 12519 89
imp 12520 104
imp 2195 12521
all 12522
spec 12523 5 1532
spec 12496 1 12524
mp 3100 12525 1532
mp 1954 12526 1532
subst 3060 1 17 12470 12527
= 112 6
imp 2394 12529
= 112 5
imp 2396 12531
imp 12532 89
imp 12530 12533
mp 12532 1532 1532
intro 12535
intro 12536
mp 12534 1532 12537
intro 12538
dne 12539
mp 2396 12540 1532
subst 6679 5 17 12528 12541
mp 12462 1532 12542
intro 12543
mp 12392 1532 1532
intro 12545
intro 12546
mp 12395 1532 12547
intro 12548
dne 12549
mp 2394 12550 1532
subst 7372 17 193 12551 7379
= 168 193
subst 12553 5 1 12527 12026
subst 10120 193 17 12552 12554
mp 12530 1532 1532
intro 12556
intro 12557
mp 12534 1532 12558
intro 12559
dne 12560
mp 2394 12561 1532
subst 6679 6 17 12555 12562
mp 12462 1532 12563
intro 12564
mp 2396 12544 12565
intro 12566
dne 12567
intro 12568
mp 12396 1532 1532
intro 12570
intro 12571
mp 12398 1532 12572
intro 12573
dne 12574
mp 12396 12569 12575
intro 12576
mp 1954 1532 1532
intro 12578
intro 12579
mp 12398 1532 12580
intro 12581
dne 12582
mp 1954 12577 12583
intro 12584
mp 12399 12585 1532
mp 12462 1532 12586
intro 12587
gen 12588
mp 12401 12461 12589
intro 12590
dne 12591
intro 12592
mp 12358 1532 1532
intro 12594
intro 12595
mp 12360 1532 12596
intro 12597
dne 12598
mp 12358 12593 12599
intro 12600
mp 1643 1532 1532
intro 12602
intro 12603
mp 12360 1532 12604
intro 12605
dne 12606
mp 1643 12601 12607
intro 12608
mp 12361 12609 1532
mp 37 1532 12610
intro 12611
gen 12612
mp 12363 12391 12613
intro 12614
dne 12615
intro 12616
intro 12617
gen 12618
gen 12619
intro 12620
gen 12621
mp 12323 12352 12622
gen 12623
mp 625 12317 12624
intro 12625
imp 12363 89
= 112 193
imp 2394 12628
= 112 1
imp 2396 12630
imp 12631 89
imp 12629 12632
imp 12633 89
imp 12634 89
imp 1954 12635
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
s 10750
= 7 12641
imp 12642 89
all 12643
imp 12644 89
* 1 12641
+ 12646 5
= 112 12647
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
imp 12645 12652
imp 12653 89
imp 12654 89
all 12655
imp 4423 89
all 12657
imp 12658 89
all 12659
spec 468 5 1532
spec 12660 1 12661
spec 466 112 12662
= 127 193
imp 2402 12664
imp 2404 6679
imp 12666 89
imp 12665 12667
imp 12668 89
imp 12669 89
imp 2043 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
spec 12673 1 1532
= 127 349
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
imp 347 12681
imp 12682 89
= 470 285
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
imp 283 12688
imp 12689 89
= 470 384
imp 12691 89
all 12692
imp 12693 89
imp 12694 89
imp 382 12695
imp 12696 89
imp 1145 12697
= 470 398
imp 12699 89
all 12700
imp 12701 89
imp 12702 89
imp 397 12703
imp 12704 89
imp 1147 12705
imp 12706 89
imp 12698 12707
imp 12708 89
imp 12690 12709
imp 1203 12710
all 12711
all 12712
= 169 1208
imp 12714 89
all 12715
imp 12716 89
+ 1213 17
= 127 12718
imp 12719 89
all 12720
imp 12721 89
imp 12722 89
imp 12717 12723
imp 12724 89
imp 12725 89
imp 12713 12726
imp 12727 89
imp 12728 89
imp 12683 12729
imp 12730 89
imp 12731 89
all 12732
imp 12733 89
spec 1952 17 1532
= 341 4504
imp 12736 89
all 12737
imp 12738 89
+ 4509 0
= 112 12740
imp 12741 89
all 12742
imp 12743 89
imp 12744 89
imp 12739 12745
imp 12746 89
* 376 127
s 12748
= 375 12749
imp 12750 89
all 12751
imp 12752 89
* 1 12749
+ 12754 6
= 225 12755
imp 12756 89
all 12757
imp 12758 89
imp 12759 89
imp 12753 12760
imp 12761 89
imp 531 12762
= 7 12749
imp 12764 89
all 12765
imp 12766 89
+ 12754 5
= 225 12768
imp 12769 89
all 12770
imp 12771 89
imp 12772 89
imp 12767 12773
imp 12774 89
imp 533 12775
imp 12776 89
imp 12763 12777
imp 12778 89
imp 1015 12779
imp 524 12780
all 12781
all 12782
imp 12783 12655
imp 12784 89
imp 12785 89
imp 12747 12786
imp 12787 89
spec 12732 5 1532
mp 12747 1532 1532
= 414 1582
imp 12791 89
all 12792
imp 12793 89
* 1049 225
s 12795
= 375 12796
imp 12797 89
all 12798
imp 12799 89
* 1 12796
+ 12801 6
= 470 12802
imp 12803 89
all 12804
imp 12805 89
imp 12806 89
imp 12800 12807
imp 12808 89
imp 2449 12809
= 7 12796
imp 12811 89
all 12812
imp 12813 89
+ 12801 5
= 470 12815
imp 12816 89
all 12817
imp 12818 89
imp 12819 89
imp 12814 12820
imp 12821 89
imp 2451 12822
imp 12823 89
imp 12810 12824
imp 12825 89
imp 5521 12826
imp 12794 12827
* 376 470
s 12829
= 375 12830
imp 12831 89
all 12832
imp 12833 89
* 1 12830
+ 12835 6
= 361 12836
imp 12837 89
all 12838
imp 12839 89
imp 12840 89
imp 12834 12841
imp 12842 89
imp 1664 12843
= 7 12830
imp 12845 89
all 12846
imp 12847 89
+ 12835 5
= 361 12849
imp 12850 89
all 12851
imp 12852 89
imp 12853 89
imp 12848 12854
imp 12855 89
imp 1666 12856
imp 12857 89
imp 12844 12858
imp 12859 89
imp 873 12860
imp 1658 12861
all 12862
spec 12863 5 1532
spec 12828 1 12864
imp 5760 3749
imp 6024 12866
spec 6239 470 6240
spec 12867 471 12868
mp 524 12869 1532
spec 102 470 1532
mp 2148 12870 12871
mp 1089 12865 12872
mp 1015 12873 1532
intro 12874
intro 12875
gen 12876
gen 12877
mp 12783 1532 12878
mp 12654 12879 1532
intro 12880
mp 12785 12790 12881
intro 12882
mp 12788 12789 12883
intro 12884
mp 12734 12735 12885
intro 12886
mp 1954 1532 12887
* 1093 17
s 12889
= 375 12890
imp 12891 89
all 12892
imp 12893 89
* 1 12890
+ 12895 6
= 112 12896
imp 12897 89
all 12898
imp 12899 89
imp 12900 89
imp 12894 12901
imp 12902 89
= 224 12890
imp 12904 89
all 12905
imp 12906 89
+ 12895 127
= 112 12908
imp 12909 89
all 12910
imp 12911 89
imp 12912 89
imp 12907 12913
imp 12914 89
* 1590 112
s 12916
= 2800 12917
imp 12918 89
all 12919
imp 12920 89
* 1 12917
+ 12922 225
= 127 12923
imp 12924 89
all 12925
imp 12926 89
imp 12927 89
imp 12921 12928
imp 12929 89
= 7 12917
imp 12931 89
all 12932
imp 12933 89
+ 12922 5
= 127 12935
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
imp 12934 12940
imp 12941 89
imp 12942 6679
imp 12930 12943
* 1675 127
s 12945
= 169 12946
imp 12947 89
all 12948
imp 12949 89
* 1 12946
+ 12951 17
= 225 12952
imp 12953 89
all 12954
imp 12955 89
imp 12956 89
imp 12950 12957
imp 12958 89
= 7 12946
imp 12960 89
all 12961
imp 12962 89
+ 12951 5
= 225 12964
imp 12965 89
all 12966
imp 12967 89
imp 12968 89
imp 12963 12969
imp 12970 89
imp 12971 104
imp 12959 12972
all 12973
imp 5521 104
imp 5509 12975
all 12976
all 12977
= 361 314
imp 12979 89
all 12980
imp 12981 89
imp 12982 89
imp 312 12983
imp 12984 89
= 361 326
imp 12986 89
all 12987
imp 12988 89
imp 12989 89
imp 325 12990
imp 12991 89
imp 12992 104
imp 12985 12993
all 12994
all 12995
all 12996
spec 339 17 1532
spec 12997 5 12998
spec 12978 223 12999
spec 12974 112 13000
spec 12944 193 13001
mp 12915 13002 1532
imp 2394 12903
= 7 12890
imp 13005 89
all 13006
imp 13007 89
+ 12895 5
= 112 13009
imp 13010 89
all 13011
imp 13012 89
imp 13013 89
imp 13008 13014
imp 13015 89
imp 2396 13016
imp 13017 89
imp 13004 13018
= 2800 226
imp 13020 89
all 13021
imp 13022 89
= 5300 471
imp 13024 89
all 13025
imp 13026 89
* 471 112
s 13028
= 7 13029
imp 13030 89
all 13031
imp 13032 89
* 1 13029
+ 13034 5
= 127 13035
imp 13036 89
all 13037
imp 13038 89
imp 13039 89
imp 13033 13040
imp 13041 89
= 375 12917
imp 13043 89
all 13044
imp 13045 89
+ 12922 6
= 127 13047
imp 13048 89
all 13049
imp 13050 89
imp 13051 89
imp 13046 13052
imp 13053 89
imp 2402 13054
imp 2404 12942
imp 13056 89
imp 13055 13057
imp 13058 89
imp 13042 13059
imp 13027 13060
imp 1089 12780
all 13062
spec 13063 127 1532
spec 13061 1 13064
spec 92 223 1532
mp 13023 13065 13066
mp 12654 13067 1532
mp 13004 1532 1532
intro 13069
intro 13070
mp 13019 13068 13071
intro 13072
dne 13073
mp 2394 13074 1532
mp 12903 13003 13075
intro 13076
mp 12629 1532 13077
spec 12944 1 13001
mp 12915 13079 1532
mp 13017 1532 1532
intro 13081
intro 13082
mp 13019 13068 13083
intro 13084
dne 13085
mp 2396 13086 1532
mp 13016 13080 13087
intro 13088
mp 12631 13078 13089
intro 13090
mp 12634 12888 13091
intro 13092
mp 12637 12676 13093
intro 13094
mp 12675 1532 13095
intro 13096
gen 13097
mp 12656 12663 13098
intro 13099
dne 13100
intro 13101
mp 508 1532 1532
intro 13103
intro 13104
mp 510 1532 13105
intro 13106
dne 13107
mp 508 13102 13108
intro 13109
mp 492 1532 1532
intro 13111
intro 13112
mp 510 1532 13113
intro 13114
dne 13115
mp 492 13110 13116
intro 13117
mp 511 1532 1532
intro 13119
intro 13120
mp 513 1532 13121
intro 13122
dne 13123
mp 511 13118 13124
intro 13125
mp 513 1532 5254
intro 13127
dne 13128
mp 356 13126 13129
intro 13130
mp 514 13131 1532
mp 12640 1532 13132
intro 13133
gen 13134
mp 516 1532 13135
intro 13136
dne 13137
mp 12627 1532 13138
intro 13139
gen 13140
mp 519 1532 13141
intro 13142
dne 13143
intro 13144
gen 13145
gen 13146
gen 13147
mp 595 12626 13148
intro 13149
imp 301 89
all 13151
+ 821 5
= 13153 17
imp 13154 89
all 13155
imp 13156 89
imp 13157 89
imp 325 13158
imp 13159 89
imp 13160 89
all 13161
imp 13162 89
* 193 5
spec 457 13164 1532
spec 13163 17 13165
imp 333 89
all 13167
imp 13168 89
spec 13167 1 1532
= 13153 225
imp 13171 89
all 13172
imp 13173 89
imp 13174 89
imp 325 13175
imp 13176 89
imp 13177 333
* 751 1
+ 13179 5
= 13180 470
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
imp 4282 13185
imp 13186 89
imp 13187 4291
all 13188
= 294 361
imp 13190 89
all 13191
imp 13192 89
imp 13193 89
imp 283 13194
imp 13195 89
= 361 285
imp 13197 89
all 13198
imp 13199 89
imp 13200 89
imp 283 13201
imp 13202 89
imp 13196 13203
all 13204
all 13205
spec 462 112 1532
spec 13206 17 13207
spec 13189 5 13208
spec 13178 1 13209
mp 301 13210 1532
mp 292 13170 13211
intro 13212
mp 13169 1532 13213
intro 13214
gen 13215
mp 13152 13166 13216
intro 13217
dne 13218
gen 13219
gen 13220
gen 13221
mp 469 13150 13222
intro 13223
mp 283 1532 1532
intro 13225
intro 13226
mp 300 1532 13227
intro 13228
dne 13229
mp 283 1532 13230
mp 298 1532 1532
intro 13232
intro 13233
mp 300 1532 13234
intro 13235
dne 13236
spec 316 1 1532
= 225 1
+ 6963 17
= 13240 42
= 821 313
spec 66 279 1532
spec 13242 1 13243
refl 294
law 13245
subst 13241 293 284 13244 13246
= 1 13240
subst 13248 294 127 1532 13246
subst 13239 294 285 13247 13249
mp 286 13238 13250
intro 13251
mp 318 1532 13252
intro 13253
gen 13254
mp 297 13237 13255
intro 13256
dne 13257
mp 289 13231 13258
intro 13259
intro 13260
gen 13261
gen 13262
gen 13263
gen 13264
mp 463 13224 13265
intro 13266
= 264 168
imp 13268 89
all 13269
imp 13270 89
imp 13271 89
imp 263 13272
imp 13273 89
imp 13274 89
all 13275
imp 13276 89
imp 456 13277
all 13278
= 7 168
imp 13280 89
all 13281
imp 13282 89
+ 10882 5
= 13284 0
imp 13285 89
all 13286
imp 13287 89
imp 13288 89
imp 13283 13289
imp 13290 89
imp 13291 89
all 13292
imp 13293 89
ind 456
+ 58 0
= 13296 0
imp 13297 89
all 13298
imp 13299 89
imp 13300 89
imp 445 13301
imp 13302 89
spec 13292 0 1532
* 193 0
+ 13305 0
= 13306 0
spec 13298 0 1532
* 6 0
+ 13309 0
= 13310 1
mul0 193
law 13312
add0 13305
law 13314
subst 13311 13305 0 13313 13315
mp 13307 13308 13316
intro 13317
mp 13300 11721 13318
intro 13319
mp 13303 13304 13320
intro 13321
mp 13294 13295 13322
+ 234 5
= 13324 246
imp 13325 89
all 13326
imp 13327 89
imp 13328 89
imp 9176 13329
imp 13330 89
imp 13331 89
all 13332
imp 13333 89
mp 450 1532 1532
intro 13335
intro 13336
mp 452 1532 13337
intro 13338
dne 13339
+ 10293 5
= 13341 223
imp 13342 89
all 13343
imp 13344 89
imp 13345 89
imp 9263 13346
imp 13347 89
imp 13348 89
all 13349
imp 13350 89
= 6 246
imp 13352 89
= 4543 223
imp 13354 89
all 13355
imp 13356 89
+ 234 168
= 13358 246
imp 13359 89
all 13360
imp 13361 89
imp 13362 89
imp 13357 13363
imp 13364 89
spec 13349 6 1532
imp 10120 89
= 1050 5
imp 13368 89
all 13369
imp 13370 89
imp 13367 13371
imp 3749 13372
spec 210 6 1532
spec 13373 246 13374
mp 6188 13375 1532
mp 13353 13376 1532
mp 13357 1532 13377
+ 251 6
= 13379 168
spec 13360 1 1532
+ 231 168
= 13382 1
s 264
+ 231 17
s 13385
= 13386 193
refl 13384
law 13388
subst 13387 264 17 1532 13389
addS 251 5
law 13391
subst 13383 13384 168 13390 13392
mp 13380 13381 13393
intro 13394
mp 13362 13378 13395
intro 13396
mp 13365 13366 13397
intro 13398
mp 13351 1532 13399
intro 13400
+ 234 0
= 13402 246
imp 13403 89
all 13404
imp 13405 89
imp 13406 89
imp 7069 13407
imp 13408 89
spec 13349 0 1532
spec 445 112 1532
mp 7069 1532 13411
* 246 193
+ 13413 0
= 13414 168
spec 13404 193 1532
* 223 6
+ 13417 0
= 13418 1
+ 251 246
+ 231 223
= 13421 1
+ 64 1
+ 64 168
= 13423 13424
= 1 223
subst 11799 6 246 1532 12026
refl 246
law 13428
subst 13426 246 6 13427 13429
+ 58 6
refl 13431
law 13432
subst 13425 6 246 13430 13433
subst 13422 13379 168 13393 13434
mulS 246 1
law 13436
add0 13413
law 13438
subst 13419 13413 13420 13437 13439
subst 13419 13420 168 13435 13440
mp 13415 13416 13441
intro 13442
mp 13406 13412 13443
intro 13444
mp 13409 13410 13445
intro 13446
mp 13351 1532 13447
intro 13448
mp 13353 13401 13449
intro 13450
dne 13451
mp 13351 1532 13452
intro 13453
gen 13454
mp 449 13340 13455
intro 13456
dne 13457
intro 13458
mp 263 1532 1532
intro 13460
intro 13461
mp 452 1532 13462
intro 13463
dne 13464
mp 263 13459 13465
mp 13334 1532 13466
intro 13467
gen 13468
mp 455 1532 13469
intro 13470
dne 13471
intro 13472
gen 13473
mp 13279 13323 13474
gen 13475
mp 458 13267 13476
intro 13477
imp 97 445
spec 175 0 1532
spec 13479 1 13480
mp 97 13481 1540
gen 13482
mp 446 13478 13483
intro 13484
= 5 0
= 17 0
= 224 4504
imp 13488 89
all 13489
imp 13490 89
+ 4509 127
= 112 13492
imp 13493 89
all 13494
imp 13495 89
imp 13496 89
imp 13491 13497
imp 13498 89
imp 4517 12630
imp 13499 13500
= 169 4466
imp 13502 89
all 13503
imp 13504 89
+ 4471 17
= 127 13506
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
imp 13505 13511
imp 13512 89
= 7 4466
imp 13514 89
all 13515
imp 13516 89
+ 4471 5
= 127 13518
imp 13519 89
all 13520
imp 13521 89
imp 13522 89
imp 13517 13523
imp 13524 89
imp 13525 104
imp 13513 13526
all 13527
= 470 314
imp 13529 89
all 13530
imp 13531 89
imp 13532 89
imp 312 13533
imp 13534 89
= 470 326
imp 13536 89
all 13537
imp 13538 89
imp 13539 89
imp 325 13540
imp 13541 89
imp 13542 104
imp 13535 13543
all 13544
all 13545
all 13546
spec 339 5 1532
spec 13547 1 13548
spec 337 0 13549
spec 13528 17 13550
spec 13501 0 13551
mp 426 13552 1532
mp 356 13553 1532
intro 13554
mp 426 1532 1532
intro 13556
intro 13557
mp 428 1532 13558
intro 13559
dne 13560
mp 426 13555 13561
intro 13562
mp 413 1532 1532
intro 13564
intro 13565
mp 428 1532 13566
intro 13567
dne 13568
mp 413 13563 13569
intro 13570
mp 429 1532 1532
intro 13572
intro 13573
mp 431 1532 13574
intro 13575
dne 13576
mp 429 13571 13577
intro 13578
mp 431 1532 5254
intro 13580
dne 13581
mp 356 13579 13582
intro 13583
mp 432 13584 1532
mp 13487 1532 13585
intro 13586
gen 13587
mp 434 1532 13588
intro 13589
dne 13590
mp 13486 1532 13591
intro 13592
gen 13593
mp 437 1532 13594
intro 13595
dne 13596
intro 13597
gen 13598
gen 13599
mp 441 13485 13600
intro 13601
+ 821 17
= 13603 225
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
imp 312 13608
imp 13609 89
+ 7121 112
= 13611 470
imp 13612 89
all 13613
imp 13614 89
imp 13615 89
imp 6944 13616
imp 13617 89
= 7 6296
imp 13619 89
all 13620
imp 13621 89
+ 7121 5
= 13623 470
imp 13624 89
all 13625
imp 13626 89
imp 13627 89
imp 13622 13628
imp 13629 89
imp 13630 3060
imp 13618 13631
+ 7133 17
= 13633 361
imp 13634 89
all 13635
imp 13636 89
imp 13637 89
imp 6331 13638
imp 13639 89
= 7 6327
imp 13641 89
all 13642
imp 13643 89
+ 7133 5
= 13645 361
imp 13646 89
all 13647
imp 13648 89
imp 13649 89
imp 13644 13650
imp 13651 89
imp 13652 104
imp 13640 13653
all 13654
= 252 476
imp 13656 89
all 13657
imp 13658 89
imp 13659 89
imp 250 13660
imp 13661 89
= 264 476
imp 13663 89
all 13664
imp 13665 89
imp 13666 89
imp 263 13667
imp 13668 89
imp 13669 104
imp 13662 13670
all 13671
all 13672
spec 276 127 1532
spec 13673 278 13674
spec 13655 5 13675
spec 13632 1 13676
+ 6301 5
= 470 13678
imp 13679 89
all 13680
imp 13681 89
imp 13682 89
imp 13622 13683
imp 13684 89
imp 13685 13630
+ 7155 5
= 13687 361
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
imp 864 13692
imp 13693 89
imp 873 13694
all 13695
= 476 285
imp 13697 89
all 13698
imp 13699 89
imp 13700 89
imp 283 13701
imp 13702 89
= 294 476
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
imp 283 13708
imp 13709 89
imp 13703 13710
all 13711
all 13712
spec 305 127 1532
spec 13713 112 13714
spec 13696 17 13715
spec 13686 5 13716
mp 321 13717 1532
mp 13610 13677 13718
spec 13686 1 13716
mp 333 13720 1532
mp 13177 13719 13721
intro 13722
intro 13723
gen 13724
gen 13725
gen 13726
gen 13727
gen 13728
mp 340 13602 13729
intro 13730
mp 291 1532 13227
intro 13732
dne 13733
mp 283 1532 13734
spec 13605 1 1532
= 13240 1
subst 13737 285 127 6881 13247
mp 295 13736 13738
intro 13739
mp 13607 1532 13740
intro 13741
gen 13742
mp 288 6871 13743
intro 13744
dne 13745
mp 298 13735 13746
intro 13747
intro 13748
gen 13749
gen 13750
gen 13751
gen 13752
mp 306 13731 13753
intro 13754
imp 236 89
all 13756
= 232 13385
= 3809 3580
= 127 112
imp 13759 13760
= 3510 13
= 225 5
imp 13762 13763
all 13764
spec 46 112 1532
spec 13765 17 13766
spec 13761 231 13767
+ 10750 127
= 13769 1
= 470 1
+ 10293 112
+ 10750 112
= 13772 13773
imp 697 3060
imp 121 13775
spec 214 5 1532
spec 13776 1 13777
= 414 226
imp 13779 89
all 13780
imp 13781 89
= 224 471
imp 13783 89
all 13784
imp 13785 89
+ 542 112
= 13787 470
+ 10293 127
= 13789 470
imp 13790 204
imp 13788 13791
imp 13786 13792
= 2800 1085
imp 13794 89
all 13795
imp 13796 89
+ 1207 127
= 13798 361
* 471 1
+ 13800 225
= 13801 361
imp 13802 204
imp 13799 13803
imp 13797 13804
all 13805
= 5300 1582
imp 13807 89
all 13808
imp 13809 89
+ 1803 225
= 13811 476
* 1085 1
+ 13813 17
= 13814 476
imp 13815 204
imp 13812 13816
imp 13810 13817
all 13818
all 13819
= 224 1654
imp 13821 89
all 13822
imp 13823 89
+ 2017 112
= 13825 525
* 1582 1
+ 13827 17
= 13828 525
imp 13829 204
imp 13826 13830
imp 13824 13831
all 13832
all 13833
all 13834
= 232 1139
= 235 1139
imp 13837 204
imp 13836 13838
imp 230 13839
all 13840
all 13841
all 13842
all 13843
spec 244 225 1532
spec 13844 127 13845
spec 13835 17 13846
spec 13820 112 13847
spec 13806 1 13848
spec 13793 5 13849
mp 13782 13850 1532
mp 236 13851 1532
mp 233 13852 1532
mp 108 13778 13853
= 2800 471
imp 13855 89
all 13856
imp 13857 89
= 13769 470
= 13772 470
imp 13860 697
imp 13859 13861
imp 13858 13862
= 5300 1085
imp 13864 89
all 13865
imp 13866 89
+ 1207 225
= 13868 361
+ 13800 127
= 13870 361
imp 13871 204
imp 13869 13872
imp 13867 13873
all 13874
= 4991 1582
imp 13876 89
all 13877
imp 13878 89
+ 1803 470
= 13880 476
imp 13881 13816
imp 13879 13882
all 13883
all 13884
spec 13835 112 13846
spec 13885 17 13886
spec 13875 5 13887
spec 13863 1 13888
mp 230 13889 1532
mp 233 13890 1532
mp 236 13891 1532
mp 204 13854 13892
subst 1705 5 1 13893 1926
subst 1123 1 5 13894 9404
refl 13385
law 13896
subst 13774 5 1 13895 13897
= 1 13787
refl 235
law 13900
subst 13899 235 225 1532 13901
subst 13771 235 13385 13898 13902
subst 13770 225 13385 13903 1532
mp 13758 13768 13904
mp 12462 1532 13905
intro 13906
gen 13907
mp 13757 1532 13908
intro 13909
dne 13910
mp 37 1532 13911
intro 13912
gen 13913
mp 255 1532 13914
intro 13915
dne 13916
intro 13917
mp 268 1532 1532
intro 13919
intro 13920
mp 270 1532 13921
intro 13922
dne 13923
mp 268 13918 13924
intro 13925
mp 270 1532 13462
intro 13927
dne 13928
mp 263 13926 13929
intro 13930
mp 271 13931 1532
intro 13932
mp 256 1532 1532
intro 13934
intro 13935
mp 258 1532 13936
intro 13937
dne 13938
mp 256 13933 13939
intro 13940
mp 250 1532 1532
intro 13942
intro 13943
mp 258 1532 13944
intro 13945
dne 13946
mp 250 13941 13947
intro 13948
mp 259 13949 1532
intro 13950
intro 13951
gen 13952
gen 13953
gen 13954
gen 13955
mp 277 13755 13956
intro 13957
s 13769
+ 13959 1
= 13960 13769
imp 13961 89
all 13962
imp 13963 89
spec 181 232 1532
+ 13787 1
= 13966 13769
imp 13967 89
all 13968
imp 13969 89
= 13960 13787
imp 13971 89
all 13972
imp 13973 89
+ 13028 225
s 13975
+ 13976 1
* 471 17
+ 13978 127
= 13977 13979
imp 13980 89
all 13981
imp 13982 89
+ 13979 1
= 13984 5
imp 13985 89
all 13986
imp 13987 89
= 13977 5
imp 13989 89
all 13990
imp 13991 89
imp 13988 13992
imp 13983 13993
* 1085 127
+ 13995 470
s 13996
+ 13997 1
= 13998 17
imp 13999 89
all 14000
imp 14001 89
= 13998 5
imp 14003 89
all 14004
imp 14005 89
imp 108 14006
imp 14002 14007
all 14008
s 232
spec 125 14010 1532
spec 14009 235 14011
spec 13994 232 14012
+ 10750 226
+ 14014 1
= 14015 13787
imp 14016 89
all 14017
imp 14018 89
= 13960 14014
imp 14020 89
all 14021
imp 14022 89
+ 13028 471
= 13977 14024
imp 14025 89
all 14026
imp 14027 89
+ 14024 1
= 14029 5
imp 14030 89
all 14031
imp 14032 89
imp 14033 13992
imp 14028 14034
spec 14009 13421 14011
spec 14035 235 14036
+ 10750 223
+ 14038 1
= 14039 14014
imp 14040 89
all 14041
imp 14042 89
= 13960 14038
imp 14044 89
all 14045
imp 14046 89
+ 13028 226
= 13977 14048
imp 14049 89
all 14050
imp 14051 89
+ 14048 1
= 14053 5
imp 14054 89
all 14055
imp 14056 89
imp 14057 13992
imp 14052 14058
+ 231 246
spec 14009 14060 14011
spec 14059 13421 14061
= 14010 14060
= 13959 1
imp 14064 13992
spec 110 14010 1532
spec 14065 14060 14066
= 1 14038
addS 231 112
law 14069
refl 14060
law 14071
subst 14068 14060 14010 14070 14072
mp 14063 14067 14073
mp 14047 14062 14074
+ 10750 1
= 14076 10750
imp 14077 89
all 14078
imp 14079 89
+ 13028 1
= 14081 13028
imp 14082 89
all 14083
imp 14084 89
= 2800 5
imp 14086 89
all 14087
imp 14088 89
+ 13028 5
= 14053 14090
imp 14091 89
all 14092
imp 14093 89
imp 14089 14094
imp 14085 14095
+ 13995 1
= 14097 13995
imp 14098 89
all 14099
imp 14100 89
+ 13995 17
+ 14102 1
+ 13995 5
= 14103 14104
imp 14105 89
all 14106
imp 14107 89
imp 108 14108
imp 14101 14109
all 14110
+ 5105 1
= 14112 112
imp 14113 89
all 14114
imp 14115 89
+ 5105 17
+ 14117 1
= 14118 135
imp 14119 89
all 14120
imp 14121 89
imp 108 14122
imp 14116 14123
all 14124
all 14125
spec 144 231 1532
spec 14126 231 14127
spec 14111 246 14128
spec 14096 223 14129
spec 92 231 1532
mp 14080 14130 14131
mp 230 14132 1532
mp 14043 14075 14133
mp 14023 14037 14134
+ 542 1
= 14136 13787
imp 14137 89
all 14138
imp 14139 89
= 14015 542
imp 14141 89
all 14142
imp 14143 89
= 14029 13978
imp 14145 89
all 14146
imp 14147 89
+ 13978 1
= 14149 5
imp 14150 89
all 14151
imp 14152 89
imp 14153 14033
imp 14148 14154
+ 13995 1085
+ 14156 1
= 14157 17
imp 14158 89
all 14159
imp 14160 89
= 14157 5
imp 14162 89
all 14163
imp 14164 89
imp 108 14165
imp 14161 14166
all 14167
spec 125 13421 1532
spec 14168 234 14169
spec 14155 235 14170
* 226 168
+ 14172 1
= 14173 542
imp 14174 89
all 14175
imp 14176 89
= 14015 14172
imp 14178 89
all 14179
imp 14180 89
* 471 246
= 14029 14182
imp 14183 89
all 14184
imp 14185 89
+ 14182 1
= 14187 5
imp 14188 89
all 14189
imp 14190 89
imp 14191 14033
imp 14186 14192
spec 14168 13417 14169
spec 14193 234 14194
= 13421 13417
= 14014 1
imp 14197 14033
spec 110 13421 1532
spec 14198 13417 14199
= 1 14172
mulS 223 5
law 14202
refl 13417
law 14204
subst 14201 13417 13421 14203 14205
mp 14196 14200 14206
mp 14181 14195 14207
= 14187 1207
imp 14209 89
all 14210
imp 14211 89
imp 3749 14212
imp 13027 14213
= 4991 1085
imp 14215 89
all 14216
imp 14217 89
* 1085 17
+ 14219 1
= 14220 1803
imp 14221 89
all 14222
imp 14223 89
imp 108 14224
imp 14218 14225
all 14226
= 5004 112
imp 14228 89
all 14229
imp 14230 89
* 1582 17
+ 14232 1
= 14233 148
imp 14234 89
all 14235
imp 14236 89
imp 108 14237
imp 14231 14238
all 14239
all 14240
spec 157 223 1532
spec 14241 223 14242
spec 14227 6 14243
spec 14214 1 14244
mp 13023 14245 13066
mp 186 14246 1532
mp 14177 14208 14247
mp 14144 14171 14248
= 235 235
spec 14138 17 1532
mp 14250 14251 13901
intro 14252
mp 14140 14249 14253
mp 14019 14135 14254
mp 13974 14013 14255
= 235 232
= 13787 1
imp 14258 13988
spec 110 235 1532
spec 14259 232 14260
= 1 13769
refl 232
law 14263
subst 14262 232 225 1532 14264
subst 14258 225 232 14265 1532
mp 14257 14261 14266
mp 13970 14256 14267
mp 13964 13965 14268
intro 14269
imp 204 89
spec 221 1 1532
spec 220 5 14272
mp 14271 14273 1532
mp 186 14270 14274
intro 14275
dne 14276
intro 14277
intro 14278
intro 14279
gen 14280
gen 14281
gen 14282
gen 14283
gen 14284
gen 14285
mp 245 13958 14286
intro 14287
imp 1123 89
spec 209 5 9385
imp 705 697
spec 206 5 1532
spec 14291 1 14292
mp 200 14293 1532
mp 204 14290 14294
subst 1123 1 5 1532 9404
mp 104 3063 14296
mp 108 1532 14297
intro 14298
mp 14289 14295 14299
intro 14300
gen 14301
gen 14302
mp 222 14288 14303
intro 14304
spec 6239 1 6240
spec 3751 5 14306
spec 4888 1 4889
mp 108 14308 1532
mp 187 14309 1532
mp 186 14307 14310
mp 204 14311 1532
mp 6225 6226 14312
intro 14313
dne 14314
intro 14315
intro 14316
gen 14317
gen 14318
mp 215 14305 14319
intro 14320
mp 192 11660 1532
= 224 112
imp 14323 89
all 14324
imp 14325 89
spec 14324 1 1532
+ 223 5
= 14328 1
= 1 133
refl 135
law 14331
subst 14330 135 17 1532 14332
subst 7372 17 135 14333 7379
= 14328 128
+ 51 3580
+ 112 193
+ 127 6
= 1 14338
= 14338 1
+ 127 7719
= 14341 1
+ 51 3520
= 14343 341
spec 3810 1 3811
refl 3496
law 14346
subst 14344 113 3580 14345 14347
spec 3818 1 3824
subst 14342 3496 14336 14348 14349
= 14338 128
refl 14337
law 14352
subst 14351 193 341 10165 14353
subst 14340 3495 14336 14350 14354
subst 14339 14337 14336 14355 14353
+ 3557 1
+ 3493 5
= 14358 1
+ 3493 1
= 14360 3817
spec 9557 112 9558
spec 14361 1 14362
subst 14359 3496 14336 14348 14363
= 14328 13
refl 414
law 14366
subst 14365 246 3557 8549 14367
subst 14329 14357 14336 14364 14368
subst 14329 14336 14337 14356 14369
subst 14335 193 5 10899 14370
subst 14329 135 17 14334 14371
mp 2385 14327 14372
intro 14373
mp 14326 1532 14374
intro 14375
gen 14376
mp 196 14322 14377
intro 14378
dne 14379
mp 2388 1532 14380
intro 14381
= 112 113
= 1 3588
refl 3049
law 14385
subst 14384 3049 17 3166 14386
subst 14383 0 1 11666 14387
subst 12630 25 5 1532 14388
mp 37 1532 14389
intro 14390
dne 14391
mp 2388 1532 14392
intro 14393
mp 192 14382 14394
intro 14395
dne 14396
mp 2388 1532 14397
intro 14398
gen 14399
mp 107 1532 14400
intro 14401
dne 14402
intro 14403
intro 14404
gen 14405
gen 14406
mp 211 14321 14407
intro 14408
imp 186 89
= 8 168
imp 14411 89
all 14412
imp 14413 89
imp 14410 14414
all 14415
imp 206 14416
all 14417
imp 97 89
imp 14419 11694
all 14420
ind 206
mp 97 1532 1540
intro 14423
dne 14424
intro 14425
gen 14426
mp 14421 14422 14427
= 25 246
imp 14429 89
all 14430
imp 14431 89
spec 174 17 3790
imp 11756 742
spec 14434 1 1532
mp 121 2524 1532
subst 2392 193 5 10899 14436
mp 2388 1532 14437
intro 14438
mp 705 14435 14439
mp 697 14433 14440
subst 11752 193 5 10899 14441
mp 14432 1532 14442
intro 14443
gen 14444
mp 196 14322 14445
intro 14446
dne 14447
mp 14414 1532 14448
intro 14449
spec 97 6 1532
subst 11677 0 1 11666 14451
mp 14414 1532 14452
intro 14453
mp 192 14450 14454
intro 14455
dne 14456
intro 14457
gen 14458
intro 14459
gen 14460
mp 14418 14428 14461
mp 207 14409 14462
intro 14463
= 193 0
imp 14465 89
= 6 193
imp 14467 89
all 14468
imp 14469 89
imp 14466 14470
imp 198 14471
all 14472
= 0 0
imp 14474 89
= 0 193
imp 14476 89
all 14477
imp 14478 89
imp 14475 14479
ind 198
refl 0
law 14482
mp 14474 1532 14483
intro 14484
dne 14485
intro 14486
mp 14480 14481 14487
spec 14468 1 1532
mp 3756 14489 3762
intro 14490
intro 14491
intro 14492
gen 14493
mp 14473 14488 14494
mp 199 14464 14495
intro 14496
mp 186 14307 1532
spec 109 5 3173
subst 1705 5 1 1532 1926
mp 1123 14499 14500
mp 204 14498 14501
mp 6225 6226 14502
intro 14503
intro 14504
gen 14505
gen 14506
mp 190 14497 14507
intro 14508
nz 1
law 14510
+ 5 193
= 14512 3171
+ 1 6
= 14514 10151
= 6 0
imp 14515 14516
+ 1 168
= 14518 13
= 168 5
imp 14519 14520
all 14521
spec 46 193 1532
spec 14522 0 14523
spec 14517 5 14524
+ 17 6
= 14526 1
subst 10105 5 3171 3180 1532
+ 17 7719
= 14529 1
+ 17 341
= 14531 10114
spec 7804 51 7805
spec 14532 1 14533
subst 14530 9015 10102 10112 14534
= 14526 25
refl 14512
law 14537
subst 14536 193 341 10165 14538
subst 14527 9014 10102 14535 14539
subst 14527 10102 7 10141 14540
subst 14527 7 3171 14528 14541
mp 14513 14525 14542
mp 14465 14511 14543
mp 89 1532 14544
intro 14545
gen 14546
mp 179 1532 14547
intro 14548
dne 14549
intro 14550
gen 14551
mp 182 14509 14552
intro 14553
spec 12036 1 1532
+ 246 5
= 14556 193
= 1 135
refl 25
law 14559
subst 14558 25 5 1532 14560
subst 1705 5 25 14561 1926
= 14556 1
+ 51 42
s 25
s 135
= 1 14566
= 14566 1
+ 42 51
+ 5 112
+ 14570 51
= 14571 1
+ 1 3555
spec 9016 17 9018
+ 1 3579
+ 5 3584
= 14576 8
refl 14575
law 14578
subst 14577 3579 3555 3583 14579
+ 14570 1
= 14581 7802
spec 22 17 7503
spec 14582 51 14583
subst 14572 14575 14573 14580 14584
subst 14572 14573 14564 14574 14585
s 42
= 1 14571
+ 42 0
s 14589
+ 14570 0
s 14591
= 14592 193
add0 42
law 14594
refl 14590
law 14596
subst 14593 14589 42 14595 14597
addS 42 0
law 14599
subst 14572 14590 14587 14598 14600
refl 14569
law 14602
subst 14588 14569 14587 14601 14603
= 14566 193
spec 3581 1 3582
refl 14565
law 14607
subst 14605 25 42 14606 14608
subst 14568 14587 14569 14604 14609
subst 14568 14569 14564 14586 14610
subst 14567 14565 14564 14611 14608
+ 3557 5
= 14613 1
+ 51 135
= 14615 341
refl 10114
law 14617
subst 14616 25 42 14606 14618
= 14357 3496
spec 9557 17 9558
spec 14620 1 14621
subst 14614 10114 14564 14619 14622
= 14556 13
refl 169
law 14625
subst 14624 168 3555 3600 14626
subst 14563 10113 14564 14623 14627
subst 14563 14564 14565 14612 14628
subst 14557 25 5 14562 14629
mp 170 14555 14630
intro 14631
mp 12038 1532 14632
intro 14633
gen 14634
mp 107 1532 14635
intro 14636
dne 14637
intro 14638
gen 14639
gen 14640
mp 176 14554 14641
intro 14642
spec 130 1 1532
+ 113 5
= 14645 18
= 3521 113
= 3520 112
imp 14647 14648
= 5676 8
= 2790 5
imp 14650 14651
all 14652
spec 40 113 1532
spec 14653 17 14654
spec 14649 5 14655
+ 3520 17
= 14657 1
+ 1 14570
+ 133 5
= 1 14660
= 14660 1
+ 3483 5
= 14663 1
+ 5 3580
spec 32 112 7820
+ 17 3520
= 14667 25
refl 7802
law 14669
subst 14668 113 3580 14345 14670
+ 3483 1
+ 17 128
= 14672 14673
spec 7460 112 7461
spec 14674 1 14675
subst 14664 7802 14665 14671 14676
subst 14664 14665 14659 14666 14677
= 14660 13
spec 3810 5 3811
refl 159
law 14681
subst 14679 135 14570 14680 14682
subst 14662 14581 14659 14678 14683
subst 14661 159 14659 14684 14682
+ 3580 5
+ 5 127
+ 14687 17
= 14688 1
+ 1 135
+ 5 133
= 14691 8
refl 14690
law 14693
subst 14692 135 14570 14680 14694
+ 14687 1
= 14696 3499
spec 22 112 7503
spec 14697 5 14698
subst 14689 14690 14659 14695 14699
= 14657 42
refl 14645
law 14702
subst 14701 113 3580 14345 14703
subst 14658 14686 14659 14700 14704
subst 14658 14659 159 14685 14705
subst 14658 159 18 1532 14706
mp 14646 14656 14707
mp 114 14644 14708
intro 14709
mp 132 1532 14710
intro 14711
gen 14712
mp 162 1532 14713
intro 14714
dne 14715
intro 14716
gen 14717
gen 14718
gen 14719
mp 167 14643 14720
intro 14721
* 225 112
+ 14723 1
= 14724 146
imp 14725 89
all 14726
imp 14727 89
* 470 127
+ 14729 1
= 14730 14723
imp 14731 89
all 14732
imp 14733 89
+ 8168 2574
+ 14723 14735
= 14736 146
spec 14732 14735 1532
+ 8193 64
+ 14729 14739
= 14740 8672
= 1 3664
refl 826
law 14743
subst 14742 826 127 1532 14744
subst 6878 127 826 14745 6880
* 3664 5
+ 8193 14747
+ 14729 14748
* 3664 1
= 14749 14750
= 1 3520
refl 113
law 14753
subst 14752 113 17 1532 14754
subst 7372 17 113 14755 7379
= 14749 1
+ 8168 8302
+ 7385 14758
+ 64 14759
* 826 113
* 3664 3520
= 1 14762
= 14762 1
+ 5 225
* 14765 3580
+ 17 470
* 14767 14687
= 14768 1
+ 64 8168
+ 7385 8302
+ 14770 14771
+ 8192 8193
* 127 470
+ 7403 14774
+ 14773 14775
= 14776 1
+ 8168 14771
+ 64 14778
+ 8193 14775
+ 8192 14780
= 14781 8211
+ 8193 7430
+ 7403 9542
= 14783 14784
spec 10573 7385 10574
spec 14785 8302 14786
refl 14779
law 14788
subst 14782 14778 14759 14787 14789
+ 14773 1
+ 8192 9542
= 14791 14792
spec 8322 8168 8323
spec 14793 14771 14794
subst 14777 14779 14760 14790 14795
* 5 3580
* 225 3580
+ 14797 14798
* 17 14687
* 470 14687
+ 14800 14801
= 14802 1
+ 14770 14798
+ 14773 14801
= 14805 14791
= 14801 1
+ 2583 14723
+ 2634 14729
= 14809 1
+ 7385 14723
+ 7403 14729
= 14812 7430
spec 8026 112 8027
refl 14811
law 14815
subst 14813 14723 8302 14814 14816
+ 1 14729
= 14809 14818
refl 14808
law 14820
subst 14819 2583 7385 8028 14821
subst 14810 14811 14771 14817 14822
* 470 8
+ 2634 2472
= 14824 14825
* 361 8
* 361 5
+ 14828 2477
= 14827 14829
all 14830
spec 74 225 1532
spec 14831 1 14832
spec 14826 112 14833
subst 14807 14808 14771 14823 14834
refl 14804
law 14836
subst 14806 14798 14771 14835 14837
+ 1 14801
= 14802 14839
= 14800 1
+ 59 8168
+ 69 8193
= 14843 10410
refl 14842
law 14845
subst 14844 59 64 9602 14846
spec 7571 1 7572
spec 72 112 14848
subst 14841 14842 14770 14847 14849
refl 14799
law 14851
subst 14840 14797 14770 14850 14852
subst 14803 14804 14772 14838 14853
* 14767 1
+ 70 2472
= 14855 14856
* 135 1
+ 671 59
= 14858 14859
all 14860
spec 80 5 1532
spec 14861 225 14862
spec 14857 3580 14863
subst 14769 14799 14772 14854 14864
subst 14769 14772 14760 14796 14865
* 14765 113
* 14767 3520
= 14868 14855
refl 14867
law 14870
subst 14869 113 3580 14345 14871
* 1 3520
= 14762 14873
spec 7664 5 7665
refl 14761
law 14876
subst 14874 826 14765 14875 14877
subst 14764 14867 14766 14872 14878
subst 14764 14766 14760 14866 14879
subst 14763 14761 14760 14880 14877
+ 7385 8168
+ 64 14882
+ 8302 14883
+ 7403 8193
+ 8192 14885
+ 14774 14886
= 14887 1
+ 8302 14882
+ 64 14889
+ 14774 14885
+ 8192 14891
= 14892 8211
= 14891 1
+ 8302 8168
+ 7385 14895
+ 14774 8193
+ 7403 14897
= 14898 7430
+ 14774 1
+ 1 14774
= 14900 14901
spec 15 8302 1532
spec 14902 8168 14903
refl 14896
law 14905
subst 14899 14895 14758 14904 14906
+ 14774 7430
+ 7403 14900
= 14908 14909
* 225 361
+ 14911 8
+ 14911 1
+ 5 14913
= 14912 14914
all 14915
spec 34 8302 1532
spec 14916 7385 14917
spec 14910 8168 14918
subst 14894 14896 14759 14907 14919
refl 14890
law 14921
subst 14893 14889 14759 14920 14922
+ 14774 8211
+ 8192 14900
= 14924 14925
spec 14916 64 14917
spec 14926 14882 14927
subst 14888 14890 14760 14923 14928
* 826 1
+ 8168 14930
+ 8302 14931
+ 14774 14748
= 14933 14900
= 14748 1
+ 64 7385
+ 8168 14936
+ 8192 7403
+ 8193 14938
= 14939 1
+ 8168 7385
+ 64 14941
+ 8193 7403
+ 8192 14943
= 14944 8211
spec 10411 7385 10412
refl 14942
law 14947
subst 14945 14941 14882 14946 14948
+ 8193 8211
= 14950 14792
spec 10573 64 10574
spec 14951 7385 14952
subst 14940 14942 14883 14949 14953
= 14748 9542
= 14747 1
* 14765 1
* 14767 5
= 14958 1
+ 59 2583
+ 69 2634
= 14961 1
+ 64 2583
+ 8192 2634
= 14964 8211
refl 14963
law 14966
subst 14965 2583 7385 8028 14967
= 14961 8032
refl 14960
law 14970
subst 14969 59 64 9602 14971
subst 14962 14963 14936 14968 14972
spec 14857 1 14863
subst 14959 14960 14936 14973 14974
= 14747 64
refl 14930
law 14977
subst 14976 826 14765 14875 14978
subst 14956 14957 14936 14975 14979
refl 14931
law 14981
subst 14955 14930 14936 14980 14982
subst 14935 14937 14883 14954 14983
refl 14932
law 14985
subst 14934 14931 14883 14984 14986
+ 1 14748
= 14749 14988
+ 14723 14931
refl 14990
law 14991
subst 14989 14723 8302 14814 14992
subst 14757 14932 14884 14987 14993
subst 14757 14884 14760 14929 14994
subst 14757 14760 14761 14881 14995
subst 14751 113 17 14756 14996
subst 14741 826 127 14746 14997
mp 14737 14738 14998
intro 14999
mp 14734 1532 15000
intro 15001
gen 15002
mp 116 1532 15003
intro 15004
dne 15005
mp 14728 1532 15006
intro 15007
gen 15008
mp 131 1532 15009
intro 15010
dne 15011
intro 15012
intro 15013
gen 15014
gen 15015
gen 15016
gen 15017
mp 158 14722 15018
intro 15019
+ 3485 1
= 15021 133
imp 15022 89
all 15023
imp 15024 89
+ 1156 1
= 15026 3485
imp 15027 89
all 15028
imp 15029 89
+ 3485 8
= 15031 133
spec 15028 8 1532
+ 1156 18
= 15034 3580
= 15034 3665
= 15034 1
+ 5 3490
+ 1 15038
+ 826 113
+ 3664 3520
= 1 15041
= 15041 1
+ 14765 3580
+ 14767 14687
= 15045 1
+ 1 3490
+ 5 15047
spec 32 3490 7820
+ 225 3580
+ 5 15050
+ 470 14687
+ 17 15052
= 15053 25
= 15052 1
+ 1 3485
+ 5 1156
= 15057 8
spec 7664 112 7665
refl 15056
law 15060
subst 15058 3485 3490 15059 15061
+ 361 8
+ 5 2144
= 15063 15064
all 15065
spec 34 225 1532
spec 15066 1 15067
spec 3571 112 15068
subst 15055 15056 15047 15062 15069
refl 15051
law 15071
subst 15054 15050 15047 15070 15072
+ 14767 1
+ 17 2076
= 15074 15075
spec 7460 225 7461
spec 15076 3580 15077
subst 15046 15051 15048 15073 15078
subst 15046 15048 15039 15049 15079
+ 14765 113
+ 14767 3520
= 15082 15074
refl 15081
law 15084
subst 15083 113 3580 14345 15085
+ 1 3520
= 15041 15087
refl 15040
law 15089
subst 15088 826 14765 14875 15090
subst 15043 15081 15044 15086 15091
subst 15043 15044 15039 15080 15092
subst 15042 15040 15039 15093 15090
+ 3490 13
+ 127 470
+ 15096 7512
= 15097 1
+ 1 14765
+ 112 15099
+ 5 14767
+ 127 15101
= 15102 1
+ 112 14765
+ 1 15104
+ 127 14767
+ 5 15106
= 15107 8
+ 127 25
= 15109 14673
spec 3822 5 3823
spec 15110 225 15111
refl 15105
law 15113
subst 15108 15104 15038 15112 15114
spec 3500 14765 7964
subst 15103 15105 15039 15115 15116
+ 225 13
+ 112 15118
+ 470 7512
+ 127 15120
= 15121 128
= 15120 1
+ 1 826
+ 5 3664
= 15125 8
refl 15124
law 15127
subst 15126 826 14765 14875 15128
spec 3571 5 15068
subst 15123 15124 15099 15129 15130
refl 15119
law 15132
subst 15122 15118 15099 15131 15133
+ 15096 1
+ 127 2076
= 15135 15136
+ 826 1
= 15138 3819
all 15139
spec 23 112 1532
spec 15140 225 15141
spec 15137 13 15142
subst 15098 15119 15100 15134 15143
subst 15098 15100 15039 15117 15144
+ 3490 8
+ 15096 18
= 15147 15135
refl 15146
law 15149
subst 15148 8 13 7762 15150
+ 1 18
= 15034 15152
refl 15031
law 15154
subst 15153 3485 3490 15059 15155
subst 15037 15146 15095 15151 15156
subst 15037 15095 15039 15145 15157
subst 15037 15039 15040 15094 15158
subst 15036 113 17 14756 15159
subst 15035 826 127 14746 15160
mp 15032 15033 15161
intro 15162
mp 15030 1532 15163
intro 15164
gen 15165
mp 116 1532 15166
intro 15167
dne 15168
mp 15025 1532 15169
intro 15170
gen 15171
mp 131 1532 15172
intro 15173
dne 15174
intro 15175
intro 15176
gen 15177
gen 15178
gen 15179
gen 15180
mp 145 15020 15181
intro 15182
= 3498 17
spec 11949 8 1532
+ 225 18
= 15186 1
= 15186 13
= 1 2790
subst 15189 3520 112 1532 5809
refl 112
law 15191
subst 9341 112 3520 15190 15192
+ 1 14687
+ 2790 5
= 1 15195
= 15195 1
+ 5977 5
= 15198 1
+ 5 3809
spec 32 127 7820
+ 17 826
= 15202 25
spec 3511 1 3512
refl 3499
law 15205
subst 15203 128 3809 15204 15206
+ 5977 1
+ 17 1995
= 15208 15209
spec 7460 127 7461
spec 15210 1 15211
subst 15199 3499 15200 15207 15212
subst 15199 15200 15194 15201 15213
= 15195 13
spec 3511 5 3512
refl 3521
law 15217
subst 15215 3520 14687 15216 15218
subst 15197 14696 15194 15214 15219
subst 15196 3521 15194 15220 15218
+ 127 13
+ 225 7512
= 15223 1
+ 5 2790
= 15225 8
refl 15087
law 15227
subst 15226 3520 14687 15216 15228
spec 3572 1 3573
spec 3821 5 15230
subst 15224 15087 15194 15229 15231
= 15186 1995
refl 3498
law 15234
subst 15233 8 13 7762 15235
subst 15187 15222 15194 15232 15236
subst 15187 15194 3521 15221 15237
subst 15188 3520 112 15193 15238
subst 15187 113 17 14756 15239
mp 15184 15185 15240
intro 15241
mp 11951 1532 15242
intro 15243
gen 15244
mp 116 1532 15245
intro 15246
dne 15247
mp 1992 1532 15248
intro 15249
gen 15250
mp 116 1532 15251
intro 15252
dne 15253
intro 15254
intro 15255
gen 15256
gen 15257
gen 15258
mp 126 15183 15259
intro 15260
= 3171 1
spec 106 0 1532
= 3049 1
subst 15264 5 1 1532 3177
mp 15262 15263 15265
intro 15266
intro 15267
gen 15268
gen 15269
mp 111 15261 15270
intro 15271
= 10146 193
spec 100 51 1532
subst 1121 193 341 10165 3762
subst 10150 341 193 15275 10148
mp 15273 15274 15276
intro 15277
gen 15278
mp 103 15272 15279
intro 15280
spec 95 1 1532
spec 3 1 1532
mp 3 15282 15283
intro 15284
gen 15285
mp 98 15281 15286
intro 15287
= 10151 1
spec 90 0 1532
mp 15289 15290 10155
intro 15291
gen 15292
mp 93 15288 15293
intro 15294
* 69 193
* 5 193
* 17 15297
= 15296 15298
imp 84 15299
all 15300
* 59 0
* 1 0
* 5 15303
= 15302 15304
ind 84
* 69 0
= 15307 1
* 5 0
* 17 0
= 15310 70
= 1 15309
mul0 1
law 15313
refl 15303
law 15315
subst 15312 15303 0 15314 15316
refl 15309
law 15318
subst 15311 0 15303 15317 15319
= 1 15310
mul0 5
law 15322
subst 15321 15309 0 15323 15319
subst 1430 15309 15304 15320 15324
mul0 59
law 15326
subst 15308 0 15304 15325 15327
mp 15305 15306 15328
* 727 6
= 15330 1
+ 82 69
* 727 5
+ 15333 727
= 15334 1
+ 83 69
+ 10821 727
= 15337 1
+ 59 5
* 17 15339
+ 69 17
* 112 15341
= 15342 671
* 17 6
= 1 15344
mulS 5 1
law 15346
refl 15297
law 15348
subst 15345 15297 15339 15347 15349
refl 15340
law 15351
subst 15343 15339 15297 15350 15352
= 1 15342
+ 69 1
* 112 15355
+ 10821 671
= 15356 15357
spec 8388 59 8389
spec 15358 5 15359
subst 15354 15340 15336 15360 15352
subst 15338 15340 15298 15353 15361
= 15334 9907
refl 15332
law 15364
subst 15363 82 83 1532 15365
subst 15335 15336 15298 15362 15366
mulS 69 1
law 15368
subst 15331 15332 15298 15367 15369
intro 15370
gen 15371
mp 15301 15329 15372
gen 15373
gen 15374
mp 87 15295 15375
intro 15376
* 1185 5
= 15378 1
* 1 18
* 5 1185
= 15381 1
+ 9510 64
+ 8168 8192
= 15384 1
+ 70 64
+ 148 8192
+ 148 1
= 15387 15388
spec 66 1 1532
spec 65 5 15390
refl 15386
law 15392
subst 15389 64 59 15391 15393
+ 1 8192
= 15384 15395
spec 65 17 15390
refl 15383
law 15398
subst 15396 9510 70 15397 15399
subst 15385 15386 77 15394 15400
* 5 113
+ 8168 59
= 15402 15403
spec 73 17 7608
spec 15404 5 15405
subst 15382 15383 77 15401 15406
* 1185 1
* 1 1185
= 15408 15409
spec 66 18 1532
spec 15410 1 15411
subst 15379 15380 77 15407 15412
gen 15413
gen 15414
gen 15415
mp 81 15377 15416
intro 15417
* 17 14512
* 17 193
+ 69 15420
= 15419 15421
imp 72 15422
all 15423
* 5 10151
+ 59 15309
= 15425 15426
ind 72
* 17 3171
= 15429 1
= 69 1
+ 59 0
+ 69 0
= 15433 15355
refl 15432
law 15435
subst 15434 0 15309 15324 15436
= 1 15433
add0 59
law 15439
subst 15438 15432 59 15440 15436
subst 15431 15432 15426 15437 15441
= 15429 70
refl 15425
law 15444
subst 15443 10151 1 10155 15445
subst 15430 59 15426 15442 15446
mp 15427 15428 15447
* 112 14526
= 15449 1
* 17 9
s 18
* 112 15452
= 15453 1
+ 68 17
* 112 18
+ 15456 112
= 15457 1
+ 71 17
+ 727 148
+ 15460 112
= 15461 1
+ 70 17
+ 69 15463
+ 148 112
+ 727 15465
+ 727 1
= 15466 15467
* 112 6
= 1 15469
mulS 17 1
law 15471
refl 15420
law 15473
subst 15470 15420 15463 15472 15474
refl 15464
law 15476
subst 15468 15463 15420 15475 15477
+ 15460 1
+ 727 15388
= 15479 15480
+ 1911 5
+ 15482 1
+ 1911 8
= 15483 15484
all 15485
spec 23 69 1532
spec 15486 70 15487
spec 15481 17 15488
subst 15462 15464 15421 15478 15489
= 15457 3580
refl 15455
law 15492
subst 15491 68 71 1532 15493
subst 15458 15459 15421 15490 15494
mulS 17 8
law 15496
subst 15454 15455 15421 15495 15497
= 15449 671
addS 5 1
law 15500
refl 15419
law 15502
subst 15499 14512 9 15501 15503
subst 15450 15451 15421 15498 15504
intro 15505
gen 15506
mp 15424 15448 15507
gen 15508
gen 15509
mp 75 15418 15510
intro 15511
= 15297 13164
imp 65 15513
all 15514
= 15303 48
ind 65
= 15309 1
* 0 5
= 1 15519
spec 49 1 1532
refl 48
law 15522
subst 15520 48 0 15521 15523
subst 15518 0 48 15524 15314
mp 15516 15517 15525
= 15344 1
= 15341 1
+ 64 5
* 6 17
= 1 15530
spec 62 1 1532
spec 61 5 15532
refl 13164
law 15534
subst 15531 13164 15529 15533 15535
= 15341 42
refl 15339
law 15538
subst 15537 59 64 1532 15539
subst 15528 15529 13164 15536 15540
subst 15527 15339 13164 15541 15347
intro 15542
gen 15543
mp 15515 15526 15544
gen 15545
mp 67 15512 15546
intro 15547
* 6 193
+ 15297 193
= 15549 15550
imp 61 15551
all 15552
+ 15303 0
= 13305 15554
ind 61
= 13309 1
+ 15309 0
= 1 15558
add0 15303
law 15560
refl 15554
law 15562
subst 15559 15554 15303 15561 15563
subst 1430 15303 15554 15564 15317
subst 15557 0 15554 15565 13313
mp 15555 15556 15566
* 168 6
= 15568 1
+ 10375 168
= 15570 1
+ 60 6
+ 69 5
+ 15573 168
= 15574 1
+ 60 5
s 15576
+ 15573 17
s 15578
= 15579 1
+ 15339 1
s 15581
+ 15341 5
s 15583
= 15584 1
+ 15339 193
+ 15341 6
= 15587 14514
refl 15586
law 15589
subst 15588 15339 15297 15350 15590
= 1 15587
addS 15339 1
law 15593
subst 15592 15586 15582 15594 15590
subst 15585 15586 15550 15591 15595
= 15579 193
+ 15573 1
+ 15355 5
= 15598 15599
+ 809 1
+ 15467 5
= 15601 15602
all 15603
spec 29 59 1532
spec 15604 1 15605
spec 15600 5 15606
refl 15577
law 15608
subst 15597 15576 15581 15607 15609
subst 15580 15582 15550 15596 15610
addS 60 5
law 15612
subst 15575 15577 15550 15611 15613
= 15570 14518
subst 15615 58 60 1532 13433
subst 15571 15572 15550 15614 15616
mulS 6 1
law 15618
subst 15569 13431 15550 15617 15619
intro 15620
gen 15621
mp 15553 15567 15622
gen 15623
mp 63 15548 15624
intro 15625
* 51 193
= 15627 193
imp 56 15628
all 15629
= 12187 0
ind 56
mp 15631 15632 12267
* 51 6
= 15634 1
+ 55 51
+ 342 51
= 15637 1
+ 55 0
s 15639
+ 342 0
s 15641
= 15642 1
s 55
= 343 193
refl 15644
law 15646
subst 15645 55 1 1532 15647
= 15642 193
add0 55
law 15650
refl 15640
law 15652
subst 15649 15639 55 15651 15653
subst 15643 15644 193 15648 15654
addS 55 0
law 15656
subst 15638 15640 193 15655 15657
mulS 51 1
law 15659
subst 15635 15636 193 15658 15660
intro 15661
gen 15662
mp 15630 15633 15663
mp 57 15626 15664
intro 15665
= 7554 1
+ 15303 1
+ 15309 5
= 15669 1
= 15669 13
refl 15668
law 15672
subst 15671 15303 0 15314 15673
subst 15670 2 1 15283 15674
mulS 1 0
law 15676
subst 15667 15668 1 15675 15677
gen 15678
mp 54 15666 15679
intro 15680
* 0 193
= 15682 0
imp 49 15683
all 15684
* 0 0
= 15686 0
ind 49
mul0 0
law 15689
mp 15687 15688 15690
* 0 6
= 15692 1
+ 48 0
+ 15519 0
= 15695 1
add0 48
law 15697
subst 15696 48 0 1532 15698
mulS 0 1
law 15700
subst 15693 15694 0 15699 15701
intro 15702
gen 15703
mp 15685 15691 15704
mp 50 15681 15705
intro 15706
= 113 25
imp 15708 12462
= 128 8
= 127 5
imp 15710 15711
all 15712
spec 40 17 1532
spec 15713 5 15714
spec 15709 1 15715
= 135 1
= 14570 1
spec 14 5 10147
subst 15718 13 8 15719 1532
subst 15717 42 8 15720 14606
mp 36 15716 15721
intro 15722
gen 15723
gen 15724
gen 15725
mp 47 15707 15726
intro 15727
+ 17 193
= 15729 14512
imp 15730 37
imp 38 15731
all 15732
= 3171 10151
imp 15734 104
ind 38
subst 15264 10151 1 10155 1532
subst 3060 3171 1 15737 3180
intro 15738
mp 15735 15736 15739
= 14565 9
inj 25 8
law 15742
+ 112 6
= 15744 1
subst 15745 14512 9 15501 1532
= 1 15744
addS 17 1
law 15748
refl 15729
law 15750
subst 15747 15729 14565 15749 15751
subst 14568 15729 9 15746 15752
mp 15741 15743 15753
mp 36 1532 15754
intro 15755
intro 15756
gen 15757
mp 15733 15740 15758
gen 15759
gen 15760
mp 41 15728 15761
intro 15762
+ 112 18
= 15764 1
+ 1185 5
= 15766 1
+ 7512 1
+ 3799 1
= 15769 8238
spec 7460 17 7461
spec 15770 1 15771
= 15766 13
spec 3581 5 3582
refl 19
law 15775
subst 15773 18 7512 15774 15776
subst 15767 15768 31 15772 15777
= 1 15766
+ 1185 1
= 15780 8237
spec 3523 5 3524
spec 15781 1 15782
subst 15779 19 20 15783 15776
subst 15765 19 31 15778 15784
gen 15785
gen 15786
gen 15787
mp 35 15763 15788
intro 15789
+ 17 13
+ 135 17
= 1 15792
spec 3523 1 3524
spec 7459 5 15794
refl 26
law 15796
subst 15793 26 15791 15795 15797
= 15764 113
refl 20
law 15800
subst 15799 8 13 7762 15801
subst 15765 15791 26 15798 15802
subst 15767 20 26 15803 15783
gen 15804
gen 15805
gen 15806
mp 30 15790 15807
intro 15808
+ 18 193
+ 17 14512
= 15810 15811
imp 21 15812
all 15813
+ 8 0
+ 5 10151
= 15815 15816
ind 21
+ 18 0
= 15819 1
= 18 25
refl 10151
law 15822
subst 3172 10151 1 10155 15823
refl 8
law 15825
subst 15821 1 10151 15824 15826
add0 8
law 15828
subst 15820 8 15816 15827 15829
mp 15817 15818 15830
+ 1185 6
= 15832 1
s 19
s 15766
= 15835 1
s 20
s 15764
= 15838 1
+ 17 9
+ 112 15452
= 15841 113
= 1 14526
subst 15843 14512 9 15501 14538
refl 15840
law 15845
subst 15842 9 14512 15844 15846
= 1 15841
addS 17 8
law 15849
subst 15848 15840 15837 15850 15846
subst 15839 15840 15811 15847 15851
= 15835 193
refl 15834
law 15854
subst 15853 19 20 1532 15855
subst 15836 15837 15811 15852 15856
addS 18 1
law 15858
subst 15833 15834 15811 15857 15859
intro 15860
gen 15861
mp 15814 15831 15862
gen 15863
gen 15864
mp 24 15809 15865
intro 15866
= 14512 10097
imp 14 15868
all 15869
= 10151 2
ind 14
+ 0 5
= 1 15873
refl 2
law 15875
subst 15874 2 1 15283 15876
subst 15262 1 2 15877 10155
mp 15871 15872 15878
= 15452 1
s 13
= 1 10100
spec 11 1 1532
spec 10 5 15883
subst 15882 10097 15881 15884 10167
= 15452 193
refl 9
law 15887
subst 15886 8 13 1532 15888
subst 15880 15881 10097 15885 15889
subst 14527 9 10097 15890 15501
intro 15891
gen 15892
mp 15870 15879 15893
gen 15894
mp 16 15867 15895
intro 15896
+ 6 193
s 14512
= 15898 15899
imp 10 15900
all 15901
+ 193 0
= 15903 10152
ind 10
+ 6 0
= 15906 1
subst 14467 1 10151 15824 3762
add0 193
law 15909
subst 15907 193 10152 15908 15910
mp 15904 15905 15911
+ 168 6
= 15913 1
s 7
s 10103
= 15916 1
s 9
s 15452
= 15919 193
refl 15918
law 15921
subst 15920 9 14512 15844 15922
= 15916 193
refl 15915
law 15925
subst 15924 7 9 1532 15926
subst 15917 15918 15899 15923 15927
addS 6 1
law 15929
subst 15914 15915 15899 15928 15930
intro 15931
gen 15932
mp 15902 15912 15933
gen 15934
mp 12 15897 15935
intro 15936
+ 0 193
= 15938 193
imp 3 15939
all 15940
= 12284 0
ind 3
mp 15942 15943 12286
+ 0 6
= 15945 1
s 2
s 15873
= 15948 193
refl 15947
law 15950
subst 15949 2 1 1532 15951
addS 0 1
law 15953
subst 15946 15947 193 15952 15954
intro 15955
gen 15956
mp 15941 15944 15957
mp 4 15937 15958"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 2 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n3 + n5) = n4))))))))) :=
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
