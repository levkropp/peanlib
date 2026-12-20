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
v n8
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
s 31
+ 102 2
s 38
* 104 4
s 105
= 103 106
imp 107 8
all 108
imp 109 8
* 2 106
+ 111 31
= 12 112
imp 113 8
all 114
imp 115 8
imp 116 8
imp 110 117
imp 118 8
imp 119 8
imp 101 120
imp 121 8
imp 122 8
imp 21 123
imp 124 8
imp 125 8
all 126
imp 127 8
imp 128 8
all 129
imp 130 8
= 48 38
imp 132 8
all 133
imp 134 8
imp 135 59
all 136
s 24
= 23 138
imp 139 8
all 140
imp 141 8
imp 142 98
all 143
all 144
s 102
+ 146 2
s 104
* 148 4
s 149
= 147 150
imp 151 8
all 152
imp 153 8
* 2 150
+ 155 102
= 12 156
imp 157 8
all 158
imp 159 8
imp 160 8
imp 154 161
imp 162 8
imp 163 8
imp 145 164
imp 165 8
imp 166 8
imp 21 167
imp 168 8
imp 169 8
all 170
imp 171 8
imp 172 8
all 173
imp 174 8
imp 137 175
imp 131 176
all 177
all 178
all 179"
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
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
* 168 690
s 717
= 7 718
imp 719 89
all 720
imp 721 89
v n9
* 1 718
+ 724 5
= 723 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 722 730
imp 731 89
imp 732 528
imp 511 733
all 734
all 735
= 169 112
imp 737 89
all 738
imp 739 89
= 364 643
imp 741 89
all 742
imp 743 89
imp 744 89
imp 641 745
imp 746 89
imp 747 528
imp 740 748
imp 736 749
all 750
all 751
all 752
all 753
all 754
all 755
all 756
* 51 5
s 758
= 216 759
imp 760 89
all 761
imp 762 89
* 1 759
+ 764 0
= 17 765
imp 766 89
all 767
imp 768 89
imp 769 89
imp 763 770
imp 771 89
= 59 690
imp 773 89
all 774
imp 775 89
= 1 51
imp 416 777
imp 776 778
all 779
s 6
+ 781 1
s 168
* 783 112
s 784
= 782 785
imp 786 89
all 787
imp 788 89
* 1 785
+ 790 6
= 127 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 789 796
imp 797 89
imp 780 798
imp 780 89
= 7 785
imp 801 89
all 802
imp 803 89
+ 790 5
= 127 805
imp 806 89
all 807
imp 808 89
imp 809 89
imp 804 810
imp 811 89
imp 800 812
imp 813 89
imp 799 814
imp 815 89
imp 325 816
imp 683 817
all 818
all 819
imp 679 89
imp 820 821
imp 822 89
imp 823 89
imp 772 824
imp 825 89
imp 826 89
all 827
imp 828 89
imp 829 89
all 830
hyp
s 519
= 169 833
imp 834 89
all 835
imp 836 89
= 59 723
imp 838 89
all 839
imp 840 89
imp 841 778
all 842
imp 843 798
imp 843 89
imp 845 812
imp 846 89
imp 844 847
imp 848 89
imp 325 849
imp 837 850
all 851
all 852
s 561
+ 854 1
s 563
* 856 5
s 857
= 855 858
imp 859 89
all 860
imp 861 89
* 1 858
+ 863 561
= 17 864
imp 865 89
all 866
imp 867 89
imp 868 89
imp 862 869
imp 870 89
imp 871 89
imp 853 872
imp 873 89
imp 874 89
imp 772 875
imp 876 89
imp 877 89
all 878
imp 879 89
imp 880 89
all 881
imp 882 89
s 690
= 169 884
imp 885 89
all 886
imp 887 89
v n10
= 59 889
imp 890 89
all 891
imp 892 89
imp 893 778
all 894
imp 895 798
imp 895 89
imp 897 812
imp 898 89
imp 896 899
imp 900 89
imp 325 901
imp 888 902
all 903
all 904
+ 856 1
s 512
s 907
* 908 5
s 909
= 906 910
imp 911 89
all 912
imp 913 89
* 1 910
+ 915 563
= 17 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 914 921
imp 922 89
imp 923 89
imp 905 924
imp 925 89
imp 926 89
imp 772 927
imp 928 89
imp 929 89
all 930
imp 931 89
imp 932 89
all 933
imp 934 89
= 7 381
imp 936 89
all 937
imp 938 89
* 1 381
+ 940 5
= 512 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 939 946
imp 947 89
imp 948 325
imp 888 949
all 950
all 951
imp 952 89
imp 923 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 958 89
all 959
s 833
* 961 5
s 962
= 665 963
imp 964 89
all 965
imp 966 89
* 1 963
+ 968 112
= 17 969
imp 970 89
all 971
imp 972 89
imp 973 89
imp 967 974
imp 975 89
s 723
= 169 977
imp 978 89
all 979
imp 980 89
imp 528 325
imp 981 982
all 983
all 984
imp 985 89
imp 976 986
imp 987 89
imp 988 89
all 989
imp 990 89
imp 991 89
all 992
imp 993 89
= 723 692
imp 995 89
all 996
imp 997 89
imp 998 89
imp 689 999
imp 1000 89
imp 1001 325
imp 683 1002
all 1003
all 1004
imp 1005 89
imp 679 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
all 1014
all 1015
spec 715 5 832
spec 1016 1 1017
spec 713 283 1018
spec 994 168 1019
v n11
= 59 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 778
all 1026
imp 1027 798
imp 1027 89
imp 1029 812
imp 1030 89
imp 1028 1031
imp 1032 89
imp 325 1033
imp 981 1034
all 1035
all 1036
+ 908 1
= 1038 963
imp 1039 89
all 1040
imp 1041 89
+ 968 907
= 17 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1042 1048
imp 1049 89
imp 1050 89
imp 1037 1051
imp 1052 89
imp 1053 89
imp 772 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
s 889
= 169 1063
imp 1064 89
all 1065
imp 1066 89
v n12
= 59 1068
imp 1069 89
all 1070
imp 1071 89
imp 1072 778
all 1073
imp 1074 798
imp 1074 89
imp 1076 812
imp 1077 89
imp 1075 1078
imp 1079 89
imp 325 1080
imp 1067 1081
all 1082
all 1083
+ 961 1
s 884
* 1086 5
s 1087
= 1085 1088
imp 1089 89
all 1090
imp 1091 89
* 1 1088
+ 1093 833
= 17 1094
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1092 1099
imp 1100 89
imp 1101 89
imp 1084 1102
imp 1103 89
imp 1104 89
imp 772 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
= 59 519
imp 1114 89
all 1115
imp 1116 89
imp 1117 777
imp 776 1118
all 1119
imp 1120 923
imp 1120 89
+ 563 1
= 1123 910
imp 1124 89
all 1125
imp 1126 89
+ 915 364
= 17 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1127 1133
imp 1134 89
imp 1122 1135
imp 1136 89
imp 1121 1137
imp 1138 89
= 112 765
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 763 1144
imp 1145 89
= 364 318
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 307 1151
imp 1152 89
= 364 791
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
imp 789 1158
imp 1159 89
imp 1027 1160
= 364 805
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
imp 804 1166
imp 1167 89
imp 1029 1168
imp 1169 89
imp 1161 1170
imp 1171 89
imp 1153 1172
imp 981 1173
all 1174
all 1175
= 112 1043
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1042 1181
imp 1182 89
imp 1183 89
imp 1176 1184
imp 1185 89
imp 1186 89
imp 1146 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
spec 1111 5 832
spec 1190 1 832
* 51 112
s 1195
= 216 1196
imp 1197 89
all 1198
imp 1199 89
* 1 1196
+ 1201 0
= 127 1202
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
imp 1200 1207
imp 1208 89
= 216 907
imp 1210 89
all 1211
imp 1212 89
= 216 833
imp 1214 89
all 1215
imp 1216 89
* 51 127
s 1218
= 7 1219
imp 1220 89
all 1221
imp 1222 89
* 1 1219
+ 1224 5
= 364 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
imp 1223 1230
imp 1231 89
* 51 17
s 1233
= 7 1234
imp 1235 89
all 1236
imp 1237 89
* 1 1234
+ 1239 5
= 112 1240
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
imp 1238 1245
imp 1246 89
imp 1232 1247
imp 1217 1248
spec 951 0 832
spec 1249 0 1250
spec 220 364 832
mp 1213 1251 1252
mp 1209 1253 832
mp 772 832 1254
= 5 519
imp 1256 89
= 169 690
imp 1258 89
all 1259
imp 1260 89
* 783 364
s 1262
= 782 1263
imp 1264 89
all 1265
imp 1266 89
* 1 1263
+ 1268 6
= 512 1269
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
imp 1267 1274
imp 1275 89
+ 783 1
= 1277 884
imp 1278 89
all 1279
imp 1280 89
s 283
+ 1282 1
= 1283 977
imp 1284 89
all 1285
imp 1286 89
* 1282 512
s 1288
= 7 1289
imp 1290 89
all 1291
imp 1292 89
* 1 1289
+ 1294 5
= 519 1295
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
imp 1293 1300
imp 1301 89
* 1282 127
s 1303
= 7 1304
imp 1305 89
all 1306
imp 1307 89
* 1 1304
+ 1309 5
= 364 1310
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
imp 1308 1315
imp 1316 89
imp 1302 1317
imp 1287 1318
imp 699 948
imp 1067 1320
all 1321
spec 1322 6 832
spec 1319 193 1323
= 665 5
imp 1325 89
all 1326
imp 1327 89
= 1283 6
imp 1329 89
all 1330
imp 1331 89
imp 1328 1332
spec 175 6 832
spec 1333 519 1334
mp 1261 1335 832
mp 1281 1324 1336
imp 895 1276
= 7 1263
imp 1339 89
all 1340
imp 1341 89
+ 1268 5
= 512 1343
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 1342 1348
imp 1349 89
imp 897 1350
imp 1351 89
imp 1338 1352
= 665 723
imp 1354 89
all 1355
imp 1356 89
* 283 512
s 1358
= 7 1359
imp 1360 89
all 1361
imp 1362 89
* 1 1359
+ 1364 5
= 519 1365
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
imp 1363 1370
imp 1371 89
imp 497 777
imp 1025 1373
all 1374
= 782 1289
imp 1376 89
all 1377
imp 1378 89
+ 1294 6
= 519 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
imp 1379 1385
imp 1386 89
imp 1375 1387
imp 1375 89
imp 1389 1302
imp 1390 89
imp 1388 1391
imp 1392 89
imp 1372 1393
imp 1357 1394
= 169 889
imp 1396 89
all 1397
imp 1398 89
* 783 519
s 1400
= 782 1401
imp 1402 89
all 1403
imp 1404 89
* 1 1401
+ 1406 6
= 690 1407
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 1405 1412
imp 1413 89
imp 1074 1414
= 7 1401
imp 1416 89
all 1417
imp 1418 89
+ 1406 5
= 690 1420
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
imp 1419 1425
imp 1426 89
imp 1076 1427
imp 1428 89
imp 1415 1429
imp 1430 89
imp 699 1431
imp 1399 1432
all 1433
spec 1434 5 832
spec 1395 1 1435
mp 1261 1436 832
all 1322
s 1021
= 169 1439
imp 1440 89
all 1441
imp 1442 89
imp 1443 733
all 1444
all 1445
= 665 977
imp 1447 89
all 1448
imp 1449 89
imp 624 1372
imp 1450 1451
imp 1446 1452
s 1068
= 169 1454
imp 1455 89
all 1456
imp 1457 89
* 168 723
s 1459
= 7 1460
imp 1461 89
all 1462
imp 1463 89
* 1 1460
+ 1465 5
= 889 1466
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
imp 1464 1471
imp 1472 89
imp 1473 699
imp 1458 1474
all 1475
all 1476
imp 948 699
imp 1067 1478
imp 1477 1479
all 1480
* 168 889
s 1482
= 7 1483
imp 1484 89
all 1485
imp 1486 89
* 1 1483
+ 1488 5
= 1021 1489
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 1487 1494
imp 1495 89
imp 1496 732
imp 511 1497
all 1498
all 1499
imp 528 732
imp 740 1501
imp 1500 1502
all 1503
all 1504
* 168 1021
s 1506
= 7 1507
imp 1508 89
all 1509
imp 1510 89
* 1 1507
+ 1512 5
= 1068 1513
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
imp 1511 1518
imp 1519 89
= 889 521
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
imp 518 1525
imp 1526 89
imp 1520 1527
imp 511 1528
all 1529
all 1530
= 690 643
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 641 1536
imp 1537 89
imp 1538 1473
imp 740 1539
imp 1531 1540
all 1541
all 1542
all 1543
* 168 1068
s 1545
= 7 1546
imp 1547 89
all 1548
imp 1549 89
v n13
* 1 1546
+ 1552 5
= 1551 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1550 1558
imp 1559 89
imp 1560 528
imp 511 1561
all 1562
all 1563
imp 747 1496
imp 740 1565
imp 1564 1566
all 1567
all 1568
all 1569
all 1570
v n14
= 1572 725
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 722 1577
imp 1578 89
imp 1579 528
imp 511 1580
all 1581
all 1582
= 1068 521
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 518 1588
imp 1589 89
imp 747 1590
imp 740 1591
imp 1583 1592
all 1593
all 1594
all 1595
all 1596
all 1597
spec 756 364 832
spec 1598 127 1599
spec 1571 112 1600
spec 1544 17 1601
spec 1505 833 1602
spec 1481 5 1603
spec 1453 1 1604
mp 1438 1605 832
mp 888 1606 832
mp 325 1607 832
mp 948 1437 1608
mp 1338 832 832
intro 1610
intro 1611
mp 1353 1609 1612
intro 1613
dne 1614
mp 895 1615 832
mp 1276 1337 1616
intro 1617
mp 896 832 1618
spec 1319 1 1323
mp 1281 1620 1336
mp 1351 832 832
intro 1622
intro 1623
mp 1353 1609 1624
intro 1625
dne 1626
mp 897 1627 832
mp 1350 1621 1628
intro 1629
mp 898 1619 1630
intro 1631
intro 1632
= 25 690
imp 1634 89
all 1635
imp 1636 89
= 17 1
imp 1638 89
imp 1639 1328
imp 121 1640
spec 210 5 832
spec 1641 519 1642
= 665 6
imp 1644 89
all 1645
imp 1646 89
imp 1647 121
spec 252 5 832
spec 1648 519 1649
mp 888 1650 832
mp 1637 1643 1651
mp 1257 1652 832
mp 1261 1633 1653
mp 901 832 1654
intro 1655
imp 268 777
imp 1025 1657
all 1658
* 781 127
s 1660
= 1277 1661
imp 1662 89
all 1663
imp 1664 89
* 1 1661
+ 1666 168
= 364 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1665 1672
imp 1673 89
imp 1659 1674
imp 1659 89
= 169 1661
imp 1677 89
all 1678
imp 1679 89
+ 1666 17
= 364 1681
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 1680 1686
imp 1687 89
imp 1676 1688
imp 1689 89
imp 1675 1690
imp 1691 89
= 1 17
refl 5
law 1694
subst 1693 5 519 832 1695
imp 893 777
imp 1025 1697
all 1698
s 977
* 1700 127
s 1701
= 782 1702
imp 1703 89
all 1704
imp 1705 89
* 1 1702
+ 1707 6
= 364 1708
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
imp 1706 1713
imp 1714 89
imp 1699 1715
imp 1699 89
= 7 1702
imp 1718 89
all 1719
imp 1720 89
+ 1707 5
= 364 1722
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
imp 1721 1727
imp 1728 89
imp 1717 1729
imp 1730 89
imp 1716 1731
imp 1732 89
* 884 112
s 1734
= 7 1735
imp 1736 89
all 1737
imp 1738 89
* 1 1735
+ 1740 5
= 127 1741
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
imp 1739 1746
imp 1747 89
+ 833 1
= 1749 1735
imp 1750 89
all 1751
imp 1752 89
+ 1740 519
= 127 1754
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 1753 1759
imp 1760 89
+ 884 1
* 977 127
s 1763
= 1762 1764
imp 1765 89
all 1766
imp 1767 89
* 1 1764
+ 1769 690
= 364 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1768 1775
imp 1776 89
= 7 1764
imp 1778 89
all 1779
imp 1780 89
+ 1769 5
= 364 1782
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
imp 1781 1787
imp 1788 89
= 519 1
imp 1789 1790
imp 1777 1791
* 1063 364
s 1793
= 169 1794
imp 1795 89
all 1796
imp 1797 89
* 1 1794
+ 1799 17
= 512 1800
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
imp 1798 1805
imp 1806 89
= 7 1794
imp 1808 89
all 1809
imp 1810 89
+ 1799 5
= 512 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
imp 1811 1817
imp 1818 89
imp 1819 104
imp 1807 1820
all 1821
= 169 1359
imp 1823 89
all 1824
imp 1825 89
+ 1364 17
= 519 1827
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
imp 1826 1832
imp 1833 89
imp 1372 104
imp 1834 1835
all 1836
all 1837
= 690 462
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 460 1843
imp 1844 89
= 690 617
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
imp 616 1850
imp 1851 89
imp 1852 104
imp 1845 1853
all 1854
all 1855
all 1856
spec 630 112 832
spec 1857 17 1858
spec 1838 519 1859
spec 1822 512 1860
spec 1792 1 1861
* 884 364
s 1863
= 1749 1864
imp 1865 89
all 1866
imp 1867 89
* 1 1864
+ 1869 519
= 512 1870
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
imp 1868 1875
imp 1876 89
= 1762 884
imp 1878 89
all 1879
imp 1880 89
+ 977 1
= 1882 977
imp 1883 89
all 1884
imp 1885 89
* 977 512
s 1887
= 7 1888
imp 1889 89
all 1890
imp 1891 89
* 1 1888
+ 1893 5
= 519 1894
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
imp 1892 1899
imp 1900 89
imp 1901 1789
imp 1886 1902
spec 1322 519 832
spec 1903 512 1904
spec 92 833 832
mp 1881 1905 1906
mp 1877 1907 832
mp 1761 1862 1908
= 169 425
imp 1910 89
all 1911
imp 1912 89
* 1 425
+ 1914 17
= 364 1915
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
imp 1913 1920
imp 1921 89
subst 1922 5 519 832 832
mp 1748 1909 1923
subst 1733 512 1 1924 832
subst 1692 519 5 1696 1925
mp 901 832 1926
intro 1927
mp 1257 1656 1928
intro 1929
dne 1930
intro 1931
intro 1932
gen 1933
gen 1934
mp 905 832 1935
mp 923 1936 832
intro 1937
mp 926 1255 1938
intro 1939
mp 929 1194 1940
intro 1941
mp 1192 1193 1942
intro 1943
intro 1944
intro 832
mp 1121 832 1946
mp 1120 832 832
intro 1948
dne 1949
intro 1950
mp 1136 1947 1951
intro 1952
mp 1139 1945 1953
intro 1954
mp 952 832 832
intro 1956
intro 1957
mp 954 832 1958
intro 1959
dne 1960
mp 952 1955 1961
intro 1962
mp 923 832 832
intro 1964
intro 1965
mp 954 832 1966
intro 1967
dne 1968
mp 923 1963 1969
intro 1970
mp 955 1971 832
mp 1113 832 1972
intro 1973
gen 1974
mp 957 832 1975
intro 1976
dne 1977
mp 1062 832 1978
intro 1979
gen 1980
mp 960 1020 1981
intro 1982
dne 1983
intro 1984
mp 679 832 832
intro 1986
intro 1987
mp 822 832 1988
intro 1989
dne 1990
mp 679 1985 1991
intro 1992
mp 820 832 832
intro 1994
intro 1995
mp 822 832 1996
intro 1997
dne 1998
mp 820 1993 1999
intro 2000
mp 823 832 832
intro 2002
intro 2003
mp 825 832 2004
intro 2005
dne 2006
mp 823 2001 2007
intro 2008
mp 772 832 832
intro 2010
intro 2011
mp 825 832 2012
intro 2013
dne 2014
mp 772 2009 2015
intro 2016
mp 826 2017 832
mp 935 832 2018
intro 2019
gen 2020
mp 828 832 2021
intro 2022
dne 2023
mp 883 832 2024
intro 2025
gen 2026
mp 831 832 2027
intro 2028
dne 2029
intro 2030
intro 2031
gen 2032
gen 2033
gen 2034
intro 2035
* 283 519
s 2037
= 7 2038
imp 2039 89
all 2040
imp 2041 89
* 1 2038
+ 2043 5
= 690 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2042 2049
imp 2050 89
imp 2051 89
all 2052
imp 732 89
all 2054
imp 2055 89
= 889 318
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
imp 307 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
all 2066
spec 335 512 832
spec 2067 364 2068
spec 2056 5 2069
= 169 2038
imp 2071 89
all 2072
imp 2073 89
+ 2043 17
= 690 2075
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
imp 2074 2080
imp 2081 89
* 561 690
s 2083
= 7 2084
imp 2085 89
all 2086
imp 2087 89
* 1 2084
+ 2089 5
= 723 2090
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
imp 2088 2095
imp 2096 89
= 169 384
imp 2098 89
all 2099
imp 2100 89
* 1 384
+ 2102 17
= 512 2103
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
imp 2101 2108
imp 2109 89
= 7 384
imp 2111 89
all 2112
imp 2113 89
+ 2102 5
= 512 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 2114 2120
imp 2121 89
* 561 512
s 2123
= 169 2124
imp 2125 89
all 2126
imp 2127 89
* 1 2124
+ 2129 17
= 519 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2128 2135
imp 2136 89
= 7 2124
imp 2138 89
all 2139
imp 2140 89
+ 2129 5
= 519 2142
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
imp 2141 2147
imp 2148 89
imp 2149 104
imp 2137 2150
* 563 519
s 2152
= 169 2153
imp 2154 89
all 2155
imp 2156 89
* 1 2153
+ 2158 17
= 690 2159
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 2157 2164
imp 2165 89
= 7 2153
imp 2167 89
all 2168
imp 2169 89
+ 2158 5
= 690 2171
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
imp 2170 2176
imp 2177 89
imp 2178 104
imp 2166 2179
all 2180
* 283 690
s 2182
= 169 2183
imp 2184 89
all 2185
imp 2186 89
* 1 2183
+ 2188 17
= 723 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 2187 2194
imp 2195 89
= 7 2183
imp 2197 89
all 2198
imp 2199 89
+ 2188 5
= 723 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2200 2206
imp 2207 89
imp 2208 104
imp 2196 2209
all 2210
all 2211
= 889 462
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 460 2217
imp 2218 89
= 889 617
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 616 2224
imp 2225 89
imp 2226 104
imp 2219 2227
all 2228
all 2229
all 2230
spec 630 364 832
spec 2231 127 2232
spec 2212 17 2233
spec 2181 1 2234
spec 2151 5 2235
= 665 127
imp 2237 89
all 2238
imp 2239 89
= 562 364
imp 2241 89
all 2242
imp 2243 89
imp 2097 2149
imp 2244 2245
imp 683 1474
all 2247
spec 2248 17 832
spec 2246 1 2249
mp 2240 2250 832
mp 2051 2251 832
mp 2122 2236 2252
mp 2110 2253 832
subst 2097 1 5 2254 832
mp 2082 832 2255
intro 2256
gen 2257
mp 2053 2070 2258
intro 2259
dne 2260
intro 2261
intro 2262
intro 2263
gen 2264
gen 2265
gen 2266
gen 2267
gen 2268
gen 2269
gen 2270
mp 757 2036 2271
intro 2272
imp 363 268
imp 229 2274
all 2275
+ 364 17
+ 2277 1
= 2278 5
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 2276 2283
imp 2284 89
imp 2285 89
imp 229 2286
imp 2287 89
imp 2288 89
all 2289
+ 512 112
+ 2291 1
= 2292 5
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 271 2297
imp 2298 89
imp 2299 89
imp 229 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
spec 281 113 832
spec 2305 5 2306
* 563 5
s 2308
= 562 2309
imp 2310 89
all 2311
imp 2312 89
* 1 2309
+ 2314 127
= 17 2315
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
imp 2313 2320
imp 2321 89
= 169 519
imp 2323 89
all 2324
imp 2325 89
imp 732 325
imp 2326 2327
all 2328
all 2329
imp 2330 89
imp 2322 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 699 650
imp 683 2340
all 2341
all 2342
imp 2343 89
all 2344
+ 364 1
= 2346 5
imp 2347 89
all 2348
imp 2349 89
= 8 364
imp 2351 89
all 2352
imp 2353 89
imp 2354 268
imp 229 2355
all 2356
+ 512 1
= 2358 5
imp 2359 89
all 2360
imp 2361 89
imp 732 650
imp 2326 2363
all 2364
all 2365
imp 2366 89
all 2367
imp 2368 89
imp 2362 2369
imp 2357 2370
imp 229 2371
+ 519 1
= 2373 5
imp 2374 89
all 2375
imp 2376 89
imp 1473 650
imp 511 2378
all 2379
all 2380
imp 2381 89
all 2382
imp 2383 89
imp 2377 2384
imp 271 2385
imp 229 2386
all 2387
+ 690 1
= 2389 5
imp 2390 89
all 2391
imp 2392 89
= 1021 521
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
imp 518 2398
imp 2399 89
imp 2400 650
imp 511 2401
all 2402
all 2403
imp 2404 89
all 2405
imp 2406 89
imp 2393 2407
imp 271 2408
imp 229 2409
all 2410
all 2411
spec 663 127 832
spec 2412 112 2413
spec 2388 17 2414
spec 2372 1 2415
mp 229 2416 832
mp 2276 2417 832
= 2346 2277
imp 2419 89
all 2420
imp 2421 89
= 2358 2291
imp 2423 89
all 2424
imp 2425 89
imp 2296 2362
imp 2426 2427
= 2373 17
imp 2429 89
all 2430
imp 2431 89
imp 108 2377
imp 2432 2433
all 2434
+ 127 5
spec 125 127 832
spec 2435 2436 2437
spec 2428 1 2438
= 2436 2436
spec 2420 5 832
refl 2436
law 2442
mp 2440 2441 2443
intro 2444
mp 2422 2439 2445
mp 2282 2446 832
mp 2350 2418 2447
* 907 5
s 2449
= 1123 2450
imp 2451 89
all 2452
imp 2453 89
* 1 2450
+ 2455 364
= 17 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2454 2461
imp 2462 89
imp 1473 325
imp 1261 2464
all 2465
all 2466
imp 2467 89
imp 2463 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
* 563 112
s 2477
= 562 2478
imp 2479 89
all 2480
imp 2481 89
* 1 2478
+ 2483 127
= 5 2484
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 2482 2489
imp 2490 89
= 127 941
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
imp 939 2496
imp 2497 89
= 112 941
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
imp 939 2503
imp 2504 89
imp 2498 2505
imp 2326 2506
all 2507
all 2508
imp 2509 89
imp 2491 2510
imp 2511 89
imp 2512 89
all 2513
imp 2354 416
imp 229 2515
all 2516
= 8 512
imp 2518 89
all 2519
imp 2520 89
imp 2521 497
imp 229 2522
all 2523
* 907 127
s 2525
= 169 2526
imp 2527 89
all 2528
imp 2529 89
* 1 2526
+ 2531 17
= 5 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2530 2537
imp 2538 89
= 364 521
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
imp 518 2544
imp 2545 89
imp 2546 535
imp 1261 2547
all 2548
all 2549
imp 2550 89
imp 2539 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 264 2556
imp 2524 2557
imp 493 2558
imp 264 368
imp 229 2560
all 2561
= 5 2103
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 2101 2567
imp 2568 89
= 512 692
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 689 2574
imp 2575 89
= 112 692
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
imp 689 2581
imp 2582 89
imp 2576 2583
imp 511 2584
all 2585
all 2586
imp 2587 89
imp 2569 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 363 2593
imp 2562 2594
imp 359 2595
all 2596
spec 551 1 832
spec 550 5 2598
spec 2597 112 2599
spec 2559 17 2600
mp 225 2601 832
mp 2517 2602 832
= 2292 17
imp 2604 89
all 2605
imp 2606 89
= 113 2291
imp 2608 89
all 2609
imp 2610 89
+ 519 127
= 128 2612
imp 2613 89
all 2614
imp 2615 89
+ 2612 1
= 2617 5
imp 2618 89
all 2619
imp 2620 89
imp 2621 635
imp 2616 2622
= 2346 17
imp 2624 89
all 2625
imp 2626 89
imp 108 2350
imp 2627 2628
all 2629
spec 125 17 832
spec 2630 2277 2631
spec 2623 5 2632
+ 17 364
= 2634 2277
spec 2609 364 832
+ 1 112
= 113 2637
spec 15 17 832
spec 2638 364 2639
mp 2635 2636 2640
intro 2641
mp 2611 2633 2642
mp 2607 2643 832
mp 117 2603 2644
+ 907 1
* 833 5
s 2647
= 2646 2648
imp 2649 89
all 2650
imp 2651 89
* 1 2648
+ 2653 512
= 17 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 2652 2659
imp 2660 89
= 169 723
imp 2662 89
all 2663
imp 2664 89
imp 1496 325
imp 2665 2666
all 2667
all 2668
imp 2669 89
imp 2661 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
spec 2676 1 832
imp 732 2505
imp 2326 2680
all 2681
all 2682
imp 2683 89
imp 2491 2684
imp 2685 89
spec 2471 17 832
mp 2491 832 832
= 665 690
imp 2689 89
all 2690
imp 2691 89
= 364 1365
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
imp 1363 2697
imp 2698 89
= 127 1365
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
imp 1363 2704
imp 2705 89
imp 2699 2706
imp 2692 2707
= 364 692
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
imp 689 2713
imp 2714 89
imp 2576 2715
imp 2665 2716
all 2717
spec 2718 5 832
spec 2708 1 2719
mp 2326 2720 832
* 283 723
s 2722
= 7 2723
imp 2724 89
all 2725
imp 2726 89
* 1 2723
+ 2728 5
= 889 2729
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 2727 2734
imp 2735 89
imp 2736 2699
imp 2692 2737
imp 1496 2576
imp 2665 2739
all 2740
spec 2741 5 832
spec 2738 1 2742
mp 2326 2743 832
mp 732 2744 832
mp 2498 2721 2745
intro 2746
intro 2747
gen 2748
gen 2749
mp 2683 2688 2750
intro 2751
mp 2686 2687 2752
intro 2753
mp 2473 2679 2754
intro 2755
intro 2756
mp 2509 832 832
intro 2758
intro 2759
mp 2511 832 2760
intro 2761
dne 2762
mp 2509 2757 2763
intro 2764
intro 2688
intro 2766
mp 2511 832 2767
intro 2768
dne 2769
mp 2491 2765 2770
intro 2771
mp 2512 2772 832
mp 2678 832 2773
intro 2774
gen 2775
mp 2514 2645 2776
intro 2777
dne 2778
mp 2476 832 2779
intro 2780
gen 2781
mp 2345 2448 2782
intro 2783
dne 2784
intro 2785
mp 2282 832 832
intro 2787
intro 2788
mp 2284 832 2789
intro 2790
dne 2791
mp 2282 2786 2792
intro 2793
mp 2276 832 832
intro 2795
intro 2796
mp 2284 832 2797
intro 2798
dne 2799
mp 2276 2794 2800
intro 2801
mp 2285 832 832
intro 2803
intro 2804
mp 2287 832 2805
intro 2806
dne 2807
mp 2285 2802 2808
intro 2809
mp 229 832 832
intro 2811
intro 2812
mp 2287 832 2813
intro 2814
dne 2815
mp 229 2810 2816
intro 2817
mp 2288 2818 832
mp 2339 832 2819
intro 2820
gen 2821
mp 2290 2307 2822
intro 2823
dne 2824
gen 2825
gen 2826
gen 2827
gen 2828
mp 716 2273 2829
intro 2830
= 169 127
imp 2832 89
all 2833
imp 2834 89
imp 699 2505
imp 2835 2836
all 2837
all 2838
imp 2839 89
all 2840
imp 2841 89
imp 264 2842
all 2843
= 25 17
imp 2845 89
all 2846
imp 2847 89
spec 2843 5 832
spec 92 5 832
mp 2848 2849 2850
intro 2851
= 169 561
imp 2853 89
all 2854
imp 2855 89
imp 2856 2836
all 2857
all 2858
imp 2859 89
all 2860
imp 2861 89
imp 423 2862
imp 2843 2863
all 2864
= 2 17
imp 2866 89
all 2867
imp 2868 89
= 169 0
imp 2870 89
all 2871
imp 2872 89
imp 2873 651
all 2874
all 2875
imp 2876 89
all 2877
imp 2878 89
imp 2869 2879
ind 2843
= 0 318
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
imp 307 2886
imp 2887 89
imp 948 2888
imp 2873 2889
all 2890
all 2891
spec 2877 0 832
= 169 17
imp 2894 89
all 2895
imp 2896 89
spec 181 5 832
= 665 0
imp 2899 89
all 2900
imp 2901 89
imp 97 1328
imp 2902 2903
= 562 17
imp 2905 89
all 2906
imp 2907 89
= 562 5
imp 2909 89
all 2910
imp 2911 89
imp 108 2912
imp 2908 2913
all 2914
spec 125 6 832
spec 2915 0 2916
spec 2904 5 2917
mp 2873 2918 832
spec 97 5 832
mp 2869 2919 2920
mp 2897 2898 2921
intro 2922
dne 2923
intro 2924
intro 2925
gen 2926
gen 2927
mp 2892 2893 2928
intro 2929
intro 2930
mp 2880 2881 2931
mp 264 832 832
= 169 563
imp 2934 89
all 2935
imp 2936 89
imp 732 535
imp 2937 2938
all 2939
all 2940
imp 2941 89
all 2942
imp 2943 89
imp 1372 89
all 2945
imp 699 89
all 2947
imp 2948 89
= 723 318
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
imp 307 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
all 2959
spec 335 364 832
spec 2960 127 2961
spec 2949 5 2962
= 169 907
imp 2964 89
all 2965
imp 2966 89
imp 1473 2583
imp 2967 2968
all 2969
all 2970
imp 2971 89
all 2972
imp 2973 89
* 561 364
s 2975
= 169 2976
imp 2977 89
all 2978
imp 2979 89
* 1 2976
+ 2981 17
= 5 2982
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 2980 2987
imp 2988 89
imp 2715 2583
imp 683 2990
all 2991
all 2992
imp 2993 89
imp 2989 2994
imp 2995 89
imp 2996 89
all 2997
= 216 364
imp 2999 89
all 3000
imp 3001 89
= 59 512
imp 3003 89
all 3004
imp 3005 89
imp 2354 3006
imp 229 3007
all 3008
* 563 512
s 3010
= 169 3011
imp 3012 89
all 3013
imp 3014 89
* 1 3011
+ 3016 17
= 5 3017
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 3015 3022
imp 3023 89
= 512 725
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 722 3029
imp 3030 89
= 112 725
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 722 3036
imp 3037 89
imp 3031 3038
imp 2326 3039
all 3040
all 3041
imp 3042 89
imp 3024 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 2354 3048
imp 3009 3049
imp 3002 3050
= 216 512
imp 3052 89
all 3053
imp 3054 89
imp 264 1117
imp 229 3056
all 3057
= 5 2075
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 2074 3063
imp 3064 89
= 519 1466
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
imp 1464 3070
imp 3071 89
= 112 1466
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 1464 3077
imp 3078 89
imp 3072 3079
imp 511 3080
all 3081
all 3082
imp 3083 89
imp 3065 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 2521 3089
imp 3058 3090
imp 3055 3091
all 3092
= 690 521
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 518 3098
imp 3099 89
imp 3100 535
imp 511 3101
all 3102
all 3103
imp 3104 89
imp 507 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 264 3110
imp 500 3111
imp 493 3112
all 3113
all 3114
spec 551 5 832
spec 3115 112 3116
spec 3093 17 3117
spec 3051 1 3118
mp 359 3119 832
= 8 519
imp 3121 89
all 3122
imp 3123 89
imp 3124 3006
imp 229 3125
spec 3126 1 832
mp 229 3127 832
= 128 512
imp 3129 89
all 3130
imp 3131 89
= 25 364
imp 3133 89
all 3134
imp 3135 89
imp 2350 108
imp 3136 3137
spec 125 1 832
spec 124 112 3139
spec 3138 364 3140
mp 363 3141 832
mp 3132 3142 832
mp 2521 3128 3143
intro 3144
intro 3145
gen 3146
mp 371 3120 3147
= 2373 127
imp 3149 89
all 3150
imp 3151 89
imp 2393 108
imp 1637 3153
spec 124 512 3139
spec 3154 112 3155
* 561 519
s 3157
= 7 3158
imp 3159 89
all 3160
imp 3161 89
* 1 3158
+ 3163 5
= 690 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3162 3169
imp 3170 89
= 8 690
imp 3172 89
all 3173
imp 3174 89
imp 3171 3175
= 8 723
imp 3177 89
all 3178
imp 3179 89
imp 732 3180
all 3181
= 8 889
imp 3183 89
all 3184
imp 3185 89
imp 2063 3186
all 3187
all 3188
spec 556 512 832
spec 3189 364 3190
spec 3182 17 3191
spec 3176 1 3192
mp 1372 3193 832
mp 3124 3156 3194
mp 3152 3195 832
mp 363 3148 3196
imp 1496 3038
imp 837 3198
all 3199
all 3200
imp 3201 89
all 3202
imp 3203 89
spec 3202 1 832
= 5 364
imp 3206 89
= 665 519
imp 3208 89
all 3209
imp 3210 89
= 512 2201
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 2200 3216
imp 3217 89
= 127 2201
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
imp 2200 3223
imp 3224 89
imp 3218 3225
imp 3211 3226
= 364 1466
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 1464 3232
imp 3233 89
imp 3072 3234
imp 1261 3235
all 3236
spec 3237 5 832
spec 3227 1 3238
mp 683 3239 832
* 283 889
s 3241
= 7 3242
imp 3243 89
all 3244
imp 3245 89
* 1 3242
+ 3247 5
= 1021 3248
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 3246 3253
imp 3254 89
imp 3255 3218
imp 3211 3256
imp 1520 3072
imp 1261 3258
all 3259
spec 3260 5 832
spec 3257 1 3261
mp 683 3262 832
mp 1473 3263 832
mp 2715 3240 3264
intro 3265
= 25 512
imp 3267 89
all 3268
imp 3269 89
spec 1641 364 1642
spec 1648 364 1649
mp 2967 3272 832
mp 3270 3271 3273
mp 3207 3274 832
mp 683 3266 3275
mp 2583 832 3276
intro 3277
* 6 690
s 3279
= 169 3280
imp 3281 89
all 3282
imp 3283 89
* 1 3280
+ 3285 17
= 127 3286
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
imp 3284 3291
imp 3292 89
subst 1693 5 364 832 1695
* 907 723
s 3295
= 7 3296
imp 3297 89
all 3298
imp 3299 89
* 1 3296
+ 3301 5
= 889 3302
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
imp 3300 3307
imp 3308 89
* 833 690
s 3310
= 7 3311
imp 3312 89
all 3313
imp 3314 89
* 1 3311
+ 3316 5
= 127 3317
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
imp 3315 3322
imp 3323 89
= 562 3296
imp 3325 89
all 3326
imp 3327 89
+ 3301 127
= 889 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
imp 3328 3334
imp 3335 89
* 833 889
s 3337
= 1123 3338
imp 3339 89
all 3340
imp 3341 89
* 1 3338
+ 3343 364
= 1021 3344
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
imp 3342 3349
imp 3350 89
= 7 3338
imp 3352 89
all 3353
imp 3354 89
+ 3343 5
= 1021 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3355 3361
imp 3362 89
= 127 1
imp 3363 3364
imp 3351 3365
* 884 1021
s 3367
= 169 3368
imp 3369 89
all 3370
imp 3371 89
* 1 3368
+ 3373 17
= 1068 3374
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
imp 3372 3379
imp 3380 89
= 7 3368
imp 3382 89
all 3383
imp 3384 89
+ 3373 5
= 1068 3386
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 3385 3391
imp 3392 89
imp 3393 104
imp 3381 3394
all 3395
* 283 1068
s 3397
= 169 3398
imp 3399 89
all 3400
imp 3401 89
* 1 3398
+ 3403 17
= 1551 3404
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
imp 3402 3409
imp 3410 89
= 7 3398
imp 3412 89
all 3413
imp 3414 89
+ 3403 5
= 1551 3416
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
imp 3415 3421
imp 3422 89
imp 3423 104
imp 3411 3424
all 3425
all 3426
= 1572 462
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 460 3432
imp 3433 89
= 1572 617
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 616 3439
imp 3440 89
imp 3441 104
imp 3434 3442
all 3443
all 3444
all 3445
spec 630 723 832
spec 3446 690 3447
spec 3427 364 3448
spec 3396 112 3449
spec 3366 1 3450
mp 3336 3451 832
mp 3309 3452 832
subst 3324 112 1 3453 832
intro 3454
* 6 889
s 3456
= 169 3457
imp 3458 89
all 3459
imp 3460 89
* 1 3457
+ 3462 17
= 1021 3463
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 3461 3468
imp 3469 89
= 1 512
refl 364
law 3472
subst 3471 364 5 3294 3473
subst 3470 5 364 3474 832
mp 3309 3455 3475
subst 3293 364 5 3294 3476
mp 2583 832 3477
intro 3478
mp 3207 3278 3479
intro 3480
dne 3481
intro 3482
intro 3483
gen 3484
gen 3485
mp 2971 3205 3486
intro 3487
intro 3488
mp 2993 832 832
intro 3490
intro 3491
mp 2995 832 3492
intro 3493
dne 3494
mp 2993 3489 3495
intro 3496
mp 2989 832 832
intro 3498
intro 3499
mp 2995 832 3500
intro 3501
dne 3502
mp 2989 3497 3503
intro 3504
mp 2996 3505 832
mp 3204 832 3506
intro 3507
gen 3508
mp 2998 3197 3509
intro 3510
dne 3511
mp 2974 832 3512
intro 3513
gen 3514
mp 2946 2963 3515
intro 3516
dne 3517
mp 2944 832 3518
intro 3519
gen 3520
mp 2841 2933 3521
intro 3522
dne 3523
intro 3524
= 25 168
imp 3526 89
all 3527
imp 3528 89
imp 186 108
imp 3529 3530
spec 124 193 3139
spec 3531 17 3532
spec 102 1 832
mp 102 3533 3534
mp 423 3535 832
mp 264 3525 3536
intro 3537
intro 3538
gen 3539
mp 2865 2932 3540
mp 2844 2852 3541
intro 3542
intro 3543
intro 3544
gen 3545
gen 3546
gen 3547
gen 3548
mp 664 2831 3549
intro 3550
+ 470 5
= 3552 364
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
imp 616 3557
imp 3558 89
+ 470 17
= 3560 364
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
imp 460 3565
imp 3566 89
= 665 2976
imp 3568 89
all 3569
imp 3570 89
* 2976 1
+ 3572 112
= 3573 512
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
imp 3571 3578
imp 3579 89
= 7 2976
imp 3581 89
all 3582
imp 3583 89
+ 3572 5
= 3585 512
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 3584 3590
imp 3591 89
imp 3592 1638
imp 3580 3593
* 3011 1
+ 3595 17
= 3596 519
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
imp 3015 3601
imp 3602 89
= 7 3011
imp 3604 89
all 3605
imp 3606 89
+ 3595 5
= 3608 519
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
imp 3607 3613
imp 3614 89
imp 3615 104
imp 3603 3616
all 3617
= 587 690
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
imp 586 3623
imp 3624 89
= 289 690
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
imp 287 3630
imp 3631 89
imp 3632 104
imp 3625 3633
all 3634
all 3635
spec 606 127 832
spec 3636 302 3637
spec 3618 5 3638
spec 3594 1 3639
+ 2981 5
= 512 3641
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
imp 3584 3646
imp 3647 89
imp 3648 3592
* 514 1
+ 3650 5
= 3651 519
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
imp 518 3656
imp 3657 89
imp 528 3658
all 3659
= 690 318
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 307 3665
imp 3666 89
= 309 690
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
imp 307 3672
imp 3673 89
imp 3667 3674
all 3675
all 3676
spec 611 127 832
spec 3677 112 3678
spec 3660 17 3679
spec 3649 5 3680
mp 469 3681 832
mp 3567 3640 3682
spec 3649 1 3680
mp 624 3684 832
mp 3559 3683 3685
intro 3686
intro 3687
gen 3688
gen 3689
gen 3690
gen 3691
gen 3692
mp 631 3551 3693
intro 3694
mp 307 832 832
intro 3696
intro 3697
mp 324 832 3698
intro 3699
dne 3700
mp 307 832 3701
mp 322 832 832
intro 3703
intro 3704
mp 324 832 3705
intro 3706
dne 3707
spec 3562 1 832
* 428 5
+ 3710 17
= 3711 1
= 1 364
refl 127
law 3714
subst 3713 127 318 832 3715
= 3711 42
= 470 461
spec 66 303 832
spec 3718 1 3719
refl 309
law 3721
subst 3717 308 317 3720 3722
subst 3712 318 127 3716 3723
mp 310 3709 3724
intro 3725
mp 3564 832 3726
intro 3727
gen 3728
mp 321 3708 3729
intro 3730
dne 3731
mp 313 3702 3732
intro 3733
intro 3734
gen 3735
gen 3736
gen 3737
gen 3738
mp 612 3695 3739
intro 3740
imp 573 89
all 3742
= 112 17
+ 568 17
= 569 3745
+ 1 127
= 3747 2637
= 127 112
imp 3748 3749
+ 1 364
= 3751 13
= 364 5
imp 3752 3753
all 3754
spec 46 112 832
spec 3755 17 3756
spec 3750 568 3757
* 563 17
+ 3759 127
= 3760 1
= 512 1
* 563 1
+ 3763 112
+ 3759 112
= 3764 3765
= 1 5
imp 264 1638
imp 121 3768
spec 214 5 832
spec 3769 1 3770
= 665 563
imp 3772 89
all 3773
imp 3774 89
= 562 907
imp 3776 89
all 3777
imp 3778 89
+ 2308 112
= 3780 512
+ 3763 127
= 3782 512
imp 3783 204
imp 3781 3784
imp 3779 3785
= 1123 833
imp 3787 89
all 3788
imp 3789 89
+ 2449 127
= 3791 519
* 907 1
+ 3793 364
= 3794 519
imp 3795 204
imp 3792 3796
imp 3790 3797
all 3798
= 2646 884
imp 3800 89
all 3801
imp 3802 89
+ 2647 364
= 3804 690
* 833 1
+ 3806 17
= 3807 690
imp 3808 204
imp 3805 3809
imp 3803 3810
all 3811
all 3812
= 562 977
imp 3814 89
all 3815
imp 3816 89
* 884 5
+ 3818 112
= 3819 723
* 884 1
+ 3821 17
= 3822 723
imp 3823 204
imp 3820 3824
imp 3817 3825
all 3826
all 3827
all 3828
= 569 889
= 572 889
imp 3831 204
imp 3830 3832
imp 567 3833
all 3834
all 3835
all 3836
all 3837
spec 581 364 832
spec 3838 127 3839
spec 3829 17 3840
spec 3813 112 3841
spec 3799 1 3842
spec 3786 5 3843
mp 3775 3844 832
mp 573 3845 832
mp 570 3846 832
mp 108 3771 3847
= 1123 907
imp 3849 89
all 3850
imp 3851 89
= 3760 512
= 3764 512
imp 3854 264
imp 3853 3855
imp 3852 3856
= 2646 833
imp 3858 89
all 3859
imp 3860 89
+ 2449 364
= 3862 519
+ 3793 127
= 3864 519
imp 3865 204
imp 3863 3866
imp 3861 3867
all 3868
= 1749 884
imp 3870 89
all 3871
imp 3872 89
+ 2647 512
= 3874 690
imp 3875 3809
imp 3873 3876
all 3877
all 3878
spec 3829 112 3840
spec 3879 17 3880
spec 3869 5 3881
spec 3857 1 3882
mp 567 3883 832
mp 570 3884 832
mp 573 3885 832
mp 204 3848 3886
subst 1693 5 1 3887 1695
refl 1
law 3889
subst 3767 1 5 3888 3890
refl 3745
law 3892
subst 3766 5 1 3891 3893
= 1 3780
refl 572
law 3896
subst 3895 572 364 832 3897
subst 3762 572 3745 3894 3898
subst 3761 364 3745 3899 832
mp 3746 3758 3900
mp 3744 832 3901
intro 3902
gen 3903
mp 3743 832 3904
intro 3905
dne 3906
mp 37 832 3907
intro 3908
gen 3909
mp 590 832 3910
intro 3911
dne 3912
intro 3913
mp 598 832 832
intro 3915
intro 3916
mp 600 832 3917
intro 3918
dne 3919
mp 598 3914 3920
intro 3921
mp 287 832 832
intro 3923
intro 3924
mp 600 832 3925
intro 3926
dne 3927
mp 287 3922 3928
intro 3929
mp 601 3930 832
intro 3931
mp 591 832 832
intro 3933
intro 3934
mp 593 832 3935
intro 3936
dne 3937
mp 591 3932 3938
intro 3939
mp 586 832 832
intro 3941
intro 3942
mp 593 832 3943
intro 3944
dne 3945
mp 586 3940 3946
intro 3947
mp 594 3948 832
intro 3949
intro 3950
gen 3951
gen 3952
gen 3953
gen 3954
mp 607 3741 3955
intro 3956
s 3760
+ 3958 1
= 3959 3760
imp 3960 89
all 3961
imp 3962 89
spec 181 569 832
+ 3780 1
= 3965 3760
imp 3966 89
all 3967
imp 3968 89
= 3959 3780
imp 3970 89
all 3971
imp 3972 89
* 907 112
+ 3974 364
s 3975
+ 3976 1
* 907 17
+ 3978 127
= 3977 3979
imp 3980 89
all 3981
imp 3982 89
+ 3979 1
= 3984 5
imp 3985 89
all 3986
imp 3987 89
= 3977 5
imp 3989 89
all 3990
imp 3991 89
imp 3988 3992
imp 3983 3993
* 833 127
+ 3995 512
s 3996
+ 3997 1
= 3998 17
imp 3999 89
all 4000
imp 4001 89
= 3998 5
imp 4003 89
all 4004
imp 4005 89
imp 108 4006
imp 4002 4007
all 4008
s 569
spec 125 4010 832
spec 4009 572 4011
spec 3994 569 4012
+ 3759 563
+ 4014 1
= 4015 3780
imp 4016 89
all 4017
imp 4018 89
= 3959 4014
imp 4020 89
all 4021
imp 4022 89
+ 3974 907
= 3977 4024
imp 4025 89
all 4026
imp 4027 89
+ 4024 1
= 4029 5
imp 4030 89
all 4031
imp 4032 89
imp 4033 3992
imp 4028 4034
+ 568 561
spec 4009 4036 4011
spec 4035 572 4037
+ 3759 561
+ 4039 1
= 4040 4014
imp 4041 89
all 4042
imp 4043 89
= 3959 4039
imp 4045 89
all 4046
imp 4047 89
+ 3974 563
= 3977 4049
imp 4050 89
all 4051
imp 4052 89
+ 4049 1
= 4054 5
imp 4055 89
all 4056
imp 4057 89
imp 4058 3992
imp 4053 4059
+ 568 283
spec 4009 4061 4011
spec 4060 4036 4062
= 4010 4061
= 3958 1
imp 4065 3992
spec 110 4010 832
spec 4066 4061 4067
= 1 4039
addS 568 112
law 4070
refl 4061
law 4072
subst 4069 4061 4010 4071 4073
mp 4064 4068 4074
mp 4048 4063 4075
+ 3759 1
= 4077 3759
imp 4078 89
all 4079
imp 4080 89
+ 3974 1
= 4082 3974
imp 4083 89
all 4084
imp 4085 89
= 1123 5
imp 4087 89
all 4088
imp 4089 89
+ 3974 5
= 4054 4091
imp 4092 89
all 4093
imp 4094 89
imp 4090 4095
imp 4086 4096
+ 3995 1
= 4098 3995
imp 4099 89
all 4100
imp 4101 89
+ 3995 17
+ 4103 1
+ 3995 5
= 4104 4105
imp 4106 89
all 4107
imp 4108 89
imp 108 4109
imp 4102 4110
all 4111
+ 1863 1
= 4113 112
imp 4114 89
all 4115
imp 4116 89
+ 1863 17
+ 4118 1
= 4119 135
imp 4120 89
all 4121
imp 4122 89
imp 108 4123
imp 4117 4124
all 4125
all 4126
spec 144 568 832
spec 4127 568 4128
spec 4112 283 4129
spec 4097 561 4130
spec 92 568 832
mp 4081 4131 4132
mp 567 4133 832
mp 4044 4076 4134
mp 4023 4038 4135
+ 2308 1
= 4137 3780
imp 4138 89
all 4139
imp 4140 89
= 4015 2308
imp 4142 89
all 4143
imp 4144 89
= 4029 3978
imp 4146 89
all 4147
imp 4148 89
+ 3978 1
= 4150 5
imp 4151 89
all 4152
imp 4153 89
imp 4154 4033
imp 4149 4155
+ 3995 833
+ 4157 1
= 4158 17
imp 4159 89
all 4160
imp 4161 89
= 4158 5
imp 4163 89
all 4164
imp 4165 89
imp 108 4166
imp 4162 4167
all 4168
spec 125 4036 832
spec 4169 571 4170
spec 4156 572 4171
* 563 168
+ 4173 1
= 4174 2308
imp 4175 89
all 4176
imp 4177 89
= 4015 4173
imp 4179 89
all 4180
imp 4181 89
* 907 283
= 4029 4183
imp 4184 89
all 4185
imp 4186 89
+ 4183 1
= 4188 5
imp 4189 89
all 4190
imp 4191 89
imp 4192 4033
imp 4187 4193
* 561 6
spec 4169 4195 4170
spec 4194 571 4196
= 4036 4195
= 4014 1
imp 4199 4033
spec 110 4036 832
spec 4200 4195 4201
= 1 4173
mulS 561 5
law 4204
refl 4195
law 4206
subst 4203 4195 4036 4205 4207
mp 4198 4202 4208
mp 4182 4197 4209
= 1123 563
imp 4211 89
all 4212
imp 4213 89
= 2646 907
imp 4215 89
all 4216
imp 4217 89
= 4188 2449
imp 4219 89
all 4220
imp 4221 89
imp 1328 4222
imp 4218 4223
= 1749 833
imp 4225 89
all 4226
imp 4227 89
* 833 17
+ 4229 1
= 4230 2647
imp 4231 89
all 4232
imp 4233 89
imp 108 4234
imp 4228 4235
all 4236
= 1762 112
imp 4238 89
all 4239
imp 4240 89
* 884 17
+ 4242 1
= 4243 148
imp 4244 89
all 4245
imp 4246 89
imp 108 4247
imp 4241 4248
all 4249
all 4250
spec 157 561 832
spec 4251 561 4252
spec 4237 6 4253
spec 4224 1 4254
spec 92 561 832
mp 4214 4255 4256
mp 186 4257 832
mp 4178 4210 4258
mp 4145 4172 4259
= 572 572
spec 4139 17 832
mp 4261 4262 3897
intro 4263
mp 4141 4260 4264
mp 4019 4136 4265
mp 3973 4013 4266
= 572 569
= 3780 1
imp 4269 3988
spec 110 572 832
spec 4270 569 4271
= 1 3760
refl 569
law 4274
subst 4273 569 364 832 4275
subst 4269 364 569 4276 832
mp 4268 4272 4277
mp 3969 4267 4278
mp 3963 3964 4279
intro 4280
imp 204 89
spec 559 1 832
spec 558 5 4283
mp 4282 4284 832
mp 186 4281 4285
intro 4286
dne 4287
intro 4288
intro 4289
intro 4290
gen 4291
gen 4292
gen 4293
gen 4294
gen 4295
gen 4296
mp 582 3957 4297
intro 4298
imp 3767 89
spec 210 1 832
spec 209 5 4301
imp 272 264
spec 206 5 832
spec 4303 1 4304
mp 200 4305 832
mp 204 4302 4306
imp 1638 121
spec 110 5 832
spec 4308 1 4309
subst 3767 1 5 832 3890
mp 104 4310 4311
mp 108 832 4312
intro 4313
mp 4300 4307 4314
intro 4315
gen 4316
gen 4317
mp 560 4299 4318
intro 4319
+ 5 317
= 4321 127
spec 3134 317 832
* 5 428
+ 17 4324
= 4325 1
= 25 42
spec 15 5 832
spec 4327 317 4328
subst 4326 318 127 3716 4329
mp 4322 4323 4330
intro 4331
mp 3136 832 4332
intro 4333
gen 4334
mp 321 3708 4335
intro 4336
dne 4337
intro 4338
gen 4339
gen 4340
gen 4341
gen 4342
mp 557 4320 4343
intro 4344
= 7 127
imp 4346 89
all 4347
imp 4348 89
* 6 364
s 4350
* 4351 1
* 2976 17
s 4353
= 4352 4354
imp 4355 89
all 4356
imp 4357 89
imp 4349 4358
all 4359
imp 4360 89
all 4361
imp 204 368
imp 229 4363
all 4364
* 6 512
s 4366
* 4367 1
* 1359 17
s 4369
= 4368 4370
imp 4371 89
all 4372
imp 4373 89
imp 423 4374
all 4375
imp 4376 89
all 4377
imp 4378 89
imp 4365 4379
imp 359 4380
spec 442 17 832
spec 4381 5 4382
mp 493 4383 832
mp 500 4384 832
+ 2981 112
= 5 4386
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
imp 3571 4391
imp 4392 89
imp 699 2583
imp 683 4394
all 4395
all 4396
imp 4397 89
imp 4393 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
s 3710
* 427 364
+ 4405 17
* 4404 4406
+ 364 4407
= 4408 462
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
imp 460 4413
imp 4414 89
* 3011 112
s 4416
* 3010 519
+ 4418 127
* 4417 4419
+ 519 4420
= 4421 521
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
imp 518 4426
imp 4427 89
imp 528 4428
imp 511 4429
all 4430
all 4431
imp 4432 89
imp 4415 4433
imp 4434 89
s 308
* 302 127
+ 4437 5
* 4436 4438
+ 127 4439
spec 4401 4440 832
= 25 427
imp 4442 89
all 4443
imp 4444 89
imp 121 1647
spec 175 5 832
spec 4446 302 4447
= 128 427
imp 4449 89
all 4450
imp 4451 89
= 25 127
imp 4453 89
all 4454
imp 4455 89
= 113 364
imp 4457 89
all 4458
imp 4459 89
imp 2350 121
imp 4460 4461
= 128 17
imp 4463 89
all 4464
imp 4465 89
imp 108 635
imp 4466 4467
all 4468
spec 125 5 832
spec 4469 112 4470
spec 4462 302 4471
mp 4456 4472 832
+ 1218 1
= 4474 427
imp 4475 89
all 4476
imp 4477 89
= 128 1218
imp 4479 89
all 4480
imp 4481 89
* 51 364
= 2346 4483
imp 4484 89
all 4485
imp 4486 89
+ 4483 1
= 4488 5
imp 4489 89
all 4490
imp 4491 89
imp 4492 2350
imp 4487 4493
= 2358 17
imp 4495 89
all 4496
imp 4497 89
imp 108 2362
imp 4498 4499
all 4500
spec 125 112 832
spec 4501 1195 4502
spec 4494 302 4503
= 112 1195
imp 3364 2350
spec 110 112 832
spec 4506 1195 4507
= 1 1218
spec 56 112 832
refl 1195
law 4511
subst 4509 1195 112 4510 4512
mp 4505 4508 4513
mp 4482 4504 4514
= 128 127
imp 4516 89
all 4517
imp 4518 89
= 216 283
imp 4520 89
all 4521
imp 4522 89
= 216 561
imp 4524 89
all 4525
imp 4526 89
= 4488 568
imp 4528 89
all 4529
imp 4530 89
imp 2350 4531
imp 4527 4532
= 216 563
imp 4534 89
all 4535
imp 4536 89
+ 1233 1
= 4538 2308
imp 4539 89
all 4540
imp 4541 89
imp 108 4542
imp 4537 4543
all 4544
= 4538 148
imp 4546 89
all 4547
imp 4548 89
imp 108 4549
imp 493 4550
all 4551
all 4552
spec 157 51 832
spec 4553 168 4554
spec 4545 112 4555
spec 4533 112 4556
spec 220 17 832
mp 4523 4557 4558
spec 92 112 832
mp 4519 4559 4560
mp 4478 4515 4561
mp 4452 4473 4562
mp 4445 4448 4563
mp 460 832 4564
* 1 4438
+ 4566 127
* 4567 303
+ 4568 5
= 4440 4569
spec 4410 4567 832
s 470
* 4572 4406
+ 364 4573
* 1 4406
+ 4575 364
* 4576 428
+ 4577 17
= 4574 4578
s 3572
* 2975 512
+ 4581 5
* 4580 4582
+ 512 4583
* 1 4582
+ 4585 512
* 4586 2976
+ 4587 5
= 4584 4588
all 4589
s 3595
* 3010 17
+ 4592 5
* 4591 4593
+ 17 4594
* 1 4593
+ 4596 17
* 4597 3011
+ 4598 5
= 4595 4599
all 4600
all 4601
spec 455 302 832
spec 4602 127 4603
spec 4590 5 4604
spec 4579 1 4605
mp 4570 4571 4606
intro 4607
mp 4412 4565 4608
intro 4609
mp 4415 832 4610
= 3650 4420
imp 4612 89
all 4613
imp 4614 89
* 2038 1
= 4616 5
imp 4617 89
all 4618
imp 4619 89
+ 690 5
= 4621 2075
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
imp 2074 4626
imp 4627 89
imp 4620 4628
imp 2082 4629
+ 4581 112
* 4354 4631
= 169 2084
imp 4633 89
all 4634
imp 4635 89
+ 2089 17
= 723 4637
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 4636 4642
imp 4643 89
* 2084 1
= 4645 5
imp 4646 89
all 4647
imp 4648 89
+ 723 5
= 4650 4637
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
imp 4636 4655
imp 4656 89
imp 4649 4657
imp 4644 4658
all 4659
= 169 2723
imp 4661 89
all 4662
imp 4663 89
+ 2728 17
= 889 4665
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
imp 4664 4670
imp 4671 89
* 2723 1
= 4673 5
imp 4674 89
all 4675
imp 4676 89
+ 889 5
= 4678 4665
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 4664 4683
imp 4684 89
imp 4677 4685
imp 4672 4686
all 4687
all 4688
= 1021 462
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
imp 460 4694
imp 4695 89
+ 1021 5
= 4697 462
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 460 4702
imp 4703 89
imp 474 4704
imp 4696 4705
all 4706
all 4707
all 4708
spec 488 512 832
spec 4709 364 4710
spec 4689 5 4711
spec 4660 1 4712
spec 4630 4632 4713
mp 528 4714 832
= 3650 4417
imp 4716 89
all 4717
imp 4718 89
* 907 519
s 4720
* 4721 127
s 4722
= 4616 4723
imp 4724 89
all 4725
imp 4726 89
* 4723 5
= 4616 4728
imp 4729 89
all 4730
imp 4731 89
imp 4727 4732
= 4645 17
imp 4734 89
all 4735
imp 4736 89
= 4645 69
imp 4738 89
all 4739
imp 4740 89
imp 4737 4741
all 4742
spec 249 4351 832
spec 4743 4354 4744
spec 4733 4631 4745
= 7 512
imp 4747 89
all 4748
imp 4749 89
* 6 519
s 4751
* 4752 1
= 4753 4723
imp 4754 89
all 4755
imp 4756 89
imp 4750 4757
spec 4758 5 832
mp 511 4759 832
mp 4719 4746 4760
mp 4615 4715 4761
intro 4762
intro 4763
gen 4764
gen 4765
mp 4432 4611 4766
intro 4767
mp 4435 4441 4768
intro 4769
mp 4403 832 4770
intro 4771
gen 4772
mp 4362 4385 4773
intro 4774
dne 4775
intro 4776
intro 4777
intro 4778
gen 4779
gen 4780
gen 4781
gen 4782
mp 552 4345 4783
intro 4784
mp 460 832 832
intro 4786
intro 4787
mp 468 832 4788
intro 4789
dne 4790
mp 460 832 4791
mp 466 832 832
intro 4793
intro 4794
mp 468 832 4795
intro 4796
dne 4797
+ 512 17
= 4799 4386
imp 4800 89
all 4801
imp 4802 89
= 3572 17
imp 4804 89
all 4805
+ 519 112
+ 3016 127
= 4807 4808
imp 4809 89
all 4810
imp 4811 89
* 8 2976
+ 4813 112
= 4799 4814
spec 4810 8 832
* 18 3011
+ 4817 127
= 2637 4818
* 5 2976
+ 4820 112
= 1 519
refl 512
law 4823
subst 4822 512 4821 832 4824
* 17 3011
+ 4826 127
+ 4827 1
= 4828 4818
= 1 112
* 3011 5
= 1 4831
refl 3572
law 4833
subst 4832 3572 17 832 4834
refl 17
law 4836
subst 4830 17 3572 4835 4837
+ 4827 4831
= 4839 1
* 127 364
* 1 4841
* 1 364
* 5 4841
* 5 364
+ 4845 112
+ 4844 4846
+ 5 4847
+ 4843 4848
+ 4842 4849
+ 1 4850
= 1 4818
= 4818 1
+ 4844 4845
+ 5 4854
+ 4843 4855
+ 4842 4856
+ 1 4857
+ 4858 112
* 364 512
* 5 4860
* 5 512
* 17 4860
* 17 512
+ 4863 4864
+ 17 4865
+ 4862 4866
+ 4861 4867
+ 5 4868
+ 4869 127
= 4870 1
+ 4857 112
+ 1 4872
+ 4868 127
+ 5 4874
= 4875 8
= 4874 1
+ 4856 112
+ 4842 4878
+ 4867 127
+ 4861 4880
+ 4861 1
= 4881 4882
= 4880 1
+ 4855 112
+ 4843 4885
+ 4866 127
+ 4862 4887
+ 4862 1
= 4888 4889
= 4887 1
+ 4854 112
+ 5 4892
+ 4865 127
+ 17 4894
= 4895 25
+ 4865 1
+ 4864 1
+ 4863 4898
= 4897 4899
* 512 519
* 112 4901
+ 4902 5
+ 4903 1
+ 4902 8
= 4904 4905
all 4906
spec 23 4844 832
spec 4907 4845 4908
spec 4900 112 4909
refl 4893
law 4911
subst 4896 4892 4847 4910 4912
+ 4866 1
+ 17 4897
= 4914 4915
+ 112 8
= 159 4917
all 4918
spec 23 5 832
spec 4919 4854 4920
spec 4916 112 4921
subst 4891 4893 4848 4913 4922
refl 4886
law 4924
subst 4890 4885 4848 4923 4925
+ 4867 1
+ 4862 4914
= 4927 4928
* 17 519
+ 4930 5
+ 4931 1
+ 4930 8
= 4932 4933
all 4934
spec 23 4843 832
spec 4935 4855 4936
spec 4929 112 4937
subst 4884 4886 4849 4926 4938
refl 4879
law 4940
subst 4883 4878 4849 4939 4941
+ 4868 1
+ 4861 4927
= 4943 4944
* 17 4901
+ 4946 5
+ 4947 1
+ 4946 8
= 4948 4949
all 4950
spec 23 4842 832
spec 4951 4856 4952
spec 4945 112 4953
subst 4877 4879 4850 4942 4954
refl 4873
law 4956
subst 4876 4872 4850 4955 4957
+ 4869 1
+ 5 4943
= 4959 4960
spec 23 1 832
spec 22 4857 4962
spec 4961 112 4963
subst 4871 4873 4851 4958 4964
= 4818 3747
= 4817 1
+ 4841 364
+ 51 4968
* 13 4969
+ 5 17
+ 4860 512
+ 51 4972
* 4971 4973
= 4974 1
+ 4842 4843
+ 1 4976
+ 4977 4855
+ 4861 4862
+ 5 4979
+ 4980 4866
= 4981 1
+ 4976 4855
+ 1 4983
+ 4979 4866
+ 5 4985
= 4986 8
+ 4979 1
+ 4861 4889
= 4988 4989
spec 4951 4843 4952
spec 4990 4855 4991
refl 4984
law 4993
subst 4987 4983 4857 4992 4994
+ 4980 1
+ 5 4988
= 4996 4997
spec 22 4976 4962
spec 4998 4855 4999
subst 4982 4984 4858 4995 5000
* 1 4969
* 5 4969
+ 5002 5003
* 5 4973
* 17 4973
+ 5005 5006
= 5007 1
+ 4977 5003
+ 4980 5006
= 5010 4996
= 5006 1
* 5 51
* 5 4968
+ 5013 5014
* 17 51
* 17 4972
+ 5016 5017
= 5018 1
+ 5 5014
+ 17 5017
= 5021 25
+ 4860 1
* 17 5023
+ 4863 70
= 5024 5025
* 112 8
+ 148 238
= 5027 5028
all 5029
spec 74 5 832
spec 5030 4841 5031
spec 5026 364 5032
refl 5020
law 5034
subst 5022 5014 4854 5033 5035
+ 1 5017
= 5018 5037
spec 53 5 832
refl 5015
law 5040
subst 5038 5013 5 5039 5041
subst 5019 5020 4855 5036 5042
* 17 216
+ 5016 70
= 5044 5045
spec 5030 51 5031
spec 5046 4968 5047
subst 5012 5015 4855 5043 5048
refl 5009
law 5050
subst 5011 5003 4855 5049 5051
+ 1 5006
= 5007 5053
= 5005 1
* 1 4968
+ 52 5056
* 5 4972
+ 5013 5058
= 5059 1
+ 1 5056
+ 5 5058
= 5062 8
* 5 5023
+ 4861 59
= 5064 5065
spec 74 1 832
spec 73 4841 5067
spec 5066 364 5068
refl 5061
law 5070
subst 5063 5056 4976 5069 5071
+ 1 5058
= 5059 5073
spec 53 1 832
refl 5057
law 5076
subst 5074 52 1 5075 5077
subst 5060 5061 4977 5072 5078
* 5 216
+ 5013 59
= 5080 5081
spec 73 51 5067
spec 5082 4968 5083
subst 5055 5057 4977 5079 5084
refl 5004
law 5086
subst 5054 5002 4977 5085 5087
subst 5008 5009 4978 5052 5088
* 4971 1
+ 59 70
= 5090 5091
spec 80 1 832
spec 79 5 5093
spec 5092 4969 5094
subst 4975 5004 4978 5089 5095
subst 4975 4978 4858 5001 5096
* 13 2976
* 4971 3011
= 5099 5090
= 3011 1
+ 4968 51
+ 4972 51
= 5103 1
+ 51 364
+ 4841 5105
+ 4860 216
+ 51 5023
= 5107 5108
+ 4901 8
+ 4901 1
+ 5 5111
= 5110 5112
all 5113
spec 34 4841 832
spec 5114 51 5115
spec 5109 364 5116
+ 364 51
+ 4841 5118
+ 512 51
+ 4860 5120
= 5121 5023
+ 1 512
= 2358 5123
spec 15 364 832
spec 5124 51 5125
refl 5119
law 5127
subst 5122 5118 5105 5126 5128
+ 4972 1
+ 4860 2358
= 5130 5131
+ 4901 5
+ 5133 1
= 5134 5110
all 5135
spec 23 4841 832
spec 5136 364 5137
spec 5132 51 5138
subst 5104 5119 5106 5129 5139
subst 5104 5106 4969 5117 5140
s 4968
= 1 5103
+ 4968 0
s 5144
+ 4972 0
s 5146
= 5147 193
add0 4968
law 5149
refl 5145
law 5151
subst 5148 5144 4968 5150 5152
addS 4968 0
law 5154
subst 5104 5145 5142 5153 5155
refl 5102
law 5157
subst 5143 5102 5142 5156 5158
= 3011 193
= 3010 1
+ 51 127
* 5162 364
* 5105 512
= 5164 1
+ 364 4841
spec 5124 4841 5125
+ 4483 4841
* 51 512
+ 5169 4860
+ 1 4860
= 5170 5171
spec 56 364 832
refl 5168
law 5174
subst 5172 4483 364 5173 5175
* 5105 1
* 364 1
+ 55 5178
= 5177 5179
+ 51 5
* 5181 1
+ 55 59
= 5182 5183
all 5184
spec 80 51 832
spec 5185 127 5186
spec 5180 364 5187
subst 5165 5168 5166 5176 5188
subst 5165 5166 4968 5167 5189
* 1 512
= 3010 5191
= 563 1
+ 127 51
= 2346 3751
spec 15 127 832
spec 5195 51 5196
= 1 5118
= 5118 1
+ 127 0
s 5200
+ 364 0
s 5202
= 5203 193
add0 127
law 5205
refl 5201
law 5207
subst 5204 5200 127 5206 5208
addS 127 0
law 5210
subst 5199 5201 561 5209 5211
refl 5194
law 5213
subst 5198 5194 561 5212 5214
subst 5193 5194 5162 5197 5215
refl 2975
law 5217
subst 5192 561 5162 5216 5218
subst 5161 5163 4968 5190 5219
refl 2976
law 5221
subst 5160 2975 4968 5220 5222
subst 5101 5142 5102 5159 5223
subst 5101 5102 4969 5141 5224
refl 5098
law 5226
subst 5100 2976 4969 5225 5227
= 4817 3016
spec 4327 1 4328
refl 4813
law 5231
subst 5229 8 13 5230 5232
subst 4967 5098 4970 5228 5233
subst 4967 4970 4858 5097 5234
refl 4814
law 5236
subst 4966 4813 4858 5235 5237
subst 4853 4859 4851 4965 5238
subst 4852 4814 4851 5239 5237
+ 4848 4977
+ 4864 127
+ 4863 5242
+ 17 5243
+ 5244 4980
= 5245 1
+ 4843 4847
+ 4842 5247
+ 1 5248
+ 5 5249
+ 4862 5243
+ 4861 5251
+ 5 5252
+ 17 5253
= 5254 1
+ 5 5248
+ 1 5256
+ 17 5252
+ 5 5258
= 5259 8
= 5258 1
+ 5 5247
+ 4842 5262
+ 17 5251
+ 4861 5264
= 5265 4882
+ 17 4889
+ 4862 25
= 5267 5268
+ 5 113
= 4917 5270
all 5271
spec 34 5 832
spec 5272 4843 5273
spec 5269 4847 5274
refl 5263
law 5276
subst 5266 5262 4849 5275 5277
+ 17 4882
+ 4861 25
= 5279 5280
spec 5272 4842 5273
spec 5281 5247 5282
subst 5261 5263 4850 5278 5283
refl 5257
law 5285
subst 5260 5256 4850 5284 5286
spec 5272 1 5273
spec 32 5248 5288
subst 5255 5257 4851 5287 5289
+ 4847 4977
+ 5 5291
+ 5243 4980
+ 17 5293
= 5294 25
= 5293 1
+ 4843 4846
+ 4842 5297
+ 1 5298
+ 4844 5299
+ 4862 5242
+ 4861 5301
+ 5 5302
+ 4863 5303
= 5304 1
+ 4844 5298
+ 1 5306
+ 4863 5302
+ 5 5308
= 5309 8
= 5308 1
+ 4844 5297
+ 4842 5312
+ 4863 5301
+ 4861 5314
= 5315 4882
+ 4863 4889
+ 4863 1
+ 4862 5318
= 5317 5319
+ 4902 1
+ 5 5321
= 4905 5322
all 5323
spec 34 4844 832
spec 5324 4843 5325
spec 5320 4846 5326
refl 5313
law 5328
subst 5316 5312 5247 5327 5329
+ 4863 4882
+ 4861 5318
= 5331 5332
spec 5324 4842 5325
spec 5333 5297 5334
subst 5311 5313 5248 5330 5335
refl 5307
law 5337
subst 5310 5306 5248 5336 5338
+ 4863 8
+ 5 5318
= 5340 5341
spec 5324 1 5325
spec 5342 5298 5343
subst 5305 5307 5249 5339 5344
+ 4846 4977
+ 4844 5346
+ 5242 4980
+ 4863 5348
= 5349 5318
= 5348 1
+ 4843 112
+ 4842 5352
+ 1 5353
+ 4845 5354
+ 4862 127
+ 4861 5356
+ 5 5357
+ 4864 5358
= 5359 1
+ 4845 5353
+ 1 5361
+ 4864 5357
+ 5 5363
= 5364 8
= 5363 1
+ 4845 5352
+ 4842 5367
+ 4864 5356
+ 4861 5369
= 5370 4882
+ 4864 4889
+ 4862 4898
= 5372 5373
* 112 519
+ 5375 8
+ 5375 1
+ 5 5377
= 5376 5378
all 5379
spec 34 4845 832
spec 5380 4843 5381
spec 5374 112 5382
refl 5368
law 5384
subst 5371 5367 5297 5383 5385
+ 4864 4882
+ 4861 4898
= 5387 5388
spec 5380 4842 5381
spec 5389 5352 5390
subst 5366 5368 5298 5386 5391
refl 5362
law 5393
subst 5365 5361 5298 5392 5394
+ 4864 8
+ 5 4898
= 5396 5397
spec 5380 1 5381
spec 5398 5353 5399
subst 5360 5362 5299 5395 5400
+ 112 4977
+ 4845 5402
+ 127 4980
+ 4864 5404
= 5405 4898
= 5404 1
+ 112 4976
+ 1 5408
+ 127 4979
+ 5 5410
= 5411 8
= 5410 1
+ 112 4843
+ 4842 5414
+ 127 4862
+ 4861 5416
= 5417 4882
= 128 3747
spec 15 112 832
spec 5419 4843 5420
refl 5415
law 5422
subst 5418 5414 5352 5421 5423
+ 127 4882
+ 4861 128
= 5425 5426
+ 364 8
+ 5 2346
= 5428 5429
all 5430
spec 34 112 832
spec 5431 4842 5432
spec 5427 4843 5433
subst 5413 5415 5353 5424 5434
refl 5409
law 5436
subst 5412 5408 5353 5435 5437
+ 127 8
+ 5 128
= 5439 5440
spec 5431 1 5432
spec 5441 4976 5442
subst 5407 5409 5354 5438 5443
refl 5403
law 5445
subst 5406 5402 5354 5444 5446
+ 5242 1
+ 4864 128
= 5448 5449
+ 5375 5
+ 5451 1
= 5452 5376
all 5453
spec 23 4845 832
spec 5454 112 5455
spec 5450 4977 5456
subst 5351 5403 5355 5447 5457
subst 5351 5355 5299 5401 5458
refl 5347
law 5460
subst 5350 5346 5299 5459 5461
+ 5243 1
+ 4863 5448
= 5463 5464
spec 4907 4846 4908
spec 5465 4977 5466
subst 5296 5347 5300 5462 5467
subst 5296 5300 5249 5345 5468
refl 5292
law 5470
subst 5295 5291 5249 5469 5471
+ 5244 1
+ 17 5463
= 5473 5474
spec 4919 4847 4920
spec 5475 4977 5476
subst 5246 5292 5250 5472 5477
subst 5246 5250 4851 5290 5478
+ 4848 3572
+ 5244 4831
= 5481 5473
= 4831 1
* 4969 1
* 4973 5
= 5485 1
* 4968 1
+ 55 5487
* 4972 5
+ 758 5489
= 5490 1
+ 1 5487
+ 5 5489
= 5493 8
= 5489 1
* 4841 1
+ 5496 5178
* 4860 5
* 512 5
+ 5498 5499
= 5500 1
+ 4842 5178
+ 4861 5499
= 5503 4882
* 512 1
= 5505 5191
spec 66 364 832
spec 5506 1 5507
refl 5502
law 5509
subst 5504 5178 4843 5508 5510
+ 1 5499
= 5500 5512
= 5498 1
* 127 4843
* 364 4862
= 5516 1
* 1 127
* 5518 364
* 4845 1
* 5 5178
= 5520 5521
spec 86 1 832
spec 85 127 5523
spec 5522 364 5524
* 127 1
* 5526 364
* 364 5
* 5528 512
= 5529 5191
= 5178 4843
spec 66 127 832
spec 5531 1 5532
refl 5527
law 5534
subst 5530 5526 5518 5533 5535
= 1 5529
* 5528 1
* 364 59
= 5538 5539
* 5499 1
* 512 59
= 5541 5542
all 5543
spec 86 127 832
spec 5544 1 5545
spec 5540 364 5546
subst 5537 5527 5515 5547 5535
subst 5517 5527 5519 5536 5548
subst 5517 5519 4842 5525 5549
* 127 5178
* 364 5499
= 5552 5178
refl 5551
law 5554
subst 5553 5178 4843 5508 5555
* 4860 1
* 364 5505
= 5557 5558
spec 5544 364 5545
spec 5559 1 5560
subst 5514 5551 5515 5556 5561
subst 5514 5515 4842 5550 5562
refl 5497
law 5564
subst 5513 5496 4842 5563 5565
subst 5501 5502 4976 5511 5566
* 4972 1
+ 5557 5505
= 5568 5569
* 5133 1
* 4901 1
+ 5572 59
= 5571 5573
all 5574
spec 80 4841 832
spec 5575 364 5576
spec 5570 1 5577
subst 5495 5497 4976 5567 5578
refl 5492
law 5580
subst 5494 5487 4976 5579 5581
+ 1 5489
= 5490 5583
spec 56 1 832
refl 5488
law 5586
subst 5584 55 1 5585 5587
subst 5491 5492 4977 5582 5588
* 4973 1
+ 55 5568
= 5590 5591
spec 5185 4968 5186
spec 5592 1 5593
subst 5486 5488 4977 5589 5594
= 4831 64
subst 5596 2976 4969 5225 4834
subst 5483 5484 4977 5595 5597
refl 5480
law 5599
subst 5482 3572 4977 5598 5600
+ 1 4831
= 4839 5602
= 4827 1
= 4827 3747
= 4826 1
= 4826 70
refl 4820
law 5608
subst 5607 2976 4969 5225 5609
subst 5606 5003 4855 5049 5610
refl 4821
law 5612
subst 5605 4820 4855 5611 5613
subst 5604 4885 4848 4923 5614
+ 4821 3572
refl 5616
law 5617
subst 5603 4821 4848 5615 5618
subst 4840 5480 5241 5601 5619
subst 4840 5241 4851 5479 5620
subst 4840 4851 4814 5240 5621
subst 4829 3572 17 4838 5622
subst 4819 4821 512 4825 5623
mp 4815 4816 5624
intro 5625
mp 4812 832 5626
intro 5627
gen 5628
mp 4806 832 5629
intro 5630
dne 5631
mp 4803 832 5632
intro 5633
gen 5634
mp 465 4798 5635
intro 5636
dne 5637
mp 479 4792 5638
intro 5639
intro 5640
intro 5641
gen 5642
gen 5643
gen 5644
gen 5645
gen 5646
mp 489 4785 5647
intro 5648
* 127 112
+ 5650 17
* 666 5651
+ 112 5652
= 5653 1
* 5 112
* 1 5655
* 17 112
* 1 5657
* 112 112
* 17 5659
* 1 5660
+ 17 5657
+ 5 5662
+ 5661 5663
+ 5658 5664
+ 5656 5665
+ 64 5666
* 5 5651
+ 5668 112
* 5669 561
+ 5670 17
= 1 5671
= 5671 1
+ 5661 5662
+ 5658 5674
+ 5656 5675
+ 64 5676
+ 5677 5
* 5 17
* 17 127
* 5 5680
* 112 127
* 5 5682
* 127 127
* 112 5684
* 5 5685
+ 112 5682
+ 5686 5687
+ 5683 5688
+ 5681 5689
+ 5679 5690
+ 5691 17
= 5692 1
+ 5676 5
+ 64 5694
+ 5690 17
+ 5679 5696
+ 5679 1
= 5697 5698
= 5696 1
+ 5675 5
+ 5656 5701
+ 5689 17
+ 5681 5703
+ 5681 1
= 5704 5705
= 5703 1
+ 5674 5
+ 5658 5708
+ 5688 17
+ 5683 5710
+ 5683 1
= 5711 5712
= 5710 1
+ 5662 5
+ 5661 5715
+ 5687 17
+ 5686 5717
+ 5686 1
= 5718 5719
= 5717 1
+ 5 5657
+ 17 5722
+ 112 25
+ 17 113
= 5724 5725
all 5441
spec 34 17 832
spec 5727 5 5728
spec 5726 5657 5729
+ 5657 5
+ 17 5731
+ 5682 17
+ 112 5733
= 5734 113
+ 5682 1
+ 1 5682
= 5736 5737
spec 15 5657 832
spec 5738 5 5739
refl 5732
law 5741
subst 5735 5731 5722 5740 5742
+ 5687 1
+ 112 5736
= 5744 5745
+ 2436 1
= 5747 5439
all 5748
spec 23 17 832
spec 5749 5657 5750
spec 5746 5 5751
subst 5721 5732 5723 5743 5752
subst 5721 5723 5663 5730 5753
refl 5716
law 5755
subst 5720 5715 5663 5754 5756
+ 5688 1
+ 5686 5744
= 5758 5759
* 364 364
* 127 5761
* 17 5762
+ 5763 5
+ 5764 1
+ 5763 8
= 5765 5766
all 5767
spec 23 5661 832
spec 5768 5662 5769
spec 5760 5 5770
subst 5714 5716 5664 5757 5771
refl 5709
law 5773
subst 5713 5708 5664 5772 5774
+ 5689 1
+ 5683 5758
= 5776 5777
* 17 4841
+ 5779 5
+ 5780 1
+ 5779 8
= 5781 5782
all 5783
spec 23 5658 832
spec 5784 5674 5785
spec 5778 5 5786
subst 5707 5709 5665 5775 5787
refl 5702
law 5789
subst 5706 5701 5665 5788 5790
+ 5690 1
+ 5681 5776
= 5792 5793
* 112 364
* 17 5795
+ 5796 5
+ 5797 1
+ 5796 8
= 5798 5799
all 5800
spec 23 5656 832
spec 5801 5675 5802
spec 5794 5 5803
subst 5700 5702 5666 5791 5804
refl 5695
law 5806
subst 5699 5694 5666 5805 5807
+ 5691 1
+ 5679 5792
= 5809 5810
+ 5731 1
+ 5657 8
= 5812 5813
all 5814
spec 23 64 832
spec 5815 5676 5816
spec 5811 5 5817
subst 5693 5695 5667 5808 5818
= 5671 42
= 5670 1
+ 5658 17
+ 64 5822
+ 51 112
* 5823 5824
+ 5683 112
+ 5679 5826
* 5827 5162
= 5828 1
+ 64 5656
+ 5830 5675
+ 5679 5681
+ 5832 1
+ 5679 5705
= 5833 5834
spec 5815 5656 5816
spec 5835 5675 5836
* 64 5824
* 5822 5824
+ 5838 5839
* 5679 5162
* 5826 5162
+ 5841 5842
= 5843 1
+ 5830 5839
+ 5832 5842
= 5846 5833
= 5842 1
+ 5658 5661
+ 5849 5662
+ 5683 5686
+ 5851 1
+ 5683 5719
= 5852 5853
spec 5784 5661 5785
spec 5854 5662 5855
* 5658 5824
* 17 5824
+ 5857 5858
* 5683 5162
* 112 5162
+ 5860 5861
= 5862 1
+ 5849 5858
+ 5851 5861
= 5865 5852
= 5861 1
+ 5016 5657
* 112 51
+ 5869 5682
= 5870 5737
spec 53 17 832
refl 5868
law 5873
subst 5871 5016 17 5872 5874
* 112 216
+ 5869 238
= 5876 5877
* 127 8
* 127 5
+ 5880 5526
= 5879 5881
all 5882
spec 74 17 832
spec 5883 51 5884
spec 5878 112 5885
subst 5867 5868 5662 5875 5886
refl 5864
law 5888
subst 5866 5858 5662 5887 5889
+ 1 5861
= 5862 5891
= 5860 1
* 5658 51
* 5658 112
+ 5894 5895
* 5683 51
* 5683 127
+ 5897 5898
= 5899 1
+ 5658 5895
+ 5683 5898
= 5902 5712
= 5898 1
* 5657 112
* 1 5905
* 5682 127
* 5 5907
= 5908 59
* 5682 1
* 112 5526
= 5910 5911
* 5880 1
* 127 59
= 5913 5914
all 5915
spec 86 17 832
spec 5916 112 5917
spec 5912 112 5918
refl 5906
law 5920
subst 5909 5905 5660 5919 5921
* 5683 1
* 5 5910
= 5923 5924
spec 85 5657 5523
spec 5925 112 5926
subst 5904 5906 5661 5922 5927
refl 5901
law 5929
subst 5903 5895 5661 5928 5930
+ 1 5898
= 5899 5932
spec 53 5658 832
refl 5896
law 5935
subst 5933 5894 5658 5934 5936
subst 5900 5901 5849 5931 5937
* 5683 216
+ 5897 5923
= 5939 5940
* 5779 8
* 5779 5
* 5779 1
+ 5943 5944
= 5942 5945
all 5946
spec 74 5658 832
spec 5947 51 5948
spec 5941 112 5949
subst 5893 5896 5849 5938 5950
refl 5859
law 5952
subst 5892 5857 5849 5951 5953
subst 5863 5864 5850 5890 5954
* 5826 1
+ 5923 238
= 5956 5957
* 5780 1
+ 5944 59
= 5959 5960
all 5961
spec 80 5658 832
spec 5962 17 5963
spec 5958 5824 5964
subst 5848 5859 5850 5955 5965
subst 5848 5850 5675 5856 5966
refl 5845
law 5968
subst 5847 5839 5675 5967 5969
+ 1 5842
= 5843 5971
= 5841 1
* 64 51
* 64 112
+ 5974 5975
* 5679 51
* 5679 127
+ 5977 5978
= 5979 1
+ 64 5975
+ 5679 5978
= 5982 5698
* 5679 1
* 5 70
= 5984 5985
spec 85 5 5523
spec 5986 112 5987
refl 5981
law 5989
subst 5983 5975 5656 5988 5990
+ 1 5978
= 5979 5992
spec 53 64 832
refl 5976
law 5995
subst 5993 5974 64 5994 5996
subst 5980 5981 5830 5991 5997
* 5679 216
+ 5977 5984
= 5999 6000
* 5657 8
* 5657 5
* 5657 1
+ 6003 6004
= 6002 6005
all 6006
spec 74 64 832
spec 6007 51 6008
spec 6001 112 6009
subst 5973 5976 5830 5998 6010
refl 5840
law 6012
subst 5972 5838 5830 6011 6013
subst 5844 5845 5831 5970 6014
* 5827 1
+ 5984 5956
= 6016 6017
* 5731 1
+ 6004 59
= 6019 6020
all 6021
spec 80 64 832
spec 6022 5822 6023
spec 6018 5824 6024
subst 5829 5840 5831 6015 6025
subst 5829 5831 5677 5837 6026
* 5823 283
* 5827 561
= 6029 6016
= 561 1
+ 112 51
spec 5419 51 5420
= 1 5194
= 5194 1
+ 112 0
s 6036
= 5201 193
add0 112
law 6039
refl 6037
law 6041
subst 6038 6036 112 6040 6042
addS 112 0
law 6044
subst 6035 6037 283 6043 6045
refl 6032
law 6047
subst 6034 6032 283 6046 6048
subst 6031 6032 5824 6033 6049
refl 6028
law 6051
subst 6030 283 5824 6050 6052
* 1 561
= 5670 6054
= 5669 1
+ 64 5658
+ 6057 17
+ 5679 5683
+ 6059 1
+ 5679 5712
= 6060 6061
spec 5815 5658 5816
spec 6062 17 6063
= 5669 2637
= 5668 1
* 1 5722
* 5 25
+ 5679 59
= 6068 6069
spec 73 5 5067
spec 6070 5657 6071
= 5668 59
= 5651 1
= 5651 42
= 5526 5518
spec 66 112 832
spec 6076 17 6077
refl 445
law 6079
subst 6075 348 5657 6078 6080
subst 6074 5731 5722 5740 6081
refl 448
law 6083
subst 6073 445 5722 6082 6084
subst 6066 6067 6057 6072 6085
refl 449
law 6087
subst 6065 448 6057 6086 6088
subst 6056 6058 5823 6064 6089
refl 450
law 6091
subst 6055 449 5823 6090 6092
subst 5821 6028 5825 6053 6093
subst 5821 5825 5677 6027 6094
refl 451
law 6096
subst 5820 450 5677 6095 6097
subst 5673 5678 5667 5819 6098
subst 5672 451 5667 6099 6097
+ 5661 5722
+ 5658 6101
+ 5656 6102
+ 64 6103
+ 17 6104
+ 17 5682
+ 5686 6106
+ 5683 6107
+ 5681 6108
+ 5679 6109
+ 112 6110
= 6111 1
+ 17 6103
+ 64 6113
+ 112 6109
+ 5679 6115
= 6116 5698
= 6115 1
+ 17 6102
+ 5656 6119
+ 112 6108
+ 5681 6121
= 6122 5705
= 6121 1
+ 17 6101
+ 5658 6125
+ 112 6107
+ 5683 6127
= 6128 5712
= 6127 1
+ 5661 5723
+ 112 6106
+ 5686 6132
= 6133 5719
refl 6131
law 6135
subst 6134 5723 5663 5730 6136
+ 112 5719
+ 5686 113
= 6138 6139
spec 5727 5661 5728
spec 6140 5722 6141
subst 6130 6131 5664 6137 6142
refl 6126
law 6144
subst 6129 6125 5664 6143 6145
+ 112 5712
+ 5683 113
= 6147 6148
spec 5727 5658 5728
spec 6149 6101 6150
subst 6124 6126 5665 6146 6151
refl 6120
law 6153
subst 6123 6119 5665 6152 6154
+ 112 5705
+ 5681 113
= 6156 6157
spec 5727 5656 5728
spec 6158 6102 6159
subst 6118 6120 5666 6155 6160
refl 6114
law 6162
subst 6117 6113 5666 6161 6163
+ 112 5698
+ 5679 113
= 6165 6166
spec 5727 64 5728
spec 6167 6103 6168
subst 6112 6114 5667 6164 6169
= 5653 113
= 5652 1
* 1 112
+ 1 6173
+ 51 6174
* 6175 5722
* 5 127
+ 5 6177
+ 51 6178
* 6179 6106
= 6180 1
+ 5656 5849
+ 64 6182
+ 5722 6183
+ 5681 5851
+ 5679 6185
+ 6106 6186
= 6187 1
+ 5661 5657
+ 5658 6189
+ 5656 6190
+ 64 6191
+ 5 6192
+ 5686 5682
+ 5683 6194
+ 5681 6195
+ 5679 6196
+ 17 6197
= 6198 1
+ 5 6191
+ 64 6200
+ 17 6196
+ 5679 6202
= 6203 5698
= 6202 1
+ 5 6190
+ 5656 6206
+ 17 6195
+ 5681 6208
= 6209 5705
= 6208 1
+ 5 6189
+ 5658 6212
+ 17 6194
+ 5683 6214
= 6215 5712
+ 17 5719
+ 5686 25
= 6217 6218
spec 5272 5661 5273
spec 6219 5657 6220
refl 6213
law 6222
subst 6216 6212 6101 6221 6223
+ 17 5712
+ 5683 25
= 6225 6226
spec 5272 5658 5273
spec 6227 6189 6228
subst 6211 6213 6102 6224 6229
refl 6207
law 6231
subst 6210 6206 6102 6230 6232
+ 17 5705
+ 5681 25
= 6234 6235
spec 5272 5656 5273
spec 6236 6190 6237
subst 6205 6207 6103 6233 6238
refl 6201
law 6240
subst 6204 6200 6103 6239 6241
+ 17 5698
+ 5679 25
= 6243 6244
spec 5272 64 5273
spec 6245 6191 6246
subst 6199 6201 6104 6242 6247
+ 5657 6183
+ 5 6249
+ 5682 6186
+ 17 6251
= 6252 25
= 6251 1
+ 5657 6182
+ 64 6255
+ 5682 6185
+ 5679 6257
= 6258 5698
= 6257 1
+ 5657 5849
+ 5656 6261
+ 5682 5851
+ 5681 6263
= 6264 5705
= 6263 1
+ 5657 5661
+ 5658 6267
+ 5682 5686
+ 5683 6269
= 6270 5712
spec 5738 5661 5739
refl 6268
law 6273
subst 6271 6267 6189 6272 6274
+ 5682 5712
+ 5683 5736
= 6276 6277
+ 4841 8
+ 4841 1
+ 5 6280
= 6279 6281
all 6282
spec 34 5657 832
spec 6283 5658 6284
spec 6278 5661 6285
subst 6266 6268 6190 6275 6286
refl 6262
law 6288
subst 6265 6261 6190 6287 6289
+ 5682 5705
+ 5681 5736
= 6291 6292
spec 6283 5656 6284
spec 6293 5849 6294
subst 6260 6262 6191 6290 6295
refl 6256
law 6297
subst 6259 6255 6191 6296 6298
+ 5682 5698
+ 5679 5736
= 6300 6301
spec 6283 64 6284
spec 6302 6182 6303
subst 6254 6256 6192 6299 6304
refl 6250
law 6306
subst 6253 6249 6192 6305 6307
+ 6106 1
+ 17 5736
= 6309 6310
spec 4919 5657 4920
spec 6311 6183 6312
subst 6188 6250 6193 6308 6313
subst 6188 6193 6104 6248 6314
* 51 5722
* 6174 5722
+ 6316 6317
* 51 6106
* 6178 6106
+ 6319 6320
= 6321 1
+ 5722 6317
+ 6106 6320
= 6324 6309
= 6320 1
+ 5656 5661
+ 6057 6327
+ 5681 5686
+ 6059 6329
= 6330 1
+ 5658 6327
+ 64 6332
+ 5683 6329
+ 5679 6334
= 6335 5698
+ 5683 5705
+ 5681 5712
= 6337 6338
+ 5779 1
+ 5 6340
= 5782 6341
all 6342
spec 34 5658 832
spec 6343 5656 6344
spec 6339 5661 6345
refl 6333
law 6347
subst 6336 6332 6182 6346 6348
spec 6062 6327 6063
subst 6331 6333 6183 6349 6350
* 6173 5722
+ 6067 6352
* 5 6106
* 6177 6106
+ 6354 6355
= 6356 1
+ 6057 6352
+ 6059 6355
= 6359 6060
= 6355 1
* 6173 5
* 6173 5657
+ 6362 6363
* 6177 17
* 6177 5682
+ 6365 6366
= 6367 1
+ 5656 6363
+ 5681 6366
= 6370 5705
= 6366 1
* 112 5657
* 1 6373
* 127 5682
* 5 6375
= 6376 59
= 6375 1
* 348 112
* 5650 127
= 6380 5518
refl 6379
law 6382
subst 6381 348 5657 6078 6383
= 1 6380
* 5650 1
* 127 238
= 6386 6387
all 5540
spec 86 112 832
spec 6389 17 6390
spec 6388 112 6391
subst 6385 6379 6373 6392 6383
subst 6378 6379 5905 6384 6393
subst 6378 5905 5660 5919 6394
refl 6374
law 6396
subst 6377 6373 5660 6395 6397
* 6177 1
* 5 5526
= 6399 6400
spec 85 112 5523
spec 6401 5657 6402
subst 6372 6374 5661 6398 6403
refl 6369
law 6405
subst 6371 6363 5661 6404 6406
+ 1 6366
= 6367 6408
= 6365 1
* 1 148
* 5 146
= 6412 59
spec 6076 5 6077
refl 6411
law 6415
subst 6413 148 5655 6414 6416
spec 6401 5 6402
subst 6410 6411 5656 6417 6418
refl 6364
law 6420
subst 6409 6362 5656 6419 6421
subst 6368 6369 6327 6407 6422
* 6177 25
+ 6365 6399
= 6424 6425
* 17 364
* 6427 8
* 6427 5
* 6427 1
+ 6429 6430
= 6428 6431
all 6432
spec 74 6173 832
spec 6433 5 6434
spec 6426 5657 6435
subst 6361 6364 6327 6423 6436
refl 6358
law 6438
subst 6360 6352 6327 6437 6439
+ 1 6355
= 6356 6441
refl 6353
law 6443
subst 6442 6067 6057 6072 6444
subst 6357 6358 6328 6440 6445
* 6178 1
+ 59 6399
= 6447 6448
spec 79 6173 5093
spec 6449 5722 6450
subst 6326 6353 6328 6446 6451
subst 6326 6328 6183 6351 6452
refl 6323
law 6454
subst 6325 6317 6183 6453 6455
+ 1 6320
= 6321 6457
= 6319 1
* 51 5657
+ 758 6460
* 51 5682
+ 1233 6462
= 6463 1
+ 5 6460
+ 17 6462
= 6466 25
spec 56 5657 832
refl 6465
law 6469
subst 6467 6460 5657 6468 6470
+ 1 6462
= 6463 6472
spec 56 5 832
refl 6461
law 6475
subst 6473 758 5 6474 6476
subst 6464 6465 5722 6471 6477
* 51 25
+ 1233 55
= 6479 6480
* 51 8
+ 758 55
= 6482 6483
all 6484
spec 74 51 832
spec 6485 5 6486
spec 6481 5657 6487
subst 6459 6461 5722 6478 6488
refl 6318
law 6490
subst 6458 6316 5722 6489 6491
subst 6322 6323 6184 6456 6492
* 6179 1
+ 55 6447
= 6494 6495
spec 5185 6174 5186
spec 6496 5722 6497
subst 6181 6318 6184 6493 6498
subst 6181 6184 6104 6315 6499
* 6175 445
* 6179 5651
= 6502 6494
refl 6501
law 6504
subst 6503 445 5722 6082 6505
* 1 5651
= 5652 6507
= 666 1
+ 6174 51
+ 6178 51
= 6511 1
+ 51 6173
+ 1 6513
+ 5 216
+ 51 8
= 6515 6516
spec 34 1 832
spec 33 51 6518
spec 6517 6173 6519
+ 6173 51
+ 1 6521
+ 6177 51
+ 5 6523
= 6524 8
+ 6177 1
+ 1 6177
= 6526 6527
spec 15 6173 832
spec 6528 51 6529
refl 6522
law 6531
subst 6525 6521 6513 6530 6532
+ 6178 1
+ 5 6526
= 6534 6535
spec 22 6173 4962
spec 6536 51 6537
subst 6512 6522 6514 6533 6538
subst 6512 6514 6175 6520 6539
s 6174
= 1 6511
+ 6174 0
s 6543
+ 6178 0
s 6545
= 6546 193
add0 6174
law 6548
refl 6544
law 6550
subst 6547 6543 6174 6549 6551
addS 6174 0
law 6553
subst 6512 6544 6541 6552 6554
refl 6510
law 6556
subst 6542 6510 6541 6555 6557
= 666 193
= 568 1
* 5824 1
* 5162 5
= 6562 1
+ 55 238
+ 758 5880
= 6565 1
+ 1 238
+ 5 5880
= 6568 8
spec 6076 1 6077
refl 6567
law 6571
subst 6569 238 6173 6570 6572
+ 1 5880
= 6565 6574
refl 6564
law 6576
subst 6575 55 1 5585 6577
subst 6566 6567 6174 6573 6578
* 5162 1
+ 55 5526
= 6580 6581
spec 5185 112 5186
spec 6582 1 6583
subst 6563 6564 6174 6579 6584
= 568 64
refl 288
law 6587
subst 6586 283 5824 6050 6588
subst 6560 6561 6174 6585 6589
refl 444
law 6591
subst 6559 288 6174 6590 6592
subst 6509 6541 6510 6558 6593
subst 6509 6510 6175 6540 6594
refl 446
law 6596
subst 6508 444 6175 6595 6597
subst 6172 6501 6176 6506 6598
subst 6172 6176 6104 6500 6599
refl 447
law 6601
subst 6171 446 6104 6600 6602
subst 5654 6105 5667 6170 6603
subst 5654 5667 451 6100 6604
gen 6605
gen 6606
gen 6607
gen 6608
mp 456 5649 6609
intro 6610
imp 423 4358
all 6612
imp 6613 89
all 6614
imp 6615 89
imp 204 6616
all 6617
spec 6617 1 832
spec 92 1 832
mp 92 6619 6620
intro 6621
imp 287 4358
all 6623
imp 6624 89
all 6625
imp 6626 89
imp 379 6627
imp 6617 6628
all 6629
= 7 0
imp 6631 89
all 6632
imp 6633 89
imp 6634 434
all 6635
imp 6636 89
all 6637
imp 6638 89
imp 97 6639
ind 6617
* 6 112
s 6642
* 6643 1
* 303 0
s 6645
= 6644 6646
imp 6647 89
all 6648
imp 6649 89
imp 6634 6650
all 6651
spec 6637 0 832
spec 181 1 832
imp 97 186
imp 2873 6655
= 665 17
imp 6657 89
all 6658
imp 6659 89
imp 108 1328
imp 6660 6661
all 6662
spec 125 193 832
spec 6663 0 6664
spec 6656 1 6665
mp 6634 6666 832
spec 97 1 832
mp 97 6667 6668
mp 180 6654 6669
intro 6670
dne 6671
intro 6672
gen 6673
mp 6652 6653 6674
intro 6675
intro 6676
mp 6640 6641 6677
spec 3531 5 3532
mp 102 6679 3534
mp 379 6680 832
mp 204 832 6681
= 7 561
imp 6683 89
all 6684
imp 6685 89
* 3011 17
s 6687
= 4368 6688
imp 6689 89
all 6690
imp 6691 89
imp 6686 6692
all 6693
imp 6694 89
all 6695
imp 6696 89
* 384 5
= 6698 4580
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
all 6703
= 113 112
imp 6705 89
all 6706
imp 6707 89
* 514 5
= 6709 4591
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 4349 6716
imp 4519 6717
imp 3009 6718
imp 3002 6719
imp 2521 1117
imp 229 6721
all 6722
* 685 5
s 4616
= 6724 6725
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 379 6732
imp 3136 6733
imp 6723 6734
imp 3055 6735
all 6736
= 216 519
imp 6738 89
all 6739
imp 6740 89
imp 363 776
imp 229 6742
all 6743
* 718 5
* 2183 1
s 6746
= 6745 6747
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 379 6754
imp 375 6755
imp 6744 6756
imp 6741 6757
all 6758
all 6759
spec 400 112 832
spec 6760 17 6761
spec 6737 17 6762
spec 6720 5 6763
mp 359 6764 832
mp 371 6765 832
spec 92 17 832
mp 6708 6766 6767
mp 740 6768 832
= 7 563
imp 6770 89
all 6771
imp 6772 89
* 4721 17
s 6774
= 4753 6775
imp 6776 89
all 6777
imp 6778 89
imp 6773 6779
all 6780
imp 6781 89
all 6782
imp 6783 89
= 7 907
imp 6785 89
all 6786
imp 6787 89
* 3280 1
* 3311 17
s 6790
= 6789 6791
imp 6792 89
all 6793
imp 6794 89
imp 6788 6795
all 6796
imp 6797 89
all 6798
imp 6799 89
* 127 6775
+ 6801 17
* 4721 6802
s 6803
= 4753 6804
imp 6805 89
all 6806
imp 6807 89
imp 6773 6808
all 6809
* 17 4580
+ 6811 1
spec 6798 6812 832
* 718 1
= 6814 5
imp 6815 89
all 6816
imp 6817 89
s 4831
* 4417 6819
* 112 6819
+ 6821 5
* 3011 6822
s 6823
= 1 6804
* 4721 1
s 6826
* 127 6827
+ 6828 1
* 4721 6829
s 6830
* 4723 6827
= 6831 6832
* 3311 1
s 6834
* 5 6835
+ 6836 1
* 3311 6837
s 6838
* 3311 5
s 6840
* 6841 6835
= 6839 6842
all 6843
spec 411 3011 832
spec 6844 112 6845
spec 6833 5 6846
refl 6824
law 6848
subst 6825 6824 6820 6847 6849
= 1 127
imp 6851 89
* 4723 6775
= 4753 6853
imp 6854 89
all 6855
imp 6856 89
* 3311 364
s 6858
= 6814 6859
imp 6860 89
all 6861
imp 6862 89
* 6859 5
= 6814 6864
imp 6865 89
all 6866
imp 6867 89
imp 6863 6868
= 4673 17
imp 6870 89
all 6871
imp 6872 89
= 4673 69
imp 6874 89
all 6875
imp 6876 89
imp 6873 6877
all 6878
* 193 512
s 6880
spec 249 6881 832
spec 6879 4417 6882
spec 6869 6819 6883
= 7 364
imp 6885 89
all 6886
imp 6887 89
= 6789 6859
imp 6889 89
all 6890
imp 6891 89
imp 4750 6892
spec 6893 1 832
spec 209 127 4301
spec 252 1 832
spec 251 127 6896
mp 6773 6897 832
mp 2354 6895 6898
mp 6852 6899 832
mp 6888 6894 6900
mp 4757 6884 6901
mp 6857 832 6902
intro 6903
* 3311 112
s 6905
* 6859 6906
= 6789 6907
imp 6908 89
all 6909
imp 6910 89
subst 3767 1 127 832 3890
* 907 690
s 6913
* 6914 1
= 6915 5
imp 6916 89
all 6917
imp 6918 89
* 6819 4417
= 1 6853
* 4723 1
* 1 4723
= 6922 6923
spec 66 4417 832
spec 6924 6819 6925
refl 6820
law 6927
subst 6921 6820 6920 6926 6928
* 2153 1
= 6930 6775
imp 6931 89
all 6932
imp 6933 89
= 6915 6906
imp 6935 89
all 6936
imp 6937 89
* 6906 5
= 6915 6939
imp 6940 89
all 6941
imp 6942 89
imp 6938 6943
* 833 723
s 6945
* 6946 1
= 6947 17
imp 6948 89
all 6949
imp 6950 89
= 6947 69
imp 6952 89
all 6953
imp 6954 89
imp 6951 6955
all 6956
spec 249 2124 832
spec 6957 6819 6958
spec 6944 4417 6959
* 2124 17
= 6961 6819
spec 6932 17 832
mp 6962 6963 832
intro 6964
mp 6934 6960 6965
subst 6919 6920 6820 6929 6966
subst 6911 127 1 6912 6967
mp 6857 832 6968
intro 6969
mp 6852 6904 6970
intro 6971
dne 6972
subst 6818 6820 6824 6850 6973
intro 6974
gen 6975
mp 6810 6813 6976
intro 6977
mp 6800 832 6978
intro 6979
gen 6980
mp 6701 832 6981
intro 6982
dne 6983
mp 6784 832 6984
intro 6985
gen 6986
mp 6704 6769 6987
intro 6988
dne 6989
mp 6697 832 6990
intro 6991
gen 6992
mp 6615 6682 6993
intro 6994
dne 6995
intro 6996
intro 6997
gen 6998
mp 6630 6678 6999
mp 6618 6622 7000
intro 7001
intro 7002
gen 7003
gen 7004
mp 443 6611 7005
intro 7006
s 148
* 17 7008
+ 7009 5
* 112 7010
s 7011
= 7012 1
* 17 17
* 5 7014
* 1 7015
* 1 17
+ 7017 5679
+ 7016 7018
+ 51 7019
s 348
* 7021 7008
= 1 7022
= 7022 1
+ 51 5679
+ 51 7017
* 7025 7026
+ 51 5657
+ 51 5655
* 7028 7029
= 7030 1
+ 7016 5679
+ 7026 7032
* 5 5660
+ 7034 5657
+ 7029 7035
= 7036 1
+ 7017 7032
+ 51 7038
+ 5655 7035
+ 51 7040
= 7041 216
+ 7034 1
+ 5655 7043
+ 5655 1
+ 7034 7045
= 7044 7046
+ 5680 8
+ 5680 1
+ 5 7049
= 7048 7050
all 7051
spec 34 7017 832
spec 7052 7016 7053
spec 7047 5679 7054
refl 7039
law 7056
subst 7042 7038 7019 7055 7057
+ 7029 1
+ 51 7045
= 7059 7060
+ 5181 1
= 7062 6516
all 7063
spec 23 51 832
spec 7064 7017 7065
spec 7061 7032 7066
subst 7037 7039 7020 7058 7067
* 51 7026
* 5679 7026
+ 7069 7070
* 51 7029
* 5657 7029
+ 7072 7073
= 7074 1
+ 7026 7070
+ 7029 7073
= 7077 7059
= 7073 1
+ 5679 7016
+ 5657 1
+ 1 5657
= 7081 7082
spec 15 5679 832
spec 7083 7016 7084
* 5679 7017
+ 5977 7086
* 5657 51
* 5657 5655
+ 7088 7089
= 7090 1
+ 5679 7086
+ 5657 7089
= 7093 7081
= 7089 1
* 1 7014
* 5 7096
* 5 5659
* 17 7098
= 7099 1
* 64 7014
spec 5986 7014 5987
* 59 7014
* 69 5659
* 1 5659
= 7104 7105
= 70 7017
spec 66 5 832
spec 7107 1 7108
refl 7103
law 7110
subst 7106 59 64 7109 7111
= 1 7104
* 148 1
* 112 59
= 7114 7115
all 7116
spec 86 5 832
spec 7117 1 7118
spec 84 7014 7119
subst 7113 7103 7097 7120 7111
subst 7100 7103 7101 7112 7121
subst 7100 7101 7016 7102 7122
* 17 7017
* 5 7124
* 112 5655
* 17 7126
= 7127 70
= 7126 1
* 7017 17
* 5655 1
* 5 238
= 7131 7132
spec 85 17 5523
spec 7133 17 7134
* 70 17
* 148 112
= 7137 6173
= 238 6173
spec 66 17 832
spec 7139 1 7140
refl 7136
law 7142
subst 7138 70 7017 7141 7143
= 1 7137
spec 5916 1 5917
spec 7116 17 7146
subst 7145 7136 7124 7147 7143
subst 7129 7136 7130 7144 7148
subst 7129 7130 7096 7135 7149
refl 7125
law 7151
subst 7128 7124 7096 7150 7152
* 17 238
= 6004 7154
spec 7117 17 7118
spec 7155 7017 7156
subst 7095 7125 7097 7153 7157
subst 7095 7097 7016 7123 7158
refl 7092
law 7160
subst 7094 7086 7016 7159 7161
+ 1 7089
= 7090 7163
spec 53 5679 832
refl 7087
law 7166
subst 7164 5977 5679 7165 7167
subst 7091 7092 7080 7162 7168
* 5657 216
+ 7088 6004
= 7170 7171
* 5682 8
* 5682 5
+ 7174 5910
= 7173 7175
all 7176
spec 74 5679 832
spec 7177 51 7178
spec 7172 7017 7179
subst 7079 7087 7080 7169 7180
subst 7079 7080 7032 7085 7181
refl 7076
law 7183
subst 7078 7070 7032 7182 7184
+ 1 7073
= 7074 7186
= 7072 1
* 51 51
* 51 7017
+ 7189 7190
* 51 5655
+ 7189 7192
= 7193 1
+ 51 7190
+ 51 7192
= 7196 216
spec 56 7017 832
refl 7195
law 7199
subst 7197 7190 7017 7198 7200
+ 1 7192
= 7193 7202
spec 56 51 832
refl 7191
law 7205
subst 7203 7189 51 7204 7206
subst 7194 7195 7026 7201 7207
* 51 216
+ 7189 55
= 7209 7210
spec 6485 51 6486
spec 7211 7017 7212
subst 7188 7191 7026 7208 7213
refl 7071
law 7215
subst 7187 7069 7026 7214 7216
subst 7075 7076 7033 7185 7217
* 7028 1
+ 55 6004
= 7219 7220
spec 5185 5679 5186
spec 7221 7026 7222
subst 7031 7071 7033 7218 7223
subst 7031 7033 7020 7068 7224
* 7025 402
* 7028 7008
= 7227 7219
= 7008 1
+ 7017 51
+ 1 5655
= 7045 7231
spec 15 7017 832
spec 7232 51 7233
s 7017
+ 5655 51
= 1 7236
= 7236 1
+ 7017 0
s 7239
+ 5655 0
s 7241
= 7242 193
add0 7017
law 7244
refl 7240
law 7246
subst 7243 7239 7017 7245 7247
addS 7017 0
law 7249
subst 7238 7240 7235 7248 7250
refl 7230
law 7252
subst 7237 7230 7235 7251 7253
= 7008 193
refl 402
law 7256
subst 7255 70 7017 7141 7257
subst 7229 7235 7230 7254 7258
subst 7229 7230 7026 7234 7259
refl 7226
law 7261
subst 7228 402 7026 7260 7262
* 1 7008
= 7022 7264
= 7021 1
+ 5679 51
spec 7083 51 7084
s 5679
+ 5657 51
= 1 7270
= 7270 1
+ 5679 0
s 7273
+ 5657 0
s 7275
= 7276 193
add0 5679
law 7278
refl 7274
law 7280
subst 7277 7273 5679 7279 7281
addS 5679 0
law 7283
subst 7272 7274 7269 7282 7284
refl 7267
law 7286
subst 7271 7267 7269 7285 7287
= 7021 193
spec 7139 5 7140
refl 407
law 7291
subst 7289 69 5679 7290 7292
subst 7266 7269 7267 7288 7293
subst 7266 7267 7025 7268 7294
refl 408
law 7296
subst 7265 407 7025 7295 7297
subst 7024 7226 7027 7263 7298
subst 7024 7027 7020 7225 7299
subst 7023 408 7020 7300 7297
+ 7019 51
+ 5655 5657
+ 7034 7303
+ 7304 51
= 7305 1
+ 51 7018
+ 7016 7307
+ 7034 216
+ 51 7043
= 7309 7310
* 17 5685
+ 7312 8
+ 7312 1
+ 5 7314
= 7313 7315
all 7316
spec 34 7016 832
spec 7317 51 7318
spec 7311 7018 7319
+ 7018 51
+ 7016 7321
+ 7303 51
+ 7034 7323
= 7324 7043
= 7323 1
+ 7017 7025
+ 5655 216
= 7328 7060
spec 7052 51 7053
spec 7329 5679 7330
+ 7017 7267
+ 5655 7270
= 7333 7045
refl 7332
law 7335
subst 7334 7267 7025 7268 7336
+ 7303 1
+ 5655 7081
= 7338 7339
+ 5680 5
+ 7341 1
= 7342 7048
all 7343
spec 23 7017 832
spec 7344 5679 7345
spec 7340 51 7346
subst 7326 7332 7327 7337 7347
subst 7326 7327 7307 7331 7348
refl 7322
law 7350
subst 7325 7321 7307 7349 7351
+ 7304 1
+ 7034 7338
= 7353 7354
+ 7312 5
+ 7356 1
= 7357 7313
all 7358
spec 23 7016 832
spec 7359 7018 7360
spec 7355 51 7361
subst 7306 7322 7308 7352 7362
subst 7306 7308 7020 7320 7363
s 7019
= 1 7305
+ 7019 0
s 7367
+ 7304 0
s 7369
= 7370 193
add0 7019
law 7372
refl 7368
law 7374
subst 7371 7367 7019 7373 7375
addS 7019 0
law 7377
subst 7306 7368 7365 7376 7378
refl 7302
law 7380
subst 7366 7302 7365 7379 7381
= 7012 193
= 7011 1
* 1 5679
+ 7385 5
+ 1 7386
* 17 7387
* 5 5657
+ 7389 17
+ 5 7390
* 112 7391
= 7392 1
* 17 7386
+ 70 7394
* 112 7390
+ 148 7396
= 7397 1
+ 7017 7394
+ 5655 7396
= 7400 7045
= 7396 1
* 17 7385
+ 7403 69
* 112 7389
+ 7405 348
= 7406 1
+ 7016 69
+ 7034 348
= 7409 7043
refl 7408
law 7411
subst 7410 69 5679 7290 7412
+ 1 348
= 7406 7414
= 7405 1
* 17 5679
* 1 7417
* 5 6373
= 7419 59
= 6373 1
* 5679 17
spec 7155 17 7156
* 69 17
= 6379 6173
refl 7424
law 7426
subst 7425 69 5679 7290 7427
= 1 6379
* 348 1
* 112 70
= 7430 7431
spec 5916 5 5917
spec 7432 17 7433
subst 7429 7424 7417 7434 7427
subst 7421 7424 7422 7428 7435
subst 7421 7422 7015 7423 7436
refl 7418
law 7438
subst 7420 7417 7015 7437 7439
* 7017 5679
spec 7133 5679 7134
* 70 5679
* 148 5657
= 7444 5658
refl 7443
law 7446
subst 7445 70 7017 7141 7447
= 1 7444
spec 7116 5679 7146
subst 7449 7443 7403 7450 7447
subst 7416 7443 7441 7448 7451
subst 7416 7441 7418 7442 7452
subst 7416 7418 7016 7440 7453
refl 7404
law 7455
subst 7415 7403 7016 7454 7456
subst 7407 7408 7032 7413 7457
+ 7389 1
* 112 7459
+ 7405 238
= 7460 7461
spec 5883 7385 5884
spec 7462 5 7463
subst 7402 7404 7032 7458 7464
refl 7399
law 7466
subst 7401 7394 7032 7465 7467
+ 1 7396
= 7397 7469
refl 7395
law 7471
subst 7470 70 7017 7141 7472
subst 7398 7399 7038 7468 7473
spec 5883 1 5884
spec 5029 7386 7475
subst 7393 7395 7038 7474 7476
subst 7393 7038 7019 7055 7477
= 7011 238
= 7010 1
+ 7386 1
+ 7390 5
= 7482 1
+ 7385 13
+ 7389 8
+ 5 7459
= 7485 7486
* 17 5682
+ 7488 8
+ 7488 1
+ 5 7490
= 7489 7491
all 7492
spec 34 7385 832
spec 7493 1 7494
spec 7487 5 7495
+ 7385 8
+ 7389 18
= 7498 7459
refl 7497
law 7500
subst 7499 8 13 5230 7501
+ 7390 1
+ 7389 25
= 7503 7504
+ 7488 5
+ 7506 1
= 7507 7489
all 7508
spec 23 7385 832
spec 7509 5 7510
spec 7505 1 7511
subst 7483 7497 7484 7502 7512
subst 7483 7484 7387 7496 7513
= 7010 13
= 7009 1
* 5 7026
* 17 7029
= 7518 1
+ 5 7385
spec 4327 7385 4328
* 5 7017
+ 5013 7522
* 17 5655
+ 5016 7524
= 7525 1
+ 5 7522
+ 17 7524
= 7528 25
= 7524 1
* 64 17
spec 5986 17 5987
* 59 17
* 69 112
= 7534 6173
refl 7533
law 7536
subst 7535 59 64 7109 7537
= 1 7534
spec 84 17 7119
subst 7539 7533 7522 7540 7537
subst 7530 7533 7531 7538 7541
subst 7530 7531 7385 7532 7542
refl 7527
law 7544
subst 7529 7522 7385 7543 7545
+ 1 7524
= 7525 7547
refl 7523
law 7549
subst 7548 5013 5 5039 7550
subst 7526 7527 7520 7546 7551
spec 5046 7017 5047
subst 7519 7523 7520 7552 7553
subst 7519 7520 7386 7521 7554
= 7009 70
refl 403
law 7557
subst 7556 402 7026 7260 7558
subst 7516 7517 7386 7555 7559
refl 404
law 7561
subst 7515 403 7386 7560 7562
subst 7480 7481 7387 7514 7563
refl 405
law 7565
subst 7479 404 7387 7564 7566
subst 7384 7388 7019 7478 7567
refl 406
law 7569
subst 7383 405 7019 7568 7570
subst 7013 7365 7302 7382 7571
subst 7013 7302 7020 7364 7572
subst 7013 7020 408 7301 7573
gen 7574
gen 7575
gen 7576
mp 412 7007 7577
intro 7578
* 1359 5
* 2124 1
s 7581
= 7580 7582
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
= 58 364
imp 7590 89
all 7591
spec 3008 193 832
spec 220 1 832
mp 220 7593 7594
= 113 127
imp 7596 89
all 7597
imp 7598 89
imp 635 186
imp 2835 7600
spec 6663 17 6664
spec 7601 112 7602
+ 193 5
= 7604 17
spec 421 5 832
+ 6 17
= 7607 1
+ 51 13
+ 168 5
= 1 7610
= 7610 1
+ 51 17
+ 7613 5
= 7614 1
+ 51 18
= 7616 216
refl 6516
law 7618
subst 7617 8 13 5230 7619
+ 7613 1
+ 51 25
= 7621 7622
spec 7064 5 7065
spec 7623 1 7624
subst 7615 6516 7609 7620 7625
= 7610 13
= 168 1
+ 5 51
spec 4327 51 4328
+ 17 51
= 1 7631
= 7631 1
+ 5 0
s 7634
+ 17 0
s 7636
= 7637 193
add0 5
law 7639
refl 7635
law 7641
subst 7638 7634 5 7640 7642
addS 5 0
law 7644
subst 7633 7635 6 7643 7645
refl 7629
law 7647
subst 7632 7629 6 7646 7648
subst 7628 7629 5181 7630 7649
refl 7
law 7651
subst 7627 6 5181 7650 7652
subst 7612 7062 7609 7626 7653
subst 7611 7 7609 7654 7652
+ 216 5
spec 7064 1 7065
spec 7063 5 7657
= 7607 42
= 6 1
+ 1 51
spec 15 1 832
spec 14 51 7662
= 1 7629
= 7629 1
+ 1 0
s 7666
= 7635 193
add0 1
law 7669
refl 7667
law 7671
subst 7668 7666 1 7670 7672
addS 1 0
law 7674
subst 7665 7667 193 7673 7675
refl 7661
law 7677
subst 7664 7661 193 7676 7678
subst 7660 7661 216 7663 7679
refl 7604
law 7681
subst 7659 193 216 7680 7682
subst 7608 7656 7609 7658 7683
subst 7608 7609 7 7655 7684
subst 7608 7 17 832 7685
mp 7605 7606 7686
intro 7687
mp 423 7603 7688
mp 7599 7689 832
mp 4349 7595 7690
* 3158 5
s 6930
= 7692 7693
imp 7694 89
all 7695
imp 7696 89
imp 7697 89
all 7698
imp 7699 89
* 1359 1
* 1358 1358
* 1358 7702
s 7703
= 7701 7704
imp 7705 89
all 7706
= 216 1358
imp 7708 89
all 7709
imp 7710 89
spec 346 380 832
= 216 568
imp 7713 89
all 7714
imp 7715 89
imp 229 7716
imp 4527 7717
spec 236 168 832
spec 7718 364 7719
mp 4523 7720 4558
mp 3055 7721 832
mp 7711 7712 7722
* 563 690
s 7724
* 7725 5
s 6915
= 7726 7727
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
* 561 17
* 561 3157
* 7735 7736
+ 7737 5
* 3158 7738
= 7739 7693
imp 7740 89
all 7741
imp 7742 89
* 283 5
* 283 1358
* 7744 7745
+ 7746 1
spec 7732 7747 832
* 1359 7747
* 2124 7746
s 7750
= 7749 7751
spec 7741 7746 832
= 7739 1
* 1359 7746
+ 7755 7701
* 3158 7737
+ 7757 7692
= 7758 1
+ 7755 7704
* 3157 3157
* 3157 7761
s 7762
+ 7757 7763
= 7764 1
* 513 7746
s 7766
+ 7755 7767
* 2037 7737
s 7769
+ 7757 7770
= 7771 1
+ 1359 513
* 7773 7746
s 7774
+ 3158 2037
* 7776 7737
s 7777
* 1 7737
s 7779
= 7778 7780
= 1 2153
= 2153 1
+ 283 168
* 7784 512
s 7785
+ 561 283
* 7787 519
s 7788
= 7789 1
+ 1358 513
s 7791
= 1 7776
+ 3158 1
+ 3157 1
s 7795
= 7794 7796
spec 11 1358 832
spec 7797 513 7798
refl 7773
law 7800
subst 7793 7773 7792 7799 7801
= 7789 193
* 7787 1
+ 571 288
= 7804 7805
+ 563 5
* 7807 1
+ 3763 59
= 7808 7809
all 7810
spec 80 283 832
spec 7811 168 7812
spec 7806 512 7813
refl 7786
law 7815
subst 7803 7785 7791 7814 7816
subst 7790 7792 7773 7802 7817
* 1 519
s 7819
= 2153 7820
+ 283 17
s 7822
= 1 7787
addS 283 17
law 7825
refl 7784
law 7827
subst 7824 7784 7823 7826 7828
= 563 193
+ 561 112
= 1 7831
refl 7822
law 7833
subst 7832 7822 127 832 7834
refl 561
law 7836
subst 7830 127 7822 7835 7837
subst 5193 7823 7784 7829 7838
refl 2124
law 7840
subst 7821 561 7784 7839 7841
subst 7783 7786 7773 7818 7842
subst 7782 2124 7773 7843 7841
refl 7775
law 7845
subst 7781 7773 2124 7844 7846
+ 7755 7766
s 7848
+ 7757 7769
s 7850
= 7851 193
= 1 7777
* 7776 1
* 3158 1
* 2037 1
+ 7855 7856
= 7854 7857
+ 7725 5
* 7859 1
* 7725 1
+ 7861 59
= 7860 7862
all 7863
spec 80 1359 832
spec 7864 513 7865
spec 7858 7746 7866
refl 7774
law 7868
subst 7853 7774 7848 7867 7869
refl 7849
law 7871
subst 7852 7848 7774 7870 7872
addS 7755 7766
law 7874
subst 7772 7849 7775 7873 7875
subst 7772 7775 7751 7847 7876
+ 7757 193
= 7764 7878
= 1 7769
= 7769 1
* 168 7744
* 512 7745
* 7882 7883
* 519 7736
* 1 7885
= 7886 7762
* 283 7735
= 1 7888
= 7888 1
* 168 5
* 283 7891
* 283 17
* 561 7893
= 7894 571
refl 7892
law 7896
subst 7895 7891 512 832 7897
+ 7389 5655
+ 5679 7899
+ 5 7900
= 1 7894
= 7894 1
+ 5 5679
* 5824 7904
* 5162 5662
= 7906 1
+ 7904 7899
+ 5662 1
+ 17 7081
= 7909 7910
spec 4919 5679 4920
spec 7911 7899 7912
* 51 7904
* 112 7904
+ 7914 7915
* 51 5662
* 127 5662
+ 7917 7918
= 7919 1
+ 7904 7915
+ 5662 7918
= 7922 7909
= 7918 1
+ 5655 7389
+ 1 5680
= 7049 7926
spec 15 5655 832
spec 7927 7389 7928
* 112 5679
+ 148 7930
* 127 5657
+ 146 7932
= 7933 1
+ 5655 7930
+ 5680 7932
= 7936 7049
= 7932 1
* 5 348
* 17 5650
= 7940 70
refl 7939
law 7942
subst 7941 348 5657 6078 7943
* 5655 17
* 5680 1
* 17 5526
= 7946 7947
spec 7117 112 7118
spec 7948 17 7949
* 148 17
* 146 112
= 7952 6173
refl 7951
law 7954
subst 7953 148 5655 6414 7955
= 1 7952
* 146 1
* 127 70
= 7958 7959
spec 6389 5 6390
spec 7960 17 7961
subst 7957 7951 7930 7962 7955
subst 7938 7951 7945 7956 7963
subst 7938 7945 7939 7950 7964
subst 7938 7939 7389 7944 7965
refl 7935
law 7967
subst 7937 7930 7389 7966 7968
+ 1 7932
= 7933 7970
refl 7931
law 7972
subst 7971 148 5655 6414 7973
subst 7934 7935 7925 7969 7974
* 127 25
+ 146 5526
= 7976 7977
* 364 8
+ 5528 5178
= 7979 7980
all 7981
spec 74 112 832
spec 7982 5 7983
spec 7978 5679 7984
subst 7924 7931 7925 7975 7985
subst 7924 7925 7899 7929 7986
refl 7921
law 7988
subst 7923 7915 7899 7987 7989
+ 1 7918
= 7919 7991
= 7917 1
* 51 5679
+ 758 7994
+ 1233 6460
= 7996 1
+ 5 7994
+ 17 6460
= 7999 25
spec 56 5679 832
refl 7998
law 8002
subst 8000 7994 5679 8001 8003
+ 1 6460
= 7996 8005
refl 7995
law 8007
subst 8006 758 5 6474 8008
subst 7997 7998 7904 8004 8009
spec 6481 5679 6487
subst 7993 7995 7904 8010 8011
refl 7916
law 8013
subst 7992 7914 7904 8012 8014
subst 7920 7921 7908 7990 8015
spec 6582 7904 6583
subst 7907 7916 7908 8016 8017
subst 7907 7908 7901 7913 8018
* 5824 7891
* 5162 7893
= 8021 6580
= 7893 1
* 7613 5
* 5824 17
= 8025 1
+ 758 69
+ 1233 348
= 8028 1
+ 5 69
+ 17 348
= 8031 25
refl 8030
law 8033
subst 8032 69 5679 7290 8034
= 8028 7414
refl 8027
law 8037
subst 8036 758 5 6474 8038
subst 8029 8030 7904 8035 8039
= 6561 6564
spec 5185 17 5186
spec 8041 5 8042
subst 8026 8027 7904 8040 8043
= 7893 7017
= 283 1
spec 2638 51 2639
= 1 6032
= 6032 1
= 6037 193
add0 17
law 8051
refl 7637
law 8053
subst 8050 7636 17 8052 8054
addS 17 0
law 8056
subst 8049 7637 168 8055 8057
refl 7631
law 8059
subst 8048 7631 168 8058 8060
subst 8046 7631 7613 8047 8061
refl 7891
law 8063
subst 8045 168 7613 8062 8064
subst 8023 8024 7904 8044 8065
refl 8020
law 8067
subst 8022 7891 7904 8066 8068
* 1 7893
= 7894 8070
subst 8071 283 5824 6050 7897
subst 7903 8020 7905 8069 8072
subst 7903 7905 7901 8019 8073
subst 7902 7892 7901 8074 7897
+ 5 5655
* 7613 8076
+ 17 5680
* 5824 8078
= 8079 1
+ 5679 7389
+ 8076 8081
+ 5657 7488
+ 8078 8083
= 8084 1
+ 5655 8081
+ 5 8086
+ 5680 8083
+ 17 8088
= 8089 25
= 8088 1
+ 5679 7925
+ 5680 7488
+ 5657 8093
= 8094 7081
refl 8092
law 8096
subst 8095 7925 7899 7929 8097
+ 5680 7081
+ 5657 7049
= 8099 8100
+ 5795 8
+ 5795 1
+ 5 8103
= 8102 8104
all 8105
spec 34 5655 832
spec 8106 5679 8107
spec 8101 7389 8108
subst 8091 8092 7900 8098 8109
refl 8087
law 8111
subst 8090 8086 7900 8110 8112
+ 8078 1
+ 17 7049
= 8114 8115
spec 4919 5655 4920
spec 8116 8081 8117
subst 8085 8087 7901 8113 8118
* 51 8076
* 17 8076
+ 8120 8121
* 51 8078
* 112 8078
+ 8123 8124
= 8125 1
+ 8076 8121
+ 8078 8124
= 8128 8114
= 8124 1
+ 69 7524
* 112 5680
+ 348 8132
= 8133 1
+ 5679 7524
+ 5657 8132
= 8136 7081
= 8132 1
* 5679 112
spec 7155 112 7156
* 348 127
= 8141 5518
refl 7534
law 8143
subst 8142 69 5679 7290 8144
= 1 8141
spec 7432 112 7433
subst 8146 7534 7524 8147 8144
subst 8138 7534 8139 8145 8148
subst 8138 8139 7389 8140 8149
refl 8135
law 8151
subst 8137 7524 7389 8150 8152
+ 1 8132
= 8133 8154
refl 8131
law 8156
subst 8155 69 5679 7290 8157
subst 8134 8135 8081 8153 8158
* 112 25
+ 348 238
= 8160 8161
spec 5883 5 5884
spec 8162 5655 8163
subst 8130 8131 8081 8159 8164
refl 8127
law 8166
subst 8129 8121 8081 8165 8167
+ 1 8124
= 8125 8169
= 8123 1
+ 758 7192
* 51 5680
+ 1233 8173
= 8174 1
+ 5 7192
+ 17 8173
= 8177 25
spec 56 5655 832
refl 8176
law 8180
subst 8178 7192 5655 8179 8181
+ 1 8173
= 8174 8183
refl 8172
law 8185
subst 8184 758 5 6474 8186
subst 8175 8176 8076 8182 8187
spec 6481 5655 6487
subst 8171 8172 8076 8188 8189
refl 8122
law 8191
subst 8170 8120 8076 8190 8192
subst 8126 8127 8082 8168 8193
spec 8041 8076 8042
subst 8080 8122 8082 8194 8195
subst 8080 8082 7901 8119 8196
* 7613 7744
* 5824 7735
= 8199 6561
= 7735 1
* 5824 5
* 5162 17
= 8203 1
+ 758 148
+ 1233 146
= 8206 1
+ 5 148
+ 17 146
= 8209 25
refl 8208
law 8211
subst 8210 148 5655 6414 8212
+ 1 146
= 8206 8214
refl 8205
law 8216
subst 8215 758 5 6474 8217
subst 8207 8208 8076 8213 8218
spec 6582 5 6583
subst 8204 8205 8076 8219 8220
= 7735 7017
refl 7744
law 8223
subst 8222 283 5824 6050 8224
subst 8201 8202 8076 8221 8225
refl 8198
law 8227
subst 8200 7744 8076 8226 8228
* 1 7735
= 7888 8230
refl 7882
law 8232
subst 8231 168 7613 8062 8233
subst 7890 8198 8077 8229 8234
subst 7890 8077 7901 8197 8235
subst 7890 7901 7892 8075 8236
subst 7890 7892 1358 7898 8237
subst 7889 7882 1358 8238 8233
* 3157 1
= 8240 7762
= 1 7885
= 7885 1
* 512 283
* 8244 1358
* 519 561
* 8246 3157
* 1 3157
= 8247 8248
* 519 1
= 8250 7819
spec 66 512 832
spec 8251 283 8252
refl 8245
law 8254
subst 8249 8244 1358 8253 8255
= 1 8247
* 8246 1
* 519 571
= 8258 8259
* 690 5
* 8261 1
* 690 59
= 8262 8263
all 8264
spec 86 512 832
spec 8265 283 8266
spec 8260 1358 8267
subst 8257 8245 7883 8268 8255
subst 8243 8245 7702 8256 8269
refl 7883
law 8271
subst 8242 7883 7702 8270 8272
refl 7703
law 8274
subst 8241 7702 7883 8273 8275
subst 7887 1358 7882 8239 8276
* 7735 1
* 2037 8278
* 7888 8250
= 8279 8280
* 2083 59
* 690 1
* 568 8283
= 8282 8284
all 8285
* 3759 59
* 2308 70
= 8287 8288
all 8289
all 8290
spec 354 168 832
spec 8291 512 8292
spec 8286 7744 8293
spec 8281 7745 8294
subst 7881 7884 7703 8277 8295
refl 7766
law 8297
subst 7880 7766 7703 8296 8298
refl 7760
law 8300
subst 7879 7703 7766 8299 8301
subst 7765 7768 7751 7877 8302
+ 7757 1
= 7758 8304
refl 7756
law 8306
subst 8305 7701 7704 832 8307
subst 7759 7760 7751 8303 8308
+ 7737 1
* 3158 8310
+ 7757 7855
= 8311 8312
* 7725 8
+ 7726 7861
= 8314 8315
all 8316
spec 74 1359 832
spec 8317 7746 8318
spec 8313 1 8319
subst 7754 7756 7751 8309 8320
mp 7752 7753 8321
intro 8322
mp 7743 7748 8323
intro 8324
mp 7734 832 8325
intro 8326
gen 8327
mp 7707 7723 8328
intro 8329
dne 8330
mp 7700 832 8331
intro 8332
gen 8333
mp 7592 7691 8334
intro 8335
dne 8336
mp 7589 832 8337
intro 8338
gen 8339
mp 378 832 8340
intro 8341
dne 8342
intro 8343
intro 8344
intro 8345
intro 8346
gen 8347
gen 8348
gen 8349
gen 8350
mp 401 7579 8351
intro 8352
* 5650 69
= 8354 1
* 112 83
* 112 69
* 127 8357
= 8358 1
* 112 5985
* 146 148
= 1 8361
spec 7960 70 7961
refl 350
law 8364
subst 8362 350 8360 8363 8365
= 8358 5526
= 8357 1
* 17 148
= 1 8369
= 8369 1
= 8369 70
refl 5985
law 8373
subst 8372 70 7017 7141 8374
subst 8371 7522 7385 7543 8375
subst 8370 5985 7385 8376 8374
* 17 64
= 7930 1
* 1 69
= 7939 59
refl 8380
law 8382
subst 8381 69 5679 7290 8383
* 7017 5
spec 7133 5 7134
* 70 5
= 7951 7017
refl 8387
law 8389
subst 8388 70 7017 7141 8390
= 1 7951
spec 7116 5 7146
subst 8392 8387 8378 8393 8390
subst 8379 8387 8385 8391 8394
subst 8379 8385 8380 8386 8395
subst 8379 8380 7385 8384 8396
= 8357 238
refl 83
law 8399
subst 8398 59 64 7109 8400
subst 8368 8378 7385 8397 8401
subst 8368 7385 5985 8377 8402
refl 8356
law 8404
subst 8367 83 5985 8403 8405
subst 8359 8360 350 8366 8406
spec 6388 59 6391
subst 8355 8356 350 8407 8408
gen 8409
gen 8410
gen 8411
gen 8412
mp 355 8353 8413
intro 8414
spec 337 1 832
mp 229 8416 832
* 168 1
* 17 7014
s 8419
= 8418 8420
imp 8421 89
all 8422
imp 8423 89
s 59
* 6 8425
= 8426 341
spec 8422 8425 832
s 64
* 193 8429
* 1 1
* 1 8431
s 8432
= 8430 8433
subst 1693 5 193 832 1695
* 6 5
s 8436
* 781 8437
= 8438 1
+ 8431 8432
+ 8431 8440
+ 8431 8441
+ 1 8442
+ 1 8443
+ 1 8444
+ 51 8445
+ 51 8446
* 193 193
* 193 8448
s 8449
* 6 6
* 6 8451
s 8452
= 1 8453
= 8453 1
+ 8446 51
+ 339 340
+ 339 8457
+ 339 8458
+ 5 8459
+ 5 8460
+ 5 8461
+ 51 8462
+ 8463 51
= 8464 1
+ 8445 51
+ 51 8466
+ 8462 51
+ 51 8468
= 8469 216
= 8468 1
+ 51 8444
+ 1 8472
spec 6517 8444 6519
+ 8444 51
+ 1 8475
+ 8461 51
+ 5 8477
= 8478 8
= 8477 1
+ 51 8443
+ 1 8481
spec 6517 8443 6519
+ 8443 51
+ 1 8484
+ 8460 51
+ 5 8486
= 8487 8
= 8486 1
+ 51 8442
+ 1 8490
spec 6517 8442 6519
+ 8442 51
+ 1 8493
+ 8459 51
+ 5 8495
= 8496 8
= 8495 1
+ 51 8441
+ 8431 8499
+ 339 216
+ 339 1
+ 51 8502
= 8501 8503
+ 7014 8
+ 7014 1
+ 5 8506
= 8505 8507
all 8508
spec 34 8431 832
spec 8509 51 8510
spec 8504 8441 8511
+ 8441 51
+ 8431 8513
+ 8458 51
+ 339 8515
= 8516 8502
= 8515 1
+ 51 8440
+ 8431 8519
spec 8504 8440 8511
+ 8440 51
+ 8431 8522
+ 8457 51
+ 339 8524
= 8525 8502
= 8524 1
+ 51 8432
+ 8431 8528
spec 8504 8432 8511
+ 8432 51
+ 8431 8531
+ 340 51
+ 339 8533
= 8534 8502
+ 340 1
+ 1 340
= 8536 8537
spec 15 8432 832
spec 8538 51 8539
refl 8532
law 8541
subst 8535 8531 8528 8540 8542
+ 8457 1
+ 339 8536
= 8544 8545
+ 7014 5
+ 8547 1
= 8548 8505
all 8549
spec 23 8431 832
spec 8550 8432 8551
spec 8546 51 8552
subst 8527 8532 8529 8543 8553
subst 8527 8529 8519 8530 8554
refl 8523
law 8556
subst 8526 8522 8519 8555 8557
+ 8458 1
+ 339 8544
= 8559 8560
spec 8550 8440 8551
spec 8561 51 8562
subst 8518 8523 8520 8558 8563
subst 8518 8520 8499 8521 8564
refl 8514
law 8566
subst 8517 8513 8499 8565 8567
+ 8459 1
+ 339 8559
= 8569 8570
spec 8550 8441 8551
spec 8571 51 8572
subst 8498 8514 8500 8568 8573
subst 8498 8500 8490 8512 8574
refl 8494
law 8576
subst 8497 8493 8490 8575 8577
+ 8460 1
+ 5 8569
= 8579 8580
spec 22 8442 4962
spec 8581 51 8582
subst 8489 8494 8491 8578 8583
subst 8489 8491 8481 8492 8584
refl 8485
law 8586
subst 8488 8484 8481 8585 8587
+ 8461 1
+ 5 8579
= 8589 8590
spec 22 8443 4962
spec 8591 51 8592
subst 8480 8485 8482 8588 8593
subst 8480 8482 8472 8483 8594
refl 8476
law 8596
subst 8479 8475 8472 8595 8597
+ 8462 1
+ 5 8589
= 8599 8600
spec 22 8444 4962
spec 8601 51 8602
subst 8471 8476 8473 8598 8603
subst 8471 8473 8446 8474 8604
refl 8467
law 8606
subst 8470 8466 8446 8605 8607
+ 8463 1
+ 51 8599
= 8609 8610
spec 7064 8445 7065
spec 8611 51 8612
subst 8465 8467 8447 8608 8613
s 8446
= 1 8464
+ 8446 0
s 8617
+ 8463 0
s 8619
= 8620 193
add0 8446
law 8622
refl 8618
law 8624
subst 8621 8617 8446 8623 8625
addS 8446 0
law 8627
subst 8465 8618 8615 8626 8628
refl 8456
law 8630
subst 8616 8456 8615 8629 8631
= 8453 193
= 8452 1
+ 1 8431
+ 1 8635
+ 51 8636
* 216 8637
+ 5 339
+ 5 8639
+ 51 8640
* 5181 8641
= 8642 1
+ 1 8441
+ 8637 8644
+ 5 8458
+ 8641 8646
= 8647 1
+ 8636 8644
+ 51 8649
+ 8640 8646
+ 51 8651
= 8652 216
= 8651 1
+ 8635 8644
+ 1 8655
+ 8639 8646
+ 5 8657
= 8658 8
= 8657 1
+ 8431 8644
+ 1 8661
+ 339 8646
+ 5 8663
= 8664 8
+ 339 8
+ 5 8502
= 8666 8667
spec 8509 1 8510
spec 8668 8441 8669
refl 8662
law 8671
subst 8665 8661 8443 8670 8672
+ 8639 1
= 8674 8667
spec 22 8431 4962
spec 8675 8644 8676
subst 8660 8662 8444 8673 8677
refl 8656
law 8679
subst 8659 8655 8444 8678 8680
+ 8640 1
+ 5 8674
= 8682 8683
spec 22 8635 4962
spec 8684 8644 8685
subst 8654 8656 8445 8681 8686
refl 8650
law 8688
subst 8653 8649 8445 8687 8689
+ 8641 1
+ 51 8682
= 8691 8692
spec 7064 8636 7065
spec 8693 8644 8694
subst 8648 8650 8446 8690 8695
* 51 8637
* 1 8637
+ 8697 8698
* 51 8641
* 5 8641
+ 8700 8701
= 8702 1
+ 8637 8698
+ 8641 8701
= 8705 8691
= 8701 1
* 1 8636
+ 52 8708
* 5 8640
+ 5013 8710
= 8711 1
+ 1 8708
+ 5 8710
= 8714 8
= 8710 1
* 1 8635
+ 8431 8717
* 5 8639
+ 339 8719
= 8720 8502
* 5 8
+ 339 59
= 8722 8723
spec 73 1 5067
spec 8724 8431 8725
refl 8718
law 8727
subst 8721 8717 8440 8726 8728
spec 8724 8635 8725
subst 8716 8718 8441 8729 8730
refl 8713
law 8732
subst 8715 8708 8441 8731 8733
+ 1 8710
= 8711 8735
refl 8709
law 8737
subst 8736 52 1 5075 8738
subst 8712 8713 8644 8734 8739
spec 5082 8636 5083
subst 8707 8709 8644 8740 8741
refl 8704
law 8743
subst 8706 8698 8644 8742 8744
+ 1 8701
= 8702 8746
= 8700 1
* 51 8636
+ 7189 8749
* 51 8640
+ 7189 8751
= 8752 1
+ 51 8749
+ 51 8751
= 8755 216
= 8751 1
* 51 8635
+ 55 8758
* 51 8639
+ 758 8760
= 8761 1
+ 1 8758
+ 5 8760
= 8764 8
= 8760 1
* 51 8431
+ 55 8767
* 51 339
+ 758 8769
= 8770 1
+ 1 8767
+ 5 8769
= 8773 8
spec 56 8431 832
refl 8772
law 8776
subst 8774 8767 8431 8775 8777
+ 1 8769
= 8770 8779
refl 8768
law 8781
subst 8780 55 1 5585 8782
subst 8771 8772 8635 8778 8783
spec 6485 1 6486
spec 6484 8431 8785
subst 8766 8768 8635 8784 8786
refl 8763
law 8788
subst 8765 8758 8635 8787 8789
+ 1 8760
= 8761 8791
refl 8759
law 8793
subst 8792 55 1 5585 8794
subst 8762 8763 8636 8790 8795
spec 6484 8635 8785
subst 8757 8759 8636 8796 8797
refl 8754
law 8799
subst 8756 8749 8636 8798 8800
+ 1 8751
= 8752 8802
refl 8750
law 8804
subst 8803 7189 51 7204 8805
subst 8753 8754 8637 8801 8806
spec 7211 8636 7212
subst 8748 8750 8637 8807 8808
refl 8699
law 8810
subst 8747 8697 8637 8809 8811
subst 8703 8704 8645 8745 8812
spec 5185 1 5186
spec 5184 8637 8814
subst 8643 8699 8645 8813 8815
subst 8643 8645 8446 8696 8816
* 216 8448
* 5181 8451
= 8819 5182
= 8451 1
* 216 216
* 5181 5181
= 8823 1
+ 216 8635
spec 7063 8635 7657
* 1 216
+ 7209 8827
* 51 5181
* 5 5181
+ 8829 8830
= 8831 1
+ 216 8827
+ 5181 8830
= 8834 7062
= 8830 1
+ 52 8431
+ 5013 339
+ 1 339
= 8838 8839
refl 8837
law 8841
subst 8840 52 1 5075 8842
spec 5082 1 5083
subst 8836 8837 8635 8843 8844
refl 8833
law 8846
subst 8835 8827 8635 8845 8847
+ 1 8830
= 8831 8849
= 8829 1
+ 7189 758
= 8852 1
+ 51 55
+ 51 758
= 8855 216
refl 8854
law 8857
subst 8856 55 1 5585 8858
+ 1 758
= 8852 8860
refl 7210
law 8862
subst 8861 7189 51 7204 8863
subst 8853 8854 216 8859 8864
spec 7211 1 7212
subst 8851 7210 216 8865 8866
refl 8828
law 8868
subst 8850 7209 216 8867 8869
subst 8832 8833 8825 8848 8870
spec 5184 216 8814
subst 8824 8828 8825 8871 8872
subst 8824 8825 8637 8826 8873
* 216 193
* 5181 6
= 8876 5182
refl 8875
law 8878
subst 8877 193 216 7680 8879
* 1 6
= 8451 8881
refl 8448
law 8883
subst 8882 193 216 7680 8884
subst 8821 8875 8822 8880 8885
subst 8821 8822 8637 8874 8886
refl 8818
law 8888
subst 8820 8448 8637 8887 8889
* 1 8451
= 8452 8891
refl 8449
law 8893
subst 8892 193 216 7680 8894
subst 8634 8818 8638 8890 8895
subst 8634 8638 8446 8817 8896
refl 8450
law 8898
subst 8633 8449 8446 8897 8899
subst 8455 8615 8456 8632 8900
subst 8455 8456 8447 8614 8901
subst 8454 8450 8447 8902 8899
+ 51 216
+ 51 8635
* 8904 8905
+ 51 5181
+ 51 8639
* 8907 8908
= 8909 1
+ 1 8644
+ 51 8911
+ 8905 8912
+ 5 8646
+ 51 8914
+ 8908 8915
= 8916 1
+ 8635 8912
+ 51 8918
+ 8639 8915
+ 51 8920
= 8921 216
= 8920 1
+ 8431 8912
+ 1 8924
+ 339 8915
+ 5 8926
= 8927 8
= 8926 1
+ 8431 8911
+ 51 8930
+ 339 8914
+ 51 8932
= 8933 216
= 8932 1
spec 8668 8644 8669
subst 8935 8662 8444 8673 8936
refl 8931
law 8938
subst 8934 8930 8444 8937 8939
spec 8504 8911 8511
subst 8929 8931 8472 8940 8941
refl 8925
law 8943
subst 8928 8924 8472 8942 8944
spec 8675 8912 8676
subst 8923 8925 8473 8945 8946
subst 8923 8473 8446 8474 8947
refl 8919
law 8949
subst 8922 8918 8446 8948 8950
+ 8908 1
+ 51 8674
= 8952 8953
spec 7064 8635 7065
spec 8954 8912 8955
subst 8917 8919 8447 8951 8956
* 51 8905
* 216 8905
+ 8958 8959
* 51 8908
* 5181 8908
+ 8961 8962
= 8963 1
+ 8905 8959
+ 8908 8962
= 8966 8952
= 8962 1
+ 1 8440
+ 8905 8969
+ 5 8457
+ 8908 8971
= 8972 1
+ 8635 8969
+ 51 8974
+ 8639 8971
+ 51 8976
= 8977 216
= 8976 1
+ 8431 8969
+ 1 8980
+ 339 8971
+ 5 8982
= 8983 8
spec 8668 8440 8669
refl 8981
law 8986
subst 8984 8980 8644 8985 8987
spec 8675 8969 8676
subst 8979 8981 8911 8988 8989
refl 8975
law 8991
subst 8978 8974 8911 8990 8992
spec 8954 8969 8955
subst 8973 8975 8912 8993 8994
* 1 8905
+ 8958 8996
* 5 8908
+ 8961 8998
= 8999 1
+ 8905 8996
+ 8908 8998
= 9002 8952
= 8998 1
+ 52 8717
+ 5013 8719
= 9006 1
+ 1 8717
+ 5 8719
= 9009 8
refl 9008
law 9011
subst 9010 8717 8440 8726 9012
+ 1 8719
= 9006 9014
refl 9005
law 9016
subst 9015 52 1 5075 9017
subst 9007 9008 8969 9013 9018
spec 5082 8635 5083
subst 9004 9005 8969 9019 9020
refl 9001
law 9022
subst 9003 8996 8969 9021 9023
+ 1 8998
= 8999 9025
= 8961 1
+ 7189 8758
+ 7189 8760
= 9029 1
+ 51 8758
+ 51 8760
= 9032 216
refl 9031
law 9034
subst 9033 8758 8635 8787 9035
= 9029 8791
refl 9028
law 9038
subst 9037 7189 51 7204 9039
subst 9030 9031 8905 9036 9040
spec 7211 8635 7212
subst 9027 9028 8905 9041 9042
refl 8997
law 9044
subst 9026 8958 8905 9043 9045
subst 9000 9001 8970 9024 9046
spec 5184 8905 8814
subst 8968 8997 8970 9047 9048
subst 8968 8970 8912 8995 9049
refl 8965
law 9051
subst 8967 8959 8912 9050 9052
+ 1 8962
= 8963 9054
refl 8960
law 9056
subst 9055 8958 8905 9043 9057
subst 8964 8965 8913 9053 9058
* 8907 1
+ 55 5182
= 9060 9061
spec 5185 216 5186
spec 9062 8905 9063
subst 8910 8960 8913 9059 9064
subst 8910 8913 8447 8957 9065
* 193 1
s 9067
* 8904 9068
* 8907 8437
= 9070 9060
= 8437 1
+ 8635 51
+ 8639 51
= 9074 1
+ 51 8431
+ 1 9076
spec 6517 8431 6519
+ 8431 51
+ 1 9079
+ 339 51
+ 5 9081
= 9082 8
= 8502 8839
spec 15 8431 832
spec 9084 51 9085
refl 9080
law 9087
subst 9083 9079 9076 9086 9088
spec 8675 51 8676
subst 9075 9080 9077 9089 9090
subst 9075 9077 8905 9078 9091
s 8635
= 1 9074
+ 8635 0
s 9095
+ 8639 0
s 9097
= 9098 193
add0 8635
law 9100
refl 9096
law 9102
subst 9099 9095 8635 9101 9103
addS 8635 0
law 9105
subst 9075 9096 9093 9104 9106
refl 9073
law 9108
subst 9094 9073 9093 9107 9109
= 8437 193
= 8436 1
* 216 1
* 5181 5
= 9114 1
+ 55 8431
+ 758 339
= 9117 8839
refl 9116
law 9119
subst 9118 55 1 5585 9120
spec 5184 1 8814
subst 9115 9116 8635 9121 9122
= 8436 64
refl 9067
law 9125
subst 9124 193 216 7680 9126
subst 9112 9113 8635 9123 9127
refl 9068
law 9129
subst 9111 9067 8635 9128 9130
subst 9072 9093 9073 9110 9131
subst 9072 9073 8905 9092 9132
refl 9069
law 9134
subst 9071 9068 8905 9133 9135
* 1 8437
= 8438 9137
s 193
= 781 1
+ 216 51
+ 5181 51
= 9142 1
+ 51 7661
+ 51 7629
= 9145 216
refl 9144
law 9147
subst 9146 7661 216 7663 9148
spec 7063 51 7657
subst 9143 9144 8904 9149 9150
s 216
= 1 9142
+ 216 0
s 9154
+ 5181 0
s 9156
= 9157 193
add0 216
law 9159
refl 9155
law 9161
subst 9158 9154 216 9160 9162
addS 216 0
law 9164
subst 9143 9155 9152 9163 9165
refl 9141
law 9167
subst 9153 9141 9152 9166 9168
= 781 193
refl 9139
law 9171
subst 9170 193 216 7680 9172
subst 9140 9152 9141 9169 9173
subst 9140 9141 8904 9151 9174
* 9139 9068
refl 9176
law 9177
subst 9138 9139 8904 9175 9178
subst 8439 9069 8906 9136 9179
subst 8439 8906 8447 9066 9180
subst 8439 8447 8450 8903 9181
subst 8434 193 5 8435 9182
mp 8427 8428 9183
intro 9184
mp 8424 832 9185
intro 9186
gen 9187
mp 196 8417 9188
intro 9189
dne 9190
intro 9191
gen 9192
mp 347 8415 9193
intro 9194
spec 198 1 832
= 0 1
imp 9197 89
imp 229 9198
spec 189 0 832
spec 9199 1 9200
mp 229 9201 832
subst 3767 1 0 832 3890
mp 9197 9202 9203
intro 9204
mp 192 9196 9205
intro 9206
gen 9207
mp 338 9195 9208
intro 9209
imp 316 89
all 9211
= 3552 17
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
imp 616 9217
imp 9218 89
imp 9219 89
all 9220
imp 9221 89
* 193 5
spec 300 9223 832
spec 9222 17 9224
imp 624 89
all 9226
imp 9227 89
spec 9226 1 832
imp 3559 624
* 381 1
+ 9231 5
= 9232 512
imp 9233 89
all 9234
imp 9235 89
imp 9236 89
imp 939 9237
imp 9238 89
imp 9239 948
all 9240
= 309 519
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
imp 307 9246
imp 9247 89
= 519 318
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
imp 307 9253
imp 9254 89
imp 9248 9255
all 9256
all 9257
spec 329 112 832
spec 9258 17 9259
spec 9241 5 9260
spec 9230 1 9261
mp 316 9262 832
mp 325 9229 9263
intro 9264
mp 9228 832 9265
intro 9266
gen 9267
mp 9212 9225 9268
intro 9269
dne 9270
gen 9271
gen 9272
gen 9273
mp 336 9210 9274
intro 9275
mp 315 832 3698
intro 9277
dne 9278
mp 307 832 9279
mp 313 832 832
intro 9281
intro 9282
mp 315 832 9283
intro 9284
dne 9285
spec 464 1 832
= 364 1
= 1 3711
subst 9289 309 127 832 3722
subst 9288 309 318 3723 9290
mp 319 9287 9291
intro 9292
mp 466 832 9293
intro 9294
gen 9295
mp 312 9286 9296
intro 9297
dne 9298
mp 322 9280 9299
intro 9300
intro 9301
gen 9302
gen 9303
gen 9304
gen 9305
mp 330 9276 9306
intro 9307
= 289 168
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
imp 287 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 299 9318
all 9319
= 7 168
imp 9321 89
all 9322
imp 9323 89
+ 8418 5
= 9325 0
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
imp 9324 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
ind 299
+ 58 0
= 9337 0
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
imp 220 9342
imp 9343 89
spec 9333 0 832
mp 220 832 7594
* 193 0
+ 9347 0
= 9348 0
spec 9339 0 832
* 6 0
+ 9351 0
= 9352 1
mul0 193
law 9354
add0 9347
law 9356
subst 9353 9347 0 9355 9357
mp 9349 9350 9358
intro 9359
mp 9341 9346 9360
intro 9361
mp 9344 9345 9362
intro 9363
mp 9335 9336 9364
+ 571 5
= 9366 283
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
imp 6686 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
mp 293 832 832
intro 9377
intro 9378
mp 295 832 9379
intro 9380
dne 9381
+ 3763 5
= 9383 561
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
imp 6773 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
= 6 283
imp 9394 89
= 1277 561
imp 9396 89
all 9397
imp 9398 89
+ 571 168
= 9400 283
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
imp 9399 9405
imp 9406 89
spec 9391 6 832
imp 7628 89
= 1283 5
imp 9410 89
all 9411
imp 9412 89
imp 9409 9413
imp 1328 9414
spec 210 6 832
spec 9415 283 9416
mp 2856 9417 832
mp 9395 9418 832
mp 9399 832 9419
+ 288 6
= 9421 168
spec 9402 1 832
+ 568 168
= 9424 1
s 289
s 3745
= 9427 193
refl 9426
law 9429
subst 9428 289 17 832 9430
addS 288 5
law 9432
subst 9425 9426 168 9431 9433
mp 9422 9423 9434
intro 9435
mp 9404 9420 9436
intro 9437
mp 9407 9408 9438
intro 9439
mp 9393 832 9440
intro 9441
+ 571 0
= 9443 283
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
imp 4527 9448
imp 9449 89
spec 9391 0 832
spec 220 112 832
mp 4527 832 9452
* 283 193
+ 9454 0
= 9455 168
spec 9445 193 832
+ 4195 0
= 9458 1
+ 288 283
= 4036 1
+ 64 1
+ 64 168
= 9462 9463
= 1 561
= 1 168
refl 6
law 9467
subst 9466 6 283 832 9468
refl 283
law 9470
subst 9465 283 6 9469 9471
+ 58 6
refl 9473
law 9474
subst 9464 6 283 9472 9475
subst 9461 9421 168 9434 9476
mulS 283 1
law 9478
add0 9454
law 9480
subst 9459 9454 9460 9479 9481
subst 9459 9460 168 9477 9482
mp 9456 9457 9483
intro 9484
mp 9447 9453 9485
intro 9486
mp 9450 9451 9487
intro 9488
mp 9393 832 9489
intro 9490
mp 9395 9442 9491
intro 9492
dne 9493
mp 9393 832 9494
intro 9495
gen 9496
mp 292 9382 9497
intro 9498
dne 9499
intro 9500
mp 295 832 3925
intro 9502
dne 9503
mp 287 9501 9504
mp 9376 832 9505
intro 9506
gen 9507
mp 298 832 9508
intro 9509
dne 9510
intro 9511
gen 9512
mp 9320 9365 9513
gen 9514
mp 301 9308 9515
intro 9516
= 8 283
imp 9518 89
all 9519
imp 9520 89
imp 9521 268
imp 229 9522
all 9523
imp 9524 272
imp 9525 89
imp 9526 89
imp 229 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
imp 280 9532
all 9533
= 8 0
imp 9535 89
all 9536
imp 9537 89
imp 9538 268
imp 229 9539
all 9540
imp 9541 200
imp 9542 89
imp 9543 89
imp 229 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
ind 280
= 59 168
imp 9551 89
all 9552
imp 9553 89
imp 9538 9554
imp 229 9555
all 9556
imp 102 89
imp 9557 9558
imp 9559 89
imp 9560 89
imp 220 9561
imp 9562 89
spec 9547 193 832
= 216 0
imp 9565 89
all 9566
imp 9567 89
spec 181 0 832
imp 108 229
imp 225 9570
all 9571
spec 125 51 832
spec 9572 1 9573
spec 9571 0 9574
mp 229 9575 832
mp 9538 9576 832
mp 9568 9569 9577
intro 9578
dne 9579
intro 9580
intro 9581
gen 9582
mp 9557 832 9583
mp 102 9584 3534
intro 9585
mp 9560 9346 9586
intro 9587
mp 9563 9564 9588
intro 9589
mp 9549 9550 9590
= 8 561
imp 9592 89
all 9593
imp 9594 89
imp 9595 268
imp 229 9596
all 9597
imp 635 89
imp 9598 9599
imp 9600 89
imp 9601 89
imp 229 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
* 5 168
= 216 9608
imp 9609 89
all 9610
imp 9611 89
* 17 283
= 59 9613
imp 9614 89
all 9615
imp 9616 89
imp 9521 9617
imp 229 9618
all 9619
= 113 9608
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 9620 9625
imp 9626 89
imp 9627 89
imp 9612 9628
imp 9629 89
spec 9605 8881 832
= 216 168
imp 9632 89
all 9633
imp 9634 89
spec 236 1 832
spec 235 6 9636
mp 229 9637 832
spec 220 5 832
mp 9635 9638 9639
mp 9612 832 9640
imp 9466 89
= 70 112
imp 9643 89
all 9644
imp 9645 89
= 70 148
imp 9647 89
all 9648
imp 9649 89
imp 9646 9650
spec 249 1 832
spec 248 5 9652
spec 9651 168 9653
imp 363 416
imp 229 9655
spec 9656 1 832
mp 229 9657 832
spec 251 17 6896
spec 209 168 4301
mp 9521 9660 832
mp 9642 9661 832
mp 287 9659 9662
mp 264 9658 9663
mp 268 9654 9664
mp 9617 832 9665
intro 9666
= 64 9608
spec 9615 5 832
= 7017 9613
subst 3767 1 168 832 3890
* 1 283
= 288 9672
spec 66 168 832
spec 9673 5 9674
subst 9670 168 1 9671 9675
mp 9668 9669 9676
intro 9677
mp 9617 832 9678
intro 9679
mp 9642 9667 9680
intro 9681
dne 9682
intro 9683
intro 9684
gen 9685
mp 9620 832 9686
= 8 9608
imp 9688 89
all 9689
imp 9690 89
spec 2630 1 2631
spec 4468 8881 9692
mp 121 9693 832
spec 259 1 832
spec 258 6 9695
mp 9635 9696 9639
mp 9691 9694 9697
mp 9624 9687 9698
intro 9699
mp 9627 9641 9700
intro 9701
mp 9630 9631 9702
intro 9703
intro 9704
mp 121 832 832
intro 9706
intro 9707
mp 273 832 9708
intro 9709
dne 9710
mp 121 9705 9711
intro 9712
mp 271 832 832
intro 9714
intro 9715
mp 273 832 9716
intro 9717
dne 9718
mp 271 9713 9719
intro 9720
mp 274 832 832
intro 9722
intro 9723
mp 276 832 9724
intro 9725
dne 9726
mp 274 9721 9727
intro 9728
mp 276 832 2813
intro 9730
dne 9731
mp 229 9729 9732
intro 9733
mp 277 9734 832
mp 9607 832 9735
intro 9736
gen 9737
mp 279 832 9738
intro 9739
dne 9740
intro 9741
gen 9742
mp 9534 9591 9743
gen 9744
mp 282 9517 9745
intro 9746
+ 5016 1
= 9748 69
imp 9749 89
all 9750
imp 9751 89
= 25 5016
imp 9753 89
all 9754
imp 9755 89
= 113 5869
imp 9757 89
all 9758
imp 9759 89
+ 5869 1
= 9761 5
imp 9762 89
all 9763
imp 9764 89
imp 9765 121
imp 9760 9766
spec 4469 5013 4470
spec 9767 59 9768
= 5 5013
spec 4308 5013 4309
= 1 5016
refl 5013
law 9773
subst 9772 5013 5 5039 9774
mp 9770 9771 9775
mp 9756 9769 9776
= 9761 148
imp 9778 89
all 9779
imp 9780 89
imp 229 9781
imp 6708 9782
= 147 5880
imp 9784 89
all 9785
imp 9786 89
imp 108 9787
imp 4519 9788
all 9789
= 2346 112
imp 9791 89
all 9792
imp 9793 89
* 364 17
+ 9795 1
= 9796 148
imp 9797 89
all 9798
imp 9799 89
imp 108 9800
imp 9794 9801
all 9802
all 9803
spec 157 5 832
spec 9804 5 9805
spec 9790 51 9806
spec 9783 1 9807
mp 2848 9808 2850
mp 229 9809 832
mp 9752 9777 9810
intro 9811
gen 9812
gen 9813
mp 260 9747 9814
intro 9815
+ 7631 1
= 9817 7629
imp 9818 89
all 9819
imp 9820 89
= 5747 18
imp 9822 89
all 9823
imp 9824 89
imp 9825 4466
all 9826
spec 166 5 832
spec 9827 1 9828
spec 164 51 9829
= 169 7629
imp 9831 89
all 9832
imp 9833 89
= 9817 168
imp 9835 89
all 9836
imp 9837 89
+ 6032 1
= 9839 283
imp 9840 89
all 9841
imp 9842 89
= 9839 5
imp 9844 89
all 9845
imp 9846 89
imp 1328 9847
imp 9843 9848
+ 5194 1
= 9850 17
imp 9851 89
all 9852
imp 9853 89
= 9850 5
imp 9855 89
all 9856
imp 9857 89
imp 108 9858
imp 9854 9859
all 9860
spec 125 7629 832
spec 9861 6 9862
spec 9849 7661 9863
= 7629 6
imp 7633 9847
spec 110 7629 832
spec 9866 6 9867
subst 9466 6 5181 7650 9468
subst 7633 5181 6 9869 7630
mp 9865 9868 9870
mp 9838 9864 9871
= 7 7629
imp 9873 89
all 9874
imp 9875 89
= 665 168
imp 9877 89
all 9878
imp 9879 89
imp 186 1328
imp 9880 9881
spec 2915 193 2916
spec 9882 7661 9883
mp 173 9884 832
= 193 7661
imp 7660 186
spec 110 193 832
spec 9887 7661 9888
subst 7664 7661 216 7663 7678
subst 7660 216 7661 9890 7680
mp 9886 9889 9891
mp 9876 9885 9892
mp 9834 9872 9893
mp 9821 9830 9894
intro 9895
gen 9896
gen 9897
mp 253 9816 9898
intro 9899
= 5526 348
imp 9901 89
all 9902
imp 9903 89
* 112 64
= 9905 69
spec 9902 64 832
* 127 5679
= 9908 1
* 238 5
* 5880 17
= 9911 7017
refl 9910
law 9913
subst 9912 238 17 832 9914
= 1 9911
spec 6389 1 6390
spec 5915 5 9917
subst 9916 9910 9905 9918 9914
subst 9909 9910 69 9915 9919
mp 9906 9907 9920
intro 9921
mp 9904 832 9922
intro 9923
gen 9924
mp 241 832 9925
intro 9926
dne 9927
intro 9928
gen 9929
gen 9930
gen 9931
mp 250 9900 9932
intro 9933
+ 7189 1
= 9935 69
imp 9936 89
all 9937
imp 9938 89
= 216 7189
imp 9940 89
all 9941
imp 9942 89
= 9935 5
imp 9944 89
all 9945
imp 9946 89
imp 9947 229
imp 9943 9948
spec 9572 7189 9573
spec 9949 59 9950
= 51 7189
= 51 1
imp 9953 229
spec 110 51 832
spec 9954 7189 9955
= 1 7189
refl 7189
law 9958
subst 9957 7189 51 7204 9959
mp 9952 9956 9960
mp 9943 9951 9961
= 9935 148
imp 9963 89
all 9964
imp 9965 89
imp 229 9966
imp 493 9967
= 4538 5880
imp 9969 89
all 9970
imp 9971 89
imp 108 9972
imp 359 9973
all 9974
spec 4553 5 4554
spec 9975 51 9976
spec 9968 1 9977
mp 225 9978 832
mp 229 9979 832
mp 9939 9962 9980
intro 9981
intro 9982
gen 9983
gen 9984
mp 237 9934 9985
intro 9986
imp 97 220
spec 175 0 832
spec 9988 1 9989
mp 97 9990 6668
gen 9991
mp 221 9987 9992
intro 9993
spec 2915 1 2916
spec 6662 5 9995
spec 1641 1 1642
mp 108 9997 832
mp 187 9998 832
mp 186 9996 9999
mp 204 10000 832
mp 2897 2898 10001
intro 10002
dne 10003
intro 10004
intro 10005
gen 10006
gen 10007
mp 215 9994 10008
intro 10009
mp 192 9196 832
= 562 112
imp 10012 89
all 10013
imp 10014 89
spec 10013 1 832
+ 561 5
= 10017 1
= 1 133
refl 135
law 10020
subst 10019 135 17 832 10021
subst 4830 17 135 10022 4837
= 10017 128
+ 51 2637
+ 112 193
+ 127 6
= 1 10027
= 10027 1
+ 112 216
+ 127 5181
= 10031 1
+ 51 113
+ 51 2436
= 10034 216
spec 5419 1 5420
refl 10033
law 10037
subst 10035 113 2637 10036 10038
+ 127 216
+ 51 128
= 10040 10041
spec 5431 51 5432
spec 10042 1 10043
subst 10032 10033 10025 10039 10044
= 10027 128
refl 10026
law 10047
subst 10046 193 216 7680 10048
subst 10029 10030 10025 10045 10049
subst 10028 10026 10025 10050 10048
+ 5824 1
+ 5162 5
= 10053 1
+ 5162 1
= 10055 10041
spec 7064 112 7065
spec 10056 1 10057
subst 10054 10033 10025 10039 10058
= 10017 13
refl 665
law 10061
subst 10060 283 5824 6050 10062
subst 10018 10052 10025 10059 10063
subst 10018 10025 10026 10051 10064
subst 10024 193 5 8435 10065
subst 10018 135 17 10023 10066
mp 6657 10016 10067
intro 10068
mp 10015 832 10069
intro 10070
gen 10071
mp 196 10011 10072
intro 10073
dne 10074
mp 6660 832 10075
intro 10076
= 112 1
= 112 113
= 1 6036
refl 7636
law 10081
subst 10080 7636 17 8052 10082
subst 10079 0 1 9203 10083
subst 10078 25 5 832 10084
mp 37 832 10085
intro 10086
dne 10087
mp 6660 832 10088
intro 10089
mp 192 10077 10090
intro 10091
dne 10092
mp 6660 832 10093
intro 10094
gen 10095
mp 107 832 10096
intro 10097
dne 10098
intro 10099
intro 10100
gen 10101
gen 10102
mp 211 10010 10103
intro 10104
imp 186 89
= 8 168
imp 10107 89
all 10108
imp 10109 89
imp 10106 10110
all 10111
imp 206 10112
all 10113
imp 97 89
imp 10115 9538
all 10116
ind 206
mp 97 832 6668
intro 10119
dne 10120
intro 10121
gen 10122
mp 10117 10118 10123
= 25 283
imp 10125 89
all 10126
imp 10127 89
spec 175 1 832
spec 174 17 10129
imp 9599 363
spec 10131 1 832
= 562 6
imp 10133 89
all 10134
imp 10135 89
imp 635 10136
spec 175 17 832
spec 10137 1 10138
mp 121 10139 832
subst 2912 193 5 8435 10140
mp 6660 832 10141
intro 10142
mp 272 10132 10143
mp 264 10130 10144
subst 9595 193 5 8435 10145
mp 10128 832 10146
intro 10147
gen 10148
mp 196 10011 10149
intro 10150
dne 10151
mp 10110 832 10152
intro 10153
spec 97 6 832
subst 9521 0 1 9203 10155
mp 10110 832 10156
intro 10157
mp 192 10154 10158
intro 10159
dne 10160
intro 10161
gen 10162
intro 10163
gen 10164
mp 10114 10124 10165
mp 207 10105 10166
intro 10167
= 193 0
imp 10169 89
= 6 193
imp 10171 89
all 10172
imp 10173 89
imp 10170 10174
imp 198 10175
all 10176
= 0 0
imp 10178 89
= 0 193
imp 10180 89
all 10181
imp 10182 89
imp 10179 10183
ind 198
refl 0
law 10186
mp 10178 832 10187
intro 10188
dne 10189
intro 10190
mp 10184 10185 10191
= 193 193
spec 10172 1 832
refl 193
law 10195
mp 10193 10194 10196
intro 10197
intro 10198
intro 10199
gen 10200
mp 10177 10192 10201
mp 199 10168 10202
intro 10203
mp 186 9996 832
spec 110 1 832
spec 109 5 10206
subst 1693 5 1 832 1695
mp 3767 10207 10208
mp 204 10205 10209
mp 2897 2898 10210
intro 10211
intro 10212
gen 10213
gen 10214
mp 190 10204 10215
intro 10216
nz 1
law 10218
+ 5 193
= 10220 7634
+ 1 6
= 10222 7666
= 6 0
imp 10223 10224
+ 1 168
= 10226 13
= 168 5
imp 10227 10228
all 10229
spec 46 193 832
spec 10230 0 10231
spec 10225 5 10232
+ 17 6
= 10234 1
= 1 7636
refl 7634
law 10237
subst 10236 7634 5 7640 10238
subst 7612 5 7634 10239 832
+ 17 5181
= 10241 1
+ 17 216
= 10243 7622
spec 5272 51 5273
spec 10244 1 10245
subst 10242 6516 7609 7620 10246
= 10234 25
refl 10220
law 10249
subst 10248 193 216 7680 10250
subst 10235 6515 7609 10247 10251
subst 10235 7609 7 7655 10252
subst 10235 7 7634 10240 10253
mp 10221 10233 10254
mp 10169 10219 10255
mp 89 832 10256
intro 10257
gen 10258
mp 179 832 10259
intro 10260
dne 10261
intro 10262
gen 10263
mp 182 10217 10264
intro 10265
spec 9878 1 832
+ 283 5
= 10268 193
= 1 135
refl 25
law 10271
subst 10270 25 5 832 10272
subst 1693 5 25 10273 1695
= 10268 1
+ 51 42
s 25
s 135
= 1 10278
= 10278 1
+ 42 51
+ 5 112
+ 10282 51
= 10283 1
+ 1 7613
spec 6517 17 6519
+ 1 7631
+ 5 6032
= 10288 8
refl 10287
law 10290
subst 10289 7631 7613 8047 10291
+ 10282 1
= 10293 5270
spec 22 17 4962
spec 10294 51 10295
subst 10284 10287 10285 10292 10296
subst 10284 10285 10276 10286 10297
s 42
= 1 10283
+ 42 0
s 10301
+ 10282 0
s 10303
= 10304 193
add0 42
law 10306
refl 10302
law 10308
subst 10305 10301 42 10307 10309
addS 42 0
law 10311
subst 10284 10302 10299 10310 10312
refl 10281
law 10314
subst 10300 10281 10299 10313 10315
= 10278 193
spec 2638 1 2639
refl 10277
law 10319
subst 10317 25 42 10318 10320
subst 10280 10299 10281 10316 10321
subst 10280 10281 10276 10298 10322
subst 10279 10277 10276 10323 10320
+ 5824 5
= 10325 1
+ 51 135
= 10327 216
refl 7622
law 10329
subst 10328 25 42 10318 10330
= 10052 10033
spec 7064 17 7065
spec 10332 1 10333
subst 10326 7622 10276 10331 10334
= 10268 13
refl 169
law 10337
subst 10336 168 7613 8062 10338
subst 10275 7621 10276 10335 10339
subst 10275 10276 10277 10324 10340
subst 10269 25 5 10274 10341
mp 170 10267 10342
intro 10343
mp 9880 832 10344
intro 10345
gen 10346
mp 107 832 10347
intro 10348
dne 10349
intro 10350
gen 10351
gen 10352
mp 176 10266 10353
intro 10354
spec 130 1 832
+ 113 5
= 10357 18
= 5747 113
= 2436 112
imp 10359 10360
= 2278 8
= 2277 5
imp 10362 10363
all 10364
spec 40 113 832
spec 10365 17 10366
spec 10361 5 10367
+ 2436 17
= 10369 1
+ 1 10282
+ 133 5
= 1 10372
= 10372 1
+ 17 127
+ 10375 5
= 10376 1
+ 5 2637
spec 32 112 5288
+ 17 2436
= 10380 25
refl 5270
law 10382
subst 10381 113 2637 10036 10383
+ 10375 1
+ 17 128
= 10385 10386
spec 4919 112 4920
spec 10387 1 10388
subst 10377 5270 10378 10384 10389
subst 10377 10378 10371 10379 10390
= 10372 13
spec 5419 5 5420
refl 159
law 10394
subst 10392 135 10282 10393 10395
subst 10374 10293 10371 10391 10396
subst 10373 159 10371 10397 10395
+ 2637 5
+ 5 127
+ 10400 17
= 10401 1
+ 1 135
+ 5 133
= 10404 8
refl 10403
law 10406
subst 10405 135 10282 10393 10407
+ 10400 1
= 10409 5440
spec 22 112 4962
spec 10410 5 10411
subst 10402 10403 10371 10408 10412
= 10369 42
refl 10357
law 10415
subst 10414 113 2637 10036 10416
subst 10370 10399 10371 10413 10417
subst 10370 10371 159 10398 10418
subst 10370 159 18 832 10419
mp 10358 10368 10420
mp 114 10356 10421
intro 10422
mp 132 832 10423
intro 10424
gen 10425
mp 162 832 10426
intro 10427
dne 10428
intro 10429
gen 10430
gen 10431
gen 10432
mp 167 10355 10433
intro 10434
* 364 112
+ 10436 1
= 10437 146
imp 10438 89
all 10439
imp 10440 89
* 512 127
+ 10442 1
= 10443 10436
imp 10444 89
all 10445
imp 10446 89
+ 5655 5526
+ 10436 10448
= 10449 146
spec 10445 10448 832
+ 5680 64
+ 10442 10452
= 10453 6173
= 1 4799
refl 475
law 10456
subst 10455 475 127 832 10457
subst 3713 127 475 10458 3715
* 4799 5
+ 5680 10460
+ 10442 10461
* 4799 1
= 10462 10463
= 1 2436
refl 113
law 10466
subst 10465 113 17 832 10467
subst 4830 17 113 10468 4837
= 10462 1
+ 5655 5795
+ 4843 10471
+ 64 10472
* 475 113
* 4799 2436
= 1 10475
= 10475 1
+ 5 364
* 10478 2637
+ 17 512
* 10480 10400
= 10481 1
+ 64 5655
+ 4843 5795
+ 10483 10484
+ 5679 5680
* 127 512
+ 4862 10487
+ 10486 10488
= 10489 1
+ 5655 10484
+ 64 10491
+ 5680 10488
+ 5679 10493
= 10494 5698
+ 5680 4889
+ 4862 7049
= 10496 10497
spec 8106 4843 8107
spec 10498 5795 10499
refl 10492
law 10501
subst 10495 10491 10472 10500 10502
+ 10486 1
+ 5679 7049
= 10504 10505
spec 5815 5655 5816
spec 10506 10484 10507
subst 10490 10492 10473 10503 10508
* 5 2637
* 364 2637
+ 10510 10511
* 17 10400
* 512 10400
+ 10513 10514
= 10515 1
+ 10483 10511
+ 10486 10514
= 10518 10504
= 10514 1
+ 5178 10436
+ 5499 10442
= 10522 1
+ 4843 10436
+ 4862 10442
= 10525 4889
spec 5506 112 5507
refl 10524
law 10528
subst 10526 10436 5795 10527 10529
+ 1 10442
= 10522 10531
refl 10521
law 10533
subst 10532 5178 4843 5508 10534
subst 10523 10524 10484 10530 10535
* 512 8
+ 5499 5505
= 10537 10538
* 519 8
* 519 5
+ 10541 8250
= 10540 10542
all 10543
spec 74 364 832
spec 10544 1 10545
spec 10539 112 10546
subst 10520 10521 10484 10536 10547
refl 10517
law 10549
subst 10519 10511 10484 10548 10550
+ 1 10514
= 10515 10552
= 10513 1
+ 59 5655
+ 69 5680
= 10556 7926
refl 10555
law 10558
subst 10557 59 64 7109 10559
spec 5030 1 5031
spec 72 112 10561
subst 10554 10555 10483 10560 10562
refl 10512
law 10564
subst 10553 10510 10483 10563 10565
subst 10516 10517 10485 10551 10566
* 10480 1
+ 70 5505
= 10568 10569
* 135 1
+ 238 59
= 10571 10572
all 10573
spec 80 5 832
spec 10574 364 10575
spec 10570 2637 10576
subst 10482 10512 10485 10567 10577
subst 10482 10485 10473 10509 10578
* 10478 113
* 10480 2436
= 10581 10568
refl 10580
law 10583
subst 10582 113 2637 10036 10584
* 1 2436
= 10475 10586
spec 5124 5 5125
refl 10474
law 10589
subst 10587 475 10478 10588 10590
subst 10477 10580 10479 10585 10591
subst 10477 10479 10473 10579 10592
subst 10476 10474 10473 10593 10590
+ 4843 5655
+ 64 10595
+ 5795 10596
+ 4862 5680
+ 5679 10598
+ 10487 10599
= 10600 1
+ 5795 10595
+ 64 10602
+ 10487 10598
+ 5679 10604
= 10605 5698
= 10604 1
+ 5795 5655
+ 4843 10608
+ 10487 5680
+ 4862 10610
= 10611 4889
+ 10487 1
+ 1 10487
= 10613 10614
spec 15 5795 832
spec 10615 5655 10616
refl 10609
law 10618
subst 10612 10608 10471 10617 10619
+ 10487 4889
+ 4862 10613
= 10621 10622
* 364 519
+ 10624 8
+ 10624 1
+ 5 10626
= 10625 10627
all 10628
spec 34 5795 832
spec 10629 4843 10630
spec 10623 5655 10631
subst 10607 10609 10472 10620 10632
refl 10603
law 10634
subst 10606 10602 10472 10633 10635
+ 10487 5698
+ 5679 10613
= 10637 10638
spec 10629 64 10630
spec 10639 10595 10640
subst 10601 10603 10473 10636 10641
* 475 1
+ 5655 10643
+ 5795 10644
+ 10487 10461
= 10646 10613
= 10461 1
+ 64 4843
+ 5655 10649
+ 5679 4862
+ 5680 10651
= 10652 1
+ 5655 4843
+ 64 10654
+ 5680 4862
+ 5679 10656
= 10657 5698
spec 7927 4843 7928
refl 10655
law 10660
subst 10658 10654 10595 10659 10661
+ 5680 5698
= 10663 10505
spec 8106 64 8107
spec 10664 4843 10665
subst 10653 10655 10596 10662 10666
= 10461 7049
= 10460 1
* 10478 1
* 10480 5
= 10671 1
+ 59 5178
+ 69 5499
= 10674 1
+ 64 5178
+ 5679 5499
= 10677 5698
refl 10676
law 10679
subst 10678 5178 4843 5508 10680
= 10674 5512
refl 10673
law 10683
subst 10682 59 64 7109 10684
subst 10675 10676 10649 10681 10685
spec 10570 1 10576
subst 10672 10673 10649 10686 10687
= 10460 64
refl 10643
law 10690
subst 10689 475 10478 10588 10691
subst 10669 10670 10649 10688 10692
refl 10644
law 10694
subst 10668 10643 10649 10693 10695
subst 10648 10650 10596 10667 10696
refl 10645
law 10698
subst 10647 10644 10596 10697 10699
+ 1 10461
= 10462 10701
+ 10436 10644
refl 10703
law 10704
subst 10702 10436 5795 10527 10705
subst 10470 10645 10597 10700 10706
subst 10470 10597 10473 10642 10707
subst 10470 10473 10474 10594 10708
subst 10464 113 17 10469 10709
subst 10454 475 127 10459 10710
mp 10450 10451 10711
intro 10712
mp 10447 832 10713
intro 10714
gen 10715
mp 116 832 10716
intro 10717
dne 10718
mp 10441 832 10719
intro 10720
gen 10721
mp 131 832 10722
intro 10723
dne 10724
intro 10725
intro 10726
gen 10727
gen 10728
gen 10729
gen 10730
mp 158 10435 10731
intro 10732
+ 364 112
+ 10734 1
= 10735 133
imp 10736 89
all 10737
imp 10738 89
+ 512 127
+ 10740 1
= 10741 10734
imp 10742 89
all 10743
imp 10744 89
+ 10734 8
= 10746 133
spec 10743 8 832
+ 10740 18
= 10749 2637
+ 4799 1
= 10749 10751
= 10749 1
+ 112 364
+ 5 10754
+ 1 10755
+ 475 113
+ 4799 2436
= 1 10758
= 10758 1
+ 10478 2637
+ 10480 10400
= 10762 1
+ 1 10754
+ 5 10764
spec 32 10754 5288
+ 364 2637
+ 5 10767
+ 512 10400
+ 17 10769
= 10770 25
= 10769 1
+ 1 10734
+ 5 10740
= 10774 8
spec 5124 112 5125
refl 10773
law 10777
subst 10775 10734 10754 10776 10778
+ 512 8
+ 5 2358
= 10780 10781
+ 519 8
+ 5 2373
= 10783 10784
all 10785
spec 34 364 832
spec 10786 1 10787
spec 10782 112 10788
subst 10772 10773 10764 10779 10789
refl 10768
law 10791
subst 10771 10767 10764 10790 10792
+ 10480 1
+ 17 2358
= 10794 10795
spec 4919 364 4920
spec 10796 2637 10797
subst 10763 10768 10765 10793 10798
subst 10763 10765 10756 10766 10799
+ 10478 113
+ 10480 2436
= 10802 10794
refl 10801
law 10804
subst 10803 113 2637 10036 10805
+ 1 2436
= 10758 10807
refl 10757
law 10809
subst 10808 475 10478 10588 10810
subst 10760 10801 10761 10806 10811
subst 10760 10761 10756 10800 10812
subst 10759 10757 10756 10813 10810
+ 10754 13
+ 127 512
+ 10816 4971
= 10817 1
+ 1 10478
+ 112 10819
+ 5 10480
+ 127 10821
= 10822 1
+ 112 10478
+ 1 10824
+ 127 10480
+ 5 10826
= 10827 8
+ 127 25
= 10829 10386
spec 5431 5 5432
spec 10830 364 10831
refl 10825
law 10833
subst 10828 10824 10755 10832 10834
spec 5441 10478 5442
subst 10823 10825 10756 10835 10836
+ 364 13
+ 112 10838
+ 512 4971
+ 127 10840
= 10841 128
= 10840 1
+ 1 475
+ 5 4799
= 10845 8
refl 10844
law 10847
subst 10846 475 10478 10588 10848
spec 10782 5 10788
subst 10843 10844 10819 10849 10850
refl 10839
law 10852
subst 10842 10838 10819 10851 10853
+ 10816 1
+ 127 2358
= 10855 10856
+ 475 1
= 10858 5428
all 10859
spec 23 112 832
spec 10860 364 10861
spec 10857 13 10862
subst 10818 10839 10820 10854 10863
subst 10818 10820 10756 10837 10864
+ 10754 8
+ 10816 18
= 10867 10855
refl 10866
law 10869
subst 10868 8 13 5230 10870
+ 1 18
= 10749 10872
refl 10746
law 10874
subst 10873 10734 10754 10776 10875
subst 10753 10866 10815 10871 10876
subst 10753 10815 10756 10865 10877
subst 10753 10756 10757 10814 10878
subst 10752 113 17 10469 10879
subst 10750 475 127 10459 10880
mp 10747 10748 10881
intro 10882
mp 10745 832 10883
intro 10884
gen 10885
mp 116 832 10886
intro 10887
dne 10888
mp 10739 832 10889
intro 10890
gen 10891
mp 131 832 10892
intro 10893
dne 10894
intro 10895
intro 10896
gen 10897
gen 10898
gen 10899
gen 10900
mp 145 10733 10901
intro 10902
= 5439 17
spec 9792 8 832
+ 364 18
= 10906 1
= 10906 13
= 1 2277
subst 10909 2436 112 832 2443
refl 112
law 10911
subst 6851 112 2436 10910 10912
+ 1 10400
+ 2277 5
= 1 10915
= 10915 1
+ 2634 5
= 10918 1
+ 5 3747
spec 32 127 5288
+ 17 475
= 10922 25
spec 5195 1 5196
refl 5440
law 10925
subst 10923 128 3747 10924 10926
+ 2634 1
+ 17 2346
= 10928 10929
spec 4919 127 4920
spec 10930 1 10931
subst 10919 5440 10920 10927 10932
subst 10919 10920 10914 10921 10933
= 10915 13
spec 5195 5 5196
refl 5747
law 10937
subst 10935 2436 10400 10936 10938
subst 10917 10409 10914 10934 10939
subst 10916 5747 10914 10940 10938
+ 127 13
+ 364 4971
= 10943 1
+ 5 2277
= 10945 8
refl 10807
law 10947
subst 10946 2436 10400 10936 10948
all 10782
spec 34 127 832
spec 10950 1 10951
spec 5430 5 10952
subst 10944 10807 10914 10949 10953
= 10906 2346
refl 5439
law 10956
subst 10955 8 13 5230 10957
subst 10907 10942 10914 10954 10958
subst 10907 10914 5747 10941 10959
subst 10908 2436 112 10913 10960
subst 10907 113 17 10469 10961
mp 10904 10905 10962
intro 10963
mp 9794 832 10964
intro 10965
gen 10966
mp 116 832 10967
intro 10968
dne 10969
mp 4466 832 10970
intro 10971
gen 10972
mp 116 832 10973
intro 10974
dne 10975
intro 10976
intro 10977
gen 10978
gen 10979
gen 10980
mp 126 10903 10981
intro 10982
= 7634 1
spec 106 0 832
= 7636 1
subst 10986 5 1 832 7640
mp 10984 10985 10987
intro 10988
intro 10989
gen 10990
gen 10991
mp 111 10983 10992
intro 10993
= 7661 193
spec 100 51 832
= 1 6
subst 10997 193 216 7680 10196
subst 7665 216 193 10998 7663
mp 10995 10996 10999
intro 11000
gen 11001
mp 103 10994 11002
intro 11003
spec 95 1 832
spec 3 1 832
mp 3 11005 11006
intro 11007
gen 11008
mp 98 11004 11009
intro 11010
= 7666 1
spec 90 0 832
mp 11012 11013 7670
intro 11014
gen 11015
mp 93 11011 11016
intro 11017
* 69 193
* 5 193
* 17 11020
= 11019 11021
imp 84 11022
all 11023
* 59 0
* 1 0
* 5 11026
= 11025 11027
ind 84
* 69 0
= 11030 1
* 5 0
* 17 0
= 11033 70
= 1 11032
mul0 1
law 11036
refl 11026
law 11038
subst 11035 11026 0 11037 11039
refl 11032
law 11041
subst 11034 0 11026 11040 11042
= 1 11033
mul0 5
law 11045
subst 11044 11032 0 11046 11042
subst 9197 11032 11027 11043 11047
mul0 59
law 11049
subst 11031 0 11027 11048 11050
mp 11028 11029 11051
* 348 6
= 11053 1
+ 82 69
* 348 5
+ 11056 348
= 11057 1
+ 83 69
+ 8357 348
= 11060 1
+ 59 5
* 17 11062
+ 69 17
* 112 11064
= 11065 238
* 17 6
= 1 11067
mulS 5 1
law 11069
refl 11020
law 11071
subst 11068 11020 11062 11070 11072
refl 11063
law 11074
subst 11066 11062 11020 11073 11075
= 1 11065
+ 69 1
* 112 11078
+ 8357 238
= 11079 11080
spec 5883 59 5884
spec 11081 5 11082
subst 11077 11063 11059 11083 11075
subst 11061 11063 11021 11076 11084
= 11057 7414
refl 11055
law 11087
subst 11086 82 83 832 11088
subst 11058 11059 11021 11085 11089
mulS 69 1
law 11091
subst 11054 11055 11021 11090 11092
intro 11093
gen 11094
mp 11024 11052 11095
gen 11096
gen 11097
mp 87 11018 11098
intro 11099
+ 112 17
* 11101 5
= 11102 1
* 1 18
* 5 11101
= 11105 1
+ 7017 64
+ 5655 5679
= 11108 1
+ 70 64
+ 148 5679
+ 148 1
= 11111 11112
spec 66 1 832
spec 65 5 11114
refl 11110
law 11116
subst 11113 64 59 11115 11117
+ 1 5679
= 11108 11119
spec 65 17 11114
refl 11107
law 11122
subst 11120 7017 70 11121 11123
subst 11109 11110 77 11118 11124
* 5 113
+ 5655 59
= 11126 11127
spec 73 17 5067
spec 11128 5 11129
subst 11106 11107 77 11125 11130
* 11101 1
* 1 11101
= 11132 11133
spec 66 18 832
spec 11134 1 11135
subst 11103 11104 77 11131 11136
gen 11137
gen 11138
gen 11139
mp 81 11100 11140
intro 11141
* 17 10220
* 17 193
+ 69 11144
= 11143 11145
imp 72 11146
all 11147
* 5 7666
+ 59 11032
= 11149 11150
ind 72
* 17 7634
= 11153 1
= 69 1
+ 59 0
+ 69 0
= 11157 11078
refl 11156
law 11159
subst 11158 0 11032 11047 11160
= 1 11157
add0 59
law 11163
subst 11162 11156 59 11164 11160
subst 11155 11156 11150 11161 11165
= 11153 70
refl 11149
law 11168
subst 11167 7666 1 7670 11169
subst 11154 59 11150 11166 11170
mp 11151 11152 11171
* 112 10234
= 11173 1
* 17 9
s 18
* 112 11176
= 11177 1
+ 68 17
* 112 18
+ 11180 112
= 11181 1
+ 71 17
+ 348 148
+ 11184 112
= 11185 1
+ 70 17
+ 69 11187
+ 148 112
+ 348 11189
+ 348 1
= 11190 11191
* 112 6
= 1 11193
mulS 17 1
law 11195
refl 11144
law 11197
subst 11194 11144 11187 11196 11198
refl 11188
law 11200
subst 11192 11187 11144 11199 11201
+ 11184 1
+ 348 11112
= 11203 11204
+ 5650 5
+ 11206 1
+ 5650 8
= 11207 11208
all 11209
spec 23 69 832
spec 11210 70 11211
spec 11205 17 11212
subst 11186 11188 11145 11202 11213
= 11181 2637
refl 11179
law 11216
subst 11215 68 71 832 11217
subst 11182 11183 11145 11214 11218
mulS 17 8
law 11220
subst 11178 11179 11145 11219 11221
= 11173 238
addS 5 1
law 11224
refl 11143
law 11226
subst 11223 10220 9 11225 11227
subst 11174 11175 11145 11222 11228
intro 11229
gen 11230
mp 11148 11172 11231
gen 11232
gen 11233
mp 75 11142 11234
intro 11235
= 11020 9223
imp 65 11237
all 11238
= 11026 48
ind 65
= 11032 1
* 0 5
= 1 11243
spec 49 1 832
refl 48
law 11246
subst 11244 48 0 11245 11247
subst 11242 0 48 11248 11037
mp 11240 11241 11249
= 11067 1
= 11064 1
+ 64 5
* 6 17
= 1 11254
spec 62 1 832
spec 61 5 11256
refl 9223
law 11258
subst 11255 9223 11253 11257 11259
= 11064 42
refl 11062
law 11262
subst 11261 59 64 832 11263
subst 11252 11253 9223 11260 11264
subst 11251 11062 9223 11265 11070
intro 11266
gen 11267
mp 11239 11250 11268
gen 11269
mp 67 11236 11270
intro 11271
* 6 193
+ 11020 193
= 11273 11274
imp 61 11275
all 11276
+ 11026 0
= 9347 11278
ind 61
= 9351 1
+ 11032 0
= 1 11282
add0 11026
law 11284
refl 11278
law 11286
subst 11283 11278 11026 11285 11287
subst 9197 11026 11278 11288 11040
subst 11281 0 11278 11289 9355
mp 11279 11280 11290
* 168 6
= 11292 1
+ 7891 168
= 11294 1
+ 60 6
+ 69 5
+ 11297 168
= 11298 1
+ 60 5
s 11300
+ 11297 17
s 11302
= 11303 1
+ 11062 1
s 11305
+ 11064 5
s 11307
= 11308 1
+ 11062 193
+ 11064 6
= 11311 10222
refl 11310
law 11313
subst 11312 11062 11020 11073 11314
= 1 11311
addS 11062 1
law 11317
subst 11316 11310 11306 11318 11314
subst 11309 11310 11274 11315 11319
= 11303 193
+ 11297 1
+ 11078 5
= 11322 11323
+ 445 1
+ 11191 5
= 11325 11326
all 11327
spec 29 59 832
spec 11328 1 11329
spec 11324 5 11330
refl 11301
law 11332
subst 11321 11300 11305 11331 11333
subst 11304 11306 11274 11320 11334
addS 60 5
law 11336
subst 11299 11301 11274 11335 11337
= 11294 10226
subst 11339 58 60 832 9475
subst 11295 11296 11274 11338 11340
mulS 6 1
law 11342
subst 11293 9473 11274 11341 11343
intro 11344
gen 11345
mp 11277 11291 11346
gen 11347
mp 63 11272 11348
intro 11349
* 51 193
= 11351 193
imp 56 11352
all 11353
* 51 0
= 11355 0
ind 56
mul0 51
law 11358
mp 11356 11357 11359
* 51 6
= 11361 1
+ 55 51
+ 758 51
= 11364 1
+ 55 0
s 11366
+ 758 0
s 11368
= 11369 1
s 55
= 759 193
refl 11371
law 11373
subst 11372 55 1 832 11374
= 11369 193
add0 55
law 11377
refl 11367
law 11379
subst 11376 11366 55 11378 11380
subst 11370 11371 193 11375 11381
addS 55 0
law 11383
subst 11365 11367 193 11382 11384
mulS 51 1
law 11386
subst 11362 11363 193 11385 11387
intro 11388
gen 11389
mp 11354 11360 11390
mp 57 11350 11391
intro 11392
= 5013 1
+ 11026 1
+ 11032 5
= 11396 1
= 11396 13
refl 11395
law 11399
subst 11398 11026 0 11037 11400
subst 11397 2 1 11006 11401
mulS 1 0
law 11403
subst 11394 11395 1 11402 11404
gen 11405
mp 54 11393 11406
intro 11407
* 0 193
= 11409 0
imp 49 11410
all 11411
* 0 0
= 11413 0
ind 49
mul0 0
law 11416
mp 11414 11415 11417
* 0 6
= 11419 1
+ 48 0
+ 11243 0
= 11422 1
add0 48
law 11424
subst 11423 48 0 832 11425
mulS 0 1
law 11427
subst 11420 11421 0 11426 11428
intro 11429
gen 11430
mp 11412 11418 11431
mp 50 11408 11432
intro 11433
= 113 25
imp 11435 3744
= 128 8
= 127 5
imp 11437 11438
all 11439
spec 40 17 832
spec 11440 5 11441
spec 11436 1 11442
= 135 1
= 10282 1
spec 14 5 7662
subst 11445 13 8 11446 832
subst 11444 42 8 11447 10318
mp 36 11443 11448
intro 11449
gen 11450
gen 11451
gen 11452
mp 47 11434 11453
intro 11454
+ 17 193
= 11456 10220
imp 11457 37
imp 38 11458
all 11459
= 7634 7666
imp 11461 104
ind 38
subst 10986 7666 1 7670 832
subst 1638 7634 1 11464 10239
intro 11465
mp 11462 11463 11466
= 10277 9
inj 25 8
law 11469
+ 112 6
= 11471 1
subst 11472 10220 9 11225 832
= 1 11471
addS 17 1
law 11475
refl 11456
law 11477
subst 11474 11456 10277 11476 11478
subst 10280 11456 9 11473 11479
mp 11468 11470 11480
mp 36 832 11481
intro 11482
intro 11483
gen 11484
mp 11460 11467 11485
gen 11486
gen 11487
mp 41 11455 11488
intro 11489
+ 112 18
= 11491 1
+ 11101 5
= 11493 1
+ 4971 1
+ 17 112
+ 11496 1
= 11497 5725
spec 4919 17 4920
spec 11498 1 11499
= 11493 13
spec 2638 5 2639
refl 19
law 11503
subst 11501 18 4971 11502 11504
subst 11494 11495 31 11500 11505
= 1 11493
+ 11101 1
= 11508 5724
spec 5749 5 5750
spec 11509 1 11510
subst 11507 19 20 11511 11504
subst 11492 19 31 11506 11512
gen 11513
gen 11514
gen 11515
mp 35 11490 11516
intro 11517
+ 17 13
+ 135 17
= 1 11520
spec 5749 1 5750
spec 4918 5 11522
refl 26
law 11524
subst 11521 26 11519 11523 11525
= 11491 113
refl 20
law 11528
subst 11527 8 13 5230 11529
subst 11492 11519 26 11526 11530
subst 11494 20 26 11531 11511
gen 11532
gen 11533
gen 11534
mp 30 11518 11535
intro 11536
+ 18 193
+ 17 10220
= 11538 11539
imp 21 11540
all 11541
+ 8 0
+ 5 7666
= 11543 11544
ind 21
+ 18 0
= 11547 1
= 18 25
= 1 7634
refl 7666
law 11551
subst 11550 7666 1 7670 11552
refl 8
law 11554
subst 11549 1 7666 11553 11555
add0 8
law 11557
subst 11548 8 11544 11556 11558
mp 11545 11546 11559
+ 11101 6
= 11561 1
s 19
s 11493
= 11564 1
s 20
s 11491
= 11567 1
+ 17 9
+ 112 11176
= 11570 113
= 1 10234
subst 11572 10220 9 11225 10250
refl 11569
law 11574
subst 11571 9 10220 11573 11575
= 1 11570
addS 17 8
law 11578
subst 11577 11569 11566 11579 11575
subst 11568 11569 11539 11576 11580
= 11564 193
refl 11563
law 11583
subst 11582 19 20 832 11584
subst 11565 11566 11539 11581 11585
addS 18 1
law 11587
subst 11562 11563 11539 11586 11588
intro 11589
gen 11590
mp 11542 11560 11591
gen 11592
gen 11593
mp 24 11537 11594
intro 11595
= 10220 7604
imp 14 11597
all 11598
= 7666 2
ind 14
+ 0 5
= 1 11602
refl 2
law 11604
subst 11603 2 1 11006 11605
subst 10984 1 2 11606 7670
mp 11600 11601 11607
= 11176 1
s 13
= 1 7607
spec 11 1 832
spec 10 5 11612
subst 11611 7604 11610 11613 7682
= 11176 193
refl 9
law 11616
subst 11615 8 13 832 11617
subst 11609 11610 7604 11614 11618
subst 10235 9 7604 11619 11225
intro 11620
gen 11621
mp 11599 11608 11622
gen 11623
mp 16 11596 11624
intro 11625
+ 6 193
s 10220
= 11627 11628
imp 10 11629
all 11630
+ 193 0
= 11632 7667
ind 10
+ 6 0
= 11635 1
subst 10171 1 7666 11553 10196
add0 193
law 11638
subst 11636 193 7667 11637 11639
mp 11633 11634 11640
+ 168 6
= 11642 1
s 7
s 7610
= 11645 1
s 9
s 11176
= 11648 193
refl 11647
law 11650
subst 11649 9 10220 11573 11651
= 11645 193
refl 11644
law 11654
subst 11653 7 9 832 11655
subst 11646 11647 11628 11652 11656
addS 6 1
law 11658
subst 11643 11644 11628 11657 11659
intro 11660
gen 11661
mp 11631 11641 11662
gen 11663
mp 12 11626 11664
intro 11665
+ 0 193
= 11667 193
imp 3 11668
all 11669
+ 0 0
= 11671 0
ind 3
add0 0
law 11674
mp 11672 11673 11675
+ 0 6
= 11677 1
s 2
s 11602
= 11680 193
refl 11679
law 11682
subst 11681 2 1 832 11683
addS 0 1
law 11685
subst 11678 11679 193 11684 11686
intro 11687
gen 11688
mp 11670 11676 11689
mp 4 11666 11690"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n1)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n2)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + (Nat.succ n2))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n1))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ n2)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + (Nat.succ n2)))))))))))))) :=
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
