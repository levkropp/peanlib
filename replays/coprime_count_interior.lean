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
  peanis_table% "v n1
v n0
* 0 1
v n5
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
+ 15 1
* 15 0
s 21
= 20 22
imp 23 5
all 24
imp 25 5
v n2
* 1 22
+ 28 14
= 27 29
imp 30 5
all 31
imp 32 5
imp 33 5
imp 26 34
imp 35 5
s 27
+ 37 1
v n8
= 38 39
imp 40 5
all 41
imp 42 5
s 0
+ 44 1
* 37 9
s 46
= 45 47
imp 48 5
all 49
imp 50 5
v n4
* 1 47
+ 53 0
= 52 54
imp 55 5
all 56
imp 57 5
imp 58 5
imp 51 59
imp 60 5
v n11
v n10
* 62 63
= 2 64
imp 65 5
all 66
imp 67 5
imp 68 17
all 69
s 44
+ 71 1
s 37
* 73 9
s 74
= 72 75
imp 76 5
all 77
imp 78 5
* 1 75
+ 80 44
= 52 81
imp 82 5
all 83
imp 84 5
imp 85 5
imp 79 86
imp 87 5
imp 70 88
imp 70 5
= 45 75
imp 91 5
all 92
imp 93 5
+ 80 0
= 52 95
imp 96 5
all 97
imp 98 5
imp 99 5
imp 94 100
imp 101 5
imp 90 102
imp 103 5
imp 89 104
imp 105 5
imp 61 106
imp 43 107
all 108
all 109
s 52
+ 111 1
v n6
s 113
* 114 0
s 115
= 112 116
imp 117 5
all 118
imp 119 5
* 1 116
+ 121 52
= 27 122
imp 123 5
all 124
imp 125 5
imp 126 5
imp 120 127
imp 128 5
imp 129 5
imp 110 130
imp 131 5
imp 132 5
imp 36 133
imp 134 5
imp 135 5
all 136
imp 137 5
imp 138 5
all 139
imp 140 5
v n7
= 38 142
imp 143 5
all 144
imp 145 5
= 2 63
imp 147 5
all 148
imp 149 5
imp 150 17
all 151
imp 152 88
imp 152 5
imp 154 102
imp 155 5
imp 153 156
imp 157 5
imp 61 158
imp 146 159
all 160
all 161
s 9
+ 163 1
s 3
* 165 0
s 166
= 164 167
imp 168 5
all 169
imp 170 5
* 1 167
+ 172 9
= 27 173
imp 174 5
all 175
imp 176 5
imp 177 5
imp 171 178
imp 179 5
imp 180 5
imp 162 181
imp 182 5
imp 183 5
imp 36 184
imp 185 5
imp 186 5
all 187
imp 188 5
imp 189 5
all 190
imp 191 5
imp 43 159
all 193
all 194
+ 52 9
s 196
+ 197 1
= 198 116
imp 199 5
all 200
imp 201 5
+ 121 196
= 27 203
imp 204 5
all 205
imp 206 5
imp 207 5
imp 202 208
imp 209 5
imp 210 5
imp 195 211
imp 212 5
imp 213 5
imp 36 214
imp 215 5
imp 216 5
all 217
imp 218 5
imp 219 5
all 220
imp 221 5
imp 192 222
imp 141 223
all 224
all 225
s 39
= 38 227
imp 228 5
all 229
imp 230 5
imp 231 107
all 232
all 233
s 114
* 235 0
s 236
= 112 237
imp 238 5
all 239
imp 240 5
* 1 237
+ 242 52
= 27 243
imp 244 5
all 245
imp 246 5
imp 247 5
imp 241 248
imp 249 5
imp 250 5
imp 234 251
imp 252 5
imp 253 5
imp 36 254
imp 255 5
imp 256 5
all 257
imp 258 5
imp 259 5
all 260
imp 261 5
imp 231 159
all 263
all 264
= 198 237
imp 266 5
all 267
imp 268 5
+ 242 196
= 27 270
imp 271 5
all 272
imp 273 5
imp 274 5
imp 269 275
imp 276 5
imp 277 5
imp 265 278
imp 279 5
imp 280 5
imp 36 281
imp 282 5
imp 283 5
all 284
imp 285 5
imp 286 5
all 287
imp 288 5
imp 192 289
imp 262 290
all 291
all 292
imp 226 293
imp 19 294
all 295
all 296
all 297
all 298"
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
imp 231 89
all 1187
imp 1188 89
imp 1189 206
all 1190
imp 398 398
imp 102 1192
all 1193
imp 1194 89
imp 92 1195
imp 1196 89
imp 1197 89
imp 102 1198
imp 1199 89
all 1200
+ 69 1
= 1202 127
imp 1203 89
imp 534 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 359 1212
all 1213
all 1214
= 17 0
= 1 127
imp 1216 1217
+ 368 5
= 1219 142
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 534 1224
imp 1225 89
imp 604 1226
imp 1227 89
imp 1218 1228
imp 1229 89
imp 1206 1230
all 1231
all 1232
all 1233
all 1234
= 5 0
= 1 17
imp 1236 1237
+ 70 5
= 1239 127
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 494 1244
imp 1245 89
imp 355 1246
imp 1247 89
imp 1238 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
all 1253
all 1254
imp 289 398
imp 608 1256
all 1257
imp 1258 89
imp 398 1259
imp 1260 89
imp 1261 89
imp 289 1262
imp 1263 89
imp 608 398
imp 289 1265
all 1266
imp 1267 89
imp 289 1268
imp 1269 89
imp 1270 89
imp 398 1271
imp 1272 89
imp 1264 1273
all 1274
all 1275
all 1276
= 368 18
imp 1278 89
all 1279
imp 1280 89
imp 1281 1171
imp 372 1282
all 1283
all 1284
all 1285
imp 1281 372
imp 1171 1287
all 1288
all 1289
all 1290
+ 17 163
+ 0 368
= 1292 1293
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 1167
all 1301
all 1302
* 479 5
+ 142 1304
* 479 1
+ 127 1306
= 1305 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
+ 127 1304
+ 17 1306
= 1315 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
= 1305 1316
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1323 1330
imp 1314 1331
all 1332
all 1333
all 1334
all 1335
* 142 5
+ 127 1337
* 142 1
+ 17 1339
= 1338 1340
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
+ 17 1337
+ 127 1339
= 1348 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1347 1356
all 1357
all 1358
all 1359
= 1339 127
imp 1361 89
all 1362
imp 1363 89
imp 1347 1323
imp 1364 1365
all 1366
all 1367
all 1368
all 1369
imp 1167 1300
all 1371
all 1372
imp 483 398
imp 608 1374
all 1375
imp 1376 89
imp 608 1377
imp 1378 89
imp 1379 89
imp 289 1380
imp 1381 89
imp 289 1374
all 1383
imp 1384 89
imp 608 1385
imp 1386 89
imp 1387 89
imp 398 1388
imp 1389 89
imp 1382 1390
imp 1314 1391
all 1392
all 1393
all 1394
all 1395
imp 1216 1236
= 7 142
imp 1398 89
all 1399
imp 1400 89
+ 463 1
= 1402 142
imp 1403 89
imp 1401 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 604 1409
imp 1410 89
imp 1397 1411
imp 1412 89
imp 1206 1413
all 1414
all 1415
all 1416
all 1417
imp 1236 206
imp 355 1209
imp 1420 89
imp 1419 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
all 1426
all 1427
= 775 479
imp 1429 89
all 1430
imp 1431 89
* 142 127
+ 1433 17
= 1434 479
imp 1435 89
imp 1432 1436
imp 1437 89
= 7 479
imp 1439 89
all 1440
imp 1441 89
+ 1337 1
= 1443 479
imp 1444 89
imp 1442 1445
imp 1446 89
= 127 5
= 17 1
imp 1449 89
imp 1448 1450
imp 1451 89
imp 1447 1452
imp 1438 1453
all 1454
all 1455
all 1456
all 1457
all 1458
all 1459
imp 1230 1206
imp 1413 1461
imp 604 1462
all 1463
all 1464
all 1465
all 1466
imp 1230 1203
imp 1413 1468
all 1469
all 1470
all 1471
all 1472
+ 142 368
= 1292 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1250 1481
all 1482
all 1483
all 1484
= 127 0
= 5 17
imp 1486 1487
= 184 142
imp 1489 89
all 1490
imp 1491 89
+ 1339 17
= 1493 127
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1492 1498
imp 1499 89
imp 474 1500
imp 1501 89
imp 1488 1502
imp 1503 89
imp 483 1265
all 1505
imp 1506 89
imp 289 1507
imp 1508 89
imp 1509 89
imp 608 1510
imp 1511 89
imp 1390 1512
imp 1504 1513
all 1514
all 1515
all 1516
all 1517
imp 1264 89
all 1519
imp 1520 89
imp 490 1521
all 1522
all 1523
all 1524
all 1521
all 1526
* 463 1
= 1528 163
imp 1529 89
all 1530
imp 1531 89
imp 1167 1532
all 1533
all 1534
all 1535
imp 1216 89
imp 1532 1167
imp 1537 1538
all 1539
all 1540
all 1541
= 368 479
imp 1543 89
all 1544
imp 1545 89
= 368 142
imp 1547 89
all 1548
imp 1549 89
imp 483 608
imp 285 1551
all 1552
imp 1553 89
imp 1550 1554
imp 1555 89
imp 1556 89
imp 1546 1557
imp 1558 89
* 17 479
= 59 1560
imp 1561 89
all 1562
imp 1563 89
* 17 142
= 59 1565
imp 1566 89
all 1567
imp 1568 89
* 17 127
= 59 1570
imp 1571 89
all 1572
imp 1573 89
imp 1569 1574
imp 1564 1575
imp 1559 1576
all 1577
all 1578
all 1579
all 1580
all 1581
imp 119 1167
all 1583
all 1584
= 55 17
imp 1586 89
all 1587
imp 1588 89
= 59 51
imp 1590 89
all 1591
imp 1592 89
imp 398 1593
imp 289 1594
all 1595
imp 1596 89
imp 97 1597
imp 1598 89
imp 1599 89
imp 1589 1600
imp 1601 89
imp 1179 1602
all 1603
all 1604
imp 398 291
all 1606
= 59 463
imp 1608 89
all 1609
imp 1610 89
imp 1611 289
imp 289 1611
imp 1613 89
imp 1612 1614
imp 1615 89
imp 1607 1616
all 1617
all 1618
all 1619
imp 398 1066
all 1621
imp 1611 398
imp 398 1611
imp 1624 89
imp 1623 1625
imp 1626 89
imp 1622 1627
all 1628
all 1629
all 1630
imp 1179 1607
all 1632
all 1633
= 59 1433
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
= 184 833
imp 1652 89
all 1653
imp 1654 89
v n12
v n11
* 1656 1657
= 59 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 291
all 1663
imp 1664 311
imp 1664 89
imp 1666 325
imp 1667 89
imp 1665 1668
imp 1669 89
imp 280 1670
imp 1655 1671
all 1672
all 1673
* 1115 5
s 1675
= 775 1676
imp 1677 89
all 1678
imp 1679 89
* 1 1676
+ 1681 127
= 17 1682
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
imp 1680 1687
imp 1688 89
imp 1689 89
imp 1674 1690
imp 1691 89
imp 1692 89
imp 261 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
all 1702
v n13
* 1704 1656
= 59 1705
imp 1706 89
all 1707
imp 1708 89
imp 1709 291
all 1710
imp 1711 311
imp 1711 89
imp 1713 325
imp 1714 89
imp 1712 1715
imp 1716 89
imp 280 1717
imp 793 1718
all 1719
all 1720
imp 1721 884
imp 1722 89
imp 1723 89
imp 261 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
* 479 142
hyp
spec 974 1736 1737
spec 1735 127 1738
s 833
= 184 1740
imp 1741 89
all 1742
imp 1743 89
= 59 1657
imp 1745 89
all 1746
imp 1747 89
imp 1748 291
all 1749
imp 1750 311
imp 1750 89
imp 1752 325
imp 1753 89
imp 1751 1754
imp 1755 89
imp 280 1756
imp 1744 1757
all 1758
all 1759
+ 479 142
s 1761
+ 1762 1
s 1115
* 1764 5
s 1765
= 1763 1766
imp 1767 89
all 1768
imp 1769 89
* 1 1766
+ 1771 1761
= 17 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 1770 1777
imp 1778 89
imp 1779 89
imp 1760 1780
imp 1781 89
imp 1782 89
imp 261 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1655 1757
all 1792
all 1793
+ 127 142
s 1795
+ 1796 1
= 1797 1676
imp 1798 89
all 1799
imp 1800 89
+ 1681 1795
= 17 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 1801 1807
imp 1808 89
imp 1809 89
imp 1794 1810
imp 1811 89
imp 1812 89
imp 261 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 285 290
imp 979 1822
all 1823
imp 1824 89
v n10
s 1826
= 184 1827
imp 1828 89
all 1829
imp 1830 89
= 59 1656
imp 1832 89
all 1833
imp 1834 89
imp 1835 291
all 1836
imp 1837 311
imp 1837 89
imp 1839 325
imp 1840 89
imp 1838 1841
imp 1842 89
imp 280 1843
imp 1831 1844
all 1845
all 1846
s 800
s 1848
* 1849 5
s 1850
= 775 1851
imp 1852 89
all 1853
imp 1854 89
* 1 1851
+ 1856 127
= 17 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1855 1862
imp 1863 89
imp 1864 89
imp 1847 1865
imp 1866 89
imp 1867 89
imp 261 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
+ 5 17
= 1877 42
* 800 629
= 59 1879
imp 1880 89
all 1881
imp 1882 89
imp 1883 1822
all 1884
imp 1885 89
= 17 208
imp 1885 1887
imp 1886 1449
imp 1889 89
imp 1888 1890
imp 1744 1671
all 1892
all 1893
+ 673 1
= 1895 1766
imp 1896 89
all 1897
imp 1898 89
+ 1771 479
= 17 1900
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
imp 1899 1905
imp 1906 89
imp 1907 89
imp 1894 1908
imp 1909 89
imp 1910 89
imp 261 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
= 184 1826
imp 1920 89
all 1921
imp 1922 89
imp 1923 1718
all 1924
all 1925
* 1848 5
s 1927
= 672 1928
imp 1929 89
all 1930
imp 1931 89
* 1 1928
+ 1933 142
= 17 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
imp 1932 1939
imp 1940 89
imp 1941 89
imp 1926 1942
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
imp 1831 1718
all 1954
all 1955
imp 1956 1865
imp 1957 89
imp 1958 89
imp 261 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
* 833 800
= 59 1968
imp 1969 89
all 1970
imp 1971 89
imp 979 290
imp 1972 1973
all 1974
imp 1975 1151
imp 1975 89
imp 1977 1153
imp 1978 89
imp 1976 1979
imp 1980 89
imp 1967 1981
imp 1953 1982
= 184 1657
imp 1984 89
all 1985
imp 1986 89
v n14
* 1988 1704
= 59 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 291
all 1994
imp 1995 311
imp 1995 89
imp 1997 325
imp 1998 89
imp 1996 1999
imp 2000 89
imp 280 2001
imp 1987 2002
all 2003
all 2004
* 1740 5
s 2006
= 672 2007
imp 2008 89
all 2009
imp 2010 89
* 1 2007
+ 2012 142
= 17 2013
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 2011 2018
imp 2019 89
imp 2020 89
imp 2005 2021
imp 2022 89
imp 2023 89
imp 261 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
s 1657
= 184 2033
imp 2034 89
all 2035
imp 2036 89
imp 2037 2002
all 2038
all 2039
s 1740
* 2041 5
s 2042
= 775 2043
imp 2044 89
all 2045
imp 2046 89
* 1 2043
+ 2048 127
= 17 2049
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 2047 2054
imp 2055 89
imp 2056 89
imp 2040 2057
imp 2058 89
imp 2059 89
imp 261 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
* 1826 833
= 59 2069
imp 2070 89
all 2071
imp 2072 89
imp 871 290
imp 2073 2074
all 2075
imp 2076 1151
imp 2076 89
imp 2078 1153
imp 2079 89
imp 2077 2080
imp 2081 89
imp 2068 2082
imp 2032 2083
all 2084
v n15
* 2086 1988
= 59 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 291
all 2092
imp 2093 311
imp 2093 89
imp 2095 325
imp 2096 89
imp 2094 2097
imp 2098 89
imp 280 2099
imp 1022 2100
all 2101
all 2102
imp 2103 1097
imp 2104 89
imp 2105 89
imp 261 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 1119 2100
all 2115
all 2116
imp 2117 1139
imp 2118 89
imp 2119 89
imp 261 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
* 1657 1826
= 59 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 1066
all 2134
imp 2135 1151
imp 2135 89
imp 2137 1153
imp 2138 89
imp 2136 2139
imp 2140 89
imp 2128 2141
imp 2114 2142
all 2143
all 2144
* 281 479
spec 1162 2146 1737
spec 2145 142 2147
spec 2085 1 2148
spec 1983 17 2149
mp 1701 2150 1737
mp 1919 2151 1737
mp 1889 1737 1737
intro 2153
intro 2154
mp 1891 2152 2155
intro 2156
dne 2157
* 281 1
* 629 281
= 2159 2160
imp 2161 89
all 2162
imp 2163 89
* 629 1
= 2165 1879
imp 2166 89
all 2167
imp 2168 89
imp 1972 1177
all 2170
imp 871 1177
all 2172
imp 2171 2173
imp 2169 2174
* 800 1
= 2176 17
imp 2177 89
all 2178
imp 2179 89
imp 1026 1177
all 2181
imp 1179 2182
imp 2180 2183
all 2184
spec 1185 479 1737
spec 2185 2146 2186
spec 2175 142 2187
* 479 281
= 2189 2146
spec 2162 281 1737
= 1 2160
* 1 629
= 2165 2193
spec 66 281 1737
spec 2194 479 2195
refl 2146
law 2197
subst 2192 2146 2189 2196 2198
mp 2190 2191 2199
intro 2200
mp 2164 2188 2201
mp 1885 2202 1737
mp 1824 1737 2203
intro 2204
mp 1886 2158 2205
refl 17
law 2207
subst 1217 17 1 2206 2208
refl 13
law 2210
subst 1878 1 17 2209 2211
imp 1923 1844
all 2213
all 2214
= 775 1928
imp 2216 89
all 2217
imp 2218 89
+ 1933 127
= 17 2220
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
imp 2219 2225
imp 2226 89
imp 2227 89
imp 2215 2228
imp 2229 89
imp 2230 89
imp 261 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 871 1973
all 2240
imp 2241 89
imp 2242 1876
imp 2239 2243
= 59 1704
imp 2245 89
all 2246
imp 2247 89
imp 2248 291
all 2249
imp 2250 311
imp 2250 89
imp 2252 325
imp 2253 89
imp 2251 2254
imp 2255 89
imp 280 2256
imp 793 2257
all 2258
all 2259
imp 2260 884
imp 2261 89
imp 2262 89
imp 261 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 903 2257
all 2272
all 2273
imp 2274 923
imp 2275 89
imp 2276 89
imp 261 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 1030 2285
imp 2271 2286
all 2287
spec 938 479 1737
spec 2288 142 2289
spec 2244 13 2290
mp 1821 2291 1737
mp 1825 2292 1737
subst 1876 13 18 2212 2293
mp 1791 1737 2294
intro 2295
s 13
s 1877
= 2298 42
mp 1888 1737 1737
intro 2300
intro 2301
mp 1891 2152 2302
intro 2303
dne 2304
imp 871 1822
all 2306
imp 2307 1825
imp 2308 89
imp 1885 2309
imp 2309 1885
imp 2311 89
imp 2310 2312
imp 2173 89
imp 2182 2314
imp 2315 89
imp 2171 2316
imp 2316 2171
imp 2318 89
imp 2317 2319
imp 2320 89
* 1826 127
= 59 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 1177
all 2327
= 59 1826
imp 2329 89
all 2330
imp 2331 89
imp 2332 1177
all 2333
imp 2334 1641
imp 2335 89
imp 2328 2336
imp 2336 2328
imp 2338 89
imp 2337 2339
imp 2340 89
all 2341
spec 1650 281 1737
spec 2342 479 2343
spec 2321 142 2344
mp 2311 1737 1737
intro 2346
intro 2347
mp 2313 2345 2348
intro 2349
dne 2350
mp 2307 1737 1737
mp 1824 2352 1737
intro 2353
mp 2309 2351 2354
mp 1885 2305 2355
subst 1217 17 208 2356 2208
= 2298 1
+ 51 13
+ 208 5
+ 6 17
= 1 2361
= 2361 1
+ 246 5
+ 51 5
+ 2365 1
+ 51 8
= 2366 2367
all 2368
spec 23 51 1737
spec 2369 1 2370
spec 2368 5 2371
= 2361 42
= 6 1
+ 1 51
spec 15 1 1737
spec 14 51 2376
+ 5 51
= 1 2378
= 2378 1
+ 1 0
s 2381
+ 5 0
s 2383
= 2384 208
add0 1
law 2386
refl 2382
law 2388
subst 2385 2381 1 2387 2389
addS 1 0
law 2391
subst 2380 2382 208 2390 2392
refl 2375
law 2394
subst 2379 2375 208 2393 2395
subst 2374 2375 246 2377 2396
refl 2360
law 2398
subst 2373 208 246 2397 2399
subst 2363 2364 2359 2372 2400
subst 2362 2360 2359 2401 2399
+ 13 51
+ 1877 51
= 2404 1
+ 1 2365
+ 5 246
= 2407 2367
spec 34 1 1737
spec 33 51 2409
spec 2408 5 2410
+ 1 2378
+ 17 51
+ 5 2413
= 2414 8
= 25 42
spec 15 5 1737
spec 2416 51 2417
refl 2412
law 2419
subst 2415 2378 2365 2418 2420
+ 1877 1
= 2422 31
spec 23 1 1737
spec 22 5 2424
spec 2423 51 2425
subst 2405 2412 2406 2421 2426
subst 2405 2406 2359 2411 2427
= 1 2404
+ 13 0
s 2430
+ 1877 0
s 2432
= 2433 208
add0 13
law 2435
refl 2431
law 2437
subst 2434 2430 13 2436 2438
addS 13 0
law 2440
subst 2405 2431 2297 2439 2441
refl 2403
law 2443
subst 2429 2403 2297 2442 2444
subst 2358 2403 2359 2428 2445
subst 2358 2359 2360 2402 2446
subst 2299 208 17 2357 2447
= 941 1851
imp 2449 89
all 2450
imp 2451 89
+ 1856 413
= 17 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 2452 2458
imp 2459 89
imp 2460 89
imp 1847 2461
imp 2462 89
imp 2463 89
imp 261 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2241 2472
imp 2239 2473
imp 2274 954
imp 2475 89
imp 2476 89
imp 261 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 1028 2485
imp 2271 2486
all 2487
spec 969 479 1737
spec 2488 142 2489
spec 2474 13 2490
mp 1821 2491 1737
mp 1824 2492 1737
subst 1876 2297 18 2448 2493
mp 1791 1737 2494
intro 2495
mp 1825 2296 2496
intro 2497
dne 2498
intro 2499
= 184 800
imp 2501 89
all 2502
imp 2503 89
imp 2504 1757
all 2505
all 2506
* 899 5
s 2508
= 672 2509
imp 2510 89
all 2511
imp 2512 89
* 1 2509
+ 2514 142
= 17 2515
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
imp 2513 2520
imp 2521 89
imp 2522 89
imp 2507 2523
imp 2524 89
imp 2525 89
imp 261 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 1655 1844
all 2535
all 2536
imp 2537 1690
imp 2538 89
imp 2539 89
imp 261 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
+ 142 127
s 2549
+ 2550 1
= 2551 1928
imp 2552 89
all 2553
imp 2554 89
+ 1933 2549
= 17 2556
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
imp 2555 2561
imp 2562 89
imp 2563 89
imp 2215 2564
imp 2565 89
imp 2566 89
imp 261 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2548 2575
imp 1953 2576
imp 1923 2257
all 2578
all 2579
imp 2580 2228
imp 2581 89
imp 2582 89
imp 261 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 1987 2257
all 2592
all 2593
= 2551 2007
imp 2595 89
all 2596
imp 2597 89
+ 2012 2549
= 17 2599
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 2598 2604
imp 2605 89
imp 2606 89
imp 2594 2607
imp 2608 89
imp 2609 89
imp 261 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2591 2618
imp 2032 2619
all 2620
spec 2621 1 1737
spec 2577 5 2622
mp 1701 2623 1737
mp 2534 2624 1737
mp 1821 2500 2625
mp 1791 1737 2626
intro 2627
gen 2628
mp 1703 1739 2629
intro 2630
dne 2631
intro 2632
intro 2633
gen 2634
gen 2635
intro 2636
intro 2637
gen 2638
gen 2639
gen 2640
gen 2641
intro 2642
= 368 463
imp 2644 89
all 2645
imp 2646 89
= 1339 1433
imp 2648 89
all 2649
imp 2650 89
= 59 1736
imp 2652 89
all 2653
imp 2654 89
imp 2655 1177
all 2656
imp 483 1177
all 2658
imp 2657 2659
imp 2651 2660
= 1306 17
imp 2662 89
all 2663
imp 2664 89
imp 285 1177
all 2666
imp 1179 2667
imp 2665 2668
all 2669
spec 1185 17 1737
spec 2670 69 2671
spec 2661 1 2672
= 69 69
spec 2645 5 1737
refl 69
law 2676
mp 2674 2675 2677
intro 2678
mp 2647 2673 2679
mp 1640 2680 1737
mp 1181 1737 2681
= 70 463
imp 2683 89
all 2684
imp 2685 89
= 368 1433
imp 2687 89
all 2688
imp 2689 89
imp 2657 1181
imp 2690 2691
= 1339 17
imp 2693 89
all 2694
imp 2695 89
imp 1179 2659
imp 2696 2697
all 2698
spec 1185 5 1737
spec 2699 69 2700
spec 2692 1 2701
* 5 17
= 2703 69
spec 2684 17 1737
= 1 463
* 1 127
= 368 2707
spec 66 17 1737
spec 2708 5 2709
subst 2706 69 2703 2710 2677
mp 2704 2705 2711
intro 2712
mp 2686 2702 2713
mp 1640 2714 1737
mp 1179 2682 2715
intro 2716
intro 2717
mp 1644 1737 2718
spec 896 1 1737
imp 1638 289
imp 289 1638
imp 2722 89
imp 2721 2723
imp 483 290
imp 398 2725
all 2726
imp 398 1822
all 2728
imp 2655 608
imp 608 2655
imp 2731 89
imp 2730 2732
imp 2733 89
imp 2729 2734
imp 398 1973
all 2736
* 281 17
= 59 2738
imp 2739 89
all 2740
imp 2741 89
imp 2742 398
imp 398 2742
imp 2744 89
imp 2743 2745
imp 2746 89
imp 2737 2747
all 2748
spec 1630 127 1737
spec 2749 17 2750
spec 2735 1 2751
imp 289 2725
all 2753
= 70 127
imp 2755 89
all 2756
imp 2757 89
imp 1181 1179
imp 2758 2759
spec 1185 1 1737
spec 1184 5 2761
spec 2760 127 2762
mp 398 2763 1737
imp 483 291
all 2765
imp 2667 2729
spec 1633 127 1737
spec 2767 5 2768
mp 2766 2769 1737
mp 2754 2764 2770
mp 2727 2752 2771
mp 2721 1737 1737
intro 2773
intro 2774
mp 2724 2772 2775
intro 2776
dne 2777
mp 1638 2778 1737
mp 289 2720 2779
mp 398 2780 1737
intro 2781
intro 2782
gen 2783
intro 2784
mp 1179 1737 1737
intro 2786
intro 2787
mp 1642 1737 2788
intro 2789
dne 2790
mp 1179 2785 2791
intro 2792
mp 1181 1737 1737
intro 2794
intro 2795
mp 1642 1737 2796
intro 2797
dne 2798
mp 1181 2793 2799
intro 2800
mp 1643 2801 1737
intro 2802
mp 1645 2719 2803
intro 2804
gen 2805
gen 2806
gen 2807
mp 1651 2643 2808
intro 2809
mp 289 2720 1737
mp 398 2811 1737
intro 2812
intro 2813
gen 2814
intro 2815
gen 2816
gen 2817
mp 1634 2810 2818
intro 2819
imp 1574 398
imp 398 1574
imp 2822 89
imp 2821 2823
* 127 142
= 59 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 289
imp 289 2829
imp 2831 89
imp 2830 2832
imp 2833 89
imp 2727 2834
= 59 161
imp 2836 89
all 2837
imp 2838 89
imp 2839 608
imp 608 2839
imp 2841 89
imp 2840 2842
imp 2843 89
imp 1607 2844
all 2845
spec 1619 5 1737
spec 2846 17 2847
spec 2835 1 2848
mp 1622 2849 1737
mp 2821 1737 1737
intro 2851
intro 2852
mp 2824 2850 2853
intro 2854
dne 2855
subst 1167 69 2703 2710 1737
mp 1574 2856 2857
intro 2858
mp 1623 1737 2859
= 70 163
imp 2861 89
all 2862
imp 2863 89
imp 2758 2864
spec 379 1 1737
spec 378 5 2866
spec 2865 17 2867
mp 398 2868 1737
subst 1167 2703 69 2711 2869
intro 2870
mp 1624 2860 2871
intro 2872
intro 2873
gen 2874
gen 2875
gen 2876
mp 1631 2820 2877
intro 2878
* 17 51
spec 53 17 1737
= 59 163
imp 2882 89
all 2883
imp 2884 89
imp 289 1593
imp 398 2886
all 2887
imp 2888 89
imp 1589 2889
imp 2890 89
imp 2891 89
imp 97 2892
imp 2893 89
= 55 127
imp 2895 89
all 2896
imp 2897 89
imp 608 1593
imp 289 2899
all 2900
imp 2901 89
imp 2898 2902
imp 2903 89
imp 2904 89
imp 1589 2905
imp 2906 89
* 142 51
= 59 2908
imp 2909 89
all 2910
imp 2911 89
imp 1638 2912
imp 2839 2913
imp 2907 2914
= 55 142
imp 2916 89
all 2917
imp 2918 89
imp 483 1593
imp 608 2920
all 2921
imp 2922 89
imp 2919 2923
imp 2924 89
imp 2925 89
imp 2898 2926
imp 2927 89
= 59 2880
imp 2929 89
all 2930
imp 2931 89
imp 1569 2932
imp 1574 2933
imp 2928 2934
all 2935
imp 285 608
imp 483 2937
all 2938
imp 2939 89
imp 1546 2940
imp 2941 89
imp 2942 89
imp 1550 2943
imp 2944 89
imp 1564 1574
imp 1569 2946
imp 2945 2947
all 2948
all 2949
spec 1581 1 1737
spec 1580 5 2951
spec 2950 51 2952
spec 2936 17 2953
spec 2915 1 2954
spec 1604 1 1737
spec 1603 5 2956
mp 1607 2957 1737
mp 2894 2955 2958
* 1 17
= 2960 70
spec 2883 17 1737
= 1 163
spec 2708 1 2709
refl 70
law 2965
subst 2963 70 2960 2964 2966
mp 2961 2962 2967
intro 2968
mp 2885 2959 2969
mp 1611 2970 1737
subst 1167 2880 17 2881 2971
intro 2972
mp 1612 1737 2973
= 70 142
imp 2975 89
all 2976
imp 2977 89
= 70 1337
imp 2979 89
all 2980
imp 2981 89
imp 2978 2982
spec 378 17 2866
spec 2983 5 2984
mp 289 2985 1737
intro 2986
mp 1613 2974 2987
intro 2988
intro 2989
gen 2990
gen 2991
gen 2992
mp 1620 2879 2993
intro 2994
spec 97 5 1737
mp 1589 1737 2996
spec 97 1 1737
mp 97 1737 2998
spec 1584 1 1737
spec 1583 51 3000
mp 290 3001 2812
intro 3002
intro 3003
gen 3004
mp 1596 2999 3005
intro 3006
mp 1599 2997 3007
intro 3008
intro 3009
gen 3010
gen 3011
mp 1605 2995 3012
intro 3013
spec 92 5 1737
subst 1171 5 1 1737 3015
intro 3016
gen 3017
gen 3018
mp 1585 3014 3019
intro 3020
imp 1236 89
* 127 281
= 59 3023
imp 3024 89
all 3025
imp 3026 89
* 127 479
= 59 3028
imp 3029 89
all 3030
imp 3031 89
* 142 629
= 59 3033
imp 3034 89
all 3035
imp 3036 89
* 142 281
= 59 3038
imp 3039 89
all 3040
imp 3041 89
imp 3042 398
imp 3037 3043
all 3044
imp 3045 89
imp 3032 3046
imp 3047 89
imp 3048 89
imp 3027 3049
imp 3050 89
imp 3051 89
all 3052
* 479 800
= 59 3054
imp 3055 89
all 3056
imp 3057 89
imp 3058 1256
all 3059
imp 3060 89
imp 398 3061
imp 3062 89
imp 3063 89
imp 3037 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
* 5 127
* 5 142
spec 1526 3071 1737
spec 3069 3070 3072
= 70 2825
imp 3074 89
all 3075
imp 3076 89
= 368 3028
imp 3078 89
all 3079
imp 3080 89
= 368 3023
imp 3082 89
all 3083
imp 3084 89
mp 3048 1737 1737
intro 3086
intro 3087
mp 3050 1737 3088
intro 3089
dne 3090
mp 3045 1737 1737
intro 3092
intro 3093
mp 3047 3091 3094
intro 3095
dne 3096
spec 3044 17 3097
= 1560 1560
spec 3083 479 1737
refl 1560
law 3101
mp 3099 3100 3102
intro 3103
mp 3085 3098 3104
= 1565 1565
spec 3079 142 1737
refl 1565
law 3108
mp 3106 3107 3109
intro 3110
mp 3081 3105 3111
* 142 479
= 368 3113
imp 3114 89
all 3115
imp 3116 89
= 70 3113
imp 3118 89
all 3119
imp 3120 89
= 1339 5
imp 3122 89
all 3123
imp 3124 89
imp 1171 3125
imp 1364 3126
= 1306 5
imp 3128 89
all 3129
imp 3130 89
imp 1167 3131
imp 2665 3132
all 3133
spec 1175 17 1737
spec 3134 5 3135
spec 3127 2825 3136
= 368 3038
imp 3138 89
all 3139
imp 3140 89
= 368 3033
imp 3142 89
all 3143
imp 3144 89
* 479 629
= 59 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 289
imp 3058 3151
= 70 3038
imp 3153 89
all 3154
imp 3155 89
all 3152
imp 3157 89
imp 3156 3158
= 70 3033
imp 3160 89
all 3161
imp 3162 89
imp 3159 89
imp 3164 89
imp 3163 3165
mp 3164 1737 1737
intro 3167
intro 3168
mp 3166 1737 3169
intro 3170
dne 3171
mp 3157 1737 1737
intro 3173
intro 3174
mp 3159 3172 3175
intro 3176
dne 3177
spec 3152 17 3178
mp 3145 3179 1737
mp 3141 3180 1737
mp 372 3137 3181
= 59 2189
imp 3183 89
all 3184
imp 3185 89
* 479 17
* 3187 1
= 3188 1304
imp 3189 89
all 3190
imp 3191 89
imp 1167 3192
* 2738 1
* 281 5
= 3194 3195
imp 3196 89
all 3197
imp 3198 89
imp 1167 3199
all 3200
spec 1535 127 1737
spec 3201 1 3202
spec 3193 142 3203
imp 979 285
imp 871 3205
= 1306 281
imp 3207 89
all 3208
imp 3209 89
all 3206
imp 3211 89
imp 3210 3212
= 1306 629
imp 3214 89
all 3215
imp 3216 89
imp 3213 89
imp 3218 89
imp 3217 3219
mp 3218 1737 1737
intro 3221
intro 3222
mp 3220 1737 3223
intro 3224
dne 3225
mp 3211 1737 1737
intro 3227
intro 3228
mp 3213 3226 3229
intro 3230
dne 3231
spec 3206 1 3232
* 1337 1
= 3234 3033
imp 3235 89
all 3236
imp 3237 89
imp 1486 89
= 142 0
imp 3240 89
imp 3192 1167
imp 3241 3242
= 479 0
imp 3244 89
imp 3199 1167
imp 3245 3246
all 3247
spec 1541 127 1737
spec 3248 1 3249
spec 3243 281 3250
mp 3239 3251 1737
= 1 1337
refl 368
law 3254
subst 3253 368 5 1737 3255
mp 3163 1737 1737
intro 3257
intro 3258
mp 3166 1737 3259
intro 3260
dne 3261
subst 3058 5 368 3256 3262
mp 3238 3252 3263
mp 979 3233 3264
= 3234 3038
imp 3266 89
all 3267
imp 3268 89
spec 3243 479 3250
mp 3239 3270 1737
mp 3156 1737 1737
intro 3272
intro 3273
mp 3159 3172 3274
intro 3275
dne 3276
subst 3150 5 368 3256 3277
mp 3269 3271 3278
mp 285 3265 3279
mp 483 3204 3280
subst 3186 368 5 1737 3281
mp 3121 3182 3282
mp 3117 1737 3283
intro 3284
gen 3285
mp 1170 3112 3286
intro 3287
dne 3288
mp 3077 1737 3289
intro 3290
gen 3291
mp 3053 3073 3292
intro 3293
dne 3294
mp 1574 1737 3295
intro 3296
= 1 1570
= 2707 0
refl 5
law 3300
subst 1237 5 0 1737 3301
spec 49 17 1737
subst 3299 0 5 3302 3303
refl 2703
law 3305
subst 3298 2703 0 3304 3306
spec 102 1 1737
subst 1167 0 2703 3307 3308
mp 1574 1737 3309
intro 3310
mp 3022 3297 3311
intro 3312
dne 3313
intro 3314
intro 3315
intro 3316
gen 3317
gen 3318
gen 3319
gen 3320
gen 3321
mp 1582 3021 3322
intro 3323
spec 370 1 1737
= 142 208
imp 3326 89
all 3327
spec 213 127 1737
mp 3239 3329 1737
= 163 17
* 163 208
= 3332 235
* 161 208
* 127 208
= 3334 3335
= 161 127
imp 3336 3337
* 479 127
* 3339 208
= 3340 236
= 3339 5
imp 3341 3342
all 3343
spec 244 163 1737
spec 3344 17 3345
spec 3338 1 3346
* 161 1
= 3348 368
* 161 479
= 3350 1
* 1433 5
* 1736 17
= 3353 1
* 1 479
= 1306 3355
spec 66 142 1737
spec 3356 17 3357
subst 3354 161 1565 3358 1737
* 5 2825
= 1 3353
* 2825 5
* 3113 17
= 3363 1
* 127 3071
* 142 1560
= 3366 1
* 3070 142
* 1565 1
* 17 1339
= 3369 3370
* 163 1
* 127 59
= 3372 3373
all 3374
spec 86 5 1737
spec 3375 127 3376
spec 3371 142 3377
* 163 142
= 3350 3355
* 1 142
= 1339 3381
spec 66 127 1737
spec 3382 5 3383
refl 3379
law 3385
subst 3380 163 3070 3384 3386
= 1 3350
* 142 70
= 3348 3389
* 1304 1
* 479 59
= 3391 3392
all 3393
spec 86 127 1737
spec 3394 5 3395
spec 3390 142 3396
subst 3388 3379 3365 3397 3386
subst 3367 3379 3368 3387 3398
subst 3367 3368 3360 3378 3399
* 127 1337
* 142 3187
= 3402 1339
spec 3356 5 3357
refl 3401
law 3405
subst 3403 1337 3071 3404 3406
* 3113 1
* 142 1306
= 3408 3409
spec 3394 142 3395
spec 3410 5 3411
subst 3364 3401 3365 3407 3412
subst 3364 3365 3360 3400 3413
= 3353 2960
spec 3356 127 3357
refl 3352
law 3417
subst 3415 1433 2825 3416 3418
subst 3354 3362 3360 3414 3419
subst 3361 3352 3360 3420 3418
subst 3351 3368 3360 3378 3387
subst 3351 3360 3352 3421 3422
subst 3351 3352 1565 3359 3423
subst 3349 142 208 1737 3424
mp 3333 3347 3425
mp 3331 1737 3426
intro 3427
gen 3428
mp 3328 3330 3429
intro 3430
dne 3431
mp 1164 3325 3432
intro 3433
mp 372 1737 3434
intro 3435
gen 3436
mp 1531 1737 3437
intro 3438
dne 3439
intro 3440
intro 3441
gen 3442
gen 3443
gen 3444
mp 1542 3324 3445
intro 3446
* 1433 1
= 3448 161
imp 3449 89
all 3450
imp 3451 89
spec 3450 1 1737
= 3352 1
* 127 70
* 142 163
= 3456 1339
refl 3455
law 3458
subst 3457 70 5 1737 3459
* 1 1570
= 1 3456
= 3456 1
* 127 2960
* 142 3070
= 3465 1
* 1 463
* 5 1433
= 3468 59
spec 3382 17 3383
refl 3467
law 3471
subst 3469 463 1570 3470 3472
* 2707 17
* 3071 1
* 5 1339
= 3475 3476
spec 86 1 1737
spec 85 127 3478
spec 3477 17 3479
* 368 17
* 1337 127
= 3482 2707
spec 3382 1 3383
refl 3481
law 3485
subst 3483 368 2707 3484 3486
= 1 3482
* 142 59
= 3234 3489
spec 3394 1 3395
spec 3490 17 3491
subst 3488 3481 3464 3492 3486
subst 3466 3481 3474 3487 3493
subst 3466 3474 3467 3480 3494
subst 3466 3467 3461 3473 3495
subst 3457 70 2960 2964 3459
subst 3463 3464 3461 3496 3497
subst 3462 3455 3461 3498 3459
* 1570 1
= 3362 1
* 17 2707
= 3365 1
* 2960 127
* 3070 1
* 5 368
= 3505 3506
spec 85 17 3478
spec 3507 127 3508
* 70 127
= 3379 3381
refl 3510
law 3512
subst 3511 70 2960 2964 3513
= 1 3379
all 3490
spec 86 17 1737
spec 3516 1 3517
spec 3374 127 3518
subst 3515 3510 3502 3519 3513
subst 3503 3510 3504 3514 3520
subst 3503 3504 3461 3509 3521
* 17 368
= 3401 368
refl 3523
law 3525
subst 3524 368 2707 3484 3526
* 2825 1
* 127 1339
= 3528 3529
spec 3516 127 3517
spec 3530 1 3531
subst 3501 3523 3502 3527 3532
subst 3501 3502 3461 3522 3533
= 3352 64
refl 1528
law 3536
subst 3535 463 1570 3470 3537
subst 3454 3500 3461 3534 3538
subst 3454 3461 3455 3499 3539
subst 3454 3455 163 3460 3540
mp 1529 3453 3541
intro 3542
mp 3452 1737 3543
intro 3544
gen 3545
mp 1166 1737 3546
intro 3547
dne 3548
intro 3549
gen 3550
gen 3551
gen 3552
mp 1536 3447 3553
intro 3554
= 25 17
imp 3556 89
all 3557
imp 3558 89
= 128 127
imp 3560 89
all 3561
imp 3562 89
imp 483 1256
all 3564
imp 3565 89
imp 398 3566
imp 3567 89
imp 3568 89
imp 608 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3563 3574
= 25 142
imp 3576 89
all 3577
imp 3578 89
imp 3579 1521
all 3580
spec 1524 5 1737
spec 3581 5 3582
spec 3575 1 3583
spec 107 5 1737
mp 3559 3584 3585
gen 3586
gen 3587
mp 1527 3555 3588
intro 3589
= 25 413
imp 3591 89
all 3592
imp 3593 89
imp 3594 1521
all 3595
all 3596
imp 1524 3597
all 3598
= 25 0
imp 3600 89
all 3601
imp 3602 89
imp 3603 1521
all 3604
all 3605
ind 1524
imp 289 1192
all 3608
imp 3609 89
imp 92 3610
imp 3611 89
imp 3612 89
imp 398 3613
imp 3614 89
spec 1519 1 1737
= 70 17
imp 3617 89
all 3618
imp 3619 89
imp 289 289
imp 398 3621
all 3622
imp 3623 89
imp 3620 3624
imp 3625 89
imp 3626 89
imp 1167 3627
imp 3628 89
spec 1190 5 1737
mp 3603 3630 1737
subst 1237 5 0 3631 3301
spec 1200 1 1737
subst 3629 0 5 3632 3633
mp 3615 3616 3634
intro 3635
intro 3636
gen 3637
gen 3638
mp 3606 3607 3639
imp 1216 1153
= 1219 17
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
imp 534 3646
imp 3647 89
imp 604 3648
imp 3649 89
imp 3641 3650
imp 3651 89
imp 3652 89
all 3653
spec 1254 1 1737
spec 1253 5 3655
imp 1512 89
all 3657
imp 3658 89
imp 1390 89
all 3660
= 25 479
imp 3662 89
all 3663
imp 3664 89
imp 3665 1521
= 25 281
imp 3667 89
all 3668
imp 3669 89
imp 3670 1521
all 3671
spec 3672 1 1737
spec 3666 17 3673
= 7 671
imp 3675 89
all 3676
imp 3677 89
spec 382 1 1737
spec 381 127 3679
= 128 671
imp 3681 89
all 3682
imp 3683 89
imp 745 201
imp 1492 3685
= 775 17
imp 3687 89
all 3688
imp 3689 89
= 775 5
imp 3691 89
all 3692
imp 3693 89
imp 123 3694
imp 3690 3695
all 3696
spec 140 208 1737
spec 3697 17 3698
spec 3686 413 3699
mp 3649 1737 1737
intro 3701
intro 3702
mp 3651 1737 3703
intro 3704
dne 3705
= 0 17
imp 3707 89
= 2 127
imp 3709 89
all 3710
imp 3711 89
= 0 1
imp 3713 89
imp 3714 359
imp 112 3715
spec 225 0 1737
spec 3716 17 3717
spec 112 17 1737
mp 3712 3718 3719
refl 0
law 3721
subst 206 0 17 1737 3722
mp 1216 1737 3723
intro 3724
mp 3708 3720 3725
mp 604 3706 3726
mp 534 1737 1737
intro 3728
intro 3729
mp 3647 3727 3730
intro 3731
dne 3732
mp 534 3700 3733
mp 3684 3734 1737
mp 3678 3680 3735
mp 478 3674 3736
imp 285 1374
all 3738
imp 3739 89
imp 608 3740
imp 3741 89
imp 3742 89
imp 483 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
spec 3746 1 1737
= 17 127
imp 3240 3750
= 246 479
imp 3752 89
all 3753
imp 3754 89
+ 1306 127
= 3756 142
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
imp 1432 3761
imp 3762 89
imp 3755 3763
imp 3764 89
imp 3751 3765
imp 3766 89
imp 285 398
imp 608 3768
all 3769
imp 3770 89
imp 483 3771
imp 3772 89
imp 3773 89
imp 289 3774
imp 3775 89
imp 3776 3745
imp 3767 3777
= 5 142
imp 3244 3779
= 246 281
imp 3781 89
all 3782
imp 3783 89
+ 2159 17
= 3785 479
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 793 3790
imp 3791 89
imp 3784 3792
imp 3793 89
imp 3780 3794
imp 3795 89
imp 979 398
imp 289 3797
all 3798
imp 3799 89
imp 285 3800
imp 3801 89
imp 3802 89
imp 398 3803
imp 3804 89
imp 979 3768
all 3806
imp 3807 89
imp 483 3808
imp 3809 89
imp 3810 89
imp 285 3811
imp 3812 89
imp 3805 3813
imp 3796 3814
all 3815
= 281 0
imp 3817 1487
= 246 629
imp 3819 89
all 3820
imp 3821 89
+ 2165 17
= 3823 127
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 1022 3828
imp 3829 89
imp 3822 3830
imp 3831 89
imp 3818 3832
imp 3833 89
imp 871 398
imp 289 3835
all 3836
imp 3837 89
imp 979 3838
imp 3839 89
imp 3840 89
imp 398 3841
imp 3842 89
imp 871 1265
all 3844
imp 3845 89
imp 289 3846
imp 3847 89
imp 3848 89
imp 979 3849
imp 3850 89
imp 3843 3851
imp 3834 3852
all 3853
all 3854
spec 1517 127 1737
spec 3855 17 3856
spec 3816 5 3857
spec 3778 1 3858
mp 1504 3859 1737
mp 1390 3860 1737
mp 1512 3749 3861
intro 3862
mp 3748 1737 3863
intro 3864
gen 3865
mp 3661 3737 3866
intro 3867
dne 3868
mp 3659 1737 3869
intro 3870
gen 3871
mp 3654 3656 3872
intro 3873
dne 3874
mp 1521 1737 3875
intro 3876
subst 3629 0 5 3302 3633
mp 3615 3616 3878
intro 3879
mp 1521 1737 3880
intro 3881
mp 3022 3877 3882
intro 3883
dne 3884
intro 3885
gen 3886
gen 3887
intro 3888
gen 3889
mp 3599 3640 3890
mp 1525 3590 3891
intro 3892
imp 483 3768
all 3894
imp 3895 89
imp 483 3896
imp 3897 89
imp 3898 89
imp 608 3899
imp 3900 89
imp 3901 3745
imp 285 1256
all 3903
imp 3904 89
imp 398 3905
imp 3906 89
imp 3907 89
imp 483 3908
imp 3909 89
imp 289 3768
all 3911
imp 3912 89
imp 483 3913
imp 3914 89
imp 3915 89
imp 398 3916
imp 3917 89
imp 3910 3918
all 3919
spec 1276 17 1737
spec 3920 127 3921
spec 3902 1 3922
+ 142 1306
= 1315 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
+ 142 3195
+ 479 2159
= 3932 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3776 3901
imp 3940 3941
* 629 5
+ 479 3943
+ 127 2165
= 3944 3945
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 483 3797
all 3953
imp 3954 89
imp 285 3955
imp 3956 89
imp 3957 89
imp 608 3958
imp 3959 89
imp 3960 3805
imp 3952 3961
all 3962
* 800 5
+ 142 3964
+ 127 2176
= 3965 3966
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 608 3835
all 3974
imp 3975 89
imp 979 3976
imp 3977 89
imp 3978 89
imp 289 3979
imp 3980 89
imp 3981 3843
imp 3973 3982
all 3983
all 3984
spec 1395 127 1737
spec 3985 5 3986
spec 3963 17 3987
spec 3942 1 3988
imp 3240 1217
+ 1306 5
= 3991 142
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
imp 1442 3996
imp 3997 89
imp 3755 3998
imp 3999 89
imp 3990 4000
imp 4001 89
+ 17 3195
= 4003 3933
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4002 4010
= 1 142
imp 1236 4012
= 1239 479
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 494 4018
imp 4019 89
imp 355 4020
imp 4021 89
imp 4013 4022
imp 4023 89
+ 281 368
= 1292 4025
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4024 4032
all 4033
spec 1484 17 1737
spec 4034 127 4035
spec 4011 5 4036
mp 1504 4037 1737
mp 3931 3989 4038
mp 1390 4039 1737
mp 1382 3923 4040
intro 4041
intro 4042
gen 4043
gen 4044
gen 4045
gen 4046
mp 1518 3893 4047
intro 4048
imp 1216 206
+ 163 1
= 4051 142
imp 4052 89
imp 1401 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 604 4058
imp 4059 89
imp 4050 4060
imp 4061 89
imp 4062 89
all 4063
= 1202 479
imp 4065 89
imp 534 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 355 4071
imp 4072 89
imp 1419 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
spec 1427 17 1737
spec 4078 5 4079
+ 479 1339
= 1338 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
spec 4086 1 1737
+ 5 70
* 17 0
+ 127 4091
= 4090 4092
spec 1476 0 1737
= 1292 1
+ 163 17
= 4096 1
* 127 0
+ 142 4098
= 1 4099
= 4099 1
+ 127 0
add0 127
law 4103
= 4099 143
mul0 17
law 4106
refl 4092
law 4108
subst 4105 4091 0 4107 4109
subst 4101 4102 127 4104 4110
subst 4100 4092 127 4111 4109
= 5 127
imp 1216 4113
+ 368 17
= 4115 142
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
imp 850 4120
imp 4121 89
imp 604 4122
imp 4123 89
imp 4114 4124
imp 4125 89
imp 1486 1236
= 162 479
imp 4128 89
imp 1442 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 474 4134
imp 4135 89
imp 4127 4136
imp 4137 89
imp 1486 4012
+ 1339 5
= 4140 479
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
imp 1401 4145
imp 4146 89
imp 474 4147
imp 4148 89
imp 4139 4149
imp 4150 89
imp 4151 4052
imp 4138 4152
imp 3240 1236
= 7 281
imp 4155 89
all 4156
imp 4157 89
+ 3187 1
= 4159 281
imp 4160 89
imp 4158 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 3755 4166
imp 4167 89
imp 4154 4168
imp 4169 89
= 1 479
imp 3240 4171
= 3991 281
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
imp 1442 4177
imp 4178 89
imp 3755 4179
imp 4180 89
imp 4172 4181
imp 4182 89
imp 4183 1444
imp 4170 4184
all 4185
= 1402 629
imp 4187 89
imp 1401 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 604 4193
imp 4194 89
imp 1397 4195
imp 4196 89
= 1 281
imp 1216 4198
= 1219 629
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
imp 534 4204
imp 4205 89
imp 604 4206
imp 4207 89
imp 4199 4208
imp 4209 89
= 1202 281
imp 4210 4211
imp 4197 4212
all 4213
all 4214
spec 1472 127 1737
spec 4215 17 4216
spec 4186 1 4217
spec 4153 5 4218
mp 4062 4219 1737
mp 4126 4220 1737
subst 4097 127 4092 4112 4221
+ 2960 5
= 1 4096
= 4096 42
refl 1239
law 4226
subst 4225 70 2960 2964 4227
subst 4224 1239 4223 4228 4227
+ 5 2960
spec 2416 2960 2417
= 1292 25
refl 4090
law 4233
subst 4232 70 2960 2964 4234
subst 4095 4230 4223 4231 4235
subst 4095 4223 1239 4229 4236
subst 4095 1239 4092 4222 4237
mp 4093 4094 4238
intro 4239
mp 1478 4089 4240
intro 4241
mp 4088 1737 4242
intro 4243
gen 4244
mp 4064 4080 4245
intro 4246
dne 4247
intro 4248
gen 4249
gen 4250
gen 4251
mp 1485 4049 4252
intro 4253
imp 1486 1216
+ 1433 1
= 4256 479
imp 4257 89
imp 1442 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 474 4263
imp 4264 89
imp 4255 4265
imp 4266 89
imp 4151 1406
imp 4267 4268
imp 474 4269
imp 4183 1447
imp 4170 4271
imp 3755 4272
all 4273
imp 4211 89
imp 534 4275
imp 4276 89
imp 4210 4277
imp 4197 4278
imp 604 4279
all 4280
all 4281
spec 1466 127 1737
spec 4282 17 4283
spec 4274 5 4284
spec 4270 1 4285
mp 604 4286 3726
mp 1413 4287 1737
mp 1230 4288 1737
mp 1203 1737 1737
intro 4290
intro 4291
mp 1205 4289 4292
intro 4293
dne 4294
mp 1203 1737 4295
intro 4296
= 556 1
mp 1218 1737 1737
intro 4299
intro 4300
mp 1229 1737 4301
intro 4302
dne 4303
mp 1216 4304 1737
spec 3 1 1737
= 556 13
= 463 1
* 0 5
spec 49 5 1737
= 463 2960
subst 4311 17 0 1737 2677
subst 4308 4309 0 4310 4312
refl 1202
law 4314
subst 4307 69 0 4313 4315
subst 4298 2 1 4306 4316
subst 4298 1 127 4305 4317
mp 1203 1737 4318
intro 4319
mp 1537 4297 4320
intro 4321
dne 4322
intro 4323
intro 4324
gen 4325
gen 4326
gen 4327
gen 4328
mp 1473 4254 4329
intro 4330
mp 1410 1737 1737
intro 4332
intro 4333
mp 1412 1737 4334
intro 4335
dne 4336
mp 604 4337 1737
= 556 142
imp 4339 89
imp 1492 4340
imp 4341 89
= 1493 479
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
imp 1492 4347
imp 4348 89
imp 1432 4344
imp 4350 89
+ 1736 1
= 4352 281
imp 4353 89
imp 4158 4354
imp 4355 89
= 127 1
imp 1487 89
imp 4357 4358
+ 1433 5
= 4360 479
imp 4361 89
imp 622 4362
imp 4363 89
= 775 281
imp 4365 89
all 4366
imp 4367 89
+ 1736 17
= 4369 281
imp 4370 89
imp 4368 4371
imp 4372 89
+ 1304 1
= 4374 281
imp 4375 89
imp 4158 4376
imp 4377 89
= 142 5
imp 4379 1450
imp 4380 89
imp 4378 4381
imp 4373 4382
= 672 629
imp 4384 89
all 4385
imp 4386 89
+ 2146 127
= 4388 629
imp 4389 89
imp 4387 4390
imp 4391 89
= 7 629
imp 4393 89
all 4394
imp 4395 89
+ 3195 1
= 4397 629
imp 4398 89
imp 4396 4399
imp 4400 89
= 479 5
imp 4357 89
imp 4402 4403
imp 4404 89
imp 4401 4405
imp 4392 4406
all 4407
= 775 800
imp 4409 89
all 4410
imp 4411 89
+ 2160 17
= 4413 800
imp 4414 89
imp 4412 4415
imp 4416 89
= 7 800
imp 4418 89
all 4419
imp 4420 89
+ 3943 1
= 4422 800
imp 4423 89
imp 4421 4424
imp 4425 89
= 281 5
imp 4427 1450
imp 4428 89
imp 4426 4429
imp 4417 4430
all 4431
all 4432
= 775 833
imp 4434 89
all 4435
imp 4436 89
* 800 127
+ 4438 17
= 4439 833
imp 4440 89
imp 4437 4441
imp 4442 89
= 7 833
imp 4444 89
all 4445
imp 4446 89
+ 3964 1
= 4448 833
imp 4449 89
imp 4447 4450
imp 4451 89
imp 4452 1452
imp 4443 4453
all 4454
all 4455
all 4456
= 1434 1826
imp 4458 89
imp 1432 4459
imp 4460 89
= 1443 1826
imp 4462 89
imp 1442 4463
imp 4464 89
imp 4465 1452
imp 4461 4466
all 4467
all 4468
all 4469
all 4470
spec 1459 479 1737
spec 4471 142 4472
spec 4457 127 4473
spec 4433 5 4474
spec 4408 1 4475
spec 4383 17 4476
mp 4364 4477 1737
mp 4351 4478 1737
mp 1487 1737 1737
intro 4480
intro 4481
mp 4359 4479 4482
intro 4483
dne 4484
subst 4356 5 17 4485 1737
intro 4486
mp 1432 1737 1737
mp 4343 4488 1737
intro 4489
mp 4351 4487 4490
mp 1438 1737 4491
intro 4492
gen 4493
mp 4345 1737 4494
intro 4495
dne 4496
intro 4497
mp 4346 1737 1737
intro 4499
intro 4500
mp 4348 1737 4501
intro 4502
dne 4503
mp 4346 4498 4504
intro 4505
mp 1492 1737 1737
intro 4507
intro 4508
mp 4348 1737 4509
intro 4510
dne 4511
mp 1492 4506 4512
intro 4513
imp 1486 3779
imp 474 4349
imp 4516 89
imp 4515 4517
mp 4516 1737 1737
intro 4519
intro 4520
mp 4518 1737 4521
intro 4522
dne 4523
mp 474 4524 1737
mp 4349 4514 4525
intro 4526
mp 1403 1737 1737
intro 4528
intro 4529
mp 1405 1737 4530
intro 4531
dne 4532
mp 1403 4527 4533
intro 4534
mp 1401 1737 1737
intro 4536
intro 4537
mp 1405 1737 4538
intro 4539
dne 4540
mp 1401 4535 4541
intro 4542
mp 1406 4543 1737
mp 4342 1737 4544
intro 4545
gen 4546
mp 1408 4338 4547
intro 4548
dne 4549
intro 4550
intro 4551
intro 4552
gen 4553
gen 4554
gen 4555
gen 4556
mp 1467 4331 4557
intro 4558
= 479 208
imp 4560 89
all 4561
spec 452 142 1737
= 246 413
imp 4564 89
all 4565
imp 4566 89
= 246 671
imp 4568 89
all 4569
imp 4570 89
= 672 5
imp 4572 89
all 4573
imp 4574 89
imp 4575 359
imp 4571 4576
imp 123 359
imp 355 4578
all 4579
spec 140 51 1737
spec 4580 183 4581
spec 4577 142 4582
imp 112 350
spec 190 0 1737
spec 4584 17 4585
mp 3712 4586 3719
mp 4567 4583 4587
intro 4488
intro 4589
mp 1437 1737 4590
intro 4591
dne 4592
mp 1432 4588 4593
mp 3755 4563 4594
= 142 17
imp 1448 89
imp 4596 4597
imp 4598 89
= 672 6
imp 4600 89
all 4601
imp 4602 89
* 208 142
+ 4604 127
= 4605 281
imp 4606 89
imp 4603 4607
imp 4608 89
* 208 17
+ 4610 5
= 4611 281
imp 4612 89
imp 188 4613
imp 4614 89
= 128 479
imp 4616 89
all 4617
imp 4618 89
+ 479 1
= 4620 127
imp 4621 89
all 4622
imp 4623 89
+ 281 1
= 4625 5
imp 4626 89
all 4627
imp 4628 89
= 8 281
imp 4630 89
all 4631
imp 4632 89
= 479 1
imp 4633 4634
imp 4629 4635
spec 229 142 1737
spec 4636 17 4637
= 775 183
imp 4639 89
all 4640
imp 4641 89
* 6 127
+ 4643 17
= 4644 629
+ 58 142
= 4646 629
imp 4647 478
imp 4645 4648
imp 4642 4649
= 672 413
imp 4651 89
all 4652
imp 4653 89
* 183 5
+ 4655 127
= 4656 800
* 183 1
+ 4658 479
= 4659 800
imp 4660 219
imp 4657 4661
imp 4654 4662
all 4663
= 1895 671
imp 4665 89
all 4666
imp 4667 89
* 413 5
+ 4669 142
= 4670 833
= 697 833
imp 4672 219
imp 4671 4673
imp 4668 4674
all 4675
all 4676
= 679 1826
= 682 1826
imp 4679 219
imp 4678 4680
imp 677 4681
all 4682
all 4683
all 4684
= 679 1657
= 682 1657
imp 4687 219
imp 4686 4688
imp 677 4689
all 4690
all 4691
all 4692
all 4693
spec 691 281 1737
spec 4694 1 4695
spec 4685 5 4696
spec 4677 127 4697
spec 4664 17 4698
spec 4650 142 4699
mp 188 4700 1737
mp 4612 4701 1737
mp 4606 4702 1737
mp 4624 4638 4703
= 1895 183
imp 4705 89
all 4706
imp 4707 89
* 6 479
+ 4709 142
= 4710 629
+ 58 17
= 4712 629
imp 4713 4633
imp 4711 4714
imp 4708 4715
+ 899 1
= 4717 413
imp 4718 89
all 4719
imp 4720 89
+ 4655 479
= 4722 800
+ 4658 127
= 4724 800
imp 4725 219
imp 4723 4726
imp 4721 4727
all 4728
+ 1115 1
= 4730 671
imp 4731 89
all 4732
imp 4733 89
+ 4669 281
= 4735 833
imp 4736 4673
imp 4734 4737
all 4738
all 4739
spec 4685 127 4696
spec 4740 5 4741
spec 4729 142 4742
spec 4716 17 4743
mp 4603 4744 1737
mp 4606 4745 1737
mp 4612 4746 1737
mp 4619 4704 4747
mp 4596 1737 4748
+ 4604 5
= 4605 4750
+ 1 142
= 4752 42
imp 4753 4596
+ 1 479
= 4755 13
imp 4756 4402
all 4757
spec 46 127 1737
spec 4758 5 4759
spec 4754 4604 4760
= 4710 1
= 629 1
= 4644 4712
refl 142
law 4765
subst 4171 142 17 4748 4766
refl 4611
law 4768
subst 4764 17 142 4767 4769
= 1 4644
subst 4771 4611 281 1737 4769
subst 4763 4611 4750 4770 4772
subst 4762 281 4750 4773 1737
mp 4751 4761 4774
mp 1448 4749 4775
intro 4776
intro 4777
mp 4612 1737 1737
intro 4779
intro 4780
mp 4614 1737 4781
intro 4782
dne 4783
mp 4612 4778 4784
intro 4785
mp 188 1737 1737
intro 4787
intro 4788
mp 4614 1737 4789
intro 4790
dne 4791
mp 188 4786 4792
intro 4793
+ 2707 17
= 4795 629
imp 4796 89
imp 3694 4797
imp 4798 89
subst 4799 479 208 1737 1737
mp 4615 4794 4800
intro 4801
mp 4606 1737 1737
intro 4803
intro 4804
mp 4608 1737 4805
intro 4806
dne 4807
mp 4606 4802 4808
intro 4809
mp 4603 1737 1737
intro 4811
intro 4812
mp 4608 1737 4813
intro 4814
dne 4815
mp 4603 4810 4816
intro 4817
= 1895 5
imp 4819 89
all 4820
imp 4821 89
+ 3355 142
= 4823 629
imp 4824 89
imp 4822 4825
imp 4826 89
subst 4827 479 208 1737 1737
mp 4609 4818 4828
mp 4599 1737 4829
intro 4830
gen 4831
mp 4562 4595 4832
intro 4833
dne 4834
intro 4835
intro 4836
gen 4837
gen 4838
gen 4839
gen 4840
gen 4841
gen 4842
mp 1460 4559 4843
intro 4844
= 1202 142
imp 4846 89
imp 534 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 359 4855
spec 1214 5 1737
spec 4856 1 4857
spec 3716 1 3717
spec 112 1 1737
mp 112 4859 4860
subst 206 0 1 1737 3722
mp 206 1737 4862
intro 4863
mp 3714 4861 4864
mp 359 4858 4865
imp 4064 89
imp 1486 206
imp 1447 89
all 4869
imp 4870 89
imp 474 4871
imp 4872 89
imp 4868 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
spec 4876 5 1737
imp 1406 4267
imp 1447 4170
all 4881
imp 4277 4197
all 4883
all 4884
spec 1417 127 1737
spec 4885 17 4886
spec 4882 5 4887
spec 4880 1 4888
mp 1206 4889 1737
mp 1413 4879 4890
intro 4891
mp 4878 1737 4892
intro 4893
gen 4894
mp 1208 1737 4895
intro 4896
dne 4897
mp 4867 1737 4898
intro 4899
gen 4900
mp 1211 4866 4901
intro 4902
dne 4903
mp 1426 1737 4904
intro 4905
= 0 0
imp 206 4907
* 5 0
+ 4909 1
= 4910 17
imp 4911 89
imp 494 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 359 4917
imp 4918 89
imp 4908 4919
imp 4920 89
spec 1424 0 1737
intro 3722
mp 4908 1737 4923
imp 359 3714
spec 204 0 1737
spec 4925 1 4926
mp 359 4927 1737
refl 1
law 4929
subst 1153 1 0 1737 4930
mp 3713 4928 4931
intro 4932
dne 4933
intro 4934
mp 4918 4924 4935
intro 4936
mp 4921 4922 4937
intro 4938
mp 1426 1737 4939
intro 4940
mp 207 4906 4941
intro 4942
dne 4943
gen 4944
gen 4945
mp 1428 4845 4946
intro 4947
spec 4925 17 4926
= 246 183
imp 4950 89
all 4951
imp 4952 89
imp 201 359
imp 4953 4954
spec 4580 208 4581
spec 4955 17 4956
spec 4584 1 4585
mp 112 4958 4860
mp 350 4957 4959
mp 1205 1737 3730
intro 4961
dne 4962
mp 534 4960 4963
mp 604 4949 4964
subst 1217 17 0 1737 2208
mp 3707 4965 4966
intro 4967
dne 4968
intro 4969
mp 1397 1737 4970
spec 1407 1 1737
mp 1206 4972 1737
intro 4973
intro 4974
mp 1410 4971 4975
intro 4976
intro 4977
gen 4978
gen 4979
gen 4980
gen 4981
mp 1418 4948 4982
intro 4983
+ 127 69
+ 0 70
= 4985 4986
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
spec 1302 1 1737
spec 1301 5 4994
+ 142 69
= 4996 4986
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
+ 142 70
= 4985 5004
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
+ 142 163
+ 479 368
= 5012 5013
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
+ 479 163
+ 17 368
= 5021 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
= 5012 5022
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5029 5036
imp 5020 5037
+ 479 1337
= 5039 1349
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
= 5039 1340
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 1347 5053
imp 5046 5054
all 5055
spec 1335 1 1737
spec 1334 5 5057
spec 5056 17 5058
spec 5038 0 5059
+ 127 70
= 4996 5061
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
= 1292 5013
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5029 5075
spec 1359 1 1737
spec 1358 17 5077
spec 5076 5 5078
= 70 479
imp 5080 89
all 5081
imp 5082 89
+ 479 3195
+ 17 2159
= 5084 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 5092 5029
imp 5083 5093
= 368 281
imp 5095 89
all 5096
imp 5097 89
+ 127 3943
+ 17 2165
= 5099 5100
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 1347
imp 5098 5108
all 5109
spec 1369 1 1737
spec 1368 127 5111
spec 5110 17 5112
spec 5094 5 5113
mp 1379 1737 1737
intro 5115
intro 5116
mp 1381 1737 5117
intro 5118
dne 5119
mp 608 1737 1737
intro 5121
intro 5122
mp 1378 5120 5123
intro 5124
dne 5125
mp 608 5114 5126
mp 1314 5127 1737
mp 5068 5079 5128
mp 5011 5060 5129
spec 1372 1 1737
spec 1371 17 5131
mp 289 1737 1737
intro 5133
intro 5134
mp 1381 1737 5135
intro 5136
dne 5137
mp 289 5132 5138
mp 5003 5130 5139
mp 4993 4995 5140
mp 398 1737 5141
mp 608 1737 5126
imp 285 289
imp 483 5144
all 5145
imp 5146 89
imp 5083 5147
imp 5148 89
imp 5149 89
imp 2978 5150
mp 5149 1737 1737
intro 5152
intro 5153
mp 5151 1737 5154
intro 5155
dne 5156
mp 5146 1737 1737
intro 5158
intro 5159
mp 5148 5157 5160
intro 5161
dne 5162
spec 5145 1 5163
+ 479 69
= 5165 4986
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
spec 1301 127 4994
= 5165 5004
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
+ 281 163
= 5181 5013
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
= 5181 5022
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5029 5195
imp 5188 5196
+ 629 1337
= 5198 1349
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
= 5198 1340
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 1347 5212
imp 5205 5213
all 5214
spec 1334 127 5057
spec 5215 17 5216
spec 5197 0 5217
+ 479 70
= 4996 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
spec 5076 127 5078
= 70 281
imp 5228 89
all 5229
imp 5230 89
= 3944 5100
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 5029
imp 5231 5239
= 368 629
imp 5241 89
all 5242
imp 5243 89
+ 127 3964
+ 17 2176
= 5245 5246
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 1347
imp 5244 5254
all 5255
spec 1368 142 5111
spec 5256 17 5257
spec 5240 127 5258
mp 483 5259 1737
+ 142 2159
= 5084 5261
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
+ 281 3943
= 5269 5100
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
+ 17 3943
+ 281 2165
= 5277 5278
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 5276 5285
+ 17 3964
= 5287 3966
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5253 5294
all 5295
spec 1359 142 1737
spec 5296 127 5297
spec 5286 17 5298
mp 5268 5299 1737
mp 3940 5260 5300
mp 5226 5227 5301
mp 5180 5218 5302
mp 289 5132 1737
mp 5003 5303 5304
mp 5172 5173 5305
mp 608 5164 5306
mp 483 5307 1737
intro 5308
intro 5309
gen 5310
mp 1384 5143 5311
intro 5312
mp 1387 5142 5313
intro 5314
intro 5315
intro 5316
gen 5317
gen 5318
gen 5319
gen 5320
mp 1396 4984 5321
intro 5322
+ 0 1339
= 1338 5324
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
+ 17 4098
= 5332 1293
imp 5333 89
all 5334
imp 5335 89
spec 5329 0 1737
+ 5 4091
= 5338 4986
spec 5334 1 1737
= 5332 1
= 163 1
+ 0 163
= 1 5343
= 5343 1
+ 0 2960
spec 3 2960 1737
= 5343 2
refl 4986
law 5349
subst 5348 70 2960 2964 5350
subst 5345 5346 2960 5347 5351
subst 5344 4986 2960 5352 5350
subst 5342 2960 4986 5353 2964
subst 2963 70 5 1737 2966
subst 1449 70 4986 5354 5355
add0 5
law 5357
= 5332 25
refl 5338
law 5360
subst 5359 4091 0 4107 5361
subst 5341 2383 5 5358 5362
subst 5341 5 4986 5356 5363
mp 5339 5340 5364
intro 5365
mp 5336 5337 5366
intro 5367
mp 5331 1737 5368
intro 5369
gen 5370
mp 1166 1737 5371
intro 5372
dne 5373
intro 5374
gen 5375
gen 5376
mp 1373 5323 5377
intro 5378
+ 127 2159
= 3932 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
+ 142 2165
= 3944 5388
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
+ 281 3964
+ 479 2176
= 5396 5397
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
* 629 463
+ 479 5405
= 5406 5388
imp 5407 89
all 5408
imp 5409 89
spec 5402 69 1737
* 281 69
+ 142 5412
* 281 70
+ 127 5414
= 5413 5415
spec 5408 70 1737
= 5406 1
* 2738 5
+ 142 5419
* 629 127
* 5421 17
+ 479 5422
= 5423 1
+ 479 2738
= 5425 1
= 3932 1
+ 127 3194
* 5421 5
+ 142 5429
= 5430 1
* 17 281
* 1 5432
+ 5433 127
* 629 163
+ 142 5435
= 1 5436
= 5436 1
+ 127 5433
= 143 4752
spec 15 127 1737
spec 5440 5433 5441
= 5436 143
= 5435 1
* 281 2960
* 629 3070
= 5446 1
* 1 2738
* 5 5421
= 5449 59
spec 2194 17 2195
refl 5448
law 5452
subst 5450 2738 5432 5451 5453
* 1 281
* 5455 17
* 5 629
* 5457 1
* 5 2165
= 5458 5459
spec 85 281 3478
spec 5460 17 5461
* 2159 17
* 3943 127
= 5464 2707
spec 2194 1 2195
refl 5463
law 5467
subst 5465 2159 5455 5466 5468
= 1 5464
* 3943 1
* 629 59
= 5471 5472
* 3964 1
* 800 59
= 5474 5475
all 5476
spec 86 281 1737
spec 5477 1 5478
spec 5473 17 5479
subst 5470 5463 5445 5480 5468
subst 5447 5463 5456 5469 5481
subst 5447 5456 5448 5462 5482
subst 5447 5448 5433 5454 5483
= 5435 2165
refl 5414
law 5486
subst 5485 70 2960 2964 5487
subst 5444 5445 5433 5484 5488
refl 5415
law 5490
subst 5443 5414 5433 5489 5491
subst 5438 5439 5434 5442 5492
subst 5437 5415 5434 5493 5491
= 5430 143
= 5429 1
* 5432 1
* 127 629
* 5498 5
= 5499 1
* 17 5455
* 127 5457
= 5502 1
* 2960 281
spec 3507 281 3508
* 70 281
* 163 629
= 5507 2193
refl 5506
law 5509
subst 5508 70 2960 2964 5510
= 1 5507
spec 3374 281 3518
subst 5512 5506 5501 5513 5510
subst 5503 5506 5504 5511 5514
subst 5503 5504 5433 5505 5515
* 17 2159
* 127 3943
= 5518 368
refl 5517
law 5520
subst 5519 2159 5455 5466 5521
* 5498 1
* 127 2165
= 5523 5524
spec 3516 281 3517
spec 5525 1 5526
subst 5500 5517 5501 5522 5527
subst 5500 5501 5433 5516 5528
= 5429 64
refl 3194
law 5531
subst 5530 2738 5432 5451 5532
subst 5496 5497 5433 5529 5533
refl 5428
law 5535
subst 5495 3194 5433 5534 5536
subst 5431 5439 5434 5442 5537
subst 5431 5434 5415 5494 5538
+ 142 64
= 3932 5540
= 1 5421
refl 2738
law 5543
subst 5542 2738 479 1737 5544
refl 1307
law 5546
subst 5541 479 2738 5545 5547
subst 5427 5428 5415 5539 5548
subst 5426 1307 5415 5549 1737
+ 479 2960
= 5423 5551
refl 5420
law 5553
subst 5552 2738 479 1737 5554
subst 5424 1305 5415 5550 5555
* 5 5432
+ 5557 142
= 1 5423
+ 142 5557
= 4620 4755
spec 15 142 1737
spec 5561 5557 5562
= 5423 4620
= 5422 1
* 5432 5
* 5498 17
= 5567 1
* 5 281
* 17 5569
* 17 629
* 127 5571
= 5572 1
* 2703 281
= 3500 3523
spec 3375 17 3376
spec 5575 281 5576
* 69 281
* 463 629
= 5579 2193
refl 5578
law 5581
subst 5580 69 2703 2710 5582
= 1 5579
= 1528 3455
spec 3516 5 3517
spec 5585 281 5586
subst 5584 5578 5570 5587 5582
subst 5573 5578 5574 5583 5588
subst 5573 5574 5557 5577 5589
* 17 3195
* 629 17
* 127 5592
= 5593 368
spec 2194 5 2195
refl 5591
law 5596
subst 5594 3195 5569 5595 5597
spec 5525 5 5526
subst 5568 5591 5570 5598 5599
subst 5568 5570 5557 5590 5600
= 5422 2960
refl 5419
law 5603
subst 5602 2738 5432 5451 5604
subst 5565 5566 5557 5601 5605
subst 5564 5419 5557 5606 5554
subst 5424 5560 5558 5563 5607
subst 5559 5420 5558 5608 5554
= 5406 4620
= 5405 1
* 281 2703
* 629 1570
= 5613 1
* 5 2738
* 17 5421
= 5616 70
refl 5615
law 5618
subst 5617 2738 5432 5451 5619
* 5569 17
* 5571 1
* 17 2165
= 5622 5623
spec 3375 281 3376
spec 5624 17 5625
* 3195 17
* 5592 127
= 5628 2707
refl 5627
law 5630
subst 5629 3195 5569 5595 5631
= 1 5628
* 5592 1
* 629 70
= 5634 5635
spec 5477 5 5478
spec 5636 17 5637
subst 5633 5627 5612 5638 5631
subst 5614 5627 5621 5632 5639
subst 5614 5621 5615 5626 5640
subst 5614 5615 5557 5620 5641
= 5405 2165
refl 5412
law 5644
subst 5643 69 2703 2710 5645
subst 5611 5612 5557 5642 5646
refl 5413
law 5648
subst 5610 5412 5557 5647 5649
subst 5418 5560 5558 5563 5650
subst 5418 5558 5420 5609 5651
subst 5418 5420 5415 5556 5652
mp 5416 5417 5653
intro 5654
mp 5410 5411 5655
intro 5656
mp 5404 1737 5657
intro 5658
gen 5659
mp 1310 1737 5660
intro 5661
dne 5662
mp 5395 1737 5663
intro 5664
gen 5665
mp 1313 1737 5666
intro 5667
dne 5668
mp 5387 1737 5669
intro 5670
gen 5671
mp 1363 1737 5672
intro 5673
dne 5674
intro 5675
intro 5676
gen 5677
gen 5678
gen 5679
gen 5680
mp 1370 5379 5681
intro 5682
spec 3938 1 1737
= 1340 1338
spec 3926 5 1737
+ 142 3187
= 1 5687
refl 1338
law 5689
subst 5688 1338 1340 1737 5690
mp 5685 5686 5691
intro 5692
mp 3928 5684 5693
intro 5694
mp 3940 1737 5695
intro 5696
gen 5697
mp 1343 1737 5698
intro 5699
dne 5700
mp 3931 1737 5701
intro 5702
gen 5703
mp 1346 1737 5704
intro 5705
dne 5706
intro 5707
gen 5708
gen 5709
gen 5710
mp 1360 5683 5711
intro 5712
= 5084 5380
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
= 5269 5388
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
+ 629 3964
= 5728 5397
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
* 833 5
+ 800 5736
* 833 1
+ 281 5738
= 5737 5739
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
* 800 148
+ 629 5747
= 5748 5397
imp 5749 89
all 5750
imp 5751 89
spec 5744 150 1737
* 629 150
+ 281 5754
* 629 25
+ 142 5756
= 5755 5757
spec 5750 25 1737
= 5748 1
+ 281 5421
+ 5761 3943
* 800 142
+ 629 5763
* 800 17
+ 5764 5765
= 5766 1
+ 479 5592
+ 5768 3943
+ 281 4438
+ 5770 5765
= 5771 1
+ 3944 5592
+ 281 5765
+ 5774 4438
= 5775 1
+ 5388 5592
+ 479 3964
+ 5778 4438
= 5779 1
+ 5571 142
+ 2193 5781
* 800 150
+ 479 5783
= 1 5784
= 5784 1
+ 2193 5571
+ 142 5787
* 5 800
* 127 800
+ 5789 5790
+ 479 5791
= 5792 1
+ 142 5571
+ 2193 5794
+ 479 5790
+ 5789 5796
+ 5789 1
= 5797 5798
spec 5561 5571 5562
refl 5795
law 5801
subst 5799 5794 5781 5800 5802
+ 479 5798
+ 5789 4620
= 5804 5805
+ 281 8
+ 5 4625
= 5807 5808
all 5809
spec 34 142 1737
spec 5810 2193 5811
spec 5806 5571 5812
subst 5793 5795 5782 5803 5813
= 5784 4620
= 5783 1
* 629 42
+ 5 127
* 800 5818
= 5819 1
+ 2165 5592
+ 3964 4438
= 5822 1
+ 2193 5592
+ 5789 4438
= 5825 5798
* 1 800
= 2176 5827
spec 66 629 1737
spec 5828 17 5829
refl 5824
law 5831
subst 5826 5592 5571 5830 5832
+ 1 4438
= 5822 5834
spec 5828 1 5829
refl 5821
law 5837
subst 5835 2165 2193 5836 5838
subst 5823 5824 5787 5833 5839
* 800 8
+ 3964 2176
= 5841 5842
* 833 8
+ 5736 5738
= 5844 5845
all 5846
spec 74 629 1737
spec 5847 1 5848
spec 5843 17 5849
subst 5820 5821 5787 5840 5850
= 5783 2176
+ 1 127
= 128 5853
spec 15 17 1737
spec 5854 1 5855
refl 5756
law 5857
subst 5852 25 42 5856 5858
subst 5816 5817 5787 5851 5859
refl 5757
law 5861
subst 5815 5756 5787 5860 5862
subst 5786 5788 5782 5814 5863
subst 5785 5757 5782 5864 5862
+ 2193 142
+ 5866 5571
+ 5789 479
+ 5868 5790
= 5869 1
+ 5868 1
= 5871 5805
* 17 833
+ 5873 5
+ 5874 1
+ 5873 8
= 5875 5876
all 5877
spec 23 2193 1737
spec 5878 142 5879
spec 5872 5571 5880
subst 5870 5795 5782 5803 5881
+ 5866 5592
+ 5868 4438
= 5884 5871
refl 5883
law 5886
subst 5885 5592 5571 5830 5887
= 5779 5834
= 5778 1
+ 142 2193
spec 5561 2193 5562
= 5778 4620
refl 5388
law 5894
subst 5893 2165 2193 5836 5895
subst 5890 5891 5866 5892 5896
refl 5777
law 5898
subst 5889 5388 5866 5897 5899
subst 5780 5883 5867 5888 5900
subst 5780 5867 5782 5882 5901
subst 5780 5782 5757 5865 5902
= 5775 5834
refl 5773
law 5905
subst 5904 3944 5388 1737 5906
subst 5776 5777 5757 5903 5907
+ 5571 479
+ 5457 5909
= 1 5775
+ 5457 479
+ 5912 5571
* 17 800
+ 5914 281
+ 5915 5790
= 5916 1
+ 479 5571
+ 5457 5918
+ 281 5790
+ 5914 5920
+ 5914 1
= 5921 5922
+ 1 281
= 4625 5924
spec 15 479 1737
spec 5925 5571 5926
refl 5919
law 5928
subst 5923 5918 5909 5927 5929
+ 5915 1
+ 5914 4625
= 5931 5932
* 127 833
+ 5934 5
+ 5935 1
+ 5934 8
= 5936 5937
all 5938
spec 23 5457 1737
spec 5939 479 5940
spec 5933 5571 5941
subst 5917 5919 5910 5930 5942
+ 5912 5592
+ 5915 4438
= 5945 5931
refl 5944
law 5947
subst 5946 5592 5571 5830 5948
= 5774 1
+ 479 5457
spec 5925 5457 5926
= 5774 4625
spec 5828 5 5829
refl 3944
law 5955
subst 5953 3943 5457 5954 5956
subst 5950 5951 5912 5952 5957
subst 5904 3944 5912 5958 5906
subst 5776 5944 5913 5949 5959
subst 5776 5913 5910 5943 5960
subst 5911 5773 5910 5961 5906
+ 5909 5457
+ 5790 281
+ 5964 5914
= 5965 1
+ 5571 5912
+ 5790 5922
+ 5790 1
+ 5914 5969
= 5968 5970
* 142 833
+ 5972 8
+ 5972 1
+ 5 5974
= 5973 5975
all 5976
spec 34 5571 1737
spec 5977 5457 5978
spec 5971 479 5979
+ 5571 5951
+ 281 5914
+ 5790 5982
= 5983 5969
refl 5981
law 5985
subst 5984 5951 5912 5952 5986
+ 5964 1
+ 5790 4625
= 5988 5989
+ 5972 5
+ 5991 1
= 5992 5973
all 5993
spec 23 5571 1737
spec 5994 479 5995
spec 5990 5457 5996
subst 5966 5981 5967 5987 5997
subst 5966 5967 5910 5980 5998
+ 5909 3943
+ 5964 5765
= 6001 5988
refl 6000
law 6003
subst 6002 3943 5457 5954 6004
+ 1 5765
= 5771 6006
= 5770 1
= 5770 4625
refl 5768
law 6010
subst 6009 5592 5571 5830 6011
subst 6008 5918 5909 5927 6012
refl 5769
law 6014
subst 6007 5768 5909 6013 6015
subst 5772 6000 5963 6005 6016
subst 5772 5963 5910 5999 6017
subst 5772 5910 5773 5962 6018
subst 5772 5773 5757 5908 6019
= 5766 6006
refl 5762
law 6022
subst 6021 5761 5768 1737 6023
subst 5767 5769 5757 6020 6024
+ 5498 281
+ 5457 6026
= 1 5766
+ 6026 5457
* 142 800
+ 6030 629
+ 6031 5914
= 6032 1
+ 5457 281
+ 5498 6034
+ 6030 5922
+ 6030 1
+ 5914 6037
= 6036 6038
* 479 833
+ 6040 8
+ 6040 1
+ 5 6042
= 6041 6043
all 6044
spec 34 5498 1737
spec 6045 5457 6046
spec 6039 281 6047
+ 281 5457
+ 5498 6049
+ 629 5914
+ 6030 6051
= 6052 6037
+ 629 1
+ 1 629
= 6054 6055
spec 15 281 1737
spec 6056 5457 6057
refl 6050
law 6059
subst 6053 6049 6034 6058 6060
+ 6031 1
+ 6030 6054
= 6062 6063
+ 6040 5
+ 6065 1
= 6066 6041
all 6067
spec 23 5498 1737
spec 6068 281 6069
spec 6064 5457 6070
subst 6033 6050 6035 6061 6071
subst 6033 6035 6027 6048 6072
+ 6026 3943
+ 6031 5765
= 6075 6062
refl 6074
law 6077
subst 6076 3943 5457 5954 6078
= 5764 1
+ 281 5498
spec 6056 5498 6057
= 5764 6054
spec 5828 127 5829
refl 5761
law 6085
subst 6083 5421 5498 6084 6086
subst 6080 6081 6026 6082 6087
subst 6021 5761 6026 6088 6023
subst 5767 6074 6029 6079 6089
subst 5767 6029 6027 6073 6090
subst 6028 5762 6027 6091 6023
+ 5457 5498
+ 281 6093
+ 5914 6030
+ 629 6095
= 6096 1
+ 5457 6081
+ 629 6030
+ 5914 6099
= 6100 5922
refl 6098
law 6102
subst 6101 6081 6026 6082 6103
+ 629 5922
+ 5914 6054
= 6105 6106
+ 800 8
+ 800 1
+ 5 6109
= 6108 6110
all 6111
spec 34 281 1737
spec 6112 5457 6113
spec 6107 5498 6114
subst 6097 6098 6027 6104 6115
= 5748 6054
= 5747 1
* 629 5818
+ 17 142
* 800 6120
= 6121 1
+ 3943 5421
+ 5765 5763
= 6124 1
+ 5457 5421
+ 5914 5763
= 6127 5922
refl 6126
law 6129
subst 6128 5421 5498 6084 6130
+ 1 5763
= 6124 6132
refl 6123
law 6134
subst 6133 3943 5457 5954 6135
subst 6125 6126 6093 6131 6136
* 800 25
+ 5765 2176
= 6138 6139
spec 5847 5 5848
spec 6140 127 6141
subst 6122 6123 6093 6137 6142
= 5747 2176
spec 5440 5 5441
refl 5754
law 6146
subst 6144 150 5818 6145 6147
subst 6118 6119 6093 6143 6148
refl 5755
law 6150
subst 6117 5754 6093 6149 6151
subst 5760 6094 6027 6116 6152
subst 5760 6027 5762 6092 6153
subst 5760 5762 5757 6025 6154
mp 5758 5759 6155
intro 6156
mp 5752 5753 6157
intro 6158
mp 5746 1737 6159
intro 6160
gen 6161
mp 5391 1737 6162
intro 6163
dne 6164
mp 5735 1737 6165
intro 6166
gen 6167
mp 5394 1737 6168
intro 6169
dne 6170
mp 5727 1737 6171
intro 6172
gen 6173
mp 1310 1737 6174
intro 6175
dne 6176
mp 5720 1737 6177
intro 6178
gen 6179
mp 1313 1737 6180
intro 6181
dne 6182
intro 6183
intro 6184
gen 6185
gen 6186
gen 6187
gen 6188
mp 1336 5713 6189
intro 6190
+ 127 161
= 1339 6192
imp 6193 89
all 6194
imp 6195 89
= 1339 161
imp 6197 89
all 6198
imp 6199 89
+ 142 5
= 1306 6201
imp 6202 89
all 6203
imp 6204 89
= 1306 142
imp 6206 89
all 6207
imp 6208 89
imp 6205 6209
imp 3131 6210
= 2159 5
imp 6212 89
all 6213
imp 6214 89
= 2159 18
imp 6216 89
all 6217
imp 6218 89
= 2159 17
imp 6220 89
all 6221
imp 6222 89
imp 6219 6223
imp 6215 6224
all 6225
spec 1290 127 1737
spec 6226 17 6227
spec 6211 163 6228
= 163 163
spec 6198 5 1737
refl 163
law 6232
mp 6230 6231 6233
intro 6234
mp 6200 6229 6235
= 368 1292
spec 6194 1 1737
= 1337 1
= 1 6192
refl 1292
law 6241
subst 6240 1292 1293 1737 6242
+ 0 1337
= 1 6244
= 6244 1
+ 0 2707
spec 3 2707 1737
= 6244 2
refl 1293
law 6250
subst 6249 368 2707 3484 6251
subst 6246 6247 2707 6248 6252
subst 6245 1293 2707 6253 6251
subst 6239 2707 1293 6254 3484
subst 6239 1293 1292 6243 6255
mp 6237 6238 6256
intro 6257
mp 6196 6236 6258
mp 1364 1737 6259
intro 6260
gen 6261
mp 1296 1737 6262
intro 6263
dne 6264
mp 372 1737 6265
intro 6266
gen 6267
mp 1299 1737 6268
intro 6269
dne 6270
intro 6271
gen 6272
gen 6273
mp 1303 6191 6274
intro 6275
= 368 1877
imp 6277 89
all 6278
imp 6279 89
= 1339 18
imp 6281 89
all 6282
imp 6283 89
imp 6284 3125
imp 2696 6285
= 1306 18
imp 6287 89
all 6288
imp 6289 89
imp 6290 3131
imp 2665 6291
all 6292
spec 1285 17 1737
spec 6293 1 6294
spec 6286 5 6295
mp 1171 6296 1737
spec 2416 1 2417
subst 3125 8 13 6298 1737
mp 6280 6297 6299
intro 6300
intro 6301
gen 6302
gen 6303
gen 6304
mp 1291 6276 6305
intro 6306
+ 127 17
= 1339 6308
imp 6309 89
all 6310
= 1306 127
imp 6312 89
all 6313
imp 6314 89
+ 2549 1
= 6316 142
imp 6317 89
all 6318
imp 6319 89
spec 102 142 1737
subst 6215 0 17 4966 6321
intro 6322
= 128 0
imp 6324 89
all 6325
imp 6326 89
spec 1190 17 1737
+ 1795 1
+ 0 142
= 6329 6330
imp 6331 89
all 6332
imp 6333 89
+ 6201 1
+ 0 5
= 6335 6336
imp 6337 89
all 6338
imp 6339 89
= 143 0
imp 6341 89
all 6342
imp 6343 89
imp 6340 6344
+ 586 1
= 6346 18
imp 6347 89
all 6348
imp 6349 89
= 4620 17
imp 6351 89
all 6352
imp 6353 89
imp 6350 6354
all 6355
spec 181 17 1737
spec 6356 0 6357
spec 6345 127 6358
= 6316 6330
imp 6360 89
all 6361
imp 6362 89
= 6329 2549
imp 6364 89
all 6365
imp 6366 89
+ 142 479
+ 6368 1
= 6369 1761
imp 6370 89
all 6371
imp 6372 89
+ 1761 1
= 6374 5
imp 6375 89
all 6376
imp 6377 89
= 6369 5
imp 6379 89
all 6380
imp 6381 89
imp 6378 6382
imp 6373 6383
+ 0 127
+ 479 281
+ 6386 1
= 6387 17
imp 6388 89
all 6389
imp 6390 89
= 6387 5
imp 6392 89
all 6393
imp 6394 89
imp 123 6395
imp 6391 6396
all 6397
+ 17 127
spec 140 6399 1737
spec 6398 6308 6400
spec 6384 6385 6401
= 6399 6308
= 1795 1
imp 6404 6382
spec 125 6399 1737
spec 6405 6308 6406
= 1 2549
spec 5440 17 5441
refl 6308
law 6410
subst 6408 6308 6399 6409 6411
mp 6403 6407 6412
mp 6367 6402 6413
= 143 6330
imp 6415 89
all 6416
imp 6417 89
= 6374 479
imp 6419 89
all 6420
imp 6421 89
= 4620 5
imp 6423 89
all 6424
imp 6425 89
imp 6426 6378
imp 6422 6427
+ 281 479
+ 6429 1
= 6430 17
imp 6431 89
all 6432
imp 6433 89
= 6430 5
imp 6435 89
all 6436
imp 6437 89
imp 123 6438
imp 6434 6439
all 6440
spec 140 6308 1737
spec 6441 127 6442
spec 6428 6385 6443
mp 6320 6444 1737
= 127 6385
= 142 1
imp 6447 6426
spec 125 127 1737
spec 6448 6385 6449
= 1 6330
spec 3 127 1737
refl 6385
law 6453
subst 6451 6385 127 6452 6454
mp 6446 6450 6455
mp 6418 6445 6456
mp 6363 6414 6457
mp 6334 6359 6458
mp 6327 6328 6459
mp 1216 6323 6460
intro 6461
= 4374 142
imp 6463 89
all 6464
imp 6465 89
= 6316 1304
imp 6467 89
all 6468
imp 6469 89
= 6374 2738
imp 6471 89
all 6472
imp 6473 89
+ 2738 1
= 6475 5
imp 6476 89
all 6477
imp 6478 89
imp 6479 6378
imp 6474 6480
spec 6441 1339 6442
spec 6481 127 6482
= 6308 1339
= 2549 1
imp 6485 6378
spec 125 6308 1737
spec 6486 1339 6487
= 1 1304
refl 1339
law 6490
subst 6489 1339 6308 1737 6491
mp 6484 6488 6492
mp 6470 6483 6493
= 4159 142
imp 6495 89
all 6496
imp 6497 89
= 4374 3187
imp 6499 89
all 6500
imp 6501 89
* 281 127
= 6475 6503
imp 6504 89
all 6505
imp 6506 89
+ 6503 1
= 6508 5
imp 6509 89
all 6510
imp 6511 89
imp 6512 6479
imp 6507 6513
+ 5421 1
= 6515 17
imp 6516 89
all 6517
imp 6518 89
= 6515 5
imp 6520 89
all 6521
imp 6522 89
imp 123 6523
imp 6519 6524
all 6525
spec 140 1339 1737
spec 6526 1337 6527
spec 6514 127 6528
= 4620 479
imp 6530 89
all 6531
imp 6532 89
= 4625 281
imp 6534 89
all 6535
imp 6536 89
= 6475 3195
imp 6538 89
all 6539
imp 6540 89
imp 123 6541
imp 6537 6542
= 6054 629
imp 6544 89
all 6545
imp 6546 89
+ 5592 1
= 6548 3943
imp 6549 89
all 6550
imp 6551 89
imp 123 6552
imp 6547 6553
all 6554
= 6109 127
imp 6556 89
all 6557
imp 6558 89
+ 5765 1
= 6560 163
imp 6561 89
all 6562
imp 6563 89
imp 123 6564
imp 6559 6565
all 6566
all 6567
spec 172 142 1737
spec 6568 142 6569
spec 6555 1 6570
spec 6543 5 6571
spec 107 142 1737
mp 6533 6572 6573
imp 402 394
spec 221 5 1737
spec 6575 1 6576
mp 215 6577 1737
mp 219 6574 6578
mp 6502 6529 6579
= 1337 127
= 3187 1
imp 6582 6512
spec 125 1337 1737
spec 6583 127 6584
mp 6581 6585 1737
mp 6498 6580 6586
mp 6466 6494 6587
mp 6320 6462 6588
mp 6315 1737 6589
intro 6590
= 2159 142
imp 6592 89
all 6593
imp 6594 89
spec 6593 1 1737
= 3924 2549
+ 1 3195
= 6598 4752
= 3195 142
imp 6599 6600
+ 1 5592
= 6602 13
= 5592 5
imp 6603 6604
all 6605
spec 46 1306 1737
spec 6606 127 6607
spec 6601 142 6608
= 5084 1
+ 3187 1306
+ 6503 3195
= 6612 1
* 479 25
* 281 150
= 6615 1
= 6615 2159
refl 6614
law 6618
subst 6617 25 5 1737 6619
subst 6616 1304 2549 1737 6620
= 1 6615
* 281 128
+ 6503 2159
= 6623 6624
* 629 8
+ 3943 2165
= 6626 6627
all 6628
spec 74 479 1737
spec 6629 17 6630
spec 6625 1 6631
subst 6622 6614 6611 6632 6619
subst 6613 6614 2549 6621 6633
= 5084 6598
= 1 6503
refl 3187
law 6637
subst 6636 3187 142 1737 6638
refl 3924
law 6640
subst 6635 142 3187 6639 6641
subst 6610 6611 2549 6634 6642
mp 6597 6609 6643
mp 6312 6596 6644
intro 6645
mp 6595 1737 6646
intro 6647
gen 6648
mp 122 1737 6649
intro 6650
dne 6651
mp 6315 1737 6652
intro 6653
mp 215 6591 6654
intro 6655
dne 6656
mp 6315 1737 6657
intro 6658
gen 6659
mp 6311 1737 6660
intro 6661
dne 6662
mp 2696 1737 6663
intro 6664
gen 6665
mp 371 1737 6666
intro 6667
dne 6668
intro 6669
intro 6670
gen 6671
gen 6672
gen 6673
mp 1286 6307 6674
intro 6675
mp 1261 1737 1737
intro 6677
intro 6678
mp 1263 1737 6679
intro 6680
dne 6681
mp 398 1737 1737
intro 6683
intro 6684
mp 1260 6682 6685
intro 6686
dne 6687
mp 398 1737 6688
mp 1263 1737 5135
intro 6690
dne 6691
mp 289 1737 6692
imp 608 289
imp 483 6694
all 6695
imp 6696 89
imp 2758 6697
imp 6698 89
imp 6699 89
imp 2978 6700
mp 6699 1737 1737
intro 6702
intro 6703
mp 6701 1737 6704
intro 6705
dne 6706
mp 6696 1737 1737
intro 6708
intro 6709
mp 6698 6707 6710
intro 6711
dne 6712
spec 6695 1 6713
mp 608 6714 1737
mp 289 6715 1737
intro 6716
intro 6717
gen 6718
mp 1267 6693 6719
intro 6720
mp 1270 6689 6721
intro 6722
intro 6723
gen 6724
gen 6725
gen 6726
mp 1277 6676 6727
intro 6728
imp 1230 89
all 6730
imp 6731 89
imp 4151 89
all 6733
imp 6734 89
spec 6733 1 1737
imp 1406 4151
imp 1447 4183
all 6738
imp 4277 4210
all 6740
all 6741
spec 1234 127 1737
spec 6742 17 6743
spec 6739 5 6744
spec 6737 1 6745
mp 1206 6746 1737
mp 1230 6736 6747
intro 6748
mp 6735 1737 6749
intro 6750
gen 6751
mp 1208 1737 6752
intro 6753
dne 6754
mp 6732 1737 6755
intro 6756
gen 6757
mp 1211 4866 6758
intro 6759
dne 6760
mp 1253 1737 6761
intro 6762
= 5 5
imp 206 6764
+ 59 17
= 6766 17
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
imp 201 6771
imp 6772 89
imp 359 6773
imp 6774 89
imp 6765 6775
imp 6776 89
spec 1251 5 1737
intro 3301
mp 6765 1737 6779
mp 6774 6780 4935
intro 6781
mp 6777 6778 6782
intro 6783
mp 1253 1737 6784
intro 6785
mp 207 6763 6786
intro 6787
dne 6788
gen 6789
gen 6790
mp 1255 6729 6791
intro 6792
mp 1218 1737 4970
mp 534 1737 4963
spec 1221 5 1737
mp 1205 1737 4292
intro 6797
dne 6798
mp 1203 6796 6799
intro 6800
mp 1223 6795 6801
intro 6802
intro 6803
mp 1227 6794 6804
intro 6805
intro 6806
gen 6807
gen 6808
gen 6809
gen 6810
mp 1235 6793 6811
intro 6812
spec 452 1 1737
mp 359 6814 1737
imp 4058 89
all 6816
imp 6817 89
imp 4071 89
all 6819
imp 6820 89
subst 1237 5 208 1737 3301
= 7 183
imp 6823 89
all 6824
imp 6825 89
+ 4658 5
= 6827 142
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 6826 6832
imp 6833 89
imp 6834 89
all 6835
spec 430 1 1737
spec 429 17 6837
+ 4669 1
= 6839 479
imp 6840 89
imp 3678 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
= 7 673
imp 6850 89
all 6851
imp 6852 89
+ 678 1
= 6854 281
imp 6855 89
imp 6853 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
spec 6862 1 1737
imp 696 6829
imp 6866 89
spec 6844 5 1737
mp 696 1737 1737
mp 6828 6869 1737
intro 6870
mp 6867 6868 6871
intro 6872
mp 6846 6865 6873
intro 6874
mp 6864 1737 6875
intro 6876
gen 6877
mp 6830 1737 6878
intro 6879
dne 6880
intro 6881
mp 6831 1737 1737
intro 6883
intro 6884
mp 6833 1737 6885
intro 6886
dne 6887
mp 6831 6882 6888
intro 6889
mp 6826 1737 1737
intro 6891
intro 6892
mp 6833 1737 6893
intro 6894
dne 6895
mp 6826 6890 6896
intro 6897
mp 6834 6898 1737
mp 6849 1737 6899
intro 6900
gen 6901
mp 6836 6838 6902
intro 6903
dne 6904
subst 6821 208 5 6822 6905
mp 6818 1737 6906
intro 6907
gen 6908
mp 211 6815 6909
intro 6910
dne 6911
intro 6912
gen 6913
gen 6914
mp 1215 6813 6915
intro 6916
mp 102 1737 3308
spec 92 1 1737
mp 92 1737 6919
intro 1737
intro 6921
gen 6922
mp 1194 6920 6923
intro 6924
mp 1197 6918 6925
intro 6926
gen 6927
mp 1201 6917 6928
intro 6929
spec 229 1 1737
spec 228 0 6931
mp 1189 6932 1737
mp 112 6933 4860
intro 6934
gen 6935
mp 1191 6930 6936
intro 6937
imp 3131 1167
imp 5083 6939
spec 1175 1 1737
spec 1174 127 6941
spec 6940 17 6942
mp 608 6943 1737
mp 1364 6944 1737
mp 289 2720 6945
mp 398 6946 1737
intro 6947
intro 6948
gen 6949
intro 6950
intro 6951
gen 6952
gen 6953
gen 6954
mp 1186 6938 6955
intro 6956
= 3489 17
spec 6313 59 1737
* 479 69
= 6960 1
* 3187 5
= 6962 1
= 6962 64
refl 3234
law 6965
subst 6964 1337 127 1737 6966
subst 6963 368 17 1737 6967
= 1 6962
* 479 70
= 3188 6970
* 3195 1
* 281 59
= 6972 6973
all 6974
spec 86 142 1737
spec 6975 5 6976
spec 6971 1 6977
subst 6969 3234 3489 6978 6966
subst 6961 3234 17 6968 6979
mp 6958 6959 6980
intro 6981
mp 6315 1737 6982
intro 6983
gen 6984
mp 371 1737 6985
intro 6986
dne 6987
mp 2696 1737 6988
intro 6989
gen 6990
mp 371 1737 6991
intro 6992
dne 6993
intro 6994
intro 6995
gen 6996
gen 6997
gen 6998
mp 1176 6957 6999
intro 7000
+ 907 1
= 7002 1125
imp 7003 89
all 7004
imp 7005 89
+ 1130 671
= 17 7007
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
imp 7006 7012
imp 7013 89
imp 7014 89
imp 1122 7015
imp 7016 89
imp 7017 89
imp 261 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
= 184 1848
imp 7027 89
all 7028
imp 7029 89
imp 2332 291
all 7031
imp 7032 311
imp 7032 89
imp 7034 325
imp 7035 89
imp 7033 7036
imp 7037 89
imp 280 7038
imp 7030 7039
all 7040
all 7041
s 899
* 7043 5
s 7044
= 672 7045
imp 7046 89
all 7047
imp 7048 89
* 1 7045
+ 7050 142
= 17 7051
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
imp 7049 7056
imp 7057 89
imp 7058 89
imp 7042 7059
imp 7060 89
imp 7061 89
imp 261 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
= 775 7045
imp 7071 89
all 7072
imp 7073 89
+ 7050 127
= 17 7075
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
imp 7074 7080
imp 7081 89
imp 7082 89
imp 7042 7083
imp 7084 89
imp 7085 89
imp 261 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7094 119
imp 7070 7095
= 672 1766
imp 7097 89
all 7098
imp 7099 89
+ 1771 142
= 17 7101
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
imp 7100 7106
imp 7107 89
imp 7108 89
imp 1760 7109
imp 7110 89
imp 7111 89
imp 261 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
= 775 1766
imp 7121 89
all 7122
imp 7123 89
+ 1771 127
= 17 7125
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
imp 7124 7130
imp 7131 89
imp 7132 89
imp 1760 7133
imp 7134 89
imp 7135 89
imp 261 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 7144 119
imp 7120 7145
all 7146
imp 1022 1844
all 7148
all 7149
imp 7150 1097
imp 7151 89
imp 7152 89
imp 261 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 7150 1054
imp 7162 89
imp 7163 89
imp 261 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 7172 119
imp 7161 7173
all 7174
all 7175
spec 1113 127 1737
spec 7176 183 7177
spec 7147 1 7178
spec 7096 6 7179
mp 1150 7180 1737
imp 2504 7039
all 7182
all 7183
= 775 2509
imp 7185 89
all 7186
imp 7187 89
+ 2514 127
= 17 7189
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 7188 7194
imp 7195 89
imp 7196 89
imp 7184 7197
imp 7198 89
imp 7199 89
imp 261 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 285 2725
all 7209
= 941 7045
imp 7211 89
all 7212
imp 7213 89
+ 7050 413
= 17 7215
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 7214 7220
imp 7221 89
imp 7222 89
imp 7042 7223
imp 7224 89
imp 7225 89
imp 261 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7210 7234
imp 7208 7235
imp 793 1757
all 7237
all 7238
imp 7239 884
imp 7240 89
imp 7241 89
imp 261 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
imp 903 1757
all 7251
all 7252
imp 7253 954
imp 7254 89
imp 7255 89
imp 261 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 981 7264
imp 7250 7265
all 7266
spec 969 127 1737
spec 7267 17 7268
spec 7236 5 7269
mp 1108 7270 1737
mp 1068 7271 1737
mp 7026 7181 7272
intro 7273
mp 1152 1737 7274
= 672 1125
imp 7276 89
all 7277
imp 7278 89
+ 1130 142
= 17 7280
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
imp 7279 7285
imp 7286 89
imp 7287 89
imp 1122 7288
imp 7289 89
imp 7290 89
imp 261 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
spec 7096 5 7179
mp 1150 7300 1737
imp 7210 89
imp 7302 7094
imp 7208 7303
imp 7253 923
imp 7305 89
imp 7306 89
imp 261 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 983 7315
imp 7250 7316
all 7317
spec 938 127 1737
spec 7318 17 7319
spec 7304 5 7320
mp 1108 7321 1737
mp 1070 7322 1737
mp 7299 7301 7323
intro 7324
mp 1154 7275 7325
intro 7326
intro 7327
intro 7328
gen 7329
gen 7330
gen 7331
gen 7332
mp 1163 7001 7333
intro 7334
imp 1150 119
imp 7299 7336
all 7337
all 7338
imp 1112 7339
all 7340
imp 265 880
all 7342
all 7343
= 672 248
imp 7345 89
all 7346
imp 7347 89
+ 253 142
= 17 7349
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
imp 7348 7354
imp 7355 89
imp 7356 89
imp 7344 7357
imp 7358 89
imp 7359 89
imp 261 7360
imp 7361 89
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
imp 7344 1004
imp 7369 89
imp 7370 89
imp 261 7371
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
imp 7379 119
imp 7368 7380
all 7381
all 7382
ind 1112
imp 265 1035
all 7385
all 7386
imp 7387 1004
imp 7388 89
imp 7389 89
imp 261 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7398 206
spec 1017 17 1737
spec 7399 1 7400
mp 7379 7401 1737
subst 1153 1 0 7402 4930
spec 7399 5 7400
mp 7368 7404 1737
subst 1449 0 1 7403 7405
intro 7406
intro 7407
gen 7408
gen 7409
mp 7383 7384 7410
imp 7210 1887
imp 7302 1449
imp 7413 89
imp 7412 7414
imp 7415 89
imp 7416 89
imp 7208 7417
imp 7418 89
imp 7419 89
all 7420
imp 1794 1690
imp 7422 89
imp 7423 89
imp 261 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 1824 209
imp 1825 119
imp 7434 89
imp 7433 7435
imp 7436 89
imp 7437 89
imp 7432 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 7094 7443
imp 871 1066
all 7445
imp 7446 209
imp 7446 89
imp 7448 119
imp 7449 89
imp 7447 7450
imp 7451 89
imp 7452 89
imp 7172 7453
imp 7454 89
imp 7455 89
all 7456
imp 7457 89
imp 7315 7458
all 7459
spec 1083 127 1737
spec 7460 17 7461
spec 7444 5 7462
mp 7299 7463 1737
imp 1824 1887
imp 1825 1449
imp 7466 89
imp 7465 7467
imp 7468 89
imp 7469 89
imp 7432 7470
imp 7471 89
imp 7472 89
all 7473
imp 2241 209
imp 2242 119
imp 7476 89
imp 7475 7477
imp 7478 89
imp 7479 89
imp 2239 7480
imp 7481 89
imp 7482 89
all 7483
imp 7484 89
imp 7144 7485
imp 903 1844
all 7487
all 7488
imp 7489 923
imp 7490 89
imp 7491 89
imp 261 7492
imp 7493 89
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
all 7498
imp 7499 89
imp 1022 2257
all 7501
all 7502
imp 7503 1054
imp 7504 89
imp 7505 89
imp 261 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 1026 1066
all 7515
imp 7516 209
imp 7516 89
imp 7518 119
imp 7519 89
imp 7517 7520
imp 7521 89
imp 7522 89
imp 7514 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
imp 7500 7528
all 7529
spec 1083 142 1737
spec 7530 127 7531
spec 7486 5 7532
mp 7070 7533 1737
= 127 17
mp 7466 1737 1737
intro 7536
intro 7537
mp 7468 1737 7538
intro 7539
dne 7540
mp 1825 7541 1737
subst 1217 17 1 7542 2208
= 672 1676
imp 7544 89
all 7545
imp 7546 89
+ 1681 142
= 17 7548
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
imp 7547 7553
imp 7554 89
imp 7555 89
imp 1794 7556
imp 7557 89
imp 7558 89
imp 261 7559
imp 7560 89
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
= 1895 1928
imp 7568 89
all 7569
imp 7570 89
+ 1933 479
= 17 7572
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
imp 7571 7577
imp 7578 89
imp 7579 89
imp 2215 7580
imp 7581 89
imp 7582 89
imp 261 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
all 7589
imp 7590 89
imp 2239 1449
imp 7591 7592
imp 2594 2021
imp 7594 89
imp 7595 89
imp 261 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
= 775 2007
imp 7605 89
all 7606
imp 7607 89
+ 2012 127
= 17 7609
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
imp 7608 7614
imp 7615 89
imp 7616 89
imp 2594 7617
imp 7618 89
imp 7619 89
imp 261 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
all 7626
imp 7627 89
imp 7628 119
imp 7604 7629
all 7630
spec 7631 5 1737
spec 7593 1 7632
mp 7567 7633 1737
mp 7432 7634 1737
subst 1449 1 17 7543 7635
= 127 6
imp 1824 7637
imp 1825 1448
imp 7639 89
imp 7638 7640
mp 7639 1737 1737
intro 7642
intro 7643
mp 7641 1737 7644
intro 7645
dne 7646
mp 1825 7647 1737
subst 6447 5 17 7636 7648
mp 7535 1737 7649
intro 7650
= 183 1
mp 7465 1737 1737
intro 7653
intro 7654
mp 7468 1737 7655
intro 7656
dne 7657
mp 1824 7658 1737
subst 1217 17 208 7659 2208
= 183 208
refl 6
law 7662
subst 7661 5 1 7635 7663
subst 7652 208 17 7660 7664
mp 7638 1737 1737
intro 7666
intro 7667
mp 7641 1737 7668
intro 7669
dne 7670
mp 1824 7671 1737
subst 6447 6 17 7665 7672
mp 7535 1737 7673
intro 7674
mp 1825 7651 7675
intro 7676
dne 7677
intro 7678
mp 7469 1737 1737
intro 7680
intro 7681
mp 7471 1737 7682
intro 7683
dne 7684
mp 7469 7679 7685
intro 7686
mp 7432 1737 1737
intro 7688
intro 7689
mp 7471 1737 7690
intro 7691
dne 7692
mp 7432 7687 7693
intro 7694
mp 7472 7695 1737
mp 7535 1737 7696
intro 7697
gen 7698
mp 7474 7534 7699
intro 7700
dne 7701
intro 7702
mp 7416 1737 1737
intro 7704
intro 7705
mp 7418 1737 7706
intro 7707
dne 7708
mp 7416 7703 7709
intro 7710
mp 7208 1737 1737
intro 7712
intro 7713
mp 7418 1737 7714
intro 7715
dne 7716
mp 7208 7711 7717
intro 7718
mp 7419 7719 1737
mp 37 1737 7720
intro 7721
gen 7722
mp 7421 7464 7723
intro 7724
dne 7725
intro 7726
intro 7727
gen 7728
gen 7729
intro 7730
gen 7731
mp 7341 7411 7732
gen 7733
mp 1114 7335 7734
intro 7735
imp 7421 89
= 127 208
imp 1824 7738
imp 1825 4357
imp 7740 89
imp 7739 7741
imp 7742 89
imp 7743 89
imp 7432 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
* 673 17
s 7750
= 7 7751
imp 7752 89
all 7753
imp 7754 89
* 1 7751
+ 7756 5
= 127 7757
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
imp 7755 7762
imp 7763 89
imp 7764 89
all 7765
= 479 273
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
imp 271 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
all 7776
spec 450 5 1737
spec 7777 1 7778
spec 448 127 7779
imp 2241 3326
imp 2242 6447
imp 7782 89
imp 7781 7783
imp 7784 89
imp 7785 89
imp 2239 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
spec 7789 1 1737
= 142 254
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 252 7797
imp 7798 89
= 281 273
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
imp 271 7804
imp 7805 89
= 281 304
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 302 7811
imp 7812 89
imp 7032 7813
= 281 318
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
imp 317 7819
imp 7820 89
imp 7034 7821
imp 7822 89
imp 7814 7823
imp 7824 89
imp 7806 7825
imp 2504 7826
all 7827
all 7828
= 184 2509
imp 7830 89
all 7831
imp 7832 89
+ 2514 17
= 142 7834
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
imp 7833 7839
imp 7840 89
imp 7841 89
imp 7829 7842
imp 7843 89
imp 7844 89
imp 7799 7845
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
spec 7430 17 1737
* 51 17
s 7852
= 246 7853
imp 7854 89
all 7855
imp 7856 89
* 1 7853
+ 7858 0
= 127 7859
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
imp 7857 7864
imp 7865 89
* 296 142
s 7867
= 295 7868
imp 7869 89
all 7870
imp 7871 89
* 1 7868
+ 7873 6
= 479 7874
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 7872 7879
imp 7880 89
imp 1028 7881
= 7 7868
imp 7883 89
all 7884
imp 7885 89
+ 7873 5
= 479 7887
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
imp 7886 7892
imp 7893 89
imp 1030 7894
imp 7895 89
imp 7882 7896
imp 7897 89
imp 857 7898
imp 1022 7899
all 7900
all 7901
imp 7902 7765
imp 7903 89
imp 7904 89
imp 7866 7905
imp 7906 89
spec 7848 5 1737
mp 7866 1737 1737
= 775 1848
imp 7910 89
all 7911
imp 7912 89
= 7 499
imp 7914 89
all 7915
imp 7916 89
* 1 499
+ 7918 5
= 281 7919
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
imp 7917 7924
imp 7925 89
imp 2332 1066
all 7927
* 940 479
s 7929
= 295 7930
imp 7931 89
all 7932
imp 7933 89
* 1 7930
+ 7935 6
= 281 7936
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
imp 7934 7941
imp 7942 89
imp 7928 7943
imp 7928 89
= 7 7930
imp 7946 89
all 7947
imp 7948 89
+ 7935 5
= 281 7950
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
imp 7949 7955
imp 7956 89
imp 7945 7957
imp 7958 89
imp 7944 7959
imp 7960 89
imp 7926 7961
imp 7913 7962
* 296 281
s 7964
= 295 7965
imp 7966 89
all 7967
imp 7968 89
* 1 7965
+ 7970 6
= 629 7971
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
imp 7969 7976
imp 7977 89
imp 1750 7978
= 7 7965
imp 7980 89
all 7981
imp 7982 89
+ 7970 5
= 629 7984
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
imp 7983 7989
imp 7990 89
imp 1752 7991
imp 7992 89
imp 7979 7993
imp 7994 89
imp 638 7995
imp 1744 7996
all 7997
spec 7998 5 1737
spec 7963 1 7999
= 6054 1115
imp 8001 89
all 8002
imp 8003 89
= 6109 5
imp 8005 89
all 8006
imp 8007 89
imp 8008 3694
imp 4412 8009
= 672 17
imp 8011 89
all 8012
imp 8013 89
imp 123 4575
imp 8014 8015
all 8016
spec 140 6 1737
spec 8017 281 8018
spec 8010 899 8019
mp 1022 8020 1737
spec 117 281 1737
mp 8004 8021 8022
mp 1119 8000 8023
mp 857 8024 1737
intro 8025
intro 8026
gen 8027
gen 8028
mp 7902 1737 8029
mp 7764 8030 1737
intro 8031
mp 7904 7909 8032
intro 8033
mp 7907 7908 8034
intro 8035
mp 7850 7851 8036
intro 8037
mp 7432 1737 8038
* 1123 17
s 8040
= 295 8041
imp 8042 89
all 8043
imp 8044 89
* 1 8041
+ 8046 6
= 127 8047
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
imp 8045 8052
imp 8053 89
= 672 8041
imp 8055 89
all 8056
imp 8057 89
+ 8046 142
= 127 8059
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
imp 8058 8064
imp 8065 89
* 7043 127
s 8067
= 1895 8068
imp 8069 89
all 8070
imp 8071 89
* 1 8068
+ 8073 479
= 142 8074
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
imp 8072 8079
imp 8080 89
= 7 8068
imp 8082 89
all 8083
imp 8084 89
+ 8073 5
= 142 8086
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
imp 8085 8091
imp 8092 89
imp 8093 6447
imp 8081 8094
* 1764 142
s 8096
= 184 8097
imp 8098 89
all 8099
imp 8100 89
* 1 8097
+ 8102 17
= 479 8103
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
imp 8101 8108
imp 8109 89
= 7 8097
imp 8111 89
all 8112
imp 8113 89
+ 8102 5
= 479 8115
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
imp 8114 8120
imp 8121 89
imp 8122 119
imp 8110 8123
all 8124
= 184 499
imp 8126 89
all 8127
imp 8128 89
+ 7918 17
= 281 8130
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
imp 8129 8135
imp 8136 89
imp 7926 119
imp 8137 8138
all 8139
all 8140
= 629 573
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
imp 571 8146
imp 8147 89
= 629 727
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
imp 726 8153
imp 8154 89
imp 8155 119
imp 8148 8156
all 8157
all 8158
all 8159
spec 740 17 1737
spec 8160 5 8161
spec 8141 671 8162
spec 8125 127 8163
spec 8095 208 8164
mp 8066 8165 1737
imp 1824 8054
= 7 8041
imp 8168 89
all 8169
imp 8170 89
+ 8046 5
= 127 8172
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
imp 8171 8177
imp 8178 89
imp 1825 8179
imp 8180 89
imp 8167 8181
= 1895 673
imp 8183 89
all 8184
imp 8185 89
= 4717 899
imp 8187 89
all 8188
imp 8189 89
* 899 127
s 8191
= 7 8192
imp 8193 89
all 8194
imp 8195 89
* 1 8192
+ 8197 5
= 142 8198
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
imp 8196 8203
imp 8204 89
= 295 8068
imp 8206 89
all 8207
imp 8208 89
+ 8073 6
= 142 8210
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
imp 8209 8215
imp 8216 89
imp 2241 8217
imp 2242 8093
imp 8219 89
imp 8218 8220
imp 8221 89
imp 8205 8222
imp 8190 8223
imp 1119 7899
all 8225
spec 8226 142 1737
spec 8224 1 8227
spec 107 671 1737
mp 8186 8228 8229
mp 7764 8230 1737
mp 8167 1737 1737
intro 8232
intro 8233
mp 8182 8231 8234
intro 8235
dne 8236
mp 1824 8237 1737
mp 8054 8166 8238
intro 8239
mp 7739 1737 8240
spec 8095 1 8164
mp 8066 8242 1737
mp 8180 1737 1737
intro 8244
intro 8245
mp 8182 8231 8246
intro 8247
dne 8248
mp 1825 8249 1737
mp 8179 8243 8250
intro 8251
mp 7740 8241 8252
intro 8253
mp 7743 8039 8254
intro 8255
mp 7746 7792 8256
intro 8257
mp 7791 1737 8258
intro 8259
gen 8260
mp 7766 7780 8261
intro 8262
dne 8263
intro 8264
mp 922 1737 1737
intro 8266
intro 8267
mp 924 1737 8268
intro 8269
dne 8270
mp 922 8265 8271
intro 8272
mp 906 1737 1737
intro 8274
intro 8275
mp 924 1737 8276
intro 8277
dne 8278
mp 906 8273 8279
intro 8280
mp 925 1737 1737
intro 8282
intro 8283
mp 927 1737 8284
intro 8285
dne 8286
mp 925 8281 8287
intro 8288
mp 261 1737 1737
intro 8290
intro 8291
mp 927 1737 8292
intro 8293
dne 8294
mp 261 8289 8295
intro 8296
mp 928 8297 1737
mp 7749 1737 8298
intro 8299
gen 8300
mp 930 1737 8301
intro 8302
dne 8303
mp 7737 1737 8304
intro 8305
gen 8306
mp 933 1737 8307
intro 8308
dne 8309
intro 8310
gen 8311
gen 8312
gen 8313
mp 1084 7736 8314
intro 8315
= 672 7853
imp 8317 89
all 8318
imp 8319 89
+ 7858 142
= 127 8321
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
imp 8320 8326
imp 8327 89
= 7 7853
imp 8329 89
all 8330
imp 8331 89
+ 7858 5
= 127 8333
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
imp 8332 8338
imp 8339 89
imp 8340 4357
imp 8328 8341
* 51 127
s 8343
= 184 8344
imp 8345 89
all 8346
imp 8347 89
* 1 8344
+ 8349 17
= 142 8350
imp 8351 89
all 8352
imp 8353 89
imp 8354 89
imp 8348 8355
imp 8356 89
= 7 8344
imp 8358 89
all 8359
imp 8360 89
+ 8349 5
= 142 8362
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
imp 8361 8367
imp 8368 89
imp 8369 119
imp 8357 8370
all 8371
= 281 573
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
imp 571 8377
imp 8378 89
= 281 727
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
imp 726 8384
imp 8385 89
imp 8386 119
imp 8379 8387
all 8388
all 8389
all 8390
spec 740 5 1737
spec 8391 1 8392
spec 738 0 8393
spec 8372 17 8394
spec 8342 0 8395
mp 1003 8396 1737
mp 261 8397 1737
intro 8398
mp 1003 1737 1737
intro 8400
intro 8401
mp 1005 1737 8402
intro 8403
dne 8404
mp 1003 8399 8405
intro 8406
mp 991 1737 1737
intro 8408
intro 8409
mp 1005 1737 8410
intro 8411
dne 8412
mp 991 8407 8413
intro 8414
mp 1006 1737 1737
intro 8416
intro 8417
mp 1008 1737 8418
intro 8419
dne 8420
mp 1006 8415 8421
intro 8422
mp 1008 1737 8292
intro 8424
dne 8425
mp 261 8423 8426
intro 8427
mp 1009 8428 1737
mp 1216 1737 8429
intro 8430
gen 8431
mp 1011 1737 8432
intro 8433
dne 8434
mp 1236 1737 8435
intro 8436
gen 8437
mp 1014 1737 8438
intro 8439
dne 8440
intro 8441
gen 8442
gen 8443
mp 1018 8316 8444
intro 8445
imp 934 89
all 8447
imp 8448 89
imp 973 8449
all 8450
imp 1015 89
all 8452
imp 8453 89
ind 973
spec 8452 0 1737
spec 345 1 1737
mp 345 8456 8457
intro 8458
mp 8454 8455 8459
imp 1150 89
all 8461
imp 8462 89
spec 8461 1 1737
imp 1070 1150
imp 1065 8465
imp 793 7039
all 8467
all 8468
imp 8469 884
imp 8470 89
imp 8471 89
imp 261 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
imp 903 7039
all 8481
all 8482
imp 8483 923
imp 8484 89
imp 8485 89
imp 261 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 313 8494
imp 8480 8495
all 8496
spec 938 17 1737
spec 8497 5 8498
spec 8466 1 8499
mp 895 8500 1737
mp 898 8501 1737
mp 934 8464 8502
intro 8503
mp 8463 1737 8504
intro 8505
spec 8461 208 1737
= 941 1125
imp 8508 89
all 8509
imp 8510 89
+ 1130 413
= 17 8512
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
imp 8511 8517
imp 8518 89
imp 8519 89
imp 1122 8520
imp 8521 89
imp 8522 89
imp 261 8523
imp 8524 89
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
all 8529
imp 8530 89
imp 1068 8531
imp 1065 8532
imp 8483 954
imp 8534 89
imp 8535 89
imp 261 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 293 8544
imp 8480 8545
all 8546
spec 969 17 1737
spec 8547 5 8548
spec 8533 1 8549
mp 895 8550 1737
mp 897 8551 1737
mp 965 8507 8552
intro 8553
mp 8463 1737 8554
intro 8555
mp 898 8506 8556
intro 8557
dne 8558
mp 8463 1737 8559
intro 8560
gen 8561
mp 972 1737 8562
intro 8563
dne 8564
intro 8565
gen 8566
mp 8451 8460 8567
gen 8568
mp 975 8446 8569
intro 8570
+ 1123 1
= 8572 7045
imp 8573 89
all 8574
imp 8575 89
+ 7050 673
= 17 8577
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
imp 8576 8582
imp 8583 89
imp 8584 89
imp 7042 8585
imp 8586 89
imp 8587 89
imp 261 8588
imp 8589 89
imp 8590 89
all 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
= 7 496
imp 8597 89
all 8598
imp 8599 89
* 1 496
+ 8601 5
= 281 8602
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
imp 8600 8607
imp 8608 89
imp 8609 280
imp 7030 8610
all 8611
all 8612
imp 8613 89
imp 8584 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
all 8620
imp 638 280
imp 1744 8622
all 8623
all 8624
imp 8625 89
imp 7132 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
= 833 802
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
imp 799 8639
imp 8640 89
imp 8641 280
imp 793 8642
all 8643
all 8644
imp 8645 89
imp 789 8646
imp 8647 89
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
all 8654
all 8655
spec 825 5 1737
spec 8656 1 8657
spec 823 413 8658
spec 8634 183 8659
+ 7043 1
= 8661 1766
imp 8662 89
all 8663
imp 8664 89
+ 1771 899
= 17 8666
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
imp 8665 8671
imp 8672 89
imp 8673 89
imp 1760 8674
imp 8675 89
imp 8676 89
imp 261 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
all 8683
imp 8684 89
+ 1764 1
= 8686 1851
imp 8687 89
all 8688
imp 8689 89
+ 1856 1115
= 17 8691
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
imp 8690 8696
imp 8697 89
imp 8698 89
imp 1847 8699
imp 8700 89
imp 8701 89
imp 261 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
imp 2241 8584
= 1895 7045
imp 8712 89
all 8713
imp 8714 89
+ 7050 479
= 17 8716
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
imp 8715 8721
imp 8722 89
imp 2242 8723
imp 8724 89
imp 8711 8725
imp 8726 89
= 127 254
imp 8728 89
all 8729
imp 8730 89
imp 8731 89
imp 252 8732
imp 8733 89
= 479 304
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
imp 302 8739
imp 8740 89
imp 1750 8741
= 479 318
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
imp 317 8747
imp 8748 89
imp 1752 8749
imp 8750 89
imp 8742 8751
imp 8752 89
imp 7773 8753
imp 1744 8754
all 8755
all 8756
= 127 8666
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
imp 8665 8762
imp 8763 89
imp 8764 89
imp 8757 8765
imp 8766 89
imp 8767 89
imp 8734 8768
imp 8769 89
imp 8770 89
all 8771
imp 8772 89
spec 8708 5 1737
spec 8771 1 1737
= 246 8344
imp 8776 89
all 8777
imp 8778 89
+ 8349 0
= 142 8780
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
imp 8779 8785
imp 8786 89
= 246 899
imp 8788 89
all 8789
imp 8790 89
= 246 1115
imp 8792 89
all 8793
imp 8794 89
* 51 142
s 8796
= 7 8797
imp 8798 89
all 8799
imp 8800 89
* 1 8797
+ 8802 5
= 479 8803
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
imp 8801 8808
imp 8809 89
imp 8810 8340
imp 8795 8811
spec 8612 0 1737
spec 8812 0 8813
spec 350 479 1737
mp 8791 8814 8815
mp 8787 8816 1737
mp 261 1737 8817
= 5 629
imp 8819 89
* 296 479
s 8821
= 295 8822
imp 8823 89
all 8824
imp 8825 89
* 1 8822
+ 8827 6
= 281 8828
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
imp 8826 8833
imp 8834 89
+ 296 1
= 8836 1848
imp 8837 89
all 8838
imp 8839 89
= 941 1740
imp 8841 89
all 8842
imp 8843 89
* 940 281
s 8845
= 7 8846
imp 8847 89
all 8848
imp 8849 89
* 1 8846
+ 8851 5
= 629 8852
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
imp 8850 8857
imp 8858 89
* 940 142
s 8860
= 7 8861
imp 8862 89
all 8863
imp 8864 89
* 1 8861
+ 8866 5
= 479 8867
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
imp 8865 8872
imp 8873 89
imp 8859 8874
imp 8844 8875
imp 809 8609
imp 1831 8877
all 8878
spec 8879 6 1737
spec 8876 208 8880
= 941 6
imp 8882 89
all 8883
imp 8884 89
imp 3694 8885
spec 190 6 1737
spec 8886 629 8887
mp 2504 8888 1737
mp 8840 8881 8889
imp 7032 8835
= 7 8822
imp 8892 89
all 8893
imp 8894 89
+ 8827 5
= 281 8896
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
imp 8895 8901
imp 8902 89
imp 7034 8903
imp 8904 89
imp 8891 8905
* 413 281
s 8907
= 7 8908
imp 8909 89
all 8910
imp 8911 89
* 1 8908
+ 8913 5
= 629 8914
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
imp 8912 8919
imp 8920 89
imp 1748 1066
all 8922
= 295 8846
imp 8924 89
all 8925
imp 8926 89
+ 8851 6
= 629 8928
imp 8929 89
all 8930
imp 8931 89
imp 8932 89
imp 8927 8933
imp 8934 89
imp 8923 8935
imp 8923 89
imp 8937 8859
imp 8938 89
imp 8936 8939
imp 8940 89
imp 8921 8941
imp 4437 8942
* 296 629
s 8944
= 295 8945
imp 8946 89
all 8947
imp 8948 89
* 1 8945
+ 8950 6
= 800 8951
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
imp 8949 8956
imp 8957 89
imp 1837 8958
= 7 8945
imp 8960 89
all 8961
imp 8962 89
+ 8950 5
= 800 8964
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
imp 8963 8969
imp 8970 89
imp 1839 8971
imp 8972 89
imp 8959 8973
imp 8974 89
imp 809 8975
imp 1923 8976
all 8977
spec 8978 5 1737
spec 8943 1 8979
mp 2504 8980 1737
all 8879
imp 2037 843
all 8983
all 8984
= 775 1740
imp 8986 89
all 8987
imp 8988 89
imp 734 8921
imp 8989 8990
imp 8985 8991
s 1656
= 184 8993
imp 8994 89
all 8995
imp 8996 89
* 183 833
s 8998
= 7 8999
imp 9000 89
all 9001
imp 9002 89
* 1 8999
+ 9004 5
= 1826 9005
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
imp 9003 9010
imp 9011 89
imp 9012 809
imp 8997 9013
all 9014
all 9015
imp 8609 809
imp 1831 9017
imp 9016 9018
all 9019
* 183 1826
s 9021
= 7 9022
imp 9023 89
all 9024
imp 9025 89
* 1 9022
+ 9027 5
= 1657 9028
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
imp 9026 9033
imp 9034 89
imp 9035 842
imp 622 9036
all 9037
all 9038
imp 638 842
imp 850 9040
imp 9039 9041
all 9042
all 9043
* 183 1657
s 9045
= 7 9046
imp 9047 89
all 9048
imp 9049 89
* 1 9046
+ 9051 5
= 1656 9052
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
imp 9050 9057
imp 9058 89
= 1826 631
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
imp 628 9064
imp 9065 89
imp 9059 9066
imp 622 9067
all 9068
all 9069
= 800 753
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
imp 751 9075
imp 9076 89
imp 9077 9012
imp 850 9078
imp 9070 9079
all 9080
all 9081
all 9082
* 183 1656
s 9084
= 7 9085
imp 9086 89
all 9087
imp 9088 89
* 1 9085
+ 9090 5
= 1704 9091
imp 9092 89
all 9093
imp 9094 89
imp 9095 89
imp 9089 9096
imp 9097 89
imp 9098 638
imp 622 9099
all 9100
all 9101
imp 857 9035
imp 850 9103
imp 9102 9104
all 9105
all 9106
all 9107
all 9108
= 1988 835
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
imp 832 9114
imp 9115 89
imp 9116 638
imp 622 9117
all 9118
all 9119
= 1656 631
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
imp 628 9125
imp 9126 89
imp 857 9127
imp 850 9128
imp 9120 9129
all 9130
all 9131
all 9132
all 9133
all 9134
spec 866 479 1737
spec 9135 142 9136
spec 9109 127 9137
spec 9083 17 9138
spec 9044 1115 9139
spec 9020 5 9140
spec 8992 1 9141
mp 8982 9142 1737
mp 7030 9143 1737
mp 280 9144 1737
mp 8609 8981 9145
mp 8891 1737 1737
intro 9147
intro 9148
mp 8906 9146 9149
intro 9150
dne 9151
mp 7032 9152 1737
mp 8835 8890 9153
intro 9154
mp 7033 1737 9155
spec 8876 1 8880
mp 8840 9157 8889
mp 8904 1737 1737
intro 9159
intro 9160
mp 8906 9146 9161
intro 9162
dne 9163
mp 7034 9164 1737
mp 8903 9158 9165
intro 9166
mp 7035 9156 9167
intro 9168
intro 9169
= 25 800
imp 9171 89
all 9172
imp 9173 89
imp 1450 3694
imp 136 9175
spec 225 5 1737
spec 9176 629 9177
= 775 6
imp 9179 89
all 9180
imp 9181 89
imp 9182 136
spec 382 5 1737
spec 9183 629 9184
mp 7030 9185 1737
mp 9174 9178 9186
mp 8820 9187 1737
mp 2504 9170 9188
mp 7038 1737 9189
intro 9190
imp 1748 1177
all 9192
* 294 142
s 9194
= 8836 9195
imp 9196 89
all 9197
imp 9198 89
* 1 9195
+ 9200 183
= 479 9201
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
imp 9199 9206
imp 9207 89
imp 9193 9208
imp 9193 89
= 184 9195
imp 9211 89
all 9212
imp 9213 89
+ 9200 17
= 479 9215
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
imp 9214 9220
imp 9221 89
imp 9210 9222
imp 9223 89
imp 9209 9224
imp 9225 89
subst 1237 5 629 1737 3301
imp 2332 290
imp 1748 9228
all 9229
* 2041 142
s 9231
= 295 9232
imp 9233 89
all 9234
imp 9235 89
* 1 9232
+ 9237 6
= 479 9238
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
imp 9236 9243
imp 9244 89
imp 9230 9245
imp 9230 89
= 7 9232
imp 9248 89
all 9249
imp 9250 89
+ 9237 5
= 479 9252
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 9251 9257
imp 9258 89
imp 9247 9259
imp 9260 89
imp 9246 9261
imp 9262 89
* 1848 127
s 9264
= 7 9265
imp 9266 89
all 9267
imp 9268 89
* 1 9265
+ 9270 5
= 142 9271
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
imp 9269 9276
imp 9277 89
= 4730 9265
imp 9279 89
all 9280
imp 9281 89
+ 9270 629
= 142 9283
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
imp 9282 9288
imp 9289 89
+ 1848 1
* 1740 142
s 9292
= 9291 9293
imp 9294 89
all 9295
imp 9296 89
* 1 9293
+ 9298 800
= 479 9299
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
imp 9297 9304
imp 9305 89
= 7 9293
imp 9307 89
all 9308
imp 9309 89
+ 9298 5
= 479 9311
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
imp 9310 9316
imp 9317 89
imp 9318 4763
imp 9306 9319
* 1827 479
s 9321
= 184 9322
imp 9323 89
all 9324
imp 9325 89
* 1 9322
+ 9327 17
= 281 9328
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
imp 9326 9333
imp 9334 89
= 7 9322
imp 9336 89
all 9337
imp 9338 89
+ 9327 5
= 281 9340
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
imp 9339 9345
imp 9346 89
imp 9347 119
imp 9335 9348
all 9349
= 184 8908
imp 9351 89
all 9352
imp 9353 89
+ 8913 17
= 629 9355
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
imp 9354 9360
imp 9361 89
imp 8921 119
imp 9362 9363
all 9364
all 9365
= 800 573
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
imp 571 9371
imp 9372 89
= 800 727
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
imp 726 9378
imp 9379 89
imp 9380 119
imp 9373 9381
all 9382
all 9383
all 9384
spec 740 127 1737
spec 9385 17 9386
spec 9366 629 9387
spec 9350 281 9388
spec 9320 1 9389
* 1848 479
s 9391
= 4730 9392
imp 9393 89
all 9394
imp 9395 89
* 1 9392
+ 9397 629
= 281 9398
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
imp 9396 9403
imp 9404 89
= 9291 1848
imp 9406 89
all 9407
imp 9408 89
+ 1740 1
= 9410 1740
imp 9411 89
all 9412
imp 9413 89
* 1740 281
s 9415
= 7 9416
imp 9417 89
all 9418
imp 9419 89
* 1 9416
+ 9421 5
= 629 9422
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
imp 9420 9427
imp 9428 89
imp 9429 9318
imp 9414 9430
spec 8879 629 1737
spec 9431 281 9432
spec 107 1115 1737
mp 9409 9433 9434
mp 9405 9435 1737
mp 9290 9390 9436
= 184 536
imp 9438 89
all 9439
imp 9440 89
* 1 536
+ 9442 17
= 479 9443
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
imp 9441 9448
imp 9449 89
subst 9450 5 629 1737 1737
mp 9278 9437 9451
subst 9263 281 1 9452 1737
subst 9226 629 5 9227 9453
mp 7038 1737 9454
intro 9455
mp 8820 9191 9456
intro 9457
dne 9458
intro 9459
intro 9460
gen 9461
gen 9462
mp 7042 1737 9463
mp 8584 9464 1737
intro 9465
mp 8587 8818 9466
intro 9467
mp 8590 8775 9468
intro 9469
mp 8773 8774 9470
intro 9471
intro 9472
mp 8711 1737 6921
mp 2241 1737 1737
intro 9475
dne 9476
intro 9477
mp 8724 9474 9478
intro 9479
mp 8727 9473 9480
intro 9481
mp 8613 1737 1737
intro 9483
intro 9484
mp 8615 1737 9485
intro 9486
dne 9487
mp 8613 9482 9488
intro 9489
mp 8584 1737 1737
intro 9491
intro 9492
mp 8615 1737 9493
intro 9494
dne 9495
mp 8584 9490 9496
intro 9497
mp 8616 9498 1737
mp 8710 1737 9499
intro 9500
gen 9501
mp 8618 1737 9502
intro 9503
dne 9504
mp 8685 1737 9505
intro 9506
gen 9507
mp 8621 8660 9508
intro 9509
dne 9510
intro 9511
mp 789 1737 1737
intro 9513
intro 9514
mp 885 1737 9515
intro 9516
dne 9517
mp 789 9512 9518
intro 9519
mp 883 1737 1737
intro 9521
intro 9522
mp 885 1737 9523
intro 9524
dne 9525
mp 883 9520 9526
intro 9527
mp 886 1737 1737
intro 9529
intro 9530
mp 888 1737 9531
intro 9532
dne 9533
mp 886 9528 9534
intro 9535
mp 888 1737 8292
intro 9537
dne 9538
mp 261 9536 9539
intro 9540
mp 889 9541 1737
mp 8596 1737 9542
intro 9543
gen 9544
mp 891 1737 9545
intro 9546
dne 9547
mp 7026 1737 9548
intro 9549
gen 9550
mp 894 1737 9551
intro 9552
dne 9553
intro 9554
intro 9555
gen 9556
gen 9557
gen 9558
mp 970 8571 9559
intro 9560
imp 8723 89
imp 7042 9562
imp 9563 89
imp 9564 89
imp 261 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
imp 8723 8614
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
all 9579
spec 8634 17 8659
= 4717 1766
imp 9582 89
all 9583
imp 9584 89
+ 1771 281
= 17 9586
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
imp 9585 9591
imp 9592 89
imp 9593 89
imp 1760 9594
imp 9595 89
imp 9596 89
imp 261 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
= 4730 1851
imp 9606 89
all 9607
imp 9608 89
+ 1856 629
= 17 9610
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
imp 9609 9615
imp 9616 89
imp 9617 89
imp 1847 9618
imp 9619 89
imp 9620 89
imp 261 9621
imp 9622 89
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
all 9627
imp 9628 89
= 127 9586
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
imp 9585 9634
imp 9635 89
imp 9636 89
imp 8757 9637
imp 9638 89
imp 9639 89
imp 8734 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
spec 9627 5 1737
spec 9643 1 1737
mp 8723 9464 1737
intro 9648
mp 9564 8818 9649
intro 9650
mp 9567 9647 9651
intro 9652
mp 9645 9646 9653
intro 9654
intro 9655
mp 8711 1737 9478
mp 8724 9657 6921
intro 9658
mp 8727 9656 9659
intro 9660
mp 9574 1737 9485
intro 9662
dne 9663
mp 8613 9661 9664
intro 9665
mp 8723 1737 1737
intro 9667
intro 9668
mp 9574 1737 9669
intro 9670
dne 9671
mp 8723 9666 9672
intro 9673
mp 9575 9674 1737
mp 9629 1737 9675
intro 9676
gen 9677
mp 9577 1737 9678
intro 9679
dne 9680
mp 9605 1737 9681
intro 9682
gen 9683
mp 9580 9581 9684
intro 9685
dne 9686
intro 9687
mp 789 9688 9518
intro 9689
mp 883 9690 9526
intro 9691
mp 886 9692 9534
intro 9693
mp 261 9694 9539
intro 9695
mp 889 9696 1737
mp 9573 1737 9697
intro 9698
gen 9699
mp 891 1737 9700
intro 9701
dne 9702
mp 7299 1737 9703
intro 9704
gen 9705
mp 894 1737 9706
intro 9707
dne 9708
intro 9709
intro 9710
gen 9711
gen 9712
gen 9713
mp 939 9561 9714
intro 9715
* 413 629
s 9717
= 7 9718
imp 9719 89
all 9720
imp 9721 89
* 1 9718
+ 9723 5
= 800 9724
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
imp 9722 9729
imp 9730 89
imp 9731 89
all 9732
imp 842 89
all 9734
imp 9735 89
= 1826 273
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
imp 271 9741
imp 9742 89
imp 9743 89
all 9744
imp 9745 89
all 9746
spec 450 281 1737
spec 9747 479 9748
spec 9736 5 9749
= 184 9718
imp 9751 89
all 9752
imp 9753 89
+ 9723 17
= 800 9755
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
imp 9754 9760
imp 9761 89
* 671 800
s 9763
= 7 9764
imp 9765 89
all 9766
imp 9767 89
* 1 9764
+ 9769 5
= 833 9770
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
imp 9768 9775
imp 9776 89
* 671 281
s 9778
= 184 9779
imp 9780 89
all 9781
imp 9782 89
* 1 9779
+ 9784 17
= 629 9785
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
imp 9783 9790
imp 9791 89
= 7 9779
imp 9793 89
all 9794
imp 9795 89
+ 9784 5
= 629 9797
imp 9798 89
all 9799
imp 9800 89
imp 9801 89
imp 9796 9802
imp 9803 89
imp 9804 119
imp 9792 9805
* 673 629
s 9807
= 184 9808
imp 9809 89
all 9810
imp 9811 89
* 1 9808
+ 9813 17
= 800 9814
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
imp 9812 9819
imp 9820 89
= 7 9808
imp 9822 89
all 9823
imp 9824 89
+ 9813 5
= 800 9826
imp 9827 89
all 9828
imp 9829 89
imp 9830 89
imp 9825 9831
imp 9832 89
imp 9833 119
imp 9821 9834
all 9835
* 413 800
s 9837
= 184 9838
imp 9839 89
all 9840
imp 9841 89
* 1 9838
+ 9843 17
= 833 9844
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
imp 9842 9849
imp 9850 89
= 7 9838
imp 9852 89
all 9853
imp 9854 89
+ 9843 5
= 833 9856
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
imp 9855 9861
imp 9862 89
imp 9863 119
imp 9851 9864
all 9865
all 9866
= 1826 573
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
imp 571 9872
imp 9873 89
= 1826 727
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
imp 726 9879
imp 9880 89
imp 9881 119
imp 9874 9882
all 9883
all 9884
all 9885
spec 740 479 1737
spec 9886 142 9887
spec 9867 17 9888
spec 9836 1 9889
spec 9806 5 9890
= 775 142
imp 9892 89
all 9893
imp 9894 89
= 672 479
imp 9896 89
all 9897
imp 9898 89
imp 9777 9804
imp 9899 9900
imp 793 9013
all 9902
spec 9903 17 1737
spec 9901 1 9904
mp 9895 9905 1737
mp 9731 9906 1737
mp 7926 9891 9907
mp 8137 9908 1737
subst 9777 1 5 9909 1737
mp 9762 1737 9910
intro 9911
gen 9912
mp 9733 9750 9913
intro 9914
dne 9915
intro 9916
intro 9917
intro 9918
gen 9919
gen 9920
gen 9921
gen 9922
gen 9923
gen 9924
gen 9925
mp 867 9716 9926
intro 9927
imp 478 398
imp 359 9929
all 9930
+ 479 17
+ 9932 1
= 9933 5
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
imp 9931 9938
imp 9939 89
imp 9940 89
imp 359 9941
imp 9942 89
imp 9943 89
all 9944
+ 281 127
+ 9946 1
= 9947 5
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
imp 401 9952
imp 9953 89
imp 9954 89
imp 359 9955
imp 9956 89
imp 9957 89
all 9958
imp 9959 89
spec 411 128 1737
spec 9960 5 9961
imp 842 280
imp 1022 9963
all 9964
all 9965
imp 9966 89
imp 1096 9967
imp 9968 89
imp 9969 89
all 9970
imp 9971 89
imp 9972 89
all 9973
imp 9974 89
imp 809 760
imp 793 9976
all 9977
all 9978
imp 9979 89
all 9980
= 8 479
imp 9982 89
all 9983
imp 9984 89
imp 9985 398
imp 359 9986
all 9987
imp 842 760
imp 1022 9989
all 9990
all 9991
imp 9992 89
all 9993
imp 9994 89
imp 4629 9995
imp 9988 9996
imp 359 9997
= 6054 5
imp 9999 89
all 10000
imp 10001 89
imp 9012 760
imp 622 10003
all 10004
all 10005
imp 10006 89
all 10007
imp 10008 89
imp 10002 10009
imp 401 10010
imp 359 10011
all 10012
= 1657 631
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
imp 628 10018
imp 10019 89
imp 10020 760
imp 622 10021
all 10022
all 10023
imp 10024 89
all 10025
imp 10026 89
imp 8008 10027
imp 401 10028
imp 359 10029
all 10030
all 10031
spec 773 142 1737
spec 10032 127 10033
spec 10013 17 10034
spec 9998 1 10035
mp 359 10036 1737
mp 9931 10037 1737
= 4620 9932
imp 10039 89
all 10040
imp 10041 89
= 4625 9946
imp 10043 89
all 10044
imp 10045 89
imp 9951 4629
imp 10046 10047
= 6054 17
imp 10049 89
all 10050
imp 10051 89
imp 123 10002
imp 10052 10053
all 10054
spec 140 142 1737
spec 10055 6201 10056
spec 10048 1 10057
= 6201 6201
spec 10040 5 1737
refl 6201
law 10061
mp 10059 10060 10062
intro 10063
mp 10042 10058 10064
mp 9937 10065 1737
mp 6426 10038 10066
= 1895 2509
imp 10068 89
all 10069
imp 10070 89
+ 2514 479
= 17 10072
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
imp 10071 10077
imp 10078 89
imp 9012 280
imp 2504 10080
all 10081
all 10082
imp 10083 89
imp 10079 10084
imp 10085 89
imp 10086 89
all 10087
imp 10088 89
imp 10089 89
all 10090
imp 10091 89
* 673 127
s 10093
= 672 10094
imp 10095 89
all 10096
imp 10097 89
* 1 10094
+ 10099 142
= 5 10100
imp 10101 89
all 10102
imp 10103 89
imp 10104 89
imp 10098 10105
imp 10106 89
= 142 8602
imp 10108 89
all 10109
imp 10110 89
imp 10111 89
imp 8600 10112
imp 10113 89
= 127 8602
imp 10115 89
all 10116
imp 10117 89
imp 10118 89
imp 8600 10119
imp 10120 89
imp 10114 10121
imp 1022 10122
all 10123
all 10124
imp 10125 89
imp 10107 10126
imp 10127 89
imp 10128 89
all 10129
imp 9985 289
imp 359 10131
all 10132
imp 4633 608
imp 359 10134
all 10135
* 899 142
s 10137
= 184 10138
imp 10139 89
all 10140
imp 10141 89
* 1 10138
+ 10143 17
= 5 10144
imp 10145 89
all 10146
imp 10147 89
imp 10148 89
imp 10142 10149
imp 10150 89
= 479 631
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
imp 628 10156
imp 10157 89
imp 10158 645
imp 2504 10159
all 10160
all 10161
imp 10162 89
imp 10151 10163
imp 10164 89
imp 10165 89
all 10166
imp 10167 89
imp 394 10168
imp 10136 10169
imp 604 10170
imp 394 483
imp 359 10172
all 10173
= 5 8130
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
imp 8129 10179
imp 10180 89
= 281 802
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
imp 799 10186
imp 10187 89
= 127 802
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
imp 799 10193
imp 10194 89
imp 10188 10195
imp 622 10196
all 10197
all 10198
imp 10199 89
imp 10181 10200
imp 10201 89
imp 10202 89
all 10203
imp 10204 89
imp 478 10205
imp 10174 10206
imp 474 10207
all 10208
spec 661 1 1737
spec 660 5 10210
spec 10209 127 10211
spec 10171 17 10212
mp 355 10213 1737
mp 10133 10214 1737
= 9947 17
imp 10216 89
all 10217
imp 10218 89
= 128 9946
imp 10220 89
all 10221
imp 10222 89
+ 629 142
= 143 10224
imp 10225 89
all 10226
imp 10227 89
+ 10224 1
= 10229 5
imp 10230 89
all 10231
imp 10232 89
imp 10233 745
imp 10228 10234
imp 123 6426
imp 6354 10236
all 10237
spec 140 17 1737
spec 10238 9932 10239
spec 10235 5 10240
+ 17 479
= 10242 9932
spec 10221 479 1737
spec 5854 479 5855
mp 10243 10244 10245
intro 10246
mp 10223 10241 10247
mp 10219 10248 1737
mp 132 10215 10249
= 4717 1676
imp 10251 89
all 10252
imp 10253 89
+ 1681 281
= 17 10255
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
imp 10254 10260
imp 10261 89
imp 9035 280
imp 1655 10263
all 10264
all 10265
imp 10266 89
imp 10262 10267
imp 10268 89
imp 10269 89
all 10270
imp 10271 89
imp 10272 89
all 10273
imp 10274 89
spec 10273 1 1737
imp 842 10121
imp 1022 10277
all 10278
all 10279
imp 10280 89
imp 10107 10281
imp 10282 89
spec 10087 17 1737
mp 10107 1737 1737
= 479 8914
imp 10286 89
all 10287
imp 10288 89
imp 10289 89
imp 8912 10290
imp 10291 89
= 142 8914
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
imp 8912 10297
imp 10298 89
imp 10292 10299
imp 4412 10300
= 479 802
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
imp 799 10306
imp 10307 89
imp 10188 10308
imp 1655 10309
all 10310
spec 10311 5 1737
spec 10301 1 10312
mp 1022 10313 1737
* 413 833
s 10315
= 7 10316
imp 10317 89
all 10318
imp 10319 89
* 1 10316
+ 10321 5
= 1826 10322
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
imp 10320 10327
imp 10328 89
imp 10329 10292
imp 4412 10330
imp 9035 10188
imp 1655 10332
all 10333
spec 10334 5 1737
spec 10331 1 10335
mp 1022 10336 1737
mp 842 10337 1737
mp 10114 10314 10338
intro 10339
intro 10340
gen 10341
gen 10342
mp 10280 10285 10343
intro 10344
mp 10283 10284 10345
intro 10346
mp 10089 10276 10347
intro 10348
intro 10349
mp 10125 1737 1737
intro 10351
intro 10352
mp 10127 1737 10353
intro 10354
dne 10355
mp 10125 10350 10356
intro 10357
intro 10285
intro 10359
mp 10127 1737 10360
intro 10361
dne 10362
mp 10107 10358 10363
intro 10364
mp 10128 10365 1737
mp 10275 1737 10366
intro 10367
gen 10368
mp 10130 10250 10369
intro 10370
dne 10371
mp 10092 1737 10372
intro 10373
gen 10374
mp 9981 10067 10375
intro 10376
dne 10377
intro 10378
mp 9937 1737 1737
intro 10380
intro 10381
mp 9939 1737 10382
intro 10383
dne 10384
mp 9937 10379 10385
intro 10386
mp 9931 1737 1737
intro 10388
intro 10389
mp 9939 1737 10390
intro 10391
dne 10392
mp 9931 10387 10393
intro 10394
mp 9940 1737 1737
intro 10396
intro 10397
mp 9942 1737 10398
intro 10399
dne 10400
mp 9940 10395 10401
intro 10402
mp 359 1737 1737
intro 10404
intro 10405
mp 9942 1737 10406
intro 10407
dne 10408
mp 359 10403 10409
intro 10410
mp 9943 10411 1737
mp 9975 1737 10412
intro 10413
gen 10414
mp 9945 9962 10415
intro 10416
dne 10417
gen 10418
gen 10419
gen 10420
gen 10421
mp 826 9928 10422
intro 10423
imp 809 10121
imp 1492 10425
all 10426
all 10427
imp 10428 89
all 10429
imp 10430 89
imp 394 10431
all 10432
spec 10432 5 1737
mp 3559 10434 3585
intro 10435
= 184 671
imp 10437 89
all 10438
imp 10439 89
imp 10440 10425
all 10441
all 10442
imp 10443 89
all 10444
imp 10445 89
imp 534 10446
imp 10432 10447
all 10448
= 2 17
imp 10450 89
all 10451
imp 10452 89
imp 265 761
all 10454
all 10455
imp 10456 89
all 10457
imp 10458 89
imp 10453 10459
ind 10432
= 0 273
imp 10462 89
all 10463
imp 10464 89
imp 10465 89
imp 271 10466
imp 10467 89
imp 8609 10468
imp 265 10469
all 10470
all 10471
spec 10457 0 1737
= 184 17
imp 10474 89
all 10475
imp 10476 89
spec 196 5 1737
= 775 0
imp 10479 89
all 10480
imp 10481 89
imp 112 3694
imp 10482 10483
spec 8017 0 8018
spec 10484 5 10485
mp 265 10486 1737
spec 112 5 1737
mp 10453 10487 10488
mp 10477 10478 10489
intro 10490
dne 10491
intro 10492
intro 10493
gen 10494
gen 10495
mp 10472 10473 10496
intro 10497
intro 10498
mp 10460 10461 10499
mp 394 1737 1737
= 184 673
imp 10502 89
all 10503
imp 10504 89
imp 842 645
imp 10505 10506
all 10507
all 10508
imp 10509 89
all 10510
imp 10511 89
imp 8921 89
all 10513
imp 809 89
all 10515
imp 10516 89
= 833 273
imp 10518 89
all 10519
imp 10520 89
imp 10521 89
imp 271 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
all 10527
spec 450 479 1737
spec 10528 142 10529
spec 10517 5 10530
imp 9012 10195
imp 903 10532
all 10533
all 10534
imp 10535 89
all 10536
imp 10537 89
* 671 479
s 10539
= 184 10540
imp 10541 89
all 10542
imp 10543 89
* 1 10540
+ 10545 17
= 5 10546
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
imp 10544 10551
imp 10552 89
imp 10308 10195
imp 793 10554
all 10555
all 10556
imp 10557 89
imp 10553 10558
imp 10559 89
imp 10560 89
all 10561
imp 9985 285
imp 359 10563
all 10564
* 673 281
s 10566
= 184 10567
imp 10568 89
all 10569
imp 10570 89
* 1 10567
+ 10572 17
= 5 10573
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
imp 10571 10578
imp 10579 89
= 281 835
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
imp 832 10585
imp 10586 89
= 127 835
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
imp 832 10592
imp 10593 89
imp 10587 10594
imp 1022 10595
all 10596
all 10597
imp 10598 89
imp 10580 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 9985 10604
imp 10565 10605
imp 3755 10606
imp 394 979
imp 359 10608
all 10609
= 5 9755
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
imp 9754 10615
imp 10616 89
= 629 9005
imp 10618 89
all 10619
imp 10620 89
imp 10621 89
imp 9003 10622
imp 10623 89
= 127 9005
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
imp 9003 10629
imp 10630 89
imp 10624 10631
imp 622 10632
all 10633
all 10634
imp 10635 89
imp 10617 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
imp 4633 10641
imp 10610 10642
imp 3784 10643
all 10644
= 800 631
imp 10646 89
all 10647
imp 10648 89
imp 10649 89
imp 628 10650
imp 10651 89
imp 10652 645
imp 622 10653
all 10654
all 10655
imp 10656 89
imp 618 10657
imp 10658 89
imp 10659 89
all 10660
imp 10661 89
imp 394 10662
imp 611 10663
imp 604 10664
all 10665
all 10666
spec 661 5 1737
spec 10667 127 10668
spec 10645 17 10669
spec 10607 1 10670
mp 474 10671 1737
= 8 629
imp 10673 89
all 10674
imp 10675 89
imp 10676 285
imp 359 10677
spec 10678 1 1737
mp 359 10679 1737
= 143 281
imp 10681 89
all 10682
imp 10683 89
imp 6426 123
imp 3665 10685
spec 140 1 1737
spec 139 127 10687
spec 10686 479 10688
mp 478 10689 1737
mp 10684 10690 1737
mp 4633 10680 10691
intro 10692
intro 10693
gen 10694
mp 486 10672 10695
= 6054 142
imp 10697 89
all 10698
imp 10699 89
imp 8008 123
imp 9174 10701
spec 139 281 10687
spec 10702 127 10703
* 671 629
s 10705
= 7 10706
imp 10707 89
all 10708
imp 10709 89
* 1 10706
+ 10711 5
= 800 10712
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
imp 10710 10717
imp 10718 89
= 8 800
imp 10720 89
all 10721
imp 10722 89
imp 10719 10723
= 8 833
imp 10725 89
all 10726
imp 10727 89
imp 842 10728
all 10729
= 8 1826
imp 10731 89
all 10732
imp 10733 89
imp 9743 10734
all 10735
all 10736
spec 666 281 1737
spec 10737 479 10738
spec 10730 17 10739
spec 10724 1 10740
mp 8921 10741 1737
mp 10676 10704 10742
mp 10700 10743 1737
mp 478 10696 10744
imp 9035 10594
imp 1119 10746
all 10747
all 10748
imp 10749 89
all 10750
imp 10751 89
spec 10750 1 1737
= 5 479
imp 10754 89
= 775 629
imp 10756 89
all 10757
imp 10758 89
= 281 9856
imp 10760 89
all 10761
imp 10762 89
imp 10763 89
imp 9855 10764
imp 10765 89
= 142 9856
imp 10767 89
all 10768
imp 10769 89
imp 10770 89
imp 9855 10771
imp 10772 89
imp 10766 10773
imp 10759 10774
= 479 9005
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
imp 9003 10780
imp 10781 89
imp 10624 10782
imp 2504 10783
all 10784
spec 10785 5 1737
spec 10775 1 10786
mp 793 10787 1737
* 413 1826
s 10789
= 7 10790
imp 10791 89
all 10792
imp 10793 89
* 1 10790
+ 10795 5
= 1657 10796
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
imp 10794 10801
imp 10802 89
imp 10803 10766
imp 10759 10804
imp 9059 10624
imp 2504 10806
all 10807
spec 10808 5 1737
spec 10805 1 10809
mp 793 10810 1737
mp 9012 10811 1737
mp 10308 10788 10812
intro 10813
spec 9176 479 9177
spec 9183 479 9184
mp 903 10816 1737
mp 3670 10815 10817
mp 10755 10818 1737
mp 793 10814 10819
mp 10195 1737 10820
intro 10821
* 6 800
s 10823
= 184 10824
imp 10825 89
all 10826
imp 10827 89
* 1 10824
+ 10829 17
= 142 10830
imp 10831 89
all 10832
imp 10833 89
imp 10834 89
imp 10828 10835
imp 10836 89
subst 1237 5 479 1737 3301
* 899 833
s 10839
= 7 10840
imp 10841 89
all 10842
imp 10843 89
* 1 10840
+ 10845 5
= 1826 10846
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
imp 10844 10851
imp 10852 89
* 1115 800
s 10854
= 7 10855
imp 10856 89
all 10857
imp 10858 89
* 1 10855
+ 10860 5
= 142 10861
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
imp 10859 10866
imp 10867 89
= 672 10840
imp 10869 89
all 10870
imp 10871 89
+ 10845 142
= 1826 10873
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
imp 10872 10878
imp 10879 89
* 1115 1826
s 10881
= 1895 10882
imp 10883 89
all 10884
imp 10885 89
* 1 10882
+ 10887 479
= 1657 10888
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
imp 10886 10893
imp 10894 89
= 7 10882
imp 10896 89
all 10897
imp 10898 89
+ 10887 5
= 1657 10900
imp 10901 89
all 10902
imp 10903 89
imp 10904 89
imp 10899 10905
imp 10906 89
imp 10907 6447
imp 10895 10908
* 1848 1657
s 10910
= 184 10911
imp 10912 89
all 10913
imp 10914 89
* 1 10911
+ 10916 17
= 1656 10917
imp 10918 89
all 10919
imp 10920 89
imp 10921 89
imp 10915 10922
imp 10923 89
= 7 10911
imp 10925 89
all 10926
imp 10927 89
+ 10916 5
= 1656 10929
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
imp 10928 10934
imp 10935 89
imp 10936 119
imp 10924 10937
all 10938
* 413 1656
s 10940
= 184 10941
imp 10942 89
all 10943
imp 10944 89
* 1 10941
+ 10946 17
= 1704 10947
imp 10948 89
all 10949
imp 10950 89
imp 10951 89
imp 10945 10952
imp 10953 89
= 7 10941
imp 10955 89
all 10956
imp 10957 89
+ 10946 5
= 1704 10959
imp 10960 89
all 10961
imp 10962 89
imp 10963 89
imp 10958 10964
imp 10965 89
imp 10966 119
imp 10954 10967
all 10968
all 10969
= 1988 573
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
imp 571 10975
imp 10976 89
= 1988 727
imp 10978 89
all 10979
imp 10980 89
imp 10981 89
imp 726 10982
imp 10983 89
imp 10984 119
imp 10977 10985
all 10986
all 10987
all 10988
spec 740 833 1737
spec 10989 800 10990
spec 10970 479 10991
spec 10939 127 10992
spec 10909 1 10993
mp 10880 10994 1737
mp 10853 10995 1737
subst 10868 127 1 10996 1737
intro 10997
* 6 1826
s 10999
= 184 11000
imp 11001 89
all 11002
imp 11003 89
* 1 11000
+ 11005 17
= 1657 11006
imp 11007 89
all 11008
imp 11009 89
imp 11010 89
imp 11004 11011
imp 11012 89
refl 479
law 11014
subst 4198 479 5 10838 11015
subst 11013 5 479 11016 1737
mp 10853 10998 11017
subst 10837 479 5 10838 11018
mp 10195 1737 11019
intro 11020
mp 10755 10822 11021
intro 11022
dne 11023
intro 11024
intro 11025
gen 11026
gen 11027
mp 10535 10753 11028
intro 11029
intro 11030
mp 10557 1737 1737
intro 11032
intro 11033
mp 10559 1737 11034
intro 11035
dne 11036
mp 10557 11031 11037
intro 11038
mp 10553 1737 1737
intro 11040
intro 11041
mp 10559 1737 11042
intro 11043
dne 11044
mp 10553 11039 11045
intro 11046
mp 10560 11047 1737
mp 10752 1737 11048
intro 11049
gen 11050
mp 10562 10745 11051
intro 11052
dne 11053
mp 10538 1737 11054
intro 11055
gen 11056
mp 10514 10531 11057
intro 11058
dne 11059
mp 10512 1737 11060
intro 11061
gen 11062
mp 10430 10501 11063
intro 11064
dne 11065
intro 11066
= 25 183
imp 11068 89
all 11069
imp 11070 89
imp 201 123
imp 11071 11072
spec 139 208 10687
spec 11073 17 11074
spec 117 1 1737
mp 117 11075 11076
mp 534 11077 1737
mp 394 11067 11078
intro 11079
intro 11080
gen 11081
mp 10449 10500 11082
mp 10433 10436 11083
intro 11084
intro 11085
intro 11086
gen 11087
gen 11088
gen 11089
gen 11090
mp 774 10424 11091
intro 11092
+ 581 5
= 11094 479
imp 11095 89
all 11096
imp 11097 89
imp 11098 89
imp 726 11099
imp 11100 89
+ 581 17
= 11102 479
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
imp 571 11107
imp 11108 89
= 775 10540
imp 11110 89
all 11111
imp 11112 89
* 10540 1
+ 11114 127
= 11115 281
imp 11116 89
all 11117
imp 11118 89
imp 11119 89
imp 11113 11120
imp 11121 89
= 7 10540
imp 11123 89
all 11124
imp 11125 89
+ 11114 5
= 11127 281
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
imp 11126 11132
imp 11133 89
imp 11134 1449
imp 11122 11135
* 10567 1
+ 11137 17
= 11138 629
imp 11139 89
all 11140
imp 11141 89
imp 11142 89
imp 10571 11143
imp 11144 89
= 7 10567
imp 11146 89
all 11147
imp 11148 89
+ 11137 5
= 11150 629
imp 11151 89
all 11152
imp 11153 89
imp 11154 89
imp 11149 11155
imp 11156 89
imp 11157 119
imp 11145 11158
all 11159
= 697 800
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
imp 696 11165
imp 11166 89
= 419 800
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
imp 417 11172
imp 11173 89
imp 11174 119
imp 11167 11175
all 11176
all 11177
spec 716 142 1737
spec 11178 266 11179
spec 11160 5 11180
spec 11136 1 11181
+ 10545 5
= 281 11183
imp 11184 89
all 11185
imp 11186 89
imp 11187 89
imp 11126 11188
imp 11189 89
imp 11190 11134
* 624 1
+ 11192 5
= 11193 629
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
imp 628 11198
imp 11199 89
imp 638 11200
all 11201
= 800 273
imp 11203 89
all 11204
imp 11205 89
imp 11206 89
imp 271 11207
imp 11208 89
= 433 800
imp 11210 89
all 11211
imp 11212 89
imp 11213 89
imp 271 11214
imp 11215 89
imp 11209 11216
all 11217
all 11218
spec 721 142 1737
spec 11219 127 11220
spec 11202 17 11221
spec 11191 5 11222
mp 580 11223 1737
mp 11109 11182 11224
spec 11191 1 11222
mp 734 11226 1737
mp 11101 11225 11227
intro 11228
intro 11229
gen 11230
gen 11231
gen 11232
gen 11233
gen 11234
mp 741 11093 11235
intro 11236
mp 271 1737 1737
intro 11238
intro 11239
mp 279 1737 11240
intro 11241
dne 11242
mp 271 1737 11243
mp 277 1737 1737
intro 11245
intro 11246
mp 279 1737 11247
intro 11248
dne 11249
spec 11104 1 1737
* 539 5
+ 11252 17
= 11253 1
subst 4171 142 273 1737 4766
= 11253 42
= 581 572
spec 66 267 1737
spec 11257 1 11258
refl 433
law 11260
subst 11256 432 272 11259 11261
subst 11254 273 142 11255 11262
mp 434 11251 11263
intro 11264
mp 11106 1737 11265
intro 11266
gen 11267
mp 276 11250 11268
intro 11269
dne 11270
mp 437 11244 11271
intro 11272
intro 11273
gen 11274
gen 11275
gen 11276
gen 11277
mp 722 11237 11278
intro 11279
imp 683 89
all 11281
+ 678 17
= 679 11283
= 4752 5853
= 142 127
imp 11285 11286
spec 4758 17 4759
spec 11287 678 11288
+ 7750 142
= 11290 1
= 281 1
* 673 1
+ 11293 127
+ 7750 127
= 11294 11295
imp 394 1449
imp 136 11297
spec 229 5 1737
spec 11298 1 11299
= 775 673
imp 11301 89
all 11302
imp 11303 89
= 672 899
imp 11305 89
all 11306
imp 11307 89
+ 1039 127
= 11309 281
+ 11293 142
= 11311 281
imp 11312 219
imp 11310 11313
imp 11308 11314
= 1895 1115
imp 11316 89
all 11317
imp 11318 89
+ 2508 142
= 11320 629
* 899 1
+ 11322 479
= 11323 629
imp 11324 219
imp 11321 11325
imp 11319 11326
all 11327
= 4717 1848
imp 11329 89
all 11330
imp 11331 89
+ 1675 479
= 11333 800
* 1115 1
+ 11335 17
= 11336 800
imp 11337 219
imp 11334 11338
imp 11332 11339
all 11340
all 11341
= 672 1740
imp 11343 89
all 11344
imp 11345 89
+ 1927 127
= 11347 833
* 1848 1
+ 11349 17
= 11350 833
imp 11351 219
imp 11348 11352
imp 11346 11353
all 11354
all 11355
all 11356
all 4685
spec 691 479 1737
spec 11358 142 11359
spec 11357 17 11360
spec 11342 127 11361
spec 11328 1 11362
spec 11315 5 11363
mp 11304 11364 1737
mp 683 11365 1737
mp 680 11366 1737
mp 123 11300 11367
= 1895 899
imp 11369 89
all 11370
imp 11371 89
= 11290 281
= 11294 281
imp 11374 394
imp 11373 11375
imp 11372 11376
= 4717 1115
imp 11378 89
all 11379
imp 11380 89
+ 2508 479
= 11382 629
+ 11322 142
= 11384 629
imp 11385 219
imp 11383 11386
imp 11381 11387
all 11388
= 4730 1848
imp 11390 89
all 11391
imp 11392 89
+ 1675 281
= 11394 800
imp 11395 11338
imp 11393 11396
all 11397
all 11398
spec 11357 127 11360
spec 11399 17 11400
spec 11389 5 11401
spec 11377 1 11402
mp 677 11403 1737
mp 680 11404 1737
mp 683 11405 1737
mp 219 11368 11406
subst 1237 5 1 11407 3301
subst 1153 1 5 11408 4930
refl 11283
law 11410
subst 11296 5 1 11409 11411
= 1 11309
refl 682
law 11414
subst 11413 682 479 1737 11415
subst 11292 682 11283 11412 11416
subst 11291 479 11283 11417 1737
mp 11284 11289 11418
mp 7535 1737 11419
intro 11420
gen 11421
mp 11282 1737 11422
intro 11423
dne 11424
mp 37 1737 11425
intro 11426
gen 11427
mp 700 1737 11428
intro 11429
dne 11430
intro 11431
mp 708 1737 1737
intro 11433
intro 11434
mp 710 1737 11435
intro 11436
dne 11437
mp 708 11432 11438
intro 11439
mp 417 1737 1737
intro 11441
intro 11442
mp 710 1737 11443
intro 11444
dne 11445
mp 417 11440 11446
intro 11447
mp 711 11448 1737
intro 11449
mp 701 1737 1737
intro 11451
intro 11452
mp 703 1737 11453
intro 11454
dne 11455
mp 701 11450 11456
intro 11457
intro 6869
intro 11459
mp 703 1737 11460
intro 11461
dne 11462
mp 696 11458 11463
intro 11464
mp 704 11465 1737
intro 11466
intro 11467
gen 11468
gen 11469
gen 11470
gen 11471
mp 717 11280 11472
intro 11473
s 11290
+ 11475 1
= 11476 11290
imp 11477 89
all 11478
imp 11479 89
spec 196 679 1737
+ 11309 1
= 11482 11290
imp 11483 89
all 11484
imp 11485 89
= 11476 11309
imp 11487 89
all 11488
imp 11489 89
+ 8191 479
s 11491
+ 11492 1
* 899 17
+ 11494 142
= 11493 11495
imp 11496 89
all 11497
imp 11498 89
+ 11495 1
= 11500 5
imp 11501 89
all 11502
imp 11503 89
= 11493 5
imp 11505 89
all 11506
imp 11507 89
imp 11504 11508
imp 11499 11509
* 1115 142
+ 11511 281
s 11512
+ 11513 1
= 11514 17
imp 11515 89
all 11516
imp 11517 89
= 11514 5
imp 11519 89
all 11520
imp 11521 89
imp 123 11522
imp 11518 11523
all 11524
s 679
spec 140 11526 1737
spec 11525 682 11527
spec 11510 679 11528
+ 7750 673
+ 11530 1
= 11531 11309
imp 11532 89
all 11533
imp 11534 89
= 11476 11530
imp 11536 89
all 11537
imp 11538 89
+ 8191 899
= 11493 11540
imp 11541 89
all 11542
imp 11543 89
+ 11540 1
= 11545 5
imp 11546 89
all 11547
imp 11548 89
imp 11549 11508
imp 11544 11550
+ 678 671
spec 11525 11552 11527
spec 11551 682 11553
+ 7750 671
+ 11555 1
= 11556 11530
imp 11557 89
all 11558
imp 11559 89
= 11476 11555
imp 11561 89
all 11562
imp 11563 89
+ 8191 673
= 11493 11565
imp 11566 89
all 11567
imp 11568 89
+ 11565 1
= 11570 5
imp 11571 89
all 11572
imp 11573 89
imp 11574 11508
imp 11569 11575
+ 678 413
spec 11525 11577 11527
spec 11576 11552 11578
= 11526 11577
= 11475 1
imp 11581 11508
spec 125 11526 1737
spec 11582 11577 11583
= 1 11555
addS 678 127
law 11586
refl 11577
law 11588
subst 11585 11577 11526 11587 11589
mp 11580 11584 11590
mp 11564 11579 11591
+ 7750 1
= 11593 7750
imp 11594 89
all 11595
imp 11596 89
+ 8191 1
= 11598 8191
imp 11599 89
all 11600
imp 11601 89
+ 8191 5
= 11570 11603
imp 11604 89
all 11605
imp 11606 89
imp 4822 11607
imp 11602 11608
+ 11511 1
= 11610 11511
imp 11611 89
all 11612
imp 11613 89
+ 11511 17
+ 11615 1
+ 11511 5
= 11616 11617
imp 11618 89
all 11619
imp 11620 89
imp 123 11621
imp 11614 11622
all 11623
+ 9391 1
= 11625 127
imp 11626 89
all 11627
imp 11628 89
+ 9391 17
+ 11630 1
= 11631 150
imp 11632 89
all 11633
imp 11634 89
imp 123 11635
imp 11629 11636
all 11637
all 11638
spec 159 678 1737
spec 11639 678 11640
spec 11624 413 11641
spec 11609 671 11642
spec 107 678 1737
mp 11597 11643 11644
mp 677 11645 1737
mp 11560 11592 11646
mp 11539 11554 11647
+ 1039 1
= 11649 11309
imp 11650 89
all 11651
imp 11652 89
= 11531 1039
imp 11654 89
all 11655
imp 11656 89
= 11545 11494
imp 11658 89
all 11659
imp 11660 89
+ 11494 1
= 11662 5
imp 11663 89
all 11664
imp 11665 89
imp 11666 11549
imp 11661 11667
+ 11511 1115
+ 11669 1
= 11670 17
imp 11671 89
all 11672
imp 11673 89
= 11670 5
imp 11675 89
all 11676
imp 11677 89
imp 123 11678
imp 11674 11679
all 11680
spec 140 11552 1737
spec 11681 681 11682
spec 11668 682 11683
* 673 183
+ 11685 1
= 11686 1039
imp 11687 89
all 11688
imp 11689 89
= 11531 11685
imp 11691 89
all 11692
imp 11693 89
* 899 413
= 11545 11695
imp 11696 89
all 11697
imp 11698 89
+ 11695 1
= 11700 5
imp 11701 89
all 11702
imp 11703 89
imp 11704 11549
imp 11699 11705
* 671 6
spec 11681 11707 11682
spec 11706 681 11708
= 11552 11707
= 11530 1
imp 11711 11549
spec 125 11552 1737
spec 11712 11707 11713
= 1 11685
mulS 671 5
law 11716
refl 11707
law 11718
subst 11715 11707 11552 11717 11719
mp 11710 11714 11720
mp 11694 11709 11721
= 11700 2508
imp 11723 89
all 11724
imp 11725 89
imp 3694 11726
imp 8190 11727
= 4730 1115
imp 11729 89
all 11730
imp 11731 89
* 1115 17
+ 11733 1
= 11734 1675
imp 11735 89
all 11736
imp 11737 89
imp 123 11738
imp 11732 11739
all 11740
= 9291 127
imp 11742 89
all 11743
imp 11744 89
* 1848 17
+ 11746 1
= 11747 163
imp 11748 89
all 11749
imp 11750 89
imp 123 11751
imp 11745 11752
all 11753
all 11754
spec 172 671 1737
spec 11755 671 11756
spec 11741 6 11757
spec 11728 1 11758
mp 8186 11759 8229
mp 201 11760 1737
mp 11690 11722 11761
mp 11657 11684 11762
= 682 682
spec 11651 17 1737
mp 11764 11765 11415
intro 11766
mp 11653 11763 11767
mp 11535 11648 11768
mp 11490 11529 11769
= 682 679
= 11309 1
imp 11772 11504
spec 125 682 1737
spec 11773 679 11774
= 1 11290
refl 679
law 11777
subst 11776 679 479 1737 11778
subst 11772 479 679 11779 1737
mp 11771 11775 11780
mp 11486 11770 11781
mp 11480 11481 11782
intro 11783
imp 219 89
spec 669 1 1737
spec 668 5 11786
mp 11785 11787 1737
mp 201 11784 11788
intro 11789
dne 11790
intro 11791
intro 11792
intro 11793
gen 11794
gen 11795
gen 11796
gen 11797
gen 11798
gen 11799
mp 692 11474 11800
intro 11801
imp 1153 89
spec 225 1 1737
spec 224 5 11804
mp 219 11805 6578
imp 1449 136
spec 125 5 1737
spec 11807 1 11808
subst 1153 1 5 1737 4930
mp 119 11809 11810
mp 123 1737 11811
intro 11812
mp 11803 11806 11813
intro 11814
gen 11815
gen 11816
mp 670 11802 11817
intro 11818
+ 5 272
= 11820 142
spec 3663 272 1737
* 5 539
+ 17 11823
= 11824 1
spec 2416 272 2417
subst 11825 273 142 11255 11826
mp 11821 11822 11827
intro 11828
mp 3665 1737 11829
intro 11830
gen 11831
mp 276 11250 11832
intro 11833
dne 11834
intro 11835
gen 11836
gen 11837
gen 11838
gen 11839
mp 667 11819 11840
intro 11841
s 4709
* 11843 1
* 10540 17
s 11845
= 11844 11846
imp 11847 89
all 11848
imp 11849 89
imp 1401 11850
all 11851
imp 11852 89
all 11853
imp 219 483
imp 359 11855
all 11856
* 6 281
s 11858
* 11859 1
* 8908 17
s 11861
= 11860 11862
imp 11863 89
all 11864
imp 11865 89
imp 534 11866
all 11867
imp 11868 89
all 11869
imp 11870 89
imp 11857 11871
imp 474 11872
spec 553 17 1737
spec 11873 5 11874
mp 604 11875 1737
mp 611 11876 1737
+ 10545 127
= 5 11878
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
imp 11113 11883
imp 11884 89
imp 809 10195
imp 793 11886
all 11887
all 11888
imp 11889 89
imp 11885 11890
imp 11891 89
imp 11892 89
all 11893
imp 11894 89
s 11252
* 538 479
+ 11897 17
* 11896 11898
+ 479 11899
= 11900 573
imp 11901 89
all 11902
imp 11903 89
imp 11904 89
imp 571 11905
imp 11906 89
* 10567 127
s 11908
* 10566 629
+ 11910 142
* 11909 11911
+ 629 11912
= 11913 631
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
imp 628 11918
imp 11919 89
imp 638 11920
imp 622 11921
all 11922
all 11923
imp 11924 89
imp 11907 11925
imp 11926 89
s 432
* 266 142
+ 11929 5
* 11928 11930
+ 142 11931
spec 11893 11932 1737
= 25 538
imp 11934 89
all 11935
imp 11936 89
imp 136 9182
spec 190 5 1737
spec 11938 266 11939
= 143 538
imp 11941 89
all 11942
imp 11943 89
imp 6426 136
imp 4619 11945
= 143 17
imp 11947 89
all 11948
imp 11949 89
imp 123 745
imp 11950 11951
all 11952
spec 140 5 1737
spec 11953 127 11954
spec 11946 266 11955
mp 3579 11956 1737
+ 8796 1
= 11958 538
imp 11959 89
all 11960
imp 11961 89
= 143 8796
imp 11963 89
all 11964
imp 11965 89
* 51 479
= 4620 11967
imp 11968 89
all 11969
imp 11970 89
+ 11967 1
= 11972 5
imp 11973 89
all 11974
imp 11975 89
imp 11976 6426
imp 11971 11977
= 4625 17
imp 11979 89
all 11980
imp 11981 89
imp 123 4629
imp 11982 11983
all 11984
spec 140 127 1737
spec 11985 8343 11986
spec 11978 266 11987
= 127 8343
spec 6448 8343 6449
= 1 8796
spec 56 127 1737
refl 8343
law 11993
subst 11991 8343 127 11992 11994
mp 11989 11990 11995
mp 11966 11988 11996
= 143 142
imp 11998 89
all 11999
imp 12000 89
= 11972 678
imp 12002 89
all 12003
imp 12004 89
imp 6426 12005
imp 4571 12006
= 246 673
imp 12008 89
all 12009
imp 12010 89
+ 7852 1
= 12012 1039
imp 12013 89
all 12014
imp 12015 89
imp 123 12016
imp 12011 12017
all 12018
= 12012 163
imp 12020 89
all 12021
imp 12022 89
imp 123 12023
imp 604 12024
all 12025
all 12026
spec 172 51 1737
spec 12027 183 12028
spec 12019 127 12029
spec 12007 127 12030
spec 350 17 1737
mp 4567 12031 12032
spec 107 127 1737
mp 12001 12033 12034
mp 11962 11997 12035
mp 11944 11957 12036
mp 11937 11940 12037
mp 571 1737 12038
* 1 11930
+ 12040 142
* 12041 267
+ 12042 5
= 11932 12043
spec 11902 12041 1737
s 581
* 12046 11898
+ 479 12047
* 1 11898
+ 12049 479
* 12050 539
+ 12051 17
= 12048 12052
s 11114
* 10539 281
+ 12055 5
* 12054 12056
+ 281 12057
* 1 12056
+ 12059 281
* 12060 10540
+ 12061 5
= 12058 12062
all 12063
s 11137
* 10566 17
+ 12066 5
* 12065 12067
+ 17 12068
* 1 12067
+ 12070 17
* 12071 10567
+ 12072 5
= 12069 12073
all 12074
all 12075
spec 566 266 1737
spec 12076 142 12077
spec 12064 5 12078
spec 12053 1 12079
mp 12044 12045 12080
intro 12081
mp 11904 12039 12082
intro 12083
mp 11907 1737 12084
= 11192 11912
imp 12086 89
all 12087
imp 12088 89
* 9718 1
= 12090 5
imp 12091 89
all 12092
imp 12093 89
+ 800 5
= 12095 9755
imp 12096 89
all 12097
imp 12098 89
imp 12099 89
imp 9754 12100
imp 12101 89
imp 12094 12102
imp 9762 12103
+ 12055 127
* 11846 12105
= 184 9764
imp 12107 89
all 12108
imp 12109 89
+ 9769 17
= 833 12111
imp 12112 89
all 12113
imp 12114 89
imp 12115 89
imp 12110 12116
imp 12117 89
* 9764 1
= 12119 5
imp 12120 89
all 12121
imp 12122 89
+ 833 5
= 12124 12111
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
imp 12110 12129
imp 12130 89
imp 12123 12131
imp 12118 12132
all 12133
= 184 10316
imp 12135 89
all 12136
imp 12137 89
+ 10321 17
= 1826 12139
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
imp 12138 12144
imp 12145 89
* 10316 1
= 12147 5
imp 12148 89
all 12149
imp 12150 89
+ 1826 5
= 12152 12139
imp 12153 89
all 12154
imp 12155 89
imp 12156 89
imp 12138 12157
imp 12158 89
imp 12151 12159
imp 12146 12160
all 12161
all 12162
= 1657 573
imp 12164 89
all 12165
imp 12166 89
imp 12167 89
imp 571 12168
imp 12169 89
+ 1657 5
= 12171 573
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
imp 571 12176
imp 12177 89
imp 585 12178
imp 12170 12179
all 12180
all 12181
all 12182
spec 599 281 1737
spec 12183 479 12184
spec 12163 5 12185
spec 12134 1 12186
spec 12104 12106 12187
mp 638 12188 1737
= 11192 11909
imp 12190 89
all 12191
imp 12192 89
* 899 629
s 12194
* 12195 142
s 12196
= 12090 12197
imp 12198 89
all 12199
imp 12200 89
* 12197 5
= 12090 12202
imp 12203 89
all 12204
imp 12205 89
imp 12201 12206
= 12119 17
imp 12208 89
all 12209
imp 12210 89
= 12119 69
imp 12212 89
all 12213
imp 12214 89
imp 12211 12215
all 12216
spec 379 11843 1737
spec 12217 11846 12218
spec 12207 12105 12219
* 6 629
s 12221
* 12222 1
= 12223 12197
imp 12224 89
all 12225
imp 12226 89
imp 4158 12227
spec 12228 5 1737
mp 622 12229 1737
mp 12193 12220 12230
mp 12089 12189 12231
intro 12232
intro 12233
gen 12234
gen 12235
mp 11924 12085 12236
intro 12237
mp 11927 11933 12238
intro 12239
mp 11895 1737 12240
intro 12241
gen 12242
mp 11854 11877 12243
intro 12244
dne 12245
intro 12246
intro 12247
intro 12248
gen 12249
gen 12250
gen 12251
gen 12252
mp 662 11842 12253
intro 12254
mp 571 1737 1737
intro 12256
intro 12257
mp 579 1737 12258
intro 12259
dne 12260
mp 571 1737 12261
mp 577 1737 1737
intro 12263
intro 12264
mp 579 1737 12265
intro 12266
dne 12267
+ 281 17
= 12269 11878
imp 12270 89
all 12271
imp 12272 89
= 11114 17
imp 12274 89
all 12275
+ 629 127
+ 10572 142
= 12277 12278
imp 12279 89
all 12280
imp 12281 89
* 8 10540
+ 12283 127
= 12269 12284
spec 12280 8 1737
* 18 10567
+ 12287 142
= 5853 12288
* 5 10540
+ 12290 127
= 1 629
refl 281
law 12293
subst 12292 281 12291 1737 12294
* 17 10567
+ 12296 142
+ 12297 1
= 12298 12288
* 10567 5
= 1 12300
refl 11114
law 12302
subst 12301 11114 17 1737 12303
subst 1217 17 11114 12304 2208
+ 12297 12300
= 12306 1
* 1 3113
* 5 3113
* 5 479
+ 12310 127
+ 12309 12311
+ 5 12312
+ 3355 12313
+ 12308 12314
+ 1 12315
= 1 12288
= 12288 1
+ 12309 12310
+ 5 12319
+ 3355 12320
+ 12308 12321
+ 1 12322
+ 12323 127
* 5 2189
* 17 2189
+ 12326 5432
+ 17 12327
+ 5569 12328
+ 12325 12329
+ 5 12330
+ 12331 142
= 12332 1
+ 12322 127
+ 1 12334
+ 12330 142
+ 5 12336
= 12337 8
= 12336 1
+ 12321 127
+ 12308 12340
+ 12329 142
+ 12325 12342
+ 12325 1
= 12343 12344
= 12342 1
+ 12320 127
+ 3355 12347
+ 12328 142
+ 5569 12349
+ 5569 1
= 12350 12351
= 12349 1
+ 12319 127
+ 5 12354
+ 12327 142
+ 17 12356
= 12357 25
+ 12327 1
+ 5432 1
+ 12326 12360
= 12359 12361
* 281 629
* 127 12363
+ 12364 5
+ 12365 1
+ 12364 8
= 12366 12367
all 12368
spec 23 12309 1737
spec 12369 12310 12370
spec 12362 127 12371
refl 12355
law 12373
subst 12358 12354 12312 12372 12374
+ 12328 1
+ 17 12359
= 12376 12377
+ 127 8
= 174 12379
all 12380
spec 23 5 1737
spec 12381 12319 12382
spec 12378 127 12383
subst 12353 12355 12313 12375 12384
refl 12348
law 12386
subst 12352 12347 12313 12385 12387
+ 12329 1
+ 5569 12376
= 12389 12390
+ 5571 5
+ 12392 1
+ 5571 8
= 12393 12394
all 12395
spec 23 3355 1737
spec 12396 12320 12397
spec 12391 127 12398
subst 12346 12348 12314 12388 12399
refl 12341
law 12401
subst 12345 12340 12314 12400 12402
+ 12330 1
+ 12325 12389
= 12404 12405
* 17 12363
+ 12407 5
+ 12408 1
+ 12407 8
= 12409 12410
all 12411
spec 23 12308 1737
spec 12412 12321 12413
spec 12406 127 12414
subst 12339 12341 12315 12403 12415
refl 12335
law 12417
subst 12338 12334 12315 12416 12418
+ 12331 1
+ 5 12404
= 12420 12421
spec 22 12322 2424
spec 12422 127 12423
subst 12333 12335 12316 12419 12424
= 12288 4752
= 12287 1
+ 3113 479
+ 51 12428
* 13 12429
+ 2189 281
+ 51 12431
* 1877 12432
= 12433 1
+ 12308 3355
+ 1 12435
+ 12436 12320
+ 12325 5569
+ 5 12438
+ 12439 12328
= 12440 1
+ 12435 12320
+ 1 12442
+ 12438 12328
+ 5 12444
= 12445 8
+ 12438 1
+ 12325 12351
= 12447 12448
spec 12412 3355 12413
spec 12449 12320 12450
refl 12443
law 12452
subst 12446 12442 12322 12451 12453
+ 12439 1
+ 5 12447
= 12455 12456
spec 22 12435 2424
spec 12457 12320 12458
subst 12441 12443 12323 12454 12459
* 1 12429
* 5 12429
+ 12461 12462
* 5 12432
* 17 12432
+ 12464 12465
= 12466 1
+ 12436 12462
+ 12439 12465
= 12469 12455
= 12465 1
* 5 51
* 5 12428
+ 12472 12473
* 17 12431
+ 2880 12475
= 12476 1
+ 5 12473
+ 17 12475
= 12479 25
+ 2189 1
* 17 12481
+ 12326 70
= 12482 12483
* 127 8
+ 163 368
= 12485 12486
all 12487
spec 74 5 1737
spec 12488 3113 12489
spec 12484 479 12490
refl 12478
law 12492
subst 12480 12473 12319 12491 12493
+ 1 12475
= 12476 12495
spec 53 5 1737
refl 12474
law 12498
subst 12496 12472 5 12497 12499
subst 12477 12478 12320 12494 12500
* 17 246
+ 2880 70
= 12502 12503
spec 12488 51 12489
spec 12504 12428 12505
subst 12471 12474 12320 12501 12506
refl 12468
law 12508
subst 12470 12462 12320 12507 12509
+ 1 12465
= 12466 12511
= 12464 1
* 1 12428
+ 52 12514
* 5 12431
+ 12472 12516
= 12517 1
+ 1 12514
+ 5 12516
= 12520 8
* 5 12481
+ 12325 59
= 12522 12523
spec 74 1 1737
spec 73 3113 12525
spec 12524 479 12526
refl 12519
law 12528
subst 12521 12514 12435 12527 12529
+ 1 12516
= 12517 12531
spec 53 1 1737
refl 12515
law 12534
subst 12532 52 1 12533 12535
subst 12518 12519 12436 12530 12536
* 5 246
+ 12472 59
= 12538 12539
spec 73 51 12525
spec 12540 12428 12541
subst 12513 12515 12436 12537 12542
refl 12463
law 12544
subst 12512 12461 12436 12543 12545
subst 12467 12468 12437 12510 12546
* 1877 1
+ 59 70
= 12548 12549
spec 80 1 1737
spec 79 5 12551
spec 12550 12429 12552
subst 12434 12463 12437 12547 12553
subst 12434 12437 12323 12460 12554
* 13 10540
* 1877 10567
= 12557 12548
= 10567 1
+ 12428 51
+ 12431 51
= 12561 1
+ 51 479
+ 3113 12563
+ 2189 246
+ 51 12481
= 12565 12566
+ 12363 8
+ 12363 1
+ 5 12569
= 12568 12570
all 12571
spec 34 3113 1737
spec 12572 51 12573
spec 12567 479 12574
+ 479 51
+ 3113 12576
+ 281 51
+ 2189 12578
= 12579 12481
spec 5925 51 5926
refl 12577
law 12582
subst 12580 12576 12563 12581 12583
+ 12431 1
+ 2189 4625
= 12585 12586
+ 12363 5
+ 12588 1
= 12589 12568
all 12590
spec 23 3113 1737
spec 12591 479 12592
spec 12587 51 12593
subst 12562 12577 12564 12584 12594
subst 12562 12564 12429 12575 12595
s 12428
= 1 12561
+ 12428 0
s 12599
+ 12431 0
s 12601
= 12602 208
add0 12428
law 12604
refl 12600
law 12606
subst 12603 12599 12428 12605 12607
addS 12428 0
law 12609
subst 12562 12600 12597 12608 12610
refl 12560
law 12612
subst 12598 12560 12597 12611 12613
= 10567 208
= 10566 1
+ 51 142
* 12617 479
* 12563 281
= 12619 1
+ 479 3113
spec 5925 3113 5926
+ 11967 3113
* 51 281
+ 12624 2189
+ 1 2189
= 12625 12626
spec 56 479 1737
refl 12623
law 12629
subst 12627 11967 479 12628 12630
* 12563 1
+ 55 1306
= 12632 12633
* 2365 1
+ 55 59
= 12635 12636
all 12637
spec 80 51 1737
spec 12638 142 12639
spec 12634 479 12640
subst 12620 12623 12621 12631 12641
subst 12620 12621 12428 12622 12642
= 10566 5455
= 673 1
+ 142 51
spec 5561 51 5562
= 1 12576
= 12576 1
+ 142 0
s 12650
+ 479 0
s 12652
= 12653 208
add0 142
law 12655
refl 12651
law 12657
subst 12654 12650 142 12656 12658
addS 142 0
law 12660
subst 12649 12651 671 12659 12661
refl 12646
law 12663
subst 12648 12646 671 12662 12664
subst 12645 12646 12617 12647 12665
refl 10539
law 12667
subst 12644 671 12617 12666 12668
subst 12616 12618 12428 12643 12669
refl 10540
law 12671
subst 12615 10539 12428 12670 12672
subst 12559 12597 12560 12614 12673
subst 12559 12560 12429 12596 12674
refl 12556
law 12676
subst 12558 10540 12429 12675 12677
= 12287 10572
refl 12283
law 12680
subst 12679 8 13 6298 12681
subst 12427 12556 12430 12678 12682
subst 12427 12430 12323 12555 12683
refl 12284
law 12685
subst 12426 12283 12323 12684 12686
subst 12318 12324 12316 12425 12687
subst 12317 12284 12316 12688 12686
+ 12313 12436
+ 5432 142
+ 12326 12691
+ 17 12692
+ 12693 12439
= 12694 1
+ 3355 12312
+ 12308 12696
+ 1 12697
+ 5 12698
+ 5569 12692
+ 12325 12700
+ 5 12701
+ 17 12702
= 12703 1
+ 5 12697
+ 1 12705
+ 17 12701
+ 5 12707
= 12708 8
= 12707 1
+ 5 12696
+ 12308 12711
+ 17 12700
+ 12325 12713
= 12714 12344
+ 17 12351
+ 5569 25
= 12716 12717
+ 5 128
= 12379 12719
all 12720
spec 34 5 1737
spec 12721 3355 12722
spec 12718 12312 12723
refl 12712
law 12725
subst 12715 12711 12314 12724 12726
+ 17 12344
+ 12325 25
= 12728 12729
spec 12721 12308 12722
spec 12730 12696 12731
subst 12710 12712 12315 12727 12732
refl 12706
law 12734
subst 12709 12705 12315 12733 12735
spec 12721 1 12722
spec 32 12697 12737
subst 12704 12706 12316 12736 12738
+ 12312 12436
+ 5 12740
+ 12692 12439
+ 17 12742
= 12743 25
= 12742 1
+ 3355 12311
+ 12308 12746
+ 1 12747
+ 12309 12748
+ 5569 12691
+ 12325 12750
+ 5 12751
+ 12326 12752
= 12753 1
+ 12309 12747
+ 1 12755
+ 12326 12751
+ 5 12757
= 12758 8
= 12757 1
+ 12309 12746
+ 12308 12761
+ 12326 12750
+ 12325 12763
= 12764 12344
+ 12326 12351
+ 12326 1
+ 5569 12767
= 12766 12768
+ 12364 1
+ 5 12770
= 12367 12771
all 12772
spec 34 12309 1737
spec 12773 3355 12774
spec 12769 12311 12775
refl 12762
law 12777
subst 12765 12761 12696 12776 12778
+ 12326 12344
+ 12325 12767
= 12780 12781
spec 12773 12308 12774
spec 12782 12746 12783
subst 12760 12762 12697 12779 12784
refl 12756
law 12786
subst 12759 12755 12697 12785 12787
+ 12326 8
+ 5 12767
= 12789 12790
spec 12773 1 12774
spec 12791 12747 12792
subst 12754 12756 12698 12788 12793
+ 12311 12436
+ 12309 12795
+ 12691 12439
+ 12326 12797
= 12798 12767
= 12797 1
+ 3355 127
+ 12308 12801
+ 1 12802
+ 12310 12803
+ 5569 142
+ 12325 12805
+ 5 12806
+ 5432 12807
= 12808 1
+ 12310 12802
+ 1 12810
+ 5432 12806
+ 5 12812
= 12813 8
= 12812 1
+ 12310 12801
+ 12308 12816
+ 5432 12805
+ 12325 12818
= 12819 12344
+ 5432 12351
+ 5569 12360
= 12821 12822
+ 5498 8
+ 5498 1
+ 5 12825
= 12824 12826
all 12827
spec 34 12310 1737
spec 12828 3355 12829
spec 12823 127 12830
refl 12817
law 12832
subst 12820 12816 12746 12831 12833
+ 5432 12344
+ 12325 12360
= 12835 12836
spec 12828 12308 12829
spec 12837 12801 12838
subst 12815 12817 12747 12834 12839
refl 12811
law 12841
subst 12814 12810 12747 12840 12842
+ 5432 8
+ 5 12360
= 12844 12845
spec 12828 1 12829
spec 12846 12802 12847
subst 12809 12811 12748 12843 12848
+ 127 12436
+ 12310 12850
+ 142 12439
+ 5432 12852
= 12853 12360
= 12852 1
+ 127 12435
+ 1 12856
+ 142 12438
+ 5 12858
= 12859 8
= 12858 1
+ 127 3355
+ 12308 12862
+ 142 5569
+ 12325 12864
= 12865 12344
spec 5440 3355 5441
refl 12863
law 12868
subst 12866 12862 12801 12867 12869
+ 142 12344
+ 12325 143
= 12871 12872
+ 479 8
+ 5 4620
= 12874 12875
all 12876
spec 34 127 1737
spec 12877 12308 12878
spec 12873 3355 12879
subst 12861 12863 12802 12870 12880
refl 12857
law 12882
subst 12860 12856 12802 12881 12883
+ 142 8
+ 5 143
= 12885 12886
spec 12877 1 12878
spec 12887 12435 12888
subst 12855 12857 12803 12884 12889
refl 12851
law 12891
subst 12854 12850 12803 12890 12892
+ 12691 1
+ 5432 143
= 12894 12895
+ 5498 5
+ 12897 1
= 12898 12824
all 12899
spec 23 12310 1737
spec 12900 127 12901
spec 12896 12436 12902
subst 12800 12851 12804 12893 12903
subst 12800 12804 12748 12849 12904
refl 12796
law 12906
subst 12799 12795 12748 12905 12907
+ 12692 1
+ 12326 12894
= 12909 12910
spec 12369 12311 12370
spec 12911 12436 12912
subst 12745 12796 12749 12908 12913
subst 12745 12749 12698 12794 12914
refl 12741
law 12916
subst 12744 12740 12698 12915 12917
+ 12693 1
+ 17 12909
= 12919 12920
spec 12381 12312 12382
spec 12921 12436 12922
subst 12695 12741 12699 12918 12923
subst 12695 12699 12316 12739 12924
+ 12313 11114
+ 12693 12300
= 12927 12919
= 12300 1
* 12429 1
* 12432 5
= 12931 1
* 12428 1
+ 55 12933
* 12431 5
+ 247 12935
= 12936 1
+ 1 12933
+ 5 12935
= 12939 8
= 12935 1
+ 3408 1306
* 2189 5
+ 12943 3195
= 12944 1
+ 12308 1306
+ 12325 3195
= 12947 12344
= 2159 5455
spec 66 479 1737
spec 12949 1 12950
refl 12946
law 12952
subst 12948 1306 3355 12951 12953
= 12944 6598
= 12943 1
* 142 3355
* 479 5569
= 12958 1
* 3381 479
* 12310 1
* 5 1306
= 12961 12962
spec 85 142 3478
spec 12963 479 12964
* 1339 479
* 1304 281
= 12967 5455
spec 3356 1 3357
refl 12966
law 12970
subst 12968 1339 3381 12969 12971
= 1 12967
spec 6975 1 6976
spec 3393 479 12974
subst 12973 12966 12957 12975 12971
subst 12959 12966 12960 12972 12976
subst 12959 12960 12308 12965 12977
* 479 3195
= 12979 1306
refl 3409
law 12981
subst 12980 1306 3355 12951 12982
* 2189 1
* 479 2159
= 12984 12985
spec 6975 479 6976
spec 12986 1 12987
subst 12956 3409 12957 12983 12988
subst 12956 12957 12308 12978 12989
refl 12942
law 12991
subst 12955 3408 12308 12990 12992
subst 12945 12946 12435 12954 12993
* 12431 1
+ 12984 2159
= 12995 12996
* 12588 1
* 12363 1
+ 12999 59
= 12998 13000
all 13001
spec 80 3113 1737
spec 13002 479 13003
spec 12997 1 13004
subst 12941 12942 12435 12994 13005
refl 12938
law 13007
subst 12940 12933 12435 13006 13008
+ 1 12935
= 12936 13010
spec 56 1 1737
refl 12934
law 13013
subst 13011 55 1 13012 13014
subst 12937 12938 12436 13009 13015
* 12432 1
+ 55 12995
= 13017 13018
spec 12638 12428 12639
spec 13019 1 13020
subst 12932 12934 12436 13016 13021
= 12300 64
subst 13023 10540 12429 12675 12303
subst 12929 12930 12436 13022 13024
refl 12926
law 13026
subst 12928 11114 12436 13025 13027
+ 1 12300
= 12306 13029
= 12297 1
= 12297 4752
= 12296 1
= 12296 70
refl 12290
law 13035
subst 13034 10540 12429 12675 13036
subst 13033 12462 12320 12507 13037
refl 12291
law 13039
subst 13032 12290 12320 13038 13040
subst 13031 12347 12313 12385 13041
+ 12291 11114
refl 13043
law 13044
subst 13030 12291 12313 13042 13045
subst 12307 12926 12690 13028 13046
subst 12307 12690 12316 12925 13047
subst 12307 12316 12284 12689 13048
subst 12299 11114 17 12305 13049
subst 12289 12291 281 12295 13050
mp 12285 12286 13051
intro 13052
mp 12282 1737 13053
intro 13054
gen 13055
mp 12276 1737 13056
intro 13057
dne 13058
mp 12273 1737 13059
intro 13060
gen 13061
mp 576 12268 13062
intro 13063
dne 13064
mp 590 12262 13065
intro 13066
intro 13067
intro 13068
gen 13069
gen 13070
gen 13071
gen 13072
gen 13073
mp 600 12255 13074
intro 13075
* 776 1434
+ 127 13077
= 13078 1
* 1 3070
* 127 127
* 17 13081
* 1 13082
+ 17 1570
+ 5 13084
+ 13083 13085
+ 3461 13086
+ 13080 13087
+ 64 13088
* 5 1434
+ 13090 127
* 13091 671
+ 13092 17
= 1 13093
= 13093 1
+ 13083 13084
+ 3461 13096
+ 13080 13097
+ 64 13098
+ 13099 5
* 5 1565
* 142 142
* 127 13102
* 5 13103
+ 127 2825
+ 13104 13105
+ 3360 13106
+ 13101 13107
+ 2703 13108
+ 13109 17
= 13110 1
+ 13098 5
+ 64 13112
+ 13108 17
+ 2703 13114
+ 2703 1
= 13115 13116
= 13114 1
+ 13097 5
+ 13080 13119
+ 13107 17
+ 13101 13121
+ 13101 1
= 13122 13123
= 13121 1
+ 13096 5
+ 3461 13126
+ 13106 17
+ 3360 13128
+ 3360 1
= 13129 13130
= 13128 1
+ 13084 5
+ 13083 13133
+ 13105 17
+ 13104 13135
+ 13104 1
= 13136 13137
= 13135 1
+ 5 1570
+ 17 13140
+ 127 25
+ 17 128
= 13142 13143
all 12887
spec 34 17 1737
spec 13145 5 13146
spec 13144 1570 13147
+ 1570 5
+ 17 13149
+ 2825 17
+ 127 13151
= 13152 128
+ 2825 1
+ 1 2825
= 13154 13155
spec 15 1570 1737
spec 13156 5 13157
refl 13150
law 13159
subst 13153 13149 13140 13158 13160
+ 13105 1
+ 127 13154
= 13162 13163
= 6335 12885
all 13165
spec 23 17 1737
spec 13166 1570 13167
spec 13164 5 13168
subst 13139 13150 13141 13161 13169
subst 13139 13141 13085 13148 13170
refl 13134
law 13172
subst 13138 13133 13085 13171 13173
+ 13106 1
+ 13104 13162
= 13175 13176
* 479 479
* 142 13178
* 17 13179
+ 13180 5
+ 13181 1
+ 13180 8
= 13182 13183
all 13184
spec 23 13083 1737
spec 13185 13084 13186
spec 13177 5 13187
subst 13132 13134 13086 13174 13188
refl 13127
law 13190
subst 13131 13126 13086 13189 13191
+ 13107 1
+ 3360 13175
= 13193 13194
* 17 3113
+ 13196 5
+ 13197 1
+ 13196 8
= 13198 13199
all 13200
spec 23 3461 1737
spec 13201 13096 13202
spec 13195 5 13203
subst 13125 13127 13087 13192 13204
refl 13120
law 13206
subst 13124 13119 13087 13205 13207
+ 13108 1
+ 13101 13193
= 13209 13210
* 17 3028
+ 13212 5
+ 13213 1
+ 13212 8
= 13214 13215
all 13216
spec 23 13080 1737
spec 13217 13097 13218
spec 13211 5 13219
subst 13118 13120 13088 13208 13220
refl 13113
law 13222
subst 13117 13112 13088 13221 13223
+ 13109 1
+ 2703 13209
= 13225 13226
+ 13149 1
+ 1570 8
= 13228 13229
all 13230
spec 23 64 1737
spec 13231 13098 13232
spec 13227 5 13233
subst 13111 13113 13089 13224 13234
= 13093 42
= 13092 1
+ 3461 17
+ 64 13238
+ 51 127
* 13239 13240
+ 3360 127
+ 2703 13242
* 13243 12617
= 13244 1
+ 64 13080
+ 13246 13097
+ 2703 13101
+ 13248 1
+ 2703 13123
= 13249 13250
spec 13231 13080 13232
spec 13251 13097 13252
* 64 13240
* 13238 13240
+ 13254 13255
* 2703 12617
* 13242 12617
+ 13257 13258
= 13259 1
+ 13246 13255
+ 13248 13258
= 13262 13249
= 13258 1
+ 3461 13083
+ 13265 13084
+ 3360 13104
+ 13267 1
+ 3360 13137
= 13268 13269
spec 13201 13083 13202
spec 13270 13084 13271
* 3461 13240
* 17 13240
+ 13273 13274
* 3360 12617
* 127 12617
+ 13276 13277
= 13278 1
+ 13265 13274
+ 13267 13277
= 13281 13268
= 13277 1
+ 2880 1570
* 127 51
+ 13285 2825
= 13286 13155
refl 13284
law 13288
subst 13287 2880 17 2881 13289
* 127 246
+ 13285 368
= 13291 13292
* 142 8
+ 1337 1339
= 13294 13295
all 13296
spec 74 17 1737
spec 13297 51 13298
spec 13293 127 13299
subst 13283 13284 13084 13290 13300
refl 13280
law 13302
subst 13282 13274 13084 13301 13303
+ 1 13277
= 13278 13305
= 13276 1
* 3461 51
* 3461 127
+ 13308 13309
* 3360 51
* 3360 142
+ 13311 13312
= 13313 1
+ 3461 13309
+ 3360 13312
= 13316 13130
= 13312 1
* 1570 127
* 1 13319
* 2825 142
* 5 13321
= 13322 59
spec 3530 127 3531
refl 13320
law 13325
subst 13323 13319 13082 13324 13326
* 3360 1
* 5 3528
= 13328 13329
spec 85 1570 3478
spec 13330 127 13331
subst 13318 13320 13083 13327 13332
refl 13315
law 13334
subst 13317 13309 13083 13333 13335
+ 1 13312
= 13313 13337
spec 53 3461 1737
refl 13310
law 13340
subst 13338 13308 3461 13339 13341
subst 13314 13315 13265 13336 13342
* 3360 246
+ 13311 13328
= 13344 13345
* 13196 8
* 13196 5
* 13196 1
+ 13348 13349
= 13347 13350
all 13351
spec 74 3461 1737
spec 13352 51 13353
spec 13346 127 13354
subst 13307 13310 13265 13343 13355
refl 13275
law 13357
subst 13306 13273 13265 13356 13358
subst 13279 13280 13266 13304 13359
* 13242 1
+ 13328 368
= 13361 13362
* 13197 1
+ 13349 59
= 13364 13365
all 13366
spec 80 3461 1737
spec 13367 17 13368
spec 13363 13240 13369
subst 13264 13275 13266 13360 13370
subst 13264 13266 13097 13272 13371
refl 13261
law 13373
subst 13263 13255 13097 13372 13374
+ 1 13258
= 13259 13376
= 13257 1
* 64 51
* 64 127
+ 13379 13380
* 2703 51
* 2703 142
+ 13382 13383
= 13384 1
+ 64 13380
+ 2703 13383
= 13387 13116
* 2703 1
* 5 70
= 13389 13390
spec 85 5 3478
spec 13391 127 13392
refl 13386
law 13394
subst 13388 13380 13080 13393 13395
+ 1 13383
= 13384 13397
spec 53 64 1737
refl 13381
law 13400
subst 13398 13379 64 13399 13401
subst 13385 13386 13246 13396 13402
* 2703 246
+ 13382 13389
= 13404 13405
* 1570 8
* 1570 5
+ 13408 3500
= 13407 13409
all 13410
spec 74 64 1737
spec 13411 51 13412
spec 13406 127 13413
subst 13378 13381 13246 13403 13414
refl 13256
law 13416
subst 13377 13254 13246 13415 13417
subst 13260 13261 13247 13375 13418
* 13243 1
+ 13389 13361
= 13420 13421
* 13149 1
+ 3500 59
= 13423 13424
all 13425
spec 80 64 1737
spec 13426 13238 13427
spec 13422 13240 13428
subst 13245 13256 13247 13419 13429
subst 13245 13247 13099 13253 13430
* 13239 413
* 13243 671
= 13433 13420
= 671 1
+ 127 51
spec 5440 51 5441
= 1 12646
= 12646 1
s 4102
= 12651 208
refl 13440
law 13442
subst 13441 4102 127 4104 13443
addS 127 0
law 13445
subst 13439 13440 413 13444 13446
refl 13436
law 13448
subst 13438 13436 413 13447 13449
subst 13435 13436 13240 13437 13450
refl 13432
law 13452
subst 13434 413 13240 13451 13453
* 1 671
= 13092 13455
= 13091 1
+ 64 3461
+ 13458 17
+ 2703 3360
+ 13460 1
+ 2703 13130
= 13461 13462
spec 13231 3461 13232
spec 13463 17 13464
= 13091 5853
= 13090 1
* 1 13140
* 5 25
+ 2703 59
= 13469 13470
spec 73 5 12525
spec 13471 1570 13472
= 13090 59
= 1434 1
= 1434 42
refl 556
law 13477
subst 13476 463 1570 3470 13478
subst 13475 13149 13140 13158 13479
refl 559
law 13481
subst 13474 556 13140 13480 13482
subst 13467 13468 13458 13473 13483
refl 560
law 13485
subst 13466 559 13458 13484 13486
subst 13457 13459 13239 13465 13487
refl 561
law 13489
subst 13456 560 13239 13488 13490
subst 13237 13432 13241 13454 13491
subst 13237 13241 13099 13431 13492
refl 562
law 13494
subst 13236 561 13099 13493 13495
subst 13095 13100 13089 13235 13496
subst 13094 562 13089 13497 13495
+ 13083 13140
+ 3461 13499
+ 13080 13500
+ 64 13501
+ 17 13502
+ 17 2825
+ 13104 13504
+ 3360 13505
+ 13101 13506
+ 2703 13507
+ 127 13508
= 13509 1
+ 17 13501
+ 64 13511
+ 127 13507
+ 2703 13513
= 13514 13116
= 13513 1
+ 17 13500
+ 13080 13517
+ 127 13506
+ 13101 13519
= 13520 13123
= 13519 1
+ 17 13499
+ 3461 13523
+ 127 13505
+ 3360 13525
= 13526 13130
= 13525 1
+ 13083 13141
+ 127 13504
+ 13104 13530
= 13531 13137
refl 13529
law 13533
subst 13532 13141 13085 13148 13534
+ 127 13137
+ 13104 128
= 13536 13537
spec 13145 13083 13146
spec 13538 13140 13539
subst 13528 13529 13086 13535 13540
refl 13524
law 13542
subst 13527 13523 13086 13541 13543
+ 127 13130
+ 3360 128
= 13545 13546
spec 13145 3461 13146
spec 13547 13499 13548
subst 13522 13524 13087 13544 13549
refl 13518
law 13551
subst 13521 13517 13087 13550 13552
+ 127 13123
+ 13101 128
= 13554 13555
spec 13145 13080 13146
spec 13556 13500 13557
subst 13516 13518 13088 13553 13558
refl 13512
law 13560
subst 13515 13511 13088 13559 13561
+ 127 13116
+ 2703 128
= 13563 13564
spec 13145 64 13146
spec 13565 13501 13566
subst 13510 13512 13089 13562 13567
= 13078 128
= 13077 1
+ 1 2707
+ 51 13571
* 13572 13140
+ 5 3071
+ 51 13574
* 13575 13504
= 13576 1
+ 13080 13265
+ 64 13578
+ 13140 13579
+ 13101 13267
+ 2703 13581
+ 13504 13582
= 13583 1
+ 13083 1570
+ 3461 13585
+ 13080 13586
+ 64 13587
+ 5 13588
+ 13104 2825
+ 3360 13590
+ 13101 13591
+ 2703 13592
+ 17 13593
= 13594 1
+ 5 13587
+ 64 13596
+ 17 13592
+ 2703 13598
= 13599 13116
= 13598 1
+ 5 13586
+ 13080 13602
+ 17 13591
+ 13101 13604
= 13605 13123
= 13604 1
+ 5 13585
+ 3461 13608
+ 17 13590
+ 3360 13610
= 13611 13130
+ 17 13137
+ 13104 25
= 13613 13614
spec 12721 13083 12722
spec 13615 1570 13616
refl 13609
law 13618
subst 13612 13608 13499 13617 13619
+ 17 13130
+ 3360 25
= 13621 13622
spec 12721 3461 12722
spec 13623 13585 13624
subst 13607 13609 13500 13620 13625
refl 13603
law 13627
subst 13606 13602 13500 13626 13628
+ 17 13123
+ 13101 25
= 13630 13631
spec 12721 13080 12722
spec 13632 13586 13633
subst 13601 13603 13501 13629 13634
refl 13597
law 13636
subst 13600 13596 13501 13635 13637
+ 17 13116
+ 2703 25
= 13639 13640
spec 12721 64 12722
spec 13641 13587 13642
subst 13595 13597 13502 13638 13643
+ 1570 13579
+ 5 13645
+ 2825 13582
+ 17 13647
= 13648 25
= 13647 1
+ 1570 13578
+ 64 13651
+ 2825 13581
+ 2703 13653
= 13654 13116
= 13653 1
+ 1570 13265
+ 13080 13657
+ 2825 13267
+ 13101 13659
= 13660 13123
= 13659 1
+ 1570 13083
+ 3461 13663
+ 2825 13104
+ 3360 13665
= 13666 13130
spec 13156 13083 13157
refl 13664
law 13669
subst 13667 13663 13585 13668 13670
+ 2825 13130
+ 3360 13154
= 13672 13673
+ 3113 8
+ 3113 1
+ 5 13676
= 13675 13677
all 13678
spec 34 1570 1737
spec 13679 3461 13680
spec 13674 13083 13681
subst 13662 13664 13586 13671 13682
refl 13658
law 13684
subst 13661 13657 13586 13683 13685
+ 2825 13123
+ 13101 13154
= 13687 13688
spec 13679 13080 13680
spec 13689 13265 13690
subst 13656 13658 13587 13686 13691
refl 13652
law 13693
subst 13655 13651 13587 13692 13694
+ 2825 13116
+ 2703 13154
= 13696 13697
spec 13679 64 13680
spec 13698 13578 13699
subst 13650 13652 13588 13695 13700
refl 13646
law 13702
subst 13649 13645 13588 13701 13703
+ 13504 1
+ 17 13154
= 13705 13706
spec 12381 1570 12382
spec 13707 13579 13708
subst 13584 13646 13589 13704 13709
subst 13584 13589 13502 13644 13710
* 51 13140
* 13571 13140
+ 13712 13713
* 51 13504
* 13574 13504
+ 13715 13716
= 13717 1
+ 13140 13713
+ 13504 13716
= 13720 13705
= 13716 1
+ 13080 13083
+ 13458 13723
+ 13101 13104
+ 13460 13725
= 13726 1
+ 3461 13723
+ 64 13728
+ 3360 13725
+ 2703 13730
= 13731 13116
+ 3360 13123
+ 13101 13130
= 13733 13734
+ 13196 1
+ 5 13736
= 13199 13737
all 13738
spec 34 3461 1737
spec 13739 13080 13740
spec 13735 13083 13741
refl 13729
law 13743
subst 13732 13728 13578 13742 13744
spec 13463 13723 13464
subst 13727 13729 13579 13745 13746
* 2707 13140
+ 13468 13748
* 5 13504
* 3071 13504
+ 13750 13751
= 13752 1
+ 13458 13748
+ 13460 13751
= 13755 13461
= 13751 1
* 2707 5
* 2707 1570
+ 13758 13759
* 3071 17
* 3071 2825
+ 13761 13762
= 13763 1
+ 13080 13759
+ 13101 13762
= 13766 13123
= 13762 1
* 127 1570
* 1 13769
* 142 2825
* 5 13771
= 13772 59
= 13771 1
* 463 127
* 1433 142
= 13776 3381
refl 13775
law 13778
subst 13777 463 1570 3470 13779
= 1 13776
* 142 368
= 3448 13782
spec 3394 17 3395
spec 13783 127 13784
subst 13781 13775 13769 13785 13779
subst 13774 13775 13319 13780 13786
subst 13774 13319 13082 13324 13787
refl 13770
law 13789
subst 13773 13769 13082 13788 13790
spec 3477 1570 3479
subst 13768 13770 13083 13791 13792
refl 13765
law 13794
subst 13767 13759 13083 13793 13795
+ 1 13762
= 13763 13797
= 13761 1
* 1 163
* 5 161
= 13801 59
refl 13800
law 13803
subst 13802 163 3070 3384 13804
spec 3477 5 3479
subst 13799 13800 13080 13805 13806
refl 13760
law 13808
subst 13798 13758 13080 13807 13809
subst 13764 13765 13723 13796 13810
* 3071 25
+ 13761 3475
= 13812 13813
* 1560 8
* 1560 5
* 1560 1
+ 13816 13817
= 13815 13818
all 13819
spec 74 2707 1737
spec 13820 5 13821
spec 13814 1570 13822
subst 13757 13760 13723 13811 13823
refl 13754
law 13825
subst 13756 13748 13723 13824 13826
+ 1 13751
= 13752 13828
refl 13749
law 13830
subst 13829 13468 13458 13473 13831
subst 13753 13754 13724 13827 13832
* 13574 1
+ 59 3475
= 13834 13835
spec 79 2707 12551
spec 13836 13140 13837
subst 13722 13749 13724 13833 13838
subst 13722 13724 13579 13747 13839
refl 13719
law 13841
subst 13721 13713 13579 13840 13842
+ 1 13716
= 13717 13844
= 13715 1
* 51 1570
+ 247 13847
* 51 2825
+ 7852 13849
= 13850 1
+ 5 13847
+ 17 13849
= 13853 25
spec 56 1570 1737
refl 13852
law 13856
subst 13854 13847 1570 13855 13857
+ 1 13849
= 13850 13859
spec 56 5 1737
refl 13848
law 13862
subst 13860 247 5 13861 13863
subst 13851 13852 13140 13858 13864
* 51 25
+ 7852 55
= 13866 13867
* 51 8
+ 247 55
= 13869 13870
all 13871
spec 74 51 1737
spec 13872 5 13873
spec 13868 1570 13874
subst 13846 13848 13140 13865 13875
refl 13714
law 13877
subst 13845 13712 13140 13876 13878
subst 13718 13719 13580 13843 13879
* 13575 1
+ 55 13834
= 13881 13882
spec 12638 13571 12639
spec 13883 13140 13884
subst 13577 13714 13580 13880 13885
subst 13577 13580 13502 13711 13886
* 13572 556
* 13575 1434
= 13889 13881
refl 13888
law 13891
subst 13890 556 13140 13480 13892
* 1 1434
= 13077 13894
= 776 1
+ 13571 51
+ 13574 51
= 13898 1
+ 51 2707
+ 1 13900
spec 2408 2707 2410
+ 2707 51
+ 1 13903
+ 3071 51
+ 5 13905
= 13906 8
+ 3071 1
+ 1 3071
= 13908 13909
spec 15 2707 1737
spec 13910 51 13911
refl 13904
law 13913
subst 13907 13903 13900 13912 13914
+ 13574 1
+ 5 13908
= 13916 13917
spec 22 2707 2424
spec 13918 51 13919
subst 13899 13904 13901 13915 13920
subst 13899 13901 13572 13902 13921
s 13571
= 1 13898
+ 13571 0
s 13925
+ 13574 0
s 13927
= 13928 208
add0 13571
law 13930
refl 13926
law 13932
subst 13929 13925 13571 13931 13933
addS 13571 0
law 13935
subst 13899 13926 13923 13934 13936
refl 13897
law 13938
subst 13924 13897 13923 13937 13939
= 776 208
= 678 1
* 13240 1
* 12617 5
= 13944 1
+ 55 368
+ 247 1337
= 13947 1
+ 1 368
+ 5 1337
= 13950 8
refl 13949
law 13952
subst 13951 368 2707 3484 13953
+ 1 1337
= 13947 13955
refl 13946
law 13957
subst 13956 55 1 13012 13958
subst 13948 13949 13571 13954 13959
* 12617 1
+ 55 1339
= 13961 13962
spec 12638 127 12639
spec 13963 1 13964
subst 13945 13946 13571 13960 13965
= 678 64
refl 418
law 13968
subst 13967 413 13240 13451 13969
subst 13942 13943 13571 13966 13970
refl 555
law 13972
subst 13941 418 13571 13971 13973
subst 13896 13923 13897 13940 13974
subst 13896 13897 13572 13922 13975
refl 557
law 13977
subst 13895 555 13572 13976 13978
subst 13570 13888 13573 13893 13979
subst 13570 13573 13502 13887 13980
refl 558
law 13982
subst 13569 557 13502 13981 13983
subst 13079 13503 13089 13568 13984
subst 13079 13089 562 13498 13985
gen 13986
gen 13987
gen 13988
gen 13989
mp 567 13076 13990
intro 13991
imp 534 11850
all 13993
imp 13994 89
all 13995
imp 13996 89
imp 219 13997
all 13998
spec 13998 1 1737
spec 107 1 1737
mp 107 14000 14001
intro 14002
imp 417 11850
all 14004
imp 14005 89
all 14006
imp 14007 89
imp 494 14008
imp 13998 14009
all 14010
= 7 0
imp 14012 89
all 14013
imp 14014 89
imp 14015 545
all 14016
imp 14017 89
all 14018
imp 14019 89
imp 112 14020
ind 13998
s 4643
* 14023 1
* 267 0
s 14025
= 14024 14026
imp 14027 89
all 14028
imp 14029 89
imp 14015 14030
all 14031
spec 14018 0 1737
spec 196 1 1737
imp 112 201
imp 265 14035
spec 3697 0 3698
spec 14036 1 14037
mp 14015 14038 1737
mp 112 14039 4860
mp 195 14034 14040
intro 14041
dne 14042
intro 14043
gen 14044
mp 14032 14033 14045
intro 14046
intro 14047
mp 14021 14022 14048
spec 11073 5 11074
mp 117 14050 11076
mp 494 14051 1737
mp 219 1737 14052
* 10567 17
s 14054
= 11860 14055
imp 14056 89
all 14057
imp 14058 89
imp 3678 14059
all 14060
imp 14061 89
all 14062
imp 14063 89
* 499 5
= 14065 12054
imp 14066 89
all 14067
imp 14068 89
imp 14069 89
all 14070
* 624 5
= 14072 12065
imp 14073 89
all 14074
imp 14075 89
imp 14076 89
all 14077
imp 14078 89
imp 1401 14079
imp 12001 14080
imp 10565 14081
imp 3755 14082
imp 4633 979
imp 359 14084
all 14085
* 795 5
s 12090
= 14087 14088
imp 14089 89
all 14090
imp 14091 89
imp 14092 89
all 14093
imp 14094 89
imp 494 14095
imp 3665 14096
imp 14086 14097
imp 3784 14098
all 14099
imp 478 871
imp 359 14101
all 14102
* 828 5
* 9838 1
s 14105
= 14104 14106
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
all 14111
imp 14112 89
imp 494 14113
imp 490 14114
imp 14103 14115
imp 3822 14116
all 14117
all 14118
spec 515 127 1737
spec 14119 17 14120
spec 14100 17 14121
spec 14083 5 14122
mp 474 14123 1737
mp 486 14124 1737
spec 107 17 1737
mp 3563 14125 14126
mp 850 14127 1737
* 12195 17
s 14129
= 12223 14130
imp 14131 89
all 14132
imp 14133 89
imp 6853 14134
all 14135
imp 14136 89
all 14137
imp 14138 89
= 7 899
imp 14140 89
all 14141
imp 14142 89
* 10824 1
* 10855 17
s 14145
= 14144 14146
imp 14147 89
all 14148
imp 14149 89
imp 14143 14150
all 14151
imp 14152 89
all 14153
imp 14154 89
* 142 14130
+ 14156 17
* 12195 14157
s 14158
= 12223 14159
imp 14160 89
all 14161
imp 14162 89
imp 6853 14163
all 14164
* 17 12054
+ 14166 1
spec 14153 14167 1737
* 828 1
= 14169 5
imp 14170 89
all 14171
imp 14172 89
s 12300
* 11909 14174
* 127 14174
+ 14176 5
* 10567 14177
s 14178
= 1 14159
* 12195 1
s 14181
* 142 14182
+ 14183 1
* 12195 14184
s 14185
* 12197 14182
= 14186 14187
* 10855 1
s 14189
* 5 14190
+ 14191 1
* 10855 14192
s 14193
* 10855 5
s 14195
* 14196 14190
= 14194 14197
all 14198
spec 526 10567 1737
spec 14199 127 14200
spec 14188 5 14201
refl 14179
law 14203
subst 14180 14179 14175 14202 14204
imp 4012 89
* 12197 14130
= 12223 14207
imp 14208 89
all 14209
imp 14210 89
* 10855 479
s 14212
= 14169 14213
imp 14214 89
all 14215
imp 14216 89
* 14213 5
= 14169 14218
imp 14219 89
all 14220
imp 14221 89
imp 14217 14222
= 12147 17
imp 14224 89
all 14225
imp 14226 89
= 12147 69
imp 14228 89
all 14229
imp 14230 89
imp 14227 14231
all 14232
* 208 281
s 14234
spec 379 14235 1737
spec 14233 11909 14236
spec 14223 14174 14237
= 14144 14213
imp 14239 89
all 14240
imp 14241 89
imp 4158 14242
spec 14243 1 1737
spec 224 142 11804
spec 381 142 3679
mp 6853 14246 1737
mp 9985 14245 14247
mp 14206 14248 1737
mp 1442 14244 14249
mp 12227 14238 14250
mp 14211 1737 14251
intro 14252
* 10855 127
s 14254
* 14213 14255
= 14144 14256
imp 14257 89
all 14258
imp 14259 89
subst 1153 1 142 1737 4930
* 899 800
s 14262
* 14263 1
= 14264 5
imp 14265 89
all 14266
imp 14267 89
* 14174 11909
= 1 14207
* 12197 1
* 1 12197
= 14271 14272
spec 66 11909 1737
spec 14273 14174 14274
refl 14175
law 14276
subst 14270 14175 14269 14275 14277
* 9808 1
= 14279 14130
imp 14280 89
all 14281
imp 14282 89
= 14264 14255
imp 14284 89
all 14285
imp 14286 89
* 14255 5
= 14264 14288
imp 14289 89
all 14290
imp 14291 89
imp 14287 14292
* 1115 833
s 14294
* 14295 1
= 14296 17
imp 14297 89
all 14298
imp 14299 89
= 14296 69
imp 14301 89
all 14302
imp 14303 89
imp 14300 14304
all 14305
spec 379 9779 1737
spec 14306 14174 14307
spec 14293 11909 14308
* 9779 17
= 14310 14174
spec 14281 17 1737
mp 14311 14312 1737
intro 14313
mp 14283 14309 14314
subst 14268 14269 14175 14278 14315
subst 14260 142 1 14261 14316
mp 14211 1737 14317
intro 14318
mp 14206 14253 14319
intro 14320
dne 14321
subst 14173 14175 14179 14205 14322
intro 14323
gen 14324
mp 14165 14168 14325
intro 14326
mp 14155 1737 14327
intro 14328
gen 14329
mp 14068 1737 14330
intro 14331
dne 14332
mp 14139 1737 14333
intro 14334
gen 14335
mp 14071 14128 14336
intro 14337
dne 14338
mp 14064 1737 14339
intro 14340
gen 14341
mp 13996 14053 14342
intro 14343
dne 14344
intro 14345
intro 14346
gen 14347
mp 14011 14049 14348
mp 13999 14003 14349
intro 14350
intro 14351
gen 14352
gen 14353
mp 554 13992 14354
intro 14355
s 163
* 17 14357
+ 14358 5
* 127 14359
s 14360
= 14361 1
* 17 17
* 5 14363
* 1 14364
+ 2960 2703
+ 14365 14366
+ 51 14367
s 463
* 14369 14357
= 1 14370
= 14370 1
+ 51 2703
+ 51 2960
* 14373 14374
+ 51 1570
+ 51 3070
* 14376 14377
= 14378 1
+ 14365 2703
+ 14374 14380
* 5 13082
+ 14382 1570
+ 14377 14383
= 14384 1
+ 2960 14380
+ 51 14386
+ 3070 14383
+ 51 14388
= 14389 246
+ 14382 1
+ 3070 14391
+ 3070 1
+ 14382 14393
= 14392 14394
+ 1565 8
+ 1565 1
+ 5 14397
= 14396 14398
all 14399
spec 34 2960 1737
spec 14400 14365 14401
spec 14395 2703 14402
refl 14387
law 14404
subst 14390 14386 14367 14403 14405
+ 14377 1
+ 51 14393
= 14407 14408
spec 2369 2960 2370
spec 14409 14380 14410
subst 14385 14387 14368 14406 14411
* 51 14374
* 2703 14374
+ 14413 14414
* 51 14377
* 1570 14377
+ 14416 14417
= 14418 1
+ 14374 14414
+ 14377 14417
= 14421 14407
= 14417 1
+ 2703 14365
+ 1570 1
+ 1 1570
= 14425 14426
spec 15 2703 1737
spec 14427 14365 14428
* 2703 2960
+ 13382 14430
* 1570 51
* 1570 3070
+ 14432 14433
= 14434 1
+ 2703 14430
+ 1570 14433
= 14437 14425
= 14433 1
* 1 14363
* 5 14440
* 5 13081
* 17 14442
= 14443 1
* 64 14363
spec 13391 14363 13392
* 59 14363
* 69 13081
* 1 13081
= 14448 14449
= 70 2960
spec 66 5 1737
spec 14451 1 14452
refl 14447
law 14454
subst 14450 59 64 14453 14455
= 1 14448
spec 3375 1 3376
spec 84 14363 14458
subst 14457 14447 14441 14459 14455
subst 14444 14447 14445 14456 14460
subst 14444 14445 14365 14446 14461
* 17 2960
* 5 14463
* 127 3070
* 17 14465
= 14466 70
= 14465 1
* 2960 17
spec 3507 17 3508
* 70 17
* 163 127
= 14472 2707
refl 14471
law 14474
subst 14473 70 2960 2964 14475
= 1 14472
spec 3374 17 3518
subst 14477 14471 14463 14478 14475
subst 14468 14471 14469 14476 14479
subst 14468 14469 14440 14470 14480
refl 14464
law 14482
subst 14467 14463 14440 14481 14483
spec 5575 2960 5576
subst 14439 14464 14441 14484 14485
subst 14439 14441 14365 14462 14486
refl 14436
law 14488
subst 14438 14430 14365 14487 14489
+ 1 14433
= 14434 14491
spec 53 2703 1737
refl 14431
law 14494
subst 14492 13382 2703 14493 14495
subst 14435 14436 14424 14490 14496
* 1570 246
+ 14432 3500
= 14498 14499
* 2825 8
+ 3362 3528
= 14501 14502
all 14503
spec 74 2703 1737
spec 14504 51 14505
spec 14500 2960 14506
subst 14423 14431 14424 14497 14507
subst 14423 14424 14380 14429 14508
refl 14420
law 14510
subst 14422 14414 14380 14509 14511
+ 1 14417
= 14418 14513
= 14416 1
* 51 51
* 51 2960
+ 14516 14517
* 51 3070
+ 14516 14519
= 14520 1
+ 51 14517
+ 51 14519
= 14523 246
spec 56 2960 1737
refl 14522
law 14526
subst 14524 14517 2960 14525 14527
+ 1 14519
= 14520 14529
spec 56 51 1737
refl 14518
law 14532
subst 14530 14516 51 14531 14533
subst 14521 14522 14374 14528 14534
* 51 246
+ 14516 55
= 14536 14537
spec 13872 51 13873
spec 14538 2960 14539
subst 14515 14518 14374 14535 14540
refl 14415
law 14542
subst 14514 14413 14374 14541 14543
subst 14419 14420 14381 14512 14544
* 14376 1
+ 55 3500
= 14546 14547
spec 12638 2703 12639
spec 14548 14374 14549
subst 14379 14415 14381 14545 14550
subst 14379 14381 14368 14412 14551
* 14373 517
* 14376 14357
= 14554 14546
= 14357 1
+ 2960 51
+ 1 3070
= 14393 14558
spec 15 2960 1737
spec 14559 51 14560
s 2960
+ 3070 51
= 1 14563
= 14563 1
+ 2960 0
s 14566
+ 3070 0
s 14568
= 14569 208
add0 2960
law 14571
refl 14567
law 14573
subst 14570 14566 2960 14572 14574
addS 2960 0
law 14576
subst 14565 14567 14562 14575 14577
refl 14557
law 14579
subst 14564 14557 14562 14578 14580
= 14357 208
refl 517
law 14583
subst 14582 70 2960 2964 14584
subst 14556 14562 14557 14581 14585
subst 14556 14557 14374 14561 14586
refl 14553
law 14588
subst 14555 517 14374 14587 14589
* 1 14357
= 14370 14591
= 14369 1
+ 2703 51
spec 14427 51 14428
s 2703
+ 1570 51
= 1 14597
= 14597 1
+ 2703 0
s 14600
+ 1570 0
s 14602
= 14603 208
add0 2703
law 14605
refl 14601
law 14607
subst 14604 14600 2703 14606 14608
addS 2703 0
law 14610
subst 14599 14601 14596 14609 14611
refl 14594
law 14613
subst 14598 14594 14596 14612 14614
= 14369 208
refl 522
law 14617
subst 14616 69 2703 2710 14618
subst 14593 14596 14594 14615 14619
subst 14593 14594 14373 14595 14620
refl 523
law 14622
subst 14592 522 14373 14621 14623
subst 14372 14553 14375 14590 14624
subst 14372 14375 14368 14552 14625
subst 14371 523 14368 14626 14623
+ 14367 51
+ 3070 1570
+ 14382 14629
+ 14630 51
= 14631 1
+ 51 14366
+ 14365 14633
+ 14382 246
+ 51 14391
= 14635 14636
* 17 13103
+ 14638 8
+ 14638 1
+ 5 14640
= 14639 14641
all 14642
spec 34 14365 1737
spec 14643 51 14644
spec 14637 14366 14645
+ 14366 51
+ 14365 14647
+ 14629 51
+ 14382 14649
= 14650 14391
= 14649 1
+ 2960 14373
+ 3070 246
= 14654 14408
spec 14400 51 14401
spec 14655 2703 14656
+ 2960 14594
+ 3070 14597
= 14659 14393
refl 14658
law 14661
subst 14660 14594 14373 14595 14662
+ 14629 1
+ 3070 14425
= 14664 14665
+ 1565 5
+ 14667 1
= 14668 14396
all 14669
spec 23 2960 1737
spec 14670 2703 14671
spec 14666 51 14672
subst 14652 14658 14653 14663 14673
subst 14652 14653 14633 14657 14674
refl 14648
law 14676
subst 14651 14647 14633 14675 14677
+ 14630 1
+ 14382 14664
= 14679 14680
+ 14638 5
+ 14682 1
= 14683 14639
all 14684
spec 23 14365 1737
spec 14685 14366 14686
spec 14681 51 14687
subst 14632 14648 14634 14678 14688
subst 14632 14634 14368 14646 14689
s 14367
= 1 14631
+ 14367 0
s 14693
+ 14630 0
s 14695
= 14696 208
add0 14367
law 14698
refl 14694
law 14700
subst 14697 14693 14367 14699 14701
addS 14367 0
law 14703
subst 14632 14694 14691 14702 14704
refl 14628
law 14706
subst 14692 14628 14691 14705 14707
= 14361 208
= 14360 1
* 1 2703
+ 14711 5
+ 1 14712
* 17 14713
* 5 1570
+ 14715 17
+ 5 14716
* 127 14717
= 14718 1
* 17 14712
+ 70 14720
* 127 14716
+ 163 14722
= 14723 1
+ 2960 14720
+ 3070 14722
= 14726 14393
= 14722 1
* 17 14711
+ 14729 69
* 127 14715
+ 14731 463
= 14732 1
+ 14365 69
+ 14382 463
= 14735 14391
refl 14734
law 14737
subst 14736 69 2703 2710 14738
+ 1 463
= 14732 14740
= 14731 1
* 17 2703
* 1 14743
* 5 13769
= 14745 59
= 13769 1
* 2703 17
spec 5575 17 5576
* 69 17
= 13775 2707
refl 14750
law 14752
subst 14751 69 2703 2710 14753
= 1 13775
spec 5585 17 5586
subst 14755 14750 14743 14756 14753
subst 14747 14750 14748 14754 14757
subst 14747 14748 14364 14749 14758
refl 14744
law 14760
subst 14746 14743 14364 14759 14761
* 2960 2703
spec 3507 2703 3508
* 70 2703
* 163 1570
= 14766 3461
refl 14765
law 14768
subst 14767 70 2960 2964 14769
= 1 14766
spec 3374 2703 3518
subst 14771 14765 14729 14772 14769
subst 14742 14765 14763 14770 14773
subst 14742 14763 14744 14764 14774
subst 14742 14744 14365 14762 14775
refl 14730
law 14777
subst 14741 14729 14365 14776 14778
subst 14733 14734 14380 14739 14779
+ 14715 1
* 127 14781
+ 14731 368
= 14782 14783
spec 13297 14711 13298
spec 14784 5 14785
subst 14728 14730 14380 14780 14786
refl 14725
law 14788
subst 14727 14720 14380 14787 14789
+ 1 14722
= 14723 14791
refl 14721
law 14793
subst 14792 70 2960 2964 14794
subst 14724 14725 14386 14790 14795
spec 13297 1 13298
spec 12487 14712 14797
subst 14719 14721 14386 14796 14798
subst 14719 14386 14367 14403 14799
= 14360 368
= 14359 1
+ 14712 1
+ 14716 5
= 14804 1
+ 14711 13
+ 14715 8
+ 5 14781
= 14807 14808
* 17 2825
+ 14810 8
+ 14810 1
+ 5 14812
= 14811 14813
all 14814
spec 34 14711 1737
spec 14815 1 14816
spec 14809 5 14817
+ 14711 8
+ 14715 18
= 14820 14781
refl 14819
law 14822
subst 14821 8 13 6298 14823
+ 14716 1
+ 14715 25
= 14825 14826
+ 14810 5
+ 14828 1
= 14829 14811
all 14830
spec 23 14711 1737
spec 14831 5 14832
spec 14827 1 14833
subst 14805 14819 14806 14824 14834
subst 14805 14806 14713 14818 14835
= 14359 13
= 14358 1
* 5 14374
* 17 14377
= 14840 1
+ 5 14711
spec 2416 14711 2417
* 5 2960
+ 12472 14844
* 17 3070
+ 2880 14846
= 14847 1
+ 5 14844
+ 17 14846
= 14850 25
= 14846 1
* 64 17
spec 13391 17 13392
* 59 17
* 69 127
= 14856 2707
refl 14855
law 14858
subst 14857 59 64 14453 14859
= 1 14856
spec 84 17 14458
subst 14861 14855 14844 14862 14859
subst 14852 14855 14853 14860 14863
subst 14852 14853 14711 14854 14864
refl 14849
law 14866
subst 14851 14844 14711 14865 14867
+ 1 14846
= 14847 14869
refl 14845
law 14871
subst 14870 12472 5 12497 14872
subst 14848 14849 14842 14868 14873
spec 12504 2960 12505
subst 14841 14845 14842 14874 14875
subst 14841 14842 14712 14843 14876
= 14358 70
refl 518
law 14879
subst 14878 517 14374 14587 14880
subst 14838 14839 14712 14877 14881
refl 519
law 14883
subst 14837 518 14712 14882 14884
subst 14802 14803 14713 14836 14885
refl 520
law 14887
subst 14801 519 14713 14886 14888
subst 14710 14714 14367 14800 14889
refl 521
law 14891
subst 14709 520 14367 14890 14892
subst 14362 14691 14628 14708 14893
subst 14362 14628 14368 14690 14894
subst 14362 14368 523 14627 14895
gen 14896
gen 14897
gen 14898
mp 527 14356 14899
intro 14900
* 8908 5
* 9779 1
s 14903
= 14902 14904
imp 14905 89
all 14906
imp 14907 89
imp 14908 89
all 14909
imp 14910 89
= 58 479
imp 14912 89
all 14913
spec 10564 208 1737
spec 350 1 1737
mp 350 14915 14916
= 128 142
imp 14918 89
all 14919
imp 14920 89
spec 3686 127 3699
= 2360 17
spec 532 5 1737
+ 183 5
= 1 14925
= 14925 1
+ 51 17
+ 14928 5
= 14929 1
+ 51 18
= 14931 246
refl 2367
law 14933
subst 14932 8 13 6298 14934
+ 14928 1
+ 51 25
= 14936 14937
spec 2369 5 2370
spec 14938 1 14939
subst 14930 2367 2359 14935 14940
= 14925 13
= 1 2413
= 2413 1
+ 17 0
s 14945
= 14946 208
refl 2384
law 14948
subst 14947 2383 5 5358 14949
addS 5 0
law 14951
subst 14944 2384 6 14950 14952
refl 2378
law 14954
subst 14943 2378 6 14953 14955
subst 7652 2378 2365 2418 14956
refl 7
law 14958
subst 14942 6 2365 14957 14959
subst 14927 2366 2359 14941 14960
subst 14926 7 2359 14961 14959
subst 2363 2359 7 14962 2401
subst 2363 7 17 1737 14963
mp 14923 14924 14964
intro 14965
mp 534 14922 14966
mp 14921 14967 1737
mp 1401 14917 14968
* 10706 5
s 14279
= 14970 14971
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
all 14976
imp 14977 89
* 8908 1
* 8907 8907
* 8907 14980
s 14981
= 14979 14982
imp 14983 89
all 14984
= 246 8907
imp 14986 89
all 14987
imp 14988 89
spec 461 495 1737
= 246 678
imp 14991 89
all 14992
imp 14993 89
imp 359 14994
imp 4571 14995
spec 366 183 1737
spec 14996 479 14997
mp 4567 14998 12032
mp 3784 14999 1737
mp 14989 14990 15000
* 673 800
s 15002
* 15003 5
s 14264
= 15004 15005
imp 15006 89
all 15007
imp 15008 89
imp 15009 89
all 15010
imp 15011 89
* 671 17
* 671 10705
* 15013 15014
+ 15015 5
* 10706 15016
= 15017 14971
imp 15018 89
all 15019
imp 15020 89
* 413 8907
* 4669 15022
+ 15023 1
spec 15010 15024 1737
* 8908 15024
* 9779 15023
s 15027
= 15026 15028
spec 15019 15023 1737
= 15017 1
* 8908 15023
+ 15032 14979
* 10706 15015
+ 15034 14970
= 15035 1
+ 15032 14982
* 10705 10705
* 10705 15038
s 15039
+ 15034 15040
= 15041 1
* 623 15023
s 15043
+ 15032 15044
* 9717 15015
s 15046
+ 15034 15047
= 15048 1
+ 8908 623
* 15050 15023
s 15051
+ 10706 9717
* 15053 15015
s 15054
* 1 15015
s 15056
= 15055 15057
= 1 9808
= 9808 1
+ 413 183
* 15061 281
s 15062
+ 671 413
* 15064 629
s 15065
= 15066 1
+ 8907 623
s 15068
= 1 15053
+ 10706 1
+ 10705 1
s 15072
= 15071 15073
spec 11 8907 1737
spec 15074 623 15075
refl 15050
law 15077
subst 15070 15050 15069 15076 15078
= 15066 208
* 15064 1
+ 681 418
= 15081 15082
+ 673 5
* 15084 1
+ 11293 59
= 15085 15086
all 15087
spec 80 413 1737
spec 15088 183 15089
spec 15083 281 15090
refl 15063
law 15092
subst 15080 15062 15068 15091 15093
subst 15067 15069 15050 15079 15094
s 2193
= 9808 15096
+ 413 17
s 15098
= 1 15064
addS 413 17
law 15101
refl 15061
law 15103
subst 15100 15061 15099 15102 15104
= 673 208
+ 671 127
= 1 15107
refl 15098
law 15109
subst 15108 15098 142 1737 15110
refl 671
law 15112
subst 15106 142 15098 15111 15113
subst 12645 15099 15061 15105 15114
refl 9779
law 15116
subst 15097 671 15061 15115 15117
subst 15060 15063 15050 15095 15118
subst 15059 9779 15050 15119 15117
refl 15052
law 15121
subst 15058 15050 9779 15120 15122
+ 15032 15043
s 15124
+ 15034 15046
s 15126
= 15127 208
= 1 15054
* 15053 1
* 10706 1
* 9717 1
+ 15131 15132
= 15130 15133
+ 15003 5
* 15135 1
* 15003 1
+ 15137 59
= 15136 15138
all 15139
spec 80 8908 1737
spec 15140 623 15141
spec 15134 15023 15142
refl 15051
law 15144
subst 15129 15051 15124 15143 15145
refl 15125
law 15147
subst 15128 15124 15051 15146 15148
addS 15032 15043
law 15150
subst 15049 15125 15052 15149 15151
subst 15049 15052 15028 15123 15152
+ 15034 208
= 15041 15154
= 1 15046
= 15046 1
* 183 4669
* 281 15022
* 15158 15159
* 629 15014
* 1 15161
= 15162 15039
* 413 15013
= 1 15164
= 15164 1
* 413 4655
* 413 17
* 671 15168
= 15169 681
refl 15167
law 15171
subst 15170 4655 281 1737 15172
+ 14715 3070
+ 2703 15174
+ 5 15175
= 1 15169
= 15169 1
+ 5 2703
* 13240 15179
* 12617 13084
= 15181 1
+ 15179 15174
+ 13084 1
+ 17 14425
= 15184 15185
spec 12381 2703 12382
spec 15186 15174 15187
* 51 15179
* 127 15179
+ 15189 15190
* 51 13084
* 142 13084
+ 15192 15193
= 15194 1
+ 15179 15190
+ 13084 15193
= 15197 15184
= 15193 1
+ 3070 14715
+ 1 1565
= 14397 15201
spec 15 3070 1737
spec 15202 14715 15203
* 127 2703
+ 163 15205
* 142 1570
+ 161 15207
= 15208 1
+ 3070 15205
+ 1565 15207
= 15211 14397
= 15207 1
* 5 463
* 17 1433
= 15215 70
refl 15214
law 15217
subst 15216 463 1570 3470 15218
* 3070 17
spec 3371 17 3377
* 163 17
* 161 127
= 15223 2707
refl 15222
law 15225
subst 15224 163 3070 3384 15226
= 1 15223
spec 3390 17 3396
subst 15228 15222 15205 15229 15226
subst 15213 15222 15220 15227 15230
subst 15213 15220 15214 15221 15231
subst 15213 15214 14715 15219 15232
refl 15210
law 15234
subst 15212 15205 14715 15233 15235
+ 1 15207
= 15208 15237
refl 15206
law 15239
subst 15238 163 3070 3384 15240
subst 15209 15210 15200 15236 15241
* 142 25
+ 161 1339
= 15243 15244
* 479 8
+ 1304 1306
= 15246 15247
all 15248
spec 74 127 1737
spec 15249 5 15250
spec 15245 2703 15251
subst 15199 15206 15200 15242 15252
subst 15199 15200 15174 15204 15253
refl 15196
law 15255
subst 15198 15190 15174 15254 15256
+ 1 15193
= 15194 15258
= 15192 1
* 51 2703
+ 247 15261
+ 7852 13847
= 15263 1
+ 5 15261
+ 17 13847
= 15266 25
spec 56 2703 1737
refl 15265
law 15269
subst 15267 15261 2703 15268 15270
+ 1 13847
= 15263 15272
refl 15262
law 15274
subst 15273 247 5 13861 15275
subst 15264 15265 15179 15271 15276
spec 13868 2703 13874
subst 15260 15262 15179 15277 15278
refl 15191
law 15280
subst 15259 15189 15179 15279 15281
subst 15195 15196 15183 15257 15282
spec 13963 15179 13964
subst 15182 15191 15183 15283 15284
subst 15182 15183 15176 15188 15285
* 13240 4655
* 12617 15168
= 15288 13961
= 15168 1
* 14928 5
* 13240 17
= 15292 1
+ 247 69
+ 7852 463
= 15295 1
+ 5 69
+ 17 463
= 15298 25
refl 15297
law 15300
subst 15299 69 2703 2710 15301
= 15295 14740
refl 15294
law 15304
subst 15303 247 5 13861 15305
subst 15296 15297 15179 15302 15306
= 13943 13946
spec 12638 17 12639
spec 15308 5 15309
subst 15293 15294 15179 15307 15310
= 15168 2960
= 413 1
spec 5854 51 5855
= 1 13436
= 13436 1
= 13440 208
add0 17
law 15318
refl 14946
law 15320
subst 15317 14945 17 15319 15321
addS 17 0
law 15323
subst 15316 14946 183 15322 15324
refl 2413
law 15326
subst 15315 2413 183 15325 15327
subst 15313 2413 14928 15314 15328
refl 4655
law 15330
subst 15312 183 14928 15329 15331
subst 15290 15291 15179 15311 15332
refl 15287
law 15334
subst 15289 4655 15179 15333 15335
* 1 15168
= 15169 15337
subst 15338 413 13240 13451 15172
subst 15178 15287 15180 15336 15339
subst 15178 15180 15176 15286 15340
subst 15177 15167 15176 15341 15172
+ 5 3070
* 14928 15343
+ 17 1565
* 13240 15345
= 15346 1
+ 2703 14715
+ 15343 15348
+ 1570 14810
+ 15345 15350
= 15351 1
+ 3070 15348
+ 5 15353
+ 1565 15350
+ 17 15355
= 15356 25
= 15355 1
+ 2703 15200
+ 1565 14810
+ 1570 15360
= 15361 14425
refl 15359
law 15363
subst 15362 15200 15174 15204 15364
+ 1565 14425
+ 1570 14397
= 15366 15367
+ 3028 8
+ 3028 1
+ 5 15370
= 15369 15371
all 15372
spec 34 3070 1737
spec 15373 2703 15374
spec 15368 14715 15375
subst 15358 15359 15175 15365 15376
refl 15354
law 15378
subst 15357 15353 15175 15377 15379
+ 15345 1
+ 17 14397
= 15381 15382
spec 12381 3070 12382
spec 15383 15348 15384
subst 15352 15354 15176 15380 15385
* 51 15343
* 17 15343
+ 15387 15388
* 51 15345
* 127 15345
+ 15390 15391
= 15392 1
+ 15343 15388
+ 15345 15391
= 15395 15381
= 15391 1
+ 69 14846
* 127 1565
+ 463 15399
= 15400 1
+ 2703 14846
+ 1570 15399
= 15403 14425
= 15399 1
* 2703 127
spec 5575 127 5576
* 463 142
= 15408 3381
refl 14856
law 15410
subst 15409 69 2703 2710 15411
= 1 15408
spec 5585 127 5586
subst 15413 14856 14846 15414 15411
subst 15405 14856 15406 15412 15415
subst 15405 15406 14715 15407 15416
refl 15402
law 15418
subst 15404 14846 14715 15417 15419
+ 1 15399
= 15400 15421
refl 15398
law 15423
subst 15422 69 2703 2710 15424
subst 15401 15402 15348 15420 15425
* 127 25
+ 463 368
= 15427 15428
spec 13297 5 13298
spec 15429 3070 15430
subst 15397 15398 15348 15426 15431
refl 15394
law 15433
subst 15396 15388 15348 15432 15434
+ 1 15391
= 15392 15436
= 15390 1
+ 247 14519
* 51 1565
+ 7852 15440
= 15441 1
+ 5 14519
+ 17 15440
= 15444 25
spec 56 3070 1737
refl 15443
law 15447
subst 15445 14519 3070 15446 15448
+ 1 15440
= 15441 15450
refl 15439
law 15452
subst 15451 247 5 13861 15453
subst 15442 15443 15343 15449 15454
spec 13868 3070 13874
subst 15438 15439 15343 15455 15456
refl 15389
law 15458
subst 15437 15387 15343 15457 15459
subst 15393 15394 15349 15435 15460
spec 15308 15343 15309
subst 15347 15389 15349 15461 15462
subst 15347 15349 15176 15386 15463
* 14928 4669
* 13240 15013
= 15466 13943
= 15013 1
* 13240 5
* 12617 17
= 15470 1
+ 247 163
+ 7852 161
= 15473 1
+ 5 163
+ 17 161
= 15476 25
refl 15475
law 15478
subst 15477 163 3070 3384 15479
+ 1 161
= 15473 15481
refl 15472
law 15483
subst 15482 247 5 13861 15484
subst 15474 15475 15343 15480 15485
spec 13963 5 13964
subst 15471 15472 15343 15486 15487
= 15013 2960
refl 4669
law 15490
subst 15489 413 13240 13451 15491
subst 15468 15469 15343 15488 15492
refl 15465
law 15494
subst 15467 4669 15343 15493 15495
* 1 15013
= 15164 15497
refl 15158
law 15499
subst 15498 183 14928 15329 15500
subst 15166 15465 15344 15496 15501
subst 15166 15344 15176 15464 15502
subst 15166 15176 15167 15342 15503
subst 15166 15167 8907 15173 15504
subst 15165 15158 8907 15505 15500
* 10705 1
= 15507 15039
= 1 15161
= 15161 1
* 281 413
* 15511 8907
* 629 671
* 15513 10705
* 1 10705
= 15514 15515
spec 2194 413 2195
refl 15512
law 15518
subst 15516 15511 8907 15517 15519
= 1 15514
* 15513 1
* 629 681
= 15522 15523
spec 5477 413 5478
spec 15524 8907 15525
subst 15521 15512 15159 15526 15519
subst 15510 15512 14980 15520 15527
refl 15159
law 15529
subst 15509 15159 14980 15528 15530
refl 14981
law 15532
subst 15508 14980 15159 15531 15533
subst 15163 8907 15158 15506 15534
* 15013 1
* 9717 15536
* 15164 2165
= 15537 15538
* 9763 59
* 678 2176
= 15540 15541
all 15542
* 7750 59
* 1039 70
= 15544 15545
all 15546
all 15547
spec 469 183 1737
spec 15548 281 15549
spec 15543 4669 15550
spec 15539 15022 15551
subst 15157 15160 14981 15535 15552
refl 15043
law 15554
subst 15156 15043 14981 15553 15555
refl 15037
law 15557
subst 15155 14981 15043 15556 15558
subst 15042 15045 15028 15153 15559
+ 15034 1
= 15035 15561
refl 15033
law 15563
subst 15562 14979 14982 1737 15564
subst 15036 15037 15028 15560 15565
+ 15015 1
* 10706 15567
+ 15034 15131
= 15568 15569
* 15003 8
+ 15004 15137
= 15571 15572
all 15573
spec 74 8908 1737
spec 15574 15023 15575
spec 15570 1 15576
subst 15031 15033 15028 15566 15577
mp 15029 15030 15578
intro 15579
mp 15021 15025 15580
intro 15581
mp 15012 1737 15582
intro 15583
gen 15584
mp 14985 15001 15585
intro 15586
dne 15587
mp 14978 1737 15588
intro 15589
gen 15590
mp 14914 14969 15591
intro 15592
dne 15593
mp 14911 1737 15594
intro 15595
gen 15596
mp 493 1737 15597
intro 15598
dne 15599
intro 15600
intro 15601
intro 15602
intro 15603
gen 15604
gen 15605
gen 15606
gen 15607
mp 516 14901 15608
intro 15609
* 1433 69
= 15611 1
* 127 83
* 127 69
* 142 15614
= 15615 1
* 127 13390
* 161 163
= 1 15618
spec 3390 70 3396
refl 465
law 15621
subst 15619 465 15617 15620 15622
= 15615 1339
= 15614 1
* 17 163
= 1 15626
= 15626 1
= 15626 70
refl 13390
law 15630
subst 15629 70 2960 2964 15631
subst 15628 14844 14711 14865 15632
subst 15627 13390 14711 15633 15631
* 17 64
= 15205 1
* 1 69
= 15214 59
refl 15637
law 15639
subst 15638 69 2703 2710 15640
* 2960 5
spec 3507 5 3508
* 70 5
= 15222 2960
refl 15644
law 15646
subst 15645 70 2960 2964 15647
= 1 15222
spec 3374 5 3518
subst 15649 15644 15635 15650 15647
subst 15636 15644 15642 15648 15651
subst 15636 15642 15637 15643 15652
subst 15636 15637 14711 15641 15653
= 15614 368
refl 83
law 15656
subst 15655 59 64 14453 15657
subst 15625 15635 14711 15654 15658
subst 15625 14711 13390 15634 15659
refl 15613
law 15661
subst 15624 83 13390 15660 15662
subst 15616 15617 465 15623 15663
spec 13783 59 13784
subst 15612 15613 465 15664 15665
gen 15666
gen 15667
gen 15668
gen 15669
mp 470 15610 15670
intro 15671
* 17 14363
s 15673
= 4658 15674
imp 15675 89
all 15676
imp 15677 89
s 59
* 6 15679
= 15680 456
spec 15676 15679 1737
s 64
* 208 15683
* 1 1
* 1 15685
s 15686
= 15684 15687
* 6 5
s 15689
* 294 15690
= 15691 1
+ 15685 15686
+ 15685 15693
+ 15685 15694
+ 1 15695
+ 1 15696
+ 1 15697
+ 51 15698
+ 51 15699
* 208 208
* 208 15701
s 15702
* 6 6
* 6 15704
s 15705
= 1 15706
= 15706 1
+ 15699 51
+ 454 455
+ 454 15710
+ 454 15711
+ 5 15712
+ 5 15713
+ 5 15714
+ 51 15715
+ 15716 51
= 15717 1
+ 15698 51
+ 51 15719
+ 15715 51
+ 51 15721
= 15722 246
= 15721 1
+ 51 15697
+ 1 15725
spec 2408 15697 2410
+ 15697 51
+ 1 15728
+ 15714 51
+ 5 15730
= 15731 8
= 15730 1
+ 51 15696
+ 1 15734
spec 2408 15696 2410
+ 15696 51
+ 1 15737
+ 15713 51
+ 5 15739
= 15740 8
= 15739 1
+ 51 15695
+ 1 15743
spec 2408 15695 2410
+ 15695 51
+ 1 15746
+ 15712 51
+ 5 15748
= 15749 8
= 15748 1
+ 51 15694
+ 15685 15752
+ 454 246
+ 454 1
+ 51 15755
= 15754 15756
+ 14363 8
+ 14363 1
+ 5 15759
= 15758 15760
all 15761
spec 34 15685 1737
spec 15762 51 15763
spec 15757 15694 15764
+ 15694 51
+ 15685 15766
+ 15711 51
+ 454 15768
= 15769 15755
= 15768 1
+ 51 15693
+ 15685 15772
spec 15757 15693 15764
+ 15693 51
+ 15685 15775
+ 15710 51
+ 454 15777
= 15778 15755
= 15777 1
+ 51 15686
+ 15685 15781
spec 15757 15686 15764
+ 15686 51
+ 15685 15784
+ 455 51
+ 454 15786
= 15787 15755
+ 455 1
+ 1 455
= 15789 15790
spec 15 15686 1737
spec 15791 51 15792
refl 15785
law 15794
subst 15788 15784 15781 15793 15795
+ 15710 1
+ 454 15789
= 15797 15798
+ 14363 5
+ 15800 1
= 15801 15758
all 15802
spec 23 15685 1737
spec 15803 15686 15804
spec 15799 51 15805
subst 15780 15785 15782 15796 15806
subst 15780 15782 15772 15783 15807
refl 15776
law 15809
subst 15779 15775 15772 15808 15810
+ 15711 1
+ 454 15797
= 15812 15813
spec 15803 15693 15804
spec 15814 51 15815
subst 15771 15776 15773 15811 15816
subst 15771 15773 15752 15774 15817
refl 15767
law 15819
subst 15770 15766 15752 15818 15820
+ 15712 1
+ 454 15812
= 15822 15823
spec 15803 15694 15804
spec 15824 51 15825
subst 15751 15767 15753 15821 15826
subst 15751 15753 15743 15765 15827
refl 15747
law 15829
subst 15750 15746 15743 15828 15830
+ 15713 1
+ 5 15822
= 15832 15833
spec 22 15695 2424
spec 15834 51 15835
subst 15742 15747 15744 15831 15836
subst 15742 15744 15734 15745 15837
refl 15738
law 15839
subst 15741 15737 15734 15838 15840
+ 15714 1
+ 5 15832
= 15842 15843
spec 22 15696 2424
spec 15844 51 15845
subst 15733 15738 15735 15841 15846
subst 15733 15735 15725 15736 15847
refl 15729
law 15849
subst 15732 15728 15725 15848 15850
+ 15715 1
+ 5 15842
= 15852 15853
spec 22 15697 2424
spec 15854 51 15855
subst 15724 15729 15726 15851 15856
subst 15724 15726 15699 15727 15857
refl 15720
law 15859
subst 15723 15719 15699 15858 15860
+ 15716 1
+ 51 15852
= 15862 15863
spec 2369 15698 2370
spec 15864 51 15865
subst 15718 15720 15700 15861 15866
s 15699
= 1 15717
+ 15699 0
s 15870
+ 15716 0
s 15872
= 15873 208
add0 15699
law 15875
refl 15871
law 15877
subst 15874 15870 15699 15876 15878
addS 15699 0
law 15880
subst 15718 15871 15868 15879 15881
refl 15709
law 15883
subst 15869 15709 15868 15882 15884
= 15706 208
= 15705 1
+ 1 15685
+ 1 15888
+ 51 15889
* 246 15890
+ 5 454
+ 5 15892
+ 51 15893
* 2365 15894
= 15895 1
+ 1 15694
+ 15890 15897
+ 5 15711
+ 15894 15899
= 15900 1
+ 15889 15897
+ 51 15902
+ 15893 15899
+ 51 15904
= 15905 246
= 15904 1
+ 15888 15897
+ 1 15908
+ 15892 15899
+ 5 15910
= 15911 8
= 15910 1
+ 15685 15897
+ 1 15914
+ 454 15899
+ 5 15916
= 15917 8
+ 454 8
+ 5 15755
= 15919 15920
spec 15762 1 15763
spec 15921 15694 15922
refl 15915
law 15924
subst 15918 15914 15696 15923 15925
+ 15892 1
= 15927 15920
spec 22 15685 2424
spec 15928 15897 15929
subst 15913 15915 15697 15926 15930
refl 15909
law 15932
subst 15912 15908 15697 15931 15933
+ 15893 1
+ 5 15927
= 15935 15936
spec 22 15888 2424
spec 15937 15897 15938
subst 15907 15909 15698 15934 15939
refl 15903
law 15941
subst 15906 15902 15698 15940 15942
+ 15894 1
+ 51 15935
= 15944 15945
spec 2369 15889 2370
spec 15946 15897 15947
subst 15901 15903 15699 15943 15948
* 51 15890
* 1 15890
+ 15950 15951
* 51 15894
* 5 15894
+ 15953 15954
= 15955 1
+ 15890 15951
+ 15894 15954
= 15958 15944
= 15954 1
* 1 15889
+ 52 15961
* 5 15893
+ 12472 15963
= 15964 1
+ 1 15961
+ 5 15963
= 15967 8
= 15963 1
* 1 15888
+ 15685 15970
* 5 15892
+ 454 15972
= 15973 15755
* 5 8
+ 454 59
= 15975 15976
spec 73 1 12525
spec 15977 15685 15978
refl 15971
law 15980
subst 15974 15970 15693 15979 15981
spec 15977 15888 15978
subst 15969 15971 15694 15982 15983
refl 15966
law 15985
subst 15968 15961 15694 15984 15986
+ 1 15963
= 15964 15988
refl 15962
law 15990
subst 15989 52 1 12533 15991
subst 15965 15966 15897 15987 15992
spec 12540 15889 12541
subst 15960 15962 15897 15993 15994
refl 15957
law 15996
subst 15959 15951 15897 15995 15997
+ 1 15954
= 15955 15999
= 15953 1
* 51 15889
+ 14516 16002
* 51 15893
+ 14516 16004
= 16005 1
+ 51 16002
+ 51 16004
= 16008 246
= 16004 1
* 51 15888
+ 55 16011
* 51 15892
+ 247 16013
= 16014 1
+ 1 16011
+ 5 16013
= 16017 8
= 16013 1
* 51 15685
+ 55 16020
* 51 454
+ 247 16022
= 16023 1
+ 1 16020
+ 5 16022
= 16026 8
spec 56 15685 1737
refl 16025
law 16029
subst 16027 16020 15685 16028 16030
+ 1 16022
= 16023 16032
refl 16021
law 16034
subst 16033 55 1 13012 16035
subst 16024 16025 15888 16031 16036
spec 13872 1 13873
spec 13871 15685 16038
subst 16019 16021 15888 16037 16039
refl 16016
law 16041
subst 16018 16011 15888 16040 16042
+ 1 16013
= 16014 16044
refl 16012
law 16046
subst 16045 55 1 13012 16047
subst 16015 16016 15889 16043 16048
spec 13871 15888 16038
subst 16010 16012 15889 16049 16050
refl 16007
law 16052
subst 16009 16002 15889 16051 16053
+ 1 16004
= 16005 16055
refl 16003
law 16057
subst 16056 14516 51 14531 16058
subst 16006 16007 15890 16054 16059
spec 14538 15889 14539
subst 16001 16003 15890 16060 16061
refl 15952
law 16063
subst 16000 15950 15890 16062 16064
subst 15956 15957 15898 15998 16065
spec 12638 1 12639
spec 12637 15890 16067
subst 15896 15952 15898 16066 16068
subst 15896 15898 15699 15949 16069
* 246 15701
* 2365 15704
= 16072 12635
= 15704 1
* 246 246
* 2365 2365
= 16076 1
+ 246 15888
spec 2368 15888 2371
* 1 246
+ 14536 16080
* 51 2365
* 5 2365
+ 16082 16083
= 16084 1
+ 246 16080
+ 2365 16083
= 16087 2366
= 16083 1
+ 52 15685
+ 12472 454
+ 1 454
= 16091 16092
refl 16090
law 16094
subst 16093 52 1 12533 16095
spec 12540 1 12541
subst 16089 16090 15888 16096 16097
refl 16086
law 16099
subst 16088 16080 15888 16098 16100
+ 1 16083
= 16084 16102
= 16082 1
+ 14516 247
= 16105 1
+ 51 55
+ 51 247
= 16108 246
refl 16107
law 16110
subst 16109 55 1 13012 16111
+ 1 247
= 16105 16113
refl 14537
law 16115
subst 16114 14516 51 14531 16116
subst 16106 16107 246 16112 16117
spec 14538 1 14539
subst 16104 14537 246 16118 16119
refl 16081
law 16121
subst 16103 14536 246 16120 16122
subst 16085 16086 16078 16101 16123
spec 12637 246 16067
subst 16077 16081 16078 16124 16125
subst 16077 16078 15890 16079 16126
* 246 208
* 2365 6
= 16129 12635
refl 16128
law 16131
subst 16130 208 246 2397 16132
* 1 6
= 15704 16134
refl 15701
law 16136
subst 16135 208 246 2397 16137
subst 16074 16128 16075 16133 16138
subst 16074 16075 15890 16127 16139
refl 16071
law 16141
subst 16073 15701 15890 16140 16142
* 1 15704
= 15705 16144
refl 15702
law 16146
subst 16145 208 246 2397 16147
subst 15887 16071 15891 16143 16148
subst 15887 15891 15699 16070 16149
refl 15703
law 16151
subst 15886 15702 15699 16150 16152
subst 15708 15868 15709 15885 16153
subst 15708 15709 15700 15867 16154
subst 15707 15703 15700 16155 16152
+ 51 246
+ 51 15888
* 16157 16158
+ 51 2365
+ 51 15892
* 16160 16161
= 16162 1
+ 1 15897
+ 51 16164
+ 16158 16165
+ 5 15899
+ 51 16167
+ 16161 16168
= 16169 1
+ 15888 16165
+ 51 16171
+ 15892 16168
+ 51 16173
= 16174 246
= 16173 1
+ 15685 16165
+ 1 16177
+ 454 16168
+ 5 16179
= 16180 8
= 16179 1
+ 15685 16164
+ 51 16183
+ 454 16167
+ 51 16185
= 16186 246
= 16185 1
spec 15921 15897 15922
subst 16188 15915 15697 15926 16189
refl 16184
law 16191
subst 16187 16183 15697 16190 16192
spec 15757 16164 15764
subst 16182 16184 15725 16193 16194
refl 16178
law 16196
subst 16181 16177 15725 16195 16197
spec 15928 16165 15929
subst 16176 16178 15726 16198 16199
subst 16176 15726 15699 15727 16200
refl 16172
law 16202
subst 16175 16171 15699 16201 16203
+ 16161 1
+ 51 15927
= 16205 16206
spec 2369 15888 2370
spec 16207 16165 16208
subst 16170 16172 15700 16204 16209
* 51 16158
* 246 16158
+ 16211 16212
* 51 16161
* 2365 16161
+ 16214 16215
= 16216 1
+ 16158 16212
+ 16161 16215
= 16219 16205
= 16215 1
+ 1 15693
+ 16158 16222
+ 5 15710
+ 16161 16224
= 16225 1
+ 15888 16222
+ 51 16227
+ 15892 16224
+ 51 16229
= 16230 246
= 16229 1
+ 15685 16222
+ 1 16233
+ 454 16224
+ 5 16235
= 16236 8
spec 15921 15693 15922
refl 16234
law 16239
subst 16237 16233 15897 16238 16240
spec 15928 16222 15929
subst 16232 16234 16164 16241 16242
refl 16228
law 16244
subst 16231 16227 16164 16243 16245
spec 16207 16222 16208
subst 16226 16228 16165 16246 16247
* 1 16158
+ 16211 16249
* 5 16161
+ 16214 16251
= 16252 1
+ 16158 16249
+ 16161 16251
= 16255 16205
= 16251 1
+ 52 15970
+ 12472 15972
= 16259 1
+ 1 15970
+ 5 15972
= 16262 8
refl 16261
law 16264
subst 16263 15970 15693 15979 16265
+ 1 15972
= 16259 16267
refl 16258
law 16269
subst 16268 52 1 12533 16270
subst 16260 16261 16222 16266 16271
spec 12540 15888 12541
subst 16257 16258 16222 16272 16273
refl 16254
law 16275
subst 16256 16249 16222 16274 16276
+ 1 16251
= 16252 16278
= 16214 1
+ 14516 16011
+ 14516 16013
= 16282 1
+ 51 16011
+ 51 16013
= 16285 246
refl 16284
law 16287
subst 16286 16011 15888 16040 16288
= 16282 16044
refl 16281
law 16291
subst 16290 14516 51 14531 16292
subst 16283 16284 16158 16289 16293
spec 14538 15888 14539
subst 16280 16281 16158 16294 16295
refl 16250
law 16297
subst 16279 16211 16158 16296 16298
subst 16253 16254 16223 16277 16299
spec 12637 16158 16067
subst 16221 16250 16223 16300 16301
subst 16221 16223 16165 16248 16302
refl 16218
law 16304
subst 16220 16212 16165 16303 16305
+ 1 16215
= 16216 16307
refl 16213
law 16309
subst 16308 16211 16158 16296 16310
subst 16217 16218 16166 16306 16311
* 16160 1
+ 55 12635
= 16313 16314
spec 12638 246 12639
spec 16315 16158 16316
subst 16163 16213 16166 16312 16317
subst 16163 16166 15700 16210 16318
* 208 1
s 16320
* 16157 16321
* 16160 15690
= 16323 16313
= 15690 1
+ 15888 51
+ 15892 51
= 16327 1
+ 51 15685
+ 1 16329
spec 2408 15685 2410
+ 15685 51
+ 1 16332
+ 454 51
+ 5 16334
= 16335 8
= 15755 16092
spec 15 15685 1737
spec 16337 51 16338
refl 16333
law 16340
subst 16336 16332 16329 16339 16341
spec 15928 51 15929
subst 16328 16333 16330 16342 16343
subst 16328 16330 16158 16331 16344
s 15888
= 1 16327
+ 15888 0
s 16348
+ 15892 0
s 16350
= 16351 208
add0 15888
law 16353
refl 16349
law 16355
subst 16352 16348 15888 16354 16356
addS 15888 0
law 16358
subst 16328 16349 16346 16357 16359
refl 16326
law 16361
subst 16347 16326 16346 16360 16362
= 15690 208
= 15689 1
* 246 1
* 2365 5
= 16367 1
+ 55 15685
+ 247 454
= 16370 16092
refl 16369
law 16372
subst 16371 55 1 13012 16373
spec 12637 1 16067
subst 16368 16369 15888 16374 16375
= 15689 64
refl 16320
law 16378
subst 16377 208 246 2397 16379
subst 16365 16366 15888 16376 16380
refl 16321
law 16382
subst 16364 16320 15888 16381 16383
subst 16325 16346 16326 16363 16384
subst 16325 16326 16158 16345 16385
refl 16322
law 16387
subst 16324 16321 16158 16386 16388
* 1 15690
= 15691 16390
s 208
= 294 1
+ 246 51
+ 2365 51
= 16395 1
+ 51 2375
+ 51 2378
= 16398 246
refl 16397
law 16400
subst 16399 2375 246 2377 16401
spec 2368 51 2371
subst 16396 16397 16157 16402 16403
s 246
= 1 16395
+ 246 0
s 16407
+ 2365 0
s 16409
= 16410 208
add0 246
law 16412
refl 16408
law 16414
subst 16411 16407 246 16413 16415
addS 246 0
law 16417
subst 16396 16408 16405 16416 16418
refl 16394
law 16420
subst 16406 16394 16405 16419 16421
= 294 208
refl 16392
law 16424
subst 16423 208 246 2397 16425
subst 16393 16405 16394 16422 16426
subst 16393 16394 16157 16404 16427
* 16392 16321
refl 16429
law 16430
subst 16391 16392 16157 16428 16431
subst 15692 16322 16159 16389 16432
subst 15692 16159 15700 16319 16433
subst 15692 15700 15703 16156 16434
subst 15688 208 5 6822 16435
mp 15681 15682 16436
intro 16437
mp 15678 1737 16438
intro 16439
gen 16440
mp 211 6815 16441
intro 16442
dne 16443
intro 16444
gen 16445
mp 462 15672 16446
intro 16447
spec 213 1 1737
mp 207 16449 4933
intro 16450
gen 16451
mp 453 16448 16452
intro 16453
imp 440 89
all 16455
= 11094 17
imp 16457 89
all 16458
imp 16459 89
imp 16460 89
imp 726 16461
imp 16462 89
imp 16463 89
all 16464
imp 16465 89
* 208 5
spec 430 16467 1737
spec 16466 17 16468
imp 734 89
all 16470
imp 16471 89
spec 16470 1 1737
imp 11101 734
* 496 1
+ 16475 5
= 16476 281
imp 16477 89
all 16478
imp 16479 89
imp 16480 89
imp 8600 16481
imp 16482 89
imp 16483 8609
all 16484
= 433 629
imp 16486 89
all 16487
imp 16488 89
imp 16489 89
imp 271 16490
imp 16491 89
= 629 273
imp 16493 89
all 16494
imp 16495 89
imp 16496 89
imp 271 16497
imp 16498 89
imp 16492 16499
all 16500
all 16501
spec 444 127 1737
spec 16502 17 16503
spec 16485 5 16504
spec 16474 1 16505
mp 440 16506 1737
mp 280 16473 16507
intro 16508
mp 16472 1737 16509
intro 16510
gen 16511
mp 16456 16469 16512
intro 16513
dne 16514
gen 16515
gen 16516
gen 16517
mp 451 16454 16518
intro 16519
mp 439 1737 11240
intro 16521
dne 16522
mp 271 1737 16523
mp 437 1737 1737
intro 16525
intro 16526
mp 439 1737 16527
intro 16528
dne 16529
spec 575 1 1737
= 1 11253
subst 16532 433 142 1737 11261
subst 4634 433 273 11262 16533
mp 274 16531 16534
intro 16535
mp 577 1737 16536
intro 16537
gen 16538
mp 436 16530 16539
intro 16540
dne 16541
mp 277 16524 16542
intro 16543
intro 16544
gen 16545
gen 16546
gen 16547
gen 16548
mp 445 16520 16549
intro 16550
= 419 183
imp 16552 89
all 16553
imp 16554 89
imp 16555 89
imp 417 16556
imp 16557 89
imp 16558 89
all 16559
imp 16560 89
imp 429 16561
all 16562
= 6827 0
imp 16564 89
all 16565
imp 16566 89
imp 16567 89
imp 6826 16568
imp 16569 89
imp 16570 89
all 16571
imp 16572 89
ind 429
+ 58 0
= 16575 0
imp 16576 89
all 16577
imp 16578 89
imp 16579 89
imp 350 16580
imp 16581 89
spec 16571 0 1737
mp 350 1737 14916
* 208 0
+ 16585 0
= 16586 0
spec 16577 0 1737
* 6 0
+ 16589 0
= 16590 1
mul0 208
law 16592
add0 16585
law 16594
subst 16591 16585 0 16593 16595
mp 16587 16588 16596
intro 16597
mp 16579 16584 16598
intro 16599
mp 16582 16583 16600
intro 16601
mp 16573 16574 16602
+ 681 5
= 16604 413
imp 16605 89
all 16606
imp 16607 89
imp 16608 89
imp 3678 16609
imp 16610 89
imp 16611 89
all 16612
imp 16613 89
mp 423 1737 1737
intro 16615
intro 16616
mp 425 1737 16617
intro 16618
dne 16619
+ 11293 5
= 16621 671
imp 16622 89
all 16623
imp 16624 89
imp 16625 89
imp 6853 16626
imp 16627 89
imp 16628 89
all 16629
imp 16630 89
= 6 413
imp 16632 89
= 8836 671
imp 16634 89
all 16635
imp 16636 89
+ 681 183
= 16638 413
imp 16639 89
all 16640
imp 16641 89
imp 16642 89
imp 16637 16643
imp 16644 89
spec 16629 6 1737
imp 7652 89
= 941 5
imp 16648 89
all 16649
imp 16650 89
imp 16647 16651
imp 3694 16652
spec 225 6 1737
spec 16653 413 16654
mp 10440 16655 1737
mp 16633 16656 1737
mp 16637 1737 16657
+ 418 6
= 16659 183
spec 16640 1 1737
+ 678 183
= 16662 1
s 419
s 11283
= 16665 208
refl 16664
law 16667
subst 16666 419 17 1737 16668
addS 418 5
law 16670
subst 16663 16664 183 16669 16671
mp 16660 16661 16672
intro 16673
mp 16642 16658 16674
intro 16675
mp 16645 16646 16676
intro 16677
mp 16631 1737 16678
intro 16679
+ 681 0
= 16681 413
imp 16682 89
all 16683
imp 16684 89
imp 16685 89
imp 4571 16686
imp 16687 89
spec 16629 0 1737
spec 350 127 1737
mp 4571 1737 16690
* 413 208
+ 16692 0
= 16693 183
spec 16683 208 1737
+ 11707 0
= 16696 1
+ 418 413
= 11552 1
+ 64 1
+ 64 183
= 16700 16701
= 1 671
= 1 183
subst 16704 6 413 1737 7663
refl 413
law 16706
subst 16703 413 6 16705 16707
+ 58 6
refl 16709
law 16710
subst 16702 6 413 16708 16711
subst 16699 16659 183 16672 16712
mulS 413 1
law 16714
add0 16692
law 16716
subst 16697 16692 16698 16715 16717
subst 16697 16698 183 16713 16718
mp 16694 16695 16719
intro 16720
mp 16685 16691 16721
intro 16722
mp 16688 16689 16723
intro 16724
mp 16631 1737 16725
intro 16726
mp 16633 16680 16727
intro 16728
dne 16729
mp 16631 1737 16730
intro 16731
gen 16732
mp 422 16620 16733
intro 16734
dne 16735
intro 16736
mp 425 1737 11443
intro 16738
dne 16739
mp 417 16737 16740
mp 16614 1737 16741
intro 16742
gen 16743
mp 428 1737 16744
intro 16745
dne 16746
intro 16747
gen 16748
mp 16563 16603 16749
gen 16750
mp 431 16551 16751
intro 16752
= 8 413
imp 16754 89
all 16755
imp 16756 89
imp 16757 398
imp 359 16758
all 16759
imp 16760 402
imp 16761 89
imp 16762 89
imp 359 16763
imp 16764 89
imp 16765 89
all 16766
imp 16767 89
imp 410 16768
all 16769
imp 1189 398
imp 359 16771
all 16772
imp 16773 215
imp 16774 89
imp 16775 89
imp 359 16776
imp 16777 89
imp 16778 89
all 16779
imp 16780 89
ind 410
= 59 183
imp 16783 89
all 16784
imp 16785 89
imp 1189 16786
imp 359 16787
all 16788
imp 117 89
imp 16789 16790
imp 16791 89
imp 16792 89
imp 350 16793
imp 16794 89
spec 16779 208 1737
= 246 0
imp 16797 89
all 16798
imp 16799 89
spec 196 0 1737
spec 4580 1 4581
spec 4579 0 16802
mp 359 16803 1737
mp 1189 16804 1737
mp 16800 16801 16805
intro 16806
dne 16807
intro 16808
intro 16809
gen 16810
mp 16789 1737 16811
mp 117 16812 11076
intro 16813
mp 16792 16584 16814
intro 16815
mp 16795 16796 16816
intro 16817
mp 16781 16782 16818
= 8 671
imp 16820 89
all 16821
imp 16822 89
imp 16823 398
imp 359 16824
all 16825
imp 745 89
imp 16826 16827
imp 16828 89
imp 16829 89
imp 359 16830
imp 16831 89
imp 16832 89
all 16833
imp 16834 89
* 5 183
= 246 16836
imp 16837 89
all 16838
imp 16839 89
* 17 413
= 59 16841
imp 16842 89
all 16843
imp 16844 89
imp 16757 16845
imp 359 16846
all 16847
= 128 16836
imp 16849 89
all 16850
imp 16851 89
imp 16852 89
imp 16848 16853
imp 16854 89
imp 16855 89
imp 16840 16856
imp 16857 89
spec 16833 16134 1737
spec 366 1 1737
spec 365 6 16860
mp 359 16861 1737
spec 350 5 1737
mp 4953 16862 16863
mp 16840 1737 16864
imp 16704 89
spec 2865 183 2867
imp 478 289
imp 359 16868
spec 16869 1 1737
mp 359 16870 1737
spec 381 17 3679
spec 224 183 11804
mp 16757 16873 1737
mp 16866 16874 1737
mp 417 16872 16875
mp 394 16871 16876
mp 398 16867 16877
mp 16845 1737 16878
intro 16879
= 64 16836
spec 16843 5 1737
= 2960 16841
subst 1153 1 183 1737 4930
* 1 413
= 418 16885
spec 66 183 1737
spec 16886 5 16887
subst 16883 183 1 16884 16888
mp 16881 16882 16889
intro 16890
mp 16845 1737 16891
intro 16892
mp 16866 16880 16893
intro 16894
dne 16895
intro 16896
intro 16897
gen 16898
mp 16848 1737 16899
= 8 16836
imp 16901 89
all 16902
imp 16903 89
spec 10238 1 10239
spec 11952 16134 16905
mp 136 16906 1737
spec 389 1 1737
spec 388 6 16908
mp 4953 16909 16863
mp 16904 16907 16910
mp 16852 16900 16911
intro 16912
mp 16855 16865 16913
intro 16914
mp 16858 16859 16915
intro 16916
intro 16917
mp 136 1737 1737
intro 16919
intro 16920
mp 403 1737 16921
intro 16922
dne 16923
mp 136 16918 16924
intro 16925
mp 401 1737 1737
intro 16927
intro 16928
mp 403 1737 16929
intro 16930
dne 16931
mp 401 16926 16932
intro 16933
mp 404 1737 1737
intro 16935
intro 16936
mp 406 1737 16937
intro 16938
dne 16939
mp 404 16934 16940
intro 16941
mp 406 1737 10406
intro 16943
dne 16944
mp 359 16942 16945
intro 16946
mp 407 16947 1737
mp 16835 1737 16948
intro 16949
gen 16950
mp 409 1737 16951
intro 16952
dne 16953
intro 16954
gen 16955
mp 16770 16819 16956
gen 16957
mp 412 16753 16958
intro 16959
+ 2880 1
= 16961 69
imp 16962 89
all 16963
imp 16964 89
= 25 2880
imp 16966 89
all 16967
imp 16968 89
= 128 13285
imp 16970 89
all 16971
imp 16972 89
+ 13285 1
= 16974 5
imp 16975 89
all 16976
imp 16977 89
imp 16978 136
imp 16973 16979
spec 11953 12472 11954
spec 16980 59 16981
= 5 12472
spec 11807 12472 11808
= 1 2880
refl 12472
law 16986
subst 16985 12472 5 12497 16987
mp 16983 16984 16988
mp 16969 16982 16989
= 16974 163
imp 16991 89
all 16992
imp 16993 89
imp 359 16994
imp 3563 16995
= 162 1337
imp 16997 89
all 16998
imp 16999 89
imp 123 17000
imp 12001 17001
all 17002
= 4159 163
imp 17004 89
all 17005
imp 17006 89
imp 123 17007
imp 4624 17008
all 17009
all 17010
spec 172 5 1737
spec 17011 5 17012
spec 17003 51 17013
spec 16996 1 17014
mp 3559 17015 3585
mp 359 17016 1737
mp 16965 16990 17017
intro 17018
gen 17019
gen 17020
mp 390 16960 17021
intro 17022
+ 2413 1
= 17024 2378
imp 17025 89
all 17026
imp 17027 89
= 6335 18
imp 17029 89
all 17030
imp 17031 89
imp 17032 11950
all 17033
spec 181 5 1737
spec 17034 1 17035
spec 179 51 17036
= 184 2378
imp 17038 89
all 17039
imp 17040 89
= 17024 183
imp 17042 89
all 17043
imp 17044 89
+ 13436 1
= 17046 413
imp 17047 89
all 17048
imp 17049 89
= 17046 5
imp 17051 89
all 17052
imp 17053 89
imp 3694 17054
imp 17050 17055
+ 12646 1
= 17057 17
imp 17058 89
all 17059
imp 17060 89
= 17057 5
imp 17062 89
all 17063
imp 17064 89
imp 123 17065
imp 17061 17066
all 17067
spec 140 2378 1737
spec 17068 6 17069
spec 17056 2375 17070
= 2378 6
imp 14944 17054
spec 125 2378 1737
spec 17073 6 17074
subst 16704 6 2365 14957 7663
subst 14944 2365 6 17076 2418
mp 17072 17075 17077
mp 17045 17071 17078
= 7 2378
imp 17080 89
all 17081
imp 17082 89
imp 201 3694
imp 4642 17084
spec 8017 208 8018
spec 17085 2375 17086
mp 188 17087 1737
= 208 2375
imp 2374 201
spec 125 208 1737
spec 17090 2375 17091
subst 2379 2375 246 2377 2395
subst 2374 246 2375 17093 2397
mp 17089 17092 17094
mp 17083 17088 17095
mp 17041 17079 17096
mp 17028 17037 17097
intro 17098
gen 17099
gen 17100
mp 383 17023 17101
intro 17102
= 1339 463
imp 17104 89
all 17105
imp 17106 89
* 127 64
= 17108 69
spec 17105 64 1737
* 142 2703
= 17111 1
* 368 5
* 1337 17
= 17114 2960
refl 17113
law 17116
subst 17115 368 17 1737 17117
= 1 17114
spec 3490 5 3491
subst 17119 17113 17108 17120 17117
subst 17112 17113 69 17118 17121
mp 17109 17110 17122
intro 17123
mp 17107 1737 17124
intro 17125
gen 17126
mp 371 1737 17127
intro 17128
dne 17129
intro 17130
gen 17131
gen 17132
gen 17133
mp 380 17103 17134
intro 17135
+ 14516 1
= 17137 69
imp 17138 89
all 17139
imp 17140 89
= 246 14516
imp 17142 89
all 17143
imp 17144 89
= 17137 5
imp 17146 89
all 17147
imp 17148 89
imp 17149 359
imp 17145 17150
spec 4580 14516 4581
spec 17151 59 17152
= 51 14516
= 51 1
imp 17155 359
spec 125 51 1737
spec 17156 14516 17157
= 1 14516
refl 14516
law 17160
subst 17159 14516 51 14531 17161
mp 17154 17158 17162
mp 17145 17153 17163
= 17137 163
imp 17165 89
all 17166
imp 17167 89
imp 359 17168
imp 604 17169
= 12012 1337
imp 17171 89
all 17172
imp 17173 89
imp 123 17174
imp 474 17175
all 17176
spec 12027 5 12028
spec 17177 51 17178
spec 17170 1 17179
mp 355 17180 1737
mp 359 17181 1737
mp 17141 17164 17182
intro 17183
intro 17184
gen 17185
gen 17186
mp 367 17136 17187
intro 17188
gen 4959
mp 351 17189 17190
intro 17191
= 0 254
imp 17193 89
all 17194
imp 17195 89
imp 17196 89
imp 252 17197
imp 17198 89
= 0 304
imp 17200 89
all 17201
imp 17202 89
imp 17203 89
imp 302 17204
imp 17205 89
imp 2766 17206
imp 2766 89
= 0 318
imp 17209 89
all 17210
imp 17211 89
imp 17212 89
imp 317 17213
imp 17214 89
imp 17208 17215
imp 17216 89
imp 17207 17217
imp 17218 89
imp 10468 17219
imp 265 17220
all 17221
all 17222
imp 17199 89
imp 17223 17224
imp 17225 89
imp 17226 89
imp 17199 17227
imp 17228 89
imp 17229 89
all 17230
imp 17231 89
spec 343 0 1737
* 51 0
s 17234
= 246 17235
imp 17236 89
all 17237
imp 17238 89
* 1 17235
+ 17240 0
= 0 17241
imp 17242 89
all 17243
imp 17244 89
imp 17245 89
imp 17239 17246
imp 17247 89
* 183 0
s 17249
= 7 17250
imp 17251 89
all 17252
imp 17253 89
* 1 17250
+ 17255 5
= 0 17256
imp 17257 89
all 17258
imp 17259 89
imp 17260 89
imp 17254 17261
imp 17262 89
* 296 0
s 17264
= 295 17265
imp 17266 89
all 17267
imp 17268 89
* 1 17265
+ 17270 6
= 0 17271
imp 17272 89
all 17273
imp 17274 89
imp 17275 89
imp 17269 17276
imp 17277 89
imp 897 17278
= 7 17265
imp 17280 89
all 17281
imp 17282 89
+ 17270 5
= 0 17284
imp 17285 89
all 17286
imp 17287 89
imp 17288 89
imp 17283 17289
imp 17290 89
imp 898 17291
imp 17292 89
imp 17279 17293
imp 17294 89
imp 17263 17295
imp 265 17296
all 17297
all 17298
imp 17248 89
imp 17299 17300
imp 17301 89
imp 17302 89
imp 17248 17303
imp 17304 89
spec 17230 0 1737
+ 51 0
= 17307 17235
spec 17237 0 1737
= 17307 1
= 1 17235
= 17235 208
mul0 51
law 17313
refl 17235
law 17315
subst 17312 17234 0 17314 17316
subst 17311 17235 51 17317 17316
add0 51
law 17319
subst 17310 51 17235 17318 17320
mp 17308 17309 17321
intro 17322
mp 17239 1737 17323
* 0 17235
+ 17325 0
= 0 17326
spec 17243 0 1737
= 1 17326
= 17326 1
+ 0 0
add0 0
law 17332
= 17326 2381
= 17325 1
* 0 51
spec 49 51 1737
= 17325 48
refl 17325
law 17339
subst 17338 17235 51 17317 17340
subst 17335 17336 0 17337 17341
refl 17326
law 17343
subst 17334 17325 0 17342 17344
subst 17330 17331 0 17333 17345
subst 17329 17326 0 17346 17344
mp 17327 17328 17347
intro 17348
mp 17245 17324 17349
intro 17350
mp 17248 1737 17351
mp 17299 1737 10496
mp 17248 17353 17351
intro 17354
mp 17302 17352 17355
intro 17356
mp 17305 17306 17357
intro 17358
mp 17232 17233 17359
intro 17360
gen 17361
mp 346 17192 17362
intro 17363
imp 132 89
= 236 235
= 235 3335
imp 17367 3750
imp 14921 17368
= 3335 236
imp 17370 1448
imp 11950 17371
all 17372
spec 241 5 1737
spec 17373 17 17374
spec 17369 1 17375
imp 16827 478
spec 221 17 1737
spec 17377 5 17378
mp 17365 17379 1737
mp 490 17376 17380
* 127 6
= 1 17382
refl 235
law 17384
subst 17383 235 236 1737 17385
mp 17366 17381 17386
subst 1237 5 17 17387 3301
mp 37 1737 17388
intro 17389
= 3335 235
imp 17391 7535
imp 147 17392
* 142 208
= 17394 236
imp 17395 4379
imp 6354 17396
all 17397
spec 241 17 1737
spec 17398 5 17399
spec 17393 1 17400
mp 132 17401 1737
mp 237 17402 1737
mp 37 1737 17403
intro 17404
mp 17365 17390 17405
intro 17406
dne 17407
intro 17408
gen 17409
gen 17410
gen 17411
mp 245 17364 17412
intro 17413
= 16134 0
= 142 143
= 1 12650
refl 4102
law 17418
subst 17417 4102 127 4104 17419
subst 17416 0 1 4931 17420
subst 6447 128 17 1737 17421
intro 17422
= 16700 0
= 13116 0
imp 17425 206
spec 233 64 1737
spec 17426 1 17427
+ 2703 5
= 17429 1
= 1 16836
mulS 1 5
law 17432
refl 16134
law 17434
subst 17431 16134 16700 17433 17435
subst 17430 16134 0 1737 17436
mp 17424 17428 17437
mp 206 17423 17438
intro 17439
+ 17382 16134
+ 17382 0
= 17441 17442
+ 1 16836
= 17444 2381
= 16836 0
imp 17445 17446
+ 1 16841
= 17448 13
= 16841 5
imp 17449 17450
all 17451
spec 46 16134 1737
spec 17452 0 17453
spec 17447 17382 17454
* 142 183
+ 17456 16836
= 17457 1
* 128 6
* 6201 183
= 17460 1
* 17 6
* 127 183
= 17463 1
+ 17456 0
= 1 17465
add0 17382
law 17467
refl 17442
law 17469
subst 17466 17442 17382 17468 17470
= 1 17456
refl 17382
law 17473
subst 17472 17382 17462 1737 17474
subst 17464 17382 17442 17471 17475
* 1 183
= 17460 17477
refl 17459
law 17479
subst 17478 128 17 1737 17480
subst 17461 17462 17442 17476 17481
+ 3070 127
+ 64 17483
+ 1 17484
= 1 17460
* 5853 2365
+ 5 142
* 17488 14928
= 17489 1
+ 1 64
+ 17491 17483
+ 15179 1
+ 5 13116
= 17493 17494
spec 22 64 2424
spec 17495 17483 17496
* 1 2365
* 127 2365
+ 17498 17499
* 5 14928
* 142 14928
+ 17501 17502
= 17503 1
+ 17491 17499
+ 15179 17502
= 17506 17493
= 17502 1
+ 127 3070
spec 5440 3070 5441
+ 13285 163
+ 2908 161
= 17512 1
+ 127 163
+ 142 161
= 17515 143
refl 17514
law 17517
subst 17516 163 3070 3384 17518
= 17512 15481
spec 53 127 1737
refl 17511
law 17522
subst 17520 13285 127 17521 17523
subst 17513 17514 17509 17519 17524
* 142 246
+ 2908 1339
= 17526 17527
spec 15249 51 15250
spec 17528 5 17529
subst 17508 17511 17509 17525 17530
subst 17508 17509 17483 17510 17531
refl 17505
law 17533
subst 17507 17499 17483 17532 17534
+ 1 17502
= 17503 17536
= 17501 1
+ 52 64
+ 12472 2703
+ 1 2703
= 17540 17541
refl 17539
law 17543
subst 17542 52 1 12533 17544
spec 12540 5 12541
subst 17538 17539 17491 17545 17546
refl 17500
law 17548
subst 17537 17498 17491 17547 17549
subst 17504 17505 17492 17535 17550
* 17488 1
+ 59 1339
= 17552 17553
spec 79 127 12551
spec 17554 2365 17555
subst 17490 17500 17492 17551 17556
subst 17490 17492 17485 17497 17557
* 5853 6
* 17488 183
= 17560 17552
refl 17559
law 17562
subst 17561 6 2365 14957 17563
spec 5440 1 5441
subst 17478 128 5853 17565 17480
subst 17461 17559 17487 17564 17566
subst 17461 17487 17485 17558 17567
subst 17486 17459 17485 17568 17480
+ 17483 17491
+ 1565 142
+ 17571 15179
= 17572 1
+ 64 127
+ 1 17574
+ 3070 17575
+ 2703 142
+ 5 17577
+ 1565 17578
= 17579 1
+ 3070 17574
+ 1 17581
+ 1565 17577
+ 5 17583
= 17584 8
+ 1565 13116
+ 2703 14397
= 17586 17587
spec 15373 64 15374
spec 17588 127 17589
refl 17582
law 17591
subst 17585 17581 17484 17590 17592
spec 15373 1 15374
spec 14399 17574 17594
subst 17580 17582 17485 17593 17595
+ 127 17491
+ 3070 17597
+ 142 15179
+ 1565 17599
= 17600 14397
= 17599 1
+ 127 64
+ 1 17603
+ 142 2703
+ 5 17605
= 17606 8
spec 5440 64 5441
refl 17604
law 17609
subst 17607 17603 17574 17608 17610
spec 12887 64 12888
subst 17602 17604 17575 17611 17612
refl 17598
law 17614
subst 17601 17597 17575 17613 17615
+ 17571 1
+ 1565 143
= 17617 17618
+ 3028 5
+ 17620 1
= 17621 15369
all 17622
spec 23 3070 1737
spec 17623 127 17624
spec 17619 17491 17625
subst 17573 17598 17576 17616 17626
subst 17573 17576 17485 17596 17627
+ 17483 16134
+ 17571 16836
= 17630 17617
= 16836 1
= 16836 59
subst 17633 6 2365 14957 17435
subst 17632 17498 17491 17547 17634
refl 17629
law 17636
subst 17631 16134 17491 17635 17637
= 17457 17444
= 17456 1
= 17456 1339
subst 17641 6 2365 14957 17474
subst 17640 17499 17483 17532 17642
refl 17441
law 17644
subst 17639 17382 17483 17643 17645
subst 17458 17629 17570 17638 17646
subst 17458 17570 17485 17628 17647
subst 17458 17485 17459 17569 17648
subst 17458 17459 17442 17482 17649
mp 17443 17455 17650
mp 17415 17440 17651
mp 7535 1737 17652
intro 17653
gen 17654
mp 131 1737 17655
intro 17656
dne 17657
intro 17658
intro 17659
gen 17660
gen 17661
gen 17662
mp 242 17414 17663
intro 17664
+ 5 208
= 17666 0
= 208 0
imp 17667 17668
imp 232 17669
all 17670
= 2381 0
imp 17672 4907
ind 232
mp 17673 17674 4923
= 9 0
nz 8
law 17677
s 18
= 17679 1
+ 17 6
= 1 17681
addS 5 1
law 17683
refl 17666
law 17685
subst 17682 17666 9 17684 17686
subst 17680 17666 0 1737 17687
mp 17676 17678 17688
intro 17689
dne 17690
intro 17691
intro 17692
gen 17693
mp 17671 17675 17694
gen 17695
mp 234 17665 17696
intro 17697
spec 8017 1 8018
spec 3696 5 17699
spec 9176 1 9177
mp 123 17701 1737
mp 202 17702 1737
mp 201 17700 17703
mp 219 17704 1737
mp 10477 10478 17705
intro 17706
dne 17707
intro 17708
intro 17709
gen 17710
gen 17711
mp 230 17698 17712
intro 17713
mp 207 16449 1737
= 672 127
imp 17716 89
all 17717
imp 17718 89
spec 17717 1 1737
+ 671 5
= 17721 1
= 1 148
refl 150
law 17724
subst 17723 150 17 1737 17725
subst 1217 17 150 17726 2208
= 17721 143
+ 51 5853
+ 127 208
+ 142 6
= 1 17731
= 17731 1
+ 127 246
+ 142 2365
= 17735 1
+ 51 128
+ 51 6201
= 17738 246
refl 17737
law 17740
subst 17739 128 5853 17565 17741
+ 142 246
+ 51 143
= 17743 17744
spec 12877 51 12878
spec 17745 1 17746
subst 17736 17737 17729 17742 17747
= 17731 143
refl 17730
law 17750
subst 17749 208 246 2397 17751
subst 17733 17734 17729 17748 17752
subst 17732 17730 17729 17753 17751
+ 13240 1
+ 12617 5
= 17756 1
+ 12617 1
= 17758 17744
spec 2369 127 2370
spec 17759 1 17760
subst 17757 17737 17729 17742 17761
= 17721 13
refl 775
law 17764
subst 17763 413 13240 13451 17765
subst 17722 17755 17729 17762 17766
subst 17722 17729 17730 17754 17767
subst 17728 208 5 6822 17768
subst 17722 150 17 17727 17769
mp 3687 17720 17770
intro 17771
mp 17719 1737 17772
intro 17773
gen 17774
mp 211 17715 17775
intro 17776
dne 17777
mp 3690 1737 17778
intro 17779
= 127 128
= 1 4102
refl 14945
law 17783
subst 17782 14945 17 15319 17784
subst 17781 0 1 4931 17785
subst 4357 25 5 1737 17786
mp 37 1737 17787
intro 17788
dne 17789
mp 3690 1737 17790
intro 17791
mp 207 17780 17792
intro 17793
dne 17794
mp 3690 1737 17795
intro 17796
gen 17797
mp 122 1737 17798
intro 17799
dne 17800
intro 17801
intro 17802
gen 17803
gen 17804
mp 226 17714 17805
intro 17806
imp 201 89
= 8 183
imp 17809 89
all 17810
imp 17811 89
imp 17808 17812
all 17813
imp 221 17814
all 17815
imp 112 89
imp 17817 1189
all 17818
ind 221
mp 112 1737 4860
intro 17821
dne 17822
intro 17823
gen 17824
mp 17819 17820 17825
spec 190 1 1737
spec 189 17 17827
spec 17377 1 1737
imp 745 4603
spec 190 17 1737
spec 17830 1 17831
mp 136 17832 1737
subst 4575 208 5 6822 17833
mp 3690 1737 17834
intro 17835
mp 402 17829 17836
mp 394 17828 17837
subst 16823 208 5 6822 17838
mp 3594 1737 17839
intro 17840
gen 17841
mp 211 17715 17842
intro 17843
dne 17844
mp 17812 1737 17845
intro 17846
spec 112 6 1737
subst 16757 0 1 4931 17848
mp 17812 1737 17849
intro 17850
mp 207 17847 17851
intro 17852
dne 17853
intro 17854
gen 17855
intro 17856
gen 17857
mp 17816 17826 17858
mp 222 17807 17859
intro 17860
imp 17668 89
= 6 208
imp 17863 89
all 17864
imp 17865 89
imp 17862 17866
imp 213 17867
all 17868
imp 4907 89
= 0 208
imp 17871 89
all 17872
imp 17873 89
imp 17870 17874
ind 213
mp 4907 1737 3722
intro 17877
dne 17878
intro 17879
mp 17875 17876 17880
= 208 208
spec 17864 1 1737
refl 208
law 17884
mp 17882 17883 17885
intro 17886
intro 17887
intro 17888
gen 17889
mp 17869 17881 17890
mp 214 17861 17891
intro 17892
mp 201 17700 1737
spec 125 1 1737
spec 124 5 17895
subst 1237 5 1 1737 3301
mp 1153 17896 17897
mp 219 17894 17898
mp 10477 10478 17899
intro 17900
intro 17901
gen 17902
gen 17903
mp 205 17893 17904
intro 17905
nz 1
law 17907
= 17666 2383
+ 1 6
= 17910 2381
= 6 0
imp 17911 17912
+ 1 183
= 17914 13
= 183 5
imp 17915 17916
all 17917
spec 46 208 1737
spec 17918 0 17919
spec 17913 5 17920
= 17681 1
= 1 14945
refl 2383
law 17924
subst 17923 2383 5 5358 17925
subst 14927 5 2383 17926 1737
+ 17 2365
= 17928 1
+ 17 246
= 17930 14937
spec 12721 51 12722
spec 17931 1 17932
subst 17929 2367 2359 14935 17933
= 17681 25
subst 17935 208 246 2397 17686
subst 17922 2407 2359 17934 17936
subst 17922 2359 7 14962 17937
subst 17922 7 2383 17927 17938
mp 17909 17921 17939
mp 17668 17908 17940
mp 89 1737 17941
intro 17942
gen 17943
mp 194 1737 17944
intro 17945
dne 17946
intro 17947
gen 17948
mp 197 17906 17949
intro 17950
spec 4640 1 1737
+ 413 5
= 17953 208
= 1 150
refl 25
law 17956
subst 17955 25 5 1737 17957
subst 1237 5 25 17958 3301
= 17953 1
+ 51 42
s 25
s 150
= 1 17963
= 17963 1
+ 42 51
+ 5818 51
= 17967 1
+ 1 14928
spec 2408 17 2410
+ 1 2413
+ 5 13436
= 17972 8
refl 17971
law 17974
subst 17973 2413 14928 15314 17975
+ 5818 1
= 17977 12719
spec 22 17 2424
spec 17978 51 17979
subst 17968 17971 17969 17976 17980
subst 17968 17969 17961 17970 17981
s 42
= 1 17967
+ 42 0
s 17985
+ 5818 0
s 17987
= 17988 208
add0 42
law 17990
refl 17986
law 17992
subst 17989 17985 42 17991 17993
addS 42 0
law 17995
subst 17968 17986 17983 17994 17996
refl 17966
law 17998
subst 17984 17966 17983 17997 17999
= 17963 208
refl 17962
law 18002
subst 18001 25 42 5856 18003
subst 17965 17983 17966 18000 18004
subst 17965 17966 17961 17982 18005
subst 17964 17962 17961 18006 18003
+ 13240 5
= 18008 1
+ 51 150
= 18010 246
refl 14937
law 18012
subst 18011 25 42 5856 18013
= 17755 17737
spec 2369 17 2370
spec 18015 1 18016
subst 18009 14937 17961 18014 18017
= 17953 13
refl 184
law 18020
subst 18019 183 14928 15329 18021
subst 17960 14936 17961 18018 18022
subst 17960 17961 17962 18007 18023
subst 17954 25 5 17959 18024
mp 185 17952 18025
intro 18026
mp 4642 1737 18027
intro 18028
gen 18029
mp 122 1737 18030
intro 18031
dne 18032
intro 18033
gen 18034
gen 18035
mp 191 17951 18036
intro 18037
spec 145 1 1737
+ 128 5
= 18040 18
= 6335 128
= 6201 127
imp 18042 18043
= 9933 8
= 9932 5
imp 18045 18046
all 18047
spec 40 128 1737
spec 18048 17 18049
spec 18044 5 18050
+ 6201 17
= 18052 1
+ 1 5818
+ 148 5
= 1 18055
= 18055 1
+ 6120 5
= 18058 1
+ 5 5853
spec 32 127 12737
+ 17 6201
= 18062 25
refl 12719
law 18064
subst 18063 128 5853 17565 18065
+ 6120 1
+ 17 143
= 18067 18068
spec 12381 127 12382
spec 18069 1 18070
subst 18059 12719 18060 18066 18071
subst 18059 18060 18054 18061 18072
= 18055 13
refl 174
law 18075
subst 18074 150 5818 6145 18076
subst 18057 17977 18054 18073 18077
subst 18056 174 18054 18078 18076
+ 5853 5
+ 17488 17
= 18081 1
+ 1 150
+ 5 148
= 18084 8
refl 18083
law 18086
subst 18085 150 5818 6145 18087
+ 17488 1
= 18089 12886
spec 22 127 2424
spec 18090 5 18091
subst 18082 18083 18054 18088 18092
= 18052 42
refl 18040
law 18095
subst 18094 128 5853 17565 18096
subst 18053 18080 18054 18093 18097
subst 18053 18054 174 18079 18098
subst 18053 174 18 1737 18099
mp 18041 18051 18100
mp 129 18039 18101
intro 18102
mp 147 1737 18103
intro 18104
gen 18105
mp 177 1737 18106
intro 18107
dne 18108
intro 18109
gen 18110
gen 18111
gen 18112
mp 182 18038 18113
intro 18114
+ 3339 1
= 18116 161
imp 18117 89
all 18118
imp 18119 89
* 281 142
+ 18121 1
= 18122 3339
imp 18123 89
all 18124
imp 18125 89
+ 3070 1339
+ 3339 18127
= 18128 161
spec 18124 18127 1737
+ 1565 64
+ 18121 18131
= 18132 2707
= 1 12269
refl 586
law 18135
subst 18134 586 142 1737 18136
subst 4171 142 586 18137 4766
* 12269 5
+ 1565 18139
+ 18121 18140
* 12269 1
= 18141 18142
= 1 6201
refl 128
law 18145
subst 18144 128 17 1737 18146
subst 1217 17 128 18147 2208
= 18141 1
+ 3070 3028
+ 3355 18150
+ 64 18151
* 586 128
* 12269 6201
= 1 18154
= 18154 1
+ 5 479
* 18157 5853
+ 17 281
* 18159 17488
= 18160 1
+ 64 3070
+ 3355 3028
+ 18162 18163
+ 2703 1565
+ 5569 3038
+ 18165 18166
= 18167 1
+ 3070 18163
+ 64 18169
+ 1565 18166
+ 2703 18171
= 18172 13116
+ 1565 12351
+ 5569 14397
= 18174 18175
spec 15373 3355 15374
spec 18176 3028 18177
refl 18170
law 18179
subst 18173 18169 18151 18178 18180
+ 18165 1
= 18182 17587
spec 13231 3070 13232
spec 18183 18163 18184
subst 18168 18170 18152 18181 18185
* 5 5853
* 479 5853
+ 18187 18188
* 17 17488
* 281 17488
+ 18190 18191
= 18192 1
+ 18162 18188
+ 18165 18191
= 18195 18182
= 18191 1
+ 1306 3339
+ 3195 18121
= 18199 1
+ 3355 3339
+ 5569 18121
= 18202 12351
spec 12949 127 12950
refl 18201
law 18205
subst 18203 3339 3028 18204 18206
+ 1 18121
= 18199 18208
refl 18198
law 18210
subst 18209 1306 3355 12951 18211
subst 18200 18201 18163 18207 18212
* 281 8
+ 3195 2159
= 18214 18215
spec 6629 1 6630
spec 18216 127 18217
subst 18197 18198 18163 18213 18218
refl 18194
law 18220
subst 18196 18188 18163 18219 18221
+ 1 18191
= 18192 18223
= 18190 1
+ 59 3070
+ 69 1565
= 18227 15201
refl 18226
law 18229
subst 18228 59 64 14453 18230
spec 12488 1 12489
spec 72 127 18232
subst 18225 18226 18162 18231 18233
refl 18189
law 18235
subst 18224 18187 18162 18234 18236
subst 18193 18194 18164 18222 18237
* 18159 1
+ 70 2159
= 18239 18240
* 150 1
+ 368 59
= 18242 18243
all 18244
spec 80 5 1737
spec 18245 479 18246
spec 18241 5853 18247
subst 18161 18189 18164 18238 18248
subst 18161 18164 18152 18186 18249
* 18157 128
* 18159 6201
= 18252 18239
refl 18251
law 18254
subst 18253 128 5853 17565 18255
* 1 6201
= 18154 18257
spec 5925 5 5926
refl 18153
law 18260
subst 18258 586 18157 18259 18261
subst 18156 18251 18158 18256 18262
subst 18156 18158 18152 18250 18263
subst 18155 18153 18152 18264 18261
+ 3355 3070
+ 64 18266
+ 3028 18267
+ 5569 1565
+ 2703 18269
+ 3038 18270
= 18271 1
+ 3028 18266
+ 64 18273
+ 3038 18269
+ 2703 18275
= 18276 13116
= 18275 1
+ 3028 3070
+ 3355 18279
+ 3038 1565
+ 5569 18281
= 18282 12351
+ 3038 1
+ 1 3038
= 18284 18285
spec 15 3028 1737
spec 18286 3070 18287
refl 18280
law 18289
subst 18283 18279 18150 18288 18290
+ 3038 12351
+ 5569 18284
= 18292 18293
+ 3146 8
+ 3146 1
+ 5 18296
= 18295 18297
all 18298
spec 34 3028 1737
spec 18299 3355 18300
spec 18294 3070 18301
subst 18278 18280 18151 18291 18302
refl 18274
law 18304
subst 18277 18273 18151 18303 18305
+ 3038 13116
+ 2703 18284
= 18307 18308
spec 18299 64 18300
spec 18309 18266 18310
subst 18272 18274 18152 18306 18311
* 586 1
+ 3070 18313
+ 3028 18314
+ 3038 18140
= 18316 18284
= 18140 1
+ 64 3355
+ 3070 18319
+ 2703 5569
+ 1565 18321
= 18322 1
+ 3070 3355
+ 64 18324
+ 1565 5569
+ 2703 18326
= 18327 13116
spec 15202 3355 15203
refl 18325
law 18330
subst 18328 18324 18266 18329 18331
spec 17588 3355 17589
subst 18323 18325 18267 18332 18333
= 18140 14397
= 18139 1
* 18157 1
* 18159 5
= 18338 1
+ 59 1306
+ 69 3195
= 18341 1
+ 64 1306
+ 2703 3195
= 18344 13116
refl 18343
law 18346
subst 18345 1306 3355 12951 18347
= 18341 6598
refl 18340
law 18350
subst 18349 59 64 14453 18351
subst 18342 18343 18319 18348 18352
spec 18241 1 18247
subst 18339 18340 18319 18353 18354
= 18139 64
refl 18313
law 18357
subst 18356 586 18157 18259 18358
subst 18336 18337 18319 18355 18359
refl 18314
law 18361
subst 18335 18313 18319 18360 18362
subst 18318 18320 18267 18334 18363
refl 18315
law 18365
subst 18317 18314 18267 18364 18366
+ 1 18140
= 18141 18368
+ 3339 18314
refl 18370
law 18371
subst 18369 3339 3028 18204 18372
subst 18149 18315 18268 18367 18373
subst 18149 18268 18152 18312 18374
subst 18149 18152 18153 18265 18375
subst 18143 128 17 18148 18376
subst 18133 586 142 18138 18377
mp 18129 18130 18378
intro 18379
mp 18126 1737 18380
intro 18381
gen 18382
mp 131 1737 18383
intro 18384
dne 18385
mp 18120 1737 18386
intro 18387
gen 18388
mp 146 1737 18389
intro 18390
dne 18391
intro 18392
intro 18393
gen 18394
gen 18395
gen 18396
gen 18397
mp 173 18115 18398
intro 18399
+ 479 127
+ 18401 1
= 18402 148
imp 18403 89
all 18404
imp 18405 89
+ 281 142
+ 18407 1
= 18408 18401
imp 18409 89
all 18410
imp 18411 89
+ 18401 8
= 18413 148
spec 18410 8 1737
+ 18407 18
= 18416 5853
+ 12269 1
= 18416 18418
= 18416 1
+ 127 479
+ 5 18421
+ 1 18422
+ 586 128
+ 12269 6201
= 1 18425
= 18425 1
+ 18157 5853
+ 18159 17488
= 18429 1
+ 1 18421
+ 5 18431
spec 32 18421 12737
+ 479 5853
+ 5 18434
+ 281 17488
+ 17 18436
= 18437 25
= 18436 1
+ 1 18401
+ 5 18407
= 18441 8
spec 5925 127 5926
refl 18440
law 18444
subst 18442 18401 18421 18443 18445
+ 629 8
+ 5 6054
= 18447 18448
all 18449
spec 34 479 1737
spec 18450 1 18451
spec 5809 127 18452
subst 18439 18440 18431 18446 18453
refl 18435
law 18455
subst 18438 18434 18431 18454 18456
+ 18159 1
+ 17 4625
= 18458 18459
spec 12381 479 12382
spec 18460 5853 18461
subst 18430 18435 18432 18457 18462
subst 18430 18432 18423 18433 18463
+ 18157 128
+ 18159 6201
= 18466 18458
refl 18465
law 18468
subst 18467 128 5853 17565 18469
+ 1 6201
= 18425 18471
refl 18424
law 18473
subst 18472 586 18157 18259 18474
subst 18427 18465 18428 18470 18475
subst 18427 18428 18423 18464 18476
subst 18426 18424 18423 18477 18474
+ 18421 13
+ 142 281
+ 18480 1877
= 18481 1
+ 1 18157
+ 127 18483
+ 5 18159
+ 142 18485
= 18486 1
+ 127 18157
+ 1 18488
+ 142 18159
+ 5 18490
= 18491 8
+ 142 25
= 18493 18068
spec 12877 5 12878
spec 18494 479 18495
refl 18489
law 18497
subst 18492 18488 18422 18496 18498
spec 12887 18157 12888
subst 18487 18489 18423 18499 18500
+ 479 13
+ 127 18502
+ 281 1877
+ 142 18504
= 18505 143
= 18504 1
+ 1 586
+ 5 12269
= 18509 8
refl 18508
law 18511
subst 18510 586 18157 18259 18512
spec 5809 5 18452
subst 18507 18508 18483 18513 18514
refl 18503
law 18516
subst 18506 18502 18483 18515 18517
+ 18480 1
+ 142 4625
= 18519 18520
= 6346 12874
all 18522
spec 23 127 1737
spec 18523 479 18524
spec 18521 13 18525
subst 18482 18503 18484 18518 18526
subst 18482 18484 18423 18501 18527
+ 18421 8
+ 18480 18
= 18530 18519
refl 18529
law 18532
subst 18531 8 13 6298 18533
+ 1 18
= 18416 18535
refl 18413
law 18537
subst 18536 18401 18421 18443 18538
subst 18420 18529 18479 18534 18539
subst 18420 18479 18423 18528 18540
subst 18420 18423 18424 18478 18541
subst 18419 128 17 18148 18542
subst 18417 586 142 18138 18543
mp 18414 18415 18544
intro 18545
mp 18412 1737 18546
intro 18547
gen 18548
mp 131 1737 18549
intro 18550
dne 18551
mp 18406 1737 18552
intro 18553
gen 18554
mp 146 1737 18555
intro 18556
dne 18557
intro 18558
intro 18559
gen 18560
gen 18561
gen 18562
gen 18563
mp 160 18400 18564
intro 18565
= 12885 17
spec 4622 8 1737
+ 479 18
= 18569 1
= 18569 13
= 1 9932
subst 18572 6201 127 1737 10062
refl 127
law 18574
subst 4012 127 6201 18573 18575
+ 1 17488
+ 9932 5
= 1 18578
= 18578 1
+ 10242 5
= 18581 1
+ 5 4752
spec 32 142 12737
+ 17 586
= 18585 25
spec 5561 1 5562
refl 12886
law 18588
subst 18586 143 4752 18587 18589
+ 10242 1
+ 17 4620
= 18591 18592
spec 12381 142 12382
spec 18593 1 18594
subst 18582 12886 18583 18590 18595
subst 18582 18583 18577 18584 18596
= 18578 13
spec 5561 5 5562
refl 6335
law 18600
subst 18598 6201 17488 18599 18601
subst 18580 18089 18577 18597 18602
subst 18579 6335 18577 18603 18601
+ 142 13
+ 479 1877
= 18606 1
+ 5 9932
= 18608 8
refl 18471
law 18610
subst 18609 6201 17488 18599 18611
spec 5810 1 5811
spec 12876 5 18613
subst 18607 18471 18577 18612 18614
= 18569 4620
refl 12885
law 18617
subst 18616 8 13 6298 18618
subst 18570 18605 18577 18615 18619
subst 18570 18577 6335 18604 18620
subst 18571 6201 127 18576 18621
subst 18570 128 17 18148 18622
mp 18567 18568 18623
intro 18624
mp 4624 1737 18625
intro 18626
gen 18627
mp 131 1737 18628
intro 18629
dne 18630
mp 11950 1737 18631
intro 18632
gen 18633
mp 131 1737 18634
intro 18635
dne 18636
intro 18637
intro 18638
gen 18639
gen 18640
gen 18641
mp 141 18566 18642
intro 18643
= 2383 1
spec 121 0 1737
= 14945 1
subst 18647 5 1 1737 5358
mp 18645 18646 18648
intro 18649
intro 18650
gen 18651
gen 18652
mp 126 18644 18653
intro 18654
= 2375 208
spec 115 51 1737
subst 1151 208 246 2397 17885
subst 2380 246 208 18658 2377
mp 18656 18657 18659
intro 18660
gen 18661
mp 118 18655 18662
intro 18663
spec 110 1 1737
mp 3 18665 4306
intro 18666
gen 18667
mp 113 18664 18668
intro 18669
= 2381 1
spec 105 0 1737
mp 18671 18672 2387
intro 18673
gen 18674
mp 108 18670 18675
intro 18676
* 1 0
= 18678 0
spec 100 0 1737
mul0 1
law 18681
mp 18679 18680 18682
intro 18683
gen 18684
mp 103 18677 18685
intro 18686
spec 95 1 1737
mp 56 18688 13012
intro 18689
gen 18690
mp 98 18687 18691
intro 18692
spec 90 51 1737
mp 53 18694 12533
intro 18695
gen 18696
mp 93 18693 18697
intro 18698
* 69 208
* 17 236
= 18700 18701
imp 84 18702
all 18703
* 59 0
* 5 18678
= 18705 18706
ind 84
* 69 0
= 18709 1
= 4091 70
= 1 4909
refl 18678
law 18713
subst 18712 18678 0 18682 18714
refl 4909
law 18716
subst 18711 0 18678 18715 18717
= 1 4091
mul0 5
law 18720
subst 18719 4909 0 18721 18717
subst 3713 4909 18706 18718 18722
mul0 59
law 18724
subst 18710 0 18706 18723 18725
mp 18707 18708 18726
* 463 6
= 18728 1
+ 82 69
* 463 5
+ 18731 463
= 18732 1
+ 83 69
+ 15614 463
= 18735 1
+ 59 5
* 17 18737
+ 69 17
* 127 18739
= 18740 368
= 1 17462
mulS 5 1
law 18743
refl 236
law 18745
subst 18742 236 18737 18744 18746
refl 18738
law 18748
subst 18741 18737 236 18747 18749
= 1 18740
* 127 1202
+ 15614 368
= 18752 18753
spec 13297 59 13298
spec 18754 5 18755
subst 18751 18738 18734 18756 18749
subst 18736 18738 18701 18750 18757
= 18732 14740
refl 18730
law 18760
subst 18759 82 83 1737 18761
subst 18733 18734 18701 18758 18762
mulS 69 1
law 18764
subst 18729 18730 18701 18763 18765
intro 18766
gen 18767
mp 18704 18727 18768
gen 18769
gen 18770
mp 87 18699 18771
intro 18772
* 6308 5
= 18774 1
* 1 18
* 5 6308
= 18777 1
+ 2960 64
+ 3070 2703
= 18780 1
+ 70 64
+ 163 2703
= 18783 4051
spec 66 1 1737
spec 65 5 18785
refl 18782
law 18787
subst 18784 64 59 18786 18788
= 18780 17541
spec 65 17 18785
refl 18779
law 18792
subst 18790 2960 70 18791 18793
subst 18781 18782 77 18789 18794
* 5 128
+ 3070 59
= 18796 18797
spec 73 17 12525
spec 18798 5 18799
subst 18778 18779 77 18795 18800
* 6308 1
* 1 6308
= 18802 18803
spec 66 18 1737
spec 18804 1 18805
subst 18775 18776 77 18801 18806
gen 18807
gen 18808
gen 18809
mp 81 18773 18810
intro 18811
* 17 17666
+ 69 235
= 18813 18814
imp 72 18815
all 18816
* 5 2381
+ 59 4909
= 18818 18819
ind 72
* 17 2383
= 18822 1
= 69 1
+ 59 0
+ 69 0
= 18826 1202
refl 18825
law 18828
subst 18827 0 4909 18722 18829
= 1 18826
add0 59
law 18832
subst 18831 18825 59 18833 18829
subst 18824 18825 18819 18830 18834
= 18822 70
refl 18818
law 18837
subst 18836 2381 1 2387 18838
subst 18823 59 18819 18835 18839
mp 18820 18821 18840
* 127 17681
= 18842 1
* 17 9
* 127 17679
= 18845 1
+ 68 17
* 127 18
+ 18848 127
= 18849 1
+ 71 17
+ 463 163
+ 18852 127
= 18853 1
+ 70 17
+ 69 18855
+ 163 127
+ 463 18857
= 18858 1402
mulS 17 1
law 18860
subst 17383 235 18855 18861 17385
refl 18856
law 18863
subst 18859 18855 235 18862 18864
+ 18852 1
+ 463 4051
= 18866 18867
+ 4360 1
+ 1433 8
= 18869 18870
all 18871
spec 23 69 1737
spec 18872 70 18873
spec 18868 17 18874
subst 18854 18856 18814 18865 18875
= 18849 5853
refl 18847
law 18878
subst 18877 68 71 1737 18879
subst 18850 18851 18814 18876 18880
mulS 17 8
law 18882
subst 18846 18847 18814 18881 18883
= 18842 368
refl 18813
law 18886
subst 18885 17666 9 17684 18887
subst 18843 18844 18814 18884 18888
intro 18889
gen 18890
mp 18817 18841 18891
gen 18892
gen 18893
mp 75 18812 18894
intro 18895
= 236 16467
imp 65 18897
all 18898
= 18678 48
ind 65
= 4909 1
= 1 4309
spec 49 1 1737
refl 48
law 18905
subst 18903 48 0 18904 18906
subst 18902 0 48 18907 18682
mp 18900 18901 18908
= 17462 1
= 18739 1
+ 64 5
* 6 17
= 1 18913
spec 62 1 1737
spec 61 5 18915
refl 16467
law 18917
subst 18914 16467 18912 18916 18918
= 18739 42
refl 18737
law 18921
subst 18920 59 64 1737 18922
subst 18911 18912 16467 18919 18923
subst 18910 18737 16467 18924 18744
intro 18925
gen 18926
mp 18899 18909 18927
gen 18928
mp 67 18896 18929
intro 18930
* 6 208
+ 236 208
= 18932 18933
imp 61 18934
all 18935
+ 18678 0
= 16585 18937
ind 61
= 16589 1
+ 4909 0
= 1 18941
add0 18678
law 18943
refl 18937
law 18945
subst 18942 18937 18678 18944 18946
subst 3713 18678 18937 18947 18715
subst 18940 0 18937 18948 16593
mp 18938 18939 18949
* 183 6
= 18951 1
+ 4655 183
= 18953 1
+ 60 6
+ 69 5
+ 18956 183
= 18957 1
+ 60 5
s 18959
+ 18956 17
s 18961
= 18962 1
+ 18737 1
s 18964
+ 18739 5
s 18966
= 18967 1
+ 18737 208
+ 18739 6
= 18970 17910
refl 18969
law 18972
subst 18971 18737 236 18747 18973
= 1 18970
addS 18737 1
law 18976
subst 18975 18969 18965 18977 18973
subst 18968 18969 18933 18974 18978
= 18962 208
+ 18956 1
+ 1202 5
= 18981 18982
+ 556 1
+ 1402 5
= 18984 18985
all 18986
spec 29 59 1737
spec 18987 1 18988
spec 18983 5 18989
refl 18960
law 18991
subst 18980 18959 18964 18990 18992
subst 18963 18965 18933 18979 18993
addS 60 5
law 18995
subst 18958 18960 18933 18994 18996
= 18953 17914
subst 18998 58 60 1737 16711
subst 18954 18955 18933 18997 18999
mulS 6 1
law 19001
subst 18952 16709 18933 19000 19002
intro 19003
gen 19004
mp 18936 18950 19005
gen 19006
mp 63 18931 19007
intro 19008
* 51 208
= 19010 208
imp 56 19011
all 19012
= 17234 0
ind 56
mp 19014 19015 17314
* 51 6
= 19017 1
+ 55 51
+ 247 51
= 19020 1
+ 55 0
s 19022
+ 247 0
s 19024
= 19025 1
s 55
= 248 208
refl 19027
law 19029
subst 19028 55 1 1737 19030
= 19025 208
add0 55
law 19033
refl 19023
law 19035
subst 19032 19022 55 19034 19036
subst 19026 19027 208 19031 19037
addS 55 0
law 19039
subst 19021 19023 208 19038 19040
mulS 51 1
law 19042
subst 19018 19019 208 19041 19043
intro 19044
gen 19045
mp 19013 19016 19046
mp 57 19009 19047
intro 19048
= 12472 1
+ 18678 1
+ 4909 5
= 19052 1
= 19052 13
refl 19051
law 19055
subst 19054 18678 0 18682 19056
subst 19053 2 1 4306 19057
mulS 1 0
law 19059
subst 19050 19051 1 19058 19060
gen 19061
mp 54 19049 19062
intro 19063
* 0 208
= 19065 0
imp 49 19066
all 19067
* 0 0
= 19069 0
ind 49
mul0 0
law 19072
mp 19070 19071 19073
* 0 6
= 19075 1
+ 48 0
+ 4309 0
= 19078 1
add0 48
law 19080
subst 19079 48 0 1737 19081
mulS 0 1
law 19083
subst 19076 19077 0 19082 19084
intro 19085
gen 19086
mp 19068 19074 19087
mp 50 19064 19088
intro 19089
= 128 25
imp 19091 7535
= 143 8
imp 19093 4379
all 19094
spec 40 17 1737
spec 19095 5 19096
spec 19092 1 19097
= 150 1
= 5818 1
spec 14 5 2376
subst 19100 13 8 19101 1737
subst 19099 42 8 19102 5856
mp 36 19098 19103
intro 19104
gen 19105
gen 19106
gen 19107
mp 47 19090 19108
intro 19109
+ 17 208
= 19111 17666
imp 19112 37
imp 38 19113
all 19114
= 2383 2381
imp 19116 119
ind 38
subst 18647 2381 1 2387 1737
subst 1449 2383 1 19119 17926
intro 19120
mp 19117 19118 19121
= 17962 9
inj 25 8
law 19124
+ 127 6
= 19126 1
subst 19127 17666 9 17684 1737
= 1 19126
addS 17 1
law 19130
refl 19111
law 19132
subst 19129 19111 17962 19131 19133
subst 17965 19111 9 19128 19134
mp 19123 19125 19135
mp 36 1737 19136
intro 19137
intro 19138
gen 19139
mp 19115 19122 19140
gen 19141
gen 19142
mp 41 19110 19143
intro 19144
+ 127 18
= 19146 1
+ 6308 5
= 19148 1
+ 6399 1
= 19150 13143
spec 12381 17 12382
spec 19151 1 19152
= 19148 13
spec 5854 5 5855
refl 19
law 19156
subst 19154 18 1877 19155 19157
subst 19149 2422 31 19153 19158
= 1 19148
+ 6308 1
= 19161 13142
spec 13166 5 13167
spec 19162 1 19163
subst 19160 19 20 19164 19157
subst 19147 19 31 19159 19165
gen 19166
gen 19167
gen 19168
mp 35 19145 19169
intro 19170
+ 17 13
+ 150 17
= 1 19173
spec 13166 1 13167
spec 12380 5 19175
refl 26
law 19177
subst 19174 26 19172 19176 19178
= 19146 128
refl 20
law 19181
subst 19180 8 13 6298 19182
subst 19147 19172 26 19179 19183
subst 19149 20 26 19184 19164
gen 19185
gen 19186
gen 19187
mp 30 19171 19188
intro 19189
+ 18 208
+ 17 17666
= 19191 19192
imp 21 19193
all 19194
+ 8 0
+ 5 2381
= 19196 19197
ind 21
+ 18 0
= 19200 1
= 18 25
= 1 2383
refl 2381
law 19204
subst 19203 2381 1 2387 19205
refl 8
law 19207
subst 19202 1 2381 19206 19208
add0 8
law 19210
subst 19201 8 19197 19209 19211
mp 19198 19199 19212
+ 6308 6
= 19214 1
s 19
s 19148
= 19217 1
s 20
s 19146
= 19220 1
+ 17 9
+ 127 17679
= 19223 128
refl 19222
law 19225
subst 19224 9 17666 17687 19226
= 1 19223
addS 17 8
law 19229
subst 19228 19222 19219 19230 19226
subst 19221 19222 19192 19227 19231
= 19217 208
refl 19216
law 19234
subst 19233 19 20 1737 19235
subst 19218 19219 19192 19232 19236
addS 18 1
law 19238
subst 19215 19216 19192 19237 19239
intro 19240
gen 19241
mp 19195 19213 19242
gen 19243
gen 19244
mp 24 19190 19245
intro 19246
= 17666 2360
imp 14 19248
all 19249
= 2381 2
ind 14
= 1 6336
refl 2
law 19254
subst 19253 2 1 4306 19255
subst 18645 1 2 19256 2387
mp 19251 19252 19257
spec 11 1 1737
spec 10 5 19259
subst 2362 2360 2297 19260 2399
= 17679 208
refl 9
law 19263
subst 19262 8 13 1737 19264
subst 17680 2297 2360 19261 19265
subst 17922 9 2360 19266 17684
intro 19267
gen 19268
mp 19250 19258 19269
gen 19270
mp 16 19247 19271
intro 19272
+ 6 208
s 17666
= 19274 19275
imp 10 19276
all 19277
+ 208 0
= 19279 2382
ind 10
+ 6 0
= 19282 1
subst 17863 1 2381 19206 17885
add0 208
law 19285
subst 19283 208 2382 19284 19286
mp 19280 19281 19287
+ 183 6
= 19289 1
s 7
s 14925
= 19292 1
s 9
s 17679
= 19295 208
refl 19294
law 19297
subst 19296 9 17666 17687 19298
= 19292 208
refl 19291
law 19301
subst 19300 7 9 1737 19302
subst 19293 19294 19275 19299 19303
addS 6 1
law 19305
subst 19290 19291 19275 19304 19306
intro 19307
gen 19308
mp 19278 19288 19309
gen 19310
mp 12 19273 19311
intro 19312
+ 0 208
= 19314 208
imp 3 19315
all 19316
= 17331 0
ind 3
mp 19318 19319 17333
+ 0 6
= 19321 1
s 2
s 6336
= 19324 208
refl 19323
law 19326
subst 19325 2 1 1737 19327
addS 0 1
law 19329
subst 19322 19323 208 19328 19330
intro 19331
gen 19332
mp 19317 19320 19333
mp 4 19313 19334"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 11
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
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
    (link Peanis.Theory.pa target part8.rest 11 result9
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 11 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (n4 = (Nat.succ 0))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n0 * n1)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n8) → False)) → False) → (n10 = (Nat.succ 0))))) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9))) → False)) → False) → False)) → False)) → ((((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n0 * n1)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n8) → False)) → False) → (n10 = (Nat.succ 0))))) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n8) → False)) → False) → (n10 = (Nat.succ 0))))) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9))) → False)) → False) → False)) → False)) → ((((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n8) → False)) → False) → (n10 = (Nat.succ 0))))) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n8) → False)) → False) → (n10 = (Nat.succ 0))))) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9))) → False)) → False) → False)) → False)) → ((((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n8) → False)) → False) → (n10 = (Nat.succ 0))))) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ (n4 + n5)) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + (n4 + n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n2)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n0 * n1)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n8) → False)) → False) → (n10 = (Nat.succ 0))))) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9))) → False)) → False) → False)) → False)) → ((((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n0 * n1)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n8) → False)) → False) → (n10 = (Nat.succ 0))))) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n8) → False)) → False) → (n10 = (Nat.succ 0))))) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9))) → False)) → False) → False)) → False)) → ((((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n8) → False)) → False) → (n10 = (Nat.succ 0))))) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n2)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n8) → False)) → False) → (n10 = (Nat.succ 0))))) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9))) → False)) → False) → False)) → False)) → ((((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n8) → False)) → False) → (n10 = (Nat.succ 0))))) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ (n4 + n5)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) + (n4 + n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (n4 = (Nat.succ 0))))) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n0 * n1))) → ((∃ n11 : Nat, ((n10 * n11) = n8)) → (n10 = (Nat.succ 0))))) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9)))))) ∧ (((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n0 * n1))) → ((∃ n11 : Nat, ((n10 * n11) = n8)) → (n10 = (Nat.succ 0))))) → False) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n8)) → (n10 = (Nat.succ 0))))) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9)))))) ∧ (((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n8)) → (n10 = (Nat.succ 0))))) → False) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n8)) → (n10 = (Nat.succ 0))))) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9)))))) ∧ (((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n8)) → (n10 = (Nat.succ 0))))) → False) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ (n4 + n5)) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + (n4 + n5))))))))))))) → (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n2))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n0 * n1))) → ((∃ n11 : Nat, ((n10 * n11) = n8)) → (n10 = (Nat.succ 0))))) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9)))))) ∧ (((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n0 * n1))) → ((∃ n11 : Nat, ((n10 * n11) = n8)) → (n10 = (Nat.succ 0))))) → False) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n8)) → (n10 = (Nat.succ 0))))) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9)))))) ∧ (((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n8)) → (n10 = (Nat.succ 0))))) → False) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n2))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n8)) → (n10 = (Nat.succ 0))))) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9)))))) ∧ (((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n8)) → (n10 = (Nat.succ 0))))) → False) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ (n4 + n5)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) + (n4 + n5))))))))))))))))))) :=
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
