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
+ 49 24
= 23 132
imp 133 8
all 134
imp 135 8
v n10
= 48 137
imp 138 8
all 139
imp 140 8
imp 141 59
all 142
imp 143 79
imp 143 8
imp 145 93
imp 146 8
imp 144 147
imp 148 8
imp 47 149
imp 136 150
all 151
all 152
+ 24 38
s 154
* 155 4
s 156
= 103 157
imp 158 8
all 159
imp 160 8
* 2 157
+ 162 31
= 12 163
imp 164 8
all 165
imp 166 8
imp 167 8
imp 161 168
imp 169 8
imp 170 8
imp 153 171
imp 172 8
imp 173 8
imp 21 174
imp 175 8
imp 176 8
all 177
imp 178 8
imp 179 8
all 180
imp 181 8
+ 31 2
= 183 4
imp 184 8
all 185
imp 186 8
+ 4 2
+ 31 12
= 188 189
imp 190 8
all 191
imp 192 8
imp 193 8
imp 187 194
imp 195 8
imp 182 196
all 197
all 198
imp 131 199
all 200
all 201
all 202"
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
+ 476 471
= 169 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 1152
all 1200
all 1201
+ 470 223
s 1203
* 1204 5
s 1205
= 414 1206
imp 1207 89
all 1208
imp 1209 89
* 1 1206
+ 1211 112
= 17 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1210 1217
imp 1218 89
imp 1219 89
imp 1202 1220
imp 1221 89
imp 1222 89
imp 356 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
+ 112 168
= 8 1232
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
imp 121 1237
imp 1238 89
imp 1231 1239
all 1240
imp 1194 1241
all 1242
+ 361 0
= 169 1244
imp 1245 89
all 1246
imp 1247 89
imp 1248 538
all 1249
all 1250
+ 225 0
s 1252
* 1253 5
s 1254
= 414 1255
imp 1256 89
all 1257
imp 1258 89
* 1 1255
+ 1260 112
= 17 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1259 1266
imp 1267 89
imp 1268 89
imp 1251 1269
imp 1270 89
imp 1271 89
imp 356 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
+ 17 0
= 8 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 108 1286
imp 1287 89
imp 1280 1288
all 1289
ind 1194
hyp
= 17 1
imp 1293 121
spec 110 5 1292
spec 1294 1 1295
= 169 476
imp 1297 89
all 1298
imp 1299 89
imp 1300 1152
all 1301
all 1302
+ 226 1
* 471 5
s 1305
= 1304 1306
imp 1307 89
all 1308
imp 1309 89
* 1 1306
+ 1311 225
= 17 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 1310 1317
imp 1318 89
imp 1319 89
imp 1303 1320
imp 1321 89
imp 1322 89
imp 356 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
= 414 1306
imp 1332 89
all 1333
imp 1334 89
+ 1311 112
= 17 1336
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
imp 1335 1341
imp 1342 89
imp 1343 89
imp 1303 1344
imp 1345 89
imp 1346 89
imp 356 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 1293
imp 1331 1356
= 169 525
imp 1358 89
all 1359
imp 1360 89
v n11
= 59 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 371
all 1367
imp 1368 391
imp 1368 89
imp 1370 405
imp 1371 89
imp 1369 1372
imp 1373 89
imp 292 1374
imp 1361 1375
all 1376
all 1377
* 1085 5
s 1379
= 224 1380
imp 1381 89
all 1382
imp 1383 89
* 1 1380
+ 1385 127
= 17 1386
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
imp 1384 1391
imp 1392 89
imp 1393 89
imp 1378 1394
imp 1395 89
imp 1396 89
imp 356 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
= 414 1380
imp 1406 89
all 1407
imp 1408 89
+ 1385 112
= 17 1410
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
imp 1409 1415
imp 1416 89
imp 1417 89
imp 1378 1418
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
imp 1429 104
imp 1405 1430
all 1431
v n12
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
imp 524 1446
all 1447
all 1448
imp 1449 608
imp 1450 89
imp 1451 89
imp 356 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1449 557
imp 1461 89
imp 1462 89
imp 356 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
imp 1471 104
imp 1460 1472
all 1473
all 1474
spec 624 112 1292
spec 1475 17 1476
spec 1432 5 1477
spec 1357 1 1478
mp 619 1479 1292
imp 858 1152
all 1481
all 1482
* 246 5
s 1484
= 224 1485
imp 1486 89
all 1487
imp 1488 89
* 1 1485
+ 1490 127
= 17 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 1489 1496
imp 1497 89
imp 1498 89
imp 1483 1499
imp 1500 89
imp 1501 89
imp 356 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
add0 17
law 1511
subst 1510 1281 17 1512 1292
mp 568 1480 1513
mp 104 1296 1514
mp 108 1292 1515
+ 5 0
= 1 1517
spec 110 1 1292
spec 109 1517 1519
= 1 1281
add0 5
law 1522
refl 1517
law 1524
subst 1521 1517 5 1523 1525
= 1 17
refl 5
law 1528
subst 1527 5 1 1514 1529
subst 104 5 1517 1526 1530
mp 1518 1520 1531
mp 1285 1516 1532
intro 1533
intro 1534
gen 1535
mp 1290 1291 1536
+ 525 361
= 169 1538
imp 1539 89
all 1540
imp 1541 89
imp 1542 1375
all 1543
all 1544
+ 361 225
s 1546
* 1547 5
s 1548
= 414 1549
imp 1550 89
all 1551
imp 1552 89
* 1 1549
+ 1554 112
= 17 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
imp 1553 1560
imp 1561 89
imp 1562 89
imp 1545 1563
imp 1564 89
imp 1565 89
imp 356 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 953 1446
all 1577
all 1578
imp 1579 1029
imp 1580 89
imp 1581 89
imp 356 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
spec 1083 127 1292
spec 1593 135 1594
= 128 17
imp 1596 89
all 1597
imp 1598 89
+ 127 246
= 25 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 1599 1605
imp 1606 89
+ 127 112
= 8 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 906 1613
imp 1614 89
= 59 1156
imp 1616 89
all 1617
imp 1618 89
imp 1619 370
imp 365 1620
all 1621
imp 1622 89
+ 225 1
= 1624 5
imp 1625 89
all 1626
imp 1627 89
+ 225 223
= 8 1629
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1628 1634
imp 1635 89
imp 1622 194
imp 1623 104
imp 1638 89
imp 1637 1639
s 1538
= 169 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 1375
all 1646
all 1647
s 1547
* 1649 5
s 1650
= 224 1651
imp 1652 89
all 1653
imp 1654 89
* 1 1651
+ 1656 127
= 17 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1655 1662
imp 1663 89
imp 1664 89
imp 1648 1665
imp 1666 89
imp 1667 89
imp 356 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
+ 1139 476
= 169 1677
imp 1678 89
all 1679
imp 1680 89
imp 1681 1446
all 1682
all 1683
s 1134
* 1685 5
s 1686
= 224 1687
imp 1688 89
all 1689
imp 1690 89
* 1 1687
+ 1692 127
= 17 1693
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 1691 1698
imp 1699 89
imp 1700 89
imp 1684 1701
imp 1702 89
imp 1703 89
imp 356 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
s 1677
= 169 1713
imp 1714 89
all 1715
imp 1716 89
imp 1717 1446
all 1718
all 1719
s 1685
* 1721 5
s 1722
= 414 1723
imp 1724 89
all 1725
imp 1726 89
* 1 1723
+ 1728 112
= 17 1729
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 1727 1734
imp 1735 89
imp 1736 89
imp 1720 1737
imp 1738 89
imp 1739 89
imp 356 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
= 59 1546
imp 1749 89
all 1750
imp 1751 89
imp 1752 370
imp 480 1753
all 1754
imp 1755 1121
imp 1755 89
imp 1757 1123
imp 1758 89
imp 1756 1759
imp 1760 89
imp 1748 1761
imp 1712 1762
+ 1362 525
= 169 1764
imp 1765 89
all 1766
imp 1767 89
v n13
= 59 1769
imp 1770 89
all 1771
imp 1772 89
imp 1773 371
all 1774
imp 1775 391
imp 1775 89
imp 1777 405
imp 1778 89
imp 1776 1779
imp 1780 89
imp 292 1781
imp 1768 1782
all 1783
all 1784
* 1641 5
s 1786
= 224 1787
imp 1788 89
all 1789
imp 1790 89
* 1 1787
+ 1792 127
= 17 1793
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 1791 1798
imp 1799 89
imp 1800 89
imp 1785 1801
imp 1802 89
imp 1803 89
imp 356 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
s 1764
= 169 1813
imp 1814 89
all 1815
imp 1816 89
imp 1817 1782
all 1818
all 1819
s 1641
* 1821 5
s 1822
= 414 1823
imp 1824 89
all 1825
imp 1826 89
* 1 1823
+ 1828 112
= 17 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1827 1834
imp 1835 89
imp 1836 89
imp 1820 1837
imp 1838 89
imp 1839 89
imp 356 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
= 59 1134
imp 1849 89
all 1850
imp 1851 89
imp 1852 370
imp 529 1853
all 1854
imp 1855 1121
imp 1855 89
imp 1857 1123
imp 1858 89
imp 1856 1859
imp 1860 89
imp 1848 1861
imp 1812 1862
all 1863
v n14
= 59 1865
imp 1866 89
all 1867
imp 1868 89
imp 1869 371
all 1870
imp 1871 391
imp 1871 89
imp 1873 405
imp 1874 89
imp 1872 1875
imp 1876 89
imp 292 1877
imp 524 1878
all 1879
all 1880
imp 1881 608
imp 1882 89
imp 1883 89
imp 356 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1089 1878
all 1893
all 1894
imp 1895 1109
imp 1896 89
imp 1897 89
imp 356 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1143 577
all 1907
imp 1908 1121
imp 1908 89
imp 1910 1123
imp 1911 89
imp 1909 1912
imp 1913 89
imp 1906 1914
imp 1892 1915
all 1916
all 1917
spec 1132 225 1292
spec 1918 133 1919
spec 1864 1 1920
spec 1763 5 1921
mp 1574 1922 1292
imp 858 1446
all 1924
all 1925
= 1304 1485
imp 1927 89
all 1928
imp 1929 89
+ 1490 225
= 17 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1930 1936
imp 1937 89
imp 1938 89
imp 1926 1939
imp 1940 89
imp 1941 89
imp 356 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
+ 127 168
s 133
+ 225 246
= 1953 1
+ 17 127
+ 51 1955
+ 225 112
s 1957
= 1 1958
= 1958 1
+ 1955 51
+ 112 225
+ 1962 51
= 1963 1
+ 51 127
+ 17 1965
+ 112 341
+ 51 113
= 1967 1968
+ 127 8
+ 5 128
= 1970 1971
all 1972
spec 34 17 1292
spec 1973 51 1974
spec 1969 127 1975
+ 127 51
+ 17 1977
+ 225 51
+ 112 1979
= 1980 113
+ 1 225
= 1624 1982
spec 15 127 1292
spec 1983 51 1984
refl 1978
law 1986
subst 1981 1977 1965 1985 1987
+ 1962 1
+ 112 1624
= 1989 1990
+ 127 5
+ 1992 1
= 1993 1970
all 1994
spec 23 17 1292
spec 1995 127 1996
spec 1991 51 1997
subst 1964 1978 1966 1988 1998
subst 1964 1966 1956 1976 1999
s 1955
= 1 1963
+ 1955 0
s 2003
+ 1962 0
s 2005
= 2006 193
add0 1955
law 2008
refl 2004
law 2010
subst 2007 2003 1955 2009 2011
addS 1955 0
law 2013
subst 1964 2004 2001 2012 2014
refl 1961
law 2016
subst 2002 1961 2001 2015 2017
= 1958 193
spec 1983 17 1984
refl 1952
law 2021
subst 2019 133 1955 2020 2022
subst 1960 2001 1961 2018 2023
subst 1960 1961 1956 2000 2024
subst 1959 1952 1956 2025 2022
+ 51 17
+ 127 2027
+ 51 112
+ 225 2029
= 2030 1
+ 51 133
+ 51 1957
= 2033 341
refl 2032
law 2035
subst 2034 133 1955 2020 2036
+ 225 341
+ 51 1624
= 2038 2039
+ 470 8
+ 470 1
+ 5 2042
= 2041 2043
all 2044
spec 34 127 1292
spec 2045 51 2046
spec 2040 17 2047
subst 2031 2032 1956 2037 2048
= 1953 1624
= 246 1
+ 17 51
+ 1 112
= 113 2053
spec 15 17 1292
spec 2054 51 2055
+ 112 51
= 1 2057
= 2057 1
s 1281
+ 112 0
s 2061
= 2062 193
refl 2060
law 2064
subst 2063 1281 17 1512 2065
addS 17 0
law 2067
subst 2059 2060 168 2066 2068
refl 2052
law 2070
subst 2058 2052 168 2069 2071
subst 2051 2052 2027 2056 2072
refl 1951
law 2074
subst 2050 168 2027 2073 2075
subst 1954 2028 1956 2049 2076
subst 1954 1956 1952 2026 2077
subst 1950 1951 1952 2078 1292
mp 1676 1923 2079
mp 1638 1292 1292
intro 2081
intro 2082
mp 1640 2080 2083
intro 2084
dne 2085
mp 1623 2086 1292
subst 1527 5 1 2087 1529
= 8 1600
imp 2089 89
all 2090
imp 2091 89
mp 906 1292 1292
+ 1608 1
= 2094 1600
imp 2095 89
all 2096
imp 2097 89
+ 225 127
= 25 2099
imp 2100 89
all 2101
imp 2102 89
+ 2099 1
= 2104 5
imp 2105 89
all 2106
imp 2107 89
imp 2108 108
imp 2103 2109
spec 125 1 1292
spec 124 1185 2111
spec 2110 1232 2112
mp 1612 2113 1292
= 113 246
imp 2115 89
all 2116
imp 2117 89
= 128 127
imp 2119 89
all 2120
imp 2121 89
= 1624 225
imp 2123 89
all 2124
imp 2125 89
= 2104 826
imp 2127 89
all 2128
imp 2129 89
imp 906 2130
imp 2126 2131
= 2042 470
imp 2133 89
all 2134
imp 2135 89
+ 470 17
+ 2137 1
+ 470 5
= 2138 2139
imp 2140 89
all 2141
imp 2142 89
imp 108 2143
imp 2136 2144
all 2145
+ 361 1
= 2147 112
imp 2148 89
all 2149
imp 2150 89
+ 361 17
+ 2152 1
= 2153 135
imp 2154 89
all 2155
imp 2156 89
imp 108 2157
imp 2151 2158
all 2159
all 2160
spec 144 112 1292
spec 2161 112 2162
spec 2146 17 2163
spec 2132 168 2164
spec 92 112 1292
mp 2122 2165 2166
spec 102 17 1292
mp 2118 2167 2168
mp 2098 2114 2169
mp 2092 2093 2170
intro 2171
subst 1636 1 5 2088 2172
mp 1607 1292 2173
intro 2174
mp 1637 1292 1292
intro 2176
intro 2177
mp 1640 2080 2178
intro 2179
dne 2180
mp 1622 2181 1292
subst 1527 5 193 2182 1529
= 7 1600
imp 2184 89
all 2185
imp 2186 89
= 128 6
imp 2188 89
all 2189
imp 2190 89
= 1624 17
imp 2192 89
all 2193
imp 2194 89
imp 108 1628
imp 2195 2196
= 2042 17
imp 2198 89
all 2199
imp 2200 89
= 2042 5
imp 2202 89
all 2203
imp 2204 89
imp 108 2205
imp 2201 2206
all 2207
spec 125 112 1292
spec 2208 1 2209
spec 2197 193 2210
mp 906 2211 1292
spec 102 1 1292
mp 102 2212 2213
mp 2191 1292 2214
= 7 6
imp 2216 89
all 2217
imp 2218 89
= 169 168
imp 2220 89
all 2221
imp 2222 89
imp 186 186
imp 2223 2224
= 414 17
imp 2226 89
all 2227
imp 2228 89
= 414 5
imp 2230 89
all 2231
imp 2232 89
imp 108 2233
imp 2229 2234
all 2235
spec 125 193 1292
spec 2236 193 2237
spec 2225 1232 2238
= 193 193
= 6 1
imp 2241 186
spec 110 193 1292
spec 2242 193 2243
refl 193
law 2245
mp 2240 2244 2246
mp 2219 2239 2247
s 1608
+ 2249 1
= 2250 1600
imp 2251 89
all 2252
imp 2253 89
= 7 2249
imp 2255 89
all 2256
imp 2257 89
s 2099
= 169 2259
imp 2260 89
all 2261
imp 2262 89
+ 2259 1
= 2264 5
imp 2265 89
all 2266
imp 2267 89
imp 2268 186
imp 2263 2269
s 1185
spec 2236 2271 2237
spec 2270 1232 2272
spec 175 1 1292
spec 174 1185 2274
mp 1612 2275 1292
mp 2258 2273 2276
= 2271 1232
= 2249 1
imp 2279 2268
spec 110 2271 1292
spec 2280 1232 2281
+ 17 112
+ 51 2283
= 1 1600
= 1600 1
+ 112 2027
+ 127 2029
= 2288 1
+ 51 1185
+ 51 1608
= 2291 341
+ 1 127
= 128 2293
spec 15 112 1292
spec 2294 17 2295
refl 2290
law 2297
subst 2292 1185 2283 2296 2298
+ 127 341
+ 51 128
= 2300 2301
+ 225 8
+ 5 1624
= 2303 2304
all 2305
spec 34 112 1292
spec 2306 51 2307
spec 2302 17 2308
subst 2289 2290 2284 2299 2309
= 1600 128
refl 1232
law 2312
subst 2311 168 2027 2073 2313
subst 2286 2287 2284 2310 2314
subst 2285 1232 2284 2315 2313
+ 2283 51
+ 112 127
+ 2318 51
= 2319 1
+ 17 2029
spec 1969 112 1975
+ 17 2057
+ 112 1977
= 2324 113
spec 2294 51 2295
refl 2323
law 2327
subst 2325 2057 2029 2326 2328
+ 2318 1
+ 112 128
= 2330 2331
spec 1995 112 1996
spec 2332 51 2333
subst 2320 2323 2321 2329 2334
subst 2320 2321 2284 2322 2335
s 2283
= 1 2319
+ 2283 0
s 2339
+ 2318 0
s 2341
= 2342 193
add0 2283
law 2344
refl 2340
law 2346
subst 2343 2339 2283 2345 2347
addS 2283 0
law 2349
subst 2320 2340 2337 2348 2350
refl 2317
law 2352
subst 2338 2317 2337 2351 2353
= 2249 193
refl 2271
law 2356
subst 2355 1185 2283 2296 2357
subst 2279 2337 2317 2354 2358
subst 2279 2317 2284 2336 2359
subst 2279 2284 1232 2316 2360
mp 2278 2282 2361
mp 2254 2277 2362
mp 2187 2248 2363
mp 2187 2215 2364
intro 2365
subst 1636 193 5 2183 2366
mp 1607 1292 2367
intro 2368
mp 1623 2175 2369
intro 2370
dne 2371
intro 2372
mp 1612 1292 1292
intro 2374
intro 2375
mp 1614 1292 2376
intro 2377
dne 2378
mp 1612 2373 2379
intro 2380
intro 2093
intro 2382
mp 1614 1292 2383
intro 2384
dne 2385
mp 906 2381 2386
intro 2387
= 414 1687
imp 2389 89
all 2390
imp 2391 89
+ 1692 112
= 17 2393
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
imp 2392 2398
imp 2399 89
imp 2400 89
imp 1684 2401
imp 2402 89
imp 2403 89
imp 356 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
= 8 2099
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
imp 1628 2417
imp 2418 89
imp 2412 2419
spec 2420 1 1292
mp 1574 2421 1292
mp 1615 2388 2422
mp 1607 1292 2423
intro 2424
gen 2425
mp 1576 1595 2426
intro 2427
dne 2428
intro 2429
gen 2430
intro 2431
gen 2432
mp 1243 1537 2433
intro 2434
gen 2435
gen 2436
gen 2437
intro 2438
+ 493 1
= 2440 1095
imp 2441 89
all 2442
imp 2443 89
+ 1100 223
= 17 2445
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
imp 2444 2450
imp 2451 89
imp 2452 89
imp 1092 2453
imp 2454 89
imp 2455 89
imp 356 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
s 476
= 169 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 1152
all 2470
all 2471
s 471
* 2473 5
s 2474
= 224 2475
imp 2476 89
all 2477
imp 2478 89
* 1 2475
+ 2480 127
= 17 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2479 2486
imp 2487 89
imp 2488 89
imp 2472 2489
imp 2490 89
imp 2491 89
imp 356 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
= 414 2475
imp 2501 89
all 2502
imp 2503 89
+ 2480 112
= 17 2505
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
imp 2504 2510
imp 2511 89
imp 2512 89
imp 2472 2513
imp 2514 89
imp 2515 89
imp 356 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 104
imp 2500 2525
s 525
= 169 2527
imp 2528 89
all 2529
imp 2530 89
imp 2531 1375
all 2532
all 2533
s 1085
* 2535 5
s 2536
= 224 2537
imp 2538 89
all 2539
imp 2540 89
* 1 2537
+ 2542 127
= 17 2543
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
imp 2541 2548
imp 2549 89
imp 2550 89
imp 2534 2551
imp 2552 89
imp 2553 89
imp 356 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
= 414 2537
imp 2563 89
all 2564
imp 2565 89
+ 2542 112
= 17 2567
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
imp 2566 2572
imp 2573 89
imp 2574 89
imp 2534 2575
imp 2576 89
imp 2577 89
imp 356 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 104
imp 2562 2587
all 2588
spec 1475 168 1476
spec 2589 1 2590
spec 2526 6 2591
mp 1120 2592 1292
imp 572 370
imp 629 2594
all 2595
= 1050 2475
imp 2597 89
all 2598
imp 2599 89
+ 2480 246
= 17 2601
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
imp 2600 2606
imp 2607 89
imp 2608 89
imp 2472 2609
imp 2610 89
imp 2611 89
imp 356 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2596 2620
imp 1355 2621
imp 953 1375
all 2623
all 2624
imp 2625 1029
imp 2626 89
imp 2627 89
imp 356 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 475 1375
all 2637
all 2638
imp 2639 1063
imp 2640 89
imp 2641 89
imp 356 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 373 2650
imp 2636 2651
all 2652
spec 1078 112 1292
spec 2653 17 2654
spec 2622 5 2655
mp 619 2656 1292
mp 579 2657 1292
mp 2464 2593 2658
intro 2659
mp 1122 1292 2660
= 224 1095
imp 2662 89
all 2663
imp 2664 89
+ 1100 127
= 17 2666
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
imp 2665 2671
imp 2672 89
imp 2673 89
imp 1092 2674
imp 2675 89
imp 2676 89
imp 356 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
spec 2526 5 2591
mp 1120 2686 1292
imp 2596 89
imp 2688 2524
imp 1355 2689
imp 2639 509
imp 2691 89
imp 2692 89
imp 356 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 393 2701
imp 2636 2702
all 2703
spec 1047 112 1292
spec 2704 17 2705
spec 2690 5 2706
mp 619 2707 1292
mp 581 2708 1292
mp 2685 2687 2709
intro 2710
mp 1124 2661 2711
intro 2712
intro 2713
intro 2714
gen 2715
gen 2716
gen 2717
gen 2718
mp 1133 2439 2719
intro 2720
imp 520 89
all 2722
imp 2723 89
imp 1082 2724
all 2725
imp 438 89
all 2727
imp 2728 89
ind 1082
spec 2727 0 1292
spec 653 1 1292
mp 653 2731 2732
intro 2733
mp 2729 2730 2734
imp 1120 89
all 2736
imp 2737 89
spec 2736 1 1292
imp 581 1120
imp 568 2740
imp 953 1152
all 2742
all 2743
imp 2744 1029
imp 2745 89
imp 2746 89
imp 356 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 475 1152
all 2756
all 2757
imp 2758 509
imp 2759 89
imp 2760 89
imp 356 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 633 2769
imp 2755 2770
all 2771
spec 1047 17 1292
spec 2772 5 2773
spec 2741 1 2774
mp 1040 2775 1292
mp 1043 2776 1292
mp 520 2739 2777
intro 2778
mp 2738 1292 2779
intro 2780
spec 2736 193 1292
= 1050 1095
imp 2783 89
all 2784
imp 2785 89
+ 1100 246
= 17 2787
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
imp 2786 2792
imp 2793 89
imp 2794 89
imp 1092 2795
imp 2796 89
imp 2797 89
imp 356 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 579 2806
imp 568 2807
imp 2758 1063
imp 2809 89
imp 2810 89
imp 356 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 631 2819
imp 2755 2820
all 2821
spec 1078 17 1292
spec 2822 5 2823
spec 2808 1 2824
mp 1040 2825 1292
mp 1042 2826 1292
mp 1074 2782 2827
intro 2828
mp 2738 1292 2829
intro 2830
mp 1043 2781 2831
intro 2832
dne 2833
mp 2738 1292 2834
intro 2835
gen 2836
mp 1081 1292 2837
intro 2838
dne 2839
intro 2840
gen 2841
mp 2726 2735 2842
gen 2843
mp 1084 2721 2844
intro 2845
+ 1093 1
= 2847 2475
imp 2848 89
all 2849
imp 2850 89
+ 2480 226
= 17 2852
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 2851 2857
imp 2858 89
imp 2859 89
imp 2472 2860
imp 2861 89
imp 2862 89
imp 356 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
= 7 751
imp 2872 89
all 2873
imp 2874 89
* 1 751
+ 2876 5
= 470 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2875 2882
imp 2883 89
imp 2884 292
imp 2469 2885
all 2886
all 2887
imp 2888 89
imp 2859 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 873 292
imp 2531 2897
all 2898
all 2899
imp 2900 89
imp 2574 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
= 525 961
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
imp 959 2914
imp 2915 89
imp 2916 292
imp 953 2917
all 2918
all 2919
imp 2920 89
imp 949 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
all 2929
all 2930
spec 984 5 1292
spec 2931 1 2932
spec 982 246 2933
spec 2909 168 2934
+ 2473 1
= 2936 2537
imp 2937 89
all 2938
imp 2939 89
+ 2542 471
= 17 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 2940 2946
imp 2947 89
imp 2948 89
imp 2534 2949
imp 2950 89
imp 2951 89
imp 356 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
s 1139
= 169 2961
imp 2962 89
all 2963
imp 2964 89
imp 2965 1446
all 2966
all 2967
+ 2535 1
s 2465
* 2970 5
s 2971
= 2969 2972
imp 2973 89
all 2974
imp 2975 89
* 1 2972
+ 2977 1085
= 17 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 2976 2983
imp 2984 89
imp 2985 89
imp 2968 2986
imp 2987 89
imp 2988 89
imp 356 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 365 370
imp 480 2998
all 2999
imp 3000 2859
imp 3000 89
= 1304 2475
imp 3003 89
all 3004
imp 3005 89
+ 2480 225
= 17 3007
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
imp 3006 3012
imp 3013 89
imp 3002 3014
imp 3015 89
imp 3001 3016
imp 3017 89
= 112 349
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 347 3023
imp 3024 89
= 225 285
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 283 3030
imp 3031 89
= 225 384
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
imp 382 3037
imp 3038 89
imp 1368 3039
= 225 398
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
imp 397 3045
imp 3046 89
imp 1370 3047
imp 3048 89
imp 3040 3049
imp 3050 89
imp 3032 3051
imp 2531 3052
all 3053
all 3054
= 112 2941
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 2940 3060
imp 3061 89
imp 3062 89
imp 3055 3063
imp 3064 89
imp 3065 89
imp 3025 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
spec 2995 5 1292
spec 3069 1 1292
* 51 112
s 3074
= 341 3075
imp 3076 89
all 3077
imp 3078 89
* 1 3075
+ 3080 0
= 127 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3079 3086
imp 3087 89
= 341 471
imp 3089 89
all 3090
imp 3091 89
= 341 1085
imp 3093 89
all 3094
imp 3095 89
* 51 127
s 3097
= 7 3098
imp 3099 89
all 3100
imp 3101 89
* 1 3098
+ 3103 5
= 225 3104
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 3102 3109
imp 3110 89
* 51 17
s 3112
= 7 3113
imp 3114 89
all 3115
imp 3116 89
* 1 3113
+ 3118 5
= 112 3119
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
imp 3117 3124
imp 3125 89
imp 3111 3126
imp 3096 3127
spec 2887 0 1292
spec 3128 0 3129
spec 445 225 1292
mp 3092 3130 3131
mp 3088 3132 1292
mp 356 1292 3133
= 5 361
imp 3135 89
* 376 225
s 3137
= 375 3138
imp 3139 89
all 3140
imp 3141 89
* 1 3138
+ 3143 6
= 470 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
imp 3142 3149
imp 3150 89
+ 376 1
= 3152 2465
imp 3153 89
all 3154
imp 3155 89
= 1050 2527
imp 3157 89
all 3158
imp 3159 89
* 1049 470
s 3161
= 7 3162
imp 3163 89
all 3164
imp 3165 89
* 1 3162
+ 3167 5
= 361 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3166 3173
imp 3174 89
* 1049 127
s 3176
= 7 3177
imp 3178 89
all 3179
imp 3180 89
* 1 3177
+ 3182 5
= 225 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 3181 3188
imp 3189 89
imp 3175 3190
imp 3160 3191
imp 968 2884
imp 2965 3193
all 3194
spec 3195 6 1292
spec 3192 193 3196
= 1050 6
imp 3198 89
all 3199
imp 3200 89
imp 2233 3201
spec 175 6 1292
spec 3202 361 3203
mp 1300 3204 1292
mp 3156 3197 3205
imp 1145 3151
= 7 3138
imp 3208 89
all 3209
imp 3210 89
+ 3143 5
= 470 3212
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
imp 3211 3217
imp 3218 89
imp 1147 3219
imp 3220 89
imp 3207 3221
= 414 525
imp 3223 89
all 3224
imp 3225 89
* 246 470
s 3227
= 7 3228
imp 3229 89
all 3230
imp 3231 89
* 1 3228
+ 3233 5
= 361 3234
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
imp 3232 3239
imp 3240 89
imp 1366 577
all 3242
= 375 3162
imp 3244 89
all 3245
imp 3246 89
+ 3167 6
= 361 3248
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 3247 3253
imp 3254 89
imp 3243 3255
imp 3243 89
imp 3257 3175
imp 3258 89
imp 3256 3259
imp 3260 89
imp 3241 3261
imp 3226 3262
= 169 1139
imp 3264 89
all 3265
imp 3266 89
* 376 361
s 3268
= 375 3269
imp 3270 89
all 3271
imp 3272 89
* 1 3269
+ 3274 6
= 476 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3273 3280
imp 3281 89
imp 1439 3282
= 7 3269
imp 3284 89
all 3285
imp 3286 89
+ 3274 5
= 476 3288
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
imp 3287 3293
imp 3294 89
imp 1441 3295
imp 3296 89
imp 3283 3297
imp 3298 89
imp 968 3299
imp 3267 3300
all 3301
spec 3302 5 1292
spec 3263 1 3303
mp 1300 3304 1292
all 3195
s 1362
= 169 3307
imp 3308 89
all 3309
imp 3310 89
imp 3311 1001
all 3312
all 3313
= 414 2527
imp 3315 89
all 3316
imp 3317 89
imp 333 3241
imp 3318 3319
imp 3314 3320
s 1433
= 169 3322
imp 3323 89
all 3324
imp 3325 89
* 168 525
s 3327
= 7 3328
imp 3329 89
all 3330
imp 3331 89
* 1 3328
+ 3333 5
= 1139 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
imp 3332 3339
imp 3340 89
imp 3341 968
imp 3326 3342
all 3343
all 3344
imp 2884 968
imp 2965 3346
imp 3345 3347
all 3348
* 168 1139
s 3350
= 7 3351
imp 3352 89
all 3353
imp 3354 89
* 1 3351
+ 3356 5
= 1362 3357
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
imp 3355 3362
imp 3363 89
imp 3364 1000
imp 858 3365
all 3366
all 3367
imp 873 1000
imp 1008 3369
imp 3368 3370
all 3371
all 3372
* 168 1362
s 3374
= 7 3375
imp 3376 89
all 3377
imp 3378 89
* 1 3375
+ 3380 5
= 1433 3381
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
imp 3379 3386
imp 3387 89
= 1139 866
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 864 3393
imp 3394 89
imp 3388 3395
imp 858 3396
all 3397
all 3398
= 476 914
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 912 3404
imp 3405 89
imp 3406 3341
imp 1008 3407
imp 3399 3408
all 3409
all 3410
all 3411
* 168 1433
s 3413
= 7 3414
imp 3415 89
all 3416
imp 3417 89
* 1 3414
+ 3419 5
= 1769 3420
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 3418 3425
imp 3426 89
imp 3427 873
imp 858 3428
all 3429
all 3430
imp 1015 3364
imp 1008 3432
imp 3431 3433
all 3434
all 3435
all 3436
all 3437
= 1865 993
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
imp 991 3443
imp 3444 89
imp 3445 873
imp 858 3446
all 3447
all 3448
= 1433 866
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
imp 864 3454
imp 3455 89
imp 1015 3456
imp 1008 3457
imp 3449 3458
all 3459
all 3460
all 3461
all 3462
all 3463
spec 1024 225 1292
spec 3464 127 3465
spec 3438 112 3466
spec 3412 17 3467
spec 3373 1085 3468
spec 3349 5 3469
spec 3321 1 3470
mp 3306 3471 1292
mp 2469 3472 1292
mp 292 3473 1292
mp 2884 3305 3474
mp 3207 1292 1292
intro 3476
intro 3477
mp 3222 3475 3478
intro 3479
dne 3480
mp 1145 3481 1292
mp 3151 3206 3482
intro 3483
mp 1146 1292 3484
spec 3192 1 3196
mp 3156 3486 3205
mp 3220 1292 1292
intro 3488
intro 3489
mp 3222 3475 3490
intro 3491
dne 3492
mp 1147 3493 1292
mp 3219 3487 3494
intro 3495
mp 1148 3485 3496
intro 3497
intro 3498
= 25 476
imp 3500 89
all 3501
imp 3502 89
imp 1293 89
imp 3504 2233
imp 121 3505
spec 210 5 1292
spec 3506 361 3507
= 414 6
imp 3509 89
all 3510
imp 3511 89
imp 3512 121
spec 685 5 1292
spec 3513 361 3514
mp 2469 3515 1292
mp 3503 3508 3516
mp 3136 3517 1292
mp 1300 3499 3518
mp 1151 1292 3519
intro 3520
imp 701 370
imp 1366 3522
all 3523
* 374 127
s 3525
= 3152 3526
imp 3527 89
all 3528
imp 3529 89
* 1 3526
+ 3531 168
= 225 3532
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
imp 3530 3537
imp 3538 89
imp 3524 3539
imp 3524 89
= 169 3526
imp 3542 89
all 3543
imp 3544 89
+ 3531 17
= 225 3546
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
imp 3545 3551
imp 3552 89
imp 3541 3553
imp 3554 89
imp 3540 3555
imp 3556 89
subst 1527 5 361 1292 1529
imp 1143 370
imp 1366 3559
all 3560
s 2527
* 3562 127
s 3563
= 375 3564
imp 3565 89
all 3566
imp 3567 89
* 1 3564
+ 3569 6
= 225 3570
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
imp 3568 3575
imp 3576 89
imp 3561 3577
imp 3561 89
= 7 3564
imp 3580 89
all 3581
imp 3582 89
+ 3569 5
= 225 3584
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
imp 3583 3589
imp 3590 89
imp 3579 3591
imp 3592 89
imp 3578 3593
imp 3594 89
* 2465 112
s 3596
= 7 3597
imp 3598 89
all 3599
imp 3600 89
* 1 3597
+ 3602 5
= 127 3603
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
imp 3601 3608
imp 3609 89
+ 1085 1
= 3611 3597
imp 3612 89
all 3613
imp 3614 89
+ 3602 361
= 127 3616
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
imp 3615 3621
imp 3622 89
+ 2465 1
* 2527 127
s 3625
= 3624 3626
imp 3627 89
all 3628
imp 3629 89
* 1 3626
+ 3631 476
= 225 3632
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
imp 3630 3637
imp 3638 89
= 7 3626
imp 3640 89
all 3641
imp 3642 89
+ 3631 5
= 225 3644
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
imp 3643 3649
imp 3650 89
= 361 1
imp 3651 3652
imp 3639 3653
* 2961 225
s 3655
= 169 3656
imp 3657 89
all 3658
imp 3659 89
* 1 3656
+ 3661 17
= 470 3662
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 3660 3667
imp 3668 89
= 7 3656
imp 3670 89
all 3671
imp 3672 89
+ 3661 5
= 470 3674
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
imp 3673 3679
imp 3680 89
imp 3681 104
imp 3669 3682
all 3683
= 169 3228
imp 3685 89
all 3686
imp 3687 89
+ 3233 17
= 361 3689
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 3688 3694
imp 3695 89
imp 3241 104
imp 3696 3697
all 3698
all 3699
= 476 314
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
imp 312 3705
imp 3706 89
= 476 326
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
imp 325 3712
imp 3713 89
imp 3714 104
imp 3707 3715
all 3716
all 3717
all 3718
spec 339 112 1292
spec 3719 17 3720
spec 3700 361 3721
spec 3684 470 3722
spec 3654 1 3723
* 2465 225
s 3725
= 3611 3726
imp 3727 89
all 3728
imp 3729 89
* 1 3726
+ 3731 361
= 470 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3730 3737
imp 3738 89
= 3624 2465
imp 3740 89
all 3741
imp 3742 89
+ 2527 1
= 3744 2527
imp 3745 89
all 3746
imp 3747 89
* 2527 470
s 3749
= 7 3750
imp 3751 89
all 3752
imp 3753 89
* 1 3750
+ 3755 5
= 361 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
imp 3754 3761
imp 3762 89
imp 3763 3651
imp 3748 3764
spec 3195 361 1292
spec 3765 470 3766
spec 92 1085 1292
mp 3743 3767 3768
mp 3739 3769 1292
mp 3623 3724 3770
= 169 791
imp 3772 89
all 3773
imp 3774 89
* 1 791
+ 3776 17
= 225 3777
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
imp 3775 3782
imp 3783 89
subst 3784 5 361 1292 1292
mp 3610 3771 3785
subst 3595 470 1 3786 1292
subst 3557 361 5 3558 3787
mp 1151 1292 3788
intro 3789
mp 3136 3521 3790
intro 3791
dne 3792
intro 3793
intro 3794
gen 3795
gen 3796
mp 2472 1292 3797
mp 2859 3798 1292
intro 3799
mp 2862 3134 3800
intro 3801
mp 2865 3073 3802
intro 3803
mp 3071 3072 3804
intro 3805
intro 3806
intro 1292
mp 3001 1292 3808
mp 3000 1292 1292
intro 3810
dne 3811
intro 3812
mp 3015 3809 3813
intro 3814
mp 3018 3807 3815
intro 3816
mp 2888 1292 1292
intro 3818
intro 3819
mp 2890 1292 3820
intro 3821
dne 3822
mp 2888 3817 3823
intro 3824
mp 2859 1292 1292
intro 3826
intro 3827
mp 2890 1292 3828
intro 3829
dne 3830
mp 2859 3825 3831
intro 3832
mp 2891 3833 1292
mp 2997 1292 3834
intro 3835
gen 3836
mp 2893 1292 3837
intro 3838
dne 3839
mp 2960 1292 3840
intro 3841
gen 3842
mp 2896 2935 3843
intro 3844
dne 3845
intro 3846
mp 949 1292 1292
intro 3848
intro 3849
mp 1030 1292 3850
intro 3851
dne 3852
mp 949 3847 3853
intro 3854
mp 1028 1292 1292
intro 3856
intro 3857
mp 1030 1292 3858
intro 3859
dne 3860
mp 1028 3855 3861
intro 3862
mp 1031 1292 1292
intro 3864
intro 3865
mp 1033 1292 3866
intro 3867
dne 3868
mp 1031 3863 3869
intro 3870
mp 356 1292 1292
intro 3872
intro 3873
mp 1033 1292 3874
intro 3875
dne 3876
mp 356 3871 3877
intro 3878
mp 1034 3879 1292
mp 2871 1292 3880
intro 3881
gen 3882
mp 1036 1292 3883
intro 3884
dne 3885
mp 2464 1292 3886
intro 3887
gen 3888
mp 1039 1292 3889
intro 3890
dne 3891
intro 3892
intro 3893
gen 3894
gen 3895
gen 3896
mp 1079 2846 3897
intro 3898
imp 3014 89
imp 2472 3900
imp 3901 89
imp 3902 89
imp 356 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3014 2889
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
spec 2909 17 2934
+ 471 1
= 3920 2537
imp 3921 89
all 3922
imp 3923 89
+ 2542 470
= 17 3925
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
imp 3924 3930
imp 3931 89
imp 3932 89
imp 2534 3933
imp 3934 89
imp 3935 89
imp 356 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
= 3611 2972
imp 3945 89
all 3946
imp 3947 89
+ 2977 361
= 17 3949
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
imp 3948 3954
imp 3955 89
imp 3956 89
imp 2968 3957
imp 3958 89
imp 3959 89
imp 356 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
= 112 3925
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
imp 3924 3973
imp 3974 89
imp 3975 89
imp 3055 3976
imp 3977 89
imp 3978 89
imp 3025 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
spec 3966 5 1292
spec 3982 1 1292
mp 3014 3798 1292
intro 3987
mp 3902 3134 3988
intro 3989
mp 3905 3986 3990
intro 3991
mp 3984 3985 3992
intro 3993
intro 3994
mp 3001 1292 3813
mp 3015 3996 3808
intro 3997
mp 3018 3995 3998
intro 3999
mp 3912 1292 3820
intro 4001
dne 4002
mp 2888 4000 4003
intro 4004
mp 3014 1292 1292
intro 4006
intro 4007
mp 3912 1292 4008
intro 4009
dne 4010
mp 3014 4005 4011
intro 4012
mp 3913 4013 1292
mp 3968 1292 4014
intro 4015
gen 4016
mp 3915 1292 4017
intro 4018
dne 4019
mp 3944 1292 4020
intro 4021
gen 4022
mp 3918 3919 4023
intro 4024
dne 4025
intro 4026
mp 949 4027 3853
intro 4028
mp 1028 4029 3861
intro 4030
mp 1031 4031 3869
intro 4032
mp 356 4033 3877
intro 4034
mp 1034 4035 1292
mp 3911 1292 4036
intro 4037
gen 4038
mp 1036 1292 4039
intro 4040
dne 4041
mp 2685 1292 4042
intro 4043
gen 4044
mp 1039 1292 4045
intro 4046
dne 4047
intro 4048
intro 4049
gen 4050
gen 4051
gen 4052
mp 1048 3899 4053
intro 4054
* 246 361
s 4056
= 7 4057
imp 4058 89
all 4059
imp 4060 89
* 1 4057
+ 4062 5
= 476 4063
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
imp 4061 4068
imp 4069 89
imp 4070 89
all 4071
imp 1000 89
all 4073
imp 4074 89
= 1139 285
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
imp 283 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
all 4085
spec 468 470 1292
spec 4086 225 4087
spec 4075 5 4088
= 169 4057
imp 4090 89
all 4091
imp 4092 89
+ 4062 17
= 476 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 4093 4099
imp 4100 89
* 223 476
s 4102
= 7 4103
imp 4104 89
all 4105
imp 4106 89
* 1 4103
+ 4108 5
= 525 4109
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
imp 4107 4114
imp 4115 89
= 169 754
imp 4117 89
all 4118
imp 4119 89
* 1 754
+ 4121 17
= 470 4122
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 4120 4127
imp 4128 89
= 7 754
imp 4130 89
all 4131
imp 4132 89
+ 4121 5
= 470 4134
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
imp 4133 4139
imp 4140 89
* 223 470
s 4142
= 169 4143
imp 4144 89
all 4145
imp 4146 89
* 1 4143
+ 4148 17
= 361 4149
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
imp 4147 4154
imp 4155 89
= 7 4143
imp 4157 89
all 4158
imp 4159 89
+ 4148 5
= 361 4161
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
imp 4160 4166
imp 4167 89
imp 4168 104
imp 4156 4169
* 226 361
s 4171
= 169 4172
imp 4173 89
all 4174
imp 4175 89
* 1 4172
+ 4177 17
= 476 4178
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
imp 4176 4183
imp 4184 89
= 7 4172
imp 4186 89
all 4187
imp 4188 89
+ 4177 5
= 476 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 4189 4195
imp 4196 89
imp 4197 104
imp 4185 4198
all 4199
* 246 476
s 4201
= 169 4202
imp 4203 89
all 4204
imp 4205 89
* 1 4202
+ 4207 17
= 525 4208
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 4206 4213
imp 4214 89
= 7 4202
imp 4216 89
all 4217
imp 4218 89
+ 4207 5
= 525 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
imp 4219 4225
imp 4226 89
imp 4227 104
imp 4215 4228
all 4229
all 4230
= 1139 314
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
imp 312 4236
imp 4237 89
= 1139 326
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
imp 325 4243
imp 4244 89
imp 4245 104
imp 4238 4246
all 4247
all 4248
all 4249
spec 339 225 1292
spec 4250 127 4251
spec 4231 17 4252
spec 4200 1 4253
spec 4170 5 4254
= 414 127
imp 4256 89
all 4257
imp 4258 89
= 224 225
imp 4260 89
all 4261
imp 4262 89
imp 4116 4168
imp 4263 4264
imp 953 3342
all 4266
spec 4267 17 1292
spec 4265 1 4268
mp 4259 4269 1292
mp 4070 4270 1292
mp 4141 4255 4271
mp 4129 4272 1292
subst 4116 1 5 4273 1292
mp 4101 1292 4274
intro 4275
gen 4276
mp 4072 4089 4277
intro 4278
dne 4279
intro 4280
intro 4281
intro 4282
gen 4283
gen 4284
gen 4285
gen 4286
gen 4287
gen 4288
gen 4289
mp 1025 4055 4290
intro 4291
imp 742 701
imp 662 4293
all 4294
+ 225 17
+ 4296 1
= 4297 5
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 4295 4302
imp 4303 89
imp 4304 89
imp 662 4305
imp 4306 89
imp 4307 89
all 4308
+ 470 112
+ 4310 1
= 4311 5
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
imp 704 4316
imp 4317 89
imp 4318 89
imp 662 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
spec 714 113 1292
spec 4324 5 4325
imp 1000 292
imp 524 4327
all 4328
all 4329
imp 4330 89
imp 607 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 968 921
imp 953 4340
all 4341
all 4342
imp 4343 89
all 4344
= 8 225
imp 4346 89
all 4347
imp 4348 89
imp 4349 701
imp 662 4350
all 4351
imp 1000 921
imp 524 4353
all 4354
all 4355
imp 4356 89
all 4357
imp 4358 89
imp 2205 4359
imp 4352 4360
imp 662 4361
= 2147 5
imp 4363 89
all 4364
imp 4365 89
imp 3341 921
imp 858 4367
all 4368
all 4369
imp 4370 89
all 4371
imp 4372 89
imp 4366 4373
imp 704 4374
imp 662 4375
all 4376
+ 476 1
= 4378 5
imp 4379 89
all 4380
imp 4381 89
= 1362 866
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
imp 864 4387
imp 4388 89
imp 4389 921
imp 858 4390
all 4391
all 4392
imp 4393 89
all 4394
imp 4395 89
imp 4382 4396
imp 704 4397
imp 662 4398
all 4399
all 4400
spec 934 127 1292
spec 4401 112 4402
spec 4377 17 4403
spec 4362 1 4404
mp 662 4405 1292
mp 4295 4406 1292
= 1624 4296
imp 4408 89
all 4409
imp 4410 89
= 2042 4310
imp 4412 89
all 4413
imp 4414 89
imp 4315 2205
imp 4415 4416
= 2147 17
imp 4418 89
all 4419
imp 4420 89
imp 108 4366
imp 4421 4422
all 4423
spec 125 127 1292
spec 4424 1992 4425
spec 4417 1 4426
= 1992 1992
spec 4409 5 1292
refl 1992
law 4430
mp 4428 4429 4431
intro 4432
mp 4411 4427 4433
mp 4301 4434 1292
mp 1628 4407 4435
imp 3341 292
imp 1300 4437
all 4438
all 4439
imp 4440 89
imp 1319 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
* 226 112
s 4450
= 224 4451
imp 4452 89
all 4453
imp 4454 89
* 1 4451
+ 4456 127
= 5 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 4455 4462
imp 4463 89
= 127 2877
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 2875 4469
imp 4470 89
= 112 2877
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 2875 4476
imp 4477 89
imp 4471 4478
imp 524 4479
all 4480
all 4481
imp 4482 89
imp 4464 4483
imp 4484 89
imp 4485 89
all 4486
imp 4349 369
imp 662 4488
all 4489
= 8 470
imp 4491 89
all 4492
imp 4493 89
imp 4494 576
imp 662 4495
all 4496
* 471 127
s 4498
= 169 4499
imp 4500 89
all 4501
imp 4502 89
* 1 4499
+ 4504 17
= 5 4505
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 4503 4510
imp 4511 89
= 225 866
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 864 4517
imp 4518 89
imp 4519 880
imp 1300 4520
all 4521
all 4522
imp 4523 89
imp 4512 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 697 4529
imp 4497 4530
imp 844 4531
imp 697 572
imp 662 4533
all 4534
= 5 4122
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 4120 4540
imp 4541 89
= 470 961
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 959 4547
imp 4548 89
= 112 961
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
imp 959 4554
imp 4555 89
imp 4549 4556
imp 858 4557
all 4558
all 4559
imp 4560 89
imp 4542 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 742 4566
imp 4535 4567
imp 738 4568
all 4569
spec 896 1 1292
spec 895 5 4571
spec 4570 112 4572
spec 4532 17 4573
mp 658 4574 1292
mp 4490 4575 1292
= 4311 17
imp 4577 89
all 4578
imp 4579 89
= 113 4310
imp 4581 89
all 4582
imp 4583 89
+ 361 127
= 128 4585
imp 4586 89
all 4587
imp 4588 89
+ 4585 1
= 4590 5
imp 4591 89
all 4592
imp 4593 89
imp 4594 906
imp 4589 4595
all 2197
spec 125 17 1292
spec 4597 4296 4598
spec 4596 5 4599
+ 17 225
= 4601 4296
spec 4582 225 1292
spec 2054 225 2055
mp 4602 4603 4604
intro 4605
mp 4584 4600 4606
mp 4580 4607 1292
mp 117 4576 4608
= 3920 1380
imp 4610 89
all 4611
imp 4612 89
+ 1385 470
= 17 4614
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
imp 4613 4619
imp 4620 89
imp 3364 292
imp 1361 4622
all 4623
all 4624
imp 4625 89
imp 4621 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
spec 4632 1 1292
imp 1000 4478
imp 524 4636
all 4637
all 4638
imp 4639 89
imp 4464 4640
imp 4641 89
spec 4444 17 1292
mp 4464 1292 1292
= 414 476
imp 4645 89
all 4646
imp 4647 89
= 225 3234
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
imp 3232 4653
imp 4654 89
= 127 3234
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
imp 3232 4660
imp 4661 89
imp 4655 4662
imp 4648 4663
= 225 961
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 959 4669
imp 4670 89
imp 4549 4671
imp 1361 4672
all 4673
spec 4674 5 1292
spec 4664 1 4675
mp 524 4676 1292
* 246 525
s 4678
= 7 4679
imp 4680 89
all 4681
imp 4682 89
* 1 4679
+ 4684 5
= 1139 4685
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
imp 4683 4690
imp 4691 89
imp 4692 4655
imp 4648 4693
imp 3364 4549
imp 1361 4695
all 4696
spec 4697 5 1292
spec 4694 1 4698
mp 524 4699 1292
mp 1000 4700 1292
mp 4471 4677 4701
intro 4702
intro 4703
gen 4704
gen 4705
mp 4639 4644 4706
intro 4707
mp 4642 4643 4708
intro 4709
mp 4446 4635 4710
intro 4711
intro 4712
mp 4482 1292 1292
intro 4714
intro 4715
mp 4484 1292 4716
intro 4717
dne 4718
mp 4482 4713 4719
intro 4720
intro 4644
intro 4722
mp 4484 1292 4723
intro 4724
dne 4725
mp 4464 4721 4726
intro 4727
mp 4485 4728 1292
mp 4634 1292 4729
intro 4730
gen 4731
mp 4487 4609 4732
intro 4733
dne 4734
mp 4449 1292 4735
intro 4736
gen 4737
mp 4345 4436 4738
intro 4739
dne 4740
intro 4741
mp 4301 1292 1292
intro 4743
intro 4744
mp 4303 1292 4745
intro 4746
dne 4747
mp 4301 4742 4748
intro 4749
mp 4295 1292 1292
intro 4751
intro 4752
mp 4303 1292 4753
intro 4754
dne 4755
mp 4295 4750 4756
intro 4757
mp 4304 1292 1292
intro 4759
intro 4760
mp 4306 1292 4761
intro 4762
dne 4763
mp 4304 4758 4764
intro 4765
mp 662 1292 1292
intro 4767
intro 4768
mp 4306 1292 4769
intro 4770
dne 4771
mp 662 4766 4772
intro 4773
mp 4307 4774 1292
mp 4339 1292 4775
intro 4776
gen 4777
mp 4309 4326 4778
intro 4779
dne 4780
gen 4781
gen 4782
gen 4783
gen 4784
mp 985 4292 4785
intro 4786
= 169 127
imp 4788 89
all 4789
imp 4790 89
imp 968 4478
imp 4791 4792
all 4793
all 4794
imp 4795 89
all 4796
imp 4797 89
imp 697 4798
all 4799
= 25 17
imp 4801 89
all 4802
imp 4803 89
spec 4799 5 1292
spec 92 5 1292
mp 4804 4805 4806
intro 4807
= 169 223
imp 4809 89
all 4810
imp 4811 89
imp 4812 4792
all 4813
all 4814
imp 4815 89
all 4816
imp 4817 89
imp 789 4818
imp 4799 4819
all 4820
= 2 17
imp 4822 89
all 4823
imp 4824 89
imp 360 922
all 4826
all 4827
imp 4828 89
all 4829
imp 4830 89
imp 4825 4831
ind 4799
= 0 285
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
imp 283 4838
imp 4839 89
imp 2884 4840
imp 360 4841
all 4842
all 4843
spec 4829 0 1292
= 169 17
imp 4846 89
all 4847
imp 4848 89
spec 181 5 1292
= 414 0
imp 4851 89
all 4852
imp 4853 89
imp 97 2233
imp 4854 4855
= 224 17
imp 4857 89
all 4858
imp 4859 89
= 224 5
imp 4861 89
all 4862
imp 4863 89
imp 108 4864
imp 4860 4865
all 4866
spec 125 6 1292
spec 4867 0 4868
spec 4856 5 4869
mp 360 4870 1292
spec 97 5 1292
mp 4825 4871 4872
mp 4849 4850 4873
intro 4874
dne 4875
intro 4876
intro 4877
gen 4878
gen 4879
mp 4844 4845 4880
intro 4881
intro 4882
mp 4832 4833 4883
mp 697 1292 1292
= 169 226
imp 4886 89
all 4887
imp 4888 89
imp 1000 880
imp 4889 4890
all 4891
all 4892
imp 4893 89
all 4894
imp 4895 89
imp 3241 89
all 4897
imp 968 89
all 4899
imp 4900 89
= 525 285
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
imp 283 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
all 4911
spec 468 225 1292
spec 4912 127 4913
spec 4901 5 4914
imp 3341 4556
imp 475 4916
all 4917
all 4918
imp 4919 89
all 4920
imp 4921 89
* 223 225
s 4923
= 169 4924
imp 4925 89
all 4926
imp 4927 89
* 1 4924
+ 4929 17
= 5 4930
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
imp 4928 4935
imp 4936 89
imp 4671 4556
imp 953 4938
all 4939
all 4940
imp 4941 89
imp 4937 4942
imp 4943 89
imp 4944 89
all 4945
= 341 225
imp 4947 89
all 4948
imp 4949 89
imp 4349 629
imp 662 4951
all 4952
* 226 470
s 4954
= 169 4955
imp 4956 89
all 4957
imp 4958 89
* 1 4955
+ 4960 17
= 5 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 4959 4966
imp 4967 89
= 470 993
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
imp 991 4973
imp 4974 89
= 112 993
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 991 4980
imp 4981 89
imp 4975 4982
imp 524 4983
all 4984
all 4985
imp 4986 89
imp 4968 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4349 4992
imp 4953 4993
imp 4950 4994
= 341 470
imp 4996 89
all 4997
imp 4998 89
imp 697 365
imp 662 5000
all 5001
= 5 4094
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
imp 4093 5007
imp 5008 89
= 361 3334
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
imp 3332 5014
imp 5015 89
= 112 3334
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
imp 3332 5021
imp 5022 89
imp 5016 5023
imp 858 5024
all 5025
all 5026
imp 5027 89
imp 5009 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 4494 5033
imp 5002 5034
imp 4999 5035
all 5036
= 476 866
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 864 5042
imp 5043 89
imp 5044 880
imp 858 5045
all 5046
all 5047
imp 5048 89
imp 854 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 697 5054
imp 847 5055
imp 844 5056
all 5057
all 5058
spec 896 5 1292
spec 5059 112 5060
spec 5037 17 5061
spec 4995 1 5062
mp 738 5063 1292
= 8 361
imp 5065 89
all 5066
imp 5067 89
imp 5068 629
imp 662 5069
spec 5070 1 1292
mp 662 5071 1292
= 128 470
imp 5073 89
all 5074
imp 5075 89
= 25 225
imp 5077 89
all 5078
imp 5079 89
imp 1628 108
imp 5080 5081
spec 124 112 2111
spec 5082 225 5083
mp 742 5084 1292
mp 5076 5085 1292
mp 4494 5072 5086
intro 5087
intro 5088
gen 5089
mp 745 5064 5090
= 2147 127
imp 5092 89
all 5093
imp 5094 89
imp 4382 108
imp 3503 5096
spec 124 470 2111
spec 5097 112 5098
* 223 361
s 5100
= 7 5101
imp 5102 89
all 5103
imp 5104 89
* 1 5101
+ 5106 5
= 476 5107
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
imp 5105 5112
imp 5113 89
= 8 476
imp 5115 89
all 5116
imp 5117 89
imp 5114 5118
= 8 525
imp 5120 89
all 5121
imp 5122 89
imp 1000 5123
all 5124
= 8 1139
imp 5126 89
all 5127
imp 5128 89
imp 4082 5129
all 5130
all 5131
spec 901 470 1292
spec 5132 225 5133
spec 5125 17 5134
spec 5119 1 5135
mp 3241 5136 1292
mp 5068 5099 5137
mp 5095 5138 1292
mp 742 5091 5139
imp 3364 4982
imp 1089 5141
all 5142
all 5143
imp 5144 89
all 5145
imp 5146 89
spec 5145 1 1292
= 5 225
imp 5149 89
= 414 361
imp 5151 89
all 5152
imp 5153 89
= 470 4220
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 4219 5159
imp 5160 89
= 127 4220
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
imp 4219 5166
imp 5167 89
imp 5161 5168
imp 5154 5169
= 225 3334
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
imp 3332 5175
imp 5176 89
imp 5016 5177
imp 1300 5178
all 5179
spec 5180 5 1292
spec 5170 1 5181
mp 953 5182 1292
* 246 1139
s 5184
= 7 5185
imp 5186 89
all 5187
imp 5188 89
* 1 5185
+ 5190 5
= 1362 5191
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
imp 5189 5196
imp 5197 89
imp 5198 5161
imp 5154 5199
imp 3388 5016
imp 1300 5201
all 5202
spec 5203 5 1292
spec 5200 1 5204
mp 953 5205 1292
mp 3341 5206 1292
mp 4671 5183 5207
intro 5208
= 25 470
imp 5210 89
all 5211
imp 5212 89
spec 3506 225 3507
spec 3513 225 3514
mp 475 5215 1292
mp 5213 5214 5216
mp 5150 5217 1292
mp 953 5209 5218
mp 4556 1292 5219
intro 5220
* 6 476
s 5222
= 169 5223
imp 5224 89
all 5225
imp 5226 89
* 1 5223
+ 5228 17
= 127 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5227 5234
imp 5235 89
subst 1527 5 225 1292 1529
* 471 525
s 5238
= 7 5239
imp 5240 89
all 5241
imp 5242 89
* 1 5239
+ 5244 5
= 1139 5245
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 5243 5250
imp 5251 89
* 1085 476
s 5253
= 7 5254
imp 5255 89
all 5256
imp 5257 89
* 1 5254
+ 5259 5
= 127 5260
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
imp 5258 5265
imp 5266 89
= 224 5239
imp 5268 89
all 5269
imp 5270 89
+ 5244 127
= 1139 5272
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
imp 5271 5277
imp 5278 89
* 1085 1139
s 5280
= 1304 5281
imp 5282 89
all 5283
imp 5284 89
* 1 5281
+ 5286 225
= 1362 5287
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
imp 5285 5292
imp 5293 89
= 7 5281
imp 5295 89
all 5296
imp 5297 89
+ 5286 5
= 1362 5299
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
imp 5298 5304
imp 5305 89
= 127 1
imp 5306 5307
imp 5294 5308
* 2465 1362
s 5310
= 169 5311
imp 5312 89
all 5313
imp 5314 89
* 1 5311
+ 5316 17
= 1433 5317
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
imp 5315 5322
imp 5323 89
= 7 5311
imp 5325 89
all 5326
imp 5327 89
+ 5316 5
= 1433 5329
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
imp 5328 5334
imp 5335 89
imp 5336 104
imp 5324 5337
all 5338
* 246 1433
s 5340
= 169 5341
imp 5342 89
all 5343
imp 5344 89
* 1 5341
+ 5346 17
= 1769 5347
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 5345 5352
imp 5353 89
= 7 5341
imp 5355 89
all 5356
imp 5357 89
+ 5346 5
= 1769 5359
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
imp 5358 5364
imp 5365 89
imp 5366 104
imp 5354 5367
all 5368
all 5369
= 1865 314
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 312 5375
imp 5376 89
= 1865 326
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
imp 325 5382
imp 5383 89
imp 5384 104
imp 5377 5385
all 5386
all 5387
all 5388
spec 339 525 1292
spec 5389 476 5390
spec 5370 225 5391
spec 5339 112 5392
spec 5309 1 5393
mp 5279 5394 1292
mp 5252 5395 1292
subst 5267 112 1 5396 1292
intro 5397
* 6 1139
s 5399
= 169 5400
imp 5401 89
all 5402
imp 5403 89
* 1 5400
+ 5405 17
= 1362 5406
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
imp 5404 5411
imp 5412 89
= 1 470
refl 225
law 5415
subst 5414 225 5 5237 5416
subst 5413 5 225 5417 1292
mp 5252 5398 5418
subst 5236 225 5 5237 5419
mp 4556 1292 5420
intro 5421
mp 5150 5221 5422
intro 5423
dne 5424
intro 5425
intro 5426
gen 5427
gen 5428
mp 4919 5148 5429
intro 5430
intro 5431
mp 4941 1292 1292
intro 5433
intro 5434
mp 4943 1292 5435
intro 5436
dne 5437
mp 4941 5432 5438
intro 5439
mp 4937 1292 1292
intro 5441
intro 5442
mp 4943 1292 5443
intro 5444
dne 5445
mp 4937 5440 5446
intro 5447
mp 4944 5448 1292
mp 5147 1292 5449
intro 5450
gen 5451
mp 4946 5140 5452
intro 5453
dne 5454
mp 4922 1292 5455
intro 5456
gen 5457
mp 4898 4915 5458
intro 5459
dne 5460
mp 4896 1292 5461
intro 5462
gen 5463
mp 4797 4885 5464
intro 5465
dne 5466
intro 5467
= 25 168
imp 5469 89
all 5470
imp 5471 89
imp 186 108
imp 5472 5473
spec 124 193 2111
spec 5474 17 5475
mp 102 5476 2213
mp 789 5477 1292
mp 697 5468 5478
intro 5479
intro 5480
gen 5481
mp 4821 4884 5482
mp 4800 4808 5483
intro 5484
intro 5485
intro 5486
gen 5487
gen 5488
gen 5489
gen 5490
mp 935 4787 5491
intro 5492
mp 289 1292 1292
intro 5494
intro 5495
mp 291 1292 5496
intro 5497
dne 5498
+ 5 284
= 5500 127
spec 5078 284 1292
* 5 308
+ 17 5503
= 5504 1
= 1 225
refl 127
law 5507
subst 5506 127 285 1292 5508
= 25 42
spec 15 5 1292
spec 5510 284 5511
subst 5505 285 127 5509 5512
mp 5501 5502 5513
intro 5514
mp 5080 1292 5515
intro 5516
gen 5517
mp 288 5499 5518
intro 5519
dne 5520
intro 5521
gen 5522
gen 5523
gen 5524
gen 5525
mp 902 5493 5526
intro 5527
= 7 127
imp 5529 89
all 5530
imp 5531 89
* 6 225
s 5533
* 5534 1
* 4924 17
s 5536
= 5535 5537
imp 5538 89
all 5539
imp 5540 89
imp 5532 5541
all 5542
imp 5543 89
all 5544
imp 204 572
imp 662 5546
all 5547
* 6 470
s 5549
* 5550 1
* 3228 17
s 5552
= 5551 5553
imp 5554 89
all 5555
imp 5556 89
imp 789 5557
all 5558
imp 5559 89
all 5560
imp 5561 89
imp 5548 5562
imp 738 5563
spec 806 17 1292
spec 5564 5 5565
mp 844 5566 1292
mp 847 5567 1292
= 414 4924
imp 5569 89
all 5570
imp 5571 89
+ 4929 112
= 5 5573
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
imp 5572 5578
imp 5579 89
imp 968 4556
imp 953 5581
all 5582
all 5583
imp 5584 89
imp 5580 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
* 308 5
s 5591
* 307 225
+ 5593 17
* 5592 5594
+ 225 5595
= 5596 314
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
imp 312 5601
imp 5602 89
* 4955 112
s 5604
* 4954 361
+ 5606 127
* 5605 5607
+ 361 5608
= 5609 866
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 864 5614
imp 5615 89
imp 873 5616
imp 858 5617
all 5618
all 5619
imp 5620 89
imp 5603 5621
imp 5622 89
s 293
* 278 127
+ 5625 5
* 5624 5626
+ 127 5627
spec 5588 5628 1292
= 25 307
imp 5630 89
all 5631
imp 5632 89
imp 121 3512
spec 175 5 1292
spec 5634 278 5635
= 128 307
imp 5637 89
all 5638
imp 5639 89
= 25 127
imp 5641 89
all 5642
imp 5643 89
= 113 225
imp 5645 89
all 5646
imp 5647 89
imp 1628 121
imp 5648 5649
imp 108 906
imp 1599 5651
all 5652
spec 125 5 1292
spec 5653 112 5654
spec 5650 278 5655
mp 5644 5656 1292
+ 3097 1
= 5658 307
imp 5659 89
all 5660
imp 5661 89
= 128 3097
imp 5663 89
all 5664
imp 5665 89
* 51 225
= 1624 5667
imp 5668 89
all 5669
imp 5670 89
+ 5667 1
= 5672 5
imp 5673 89
all 5674
imp 5675 89
imp 5676 1628
imp 5671 5677
spec 2208 3074 2209
spec 5678 278 5679
= 112 3074
imp 5307 1628
spec 110 112 1292
spec 5682 3074 5683
= 1 3097
spec 56 112 1292
refl 3074
law 5687
subst 5685 3074 112 5686 5688
mp 5681 5684 5689
mp 5666 5680 5690
= 341 246
imp 5692 89
all 5693
imp 5694 89
= 341 223
imp 5696 89
all 5697
imp 5698 89
= 5672 231
imp 5700 89
all 5701
imp 5702 89
imp 1628 5703
imp 5699 5704
= 341 226
imp 5706 89
all 5707
imp 5708 89
+ 3112 1
= 5710 542
imp 5711 89
all 5712
imp 5713 89
imp 108 5714
imp 5709 5715
all 5716
= 5710 148
imp 5718 89
all 5719
imp 5720 89
imp 108 5721
imp 844 5722
all 5723
all 5724
spec 157 51 1292
spec 5725 168 5726
spec 5717 112 5727
spec 5705 112 5728
spec 445 17 1292
mp 5695 5729 5730
mp 2122 5731 2166
mp 5662 5691 5732
mp 5640 5657 5733
mp 5633 5636 5734
mp 312 1292 5735
* 1 5626
+ 5737 127
* 5738 279
+ 5739 5
= 5628 5740
spec 5598 5738 1292
s 821
* 5743 5594
+ 225 5744
* 1 5594
+ 5746 225
* 5747 308
+ 5748 17
= 5745 5749
* 4924 1
s 5751
* 4923 470
+ 5753 5
* 5752 5754
+ 470 5755
* 1 5754
+ 5757 470
* 5758 4924
+ 5759 5
= 5756 5760
all 5761
* 4955 1
s 5763
* 4954 17
+ 5765 5
* 5764 5766
+ 17 5767
* 1 5766
+ 5769 17
* 5770 4955
+ 5771 5
= 5768 5772
all 5773
all 5774
spec 819 278 1292
spec 5775 127 5776
spec 5762 5 5777
spec 5750 1 5778
mp 5741 5742 5779
intro 5780
mp 5600 5736 5781
intro 5782
mp 5603 1292 5783
* 860 1
= 5785 5608
imp 5786 89
all 5787
imp 5788 89
* 4057 1
= 5790 5
imp 5791 89
all 5792
imp 5793 89
+ 476 5
= 5795 4094
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
imp 4093 5800
imp 5801 89
imp 5794 5802
imp 4101 5803
+ 5753 112
* 5537 5805
= 169 4103
imp 5807 89
all 5808
imp 5809 89
+ 4108 17
= 525 5811
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
imp 5810 5816
imp 5817 89
* 4103 1
= 5819 5
imp 5820 89
all 5821
imp 5822 89
+ 525 5
= 5824 5811
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
imp 5810 5829
imp 5830 89
imp 5823 5831
imp 5818 5832
all 5833
= 169 4679
imp 5835 89
all 5836
imp 5837 89
+ 4684 17
= 1139 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
imp 5838 5844
imp 5845 89
* 4679 1
= 5847 5
imp 5848 89
all 5849
imp 5850 89
+ 1139 5
= 5852 5839
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
imp 5838 5857
imp 5858 89
imp 5851 5859
imp 5846 5860
all 5861
all 5862
= 1362 314
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
imp 312 5868
imp 5869 89
+ 1362 5
= 5871 314
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
imp 312 5876
imp 5877 89
imp 825 5878
imp 5870 5879
all 5880
all 5881
all 5882
spec 839 470 1292
spec 5883 225 5884
spec 5863 5 5885
spec 5834 1 5886
spec 5804 5806 5887
mp 873 5888 1292
= 5785 5605
imp 5890 89
all 5891
imp 5892 89
* 471 361
s 5894
* 5895 127
s 5896
= 5790 5897
imp 5898 89
all 5899
imp 5900 89
* 5897 5
= 5790 5902
imp 5903 89
all 5904
imp 5905 89
imp 5901 5906
= 5819 17
imp 5908 89
all 5909
imp 5910 89
= 5819 69
imp 5912 89
all 5913
imp 5914 89
imp 5911 5915
all 5916
spec 682 5534 1292
spec 5917 5537 5918
spec 5907 5805 5919
= 7 470
imp 5921 89
all 5922
imp 5923 89
* 6 361
s 5925
* 5926 1
= 5927 5897
imp 5928 89
all 5929
imp 5930 89
imp 5924 5931
spec 5932 5 1292
mp 858 5933 1292
mp 5893 5920 5934
mp 5789 5889 5935
intro 5936
intro 5937
gen 5938
gen 5939
mp 5620 5784 5940
intro 5941
mp 5623 5629 5942
intro 5943
mp 5590 1292 5944
intro 5945
gen 5946
mp 5545 5568 5947
intro 5948
dne 5949
intro 5950
intro 5951
intro 5952
gen 5953
gen 5954
gen 5955
gen 5956
mp 897 5528 5957
intro 5958
mp 312 1292 1292
intro 5960
intro 5961
mp 320 1292 5962
intro 5963
dne 5964
mp 312 1292 5965
mp 318 1292 1292
intro 5967
intro 5968
mp 320 1292 5969
intro 5970
dne 5971
= 2137 5573
imp 5973 89
all 5974
imp 5975 89
= 5751 17
imp 5977 89
all 5978
+ 361 112
+ 4960 127
= 5980 5981
imp 5982 89
all 5983
imp 5984 89
* 8 4924
+ 5986 112
= 2137 5987
spec 5983 8 1292
* 18 4955
+ 5990 127
= 2053 5991
* 5 4924
+ 5993 112
= 1 361
refl 470
law 5996
subst 5995 470 5994 1292 5997
* 17 4955
+ 5999 127
+ 6000 1
= 6001 5991
= 1 112
* 4955 5
= 1 6004
refl 5751
law 6006
subst 6005 5751 17 1292 6007
refl 17
law 6009
subst 6003 17 5751 6008 6010
+ 6000 6004
= 6012 1
* 127 225
* 1 6014
* 1 225
* 5 6014
* 5 225
+ 6018 112
+ 6017 6019
+ 5 6020
+ 6016 6021
+ 6015 6022
+ 1 6023
= 1 5991
= 5991 1
+ 6017 6018
+ 5 6027
+ 6016 6028
+ 6015 6029
+ 1 6030
+ 6031 112
* 225 470
* 5 6033
* 5 470
* 17 6033
* 17 470
+ 6036 6037
+ 17 6038
+ 6035 6039
+ 6034 6040
+ 5 6041
+ 6042 127
= 6043 1
+ 6030 112
+ 1 6045
+ 6041 127
+ 5 6047
= 6048 8
= 6047 1
+ 6029 112
+ 6015 6051
+ 6040 127
+ 6034 6053
+ 6034 1
= 6054 6055
= 6053 1
+ 6028 112
+ 6016 6058
+ 6039 127
+ 6035 6060
+ 6035 1
= 6061 6062
= 6060 1
+ 6027 112
+ 5 6065
+ 6038 127
+ 17 6067
= 6068 25
+ 6038 1
+ 6037 1
+ 6036 6071
= 6070 6072
* 470 361
* 112 6074
+ 6075 5
+ 6076 1
+ 6075 8
= 6077 6078
all 6079
spec 23 6017 1292
spec 6080 6018 6081
spec 6073 112 6082
refl 6066
law 6084
subst 6069 6065 6020 6083 6085
+ 6039 1
+ 17 6070
= 6087 6088
+ 112 8
= 159 6090
all 6091
spec 23 5 1292
spec 6092 6027 6093
spec 6089 112 6094
subst 6064 6066 6021 6086 6095
refl 6059
law 6097
subst 6063 6058 6021 6096 6098
+ 6040 1
+ 6035 6087
= 6100 6101
* 17 361
+ 6103 5
+ 6104 1
+ 6103 8
= 6105 6106
all 6107
spec 23 6016 1292
spec 6108 6028 6109
spec 6102 112 6110
subst 6057 6059 6022 6099 6111
refl 6052
law 6113
subst 6056 6051 6022 6112 6114
+ 6041 1
+ 6034 6100
= 6116 6117
* 17 6074
+ 6119 5
+ 6120 1
+ 6119 8
= 6121 6122
all 6123
spec 23 6015 1292
spec 6124 6029 6125
spec 6118 112 6126
subst 6050 6052 6023 6115 6127
refl 6046
law 6129
subst 6049 6045 6023 6128 6130
+ 6042 1
+ 5 6116
= 6132 6133
spec 23 1 1292
spec 22 6030 6135
spec 6134 112 6136
subst 6044 6046 6024 6131 6137
= 5991 2293
= 5990 1
+ 6014 225
+ 51 6141
* 13 6142
+ 5 17
+ 6033 470
+ 51 6145
* 6144 6146
= 6147 1
+ 6015 6016
+ 1 6149
+ 6150 6028
+ 6034 6035
+ 5 6152
+ 6153 6039
= 6154 1
+ 6149 6028
+ 1 6156
+ 6152 6039
+ 5 6158
= 6159 8
+ 6152 1
+ 6034 6062
= 6161 6162
spec 6124 6016 6125
spec 6163 6028 6164
refl 6157
law 6166
subst 6160 6156 6030 6165 6167
+ 6153 1
+ 5 6161
= 6169 6170
spec 22 6149 6135
spec 6171 6028 6172
subst 6155 6157 6031 6168 6173
* 1 6142
* 5 6142
+ 6175 6176
* 5 6146
* 17 6146
+ 6178 6179
= 6180 1
+ 6150 6176
+ 6153 6179
= 6183 6169
= 6179 1
* 5 51
* 5 6141
+ 6186 6187
* 17 51
* 17 6145
+ 6189 6190
= 6191 1
+ 5 6187
+ 17 6190
= 6194 25
+ 6033 1
* 17 6196
+ 6036 70
= 6197 6198
* 112 8
+ 148 671
= 6200 6201
all 6202
spec 74 5 1292
spec 6203 6014 6204
spec 6199 225 6205
refl 6193
law 6207
subst 6195 6187 6027 6206 6208
+ 1 6190
= 6191 6210
spec 53 5 1292
refl 6188
law 6213
subst 6211 6186 5 6212 6214
subst 6192 6193 6028 6209 6215
* 17 341
+ 6189 70
= 6217 6218
spec 6203 51 6204
spec 6219 6141 6220
subst 6185 6188 6028 6216 6221
refl 6182
law 6223
subst 6184 6176 6028 6222 6224
+ 1 6179
= 6180 6226
= 6178 1
* 1 6141
+ 52 6229
* 5 6145
+ 6186 6231
= 6232 1
+ 1 6229
+ 5 6231
= 6235 8
* 5 6196
+ 6034 59
= 6237 6238
spec 74 1 1292
spec 73 6014 6240
spec 6239 225 6241
refl 6234
law 6243
subst 6236 6229 6149 6242 6244
+ 1 6231
= 6232 6246
spec 53 1 1292
refl 6230
law 6249
subst 6247 52 1 6248 6250
subst 6233 6234 6150 6245 6251
* 5 341
+ 6186 59
= 6253 6254
spec 73 51 6240
spec 6255 6141 6256
subst 6228 6230 6150 6252 6257
refl 6177
law 6259
subst 6227 6175 6150 6258 6260
subst 6181 6182 6151 6225 6261
* 6144 1
+ 59 70
= 6263 6264
spec 80 1 1292
spec 79 5 6266
spec 6265 6142 6267
subst 6148 6177 6151 6262 6268
subst 6148 6151 6031 6174 6269
* 13 4924
* 6144 4955
= 6272 6263
= 4955 1
+ 6141 51
+ 6145 51
= 6276 1
+ 51 225
+ 6014 6278
+ 6033 341
+ 51 6196
= 6280 6281
+ 6074 8
+ 6074 1
+ 5 6284
= 6283 6285
all 6286
spec 34 6014 1292
spec 6287 51 6288
spec 6282 225 6289
+ 6014 1979
+ 470 51
+ 6033 6292
= 6293 6196
+ 1 470
= 2042 6295
spec 15 225 1292
spec 6296 51 6297
refl 6291
law 6299
subst 6294 1979 6278 6298 6300
+ 6145 1
+ 6033 2042
= 6302 6303
+ 6074 5
+ 6305 1
= 6306 6283
all 6307
spec 23 6014 1292
spec 6308 225 6309
spec 6304 51 6310
subst 6277 6291 6279 6301 6311
subst 6277 6279 6142 6290 6312
s 6141
= 1 6276
+ 6141 0
s 6316
+ 6145 0
s 6318
= 6319 193
add0 6141
law 6321
refl 6317
law 6323
subst 6320 6316 6141 6322 6324
addS 6141 0
law 6326
subst 6277 6317 6314 6325 6327
refl 6275
law 6329
subst 6315 6275 6314 6328 6330
= 4955 193
= 4954 1
* 1965 225
* 6278 470
= 6335 1
+ 225 6014
spec 6296 6014 6297
+ 5667 6014
* 51 470
+ 6340 6033
+ 1 6033
= 6341 6342
spec 56 225 1292
refl 6339
law 6345
subst 6343 5667 225 6344 6346
* 6278 1
* 225 1
+ 55 6349
= 6348 6350
+ 51 5
* 6352 1
+ 55 59
= 6353 6354
all 6355
spec 80 51 1292
spec 6356 127 6357
spec 6351 225 6358
subst 6336 6339 6337 6347 6359
subst 6336 6337 6141 6338 6360
* 1 470
= 4954 6362
= 226 1
= 1 1979
= 1979 1
+ 127 0
s 6367
= 1253 193
add0 127
law 6370
refl 6368
law 6372
subst 6369 6367 127 6371 6373
addS 127 0
law 6375
subst 6366 6368 223 6374 6376
refl 1977
law 6378
subst 6365 1977 223 6377 6379
subst 6364 1977 1965 1985 6380
refl 4923
law 6382
subst 6363 223 1965 6381 6383
subst 6333 6334 6141 6361 6384
refl 4924
law 6386
subst 6332 4923 6141 6385 6387
subst 6274 6314 6275 6331 6388
subst 6274 6275 6142 6313 6389
refl 6271
law 6391
subst 6273 4924 6142 6390 6392
= 5990 4960
spec 5510 1 5511
refl 5986
law 6396
subst 6394 8 13 6395 6397
subst 6140 6271 6143 6393 6398
subst 6140 6143 6031 6270 6399
refl 5987
law 6401
subst 6139 5986 6031 6400 6402
subst 6026 6032 6024 6138 6403
subst 6025 5987 6024 6404 6402
+ 6021 6150
+ 6037 127
+ 6036 6407
+ 17 6408
+ 6409 6153
= 6410 1
+ 6016 6020
+ 6015 6412
+ 1 6413
+ 5 6414
+ 6035 6408
+ 6034 6416
+ 5 6417
+ 17 6418
= 6419 1
+ 5 6413
+ 1 6421
+ 17 6417
+ 5 6423
= 6424 8
= 6423 1
+ 5 6412
+ 6015 6427
+ 17 6416
+ 6034 6429
= 6430 6055
+ 17 6062
+ 6035 25
= 6432 6433
+ 5 113
= 6090 6435
all 6436
spec 34 5 1292
spec 6437 6016 6438
spec 6434 6020 6439
refl 6428
law 6441
subst 6431 6427 6022 6440 6442
+ 17 6055
+ 6034 25
= 6444 6445
spec 6437 6015 6438
spec 6446 6412 6447
subst 6426 6428 6023 6443 6448
refl 6422
law 6450
subst 6425 6421 6023 6449 6451
spec 6437 1 6438
spec 32 6413 6453
subst 6420 6422 6024 6452 6454
+ 6020 6150
+ 5 6456
+ 6408 6153
+ 17 6458
= 6459 25
= 6458 1
+ 6016 6019
+ 6015 6462
+ 1 6463
+ 6017 6464
+ 6035 6407
+ 6034 6466
+ 5 6467
+ 6036 6468
= 6469 1
+ 6017 6463
+ 1 6471
+ 6036 6467
+ 5 6473
= 6474 8
= 6473 1
+ 6017 6462
+ 6015 6477
+ 6036 6466
+ 6034 6479
= 6480 6055
+ 6036 6062
+ 6036 1
+ 6035 6483
= 6482 6484
+ 6075 1
+ 5 6486
= 6078 6487
all 6488
spec 34 6017 1292
spec 6489 6016 6490
spec 6485 6019 6491
refl 6478
law 6493
subst 6481 6477 6412 6492 6494
+ 6036 6055
+ 6034 6483
= 6496 6497
spec 6489 6015 6490
spec 6498 6462 6499
subst 6476 6478 6413 6495 6500
refl 6472
law 6502
subst 6475 6471 6413 6501 6503
+ 6036 8
+ 5 6483
= 6505 6506
spec 6489 1 6490
spec 6507 6463 6508
subst 6470 6472 6414 6504 6509
+ 6019 6150
+ 6017 6511
+ 6407 6153
+ 6036 6513
= 6514 6483
= 6513 1
+ 6016 112
+ 6015 6517
+ 1 6518
+ 6018 6519
+ 6035 127
+ 6034 6521
+ 5 6522
+ 6037 6523
= 6524 1
+ 6018 6518
+ 1 6526
+ 6037 6522
+ 5 6528
= 6529 8
= 6528 1
+ 6018 6517
+ 6015 6532
+ 6037 6521
+ 6034 6534
= 6535 6055
+ 6037 6062
+ 6035 6071
= 6537 6538
* 112 361
+ 6540 8
+ 6540 1
+ 5 6542
= 6541 6543
all 6544
spec 34 6018 1292
spec 6545 6016 6546
spec 6539 112 6547
refl 6533
law 6549
subst 6536 6532 6462 6548 6550
+ 6037 6055
+ 6034 6071
= 6552 6553
spec 6545 6015 6546
spec 6554 6517 6555
subst 6531 6533 6463 6551 6556
refl 6527
law 6558
subst 6530 6526 6463 6557 6559
+ 6037 8
+ 5 6071
= 6561 6562
spec 6545 1 6546
spec 6563 6518 6564
subst 6525 6527 6464 6560 6565
+ 112 6150
+ 6018 6567
+ 127 6153
+ 6037 6569
= 6570 6071
= 6569 1
+ 112 6149
+ 1 6573
+ 127 6152
+ 5 6575
= 6576 8
= 6575 1
+ 112 6016
+ 6015 6579
+ 127 6035
+ 6034 6581
= 6582 6055
spec 2294 6016 2295
refl 6580
law 6585
subst 6583 6579 6517 6584 6586
+ 127 6055
+ 6034 128
= 6588 6589
spec 2306 6015 2307
spec 6590 6016 6591
subst 6578 6580 6518 6587 6592
refl 6574
law 6594
subst 6577 6573 6518 6593 6595
spec 2306 1 2307
spec 1972 6149 6597
subst 6572 6574 6519 6596 6598
refl 6568
law 6600
subst 6571 6567 6519 6599 6601
+ 6407 1
+ 6037 128
= 6603 6604
+ 6540 5
+ 6606 1
= 6607 6541
all 6608
spec 23 6018 1292
spec 6609 112 6610
spec 6605 6150 6611
subst 6516 6568 6520 6602 6612
subst 6516 6520 6464 6566 6613
refl 6512
law 6615
subst 6515 6511 6464 6614 6616
+ 6408 1
+ 6036 6603
= 6618 6619
spec 6080 6019 6081
spec 6620 6150 6621
subst 6461 6512 6465 6617 6622
subst 6461 6465 6414 6510 6623
refl 6457
law 6625
subst 6460 6456 6414 6624 6626
+ 6409 1
+ 17 6618
= 6628 6629
spec 6092 6020 6093
spec 6630 6150 6631
subst 6411 6457 6415 6627 6632
subst 6411 6415 6024 6455 6633
+ 6021 5751
+ 6409 6004
= 6636 6628
= 6004 1
* 6142 1
* 6146 5
= 6640 1
* 6141 1
+ 55 6642
* 6145 5
+ 342 6644
= 6645 1
+ 1 6642
+ 5 6644
= 6648 8
= 6644 1
* 6014 1
+ 6651 6349
* 6033 5
* 470 5
+ 6653 6654
= 6655 1
+ 6015 6349
+ 6034 6654
= 6658 6055
* 470 1
= 6660 6362
spec 66 225 1292
spec 6661 1 6662
refl 6657
law 6664
subst 6659 6349 6016 6663 6665
+ 1 6654
= 6655 6667
= 6653 1
* 127 6016
* 225 6035
= 6671 1
* 1 127
* 6673 225
* 6018 1
* 5 6349
= 6675 6676
spec 86 1 1292
spec 85 127 6678
spec 6677 225 6679
* 127 1
* 6681 225
* 225 5
* 6683 470
= 6684 6362
= 6349 6016
spec 66 127 1292
spec 6686 1 6687
refl 6682
law 6689
subst 6685 6681 6673 6688 6690
= 1 6684
* 6683 1
* 225 59
= 6693 6694
* 6654 1
* 470 59
= 6696 6697
all 6698
spec 86 127 1292
spec 6699 1 6700
spec 6695 225 6701
subst 6692 6682 6670 6702 6690
subst 6672 6682 6674 6691 6703
subst 6672 6674 6015 6680 6704
* 127 6349
* 225 6654
= 6707 6349
refl 6706
law 6709
subst 6708 6349 6016 6663 6710
* 6033 1
* 225 6660
= 6712 6713
spec 6699 225 6700
spec 6714 1 6715
subst 6669 6706 6670 6711 6716
subst 6669 6670 6015 6705 6717
refl 6652
law 6719
subst 6668 6651 6015 6718 6720
subst 6656 6657 6149 6666 6721
* 6145 1
+ 6712 6660
= 6723 6724
* 6305 1
* 6074 1
+ 6727 59
= 6726 6728
all 6729
spec 80 6014 1292
spec 6730 225 6731
spec 6725 1 6732
subst 6650 6652 6149 6722 6733
refl 6647
law 6735
subst 6649 6642 6149 6734 6736
+ 1 6644
= 6645 6738
spec 56 1 1292
refl 6643
law 6741
subst 6739 55 1 6740 6742
subst 6646 6647 6150 6737 6743
* 6146 1
+ 55 6723
= 6745 6746
spec 6356 6141 6357
spec 6747 1 6748
subst 6641 6643 6150 6744 6749
= 6004 64
subst 6751 4924 6142 6390 6007
subst 6638 6639 6150 6750 6752
refl 6635
law 6754
subst 6637 5751 6150 6753 6755
+ 1 6004
= 6012 6757
= 6000 1
= 6000 2293
= 5999 1
= 5999 70
refl 5993
law 6763
subst 6762 4924 6142 6390 6764
subst 6761 6176 6028 6222 6765
refl 5994
law 6767
subst 6760 5993 6028 6766 6768
subst 6759 6058 6021 6096 6769
+ 5994 5751
refl 6771
law 6772
subst 6758 5994 6021 6770 6773
subst 6013 6635 6406 6756 6774
subst 6013 6406 6024 6634 6775
subst 6013 6024 5987 6405 6776
subst 6002 5751 17 6011 6777
subst 5992 5994 470 5998 6778
mp 5988 5989 6779
intro 6780
mp 5985 1292 6781
intro 6782
gen 6783
mp 5979 1292 6784
intro 6785
dne 6786
mp 5976 1292 6787
intro 6788
gen 6789
mp 317 5972 6790
intro 6791
dne 6792
mp 830 5966 6793
intro 6794
intro 6795
intro 6796
gen 6797
gen 6798
gen 6799
gen 6800
gen 6801
mp 840 5959 6802
intro 6803
* 127 112
+ 6805 17
* 936 6806
+ 112 6807
= 6808 1
* 5 112
* 1 6810
* 17 112
* 1 6812
* 112 112
* 17 6814
* 1 6815
+ 17 6812
+ 5 6817
+ 6816 6818
+ 6813 6819
+ 6811 6820
+ 64 6821
* 5 6806
+ 6823 112
* 6824 223
+ 6825 17
= 1 6826
= 6826 1
+ 6816 6817
+ 6813 6829
+ 6811 6830
+ 64 6831
+ 6832 5
* 5 17
* 17 127
* 5 6835
* 112 127
* 5 6837
* 127 127
* 112 6839
* 5 6840
+ 112 6837
+ 6841 6842
+ 6838 6843
+ 6836 6844
+ 6834 6845
+ 6846 17
= 6847 1
+ 6831 5
+ 64 6849
+ 6845 17
+ 6834 6851
+ 6834 1
= 6852 6853
= 6851 1
+ 6830 5
+ 6811 6856
+ 6844 17
+ 6836 6858
+ 6836 1
= 6859 6860
= 6858 1
+ 6829 5
+ 6813 6863
+ 6843 17
+ 6838 6865
+ 6838 1
= 6866 6867
= 6865 1
+ 6817 5
+ 6816 6870
+ 6842 17
+ 6841 6872
+ 6841 1
= 6873 6874
= 6872 1
+ 5 6812
+ 17 6877
+ 112 25
+ 17 113
= 6879 6880
spec 1973 5 1974
spec 6881 6812 6882
+ 6812 5
+ 17 6884
+ 6837 17
+ 112 6886
= 6887 113
+ 6837 1
+ 1 6837
= 6889 6890
spec 15 6812 1292
spec 6891 5 6892
refl 6885
law 6894
subst 6888 6884 6877 6893 6895
+ 6842 1
+ 112 6889
= 6897 6898
spec 1995 6812 1996
spec 6899 5 6900
subst 6876 6885 6878 6896 6901
subst 6876 6878 6818 6883 6902
refl 6871
law 6904
subst 6875 6870 6818 6903 6905
+ 6843 1
+ 6841 6897
= 6907 6908
* 225 225
* 127 6910
* 17 6911
+ 6912 5
+ 6913 1
+ 6912 8
= 6914 6915
all 6916
spec 23 6816 1292
spec 6917 6817 6918
spec 6909 5 6919
subst 6869 6871 6819 6906 6920
refl 6864
law 6922
subst 6868 6863 6819 6921 6923
+ 6844 1
+ 6838 6907
= 6925 6926
* 17 6014
+ 6928 5
+ 6929 1
+ 6928 8
= 6930 6931
all 6932
spec 23 6813 1292
spec 6933 6829 6934
spec 6927 5 6935
subst 6862 6864 6820 6924 6936
refl 6857
law 6938
subst 6861 6856 6820 6937 6939
+ 6845 1
+ 6836 6925
= 6941 6942
* 112 225
* 17 6944
+ 6945 5
+ 6946 1
+ 6945 8
= 6947 6948
all 6949
spec 23 6811 1292
spec 6950 6830 6951
spec 6943 5 6952
subst 6855 6857 6821 6940 6953
refl 6850
law 6955
subst 6854 6849 6821 6954 6956
+ 6846 1
+ 6834 6941
= 6958 6959
+ 6884 1
+ 6812 8
= 6961 6962
all 6963
spec 23 64 1292
spec 6964 6831 6965
spec 6960 5 6966
subst 6848 6850 6822 6957 6967
= 6826 42
= 6825 1
+ 6813 17
+ 64 6971
* 6972 2029
+ 6838 112
+ 6834 6974
* 6975 1965
= 6976 1
+ 64 6811
+ 6978 6830
+ 6834 6836
+ 6980 1
+ 6834 6860
= 6981 6982
spec 6964 6811 6965
spec 6983 6830 6984
* 64 2029
* 6971 2029
+ 6986 6987
* 6834 1965
* 6974 1965
+ 6989 6990
= 6991 1
+ 6978 6987
+ 6980 6990
= 6994 6981
= 6990 1
+ 6813 6816
+ 6997 6817
+ 6838 6841
+ 6999 1
+ 6838 6874
= 7000 7001
spec 6933 6816 6934
spec 7002 6817 7003
* 6813 2029
* 17 2029
+ 7005 7006
* 6838 1965
* 112 1965
+ 7008 7009
= 7010 1
+ 6997 7006
+ 6999 7009
= 7013 7000
= 7009 1
+ 6189 6812
* 112 51
+ 7017 6837
= 7018 6890
spec 53 17 1292
refl 7016
law 7021
subst 7019 6189 17 7020 7022
* 112 341
+ 7017 671
= 7024 7025
* 127 8
* 127 5
+ 7028 6681
= 7027 7029
all 7030
spec 74 17 1292
spec 7031 51 7032
spec 7026 112 7033
subst 7015 7016 6817 7023 7034
refl 7012
law 7036
subst 7014 7006 6817 7035 7037
+ 1 7009
= 7010 7039
= 7008 1
* 6813 51
* 6813 112
+ 7042 7043
* 6838 51
* 6838 127
+ 7045 7046
= 7047 1
+ 6813 7043
+ 6838 7046
= 7050 6867
= 7046 1
* 6812 112
* 1 7053
* 6837 127
* 5 7055
= 7056 59
* 6837 1
* 112 6681
= 7058 7059
* 7028 1
* 127 59
= 7061 7062
all 7063
spec 86 17 1292
spec 7064 112 7065
spec 7060 112 7066
refl 7054
law 7068
subst 7057 7053 6815 7067 7069
* 6838 1
* 5 7058
= 7071 7072
spec 85 6812 6678
spec 7073 112 7074
subst 7052 7054 6816 7070 7075
refl 7049
law 7077
subst 7051 7043 6816 7076 7078
+ 1 7046
= 7047 7080
spec 53 6813 1292
refl 7044
law 7083
subst 7081 7042 6813 7082 7084
subst 7048 7049 6997 7079 7085
* 6838 341
+ 7045 7071
= 7087 7088
* 6928 8
* 6928 5
* 6928 1
+ 7091 7092
= 7090 7093
all 7094
spec 74 6813 1292
spec 7095 51 7096
spec 7089 112 7097
subst 7041 7044 6997 7086 7098
refl 7007
law 7100
subst 7040 7005 6997 7099 7101
subst 7011 7012 6998 7038 7102
* 6974 1
+ 7071 671
= 7104 7105
* 6929 1
+ 7092 59
= 7107 7108
all 7109
spec 80 6813 1292
spec 7110 17 7111
spec 7106 2029 7112
subst 6996 7007 6998 7103 7113
subst 6996 6998 6830 7004 7114
refl 6993
law 7116
subst 6995 6987 6830 7115 7117
+ 1 6990
= 6991 7119
= 6989 1
* 64 51
* 64 112
+ 7122 7123
* 6834 51
* 6834 127
+ 7125 7126
= 7127 1
+ 64 7123
+ 6834 7126
= 7130 6853
* 6834 1
* 5 70
= 7132 7133
spec 85 5 6678
spec 7134 112 7135
refl 7129
law 7137
subst 7131 7123 6811 7136 7138
+ 1 7126
= 7127 7140
spec 53 64 1292
refl 7124
law 7143
subst 7141 7122 64 7142 7144
subst 7128 7129 6978 7139 7145
* 6834 341
+ 7125 7132
= 7147 7148
* 6812 8
* 6812 5
* 6812 1
+ 7151 7152
= 7150 7153
all 7154
spec 74 64 1292
spec 7155 51 7156
spec 7149 112 7157
subst 7121 7124 6978 7146 7158
refl 6988
law 7160
subst 7120 6986 6978 7159 7161
subst 6992 6993 6979 7118 7162
* 6975 1
+ 7132 7104
= 7164 7165
* 6884 1
+ 7152 59
= 7167 7168
all 7169
spec 80 64 1292
spec 7170 6971 7171
spec 7166 2029 7172
subst 6977 6988 6979 7163 7173
subst 6977 6979 6832 6985 7174
* 6972 246
* 6975 223
= 7177 7164
= 223 1
= 1 1977
= 1977 1
= 6368 193
add0 112
law 7183
refl 2062
law 7185
subst 7182 2061 112 7184 7186
addS 112 0
law 7188
subst 7181 2062 246 7187 7189
refl 2057
law 7191
subst 7180 2057 246 7190 7192
subst 7179 2057 2029 2326 7193
refl 7176
law 7195
subst 7178 246 2029 7194 7196
* 1 223
= 6825 7198
= 6824 1
+ 64 6813
+ 7201 17
+ 6834 6838
+ 7203 1
+ 6834 6867
= 7204 7205
spec 6964 6813 6965
spec 7206 17 7207
= 6824 2053
= 6823 1
* 1 6877
* 5 25
+ 6834 59
= 7212 7213
spec 73 5 6240
spec 7214 6812 7215
= 6823 59
= 6806 1
= 6806 42
= 6681 6673
spec 66 112 1292
spec 7220 17 7221
refl 809
law 7223
subst 7219 727 6812 7222 7224
subst 7218 6884 6877 6893 7225
refl 812
law 7227
subst 7217 809 6877 7226 7228
subst 7210 7211 7201 7216 7229
refl 813
law 7231
subst 7209 812 7201 7230 7232
subst 7200 7202 6972 7208 7233
refl 814
law 7235
subst 7199 813 6972 7234 7236
subst 6970 7176 6973 7197 7237
subst 6970 6973 6832 7175 7238
refl 815
law 7240
subst 6969 814 6832 7239 7241
subst 6828 6833 6822 6968 7242
subst 6827 815 6822 7243 7241
+ 6816 6877
+ 6813 7245
+ 6811 7246
+ 64 7247
+ 17 7248
+ 17 6837
+ 6841 7250
+ 6838 7251
+ 6836 7252
+ 6834 7253
+ 112 7254
= 7255 1
+ 17 7247
+ 64 7257
+ 112 7253
+ 6834 7259
= 7260 6853
= 7259 1
+ 17 7246
+ 6811 7263
+ 112 7252
+ 6836 7265
= 7266 6860
= 7265 1
+ 17 7245
+ 6813 7269
+ 112 7251
+ 6838 7271
= 7272 6867
= 7271 1
+ 6816 6878
+ 112 7250
+ 6841 7276
= 7277 6874
refl 7275
law 7279
subst 7278 6878 6818 6883 7280
+ 112 6874
+ 6841 113
= 7282 7283
spec 1973 6816 1974
spec 7284 6877 7285
subst 7274 7275 6819 7281 7286
refl 7270
law 7288
subst 7273 7269 6819 7287 7289
+ 112 6867
+ 6838 113
= 7291 7292
spec 1973 6813 1974
spec 7293 7245 7294
subst 7268 7270 6820 7290 7295
refl 7264
law 7297
subst 7267 7263 6820 7296 7298
+ 112 6860
+ 6836 113
= 7300 7301
spec 1973 6811 1974
spec 7302 7246 7303
subst 7262 7264 6821 7299 7304
refl 7258
law 7306
subst 7261 7257 6821 7305 7307
+ 112 6853
+ 6834 113
= 7309 7310
spec 1973 64 1974
spec 7311 7247 7312
subst 7256 7258 6822 7308 7313
= 6808 113
= 6807 1
* 1 112
+ 1 7317
+ 51 7318
* 7319 6877
* 5 127
+ 5 7321
+ 51 7322
* 7323 7250
= 7324 1
+ 6811 6997
+ 64 7326
+ 6877 7327
+ 6836 6999
+ 6834 7329
+ 7250 7330
= 7331 1
+ 6816 6812
+ 6813 7333
+ 6811 7334
+ 64 7335
+ 5 7336
+ 6841 6837
+ 6838 7338
+ 6836 7339
+ 6834 7340
+ 17 7341
= 7342 1
+ 5 7335
+ 64 7344
+ 17 7340
+ 6834 7346
= 7347 6853
= 7346 1
+ 5 7334
+ 6811 7350
+ 17 7339
+ 6836 7352
= 7353 6860
= 7352 1
+ 5 7333
+ 6813 7356
+ 17 7338
+ 6838 7358
= 7359 6867
+ 17 6874
+ 6841 25
= 7361 7362
spec 6437 6816 6438
spec 7363 6812 7364
refl 7357
law 7366
subst 7360 7356 7245 7365 7367
+ 17 6867
+ 6838 25
= 7369 7370
spec 6437 6813 6438
spec 7371 7333 7372
subst 7355 7357 7246 7368 7373
refl 7351
law 7375
subst 7354 7350 7246 7374 7376
+ 17 6860
+ 6836 25
= 7378 7379
spec 6437 6811 6438
spec 7380 7334 7381
subst 7349 7351 7247 7377 7382
refl 7345
law 7384
subst 7348 7344 7247 7383 7385
+ 17 6853
+ 6834 25
= 7387 7388
spec 6437 64 6438
spec 7389 7335 7390
subst 7343 7345 7248 7386 7391
+ 6812 7327
+ 5 7393
+ 6837 7330
+ 17 7395
= 7396 25
= 7395 1
+ 6812 7326
+ 64 7399
+ 6837 7329
+ 6834 7401
= 7402 6853
= 7401 1
+ 6812 6997
+ 6811 7405
+ 6837 6999
+ 6836 7407
= 7408 6860
= 7407 1
+ 6812 6816
+ 6813 7411
+ 6837 6841
+ 6838 7413
= 7414 6867
spec 6891 6816 6892
refl 7412
law 7417
subst 7415 7411 7333 7416 7418
+ 6837 6867
+ 6838 6889
= 7420 7421
+ 6014 8
+ 6014 1
+ 5 7424
= 7423 7425
all 7426
spec 34 6812 1292
spec 7427 6813 7428
spec 7422 6816 7429
subst 7410 7412 7334 7419 7430
refl 7406
law 7432
subst 7409 7405 7334 7431 7433
+ 6837 6860
+ 6836 6889
= 7435 7436
spec 7427 6811 7428
spec 7437 6997 7438
subst 7404 7406 7335 7434 7439
refl 7400
law 7441
subst 7403 7399 7335 7440 7442
+ 6837 6853
+ 6834 6889
= 7444 7445
spec 7427 64 7428
spec 7446 7326 7447
subst 7398 7400 7336 7443 7448
refl 7394
law 7450
subst 7397 7393 7336 7449 7451
+ 7250 1
+ 17 6889
= 7453 7454
spec 6092 6812 6093
spec 7455 7327 7456
subst 7332 7394 7337 7452 7457
subst 7332 7337 7248 7392 7458
* 51 6877
* 7318 6877
+ 7460 7461
* 51 7250
* 7322 7250
+ 7463 7464
= 7465 1
+ 6877 7461
+ 7250 7464
= 7468 7453
= 7464 1
+ 6811 6816
+ 7201 7471
+ 6836 6841
+ 7203 7473
= 7474 1
+ 6813 7471
+ 64 7476
+ 6838 7473
+ 6834 7478
= 7479 6853
+ 6838 6860
+ 6836 6867
= 7481 7482
+ 6928 1
+ 5 7484
= 6931 7485
all 7486
spec 34 6813 1292
spec 7487 6811 7488
spec 7483 6816 7489
refl 7477
law 7491
subst 7480 7476 7326 7490 7492
spec 7206 7471 7207
subst 7475 7477 7327 7493 7494
* 7317 6877
+ 7211 7496
* 5 7250
* 7321 7250
+ 7498 7499
= 7500 1
+ 7201 7496
+ 7203 7499
= 7503 7204
= 7499 1
* 7317 5
* 7317 6812
+ 7506 7507
* 7321 17
* 7321 6837
+ 7509 7510
= 7511 1
+ 6811 7507
+ 6836 7510
= 7514 6860
= 7510 1
* 112 6812
* 1 7517
* 127 6837
* 5 7519
= 7520 59
= 7519 1
* 727 112
* 6805 127
= 7524 6673
refl 7523
law 7526
subst 7525 727 6812 7222 7527
= 1 7524
* 6805 1
* 127 671
= 7530 7531
all 6695
spec 86 112 1292
spec 7533 17 7534
spec 7532 112 7535
subst 7529 7523 7517 7536 7527
subst 7522 7523 7053 7528 7537
subst 7522 7053 6815 7067 7538
refl 7518
law 7540
subst 7521 7517 6815 7539 7541
* 7321 1
* 5 6681
= 7543 7544
spec 85 112 6678
spec 7545 6812 7546
subst 7516 7518 6816 7542 7547
refl 7513
law 7549
subst 7515 7507 6816 7548 7550
+ 1 7510
= 7511 7552
= 7509 1
* 1 148
* 5 146
= 7556 59
spec 7220 5 7221
refl 7555
law 7559
subst 7557 148 6810 7558 7560
spec 7545 5 7546
subst 7554 7555 6811 7561 7562
refl 7508
law 7564
subst 7553 7506 6811 7563 7565
subst 7512 7513 7471 7551 7566
* 7321 25
+ 7509 7543
= 7568 7569
* 17 225
* 7571 8
* 7571 5
* 7571 1
+ 7573 7574
= 7572 7575
all 7576
spec 74 7317 1292
spec 7577 5 7578
spec 7570 6812 7579
subst 7505 7508 7471 7567 7580
refl 7502
law 7582
subst 7504 7496 7471 7581 7583
+ 1 7499
= 7500 7585
refl 7497
law 7587
subst 7586 7211 7201 7216 7588
subst 7501 7502 7472 7584 7589
* 7322 1
+ 59 7543
= 7591 7592
spec 79 7317 6266
spec 7593 6877 7594
subst 7470 7497 7472 7590 7595
subst 7470 7472 7327 7495 7596
refl 7467
law 7598
subst 7469 7461 7327 7597 7599
+ 1 7464
= 7465 7601
= 7463 1
* 51 6812
+ 342 7604
* 51 6837
+ 3112 7606
= 7607 1
+ 5 7604
+ 17 7606
= 7610 25
spec 56 6812 1292
refl 7609
law 7613
subst 7611 7604 6812 7612 7614
+ 1 7606
= 7607 7616
spec 56 5 1292
refl 7605
law 7619
subst 7617 342 5 7618 7620
subst 7608 7609 6877 7615 7621
* 51 25
+ 3112 55
= 7623 7624
* 51 8
+ 342 55
= 7626 7627
all 7628
spec 74 51 1292
spec 7629 5 7630
spec 7625 6812 7631
subst 7603 7605 6877 7622 7632
refl 7462
law 7634
subst 7602 7460 6877 7633 7635
subst 7466 7467 7328 7600 7636
* 7323 1
+ 55 7591
= 7638 7639
spec 6356 7318 6357
spec 7640 6877 7641
subst 7325 7462 7328 7637 7642
subst 7325 7328 7248 7459 7643
* 7319 809
* 7323 6806
= 7646 7638
refl 7645
law 7648
subst 7647 809 6877 7226 7649
* 1 6806
= 6807 7651
= 936 1
+ 7318 51
+ 7322 51
= 7655 1
+ 51 7317
+ 1 7657
+ 5 341
+ 51 8
= 7659 7660
spec 34 1 1292
spec 33 51 7662
spec 7661 7317 7663
+ 7317 51
+ 1 7665
+ 7321 51
+ 5 7667
= 7668 8
+ 7321 1
+ 1 7321
= 7670 7671
spec 15 7317 1292
spec 7672 51 7673
refl 7666
law 7675
subst 7669 7665 7657 7674 7676
+ 7322 1
+ 5 7670
= 7678 7679
spec 22 7317 6135
spec 7680 51 7681
subst 7656 7666 7658 7677 7682
subst 7656 7658 7319 7664 7683
s 7318
= 1 7655
+ 7318 0
s 7687
+ 7322 0
s 7689
= 7690 193
add0 7318
law 7692
refl 7688
law 7694
subst 7691 7687 7318 7693 7695
addS 7318 0
law 7697
subst 7656 7688 7685 7696 7698
refl 7654
law 7700
subst 7686 7654 7685 7699 7701
= 936 193
= 231 1
* 2029 1
* 1965 5
= 7706 1
+ 55 671
+ 342 7028
= 7709 1
+ 1 671
+ 5 7028
= 7712 8
spec 7220 1 7221
refl 7711
law 7715
subst 7713 671 7317 7714 7716
+ 1 7028
= 7709 7718
refl 7708
law 7720
subst 7719 55 1 6740 7721
subst 7710 7711 7318 7717 7722
* 1965 1
+ 55 6681
= 7724 7725
spec 6356 112 6357
spec 7726 1 7727
subst 7707 7708 7318 7723 7728
= 231 64
refl 251
law 7731
subst 7730 246 2029 7194 7732
subst 7704 7705 7318 7729 7733
refl 808
law 7735
subst 7703 251 7318 7734 7736
subst 7653 7685 7654 7702 7737
subst 7653 7654 7319 7684 7738
refl 810
law 7740
subst 7652 808 7319 7739 7741
subst 7316 7645 7320 7650 7742
subst 7316 7320 7248 7644 7743
refl 811
law 7745
subst 7315 810 7248 7744 7746
subst 6809 7249 6822 7314 7747
subst 6809 6822 815 7244 7748
gen 7749
gen 7750
gen 7751
gen 7752
mp 820 6804 7753
intro 7754
imp 789 5541
all 7756
imp 7757 89
all 7758
imp 7759 89
imp 204 7760
all 7761
spec 7761 1 1292
spec 92 1 1292
mp 92 7763 7764
intro 7765
imp 263 5541
all 7767
imp 7768 89
all 7769
imp 7770 89
imp 219 7771
imp 7761 7772
all 7773
= 7 0
imp 7775 89
all 7776
imp 7777 89
imp 7778 798
all 7779
imp 7780 89
all 7781
imp 7782 89
imp 97 7783
ind 7761
* 6 112
s 7786
* 7787 1
* 279 0
s 7789
= 7788 7790
imp 7791 89
all 7792
imp 7793 89
imp 7778 7794
all 7795
spec 7781 0 1292
spec 181 1 1292
imp 97 186
imp 360 7799
spec 2236 0 2237
spec 7800 1 7801
mp 7778 7802 1292
spec 97 1 1292
mp 97 7803 7804
mp 180 7798 7805
intro 7806
dne 7807
intro 7808
gen 7809
mp 7796 7797 7810
intro 7811
intro 7812
mp 7784 7785 7813
spec 5474 5 5475
mp 102 7815 2213
mp 219 7816 1292
mp 204 1292 7817
= 7 223
imp 7819 89
all 7820
imp 7821 89
* 4955 17
s 7823
= 5551 7824
imp 7825 89
all 7826
imp 7827 89
imp 7822 7828
all 7829
imp 7830 89
all 7831
imp 7832 89
* 754 5
= 7834 5752
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
all 7839
= 113 112
imp 7841 89
all 7842
imp 7843 89
* 860 5
= 7845 5764
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 5532 7852
imp 2122 7853
imp 4953 7854
imp 4950 7855
imp 4494 365
imp 662 7857
all 7858
* 955 5
s 5790
= 7860 7861
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
imp 219 7868
imp 5080 7869
imp 7859 7870
imp 4999 7871
all 7872
= 341 361
imp 7874 89
all 7875
imp 7876 89
imp 742 480
imp 662 7878
all 7879
* 987 5
* 4202 1
s 7882
= 7881 7883
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 219 7890
imp 749 7891
imp 7880 7892
imp 7877 7893
all 7894
all 7895
spec 770 112 1292
spec 7896 17 7897
spec 7873 17 7898
spec 7856 5 7899
mp 738 7900 1292
mp 745 7901 1292
spec 92 17 1292
mp 7844 7902 7903
mp 1008 7904 1292
= 7 226
imp 7906 89
all 7907
imp 7908 89
* 5895 17
s 7910
= 5927 7911
imp 7912 89
all 7913
imp 7914 89
imp 7909 7915
all 7916
imp 7917 89
all 7918
imp 7919 89
= 7 471
imp 7921 89
all 7922
imp 7923 89
* 5223 1
* 5254 17
s 7926
= 7925 7927
imp 7928 89
all 7929
imp 7930 89
imp 7924 7931
all 7932
imp 7933 89
all 7934
imp 7935 89
* 127 7911
+ 7937 17
* 5895 7938
s 7939
= 5927 7940
imp 7941 89
all 7942
imp 7943 89
imp 7909 7944
all 7945
* 17 5752
+ 7947 1
spec 7934 7948 1292
* 987 1
= 7950 5
imp 7951 89
all 7952
imp 7953 89
s 6004
* 5605 7955
* 112 7955
+ 7957 5
* 4955 7958
s 7959
= 1 7940
* 5895 1
s 7962
* 127 7963
+ 7964 1
* 5895 7965
s 7966
* 5897 7963
= 7967 7968
* 5254 1
s 7970
* 5 7971
+ 7972 1
* 5254 7973
s 7974
* 5254 5
s 7976
* 7977 7971
= 7975 7978
all 7979
spec 781 4955 1292
spec 7980 112 7981
spec 7969 5 7982
refl 7960
law 7984
subst 7961 7960 7956 7983 7985
= 1 127
imp 7987 89
* 5897 7911
= 5927 7989
imp 7990 89
all 7991
imp 7992 89
* 5254 225
s 7994
= 7950 7995
imp 7996 89
all 7997
imp 7998 89
* 7995 5
= 7950 8000
imp 8001 89
all 8002
imp 8003 89
imp 7999 8004
= 5847 17
imp 8006 89
all 8007
imp 8008 89
= 5847 69
imp 8010 89
all 8011
imp 8012 89
imp 8009 8013
all 8014
* 193 470
s 8016
spec 682 8017 1292
spec 8015 5605 8018
spec 8005 7955 8019
= 7 225
imp 8021 89
all 8022
imp 8023 89
= 7925 7995
imp 8025 89
all 8026
imp 8027 89
imp 5924 8028
spec 8029 1 1292
spec 210 1 1292
spec 209 127 8031
spec 685 1 1292
spec 684 127 8033
mp 7909 8034 1292
mp 4349 8032 8035
mp 7988 8036 1292
mp 8024 8030 8037
mp 5931 8020 8038
mp 7993 1292 8039
intro 8040
* 5254 112
s 8042
* 7995 8043
= 7925 8044
imp 8045 89
all 8046
imp 8047 89
refl 1
law 8049
subst 1123 1 127 1292 8050
* 471 476
s 8052
* 8053 1
= 8054 5
imp 8055 89
all 8056
imp 8057 89
* 7955 5605
= 1 7989
* 5897 1
* 1 5897
= 8061 8062
spec 66 5605 1292
spec 8063 7955 8064
refl 7956
law 8066
subst 8060 7956 8059 8065 8067
* 4172 1
= 8069 7911
imp 8070 89
all 8071
imp 8072 89
= 8054 8043
imp 8074 89
all 8075
imp 8076 89
* 8043 5
= 8054 8078
imp 8079 89
all 8080
imp 8081 89
imp 8077 8082
* 1085 525
s 8084
* 8085 1
= 8086 17
imp 8087 89
all 8088
imp 8089 89
= 8086 69
imp 8091 89
all 8092
imp 8093 89
imp 8090 8094
all 8095
spec 682 4143 1292
spec 8096 7955 8097
spec 8083 5605 8098
* 4143 17
= 8100 7955
spec 8071 17 1292
mp 8101 8102 1292
intro 8103
mp 8073 8099 8104
subst 8058 8059 7956 8068 8105
subst 8048 127 1 8051 8106
mp 7993 1292 8107
intro 8108
mp 7988 8041 8109
intro 8110
dne 8111
subst 7954 7956 7960 7986 8112
intro 8113
gen 8114
mp 7946 7949 8115
intro 8116
mp 7936 1292 8117
intro 8118
gen 8119
mp 7837 1292 8120
intro 8121
dne 8122
mp 7920 1292 8123
intro 8124
gen 8125
mp 7840 7905 8126
intro 8127
dne 8128
mp 7833 1292 8129
intro 8130
gen 8131
mp 7759 7818 8132
intro 8133
dne 8134
intro 8135
intro 8136
gen 8137
mp 7774 7814 8138
mp 7762 7766 8139
intro 8140
intro 8141
gen 8142
gen 8143
mp 807 7755 8144
intro 8145
s 148
* 17 8147
+ 8148 5
* 112 8149
s 8150
= 8151 1
* 17 17
* 5 8153
* 1 8154
* 1 17
+ 8156 6834
+ 8155 8157
+ 51 8158
s 727
* 8160 8147
= 1 8161
= 8161 1
+ 51 6834
+ 51 8156
* 8164 8165
+ 51 6812
+ 51 6810
* 8167 8168
= 8169 1
+ 8155 6834
+ 8165 8171
* 5 6815
+ 8173 6812
+ 8168 8174
= 8175 1
+ 8156 8171
+ 51 8177
+ 6810 8174
+ 51 8179
= 8180 341
+ 8173 1
+ 6810 8182
+ 6810 1
+ 8173 8184
= 8183 8185
+ 6835 8
+ 6835 1
+ 5 8188
= 8187 8189
all 8190
spec 34 8156 1292
spec 8191 8155 8192
spec 8186 6834 8193
refl 8178
law 8195
subst 8181 8177 8158 8194 8196
+ 8168 1
+ 51 8184
= 8198 8199
+ 6352 1
= 8201 7660
all 8202
spec 23 51 1292
spec 8203 8156 8204
spec 8200 8171 8205
subst 8176 8178 8159 8197 8206
* 51 8165
* 6834 8165
+ 8208 8209
* 51 8168
* 6812 8168
+ 8211 8212
= 8213 1
+ 8165 8209
+ 8168 8212
= 8216 8198
= 8212 1
+ 6834 8155
+ 6812 1
+ 1 6812
= 8220 8221
spec 15 6834 1292
spec 8222 8155 8223
* 6834 8156
+ 7125 8225
* 6812 51
* 6812 6810
+ 8227 8228
= 8229 1
+ 6834 8225
+ 6812 8228
= 8232 8220
= 8228 1
* 1 8153
* 5 8235
* 5 6814
* 17 8237
= 8238 1
* 64 8153
spec 7134 8153 7135
* 59 8153
* 69 6814
* 1 6814
= 8243 8244
= 70 8156
spec 66 5 1292
spec 8246 1 8247
refl 8242
law 8249
subst 8245 59 64 8248 8250
= 1 8243
* 148 1
* 112 59
= 8253 8254
all 8255
spec 86 5 1292
spec 8256 1 8257
spec 84 8153 8258
subst 8252 8242 8236 8259 8250
subst 8239 8242 8240 8251 8260
subst 8239 8240 8155 8241 8261
* 17 8156
* 5 8263
* 112 6810
* 17 8265
= 8266 70
= 8265 1
* 8156 17
* 6810 1
* 5 671
= 8270 8271
spec 85 17 6678
spec 8272 17 8273
* 70 17
* 148 112
= 8276 7317
= 671 7317
spec 66 17 1292
spec 8278 1 8279
refl 8275
law 8281
subst 8277 70 8156 8280 8282
= 1 8276
spec 7064 1 7065
spec 8255 17 8285
subst 8284 8275 8263 8286 8282
subst 8268 8275 8269 8283 8287
subst 8268 8269 8235 8274 8288
refl 8264
law 8290
subst 8267 8263 8235 8289 8291
* 17 671
= 7152 8293
spec 8256 17 8257
spec 8294 8156 8295
subst 8234 8264 8236 8292 8296
subst 8234 8236 8155 8262 8297
refl 8231
law 8299
subst 8233 8225 8155 8298 8300
+ 1 8228
= 8229 8302
spec 53 6834 1292
refl 8226
law 8305
subst 8303 7125 6834 8304 8306
subst 8230 8231 8219 8301 8307
* 6812 341
+ 8227 7152
= 8309 8310
* 6837 8
* 6837 5
+ 8313 7058
= 8312 8314
all 8315
spec 74 6834 1292
spec 8316 51 8317
spec 8311 8156 8318
subst 8218 8226 8219 8308 8319
subst 8218 8219 8171 8224 8320
refl 8215
law 8322
subst 8217 8209 8171 8321 8323
+ 1 8212
= 8213 8325
= 8211 1
* 51 51
* 51 8156
+ 8328 8329
* 51 6810
+ 8328 8331
= 8332 1
+ 51 8329
+ 51 8331
= 8335 341
spec 56 8156 1292
refl 8334
law 8338
subst 8336 8329 8156 8337 8339
+ 1 8331
= 8332 8341
spec 56 51 1292
refl 8330
law 8344
subst 8342 8328 51 8343 8345
subst 8333 8334 8165 8340 8346
* 51 341
+ 8328 55
= 8348 8349
spec 7629 51 7630
spec 8350 8156 8351
subst 8327 8330 8165 8347 8352
refl 8210
law 8354
subst 8326 8208 8165 8353 8355
subst 8214 8215 8172 8324 8356
* 8167 1
+ 55 7152
= 8358 8359
spec 6356 6834 6357
spec 8360 8165 8361
subst 8170 8210 8172 8357 8362
subst 8170 8172 8159 8207 8363
* 8164 772
* 8167 8147
= 8366 8358
= 8147 1
+ 8156 51
+ 1 6810
= 8184 8370
spec 15 8156 1292
spec 8371 51 8372
s 8156
+ 6810 51
= 1 8375
= 8375 1
+ 8156 0
s 8378
+ 6810 0
s 8380
= 8381 193
add0 8156
law 8383
refl 8379
law 8385
subst 8382 8378 8156 8384 8386
addS 8156 0
law 8388
subst 8377 8379 8374 8387 8389
refl 8369
law 8391
subst 8376 8369 8374 8390 8392
= 8147 193
refl 772
law 8395
subst 8394 70 8156 8280 8396
subst 8368 8374 8369 8393 8397
subst 8368 8369 8165 8373 8398
refl 8365
law 8400
subst 8367 772 8165 8399 8401
* 1 8147
= 8161 8403
= 8160 1
+ 6834 51
spec 8222 51 8223
s 6834
+ 6812 51
= 1 8409
= 8409 1
+ 6834 0
s 8412
+ 6812 0
s 8414
= 8415 193
add0 6834
law 8417
refl 8413
law 8419
subst 8416 8412 6834 8418 8420
addS 6834 0
law 8422
subst 8411 8413 8408 8421 8423
refl 8406
law 8425
subst 8410 8406 8408 8424 8426
= 8160 193
spec 8278 5 8279
refl 777
law 8430
subst 8428 69 6834 8429 8431
subst 8405 8408 8406 8427 8432
subst 8405 8406 8164 8407 8433
refl 778
law 8435
subst 8404 777 8164 8434 8436
subst 8163 8365 8166 8402 8437
subst 8163 8166 8159 8364 8438
subst 8162 778 8159 8439 8436
+ 8158 51
+ 6810 6812
+ 8173 8442
+ 8443 51
= 8444 1
+ 51 8157
+ 8155 8446
+ 8173 341
+ 51 8182
= 8448 8449
* 17 6840
+ 8451 8
+ 8451 1
+ 5 8453
= 8452 8454
all 8455
spec 34 8155 1292
spec 8456 51 8457
spec 8450 8157 8458
+ 8157 51
+ 8155 8460
+ 8442 51
+ 8173 8462
= 8463 8182
= 8462 1
+ 8156 8164
+ 6810 341
= 8467 8199
spec 8191 51 8192
spec 8468 6834 8469
+ 8156 8406
+ 6810 8409
= 8472 8184
refl 8471
law 8474
subst 8473 8406 8164 8407 8475
+ 8442 1
+ 6810 8220
= 8477 8478
+ 6835 5
+ 8480 1
= 8481 8187
all 8482
spec 23 8156 1292
spec 8483 6834 8484
spec 8479 51 8485
subst 8465 8471 8466 8476 8486
subst 8465 8466 8446 8470 8487
refl 8461
law 8489
subst 8464 8460 8446 8488 8490
+ 8443 1
+ 8173 8477
= 8492 8493
+ 8451 5
+ 8495 1
= 8496 8452
all 8497
spec 23 8155 1292
spec 8498 8157 8499
spec 8494 51 8500
subst 8445 8461 8447 8491 8501
subst 8445 8447 8159 8459 8502
s 8158
= 1 8444
+ 8158 0
s 8506
+ 8443 0
s 8508
= 8509 193
add0 8158
law 8511
refl 8507
law 8513
subst 8510 8506 8158 8512 8514
addS 8158 0
law 8516
subst 8445 8507 8504 8515 8517
refl 8441
law 8519
subst 8505 8441 8504 8518 8520
= 8151 193
= 8150 1
* 1 6834
+ 8524 5
+ 1 8525
* 17 8526
* 5 6812
+ 8528 17
+ 5 8529
* 112 8530
= 8531 1
* 17 8525
+ 70 8533
* 112 8529
+ 148 8535
= 8536 1
+ 8156 8533
+ 6810 8535
= 8539 8184
= 8535 1
* 17 8524
+ 8542 69
* 112 8528
+ 8544 727
= 8545 1
+ 8155 69
+ 8173 727
= 8548 8182
refl 8547
law 8550
subst 8549 69 6834 8429 8551
+ 1 727
= 8545 8553
= 8544 1
* 17 6834
* 1 8556
* 5 7517
= 8558 59
= 7517 1
* 6834 17
spec 8294 17 8295
* 69 17
= 7523 7317
refl 8563
law 8565
subst 8564 69 6834 8429 8566
= 1 7523
* 727 1
* 112 70
= 8569 8570
spec 7064 5 7065
spec 8571 17 8572
subst 8568 8563 8556 8573 8566
subst 8560 8563 8561 8567 8574
subst 8560 8561 8154 8562 8575
refl 8557
law 8577
subst 8559 8556 8154 8576 8578
* 8156 6834
spec 8272 6834 8273
* 70 6834
* 148 6812
= 8583 6813
refl 8582
law 8585
subst 8584 70 8156 8280 8586
= 1 8583
spec 8255 6834 8285
subst 8588 8582 8542 8589 8586
subst 8555 8582 8580 8587 8590
subst 8555 8580 8557 8581 8591
subst 8555 8557 8155 8579 8592
refl 8543
law 8594
subst 8554 8542 8155 8593 8595
subst 8546 8547 8171 8552 8596
+ 8528 1
* 112 8598
+ 8544 671
= 8599 8600
spec 7031 8524 7032
spec 8601 5 8602
subst 8541 8543 8171 8597 8603
refl 8538
law 8605
subst 8540 8533 8171 8604 8606
+ 1 8535
= 8536 8608
refl 8534
law 8610
subst 8609 70 8156 8280 8611
subst 8537 8538 8177 8607 8612
spec 7031 1 7032
spec 6202 8525 8614
subst 8532 8534 8177 8613 8615
subst 8532 8177 8158 8194 8616
= 8150 671
= 8149 1
+ 8525 1
+ 8529 5
= 8621 1
+ 8524 13
+ 8528 8
+ 5 8598
= 8624 8625
* 17 6837
+ 8627 8
+ 8627 1
+ 5 8629
= 8628 8630
all 8631
spec 34 8524 1292
spec 8632 1 8633
spec 8626 5 8634
+ 8524 8
+ 8528 18
= 8637 8598
refl 8636
law 8639
subst 8638 8 13 6395 8640
+ 8529 1
+ 8528 25
= 8642 8643
+ 8627 5
+ 8645 1
= 8646 8628
all 8647
spec 23 8524 1292
spec 8648 5 8649
spec 8644 1 8650
subst 8622 8636 8623 8641 8651
subst 8622 8623 8526 8635 8652
= 8149 13
= 8148 1
* 5 8165
* 17 8168
= 8657 1
+ 5 8524
spec 5510 8524 5511
* 5 8156
+ 6186 8661
* 17 6810
+ 6189 8663
= 8664 1
+ 5 8661
+ 17 8663
= 8667 25
= 8663 1
* 64 17
spec 7134 17 7135
* 59 17
* 69 112
= 8673 7317
refl 8672
law 8675
subst 8674 59 64 8248 8676
= 1 8673
spec 84 17 8258
subst 8678 8672 8661 8679 8676
subst 8669 8672 8670 8677 8680
subst 8669 8670 8524 8671 8681
refl 8666
law 8683
subst 8668 8661 8524 8682 8684
+ 1 8663
= 8664 8686
refl 8662
law 8688
subst 8687 6186 5 6212 8689
subst 8665 8666 8659 8685 8690
spec 6219 8156 6220
subst 8658 8662 8659 8691 8692
subst 8658 8659 8525 8660 8693
= 8148 70
refl 773
law 8696
subst 8695 772 8165 8399 8697
subst 8655 8656 8525 8694 8698
refl 774
law 8700
subst 8654 773 8525 8699 8701
subst 8619 8620 8526 8653 8702
refl 775
law 8704
subst 8618 774 8526 8703 8705
subst 8523 8527 8158 8617 8706
refl 776
law 8708
subst 8522 775 8158 8707 8709
subst 8152 8504 8441 8521 8710
subst 8152 8441 8159 8503 8711
subst 8152 8159 778 8440 8712
gen 8713
gen 8714
gen 8715
mp 782 8146 8716
intro 8717
* 3228 5
* 4143 1
s 8720
= 8719 8721
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
= 58 225
imp 8729 89
all 8730
spec 4952 193 1292
spec 445 1 1292
mp 445 8732 8733
= 113 127
imp 8735 89
all 8736
imp 8737 89
imp 906 186
imp 4791 8739
spec 2236 17 2237
spec 8740 112 8741
+ 193 5
= 8743 17
spec 787 5 1292
+ 6 17
= 8746 1
+ 51 13
+ 168 5
= 1 8749
= 8749 1
+ 2027 5
= 8752 1
+ 51 18
= 8754 341
refl 7660
law 8756
subst 8755 8 13 6395 8757
+ 2027 1
+ 51 25
= 8759 8760
spec 8203 5 8204
spec 8761 1 8762
subst 8753 7660 8748 8758 8763
= 8749 13
= 168 1
+ 5 51
spec 5510 51 5511
= 1 2052
= 2052 1
s 1517
= 2060 193
refl 8771
law 8773
subst 8772 1517 5 1523 8774
addS 5 0
law 8776
subst 8770 8771 6 8775 8777
refl 8767
law 8779
subst 8769 8767 6 8778 8780
subst 8766 8767 6352 8768 8781
refl 7
law 8783
subst 8765 6 6352 8782 8784
subst 8751 8201 8748 8764 8785
subst 8750 7 8748 8786 8784
+ 341 5
spec 8203 1 8204
spec 8202 5 8789
= 8746 42
+ 1 51
spec 15 1 1292
spec 14 51 8793
= 1 8767
= 8767 1
+ 1 0
s 8797
= 8771 193
add0 1
law 8800
refl 8798
law 8802
subst 8799 8797 1 8801 8803
addS 1 0
law 8805
subst 8796 8798 193 8804 8806
refl 8792
law 8808
subst 8795 8792 193 8807 8809
subst 2241 8792 341 8794 8810
refl 8743
law 8812
subst 8791 193 341 8811 8813
subst 8747 8788 8748 8790 8814
subst 8747 8748 7 8787 8815
subst 8747 7 17 1292 8816
mp 8744 8745 8817
intro 8818
mp 789 8742 8819
mp 8738 8820 1292
mp 5532 8734 8821
* 5101 5
s 8069
= 8823 8824
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
* 3228 1
* 3227 3227
* 3227 8833
s 8834
= 8832 8835
imp 8836 89
all 8837
= 341 3227
imp 8839 89
all 8840
imp 8841 89
spec 725 750 1292
= 341 231
imp 8844 89
all 8845
imp 8846 89
imp 662 8847
imp 5699 8848
spec 669 168 1292
spec 8849 225 8850
mp 5695 8851 5730
mp 4999 8852 1292
mp 8842 8843 8853
* 226 476
s 8855
* 8856 5
s 8054
= 8857 8858
imp 8859 89
all 8860
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
* 223 17
* 223 5100
* 8866 8867
+ 8868 5
* 5101 8869
= 8870 8824
imp 8871 89
all 8872
imp 8873 89
* 246 3227
* 1484 8875
+ 8876 1
spec 8863 8877 1292
* 3228 8877
* 4143 8876
s 8880
= 8879 8881
spec 8872 8876 1292
= 8870 1
* 3228 8876
+ 8885 8832
* 5101 8868
+ 8887 8823
= 8888 1
+ 8885 8835
* 5100 5100
* 5100 8891
s 8892
+ 8887 8893
= 8894 1
* 859 8876
s 8896
+ 8885 8897
* 4056 8868
s 8899
+ 8887 8900
= 8901 1
+ 3228 859
* 8903 8876
s 8904
+ 5101 4056
* 8906 8868
s 8907
* 1 8868
s 8909
= 8908 8910
= 1 4172
= 4172 1
+ 246 168
* 8914 470
s 8915
+ 223 246
* 8917 361
s 8918
= 8919 1
+ 3227 859
s 8921
= 1 8906
+ 5101 1
+ 5100 1
s 8925
= 8924 8926
spec 11 3227 1292
spec 8927 859 8928
refl 8903
law 8930
subst 8923 8903 8922 8929 8931
= 8919 193
* 8917 1
+ 234 251
= 8934 8935
+ 226 5
* 8937 1
* 226 1
+ 8939 59
= 8938 8940
all 8941
spec 80 246 1292
spec 8942 168 8943
spec 8936 470 8944
refl 8916
law 8946
subst 8933 8915 8921 8945 8947
subst 8920 8922 8903 8932 8948
* 1 361
s 8950
= 4172 8951
+ 246 17
s 8953
= 1 8917
addS 246 17
law 8956
refl 8914
law 8958
subst 8955 8914 8954 8957 8959
= 226 193
+ 223 112
= 1 8962
refl 8953
law 8964
subst 8963 8953 127 1292 8965
refl 223
law 8967
subst 8961 127 8953 8966 8968
subst 6364 8954 8914 8960 8969
refl 4143
law 8971
subst 8952 223 8914 8970 8972
subst 8913 8916 8903 8949 8973
subst 8912 4143 8903 8974 8972
refl 8905
law 8976
subst 8911 8903 4143 8975 8977
+ 8885 8896
s 8979
+ 8887 8899
s 8981
= 8982 193
= 1 8907
* 8906 1
* 5101 1
* 4056 1
+ 8986 8987
= 8985 8988
+ 8856 5
* 8990 1
* 8856 1
+ 8992 59
= 8991 8993
all 8994
spec 80 3228 1292
spec 8995 859 8996
spec 8989 8876 8997
refl 8904
law 8999
subst 8984 8904 8979 8998 9000
refl 8980
law 9002
subst 8983 8979 8904 9001 9003
addS 8885 8896
law 9005
subst 8902 8980 8905 9004 9006
subst 8902 8905 8881 8978 9007
+ 8887 193
= 8894 9009
= 1 8899
= 8899 1
* 168 1484
* 470 8875
* 9013 9014
* 361 8867
* 1 9016
= 9017 8892
* 246 8866
= 1 9019
= 9019 1
* 168 5
* 246 9022
* 246 17
* 223 9024
= 9025 234
refl 9023
law 9027
subst 9026 9022 470 1292 9028
+ 8528 6810
+ 6834 9030
+ 5 9031
= 1 9025
= 9025 1
+ 5 6834
* 2029 9035
* 1965 6817
= 9037 1
+ 9035 9030
+ 6817 1
+ 17 8220
= 9040 9041
spec 6092 6834 6093
spec 9042 9030 9043
* 51 9035
* 112 9035
+ 9045 9046
* 51 6817
* 127 6817
+ 9048 9049
= 9050 1
+ 9035 9046
+ 6817 9049
= 9053 9040
= 9049 1
+ 6810 8528
+ 1 6835
= 8188 9057
spec 15 6810 1292
spec 9058 8528 9059
* 112 6834
+ 148 9061
* 127 6812
+ 146 9063
= 9064 1
+ 6810 9061
+ 6835 9063
= 9067 8188
= 9063 1
* 5 727
* 17 6805
= 9071 70
refl 9070
law 9073
subst 9072 727 6812 7222 9074
* 6810 17
* 6835 1
* 17 6681
= 9077 9078
spec 8256 112 8257
spec 9079 17 9080
* 148 17
* 146 112
= 9083 7317
refl 9082
law 9085
subst 9084 148 6810 7558 9086
= 1 9083
* 146 1
* 127 70
= 9089 9090
spec 7533 5 7534
spec 9091 17 9092
subst 9088 9082 9061 9093 9086
subst 9069 9082 9076 9087 9094
subst 9069 9076 9070 9081 9095
subst 9069 9070 8528 9075 9096
refl 9066
law 9098
subst 9068 9061 8528 9097 9099
+ 1 9063
= 9064 9101
refl 9062
law 9103
subst 9102 148 6810 7558 9104
subst 9065 9066 9056 9100 9105
* 127 25
+ 146 6681
= 9107 9108
* 225 8
+ 6683 6349
= 9110 9111
all 9112
spec 74 112 1292
spec 9113 5 9114
spec 9109 6834 9115
subst 9055 9062 9056 9106 9116
subst 9055 9056 9030 9060 9117
refl 9052
law 9119
subst 9054 9046 9030 9118 9120
+ 1 9049
= 9050 9122
= 9048 1
* 51 6834
+ 342 9125
+ 3112 7604
= 9127 1
+ 5 9125
+ 17 7604
= 9130 25
spec 56 6834 1292
refl 9129
law 9133
subst 9131 9125 6834 9132 9134
+ 1 7604
= 9127 9136
refl 9126
law 9138
subst 9137 342 5 7618 9139
subst 9128 9129 9035 9135 9140
spec 7625 6834 7631
subst 9124 9126 9035 9141 9142
refl 9047
law 9144
subst 9123 9045 9035 9143 9145
subst 9051 9052 9039 9121 9146
spec 7726 9035 7727
subst 9038 9047 9039 9147 9148
subst 9038 9039 9032 9044 9149
* 2029 9022
* 1965 9024
= 9152 7724
= 9024 1
* 2027 5
* 2029 17
= 9156 1
+ 342 69
+ 3112 727
= 9159 1
+ 5 69
+ 17 727
= 9162 25
refl 9161
law 9164
subst 9163 69 6834 8429 9165
= 9159 8553
refl 9158
law 9168
subst 9167 342 5 7618 9169
subst 9160 9161 9035 9166 9170
= 7705 7708
spec 6356 17 6357
spec 9172 5 9173
subst 9157 9158 9035 9171 9174
= 9024 8156
refl 9022
law 9177
subst 9176 168 2027 2073 9178
subst 9154 9155 9035 9175 9179
refl 9151
law 9181
subst 9153 9022 9035 9180 9182
* 1 9024
= 9025 9184
subst 9185 246 2029 7194 9028
subst 9034 9151 9036 9183 9186
subst 9034 9036 9032 9150 9187
subst 9033 9023 9032 9188 9028
+ 5 6810
* 2027 9190
+ 17 6835
* 2029 9192
= 9193 1
+ 6834 8528
+ 9190 9195
+ 6812 8627
+ 9192 9197
= 9198 1
+ 6810 9195
+ 5 9200
+ 6835 9197
+ 17 9202
= 9203 25
= 9202 1
+ 6834 9056
+ 6835 8627
+ 6812 9207
= 9208 8220
refl 9206
law 9210
subst 9209 9056 9030 9060 9211
+ 6835 8220
+ 6812 8188
= 9213 9214
+ 6944 8
+ 6944 1
+ 5 9217
= 9216 9218
all 9219
spec 34 6810 1292
spec 9220 6834 9221
spec 9215 8528 9222
subst 9205 9206 9031 9212 9223
refl 9201
law 9225
subst 9204 9200 9031 9224 9226
+ 9192 1
+ 17 8188
= 9228 9229
spec 6092 6810 6093
spec 9230 9195 9231
subst 9199 9201 9032 9227 9232
* 51 9190
* 17 9190
+ 9234 9235
* 51 9192
* 112 9192
+ 9237 9238
= 9239 1
+ 9190 9235
+ 9192 9238
= 9242 9228
= 9238 1
+ 69 8663
* 112 6835
+ 727 9246
= 9247 1
+ 6834 8663
+ 6812 9246
= 9250 8220
= 9246 1
* 6834 112
spec 8294 112 8295
* 727 127
= 9255 6673
refl 8673
law 9257
subst 9256 69 6834 8429 9258
= 1 9255
spec 8571 112 8572
subst 9260 8673 8663 9261 9258
subst 9252 8673 9253 9259 9262
subst 9252 9253 8528 9254 9263
refl 9249
law 9265
subst 9251 8663 8528 9264 9266
+ 1 9246
= 9247 9268
refl 9245
law 9270
subst 9269 69 6834 8429 9271
subst 9248 9249 9195 9267 9272
* 112 25
+ 727 671
= 9274 9275
spec 7031 5 7032
spec 9276 6810 9277
subst 9244 9245 9195 9273 9278
refl 9241
law 9280
subst 9243 9235 9195 9279 9281
+ 1 9238
= 9239 9283
= 9237 1
+ 342 8331
* 51 6835
+ 3112 9287
= 9288 1
+ 5 8331
+ 17 9287
= 9291 25
spec 56 6810 1292
refl 9290
law 9294
subst 9292 8331 6810 9293 9295
+ 1 9287
= 9288 9297
refl 9286
law 9299
subst 9298 342 5 7618 9300
subst 9289 9290 9190 9296 9301
spec 7625 6810 7631
subst 9285 9286 9190 9302 9303
refl 9236
law 9305
subst 9284 9234 9190 9304 9306
subst 9240 9241 9196 9282 9307
spec 9172 9190 9173
subst 9194 9236 9196 9308 9309
subst 9194 9196 9032 9233 9310
* 2027 1484
* 2029 8866
= 9313 7705
= 8866 1
* 2029 5
* 1965 17
= 9317 1
+ 342 148
+ 3112 146
= 9320 1
+ 5 148
+ 17 146
= 9323 25
refl 9322
law 9325
subst 9324 148 6810 7558 9326
+ 1 146
= 9320 9328
refl 9319
law 9330
subst 9329 342 5 7618 9331
subst 9321 9322 9190 9327 9332
spec 7726 5 7727
subst 9318 9319 9190 9333 9334
= 8866 8156
refl 1484
law 9337
subst 9336 246 2029 7194 9338
subst 9315 9316 9190 9335 9339
refl 9312
law 9341
subst 9314 1484 9190 9340 9342
* 1 8866
= 9019 9344
refl 9013
law 9346
subst 9345 168 2027 2073 9347
subst 9021 9312 9191 9343 9348
subst 9021 9191 9032 9311 9349
subst 9021 9032 9023 9189 9350
subst 9021 9023 3227 9029 9351
subst 9020 9013 3227 9352 9347
* 5100 1
= 9354 8892
= 1 9016
= 9016 1
* 470 246
* 9358 3227
* 361 223
* 9360 5100
* 1 5100
= 9361 9362
* 361 1
= 9364 8950
spec 66 470 1292
spec 9365 246 9366
refl 9359
law 9368
subst 9363 9358 3227 9367 9369
= 1 9361
* 9360 1
* 361 234
= 9372 9373
* 476 5
* 9375 1
* 476 59
= 9376 9377
all 9378
spec 86 470 1292
spec 9379 246 9380
spec 9374 3227 9381
subst 9371 9359 9014 9382 9369
subst 9357 9359 8833 9370 9383
refl 9014
law 9385
subst 9356 9014 8833 9384 9386
refl 8834
law 9388
subst 9355 8833 9014 9387 9389
subst 9018 3227 9013 9353 9390
* 8866 1
* 4056 9392
* 9019 9364
= 9393 9394
* 4102 59
* 476 1
* 231 9397
= 9396 9398
all 9399
* 226 17
* 9401 59
* 542 70
= 9402 9403
all 9404
all 9405
spec 733 168 1292
spec 9406 470 9407
spec 9400 1484 9408
spec 9395 8875 9409
subst 9012 9015 8834 9391 9410
refl 8896
law 9412
subst 9011 8896 8834 9411 9413
refl 8890
law 9415
subst 9010 8834 8896 9414 9416
subst 8895 8898 8881 9008 9417
+ 8887 1
= 8888 9419
refl 8886
law 9421
subst 9420 8832 8835 1292 9422
subst 8889 8890 8881 9418 9423
+ 8868 1
* 5101 9425
+ 8887 8986
= 9426 9427
* 8856 8
+ 8857 8992
= 9429 9430
all 9431
spec 74 3228 1292
spec 9432 8876 9433
spec 9428 1 9434
subst 8884 8886 8881 9424 9435
mp 8882 8883 9436
intro 9437
mp 8874 8878 9438
intro 9439
mp 8865 1292 9440
intro 9441
gen 9442
mp 8838 8854 9443
intro 9444
dne 9445
mp 8831 1292 9446
intro 9447
gen 9448
mp 8731 8822 9449
intro 9450
dne 9451
mp 8728 1292 9452
intro 9453
gen 9454
mp 218 1292 9455
intro 9456
dne 9457
intro 9458
intro 9459
intro 9460
intro 9461
gen 9462
gen 9463
gen 9464
gen 9465
mp 771 8718 9466
intro 9467
* 6805 69
= 9469 1
* 112 83
* 112 69
* 127 9472
= 9473 1
* 112 7133
* 146 148
= 1 9476
spec 9091 70 9092
refl 729
law 9479
subst 9477 729 9475 9478 9480
= 9473 6681
= 9472 1
* 17 148
= 1 9484
= 9484 1
= 9484 70
refl 7133
law 9488
subst 9487 70 8156 8280 9489
subst 9486 8661 8524 8682 9490
subst 9485 7133 8524 9491 9489
* 17 64
= 9061 1
* 1 69
= 9070 59
refl 9495
law 9497
subst 9496 69 6834 8429 9498
* 8156 5
spec 8272 5 8273
* 70 5
= 9082 8156
refl 9502
law 9504
subst 9503 70 8156 8280 9505
= 1 9082
spec 8255 5 8285
subst 9507 9502 9493 9508 9505
subst 9494 9502 9500 9506 9509
subst 9494 9500 9495 9501 9510
subst 9494 9495 8524 9499 9511
= 9472 671
refl 83
law 9514
subst 9513 59 64 8248 9515
subst 9483 9493 8524 9512 9516
subst 9483 8524 7133 9492 9517
refl 9471
law 9519
subst 9482 83 7133 9518 9520
subst 9474 9475 729 9481 9521
spec 7532 59 7535
subst 9470 9471 729 9522 9523
gen 9524
gen 9525
gen 9526
gen 9527
mp 734 9468 9528
intro 9529
spec 716 1 1292
mp 662 9531 1292
* 168 1
* 17 8153
s 9534
= 9533 9535
imp 9536 89
all 9537
imp 9538 89
s 59
* 6 9540
= 9541 720
spec 9537 9540 1292
s 64
* 193 9544
* 1 1
* 1 9546
s 9547
= 9545 9548
subst 1527 5 193 1292 1529
* 6 5
s 9551
* 374 9552
= 9553 1
+ 9546 9547
+ 9546 9555
+ 9546 9556
+ 1 9557
+ 1 9558
+ 1 9559
+ 51 9560
+ 51 9561
* 193 193
* 193 9563
s 9564
* 6 6
* 6 9566
s 9567
= 1 9568
= 9568 1
+ 9561 51
+ 718 719
+ 718 9572
+ 718 9573
+ 5 9574
+ 5 9575
+ 5 9576
+ 51 9577
+ 9578 51
= 9579 1
+ 9560 51
+ 51 9581
+ 9577 51
+ 51 9583
= 9584 341
= 9583 1
+ 51 9559
+ 1 9587
spec 7661 9559 7663
+ 9559 51
+ 1 9590
+ 9576 51
+ 5 9592
= 9593 8
= 9592 1
+ 51 9558
+ 1 9596
spec 7661 9558 7663
+ 9558 51
+ 1 9599
+ 9575 51
+ 5 9601
= 9602 8
= 9601 1
+ 51 9557
+ 1 9605
spec 7661 9557 7663
+ 9557 51
+ 1 9608
+ 9574 51
+ 5 9610
= 9611 8
= 9610 1
+ 51 9556
+ 9546 9614
+ 718 341
+ 718 1
+ 51 9617
= 9616 9618
+ 8153 8
+ 8153 1
+ 5 9621
= 9620 9622
all 9623
spec 34 9546 1292
spec 9624 51 9625
spec 9619 9556 9626
+ 9556 51
+ 9546 9628
+ 9573 51
+ 718 9630
= 9631 9617
= 9630 1
+ 51 9555
+ 9546 9634
spec 9619 9555 9626
+ 9555 51
+ 9546 9637
+ 9572 51
+ 718 9639
= 9640 9617
= 9639 1
+ 51 9547
+ 9546 9643
spec 9619 9547 9626
+ 9547 51
+ 9546 9646
+ 719 51
+ 718 9648
= 9649 9617
+ 719 1
+ 1 719
= 9651 9652
spec 15 9547 1292
spec 9653 51 9654
refl 9647
law 9656
subst 9650 9646 9643 9655 9657
+ 9572 1
+ 718 9651
= 9659 9660
+ 8153 5
+ 9662 1
= 9663 9620
all 9664
spec 23 9546 1292
spec 9665 9547 9666
spec 9661 51 9667
subst 9642 9647 9644 9658 9668
subst 9642 9644 9634 9645 9669
refl 9638
law 9671
subst 9641 9637 9634 9670 9672
+ 9573 1
+ 718 9659
= 9674 9675
spec 9665 9555 9666
spec 9676 51 9677
subst 9633 9638 9635 9673 9678
subst 9633 9635 9614 9636 9679
refl 9629
law 9681
subst 9632 9628 9614 9680 9682
+ 9574 1
+ 718 9674
= 9684 9685
spec 9665 9556 9666
spec 9686 51 9687
subst 9613 9629 9615 9683 9688
subst 9613 9615 9605 9627 9689
refl 9609
law 9691
subst 9612 9608 9605 9690 9692
+ 9575 1
+ 5 9684
= 9694 9695
spec 22 9557 6135
spec 9696 51 9697
subst 9604 9609 9606 9693 9698
subst 9604 9606 9596 9607 9699
refl 9600
law 9701
subst 9603 9599 9596 9700 9702
+ 9576 1
+ 5 9694
= 9704 9705
spec 22 9558 6135
spec 9706 51 9707
subst 9595 9600 9597 9703 9708
subst 9595 9597 9587 9598 9709
refl 9591
law 9711
subst 9594 9590 9587 9710 9712
+ 9577 1
+ 5 9704
= 9714 9715
spec 22 9559 6135
spec 9716 51 9717
subst 9586 9591 9588 9713 9718
subst 9586 9588 9561 9589 9719
refl 9582
law 9721
subst 9585 9581 9561 9720 9722
+ 9578 1
+ 51 9714
= 9724 9725
spec 8203 9560 8204
spec 9726 51 9727
subst 9580 9582 9562 9723 9728
s 9561
= 1 9579
+ 9561 0
s 9732
+ 9578 0
s 9734
= 9735 193
add0 9561
law 9737
refl 9733
law 9739
subst 9736 9732 9561 9738 9740
addS 9561 0
law 9742
subst 9580 9733 9730 9741 9743
refl 9571
law 9745
subst 9731 9571 9730 9744 9746
= 9568 193
= 9567 1
+ 1 9546
+ 1 9750
+ 51 9751
* 341 9752
+ 5 718
+ 5 9754
+ 51 9755
* 6352 9756
= 9757 1
+ 1 9556
+ 9752 9759
+ 5 9573
+ 9756 9761
= 9762 1
+ 9751 9759
+ 51 9764
+ 9755 9761
+ 51 9766
= 9767 341
= 9766 1
+ 9750 9759
+ 1 9770
+ 9754 9761
+ 5 9772
= 9773 8
= 9772 1
+ 9546 9759
+ 1 9776
+ 718 9761
+ 5 9778
= 9779 8
+ 718 8
+ 5 9617
= 9781 9782
spec 9624 1 9625
spec 9783 9556 9784
refl 9777
law 9786
subst 9780 9776 9558 9785 9787
+ 9754 1
= 9789 9782
spec 22 9546 6135
spec 9790 9759 9791
subst 9775 9777 9559 9788 9792
refl 9771
law 9794
subst 9774 9770 9559 9793 9795
+ 9755 1
+ 5 9789
= 9797 9798
spec 22 9750 6135
spec 9799 9759 9800
subst 9769 9771 9560 9796 9801
refl 9765
law 9803
subst 9768 9764 9560 9802 9804
+ 9756 1
+ 51 9797
= 9806 9807
spec 8203 9751 8204
spec 9808 9759 9809
subst 9763 9765 9561 9805 9810
* 51 9752
* 1 9752
+ 9812 9813
* 51 9756
* 5 9756
+ 9815 9816
= 9817 1
+ 9752 9813
+ 9756 9816
= 9820 9806
= 9816 1
* 1 9751
+ 52 9823
* 5 9755
+ 6186 9825
= 9826 1
+ 1 9823
+ 5 9825
= 9829 8
= 9825 1
* 1 9750
+ 9546 9832
* 5 9754
+ 718 9834
= 9835 9617
* 5 8
+ 718 59
= 9837 9838
spec 73 1 6240
spec 9839 9546 9840
refl 9833
law 9842
subst 9836 9832 9555 9841 9843
spec 9839 9750 9840
subst 9831 9833 9556 9844 9845
refl 9828
law 9847
subst 9830 9823 9556 9846 9848
+ 1 9825
= 9826 9850
refl 9824
law 9852
subst 9851 52 1 6248 9853
subst 9827 9828 9759 9849 9854
spec 6255 9751 6256
subst 9822 9824 9759 9855 9856
refl 9819
law 9858
subst 9821 9813 9759 9857 9859
+ 1 9816
= 9817 9861
= 9815 1
* 51 9751
+ 8328 9864
* 51 9755
+ 8328 9866
= 9867 1
+ 51 9864
+ 51 9866
= 9870 341
= 9866 1
* 51 9750
+ 55 9873
* 51 9754
+ 342 9875
= 9876 1
+ 1 9873
+ 5 9875
= 9879 8
= 9875 1
* 51 9546
+ 55 9882
* 51 718
+ 342 9884
= 9885 1
+ 1 9882
+ 5 9884
= 9888 8
spec 56 9546 1292
refl 9887
law 9891
subst 9889 9882 9546 9890 9892
+ 1 9884
= 9885 9894
refl 9883
law 9896
subst 9895 55 1 6740 9897
subst 9886 9887 9750 9893 9898
spec 7629 1 7630
spec 7628 9546 9900
subst 9881 9883 9750 9899 9901
refl 9878
law 9903
subst 9880 9873 9750 9902 9904
+ 1 9875
= 9876 9906
refl 9874
law 9908
subst 9907 55 1 6740 9909
subst 9877 9878 9751 9905 9910
spec 7628 9750 9900
subst 9872 9874 9751 9911 9912
refl 9869
law 9914
subst 9871 9864 9751 9913 9915
+ 1 9866
= 9867 9917
refl 9865
law 9919
subst 9918 8328 51 8343 9920
subst 9868 9869 9752 9916 9921
spec 8350 9751 8351
subst 9863 9865 9752 9922 9923
refl 9814
law 9925
subst 9862 9812 9752 9924 9926
subst 9818 9819 9760 9860 9927
spec 6356 1 6357
spec 6355 9752 9929
subst 9758 9814 9760 9928 9930
subst 9758 9760 9561 9811 9931
* 341 9563
* 6352 9566
= 9934 6353
= 9566 1
* 341 341
* 6352 6352
= 9938 1
+ 341 9750
spec 8202 9750 8789
* 1 341
+ 8348 9942
* 51 6352
* 5 6352
+ 9944 9945
= 9946 1
+ 341 9942
+ 6352 9945
= 9949 8201
= 9945 1
+ 52 9546
+ 6186 718
+ 1 718
= 9953 9954
refl 9952
law 9956
subst 9955 52 1 6248 9957
spec 6255 1 6256
subst 9951 9952 9750 9958 9959
refl 9948
law 9961
subst 9950 9942 9750 9960 9962
+ 1 9945
= 9946 9964
= 9944 1
+ 8328 342
= 9967 1
+ 51 55
+ 51 342
= 9970 341
refl 9969
law 9972
subst 9971 55 1 6740 9973
+ 1 342
= 9967 9975
refl 8349
law 9977
subst 9976 8328 51 8343 9978
subst 9968 9969 341 9974 9979
spec 8350 1 8351
subst 9966 8349 341 9980 9981
refl 9943
law 9983
subst 9965 8348 341 9982 9984
subst 9947 9948 9940 9963 9985
spec 6355 341 9929
subst 9939 9943 9940 9986 9987
subst 9939 9940 9752 9941 9988
* 341 193
* 6352 6
= 9991 6353
refl 9990
law 9993
subst 9992 193 341 8811 9994
* 1 6
= 9566 9996
refl 9563
law 9998
subst 9997 193 341 8811 9999
subst 9936 9990 9937 9995 10000
subst 9936 9937 9752 9989 10001
refl 9933
law 10003
subst 9935 9563 9752 10002 10004
* 1 9566
= 9567 10006
refl 9564
law 10008
subst 10007 193 341 8811 10009
subst 9749 9933 9753 10005 10010
subst 9749 9753 9561 9932 10011
refl 9565
law 10013
subst 9748 9564 9561 10012 10014
subst 9570 9730 9571 9747 10015
subst 9570 9571 9562 9729 10016
subst 9569 9565 9562 10017 10014
+ 51 341
+ 51 9750
* 10019 10020
+ 51 6352
+ 51 9754
* 10022 10023
= 10024 1
+ 1 9759
+ 51 10026
+ 10020 10027
+ 5 9761
+ 51 10029
+ 10023 10030
= 10031 1
+ 9750 10027
+ 51 10033
+ 9754 10030
+ 51 10035
= 10036 341
= 10035 1
+ 9546 10027
+ 1 10039
+ 718 10030
+ 5 10041
= 10042 8
= 10041 1
+ 9546 10026
+ 51 10045
+ 718 10029
+ 51 10047
= 10048 341
= 10047 1
spec 9783 9759 9784
subst 10050 9777 9559 9788 10051
refl 10046
law 10053
subst 10049 10045 9559 10052 10054
spec 9619 10026 9626
subst 10044 10046 9587 10055 10056
refl 10040
law 10058
subst 10043 10039 9587 10057 10059
spec 9790 10027 9791
subst 10038 10040 9588 10060 10061
subst 10038 9588 9561 9589 10062
refl 10034
law 10064
subst 10037 10033 9561 10063 10065
+ 10023 1
+ 51 9789
= 10067 10068
spec 8203 9750 8204
spec 10069 10027 10070
subst 10032 10034 9562 10066 10071
* 51 10020
* 341 10020
+ 10073 10074
* 51 10023
* 6352 10023
+ 10076 10077
= 10078 1
+ 10020 10074
+ 10023 10077
= 10081 10067
= 10077 1
+ 1 9555
+ 10020 10084
+ 5 9572
+ 10023 10086
= 10087 1
+ 9750 10084
+ 51 10089
+ 9754 10086
+ 51 10091
= 10092 341
= 10091 1
+ 9546 10084
+ 1 10095
+ 718 10086
+ 5 10097
= 10098 8
spec 9783 9555 9784
refl 10096
law 10101
subst 10099 10095 9759 10100 10102
spec 9790 10084 9791
subst 10094 10096 10026 10103 10104
refl 10090
law 10106
subst 10093 10089 10026 10105 10107
spec 10069 10084 10070
subst 10088 10090 10027 10108 10109
* 1 10020
+ 10073 10111
* 5 10023
+ 10076 10113
= 10114 1
+ 10020 10111
+ 10023 10113
= 10117 10067
= 10113 1
+ 52 9832
+ 6186 9834
= 10121 1
+ 1 9832
+ 5 9834
= 10124 8
refl 10123
law 10126
subst 10125 9832 9555 9841 10127
+ 1 9834
= 10121 10129
refl 10120
law 10131
subst 10130 52 1 6248 10132
subst 10122 10123 10084 10128 10133
spec 6255 9750 6256
subst 10119 10120 10084 10134 10135
refl 10116
law 10137
subst 10118 10111 10084 10136 10138
+ 1 10113
= 10114 10140
= 10076 1
+ 8328 9873
+ 8328 9875
= 10144 1
+ 51 9873
+ 51 9875
= 10147 341
refl 10146
law 10149
subst 10148 9873 9750 9902 10150
= 10144 9906
refl 10143
law 10153
subst 10152 8328 51 8343 10154
subst 10145 10146 10020 10151 10155
spec 8350 9750 8351
subst 10142 10143 10020 10156 10157
refl 10112
law 10159
subst 10141 10073 10020 10158 10160
subst 10115 10116 10085 10139 10161
spec 6355 10020 9929
subst 10083 10112 10085 10162 10163
subst 10083 10085 10027 10110 10164
refl 10080
law 10166
subst 10082 10074 10027 10165 10167
+ 1 10077
= 10078 10169
refl 10075
law 10171
subst 10170 10073 10020 10158 10172
subst 10079 10080 10028 10168 10173
* 10022 1
+ 55 6353
= 10175 10176
spec 6356 341 6357
spec 10177 10020 10178
subst 10025 10075 10028 10174 10179
subst 10025 10028 9562 10072 10180
* 193 1
s 10182
* 10019 10183
* 10022 9552
= 10185 10175
= 9552 1
+ 9750 51
+ 9754 51
= 10189 1
+ 51 9546
+ 1 10191
spec 7661 9546 7663
+ 9546 51
+ 1 10194
+ 718 51
+ 5 10196
= 10197 8
= 9617 9954
spec 15 9546 1292
spec 10199 51 10200
refl 10195
law 10202
subst 10198 10194 10191 10201 10203
spec 9790 51 9791
subst 10190 10195 10192 10204 10205
subst 10190 10192 10020 10193 10206
s 9750
= 1 10189
+ 9750 0
s 10210
+ 9754 0
s 10212
= 10213 193
add0 9750
law 10215
refl 10211
law 10217
subst 10214 10210 9750 10216 10218
addS 9750 0
law 10220
subst 10190 10211 10208 10219 10221
refl 10188
law 10223
subst 10209 10188 10208 10222 10224
= 9552 193
= 9551 1
* 341 1
* 6352 5
= 10229 1
+ 55 9546
+ 342 718
= 10232 9954
refl 10231
law 10234
subst 10233 55 1 6740 10235
spec 6355 1 9929
subst 10230 10231 9750 10236 10237
= 9551 64
refl 10182
law 10240
subst 10239 193 341 8811 10241
subst 10227 10228 9750 10238 10242
refl 10183
law 10244
subst 10226 10182 9750 10243 10245
subst 10187 10208 10188 10225 10246
subst 10187 10188 10020 10207 10247
refl 10184
law 10249
subst 10186 10183 10020 10248 10250
* 1 9552
= 9553 10252
s 193
= 374 1
+ 341 51
+ 6352 51
= 10257 1
+ 51 8792
+ 51 8767
= 10260 341
refl 10259
law 10262
subst 10261 8792 341 8794 10263
spec 8202 51 8789
subst 10258 10259 10019 10264 10265
s 341
= 1 10257
+ 341 0
s 10269
+ 6352 0
s 10271
= 10272 193
add0 341
law 10274
refl 10270
law 10276
subst 10273 10269 341 10275 10277
addS 341 0
law 10279
subst 10258 10270 10267 10278 10280
refl 10256
law 10282
subst 10268 10256 10267 10281 10283
= 374 193
refl 10254
law 10286
subst 10285 193 341 8811 10287
subst 10255 10267 10256 10284 10288
subst 10255 10256 10019 10266 10289
* 10254 10183
refl 10291
law 10292
subst 10253 10254 10019 10290 10293
subst 9554 10184 10021 10251 10294
subst 9554 10021 9562 10181 10295
subst 9554 9562 9565 10018 10296
subst 9549 193 5 9550 10297
mp 9542 9543 10298
intro 10299
mp 9539 1292 10300
intro 10301
gen 10302
mp 196 9532 10303
intro 10304
dne 10305
intro 10306
gen 10307
mp 726 9530 10308
intro 10309
spec 198 1 1292
= 0 1
imp 10312 89
imp 662 10313
spec 189 0 1292
spec 10314 1 10315
mp 662 10316 1292
subst 1123 1 0 1292 8050
mp 10312 10317 10318
intro 10319
mp 192 10311 10320
intro 10321
gen 10322
mp 717 10310 10323
intro 10324
= 8 246
imp 10326 89
all 10327
imp 10328 89
imp 10329 701
imp 662 10330
all 10331
imp 10332 705
imp 10333 89
imp 10334 89
imp 662 10335
imp 10336 89
imp 10337 89
all 10338
imp 10339 89
imp 713 10340
all 10341
= 8 0
imp 10343 89
all 10344
imp 10345 89
imp 10346 701
imp 662 10347
all 10348
imp 10349 200
imp 10350 89
imp 10351 89
imp 662 10352
imp 10353 89
imp 10354 89
all 10355
imp 10356 89
ind 713
= 59 168
imp 10359 89
all 10360
imp 10361 89
imp 10346 10362
imp 662 10363
all 10364
imp 102 89
imp 10365 10366
imp 10367 89
imp 10368 89
imp 445 10369
imp 10370 89
spec 10355 193 1292
mp 445 1292 8733
= 341 0
imp 10374 89
all 10375
imp 10376 89
spec 181 0 1292
imp 108 662
imp 658 10379
all 10380
spec 125 51 1292
spec 10381 1 10382
spec 10380 0 10383
mp 662 10384 1292
mp 10346 10385 1292
mp 10377 10378 10386
intro 10387
dne 10388
intro 10389
intro 10390
gen 10391
mp 10365 1292 10392
mp 102 10393 2213
intro 10394
mp 10368 10373 10395
intro 10396
mp 10371 10372 10397
intro 10398
mp 10357 10358 10399
= 8 223
imp 10401 89
all 10402
imp 10403 89
imp 10404 701
imp 662 10405
all 10406
imp 906 89
imp 10407 10408
imp 10409 89
imp 10410 89
imp 662 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
* 5 168
= 341 10417
imp 10418 89
all 10419
imp 10420 89
* 17 246
= 59 10422
imp 10423 89
all 10424
imp 10425 89
imp 10329 10426
imp 662 10427
all 10428
= 113 10417
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
imp 10429 10434
imp 10435 89
imp 10436 89
imp 10421 10437
imp 10438 89
spec 10414 9996 1292
= 341 168
imp 10441 89
all 10442
imp 10443 89
spec 669 1 1292
spec 668 6 10445
mp 662 10446 1292
spec 445 5 1292
mp 10444 10447 10448
mp 10421 1292 10449
= 1 168
imp 10451 89
= 70 112
imp 10453 89
all 10454
imp 10455 89
= 70 148
imp 10457 89
all 10458
imp 10459 89
imp 10456 10460
spec 682 1 1292
spec 681 5 10462
spec 10461 168 10463
imp 742 369
imp 662 10465
spec 10466 1 1292
mp 662 10467 1292
spec 684 17 8033
spec 209 168 8031
mp 10329 10470 1292
mp 10452 10471 1292
mp 263 10469 10472
mp 697 10468 10473
mp 701 10464 10474
mp 10426 1292 10475
intro 10476
= 64 10417
spec 10424 5 1292
= 8156 10422
subst 1123 1 168 1292 8050
* 1 246
= 251 10482
spec 66 168 1292
spec 10483 5 10484
subst 10480 168 1 10481 10485
mp 10478 10479 10486
intro 10487
mp 10426 1292 10488
intro 10489
mp 10452 10477 10490
intro 10491
dne 10492
intro 10493
intro 10494
gen 10495
mp 10429 1292 10496
= 8 10417
imp 10498 89
all 10499
imp 10500 89
spec 4597 1 4598
spec 5652 9996 10502
mp 121 10503 1292
spec 692 1 1292
spec 691 6 10505
mp 10444 10506 10448
mp 10501 10504 10507
mp 10433 10497 10508
intro 10509
mp 10436 10450 10510
intro 10511
mp 10439 10440 10512
intro 10513
intro 10514
mp 121 1292 1292
intro 10516
intro 10517
mp 706 1292 10518
intro 10519
dne 10520
mp 121 10515 10521
intro 10522
mp 704 1292 1292
intro 10524
intro 10525
mp 706 1292 10526
intro 10527
dne 10528
mp 704 10523 10529
intro 10530
mp 707 1292 1292
intro 10532
intro 10533
mp 709 1292 10534
intro 10535
dne 10536
mp 707 10531 10537
intro 10538
mp 709 1292 4769
intro 10540
dne 10541
mp 662 10539 10542
intro 10543
mp 710 10544 1292
mp 10416 1292 10545
intro 10546
gen 10547
mp 712 1292 10548
intro 10549
dne 10550
intro 10551
gen 10552
mp 10342 10400 10553
gen 10554
mp 715 10325 10555
intro 10556
+ 6189 1
= 10558 69
imp 10559 89
all 10560
imp 10561 89
= 25 6189
imp 10563 89
all 10564
imp 10565 89
= 113 7017
imp 10567 89
all 10568
imp 10569 89
+ 7017 1
= 10571 5
imp 10572 89
all 10573
imp 10574 89
imp 10575 121
imp 10570 10576
spec 5653 6186 5654
spec 10577 59 10578
= 5 6186
spec 1294 6186 1295
= 1 6189
refl 6186
law 10583
subst 10582 6186 5 6212 10584
mp 10580 10581 10585
mp 10566 10579 10586
= 10571 148
imp 10588 89
all 10589
imp 10590 89
imp 662 10591
imp 7844 10592
= 147 7028
imp 10594 89
all 10595
imp 10596 89
imp 108 10597
imp 2122 10598
all 10599
= 1624 112
imp 10601 89
all 10602
imp 10603 89
* 225 17
+ 10605 1
= 10606 148
imp 10607 89
all 10608
imp 10609 89
imp 108 10610
imp 10604 10611
all 10612
all 10613
spec 157 5 1292
spec 10614 5 10615
spec 10600 51 10616
spec 10593 1 10617
mp 4804 10618 4806
mp 662 10619 1292
mp 10562 10587 10620
intro 10621
gen 10622
gen 10623
mp 693 10557 10624
intro 10625
+ 2052 1
= 10627 8767
imp 10628 89
all 10629
imp 10630 89
= 1993 18
imp 10632 89
all 10633
imp 10634 89
imp 10635 1599
all 10636
spec 166 5 1292
spec 10637 1 10638
spec 164 51 10639
= 169 8767
imp 10641 89
all 10642
imp 10643 89
= 10627 168
imp 10645 89
all 10646
imp 10647 89
+ 2057 1
= 10649 246
imp 10650 89
all 10651
imp 10652 89
= 10649 5
imp 10654 89
all 10655
imp 10656 89
imp 2233 10657
imp 10653 10658
+ 1977 1
= 10660 17
imp 10661 89
all 10662
imp 10663 89
= 10660 5
imp 10665 89
all 10666
imp 10667 89
imp 108 10668
imp 10664 10669
all 10670
spec 125 8767 1292
spec 10671 6 10672
spec 10659 8792 10673
= 8767 6
imp 8770 10657
spec 110 8767 1292
spec 10676 6 10677
refl 6
law 10679
subst 10451 6 6352 8782 10680
subst 8770 6352 6 10681 8768
mp 10675 10678 10682
mp 10648 10674 10683
= 7 8767
imp 10685 89
all 10686
imp 10687 89
= 414 168
imp 10689 89
all 10690
imp 10691 89
imp 186 2233
imp 10692 10693
spec 4867 193 4868
spec 10694 8792 10695
mp 173 10696 1292
= 193 8792
spec 2242 8792 2243
subst 8795 8792 341 8794 8809
subst 2241 341 8792 10700 8811
mp 10698 10699 10701
mp 10688 10697 10702
mp 10644 10684 10703
mp 10631 10640 10704
intro 10705
gen 10706
gen 10707
mp 686 10626 10708
intro 10709
= 6681 727
imp 10711 89
all 10712
imp 10713 89
* 112 64
= 10715 69
spec 10712 64 1292
* 127 6834
= 10718 1
* 671 5
* 7028 17
= 10721 8156
refl 10720
law 10723
subst 10722 671 17 1292 10724
= 1 10721
spec 7533 1 7534
spec 7063 5 10727
subst 10726 10720 10715 10728 10724
subst 10719 10720 69 10725 10729
mp 10716 10717 10730
intro 10731
mp 10714 1292 10732
intro 10733
gen 10734
mp 674 1292 10735
intro 10736
dne 10737
intro 10738
gen 10739
gen 10740
gen 10741
mp 683 10710 10742
intro 10743
+ 8328 1
= 10745 69
imp 10746 89
all 10747
imp 10748 89
= 341 8328
imp 10750 89
all 10751
imp 10752 89
= 10745 5
imp 10754 89
all 10755
imp 10756 89
imp 10757 662
imp 10753 10758
spec 10381 8328 10382
spec 10759 59 10760
= 51 8328
= 51 1
imp 10763 662
spec 110 51 1292
spec 10764 8328 10765
= 1 8328
refl 8328
law 10768
subst 10767 8328 51 8343 10769
mp 10762 10766 10770
mp 10753 10761 10771
= 10745 148
imp 10773 89
all 10774
imp 10775 89
imp 662 10776
imp 844 10777
= 5710 7028
imp 10779 89
all 10780
imp 10781 89
imp 108 10782
imp 738 10783
all 10784
spec 5725 5 5726
spec 10785 51 10786
spec 10778 1 10787
mp 658 10788 1292
mp 662 10789 1292
mp 10749 10772 10790
intro 10791
intro 10792
gen 10793
gen 10794
mp 670 10744 10795
intro 10796
= 0 349
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
imp 347 10802
imp 10803 89
imp 572 371
all 10805
= 0 384
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 382 10811
imp 10812 89
imp 10806 10813
imp 10806 89
= 0 398
imp 10816 89
all 10817
imp 10818 89
imp 10819 89
imp 397 10820
imp 10821 89
imp 10815 10822
imp 10823 89
imp 10814 10824
imp 10825 89
imp 4840 10826
imp 360 10827
all 10828
all 10829
imp 10804 89
imp 10830 10831
imp 10832 89
imp 10833 89
imp 10804 10834
imp 10835 89
imp 10836 89
all 10837
imp 10838 89
spec 651 0 1292
* 51 0
s 10841
= 341 10842
imp 10843 89
all 10844
imp 10845 89
* 1 10842
+ 10847 0
= 0 10848
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
imp 10846 10853
imp 10854 89
* 168 0
s 10856
= 7 10857
imp 10858 89
all 10859
imp 10860 89
* 1 10857
+ 10862 5
= 0 10863
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
imp 10861 10868
imp 10869 89
* 376 0
s 10871
= 375 10872
imp 10873 89
all 10874
imp 10875 89
* 1 10872
+ 10877 6
= 0 10878
imp 10879 89
all 10880
imp 10881 89
imp 10882 89
imp 10876 10883
imp 10884 89
imp 1042 10885
= 7 10872
imp 10887 89
all 10888
imp 10889 89
+ 10877 5
= 0 10891
imp 10892 89
all 10893
imp 10894 89
imp 10895 89
imp 10890 10896
imp 10897 89
imp 1043 10898
imp 10899 89
imp 10886 10900
imp 10901 89
imp 10870 10902
imp 360 10903
all 10904
all 10905
imp 10855 89
imp 10906 10907
imp 10908 89
imp 10909 89
imp 10855 10910
imp 10911 89
spec 10837 0 1292
+ 51 0
= 10914 10842
spec 10844 0 1292
= 10914 1
= 1 10842
= 10842 193
mul0 51
law 10920
refl 10842
law 10922
subst 10919 10841 0 10921 10923
subst 10918 10842 51 10924 10923
add0 51
law 10926
subst 10917 51 10842 10925 10927
mp 10915 10916 10928
intro 10929
mp 10846 1292 10930
* 0 10842
+ 10932 0
= 0 10933
spec 10850 0 1292
= 1 10933
= 10933 1
+ 0 0
add0 0
law 10939
= 10933 8797
= 10932 1
* 0 51
spec 49 51 1292
= 10932 48
refl 10932
law 10946
subst 10945 10842 51 10924 10947
subst 10942 10943 0 10944 10948
refl 10933
law 10950
subst 10941 10932 0 10949 10951
subst 10937 10938 0 10940 10952
subst 10936 10933 0 10953 10951
mp 10934 10935 10954
intro 10955
mp 10852 10931 10956
intro 10957
mp 10855 1292 10958
mp 10906 1292 4880
mp 10855 10960 10958
intro 10961
mp 10909 10959 10962
intro 10963
mp 10912 10913 10964
intro 10965
mp 10839 10840 10966
intro 10967
gen 10968
mp 654 10797 10969
intro 10970
imp 1120 104
imp 2685 10972
all 10973
all 10974
imp 623 10975
all 10976
imp 360 489
all 10978
all 10979
= 224 343
imp 10981 89
all 10982
imp 10983 89
+ 348 127
= 17 10985
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
imp 10984 10990
imp 10991 89
imp 10992 89
imp 10980 10993
imp 10994 89
imp 10995 89
imp 356 10996
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
imp 10980 427
imp 11005 89
imp 11006 89
imp 356 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
all 11013
imp 11014 89
imp 11015 104
imp 11004 11016
all 11017
all 11018
ind 623
imp 360 538
all 11021
all 11022
imp 11023 427
imp 11024 89
imp 11025 89
imp 356 11026
imp 11027 89
imp 11028 89
all 11029
imp 11030 89
imp 11031 89
all 11032
imp 11033 89
imp 11034 191
spec 440 17 1292
spec 11035 1 11036
mp 11015 11037 1292
subst 1123 1 0 11038 8050
spec 11035 5 11036
mp 11004 11040 1292
subst 1293 0 1 11039 11041
intro 11042
intro 11043
gen 11044
gen 11045
mp 11019 11020 11046
= 17 193
imp 2596 11048
imp 2688 1293
imp 11050 89
imp 11049 11051
imp 11052 89
imp 11053 89
imp 1355 11054
imp 11055 89
imp 11056 89
all 11057
imp 629 370
imp 365 11059
all 11060
imp 11061 194
imp 11061 89
imp 11063 104
imp 11064 89
imp 11062 11065
imp 11066 89
imp 11067 89
imp 1429 11068
imp 11069 89
imp 11070 89
all 11071
imp 11072 89
imp 2524 11073
imp 480 577
all 11075
imp 11076 194
imp 11076 89
imp 11078 104
imp 11079 89
imp 11077 11080
imp 11081 89
imp 11082 89
imp 1471 11083
imp 11084 89
imp 11085 89
all 11086
imp 11087 89
imp 2701 11088
all 11089
spec 594 112 1292
spec 11090 17 11091
spec 11074 5 11092
mp 2685 11093 1292
imp 11061 11048
imp 11063 1293
imp 11096 89
imp 11095 11097
imp 11098 89
imp 11099 89
imp 1429 11100
imp 11101 89
imp 11102 89
all 11103
imp 3267 1446
all 11105
all 11106
* 2465 5
s 11108
= 414 11109
imp 11110 89
all 11111
imp 11112 89
* 1 11109
+ 11114 112
= 17 11115
imp 11116 89
all 11117
imp 11118 89
imp 11119 89
imp 11113 11120
imp 11121 89
imp 11122 89
imp 11107 11123
imp 11124 89
imp 11125 89
imp 356 11126
imp 11127 89
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
all 11132
imp 11133 89
imp 3000 194
imp 3002 104
imp 11136 89
imp 11135 11137
imp 11138 89
imp 11139 89
imp 11134 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
imp 2586 11145
imp 475 1446
all 11147
all 11148
imp 11149 509
imp 11150 89
imp 11151 89
imp 356 11152
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
imp 11157 89
all 11158
imp 11159 89
imp 524 1782
all 11161
all 11162
imp 11163 557
imp 11164 89
imp 11165 89
imp 356 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
imp 529 577
all 11175
imp 11176 194
imp 11176 89
imp 11178 104
imp 11179 89
imp 11177 11180
imp 11181 89
imp 11182 89
imp 11174 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
imp 11160 11188
all 11189
spec 594 127 1292
spec 11190 112 11191
spec 11146 5 11192
mp 2500 11193 1292
= 112 17
mp 11096 1292 1292
intro 11196
intro 11197
mp 11098 1292 11198
intro 11199
dne 11200
mp 11063 11201 1292
subst 6003 17 1 11202 6010
= 1304 11109
imp 11204 89
all 11205
imp 11206 89
+ 11114 225
= 17 11208
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
imp 11207 11213
imp 11214 89
imp 11215 89
imp 11107 11216
imp 11217 89
imp 11218 89
imp 356 11219
imp 11220 89
imp 11221 89
all 11222
imp 11223 89
imp 11224 89
all 11225
imp 11226 89
imp 11134 1293
imp 11227 11228
= 169 1362
imp 11230 89
all 11231
imp 11232 89
imp 11233 1782
all 11234
all 11235
* 2527 5
s 11237
= 224 11238
imp 11239 89
all 11240
imp 11241 89
* 1 11238
+ 11243 127
= 17 11244
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
imp 11242 11249
imp 11250 89
imp 11251 89
imp 11236 11252
imp 11253 89
imp 11254 89
imp 356 11255
imp 11256 89
imp 11257 89
all 11258
imp 11259 89
imp 11260 89
all 11261
imp 11262 89
= 414 11238
imp 11264 89
all 11265
imp 11266 89
+ 11243 112
= 17 11268
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
imp 11267 11273
imp 11274 89
imp 11275 89
imp 11236 11276
imp 11277 89
imp 11278 89
imp 356 11279
imp 11280 89
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
imp 11287 104
imp 11263 11288
all 11289
spec 11290 5 1292
spec 11229 1 11291
mp 1405 11292 1292
mp 1429 11293 1292
subst 1293 1 17 11203 11294
= 112 6
imp 11061 11296
= 112 5
imp 11063 11298
imp 11299 89
imp 11297 11300
mp 11299 1292 1292
intro 11302
intro 11303
mp 11301 1292 11304
intro 11305
dne 11306
mp 11063 11307 1292
subst 5307 5 17 11295 11308
mp 11195 1292 11309
intro 11310
mp 11095 1292 1292
intro 11312
intro 11313
mp 11098 1292 11314
intro 11315
dne 11316
mp 11061 11317 1292
subst 6003 17 193 11318 6010
= 168 193
subst 11320 5 1 11294 10680
subst 8766 193 17 11319 11321
mp 11297 1292 1292
intro 11323
intro 11324
mp 11301 1292 11325
intro 11326
dne 11327
mp 11061 11328 1292
subst 5307 6 17 11322 11329
mp 11195 1292 11330
intro 11331
mp 11063 11311 11332
intro 11333
dne 11334
intro 11335
mp 11099 1292 1292
intro 11337
intro 11338
mp 11101 1292 11339
intro 11340
dne 11341
mp 11099 11336 11342
intro 11343
mp 1429 1292 1292
intro 11345
intro 11346
mp 11101 1292 11347
intro 11348
dne 11349
mp 1429 11344 11350
intro 11351
mp 11102 11352 1292
mp 11195 1292 11353
intro 11354
gen 11355
mp 11104 11194 11356
intro 11357
dne 11358
intro 11359
mp 11053 1292 1292
intro 11361
intro 11362
mp 11055 1292 11363
intro 11364
dne 11365
mp 11053 11360 11366
intro 11367
mp 1355 1292 1292
intro 11369
intro 11370
mp 11055 1292 11371
intro 11372
dne 11373
mp 1355 11368 11374
intro 11375
mp 11056 11376 1292
mp 37 1292 11377
intro 11378
gen 11379
mp 11058 11094 11380
intro 11381
dne 11382
intro 11383
intro 11384
gen 11385
gen 11386
intro 11387
gen 11388
mp 10977 11047 11389
gen 11390
mp 625 10971 11391
intro 11392
imp 11058 89
= 112 193
imp 11061 11395
= 112 1
imp 11063 11397
imp 11398 89
imp 11396 11399
imp 11400 89
imp 11401 89
imp 1429 11402
imp 11403 89
imp 11404 89
all 11405
imp 11406 89
s 9401
= 7 11408
imp 11409 89
all 11410
imp 11411 89
* 1 11408
+ 11413 5
= 112 11414
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
imp 11412 11419
imp 11420 89
imp 11421 89
all 11422
imp 3032 89
all 11424
imp 11425 89
all 11426
spec 468 5 1292
spec 11427 1 11428
spec 466 112 11429
= 127 193
imp 3000 11431
imp 3002 5307
imp 11433 89
imp 11432 11434
imp 11435 89
imp 11436 89
imp 11134 11437
imp 11438 89
imp 11439 89
all 11440
imp 11441 89
spec 11440 1 1292
= 127 349
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
imp 347 11448
imp 11449 89
= 470 285
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
imp 283 11455
imp 11456 89
= 470 384
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
imp 382 11462
imp 11463 89
imp 1145 11464
= 470 398
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
imp 397 11470
imp 11471 89
imp 1147 11472
imp 11473 89
imp 11465 11474
imp 11475 89
imp 11457 11476
imp 1300 11477
all 11478
all 11479
= 169 1306
imp 11481 89
all 11482
imp 11483 89
+ 1311 17
= 127 11485
imp 11486 89
all 11487
imp 11488 89
imp 11489 89
imp 11484 11490
imp 11491 89
imp 11492 89
imp 11480 11493
imp 11494 89
imp 11495 89
imp 11450 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
spec 1427 17 1292
= 341 3113
imp 11503 89
all 11504
imp 11505 89
+ 3118 0
= 112 11507
imp 11508 89
all 11509
imp 11510 89
imp 11511 89
imp 11506 11512
imp 11513 89
* 376 127
s 11515
= 375 11516
imp 11517 89
all 11518
imp 11519 89
* 1 11516
+ 11521 6
= 225 11522
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
imp 11520 11527
imp 11528 89
imp 531 11529
= 7 11516
imp 11531 89
all 11532
imp 11533 89
+ 11521 5
= 225 11535
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
imp 11534 11540
imp 11541 89
imp 533 11542
imp 11543 89
imp 11530 11544
imp 11545 89
imp 1015 11546
imp 524 11547
all 11548
all 11549
imp 11550 11422
imp 11551 89
imp 11552 89
imp 11514 11553
imp 11554 89
spec 11499 5 1292
mp 11514 1292 1292
= 414 2465
imp 11558 89
all 11559
imp 11560 89
* 1049 225
s 11562
= 375 11563
imp 11564 89
all 11565
imp 11566 89
* 1 11563
+ 11568 6
= 470 11569
imp 11570 89
all 11571
imp 11572 89
imp 11573 89
imp 11567 11574
imp 11575 89
imp 1908 11576
= 7 11563
imp 11578 89
all 11579
imp 11580 89
+ 11568 5
= 470 11582
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
imp 11581 11587
imp 11588 89
imp 1910 11589
imp 11590 89
imp 11577 11591
imp 11592 89
imp 4141 11593
imp 11561 11594
* 376 470
s 11596
= 375 11597
imp 11598 89
all 11599
imp 11600 89
* 1 11597
+ 11602 6
= 361 11603
imp 11604 89
all 11605
imp 11606 89
imp 11607 89
imp 11601 11608
imp 11609 89
imp 1368 11610
= 7 11597
imp 11612 89
all 11613
imp 11614 89
+ 11602 5
= 361 11616
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
imp 11615 11621
imp 11622 89
imp 1370 11623
imp 11624 89
imp 11611 11625
imp 11626 89
imp 873 11627
imp 2531 11628
all 11629
spec 11630 5 1292
spec 11595 1 11631
= 2147 1085
imp 11633 89
all 11634
imp 11635 89
imp 4382 2233
imp 4648 11637
spec 4867 470 4868
spec 11638 471 11639
mp 524 11640 1292
spec 102 470 1292
mp 11636 11641 11642
mp 1089 11632 11643
mp 1015 11644 1292
intro 11645
intro 11646
gen 11647
gen 11648
mp 11550 1292 11649
mp 11421 11650 1292
intro 11651
mp 11552 11557 11652
intro 11653
mp 11555 11556 11654
intro 11655
mp 11501 11502 11656
intro 11657
mp 1429 1292 11658
* 1093 17
s 11660
= 375 11661
imp 11662 89
all 11663
imp 11664 89
* 1 11661
+ 11666 6
= 112 11667
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
imp 11665 11672
imp 11673 89
= 224 11661
imp 11675 89
all 11676
imp 11677 89
+ 11666 127
= 112 11679
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
imp 11678 11684
imp 11685 89
* 2473 112
s 11687
= 1304 11688
imp 11689 89
all 11690
imp 11691 89
* 1 11688
+ 11693 225
= 127 11694
imp 11695 89
all 11696
imp 11697 89
imp 11698 89
imp 11692 11699
imp 11700 89
= 7 11688
imp 11702 89
all 11703
imp 11704 89
+ 11693 5
= 127 11706
imp 11707 89
all 11708
imp 11709 89
imp 11710 89
imp 11705 11711
imp 11712 89
imp 11713 5307
imp 11701 11714
* 2535 127
s 11716
= 169 11717
imp 11718 89
all 11719
imp 11720 89
* 1 11717
+ 11722 17
= 225 11723
imp 11724 89
all 11725
imp 11726 89
imp 11727 89
imp 11721 11728
imp 11729 89
= 7 11717
imp 11731 89
all 11732
imp 11733 89
+ 11722 5
= 225 11735
imp 11736 89
all 11737
imp 11738 89
imp 11739 89
imp 11734 11740
imp 11741 89
imp 11742 104
imp 11730 11743
all 11744
imp 4141 104
imp 4129 11746
all 11747
all 11748
= 361 314
imp 11750 89
all 11751
imp 11752 89
imp 11753 89
imp 312 11754
imp 11755 89
= 361 326
imp 11757 89
all 11758
imp 11759 89
imp 11760 89
imp 325 11761
imp 11762 89
imp 11763 104
imp 11756 11764
all 11765
all 11766
all 11767
spec 339 17 1292
spec 11768 5 11769
spec 11749 223 11770
spec 11745 112 11771
spec 11715 193 11772
mp 11686 11773 1292
imp 11061 11674
= 7 11661
imp 11776 89
all 11777
imp 11778 89
+ 11666 5
= 112 11780
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
imp 11779 11785
imp 11786 89
imp 11063 11787
imp 11788 89
imp 11775 11789
= 1304 226
imp 11791 89
all 11792
imp 11793 89
= 3920 471
imp 11795 89
all 11796
imp 11797 89
* 471 112
s 11799
= 7 11800
imp 11801 89
all 11802
imp 11803 89
* 1 11800
+ 11805 5
= 127 11806
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
imp 11804 11811
imp 11812 89
= 375 11688
imp 11814 89
all 11815
imp 11816 89
+ 11693 6
= 127 11818
imp 11819 89
all 11820
imp 11821 89
imp 11822 89
imp 11817 11823
imp 11824 89
imp 3000 11825
imp 3002 11713
imp 11827 89
imp 11826 11828
imp 11829 89
imp 11813 11830
imp 11798 11831
imp 1089 11547
all 11833
spec 11834 127 1292
spec 11832 1 11835
spec 92 223 1292
mp 11794 11836 11837
mp 11421 11838 1292
mp 11775 1292 1292
intro 11840
intro 11841
mp 11790 11839 11842
intro 11843
dne 11844
mp 11061 11845 1292
mp 11674 11774 11846
intro 11847
mp 11396 1292 11848
spec 11715 1 11772
mp 11686 11850 1292
mp 11788 1292 1292
intro 11852
intro 11853
mp 11790 11839 11854
intro 11855
dne 11856
mp 11063 11857 1292
mp 11787 11851 11858
intro 11859
mp 11398 11849 11860
intro 11861
mp 11401 11659 11862
intro 11863
mp 11404 11443 11864
intro 11865
mp 11442 1292 11866
intro 11867
gen 11868
mp 11423 11430 11869
intro 11870
dne 11871
intro 11872
mp 508 1292 1292
intro 11874
intro 11875
mp 510 1292 11876
intro 11877
dne 11878
mp 508 11873 11879
intro 11880
mp 492 1292 1292
intro 11882
intro 11883
mp 510 1292 11884
intro 11885
dne 11886
mp 492 11881 11887
intro 11888
mp 511 1292 1292
intro 11890
intro 11891
mp 513 1292 11892
intro 11893
dne 11894
mp 511 11889 11895
intro 11896
mp 513 1292 3874
intro 11898
dne 11899
mp 356 11897 11900
intro 11901
mp 514 11902 1292
mp 11407 1292 11903
intro 11904
gen 11905
mp 516 1292 11906
intro 11907
dne 11908
mp 11394 1292 11909
intro 11910
gen 11911
mp 519 1292 11912
intro 11913
dne 11914
intro 11915
gen 11916
gen 11917
gen 11918
mp 595 11393 11919
intro 11920
imp 301 89
all 11922
+ 821 5
= 11924 17
imp 11925 89
all 11926
imp 11927 89
imp 11928 89
imp 325 11929
imp 11930 89
imp 11931 89
all 11932
imp 11933 89
* 193 5
spec 457 11935 1292
spec 11934 17 11936
imp 333 89
all 11938
imp 11939 89
spec 11938 1 1292
= 11924 225
imp 11942 89
all 11943
imp 11944 89
imp 11945 89
imp 325 11946
imp 11947 89
imp 11948 333
* 751 1
+ 11950 5
= 11951 470
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
imp 2875 11956
imp 11957 89
imp 11958 2884
all 11959
= 294 361
imp 11961 89
all 11962
imp 11963 89
imp 11964 89
imp 283 11965
imp 11966 89
= 361 285
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
imp 283 11972
imp 11973 89
imp 11967 11974
all 11975
all 11976
spec 462 112 1292
spec 11977 17 11978
spec 11960 5 11979
spec 11949 1 11980
mp 301 11981 1292
mp 292 11941 11982
intro 11983
mp 11940 1292 11984
intro 11985
gen 11986
mp 11923 11937 11987
intro 11988
dne 11989
gen 11990
gen 11991
gen 11992
mp 469 11921 11993
intro 11994
mp 283 1292 1292
intro 11996
intro 11997
mp 300 1292 11998
intro 11999
dne 12000
mp 283 1292 12001
mp 298 1292 1292
intro 12003
intro 12004
mp 300 1292 12005
intro 12006
dne 12007
spec 316 1 1292
= 225 1
+ 5591 17
= 12011 42
= 821 313
spec 66 279 1292
spec 12013 1 12014
refl 294
law 12016
subst 12012 293 284 12015 12017
= 1 12011
subst 12019 294 127 1292 12017
subst 12010 294 285 12018 12020
mp 286 12009 12021
intro 12022
mp 318 1292 12023
intro 12024
gen 12025
mp 297 12008 12026
intro 12027
dne 12028
mp 289 12002 12029
intro 12030
intro 12031
gen 12032
gen 12033
gen 12034
gen 12035
mp 463 11995 12036
intro 12037
= 264 168
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
imp 263 12043
imp 12044 89
imp 12045 89
all 12046
imp 12047 89
imp 456 12048
all 12049
= 7 168
imp 12051 89
all 12052
imp 12053 89
+ 9533 5
= 12055 0
imp 12056 89
all 12057
imp 12058 89
imp 12059 89
imp 12054 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
ind 456
+ 58 0
= 12067 0
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
imp 445 12072
imp 12073 89
spec 12063 0 1292
* 193 0
+ 12076 0
= 12077 0
spec 12069 0 1292
* 6 0
+ 12080 0
= 12081 1
mul0 193
law 12083
add0 12076
law 12085
subst 12082 12076 0 12084 12086
mp 12078 12079 12087
intro 12088
mp 12071 10373 12089
intro 12090
mp 12074 12075 12091
intro 12092
mp 12065 12066 12093
+ 234 5
= 12095 246
imp 12096 89
all 12097
imp 12098 89
imp 12099 89
imp 7822 12100
imp 12101 89
imp 12102 89
all 12103
imp 12104 89
mp 450 1292 1292
intro 12106
intro 12107
mp 452 1292 12108
intro 12109
dne 12110
+ 8939 5
= 12112 223
imp 12113 89
all 12114
imp 12115 89
imp 12116 89
imp 7909 12117
imp 12118 89
imp 12119 89
all 12120
imp 12121 89
= 6 246
imp 12123 89
= 3152 223
imp 12125 89
all 12126
imp 12127 89
+ 234 168
= 12129 246
imp 12130 89
all 12131
imp 12132 89
imp 12133 89
imp 12128 12134
imp 12135 89
spec 12120 6 1292
imp 8766 89
= 1050 5
imp 12139 89
all 12140
imp 12141 89
imp 12138 12142
imp 2233 12143
spec 210 6 1292
spec 12144 246 12145
mp 4812 12146 1292
mp 12124 12147 1292
mp 12128 1292 12148
+ 251 6
= 12150 168
spec 12131 1 1292
+ 231 168
= 12153 1
s 264
+ 231 17
s 12156
= 12157 193
refl 12155
law 12159
subst 12158 264 17 1292 12160
addS 251 5
law 12162
subst 12154 12155 168 12161 12163
mp 12151 12152 12164
intro 12165
mp 12133 12149 12166
intro 12167
mp 12136 12137 12168
intro 12169
mp 12122 1292 12170
intro 12171
+ 234 0
= 12173 246
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
imp 5699 12178
imp 12179 89
spec 12120 0 1292
spec 445 112 1292
mp 5699 1292 12182
* 246 193
+ 12184 0
= 12185 168
spec 12175 193 1292
* 223 6
+ 12188 0
= 12189 1
+ 251 246
+ 231 223
= 12192 1
+ 64 1
+ 64 168
= 12194 12195
= 1 223
subst 10451 6 246 1292 10680
refl 246
law 12199
subst 12197 246 6 12198 12200
+ 58 6
refl 12202
law 12203
subst 12196 6 246 12201 12204
subst 12193 12150 168 12164 12205
mulS 246 1
law 12207
add0 12184
law 12209
subst 12190 12184 12191 12208 12210
subst 12190 12191 168 12206 12211
mp 12186 12187 12212
intro 12213
mp 12177 12183 12214
intro 12215
mp 12180 12181 12216
intro 12217
mp 12122 1292 12218
intro 12219
mp 12124 12172 12220
intro 12221
dne 12222
mp 12122 1292 12223
intro 12224
gen 12225
mp 449 12111 12226
intro 12227
dne 12228
intro 12229
mp 263 1292 1292
intro 12231
intro 12232
mp 452 1292 12233
intro 12234
dne 12235
mp 263 12230 12236
mp 12105 1292 12237
intro 12238
gen 12239
mp 455 1292 12240
intro 12241
dne 12242
intro 12243
gen 12244
mp 12050 12094 12245
gen 12246
mp 458 12038 12247
intro 12248
imp 97 445
spec 175 0 1292
spec 12250 1 12251
mp 97 12252 7804
gen 12253
mp 446 12249 12254
intro 12255
= 5 0
= 17 0
= 224 3113
imp 12259 89
all 12260
imp 12261 89
+ 3118 127
= 112 12263
imp 12264 89
all 12265
imp 12266 89
imp 12267 89
imp 12262 12268
imp 12269 89
imp 3126 11397
imp 12270 12271
= 169 3075
imp 12273 89
all 12274
imp 12275 89
+ 3080 17
= 127 12277
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
imp 12276 12282
imp 12283 89
= 7 3075
imp 12285 89
all 12286
imp 12287 89
+ 3080 5
= 127 12289
imp 12290 89
all 12291
imp 12292 89
imp 12293 89
imp 12288 12294
imp 12295 89
imp 12296 104
imp 12284 12297
all 12298
= 470 314
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
imp 312 12304
imp 12305 89
= 470 326
imp 12307 89
all 12308
imp 12309 89
imp 12310 89
imp 325 12311
imp 12312 89
imp 12313 104
imp 12306 12314
all 12315
all 12316
all 12317
spec 339 5 1292
spec 12318 1 12319
spec 337 0 12320
spec 12299 17 12321
spec 12272 0 12322
mp 426 12323 1292
mp 356 12324 1292
intro 12325
mp 426 1292 1292
intro 12327
intro 12328
mp 428 1292 12329
intro 12330
dne 12331
mp 426 12326 12332
intro 12333
mp 413 1292 1292
intro 12335
intro 12336
mp 428 1292 12337
intro 12338
dne 12339
mp 413 12334 12340
intro 12341
mp 429 1292 1292
intro 12343
intro 12344
mp 431 1292 12345
intro 12346
dne 12347
mp 429 12342 12348
intro 12349
mp 431 1292 3874
intro 12351
dne 12352
mp 356 12350 12353
intro 12354
mp 432 12355 1292
mp 12258 1292 12356
intro 12357
gen 12358
mp 434 1292 12359
intro 12360
dne 12361
mp 12257 1292 12362
intro 12363
gen 12364
mp 437 1292 12365
intro 12366
dne 12367
intro 12368
gen 12369
gen 12370
mp 441 12256 12371
intro 12372
+ 821 17
= 12374 225
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
imp 312 12379
imp 12380 89
+ 5751 112
= 12382 470
imp 12383 89
all 12384
imp 12385 89
imp 12386 89
imp 5572 12387
imp 12388 89
= 7 4924
imp 12390 89
all 12391
imp 12392 89
+ 5751 5
= 12394 470
imp 12395 89
all 12396
imp 12397 89
imp 12398 89
imp 12393 12399
imp 12400 89
imp 12401 1293
imp 12389 12402
+ 5763 17
= 12404 361
imp 12405 89
all 12406
imp 12407 89
imp 12408 89
imp 4959 12409
imp 12410 89
= 7 4955
imp 12412 89
all 12413
imp 12414 89
+ 5763 5
= 12416 361
imp 12417 89
all 12418
imp 12419 89
imp 12420 89
imp 12415 12421
imp 12422 89
imp 12423 104
imp 12411 12424
all 12425
= 252 476
imp 12427 89
all 12428
imp 12429 89
imp 12430 89
imp 250 12431
imp 12432 89
= 264 476
imp 12434 89
all 12435
imp 12436 89
imp 12437 89
imp 263 12438
imp 12439 89
imp 12440 104
imp 12433 12441
all 12442
all 12443
spec 276 127 1292
spec 12444 278 12445
spec 12426 5 12446
spec 12403 1 12447
+ 4929 5
= 470 12449
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
imp 12393 12454
imp 12455 89
imp 12456 12401
+ 5785 5
= 12458 361
imp 12459 89
all 12460
imp 12461 89
imp 12462 89
imp 864 12463
imp 12464 89
imp 873 12465
all 12466
= 476 285
imp 12468 89
all 12469
imp 12470 89
imp 12471 89
imp 283 12472
imp 12473 89
= 294 476
imp 12475 89
all 12476
imp 12477 89
imp 12478 89
imp 283 12479
imp 12480 89
imp 12474 12481
all 12482
all 12483
spec 305 127 1292
spec 12484 112 12485
spec 12467 17 12486
spec 12457 5 12487
mp 321 12488 1292
mp 12381 12448 12489
spec 12457 1 12487
mp 333 12491 1292
mp 11948 12490 12492
intro 12493
intro 12494
gen 12495
gen 12496
gen 12497
gen 12498
gen 12499
mp 340 12373 12500
intro 12501
mp 291 1292 11998
intro 12503
dne 12504
mp 283 1292 12505
spec 12376 1 1292
= 12011 1
subst 12508 285 127 5509 12018
mp 295 12507 12509
intro 12510
mp 12378 1292 12511
intro 12512
gen 12513
mp 288 5499 12514
intro 12515
dne 12516
mp 298 12506 12517
intro 12518
intro 12519
gen 12520
gen 12521
gen 12522
gen 12523
mp 306 12502 12524
intro 12525
imp 236 89
all 12527
= 232 12156
= 2293 2053
= 127 112
imp 12530 12531
= 1982 13
= 225 5
imp 12533 12534
all 12535
spec 46 112 1292
spec 12536 17 12537
spec 12532 231 12538
+ 9401 127
= 12540 1
= 470 1
+ 8939 112
+ 9401 112
= 12543 12544
imp 697 1293
imp 121 12546
spec 214 5 1292
spec 12547 1 12548
= 414 226
imp 12550 89
all 12551
imp 12552 89
= 224 471
imp 12554 89
all 12555
imp 12556 89
+ 542 112
= 12558 470
+ 8939 127
= 12560 470
imp 12561 204
imp 12559 12562
imp 12557 12563
= 1304 1085
imp 12565 89
all 12566
imp 12567 89
+ 1305 127
= 12569 361
* 471 1
+ 12571 225
= 12572 361
imp 12573 204
imp 12570 12574
imp 12568 12575
all 12576
= 3920 2465
imp 12578 89
all 12579
imp 12580 89
+ 1379 225
= 12582 476
* 1085 1
+ 12584 17
= 12585 476
imp 12586 204
imp 12583 12587
imp 12581 12588
all 12589
all 12590
= 224 2527
imp 12592 89
all 12593
imp 12594 89
+ 11108 112
= 12596 525
* 2465 1
+ 12598 17
= 12599 525
imp 12600 204
imp 12597 12601
imp 12595 12602
all 12603
all 12604
all 12605
= 232 1139
= 235 1139
imp 12608 204
imp 12607 12609
imp 230 12610
all 12611
all 12612
all 12613
all 12614
spec 244 225 1292
spec 12615 127 12616
spec 12606 17 12617
spec 12591 112 12618
spec 12577 1 12619
spec 12564 5 12620
mp 12553 12621 1292
mp 236 12622 1292
mp 233 12623 1292
mp 108 12549 12624
= 1304 471
imp 12626 89
all 12627
imp 12628 89
= 12540 470
= 12543 470
imp 12631 697
imp 12630 12632
imp 12629 12633
= 3920 1085
imp 12635 89
all 12636
imp 12637 89
+ 1305 225
= 12639 361
+ 12571 127
= 12641 361
imp 12642 204
imp 12640 12643
imp 12638 12644
all 12645
= 3611 2465
imp 12647 89
all 12648
imp 12649 89
+ 1379 470
= 12651 476
imp 12652 12587
imp 12650 12653
all 12654
all 12655
spec 12606 112 12617
spec 12656 17 12657
spec 12646 5 12658
spec 12634 1 12659
mp 230 12660 1292
mp 233 12661 1292
mp 236 12662 1292
mp 204 12625 12663
subst 1527 5 1 12664 1529
subst 1123 1 5 12665 8050
refl 12156
law 12667
subst 12545 5 1 12666 12668
= 1 12558
refl 235
law 12671
subst 12670 235 225 1292 12672
subst 12542 235 12156 12669 12673
subst 12541 225 12156 12674 1292
mp 12529 12539 12675
mp 11195 1292 12676
intro 12677
gen 12678
mp 12528 1292 12679
intro 12680
dne 12681
mp 37 1292 12682
intro 12683
gen 12684
mp 255 1292 12685
intro 12686
dne 12687
intro 12688
mp 268 1292 1292
intro 12690
intro 12691
mp 270 1292 12692
intro 12693
dne 12694
mp 268 12689 12695
intro 12696
mp 270 1292 12233
intro 12698
dne 12699
mp 263 12697 12700
intro 12701
mp 271 12702 1292
intro 12703
mp 256 1292 1292
intro 12705
intro 12706
mp 258 1292 12707
intro 12708
dne 12709
mp 256 12704 12710
intro 12711
mp 250 1292 1292
intro 12713
intro 12714
mp 258 1292 12715
intro 12716
dne 12717
mp 250 12712 12718
intro 12719
mp 259 12720 1292
intro 12721
intro 12722
gen 12723
gen 12724
gen 12725
gen 12726
mp 277 12526 12727
intro 12728
s 12540
+ 12730 1
= 12731 12540
imp 12732 89
all 12733
imp 12734 89
spec 181 232 1292
+ 12558 1
= 12737 12540
imp 12738 89
all 12739
imp 12740 89
= 12731 12558
imp 12742 89
all 12743
imp 12744 89
+ 11799 225
s 12746
+ 12747 1
* 471 17
+ 12749 127
= 12748 12750
imp 12751 89
all 12752
imp 12753 89
+ 12750 1
= 12755 5
imp 12756 89
all 12757
imp 12758 89
= 12748 5
imp 12760 89
all 12761
imp 12762 89
imp 12759 12763
imp 12754 12764
* 1085 127
+ 12766 470
s 12767
+ 12768 1
= 12769 17
imp 12770 89
all 12771
imp 12772 89
= 12769 5
imp 12774 89
all 12775
imp 12776 89
imp 108 12777
imp 12773 12778
all 12779
s 232
spec 125 12781 1292
spec 12780 235 12782
spec 12765 232 12783
+ 9401 226
+ 12785 1
= 12786 12558
imp 12787 89
all 12788
imp 12789 89
= 12731 12785
imp 12791 89
all 12792
imp 12793 89
+ 11799 471
= 12748 12795
imp 12796 89
all 12797
imp 12798 89
+ 12795 1
= 12800 5
imp 12801 89
all 12802
imp 12803 89
imp 12804 12763
imp 12799 12805
spec 12780 12192 12782
spec 12806 235 12807
+ 9401 223
+ 12809 1
= 12810 12785
imp 12811 89
all 12812
imp 12813 89
= 12731 12809
imp 12815 89
all 12816
imp 12817 89
+ 11799 226
= 12748 12819
imp 12820 89
all 12821
imp 12822 89
+ 12819 1
= 12824 5
imp 12825 89
all 12826
imp 12827 89
imp 12828 12763
imp 12823 12829
+ 231 246
spec 12780 12831 12782
spec 12830 12192 12832
= 12781 12831
= 12730 1
imp 12835 12763
spec 110 12781 1292
spec 12836 12831 12837
= 1 12809
addS 231 112
law 12840
refl 12831
law 12842
subst 12839 12831 12781 12841 12843
mp 12834 12838 12844
mp 12818 12833 12845
+ 9401 1
= 12847 9401
imp 12848 89
all 12849
imp 12850 89
+ 11799 1
= 12852 11799
imp 12853 89
all 12854
imp 12855 89
= 1304 5
imp 12857 89
all 12858
imp 12859 89
+ 11799 5
= 12824 12861
imp 12862 89
all 12863
imp 12864 89
imp 12860 12865
imp 12856 12866
+ 12766 1
= 12868 12766
imp 12869 89
all 12870
imp 12871 89
+ 12766 17
+ 12873 1
+ 12766 5
= 12874 12875
imp 12876 89
all 12877
imp 12878 89
imp 108 12879
imp 12872 12880
all 12881
+ 3725 1
= 12883 112
imp 12884 89
all 12885
imp 12886 89
+ 3725 17
+ 12888 1
= 12889 135
imp 12890 89
all 12891
imp 12892 89
imp 108 12893
imp 12887 12894
all 12895
all 12896
spec 144 231 1292
spec 12897 231 12898
spec 12882 246 12899
spec 12867 223 12900
spec 92 231 1292
mp 12851 12901 12902
mp 230 12903 1292
mp 12814 12846 12904
mp 12794 12808 12905
+ 542 1
= 12907 12558
imp 12908 89
all 12909
imp 12910 89
= 12786 542
imp 12912 89
all 12913
imp 12914 89
= 12800 12749
imp 12916 89
all 12917
imp 12918 89
+ 12749 1
= 12920 5
imp 12921 89
all 12922
imp 12923 89
imp 12924 12804
imp 12919 12925
+ 12766 1085
+ 12927 1
= 12928 17
imp 12929 89
all 12930
imp 12931 89
= 12928 5
imp 12933 89
all 12934
imp 12935 89
imp 108 12936
imp 12932 12937
all 12938
spec 125 12192 1292
spec 12939 234 12940
spec 12926 235 12941
* 226 168
+ 12943 1
= 12944 542
imp 12945 89
all 12946
imp 12947 89
= 12786 12943
imp 12949 89
all 12950
imp 12951 89
* 471 246
= 12800 12953
imp 12954 89
all 12955
imp 12956 89
+ 12953 1
= 12958 5
imp 12959 89
all 12960
imp 12961 89
imp 12962 12804
imp 12957 12963
spec 12939 12188 12940
spec 12964 234 12965
= 12192 12188
= 12785 1
imp 12968 12804
spec 110 12192 1292
spec 12969 12188 12970
= 1 12943
mulS 223 5
law 12973
refl 12188
law 12975
subst 12972 12188 12192 12974 12976
mp 12967 12971 12977
mp 12952 12966 12978
= 12958 1305
imp 12980 89
all 12981
imp 12982 89
imp 2233 12983
imp 11798 12984
= 3611 1085
imp 12986 89
all 12987
imp 12988 89
* 1085 17
+ 12990 1
= 12991 1379
imp 12992 89
all 12993
imp 12994 89
imp 108 12995
imp 12989 12996
all 12997
= 3624 112
imp 12999 89
all 13000
imp 13001 89
* 2465 17
+ 13003 1
= 13004 148
imp 13005 89
all 13006
imp 13007 89
imp 108 13008
imp 13002 13009
all 13010
all 13011
spec 157 223 1292
spec 13012 223 13013
spec 12998 6 13014
spec 12985 1 13015
mp 11794 13016 11837
mp 186 13017 1292
mp 12948 12979 13018
mp 12915 12942 13019
= 235 235
spec 12909 17 1292
mp 13021 13022 12672
intro 13023
mp 12911 13020 13024
mp 12790 12906 13025
mp 12745 12784 13026
= 235 232
= 12558 1
imp 13029 12759
spec 110 235 1292
spec 13030 232 13031
= 1 12540
refl 232
law 13034
subst 13033 232 225 1292 13035
subst 13029 225 232 13036 1292
mp 13028 13032 13037
mp 12741 13027 13038
mp 12735 12736 13039
intro 13040
imp 204 89
spec 221 1 1292
spec 220 5 13043
mp 13042 13044 1292
mp 186 13041 13045
intro 13046
dne 13047
intro 13048
intro 13049
intro 13050
gen 13051
gen 13052
gen 13053
gen 13054
gen 13055
gen 13056
mp 245 12729 13057
intro 13058
imp 1123 89
spec 209 5 8031
imp 705 697
spec 206 5 1292
spec 13062 1 13063
mp 200 13064 1292
mp 204 13061 13065
subst 1123 1 5 1292 8050
mp 104 1296 13067
mp 108 1292 13068
intro 13069
mp 13060 13066 13070
intro 13071
gen 13072
gen 13073
mp 222 13059 13074
intro 13075
spec 4867 1 4868
spec 2235 5 13077
spec 3506 1 3507
mp 108 13079 1292
mp 187 13080 1292
mp 186 13078 13081
mp 204 13082 1292
mp 4849 4850 13083
intro 13084
dne 13085
intro 13086
intro 13087
gen 13088
gen 13089
mp 215 13076 13090
intro 13091
mp 192 10311 1292
= 224 112
imp 13094 89
all 13095
imp 13096 89
spec 13095 1 1292
+ 223 5
= 13099 1
= 1 133
refl 135
law 13102
subst 13101 135 17 1292 13103
subst 6003 17 135 13104 6010
= 13099 128
+ 51 2053
+ 112 193
+ 127 6
= 1 13109
= 13109 1
+ 127 6352
= 13112 1
+ 51 1992
= 13114 341
spec 2294 1 2295
refl 1968
law 13117
subst 13115 113 2053 13116 13118
spec 2302 1 2308
subst 13113 1968 13107 13119 13120
= 13109 128
refl 13108
law 13123
subst 13122 193 341 8811 13124
subst 13111 1967 13107 13121 13125
subst 13110 13108 13107 13126 13124
+ 2029 1
+ 1965 5
= 13129 1
+ 1965 1
= 13131 2301
spec 8203 112 8204
spec 13132 1 13133
subst 13130 1968 13107 13119 13134
= 13099 13
refl 414
law 13137
subst 13136 246 2029 7194 13138
subst 13100 13128 13107 13135 13139
subst 13100 13107 13108 13127 13140
subst 13106 193 5 9550 13141
subst 13100 135 17 13105 13142
mp 2226 13098 13143
intro 13144
mp 13097 1292 13145
intro 13146
gen 13147
mp 196 13093 13148
intro 13149
dne 13150
mp 2229 1292 13151
intro 13152
= 112 113
= 1 2061
refl 1281
law 13156
subst 13155 1281 17 1512 13157
subst 13154 0 1 10318 13158
subst 11397 25 5 1292 13159
mp 37 1292 13160
intro 13161
dne 13162
mp 2229 1292 13163
intro 13164
mp 192 13153 13165
intro 13166
dne 13167
mp 2229 1292 13168
intro 13169
gen 13170
mp 107 1292 13171
intro 13172
dne 13173
intro 13174
intro 13175
gen 13176
gen 13177
mp 211 13092 13178
intro 13179
imp 186 89
= 8 168
imp 13182 89
all 13183
imp 13184 89
imp 13181 13185
all 13186
imp 206 13187
all 13188
imp 97 89
imp 13190 10346
all 13191
ind 206
mp 97 1292 7804
intro 13194
dne 13195
intro 13196
gen 13197
mp 13192 13193 13198
= 25 246
imp 13200 89
all 13201
imp 13202 89
spec 174 17 2274
imp 10408 742
spec 13205 1 1292
= 224 6
imp 13207 89
all 13208
imp 13209 89
imp 906 13210
spec 175 17 1292
spec 13211 1 13212
mp 121 13213 1292
subst 4864 193 5 9550 13214
mp 2229 1292 13215
intro 13216
mp 705 13206 13217
mp 697 13204 13218
subst 10404 193 5 9550 13219
mp 13203 1292 13220
intro 13221
gen 13222
mp 196 13093 13223
intro 13224
dne 13225
mp 13185 1292 13226
intro 13227
spec 97 6 1292
subst 10329 0 1 10318 13229
mp 13185 1292 13230
intro 13231
mp 192 13228 13232
intro 13233
dne 13234
intro 13235
gen 13236
intro 13237
gen 13238
mp 13189 13199 13239
mp 207 13180 13240
intro 13241
= 193 0
imp 13243 89
= 6 193
imp 13245 89
all 13246
imp 13247 89
imp 13244 13248
imp 198 13249
all 13250
= 0 0
imp 13252 89
= 0 193
imp 13254 89
all 13255
imp 13256 89
imp 13253 13257
ind 198
refl 0
law 13260
mp 13252 1292 13261
intro 13262
dne 13263
intro 13264
mp 13258 13259 13265
spec 13246 1 1292
mp 2240 13267 2246
intro 13268
intro 13269
intro 13270
gen 13271
mp 13251 13266 13272
mp 199 13242 13273
intro 13274
mp 186 13078 1292
spec 109 5 1519
subst 1527 5 1 1292 1529
mp 1123 13277 13278
mp 204 13276 13279
mp 4849 4850 13280
intro 13281
intro 13282
gen 13283
gen 13284
mp 190 13275 13285
intro 13286
nz 1
law 13288
+ 5 193
= 13290 1517
+ 1 6
= 13292 8797
= 6 0
imp 13293 13294
+ 1 168
= 13296 13
= 168 5
imp 13297 13298
all 13299
spec 46 193 1292
spec 13300 0 13301
spec 13295 5 13302
+ 17 6
= 13304 1
subst 8751 5 1517 1526 1292
+ 17 6352
= 13307 1
+ 17 341
= 13309 8760
spec 6437 51 6438
spec 13310 1 13311
subst 13308 7660 8748 8758 13312
= 13304 25
refl 13290
law 13315
subst 13314 193 341 8811 13316
subst 13305 7659 8748 13313 13317
subst 13305 8748 7 8787 13318
subst 13305 7 1517 13306 13319
mp 13291 13303 13320
mp 13243 13289 13321
mp 89 1292 13322
intro 13323
gen 13324
mp 179 1292 13325
intro 13326
dne 13327
intro 13328
gen 13329
mp 182 13287 13330
intro 13331
spec 10690 1 1292
+ 246 5
= 13334 193
= 1 135
refl 25
law 13337
subst 13336 25 5 1292 13338
subst 1527 5 25 13339 1529
= 13334 1
+ 51 42
s 25
s 135
= 1 13344
= 13344 1
+ 42 51
+ 5 112
+ 13348 51
= 13349 1
+ 1 2027
spec 7661 17 7663
+ 1 2052
+ 5 2057
= 13354 8
refl 13353
law 13356
subst 13355 2052 2027 2056 13357
+ 13348 1
= 13359 6435
spec 22 17 6135
spec 13360 51 13361
subst 13350 13353 13351 13358 13362
subst 13350 13351 13342 13352 13363
s 42
= 1 13349
+ 42 0
s 13367
+ 13348 0
s 13369
= 13370 193
add0 42
law 13372
refl 13368
law 13374
subst 13371 13367 42 13373 13375
addS 42 0
law 13377
subst 13350 13368 13365 13376 13378
refl 13347
law 13380
subst 13366 13347 13365 13379 13381
= 13344 193
spec 2054 1 2055
refl 13343
law 13385
subst 13383 25 42 13384 13386
subst 13346 13365 13347 13382 13387
subst 13346 13347 13342 13364 13388
subst 13345 13343 13342 13389 13386
+ 2029 5
= 13391 1
+ 51 135
= 13393 341
refl 8760
law 13395
subst 13394 25 42 13384 13396
= 13128 1968
spec 8203 17 8204
spec 13398 1 13399
subst 13392 8760 13342 13397 13400
= 13334 13
refl 169
law 13403
subst 13402 168 2027 2073 13404
subst 13341 8759 13342 13401 13405
subst 13341 13342 13343 13390 13406
subst 13335 25 5 13340 13407
mp 170 13333 13408
intro 13409
mp 10692 1292 13410
intro 13411
gen 13412
mp 107 1292 13413
intro 13414
dne 13415
intro 13416
gen 13417
gen 13418
mp 176 13332 13419
intro 13420
spec 130 1 1292
+ 113 5
= 13423 18
= 1993 113
= 1992 112
imp 13425 13426
= 4297 8
= 4296 5
imp 13428 13429
all 13430
spec 40 113 1292
spec 13431 17 13432
spec 13427 5 13433
+ 1992 17
= 13435 1
+ 1 13348
+ 133 5
= 1 13438
= 13438 1
+ 1955 5
= 13441 1
+ 5 2053
spec 32 112 6453
+ 17 1992
= 13445 25
refl 6435
law 13447
subst 13446 113 2053 13116 13448
+ 1955 1
+ 17 128
= 13450 13451
spec 6092 112 6093
spec 13452 1 13453
subst 13442 6435 13443 13449 13454
subst 13442 13443 13437 13444 13455
= 13438 13
spec 2294 5 2295
refl 159
law 13459
subst 13457 135 13348 13458 13460
subst 13440 13359 13437 13456 13461
subst 13439 159 13437 13462 13460
+ 2053 5
+ 5 127
+ 13465 17
= 13466 1
+ 1 135
+ 5 133
= 13469 8
refl 13468
law 13471
subst 13470 135 13348 13458 13472
+ 13465 1
= 13474 1971
spec 22 112 6135
spec 13475 5 13476
subst 13467 13468 13437 13473 13477
= 13435 42
refl 13423
law 13480
subst 13479 113 2053 13116 13481
subst 13436 13464 13437 13478 13482
subst 13436 13437 159 13463 13483
subst 13436 159 18 1292 13484
mp 13424 13434 13485
mp 114 13422 13486
intro 13487
mp 132 1292 13488
intro 13489
gen 13490
mp 162 1292 13491
intro 13492
dne 13493
intro 13494
gen 13495
gen 13496
gen 13497
mp 167 13421 13498
intro 13499
* 225 112
+ 13501 1
= 13502 146
imp 13503 89
all 13504
imp 13505 89
* 470 127
+ 13507 1
= 13508 13501
imp 13509 89
all 13510
imp 13511 89
+ 6810 6681
+ 13501 13513
= 13514 146
spec 13510 13513 1292
+ 6835 64
+ 13507 13517
= 13518 7317
= 1 2137
refl 826
law 13521
subst 13520 826 127 1292 13522
subst 5506 127 826 13523 5508
* 2137 5
+ 6835 13525
+ 13507 13526
* 2137 1
= 13527 13528
= 1 1992
refl 113
law 13531
subst 13530 113 17 1292 13532
subst 6003 17 113 13533 6010
= 13527 1
+ 6810 6944
+ 6016 13536
+ 64 13537
* 826 113
* 2137 1992
= 1 13540
= 13540 1
+ 5 225
* 13543 2053
+ 17 470
* 13545 13465
= 13546 1
+ 64 6810
+ 6016 6944
+ 13548 13549
+ 6834 6835
* 127 470
+ 6035 13552
+ 13551 13553
= 13554 1
+ 6810 13549
+ 64 13556
+ 6835 13553
+ 6834 13558
= 13559 6853
+ 6835 6062
+ 6035 8188
= 13561 13562
spec 9220 6016 9221
spec 13563 6944 13564
refl 13557
law 13566
subst 13560 13556 13537 13565 13567
+ 13551 1
+ 6834 8188
= 13569 13570
spec 6964 6810 6965
spec 13571 13549 13572
subst 13555 13557 13538 13568 13573
* 5 2053
* 225 2053
+ 13575 13576
* 17 13465
* 470 13465
+ 13578 13579
= 13580 1
+ 13548 13576
+ 13551 13579
= 13583 13569
= 13579 1
+ 6349 13501
+ 6654 13507
= 13587 1
+ 6016 13501
+ 6035 13507
= 13590 6062
spec 6661 112 6662
refl 13589
law 13593
subst 13591 13501 6944 13592 13594
+ 1 13507
= 13587 13596
refl 13586
law 13598
subst 13597 6349 6016 6663 13599
subst 13588 13589 13549 13595 13600
* 470 8
+ 6654 6660
= 13602 13603
* 361 8
* 361 5
+ 13606 9364
= 13605 13607
all 13608
spec 74 225 1292
spec 13609 1 13610
spec 13604 112 13611
subst 13585 13586 13549 13601 13612
refl 13582
law 13614
subst 13584 13576 13549 13613 13615
+ 1 13579
= 13580 13617
= 13578 1
+ 59 6810
+ 69 6835
= 13621 9057
refl 13620
law 13623
subst 13622 59 64 8248 13624
spec 6203 1 6204
spec 72 112 13626
subst 13619 13620 13548 13625 13627
refl 13577
law 13629
subst 13618 13575 13548 13628 13630
subst 13581 13582 13550 13616 13631
* 13545 1
+ 70 6660
= 13633 13634
* 135 1
+ 671 59
= 13636 13637
all 13638
spec 80 5 1292
spec 13639 225 13640
spec 13635 2053 13641
subst 13547 13577 13550 13632 13642
subst 13547 13550 13538 13574 13643
* 13543 113
* 13545 1992
= 13646 13633
refl 13645
law 13648
subst 13647 113 2053 13116 13649
* 1 1992
= 13540 13651
spec 6296 5 6297
refl 13539
law 13654
subst 13652 826 13543 13653 13655
subst 13542 13645 13544 13650 13656
subst 13542 13544 13538 13644 13657
subst 13541 13539 13538 13658 13655
+ 6016 6810
+ 64 13660
+ 6944 13661
+ 6035 6835
+ 6834 13663
+ 13552 13664
= 13665 1
+ 6944 13660
+ 64 13667
+ 13552 13663
+ 6834 13669
= 13670 6853
= 13669 1
+ 6944 6810
+ 6016 13673
+ 13552 6835
+ 6035 13675
= 13676 6062
+ 13552 1
+ 1 13552
= 13678 13679
spec 15 6944 1292
spec 13680 6810 13681
refl 13674
law 13683
subst 13677 13673 13536 13682 13684
+ 13552 6062
+ 6035 13678
= 13686 13687
* 225 361
+ 13689 8
+ 13689 1
+ 5 13691
= 13690 13692
all 13693
spec 34 6944 1292
spec 13694 6016 13695
spec 13688 6810 13696
subst 13672 13674 13537 13685 13697
refl 13668
law 13699
subst 13671 13667 13537 13698 13700
+ 13552 6853
+ 6834 13678
= 13702 13703
spec 13694 64 13695
spec 13704 13660 13705
subst 13666 13668 13538 13701 13706
* 826 1
+ 6810 13708
+ 6944 13709
+ 13552 13526
= 13711 13678
= 13526 1
+ 64 6016
+ 6810 13714
+ 6834 6035
+ 6835 13716
= 13717 1
+ 6810 6016
+ 64 13719
+ 6835 6035
+ 6834 13721
= 13722 6853
spec 9058 6016 9059
refl 13720
law 13725
subst 13723 13719 13660 13724 13726
+ 6835 6853
= 13728 13570
spec 9220 64 9221
spec 13729 6016 13730
subst 13718 13720 13661 13727 13731
= 13526 8188
= 13525 1
* 13543 1
* 13545 5
= 13736 1
+ 59 6349
+ 69 6654
= 13739 1
+ 64 6349
+ 6834 6654
= 13742 6853
refl 13741
law 13744
subst 13743 6349 6016 6663 13745
= 13739 6667
refl 13738
law 13748
subst 13747 59 64 8248 13749
subst 13740 13741 13714 13746 13750
spec 13635 1 13641
subst 13737 13738 13714 13751 13752
= 13525 64
refl 13708
law 13755
subst 13754 826 13543 13653 13756
subst 13734 13735 13714 13753 13757
refl 13709
law 13759
subst 13733 13708 13714 13758 13760
subst 13713 13715 13661 13732 13761
refl 13710
law 13763
subst 13712 13709 13661 13762 13764
+ 1 13526
= 13527 13766
+ 13501 13709
refl 13768
law 13769
subst 13767 13501 6944 13592 13770
subst 13535 13710 13662 13765 13771
subst 13535 13662 13538 13707 13772
subst 13535 13538 13539 13659 13773
subst 13529 113 17 13534 13774
subst 13519 826 127 13524 13775
mp 13515 13516 13776
intro 13777
mp 13512 1292 13778
intro 13779
gen 13780
mp 116 1292 13781
intro 13782
dne 13783
mp 13506 1292 13784
intro 13785
gen 13786
mp 131 1292 13787
intro 13788
dne 13789
intro 13790
intro 13791
gen 13792
gen 13793
gen 13794
gen 13795
mp 158 13500 13796
intro 13797
+ 1957 1
= 13799 133
imp 13800 89
all 13801
imp 13802 89
+ 1156 1
= 13804 1957
imp 13805 89
all 13806
imp 13807 89
+ 1957 8
= 13809 133
spec 13806 8 1292
+ 1156 18
= 13812 2053
= 13812 2138
= 13812 1
+ 5 1962
+ 1 13816
+ 826 113
+ 2137 1992
= 1 13819
= 13819 1
+ 13543 2053
+ 13545 13465
= 13823 1
+ 1 1962
+ 5 13825
spec 32 1962 6453
+ 225 2053
+ 5 13828
+ 470 13465
+ 17 13830
= 13831 25
= 13830 1
+ 1 1957
+ 5 1156
= 13835 8
spec 6296 112 6297
refl 13834
law 13838
subst 13836 1957 1962 13837 13839
+ 361 8
+ 5 2147
= 13841 13842
all 13843
spec 34 225 1292
spec 13844 1 13845
spec 2044 112 13846
subst 13833 13834 13825 13840 13847
refl 13829
law 13849
subst 13832 13828 13825 13848 13850
+ 13545 1
+ 17 2042
= 13852 13853
spec 6092 225 6093
spec 13854 2053 13855
subst 13824 13829 13826 13851 13856
subst 13824 13826 13817 13827 13857
+ 13543 113
+ 13545 1992
= 13860 13852
refl 13859
law 13862
subst 13861 113 2053 13116 13863
+ 1 1992
= 13819 13865
refl 13818
law 13867
subst 13866 826 13543 13653 13868
subst 13821 13859 13822 13864 13869
subst 13821 13822 13817 13858 13870
subst 13820 13818 13817 13871 13868
+ 1962 13
+ 127 470
+ 13874 6144
= 13875 1
+ 1 13543
+ 112 13877
+ 5 13545
+ 127 13879
= 13880 1
+ 112 13543
+ 1 13882
+ 127 13545
+ 5 13884
= 13885 8
+ 127 25
= 13887 13451
spec 2306 5 2307
spec 13888 225 13889
refl 13883
law 13891
subst 13886 13882 13816 13890 13892
spec 1972 13543 6597
subst 13881 13883 13817 13893 13894
+ 225 13
+ 112 13896
+ 470 6144
+ 127 13898
= 13899 128
= 13898 1
+ 1 826
+ 5 2137
= 13903 8
refl 13902
law 13905
subst 13904 826 13543 13653 13906
spec 2044 5 13846
subst 13901 13902 13877 13907 13908
refl 13897
law 13910
subst 13900 13896 13877 13909 13911
+ 13874 1
+ 127 2042
= 13913 13914
+ 826 1
= 13916 2303
all 13917
spec 23 112 1292
spec 13918 225 13919
spec 13915 13 13920
subst 13876 13897 13878 13912 13921
subst 13876 13878 13817 13895 13922
+ 1962 8
+ 13874 18
= 13925 13913
refl 13924
law 13927
subst 13926 8 13 6395 13928
+ 1 18
= 13812 13930
refl 13809
law 13932
subst 13931 1957 1962 13837 13933
subst 13815 13924 13873 13929 13934
subst 13815 13873 13817 13923 13935
subst 13815 13817 13818 13872 13936
subst 13814 113 17 13534 13937
subst 13813 826 127 13524 13938
mp 13810 13811 13939
intro 13940
mp 13808 1292 13941
intro 13942
gen 13943
mp 116 1292 13944
intro 13945
dne 13946
mp 13803 1292 13947
intro 13948
gen 13949
mp 131 1292 13950
intro 13951
dne 13952
intro 13953
intro 13954
gen 13955
gen 13956
gen 13957
gen 13958
mp 145 13798 13959
intro 13960
= 1970 17
spec 10602 8 1292
+ 225 18
= 13964 1
= 13964 13
= 1 4296
subst 13967 1992 112 1292 4431
refl 112
law 13969
subst 7987 112 1992 13968 13970
+ 1 13465
+ 4296 5
= 1 13973
= 13973 1
+ 4601 5
= 13976 1
+ 5 2293
spec 32 127 6453
+ 17 826
= 13980 25
spec 1983 1 1984
refl 1971
law 13983
subst 13981 128 2293 13982 13984
+ 4601 1
+ 17 1624
= 13986 13987
spec 6092 127 6093
spec 13988 1 13989
subst 13977 1971 13978 13985 13990
subst 13977 13978 13972 13979 13991
= 13973 13
spec 1983 5 1984
refl 1993
law 13995
subst 13993 1992 13465 13994 13996
subst 13975 13474 13972 13992 13997
subst 13974 1993 13972 13998 13996
+ 127 13
+ 225 6144
= 14001 1
+ 5 4296
= 14003 8
refl 13865
law 14005
subst 14004 1992 13465 13994 14006
spec 2045 1 2046
spec 2305 5 14008
subst 14002 13865 13972 14007 14009
= 13964 1624
refl 1970
law 14012
subst 14011 8 13 6395 14013
subst 13965 14000 13972 14010 14014
subst 13965 13972 1993 13999 14015
subst 13966 1992 112 13971 14016
subst 13965 113 17 13534 14017
mp 13962 13963 14018
intro 14019
mp 10604 1292 14020
intro 14021
gen 14022
mp 116 1292 14023
intro 14024
dne 14025
mp 1599 1292 14026
intro 14027
gen 14028
mp 116 1292 14029
intro 14030
dne 14031
intro 14032
intro 14033
gen 14034
gen 14035
gen 14036
mp 126 13961 14037
intro 14038
= 1517 1
spec 106 0 1292
= 1281 1
subst 14042 5 1 1292 1523
mp 14040 14041 14043
intro 14044
intro 14045
gen 14046
gen 14047
mp 111 14039 14048
intro 14049
= 8792 193
spec 100 51 1292
subst 1121 193 341 8811 2246
subst 8796 341 193 14053 8794
mp 14051 14052 14054
intro 14055
gen 14056
mp 103 14050 14057
intro 14058
spec 95 1 1292
spec 3 1 1292
mp 3 14060 14061
intro 14062
gen 14063
mp 98 14059 14064
intro 14065
= 8797 1
spec 90 0 1292
mp 14067 14068 8801
intro 14069
gen 14070
mp 93 14066 14071
intro 14072
* 69 193
* 5 193
* 17 14075
= 14074 14076
imp 84 14077
all 14078
* 59 0
* 1 0
* 5 14081
= 14080 14082
ind 84
* 69 0
= 14085 1
* 5 0
* 17 0
= 14088 70
= 1 14087
mul0 1
law 14091
refl 14081
law 14093
subst 14090 14081 0 14092 14094
refl 14087
law 14096
subst 14089 0 14081 14095 14097
= 1 14088
mul0 5
law 14100
subst 14099 14087 0 14101 14097
subst 10312 14087 14082 14098 14102
mul0 59
law 14104
subst 14086 0 14082 14103 14105
mp 14083 14084 14106
* 727 6
= 14108 1
+ 82 69
* 727 5
+ 14111 727
= 14112 1
+ 83 69
+ 9472 727
= 14115 1
+ 59 5
* 17 14117
+ 69 17
* 112 14119
= 14120 671
* 17 6
= 1 14122
mulS 5 1
law 14124
refl 14075
law 14126
subst 14123 14075 14117 14125 14127
refl 14118
law 14129
subst 14121 14117 14075 14128 14130
= 1 14120
+ 69 1
* 112 14133
+ 9472 671
= 14134 14135
spec 7031 59 7032
spec 14136 5 14137
subst 14132 14118 14114 14138 14130
subst 14116 14118 14076 14131 14139
= 14112 8553
refl 14110
law 14142
subst 14141 82 83 1292 14143
subst 14113 14114 14076 14140 14144
mulS 69 1
law 14146
subst 14109 14110 14076 14145 14147
intro 14148
gen 14149
mp 14079 14107 14150
gen 14151
gen 14152
mp 87 14073 14153
intro 14154
* 1185 5
= 14156 1
* 1 18
* 5 1185
= 14159 1
+ 8156 64
+ 6810 6834
= 14162 1
+ 70 64
+ 148 6834
+ 148 1
= 14165 14166
spec 66 1 1292
spec 65 5 14168
refl 14164
law 14170
subst 14167 64 59 14169 14171
+ 1 6834
= 14162 14173
spec 65 17 14168
refl 14161
law 14176
subst 14174 8156 70 14175 14177
subst 14163 14164 77 14172 14178
* 5 113
+ 6810 59
= 14180 14181
spec 73 17 6240
spec 14182 5 14183
subst 14160 14161 77 14179 14184
* 1185 1
* 1 1185
= 14186 14187
spec 66 18 1292
spec 14188 1 14189
subst 14157 14158 77 14185 14190
gen 14191
gen 14192
gen 14193
mp 81 14155 14194
intro 14195
* 17 13290
* 17 193
+ 69 14198
= 14197 14199
imp 72 14200
all 14201
* 5 8797
+ 59 14087
= 14203 14204
ind 72
* 17 1517
= 14207 1
= 69 1
+ 59 0
+ 69 0
= 14211 14133
refl 14210
law 14213
subst 14212 0 14087 14102 14214
= 1 14211
add0 59
law 14217
subst 14216 14210 59 14218 14214
subst 14209 14210 14204 14215 14219
= 14207 70
refl 14203
law 14222
subst 14221 8797 1 8801 14223
subst 14208 59 14204 14220 14224
mp 14205 14206 14225
* 112 13304
= 14227 1
* 17 9
s 18
* 112 14230
= 14231 1
+ 68 17
* 112 18
+ 14234 112
= 14235 1
+ 71 17
+ 727 148
+ 14238 112
= 14239 1
+ 70 17
+ 69 14241
+ 148 112
+ 727 14243
+ 727 1
= 14244 14245
* 112 6
= 1 14247
mulS 17 1
law 14249
refl 14198
law 14251
subst 14248 14198 14241 14250 14252
refl 14242
law 14254
subst 14246 14241 14198 14253 14255
+ 14238 1
+ 727 14166
= 14257 14258
+ 6805 5
+ 14260 1
+ 6805 8
= 14261 14262
all 14263
spec 23 69 1292
spec 14264 70 14265
spec 14259 17 14266
subst 14240 14242 14199 14256 14267
= 14235 2053
refl 14233
law 14270
subst 14269 68 71 1292 14271
subst 14236 14237 14199 14268 14272
mulS 17 8
law 14274
subst 14232 14233 14199 14273 14275
= 14227 671
addS 5 1
law 14278
refl 14197
law 14280
subst 14277 13290 9 14279 14281
subst 14228 14229 14199 14276 14282
intro 14283
gen 14284
mp 14202 14226 14285
gen 14286
gen 14287
mp 75 14196 14288
intro 14289
= 14075 11935
imp 65 14291
all 14292
= 14081 48
ind 65
= 14087 1
* 0 5
= 1 14297
spec 49 1 1292
refl 48
law 14300
subst 14298 48 0 14299 14301
subst 14296 0 48 14302 14092
mp 14294 14295 14303
= 14122 1
= 14119 1
+ 64 5
* 6 17
= 1 14308
spec 62 1 1292
spec 61 5 14310
refl 11935
law 14312
subst 14309 11935 14307 14311 14313
= 14119 42
refl 14117
law 14316
subst 14315 59 64 1292 14317
subst 14306 14307 11935 14314 14318
subst 14305 14117 11935 14319 14125
intro 14320
gen 14321
mp 14293 14304 14322
gen 14323
mp 67 14290 14324
intro 14325
* 6 193
+ 14075 193
= 14327 14328
imp 61 14329
all 14330
+ 14081 0
= 12076 14332
ind 61
= 12080 1
+ 14087 0
= 1 14336
add0 14081
law 14338
refl 14332
law 14340
subst 14337 14332 14081 14339 14341
subst 10312 14081 14332 14342 14095
subst 14335 0 14332 14343 12084
mp 14333 14334 14344
* 168 6
= 14346 1
+ 9022 168
= 14348 1
+ 60 6
+ 69 5
+ 14351 168
= 14352 1
+ 60 5
s 14354
+ 14351 17
s 14356
= 14357 1
+ 14117 1
s 14359
+ 14119 5
s 14361
= 14362 1
+ 14117 193
+ 14119 6
= 14365 13292
refl 14364
law 14367
subst 14366 14117 14075 14128 14368
= 1 14365
addS 14117 1
law 14371
subst 14370 14364 14360 14372 14368
subst 14363 14364 14328 14369 14373
= 14357 193
+ 14351 1
+ 14133 5
= 14376 14377
+ 809 1
+ 14245 5
= 14379 14380
all 14381
spec 29 59 1292
spec 14382 1 14383
spec 14378 5 14384
refl 14355
law 14386
subst 14375 14354 14359 14385 14387
subst 14358 14360 14328 14374 14388
addS 60 5
law 14390
subst 14353 14355 14328 14389 14391
= 14348 13296
subst 14393 58 60 1292 12204
subst 14349 14350 14328 14392 14394
mulS 6 1
law 14396
subst 14347 12202 14328 14395 14397
intro 14398
gen 14399
mp 14331 14345 14400
gen 14401
mp 63 14326 14402
intro 14403
* 51 193
= 14405 193
imp 56 14406
all 14407
= 10841 0
ind 56
mp 14409 14410 10921
* 51 6
= 14412 1
+ 55 51
+ 342 51
= 14415 1
+ 55 0
s 14417
+ 342 0
s 14419
= 14420 1
s 55
= 343 193
refl 14422
law 14424
subst 14423 55 1 1292 14425
= 14420 193
add0 55
law 14428
refl 14418
law 14430
subst 14427 14417 55 14429 14431
subst 14421 14422 193 14426 14432
addS 55 0
law 14434
subst 14416 14418 193 14433 14435
mulS 51 1
law 14437
subst 14413 14414 193 14436 14438
intro 14439
gen 14440
mp 14408 14411 14441
mp 57 14404 14442
intro 14443
= 6186 1
+ 14081 1
+ 14087 5
= 14447 1
= 14447 13
refl 14446
law 14450
subst 14449 14081 0 14092 14451
subst 14448 2 1 14061 14452
mulS 1 0
law 14454
subst 14445 14446 1 14453 14455
gen 14456
mp 54 14444 14457
intro 14458
* 0 193
= 14460 0
imp 49 14461
all 14462
* 0 0
= 14464 0
ind 49
mul0 0
law 14467
mp 14465 14466 14468
* 0 6
= 14470 1
+ 48 0
+ 14297 0
= 14473 1
add0 48
law 14475
subst 14474 48 0 1292 14476
mulS 0 1
law 14478
subst 14471 14472 0 14477 14479
intro 14480
gen 14481
mp 14463 14469 14482
mp 50 14459 14483
intro 14484
= 113 25
imp 14486 11195
= 128 8
= 127 5
imp 14488 14489
all 14490
spec 40 17 1292
spec 14491 5 14492
spec 14487 1 14493
= 135 1
= 13348 1
spec 14 5 8793
subst 14496 13 8 14497 1292
subst 14495 42 8 14498 13384
mp 36 14494 14499
intro 14500
gen 14501
gen 14502
gen 14503
mp 47 14485 14504
intro 14505
+ 17 193
= 14507 13290
imp 14508 37
imp 38 14509
all 14510
= 1517 8797
imp 14512 104
ind 38
subst 14042 8797 1 8801 1292
subst 1293 1517 1 14515 1526
intro 14516
mp 14513 14514 14517
= 13343 9
inj 25 8
law 14520
+ 112 6
= 14522 1
subst 14523 13290 9 14279 1292
= 1 14522
addS 17 1
law 14526
refl 14507
law 14528
subst 14525 14507 13343 14527 14529
subst 13346 14507 9 14524 14530
mp 14519 14521 14531
mp 36 1292 14532
intro 14533
intro 14534
gen 14535
mp 14511 14518 14536
gen 14537
gen 14538
mp 41 14506 14539
intro 14540
+ 112 18
= 14542 1
+ 1185 5
= 14544 1
+ 6144 1
+ 2283 1
= 14547 6880
spec 6092 17 6093
spec 14548 1 14549
= 14544 13
spec 2054 5 2055
refl 19
law 14553
subst 14551 18 6144 14552 14554
subst 14545 14546 31 14550 14555
= 1 14544
+ 1185 1
= 14558 6879
spec 1995 5 1996
spec 14559 1 14560
subst 14557 19 20 14561 14554
subst 14543 19 31 14556 14562
gen 14563
gen 14564
gen 14565
mp 35 14541 14566
intro 14567
+ 17 13
+ 135 17
= 1 14570
spec 1995 1 1996
spec 6091 5 14572
refl 26
law 14574
subst 14571 26 14569 14573 14575
= 14542 113
refl 20
law 14578
subst 14577 8 13 6395 14579
subst 14543 14569 26 14576 14580
subst 14545 20 26 14581 14561
gen 14582
gen 14583
gen 14584
mp 30 14568 14585
intro 14586
+ 18 193
+ 17 13290
= 14588 14589
imp 21 14590
all 14591
+ 8 0
+ 5 8797
= 14593 14594
ind 21
+ 18 0
= 14597 1
= 18 25
refl 8797
law 14600
subst 1518 8797 1 8801 14601
refl 8
law 14603
subst 14599 1 8797 14602 14604
add0 8
law 14606
subst 14598 8 14594 14605 14607
mp 14595 14596 14608
+ 1185 6
= 14610 1
s 19
s 14544
= 14613 1
s 20
s 14542
= 14616 1
+ 17 9
+ 112 14230
= 14619 113
= 1 13304
subst 14621 13290 9 14279 13316
refl 14618
law 14623
subst 14620 9 13290 14622 14624
= 1 14619
addS 17 8
law 14627
subst 14626 14618 14615 14628 14624
subst 14617 14618 14589 14625 14629
= 14613 193
refl 14612
law 14632
subst 14631 19 20 1292 14633
subst 14614 14615 14589 14630 14634
addS 18 1
law 14636
subst 14611 14612 14589 14635 14637
intro 14638
gen 14639
mp 14592 14609 14640
gen 14641
gen 14642
mp 24 14587 14643
intro 14644
= 13290 8743
imp 14 14646
all 14647
= 8797 2
ind 14
+ 0 5
= 1 14651
refl 2
law 14653
subst 14652 2 1 14061 14654
subst 14040 1 2 14655 8801
mp 14649 14650 14656
= 14230 1
s 13
= 1 8746
spec 11 1 1292
spec 10 5 14661
subst 14660 8743 14659 14662 8813
= 14230 193
refl 9
law 14665
subst 14664 8 13 1292 14666
subst 14658 14659 8743 14663 14667
subst 13305 9 8743 14668 14279
intro 14669
gen 14670
mp 14648 14657 14671
gen 14672
mp 16 14645 14673
intro 14674
+ 6 193
s 13290
= 14676 14677
imp 10 14678
all 14679
+ 193 0
= 14681 8798
ind 10
+ 6 0
= 14684 1
subst 13245 1 8797 14602 2246
add0 193
law 14687
subst 14685 193 8798 14686 14688
mp 14682 14683 14689
+ 168 6
= 14691 1
s 7
s 8749
= 14694 1
s 9
s 14230
= 14697 193
refl 14696
law 14699
subst 14698 9 13290 14622 14700
= 14694 193
refl 14693
law 14703
subst 14702 7 9 1292 14704
subst 14695 14696 14677 14701 14705
addS 6 1
law 14707
subst 14692 14693 14677 14706 14708
intro 14709
gen 14710
mp 14680 14690 14711
gen 14712
mp 12 14675 14713
intro 14714
+ 0 193
= 14716 193
imp 3 14717
all 14718
= 10938 0
ind 3
mp 14720 14721 10940
+ 0 6
= 14723 1
s 2
s 14651
= 14726 193
refl 14725
law 14728
subst 14727 2 1 1292 14729
addS 0 1
law 14731
subst 14724 14725 193 14730 14732
intro 14733
gen 14734
mp 14719 14722 14735
mp 4 14715 14736"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 3 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n1 + n3)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n1 + n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n1 + n3)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((n2 + n5) = n4) → False)) → False) → (((∀ n5 : Nat, (((n4 + n5) = (n2 + n3)) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n1 + n3))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n1 + n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n1 + n3)) * n6))) + n4)))))))) → ((∃ n5 : Nat, ((n2 + n5) = n4)) ∧ (∃ n5 : Nat, ((n4 + n5) = (n2 + n3))))))))))) :=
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
