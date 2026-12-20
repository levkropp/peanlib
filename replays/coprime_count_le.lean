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
+ 4 2
= 132 12
imp 133 8
all 134
imp 135 8
imp 131 136
all 137
all 138
all 139"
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
= 25 17
imp 1200 89
all 1201
imp 1202 89
imp 108 108
imp 1203 1204
hyp
spec 125 1 1206
spec 124 1 1207
spec 1205 5 1208
= 1 1
spec 110 1 1206
spec 109 1 1211
refl 1
law 1213
mp 1210 1212 1214
mp 92 1209 1215
+ 0 17
+ 1217 1
= 1218 17
imp 1219 89
all 1220
imp 1221 89
= 8 1217
imp 1223 89
all 1224
imp 1225 89
+ 0 112
= 25 1227
imp 1228 89
all 1229
imp 1230 89
+ 1227 1
= 1232 5
imp 1233 89
all 1234
imp 1235 89
imp 1236 108
imp 1231 1237
+ 0 5
spec 124 1239 1207
spec 1238 5 1240
imp 1226 89
imp 97 1242
+ 0 470
= 169 1244
imp 1245 89
all 1246
imp 1247 89
imp 1248 489
all 1249
all 1250
+ 0 127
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
+ 0 361
= 169 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 538
all 1286
all 1287
+ 0 225
s 1289
* 1290 5
s 1291
= 414 1292
imp 1293 89
all 1294
imp 1295 89
* 1 1292
+ 1297 112
= 17 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 1296 1303
imp 1304 89
imp 1305 89
imp 1288 1306
imp 1307 89
imp 1308 89
imp 356 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
= 8 1227
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
imp 97 1322
imp 1323 89
imp 1317 1324
imp 1248 1152
all 1326
all 1327
imp 1328 1269
imp 1329 89
imp 1330 89
imp 356 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
imp 1243 89
imp 1339 1340
all 1341
imp 360 489
all 1343
all 1344
imp 1345 642
imp 1346 89
imp 1347 89
imp 356 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 360 538
all 1357
all 1358
imp 1359 427
imp 1360 89
imp 1361 89
imp 356 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
v n11
= 59 1371
imp 1372 89
all 1373
imp 1374 89
imp 1375 371
all 1376
imp 1377 391
imp 1377 89
imp 1379 405
imp 1380 89
imp 1378 1381
imp 1382 89
imp 292 1383
imp 1248 1384
all 1385
all 1386
imp 1387 1269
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
imp 1398 1192
all 1399
all 1400
imp 1370 1401
imp 953 1152
all 1403
all 1404
imp 1405 1029
imp 1406 89
imp 1407 89
imp 356 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
v n12
= 59 1417
imp 1418 89
all 1419
imp 1420 89
imp 1421 371
all 1422
imp 1423 391
imp 1423 89
imp 1425 405
imp 1426 89
imp 1424 1427
imp 1428 89
imp 292 1429
imp 1138 1430
all 1431
all 1432
imp 1433 1173
imp 1434 89
imp 1435 89
imp 356 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 1192
all 1445
all 1446
imp 1416 1447
all 1448
spec 1198 17 1206
spec 1449 0 1450
spec 1402 0 1451
spec 653 17 1206
mp 1356 1452 1453
spec 1342 5 1454
spec 1325 1 1455
imp 858 538
all 1457
all 1458
* 246 5
s 1460
= 224 1461
imp 1462 89
all 1463
imp 1464 89
* 1 1461
+ 1466 127
= 17 1467
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
imp 1465 1472
imp 1473 89
imp 1474 89
imp 1459 1475
imp 1476 89
imp 1477 89
imp 356 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
= 1 1217
spec 3 5 1206
refl 1239
law 1489
subst 1487 1239 5 1488 1490
subst 1486 5 1239 1491 1206
mp 1280 1456 1492
mp 1226 1206 1206
intro 1494
intro 1495
mp 1243 1493 1496
intro 1497
dne 1498
mp 1226 1241 1499
= 1239 5
= 1217 1
imp 1502 1236
spec 110 1239 1206
spec 1503 5 1504
mp 1501 1505 1488
mp 1222 1500 1506
mp 204 1216 1507
intro 1508
gen 1509
gen 1510
gen 1511
intro 1512
+ 476 471
= 169 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 1152
all 1519
all 1520
+ 470 223
s 1522
* 1523 5
s 1524
= 414 1525
imp 1526 89
all 1527
imp 1528 89
* 1 1525
+ 1530 112
= 17 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 1529 1536
imp 1537 89
imp 1538 89
imp 1521 1539
imp 1540 89
imp 1541 89
imp 356 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
+ 112 168
= 8 1551
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 121 1556
imp 1557 89
imp 1550 1558
all 1559
imp 1194 1560
all 1561
+ 361 0
= 169 1563
imp 1564 89
all 1565
imp 1566 89
imp 1567 538
all 1568
all 1569
+ 225 0
s 1571
* 1572 5
s 1573
= 414 1574
imp 1575 89
all 1576
imp 1577 89
* 1 1574
+ 1579 112
= 17 1580
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
imp 1578 1585
imp 1586 89
imp 1587 89
imp 1570 1588
imp 1589 89
imp 1590 89
imp 356 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
+ 17 0
= 8 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 108 1605
imp 1606 89
imp 1599 1607
all 1608
ind 1194
= 17 1
imp 1611 121
spec 110 5 1206
spec 1612 1 1613
= 169 476
imp 1615 89
all 1616
imp 1617 89
imp 1618 1152
all 1619
all 1620
+ 226 1
* 471 5
s 1623
= 1622 1624
imp 1625 89
all 1626
imp 1627 89
* 1 1624
+ 1629 225
= 17 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
imp 1628 1635
imp 1636 89
imp 1637 89
imp 1621 1638
imp 1639 89
imp 1640 89
imp 356 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
= 414 1624
imp 1650 89
all 1651
imp 1652 89
+ 1629 112
= 17 1654
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 1653 1659
imp 1660 89
imp 1661 89
imp 1621 1662
imp 1663 89
imp 1664 89
imp 356 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 1611
imp 1649 1674
= 169 525
imp 1676 89
all 1677
imp 1678 89
imp 1679 1384
all 1680
all 1681
* 1085 5
s 1683
= 224 1684
imp 1685 89
all 1686
imp 1687 89
* 1 1684
+ 1689 127
= 17 1690
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
imp 1688 1695
imp 1696 89
imp 1697 89
imp 1682 1698
imp 1699 89
imp 1700 89
imp 356 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
= 414 1684
imp 1710 89
all 1711
imp 1712 89
+ 1689 112
= 17 1714
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 1713 1719
imp 1720 89
imp 1721 89
imp 1682 1722
imp 1723 89
imp 1724 89
imp 356 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 104
imp 1709 1734
all 1735
imp 524 1430
all 1737
all 1738
imp 1739 608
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
imp 1739 557
imp 1751 89
imp 1752 89
imp 356 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 104
imp 1750 1762
all 1763
all 1764
spec 624 112 1206
spec 1765 17 1766
spec 1736 5 1767
spec 1675 1 1768
mp 619 1769 1206
imp 858 1152
all 1771
all 1772
imp 1773 1475
imp 1774 89
imp 1775 89
imp 356 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
add0 17
law 1785
subst 1784 1600 17 1786 1206
mp 568 1770 1787
mp 104 1614 1788
mp 108 1206 1789
+ 5 0
= 1 1791
spec 109 1791 1211
= 1 1600
add0 5
law 1795
refl 1791
law 1797
subst 1794 1791 5 1796 1798
= 1 17
refl 5
law 1801
subst 1800 5 1 1788 1802
subst 104 5 1791 1799 1803
mp 1792 1793 1804
mp 1604 1790 1805
intro 1806
intro 1807
gen 1808
mp 1609 1610 1809
+ 525 361
= 169 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 1384
all 1816
all 1817
+ 361 225
s 1819
* 1820 5
s 1821
= 414 1822
imp 1823 89
all 1824
imp 1825 89
* 1 1822
+ 1827 112
= 17 1828
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
imp 1826 1833
imp 1834 89
imp 1835 89
imp 1818 1836
imp 1837 89
imp 1838 89
imp 356 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 953 1430
all 1850
all 1851
imp 1852 1029
imp 1853 89
imp 1854 89
imp 356 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
spec 1083 127 1206
spec 1866 135 1867
= 128 17
imp 1869 89
all 1870
imp 1871 89
+ 127 246
= 25 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1872 1878
imp 1879 89
+ 127 112
= 8 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 906 1886
imp 1887 89
= 59 1156
imp 1889 89
all 1890
imp 1891 89
imp 1892 370
imp 365 1893
all 1894
imp 1895 89
+ 225 1
= 1897 5
imp 1898 89
all 1899
imp 1900 89
+ 225 223
= 8 1902
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
imp 1901 1907
imp 1908 89
imp 1895 194
imp 1896 104
imp 1911 89
imp 1910 1912
s 1811
= 169 1914
imp 1915 89
all 1916
imp 1917 89
imp 1918 1384
all 1919
all 1920
s 1820
* 1922 5
s 1923
= 224 1924
imp 1925 89
all 1926
imp 1927 89
* 1 1924
+ 1929 127
= 17 1930
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
imp 1928 1935
imp 1936 89
imp 1937 89
imp 1921 1938
imp 1939 89
imp 1940 89
imp 356 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
+ 1139 476
= 169 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 1430
all 1955
all 1956
s 1134
* 1958 5
s 1959
= 224 1960
imp 1961 89
all 1962
imp 1963 89
* 1 1960
+ 1965 127
= 17 1966
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 1964 1971
imp 1972 89
imp 1973 89
imp 1957 1974
imp 1975 89
imp 1976 89
imp 356 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
s 1950
= 169 1986
imp 1987 89
all 1988
imp 1989 89
imp 1990 1430
all 1991
all 1992
s 1958
* 1994 5
s 1995
= 414 1996
imp 1997 89
all 1998
imp 1999 89
* 1 1996
+ 2001 112
= 17 2002
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 2000 2007
imp 2008 89
imp 2009 89
imp 1993 2010
imp 2011 89
imp 2012 89
imp 356 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
= 59 1819
imp 2022 89
all 2023
imp 2024 89
imp 2025 370
imp 480 2026
all 2027
imp 2028 1121
imp 2028 89
imp 2030 1123
imp 2031 89
imp 2029 2032
imp 2033 89
imp 2021 2034
imp 1985 2035
+ 1371 525
= 169 2037
imp 2038 89
all 2039
imp 2040 89
v n13
= 59 2042
imp 2043 89
all 2044
imp 2045 89
imp 2046 371
all 2047
imp 2048 391
imp 2048 89
imp 2050 405
imp 2051 89
imp 2049 2052
imp 2053 89
imp 292 2054
imp 2041 2055
all 2056
all 2057
* 1914 5
s 2059
= 224 2060
imp 2061 89
all 2062
imp 2063 89
* 1 2060
+ 2065 127
= 17 2066
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
imp 2064 2071
imp 2072 89
imp 2073 89
imp 2058 2074
imp 2075 89
imp 2076 89
imp 356 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
s 2037
= 169 2086
imp 2087 89
all 2088
imp 2089 89
imp 2090 2055
all 2091
all 2092
s 1914
* 2094 5
s 2095
= 414 2096
imp 2097 89
all 2098
imp 2099 89
* 1 2096
+ 2101 112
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
imp 356 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
= 59 1134
imp 2122 89
all 2123
imp 2124 89
imp 2125 370
imp 529 2126
all 2127
imp 2128 1121
imp 2128 89
imp 2130 1123
imp 2131 89
imp 2129 2132
imp 2133 89
imp 2121 2134
imp 2085 2135
all 2136
v n14
= 59 2138
imp 2139 89
all 2140
imp 2141 89
imp 2142 371
all 2143
imp 2144 391
imp 2144 89
imp 2146 405
imp 2147 89
imp 2145 2148
imp 2149 89
imp 292 2150
imp 524 2151
all 2152
all 2153
imp 2154 608
imp 2155 89
imp 2156 89
imp 356 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 1089 2151
all 2166
all 2167
imp 2168 1109
imp 2169 89
imp 2170 89
imp 356 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 1143 577
all 2180
imp 2181 1121
imp 2181 89
imp 2183 1123
imp 2184 89
imp 2182 2185
imp 2186 89
imp 2179 2187
imp 2165 2188
all 2189
all 2190
spec 1132 225 1206
spec 2191 133 2192
spec 2137 1 2193
spec 2036 5 2194
mp 1847 2195 1206
imp 858 1430
all 2197
all 2198
= 1622 1461
imp 2200 89
all 2201
imp 2202 89
+ 1466 225
= 17 2204
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 2203 2209
imp 2210 89
imp 2211 89
imp 2199 2212
imp 2213 89
imp 2214 89
imp 356 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
+ 127 168
s 133
+ 225 246
= 2226 1
+ 17 127
+ 51 2228
+ 225 112
s 2230
= 1 2231
= 2231 1
+ 2228 51
+ 112 225
+ 2235 51
= 2236 1
+ 51 127
+ 17 2238
+ 112 341
+ 51 113
= 2240 2241
+ 127 8
+ 5 128
= 2243 2244
all 2245
spec 34 17 1206
spec 2246 51 2247
spec 2242 127 2248
+ 127 51
+ 17 2250
+ 225 51
+ 112 2252
= 2253 113
+ 1 225
= 1897 2255
spec 15 127 1206
spec 2256 51 2257
refl 2251
law 2259
subst 2254 2250 2238 2258 2260
+ 2235 1
+ 112 1897
= 2262 2263
+ 127 5
+ 2265 1
= 2266 2243
all 2267
spec 23 17 1206
spec 2268 127 2269
spec 2264 51 2270
subst 2237 2251 2239 2261 2271
subst 2237 2239 2229 2249 2272
s 2228
= 1 2236
+ 2228 0
s 2276
+ 2235 0
s 2278
= 2279 193
add0 2228
law 2281
refl 2277
law 2283
subst 2280 2276 2228 2282 2284
addS 2228 0
law 2286
subst 2237 2277 2274 2285 2287
refl 2234
law 2289
subst 2275 2234 2274 2288 2290
= 2231 193
spec 2256 17 2257
refl 2225
law 2294
subst 2292 133 2228 2293 2295
subst 2233 2274 2234 2291 2296
subst 2233 2234 2229 2273 2297
subst 2232 2225 2229 2298 2295
+ 51 17
+ 127 2300
+ 51 112
+ 225 2302
= 2303 1
+ 51 133
+ 51 2230
= 2306 341
refl 2305
law 2308
subst 2307 133 2228 2293 2309
+ 225 341
+ 51 1897
= 2311 2312
+ 470 8
+ 470 1
+ 5 2315
= 2314 2316
all 2317
spec 34 127 1206
spec 2318 51 2319
spec 2313 17 2320
subst 2304 2305 2229 2310 2321
= 2226 1897
= 246 1
+ 17 51
+ 1 112
= 113 2326
spec 15 17 1206
spec 2327 51 2328
+ 112 51
= 1 2330
= 2330 1
s 1600
+ 112 0
s 2334
= 2335 193
refl 2333
law 2337
subst 2336 1600 17 1786 2338
addS 17 0
law 2340
subst 2332 2333 168 2339 2341
refl 2325
law 2343
subst 2331 2325 168 2342 2344
subst 2324 2325 2300 2329 2345
refl 2224
law 2347
subst 2323 168 2300 2346 2348
subst 2227 2301 2229 2322 2349
subst 2227 2229 2225 2299 2350
subst 2223 2224 2225 2351 1206
mp 1949 2196 2352
mp 1911 1206 1206
intro 2354
intro 2355
mp 1913 2353 2356
intro 2357
dne 2358
mp 1896 2359 1206
subst 1800 5 1 2360 1802
= 8 1873
imp 2362 89
all 2363
imp 2364 89
mp 906 1206 1206
+ 1881 1
= 2367 1873
imp 2368 89
all 2369
imp 2370 89
+ 225 127
= 25 2372
imp 2373 89
all 2374
imp 2375 89
+ 2372 1
= 2377 5
imp 2378 89
all 2379
imp 2380 89
imp 2381 108
imp 2376 2382
spec 124 1185 1207
spec 2383 1551 2384
mp 1885 2385 1206
= 113 246
imp 2387 89
all 2388
imp 2389 89
= 128 127
imp 2391 89
all 2392
imp 2393 89
= 1897 225
imp 2395 89
all 2396
imp 2397 89
= 2377 826
imp 2399 89
all 2400
imp 2401 89
imp 906 2402
imp 2398 2403
= 2315 470
imp 2405 89
all 2406
imp 2407 89
+ 470 17
+ 2409 1
+ 470 5
= 2410 2411
imp 2412 89
all 2413
imp 2414 89
imp 108 2415
imp 2408 2416
all 2417
+ 361 1
= 2419 112
imp 2420 89
all 2421
imp 2422 89
+ 361 17
+ 2424 1
= 2425 135
imp 2426 89
all 2427
imp 2428 89
imp 108 2429
imp 2423 2430
all 2431
all 2432
spec 144 112 1206
spec 2433 112 2434
spec 2418 17 2435
spec 2404 168 2436
spec 92 112 1206
mp 2394 2437 2438
spec 102 17 1206
mp 2390 2439 2440
mp 2371 2386 2441
mp 2365 2366 2442
intro 2443
subst 1909 1 5 2361 2444
mp 1880 1206 2445
intro 2446
mp 1910 1206 1206
intro 2448
intro 2449
mp 1913 2353 2450
intro 2451
dne 2452
mp 1895 2453 1206
subst 1800 5 193 2454 1802
= 7 1873
imp 2456 89
all 2457
imp 2458 89
= 128 6
imp 2460 89
all 2461
imp 2462 89
= 1897 17
imp 2464 89
all 2465
imp 2466 89
imp 108 1901
imp 2467 2468
= 2315 17
imp 2470 89
all 2471
imp 2472 89
= 2315 5
imp 2474 89
all 2475
imp 2476 89
imp 108 2477
imp 2473 2478
all 2479
spec 125 112 1206
spec 2480 1 2481
spec 2469 193 2482
mp 906 2483 1206
spec 102 1 1206
mp 102 2484 2485
mp 2463 1206 2486
= 7 6
imp 2488 89
all 2489
imp 2490 89
= 169 168
imp 2492 89
all 2493
imp 2494 89
imp 186 186
imp 2495 2496
= 414 17
imp 2498 89
all 2499
imp 2500 89
= 414 5
imp 2502 89
all 2503
imp 2504 89
imp 108 2505
imp 2501 2506
all 2507
spec 125 193 1206
spec 2508 193 2509
spec 2497 1551 2510
= 193 193
= 6 1
imp 2513 186
spec 110 193 1206
spec 2514 193 2515
refl 193
law 2517
mp 2512 2516 2518
mp 2491 2511 2519
s 1881
+ 2521 1
= 2522 1873
imp 2523 89
all 2524
imp 2525 89
= 7 2521
imp 2527 89
all 2528
imp 2529 89
s 2372
= 169 2531
imp 2532 89
all 2533
imp 2534 89
+ 2531 1
= 2536 5
imp 2537 89
all 2538
imp 2539 89
imp 2540 186
imp 2535 2541
s 1185
spec 2508 2543 2509
spec 2542 1551 2544
spec 175 1 1206
spec 174 1185 2546
mp 1885 2547 1206
mp 2530 2545 2548
= 2543 1551
= 2521 1
imp 2551 2540
spec 110 2543 1206
spec 2552 1551 2553
+ 17 112
+ 51 2555
= 1 1873
= 1873 1
+ 112 2300
+ 127 2302
= 2560 1
+ 51 1185
+ 51 1881
= 2563 341
+ 1 127
= 128 2565
spec 15 112 1206
spec 2566 17 2567
refl 2562
law 2569
subst 2564 1185 2555 2568 2570
+ 127 341
+ 51 128
= 2572 2573
+ 225 8
+ 5 1897
= 2575 2576
all 2577
spec 34 112 1206
spec 2578 51 2579
spec 2574 17 2580
subst 2561 2562 2556 2571 2581
= 1873 128
refl 1551
law 2584
subst 2583 168 2300 2346 2585
subst 2558 2559 2556 2582 2586
subst 2557 1551 2556 2587 2585
+ 2555 51
+ 112 127
+ 2590 51
= 2591 1
+ 17 2302
spec 2242 112 2248
+ 17 2330
+ 112 2250
= 2596 113
spec 2566 51 2567
refl 2595
law 2599
subst 2597 2330 2302 2598 2600
+ 2590 1
+ 112 128
= 2602 2603
spec 2268 112 2269
spec 2604 51 2605
subst 2592 2595 2593 2601 2606
subst 2592 2593 2556 2594 2607
s 2555
= 1 2591
+ 2555 0
s 2611
+ 2590 0
s 2613
= 2614 193
add0 2555
law 2616
refl 2612
law 2618
subst 2615 2611 2555 2617 2619
addS 2555 0
law 2621
subst 2592 2612 2609 2620 2622
refl 2589
law 2624
subst 2610 2589 2609 2623 2625
= 2521 193
refl 2543
law 2628
subst 2627 1185 2555 2568 2629
subst 2551 2609 2589 2626 2630
subst 2551 2589 2556 2608 2631
subst 2551 2556 1551 2588 2632
mp 2550 2554 2633
mp 2526 2549 2634
mp 2459 2520 2635
mp 2459 2487 2636
intro 2637
subst 1909 193 5 2455 2638
mp 1880 1206 2639
intro 2640
mp 1896 2447 2641
intro 2642
dne 2643
intro 2644
mp 1885 1206 1206
intro 2646
intro 2647
mp 1887 1206 2648
intro 2649
dne 2650
mp 1885 2645 2651
intro 2652
intro 2366
intro 2654
mp 1887 1206 2655
intro 2656
dne 2657
mp 906 2653 2658
intro 2659
= 414 1960
imp 2661 89
all 2662
imp 2663 89
+ 1965 112
= 17 2665
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 2664 2670
imp 2671 89
imp 2672 89
imp 1957 2673
imp 2674 89
imp 2675 89
imp 356 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
= 8 2372
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 1901 2689
imp 2690 89
imp 2684 2691
spec 2692 1 1206
mp 1847 2693 1206
mp 1888 2660 2694
mp 1880 1206 2695
intro 2696
gen 2697
mp 1849 1868 2698
intro 2699
dne 2700
intro 2701
gen 2702
intro 2703
gen 2704
mp 1562 1810 2705
intro 2706
gen 2707
gen 2708
gen 2709
mp 1199 1513 2710
intro 2711
+ 493 1
= 2713 1095
imp 2714 89
all 2715
imp 2716 89
+ 1100 223
= 17 2718
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
imp 2717 2723
imp 2724 89
imp 2725 89
imp 1092 2726
imp 2727 89
imp 2728 89
imp 356 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
s 476
= 169 2738
imp 2739 89
all 2740
imp 2741 89
imp 2742 1152
all 2743
all 2744
s 471
* 2746 5
s 2747
= 224 2748
imp 2749 89
all 2750
imp 2751 89
* 1 2748
+ 2753 127
= 17 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 2752 2759
imp 2760 89
imp 2761 89
imp 2745 2762
imp 2763 89
imp 2764 89
imp 356 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
= 414 2748
imp 2774 89
all 2775
imp 2776 89
+ 2753 112
= 17 2778
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 2777 2783
imp 2784 89
imp 2785 89
imp 2745 2786
imp 2787 89
imp 2788 89
imp 356 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 104
imp 2773 2798
s 525
= 169 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 1384
all 2805
all 2806
s 1085
* 2808 5
s 2809
= 224 2810
imp 2811 89
all 2812
imp 2813 89
* 1 2810
+ 2815 127
= 17 2816
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
imp 2814 2821
imp 2822 89
imp 2823 89
imp 2807 2824
imp 2825 89
imp 2826 89
imp 356 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
= 414 2810
imp 2836 89
all 2837
imp 2838 89
+ 2815 112
= 17 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 2839 2845
imp 2846 89
imp 2847 89
imp 2807 2848
imp 2849 89
imp 2850 89
imp 356 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 104
imp 2835 2860
all 2861
spec 1765 168 1766
spec 2862 1 2863
spec 2799 6 2864
mp 1120 2865 1206
imp 572 370
imp 629 2867
all 2868
= 1050 2748
imp 2870 89
all 2871
imp 2872 89
+ 2753 246
= 17 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2873 2879
imp 2880 89
imp 2881 89
imp 2745 2882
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
imp 2869 2893
imp 1673 2894
imp 953 1384
all 2896
all 2897
imp 2898 1029
imp 2899 89
imp 2900 89
imp 356 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 475 1384
all 2910
all 2911
imp 2912 1063
imp 2913 89
imp 2914 89
imp 356 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 373 2923
imp 2909 2924
all 2925
spec 1078 112 1206
spec 2926 17 2927
spec 2895 5 2928
mp 619 2929 1206
mp 579 2930 1206
mp 2737 2866 2931
intro 2932
mp 1122 1206 2933
= 224 1095
imp 2935 89
all 2936
imp 2937 89
+ 1100 127
= 17 2939
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
imp 2938 2944
imp 2945 89
imp 2946 89
imp 1092 2947
imp 2948 89
imp 2949 89
imp 356 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
spec 2799 5 2864
mp 1120 2959 1206
imp 2869 89
imp 2961 2797
imp 1673 2962
imp 2912 509
imp 2964 89
imp 2965 89
imp 356 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 393 2974
imp 2909 2975
all 2976
spec 1047 112 1206
spec 2977 17 2978
spec 2963 5 2979
mp 619 2980 1206
mp 581 2981 1206
mp 2958 2960 2982
intro 2983
mp 1124 2934 2984
intro 2985
intro 2986
intro 2987
gen 2988
gen 2989
gen 2990
gen 2991
mp 1133 2712 2992
intro 2993
imp 520 89
all 2995
imp 2996 89
imp 1082 2997
all 2998
imp 438 89
all 3000
imp 3001 89
ind 1082
spec 3000 0 1206
spec 653 1 1206
mp 653 3004 3005
intro 3006
mp 3002 3003 3007
imp 1120 89
all 3009
imp 3010 89
spec 3009 1 1206
imp 581 1120
imp 568 3013
imp 475 1152
all 3015
all 3016
imp 3017 509
imp 3018 89
imp 3019 89
imp 356 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 633 3028
imp 1416 3029
all 3030
spec 1047 17 1206
spec 3031 5 3032
spec 3014 1 3033
mp 1040 3034 1206
mp 1043 3035 1206
mp 520 3012 3036
intro 3037
mp 3011 1206 3038
intro 3039
spec 3009 193 1206
= 1050 1095
imp 3042 89
all 3043
imp 3044 89
+ 1100 246
= 17 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 3045 3051
imp 3052 89
imp 3053 89
imp 1092 3054
imp 3055 89
imp 3056 89
imp 356 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 579 3065
imp 568 3066
imp 3017 1063
imp 3068 89
imp 3069 89
imp 356 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 631 3078
imp 1416 3079
all 3080
spec 1078 17 1206
spec 3081 5 3082
spec 3067 1 3083
mp 1040 3084 1206
mp 1042 3085 1206
mp 1074 3041 3086
intro 3087
mp 3011 1206 3088
intro 3089
mp 1043 3040 3090
intro 3091
dne 3092
mp 3011 1206 3093
intro 3094
gen 3095
mp 1081 1206 3096
intro 3097
dne 3098
intro 3099
gen 3100
mp 2999 3008 3101
gen 3102
mp 1084 2994 3103
intro 3104
+ 1093 1
= 3106 2748
imp 3107 89
all 3108
imp 3109 89
+ 2753 226
= 17 3111
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
imp 3110 3116
imp 3117 89
imp 3118 89
imp 2745 3119
imp 3120 89
imp 3121 89
imp 356 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
= 7 751
imp 3131 89
all 3132
imp 3133 89
* 1 751
+ 3135 5
= 470 3136
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
imp 3134 3141
imp 3142 89
imp 3143 292
imp 2742 3144
all 3145
all 3146
imp 3147 89
imp 3118 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 873 292
imp 2804 3156
all 3157
all 3158
imp 3159 89
imp 2847 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
= 525 961
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 959 3173
imp 3174 89
imp 3175 292
imp 953 3176
all 3177
all 3178
imp 3179 89
imp 949 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
all 3188
all 3189
spec 984 5 1206
spec 3190 1 3191
spec 982 246 3192
spec 3168 168 3193
+ 2746 1
= 3195 2810
imp 3196 89
all 3197
imp 3198 89
+ 2815 471
= 17 3200
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
imp 3199 3205
imp 3206 89
imp 3207 89
imp 2807 3208
imp 3209 89
imp 3210 89
imp 356 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
s 1139
= 169 3220
imp 3221 89
all 3222
imp 3223 89
imp 3224 1430
all 3225
all 3226
+ 2808 1
s 2738
* 3229 5
s 3230
= 3228 3231
imp 3232 89
all 3233
imp 3234 89
* 1 3231
+ 3236 1085
= 17 3237
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
imp 3235 3242
imp 3243 89
imp 3244 89
imp 3227 3245
imp 3246 89
imp 3247 89
imp 356 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 365 370
imp 480 3257
all 3258
imp 3259 3118
imp 3259 89
= 1622 2748
imp 3262 89
all 3263
imp 3264 89
+ 2753 225
= 17 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3265 3271
imp 3272 89
imp 3261 3273
imp 3274 89
imp 3260 3275
imp 3276 89
= 112 349
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 347 3282
imp 3283 89
= 225 285
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
imp 283 3289
imp 3290 89
= 225 384
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 382 3296
imp 3297 89
imp 1377 3298
= 225 398
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 397 3304
imp 3305 89
imp 1379 3306
imp 3307 89
imp 3299 3308
imp 3309 89
imp 3291 3310
imp 2804 3311
all 3312
all 3313
= 112 3200
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 3199 3319
imp 3320 89
imp 3321 89
imp 3314 3322
imp 3323 89
imp 3324 89
imp 3284 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
spec 3254 5 1206
spec 3328 1 1206
* 51 112
s 3333
= 341 3334
imp 3335 89
all 3336
imp 3337 89
* 1 3334
+ 3339 0
= 127 3340
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 3338 3345
imp 3346 89
= 341 471
imp 3348 89
all 3349
imp 3350 89
= 341 1085
imp 3352 89
all 3353
imp 3354 89
* 51 127
s 3356
= 7 3357
imp 3358 89
all 3359
imp 3360 89
* 1 3357
+ 3362 5
= 225 3363
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
imp 3361 3368
imp 3369 89
* 51 17
s 3371
= 7 3372
imp 3373 89
all 3374
imp 3375 89
* 1 3372
+ 3377 5
= 112 3378
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 3376 3383
imp 3384 89
imp 3370 3385
imp 3355 3386
spec 3146 0 1206
spec 3387 0 3388
spec 445 225 1206
mp 3351 3389 3390
mp 3347 3391 1206
mp 356 1206 3392
= 5 361
imp 3394 89
* 376 225
s 3396
= 375 3397
imp 3398 89
all 3399
imp 3400 89
* 1 3397
+ 3402 6
= 470 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 3401 3408
imp 3409 89
+ 376 1
= 3411 2738
imp 3412 89
all 3413
imp 3414 89
= 1050 2800
imp 3416 89
all 3417
imp 3418 89
* 1049 470
s 3420
= 7 3421
imp 3422 89
all 3423
imp 3424 89
* 1 3421
+ 3426 5
= 361 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 3425 3432
imp 3433 89
* 1049 127
s 3435
= 7 3436
imp 3437 89
all 3438
imp 3439 89
* 1 3436
+ 3441 5
= 225 3442
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 3440 3447
imp 3448 89
imp 3434 3449
imp 3419 3450
imp 968 3143
imp 3224 3452
all 3453
spec 3454 6 1206
spec 3451 193 3455
= 1050 6
imp 3457 89
all 3458
imp 3459 89
imp 2505 3460
spec 175 6 1206
spec 3461 361 3462
mp 1618 3463 1206
mp 3415 3456 3464
imp 1145 3410
= 7 3397
imp 3467 89
all 3468
imp 3469 89
+ 3402 5
= 470 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 3470 3476
imp 3477 89
imp 1147 3478
imp 3479 89
imp 3466 3480
= 414 525
imp 3482 89
all 3483
imp 3484 89
* 246 470
s 3486
= 7 3487
imp 3488 89
all 3489
imp 3490 89
* 1 3487
+ 3492 5
= 361 3493
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
imp 3491 3498
imp 3499 89
imp 1375 577
all 3501
= 375 3421
imp 3503 89
all 3504
imp 3505 89
+ 3426 6
= 361 3507
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
imp 3506 3512
imp 3513 89
imp 3502 3514
imp 3502 89
imp 3516 3434
imp 3517 89
imp 3515 3518
imp 3519 89
imp 3500 3520
imp 3485 3521
= 169 1139
imp 3523 89
all 3524
imp 3525 89
* 376 361
s 3527
= 375 3528
imp 3529 89
all 3530
imp 3531 89
* 1 3528
+ 3533 6
= 476 3534
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 3532 3539
imp 3540 89
imp 1423 3541
= 7 3528
imp 3543 89
all 3544
imp 3545 89
+ 3533 5
= 476 3547
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
imp 3546 3552
imp 3553 89
imp 1425 3554
imp 3555 89
imp 3542 3556
imp 3557 89
imp 968 3558
imp 3526 3559
all 3560
spec 3561 5 1206
spec 3522 1 3562
mp 1618 3563 1206
all 3454
s 1371
= 169 3566
imp 3567 89
all 3568
imp 3569 89
imp 3570 1001
all 3571
all 3572
= 414 2800
imp 3574 89
all 3575
imp 3576 89
imp 333 3500
imp 3577 3578
imp 3573 3579
s 1417
= 169 3581
imp 3582 89
all 3583
imp 3584 89
* 168 525
s 3586
= 7 3587
imp 3588 89
all 3589
imp 3590 89
* 1 3587
+ 3592 5
= 1139 3593
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
imp 3591 3598
imp 3599 89
imp 3600 968
imp 3585 3601
all 3602
all 3603
imp 3143 968
imp 3224 3605
imp 3604 3606
all 3607
* 168 1139
s 3609
= 7 3610
imp 3611 89
all 3612
imp 3613 89
* 1 3610
+ 3615 5
= 1371 3616
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
imp 3614 3621
imp 3622 89
imp 3623 1000
imp 858 3624
all 3625
all 3626
imp 873 1000
imp 1008 3628
imp 3627 3629
all 3630
all 3631
* 168 1371
s 3633
= 7 3634
imp 3635 89
all 3636
imp 3637 89
* 1 3634
+ 3639 5
= 1417 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 3638 3645
imp 3646 89
= 1139 866
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
imp 864 3652
imp 3653 89
imp 3647 3654
imp 858 3655
all 3656
all 3657
= 476 914
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
imp 912 3663
imp 3664 89
imp 3665 3600
imp 1008 3666
imp 3658 3667
all 3668
all 3669
all 3670
* 168 1417
s 3672
= 7 3673
imp 3674 89
all 3675
imp 3676 89
* 1 3673
+ 3678 5
= 2042 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 3677 3684
imp 3685 89
imp 3686 873
imp 858 3687
all 3688
all 3689
imp 1015 3623
imp 1008 3691
imp 3690 3692
all 3693
all 3694
all 3695
all 3696
= 2138 993
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
imp 991 3702
imp 3703 89
imp 3704 873
imp 858 3705
all 3706
all 3707
= 1417 866
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 864 3713
imp 3714 89
imp 1015 3715
imp 1008 3716
imp 3708 3717
all 3718
all 3719
all 3720
all 3721
all 3722
spec 1024 225 1206
spec 3723 127 3724
spec 3697 112 3725
spec 3671 17 3726
spec 3632 1085 3727
spec 3608 5 3728
spec 3580 1 3729
mp 3565 3730 1206
mp 2742 3731 1206
mp 292 3732 1206
mp 3143 3564 3733
mp 3466 1206 1206
intro 3735
intro 3736
mp 3481 3734 3737
intro 3738
dne 3739
mp 1145 3740 1206
mp 3410 3465 3741
intro 3742
mp 1146 1206 3743
spec 3451 1 3455
mp 3415 3745 3464
mp 3479 1206 1206
intro 3747
intro 3748
mp 3481 3734 3749
intro 3750
dne 3751
mp 1147 3752 1206
mp 3478 3746 3753
intro 3754
mp 1148 3744 3755
intro 3756
intro 3757
= 25 476
imp 3759 89
all 3760
imp 3761 89
imp 1611 89
imp 3763 2505
imp 121 3764
spec 210 5 1206
spec 3765 361 3766
= 414 6
imp 3768 89
all 3769
imp 3770 89
imp 3771 121
spec 685 5 1206
spec 3772 361 3773
mp 2742 3774 1206
mp 3762 3767 3775
mp 3395 3776 1206
mp 1618 3758 3777
mp 1151 1206 3778
intro 3779
imp 701 370
imp 1375 3781
all 3782
* 374 127
s 3784
= 3411 3785
imp 3786 89
all 3787
imp 3788 89
* 1 3785
+ 3790 168
= 225 3791
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
imp 3789 3796
imp 3797 89
imp 3783 3798
imp 3783 89
= 169 3785
imp 3801 89
all 3802
imp 3803 89
+ 3790 17
= 225 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3804 3810
imp 3811 89
imp 3800 3812
imp 3813 89
imp 3799 3814
imp 3815 89
subst 1800 5 361 1206 1802
imp 1143 370
imp 1375 3818
all 3819
s 2800
* 3821 127
s 3822
= 375 3823
imp 3824 89
all 3825
imp 3826 89
* 1 3823
+ 3828 6
= 225 3829
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
imp 3827 3834
imp 3835 89
imp 3820 3836
imp 3820 89
= 7 3823
imp 3839 89
all 3840
imp 3841 89
+ 3828 5
= 225 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
imp 3842 3848
imp 3849 89
imp 3838 3850
imp 3851 89
imp 3837 3852
imp 3853 89
* 2738 112
s 3855
= 7 3856
imp 3857 89
all 3858
imp 3859 89
* 1 3856
+ 3861 5
= 127 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3860 3867
imp 3868 89
+ 1085 1
= 3870 3856
imp 3871 89
all 3872
imp 3873 89
+ 3861 361
= 127 3875
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
imp 3874 3880
imp 3881 89
+ 2738 1
* 2800 127
s 3884
= 3883 3885
imp 3886 89
all 3887
imp 3888 89
* 1 3885
+ 3890 476
= 225 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 3889 3896
imp 3897 89
= 7 3885
imp 3899 89
all 3900
imp 3901 89
+ 3890 5
= 225 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
imp 3902 3908
imp 3909 89
= 361 1
imp 3910 3911
imp 3898 3912
* 3220 225
s 3914
= 169 3915
imp 3916 89
all 3917
imp 3918 89
* 1 3915
+ 3920 17
= 470 3921
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
imp 3919 3926
imp 3927 89
= 7 3915
imp 3929 89
all 3930
imp 3931 89
+ 3920 5
= 470 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 3932 3938
imp 3939 89
imp 3940 104
imp 3928 3941
all 3942
= 169 3487
imp 3944 89
all 3945
imp 3946 89
+ 3492 17
= 361 3948
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
imp 3947 3953
imp 3954 89
imp 3500 104
imp 3955 3956
all 3957
all 3958
= 476 314
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
imp 312 3964
imp 3965 89
= 476 326
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
imp 325 3971
imp 3972 89
imp 3973 104
imp 3966 3974
all 3975
all 3976
all 3977
spec 339 112 1206
spec 3978 17 3979
spec 3959 361 3980
spec 3943 470 3981
spec 3913 1 3982
* 2738 225
s 3984
= 3870 3985
imp 3986 89
all 3987
imp 3988 89
* 1 3985
+ 3990 361
= 470 3991
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
imp 3989 3996
imp 3997 89
= 3883 2738
imp 3999 89
all 4000
imp 4001 89
+ 2800 1
= 4003 2800
imp 4004 89
all 4005
imp 4006 89
* 2800 470
s 4008
= 7 4009
imp 4010 89
all 4011
imp 4012 89
* 1 4009
+ 4014 5
= 361 4015
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
imp 4013 4020
imp 4021 89
imp 4022 3910
imp 4007 4023
spec 3454 361 1206
spec 4024 470 4025
spec 92 1085 1206
mp 4002 4026 4027
mp 3998 4028 1206
mp 3882 3983 4029
= 169 791
imp 4031 89
all 4032
imp 4033 89
* 1 791
+ 4035 17
= 225 4036
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
imp 4034 4041
imp 4042 89
subst 4043 5 361 1206 1206
mp 3869 4030 4044
subst 3854 470 1 4045 1206
subst 3816 361 5 3817 4046
mp 1151 1206 4047
intro 4048
mp 3395 3780 4049
intro 4050
dne 4051
intro 4052
intro 4053
gen 4054
gen 4055
mp 2745 1206 4056
mp 3118 4057 1206
intro 4058
mp 3121 3393 4059
intro 4060
mp 3124 3332 4061
intro 4062
mp 3330 3331 4063
intro 4064
intro 4065
intro 1206
mp 3260 1206 4067
mp 3259 1206 1206
intro 4069
dne 4070
intro 4071
mp 3274 4068 4072
intro 4073
mp 3277 4066 4074
intro 4075
mp 3147 1206 1206
intro 4077
intro 4078
mp 3149 1206 4079
intro 4080
dne 4081
mp 3147 4076 4082
intro 4083
mp 3118 1206 1206
intro 4085
intro 4086
mp 3149 1206 4087
intro 4088
dne 4089
mp 3118 4084 4090
intro 4091
mp 3150 4092 1206
mp 3256 1206 4093
intro 4094
gen 4095
mp 3152 1206 4096
intro 4097
dne 4098
mp 3219 1206 4099
intro 4100
gen 4101
mp 3155 3194 4102
intro 4103
dne 4104
intro 4105
mp 949 1206 1206
intro 4107
intro 4108
mp 1030 1206 4109
intro 4110
dne 4111
mp 949 4106 4112
intro 4113
mp 1028 1206 1206
intro 4115
intro 4116
mp 1030 1206 4117
intro 4118
dne 4119
mp 1028 4114 4120
intro 4121
mp 1031 1206 1206
intro 4123
intro 4124
mp 1033 1206 4125
intro 4126
dne 4127
mp 1031 4122 4128
intro 4129
mp 356 1206 1206
intro 4131
intro 4132
mp 1033 1206 4133
intro 4134
dne 4135
mp 356 4130 4136
intro 4137
mp 1034 4138 1206
mp 3130 1206 4139
intro 4140
gen 4141
mp 1036 1206 4142
intro 4143
dne 4144
mp 2737 1206 4145
intro 4146
gen 4147
mp 1039 1206 4148
intro 4149
dne 4150
intro 4151
intro 4152
gen 4153
gen 4154
gen 4155
mp 1079 3105 4156
intro 4157
imp 3273 89
imp 2745 4159
imp 4160 89
imp 4161 89
imp 356 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 3273 3148
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
spec 3168 17 3193
+ 471 1
= 4179 2810
imp 4180 89
all 4181
imp 4182 89
+ 2815 470
= 17 4184
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 4183 4189
imp 4190 89
imp 4191 89
imp 2807 4192
imp 4193 89
imp 4194 89
imp 356 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
= 3870 3231
imp 4204 89
all 4205
imp 4206 89
+ 3236 361
= 17 4208
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 4207 4213
imp 4214 89
imp 4215 89
imp 3227 4216
imp 4217 89
imp 4218 89
imp 356 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
= 112 4184
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
imp 4183 4232
imp 4233 89
imp 4234 89
imp 3314 4235
imp 4236 89
imp 4237 89
imp 3284 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
spec 4225 5 1206
spec 4241 1 1206
mp 3273 4057 1206
intro 4246
mp 4161 3393 4247
intro 4248
mp 4164 4245 4249
intro 4250
mp 4243 4244 4251
intro 4252
intro 4253
mp 3260 1206 4072
mp 3274 4255 4067
intro 4256
mp 3277 4254 4257
intro 4258
mp 4171 1206 4079
intro 4260
dne 4261
mp 3147 4259 4262
intro 4263
mp 3273 1206 1206
intro 4265
intro 4266
mp 4171 1206 4267
intro 4268
dne 4269
mp 3273 4264 4270
intro 4271
mp 4172 4272 1206
mp 4227 1206 4273
intro 4274
gen 4275
mp 4174 1206 4276
intro 4277
dne 4278
mp 4203 1206 4279
intro 4280
gen 4281
mp 4177 4178 4282
intro 4283
dne 4284
intro 4285
mp 949 4286 4112
intro 4287
mp 1028 4288 4120
intro 4289
mp 1031 4290 4128
intro 4291
mp 356 4292 4136
intro 4293
mp 1034 4294 1206
mp 4170 1206 4295
intro 4296
gen 4297
mp 1036 1206 4298
intro 4299
dne 4300
mp 2958 1206 4301
intro 4302
gen 4303
mp 1039 1206 4304
intro 4305
dne 4306
intro 4307
intro 4308
gen 4309
gen 4310
gen 4311
mp 1048 4158 4312
intro 4313
* 246 361
s 4315
= 7 4316
imp 4317 89
all 4318
imp 4319 89
* 1 4316
+ 4321 5
= 476 4322
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 4320 4327
imp 4328 89
imp 4329 89
all 4330
imp 1000 89
all 4332
imp 4333 89
= 1139 285
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
imp 283 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
all 4344
spec 468 470 1206
spec 4345 225 4346
spec 4334 5 4347
= 169 4316
imp 4349 89
all 4350
imp 4351 89
+ 4321 17
= 476 4353
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
imp 4352 4358
imp 4359 89
* 223 476
s 4361
= 7 4362
imp 4363 89
all 4364
imp 4365 89
* 1 4362
+ 4367 5
= 525 4368
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
imp 4366 4373
imp 4374 89
= 169 754
imp 4376 89
all 4377
imp 4378 89
* 1 754
+ 4380 17
= 470 4381
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 4379 4386
imp 4387 89
= 7 754
imp 4389 89
all 4390
imp 4391 89
+ 4380 5
= 470 4393
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
imp 4392 4398
imp 4399 89
* 223 470
s 4401
= 169 4402
imp 4403 89
all 4404
imp 4405 89
* 1 4402
+ 4407 17
= 361 4408
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
imp 4406 4413
imp 4414 89
= 7 4402
imp 4416 89
all 4417
imp 4418 89
+ 4407 5
= 361 4420
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
imp 4419 4425
imp 4426 89
imp 4427 104
imp 4415 4428
* 226 361
s 4430
= 169 4431
imp 4432 89
all 4433
imp 4434 89
* 1 4431
+ 4436 17
= 476 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 4435 4442
imp 4443 89
= 7 4431
imp 4445 89
all 4446
imp 4447 89
+ 4436 5
= 476 4449
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 4448 4454
imp 4455 89
imp 4456 104
imp 4444 4457
all 4458
* 246 476
s 4460
= 169 4461
imp 4462 89
all 4463
imp 4464 89
* 1 4461
+ 4466 17
= 525 4467
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
imp 4465 4472
imp 4473 89
= 7 4461
imp 4475 89
all 4476
imp 4477 89
+ 4466 5
= 525 4479
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
imp 4478 4484
imp 4485 89
imp 4486 104
imp 4474 4487
all 4488
all 4489
= 1139 314
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 312 4495
imp 4496 89
= 1139 326
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
imp 325 4502
imp 4503 89
imp 4504 104
imp 4497 4505
all 4506
all 4507
all 4508
spec 339 225 1206
spec 4509 127 4510
spec 4490 17 4511
spec 4459 1 4512
spec 4429 5 4513
= 414 127
imp 4515 89
all 4516
imp 4517 89
= 224 225
imp 4519 89
all 4520
imp 4521 89
imp 4375 4427
imp 4522 4523
imp 953 3601
all 4525
spec 4526 17 1206
spec 4524 1 4527
mp 4518 4528 1206
mp 4329 4529 1206
mp 4400 4514 4530
mp 4388 4531 1206
subst 4375 1 5 4532 1206
mp 4360 1206 4533
intro 4534
gen 4535
mp 4331 4348 4536
intro 4537
dne 4538
intro 4539
intro 4540
intro 4541
gen 4542
gen 4543
gen 4544
gen 4545
gen 4546
gen 4547
gen 4548
mp 1025 4314 4549
intro 4550
imp 742 701
imp 662 4552
all 4553
+ 225 17
+ 4555 1
= 4556 5
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
imp 4554 4561
imp 4562 89
imp 4563 89
imp 662 4564
imp 4565 89
imp 4566 89
all 4567
+ 470 112
+ 4569 1
= 4570 5
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 704 4575
imp 4576 89
imp 4577 89
imp 662 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
spec 714 113 1206
spec 4583 5 4584
imp 1000 292
imp 524 4586
all 4587
all 4588
imp 4589 89
imp 607 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 968 921
imp 953 4599
all 4600
all 4601
imp 4602 89
all 4603
= 8 225
imp 4605 89
all 4606
imp 4607 89
imp 4608 701
imp 662 4609
all 4610
imp 1000 921
imp 524 4612
all 4613
all 4614
imp 4615 89
all 4616
imp 4617 89
imp 2477 4618
imp 4611 4619
imp 662 4620
= 2419 5
imp 4622 89
all 4623
imp 4624 89
imp 3600 921
imp 858 4626
all 4627
all 4628
imp 4629 89
all 4630
imp 4631 89
imp 4625 4632
imp 704 4633
imp 662 4634
all 4635
+ 476 1
= 4637 5
imp 4638 89
all 4639
imp 4640 89
= 1371 866
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 864 4646
imp 4647 89
imp 4648 921
imp 858 4649
all 4650
all 4651
imp 4652 89
all 4653
imp 4654 89
imp 4641 4655
imp 704 4656
imp 662 4657
all 4658
all 4659
spec 934 127 1206
spec 4660 112 4661
spec 4636 17 4662
spec 4621 1 4663
mp 662 4664 1206
mp 4554 4665 1206
= 1897 4555
imp 4667 89
all 4668
imp 4669 89
= 2315 4569
imp 4671 89
all 4672
imp 4673 89
imp 4574 2477
imp 4674 4675
= 2419 17
imp 4677 89
all 4678
imp 4679 89
imp 108 4625
imp 4680 4681
all 4682
spec 125 127 1206
spec 4683 2265 4684
spec 4676 1 4685
= 2265 2265
spec 4668 5 1206
refl 2265
law 4689
mp 4687 4688 4690
intro 4691
mp 4670 4686 4692
mp 4560 4693 1206
mp 1901 4666 4694
imp 3600 292
imp 1618 4696
all 4697
all 4698
imp 4699 89
imp 1637 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
* 226 112
s 4709
= 224 4710
imp 4711 89
all 4712
imp 4713 89
* 1 4710
+ 4715 127
= 5 4716
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
imp 4714 4721
imp 4722 89
= 127 3136
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
imp 3134 4728
imp 4729 89
= 112 3136
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
imp 3134 4735
imp 4736 89
imp 4730 4737
imp 524 4738
all 4739
all 4740
imp 4741 89
imp 4723 4742
imp 4743 89
imp 4744 89
all 4745
imp 4608 369
imp 662 4747
all 4748
= 8 470
imp 4750 89
all 4751
imp 4752 89
imp 4753 576
imp 662 4754
all 4755
* 471 127
s 4757
= 169 4758
imp 4759 89
all 4760
imp 4761 89
* 1 4758
+ 4763 17
= 5 4764
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
imp 4762 4769
imp 4770 89
= 225 866
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 864 4776
imp 4777 89
imp 4778 880
imp 1618 4779
all 4780
all 4781
imp 4782 89
imp 4771 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 697 4788
imp 4756 4789
imp 844 4790
imp 697 572
imp 662 4792
all 4793
= 5 4381
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 4379 4799
imp 4800 89
= 470 961
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 959 4806
imp 4807 89
= 112 961
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 959 4813
imp 4814 89
imp 4808 4815
imp 858 4816
all 4817
all 4818
imp 4819 89
imp 4801 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 742 4825
imp 4794 4826
imp 738 4827
all 4828
spec 896 1 1206
spec 895 5 4830
spec 4829 112 4831
spec 4791 17 4832
mp 658 4833 1206
mp 4749 4834 1206
= 4570 17
imp 4836 89
all 4837
imp 4838 89
= 113 4569
imp 4840 89
all 4841
imp 4842 89
+ 361 127
= 128 4844
imp 4845 89
all 4846
imp 4847 89
+ 4844 1
= 4849 5
imp 4850 89
all 4851
imp 4852 89
imp 4853 906
imp 4848 4854
all 2469
spec 125 17 1206
spec 4856 4555 4857
spec 4855 5 4858
+ 17 225
= 4860 4555
spec 4841 225 1206
spec 2327 225 2328
mp 4861 4862 4863
intro 4864
mp 4843 4859 4865
mp 4839 4866 1206
mp 117 4835 4867
= 4179 1684
imp 4869 89
all 4870
imp 4871 89
+ 1689 470
= 17 4873
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 4872 4878
imp 4879 89
imp 3623 292
imp 1679 4881
all 4882
all 4883
imp 4884 89
imp 4880 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
spec 4891 1 1206
imp 1000 4737
imp 524 4895
all 4896
all 4897
imp 4898 89
imp 4723 4899
imp 4900 89
spec 4703 17 1206
mp 4723 1206 1206
= 414 476
imp 4904 89
all 4905
imp 4906 89
= 225 3493
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
imp 3491 4912
imp 4913 89
= 127 3493
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
imp 3491 4919
imp 4920 89
imp 4914 4921
imp 4907 4922
= 225 961
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 959 4928
imp 4929 89
imp 4808 4930
imp 1679 4931
all 4932
spec 4933 5 1206
spec 4923 1 4934
mp 524 4935 1206
* 246 525
s 4937
= 7 4938
imp 4939 89
all 4940
imp 4941 89
* 1 4938
+ 4943 5
= 1139 4944
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
imp 4942 4949
imp 4950 89
imp 4951 4914
imp 4907 4952
imp 3623 4808
imp 1679 4954
all 4955
spec 4956 5 1206
spec 4953 1 4957
mp 524 4958 1206
mp 1000 4959 1206
mp 4730 4936 4960
intro 4961
intro 4962
gen 4963
gen 4964
mp 4898 4903 4965
intro 4966
mp 4901 4902 4967
intro 4968
mp 4705 4894 4969
intro 4970
intro 4971
mp 4741 1206 1206
intro 4973
intro 4974
mp 4743 1206 4975
intro 4976
dne 4977
mp 4741 4972 4978
intro 4979
intro 4903
intro 4981
mp 4743 1206 4982
intro 4983
dne 4984
mp 4723 4980 4985
intro 4986
mp 4744 4987 1206
mp 4893 1206 4988
intro 4989
gen 4990
mp 4746 4868 4991
intro 4992
dne 4993
mp 4708 1206 4994
intro 4995
gen 4996
mp 4604 4695 4997
intro 4998
dne 4999
intro 5000
mp 4560 1206 1206
intro 5002
intro 5003
mp 4562 1206 5004
intro 5005
dne 5006
mp 4560 5001 5007
intro 5008
mp 4554 1206 1206
intro 5010
intro 5011
mp 4562 1206 5012
intro 5013
dne 5014
mp 4554 5009 5015
intro 5016
mp 4563 1206 1206
intro 5018
intro 5019
mp 4565 1206 5020
intro 5021
dne 5022
mp 4563 5017 5023
intro 5024
mp 662 1206 1206
intro 5026
intro 5027
mp 4565 1206 5028
intro 5029
dne 5030
mp 662 5025 5031
intro 5032
mp 4566 5033 1206
mp 4598 1206 5034
intro 5035
gen 5036
mp 4568 4585 5037
intro 5038
dne 5039
gen 5040
gen 5041
gen 5042
gen 5043
mp 985 4551 5044
intro 5045
= 169 127
imp 5047 89
all 5048
imp 5049 89
imp 968 4737
imp 5050 5051
all 5052
all 5053
imp 5054 89
all 5055
imp 5056 89
imp 697 5057
all 5058
spec 5058 5 1206
spec 92 5 1206
mp 1203 5060 5061
intro 5062
= 169 223
imp 5064 89
all 5065
imp 5066 89
imp 5067 5051
all 5068
all 5069
imp 5070 89
all 5071
imp 5072 89
imp 789 5073
imp 5058 5074
all 5075
= 2 17
imp 5077 89
all 5078
imp 5079 89
imp 360 922
all 5081
all 5082
imp 5083 89
all 5084
imp 5085 89
imp 5080 5086
ind 5058
= 0 285
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
imp 283 5093
imp 5094 89
imp 3143 5095
imp 360 5096
all 5097
all 5098
spec 5084 0 1206
= 169 17
imp 5101 89
all 5102
imp 5103 89
spec 181 5 1206
= 414 0
imp 5106 89
all 5107
imp 5108 89
imp 97 2505
imp 5109 5110
= 224 17
imp 5112 89
all 5113
imp 5114 89
= 224 5
imp 5116 89
all 5117
imp 5118 89
imp 108 5119
imp 5115 5120
all 5121
spec 125 6 1206
spec 5122 0 5123
spec 5111 5 5124
mp 360 5125 1206
spec 97 5 1206
mp 5080 5126 5127
mp 5104 5105 5128
intro 5129
dne 5130
intro 5131
intro 5132
gen 5133
gen 5134
mp 5099 5100 5135
intro 5136
intro 5137
mp 5087 5088 5138
mp 697 1206 1206
= 169 226
imp 5141 89
all 5142
imp 5143 89
imp 1000 880
imp 5144 5145
all 5146
all 5147
imp 5148 89
all 5149
imp 5150 89
imp 3500 89
all 5152
imp 968 89
all 5154
imp 5155 89
= 525 285
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
imp 283 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
all 5166
spec 468 225 1206
spec 5167 127 5168
spec 5156 5 5169
imp 3600 4815
imp 475 5171
all 5172
all 5173
imp 5174 89
all 5175
imp 5176 89
* 223 225
s 5178
= 169 5179
imp 5180 89
all 5181
imp 5182 89
* 1 5179
+ 5184 17
= 5 5185
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
imp 5183 5190
imp 5191 89
imp 4930 4815
imp 953 5193
all 5194
all 5195
imp 5196 89
imp 5192 5197
imp 5198 89
imp 5199 89
all 5200
= 341 225
imp 5202 89
all 5203
imp 5204 89
imp 4608 629
imp 662 5206
all 5207
* 226 470
s 5209
= 169 5210
imp 5211 89
all 5212
imp 5213 89
* 1 5210
+ 5215 17
= 5 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 5214 5221
imp 5222 89
= 470 993
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
imp 991 5228
imp 5229 89
= 112 993
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
imp 991 5235
imp 5236 89
imp 5230 5237
imp 524 5238
all 5239
all 5240
imp 5241 89
imp 5223 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
imp 4608 5247
imp 5208 5248
imp 5205 5249
= 341 470
imp 5251 89
all 5252
imp 5253 89
imp 697 365
imp 662 5255
all 5256
= 5 4353
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
imp 4352 5262
imp 5263 89
= 361 3593
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 3591 5269
imp 5270 89
= 112 3593
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 3591 5276
imp 5277 89
imp 5271 5278
imp 858 5279
all 5280
all 5281
imp 5282 89
imp 5264 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 4753 5288
imp 5257 5289
imp 5254 5290
all 5291
= 476 866
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
imp 864 5297
imp 5298 89
imp 5299 880
imp 858 5300
all 5301
all 5302
imp 5303 89
imp 854 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 697 5309
imp 847 5310
imp 844 5311
all 5312
all 5313
spec 896 5 1206
spec 5314 112 5315
spec 5292 17 5316
spec 5250 1 5317
mp 738 5318 1206
= 8 361
imp 5320 89
all 5321
imp 5322 89
imp 5323 629
imp 662 5324
spec 5325 1 1206
mp 662 5326 1206
= 128 470
imp 5328 89
all 5329
imp 5330 89
= 25 225
imp 5332 89
all 5333
imp 5334 89
imp 1901 108
imp 5335 5336
spec 124 112 1207
spec 5337 225 5338
mp 742 5339 1206
mp 5331 5340 1206
mp 4753 5327 5341
intro 5342
intro 5343
gen 5344
mp 745 5319 5345
= 2419 127
imp 5347 89
all 5348
imp 5349 89
imp 4641 108
imp 3762 5351
spec 124 470 1207
spec 5352 112 5353
* 223 361
s 5355
= 7 5356
imp 5357 89
all 5358
imp 5359 89
* 1 5356
+ 5361 5
= 476 5362
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
imp 5360 5367
imp 5368 89
= 8 476
imp 5370 89
all 5371
imp 5372 89
imp 5369 5373
= 8 525
imp 5375 89
all 5376
imp 5377 89
imp 1000 5378
all 5379
= 8 1139
imp 5381 89
all 5382
imp 5383 89
imp 4341 5384
all 5385
all 5386
spec 901 470 1206
spec 5387 225 5388
spec 5380 17 5389
spec 5374 1 5390
mp 3500 5391 1206
mp 5323 5354 5392
mp 5350 5393 1206
mp 742 5346 5394
imp 3623 5237
imp 1089 5396
all 5397
all 5398
imp 5399 89
all 5400
imp 5401 89
spec 5400 1 1206
= 5 225
imp 5404 89
= 414 361
imp 5406 89
all 5407
imp 5408 89
= 470 4479
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
imp 4478 5414
imp 5415 89
= 127 4479
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 4478 5421
imp 5422 89
imp 5416 5423
imp 5409 5424
= 225 3593
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
imp 3591 5430
imp 5431 89
imp 5271 5432
imp 1618 5433
all 5434
spec 5435 5 1206
spec 5425 1 5436
mp 953 5437 1206
* 246 1139
s 5439
= 7 5440
imp 5441 89
all 5442
imp 5443 89
* 1 5440
+ 5445 5
= 1371 5446
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
imp 5444 5451
imp 5452 89
imp 5453 5416
imp 5409 5454
imp 3647 5271
imp 1618 5456
all 5457
spec 5458 5 1206
spec 5455 1 5459
mp 953 5460 1206
mp 3600 5461 1206
mp 4930 5438 5462
intro 5463
= 25 470
imp 5465 89
all 5466
imp 5467 89
spec 3765 225 3766
spec 3772 225 3773
mp 475 5470 1206
mp 5468 5469 5471
mp 5405 5472 1206
mp 953 5464 5473
mp 4815 1206 5474
intro 5475
* 6 476
s 5477
= 169 5478
imp 5479 89
all 5480
imp 5481 89
* 1 5478
+ 5483 17
= 127 5484
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
imp 5482 5489
imp 5490 89
subst 1800 5 225 1206 1802
* 471 525
s 5493
= 7 5494
imp 5495 89
all 5496
imp 5497 89
* 1 5494
+ 5499 5
= 1139 5500
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 5498 5505
imp 5506 89
* 1085 476
s 5508
= 7 5509
imp 5510 89
all 5511
imp 5512 89
* 1 5509
+ 5514 5
= 127 5515
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
imp 5513 5520
imp 5521 89
= 224 5494
imp 5523 89
all 5524
imp 5525 89
+ 5499 127
= 1139 5527
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 5526 5532
imp 5533 89
* 1085 1139
s 5535
= 1622 5536
imp 5537 89
all 5538
imp 5539 89
* 1 5536
+ 5541 225
= 1371 5542
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 5540 5547
imp 5548 89
= 7 5536
imp 5550 89
all 5551
imp 5552 89
+ 5541 5
= 1371 5554
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 5553 5559
imp 5560 89
= 127 1
imp 5561 5562
imp 5549 5563
* 2738 1371
s 5565
= 169 5566
imp 5567 89
all 5568
imp 5569 89
* 1 5566
+ 5571 17
= 1417 5572
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
imp 5570 5577
imp 5578 89
= 7 5566
imp 5580 89
all 5581
imp 5582 89
+ 5571 5
= 1417 5584
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 5583 5589
imp 5590 89
imp 5591 104
imp 5579 5592
all 5593
* 246 1417
s 5595
= 169 5596
imp 5597 89
all 5598
imp 5599 89
* 1 5596
+ 5601 17
= 2042 5602
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 5600 5607
imp 5608 89
= 7 5596
imp 5610 89
all 5611
imp 5612 89
+ 5601 5
= 2042 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 5613 5619
imp 5620 89
imp 5621 104
imp 5609 5622
all 5623
all 5624
= 2138 314
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
imp 312 5630
imp 5631 89
= 2138 326
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 325 5637
imp 5638 89
imp 5639 104
imp 5632 5640
all 5641
all 5642
all 5643
spec 339 525 1206
spec 5644 476 5645
spec 5625 225 5646
spec 5594 112 5647
spec 5564 1 5648
mp 5534 5649 1206
mp 5507 5650 1206
subst 5522 112 1 5651 1206
intro 5652
* 6 1139
s 5654
= 169 5655
imp 5656 89
all 5657
imp 5658 89
* 1 5655
+ 5660 17
= 1371 5661
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 5659 5666
imp 5667 89
= 1 470
refl 225
law 5670
subst 5669 225 5 5492 5671
subst 5668 5 225 5672 1206
mp 5507 5653 5673
subst 5491 225 5 5492 5674
mp 4815 1206 5675
intro 5676
mp 5405 5476 5677
intro 5678
dne 5679
intro 5680
intro 5681
gen 5682
gen 5683
mp 5174 5403 5684
intro 5685
intro 5686
mp 5196 1206 1206
intro 5688
intro 5689
mp 5198 1206 5690
intro 5691
dne 5692
mp 5196 5687 5693
intro 5694
mp 5192 1206 1206
intro 5696
intro 5697
mp 5198 1206 5698
intro 5699
dne 5700
mp 5192 5695 5701
intro 5702
mp 5199 5703 1206
mp 5402 1206 5704
intro 5705
gen 5706
mp 5201 5395 5707
intro 5708
dne 5709
mp 5177 1206 5710
intro 5711
gen 5712
mp 5153 5170 5713
intro 5714
dne 5715
mp 5151 1206 5716
intro 5717
gen 5718
mp 5056 5140 5719
intro 5720
dne 5721
intro 5722
= 25 168
imp 5724 89
all 5725
imp 5726 89
imp 186 108
imp 5727 5728
spec 124 193 1207
spec 5729 17 5730
mp 102 5731 2485
mp 789 5732 1206
mp 697 5723 5733
intro 5734
intro 5735
gen 5736
mp 5076 5139 5737
mp 5059 5063 5738
intro 5739
intro 5740
intro 5741
gen 5742
gen 5743
gen 5744
gen 5745
mp 935 5046 5746
intro 5747
mp 289 1206 1206
intro 5749
intro 5750
mp 291 1206 5751
intro 5752
dne 5753
+ 5 284
= 5755 127
spec 5333 284 1206
* 5 308
+ 17 5758
= 5759 1
= 1 225
refl 127
law 5762
subst 5761 127 285 1206 5763
= 25 42
spec 15 5 1206
spec 5765 284 5766
subst 5760 285 127 5764 5767
mp 5756 5757 5768
intro 5769
mp 5335 1206 5770
intro 5771
gen 5772
mp 288 5754 5773
intro 5774
dne 5775
intro 5776
gen 5777
gen 5778
gen 5779
gen 5780
mp 902 5748 5781
intro 5782
= 7 127
imp 5784 89
all 5785
imp 5786 89
* 6 225
s 5788
* 5789 1
* 5179 17
s 5791
= 5790 5792
imp 5793 89
all 5794
imp 5795 89
imp 5787 5796
all 5797
imp 5798 89
all 5799
imp 204 572
imp 662 5801
all 5802
* 6 470
s 5804
* 5805 1
* 3487 17
s 5807
= 5806 5808
imp 5809 89
all 5810
imp 5811 89
imp 789 5812
all 5813
imp 5814 89
all 5815
imp 5816 89
imp 5803 5817
imp 738 5818
spec 806 17 1206
spec 5819 5 5820
mp 844 5821 1206
mp 847 5822 1206
= 414 5179
imp 5824 89
all 5825
imp 5826 89
+ 5184 112
= 5 5828
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
imp 5827 5833
imp 5834 89
imp 968 4815
imp 953 5836
all 5837
all 5838
imp 5839 89
imp 5835 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
* 308 5
s 5846
* 307 225
+ 5848 17
* 5847 5849
+ 225 5850
= 5851 314
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
imp 312 5856
imp 5857 89
* 5210 112
s 5859
* 5209 361
+ 5861 127
* 5860 5862
+ 361 5863
= 5864 866
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
imp 864 5869
imp 5870 89
imp 873 5871
imp 858 5872
all 5873
all 5874
imp 5875 89
imp 5858 5876
imp 5877 89
s 293
* 278 127
+ 5880 5
* 5879 5881
+ 127 5882
spec 5843 5883 1206
= 25 307
imp 5885 89
all 5886
imp 5887 89
imp 121 3771
spec 175 5 1206
spec 5889 278 5890
= 128 307
imp 5892 89
all 5893
imp 5894 89
= 25 127
imp 5896 89
all 5897
imp 5898 89
= 113 225
imp 5900 89
all 5901
imp 5902 89
imp 1901 121
imp 5903 5904
imp 108 906
imp 1872 5906
all 5907
spec 125 5 1206
spec 5908 112 5909
spec 5905 278 5910
mp 5899 5911 1206
+ 3356 1
= 5913 307
imp 5914 89
all 5915
imp 5916 89
= 128 3356
imp 5918 89
all 5919
imp 5920 89
* 51 225
= 1897 5922
imp 5923 89
all 5924
imp 5925 89
+ 5922 1
= 5927 5
imp 5928 89
all 5929
imp 5930 89
imp 5931 1901
imp 5926 5932
spec 2480 3333 2481
spec 5933 278 5934
= 112 3333
imp 5562 1901
spec 110 112 1206
spec 5937 3333 5938
= 1 3356
spec 56 112 1206
refl 3333
law 5942
subst 5940 3333 112 5941 5943
mp 5936 5939 5944
mp 5921 5935 5945
= 341 246
imp 5947 89
all 5948
imp 5949 89
= 341 223
imp 5951 89
all 5952
imp 5953 89
= 5927 231
imp 5955 89
all 5956
imp 5957 89
imp 1901 5958
imp 5954 5959
= 341 226
imp 5961 89
all 5962
imp 5963 89
+ 3371 1
= 5965 542
imp 5966 89
all 5967
imp 5968 89
imp 108 5969
imp 5964 5970
all 5971
= 5965 148
imp 5973 89
all 5974
imp 5975 89
imp 108 5976
imp 844 5977
all 5978
all 5979
spec 157 51 1206
spec 5980 168 5981
spec 5972 112 5982
spec 5960 112 5983
spec 445 17 1206
mp 5950 5984 5985
mp 2394 5986 2438
mp 5917 5946 5987
mp 5895 5912 5988
mp 5888 5891 5989
mp 312 1206 5990
* 1 5881
+ 5992 127
* 5993 279
+ 5994 5
= 5883 5995
spec 5853 5993 1206
s 821
* 5998 5849
+ 225 5999
* 1 5849
+ 6001 225
* 6002 308
+ 6003 17
= 6000 6004
* 5179 1
s 6006
* 5178 470
+ 6008 5
* 6007 6009
+ 470 6010
* 1 6009
+ 6012 470
* 6013 5179
+ 6014 5
= 6011 6015
all 6016
* 5210 1
s 6018
* 5209 17
+ 6020 5
* 6019 6021
+ 17 6022
* 1 6021
+ 6024 17
* 6025 5210
+ 6026 5
= 6023 6027
all 6028
all 6029
spec 819 278 1206
spec 6030 127 6031
spec 6017 5 6032
spec 6005 1 6033
mp 5996 5997 6034
intro 6035
mp 5855 5991 6036
intro 6037
mp 5858 1206 6038
* 860 1
= 6040 5863
imp 6041 89
all 6042
imp 6043 89
* 4316 1
= 6045 5
imp 6046 89
all 6047
imp 6048 89
+ 476 5
= 6050 4353
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
imp 4352 6055
imp 6056 89
imp 6049 6057
imp 4360 6058
+ 6008 112
* 5792 6060
= 169 4362
imp 6062 89
all 6063
imp 6064 89
+ 4367 17
= 525 6066
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 6065 6071
imp 6072 89
* 4362 1
= 6074 5
imp 6075 89
all 6076
imp 6077 89
+ 525 5
= 6079 6066
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
imp 6065 6084
imp 6085 89
imp 6078 6086
imp 6073 6087
all 6088
= 169 4938
imp 6090 89
all 6091
imp 6092 89
+ 4943 17
= 1139 6094
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 6093 6099
imp 6100 89
* 4938 1
= 6102 5
imp 6103 89
all 6104
imp 6105 89
+ 1139 5
= 6107 6094
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
imp 6093 6112
imp 6113 89
imp 6106 6114
imp 6101 6115
all 6116
all 6117
= 1371 314
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
imp 312 6123
imp 6124 89
+ 1371 5
= 6126 314
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
imp 312 6131
imp 6132 89
imp 825 6133
imp 6125 6134
all 6135
all 6136
all 6137
spec 839 470 1206
spec 6138 225 6139
spec 6118 5 6140
spec 6089 1 6141
spec 6059 6061 6142
mp 873 6143 1206
= 6040 5860
imp 6145 89
all 6146
imp 6147 89
* 471 361
s 6149
* 6150 127
s 6151
= 6045 6152
imp 6153 89
all 6154
imp 6155 89
* 6152 5
= 6045 6157
imp 6158 89
all 6159
imp 6160 89
imp 6156 6161
= 6074 17
imp 6163 89
all 6164
imp 6165 89
= 6074 69
imp 6167 89
all 6168
imp 6169 89
imp 6166 6170
all 6171
spec 682 5789 1206
spec 6172 5792 6173
spec 6162 6060 6174
= 7 470
imp 6176 89
all 6177
imp 6178 89
* 6 361
s 6180
* 6181 1
= 6182 6152
imp 6183 89
all 6184
imp 6185 89
imp 6179 6186
spec 6187 5 1206
mp 858 6188 1206
mp 6148 6175 6189
mp 6044 6144 6190
intro 6191
intro 6192
gen 6193
gen 6194
mp 5875 6039 6195
intro 6196
mp 5878 5884 6197
intro 6198
mp 5845 1206 6199
intro 6200
gen 6201
mp 5800 5823 6202
intro 6203
dne 6204
intro 6205
intro 6206
intro 6207
gen 6208
gen 6209
gen 6210
gen 6211
mp 897 5783 6212
intro 6213
mp 312 1206 1206
intro 6215
intro 6216
mp 320 1206 6217
intro 6218
dne 6219
mp 312 1206 6220
mp 318 1206 1206
intro 6222
intro 6223
mp 320 1206 6224
intro 6225
dne 6226
= 2409 5828
imp 6228 89
all 6229
imp 6230 89
= 6006 17
imp 6232 89
all 6233
+ 361 112
+ 5215 127
= 6235 6236
imp 6237 89
all 6238
imp 6239 89
* 8 5179
+ 6241 112
= 2409 6242
spec 6238 8 1206
* 18 5210
+ 6245 127
= 2326 6246
* 5 5179
+ 6248 112
= 1 361
refl 470
law 6251
subst 6250 470 6249 1206 6252
* 17 5210
+ 6254 127
+ 6255 1
= 6256 6246
= 1 112
* 5210 5
= 1 6259
refl 6006
law 6261
subst 6260 6006 17 1206 6262
refl 17
law 6264
subst 6258 17 6006 6263 6265
+ 6255 6259
= 6267 1
* 127 225
* 1 6269
* 1 225
* 5 6269
* 5 225
+ 6273 112
+ 6272 6274
+ 5 6275
+ 6271 6276
+ 6270 6277
+ 1 6278
= 1 6246
= 6246 1
+ 6272 6273
+ 5 6282
+ 6271 6283
+ 6270 6284
+ 1 6285
+ 6286 112
* 225 470
* 5 6288
* 5 470
* 17 6288
* 17 470
+ 6291 6292
+ 17 6293
+ 6290 6294
+ 6289 6295
+ 5 6296
+ 6297 127
= 6298 1
+ 6285 112
+ 1 6300
+ 6296 127
+ 5 6302
= 6303 8
= 6302 1
+ 6284 112
+ 6270 6306
+ 6295 127
+ 6289 6308
+ 6289 1
= 6309 6310
= 6308 1
+ 6283 112
+ 6271 6313
+ 6294 127
+ 6290 6315
+ 6290 1
= 6316 6317
= 6315 1
+ 6282 112
+ 5 6320
+ 6293 127
+ 17 6322
= 6323 25
+ 6293 1
+ 6292 1
+ 6291 6326
= 6325 6327
* 470 361
* 112 6329
+ 6330 5
+ 6331 1
+ 6330 8
= 6332 6333
all 6334
spec 23 6272 1206
spec 6335 6273 6336
spec 6328 112 6337
refl 6321
law 6339
subst 6324 6320 6275 6338 6340
+ 6294 1
+ 17 6325
= 6342 6343
+ 112 8
= 159 6345
all 6346
spec 23 5 1206
spec 6347 6282 6348
spec 6344 112 6349
subst 6319 6321 6276 6341 6350
refl 6314
law 6352
subst 6318 6313 6276 6351 6353
+ 6295 1
+ 6290 6342
= 6355 6356
* 17 361
+ 6358 5
+ 6359 1
+ 6358 8
= 6360 6361
all 6362
spec 23 6271 1206
spec 6363 6283 6364
spec 6357 112 6365
subst 6312 6314 6277 6354 6366
refl 6307
law 6368
subst 6311 6306 6277 6367 6369
+ 6296 1
+ 6289 6355
= 6371 6372
* 17 6329
+ 6374 5
+ 6375 1
+ 6374 8
= 6376 6377
all 6378
spec 23 6270 1206
spec 6379 6284 6380
spec 6373 112 6381
subst 6305 6307 6278 6370 6382
refl 6301
law 6384
subst 6304 6300 6278 6383 6385
+ 6297 1
+ 5 6371
= 6387 6388
spec 23 1 1206
spec 22 6285 6390
spec 6389 112 6391
subst 6299 6301 6279 6386 6392
= 6246 2565
= 6245 1
+ 6269 225
+ 51 6396
* 13 6397
+ 5 17
+ 6288 470
+ 51 6400
* 6399 6401
= 6402 1
+ 6270 6271
+ 1 6404
+ 6405 6283
+ 6289 6290
+ 5 6407
+ 6408 6294
= 6409 1
+ 6404 6283
+ 1 6411
+ 6407 6294
+ 5 6413
= 6414 8
+ 6407 1
+ 6289 6317
= 6416 6417
spec 6379 6271 6380
spec 6418 6283 6419
refl 6412
law 6421
subst 6415 6411 6285 6420 6422
+ 6408 1
+ 5 6416
= 6424 6425
spec 22 6404 6390
spec 6426 6283 6427
subst 6410 6412 6286 6423 6428
* 1 6397
* 5 6397
+ 6430 6431
* 5 6401
* 17 6401
+ 6433 6434
= 6435 1
+ 6405 6431
+ 6408 6434
= 6438 6424
= 6434 1
* 5 51
* 5 6396
+ 6441 6442
* 17 51
* 17 6400
+ 6444 6445
= 6446 1
+ 5 6442
+ 17 6445
= 6449 25
+ 6288 1
* 17 6451
+ 6291 70
= 6452 6453
* 112 8
+ 148 671
= 6455 6456
all 6457
spec 74 5 1206
spec 6458 6269 6459
spec 6454 225 6460
refl 6448
law 6462
subst 6450 6442 6282 6461 6463
+ 1 6445
= 6446 6465
spec 53 5 1206
refl 6443
law 6468
subst 6466 6441 5 6467 6469
subst 6447 6448 6283 6464 6470
* 17 341
+ 6444 70
= 6472 6473
spec 6458 51 6459
spec 6474 6396 6475
subst 6440 6443 6283 6471 6476
refl 6437
law 6478
subst 6439 6431 6283 6477 6479
+ 1 6434
= 6435 6481
= 6433 1
* 1 6396
+ 52 6484
* 5 6400
+ 6441 6486
= 6487 1
+ 1 6484
+ 5 6486
= 6490 8
* 5 6451
+ 6289 59
= 6492 6493
spec 74 1 1206
spec 73 6269 6495
spec 6494 225 6496
refl 6489
law 6498
subst 6491 6484 6404 6497 6499
+ 1 6486
= 6487 6501
spec 53 1 1206
refl 6485
law 6504
subst 6502 52 1 6503 6505
subst 6488 6489 6405 6500 6506
* 5 341
+ 6441 59
= 6508 6509
spec 73 51 6495
spec 6510 6396 6511
subst 6483 6485 6405 6507 6512
refl 6432
law 6514
subst 6482 6430 6405 6513 6515
subst 6436 6437 6406 6480 6516
* 6399 1
+ 59 70
= 6518 6519
spec 80 1 1206
spec 79 5 6521
spec 6520 6397 6522
subst 6403 6432 6406 6517 6523
subst 6403 6406 6286 6429 6524
* 13 5179
* 6399 5210
= 6527 6518
= 5210 1
+ 6396 51
+ 6400 51
= 6531 1
+ 51 225
+ 6269 6533
+ 6288 341
+ 51 6451
= 6535 6536
+ 6329 8
+ 6329 1
+ 5 6539
= 6538 6540
all 6541
spec 34 6269 1206
spec 6542 51 6543
spec 6537 225 6544
+ 6269 2252
+ 470 51
+ 6288 6547
= 6548 6451
+ 1 470
= 2315 6550
spec 15 225 1206
spec 6551 51 6552
refl 6546
law 6554
subst 6549 2252 6533 6553 6555
+ 6400 1
+ 6288 2315
= 6557 6558
+ 6329 5
+ 6560 1
= 6561 6538
all 6562
spec 23 6269 1206
spec 6563 225 6564
spec 6559 51 6565
subst 6532 6546 6534 6556 6566
subst 6532 6534 6397 6545 6567
s 6396
= 1 6531
+ 6396 0
s 6571
+ 6400 0
s 6573
= 6574 193
add0 6396
law 6576
refl 6572
law 6578
subst 6575 6571 6396 6577 6579
addS 6396 0
law 6581
subst 6532 6572 6569 6580 6582
refl 6530
law 6584
subst 6570 6530 6569 6583 6585
= 5210 193
= 5209 1
* 2238 225
* 6533 470
= 6590 1
+ 225 6269
spec 6551 6269 6552
+ 5922 6269
* 51 470
+ 6595 6288
+ 1 6288
= 6596 6597
spec 56 225 1206
refl 6594
law 6600
subst 6598 5922 225 6599 6601
* 6533 1
* 225 1
+ 55 6604
= 6603 6605
+ 51 5
* 6607 1
+ 55 59
= 6608 6609
all 6610
spec 80 51 1206
spec 6611 127 6612
spec 6606 225 6613
subst 6591 6594 6592 6602 6614
subst 6591 6592 6396 6593 6615
* 1 470
= 5209 6617
= 226 1
= 1 2252
= 2252 1
+ 127 0
s 6622
= 1572 193
add0 127
law 6625
refl 6623
law 6627
subst 6624 6622 127 6626 6628
addS 127 0
law 6630
subst 6621 6623 223 6629 6631
refl 2250
law 6633
subst 6620 2250 223 6632 6634
subst 6619 2250 2238 2258 6635
refl 5178
law 6637
subst 6618 223 2238 6636 6638
subst 6588 6589 6396 6616 6639
refl 5179
law 6641
subst 6587 5178 6396 6640 6642
subst 6529 6569 6530 6586 6643
subst 6529 6530 6397 6568 6644
refl 6526
law 6646
subst 6528 5179 6397 6645 6647
= 6245 5215
spec 5765 1 5766
refl 6241
law 6651
subst 6649 8 13 6650 6652
subst 6395 6526 6398 6648 6653
subst 6395 6398 6286 6525 6654
refl 6242
law 6656
subst 6394 6241 6286 6655 6657
subst 6281 6287 6279 6393 6658
subst 6280 6242 6279 6659 6657
+ 6276 6405
+ 6292 127
+ 6291 6662
+ 17 6663
+ 6664 6408
= 6665 1
+ 6271 6275
+ 6270 6667
+ 1 6668
+ 5 6669
+ 6290 6663
+ 6289 6671
+ 5 6672
+ 17 6673
= 6674 1
+ 5 6668
+ 1 6676
+ 17 6672
+ 5 6678
= 6679 8
= 6678 1
+ 5 6667
+ 6270 6682
+ 17 6671
+ 6289 6684
= 6685 6310
+ 17 6317
+ 6290 25
= 6687 6688
+ 5 113
= 6345 6690
all 6691
spec 34 5 1206
spec 6692 6271 6693
spec 6689 6275 6694
refl 6683
law 6696
subst 6686 6682 6277 6695 6697
+ 17 6310
+ 6289 25
= 6699 6700
spec 6692 6270 6693
spec 6701 6667 6702
subst 6681 6683 6278 6698 6703
refl 6677
law 6705
subst 6680 6676 6278 6704 6706
spec 6692 1 6693
spec 32 6668 6708
subst 6675 6677 6279 6707 6709
+ 6275 6405
+ 5 6711
+ 6663 6408
+ 17 6713
= 6714 25
= 6713 1
+ 6271 6274
+ 6270 6717
+ 1 6718
+ 6272 6719
+ 6290 6662
+ 6289 6721
+ 5 6722
+ 6291 6723
= 6724 1
+ 6272 6718
+ 1 6726
+ 6291 6722
+ 5 6728
= 6729 8
= 6728 1
+ 6272 6717
+ 6270 6732
+ 6291 6721
+ 6289 6734
= 6735 6310
+ 6291 6317
+ 6291 1
+ 6290 6738
= 6737 6739
+ 6330 1
+ 5 6741
= 6333 6742
all 6743
spec 34 6272 1206
spec 6744 6271 6745
spec 6740 6274 6746
refl 6733
law 6748
subst 6736 6732 6667 6747 6749
+ 6291 6310
+ 6289 6738
= 6751 6752
spec 6744 6270 6745
spec 6753 6717 6754
subst 6731 6733 6668 6750 6755
refl 6727
law 6757
subst 6730 6726 6668 6756 6758
+ 6291 8
+ 5 6738
= 6760 6761
spec 6744 1 6745
spec 6762 6718 6763
subst 6725 6727 6669 6759 6764
+ 6274 6405
+ 6272 6766
+ 6662 6408
+ 6291 6768
= 6769 6738
= 6768 1
+ 6271 112
+ 6270 6772
+ 1 6773
+ 6273 6774
+ 6290 127
+ 6289 6776
+ 5 6777
+ 6292 6778
= 6779 1
+ 6273 6773
+ 1 6781
+ 6292 6777
+ 5 6783
= 6784 8
= 6783 1
+ 6273 6772
+ 6270 6787
+ 6292 6776
+ 6289 6789
= 6790 6310
+ 6292 6317
+ 6290 6326
= 6792 6793
* 112 361
+ 6795 8
+ 6795 1
+ 5 6797
= 6796 6798
all 6799
spec 34 6273 1206
spec 6800 6271 6801
spec 6794 112 6802
refl 6788
law 6804
subst 6791 6787 6717 6803 6805
+ 6292 6310
+ 6289 6326
= 6807 6808
spec 6800 6270 6801
spec 6809 6772 6810
subst 6786 6788 6718 6806 6811
refl 6782
law 6813
subst 6785 6781 6718 6812 6814
+ 6292 8
+ 5 6326
= 6816 6817
spec 6800 1 6801
spec 6818 6773 6819
subst 6780 6782 6719 6815 6820
+ 112 6405
+ 6273 6822
+ 127 6408
+ 6292 6824
= 6825 6326
= 6824 1
+ 112 6404
+ 1 6828
+ 127 6407
+ 5 6830
= 6831 8
= 6830 1
+ 112 6271
+ 6270 6834
+ 127 6290
+ 6289 6836
= 6837 6310
spec 2566 6271 2567
refl 6835
law 6840
subst 6838 6834 6772 6839 6841
+ 127 6310
+ 6289 128
= 6843 6844
spec 2578 6270 2579
spec 6845 6271 6846
subst 6833 6835 6773 6842 6847
refl 6829
law 6849
subst 6832 6828 6773 6848 6850
spec 2578 1 2579
spec 2245 6404 6852
subst 6827 6829 6774 6851 6853
refl 6823
law 6855
subst 6826 6822 6774 6854 6856
+ 6662 1
+ 6292 128
= 6858 6859
+ 6795 5
+ 6861 1
= 6862 6796
all 6863
spec 23 6273 1206
spec 6864 112 6865
spec 6860 6405 6866
subst 6771 6823 6775 6857 6867
subst 6771 6775 6719 6821 6868
refl 6767
law 6870
subst 6770 6766 6719 6869 6871
+ 6663 1
+ 6291 6858
= 6873 6874
spec 6335 6274 6336
spec 6875 6405 6876
subst 6716 6767 6720 6872 6877
subst 6716 6720 6669 6765 6878
refl 6712
law 6880
subst 6715 6711 6669 6879 6881
+ 6664 1
+ 17 6873
= 6883 6884
spec 6347 6275 6348
spec 6885 6405 6886
subst 6666 6712 6670 6882 6887
subst 6666 6670 6279 6710 6888
+ 6276 6006
+ 6664 6259
= 6891 6883
= 6259 1
* 6397 1
* 6401 5
= 6895 1
* 6396 1
+ 55 6897
* 6400 5
+ 342 6899
= 6900 1
+ 1 6897
+ 5 6899
= 6903 8
= 6899 1
* 6269 1
+ 6906 6604
* 6288 5
* 470 5
+ 6908 6909
= 6910 1
+ 6270 6604
+ 6289 6909
= 6913 6310
* 470 1
= 6915 6617
spec 66 225 1206
spec 6916 1 6917
refl 6912
law 6919
subst 6914 6604 6271 6918 6920
+ 1 6909
= 6910 6922
= 6908 1
* 127 6271
* 225 6290
= 6926 1
* 1 127
* 6928 225
* 6273 1
* 5 6604
= 6930 6931
spec 86 1 1206
spec 85 127 6933
spec 6932 225 6934
* 127 1
* 6936 225
* 225 5
* 6938 470
= 6939 6617
= 6604 6271
spec 66 127 1206
spec 6941 1 6942
refl 6937
law 6944
subst 6940 6936 6928 6943 6945
= 1 6939
* 6938 1
* 225 59
= 6948 6949
* 6909 1
* 470 59
= 6951 6952
all 6953
spec 86 127 1206
spec 6954 1 6955
spec 6950 225 6956
subst 6947 6937 6925 6957 6945
subst 6927 6937 6929 6946 6958
subst 6927 6929 6270 6935 6959
* 127 6604
* 225 6909
= 6962 6604
refl 6961
law 6964
subst 6963 6604 6271 6918 6965
* 6288 1
* 225 6915
= 6967 6968
spec 6954 225 6955
spec 6969 1 6970
subst 6924 6961 6925 6966 6971
subst 6924 6925 6270 6960 6972
refl 6907
law 6974
subst 6923 6906 6270 6973 6975
subst 6911 6912 6404 6921 6976
* 6400 1
+ 6967 6915
= 6978 6979
* 6560 1
* 6329 1
+ 6982 59
= 6981 6983
all 6984
spec 80 6269 1206
spec 6985 225 6986
spec 6980 1 6987
subst 6905 6907 6404 6977 6988
refl 6902
law 6990
subst 6904 6897 6404 6989 6991
+ 1 6899
= 6900 6993
spec 56 1 1206
refl 6898
law 6996
subst 6994 55 1 6995 6997
subst 6901 6902 6405 6992 6998
* 6401 1
+ 55 6978
= 7000 7001
spec 6611 6396 6612
spec 7002 1 7003
subst 6896 6898 6405 6999 7004
= 6259 64
subst 7006 5179 6397 6645 6262
subst 6893 6894 6405 7005 7007
refl 6890
law 7009
subst 6892 6006 6405 7008 7010
+ 1 6259
= 6267 7012
= 6255 1
= 6255 2565
= 6254 1
= 6254 70
refl 6248
law 7018
subst 7017 5179 6397 6645 7019
subst 7016 6431 6283 6477 7020
refl 6249
law 7022
subst 7015 6248 6283 7021 7023
subst 7014 6313 6276 6351 7024
+ 6249 6006
refl 7026
law 7027
subst 7013 6249 6276 7025 7028
subst 6268 6890 6661 7011 7029
subst 6268 6661 6279 6889 7030
subst 6268 6279 6242 6660 7031
subst 6257 6006 17 6266 7032
subst 6247 6249 470 6253 7033
mp 6243 6244 7034
intro 7035
mp 6240 1206 7036
intro 7037
gen 7038
mp 6234 1206 7039
intro 7040
dne 7041
mp 6231 1206 7042
intro 7043
gen 7044
mp 317 6227 7045
intro 7046
dne 7047
mp 830 6221 7048
intro 7049
intro 7050
intro 7051
gen 7052
gen 7053
gen 7054
gen 7055
gen 7056
mp 840 6214 7057
intro 7058
* 127 112
+ 7060 17
* 936 7061
+ 112 7062
= 7063 1
* 5 112
* 1 7065
* 17 112
* 1 7067
* 112 112
* 17 7069
* 1 7070
+ 17 7067
+ 5 7072
+ 7071 7073
+ 7068 7074
+ 7066 7075
+ 64 7076
* 5 7061
+ 7078 112
* 7079 223
+ 7080 17
= 1 7081
= 7081 1
+ 7071 7072
+ 7068 7084
+ 7066 7085
+ 64 7086
+ 7087 5
* 5 17
* 17 127
* 5 7090
* 112 127
* 5 7092
* 127 127
* 112 7094
* 5 7095
+ 112 7092
+ 7096 7097
+ 7093 7098
+ 7091 7099
+ 7089 7100
+ 7101 17
= 7102 1
+ 7086 5
+ 64 7104
+ 7100 17
+ 7089 7106
+ 7089 1
= 7107 7108
= 7106 1
+ 7085 5
+ 7066 7111
+ 7099 17
+ 7091 7113
+ 7091 1
= 7114 7115
= 7113 1
+ 7084 5
+ 7068 7118
+ 7098 17
+ 7093 7120
+ 7093 1
= 7121 7122
= 7120 1
+ 7072 5
+ 7071 7125
+ 7097 17
+ 7096 7127
+ 7096 1
= 7128 7129
= 7127 1
+ 5 7067
+ 17 7132
+ 112 25
+ 17 113
= 7134 7135
spec 2246 5 2247
spec 7136 7067 7137
+ 7067 5
+ 17 7139
+ 7092 17
+ 112 7141
= 7142 113
+ 7092 1
+ 1 7092
= 7144 7145
spec 15 7067 1206
spec 7146 5 7147
refl 7140
law 7149
subst 7143 7139 7132 7148 7150
+ 7097 1
+ 112 7144
= 7152 7153
spec 2268 7067 2269
spec 7154 5 7155
subst 7131 7140 7133 7151 7156
subst 7131 7133 7073 7138 7157
refl 7126
law 7159
subst 7130 7125 7073 7158 7160
+ 7098 1
+ 7096 7152
= 7162 7163
* 225 225
* 127 7165
* 17 7166
+ 7167 5
+ 7168 1
+ 7167 8
= 7169 7170
all 7171
spec 23 7071 1206
spec 7172 7072 7173
spec 7164 5 7174
subst 7124 7126 7074 7161 7175
refl 7119
law 7177
subst 7123 7118 7074 7176 7178
+ 7099 1
+ 7093 7162
= 7180 7181
* 17 6269
+ 7183 5
+ 7184 1
+ 7183 8
= 7185 7186
all 7187
spec 23 7068 1206
spec 7188 7084 7189
spec 7182 5 7190
subst 7117 7119 7075 7179 7191
refl 7112
law 7193
subst 7116 7111 7075 7192 7194
+ 7100 1
+ 7091 7180
= 7196 7197
* 112 225
* 17 7199
+ 7200 5
+ 7201 1
+ 7200 8
= 7202 7203
all 7204
spec 23 7066 1206
spec 7205 7085 7206
spec 7198 5 7207
subst 7110 7112 7076 7195 7208
refl 7105
law 7210
subst 7109 7104 7076 7209 7211
+ 7101 1
+ 7089 7196
= 7213 7214
+ 7139 1
+ 7067 8
= 7216 7217
all 7218
spec 23 64 1206
spec 7219 7086 7220
spec 7215 5 7221
subst 7103 7105 7077 7212 7222
= 7081 42
= 7080 1
+ 7068 17
+ 64 7226
* 7227 2302
+ 7093 112
+ 7089 7229
* 7230 2238
= 7231 1
+ 64 7066
+ 7233 7085
+ 7089 7091
+ 7235 1
+ 7089 7115
= 7236 7237
spec 7219 7066 7220
spec 7238 7085 7239
* 64 2302
* 7226 2302
+ 7241 7242
* 7089 2238
* 7229 2238
+ 7244 7245
= 7246 1
+ 7233 7242
+ 7235 7245
= 7249 7236
= 7245 1
+ 7068 7071
+ 7252 7072
+ 7093 7096
+ 7254 1
+ 7093 7129
= 7255 7256
spec 7188 7071 7189
spec 7257 7072 7258
* 7068 2302
* 17 2302
+ 7260 7261
* 7093 2238
* 112 2238
+ 7263 7264
= 7265 1
+ 7252 7261
+ 7254 7264
= 7268 7255
= 7264 1
+ 6444 7067
* 112 51
+ 7272 7092
= 7273 7145
spec 53 17 1206
refl 7271
law 7276
subst 7274 6444 17 7275 7277
* 112 341
+ 7272 671
= 7279 7280
* 127 8
* 127 5
+ 7283 6936
= 7282 7284
all 7285
spec 74 17 1206
spec 7286 51 7287
spec 7281 112 7288
subst 7270 7271 7072 7278 7289
refl 7267
law 7291
subst 7269 7261 7072 7290 7292
+ 1 7264
= 7265 7294
= 7263 1
* 7068 51
* 7068 112
+ 7297 7298
* 7093 51
* 7093 127
+ 7300 7301
= 7302 1
+ 7068 7298
+ 7093 7301
= 7305 7122
= 7301 1
* 7067 112
* 1 7308
* 7092 127
* 5 7310
= 7311 59
* 7092 1
* 112 6936
= 7313 7314
* 7283 1
* 127 59
= 7316 7317
all 7318
spec 86 17 1206
spec 7319 112 7320
spec 7315 112 7321
refl 7309
law 7323
subst 7312 7308 7070 7322 7324
* 7093 1
* 5 7313
= 7326 7327
spec 85 7067 6933
spec 7328 112 7329
subst 7307 7309 7071 7325 7330
refl 7304
law 7332
subst 7306 7298 7071 7331 7333
+ 1 7301
= 7302 7335
spec 53 7068 1206
refl 7299
law 7338
subst 7336 7297 7068 7337 7339
subst 7303 7304 7252 7334 7340
* 7093 341
+ 7300 7326
= 7342 7343
* 7183 8
* 7183 5
* 7183 1
+ 7346 7347
= 7345 7348
all 7349
spec 74 7068 1206
spec 7350 51 7351
spec 7344 112 7352
subst 7296 7299 7252 7341 7353
refl 7262
law 7355
subst 7295 7260 7252 7354 7356
subst 7266 7267 7253 7293 7357
* 7229 1
+ 7326 671
= 7359 7360
* 7184 1
+ 7347 59
= 7362 7363
all 7364
spec 80 7068 1206
spec 7365 17 7366
spec 7361 2302 7367
subst 7251 7262 7253 7358 7368
subst 7251 7253 7085 7259 7369
refl 7248
law 7371
subst 7250 7242 7085 7370 7372
+ 1 7245
= 7246 7374
= 7244 1
* 64 51
* 64 112
+ 7377 7378
* 7089 51
* 7089 127
+ 7380 7381
= 7382 1
+ 64 7378
+ 7089 7381
= 7385 7108
* 7089 1
* 5 70
= 7387 7388
spec 85 5 6933
spec 7389 112 7390
refl 7384
law 7392
subst 7386 7378 7066 7391 7393
+ 1 7381
= 7382 7395
spec 53 64 1206
refl 7379
law 7398
subst 7396 7377 64 7397 7399
subst 7383 7384 7233 7394 7400
* 7089 341
+ 7380 7387
= 7402 7403
* 7067 8
* 7067 5
* 7067 1
+ 7406 7407
= 7405 7408
all 7409
spec 74 64 1206
spec 7410 51 7411
spec 7404 112 7412
subst 7376 7379 7233 7401 7413
refl 7243
law 7415
subst 7375 7241 7233 7414 7416
subst 7247 7248 7234 7373 7417
* 7230 1
+ 7387 7359
= 7419 7420
* 7139 1
+ 7407 59
= 7422 7423
all 7424
spec 80 64 1206
spec 7425 7226 7426
spec 7421 2302 7427
subst 7232 7243 7234 7418 7428
subst 7232 7234 7087 7240 7429
* 7227 246
* 7230 223
= 7432 7419
= 223 1
= 1 2250
= 2250 1
= 6623 193
add0 112
law 7438
refl 2335
law 7440
subst 7437 2334 112 7439 7441
addS 112 0
law 7443
subst 7436 2335 246 7442 7444
refl 2330
law 7446
subst 7435 2330 246 7445 7447
subst 7434 2330 2302 2598 7448
refl 7431
law 7450
subst 7433 246 2302 7449 7451
* 1 223
= 7080 7453
= 7079 1
+ 64 7068
+ 7456 17
+ 7089 7093
+ 7458 1
+ 7089 7122
= 7459 7460
spec 7219 7068 7220
spec 7461 17 7462
= 7079 2326
= 7078 1
* 1 7132
* 5 25
+ 7089 59
= 7467 7468
spec 73 5 6495
spec 7469 7067 7470
= 7078 59
= 7061 1
= 7061 42
= 6936 6928
spec 66 112 1206
spec 7475 17 7476
refl 809
law 7478
subst 7474 727 7067 7477 7479
subst 7473 7139 7132 7148 7480
refl 812
law 7482
subst 7472 809 7132 7481 7483
subst 7465 7466 7456 7471 7484
refl 813
law 7486
subst 7464 812 7456 7485 7487
subst 7455 7457 7227 7463 7488
refl 814
law 7490
subst 7454 813 7227 7489 7491
subst 7225 7431 7228 7452 7492
subst 7225 7228 7087 7430 7493
refl 815
law 7495
subst 7224 814 7087 7494 7496
subst 7083 7088 7077 7223 7497
subst 7082 815 7077 7498 7496
+ 7071 7132
+ 7068 7500
+ 7066 7501
+ 64 7502
+ 17 7503
+ 17 7092
+ 7096 7505
+ 7093 7506
+ 7091 7507
+ 7089 7508
+ 112 7509
= 7510 1
+ 17 7502
+ 64 7512
+ 112 7508
+ 7089 7514
= 7515 7108
= 7514 1
+ 17 7501
+ 7066 7518
+ 112 7507
+ 7091 7520
= 7521 7115
= 7520 1
+ 17 7500
+ 7068 7524
+ 112 7506
+ 7093 7526
= 7527 7122
= 7526 1
+ 7071 7133
+ 112 7505
+ 7096 7531
= 7532 7129
refl 7530
law 7534
subst 7533 7133 7073 7138 7535
+ 112 7129
+ 7096 113
= 7537 7538
spec 2246 7071 2247
spec 7539 7132 7540
subst 7529 7530 7074 7536 7541
refl 7525
law 7543
subst 7528 7524 7074 7542 7544
+ 112 7122
+ 7093 113
= 7546 7547
spec 2246 7068 2247
spec 7548 7500 7549
subst 7523 7525 7075 7545 7550
refl 7519
law 7552
subst 7522 7518 7075 7551 7553
+ 112 7115
+ 7091 113
= 7555 7556
spec 2246 7066 2247
spec 7557 7501 7558
subst 7517 7519 7076 7554 7559
refl 7513
law 7561
subst 7516 7512 7076 7560 7562
+ 112 7108
+ 7089 113
= 7564 7565
spec 2246 64 2247
spec 7566 7502 7567
subst 7511 7513 7077 7563 7568
= 7063 113
= 7062 1
* 1 112
+ 1 7572
+ 51 7573
* 7574 7132
* 5 127
+ 5 7576
+ 51 7577
* 7578 7505
= 7579 1
+ 7066 7252
+ 64 7581
+ 7132 7582
+ 7091 7254
+ 7089 7584
+ 7505 7585
= 7586 1
+ 7071 7067
+ 7068 7588
+ 7066 7589
+ 64 7590
+ 5 7591
+ 7096 7092
+ 7093 7593
+ 7091 7594
+ 7089 7595
+ 17 7596
= 7597 1
+ 5 7590
+ 64 7599
+ 17 7595
+ 7089 7601
= 7602 7108
= 7601 1
+ 5 7589
+ 7066 7605
+ 17 7594
+ 7091 7607
= 7608 7115
= 7607 1
+ 5 7588
+ 7068 7611
+ 17 7593
+ 7093 7613
= 7614 7122
+ 17 7129
+ 7096 25
= 7616 7617
spec 6692 7071 6693
spec 7618 7067 7619
refl 7612
law 7621
subst 7615 7611 7500 7620 7622
+ 17 7122
+ 7093 25
= 7624 7625
spec 6692 7068 6693
spec 7626 7588 7627
subst 7610 7612 7501 7623 7628
refl 7606
law 7630
subst 7609 7605 7501 7629 7631
+ 17 7115
+ 7091 25
= 7633 7634
spec 6692 7066 6693
spec 7635 7589 7636
subst 7604 7606 7502 7632 7637
refl 7600
law 7639
subst 7603 7599 7502 7638 7640
+ 17 7108
+ 7089 25
= 7642 7643
spec 6692 64 6693
spec 7644 7590 7645
subst 7598 7600 7503 7641 7646
+ 7067 7582
+ 5 7648
+ 7092 7585
+ 17 7650
= 7651 25
= 7650 1
+ 7067 7581
+ 64 7654
+ 7092 7584
+ 7089 7656
= 7657 7108
= 7656 1
+ 7067 7252
+ 7066 7660
+ 7092 7254
+ 7091 7662
= 7663 7115
= 7662 1
+ 7067 7071
+ 7068 7666
+ 7092 7096
+ 7093 7668
= 7669 7122
spec 7146 7071 7147
refl 7667
law 7672
subst 7670 7666 7588 7671 7673
+ 7092 7122
+ 7093 7144
= 7675 7676
+ 6269 8
+ 6269 1
+ 5 7679
= 7678 7680
all 7681
spec 34 7067 1206
spec 7682 7068 7683
spec 7677 7071 7684
subst 7665 7667 7589 7674 7685
refl 7661
law 7687
subst 7664 7660 7589 7686 7688
+ 7092 7115
+ 7091 7144
= 7690 7691
spec 7682 7066 7683
spec 7692 7252 7693
subst 7659 7661 7590 7689 7694
refl 7655
law 7696
subst 7658 7654 7590 7695 7697
+ 7092 7108
+ 7089 7144
= 7699 7700
spec 7682 64 7683
spec 7701 7581 7702
subst 7653 7655 7591 7698 7703
refl 7649
law 7705
subst 7652 7648 7591 7704 7706
+ 7505 1
+ 17 7144
= 7708 7709
spec 6347 7067 6348
spec 7710 7582 7711
subst 7587 7649 7592 7707 7712
subst 7587 7592 7503 7647 7713
* 51 7132
* 7573 7132
+ 7715 7716
* 51 7505
* 7577 7505
+ 7718 7719
= 7720 1
+ 7132 7716
+ 7505 7719
= 7723 7708
= 7719 1
+ 7066 7071
+ 7456 7726
+ 7091 7096
+ 7458 7728
= 7729 1
+ 7068 7726
+ 64 7731
+ 7093 7728
+ 7089 7733
= 7734 7108
+ 7093 7115
+ 7091 7122
= 7736 7737
+ 7183 1
+ 5 7739
= 7186 7740
all 7741
spec 34 7068 1206
spec 7742 7066 7743
spec 7738 7071 7744
refl 7732
law 7746
subst 7735 7731 7581 7745 7747
spec 7461 7726 7462
subst 7730 7732 7582 7748 7749
* 7572 7132
+ 7466 7751
* 5 7505
* 7576 7505
+ 7753 7754
= 7755 1
+ 7456 7751
+ 7458 7754
= 7758 7459
= 7754 1
* 7572 5
* 7572 7067
+ 7761 7762
* 7576 17
* 7576 7092
+ 7764 7765
= 7766 1
+ 7066 7762
+ 7091 7765
= 7769 7115
= 7765 1
* 112 7067
* 1 7772
* 127 7092
* 5 7774
= 7775 59
= 7774 1
* 727 112
* 7060 127
= 7779 6928
refl 7778
law 7781
subst 7780 727 7067 7477 7782
= 1 7779
* 7060 1
* 127 671
= 7785 7786
all 6950
spec 86 112 1206
spec 7788 17 7789
spec 7787 112 7790
subst 7784 7778 7772 7791 7782
subst 7777 7778 7308 7783 7792
subst 7777 7308 7070 7322 7793
refl 7773
law 7795
subst 7776 7772 7070 7794 7796
* 7576 1
* 5 6936
= 7798 7799
spec 85 112 6933
spec 7800 7067 7801
subst 7771 7773 7071 7797 7802
refl 7768
law 7804
subst 7770 7762 7071 7803 7805
+ 1 7765
= 7766 7807
= 7764 1
* 1 148
* 5 146
= 7811 59
spec 7475 5 7476
refl 7810
law 7814
subst 7812 148 7065 7813 7815
spec 7800 5 7801
subst 7809 7810 7066 7816 7817
refl 7763
law 7819
subst 7808 7761 7066 7818 7820
subst 7767 7768 7726 7806 7821
* 7576 25
+ 7764 7798
= 7823 7824
* 17 225
* 7826 8
* 7826 5
* 7826 1
+ 7828 7829
= 7827 7830
all 7831
spec 74 7572 1206
spec 7832 5 7833
spec 7825 7067 7834
subst 7760 7763 7726 7822 7835
refl 7757
law 7837
subst 7759 7751 7726 7836 7838
+ 1 7754
= 7755 7840
refl 7752
law 7842
subst 7841 7466 7456 7471 7843
subst 7756 7757 7727 7839 7844
* 7577 1
+ 59 7798
= 7846 7847
spec 79 7572 6521
spec 7848 7132 7849
subst 7725 7752 7727 7845 7850
subst 7725 7727 7582 7750 7851
refl 7722
law 7853
subst 7724 7716 7582 7852 7854
+ 1 7719
= 7720 7856
= 7718 1
* 51 7067
+ 342 7859
* 51 7092
+ 3371 7861
= 7862 1
+ 5 7859
+ 17 7861
= 7865 25
spec 56 7067 1206
refl 7864
law 7868
subst 7866 7859 7067 7867 7869
+ 1 7861
= 7862 7871
spec 56 5 1206
refl 7860
law 7874
subst 7872 342 5 7873 7875
subst 7863 7864 7132 7870 7876
* 51 25
+ 3371 55
= 7878 7879
* 51 8
+ 342 55
= 7881 7882
all 7883
spec 74 51 1206
spec 7884 5 7885
spec 7880 7067 7886
subst 7858 7860 7132 7877 7887
refl 7717
law 7889
subst 7857 7715 7132 7888 7890
subst 7721 7722 7583 7855 7891
* 7578 1
+ 55 7846
= 7893 7894
spec 6611 7573 6612
spec 7895 7132 7896
subst 7580 7717 7583 7892 7897
subst 7580 7583 7503 7714 7898
* 7574 809
* 7578 7061
= 7901 7893
refl 7900
law 7903
subst 7902 809 7132 7481 7904
* 1 7061
= 7062 7906
= 936 1
+ 7573 51
+ 7577 51
= 7910 1
+ 51 7572
+ 1 7912
+ 5 341
+ 51 8
= 7914 7915
spec 34 1 1206
spec 33 51 7917
spec 7916 7572 7918
+ 7572 51
+ 1 7920
+ 7576 51
+ 5 7922
= 7923 8
+ 7576 1
+ 1 7576
= 7925 7926
spec 15 7572 1206
spec 7927 51 7928
refl 7921
law 7930
subst 7924 7920 7912 7929 7931
+ 7577 1
+ 5 7925
= 7933 7934
spec 22 7572 6390
spec 7935 51 7936
subst 7911 7921 7913 7932 7937
subst 7911 7913 7574 7919 7938
s 7573
= 1 7910
+ 7573 0
s 7942
+ 7577 0
s 7944
= 7945 193
add0 7573
law 7947
refl 7943
law 7949
subst 7946 7942 7573 7948 7950
addS 7573 0
law 7952
subst 7911 7943 7940 7951 7953
refl 7909
law 7955
subst 7941 7909 7940 7954 7956
= 936 193
= 231 1
* 2302 1
* 2238 5
= 7961 1
+ 55 671
+ 342 7283
= 7964 1
+ 1 671
+ 5 7283
= 7967 8
spec 7475 1 7476
refl 7966
law 7970
subst 7968 671 7572 7969 7971
+ 1 7283
= 7964 7973
refl 7963
law 7975
subst 7974 55 1 6995 7976
subst 7965 7966 7573 7972 7977
* 2238 1
+ 55 6936
= 7979 7980
spec 6611 112 6612
spec 7981 1 7982
subst 7962 7963 7573 7978 7983
= 231 64
refl 251
law 7986
subst 7985 246 2302 7449 7987
subst 7959 7960 7573 7984 7988
refl 808
law 7990
subst 7958 251 7573 7989 7991
subst 7908 7940 7909 7957 7992
subst 7908 7909 7574 7939 7993
refl 810
law 7995
subst 7907 808 7574 7994 7996
subst 7571 7900 7575 7905 7997
subst 7571 7575 7503 7899 7998
refl 811
law 8000
subst 7570 810 7503 7999 8001
subst 7064 7504 7077 7569 8002
subst 7064 7077 815 7499 8003
gen 8004
gen 8005
gen 8006
gen 8007
mp 820 7059 8008
intro 8009
imp 789 5796
all 8011
imp 8012 89
all 8013
imp 8014 89
imp 204 8015
all 8016
spec 8016 1 1206
spec 92 1 1206
mp 92 8018 8019
intro 8020
imp 263 5796
all 8022
imp 8023 89
all 8024
imp 8025 89
imp 219 8026
imp 8016 8027
all 8028
= 7 0
imp 8030 89
all 8031
imp 8032 89
imp 8033 798
all 8034
imp 8035 89
all 8036
imp 8037 89
imp 97 8038
ind 8016
* 6 112
s 8041
* 8042 1
* 279 0
s 8044
= 8043 8045
imp 8046 89
all 8047
imp 8048 89
imp 8033 8049
all 8050
spec 8036 0 1206
spec 181 1 1206
imp 97 186
imp 360 8054
spec 2508 0 2509
spec 8055 1 8056
mp 8033 8057 1206
spec 97 1 1206
mp 97 8058 8059
mp 180 8053 8060
intro 8061
dne 8062
intro 8063
gen 8064
mp 8051 8052 8065
intro 8066
intro 8067
mp 8039 8040 8068
spec 5729 5 5730
mp 102 8070 2485
mp 219 8071 1206
mp 204 1206 8072
= 7 223
imp 8074 89
all 8075
imp 8076 89
* 5210 17
s 8078
= 5806 8079
imp 8080 89
all 8081
imp 8082 89
imp 8077 8083
all 8084
imp 8085 89
all 8086
imp 8087 89
* 754 5
= 8089 6007
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
all 8094
= 113 112
imp 8096 89
all 8097
imp 8098 89
* 860 5
= 8100 6019
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 5787 8107
imp 2394 8108
imp 5208 8109
imp 5205 8110
imp 4753 365
imp 662 8112
all 8113
* 955 5
s 6045
= 8115 8116
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
imp 219 8123
imp 5335 8124
imp 8114 8125
imp 5254 8126
all 8127
= 341 361
imp 8129 89
all 8130
imp 8131 89
imp 742 480
imp 662 8133
all 8134
* 987 5
* 4461 1
s 8137
= 8136 8138
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 219 8145
imp 749 8146
imp 8135 8147
imp 8132 8148
all 8149
all 8150
spec 770 112 1206
spec 8151 17 8152
spec 8128 17 8153
spec 8111 5 8154
mp 738 8155 1206
mp 745 8156 1206
spec 92 17 1206
mp 8099 8157 8158
mp 1008 8159 1206
= 7 226
imp 8161 89
all 8162
imp 8163 89
* 6150 17
s 8165
= 6182 8166
imp 8167 89
all 8168
imp 8169 89
imp 8164 8170
all 8171
imp 8172 89
all 8173
imp 8174 89
= 7 471
imp 8176 89
all 8177
imp 8178 89
* 5478 1
* 5509 17
s 8181
= 8180 8182
imp 8183 89
all 8184
imp 8185 89
imp 8179 8186
all 8187
imp 8188 89
all 8189
imp 8190 89
* 127 8166
+ 8192 17
* 6150 8193
s 8194
= 6182 8195
imp 8196 89
all 8197
imp 8198 89
imp 8164 8199
all 8200
* 17 6007
+ 8202 1
spec 8189 8203 1206
* 987 1
= 8205 5
imp 8206 89
all 8207
imp 8208 89
s 6259
* 5860 8210
* 112 8210
+ 8212 5
* 5210 8213
s 8214
= 1 8195
* 6150 1
s 8217
* 127 8218
+ 8219 1
* 6150 8220
s 8221
* 6152 8218
= 8222 8223
* 5509 1
s 8225
* 5 8226
+ 8227 1
* 5509 8228
s 8229
* 5509 5
s 8231
* 8232 8226
= 8230 8233
all 8234
spec 781 5210 1206
spec 8235 112 8236
spec 8224 5 8237
refl 8215
law 8239
subst 8216 8215 8211 8238 8240
= 1 127
imp 8242 89
* 6152 8166
= 6182 8244
imp 8245 89
all 8246
imp 8247 89
* 5509 225
s 8249
= 8205 8250
imp 8251 89
all 8252
imp 8253 89
* 8250 5
= 8205 8255
imp 8256 89
all 8257
imp 8258 89
imp 8254 8259
= 6102 17
imp 8261 89
all 8262
imp 8263 89
= 6102 69
imp 8265 89
all 8266
imp 8267 89
imp 8264 8268
all 8269
* 193 470
s 8271
spec 682 8272 1206
spec 8270 5860 8273
spec 8260 8210 8274
= 7 225
imp 8276 89
all 8277
imp 8278 89
= 8180 8250
imp 8280 89
all 8281
imp 8282 89
imp 6179 8283
spec 8284 1 1206
spec 210 1 1206
spec 209 127 8286
spec 685 1 1206
spec 684 127 8288
mp 8164 8289 1206
mp 4608 8287 8290
mp 8243 8291 1206
mp 8279 8285 8292
mp 6186 8275 8293
mp 8248 1206 8294
intro 8295
* 5509 112
s 8297
* 8250 8298
= 8180 8299
imp 8300 89
all 8301
imp 8302 89
subst 1123 1 127 1206 1214
* 471 476
s 8305
* 8306 1
= 8307 5
imp 8308 89
all 8309
imp 8310 89
* 8210 5860
= 1 8244
* 6152 1
* 1 6152
= 8314 8315
spec 66 5860 1206
spec 8316 8210 8317
refl 8211
law 8319
subst 8313 8211 8312 8318 8320
* 4431 1
= 8322 8166
imp 8323 89
all 8324
imp 8325 89
= 8307 8298
imp 8327 89
all 8328
imp 8329 89
* 8298 5
= 8307 8331
imp 8332 89
all 8333
imp 8334 89
imp 8330 8335
* 1085 525
s 8337
* 8338 1
= 8339 17
imp 8340 89
all 8341
imp 8342 89
= 8339 69
imp 8344 89
all 8345
imp 8346 89
imp 8343 8347
all 8348
spec 682 4402 1206
spec 8349 8210 8350
spec 8336 5860 8351
* 4402 17
= 8353 8210
spec 8324 17 1206
mp 8354 8355 1206
intro 8356
mp 8326 8352 8357
subst 8311 8312 8211 8321 8358
subst 8303 127 1 8304 8359
mp 8248 1206 8360
intro 8361
mp 8243 8296 8362
intro 8363
dne 8364
subst 8209 8211 8215 8241 8365
intro 8366
gen 8367
mp 8201 8204 8368
intro 8369
mp 8191 1206 8370
intro 8371
gen 8372
mp 8092 1206 8373
intro 8374
dne 8375
mp 8175 1206 8376
intro 8377
gen 8378
mp 8095 8160 8379
intro 8380
dne 8381
mp 8088 1206 8382
intro 8383
gen 8384
mp 8014 8073 8385
intro 8386
dne 8387
intro 8388
intro 8389
gen 8390
mp 8029 8069 8391
mp 8017 8021 8392
intro 8393
intro 8394
gen 8395
gen 8396
mp 807 8010 8397
intro 8398
s 148
* 17 8400
+ 8401 5
* 112 8402
s 8403
= 8404 1
* 17 17
* 5 8406
* 1 8407
* 1 17
+ 8409 7089
+ 8408 8410
+ 51 8411
s 727
* 8413 8400
= 1 8414
= 8414 1
+ 51 7089
+ 51 8409
* 8417 8418
+ 51 7067
+ 51 7065
* 8420 8421
= 8422 1
+ 8408 7089
+ 8418 8424
* 5 7070
+ 8426 7067
+ 8421 8427
= 8428 1
+ 8409 8424
+ 51 8430
+ 7065 8427
+ 51 8432
= 8433 341
+ 8426 1
+ 7065 8435
+ 7065 1
+ 8426 8437
= 8436 8438
+ 7090 8
+ 7090 1
+ 5 8441
= 8440 8442
all 8443
spec 34 8409 1206
spec 8444 8408 8445
spec 8439 7089 8446
refl 8431
law 8448
subst 8434 8430 8411 8447 8449
+ 8421 1
+ 51 8437
= 8451 8452
+ 6607 1
= 8454 7915
all 8455
spec 23 51 1206
spec 8456 8409 8457
spec 8453 8424 8458
subst 8429 8431 8412 8450 8459
* 51 8418
* 7089 8418
+ 8461 8462
* 51 8421
* 7067 8421
+ 8464 8465
= 8466 1
+ 8418 8462
+ 8421 8465
= 8469 8451
= 8465 1
+ 7089 8408
+ 7067 1
+ 1 7067
= 8473 8474
spec 15 7089 1206
spec 8475 8408 8476
* 7089 8409
+ 7380 8478
* 7067 51
* 7067 7065
+ 8480 8481
= 8482 1
+ 7089 8478
+ 7067 8481
= 8485 8473
= 8481 1
* 1 8406
* 5 8488
* 5 7069
* 17 8490
= 8491 1
* 64 8406
spec 7389 8406 7390
* 59 8406
* 69 7069
* 1 7069
= 8496 8497
= 70 8409
spec 66 5 1206
spec 8499 1 8500
refl 8495
law 8502
subst 8498 59 64 8501 8503
= 1 8496
* 148 1
* 112 59
= 8506 8507
all 8508
spec 86 5 1206
spec 8509 1 8510
spec 84 8406 8511
subst 8505 8495 8489 8512 8503
subst 8492 8495 8493 8504 8513
subst 8492 8493 8408 8494 8514
* 17 8409
* 5 8516
* 112 7065
* 17 8518
= 8519 70
= 8518 1
* 8409 17
* 7065 1
* 5 671
= 8523 8524
spec 85 17 6933
spec 8525 17 8526
* 70 17
* 148 112
= 8529 7572
= 671 7572
spec 66 17 1206
spec 8531 1 8532
refl 8528
law 8534
subst 8530 70 8409 8533 8535
= 1 8529
spec 7319 1 7320
spec 8508 17 8538
subst 8537 8528 8516 8539 8535
subst 8521 8528 8522 8536 8540
subst 8521 8522 8488 8527 8541
refl 8517
law 8543
subst 8520 8516 8488 8542 8544
* 17 671
= 7407 8546
spec 8509 17 8510
spec 8547 8409 8548
subst 8487 8517 8489 8545 8549
subst 8487 8489 8408 8515 8550
refl 8484
law 8552
subst 8486 8478 8408 8551 8553
+ 1 8481
= 8482 8555
spec 53 7089 1206
refl 8479
law 8558
subst 8556 7380 7089 8557 8559
subst 8483 8484 8472 8554 8560
* 7067 341
+ 8480 7407
= 8562 8563
* 7092 8
* 7092 5
+ 8566 7313
= 8565 8567
all 8568
spec 74 7089 1206
spec 8569 51 8570
spec 8564 8409 8571
subst 8471 8479 8472 8561 8572
subst 8471 8472 8424 8477 8573
refl 8468
law 8575
subst 8470 8462 8424 8574 8576
+ 1 8465
= 8466 8578
= 8464 1
* 51 51
* 51 8409
+ 8581 8582
* 51 7065
+ 8581 8584
= 8585 1
+ 51 8582
+ 51 8584
= 8588 341
spec 56 8409 1206
refl 8587
law 8591
subst 8589 8582 8409 8590 8592
+ 1 8584
= 8585 8594
spec 56 51 1206
refl 8583
law 8597
subst 8595 8581 51 8596 8598
subst 8586 8587 8418 8593 8599
* 51 341
+ 8581 55
= 8601 8602
spec 7884 51 7885
spec 8603 8409 8604
subst 8580 8583 8418 8600 8605
refl 8463
law 8607
subst 8579 8461 8418 8606 8608
subst 8467 8468 8425 8577 8609
* 8420 1
+ 55 7407
= 8611 8612
spec 6611 7089 6612
spec 8613 8418 8614
subst 8423 8463 8425 8610 8615
subst 8423 8425 8412 8460 8616
* 8417 772
* 8420 8400
= 8619 8611
= 8400 1
+ 8409 51
+ 1 7065
= 8437 8623
spec 15 8409 1206
spec 8624 51 8625
s 8409
+ 7065 51
= 1 8628
= 8628 1
+ 8409 0
s 8631
+ 7065 0
s 8633
= 8634 193
add0 8409
law 8636
refl 8632
law 8638
subst 8635 8631 8409 8637 8639
addS 8409 0
law 8641
subst 8630 8632 8627 8640 8642
refl 8622
law 8644
subst 8629 8622 8627 8643 8645
= 8400 193
refl 772
law 8648
subst 8647 70 8409 8533 8649
subst 8621 8627 8622 8646 8650
subst 8621 8622 8418 8626 8651
refl 8618
law 8653
subst 8620 772 8418 8652 8654
* 1 8400
= 8414 8656
= 8413 1
+ 7089 51
spec 8475 51 8476
s 7089
+ 7067 51
= 1 8662
= 8662 1
+ 7089 0
s 8665
+ 7067 0
s 8667
= 8668 193
add0 7089
law 8670
refl 8666
law 8672
subst 8669 8665 7089 8671 8673
addS 7089 0
law 8675
subst 8664 8666 8661 8674 8676
refl 8659
law 8678
subst 8663 8659 8661 8677 8679
= 8413 193
spec 8531 5 8532
refl 777
law 8683
subst 8681 69 7089 8682 8684
subst 8658 8661 8659 8680 8685
subst 8658 8659 8417 8660 8686
refl 778
law 8688
subst 8657 777 8417 8687 8689
subst 8416 8618 8419 8655 8690
subst 8416 8419 8412 8617 8691
subst 8415 778 8412 8692 8689
+ 8411 51
+ 7065 7067
+ 8426 8695
+ 8696 51
= 8697 1
+ 51 8410
+ 8408 8699
+ 8426 341
+ 51 8435
= 8701 8702
* 17 7095
+ 8704 8
+ 8704 1
+ 5 8706
= 8705 8707
all 8708
spec 34 8408 1206
spec 8709 51 8710
spec 8703 8410 8711
+ 8410 51
+ 8408 8713
+ 8695 51
+ 8426 8715
= 8716 8435
= 8715 1
+ 8409 8417
+ 7065 341
= 8720 8452
spec 8444 51 8445
spec 8721 7089 8722
+ 8409 8659
+ 7065 8662
= 8725 8437
refl 8724
law 8727
subst 8726 8659 8417 8660 8728
+ 8695 1
+ 7065 8473
= 8730 8731
+ 7090 5
+ 8733 1
= 8734 8440
all 8735
spec 23 8409 1206
spec 8736 7089 8737
spec 8732 51 8738
subst 8718 8724 8719 8729 8739
subst 8718 8719 8699 8723 8740
refl 8714
law 8742
subst 8717 8713 8699 8741 8743
+ 8696 1
+ 8426 8730
= 8745 8746
+ 8704 5
+ 8748 1
= 8749 8705
all 8750
spec 23 8408 1206
spec 8751 8410 8752
spec 8747 51 8753
subst 8698 8714 8700 8744 8754
subst 8698 8700 8412 8712 8755
s 8411
= 1 8697
+ 8411 0
s 8759
+ 8696 0
s 8761
= 8762 193
add0 8411
law 8764
refl 8760
law 8766
subst 8763 8759 8411 8765 8767
addS 8411 0
law 8769
subst 8698 8760 8757 8768 8770
refl 8694
law 8772
subst 8758 8694 8757 8771 8773
= 8404 193
= 8403 1
* 1 7089
+ 8777 5
+ 1 8778
* 17 8779
* 5 7067
+ 8781 17
+ 5 8782
* 112 8783
= 8784 1
* 17 8778
+ 70 8786
* 112 8782
+ 148 8788
= 8789 1
+ 8409 8786
+ 7065 8788
= 8792 8437
= 8788 1
* 17 8777
+ 8795 69
* 112 8781
+ 8797 727
= 8798 1
+ 8408 69
+ 8426 727
= 8801 8435
refl 8800
law 8803
subst 8802 69 7089 8682 8804
+ 1 727
= 8798 8806
= 8797 1
* 17 7089
* 1 8809
* 5 7772
= 8811 59
= 7772 1
* 7089 17
spec 8547 17 8548
* 69 17
= 7778 7572
refl 8816
law 8818
subst 8817 69 7089 8682 8819
= 1 7778
* 727 1
* 112 70
= 8822 8823
spec 7319 5 7320
spec 8824 17 8825
subst 8821 8816 8809 8826 8819
subst 8813 8816 8814 8820 8827
subst 8813 8814 8407 8815 8828
refl 8810
law 8830
subst 8812 8809 8407 8829 8831
* 8409 7089
spec 8525 7089 8526
* 70 7089
* 148 7067
= 8836 7068
refl 8835
law 8838
subst 8837 70 8409 8533 8839
= 1 8836
spec 8508 7089 8538
subst 8841 8835 8795 8842 8839
subst 8808 8835 8833 8840 8843
subst 8808 8833 8810 8834 8844
subst 8808 8810 8408 8832 8845
refl 8796
law 8847
subst 8807 8795 8408 8846 8848
subst 8799 8800 8424 8805 8849
+ 8781 1
* 112 8851
+ 8797 671
= 8852 8853
spec 7286 8777 7287
spec 8854 5 8855
subst 8794 8796 8424 8850 8856
refl 8791
law 8858
subst 8793 8786 8424 8857 8859
+ 1 8788
= 8789 8861
refl 8787
law 8863
subst 8862 70 8409 8533 8864
subst 8790 8791 8430 8860 8865
spec 7286 1 7287
spec 6457 8778 8867
subst 8785 8787 8430 8866 8868
subst 8785 8430 8411 8447 8869
= 8403 671
= 8402 1
+ 8778 1
+ 8782 5
= 8874 1
+ 8777 13
+ 8781 8
+ 5 8851
= 8877 8878
* 17 7092
+ 8880 8
+ 8880 1
+ 5 8882
= 8881 8883
all 8884
spec 34 8777 1206
spec 8885 1 8886
spec 8879 5 8887
+ 8777 8
+ 8781 18
= 8890 8851
refl 8889
law 8892
subst 8891 8 13 6650 8893
+ 8782 1
+ 8781 25
= 8895 8896
+ 8880 5
+ 8898 1
= 8899 8881
all 8900
spec 23 8777 1206
spec 8901 5 8902
spec 8897 1 8903
subst 8875 8889 8876 8894 8904
subst 8875 8876 8779 8888 8905
= 8402 13
= 8401 1
* 5 8418
* 17 8421
= 8910 1
+ 5 8777
spec 5765 8777 5766
* 5 8409
+ 6441 8914
* 17 7065
+ 6444 8916
= 8917 1
+ 5 8914
+ 17 8916
= 8920 25
= 8916 1
* 64 17
spec 7389 17 7390
* 59 17
* 69 112
= 8926 7572
refl 8925
law 8928
subst 8927 59 64 8501 8929
= 1 8926
spec 84 17 8511
subst 8931 8925 8914 8932 8929
subst 8922 8925 8923 8930 8933
subst 8922 8923 8777 8924 8934
refl 8919
law 8936
subst 8921 8914 8777 8935 8937
+ 1 8916
= 8917 8939
refl 8915
law 8941
subst 8940 6441 5 6467 8942
subst 8918 8919 8912 8938 8943
spec 6474 8409 6475
subst 8911 8915 8912 8944 8945
subst 8911 8912 8778 8913 8946
= 8401 70
refl 773
law 8949
subst 8948 772 8418 8652 8950
subst 8908 8909 8778 8947 8951
refl 774
law 8953
subst 8907 773 8778 8952 8954
subst 8872 8873 8779 8906 8955
refl 775
law 8957
subst 8871 774 8779 8956 8958
subst 8776 8780 8411 8870 8959
refl 776
law 8961
subst 8775 775 8411 8960 8962
subst 8405 8757 8694 8774 8963
subst 8405 8694 8412 8756 8964
subst 8405 8412 778 8693 8965
gen 8966
gen 8967
gen 8968
mp 782 8399 8969
intro 8970
* 3487 5
* 4402 1
s 8973
= 8972 8974
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
= 58 225
imp 8982 89
all 8983
spec 5207 193 1206
spec 445 1 1206
mp 445 8985 8986
= 113 127
imp 8988 89
all 8989
imp 8990 89
imp 906 186
imp 5050 8992
spec 2508 17 2509
spec 8993 112 8994
+ 193 5
= 8996 17
spec 787 5 1206
+ 6 17
= 8999 1
+ 51 13
+ 168 5
= 1 9002
= 9002 1
+ 2300 5
= 9005 1
+ 51 18
= 9007 341
refl 7915
law 9009
subst 9008 8 13 6650 9010
+ 2300 1
+ 51 25
= 9012 9013
spec 8456 5 8457
spec 9014 1 9015
subst 9006 7915 9001 9011 9016
= 9002 13
= 168 1
+ 5 51
spec 5765 51 5766
= 1 2325
= 2325 1
s 1791
= 2333 193
refl 9024
law 9026
subst 9025 1791 5 1796 9027
addS 5 0
law 9029
subst 9023 9024 6 9028 9030
refl 9020
law 9032
subst 9022 9020 6 9031 9033
subst 9019 9020 6607 9021 9034
refl 7
law 9036
subst 9018 6 6607 9035 9037
subst 9004 8454 9001 9017 9038
subst 9003 7 9001 9039 9037
+ 341 5
spec 8456 1 8457
spec 8455 5 9042
= 8999 42
+ 1 51
spec 15 1 1206
spec 14 51 9046
= 1 9020
= 9020 1
+ 1 0
s 9050
= 9024 193
add0 1
law 9053
refl 9051
law 9055
subst 9052 9050 1 9054 9056
addS 1 0
law 9058
subst 9049 9051 193 9057 9059
refl 9045
law 9061
subst 9048 9045 193 9060 9062
subst 2513 9045 341 9047 9063
refl 8996
law 9065
subst 9044 193 341 9064 9066
subst 9000 9041 9001 9043 9067
subst 9000 9001 7 9040 9068
subst 9000 7 17 1206 9069
mp 8997 8998 9070
intro 9071
mp 789 8995 9072
mp 8991 9073 1206
mp 5787 8987 9074
* 5356 5
s 8322
= 9076 9077
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
* 3487 1
* 3486 3486
* 3486 9086
s 9087
= 9085 9088
imp 9089 89
all 9090
= 341 3486
imp 9092 89
all 9093
imp 9094 89
spec 725 750 1206
= 341 231
imp 9097 89
all 9098
imp 9099 89
imp 662 9100
imp 5954 9101
spec 669 168 1206
spec 9102 225 9103
mp 5950 9104 5985
mp 5254 9105 1206
mp 9095 9096 9106
* 226 476
s 9108
* 9109 5
s 8307
= 9110 9111
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
all 9116
imp 9117 89
* 223 17
* 223 5355
* 9119 9120
+ 9121 5
* 5356 9122
= 9123 9077
imp 9124 89
all 9125
imp 9126 89
* 246 3486
* 1460 9128
+ 9129 1
spec 9116 9130 1206
* 3487 9130
* 4402 9129
s 9133
= 9132 9134
spec 9125 9129 1206
= 9123 1
* 3487 9129
+ 9138 9085
* 5356 9121
+ 9140 9076
= 9141 1
+ 9138 9088
* 5355 5355
* 5355 9144
s 9145
+ 9140 9146
= 9147 1
* 859 9129
s 9149
+ 9138 9150
* 4315 9121
s 9152
+ 9140 9153
= 9154 1
+ 3487 859
* 9156 9129
s 9157
+ 5356 4315
* 9159 9121
s 9160
* 1 9121
s 9162
= 9161 9163
= 1 4431
= 4431 1
+ 246 168
* 9167 470
s 9168
+ 223 246
* 9170 361
s 9171
= 9172 1
+ 3486 859
s 9174
= 1 9159
+ 5356 1
+ 5355 1
s 9178
= 9177 9179
spec 11 3486 1206
spec 9180 859 9181
refl 9156
law 9183
subst 9176 9156 9175 9182 9184
= 9172 193
* 9170 1
+ 234 251
= 9187 9188
+ 226 5
* 9190 1
* 226 1
+ 9192 59
= 9191 9193
all 9194
spec 80 246 1206
spec 9195 168 9196
spec 9189 470 9197
refl 9169
law 9199
subst 9186 9168 9174 9198 9200
subst 9173 9175 9156 9185 9201
* 1 361
s 9203
= 4431 9204
+ 246 17
s 9206
= 1 9170
addS 246 17
law 9209
refl 9167
law 9211
subst 9208 9167 9207 9210 9212
= 226 193
+ 223 112
= 1 9215
refl 9206
law 9217
subst 9216 9206 127 1206 9218
refl 223
law 9220
subst 9214 127 9206 9219 9221
subst 6619 9207 9167 9213 9222
refl 4402
law 9224
subst 9205 223 9167 9223 9225
subst 9166 9169 9156 9202 9226
subst 9165 4402 9156 9227 9225
refl 9158
law 9229
subst 9164 9156 4402 9228 9230
+ 9138 9149
s 9232
+ 9140 9152
s 9234
= 9235 193
= 1 9160
* 9159 1
* 5356 1
* 4315 1
+ 9239 9240
= 9238 9241
+ 9109 5
* 9243 1
* 9109 1
+ 9245 59
= 9244 9246
all 9247
spec 80 3487 1206
spec 9248 859 9249
spec 9242 9129 9250
refl 9157
law 9252
subst 9237 9157 9232 9251 9253
refl 9233
law 9255
subst 9236 9232 9157 9254 9256
addS 9138 9149
law 9258
subst 9155 9233 9158 9257 9259
subst 9155 9158 9134 9231 9260
+ 9140 193
= 9147 9262
= 1 9152
= 9152 1
* 168 1460
* 470 9128
* 9266 9267
* 361 9120
* 1 9269
= 9270 9145
* 246 9119
= 1 9272
= 9272 1
* 168 5
* 246 9275
* 246 17
* 223 9277
= 9278 234
refl 9276
law 9280
subst 9279 9275 470 1206 9281
+ 8781 7065
+ 7089 9283
+ 5 9284
= 1 9278
= 9278 1
+ 5 7089
* 2302 9288
* 2238 7072
= 9290 1
+ 9288 9283
+ 7072 1
+ 17 8473
= 9293 9294
spec 6347 7089 6348
spec 9295 9283 9296
* 51 9288
* 112 9288
+ 9298 9299
* 51 7072
* 127 7072
+ 9301 9302
= 9303 1
+ 9288 9299
+ 7072 9302
= 9306 9293
= 9302 1
+ 7065 8781
+ 1 7090
= 8441 9310
spec 15 7065 1206
spec 9311 8781 9312
* 112 7089
+ 148 9314
* 127 7067
+ 146 9316
= 9317 1
+ 7065 9314
+ 7090 9316
= 9320 8441
= 9316 1
* 5 727
* 17 7060
= 9324 70
refl 9323
law 9326
subst 9325 727 7067 7477 9327
* 7065 17
* 7090 1
* 17 6936
= 9330 9331
spec 8509 112 8510
spec 9332 17 9333
* 148 17
* 146 112
= 9336 7572
refl 9335
law 9338
subst 9337 148 7065 7813 9339
= 1 9336
* 146 1
* 127 70
= 9342 9343
spec 7788 5 7789
spec 9344 17 9345
subst 9341 9335 9314 9346 9339
subst 9322 9335 9329 9340 9347
subst 9322 9329 9323 9334 9348
subst 9322 9323 8781 9328 9349
refl 9319
law 9351
subst 9321 9314 8781 9350 9352
+ 1 9316
= 9317 9354
refl 9315
law 9356
subst 9355 148 7065 7813 9357
subst 9318 9319 9309 9353 9358
* 127 25
+ 146 6936
= 9360 9361
* 225 8
+ 6938 6604
= 9363 9364
all 9365
spec 74 112 1206
spec 9366 5 9367
spec 9362 7089 9368
subst 9308 9315 9309 9359 9369
subst 9308 9309 9283 9313 9370
refl 9305
law 9372
subst 9307 9299 9283 9371 9373
+ 1 9302
= 9303 9375
= 9301 1
* 51 7089
+ 342 9378
+ 3371 7859
= 9380 1
+ 5 9378
+ 17 7859
= 9383 25
spec 56 7089 1206
refl 9382
law 9386
subst 9384 9378 7089 9385 9387
+ 1 7859
= 9380 9389
refl 9379
law 9391
subst 9390 342 5 7873 9392
subst 9381 9382 9288 9388 9393
spec 7880 7089 7886
subst 9377 9379 9288 9394 9395
refl 9300
law 9397
subst 9376 9298 9288 9396 9398
subst 9304 9305 9292 9374 9399
spec 7981 9288 7982
subst 9291 9300 9292 9400 9401
subst 9291 9292 9285 9297 9402
* 2302 9275
* 2238 9277
= 9405 7979
= 9277 1
* 2300 5
* 2302 17
= 9409 1
+ 342 69
+ 3371 727
= 9412 1
+ 5 69
+ 17 727
= 9415 25
refl 9414
law 9417
subst 9416 69 7089 8682 9418
= 9412 8806
refl 9411
law 9421
subst 9420 342 5 7873 9422
subst 9413 9414 9288 9419 9423
= 7960 7963
spec 6611 17 6612
spec 9425 5 9426
subst 9410 9411 9288 9424 9427
= 9277 8409
refl 9275
law 9430
subst 9429 168 2300 2346 9431
subst 9407 9408 9288 9428 9432
refl 9404
law 9434
subst 9406 9275 9288 9433 9435
* 1 9277
= 9278 9437
subst 9438 246 2302 7449 9281
subst 9287 9404 9289 9436 9439
subst 9287 9289 9285 9403 9440
subst 9286 9276 9285 9441 9281
+ 5 7065
* 2300 9443
+ 17 7090
* 2302 9445
= 9446 1
+ 7089 8781
+ 9443 9448
+ 7067 8880
+ 9445 9450
= 9451 1
+ 7065 9448
+ 5 9453
+ 7090 9450
+ 17 9455
= 9456 25
= 9455 1
+ 7089 9309
+ 7090 8880
+ 7067 9460
= 9461 8473
refl 9459
law 9463
subst 9462 9309 9283 9313 9464
+ 7090 8473
+ 7067 8441
= 9466 9467
+ 7199 8
+ 7199 1
+ 5 9470
= 9469 9471
all 9472
spec 34 7065 1206
spec 9473 7089 9474
spec 9468 8781 9475
subst 9458 9459 9284 9465 9476
refl 9454
law 9478
subst 9457 9453 9284 9477 9479
+ 9445 1
+ 17 8441
= 9481 9482
spec 6347 7065 6348
spec 9483 9448 9484
subst 9452 9454 9285 9480 9485
* 51 9443
* 17 9443
+ 9487 9488
* 51 9445
* 112 9445
+ 9490 9491
= 9492 1
+ 9443 9488
+ 9445 9491
= 9495 9481
= 9491 1
+ 69 8916
* 112 7090
+ 727 9499
= 9500 1
+ 7089 8916
+ 7067 9499
= 9503 8473
= 9499 1
* 7089 112
spec 8547 112 8548
* 727 127
= 9508 6928
refl 8926
law 9510
subst 9509 69 7089 8682 9511
= 1 9508
spec 8824 112 8825
subst 9513 8926 8916 9514 9511
subst 9505 8926 9506 9512 9515
subst 9505 9506 8781 9507 9516
refl 9502
law 9518
subst 9504 8916 8781 9517 9519
+ 1 9499
= 9500 9521
refl 9498
law 9523
subst 9522 69 7089 8682 9524
subst 9501 9502 9448 9520 9525
* 112 25
+ 727 671
= 9527 9528
spec 7286 5 7287
spec 9529 7065 9530
subst 9497 9498 9448 9526 9531
refl 9494
law 9533
subst 9496 9488 9448 9532 9534
+ 1 9491
= 9492 9536
= 9490 1
+ 342 8584
* 51 7090
+ 3371 9540
= 9541 1
+ 5 8584
+ 17 9540
= 9544 25
spec 56 7065 1206
refl 9543
law 9547
subst 9545 8584 7065 9546 9548
+ 1 9540
= 9541 9550
refl 9539
law 9552
subst 9551 342 5 7873 9553
subst 9542 9543 9443 9549 9554
spec 7880 7065 7886
subst 9538 9539 9443 9555 9556
refl 9489
law 9558
subst 9537 9487 9443 9557 9559
subst 9493 9494 9449 9535 9560
spec 9425 9443 9426
subst 9447 9489 9449 9561 9562
subst 9447 9449 9285 9486 9563
* 2300 1460
* 2302 9119
= 9566 7960
= 9119 1
* 2302 5
* 2238 17
= 9570 1
+ 342 148
+ 3371 146
= 9573 1
+ 5 148
+ 17 146
= 9576 25
refl 9575
law 9578
subst 9577 148 7065 7813 9579
+ 1 146
= 9573 9581
refl 9572
law 9583
subst 9582 342 5 7873 9584
subst 9574 9575 9443 9580 9585
spec 7981 5 7982
subst 9571 9572 9443 9586 9587
= 9119 8409
refl 1460
law 9590
subst 9589 246 2302 7449 9591
subst 9568 9569 9443 9588 9592
refl 9565
law 9594
subst 9567 1460 9443 9593 9595
* 1 9119
= 9272 9597
refl 9266
law 9599
subst 9598 168 2300 2346 9600
subst 9274 9565 9444 9596 9601
subst 9274 9444 9285 9564 9602
subst 9274 9285 9276 9442 9603
subst 9274 9276 3486 9282 9604
subst 9273 9266 3486 9605 9600
* 5355 1
= 9607 9145
= 1 9269
= 9269 1
* 470 246
* 9611 3486
* 361 223
* 9613 5355
* 1 5355
= 9614 9615
* 361 1
= 9617 9203
spec 66 470 1206
spec 9618 246 9619
refl 9612
law 9621
subst 9616 9611 3486 9620 9622
= 1 9614
* 9613 1
* 361 234
= 9625 9626
* 476 5
* 9628 1
* 476 59
= 9629 9630
all 9631
spec 86 470 1206
spec 9632 246 9633
spec 9627 3486 9634
subst 9624 9612 9267 9635 9622
subst 9610 9612 9086 9623 9636
refl 9267
law 9638
subst 9609 9267 9086 9637 9639
refl 9087
law 9641
subst 9608 9086 9267 9640 9642
subst 9271 3486 9266 9606 9643
* 9119 1
* 4315 9645
* 9272 9617
= 9646 9647
* 4361 59
* 476 1
* 231 9650
= 9649 9651
all 9652
* 226 17
* 9654 59
* 542 70
= 9655 9656
all 9657
all 9658
spec 733 168 1206
spec 9659 470 9660
spec 9653 1460 9661
spec 9648 9128 9662
subst 9265 9268 9087 9644 9663
refl 9149
law 9665
subst 9264 9149 9087 9664 9666
refl 9143
law 9668
subst 9263 9087 9149 9667 9669
subst 9148 9151 9134 9261 9670
+ 9140 1
= 9141 9672
refl 9139
law 9674
subst 9673 9085 9088 1206 9675
subst 9142 9143 9134 9671 9676
+ 9121 1
* 5356 9678
+ 9140 9239
= 9679 9680
* 9109 8
+ 9110 9245
= 9682 9683
all 9684
spec 74 3487 1206
spec 9685 9129 9686
spec 9681 1 9687
subst 9137 9139 9134 9677 9688
mp 9135 9136 9689
intro 9690
mp 9127 9131 9691
intro 9692
mp 9118 1206 9693
intro 9694
gen 9695
mp 9091 9107 9696
intro 9697
dne 9698
mp 9084 1206 9699
intro 9700
gen 9701
mp 8984 9075 9702
intro 9703
dne 9704
mp 8981 1206 9705
intro 9706
gen 9707
mp 218 1206 9708
intro 9709
dne 9710
intro 9711
intro 9712
intro 9713
intro 9714
gen 9715
gen 9716
gen 9717
gen 9718
mp 771 8971 9719
intro 9720
* 7060 69
= 9722 1
* 112 83
* 112 69
* 127 9725
= 9726 1
* 112 7388
* 146 148
= 1 9729
spec 9344 70 9345
refl 729
law 9732
subst 9730 729 9728 9731 9733
= 9726 6936
= 9725 1
* 17 148
= 1 9737
= 9737 1
= 9737 70
refl 7388
law 9741
subst 9740 70 8409 8533 9742
subst 9739 8914 8777 8935 9743
subst 9738 7388 8777 9744 9742
* 17 64
= 9314 1
* 1 69
= 9323 59
refl 9748
law 9750
subst 9749 69 7089 8682 9751
* 8409 5
spec 8525 5 8526
* 70 5
= 9335 8409
refl 9755
law 9757
subst 9756 70 8409 8533 9758
= 1 9335
spec 8508 5 8538
subst 9760 9755 9746 9761 9758
subst 9747 9755 9753 9759 9762
subst 9747 9753 9748 9754 9763
subst 9747 9748 8777 9752 9764
= 9725 671
refl 83
law 9767
subst 9766 59 64 8501 9768
subst 9736 9746 8777 9765 9769
subst 9736 8777 7388 9745 9770
refl 9724
law 9772
subst 9735 83 7388 9771 9773
subst 9727 9728 729 9734 9774
spec 7787 59 7790
subst 9723 9724 729 9775 9776
gen 9777
gen 9778
gen 9779
gen 9780
mp 734 9721 9781
intro 9782
spec 716 1 1206
mp 662 9784 1206
* 168 1
* 17 8406
s 9787
= 9786 9788
imp 9789 89
all 9790
imp 9791 89
s 59
* 6 9793
= 9794 720
spec 9790 9793 1206
s 64
* 193 9797
* 1 1
* 1 9799
s 9800
= 9798 9801
subst 1800 5 193 1206 1802
* 6 5
s 9804
* 374 9805
= 9806 1
+ 9799 9800
+ 9799 9808
+ 9799 9809
+ 1 9810
+ 1 9811
+ 1 9812
+ 51 9813
+ 51 9814
* 193 193
* 193 9816
s 9817
* 6 6
* 6 9819
s 9820
= 1 9821
= 9821 1
+ 9814 51
+ 718 719
+ 718 9825
+ 718 9826
+ 5 9827
+ 5 9828
+ 5 9829
+ 51 9830
+ 9831 51
= 9832 1
+ 9813 51
+ 51 9834
+ 9830 51
+ 51 9836
= 9837 341
= 9836 1
+ 51 9812
+ 1 9840
spec 7916 9812 7918
+ 9812 51
+ 1 9843
+ 9829 51
+ 5 9845
= 9846 8
= 9845 1
+ 51 9811
+ 1 9849
spec 7916 9811 7918
+ 9811 51
+ 1 9852
+ 9828 51
+ 5 9854
= 9855 8
= 9854 1
+ 51 9810
+ 1 9858
spec 7916 9810 7918
+ 9810 51
+ 1 9861
+ 9827 51
+ 5 9863
= 9864 8
= 9863 1
+ 51 9809
+ 9799 9867
+ 718 341
+ 718 1
+ 51 9870
= 9869 9871
+ 8406 8
+ 8406 1
+ 5 9874
= 9873 9875
all 9876
spec 34 9799 1206
spec 9877 51 9878
spec 9872 9809 9879
+ 9809 51
+ 9799 9881
+ 9826 51
+ 718 9883
= 9884 9870
= 9883 1
+ 51 9808
+ 9799 9887
spec 9872 9808 9879
+ 9808 51
+ 9799 9890
+ 9825 51
+ 718 9892
= 9893 9870
= 9892 1
+ 51 9800
+ 9799 9896
spec 9872 9800 9879
+ 9800 51
+ 9799 9899
+ 719 51
+ 718 9901
= 9902 9870
+ 719 1
+ 1 719
= 9904 9905
spec 15 9800 1206
spec 9906 51 9907
refl 9900
law 9909
subst 9903 9899 9896 9908 9910
+ 9825 1
+ 718 9904
= 9912 9913
+ 8406 5
+ 9915 1
= 9916 9873
all 9917
spec 23 9799 1206
spec 9918 9800 9919
spec 9914 51 9920
subst 9895 9900 9897 9911 9921
subst 9895 9897 9887 9898 9922
refl 9891
law 9924
subst 9894 9890 9887 9923 9925
+ 9826 1
+ 718 9912
= 9927 9928
spec 9918 9808 9919
spec 9929 51 9930
subst 9886 9891 9888 9926 9931
subst 9886 9888 9867 9889 9932
refl 9882
law 9934
subst 9885 9881 9867 9933 9935
+ 9827 1
+ 718 9927
= 9937 9938
spec 9918 9809 9919
spec 9939 51 9940
subst 9866 9882 9868 9936 9941
subst 9866 9868 9858 9880 9942
refl 9862
law 9944
subst 9865 9861 9858 9943 9945
+ 9828 1
+ 5 9937
= 9947 9948
spec 22 9810 6390
spec 9949 51 9950
subst 9857 9862 9859 9946 9951
subst 9857 9859 9849 9860 9952
refl 9853
law 9954
subst 9856 9852 9849 9953 9955
+ 9829 1
+ 5 9947
= 9957 9958
spec 22 9811 6390
spec 9959 51 9960
subst 9848 9853 9850 9956 9961
subst 9848 9850 9840 9851 9962
refl 9844
law 9964
subst 9847 9843 9840 9963 9965
+ 9830 1
+ 5 9957
= 9967 9968
spec 22 9812 6390
spec 9969 51 9970
subst 9839 9844 9841 9966 9971
subst 9839 9841 9814 9842 9972
refl 9835
law 9974
subst 9838 9834 9814 9973 9975
+ 9831 1
+ 51 9967
= 9977 9978
spec 8456 9813 8457
spec 9979 51 9980
subst 9833 9835 9815 9976 9981
s 9814
= 1 9832
+ 9814 0
s 9985
+ 9831 0
s 9987
= 9988 193
add0 9814
law 9990
refl 9986
law 9992
subst 9989 9985 9814 9991 9993
addS 9814 0
law 9995
subst 9833 9986 9983 9994 9996
refl 9824
law 9998
subst 9984 9824 9983 9997 9999
= 9821 193
= 9820 1
+ 1 9799
+ 1 10003
+ 51 10004
* 341 10005
+ 5 718
+ 5 10007
+ 51 10008
* 6607 10009
= 10010 1
+ 1 9809
+ 10005 10012
+ 5 9826
+ 10009 10014
= 10015 1
+ 10004 10012
+ 51 10017
+ 10008 10014
+ 51 10019
= 10020 341
= 10019 1
+ 10003 10012
+ 1 10023
+ 10007 10014
+ 5 10025
= 10026 8
= 10025 1
+ 9799 10012
+ 1 10029
+ 718 10014
+ 5 10031
= 10032 8
+ 718 8
+ 5 9870
= 10034 10035
spec 9877 1 9878
spec 10036 9809 10037
refl 10030
law 10039
subst 10033 10029 9811 10038 10040
+ 10007 1
= 10042 10035
spec 22 9799 6390
spec 10043 10012 10044
subst 10028 10030 9812 10041 10045
refl 10024
law 10047
subst 10027 10023 9812 10046 10048
+ 10008 1
+ 5 10042
= 10050 10051
spec 22 10003 6390
spec 10052 10012 10053
subst 10022 10024 9813 10049 10054
refl 10018
law 10056
subst 10021 10017 9813 10055 10057
+ 10009 1
+ 51 10050
= 10059 10060
spec 8456 10004 8457
spec 10061 10012 10062
subst 10016 10018 9814 10058 10063
* 51 10005
* 1 10005
+ 10065 10066
* 51 10009
* 5 10009
+ 10068 10069
= 10070 1
+ 10005 10066
+ 10009 10069
= 10073 10059
= 10069 1
* 1 10004
+ 52 10076
* 5 10008
+ 6441 10078
= 10079 1
+ 1 10076
+ 5 10078
= 10082 8
= 10078 1
* 1 10003
+ 9799 10085
* 5 10007
+ 718 10087
= 10088 9870
* 5 8
+ 718 59
= 10090 10091
spec 73 1 6495
spec 10092 9799 10093
refl 10086
law 10095
subst 10089 10085 9808 10094 10096
spec 10092 10003 10093
subst 10084 10086 9809 10097 10098
refl 10081
law 10100
subst 10083 10076 9809 10099 10101
+ 1 10078
= 10079 10103
refl 10077
law 10105
subst 10104 52 1 6503 10106
subst 10080 10081 10012 10102 10107
spec 6510 10004 6511
subst 10075 10077 10012 10108 10109
refl 10072
law 10111
subst 10074 10066 10012 10110 10112
+ 1 10069
= 10070 10114
= 10068 1
* 51 10004
+ 8581 10117
* 51 10008
+ 8581 10119
= 10120 1
+ 51 10117
+ 51 10119
= 10123 341
= 10119 1
* 51 10003
+ 55 10126
* 51 10007
+ 342 10128
= 10129 1
+ 1 10126
+ 5 10128
= 10132 8
= 10128 1
* 51 9799
+ 55 10135
* 51 718
+ 342 10137
= 10138 1
+ 1 10135
+ 5 10137
= 10141 8
spec 56 9799 1206
refl 10140
law 10144
subst 10142 10135 9799 10143 10145
+ 1 10137
= 10138 10147
refl 10136
law 10149
subst 10148 55 1 6995 10150
subst 10139 10140 10003 10146 10151
spec 7884 1 7885
spec 7883 9799 10153
subst 10134 10136 10003 10152 10154
refl 10131
law 10156
subst 10133 10126 10003 10155 10157
+ 1 10128
= 10129 10159
refl 10127
law 10161
subst 10160 55 1 6995 10162
subst 10130 10131 10004 10158 10163
spec 7883 10003 10153
subst 10125 10127 10004 10164 10165
refl 10122
law 10167
subst 10124 10117 10004 10166 10168
+ 1 10119
= 10120 10170
refl 10118
law 10172
subst 10171 8581 51 8596 10173
subst 10121 10122 10005 10169 10174
spec 8603 10004 8604
subst 10116 10118 10005 10175 10176
refl 10067
law 10178
subst 10115 10065 10005 10177 10179
subst 10071 10072 10013 10113 10180
spec 6611 1 6612
spec 6610 10005 10182
subst 10011 10067 10013 10181 10183
subst 10011 10013 9814 10064 10184
* 341 9816
* 6607 9819
= 10187 6608
= 9819 1
* 341 341
* 6607 6607
= 10191 1
+ 341 10003
spec 8455 10003 9042
* 1 341
+ 8601 10195
* 51 6607
* 5 6607
+ 10197 10198
= 10199 1
+ 341 10195
+ 6607 10198
= 10202 8454
= 10198 1
+ 52 9799
+ 6441 718
+ 1 718
= 10206 10207
refl 10205
law 10209
subst 10208 52 1 6503 10210
spec 6510 1 6511
subst 10204 10205 10003 10211 10212
refl 10201
law 10214
subst 10203 10195 10003 10213 10215
+ 1 10198
= 10199 10217
= 10197 1
+ 8581 342
= 10220 1
+ 51 55
+ 51 342
= 10223 341
refl 10222
law 10225
subst 10224 55 1 6995 10226
+ 1 342
= 10220 10228
refl 8602
law 10230
subst 10229 8581 51 8596 10231
subst 10221 10222 341 10227 10232
spec 8603 1 8604
subst 10219 8602 341 10233 10234
refl 10196
law 10236
subst 10218 8601 341 10235 10237
subst 10200 10201 10193 10216 10238
spec 6610 341 10182
subst 10192 10196 10193 10239 10240
subst 10192 10193 10005 10194 10241
* 341 193
* 6607 6
= 10244 6608
refl 10243
law 10246
subst 10245 193 341 9064 10247
* 1 6
= 9819 10249
refl 9816
law 10251
subst 10250 193 341 9064 10252
subst 10189 10243 10190 10248 10253
subst 10189 10190 10005 10242 10254
refl 10186
law 10256
subst 10188 9816 10005 10255 10257
* 1 9819
= 9820 10259
refl 9817
law 10261
subst 10260 193 341 9064 10262
subst 10002 10186 10006 10258 10263
subst 10002 10006 9814 10185 10264
refl 9818
law 10266
subst 10001 9817 9814 10265 10267
subst 9823 9983 9824 10000 10268
subst 9823 9824 9815 9982 10269
subst 9822 9818 9815 10270 10267
+ 51 341
+ 51 10003
* 10272 10273
+ 51 6607
+ 51 10007
* 10275 10276
= 10277 1
+ 1 10012
+ 51 10279
+ 10273 10280
+ 5 10014
+ 51 10282
+ 10276 10283
= 10284 1
+ 10003 10280
+ 51 10286
+ 10007 10283
+ 51 10288
= 10289 341
= 10288 1
+ 9799 10280
+ 1 10292
+ 718 10283
+ 5 10294
= 10295 8
= 10294 1
+ 9799 10279
+ 51 10298
+ 718 10282
+ 51 10300
= 10301 341
= 10300 1
spec 10036 10012 10037
subst 10303 10030 9812 10041 10304
refl 10299
law 10306
subst 10302 10298 9812 10305 10307
spec 9872 10279 9879
subst 10297 10299 9840 10308 10309
refl 10293
law 10311
subst 10296 10292 9840 10310 10312
spec 10043 10280 10044
subst 10291 10293 9841 10313 10314
subst 10291 9841 9814 9842 10315
refl 10287
law 10317
subst 10290 10286 9814 10316 10318
+ 10276 1
+ 51 10042
= 10320 10321
spec 8456 10003 8457
spec 10322 10280 10323
subst 10285 10287 9815 10319 10324
* 51 10273
* 341 10273
+ 10326 10327
* 51 10276
* 6607 10276
+ 10329 10330
= 10331 1
+ 10273 10327
+ 10276 10330
= 10334 10320
= 10330 1
+ 1 9808
+ 10273 10337
+ 5 9825
+ 10276 10339
= 10340 1
+ 10003 10337
+ 51 10342
+ 10007 10339
+ 51 10344
= 10345 341
= 10344 1
+ 9799 10337
+ 1 10348
+ 718 10339
+ 5 10350
= 10351 8
spec 10036 9808 10037
refl 10349
law 10354
subst 10352 10348 10012 10353 10355
spec 10043 10337 10044
subst 10347 10349 10279 10356 10357
refl 10343
law 10359
subst 10346 10342 10279 10358 10360
spec 10322 10337 10323
subst 10341 10343 10280 10361 10362
* 1 10273
+ 10326 10364
* 5 10276
+ 10329 10366
= 10367 1
+ 10273 10364
+ 10276 10366
= 10370 10320
= 10366 1
+ 52 10085
+ 6441 10087
= 10374 1
+ 1 10085
+ 5 10087
= 10377 8
refl 10376
law 10379
subst 10378 10085 9808 10094 10380
+ 1 10087
= 10374 10382
refl 10373
law 10384
subst 10383 52 1 6503 10385
subst 10375 10376 10337 10381 10386
spec 6510 10003 6511
subst 10372 10373 10337 10387 10388
refl 10369
law 10390
subst 10371 10364 10337 10389 10391
+ 1 10366
= 10367 10393
= 10329 1
+ 8581 10126
+ 8581 10128
= 10397 1
+ 51 10126
+ 51 10128
= 10400 341
refl 10399
law 10402
subst 10401 10126 10003 10155 10403
= 10397 10159
refl 10396
law 10406
subst 10405 8581 51 8596 10407
subst 10398 10399 10273 10404 10408
spec 8603 10003 8604
subst 10395 10396 10273 10409 10410
refl 10365
law 10412
subst 10394 10326 10273 10411 10413
subst 10368 10369 10338 10392 10414
spec 6610 10273 10182
subst 10336 10365 10338 10415 10416
subst 10336 10338 10280 10363 10417
refl 10333
law 10419
subst 10335 10327 10280 10418 10420
+ 1 10330
= 10331 10422
refl 10328
law 10424
subst 10423 10326 10273 10411 10425
subst 10332 10333 10281 10421 10426
* 10275 1
+ 55 6608
= 10428 10429
spec 6611 341 6612
spec 10430 10273 10431
subst 10278 10328 10281 10427 10432
subst 10278 10281 9815 10325 10433
* 193 1
s 10435
* 10272 10436
* 10275 9805
= 10438 10428
= 9805 1
+ 10003 51
+ 10007 51
= 10442 1
+ 51 9799
+ 1 10444
spec 7916 9799 7918
+ 9799 51
+ 1 10447
+ 718 51
+ 5 10449
= 10450 8
= 9870 10207
spec 15 9799 1206
spec 10452 51 10453
refl 10448
law 10455
subst 10451 10447 10444 10454 10456
spec 10043 51 10044
subst 10443 10448 10445 10457 10458
subst 10443 10445 10273 10446 10459
s 10003
= 1 10442
+ 10003 0
s 10463
+ 10007 0
s 10465
= 10466 193
add0 10003
law 10468
refl 10464
law 10470
subst 10467 10463 10003 10469 10471
addS 10003 0
law 10473
subst 10443 10464 10461 10472 10474
refl 10441
law 10476
subst 10462 10441 10461 10475 10477
= 9805 193
= 9804 1
* 341 1
* 6607 5
= 10482 1
+ 55 9799
+ 342 718
= 10485 10207
refl 10484
law 10487
subst 10486 55 1 6995 10488
spec 6610 1 10182
subst 10483 10484 10003 10489 10490
= 9804 64
refl 10435
law 10493
subst 10492 193 341 9064 10494
subst 10480 10481 10003 10491 10495
refl 10436
law 10497
subst 10479 10435 10003 10496 10498
subst 10440 10461 10441 10478 10499
subst 10440 10441 10273 10460 10500
refl 10437
law 10502
subst 10439 10436 10273 10501 10503
* 1 9805
= 9806 10505
s 193
= 374 1
+ 341 51
+ 6607 51
= 10510 1
+ 51 9045
+ 51 9020
= 10513 341
refl 10512
law 10515
subst 10514 9045 341 9047 10516
spec 8455 51 9042
subst 10511 10512 10272 10517 10518
s 341
= 1 10510
+ 341 0
s 10522
+ 6607 0
s 10524
= 10525 193
add0 341
law 10527
refl 10523
law 10529
subst 10526 10522 341 10528 10530
addS 341 0
law 10532
subst 10511 10523 10520 10531 10533
refl 10509
law 10535
subst 10521 10509 10520 10534 10536
= 374 193
refl 10507
law 10539
subst 10538 193 341 9064 10540
subst 10508 10520 10509 10537 10541
subst 10508 10509 10272 10519 10542
* 10507 10436
refl 10544
law 10545
subst 10506 10507 10272 10543 10546
subst 9807 10437 10274 10504 10547
subst 9807 10274 9815 10434 10548
subst 9807 9815 9818 10271 10549
subst 9802 193 5 9803 10550
mp 9795 9796 10551
intro 10552
mp 9792 1206 10553
intro 10554
gen 10555
mp 196 9785 10556
intro 10557
dne 10558
intro 10559
gen 10560
mp 726 9783 10561
intro 10562
spec 198 1 1206
= 0 1
imp 10565 89
imp 662 10566
spec 189 0 1206
spec 10567 1 10568
mp 662 10569 1206
subst 1123 1 0 1206 1214
mp 10565 10570 10571
intro 10572
mp 192 10564 10573
intro 10574
gen 10575
mp 717 10563 10576
intro 10577
= 8 246
imp 10579 89
all 10580
imp 10581 89
imp 10582 701
imp 662 10583
all 10584
imp 10585 705
imp 10586 89
imp 10587 89
imp 662 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 713 10593
all 10594
= 8 0
imp 10596 89
all 10597
imp 10598 89
imp 10599 701
imp 662 10600
all 10601
imp 10602 200
imp 10603 89
imp 10604 89
imp 662 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
ind 713
= 59 168
imp 10612 89
all 10613
imp 10614 89
imp 10599 10615
imp 662 10616
all 10617
imp 102 89
imp 10618 10619
imp 10620 89
imp 10621 89
imp 445 10622
imp 10623 89
spec 10608 193 1206
mp 445 1206 8986
= 341 0
imp 10627 89
all 10628
imp 10629 89
spec 181 0 1206
imp 108 662
imp 658 10632
all 10633
spec 125 51 1206
spec 10634 1 10635
spec 10633 0 10636
mp 662 10637 1206
mp 10599 10638 1206
mp 10630 10631 10639
intro 10640
dne 10641
intro 10642
intro 10643
gen 10644
mp 10618 1206 10645
mp 102 10646 2485
intro 10647
mp 10621 10626 10648
intro 10649
mp 10624 10625 10650
intro 10651
mp 10610 10611 10652
= 8 223
imp 10654 89
all 10655
imp 10656 89
imp 10657 701
imp 662 10658
all 10659
imp 906 89
imp 10660 10661
imp 10662 89
imp 10663 89
imp 662 10664
imp 10665 89
imp 10666 89
all 10667
imp 10668 89
* 5 168
= 341 10670
imp 10671 89
all 10672
imp 10673 89
* 17 246
= 59 10675
imp 10676 89
all 10677
imp 10678 89
imp 10582 10679
imp 662 10680
all 10681
= 113 10670
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
imp 10682 10687
imp 10688 89
imp 10689 89
imp 10674 10690
imp 10691 89
spec 10667 10249 1206
= 341 168
imp 10694 89
all 10695
imp 10696 89
spec 669 1 1206
spec 668 6 10698
mp 662 10699 1206
spec 445 5 1206
mp 10697 10700 10701
mp 10674 1206 10702
= 1 168
imp 10704 89
= 70 112
imp 10706 89
all 10707
imp 10708 89
= 70 148
imp 10710 89
all 10711
imp 10712 89
imp 10709 10713
spec 682 1 1206
spec 681 5 10715
spec 10714 168 10716
imp 742 369
imp 662 10718
spec 10719 1 1206
mp 662 10720 1206
spec 684 17 8288
spec 209 168 8286
mp 10582 10723 1206
mp 10705 10724 1206
mp 263 10722 10725
mp 697 10721 10726
mp 701 10717 10727
mp 10679 1206 10728
intro 10729
= 64 10670
spec 10677 5 1206
= 8409 10675
subst 1123 1 168 1206 1214
* 1 246
= 251 10735
spec 66 168 1206
spec 10736 5 10737
subst 10733 168 1 10734 10738
mp 10731 10732 10739
intro 10740
mp 10679 1206 10741
intro 10742
mp 10705 10730 10743
intro 10744
dne 10745
intro 10746
intro 10747
gen 10748
mp 10682 1206 10749
= 8 10670
imp 10751 89
all 10752
imp 10753 89
spec 4856 1 4857
spec 5907 10249 10755
mp 121 10756 1206
spec 692 1 1206
spec 691 6 10758
mp 10697 10759 10701
mp 10754 10757 10760
mp 10686 10750 10761
intro 10762
mp 10689 10703 10763
intro 10764
mp 10692 10693 10765
intro 10766
intro 10767
mp 121 1206 1206
intro 10769
intro 10770
mp 706 1206 10771
intro 10772
dne 10773
mp 121 10768 10774
intro 10775
mp 704 1206 1206
intro 10777
intro 10778
mp 706 1206 10779
intro 10780
dne 10781
mp 704 10776 10782
intro 10783
mp 707 1206 1206
intro 10785
intro 10786
mp 709 1206 10787
intro 10788
dne 10789
mp 707 10784 10790
intro 10791
mp 709 1206 5028
intro 10793
dne 10794
mp 662 10792 10795
intro 10796
mp 710 10797 1206
mp 10669 1206 10798
intro 10799
gen 10800
mp 712 1206 10801
intro 10802
dne 10803
intro 10804
gen 10805
mp 10595 10653 10806
gen 10807
mp 715 10578 10808
intro 10809
+ 6444 1
= 10811 69
imp 10812 89
all 10813
imp 10814 89
= 25 6444
imp 10816 89
all 10817
imp 10818 89
= 113 7272
imp 10820 89
all 10821
imp 10822 89
+ 7272 1
= 10824 5
imp 10825 89
all 10826
imp 10827 89
imp 10828 121
imp 10823 10829
spec 5908 6441 5909
spec 10830 59 10831
= 5 6441
spec 1612 6441 1613
= 1 6444
refl 6441
law 10836
subst 10835 6441 5 6467 10837
mp 10833 10834 10838
mp 10819 10832 10839
= 10824 148
imp 10841 89
all 10842
imp 10843 89
imp 662 10844
imp 8099 10845
= 147 7283
imp 10847 89
all 10848
imp 10849 89
imp 108 10850
imp 2394 10851
all 10852
= 1897 112
imp 10854 89
all 10855
imp 10856 89
* 225 17
+ 10858 1
= 10859 148
imp 10860 89
all 10861
imp 10862 89
imp 108 10863
imp 10857 10864
all 10865
all 10866
spec 157 5 1206
spec 10867 5 10868
spec 10853 51 10869
spec 10846 1 10870
mp 1203 10871 5061
mp 662 10872 1206
mp 10815 10840 10873
intro 10874
gen 10875
gen 10876
mp 693 10810 10877
intro 10878
+ 2325 1
= 10880 9020
imp 10881 89
all 10882
imp 10883 89
= 2266 18
imp 10885 89
all 10886
imp 10887 89
imp 10888 1872
all 10889
spec 166 5 1206
spec 10890 1 10891
spec 164 51 10892
= 169 9020
imp 10894 89
all 10895
imp 10896 89
= 10880 168
imp 10898 89
all 10899
imp 10900 89
+ 2330 1
= 10902 246
imp 10903 89
all 10904
imp 10905 89
= 10902 5
imp 10907 89
all 10908
imp 10909 89
imp 2505 10910
imp 10906 10911
+ 2250 1
= 10913 17
imp 10914 89
all 10915
imp 10916 89
= 10913 5
imp 10918 89
all 10919
imp 10920 89
imp 108 10921
imp 10917 10922
all 10923
spec 125 9020 1206
spec 10924 6 10925
spec 10912 9045 10926
= 9020 6
imp 9023 10910
spec 110 9020 1206
spec 10929 6 10930
refl 6
law 10932
subst 10704 6 6607 9035 10933
subst 9023 6607 6 10934 9021
mp 10928 10931 10935
mp 10901 10927 10936
= 7 9020
imp 10938 89
all 10939
imp 10940 89
= 414 168
imp 10942 89
all 10943
imp 10944 89
imp 186 2505
imp 10945 10946
spec 5122 193 5123
spec 10947 9045 10948
mp 173 10949 1206
= 193 9045
spec 2514 9045 2515
subst 9048 9045 341 9047 9062
subst 2513 341 9045 10953 9064
mp 10951 10952 10954
mp 10941 10950 10955
mp 10897 10937 10956
mp 10884 10893 10957
intro 10958
gen 10959
gen 10960
mp 686 10879 10961
intro 10962
= 6936 727
imp 10964 89
all 10965
imp 10966 89
* 112 64
= 10968 69
spec 10965 64 1206
* 127 7089
= 10971 1
* 671 5
* 7283 17
= 10974 8409
refl 10973
law 10976
subst 10975 671 17 1206 10977
= 1 10974
spec 7788 1 7789
spec 7318 5 10980
subst 10979 10973 10968 10981 10977
subst 10972 10973 69 10978 10982
mp 10969 10970 10983
intro 10984
mp 10967 1206 10985
intro 10986
gen 10987
mp 674 1206 10988
intro 10989
dne 10990
intro 10991
gen 10992
gen 10993
gen 10994
mp 683 10963 10995
intro 10996
+ 8581 1
= 10998 69
imp 10999 89
all 11000
imp 11001 89
= 341 8581
imp 11003 89
all 11004
imp 11005 89
= 10998 5
imp 11007 89
all 11008
imp 11009 89
imp 11010 662
imp 11006 11011
spec 10634 8581 10635
spec 11012 59 11013
= 51 8581
= 51 1
imp 11016 662
spec 110 51 1206
spec 11017 8581 11018
= 1 8581
refl 8581
law 11021
subst 11020 8581 51 8596 11022
mp 11015 11019 11023
mp 11006 11014 11024
= 10998 148
imp 11026 89
all 11027
imp 11028 89
imp 662 11029
imp 844 11030
= 5965 7283
imp 11032 89
all 11033
imp 11034 89
imp 108 11035
imp 738 11036
all 11037
spec 5980 5 5981
spec 11038 51 11039
spec 11031 1 11040
mp 658 11041 1206
mp 662 11042 1206
mp 11002 11025 11043
intro 11044
intro 11045
gen 11046
gen 11047
mp 670 10997 11048
intro 11049
= 0 349
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
imp 347 11055
imp 11056 89
imp 572 371
all 11058
= 0 384
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
imp 382 11064
imp 11065 89
imp 11059 11066
imp 11059 89
= 0 398
imp 11069 89
all 11070
imp 11071 89
imp 11072 89
imp 397 11073
imp 11074 89
imp 11068 11075
imp 11076 89
imp 11067 11077
imp 11078 89
imp 5095 11079
imp 360 11080
all 11081
all 11082
imp 11057 89
imp 11083 11084
imp 11085 89
imp 11086 89
imp 11057 11087
imp 11088 89
imp 11089 89
all 11090
imp 11091 89
spec 651 0 1206
* 51 0
s 11094
= 341 11095
imp 11096 89
all 11097
imp 11098 89
* 1 11095
+ 11100 0
= 0 11101
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
imp 11099 11106
imp 11107 89
* 168 0
s 11109
= 7 11110
imp 11111 89
all 11112
imp 11113 89
* 1 11110
+ 11115 5
= 0 11116
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
imp 11114 11121
imp 11122 89
* 376 0
s 11124
= 375 11125
imp 11126 89
all 11127
imp 11128 89
* 1 11125
+ 11130 6
= 0 11131
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
imp 11129 11136
imp 11137 89
imp 1042 11138
= 7 11125
imp 11140 89
all 11141
imp 11142 89
+ 11130 5
= 0 11144
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
imp 11143 11149
imp 11150 89
imp 1043 11151
imp 11152 89
imp 11139 11153
imp 11154 89
imp 11123 11155
imp 360 11156
all 11157
all 11158
imp 11108 89
imp 11159 11160
imp 11161 89
imp 11162 89
imp 11108 11163
imp 11164 89
spec 11090 0 1206
+ 51 0
= 11167 11095
spec 11097 0 1206
= 11167 1
= 1 11095
= 11095 193
mul0 51
law 11173
refl 11095
law 11175
subst 11172 11094 0 11174 11176
subst 11171 11095 51 11177 11176
add0 51
law 11179
subst 11170 51 11095 11178 11180
mp 11168 11169 11181
intro 11182
mp 11099 1206 11183
* 0 11095
+ 11185 0
= 0 11186
spec 11103 0 1206
= 1 11186
= 11186 1
+ 0 0
add0 0
law 11192
= 11186 9050
= 11185 1
* 0 51
spec 49 51 1206
= 11185 48
refl 11185
law 11199
subst 11198 11095 51 11177 11200
subst 11195 11196 0 11197 11201
refl 11186
law 11203
subst 11194 11185 0 11202 11204
subst 11190 11191 0 11193 11205
subst 11189 11186 0 11206 11204
mp 11187 11188 11207
intro 11208
mp 11105 11184 11209
intro 11210
mp 11108 1206 11211
mp 11159 1206 5135
mp 11108 11213 11211
intro 11214
mp 11162 11212 11215
intro 11216
mp 11165 11166 11217
intro 11218
mp 11092 11093 11219
intro 11220
gen 11221
mp 654 11050 11222
intro 11223
imp 1120 104
imp 2958 11225
all 11226
all 11227
imp 623 11228
all 11229
= 224 343
imp 11231 89
all 11232
imp 11233 89
+ 348 127
= 17 11235
imp 11236 89
all 11237
imp 11238 89
imp 11239 89
imp 11234 11240
imp 11241 89
imp 11242 89
imp 1345 11243
imp 11244 89
imp 11245 89
imp 356 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
all 11252
imp 11253 89
imp 1345 427
imp 11255 89
imp 11256 89
imp 356 11257
imp 11258 89
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
all 11263
imp 11264 89
imp 11265 104
imp 11254 11266
all 11267
all 11268
ind 623
imp 1370 191
spec 440 17 1206
spec 11271 1 11272
mp 11265 11273 1206
subst 1123 1 0 11274 1214
spec 11271 5 11272
mp 11254 11276 1206
subst 1611 0 1 11275 11277
intro 11278
intro 11279
gen 11280
gen 11281
mp 11269 11270 11282
= 17 193
imp 2869 11284
imp 2961 1611
imp 11286 89
imp 11285 11287
imp 11288 89
imp 11289 89
imp 1673 11290
imp 11291 89
imp 11292 89
all 11293
imp 629 370
imp 365 11295
all 11296
imp 11297 194
imp 11297 89
imp 11299 104
imp 11300 89
imp 11298 11301
imp 11302 89
imp 11303 89
imp 1733 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
imp 2797 11309
imp 480 577
all 11311
imp 11312 194
imp 11312 89
imp 11314 104
imp 11315 89
imp 11313 11316
imp 11317 89
imp 11318 89
imp 1761 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 2974 11324
all 11325
spec 594 112 1206
spec 11326 17 11327
spec 11310 5 11328
mp 2958 11329 1206
imp 11297 11284
imp 11299 1611
imp 11332 89
imp 11331 11333
imp 11334 89
imp 11335 89
imp 1733 11336
imp 11337 89
imp 11338 89
all 11339
imp 3526 1430
all 11341
all 11342
* 2738 5
s 11344
= 414 11345
imp 11346 89
all 11347
imp 11348 89
* 1 11345
+ 11350 112
= 17 11351
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
imp 11349 11356
imp 11357 89
imp 11358 89
imp 11343 11359
imp 11360 89
imp 11361 89
imp 356 11362
imp 11363 89
imp 11364 89
all 11365
imp 11366 89
imp 11367 89
all 11368
imp 11369 89
imp 3259 194
imp 3261 104
imp 11372 89
imp 11371 11373
imp 11374 89
imp 11375 89
imp 11370 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 2859 11381
imp 475 1430
all 11383
all 11384
imp 11385 509
imp 11386 89
imp 11387 89
imp 356 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
imp 524 2055
all 11397
all 11398
imp 11399 557
imp 11400 89
imp 11401 89
imp 356 11402
imp 11403 89
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
imp 529 577
all 11411
imp 11412 194
imp 11412 89
imp 11414 104
imp 11415 89
imp 11413 11416
imp 11417 89
imp 11418 89
imp 11410 11419
imp 11420 89
imp 11421 89
all 11422
imp 11423 89
imp 11396 11424
all 11425
spec 594 127 1206
spec 11426 112 11427
spec 11382 5 11428
mp 2773 11429 1206
= 112 17
mp 11332 1206 1206
intro 11432
intro 11433
mp 11334 1206 11434
intro 11435
dne 11436
mp 11299 11437 1206
subst 6258 17 1 11438 6265
= 1622 11345
imp 11440 89
all 11441
imp 11442 89
+ 11350 225
= 17 11444
imp 11445 89
all 11446
imp 11447 89
imp 11448 89
imp 11443 11449
imp 11450 89
imp 11451 89
imp 11343 11452
imp 11453 89
imp 11454 89
imp 356 11455
imp 11456 89
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
all 11461
imp 11462 89
imp 11370 1611
imp 11463 11464
= 169 1371
imp 11466 89
all 11467
imp 11468 89
imp 11469 2055
all 11470
all 11471
* 2800 5
s 11473
= 224 11474
imp 11475 89
all 11476
imp 11477 89
* 1 11474
+ 11479 127
= 17 11480
imp 11481 89
all 11482
imp 11483 89
imp 11484 89
imp 11478 11485
imp 11486 89
imp 11487 89
imp 11472 11488
imp 11489 89
imp 11490 89
imp 356 11491
imp 11492 89
imp 11493 89
all 11494
imp 11495 89
imp 11496 89
all 11497
imp 11498 89
= 414 11474
imp 11500 89
all 11501
imp 11502 89
+ 11479 112
= 17 11504
imp 11505 89
all 11506
imp 11507 89
imp 11508 89
imp 11503 11509
imp 11510 89
imp 11511 89
imp 11472 11512
imp 11513 89
imp 11514 89
imp 356 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
imp 11520 89
all 11521
imp 11522 89
imp 11523 104
imp 11499 11524
all 11525
spec 11526 5 1206
spec 11465 1 11527
mp 1709 11528 1206
mp 1733 11529 1206
subst 1611 1 17 11439 11530
= 112 6
imp 11297 11532
= 112 5
imp 11299 11534
imp 11535 89
imp 11533 11536
mp 11535 1206 1206
intro 11538
intro 11539
mp 11537 1206 11540
intro 11541
dne 11542
mp 11299 11543 1206
subst 5562 5 17 11531 11544
mp 11431 1206 11545
intro 11546
mp 11331 1206 1206
intro 11548
intro 11549
mp 11334 1206 11550
intro 11551
dne 11552
mp 11297 11553 1206
subst 6258 17 193 11554 6265
= 168 193
subst 11556 5 1 11530 10933
subst 9019 193 17 11555 11557
mp 11533 1206 1206
intro 11559
intro 11560
mp 11537 1206 11561
intro 11562
dne 11563
mp 11297 11564 1206
subst 5562 6 17 11558 11565
mp 11431 1206 11566
intro 11567
mp 11299 11547 11568
intro 11569
dne 11570
intro 11571
mp 11335 1206 1206
intro 11573
intro 11574
mp 11337 1206 11575
intro 11576
dne 11577
mp 11335 11572 11578
intro 11579
mp 1733 1206 1206
intro 11581
intro 11582
mp 11337 1206 11583
intro 11584
dne 11585
mp 1733 11580 11586
intro 11587
mp 11338 11588 1206
mp 11431 1206 11589
intro 11590
gen 11591
mp 11340 11430 11592
intro 11593
dne 11594
intro 11595
mp 11289 1206 1206
intro 11597
intro 11598
mp 11291 1206 11599
intro 11600
dne 11601
mp 11289 11596 11602
intro 11603
mp 1673 1206 1206
intro 11605
intro 11606
mp 11291 1206 11607
intro 11608
dne 11609
mp 1673 11604 11610
intro 11611
mp 11292 11612 1206
mp 37 1206 11613
intro 11614
gen 11615
mp 11294 11330 11616
intro 11617
dne 11618
intro 11619
intro 11620
gen 11621
gen 11622
intro 11623
gen 11624
mp 11230 11283 11625
gen 11626
mp 625 11224 11627
intro 11628
imp 11294 89
= 112 193
imp 11297 11631
= 112 1
imp 11299 11633
imp 11634 89
imp 11632 11635
imp 11636 89
imp 11637 89
imp 1733 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
s 9654
= 7 11644
imp 11645 89
all 11646
imp 11647 89
* 1 11644
+ 11649 5
= 112 11650
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
imp 11648 11655
imp 11656 89
imp 11657 89
all 11658
imp 3291 89
all 11660
imp 11661 89
all 11662
spec 468 5 1206
spec 11663 1 11664
spec 466 112 11665
= 127 193
imp 3259 11667
imp 3261 5562
imp 11669 89
imp 11668 11670
imp 11671 89
imp 11672 89
imp 11370 11673
imp 11674 89
imp 11675 89
all 11676
imp 11677 89
spec 11676 1 1206
= 127 349
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
imp 347 11684
imp 11685 89
= 470 285
imp 11687 89
all 11688
imp 11689 89
imp 11690 89
imp 283 11691
imp 11692 89
= 470 384
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
imp 382 11698
imp 11699 89
imp 1145 11700
= 470 398
imp 11702 89
all 11703
imp 11704 89
imp 11705 89
imp 397 11706
imp 11707 89
imp 1147 11708
imp 11709 89
imp 11701 11710
imp 11711 89
imp 11693 11712
imp 1618 11713
all 11714
all 11715
= 169 1624
imp 11717 89
all 11718
imp 11719 89
+ 1629 17
= 127 11721
imp 11722 89
all 11723
imp 11724 89
imp 11725 89
imp 11720 11726
imp 11727 89
imp 11728 89
imp 11716 11729
imp 11730 89
imp 11731 89
imp 11686 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
spec 1731 17 1206
= 341 3372
imp 11739 89
all 11740
imp 11741 89
+ 3377 0
= 112 11743
imp 11744 89
all 11745
imp 11746 89
imp 11747 89
imp 11742 11748
imp 11749 89
* 376 127
s 11751
= 375 11752
imp 11753 89
all 11754
imp 11755 89
* 1 11752
+ 11757 6
= 225 11758
imp 11759 89
all 11760
imp 11761 89
imp 11762 89
imp 11756 11763
imp 11764 89
imp 531 11765
= 7 11752
imp 11767 89
all 11768
imp 11769 89
+ 11757 5
= 225 11771
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
imp 11770 11776
imp 11777 89
imp 533 11778
imp 11779 89
imp 11766 11780
imp 11781 89
imp 1015 11782
imp 524 11783
all 11784
all 11785
imp 11786 11658
imp 11787 89
imp 11788 89
imp 11750 11789
imp 11790 89
spec 11735 5 1206
mp 11750 1206 1206
= 414 2738
imp 11794 89
all 11795
imp 11796 89
* 1049 225
s 11798
= 375 11799
imp 11800 89
all 11801
imp 11802 89
* 1 11799
+ 11804 6
= 470 11805
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
imp 11803 11810
imp 11811 89
imp 2181 11812
= 7 11799
imp 11814 89
all 11815
imp 11816 89
+ 11804 5
= 470 11818
imp 11819 89
all 11820
imp 11821 89
imp 11822 89
imp 11817 11823
imp 11824 89
imp 2183 11825
imp 11826 89
imp 11813 11827
imp 11828 89
imp 4400 11829
imp 11797 11830
* 376 470
s 11832
= 375 11833
imp 11834 89
all 11835
imp 11836 89
* 1 11833
+ 11838 6
= 361 11839
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
imp 11837 11844
imp 11845 89
imp 1377 11846
= 7 11833
imp 11848 89
all 11849
imp 11850 89
+ 11838 5
= 361 11852
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
imp 11851 11857
imp 11858 89
imp 1379 11859
imp 11860 89
imp 11847 11861
imp 11862 89
imp 873 11863
imp 2804 11864
all 11865
spec 11866 5 1206
spec 11831 1 11867
= 2419 1085
imp 11869 89
all 11870
imp 11871 89
imp 4641 2505
imp 4907 11873
spec 5122 470 5123
spec 11874 471 11875
mp 524 11876 1206
spec 102 470 1206
mp 11872 11877 11878
mp 1089 11868 11879
mp 1015 11880 1206
intro 11881
intro 11882
gen 11883
gen 11884
mp 11786 1206 11885
mp 11657 11886 1206
intro 11887
mp 11788 11793 11888
intro 11889
mp 11791 11792 11890
intro 11891
mp 11737 11738 11892
intro 11893
mp 1733 1206 11894
* 1093 17
s 11896
= 375 11897
imp 11898 89
all 11899
imp 11900 89
* 1 11897
+ 11902 6
= 112 11903
imp 11904 89
all 11905
imp 11906 89
imp 11907 89
imp 11901 11908
imp 11909 89
= 224 11897
imp 11911 89
all 11912
imp 11913 89
+ 11902 127
= 112 11915
imp 11916 89
all 11917
imp 11918 89
imp 11919 89
imp 11914 11920
imp 11921 89
* 2746 112
s 11923
= 1622 11924
imp 11925 89
all 11926
imp 11927 89
* 1 11924
+ 11929 225
= 127 11930
imp 11931 89
all 11932
imp 11933 89
imp 11934 89
imp 11928 11935
imp 11936 89
= 7 11924
imp 11938 89
all 11939
imp 11940 89
+ 11929 5
= 127 11942
imp 11943 89
all 11944
imp 11945 89
imp 11946 89
imp 11941 11947
imp 11948 89
imp 11949 5562
imp 11937 11950
* 2808 127
s 11952
= 169 11953
imp 11954 89
all 11955
imp 11956 89
* 1 11953
+ 11958 17
= 225 11959
imp 11960 89
all 11961
imp 11962 89
imp 11963 89
imp 11957 11964
imp 11965 89
= 7 11953
imp 11967 89
all 11968
imp 11969 89
+ 11958 5
= 225 11971
imp 11972 89
all 11973
imp 11974 89
imp 11975 89
imp 11970 11976
imp 11977 89
imp 11978 104
imp 11966 11979
all 11980
imp 4400 104
imp 4388 11982
all 11983
all 11984
= 361 314
imp 11986 89
all 11987
imp 11988 89
imp 11989 89
imp 312 11990
imp 11991 89
= 361 326
imp 11993 89
all 11994
imp 11995 89
imp 11996 89
imp 325 11997
imp 11998 89
imp 11999 104
imp 11992 12000
all 12001
all 12002
all 12003
spec 339 17 1206
spec 12004 5 12005
spec 11985 223 12006
spec 11981 112 12007
spec 11951 193 12008
mp 11922 12009 1206
imp 11297 11910
= 7 11897
imp 12012 89
all 12013
imp 12014 89
+ 11902 5
= 112 12016
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
imp 12015 12021
imp 12022 89
imp 11299 12023
imp 12024 89
imp 12011 12025
= 1622 226
imp 12027 89
all 12028
imp 12029 89
= 4179 471
imp 12031 89
all 12032
imp 12033 89
* 471 112
s 12035
= 7 12036
imp 12037 89
all 12038
imp 12039 89
* 1 12036
+ 12041 5
= 127 12042
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
imp 12040 12047
imp 12048 89
= 375 11924
imp 12050 89
all 12051
imp 12052 89
+ 11929 6
= 127 12054
imp 12055 89
all 12056
imp 12057 89
imp 12058 89
imp 12053 12059
imp 12060 89
imp 3259 12061
imp 3261 11949
imp 12063 89
imp 12062 12064
imp 12065 89
imp 12049 12066
imp 12034 12067
imp 1089 11783
all 12069
spec 12070 127 1206
spec 12068 1 12071
spec 92 223 1206
mp 12030 12072 12073
mp 11657 12074 1206
mp 12011 1206 1206
intro 12076
intro 12077
mp 12026 12075 12078
intro 12079
dne 12080
mp 11297 12081 1206
mp 11910 12010 12082
intro 12083
mp 11632 1206 12084
spec 11951 1 12008
mp 11922 12086 1206
mp 12024 1206 1206
intro 12088
intro 12089
mp 12026 12075 12090
intro 12091
dne 12092
mp 11299 12093 1206
mp 12023 12087 12094
intro 12095
mp 11634 12085 12096
intro 12097
mp 11637 11895 12098
intro 12099
mp 11640 11679 12100
intro 12101
mp 11678 1206 12102
intro 12103
gen 12104
mp 11659 11666 12105
intro 12106
dne 12107
intro 12108
mp 508 1206 1206
intro 12110
intro 12111
mp 510 1206 12112
intro 12113
dne 12114
mp 508 12109 12115
intro 12116
mp 492 1206 1206
intro 12118
intro 12119
mp 510 1206 12120
intro 12121
dne 12122
mp 492 12117 12123
intro 12124
mp 511 1206 1206
intro 12126
intro 12127
mp 513 1206 12128
intro 12129
dne 12130
mp 511 12125 12131
intro 12132
mp 513 1206 4133
intro 12134
dne 12135
mp 356 12133 12136
intro 12137
mp 514 12138 1206
mp 11643 1206 12139
intro 12140
gen 12141
mp 516 1206 12142
intro 12143
dne 12144
mp 11630 1206 12145
intro 12146
gen 12147
mp 519 1206 12148
intro 12149
dne 12150
intro 12151
gen 12152
gen 12153
gen 12154
mp 595 11629 12155
intro 12156
imp 301 89
all 12158
+ 821 5
= 12160 17
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
imp 325 12165
imp 12166 89
imp 12167 89
all 12168
imp 12169 89
* 193 5
spec 457 12171 1206
spec 12170 17 12172
imp 333 89
all 12174
imp 12175 89
spec 12174 1 1206
= 12160 225
imp 12178 89
all 12179
imp 12180 89
imp 12181 89
imp 325 12182
imp 12183 89
imp 12184 333
* 751 1
+ 12186 5
= 12187 470
imp 12188 89
all 12189
imp 12190 89
imp 12191 89
imp 3134 12192
imp 12193 89
imp 12194 3143
all 12195
= 294 361
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
imp 283 12201
imp 12202 89
= 361 285
imp 12204 89
all 12205
imp 12206 89
imp 12207 89
imp 283 12208
imp 12209 89
imp 12203 12210
all 12211
all 12212
spec 462 112 1206
spec 12213 17 12214
spec 12196 5 12215
spec 12185 1 12216
mp 301 12217 1206
mp 292 12177 12218
intro 12219
mp 12176 1206 12220
intro 12221
gen 12222
mp 12159 12173 12223
intro 12224
dne 12225
gen 12226
gen 12227
gen 12228
mp 469 12157 12229
intro 12230
mp 283 1206 1206
intro 12232
intro 12233
mp 300 1206 12234
intro 12235
dne 12236
mp 283 1206 12237
mp 298 1206 1206
intro 12239
intro 12240
mp 300 1206 12241
intro 12242
dne 12243
spec 316 1 1206
= 225 1
+ 5846 17
= 12247 42
= 821 313
spec 66 279 1206
spec 12249 1 12250
refl 294
law 12252
subst 12248 293 284 12251 12253
= 1 12247
subst 12255 294 127 1206 12253
subst 12246 294 285 12254 12256
mp 286 12245 12257
intro 12258
mp 318 1206 12259
intro 12260
gen 12261
mp 297 12244 12262
intro 12263
dne 12264
mp 289 12238 12265
intro 12266
intro 12267
gen 12268
gen 12269
gen 12270
gen 12271
mp 463 12231 12272
intro 12273
= 264 168
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
imp 263 12279
imp 12280 89
imp 12281 89
all 12282
imp 12283 89
imp 456 12284
all 12285
= 7 168
imp 12287 89
all 12288
imp 12289 89
+ 9786 5
= 12291 0
imp 12292 89
all 12293
imp 12294 89
imp 12295 89
imp 12290 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
ind 456
+ 58 0
= 12303 0
imp 12304 89
all 12305
imp 12306 89
imp 12307 89
imp 445 12308
imp 12309 89
spec 12299 0 1206
* 193 0
+ 12312 0
= 12313 0
spec 12305 0 1206
* 6 0
+ 12316 0
= 12317 1
mul0 193
law 12319
add0 12312
law 12321
subst 12318 12312 0 12320 12322
mp 12314 12315 12323
intro 12324
mp 12307 10626 12325
intro 12326
mp 12310 12311 12327
intro 12328
mp 12301 12302 12329
+ 234 5
= 12331 246
imp 12332 89
all 12333
imp 12334 89
imp 12335 89
imp 8077 12336
imp 12337 89
imp 12338 89
all 12339
imp 12340 89
mp 450 1206 1206
intro 12342
intro 12343
mp 452 1206 12344
intro 12345
dne 12346
+ 9192 5
= 12348 223
imp 12349 89
all 12350
imp 12351 89
imp 12352 89
imp 8164 12353
imp 12354 89
imp 12355 89
all 12356
imp 12357 89
= 6 246
imp 12359 89
= 3411 223
imp 12361 89
all 12362
imp 12363 89
+ 234 168
= 12365 246
imp 12366 89
all 12367
imp 12368 89
imp 12369 89
imp 12364 12370
imp 12371 89
spec 12356 6 1206
imp 9019 89
= 1050 5
imp 12375 89
all 12376
imp 12377 89
imp 12374 12378
imp 2505 12379
spec 210 6 1206
spec 12380 246 12381
mp 5067 12382 1206
mp 12360 12383 1206
mp 12364 1206 12384
+ 251 6
= 12386 168
spec 12367 1 1206
+ 231 168
= 12389 1
s 264
+ 231 17
s 12392
= 12393 193
refl 12391
law 12395
subst 12394 264 17 1206 12396
addS 251 5
law 12398
subst 12390 12391 168 12397 12399
mp 12387 12388 12400
intro 12401
mp 12369 12385 12402
intro 12403
mp 12372 12373 12404
intro 12405
mp 12358 1206 12406
intro 12407
+ 234 0
= 12409 246
imp 12410 89
all 12411
imp 12412 89
imp 12413 89
imp 5954 12414
imp 12415 89
spec 12356 0 1206
spec 445 112 1206
mp 5954 1206 12418
* 246 193
+ 12420 0
= 12421 168
spec 12411 193 1206
* 223 6
+ 12424 0
= 12425 1
+ 251 246
+ 231 223
= 12428 1
+ 64 1
+ 64 168
= 12430 12431
= 1 223
subst 10704 6 246 1206 10933
refl 246
law 12435
subst 12433 246 6 12434 12436
+ 58 6
refl 12438
law 12439
subst 12432 6 246 12437 12440
subst 12429 12386 168 12400 12441
mulS 246 1
law 12443
add0 12420
law 12445
subst 12426 12420 12427 12444 12446
subst 12426 12427 168 12442 12447
mp 12422 12423 12448
intro 12449
mp 12413 12419 12450
intro 12451
mp 12416 12417 12452
intro 12453
mp 12358 1206 12454
intro 12455
mp 12360 12408 12456
intro 12457
dne 12458
mp 12358 1206 12459
intro 12460
gen 12461
mp 449 12347 12462
intro 12463
dne 12464
intro 12465
mp 263 1206 1206
intro 12467
intro 12468
mp 452 1206 12469
intro 12470
dne 12471
mp 263 12466 12472
mp 12341 1206 12473
intro 12474
gen 12475
mp 455 1206 12476
intro 12477
dne 12478
intro 12479
gen 12480
mp 12286 12330 12481
gen 12482
mp 458 12274 12483
intro 12484
imp 97 445
spec 175 0 1206
spec 12486 1 12487
mp 97 12488 8059
gen 12489
mp 446 12485 12490
intro 12491
= 5 0
= 17 0
= 224 3372
imp 12495 89
all 12496
imp 12497 89
+ 3377 127
= 112 12499
imp 12500 89
all 12501
imp 12502 89
imp 12503 89
imp 12498 12504
imp 12505 89
imp 3385 11633
imp 12506 12507
= 169 3334
imp 12509 89
all 12510
imp 12511 89
+ 3339 17
= 127 12513
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
imp 12512 12518
imp 12519 89
= 7 3334
imp 12521 89
all 12522
imp 12523 89
+ 3339 5
= 127 12525
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
imp 12524 12530
imp 12531 89
imp 12532 104
imp 12520 12533
all 12534
= 470 314
imp 12536 89
all 12537
imp 12538 89
imp 12539 89
imp 312 12540
imp 12541 89
= 470 326
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
imp 325 12547
imp 12548 89
imp 12549 104
imp 12542 12550
all 12551
all 12552
all 12553
spec 339 5 1206
spec 12554 1 12555
spec 337 0 12556
spec 12535 17 12557
spec 12508 0 12558
mp 426 12559 1206
mp 356 12560 1206
intro 12561
mp 426 1206 1206
intro 12563
intro 12564
mp 428 1206 12565
intro 12566
dne 12567
mp 426 12562 12568
intro 12569
mp 413 1206 1206
intro 12571
intro 12572
mp 428 1206 12573
intro 12574
dne 12575
mp 413 12570 12576
intro 12577
mp 429 1206 1206
intro 12579
intro 12580
mp 431 1206 12581
intro 12582
dne 12583
mp 429 12578 12584
intro 12585
mp 431 1206 4133
intro 12587
dne 12588
mp 356 12586 12589
intro 12590
mp 432 12591 1206
mp 12494 1206 12592
intro 12593
gen 12594
mp 434 1206 12595
intro 12596
dne 12597
mp 12493 1206 12598
intro 12599
gen 12600
mp 437 1206 12601
intro 12602
dne 12603
intro 12604
gen 12605
gen 12606
mp 441 12492 12607
intro 12608
+ 821 17
= 12610 225
imp 12611 89
all 12612
imp 12613 89
imp 12614 89
imp 312 12615
imp 12616 89
+ 6006 112
= 12618 470
imp 12619 89
all 12620
imp 12621 89
imp 12622 89
imp 5827 12623
imp 12624 89
= 7 5179
imp 12626 89
all 12627
imp 12628 89
+ 6006 5
= 12630 470
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
imp 12629 12635
imp 12636 89
imp 12637 1611
imp 12625 12638
+ 6018 17
= 12640 361
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
imp 5214 12645
imp 12646 89
= 7 5210
imp 12648 89
all 12649
imp 12650 89
+ 6018 5
= 12652 361
imp 12653 89
all 12654
imp 12655 89
imp 12656 89
imp 12651 12657
imp 12658 89
imp 12659 104
imp 12647 12660
all 12661
= 252 476
imp 12663 89
all 12664
imp 12665 89
imp 12666 89
imp 250 12667
imp 12668 89
= 264 476
imp 12670 89
all 12671
imp 12672 89
imp 12673 89
imp 263 12674
imp 12675 89
imp 12676 104
imp 12669 12677
all 12678
all 12679
spec 276 127 1206
spec 12680 278 12681
spec 12662 5 12682
spec 12639 1 12683
+ 5184 5
= 470 12685
imp 12686 89
all 12687
imp 12688 89
imp 12689 89
imp 12629 12690
imp 12691 89
imp 12692 12637
+ 6040 5
= 12694 361
imp 12695 89
all 12696
imp 12697 89
imp 12698 89
imp 864 12699
imp 12700 89
imp 873 12701
all 12702
= 476 285
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
imp 283 12708
imp 12709 89
= 294 476
imp 12711 89
all 12712
imp 12713 89
imp 12714 89
imp 283 12715
imp 12716 89
imp 12710 12717
all 12718
all 12719
spec 305 127 1206
spec 12720 112 12721
spec 12703 17 12722
spec 12693 5 12723
mp 321 12724 1206
mp 12617 12684 12725
spec 12693 1 12723
mp 333 12727 1206
mp 12184 12726 12728
intro 12729
intro 12730
gen 12731
gen 12732
gen 12733
gen 12734
gen 12735
mp 340 12609 12736
intro 12737
mp 291 1206 12234
intro 12739
dne 12740
mp 283 1206 12741
spec 12612 1 1206
= 12247 1
subst 12744 285 127 5764 12254
mp 295 12743 12745
intro 12746
mp 12614 1206 12747
intro 12748
gen 12749
mp 288 5754 12750
intro 12751
dne 12752
mp 298 12742 12753
intro 12754
intro 12755
gen 12756
gen 12757
gen 12758
gen 12759
mp 306 12738 12760
intro 12761
imp 236 89
all 12763
= 232 12392
= 2565 2326
= 127 112
imp 12766 12767
= 2255 13
= 225 5
imp 12769 12770
all 12771
spec 46 112 1206
spec 12772 17 12773
spec 12768 231 12774
+ 9654 127
= 12776 1
= 470 1
+ 9192 112
+ 9654 112
= 12779 12780
imp 697 1611
imp 121 12782
spec 214 5 1206
spec 12783 1 12784
= 414 226
imp 12786 89
all 12787
imp 12788 89
= 224 471
imp 12790 89
all 12791
imp 12792 89
+ 542 112
= 12794 470
+ 9192 127
= 12796 470
imp 12797 204
imp 12795 12798
imp 12793 12799
= 1622 1085
imp 12801 89
all 12802
imp 12803 89
+ 1623 127
= 12805 361
* 471 1
+ 12807 225
= 12808 361
imp 12809 204
imp 12806 12810
imp 12804 12811
all 12812
= 4179 2738
imp 12814 89
all 12815
imp 12816 89
+ 1683 225
= 12818 476
* 1085 1
+ 12820 17
= 12821 476
imp 12822 204
imp 12819 12823
imp 12817 12824
all 12825
all 12826
= 224 2800
imp 12828 89
all 12829
imp 12830 89
+ 11344 112
= 12832 525
* 2738 1
+ 12834 17
= 12835 525
imp 12836 204
imp 12833 12837
imp 12831 12838
all 12839
all 12840
all 12841
= 232 1139
= 235 1139
imp 12844 204
imp 12843 12845
imp 230 12846
all 12847
all 12848
all 12849
all 12850
spec 244 225 1206
spec 12851 127 12852
spec 12842 17 12853
spec 12827 112 12854
spec 12813 1 12855
spec 12800 5 12856
mp 12789 12857 1206
mp 236 12858 1206
mp 233 12859 1206
mp 108 12785 12860
= 1622 471
imp 12862 89
all 12863
imp 12864 89
= 12776 470
= 12779 470
imp 12867 697
imp 12866 12868
imp 12865 12869
= 4179 1085
imp 12871 89
all 12872
imp 12873 89
+ 1623 225
= 12875 361
+ 12807 127
= 12877 361
imp 12878 204
imp 12876 12879
imp 12874 12880
all 12881
= 3870 2738
imp 12883 89
all 12884
imp 12885 89
+ 1683 470
= 12887 476
imp 12888 12823
imp 12886 12889
all 12890
all 12891
spec 12842 112 12853
spec 12892 17 12893
spec 12882 5 12894
spec 12870 1 12895
mp 230 12896 1206
mp 233 12897 1206
mp 236 12898 1206
mp 204 12861 12899
subst 1800 5 1 12900 1802
subst 1123 1 5 12901 1214
refl 12392
law 12903
subst 12781 5 1 12902 12904
= 1 12794
refl 235
law 12907
subst 12906 235 225 1206 12908
subst 12778 235 12392 12905 12909
subst 12777 225 12392 12910 1206
mp 12765 12775 12911
mp 11431 1206 12912
intro 12913
gen 12914
mp 12764 1206 12915
intro 12916
dne 12917
mp 37 1206 12918
intro 12919
gen 12920
mp 255 1206 12921
intro 12922
dne 12923
intro 12924
mp 268 1206 1206
intro 12926
intro 12927
mp 270 1206 12928
intro 12929
dne 12930
mp 268 12925 12931
intro 12932
mp 270 1206 12469
intro 12934
dne 12935
mp 263 12933 12936
intro 12937
mp 271 12938 1206
intro 12939
mp 256 1206 1206
intro 12941
intro 12942
mp 258 1206 12943
intro 12944
dne 12945
mp 256 12940 12946
intro 12947
mp 250 1206 1206
intro 12949
intro 12950
mp 258 1206 12951
intro 12952
dne 12953
mp 250 12948 12954
intro 12955
mp 259 12956 1206
intro 12957
intro 12958
gen 12959
gen 12960
gen 12961
gen 12962
mp 277 12762 12963
intro 12964
s 12776
+ 12966 1
= 12967 12776
imp 12968 89
all 12969
imp 12970 89
spec 181 232 1206
+ 12794 1
= 12973 12776
imp 12974 89
all 12975
imp 12976 89
= 12967 12794
imp 12978 89
all 12979
imp 12980 89
+ 12035 225
s 12982
+ 12983 1
* 471 17
+ 12985 127
= 12984 12986
imp 12987 89
all 12988
imp 12989 89
+ 12986 1
= 12991 5
imp 12992 89
all 12993
imp 12994 89
= 12984 5
imp 12996 89
all 12997
imp 12998 89
imp 12995 12999
imp 12990 13000
* 1085 127
+ 13002 470
s 13003
+ 13004 1
= 13005 17
imp 13006 89
all 13007
imp 13008 89
= 13005 5
imp 13010 89
all 13011
imp 13012 89
imp 108 13013
imp 13009 13014
all 13015
s 232
spec 125 13017 1206
spec 13016 235 13018
spec 13001 232 13019
+ 9654 226
+ 13021 1
= 13022 12794
imp 13023 89
all 13024
imp 13025 89
= 12967 13021
imp 13027 89
all 13028
imp 13029 89
+ 12035 471
= 12984 13031
imp 13032 89
all 13033
imp 13034 89
+ 13031 1
= 13036 5
imp 13037 89
all 13038
imp 13039 89
imp 13040 12999
imp 13035 13041
spec 13016 12428 13018
spec 13042 235 13043
+ 9654 223
+ 13045 1
= 13046 13021
imp 13047 89
all 13048
imp 13049 89
= 12967 13045
imp 13051 89
all 13052
imp 13053 89
+ 12035 226
= 12984 13055
imp 13056 89
all 13057
imp 13058 89
+ 13055 1
= 13060 5
imp 13061 89
all 13062
imp 13063 89
imp 13064 12999
imp 13059 13065
+ 231 246
spec 13016 13067 13018
spec 13066 12428 13068
= 13017 13067
= 12966 1
imp 13071 12999
spec 110 13017 1206
spec 13072 13067 13073
= 1 13045
addS 231 112
law 13076
refl 13067
law 13078
subst 13075 13067 13017 13077 13079
mp 13070 13074 13080
mp 13054 13069 13081
+ 9654 1
= 13083 9654
imp 13084 89
all 13085
imp 13086 89
+ 12035 1
= 13088 12035
imp 13089 89
all 13090
imp 13091 89
= 1622 5
imp 13093 89
all 13094
imp 13095 89
+ 12035 5
= 13060 13097
imp 13098 89
all 13099
imp 13100 89
imp 13096 13101
imp 13092 13102
+ 13002 1
= 13104 13002
imp 13105 89
all 13106
imp 13107 89
+ 13002 17
+ 13109 1
+ 13002 5
= 13110 13111
imp 13112 89
all 13113
imp 13114 89
imp 108 13115
imp 13108 13116
all 13117
+ 3984 1
= 13119 112
imp 13120 89
all 13121
imp 13122 89
+ 3984 17
+ 13124 1
= 13125 135
imp 13126 89
all 13127
imp 13128 89
imp 108 13129
imp 13123 13130
all 13131
all 13132
spec 144 231 1206
spec 13133 231 13134
spec 13118 246 13135
spec 13103 223 13136
spec 92 231 1206
mp 13087 13137 13138
mp 230 13139 1206
mp 13050 13082 13140
mp 13030 13044 13141
+ 542 1
= 13143 12794
imp 13144 89
all 13145
imp 13146 89
= 13022 542
imp 13148 89
all 13149
imp 13150 89
= 13036 12985
imp 13152 89
all 13153
imp 13154 89
+ 12985 1
= 13156 5
imp 13157 89
all 13158
imp 13159 89
imp 13160 13040
imp 13155 13161
+ 13002 1085
+ 13163 1
= 13164 17
imp 13165 89
all 13166
imp 13167 89
= 13164 5
imp 13169 89
all 13170
imp 13171 89
imp 108 13172
imp 13168 13173
all 13174
spec 125 12428 1206
spec 13175 234 13176
spec 13162 235 13177
* 226 168
+ 13179 1
= 13180 542
imp 13181 89
all 13182
imp 13183 89
= 13022 13179
imp 13185 89
all 13186
imp 13187 89
* 471 246
= 13036 13189
imp 13190 89
all 13191
imp 13192 89
+ 13189 1
= 13194 5
imp 13195 89
all 13196
imp 13197 89
imp 13198 13040
imp 13193 13199
spec 13175 12424 13176
spec 13200 234 13201
= 12428 12424
= 13021 1
imp 13204 13040
spec 110 12428 1206
spec 13205 12424 13206
= 1 13179
mulS 223 5
law 13209
refl 12424
law 13211
subst 13208 12424 12428 13210 13212
mp 13203 13207 13213
mp 13188 13202 13214
= 13194 1623
imp 13216 89
all 13217
imp 13218 89
imp 2505 13219
imp 12034 13220
= 3870 1085
imp 13222 89
all 13223
imp 13224 89
* 1085 17
+ 13226 1
= 13227 1683
imp 13228 89
all 13229
imp 13230 89
imp 108 13231
imp 13225 13232
all 13233
= 3883 112
imp 13235 89
all 13236
imp 13237 89
* 2738 17
+ 13239 1
= 13240 148
imp 13241 89
all 13242
imp 13243 89
imp 108 13244
imp 13238 13245
all 13246
all 13247
spec 157 223 1206
spec 13248 223 13249
spec 13234 6 13250
spec 13221 1 13251
mp 12030 13252 12073
mp 186 13253 1206
mp 13184 13215 13254
mp 13151 13178 13255
= 235 235
spec 13145 17 1206
mp 13257 13258 12908
intro 13259
mp 13147 13256 13260
mp 13026 13142 13261
mp 12981 13020 13262
= 235 232
= 12794 1
imp 13265 12995
spec 110 235 1206
spec 13266 232 13267
= 1 12776
refl 232
law 13270
subst 13269 232 225 1206 13271
subst 13265 225 232 13272 1206
mp 13264 13268 13273
mp 12977 13263 13274
mp 12971 12972 13275
intro 13276
imp 204 89
spec 221 1 1206
spec 220 5 13279
mp 13278 13280 1206
mp 186 13277 13281
intro 13282
dne 13283
intro 13284
intro 13285
intro 13286
gen 13287
gen 13288
gen 13289
gen 13290
gen 13291
gen 13292
mp 245 12965 13293
intro 13294
imp 1123 89
spec 209 5 8286
imp 705 697
spec 206 5 1206
spec 13298 1 13299
mp 200 13300 1206
mp 204 13297 13301
subst 1123 1 5 1206 1214
mp 104 1614 13303
mp 108 1206 13304
intro 13305
mp 13296 13302 13306
intro 13307
gen 13308
gen 13309
mp 222 13295 13310
intro 13311
spec 5122 1 5123
spec 2507 5 13313
spec 3765 1 3766
mp 108 13315 1206
mp 187 13316 1206
mp 186 13314 13317
mp 204 13318 1206
mp 5104 5105 13319
intro 13320
dne 13321
intro 13322
intro 13323
gen 13324
gen 13325
mp 215 13312 13326
intro 13327
mp 192 10564 1206
= 224 112
imp 13330 89
all 13331
imp 13332 89
spec 13331 1 1206
+ 223 5
= 13335 1
= 1 133
refl 135
law 13338
subst 13337 135 17 1206 13339
subst 6258 17 135 13340 6265
= 13335 128
+ 51 2326
+ 112 193
+ 127 6
= 1 13345
= 13345 1
+ 127 6607
= 13348 1
+ 51 2265
= 13350 341
spec 2566 1 2567
refl 2241
law 13353
subst 13351 113 2326 13352 13354
spec 2574 1 2580
subst 13349 2241 13343 13355 13356
= 13345 128
refl 13344
law 13359
subst 13358 193 341 9064 13360
subst 13347 2240 13343 13357 13361
subst 13346 13344 13343 13362 13360
+ 2302 1
+ 2238 5
= 13365 1
+ 2238 1
= 13367 2573
spec 8456 112 8457
spec 13368 1 13369
subst 13366 2241 13343 13355 13370
= 13335 13
refl 414
law 13373
subst 13372 246 2302 7449 13374
subst 13336 13364 13343 13371 13375
subst 13336 13343 13344 13363 13376
subst 13342 193 5 9803 13377
subst 13336 135 17 13341 13378
mp 2498 13334 13379
intro 13380
mp 13333 1206 13381
intro 13382
gen 13383
mp 196 13329 13384
intro 13385
dne 13386
mp 2501 1206 13387
intro 13388
= 112 113
= 1 2334
refl 1600
law 13392
subst 13391 1600 17 1786 13393
subst 13390 0 1 10571 13394
subst 11633 25 5 1206 13395
mp 37 1206 13396
intro 13397
dne 13398
mp 2501 1206 13399
intro 13400
mp 192 13389 13401
intro 13402
dne 13403
mp 2501 1206 13404
intro 13405
gen 13406
mp 107 1206 13407
intro 13408
dne 13409
intro 13410
intro 13411
gen 13412
gen 13413
mp 211 13328 13414
intro 13415
imp 186 89
= 8 168
imp 13418 89
all 13419
imp 13420 89
imp 13417 13421
all 13422
imp 206 13423
all 13424
imp 97 89
imp 13426 10599
all 13427
ind 206
mp 97 1206 8059
intro 13430
dne 13431
intro 13432
gen 13433
mp 13428 13429 13434
= 25 246
imp 13436 89
all 13437
imp 13438 89
spec 174 17 2546
imp 10661 742
spec 13441 1 1206
= 224 6
imp 13443 89
all 13444
imp 13445 89
imp 906 13446
spec 175 17 1206
spec 13447 1 13448
mp 121 13449 1206
subst 5119 193 5 9803 13450
mp 2501 1206 13451
intro 13452
mp 705 13442 13453
mp 697 13440 13454
subst 10657 193 5 9803 13455
mp 13439 1206 13456
intro 13457
gen 13458
mp 196 13329 13459
intro 13460
dne 13461
mp 13421 1206 13462
intro 13463
spec 97 6 1206
subst 10582 0 1 10571 13465
mp 13421 1206 13466
intro 13467
mp 192 13464 13468
intro 13469
dne 13470
intro 13471
gen 13472
intro 13473
gen 13474
mp 13425 13435 13475
mp 207 13416 13476
intro 13477
= 193 0
imp 13479 89
= 6 193
imp 13481 89
all 13482
imp 13483 89
imp 13480 13484
imp 198 13485
all 13486
= 0 0
imp 13488 89
= 0 193
imp 13490 89
all 13491
imp 13492 89
imp 13489 13493
ind 198
refl 0
law 13496
mp 13488 1206 13497
intro 13498
dne 13499
intro 13500
mp 13494 13495 13501
spec 13482 1 1206
mp 2512 13503 2518
intro 13504
intro 13505
intro 13506
gen 13507
mp 13487 13502 13508
mp 199 13478 13509
intro 13510
mp 186 13314 1206
spec 109 5 1211
subst 1800 5 1 1206 1802
mp 1123 13513 13514
mp 204 13512 13515
mp 5104 5105 13516
intro 13517
intro 13518
gen 13519
gen 13520
mp 190 13511 13521
intro 13522
nz 1
law 13524
+ 5 193
= 13526 1791
+ 1 6
= 13528 9050
= 6 0
imp 13529 13530
+ 1 168
= 13532 13
= 168 5
imp 13533 13534
all 13535
spec 46 193 1206
spec 13536 0 13537
spec 13531 5 13538
+ 17 6
= 13540 1
subst 9004 5 1791 1799 1206
+ 17 6607
= 13543 1
+ 17 341
= 13545 9013
spec 6692 51 6693
spec 13546 1 13547
subst 13544 7915 9001 9011 13548
= 13540 25
refl 13526
law 13551
subst 13550 193 341 9064 13552
subst 13541 7914 9001 13549 13553
subst 13541 9001 7 9040 13554
subst 13541 7 1791 13542 13555
mp 13527 13539 13556
mp 13479 13525 13557
mp 89 1206 13558
intro 13559
gen 13560
mp 179 1206 13561
intro 13562
dne 13563
intro 13564
gen 13565
mp 182 13523 13566
intro 13567
spec 10943 1 1206
+ 246 5
= 13570 193
= 1 135
refl 25
law 13573
subst 13572 25 5 1206 13574
subst 1800 5 25 13575 1802
= 13570 1
+ 51 42
s 25
s 135
= 1 13580
= 13580 1
+ 42 51
+ 5 112
+ 13584 51
= 13585 1
+ 1 2300
spec 7916 17 7918
+ 1 2325
+ 5 2330
= 13590 8
refl 13589
law 13592
subst 13591 2325 2300 2329 13593
+ 13584 1
= 13595 6690
spec 22 17 6390
spec 13596 51 13597
subst 13586 13589 13587 13594 13598
subst 13586 13587 13578 13588 13599
s 42
= 1 13585
+ 42 0
s 13603
+ 13584 0
s 13605
= 13606 193
add0 42
law 13608
refl 13604
law 13610
subst 13607 13603 42 13609 13611
addS 42 0
law 13613
subst 13586 13604 13601 13612 13614
refl 13583
law 13616
subst 13602 13583 13601 13615 13617
= 13580 193
spec 2327 1 2328
refl 13579
law 13621
subst 13619 25 42 13620 13622
subst 13582 13601 13583 13618 13623
subst 13582 13583 13578 13600 13624
subst 13581 13579 13578 13625 13622
+ 2302 5
= 13627 1
+ 51 135
= 13629 341
refl 9013
law 13631
subst 13630 25 42 13620 13632
= 13364 2241
spec 8456 17 8457
spec 13634 1 13635
subst 13628 9013 13578 13633 13636
= 13570 13
refl 169
law 13639
subst 13638 168 2300 2346 13640
subst 13577 9012 13578 13637 13641
subst 13577 13578 13579 13626 13642
subst 13571 25 5 13576 13643
mp 170 13569 13644
intro 13645
mp 10945 1206 13646
intro 13647
gen 13648
mp 107 1206 13649
intro 13650
dne 13651
intro 13652
gen 13653
gen 13654
mp 176 13568 13655
intro 13656
spec 130 1 1206
+ 113 5
= 13659 18
= 2266 113
= 2265 112
imp 13661 13662
= 4556 8
= 4555 5
imp 13664 13665
all 13666
spec 40 113 1206
spec 13667 17 13668
spec 13663 5 13669
+ 2265 17
= 13671 1
+ 1 13584
+ 133 5
= 1 13674
= 13674 1
+ 2228 5
= 13677 1
+ 5 2326
spec 32 112 6708
+ 17 2265
= 13681 25
refl 6690
law 13683
subst 13682 113 2326 13352 13684
+ 2228 1
+ 17 128
= 13686 13687
spec 6347 112 6348
spec 13688 1 13689
subst 13678 6690 13679 13685 13690
subst 13678 13679 13673 13680 13691
= 13674 13
spec 2566 5 2567
refl 159
law 13695
subst 13693 135 13584 13694 13696
subst 13676 13595 13673 13692 13697
subst 13675 159 13673 13698 13696
+ 2326 5
+ 5 127
+ 13701 17
= 13702 1
+ 1 135
+ 5 133
= 13705 8
refl 13704
law 13707
subst 13706 135 13584 13694 13708
+ 13701 1
= 13710 2244
spec 22 112 6390
spec 13711 5 13712
subst 13703 13704 13673 13709 13713
= 13671 42
refl 13659
law 13716
subst 13715 113 2326 13352 13717
subst 13672 13700 13673 13714 13718
subst 13672 13673 159 13699 13719
subst 13672 159 18 1206 13720
mp 13660 13670 13721
mp 114 13658 13722
intro 13723
mp 132 1206 13724
intro 13725
gen 13726
mp 162 1206 13727
intro 13728
dne 13729
intro 13730
gen 13731
gen 13732
gen 13733
mp 167 13657 13734
intro 13735
* 225 112
+ 13737 1
= 13738 146
imp 13739 89
all 13740
imp 13741 89
* 470 127
+ 13743 1
= 13744 13737
imp 13745 89
all 13746
imp 13747 89
+ 7065 6936
+ 13737 13749
= 13750 146
spec 13746 13749 1206
+ 7090 64
+ 13743 13753
= 13754 7572
= 1 2409
refl 826
law 13757
subst 13756 826 127 1206 13758
subst 5761 127 826 13759 5763
* 2409 5
+ 7090 13761
+ 13743 13762
* 2409 1
= 13763 13764
= 1 2265
refl 113
law 13767
subst 13766 113 17 1206 13768
subst 6258 17 113 13769 6265
= 13763 1
+ 7065 7199
+ 6271 13772
+ 64 13773
* 826 113
* 2409 2265
= 1 13776
= 13776 1
+ 5 225
* 13779 2326
+ 17 470
* 13781 13701
= 13782 1
+ 64 7065
+ 6271 7199
+ 13784 13785
+ 7089 7090
* 127 470
+ 6290 13788
+ 13787 13789
= 13790 1
+ 7065 13785
+ 64 13792
+ 7090 13789
+ 7089 13794
= 13795 7108
+ 7090 6317
+ 6290 8441
= 13797 13798
spec 9473 6271 9474
spec 13799 7199 13800
refl 13793
law 13802
subst 13796 13792 13773 13801 13803
+ 13787 1
+ 7089 8441
= 13805 13806
spec 7219 7065 7220
spec 13807 13785 13808
subst 13791 13793 13774 13804 13809
* 5 2326
* 225 2326
+ 13811 13812
* 17 13701
* 470 13701
+ 13814 13815
= 13816 1
+ 13784 13812
+ 13787 13815
= 13819 13805
= 13815 1
+ 6604 13737
+ 6909 13743
= 13823 1
+ 6271 13737
+ 6290 13743
= 13826 6317
spec 6916 112 6917
refl 13825
law 13829
subst 13827 13737 7199 13828 13830
+ 1 13743
= 13823 13832
refl 13822
law 13834
subst 13833 6604 6271 6918 13835
subst 13824 13825 13785 13831 13836
* 470 8
+ 6909 6915
= 13838 13839
* 361 8
* 361 5
+ 13842 9617
= 13841 13843
all 13844
spec 74 225 1206
spec 13845 1 13846
spec 13840 112 13847
subst 13821 13822 13785 13837 13848
refl 13818
law 13850
subst 13820 13812 13785 13849 13851
+ 1 13815
= 13816 13853
= 13814 1
+ 59 7065
+ 69 7090
= 13857 9310
refl 13856
law 13859
subst 13858 59 64 8501 13860
spec 6458 1 6459
spec 72 112 13862
subst 13855 13856 13784 13861 13863
refl 13813
law 13865
subst 13854 13811 13784 13864 13866
subst 13817 13818 13786 13852 13867
* 13781 1
+ 70 6915
= 13869 13870
* 135 1
+ 671 59
= 13872 13873
all 13874
spec 80 5 1206
spec 13875 225 13876
spec 13871 2326 13877
subst 13783 13813 13786 13868 13878
subst 13783 13786 13774 13810 13879
* 13779 113
* 13781 2265
= 13882 13869
refl 13881
law 13884
subst 13883 113 2326 13352 13885
* 1 2265
= 13776 13887
spec 6551 5 6552
refl 13775
law 13890
subst 13888 826 13779 13889 13891
subst 13778 13881 13780 13886 13892
subst 13778 13780 13774 13880 13893
subst 13777 13775 13774 13894 13891
+ 6271 7065
+ 64 13896
+ 7199 13897
+ 6290 7090
+ 7089 13899
+ 13788 13900
= 13901 1
+ 7199 13896
+ 64 13903
+ 13788 13899
+ 7089 13905
= 13906 7108
= 13905 1
+ 7199 7065
+ 6271 13909
+ 13788 7090
+ 6290 13911
= 13912 6317
+ 13788 1
+ 1 13788
= 13914 13915
spec 15 7199 1206
spec 13916 7065 13917
refl 13910
law 13919
subst 13913 13909 13772 13918 13920
+ 13788 6317
+ 6290 13914
= 13922 13923
* 225 361
+ 13925 8
+ 13925 1
+ 5 13927
= 13926 13928
all 13929
spec 34 7199 1206
spec 13930 6271 13931
spec 13924 7065 13932
subst 13908 13910 13773 13921 13933
refl 13904
law 13935
subst 13907 13903 13773 13934 13936
+ 13788 7108
+ 7089 13914
= 13938 13939
spec 13930 64 13931
spec 13940 13896 13941
subst 13902 13904 13774 13937 13942
* 826 1
+ 7065 13944
+ 7199 13945
+ 13788 13762
= 13947 13914
= 13762 1
+ 64 6271
+ 7065 13950
+ 7089 6290
+ 7090 13952
= 13953 1
+ 7065 6271
+ 64 13955
+ 7090 6290
+ 7089 13957
= 13958 7108
spec 9311 6271 9312
refl 13956
law 13961
subst 13959 13955 13896 13960 13962
+ 7090 7108
= 13964 13806
spec 9473 64 9474
spec 13965 6271 13966
subst 13954 13956 13897 13963 13967
= 13762 8441
= 13761 1
* 13779 1
* 13781 5
= 13972 1
+ 59 6604
+ 69 6909
= 13975 1
+ 64 6604
+ 7089 6909
= 13978 7108
refl 13977
law 13980
subst 13979 6604 6271 6918 13981
= 13975 6922
refl 13974
law 13984
subst 13983 59 64 8501 13985
subst 13976 13977 13950 13982 13986
spec 13871 1 13877
subst 13973 13974 13950 13987 13988
= 13761 64
refl 13944
law 13991
subst 13990 826 13779 13889 13992
subst 13970 13971 13950 13989 13993
refl 13945
law 13995
subst 13969 13944 13950 13994 13996
subst 13949 13951 13897 13968 13997
refl 13946
law 13999
subst 13948 13945 13897 13998 14000
+ 1 13762
= 13763 14002
+ 13737 13945
refl 14004
law 14005
subst 14003 13737 7199 13828 14006
subst 13771 13946 13898 14001 14007
subst 13771 13898 13774 13943 14008
subst 13771 13774 13775 13895 14009
subst 13765 113 17 13770 14010
subst 13755 826 127 13760 14011
mp 13751 13752 14012
intro 14013
mp 13748 1206 14014
intro 14015
gen 14016
mp 116 1206 14017
intro 14018
dne 14019
mp 13742 1206 14020
intro 14021
gen 14022
mp 131 1206 14023
intro 14024
dne 14025
intro 14026
intro 14027
gen 14028
gen 14029
gen 14030
gen 14031
mp 158 13736 14032
intro 14033
+ 2230 1
= 14035 133
imp 14036 89
all 14037
imp 14038 89
+ 1156 1
= 14040 2230
imp 14041 89
all 14042
imp 14043 89
+ 2230 8
= 14045 133
spec 14042 8 1206
+ 1156 18
= 14048 2326
= 14048 2410
= 14048 1
+ 5 2235
+ 1 14052
+ 826 113
+ 2409 2265
= 1 14055
= 14055 1
+ 13779 2326
+ 13781 13701
= 14059 1
+ 1 2235
+ 5 14061
spec 32 2235 6708
+ 225 2326
+ 5 14064
+ 470 13701
+ 17 14066
= 14067 25
= 14066 1
+ 1 2230
+ 5 1156
= 14071 8
spec 6551 112 6552
refl 14070
law 14074
subst 14072 2230 2235 14073 14075
+ 361 8
+ 5 2419
= 14077 14078
all 14079
spec 34 225 1206
spec 14080 1 14081
spec 2317 112 14082
subst 14069 14070 14061 14076 14083
refl 14065
law 14085
subst 14068 14064 14061 14084 14086
+ 13781 1
+ 17 2315
= 14088 14089
spec 6347 225 6348
spec 14090 2326 14091
subst 14060 14065 14062 14087 14092
subst 14060 14062 14053 14063 14093
+ 13779 113
+ 13781 2265
= 14096 14088
refl 14095
law 14098
subst 14097 113 2326 13352 14099
+ 1 2265
= 14055 14101
refl 14054
law 14103
subst 14102 826 13779 13889 14104
subst 14057 14095 14058 14100 14105
subst 14057 14058 14053 14094 14106
subst 14056 14054 14053 14107 14104
+ 2235 13
+ 127 470
+ 14110 6399
= 14111 1
+ 1 13779
+ 112 14113
+ 5 13781
+ 127 14115
= 14116 1
+ 112 13779
+ 1 14118
+ 127 13781
+ 5 14120
= 14121 8
+ 127 25
= 14123 13687
spec 2578 5 2579
spec 14124 225 14125
refl 14119
law 14127
subst 14122 14118 14052 14126 14128
spec 2245 13779 6852
subst 14117 14119 14053 14129 14130
+ 225 13
+ 112 14132
+ 470 6399
+ 127 14134
= 14135 128
= 14134 1
+ 1 826
+ 5 2409
= 14139 8
refl 14138
law 14141
subst 14140 826 13779 13889 14142
spec 2317 5 14082
subst 14137 14138 14113 14143 14144
refl 14133
law 14146
subst 14136 14132 14113 14145 14147
+ 14110 1
+ 127 2315
= 14149 14150
+ 826 1
= 14152 2575
all 14153
spec 23 112 1206
spec 14154 225 14155
spec 14151 13 14156
subst 14112 14133 14114 14148 14157
subst 14112 14114 14053 14131 14158
+ 2235 8
+ 14110 18
= 14161 14149
refl 14160
law 14163
subst 14162 8 13 6650 14164
+ 1 18
= 14048 14166
refl 14045
law 14168
subst 14167 2230 2235 14073 14169
subst 14051 14160 14109 14165 14170
subst 14051 14109 14053 14159 14171
subst 14051 14053 14054 14108 14172
subst 14050 113 17 13770 14173
subst 14049 826 127 13760 14174
mp 14046 14047 14175
intro 14176
mp 14044 1206 14177
intro 14178
gen 14179
mp 116 1206 14180
intro 14181
dne 14182
mp 14039 1206 14183
intro 14184
gen 14185
mp 131 1206 14186
intro 14187
dne 14188
intro 14189
intro 14190
gen 14191
gen 14192
gen 14193
gen 14194
mp 145 14034 14195
intro 14196
= 2243 17
spec 10855 8 1206
+ 225 18
= 14200 1
= 14200 13
= 1 4555
subst 14203 2265 112 1206 4690
refl 112
law 14205
subst 8242 112 2265 14204 14206
+ 1 13701
+ 4555 5
= 1 14209
= 14209 1
+ 4860 5
= 14212 1
+ 5 2565
spec 32 127 6708
+ 17 826
= 14216 25
spec 2256 1 2257
refl 2244
law 14219
subst 14217 128 2565 14218 14220
+ 4860 1
+ 17 1897
= 14222 14223
spec 6347 127 6348
spec 14224 1 14225
subst 14213 2244 14214 14221 14226
subst 14213 14214 14208 14215 14227
= 14209 13
spec 2256 5 2257
refl 2266
law 14231
subst 14229 2265 13701 14230 14232
subst 14211 13710 14208 14228 14233
subst 14210 2266 14208 14234 14232
+ 127 13
+ 225 6399
= 14237 1
+ 5 4555
= 14239 8
refl 14101
law 14241
subst 14240 2265 13701 14230 14242
spec 2318 1 2319
spec 2577 5 14244
subst 14238 14101 14208 14243 14245
= 14200 1897
refl 2243
law 14248
subst 14247 8 13 6650 14249
subst 14201 14236 14208 14246 14250
subst 14201 14208 2266 14235 14251
subst 14202 2265 112 14207 14252
subst 14201 113 17 13770 14253
mp 14198 14199 14254
intro 14255
mp 10857 1206 14256
intro 14257
gen 14258
mp 116 1206 14259
intro 14260
dne 14261
mp 1872 1206 14262
intro 14263
gen 14264
mp 116 1206 14265
intro 14266
dne 14267
intro 14268
intro 14269
gen 14270
gen 14271
gen 14272
mp 126 14197 14273
intro 14274
= 1791 1
spec 106 0 1206
= 1600 1
subst 14278 5 1 1206 1796
mp 14276 14277 14279
intro 14280
intro 14281
gen 14282
gen 14283
mp 111 14275 14284
intro 14285
= 9045 193
spec 100 51 1206
subst 1121 193 341 9064 2518
subst 9049 341 193 14289 9047
mp 14287 14288 14290
intro 14291
gen 14292
mp 103 14286 14293
intro 14294
spec 95 1 1206
spec 3 1 1206
mp 3 14296 14297
intro 14298
gen 14299
mp 98 14295 14300
intro 14301
= 9050 1
spec 90 0 1206
mp 14303 14304 9054
intro 14305
gen 14306
mp 93 14302 14307
intro 14308
* 69 193
* 5 193
* 17 14311
= 14310 14312
imp 84 14313
all 14314
* 59 0
* 1 0
* 5 14317
= 14316 14318
ind 84
* 69 0
= 14321 1
* 5 0
* 17 0
= 14324 70
= 1 14323
mul0 1
law 14327
refl 14317
law 14329
subst 14326 14317 0 14328 14330
refl 14323
law 14332
subst 14325 0 14317 14331 14333
= 1 14324
mul0 5
law 14336
subst 14335 14323 0 14337 14333
subst 10565 14323 14318 14334 14338
mul0 59
law 14340
subst 14322 0 14318 14339 14341
mp 14319 14320 14342
* 727 6
= 14344 1
+ 82 69
* 727 5
+ 14347 727
= 14348 1
+ 83 69
+ 9725 727
= 14351 1
+ 59 5
* 17 14353
+ 69 17
* 112 14355
= 14356 671
* 17 6
= 1 14358
mulS 5 1
law 14360
refl 14311
law 14362
subst 14359 14311 14353 14361 14363
refl 14354
law 14365
subst 14357 14353 14311 14364 14366
= 1 14356
+ 69 1
* 112 14369
+ 9725 671
= 14370 14371
spec 7286 59 7287
spec 14372 5 14373
subst 14368 14354 14350 14374 14366
subst 14352 14354 14312 14367 14375
= 14348 8806
refl 14346
law 14378
subst 14377 82 83 1206 14379
subst 14349 14350 14312 14376 14380
mulS 69 1
law 14382
subst 14345 14346 14312 14381 14383
intro 14384
gen 14385
mp 14315 14343 14386
gen 14387
gen 14388
mp 87 14309 14389
intro 14390
* 1185 5
= 14392 1
* 1 18
* 5 1185
= 14395 1
+ 8409 64
+ 7065 7089
= 14398 1
+ 70 64
+ 148 7089
+ 148 1
= 14401 14402
spec 66 1 1206
spec 65 5 14404
refl 14400
law 14406
subst 14403 64 59 14405 14407
+ 1 7089
= 14398 14409
spec 65 17 14404
refl 14397
law 14412
subst 14410 8409 70 14411 14413
subst 14399 14400 77 14408 14414
* 5 113
+ 7065 59
= 14416 14417
spec 73 17 6495
spec 14418 5 14419
subst 14396 14397 77 14415 14420
* 1185 1
* 1 1185
= 14422 14423
spec 66 18 1206
spec 14424 1 14425
subst 14393 14394 77 14421 14426
gen 14427
gen 14428
gen 14429
mp 81 14391 14430
intro 14431
* 17 13526
* 17 193
+ 69 14434
= 14433 14435
imp 72 14436
all 14437
* 5 9050
+ 59 14323
= 14439 14440
ind 72
* 17 1791
= 14443 1
= 69 1
+ 59 0
+ 69 0
= 14447 14369
refl 14446
law 14449
subst 14448 0 14323 14338 14450
= 1 14447
add0 59
law 14453
subst 14452 14446 59 14454 14450
subst 14445 14446 14440 14451 14455
= 14443 70
refl 14439
law 14458
subst 14457 9050 1 9054 14459
subst 14444 59 14440 14456 14460
mp 14441 14442 14461
* 112 13540
= 14463 1
* 17 9
s 18
* 112 14466
= 14467 1
+ 68 17
* 112 18
+ 14470 112
= 14471 1
+ 71 17
+ 727 148
+ 14474 112
= 14475 1
+ 70 17
+ 69 14477
+ 148 112
+ 727 14479
+ 727 1
= 14480 14481
* 112 6
= 1 14483
mulS 17 1
law 14485
refl 14434
law 14487
subst 14484 14434 14477 14486 14488
refl 14478
law 14490
subst 14482 14477 14434 14489 14491
+ 14474 1
+ 727 14402
= 14493 14494
+ 7060 5
+ 14496 1
+ 7060 8
= 14497 14498
all 14499
spec 23 69 1206
spec 14500 70 14501
spec 14495 17 14502
subst 14476 14478 14435 14492 14503
= 14471 2326
refl 14469
law 14506
subst 14505 68 71 1206 14507
subst 14472 14473 14435 14504 14508
mulS 17 8
law 14510
subst 14468 14469 14435 14509 14511
= 14463 671
addS 5 1
law 14514
refl 14433
law 14516
subst 14513 13526 9 14515 14517
subst 14464 14465 14435 14512 14518
intro 14519
gen 14520
mp 14438 14462 14521
gen 14522
gen 14523
mp 75 14432 14524
intro 14525
= 14311 12171
imp 65 14527
all 14528
= 14317 48
ind 65
= 14323 1
* 0 5
= 1 14533
spec 49 1 1206
refl 48
law 14536
subst 14534 48 0 14535 14537
subst 14532 0 48 14538 14328
mp 14530 14531 14539
= 14358 1
= 14355 1
+ 64 5
* 6 17
= 1 14544
spec 62 1 1206
spec 61 5 14546
refl 12171
law 14548
subst 14545 12171 14543 14547 14549
= 14355 42
refl 14353
law 14552
subst 14551 59 64 1206 14553
subst 14542 14543 12171 14550 14554
subst 14541 14353 12171 14555 14361
intro 14556
gen 14557
mp 14529 14540 14558
gen 14559
mp 67 14526 14560
intro 14561
* 6 193
+ 14311 193
= 14563 14564
imp 61 14565
all 14566
+ 14317 0
= 12312 14568
ind 61
= 12316 1
+ 14323 0
= 1 14572
add0 14317
law 14574
refl 14568
law 14576
subst 14573 14568 14317 14575 14577
subst 10565 14317 14568 14578 14331
subst 14571 0 14568 14579 12320
mp 14569 14570 14580
* 168 6
= 14582 1
+ 9275 168
= 14584 1
+ 60 6
+ 69 5
+ 14587 168
= 14588 1
+ 60 5
s 14590
+ 14587 17
s 14592
= 14593 1
+ 14353 1
s 14595
+ 14355 5
s 14597
= 14598 1
+ 14353 193
+ 14355 6
= 14601 13528
refl 14600
law 14603
subst 14602 14353 14311 14364 14604
= 1 14601
addS 14353 1
law 14607
subst 14606 14600 14596 14608 14604
subst 14599 14600 14564 14605 14609
= 14593 193
+ 14587 1
+ 14369 5
= 14612 14613
+ 809 1
+ 14481 5
= 14615 14616
all 14617
spec 29 59 1206
spec 14618 1 14619
spec 14614 5 14620
refl 14591
law 14622
subst 14611 14590 14595 14621 14623
subst 14594 14596 14564 14610 14624
addS 60 5
law 14626
subst 14589 14591 14564 14625 14627
= 14584 13532
subst 14629 58 60 1206 12440
subst 14585 14586 14564 14628 14630
mulS 6 1
law 14632
subst 14583 12438 14564 14631 14633
intro 14634
gen 14635
mp 14567 14581 14636
gen 14637
mp 63 14562 14638
intro 14639
* 51 193
= 14641 193
imp 56 14642
all 14643
= 11094 0
ind 56
mp 14645 14646 11174
* 51 6
= 14648 1
+ 55 51
+ 342 51
= 14651 1
+ 55 0
s 14653
+ 342 0
s 14655
= 14656 1
s 55
= 343 193
refl 14658
law 14660
subst 14659 55 1 1206 14661
= 14656 193
add0 55
law 14664
refl 14654
law 14666
subst 14663 14653 55 14665 14667
subst 14657 14658 193 14662 14668
addS 55 0
law 14670
subst 14652 14654 193 14669 14671
mulS 51 1
law 14673
subst 14649 14650 193 14672 14674
intro 14675
gen 14676
mp 14644 14647 14677
mp 57 14640 14678
intro 14679
= 6441 1
+ 14317 1
+ 14323 5
= 14683 1
= 14683 13
refl 14682
law 14686
subst 14685 14317 0 14328 14687
subst 14684 2 1 14297 14688
mulS 1 0
law 14690
subst 14681 14682 1 14689 14691
gen 14692
mp 54 14680 14693
intro 14694
* 0 193
= 14696 0
imp 49 14697
all 14698
* 0 0
= 14700 0
ind 49
mul0 0
law 14703
mp 14701 14702 14704
* 0 6
= 14706 1
+ 48 0
+ 14533 0
= 14709 1
add0 48
law 14711
subst 14710 48 0 1206 14712
mulS 0 1
law 14714
subst 14707 14708 0 14713 14715
intro 14716
gen 14717
mp 14699 14705 14718
mp 50 14695 14719
intro 14720
= 113 25
imp 14722 11431
= 128 8
= 127 5
imp 14724 14725
all 14726
spec 40 17 1206
spec 14727 5 14728
spec 14723 1 14729
= 135 1
= 13584 1
spec 14 5 9046
subst 14732 13 8 14733 1206
subst 14731 42 8 14734 13620
mp 36 14730 14735
intro 14736
gen 14737
gen 14738
gen 14739
mp 47 14721 14740
intro 14741
+ 17 193
= 14743 13526
imp 14744 37
imp 38 14745
all 14746
= 1791 9050
imp 14748 104
ind 38
subst 14278 9050 1 9054 1206
subst 1611 1791 1 14751 1799
intro 14752
mp 14749 14750 14753
= 13579 9
inj 25 8
law 14756
+ 112 6
= 14758 1
subst 14759 13526 9 14515 1206
= 1 14758
addS 17 1
law 14762
refl 14743
law 14764
subst 14761 14743 13579 14763 14765
subst 13582 14743 9 14760 14766
mp 14755 14757 14767
mp 36 1206 14768
intro 14769
intro 14770
gen 14771
mp 14747 14754 14772
gen 14773
gen 14774
mp 41 14742 14775
intro 14776
+ 112 18
= 14778 1
+ 1185 5
= 14780 1
+ 6399 1
+ 2555 1
= 14783 7135
spec 6347 17 6348
spec 14784 1 14785
= 14780 13
spec 2327 5 2328
refl 19
law 14789
subst 14787 18 6399 14788 14790
subst 14781 14782 31 14786 14791
= 1 14780
+ 1185 1
= 14794 7134
spec 2268 5 2269
spec 14795 1 14796
subst 14793 19 20 14797 14790
subst 14779 19 31 14792 14798
gen 14799
gen 14800
gen 14801
mp 35 14777 14802
intro 14803
+ 17 13
+ 135 17
= 1 14806
spec 2268 1 2269
spec 6346 5 14808
refl 26
law 14810
subst 14807 26 14805 14809 14811
= 14778 113
refl 20
law 14814
subst 14813 8 13 6650 14815
subst 14779 14805 26 14812 14816
subst 14781 20 26 14817 14797
gen 14818
gen 14819
gen 14820
mp 30 14804 14821
intro 14822
+ 18 193
+ 17 13526
= 14824 14825
imp 21 14826
all 14827
+ 8 0
+ 5 9050
= 14829 14830
ind 21
+ 18 0
= 14833 1
= 18 25
refl 9050
law 14836
subst 1792 9050 1 9054 14837
refl 8
law 14839
subst 14835 1 9050 14838 14840
add0 8
law 14842
subst 14834 8 14830 14841 14843
mp 14831 14832 14844
+ 1185 6
= 14846 1
s 19
s 14780
= 14849 1
s 20
s 14778
= 14852 1
+ 17 9
+ 112 14466
= 14855 113
= 1 13540
subst 14857 13526 9 14515 13552
refl 14854
law 14859
subst 14856 9 13526 14858 14860
= 1 14855
addS 17 8
law 14863
subst 14862 14854 14851 14864 14860
subst 14853 14854 14825 14861 14865
= 14849 193
refl 14848
law 14868
subst 14867 19 20 1206 14869
subst 14850 14851 14825 14866 14870
addS 18 1
law 14872
subst 14847 14848 14825 14871 14873
intro 14874
gen 14875
mp 14828 14845 14876
gen 14877
gen 14878
mp 24 14823 14879
intro 14880
= 13526 8996
imp 14 14882
all 14883
= 9050 2
ind 14
= 1 1239
refl 2
law 14888
subst 14887 2 1 14297 14889
subst 14276 1 2 14890 9054
mp 14885 14886 14891
= 14466 1
s 13
= 1 8999
spec 11 1 1206
spec 10 5 14896
subst 14895 8996 14894 14897 9066
= 14466 193
refl 9
law 14900
subst 14899 8 13 1206 14901
subst 14893 14894 8996 14898 14902
subst 13541 9 8996 14903 14515
intro 14904
gen 14905
mp 14884 14892 14906
gen 14907
mp 16 14881 14908
intro 14909
+ 6 193
s 13526
= 14911 14912
imp 10 14913
all 14914
+ 193 0
= 14916 9051
ind 10
+ 6 0
= 14919 1
subst 13481 1 9050 14838 2518
add0 193
law 14922
subst 14920 193 9051 14921 14923
mp 14917 14918 14924
+ 168 6
= 14926 1
s 7
s 9002
= 14929 1
s 9
s 14466
= 14932 193
refl 14931
law 14934
subst 14933 9 13526 14858 14935
= 14929 193
refl 14928
law 14938
subst 14937 7 9 1206 14939
subst 14930 14931 14912 14936 14940
addS 6 1
law 14942
subst 14927 14928 14912 14941 14943
intro 14944
gen 14945
mp 14915 14925 14946
gen 14947
mp 12 14910 14948
intro 14949
+ 0 193
= 14951 193
imp 3 14952
all 14953
= 11191 0
ind 3
mp 14955 14956 11193
+ 0 6
= 14958 1
s 2
s 1239
= 14961 193
refl 14960
law 14963
subst 14962 2 1 1206 14964
addS 0 1
law 14966
subst 14959 14960 193 14965 14967
intro 14968
gen 14969
mp 14954 14957 14970
mp 4 14950 14971"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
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
    (link Peanis.Theory.pa target part8.rest 4 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, ((n2 + n3) = n1)))))) :=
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
