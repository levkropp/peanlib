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
imp 137 8
s 24
= 23 139
imp 140 8
all 141
imp 142 8
imp 143 98
all 144
all 145
s 104
* 147 4
s 148
= 103 149
imp 150 8
all 151
imp 152 8
* 2 149
+ 154 31
= 12 155
imp 156 8
all 157
imp 158 8
imp 159 8
imp 153 160
imp 161 8
imp 162 8
imp 146 163
imp 164 8
imp 165 8
imp 21 166
imp 167 8
imp 168 8
all 169
imp 170 8
imp 171 8
all 172
imp 173 8
imp 138 174
imp 131 175
all 176
all 177
all 178"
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
s 563
* 854 5
s 855
= 562 856
imp 857 89
all 858
imp 859 89
* 1 856
+ 861 127
= 17 862
imp 863 89
all 864
imp 865 89
imp 866 89
imp 860 867
imp 868 89
imp 869 89
imp 853 870
imp 871 89
imp 872 89
imp 772 873
imp 874 89
imp 875 89
all 876
imp 877 89
imp 878 89
all 879
imp 880 89
s 690
= 169 882
imp 883 89
all 884
imp 885 89
v n10
= 59 887
imp 888 89
all 889
imp 890 89
imp 891 778
all 892
imp 893 798
imp 893 89
imp 895 812
imp 896 89
imp 894 897
imp 898 89
imp 325 899
imp 886 900
all 901
all 902
+ 563 1
s 512
s 905
* 906 5
s 907
= 904 908
imp 909 89
all 910
imp 911 89
* 1 908
+ 913 364
= 17 914
imp 915 89
all 916
imp 917 89
imp 918 89
imp 912 919
imp 920 89
imp 921 89
imp 903 922
imp 923 89
imp 924 89
imp 772 925
imp 926 89
imp 927 89
all 928
imp 929 89
imp 930 89
all 931
imp 932 89
= 7 381
imp 934 89
all 935
imp 936 89
* 1 381
+ 938 5
= 512 939
imp 940 89
all 941
imp 942 89
imp 943 89
imp 937 944
imp 945 89
imp 946 325
imp 886 947
all 948
all 949
imp 950 89
imp 921 951
imp 952 89
imp 953 89
all 954
imp 955 89
imp 956 89
all 957
s 833
* 959 5
s 960
= 665 961
imp 962 89
all 963
imp 964 89
* 1 961
+ 966 112
= 17 967
imp 968 89
all 969
imp 970 89
imp 971 89
imp 965 972
imp 973 89
s 723
= 169 975
imp 976 89
all 977
imp 978 89
imp 528 325
imp 979 980
all 981
all 982
imp 983 89
imp 974 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
= 723 692
imp 993 89
all 994
imp 995 89
imp 996 89
imp 689 997
imp 998 89
imp 999 325
imp 683 1000
all 1001
all 1002
imp 1003 89
imp 679 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
all 1012
all 1013
spec 715 5 832
spec 1014 1 1015
spec 713 283 1016
spec 992 17 1017
v n11
= 59 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 778
all 1024
imp 1025 798
imp 1025 89
imp 1027 812
imp 1028 89
imp 1026 1029
imp 1030 89
imp 325 1031
imp 979 1032
all 1033
all 1034
+ 905 1
= 1036 961
imp 1037 89
all 1038
imp 1039 89
+ 966 512
= 17 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
imp 1040 1046
imp 1047 89
imp 1048 89
imp 1035 1049
imp 1050 89
imp 1051 89
imp 772 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
s 887
= 169 1061
imp 1062 89
all 1063
imp 1064 89
v n12
= 59 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 778
all 1071
imp 1072 798
imp 1072 89
imp 1074 812
imp 1075 89
imp 1073 1076
imp 1077 89
imp 325 1078
imp 1065 1079
all 1080
all 1081
+ 833 1
s 882
* 1084 5
s 1085
= 1083 1086
imp 1087 89
all 1088
imp 1089 89
* 1 1086
+ 1091 519
= 17 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1090 1097
imp 1098 89
imp 1099 89
imp 1082 1100
imp 1101 89
imp 1102 89
imp 772 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
= 59 519
imp 1112 89
all 1113
imp 1114 89
imp 1115 777
imp 776 1116
all 1117
+ 854 1
= 1119 908
imp 1120 89
all 1121
imp 1122 89
+ 913 563
= 17 1124
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 1123 1129
imp 1130 89
imp 1118 1131
imp 1118 89
imp 1133 921
imp 1134 89
imp 1132 1135
imp 1136 89
= 112 765
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 763 1142
imp 1143 89
= 364 318
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
imp 307 1149
imp 1150 89
= 364 791
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 789 1156
imp 1157 89
imp 1025 1158
= 364 805
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
imp 804 1164
imp 1165 89
imp 1027 1166
imp 1167 89
imp 1159 1168
imp 1169 89
imp 1151 1170
imp 979 1171
all 1172
all 1173
= 112 1041
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
imp 1040 1179
imp 1180 89
imp 1181 89
imp 1174 1182
imp 1183 89
imp 1184 89
imp 1144 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
spec 1109 5 832
spec 1188 1 832
* 51 112
s 1193
= 216 1194
imp 1195 89
all 1196
imp 1197 89
* 1 1194
+ 1199 0
= 127 1200
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
imp 1198 1205
imp 1206 89
= 216 905
imp 1208 89
all 1209
imp 1210 89
= 216 833
imp 1212 89
all 1213
imp 1214 89
* 51 127
s 1216
= 7 1217
imp 1218 89
all 1219
imp 1220 89
* 1 1217
+ 1222 5
= 364 1223
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
imp 1221 1228
imp 1229 89
* 51 17
s 1231
= 7 1232
imp 1233 89
all 1234
imp 1235 89
* 1 1232
+ 1237 5
= 112 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1236 1243
imp 1244 89
imp 1230 1245
imp 1215 1246
spec 949 0 832
spec 1247 0 1248
spec 220 364 832
mp 1211 1249 1250
mp 1207 1251 832
mp 772 832 1252
= 5 519
imp 1254 89
= 169 690
imp 1256 89
all 1257
imp 1258 89
* 783 364
s 1260
= 782 1261
imp 1262 89
all 1263
imp 1264 89
* 1 1261
+ 1266 6
= 512 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1265 1272
imp 1273 89
+ 783 1
= 1275 882
imp 1276 89
all 1277
imp 1278 89
s 283
+ 1280 1
= 1281 975
imp 1282 89
all 1283
imp 1284 89
* 1280 512
s 1286
= 7 1287
imp 1288 89
all 1289
imp 1290 89
* 1 1287
+ 1292 5
= 519 1293
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
imp 1291 1298
imp 1299 89
* 1280 127
s 1301
= 7 1302
imp 1303 89
all 1304
imp 1305 89
* 1 1302
+ 1307 5
= 364 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1306 1313
imp 1314 89
imp 1300 1315
imp 1285 1316
imp 699 946
imp 1065 1318
all 1319
spec 1320 6 832
spec 1317 193 1321
= 665 5
imp 1323 89
all 1324
imp 1325 89
= 1281 6
imp 1327 89
all 1328
imp 1329 89
imp 1326 1330
spec 175 6 832
spec 1331 519 1332
mp 1259 1333 832
mp 1279 1322 1334
imp 893 1274
= 7 1261
imp 1337 89
all 1338
imp 1339 89
+ 1266 5
= 512 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1340 1346
imp 1347 89
imp 895 1348
imp 1349 89
imp 1336 1350
= 665 723
imp 1352 89
all 1353
imp 1354 89
* 283 512
s 1356
= 7 1357
imp 1358 89
all 1359
imp 1360 89
* 1 1357
+ 1362 5
= 519 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1361 1368
imp 1369 89
imp 497 777
imp 1023 1371
all 1372
= 782 1287
imp 1374 89
all 1375
imp 1376 89
+ 1292 6
= 519 1378
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
imp 1377 1383
imp 1384 89
imp 1373 1385
imp 1373 89
imp 1387 1300
imp 1388 89
imp 1386 1389
imp 1390 89
imp 1370 1391
imp 1355 1392
= 169 887
imp 1394 89
all 1395
imp 1396 89
* 783 519
s 1398
= 782 1399
imp 1400 89
all 1401
imp 1402 89
* 1 1399
+ 1404 6
= 690 1405
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
imp 1403 1410
imp 1411 89
imp 1072 1412
= 7 1399
imp 1414 89
all 1415
imp 1416 89
+ 1404 5
= 690 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1074 1425
imp 1426 89
imp 1413 1427
imp 1428 89
imp 699 1429
imp 1397 1430
all 1431
spec 1432 5 832
spec 1393 1 1433
mp 1259 1434 832
all 1320
s 1019
= 169 1437
imp 1438 89
all 1439
imp 1440 89
imp 1441 733
all 1442
all 1443
= 665 975
imp 1445 89
all 1446
imp 1447 89
imp 624 1370
imp 1448 1449
imp 1444 1450
s 1066
= 169 1452
imp 1453 89
all 1454
imp 1455 89
* 168 723
s 1457
= 7 1458
imp 1459 89
all 1460
imp 1461 89
* 1 1458
+ 1463 5
= 887 1464
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
imp 1462 1469
imp 1470 89
imp 1471 699
imp 1456 1472
all 1473
all 1474
imp 946 699
imp 1065 1476
imp 1475 1477
all 1478
* 168 887
s 1480
= 7 1481
imp 1482 89
all 1483
imp 1484 89
* 1 1481
+ 1486 5
= 1019 1487
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
imp 1485 1492
imp 1493 89
imp 1494 732
imp 511 1495
all 1496
all 1497
imp 528 732
imp 740 1499
imp 1498 1500
all 1501
all 1502
* 168 1019
s 1504
= 7 1505
imp 1506 89
all 1507
imp 1508 89
* 1 1505
+ 1510 5
= 1066 1511
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
imp 1509 1516
imp 1517 89
= 887 521
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 518 1523
imp 1524 89
imp 1518 1525
imp 511 1526
all 1527
all 1528
= 690 643
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 641 1534
imp 1535 89
imp 1536 1471
imp 740 1537
imp 1529 1538
all 1539
all 1540
all 1541
* 168 1066
s 1543
= 7 1544
imp 1545 89
all 1546
imp 1547 89
v n13
* 1 1544
+ 1550 5
= 1549 1551
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1548 1556
imp 1557 89
imp 1558 528
imp 511 1559
all 1560
all 1561
imp 747 1494
imp 740 1563
imp 1562 1564
all 1565
all 1566
all 1567
all 1568
v n14
= 1570 725
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 722 1575
imp 1576 89
imp 1577 528
imp 511 1578
all 1579
all 1580
= 1066 521
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
imp 518 1586
imp 1587 89
imp 747 1588
imp 740 1589
imp 1581 1590
all 1591
all 1592
all 1593
all 1594
all 1595
spec 756 364 832
spec 1596 127 1597
spec 1569 112 1598
spec 1542 17 1599
spec 1503 833 1600
spec 1479 5 1601
spec 1451 1 1602
mp 1436 1603 832
mp 886 1604 832
mp 325 1605 832
mp 946 1435 1606
mp 1336 832 832
intro 1608
intro 1609
mp 1351 1607 1610
intro 1611
dne 1612
mp 893 1613 832
mp 1274 1335 1614
intro 1615
mp 894 832 1616
spec 1317 1 1321
mp 1279 1618 1334
mp 1349 832 832
intro 1620
intro 1621
mp 1351 1607 1622
intro 1623
dne 1624
mp 895 1625 832
mp 1348 1619 1626
intro 1627
mp 896 1617 1628
intro 1629
intro 1630
= 25 690
imp 1632 89
all 1633
imp 1634 89
= 17 1
imp 1636 89
imp 1637 1326
imp 121 1638
spec 210 5 832
spec 1639 519 1640
= 665 6
imp 1642 89
all 1643
imp 1644 89
imp 1645 121
spec 252 5 832
spec 1646 519 1647
mp 886 1648 832
mp 1635 1641 1649
mp 1255 1650 832
mp 1259 1631 1651
mp 899 832 1652
intro 1653
imp 268 777
imp 1023 1655
all 1656
* 781 127
s 1658
= 1275 1659
imp 1660 89
all 1661
imp 1662 89
* 1 1659
+ 1664 168
= 364 1665
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
imp 1663 1670
imp 1671 89
imp 1657 1672
imp 1657 89
= 169 1659
imp 1675 89
all 1676
imp 1677 89
+ 1664 17
= 364 1679
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
imp 1678 1684
imp 1685 89
imp 1674 1686
imp 1687 89
imp 1673 1688
imp 1689 89
= 1 17
refl 5
law 1692
subst 1691 5 519 832 1693
imp 891 777
imp 1023 1695
all 1696
s 975
* 1698 127
s 1699
= 782 1700
imp 1701 89
all 1702
imp 1703 89
* 1 1700
+ 1705 6
= 364 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
imp 1704 1711
imp 1712 89
imp 1697 1713
imp 1697 89
= 7 1700
imp 1716 89
all 1717
imp 1718 89
+ 1705 5
= 364 1720
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
imp 1719 1725
imp 1726 89
imp 1715 1727
imp 1728 89
imp 1714 1729
imp 1730 89
* 882 112
s 1732
= 7 1733
imp 1734 89
all 1735
imp 1736 89
* 1 1733
+ 1738 5
= 127 1739
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 1737 1744
imp 1745 89
= 1083 1733
imp 1747 89
all 1748
imp 1749 89
+ 1738 519
= 127 1751
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
imp 1750 1756
imp 1757 89
+ 882 1
* 975 127
s 1760
= 1759 1761
imp 1762 89
all 1763
imp 1764 89
* 1 1761
+ 1766 690
= 364 1767
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
imp 1765 1772
imp 1773 89
= 7 1761
imp 1775 89
all 1776
imp 1777 89
+ 1766 5
= 364 1779
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
imp 1778 1784
imp 1785 89
= 519 1
imp 1786 1787
imp 1774 1788
* 1061 364
s 1790
= 169 1791
imp 1792 89
all 1793
imp 1794 89
* 1 1791
+ 1796 17
= 512 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1795 1802
imp 1803 89
= 7 1791
imp 1805 89
all 1806
imp 1807 89
+ 1796 5
= 512 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1808 1814
imp 1815 89
imp 1816 104
imp 1804 1817
all 1818
= 169 1357
imp 1820 89
all 1821
imp 1822 89
+ 1362 17
= 519 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
imp 1823 1829
imp 1830 89
imp 1370 104
imp 1831 1832
all 1833
all 1834
= 690 462
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 460 1840
imp 1841 89
= 690 617
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 616 1847
imp 1848 89
imp 1849 104
imp 1842 1850
all 1851
all 1852
all 1853
spec 630 112 832
spec 1854 17 1855
spec 1835 519 1856
spec 1819 512 1857
spec 1789 1 1858
* 882 364
s 1860
= 1083 1861
imp 1862 89
all 1863
imp 1864 89
* 1 1861
+ 1866 519
= 512 1867
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 1865 1872
imp 1873 89
= 1759 882
imp 1875 89
all 1876
imp 1877 89
+ 975 1
= 1879 975
imp 1880 89
all 1881
imp 1882 89
* 975 512
s 1884
= 7 1885
imp 1886 89
all 1887
imp 1888 89
* 1 1885
+ 1890 5
= 519 1891
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
imp 1889 1896
imp 1897 89
imp 1898 1786
imp 1883 1899
spec 1320 519 832
spec 1900 512 1901
spec 92 833 832
mp 1878 1902 1903
mp 1874 1904 832
mp 1758 1859 1905
= 169 425
imp 1907 89
all 1908
imp 1909 89
* 1 425
+ 1911 17
= 364 1912
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
imp 1910 1917
imp 1918 89
subst 1919 5 519 832 832
mp 1746 1906 1920
subst 1731 512 1 1921 832
subst 1690 519 5 1694 1922
mp 899 832 1923
intro 1924
mp 1255 1654 1925
intro 1926
dne 1927
intro 1928
intro 1929
gen 1930
gen 1931
mp 903 832 1932
mp 921 1933 832
intro 1934
mp 924 1253 1935
intro 1936
mp 927 1192 1937
intro 1938
mp 1190 1191 1939
intro 1940
intro 1941
mp 1118 832 832
intro 1943
dne 1944
intro 1945
mp 1132 832 1946
intro 832
mp 1134 1947 1948
intro 1949
mp 1137 1942 1950
intro 1951
mp 950 832 832
intro 1953
intro 1954
mp 952 832 1955
intro 1956
dne 1957
mp 950 1952 1958
intro 1959
mp 921 832 832
intro 1961
intro 1962
mp 952 832 1963
intro 1964
dne 1965
mp 921 1960 1966
intro 1967
mp 953 1968 832
mp 1111 832 1969
intro 1970
gen 1971
mp 955 832 1972
intro 1973
dne 1974
mp 1060 832 1975
intro 1976
gen 1977
mp 958 1018 1978
intro 1979
dne 1980
intro 1981
mp 679 832 832
intro 1983
intro 1984
mp 822 832 1985
intro 1986
dne 1987
mp 679 1982 1988
intro 1989
mp 820 832 832
intro 1991
intro 1992
mp 822 832 1993
intro 1994
dne 1995
mp 820 1990 1996
intro 1997
mp 823 832 832
intro 1999
intro 2000
mp 825 832 2001
intro 2002
dne 2003
mp 823 1998 2004
intro 2005
mp 772 832 832
intro 2007
intro 2008
mp 825 832 2009
intro 2010
dne 2011
mp 772 2006 2012
intro 2013
mp 826 2014 832
mp 933 832 2015
intro 2016
gen 2017
mp 828 832 2018
intro 2019
dne 2020
mp 881 832 2021
intro 2022
gen 2023
mp 831 832 2024
intro 2025
dne 2026
intro 2027
intro 2028
gen 2029
gen 2030
gen 2031
intro 2032
* 283 519
s 2034
= 7 2035
imp 2036 89
all 2037
imp 2038 89
* 1 2035
+ 2040 5
= 690 2041
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
imp 2039 2046
imp 2047 89
imp 2048 89
all 2049
imp 732 89
all 2051
imp 2052 89
= 887 318
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
imp 307 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
all 2063
spec 335 512 832
spec 2064 364 2065
spec 2053 5 2066
= 169 2035
imp 2068 89
all 2069
imp 2070 89
+ 2040 17
= 690 2072
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
imp 2071 2077
imp 2078 89
* 561 690
s 2080
= 7 2081
imp 2082 89
all 2083
imp 2084 89
* 1 2081
+ 2086 5
= 723 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2085 2092
imp 2093 89
= 169 384
imp 2095 89
all 2096
imp 2097 89
* 1 384
+ 2099 17
= 512 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 2098 2105
imp 2106 89
= 7 384
imp 2108 89
all 2109
imp 2110 89
+ 2099 5
= 512 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2111 2117
imp 2118 89
* 561 512
s 2120
= 169 2121
imp 2122 89
all 2123
imp 2124 89
* 1 2121
+ 2126 17
= 519 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2125 2132
imp 2133 89
= 7 2121
imp 2135 89
all 2136
imp 2137 89
+ 2126 5
= 519 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2138 2144
imp 2145 89
imp 2146 104
imp 2134 2147
* 563 519
s 2149
= 169 2150
imp 2151 89
all 2152
imp 2153 89
* 1 2150
+ 2155 17
= 690 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2154 2161
imp 2162 89
= 7 2150
imp 2164 89
all 2165
imp 2166 89
+ 2155 5
= 690 2168
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
imp 2167 2173
imp 2174 89
imp 2175 104
imp 2163 2176
all 2177
* 283 690
s 2179
= 169 2180
imp 2181 89
all 2182
imp 2183 89
* 1 2180
+ 2185 17
= 723 2186
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
imp 2184 2191
imp 2192 89
= 7 2180
imp 2194 89
all 2195
imp 2196 89
+ 2185 5
= 723 2198
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 2197 2203
imp 2204 89
imp 2205 104
imp 2193 2206
all 2207
all 2208
= 887 462
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 460 2214
imp 2215 89
= 887 617
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
imp 616 2221
imp 2222 89
imp 2223 104
imp 2216 2224
all 2225
all 2226
all 2227
spec 630 364 832
spec 2228 127 2229
spec 2209 17 2230
spec 2178 1 2231
spec 2148 5 2232
= 665 127
imp 2234 89
all 2235
imp 2236 89
= 562 364
imp 2238 89
all 2239
imp 2240 89
imp 2094 2146
imp 2241 2242
imp 683 1472
all 2244
spec 2245 17 832
spec 2243 1 2246
mp 2237 2247 832
mp 2048 2248 832
mp 2119 2233 2249
mp 2107 2250 832
subst 2094 1 5 2251 832
mp 2079 832 2252
intro 2253
gen 2254
mp 2050 2067 2255
intro 2256
dne 2257
intro 2258
intro 2259
intro 2260
gen 2261
gen 2262
gen 2263
gen 2264
gen 2265
gen 2266
gen 2267
mp 757 2033 2268
intro 2269
imp 363 268
imp 229 2271
all 2272
+ 364 17
+ 2274 1
= 2275 5
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 2273 2280
imp 2281 89
imp 2282 89
imp 229 2283
imp 2284 89
imp 2285 89
all 2286
+ 512 112
+ 2288 1
= 2289 5
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
imp 271 2294
imp 2295 89
imp 2296 89
imp 229 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
spec 281 113 832
spec 2302 5 2303
* 563 5
s 2305
= 562 2306
imp 2307 89
all 2308
imp 2309 89
* 1 2306
+ 2311 127
= 17 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2310 2317
imp 2318 89
= 169 519
imp 2320 89
all 2321
imp 2322 89
imp 732 325
imp 2323 2324
all 2325
all 2326
imp 2327 89
imp 2319 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 699 650
imp 683 2337
all 2338
all 2339
imp 2340 89
all 2341
+ 364 1
= 2343 5
imp 2344 89
all 2345
imp 2346 89
= 8 364
imp 2348 89
all 2349
imp 2350 89
imp 2351 268
imp 229 2352
all 2353
+ 512 1
= 2355 5
imp 2356 89
all 2357
imp 2358 89
imp 732 650
imp 2323 2360
all 2361
all 2362
imp 2363 89
all 2364
imp 2365 89
imp 2359 2366
imp 2354 2367
imp 229 2368
+ 519 1
= 2370 5
imp 2371 89
all 2372
imp 2373 89
imp 1471 650
imp 511 2375
all 2376
all 2377
imp 2378 89
all 2379
imp 2380 89
imp 2374 2381
imp 271 2382
imp 229 2383
all 2384
+ 690 1
= 2386 5
imp 2387 89
all 2388
imp 2389 89
= 1019 521
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 518 2395
imp 2396 89
imp 2397 650
imp 511 2398
all 2399
all 2400
imp 2401 89
all 2402
imp 2403 89
imp 2390 2404
imp 271 2405
imp 229 2406
all 2407
all 2408
spec 663 127 832
spec 2409 112 2410
spec 2385 17 2411
spec 2369 1 2412
mp 229 2413 832
mp 2273 2414 832
= 2343 2274
imp 2416 89
all 2417
imp 2418 89
= 2355 2288
imp 2420 89
all 2421
imp 2422 89
imp 2293 2359
imp 2423 2424
= 2370 17
imp 2426 89
all 2427
imp 2428 89
imp 108 2374
imp 2429 2430
all 2431
+ 127 5
spec 125 127 832
spec 2432 2433 2434
spec 2425 1 2435
= 2433 2433
spec 2417 5 832
refl 2433
law 2439
mp 2437 2438 2440
intro 2441
mp 2419 2436 2442
mp 2279 2443 832
mp 2347 2415 2444
* 905 5
s 2446
= 904 2447
imp 2448 89
all 2449
imp 2450 89
* 1 2447
+ 2452 364
= 17 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 2451 2458
imp 2459 89
imp 1471 325
imp 1259 2461
all 2462
all 2463
imp 2464 89
imp 2460 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
* 563 112
s 2474
= 562 2475
imp 2476 89
all 2477
imp 2478 89
* 1 2475
+ 2480 127
= 5 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2479 2486
imp 2487 89
= 127 939
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 937 2493
imp 2494 89
= 112 939
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 937 2500
imp 2501 89
imp 2495 2502
imp 2323 2503
all 2504
all 2505
imp 2506 89
imp 2488 2507
imp 2508 89
imp 2509 89
all 2510
imp 2351 416
imp 229 2512
all 2513
= 8 512
imp 2515 89
all 2516
imp 2517 89
imp 2518 497
imp 229 2519
all 2520
* 905 127
s 2522
= 169 2523
imp 2524 89
all 2525
imp 2526 89
* 1 2523
+ 2528 17
= 5 2529
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
imp 2527 2534
imp 2535 89
= 364 521
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 518 2541
imp 2542 89
imp 2543 535
imp 1259 2544
all 2545
all 2546
imp 2547 89
imp 2536 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 264 2553
imp 2521 2554
imp 493 2555
imp 264 368
imp 229 2557
all 2558
= 5 2100
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
imp 2098 2564
imp 2565 89
= 512 692
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 689 2571
imp 2572 89
= 112 692
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 689 2578
imp 2579 89
imp 2573 2580
imp 511 2581
all 2582
all 2583
imp 2584 89
imp 2566 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 363 2590
imp 2559 2591
imp 359 2592
all 2593
spec 551 1 832
spec 550 5 2595
spec 2594 112 2596
spec 2556 17 2597
mp 225 2598 832
mp 2514 2599 832
= 2289 17
imp 2601 89
all 2602
imp 2603 89
= 113 2288
imp 2605 89
all 2606
imp 2607 89
+ 519 127
= 128 2609
imp 2610 89
all 2611
imp 2612 89
+ 2609 1
= 2614 5
imp 2615 89
all 2616
imp 2617 89
imp 2618 635
imp 2613 2619
= 2343 17
imp 2621 89
all 2622
imp 2623 89
imp 108 2347
imp 2624 2625
all 2626
spec 125 17 832
spec 2627 2274 2628
spec 2620 5 2629
+ 17 364
= 2631 2274
spec 2606 364 832
+ 1 112
= 113 2634
spec 15 17 832
spec 2635 364 2636
mp 2632 2633 2637
intro 2638
mp 2608 2630 2639
mp 2604 2640 832
mp 117 2600 2641
* 833 5
s 2643
= 1036 2644
imp 2645 89
all 2646
imp 2647 89
* 1 2644
+ 2649 512
= 17 2650
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
imp 2648 2655
imp 2656 89
= 169 723
imp 2658 89
all 2659
imp 2660 89
imp 1494 325
imp 2661 2662
all 2663
all 2664
imp 2665 89
imp 2657 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
spec 2672 1 832
imp 732 2502
imp 2323 2676
all 2677
all 2678
imp 2679 89
imp 2488 2680
imp 2681 89
spec 2468 17 832
mp 2488 832 832
= 665 690
imp 2685 89
all 2686
imp 2687 89
= 364 1363
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 1361 2693
imp 2694 89
= 127 1363
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 1361 2700
imp 2701 89
imp 2695 2702
imp 2688 2703
= 364 692
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
imp 689 2709
imp 2710 89
imp 2573 2711
imp 2661 2712
all 2713
spec 2714 5 832
spec 2704 1 2715
mp 2323 2716 832
* 283 723
s 2718
= 7 2719
imp 2720 89
all 2721
imp 2722 89
* 1 2719
+ 2724 5
= 887 2725
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 2723 2730
imp 2731 89
imp 2732 2695
imp 2688 2733
imp 1494 2573
imp 2661 2735
all 2736
spec 2737 5 832
spec 2734 1 2738
mp 2323 2739 832
mp 732 2740 832
mp 2495 2717 2741
intro 2742
intro 2743
gen 2744
gen 2745
mp 2679 2684 2746
intro 2747
mp 2682 2683 2748
intro 2749
mp 2470 2675 2750
intro 2751
intro 2752
mp 2506 832 832
intro 2754
intro 2755
mp 2508 832 2756
intro 2757
dne 2758
mp 2506 2753 2759
intro 2760
intro 2684
intro 2762
mp 2508 832 2763
intro 2764
dne 2765
mp 2488 2761 2766
intro 2767
mp 2509 2768 832
mp 2674 832 2769
intro 2770
gen 2771
mp 2511 2642 2772
intro 2773
dne 2774
mp 2473 832 2775
intro 2776
gen 2777
mp 2342 2445 2778
intro 2779
dne 2780
intro 2781
mp 2279 832 832
intro 2783
intro 2784
mp 2281 832 2785
intro 2786
dne 2787
mp 2279 2782 2788
intro 2789
mp 2273 832 832
intro 2791
intro 2792
mp 2281 832 2793
intro 2794
dne 2795
mp 2273 2790 2796
intro 2797
mp 2282 832 832
intro 2799
intro 2800
mp 2284 832 2801
intro 2802
dne 2803
mp 2282 2798 2804
intro 2805
mp 229 832 832
intro 2807
intro 2808
mp 2284 832 2809
intro 2810
dne 2811
mp 229 2806 2812
intro 2813
mp 2285 2814 832
mp 2336 832 2815
intro 2816
gen 2817
mp 2287 2304 2818
intro 2819
dne 2820
gen 2821
gen 2822
gen 2823
gen 2824
mp 716 2270 2825
intro 2826
= 169 127
imp 2828 89
all 2829
imp 2830 89
imp 699 2502
imp 2831 2832
all 2833
all 2834
imp 2835 89
all 2836
imp 2837 89
imp 264 2838
all 2839
= 25 17
imp 2841 89
all 2842
imp 2843 89
spec 2839 5 832
spec 92 5 832
mp 2844 2845 2846
intro 2847
= 169 561
imp 2849 89
all 2850
imp 2851 89
imp 2852 2832
all 2853
all 2854
imp 2855 89
all 2856
imp 2857 89
imp 423 2858
imp 2839 2859
all 2860
= 2 17
imp 2862 89
all 2863
imp 2864 89
= 169 0
imp 2866 89
all 2867
imp 2868 89
imp 2869 651
all 2870
all 2871
imp 2872 89
all 2873
imp 2874 89
imp 2865 2875
ind 2839
= 0 318
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 307 2882
imp 2883 89
imp 946 2884
imp 2869 2885
all 2886
all 2887
spec 2873 0 832
= 169 17
imp 2890 89
all 2891
imp 2892 89
spec 181 5 832
= 665 0
imp 2895 89
all 2896
imp 2897 89
imp 97 1326
imp 2898 2899
= 562 17
imp 2901 89
all 2902
imp 2903 89
= 562 5
imp 2905 89
all 2906
imp 2907 89
imp 108 2908
imp 2904 2909
all 2910
spec 125 6 832
spec 2911 0 2912
spec 2900 5 2913
mp 2869 2914 832
spec 97 5 832
mp 2865 2915 2916
mp 2893 2894 2917
intro 2918
dne 2919
intro 2920
intro 2921
gen 2922
gen 2923
mp 2888 2889 2924
intro 2925
intro 2926
mp 2876 2877 2927
mp 264 832 832
= 169 563
imp 2930 89
all 2931
imp 2932 89
imp 732 535
imp 2933 2934
all 2935
all 2936
imp 2937 89
all 2938
imp 2939 89
imp 1370 89
all 2941
imp 699 89
all 2943
imp 2944 89
= 723 318
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
imp 307 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
all 2955
spec 335 364 832
spec 2956 127 2957
spec 2945 5 2958
= 169 905
imp 2960 89
all 2961
imp 2962 89
imp 1471 2580
imp 2963 2964
all 2965
all 2966
imp 2967 89
all 2968
imp 2969 89
* 561 364
s 2971
= 169 2972
imp 2973 89
all 2974
imp 2975 89
* 1 2972
+ 2977 17
= 5 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 2976 2983
imp 2984 89
imp 2711 2580
imp 683 2986
all 2987
all 2988
imp 2989 89
imp 2985 2990
imp 2991 89
imp 2992 89
all 2993
= 216 364
imp 2995 89
all 2996
imp 2997 89
= 59 512
imp 2999 89
all 3000
imp 3001 89
imp 2351 3002
imp 229 3003
all 3004
* 563 512
s 3006
= 169 3007
imp 3008 89
all 3009
imp 3010 89
* 1 3007
+ 3012 17
= 5 3013
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 3011 3018
imp 3019 89
= 512 725
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
imp 722 3025
imp 3026 89
= 112 725
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
imp 722 3032
imp 3033 89
imp 3027 3034
imp 2323 3035
all 3036
all 3037
imp 3038 89
imp 3020 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 2351 3044
imp 3005 3045
imp 2998 3046
= 216 512
imp 3048 89
all 3049
imp 3050 89
imp 264 1115
imp 229 3052
all 3053
= 5 2072
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
imp 2071 3059
imp 3060 89
= 519 1464
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 1462 3066
imp 3067 89
= 112 1464
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
imp 1462 3073
imp 3074 89
imp 3068 3075
imp 511 3076
all 3077
all 3078
imp 3079 89
imp 3061 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 2518 3085
imp 3054 3086
imp 3051 3087
all 3088
= 690 521
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
imp 518 3094
imp 3095 89
imp 3096 535
imp 511 3097
all 3098
all 3099
imp 3100 89
imp 507 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 264 3106
imp 500 3107
imp 493 3108
all 3109
all 3110
spec 551 5 832
spec 3111 112 3112
spec 3089 17 3113
spec 3047 1 3114
mp 359 3115 832
= 8 519
imp 3117 89
all 3118
imp 3119 89
imp 3120 3002
imp 229 3121
spec 3122 1 832
mp 229 3123 832
= 128 512
imp 3125 89
all 3126
imp 3127 89
= 25 364
imp 3129 89
all 3130
imp 3131 89
imp 2347 108
imp 3132 3133
spec 125 1 832
spec 124 112 3135
spec 3134 364 3136
mp 363 3137 832
mp 3128 3138 832
mp 2518 3124 3139
intro 3140
intro 3141
gen 3142
mp 371 3116 3143
= 2370 127
imp 3145 89
all 3146
imp 3147 89
imp 2390 108
imp 1635 3149
spec 124 512 3135
spec 3150 112 3151
* 561 519
s 3153
= 7 3154
imp 3155 89
all 3156
imp 3157 89
* 1 3154
+ 3159 5
= 690 3160
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
imp 3158 3165
imp 3166 89
= 8 690
imp 3168 89
all 3169
imp 3170 89
imp 3167 3171
= 8 723
imp 3173 89
all 3174
imp 3175 89
imp 732 3176
all 3177
= 8 887
imp 3179 89
all 3180
imp 3181 89
imp 2060 3182
all 3183
all 3184
spec 556 512 832
spec 3185 364 3186
spec 3178 17 3187
spec 3172 1 3188
mp 1370 3189 832
mp 3120 3152 3190
mp 3148 3191 832
mp 363 3144 3192
imp 1494 3034
imp 837 3194
all 3195
all 3196
imp 3197 89
all 3198
imp 3199 89
spec 3198 1 832
= 5 364
imp 3202 89
= 665 519
imp 3204 89
all 3205
imp 3206 89
= 512 2198
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
imp 2197 3212
imp 3213 89
= 127 2198
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
imp 2197 3219
imp 3220 89
imp 3214 3221
imp 3207 3222
= 364 1464
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
imp 1462 3228
imp 3229 89
imp 3068 3230
imp 1259 3231
all 3232
spec 3233 5 832
spec 3223 1 3234
mp 683 3235 832
* 283 887
s 3237
= 7 3238
imp 3239 89
all 3240
imp 3241 89
* 1 3238
+ 3243 5
= 1019 3244
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 3242 3249
imp 3250 89
imp 3251 3214
imp 3207 3252
imp 1518 3068
imp 1259 3254
all 3255
spec 3256 5 832
spec 3253 1 3257
mp 683 3258 832
mp 1471 3259 832
mp 2711 3236 3260
intro 3261
= 25 512
imp 3263 89
all 3264
imp 3265 89
spec 1639 364 1640
spec 1646 364 1647
mp 2963 3268 832
mp 3266 3267 3269
mp 3203 3270 832
mp 683 3262 3271
mp 2580 832 3272
intro 3273
* 6 690
s 3275
= 169 3276
imp 3277 89
all 3278
imp 3279 89
* 1 3276
+ 3281 17
= 127 3282
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 3280 3287
imp 3288 89
subst 1691 5 364 832 1693
* 905 723
s 3291
= 7 3292
imp 3293 89
all 3294
imp 3295 89
* 1 3292
+ 3297 5
= 887 3298
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
imp 3296 3303
imp 3304 89
* 833 690
s 3306
= 7 3307
imp 3308 89
all 3309
imp 3310 89
* 1 3307
+ 3312 5
= 127 3313
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 3311 3318
imp 3319 89
= 562 3292
imp 3321 89
all 3322
imp 3323 89
+ 3297 127
= 887 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 3324 3330
imp 3331 89
* 833 887
s 3333
= 904 3334
imp 3335 89
all 3336
imp 3337 89
* 1 3334
+ 3339 364
= 1019 3340
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 3338 3345
imp 3346 89
= 7 3334
imp 3348 89
all 3349
imp 3350 89
+ 3339 5
= 1019 3352
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
imp 3351 3357
imp 3358 89
= 127 1
imp 3359 3360
imp 3347 3361
* 882 1019
s 3363
= 169 3364
imp 3365 89
all 3366
imp 3367 89
* 1 3364
+ 3369 17
= 1066 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 3368 3375
imp 3376 89
= 7 3364
imp 3378 89
all 3379
imp 3380 89
+ 3369 5
= 1066 3382
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
imp 3381 3387
imp 3388 89
imp 3389 104
imp 3377 3390
all 3391
* 283 1066
s 3393
= 169 3394
imp 3395 89
all 3396
imp 3397 89
* 1 3394
+ 3399 17
= 1549 3400
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 3398 3405
imp 3406 89
= 7 3394
imp 3408 89
all 3409
imp 3410 89
+ 3399 5
= 1549 3412
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
imp 3411 3417
imp 3418 89
imp 3419 104
imp 3407 3420
all 3421
all 3422
= 1570 462
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
imp 460 3428
imp 3429 89
= 1570 617
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 616 3435
imp 3436 89
imp 3437 104
imp 3430 3438
all 3439
all 3440
all 3441
spec 630 723 832
spec 3442 690 3443
spec 3423 364 3444
spec 3392 112 3445
spec 3362 1 3446
mp 3332 3447 832
mp 3305 3448 832
subst 3320 112 1 3449 832
intro 3450
* 6 887
s 3452
= 169 3453
imp 3454 89
all 3455
imp 3456 89
* 1 3453
+ 3458 17
= 1019 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
imp 3457 3464
imp 3465 89
= 1 512
refl 364
law 3468
subst 3467 364 5 3290 3469
subst 3466 5 364 3470 832
mp 3305 3451 3471
subst 3289 364 5 3290 3472
mp 2580 832 3473
intro 3474
mp 3203 3274 3475
intro 3476
dne 3477
intro 3478
intro 3479
gen 3480
gen 3481
mp 2967 3201 3482
intro 3483
intro 3484
mp 2989 832 832
intro 3486
intro 3487
mp 2991 832 3488
intro 3489
dne 3490
mp 2989 3485 3491
intro 3492
mp 2985 832 832
intro 3494
intro 3495
mp 2991 832 3496
intro 3497
dne 3498
mp 2985 3493 3499
intro 3500
mp 2992 3501 832
mp 3200 832 3502
intro 3503
gen 3504
mp 2994 3193 3505
intro 3506
dne 3507
mp 2970 832 3508
intro 3509
gen 3510
mp 2942 2959 3511
intro 3512
dne 3513
mp 2940 832 3514
intro 3515
gen 3516
mp 2837 2929 3517
intro 3518
dne 3519
intro 3520
= 25 168
imp 3522 89
all 3523
imp 3524 89
imp 186 108
imp 3525 3526
spec 124 193 3135
spec 3527 17 3528
spec 102 1 832
mp 102 3529 3530
mp 423 3531 832
mp 264 3521 3532
intro 3533
intro 3534
gen 3535
mp 2861 2928 3536
mp 2840 2848 3537
intro 3538
intro 3539
intro 3540
gen 3541
gen 3542
gen 3543
gen 3544
mp 664 2827 3545
intro 3546
+ 470 5
= 3548 364
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 616 3553
imp 3554 89
+ 470 17
= 3556 364
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
imp 460 3561
imp 3562 89
= 665 2972
imp 3564 89
all 3565
imp 3566 89
* 2972 1
+ 3568 112
= 3569 512
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
imp 3567 3574
imp 3575 89
= 7 2972
imp 3577 89
all 3578
imp 3579 89
+ 3568 5
= 3581 512
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 3580 3586
imp 3587 89
imp 3588 1636
imp 3576 3589
* 3007 1
+ 3591 17
= 3592 519
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 3011 3597
imp 3598 89
= 7 3007
imp 3600 89
all 3601
imp 3602 89
+ 3591 5
= 3604 519
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 3603 3609
imp 3610 89
imp 3611 104
imp 3599 3612
all 3613
= 587 690
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
imp 586 3619
imp 3620 89
= 289 690
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
imp 287 3626
imp 3627 89
imp 3628 104
imp 3621 3629
all 3630
all 3631
spec 606 127 832
spec 3632 302 3633
spec 3614 5 3634
spec 3590 1 3635
+ 2977 5
= 512 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3580 3642
imp 3643 89
imp 3644 3588
* 514 1
+ 3646 5
= 3647 519
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
imp 518 3652
imp 3653 89
imp 528 3654
all 3655
= 690 318
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 307 3661
imp 3662 89
= 309 690
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
imp 307 3668
imp 3669 89
imp 3663 3670
all 3671
all 3672
spec 611 127 832
spec 3673 112 3674
spec 3656 17 3675
spec 3645 5 3676
mp 469 3677 832
mp 3563 3636 3678
spec 3645 1 3676
mp 624 3680 832
mp 3555 3679 3681
intro 3682
intro 3683
gen 3684
gen 3685
gen 3686
gen 3687
gen 3688
mp 631 3547 3689
intro 3690
mp 307 832 832
intro 3692
intro 3693
mp 324 832 3694
intro 3695
dne 3696
mp 307 832 3697
mp 322 832 832
intro 3699
intro 3700
mp 324 832 3701
intro 3702
dne 3703
spec 3558 1 832
* 428 5
+ 3706 17
= 3707 1
= 1 364
refl 127
law 3710
subst 3709 127 318 832 3711
= 3707 42
= 470 461
spec 66 303 832
spec 3714 1 3715
refl 309
law 3717
subst 3713 308 317 3716 3718
subst 3708 318 127 3712 3719
mp 310 3705 3720
intro 3721
mp 3560 832 3722
intro 3723
gen 3724
mp 321 3704 3725
intro 3726
dne 3727
mp 313 3698 3728
intro 3729
intro 3730
gen 3731
gen 3732
gen 3733
gen 3734
mp 612 3691 3735
intro 3736
imp 573 89
all 3738
= 112 17
+ 568 17
= 569 3741
+ 1 127
= 3743 2634
= 127 112
imp 3744 3745
+ 1 364
= 3747 13
= 364 5
imp 3748 3749
all 3750
spec 46 112 832
spec 3751 17 3752
spec 3746 568 3753
* 563 17
+ 3755 127
= 3756 1
= 512 1
* 563 1
+ 3759 112
+ 3755 112
= 3760 3761
= 1 5
imp 264 1636
imp 121 3764
spec 214 5 832
spec 3765 1 3766
= 665 563
imp 3768 89
all 3769
imp 3770 89
= 562 905
imp 3772 89
all 3773
imp 3774 89
+ 2305 112
= 3776 512
+ 3759 127
= 3778 512
imp 3779 204
imp 3777 3780
imp 3775 3781
= 904 833
imp 3783 89
all 3784
imp 3785 89
+ 2446 127
= 3787 519
* 905 1
+ 3789 364
= 3790 519
imp 3791 204
imp 3788 3792
imp 3786 3793
all 3794
= 1036 882
imp 3796 89
all 3797
imp 3798 89
+ 2643 364
= 3800 690
* 833 1
+ 3802 17
= 3803 690
imp 3804 204
imp 3801 3805
imp 3799 3806
all 3807
all 3808
= 562 975
imp 3810 89
all 3811
imp 3812 89
* 882 5
+ 3814 112
= 3815 723
* 882 1
+ 3817 17
= 3818 723
imp 3819 204
imp 3816 3820
imp 3813 3821
all 3822
all 3823
all 3824
= 569 887
= 572 887
imp 3827 204
imp 3826 3828
imp 567 3829
all 3830
all 3831
all 3832
all 3833
spec 581 364 832
spec 3834 127 3835
spec 3825 17 3836
spec 3809 112 3837
spec 3795 1 3838
spec 3782 5 3839
mp 3771 3840 832
mp 573 3841 832
mp 570 3842 832
mp 108 3767 3843
= 904 905
imp 3845 89
all 3846
imp 3847 89
= 3756 512
= 3760 512
imp 3850 264
imp 3849 3851
imp 3848 3852
= 1036 833
imp 3854 89
all 3855
imp 3856 89
+ 2446 364
= 3858 519
+ 3789 127
= 3860 519
imp 3861 204
imp 3859 3862
imp 3857 3863
all 3864
= 1083 882
imp 3866 89
all 3867
imp 3868 89
+ 2643 512
= 3870 690
imp 3871 3805
imp 3869 3872
all 3873
all 3874
spec 3825 112 3836
spec 3875 17 3876
spec 3865 5 3877
spec 3853 1 3878
mp 567 3879 832
mp 570 3880 832
mp 573 3881 832
mp 204 3844 3882
subst 1691 5 1 3883 1693
refl 1
law 3885
subst 3763 1 5 3884 3886
refl 3741
law 3888
subst 3762 5 1 3887 3889
= 1 3776
refl 572
law 3892
subst 3891 572 364 832 3893
subst 3758 572 3741 3890 3894
subst 3757 364 3741 3895 832
mp 3742 3754 3896
mp 3740 832 3897
intro 3898
gen 3899
mp 3739 832 3900
intro 3901
dne 3902
mp 37 832 3903
intro 3904
gen 3905
mp 590 832 3906
intro 3907
dne 3908
intro 3909
mp 598 832 832
intro 3911
intro 3912
mp 600 832 3913
intro 3914
dne 3915
mp 598 3910 3916
intro 3917
mp 287 832 832
intro 3919
intro 3920
mp 600 832 3921
intro 3922
dne 3923
mp 287 3918 3924
intro 3925
mp 601 3926 832
intro 3927
mp 591 832 832
intro 3929
intro 3930
mp 593 832 3931
intro 3932
dne 3933
mp 591 3928 3934
intro 3935
mp 586 832 832
intro 3937
intro 3938
mp 593 832 3939
intro 3940
dne 3941
mp 586 3936 3942
intro 3943
mp 594 3944 832
intro 3945
intro 3946
gen 3947
gen 3948
gen 3949
gen 3950
mp 607 3737 3951
intro 3952
s 3756
+ 3954 1
= 3955 3756
imp 3956 89
all 3957
imp 3958 89
spec 181 569 832
+ 3776 1
= 3961 3756
imp 3962 89
all 3963
imp 3964 89
= 3955 3776
imp 3966 89
all 3967
imp 3968 89
* 905 112
+ 3970 364
s 3971
+ 3972 1
* 905 17
+ 3974 127
= 3973 3975
imp 3976 89
all 3977
imp 3978 89
+ 3975 1
= 3980 5
imp 3981 89
all 3982
imp 3983 89
= 3973 5
imp 3985 89
all 3986
imp 3987 89
imp 3984 3988
imp 3979 3989
* 833 127
+ 3991 512
s 3992
+ 3993 1
= 3994 17
imp 3995 89
all 3996
imp 3997 89
= 3994 5
imp 3999 89
all 4000
imp 4001 89
imp 108 4002
imp 3998 4003
all 4004
s 569
spec 125 4006 832
spec 4005 572 4007
spec 3990 569 4008
+ 3755 563
+ 4010 1
= 4011 3776
imp 4012 89
all 4013
imp 4014 89
= 3955 4010
imp 4016 89
all 4017
imp 4018 89
+ 3970 905
= 3973 4020
imp 4021 89
all 4022
imp 4023 89
+ 4020 1
= 4025 5
imp 4026 89
all 4027
imp 4028 89
imp 4029 3988
imp 4024 4030
+ 568 561
spec 4005 4032 4007
spec 4031 572 4033
+ 3755 561
+ 4035 1
= 4036 4010
imp 4037 89
all 4038
imp 4039 89
= 3955 4035
imp 4041 89
all 4042
imp 4043 89
+ 3970 563
= 3973 4045
imp 4046 89
all 4047
imp 4048 89
+ 4045 1
= 4050 5
imp 4051 89
all 4052
imp 4053 89
imp 4054 3988
imp 4049 4055
+ 568 283
spec 4005 4057 4007
spec 4056 4032 4058
= 4006 4057
= 3954 1
imp 4061 3988
spec 110 4006 832
spec 4062 4057 4063
= 1 4035
addS 568 112
law 4066
refl 4057
law 4068
subst 4065 4057 4006 4067 4069
mp 4060 4064 4070
mp 4044 4059 4071
+ 3755 1
= 4073 3755
imp 4074 89
all 4075
imp 4076 89
+ 3970 1
= 4078 3970
imp 4079 89
all 4080
imp 4081 89
= 904 5
imp 4083 89
all 4084
imp 4085 89
+ 3970 5
= 4050 4087
imp 4088 89
all 4089
imp 4090 89
imp 4086 4091
imp 4082 4092
+ 3991 1
= 4094 3991
imp 4095 89
all 4096
imp 4097 89
+ 3991 17
+ 4099 1
+ 3991 5
= 4100 4101
imp 4102 89
all 4103
imp 4104 89
imp 108 4105
imp 4098 4106
all 4107
+ 1860 1
= 4109 112
imp 4110 89
all 4111
imp 4112 89
+ 1860 17
+ 4114 1
= 4115 135
imp 4116 89
all 4117
imp 4118 89
imp 108 4119
imp 4113 4120
all 4121
all 4122
spec 144 568 832
spec 4123 568 4124
spec 4108 283 4125
spec 4093 561 4126
spec 92 568 832
mp 4077 4127 4128
mp 567 4129 832
mp 4040 4072 4130
mp 4019 4034 4131
+ 2305 1
= 4133 3776
imp 4134 89
all 4135
imp 4136 89
= 4011 2305
imp 4138 89
all 4139
imp 4140 89
= 4025 3974
imp 4142 89
all 4143
imp 4144 89
+ 3974 1
= 4146 5
imp 4147 89
all 4148
imp 4149 89
imp 4150 4029
imp 4145 4151
+ 3991 833
+ 4153 1
= 4154 17
imp 4155 89
all 4156
imp 4157 89
= 4154 5
imp 4159 89
all 4160
imp 4161 89
imp 108 4162
imp 4158 4163
all 4164
spec 125 4032 832
spec 4165 571 4166
spec 4152 572 4167
* 563 168
+ 4169 1
= 4170 2305
imp 4171 89
all 4172
imp 4173 89
= 4011 4169
imp 4175 89
all 4176
imp 4177 89
* 905 283
= 4025 4179
imp 4180 89
all 4181
imp 4182 89
+ 4179 1
= 4184 5
imp 4185 89
all 4186
imp 4187 89
imp 4188 4029
imp 4183 4189
* 561 6
spec 4165 4191 4166
spec 4190 571 4192
= 4032 4191
= 4010 1
imp 4195 4029
spec 110 4032 832
spec 4196 4191 4197
= 1 4169
mulS 561 5
law 4200
refl 4191
law 4202
subst 4199 4191 4032 4201 4203
mp 4194 4198 4204
mp 4178 4193 4205
= 904 563
imp 4207 89
all 4208
imp 4209 89
= 1036 905
imp 4211 89
all 4212
imp 4213 89
= 4184 2446
imp 4215 89
all 4216
imp 4217 89
imp 1326 4218
imp 4214 4219
= 1083 833
imp 4221 89
all 4222
imp 4223 89
* 833 17
+ 4225 1
= 4226 2643
imp 4227 89
all 4228
imp 4229 89
imp 108 4230
imp 4224 4231
all 4232
= 1759 112
imp 4234 89
all 4235
imp 4236 89
* 882 17
+ 4238 1
= 4239 148
imp 4240 89
all 4241
imp 4242 89
imp 108 4243
imp 4237 4244
all 4245
all 4246
spec 157 561 832
spec 4247 561 4248
spec 4233 6 4249
spec 4220 1 4250
spec 92 561 832
mp 4210 4251 4252
mp 186 4253 832
mp 4174 4206 4254
mp 4141 4168 4255
= 572 572
spec 4135 17 832
mp 4257 4258 3893
intro 4259
mp 4137 4256 4260
mp 4015 4132 4261
mp 3969 4009 4262
= 572 569
= 3776 1
imp 4265 3984
spec 110 572 832
spec 4266 569 4267
= 1 3756
refl 569
law 4270
subst 4269 569 364 832 4271
subst 4265 364 569 4272 832
mp 4264 4268 4273
mp 3965 4263 4274
mp 3959 3960 4275
intro 4276
imp 204 89
spec 559 1 832
spec 558 5 4279
mp 4278 4280 832
mp 186 4277 4281
intro 4282
dne 4283
intro 4284
intro 4285
intro 4286
gen 4287
gen 4288
gen 4289
gen 4290
gen 4291
gen 4292
mp 582 3953 4293
intro 4294
imp 3763 89
spec 210 1 832
spec 209 5 4297
imp 272 264
spec 206 5 832
spec 4299 1 4300
mp 200 4301 832
mp 204 4298 4302
imp 1636 121
spec 110 5 832
spec 4304 1 4305
subst 3763 1 5 832 3886
mp 104 4306 4307
mp 108 832 4308
intro 4309
mp 4296 4303 4310
intro 4311
gen 4312
gen 4313
mp 560 4295 4314
intro 4315
+ 5 317
= 4317 127
spec 3130 317 832
* 5 428
+ 17 4320
= 4321 1
= 25 42
spec 15 5 832
spec 4323 317 4324
subst 4322 318 127 3712 4325
mp 4318 4319 4326
intro 4327
mp 3132 832 4328
intro 4329
gen 4330
mp 321 3704 4331
intro 4332
dne 4333
intro 4334
gen 4335
gen 4336
gen 4337
gen 4338
mp 557 4316 4339
intro 4340
= 7 127
imp 4342 89
all 4343
imp 4344 89
* 6 364
s 4346
* 4347 1
* 2972 17
s 4349
= 4348 4350
imp 4351 89
all 4352
imp 4353 89
imp 4345 4354
all 4355
imp 4356 89
all 4357
imp 204 368
imp 229 4359
all 4360
* 6 512
s 4362
* 4363 1
* 1357 17
s 4365
= 4364 4366
imp 4367 89
all 4368
imp 4369 89
imp 423 4370
all 4371
imp 4372 89
all 4373
imp 4374 89
imp 4361 4375
imp 359 4376
spec 442 17 832
spec 4377 5 4378
mp 493 4379 832
mp 500 4380 832
+ 2977 112
= 5 4382
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
imp 3567 4387
imp 4388 89
imp 699 2580
imp 683 4390
all 4391
all 4392
imp 4393 89
imp 4389 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
s 3706
* 427 364
+ 4401 17
* 4400 4402
+ 364 4403
= 4404 462
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 460 4409
imp 4410 89
* 3007 112
s 4412
* 3006 519
+ 4414 127
* 4413 4415
+ 519 4416
= 4417 521
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 518 4422
imp 4423 89
imp 528 4424
imp 511 4425
all 4426
all 4427
imp 4428 89
imp 4411 4429
imp 4430 89
s 308
* 302 127
+ 4433 5
* 4432 4434
+ 127 4435
spec 4397 4436 832
= 25 427
imp 4438 89
all 4439
imp 4440 89
imp 121 1645
spec 175 5 832
spec 4442 302 4443
= 128 427
imp 4445 89
all 4446
imp 4447 89
= 25 127
imp 4449 89
all 4450
imp 4451 89
= 113 364
imp 4453 89
all 4454
imp 4455 89
imp 2347 121
imp 4456 4457
= 128 17
imp 4459 89
all 4460
imp 4461 89
imp 108 635
imp 4462 4463
all 4464
spec 125 5 832
spec 4465 112 4466
spec 4458 302 4467
mp 4452 4468 832
+ 1216 1
= 4470 427
imp 4471 89
all 4472
imp 4473 89
= 128 1216
imp 4475 89
all 4476
imp 4477 89
* 51 364
= 2343 4479
imp 4480 89
all 4481
imp 4482 89
+ 4479 1
= 4484 5
imp 4485 89
all 4486
imp 4487 89
imp 4488 2347
imp 4483 4489
= 2355 17
imp 4491 89
all 4492
imp 4493 89
imp 108 2359
imp 4494 4495
all 4496
spec 125 112 832
spec 4497 1193 4498
spec 4490 302 4499
= 112 1193
imp 3360 2347
spec 110 112 832
spec 4502 1193 4503
= 1 1216
spec 56 112 832
refl 1193
law 4507
subst 4505 1193 112 4506 4508
mp 4501 4504 4509
mp 4478 4500 4510
= 128 127
imp 4512 89
all 4513
imp 4514 89
= 216 283
imp 4516 89
all 4517
imp 4518 89
= 216 561
imp 4520 89
all 4521
imp 4522 89
= 4484 568
imp 4524 89
all 4525
imp 4526 89
imp 2347 4527
imp 4523 4528
= 216 563
imp 4530 89
all 4531
imp 4532 89
+ 1231 1
= 4534 2305
imp 4535 89
all 4536
imp 4537 89
imp 108 4538
imp 4533 4539
all 4540
= 4534 148
imp 4542 89
all 4543
imp 4544 89
imp 108 4545
imp 493 4546
all 4547
all 4548
spec 157 51 832
spec 4549 168 4550
spec 4541 112 4551
spec 4529 112 4552
spec 220 17 832
mp 4519 4553 4554
spec 92 112 832
mp 4515 4555 4556
mp 4474 4511 4557
mp 4448 4469 4558
mp 4441 4444 4559
mp 460 832 4560
* 1 4434
+ 4562 127
* 4563 303
+ 4564 5
= 4436 4565
spec 4406 4563 832
s 470
* 4568 4402
+ 364 4569
* 1 4402
+ 4571 364
* 4572 428
+ 4573 17
= 4570 4574
s 3568
* 2971 512
+ 4577 5
* 4576 4578
+ 512 4579
* 1 4578
+ 4581 512
* 4582 2972
+ 4583 5
= 4580 4584
all 4585
s 3591
* 3006 17
+ 4588 5
* 4587 4589
+ 17 4590
* 1 4589
+ 4592 17
* 4593 3007
+ 4594 5
= 4591 4595
all 4596
all 4597
spec 455 302 832
spec 4598 127 4599
spec 4586 5 4600
spec 4575 1 4601
mp 4566 4567 4602
intro 4603
mp 4408 4561 4604
intro 4605
mp 4411 832 4606
= 3646 4416
imp 4608 89
all 4609
imp 4610 89
* 2035 1
= 4612 5
imp 4613 89
all 4614
imp 4615 89
+ 690 5
= 4617 2072
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
imp 2071 4622
imp 4623 89
imp 4616 4624
imp 2079 4625
+ 4577 112
* 4350 4627
= 169 2081
imp 4629 89
all 4630
imp 4631 89
+ 2086 17
= 723 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4632 4638
imp 4639 89
* 2081 1
= 4641 5
imp 4642 89
all 4643
imp 4644 89
+ 723 5
= 4646 4633
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
imp 4632 4651
imp 4652 89
imp 4645 4653
imp 4640 4654
all 4655
= 169 2719
imp 4657 89
all 4658
imp 4659 89
+ 2724 17
= 887 4661
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
imp 4660 4666
imp 4667 89
* 2719 1
= 4669 5
imp 4670 89
all 4671
imp 4672 89
+ 887 5
= 4674 4661
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 4660 4679
imp 4680 89
imp 4673 4681
imp 4668 4682
all 4683
all 4684
= 1019 462
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
imp 460 4690
imp 4691 89
+ 1019 5
= 4693 462
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 460 4698
imp 4699 89
imp 474 4700
imp 4692 4701
all 4702
all 4703
all 4704
spec 488 512 832
spec 4705 364 4706
spec 4685 5 4707
spec 4656 1 4708
spec 4626 4628 4709
mp 528 4710 832
= 3646 4413
imp 4712 89
all 4713
imp 4714 89
* 905 519
s 4716
* 4717 127
s 4718
= 4612 4719
imp 4720 89
all 4721
imp 4722 89
* 4719 5
= 4612 4724
imp 4725 89
all 4726
imp 4727 89
imp 4723 4728
= 4641 17
imp 4730 89
all 4731
imp 4732 89
= 4641 69
imp 4734 89
all 4735
imp 4736 89
imp 4733 4737
all 4738
spec 249 4347 832
spec 4739 4350 4740
spec 4729 4627 4741
= 7 512
imp 4743 89
all 4744
imp 4745 89
* 6 519
s 4747
* 4748 1
= 4749 4719
imp 4750 89
all 4751
imp 4752 89
imp 4746 4753
spec 4754 5 832
mp 511 4755 832
mp 4715 4742 4756
mp 4611 4711 4757
intro 4758
intro 4759
gen 4760
gen 4761
mp 4428 4607 4762
intro 4763
mp 4431 4437 4764
intro 4765
mp 4399 832 4766
intro 4767
gen 4768
mp 4358 4381 4769
intro 4770
dne 4771
intro 4772
intro 4773
intro 4774
gen 4775
gen 4776
gen 4777
gen 4778
mp 552 4341 4779
intro 4780
mp 460 832 832
intro 4782
intro 4783
mp 468 832 4784
intro 4785
dne 4786
mp 460 832 4787
mp 466 832 832
intro 4789
intro 4790
mp 468 832 4791
intro 4792
dne 4793
+ 512 17
= 4795 4382
imp 4796 89
all 4797
imp 4798 89
= 3568 17
imp 4800 89
all 4801
+ 519 112
+ 3012 127
= 4803 4804
imp 4805 89
all 4806
imp 4807 89
* 8 2972
+ 4809 112
= 4795 4810
spec 4806 8 832
* 18 3007
+ 4813 127
= 2634 4814
* 5 2972
+ 4816 112
= 1 519
refl 512
law 4819
subst 4818 512 4817 832 4820
* 17 3007
+ 4822 127
+ 4823 1
= 4824 4814
= 1 112
* 3007 5
= 1 4827
refl 3568
law 4829
subst 4828 3568 17 832 4830
refl 17
law 4832
subst 4826 17 3568 4831 4833
+ 4823 4827
= 4835 1
* 127 364
* 1 4837
* 1 364
* 5 4837
* 5 364
+ 4841 112
+ 4840 4842
+ 5 4843
+ 4839 4844
+ 4838 4845
+ 1 4846
= 1 4814
= 4814 1
+ 4840 4841
+ 5 4850
+ 4839 4851
+ 4838 4852
+ 1 4853
+ 4854 112
* 364 512
* 5 4856
* 5 512
* 17 4856
* 17 512
+ 4859 4860
+ 17 4861
+ 4858 4862
+ 4857 4863
+ 5 4864
+ 4865 127
= 4866 1
+ 4853 112
+ 1 4868
+ 4864 127
+ 5 4870
= 4871 8
= 4870 1
+ 4852 112
+ 4838 4874
+ 4863 127
+ 4857 4876
+ 4857 1
= 4877 4878
= 4876 1
+ 4851 112
+ 4839 4881
+ 4862 127
+ 4858 4883
+ 4858 1
= 4884 4885
= 4883 1
+ 4850 112
+ 5 4888
+ 4861 127
+ 17 4890
= 4891 25
+ 4861 1
+ 4860 1
+ 4859 4894
= 4893 4895
* 512 519
* 112 4897
+ 4898 5
+ 4899 1
+ 4898 8
= 4900 4901
all 4902
spec 23 4840 832
spec 4903 4841 4904
spec 4896 112 4905
refl 4889
law 4907
subst 4892 4888 4843 4906 4908
+ 4862 1
+ 17 4893
= 4910 4911
+ 112 8
= 159 4913
all 4914
spec 23 5 832
spec 4915 4850 4916
spec 4912 112 4917
subst 4887 4889 4844 4909 4918
refl 4882
law 4920
subst 4886 4881 4844 4919 4921
+ 4863 1
+ 4858 4910
= 4923 4924
* 17 519
+ 4926 5
+ 4927 1
+ 4926 8
= 4928 4929
all 4930
spec 23 4839 832
spec 4931 4851 4932
spec 4925 112 4933
subst 4880 4882 4845 4922 4934
refl 4875
law 4936
subst 4879 4874 4845 4935 4937
+ 4864 1
+ 4857 4923
= 4939 4940
* 17 4897
+ 4942 5
+ 4943 1
+ 4942 8
= 4944 4945
all 4946
spec 23 4838 832
spec 4947 4852 4948
spec 4941 112 4949
subst 4873 4875 4846 4938 4950
refl 4869
law 4952
subst 4872 4868 4846 4951 4953
+ 4865 1
+ 5 4939
= 4955 4956
spec 23 1 832
spec 22 4853 4958
spec 4957 112 4959
subst 4867 4869 4847 4954 4960
= 4814 3743
= 4813 1
+ 4837 364
+ 51 4964
* 13 4965
+ 5 17
+ 4856 512
+ 51 4968
* 4967 4969
= 4970 1
+ 4838 4839
+ 1 4972
+ 4973 4851
+ 4857 4858
+ 5 4975
+ 4976 4862
= 4977 1
+ 4972 4851
+ 1 4979
+ 4975 4862
+ 5 4981
= 4982 8
+ 4975 1
+ 4857 4885
= 4984 4985
spec 4947 4839 4948
spec 4986 4851 4987
refl 4980
law 4989
subst 4983 4979 4853 4988 4990
+ 4976 1
+ 5 4984
= 4992 4993
spec 22 4972 4958
spec 4994 4851 4995
subst 4978 4980 4854 4991 4996
* 1 4965
* 5 4965
+ 4998 4999
* 5 4969
* 17 4969
+ 5001 5002
= 5003 1
+ 4973 4999
+ 4976 5002
= 5006 4992
= 5002 1
* 5 51
* 5 4964
+ 5009 5010
* 17 51
* 17 4968
+ 5012 5013
= 5014 1
+ 5 5010
+ 17 5013
= 5017 25
+ 4856 1
* 17 5019
+ 4859 70
= 5020 5021
* 112 8
+ 148 238
= 5023 5024
all 5025
spec 74 5 832
spec 5026 4837 5027
spec 5022 364 5028
refl 5016
law 5030
subst 5018 5010 4850 5029 5031
+ 1 5013
= 5014 5033
spec 53 5 832
refl 5011
law 5036
subst 5034 5009 5 5035 5037
subst 5015 5016 4851 5032 5038
* 17 216
+ 5012 70
= 5040 5041
spec 5026 51 5027
spec 5042 4964 5043
subst 5008 5011 4851 5039 5044
refl 5005
law 5046
subst 5007 4999 4851 5045 5047
+ 1 5002
= 5003 5049
= 5001 1
* 1 4964
+ 52 5052
* 5 4968
+ 5009 5054
= 5055 1
+ 1 5052
+ 5 5054
= 5058 8
* 5 5019
+ 4857 59
= 5060 5061
spec 74 1 832
spec 73 4837 5063
spec 5062 364 5064
refl 5057
law 5066
subst 5059 5052 4972 5065 5067
+ 1 5054
= 5055 5069
spec 53 1 832
refl 5053
law 5072
subst 5070 52 1 5071 5073
subst 5056 5057 4973 5068 5074
* 5 216
+ 5009 59
= 5076 5077
spec 73 51 5063
spec 5078 4964 5079
subst 5051 5053 4973 5075 5080
refl 5000
law 5082
subst 5050 4998 4973 5081 5083
subst 5004 5005 4974 5048 5084
* 4967 1
+ 59 70
= 5086 5087
spec 80 1 832
spec 79 5 5089
spec 5088 4965 5090
subst 4971 5000 4974 5085 5091
subst 4971 4974 4854 4997 5092
* 13 2972
* 4967 3007
= 5095 5086
= 3007 1
+ 4964 51
+ 4968 51
= 5099 1
+ 51 364
+ 4837 5101
+ 4856 216
+ 51 5019
= 5103 5104
+ 4897 8
+ 4897 1
+ 5 5107
= 5106 5108
all 5109
spec 34 4837 832
spec 5110 51 5111
spec 5105 364 5112
+ 364 51
+ 4837 5114
+ 512 51
+ 4856 5116
= 5117 5019
+ 1 512
= 2355 5119
spec 15 364 832
spec 5120 51 5121
refl 5115
law 5123
subst 5118 5114 5101 5122 5124
+ 4968 1
+ 4856 2355
= 5126 5127
+ 4897 5
+ 5129 1
= 5130 5106
all 5131
spec 23 4837 832
spec 5132 364 5133
spec 5128 51 5134
subst 5100 5115 5102 5125 5135
subst 5100 5102 4965 5113 5136
s 4964
= 1 5099
+ 4964 0
s 5140
+ 4968 0
s 5142
= 5143 193
add0 4964
law 5145
refl 5141
law 5147
subst 5144 5140 4964 5146 5148
addS 4964 0
law 5150
subst 5100 5141 5138 5149 5151
refl 5098
law 5153
subst 5139 5098 5138 5152 5154
= 3007 193
= 3006 1
+ 51 127
* 5158 364
* 5101 512
= 5160 1
+ 364 4837
spec 5120 4837 5121
+ 4479 4837
* 51 512
+ 5165 4856
+ 1 4856
= 5166 5167
spec 56 364 832
refl 5164
law 5170
subst 5168 4479 364 5169 5171
* 5101 1
* 364 1
+ 55 5174
= 5173 5175
+ 51 5
* 5177 1
+ 55 59
= 5178 5179
all 5180
spec 80 51 832
spec 5181 127 5182
spec 5176 364 5183
subst 5161 5164 5162 5172 5184
subst 5161 5162 4964 5163 5185
* 1 512
= 3006 5187
= 563 1
+ 127 51
= 2343 3747
spec 15 127 832
spec 5191 51 5192
= 1 5114
= 5114 1
+ 127 0
s 5196
+ 364 0
s 5198
= 5199 193
add0 127
law 5201
refl 5197
law 5203
subst 5200 5196 127 5202 5204
addS 127 0
law 5206
subst 5195 5197 561 5205 5207
refl 5190
law 5209
subst 5194 5190 561 5208 5210
subst 5189 5190 5158 5193 5211
refl 2971
law 5213
subst 5188 561 5158 5212 5214
subst 5157 5159 4964 5186 5215
refl 2972
law 5217
subst 5156 2971 4964 5216 5218
subst 5097 5138 5098 5155 5219
subst 5097 5098 4965 5137 5220
refl 5094
law 5222
subst 5096 2972 4965 5221 5223
= 4813 3012
spec 4323 1 4324
refl 4809
law 5227
subst 5225 8 13 5226 5228
subst 4963 5094 4966 5224 5229
subst 4963 4966 4854 5093 5230
refl 4810
law 5232
subst 4962 4809 4854 5231 5233
subst 4849 4855 4847 4961 5234
subst 4848 4810 4847 5235 5233
+ 4844 4973
+ 4860 127
+ 4859 5238
+ 17 5239
+ 5240 4976
= 5241 1
+ 4839 4843
+ 4838 5243
+ 1 5244
+ 5 5245
+ 4858 5239
+ 4857 5247
+ 5 5248
+ 17 5249
= 5250 1
+ 5 5244
+ 1 5252
+ 17 5248
+ 5 5254
= 5255 8
= 5254 1
+ 5 5243
+ 4838 5258
+ 17 5247
+ 4857 5260
= 5261 4878
+ 17 4885
+ 4858 25
= 5263 5264
+ 5 113
= 4913 5266
all 5267
spec 34 5 832
spec 5268 4839 5269
spec 5265 4843 5270
refl 5259
law 5272
subst 5262 5258 4845 5271 5273
+ 17 4878
+ 4857 25
= 5275 5276
spec 5268 4838 5269
spec 5277 5243 5278
subst 5257 5259 4846 5274 5279
refl 5253
law 5281
subst 5256 5252 4846 5280 5282
spec 5268 1 5269
spec 32 5244 5284
subst 5251 5253 4847 5283 5285
+ 4843 4973
+ 5 5287
+ 5239 4976
+ 17 5289
= 5290 25
= 5289 1
+ 4839 4842
+ 4838 5293
+ 1 5294
+ 4840 5295
+ 4858 5238
+ 4857 5297
+ 5 5298
+ 4859 5299
= 5300 1
+ 4840 5294
+ 1 5302
+ 4859 5298
+ 5 5304
= 5305 8
= 5304 1
+ 4840 5293
+ 4838 5308
+ 4859 5297
+ 4857 5310
= 5311 4878
+ 4859 4885
+ 4859 1
+ 4858 5314
= 5313 5315
+ 4898 1
+ 5 5317
= 4901 5318
all 5319
spec 34 4840 832
spec 5320 4839 5321
spec 5316 4842 5322
refl 5309
law 5324
subst 5312 5308 5243 5323 5325
+ 4859 4878
+ 4857 5314
= 5327 5328
spec 5320 4838 5321
spec 5329 5293 5330
subst 5307 5309 5244 5326 5331
refl 5303
law 5333
subst 5306 5302 5244 5332 5334
+ 4859 8
+ 5 5314
= 5336 5337
spec 5320 1 5321
spec 5338 5294 5339
subst 5301 5303 5245 5335 5340
+ 4842 4973
+ 4840 5342
+ 5238 4976
+ 4859 5344
= 5345 5314
= 5344 1
+ 4839 112
+ 4838 5348
+ 1 5349
+ 4841 5350
+ 4858 127
+ 4857 5352
+ 5 5353
+ 4860 5354
= 5355 1
+ 4841 5349
+ 1 5357
+ 4860 5353
+ 5 5359
= 5360 8
= 5359 1
+ 4841 5348
+ 4838 5363
+ 4860 5352
+ 4857 5365
= 5366 4878
+ 4860 4885
+ 4858 4894
= 5368 5369
* 112 519
+ 5371 8
+ 5371 1
+ 5 5373
= 5372 5374
all 5375
spec 34 4841 832
spec 5376 4839 5377
spec 5370 112 5378
refl 5364
law 5380
subst 5367 5363 5293 5379 5381
+ 4860 4878
+ 4857 4894
= 5383 5384
spec 5376 4838 5377
spec 5385 5348 5386
subst 5362 5364 5294 5382 5387
refl 5358
law 5389
subst 5361 5357 5294 5388 5390
+ 4860 8
+ 5 4894
= 5392 5393
spec 5376 1 5377
spec 5394 5349 5395
subst 5356 5358 5295 5391 5396
+ 112 4973
+ 4841 5398
+ 127 4976
+ 4860 5400
= 5401 4894
= 5400 1
+ 112 4972
+ 1 5404
+ 127 4975
+ 5 5406
= 5407 8
= 5406 1
+ 112 4839
+ 4838 5410
+ 127 4858
+ 4857 5412
= 5413 4878
= 128 3743
spec 15 112 832
spec 5415 4839 5416
refl 5411
law 5418
subst 5414 5410 5348 5417 5419
+ 127 4878
+ 4857 128
= 5421 5422
+ 364 8
+ 5 2343
= 5424 5425
all 5426
spec 34 112 832
spec 5427 4838 5428
spec 5423 4839 5429
subst 5409 5411 5349 5420 5430
refl 5405
law 5432
subst 5408 5404 5349 5431 5433
+ 127 8
+ 5 128
= 5435 5436
spec 5427 1 5428
spec 5437 4972 5438
subst 5403 5405 5350 5434 5439
refl 5399
law 5441
subst 5402 5398 5350 5440 5442
+ 5238 1
+ 4860 128
= 5444 5445
+ 5371 5
+ 5447 1
= 5448 5372
all 5449
spec 23 4841 832
spec 5450 112 5451
spec 5446 4973 5452
subst 5347 5399 5351 5443 5453
subst 5347 5351 5295 5397 5454
refl 5343
law 5456
subst 5346 5342 5295 5455 5457
+ 5239 1
+ 4859 5444
= 5459 5460
spec 4903 4842 4904
spec 5461 4973 5462
subst 5292 5343 5296 5458 5463
subst 5292 5296 5245 5341 5464
refl 5288
law 5466
subst 5291 5287 5245 5465 5467
+ 5240 1
+ 17 5459
= 5469 5470
spec 4915 4843 4916
spec 5471 4973 5472
subst 5242 5288 5246 5468 5473
subst 5242 5246 4847 5286 5474
+ 4844 3568
+ 5240 4827
= 5477 5469
= 4827 1
* 4965 1
* 4969 5
= 5481 1
* 4964 1
+ 55 5483
* 4968 5
+ 758 5485
= 5486 1
+ 1 5483
+ 5 5485
= 5489 8
= 5485 1
* 4837 1
+ 5492 5174
* 4856 5
* 512 5
+ 5494 5495
= 5496 1
+ 4838 5174
+ 4857 5495
= 5499 4878
* 512 1
= 5501 5187
spec 66 364 832
spec 5502 1 5503
refl 5498
law 5505
subst 5500 5174 4839 5504 5506
+ 1 5495
= 5496 5508
= 5494 1
* 127 4839
* 364 4858
= 5512 1
* 1 127
* 5514 364
* 4841 1
* 5 5174
= 5516 5517
spec 86 1 832
spec 85 127 5519
spec 5518 364 5520
* 127 1
* 5522 364
* 364 5
* 5524 512
= 5525 5187
= 5174 4839
spec 66 127 832
spec 5527 1 5528
refl 5523
law 5530
subst 5526 5522 5514 5529 5531
= 1 5525
* 5524 1
* 364 59
= 5534 5535
* 5495 1
* 512 59
= 5537 5538
all 5539
spec 86 127 832
spec 5540 1 5541
spec 5536 364 5542
subst 5533 5523 5511 5543 5531
subst 5513 5523 5515 5532 5544
subst 5513 5515 4838 5521 5545
* 127 5174
* 364 5495
= 5548 5174
refl 5547
law 5550
subst 5549 5174 4839 5504 5551
* 4856 1
* 364 5501
= 5553 5554
spec 5540 364 5541
spec 5555 1 5556
subst 5510 5547 5511 5552 5557
subst 5510 5511 4838 5546 5558
refl 5493
law 5560
subst 5509 5492 4838 5559 5561
subst 5497 5498 4972 5507 5562
* 4968 1
+ 5553 5501
= 5564 5565
* 5129 1
* 4897 1
+ 5568 59
= 5567 5569
all 5570
spec 80 4837 832
spec 5571 364 5572
spec 5566 1 5573
subst 5491 5493 4972 5563 5574
refl 5488
law 5576
subst 5490 5483 4972 5575 5577
+ 1 5485
= 5486 5579
spec 56 1 832
refl 5484
law 5582
subst 5580 55 1 5581 5583
subst 5487 5488 4973 5578 5584
* 4969 1
+ 55 5564
= 5586 5587
spec 5181 4964 5182
spec 5588 1 5589
subst 5482 5484 4973 5585 5590
= 4827 64
subst 5592 2972 4965 5221 4830
subst 5479 5480 4973 5591 5593
refl 5476
law 5595
subst 5478 3568 4973 5594 5596
+ 1 4827
= 4835 5598
= 4823 1
= 4823 3743
= 4822 1
= 4822 70
refl 4816
law 5604
subst 5603 2972 4965 5221 5605
subst 5602 4999 4851 5045 5606
refl 4817
law 5608
subst 5601 4816 4851 5607 5609
subst 5600 4881 4844 4919 5610
+ 4817 3568
refl 5612
law 5613
subst 5599 4817 4844 5611 5614
subst 4836 5476 5237 5597 5615
subst 4836 5237 4847 5475 5616
subst 4836 4847 4810 5236 5617
subst 4825 3568 17 4834 5618
subst 4815 4817 512 4821 5619
mp 4811 4812 5620
intro 5621
mp 4808 832 5622
intro 5623
gen 5624
mp 4802 832 5625
intro 5626
dne 5627
mp 4799 832 5628
intro 5629
gen 5630
mp 465 4794 5631
intro 5632
dne 5633
mp 479 4788 5634
intro 5635
intro 5636
intro 5637
gen 5638
gen 5639
gen 5640
gen 5641
gen 5642
mp 489 4781 5643
intro 5644
* 127 112
+ 5646 17
* 666 5647
+ 112 5648
= 5649 1
* 5 112
* 1 5651
* 17 112
* 1 5653
* 112 112
* 17 5655
* 1 5656
+ 17 5653
+ 5 5658
+ 5657 5659
+ 5654 5660
+ 5652 5661
+ 64 5662
* 5 5647
+ 5664 112
* 5665 561
+ 5666 17
= 1 5667
= 5667 1
+ 5657 5658
+ 5654 5670
+ 5652 5671
+ 64 5672
+ 5673 5
* 5 17
* 17 127
* 5 5676
* 112 127
* 5 5678
* 127 127
* 112 5680
* 5 5681
+ 112 5678
+ 5682 5683
+ 5679 5684
+ 5677 5685
+ 5675 5686
+ 5687 17
= 5688 1
+ 5672 5
+ 64 5690
+ 5686 17
+ 5675 5692
+ 5675 1
= 5693 5694
= 5692 1
+ 5671 5
+ 5652 5697
+ 5685 17
+ 5677 5699
+ 5677 1
= 5700 5701
= 5699 1
+ 5670 5
+ 5654 5704
+ 5684 17
+ 5679 5706
+ 5679 1
= 5707 5708
= 5706 1
+ 5658 5
+ 5657 5711
+ 5683 17
+ 5682 5713
+ 5682 1
= 5714 5715
= 5713 1
+ 5 5653
+ 17 5718
+ 112 25
+ 17 113
= 5720 5721
all 5437
spec 34 17 832
spec 5723 5 5724
spec 5722 5653 5725
+ 5653 5
+ 17 5727
+ 5678 17
+ 112 5729
= 5730 113
+ 5678 1
+ 1 5678
= 5732 5733
spec 15 5653 832
spec 5734 5 5735
refl 5728
law 5737
subst 5731 5727 5718 5736 5738
+ 5683 1
+ 112 5732
= 5740 5741
+ 2433 1
= 5743 5435
all 5744
spec 23 17 832
spec 5745 5653 5746
spec 5742 5 5747
subst 5717 5728 5719 5739 5748
subst 5717 5719 5659 5726 5749
refl 5712
law 5751
subst 5716 5711 5659 5750 5752
+ 5684 1
+ 5682 5740
= 5754 5755
* 364 364
* 127 5757
* 17 5758
+ 5759 5
+ 5760 1
+ 5759 8
= 5761 5762
all 5763
spec 23 5657 832
spec 5764 5658 5765
spec 5756 5 5766
subst 5710 5712 5660 5753 5767
refl 5705
law 5769
subst 5709 5704 5660 5768 5770
+ 5685 1
+ 5679 5754
= 5772 5773
* 17 4837
+ 5775 5
+ 5776 1
+ 5775 8
= 5777 5778
all 5779
spec 23 5654 832
spec 5780 5670 5781
spec 5774 5 5782
subst 5703 5705 5661 5771 5783
refl 5698
law 5785
subst 5702 5697 5661 5784 5786
+ 5686 1
+ 5677 5772
= 5788 5789
* 112 364
* 17 5791
+ 5792 5
+ 5793 1
+ 5792 8
= 5794 5795
all 5796
spec 23 5652 832
spec 5797 5671 5798
spec 5790 5 5799
subst 5696 5698 5662 5787 5800
refl 5691
law 5802
subst 5695 5690 5662 5801 5803
+ 5687 1
+ 5675 5788
= 5805 5806
+ 5727 1
+ 5653 8
= 5808 5809
all 5810
spec 23 64 832
spec 5811 5672 5812
spec 5807 5 5813
subst 5689 5691 5663 5804 5814
= 5667 42
= 5666 1
+ 5654 17
+ 64 5818
+ 51 112
* 5819 5820
+ 5679 112
+ 5675 5822
* 5823 5158
= 5824 1
+ 64 5652
+ 5826 5671
+ 5675 5677
+ 5828 1
+ 5675 5701
= 5829 5830
spec 5811 5652 5812
spec 5831 5671 5832
* 64 5820
* 5818 5820
+ 5834 5835
* 5675 5158
* 5822 5158
+ 5837 5838
= 5839 1
+ 5826 5835
+ 5828 5838
= 5842 5829
= 5838 1
+ 5654 5657
+ 5845 5658
+ 5679 5682
+ 5847 1
+ 5679 5715
= 5848 5849
spec 5780 5657 5781
spec 5850 5658 5851
* 5654 5820
* 17 5820
+ 5853 5854
* 5679 5158
* 112 5158
+ 5856 5857
= 5858 1
+ 5845 5854
+ 5847 5857
= 5861 5848
= 5857 1
+ 5012 5653
* 112 51
+ 5865 5678
= 5866 5733
spec 53 17 832
refl 5864
law 5869
subst 5867 5012 17 5868 5870
* 112 216
+ 5865 238
= 5872 5873
* 127 8
* 127 5
+ 5876 5522
= 5875 5877
all 5878
spec 74 17 832
spec 5879 51 5880
spec 5874 112 5881
subst 5863 5864 5658 5871 5882
refl 5860
law 5884
subst 5862 5854 5658 5883 5885
+ 1 5857
= 5858 5887
= 5856 1
* 5654 51
* 5654 112
+ 5890 5891
* 5679 51
* 5679 127
+ 5893 5894
= 5895 1
+ 5654 5891
+ 5679 5894
= 5898 5708
= 5894 1
* 5653 112
* 1 5901
* 5678 127
* 5 5903
= 5904 59
* 5678 1
* 112 5522
= 5906 5907
* 5876 1
* 127 59
= 5909 5910
all 5911
spec 86 17 832
spec 5912 112 5913
spec 5908 112 5914
refl 5902
law 5916
subst 5905 5901 5656 5915 5917
* 5679 1
* 5 5906
= 5919 5920
spec 85 5653 5519
spec 5921 112 5922
subst 5900 5902 5657 5918 5923
refl 5897
law 5925
subst 5899 5891 5657 5924 5926
+ 1 5894
= 5895 5928
spec 53 5654 832
refl 5892
law 5931
subst 5929 5890 5654 5930 5932
subst 5896 5897 5845 5927 5933
* 5679 216
+ 5893 5919
= 5935 5936
* 5775 8
* 5775 5
* 5775 1
+ 5939 5940
= 5938 5941
all 5942
spec 74 5654 832
spec 5943 51 5944
spec 5937 112 5945
subst 5889 5892 5845 5934 5946
refl 5855
law 5948
subst 5888 5853 5845 5947 5949
subst 5859 5860 5846 5886 5950
* 5822 1
+ 5919 238
= 5952 5953
* 5776 1
+ 5940 59
= 5955 5956
all 5957
spec 80 5654 832
spec 5958 17 5959
spec 5954 5820 5960
subst 5844 5855 5846 5951 5961
subst 5844 5846 5671 5852 5962
refl 5841
law 5964
subst 5843 5835 5671 5963 5965
+ 1 5838
= 5839 5967
= 5837 1
* 64 51
* 64 112
+ 5970 5971
* 5675 51
* 5675 127
+ 5973 5974
= 5975 1
+ 64 5971
+ 5675 5974
= 5978 5694
* 5675 1
* 5 70
= 5980 5981
spec 85 5 5519
spec 5982 112 5983
refl 5977
law 5985
subst 5979 5971 5652 5984 5986
+ 1 5974
= 5975 5988
spec 53 64 832
refl 5972
law 5991
subst 5989 5970 64 5990 5992
subst 5976 5977 5826 5987 5993
* 5675 216
+ 5973 5980
= 5995 5996
* 5653 8
* 5653 5
* 5653 1
+ 5999 6000
= 5998 6001
all 6002
spec 74 64 832
spec 6003 51 6004
spec 5997 112 6005
subst 5969 5972 5826 5994 6006
refl 5836
law 6008
subst 5968 5834 5826 6007 6009
subst 5840 5841 5827 5966 6010
* 5823 1
+ 5980 5952
= 6012 6013
* 5727 1
+ 6000 59
= 6015 6016
all 6017
spec 80 64 832
spec 6018 5818 6019
spec 6014 5820 6020
subst 5825 5836 5827 6011 6021
subst 5825 5827 5673 5833 6022
* 5819 283
* 5823 561
= 6025 6012
= 561 1
+ 112 51
spec 5415 51 5416
= 1 5190
= 5190 1
+ 112 0
s 6032
= 5197 193
add0 112
law 6035
refl 6033
law 6037
subst 6034 6032 112 6036 6038
addS 112 0
law 6040
subst 6031 6033 283 6039 6041
refl 6028
law 6043
subst 6030 6028 283 6042 6044
subst 6027 6028 5820 6029 6045
refl 6024
law 6047
subst 6026 283 5820 6046 6048
* 1 561
= 5666 6050
= 5665 1
+ 64 5654
+ 6053 17
+ 5675 5679
+ 6055 1
+ 5675 5708
= 6056 6057
spec 5811 5654 5812
spec 6058 17 6059
= 5665 2634
= 5664 1
* 1 5718
* 5 25
+ 5675 59
= 6064 6065
spec 73 5 5063
spec 6066 5653 6067
= 5664 59
= 5647 1
= 5647 42
= 5522 5514
spec 66 112 832
spec 6072 17 6073
refl 445
law 6075
subst 6071 348 5653 6074 6076
subst 6070 5727 5718 5736 6077
refl 448
law 6079
subst 6069 445 5718 6078 6080
subst 6062 6063 6053 6068 6081
refl 449
law 6083
subst 6061 448 6053 6082 6084
subst 6052 6054 5819 6060 6085
refl 450
law 6087
subst 6051 449 5819 6086 6088
subst 5817 6024 5821 6049 6089
subst 5817 5821 5673 6023 6090
refl 451
law 6092
subst 5816 450 5673 6091 6093
subst 5669 5674 5663 5815 6094
subst 5668 451 5663 6095 6093
+ 5657 5718
+ 5654 6097
+ 5652 6098
+ 64 6099
+ 17 6100
+ 17 5678
+ 5682 6102
+ 5679 6103
+ 5677 6104
+ 5675 6105
+ 112 6106
= 6107 1
+ 17 6099
+ 64 6109
+ 112 6105
+ 5675 6111
= 6112 5694
= 6111 1
+ 17 6098
+ 5652 6115
+ 112 6104
+ 5677 6117
= 6118 5701
= 6117 1
+ 17 6097
+ 5654 6121
+ 112 6103
+ 5679 6123
= 6124 5708
= 6123 1
+ 5657 5719
+ 112 6102
+ 5682 6128
= 6129 5715
refl 6127
law 6131
subst 6130 5719 5659 5726 6132
+ 112 5715
+ 5682 113
= 6134 6135
spec 5723 5657 5724
spec 6136 5718 6137
subst 6126 6127 5660 6133 6138
refl 6122
law 6140
subst 6125 6121 5660 6139 6141
+ 112 5708
+ 5679 113
= 6143 6144
spec 5723 5654 5724
spec 6145 6097 6146
subst 6120 6122 5661 6142 6147
refl 6116
law 6149
subst 6119 6115 5661 6148 6150
+ 112 5701
+ 5677 113
= 6152 6153
spec 5723 5652 5724
spec 6154 6098 6155
subst 6114 6116 5662 6151 6156
refl 6110
law 6158
subst 6113 6109 5662 6157 6159
+ 112 5694
+ 5675 113
= 6161 6162
spec 5723 64 5724
spec 6163 6099 6164
subst 6108 6110 5663 6160 6165
= 5649 113
= 5648 1
* 1 112
+ 1 6169
+ 51 6170
* 6171 5718
* 5 127
+ 5 6173
+ 51 6174
* 6175 6102
= 6176 1
+ 5652 5845
+ 64 6178
+ 5718 6179
+ 5677 5847
+ 5675 6181
+ 6102 6182
= 6183 1
+ 5657 5653
+ 5654 6185
+ 5652 6186
+ 64 6187
+ 5 6188
+ 5682 5678
+ 5679 6190
+ 5677 6191
+ 5675 6192
+ 17 6193
= 6194 1
+ 5 6187
+ 64 6196
+ 17 6192
+ 5675 6198
= 6199 5694
= 6198 1
+ 5 6186
+ 5652 6202
+ 17 6191
+ 5677 6204
= 6205 5701
= 6204 1
+ 5 6185
+ 5654 6208
+ 17 6190
+ 5679 6210
= 6211 5708
+ 17 5715
+ 5682 25
= 6213 6214
spec 5268 5657 5269
spec 6215 5653 6216
refl 6209
law 6218
subst 6212 6208 6097 6217 6219
+ 17 5708
+ 5679 25
= 6221 6222
spec 5268 5654 5269
spec 6223 6185 6224
subst 6207 6209 6098 6220 6225
refl 6203
law 6227
subst 6206 6202 6098 6226 6228
+ 17 5701
+ 5677 25
= 6230 6231
spec 5268 5652 5269
spec 6232 6186 6233
subst 6201 6203 6099 6229 6234
refl 6197
law 6236
subst 6200 6196 6099 6235 6237
+ 17 5694
+ 5675 25
= 6239 6240
spec 5268 64 5269
spec 6241 6187 6242
subst 6195 6197 6100 6238 6243
+ 5653 6179
+ 5 6245
+ 5678 6182
+ 17 6247
= 6248 25
= 6247 1
+ 5653 6178
+ 64 6251
+ 5678 6181
+ 5675 6253
= 6254 5694
= 6253 1
+ 5653 5845
+ 5652 6257
+ 5678 5847
+ 5677 6259
= 6260 5701
= 6259 1
+ 5653 5657
+ 5654 6263
+ 5678 5682
+ 5679 6265
= 6266 5708
spec 5734 5657 5735
refl 6264
law 6269
subst 6267 6263 6185 6268 6270
+ 5678 5708
+ 5679 5732
= 6272 6273
+ 4837 8
+ 4837 1
+ 5 6276
= 6275 6277
all 6278
spec 34 5653 832
spec 6279 5654 6280
spec 6274 5657 6281
subst 6262 6264 6186 6271 6282
refl 6258
law 6284
subst 6261 6257 6186 6283 6285
+ 5678 5701
+ 5677 5732
= 6287 6288
spec 6279 5652 6280
spec 6289 5845 6290
subst 6256 6258 6187 6286 6291
refl 6252
law 6293
subst 6255 6251 6187 6292 6294
+ 5678 5694
+ 5675 5732
= 6296 6297
spec 6279 64 6280
spec 6298 6178 6299
subst 6250 6252 6188 6295 6300
refl 6246
law 6302
subst 6249 6245 6188 6301 6303
+ 6102 1
+ 17 5732
= 6305 6306
spec 4915 5653 4916
spec 6307 6179 6308
subst 6184 6246 6189 6304 6309
subst 6184 6189 6100 6244 6310
* 51 5718
* 6170 5718
+ 6312 6313
* 51 6102
* 6174 6102
+ 6315 6316
= 6317 1
+ 5718 6313
+ 6102 6316
= 6320 6305
= 6316 1
+ 5652 5657
+ 6053 6323
+ 5677 5682
+ 6055 6325
= 6326 1
+ 5654 6323
+ 64 6328
+ 5679 6325
+ 5675 6330
= 6331 5694
+ 5679 5701
+ 5677 5708
= 6333 6334
+ 5775 1
+ 5 6336
= 5778 6337
all 6338
spec 34 5654 832
spec 6339 5652 6340
spec 6335 5657 6341
refl 6329
law 6343
subst 6332 6328 6178 6342 6344
spec 6058 6323 6059
subst 6327 6329 6179 6345 6346
* 6169 5718
+ 6063 6348
* 5 6102
* 6173 6102
+ 6350 6351
= 6352 1
+ 6053 6348
+ 6055 6351
= 6355 6056
= 6351 1
* 6169 5
* 6169 5653
+ 6358 6359
* 6173 17
* 6173 5678
+ 6361 6362
= 6363 1
+ 5652 6359
+ 5677 6362
= 6366 5701
= 6362 1
* 112 5653
* 1 6369
* 127 5678
* 5 6371
= 6372 59
= 6371 1
* 348 112
* 5646 127
= 6376 5514
refl 6375
law 6378
subst 6377 348 5653 6074 6379
= 1 6376
* 5646 1
* 127 238
= 6382 6383
all 5536
spec 86 112 832
spec 6385 17 6386
spec 6384 112 6387
subst 6381 6375 6369 6388 6379
subst 6374 6375 5901 6380 6389
subst 6374 5901 5656 5915 6390
refl 6370
law 6392
subst 6373 6369 5656 6391 6393
* 6173 1
* 5 5522
= 6395 6396
spec 85 112 5519
spec 6397 5653 6398
subst 6368 6370 5657 6394 6399
refl 6365
law 6401
subst 6367 6359 5657 6400 6402
+ 1 6362
= 6363 6404
= 6361 1
* 1 148
* 5 146
= 6408 59
spec 6072 5 6073
refl 6407
law 6411
subst 6409 148 5651 6410 6412
spec 6397 5 6398
subst 6406 6407 5652 6413 6414
refl 6360
law 6416
subst 6405 6358 5652 6415 6417
subst 6364 6365 6323 6403 6418
* 6173 25
+ 6361 6395
= 6420 6421
* 17 364
* 6423 8
* 6423 5
* 6423 1
+ 6425 6426
= 6424 6427
all 6428
spec 74 6169 832
spec 6429 5 6430
spec 6422 5653 6431
subst 6357 6360 6323 6419 6432
refl 6354
law 6434
subst 6356 6348 6323 6433 6435
+ 1 6351
= 6352 6437
refl 6349
law 6439
subst 6438 6063 6053 6068 6440
subst 6353 6354 6324 6436 6441
* 6174 1
+ 59 6395
= 6443 6444
spec 79 6169 5089
spec 6445 5718 6446
subst 6322 6349 6324 6442 6447
subst 6322 6324 6179 6347 6448
refl 6319
law 6450
subst 6321 6313 6179 6449 6451
+ 1 6316
= 6317 6453
= 6315 1
* 51 5653
+ 758 6456
* 51 5678
+ 1231 6458
= 6459 1
+ 5 6456
+ 17 6458
= 6462 25
spec 56 5653 832
refl 6461
law 6465
subst 6463 6456 5653 6464 6466
+ 1 6458
= 6459 6468
spec 56 5 832
refl 6457
law 6471
subst 6469 758 5 6470 6472
subst 6460 6461 5718 6467 6473
* 51 25
+ 1231 55
= 6475 6476
* 51 8
+ 758 55
= 6478 6479
all 6480
spec 74 51 832
spec 6481 5 6482
spec 6477 5653 6483
subst 6455 6457 5718 6474 6484
refl 6314
law 6486
subst 6454 6312 5718 6485 6487
subst 6318 6319 6180 6452 6488
* 6175 1
+ 55 6443
= 6490 6491
spec 5181 6170 5182
spec 6492 5718 6493
subst 6177 6314 6180 6489 6494
subst 6177 6180 6100 6311 6495
* 6171 445
* 6175 5647
= 6498 6490
refl 6497
law 6500
subst 6499 445 5718 6078 6501
* 1 5647
= 5648 6503
= 666 1
+ 6170 51
+ 6174 51
= 6507 1
+ 51 6169
+ 1 6509
+ 5 216
+ 51 8
= 6511 6512
spec 34 1 832
spec 33 51 6514
spec 6513 6169 6515
+ 6169 51
+ 1 6517
+ 6173 51
+ 5 6519
= 6520 8
+ 6173 1
+ 1 6173
= 6522 6523
spec 15 6169 832
spec 6524 51 6525
refl 6518
law 6527
subst 6521 6517 6509 6526 6528
+ 6174 1
+ 5 6522
= 6530 6531
spec 22 6169 4958
spec 6532 51 6533
subst 6508 6518 6510 6529 6534
subst 6508 6510 6171 6516 6535
s 6170
= 1 6507
+ 6170 0
s 6539
+ 6174 0
s 6541
= 6542 193
add0 6170
law 6544
refl 6540
law 6546
subst 6543 6539 6170 6545 6547
addS 6170 0
law 6549
subst 6508 6540 6537 6548 6550
refl 6506
law 6552
subst 6538 6506 6537 6551 6553
= 666 193
= 568 1
* 5820 1
* 5158 5
= 6558 1
+ 55 238
+ 758 5876
= 6561 1
+ 1 238
+ 5 5876
= 6564 8
spec 6072 1 6073
refl 6563
law 6567
subst 6565 238 6169 6566 6568
+ 1 5876
= 6561 6570
refl 6560
law 6572
subst 6571 55 1 5581 6573
subst 6562 6563 6170 6569 6574
* 5158 1
+ 55 5522
= 6576 6577
spec 5181 112 5182
spec 6578 1 6579
subst 6559 6560 6170 6575 6580
= 568 64
refl 288
law 6583
subst 6582 283 5820 6046 6584
subst 6556 6557 6170 6581 6585
refl 444
law 6587
subst 6555 288 6170 6586 6588
subst 6505 6537 6506 6554 6589
subst 6505 6506 6171 6536 6590
refl 446
law 6592
subst 6504 444 6171 6591 6593
subst 6168 6497 6172 6502 6594
subst 6168 6172 6100 6496 6595
refl 447
law 6597
subst 6167 446 6100 6596 6598
subst 5650 6101 5663 6166 6599
subst 5650 5663 451 6096 6600
gen 6601
gen 6602
gen 6603
gen 6604
mp 456 5645 6605
intro 6606
imp 423 4354
all 6608
imp 6609 89
all 6610
imp 6611 89
imp 204 6612
all 6613
spec 6613 1 832
spec 92 1 832
mp 92 6615 6616
intro 6617
imp 287 4354
all 6619
imp 6620 89
all 6621
imp 6622 89
imp 379 6623
imp 6613 6624
all 6625
= 7 0
imp 6627 89
all 6628
imp 6629 89
imp 6630 434
all 6631
imp 6632 89
all 6633
imp 6634 89
imp 97 6635
ind 6613
* 6 112
s 6638
* 6639 1
* 303 0
s 6641
= 6640 6642
imp 6643 89
all 6644
imp 6645 89
imp 6630 6646
all 6647
spec 6633 0 832
spec 181 1 832
imp 97 186
imp 2869 6651
= 665 17
imp 6653 89
all 6654
imp 6655 89
imp 108 1326
imp 6656 6657
all 6658
spec 125 193 832
spec 6659 0 6660
spec 6652 1 6661
mp 6630 6662 832
spec 97 1 832
mp 97 6663 6664
mp 180 6650 6665
intro 6666
dne 6667
intro 6668
gen 6669
mp 6648 6649 6670
intro 6671
intro 6672
mp 6636 6637 6673
spec 3527 5 3528
mp 102 6675 3530
mp 379 6676 832
mp 204 832 6677
= 7 561
imp 6679 89
all 6680
imp 6681 89
* 3007 17
s 6683
= 4364 6684
imp 6685 89
all 6686
imp 6687 89
imp 6682 6688
all 6689
imp 6690 89
all 6691
imp 6692 89
* 384 5
= 6694 4576
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
all 6699
= 113 112
imp 6701 89
all 6702
imp 6703 89
* 514 5
= 6705 4587
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 4345 6712
imp 4515 6713
imp 3005 6714
imp 2998 6715
imp 2518 1115
imp 229 6717
all 6718
* 685 5
s 4612
= 6720 6721
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 379 6728
imp 3132 6729
imp 6719 6730
imp 3051 6731
all 6732
= 216 519
imp 6734 89
all 6735
imp 6736 89
imp 363 776
imp 229 6738
all 6739
* 718 5
* 2180 1
s 6742
= 6741 6743
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 379 6750
imp 375 6751
imp 6740 6752
imp 6737 6753
all 6754
all 6755
spec 400 112 832
spec 6756 17 6757
spec 6733 17 6758
spec 6716 5 6759
mp 359 6760 832
mp 371 6761 832
spec 92 17 832
mp 6704 6762 6763
mp 740 6764 832
= 7 563
imp 6766 89
all 6767
imp 6768 89
* 4717 17
s 6770
= 4749 6771
imp 6772 89
all 6773
imp 6774 89
imp 6769 6775
all 6776
imp 6777 89
all 6778
imp 6779 89
= 7 905
imp 6781 89
all 6782
imp 6783 89
* 3276 1
* 3307 17
s 6786
= 6785 6787
imp 6788 89
all 6789
imp 6790 89
imp 6784 6791
all 6792
imp 6793 89
all 6794
imp 6795 89
* 127 6771
+ 6797 17
* 4717 6798
s 6799
= 4749 6800
imp 6801 89
all 6802
imp 6803 89
imp 6769 6804
all 6805
* 17 4576
+ 6807 1
spec 6794 6808 832
* 718 1
= 6810 5
imp 6811 89
all 6812
imp 6813 89
s 4827
* 4413 6815
* 112 6815
+ 6817 5
* 3007 6818
s 6819
= 1 6800
* 4717 1
s 6822
* 127 6823
+ 6824 1
* 4717 6825
s 6826
* 4719 6823
= 6827 6828
* 3307 1
s 6830
* 5 6831
+ 6832 1
* 3307 6833
s 6834
* 3307 5
s 6836
* 6837 6831
= 6835 6838
all 6839
spec 411 3007 832
spec 6840 112 6841
spec 6829 5 6842
refl 6820
law 6844
subst 6821 6820 6816 6843 6845
= 1 127
imp 6847 89
* 4719 6771
= 4749 6849
imp 6850 89
all 6851
imp 6852 89
* 3307 364
s 6854
= 6810 6855
imp 6856 89
all 6857
imp 6858 89
* 6855 5
= 6810 6860
imp 6861 89
all 6862
imp 6863 89
imp 6859 6864
= 4669 17
imp 6866 89
all 6867
imp 6868 89
= 4669 69
imp 6870 89
all 6871
imp 6872 89
imp 6869 6873
all 6874
* 193 512
s 6876
spec 249 6877 832
spec 6875 4413 6878
spec 6865 6815 6879
= 7 364
imp 6881 89
all 6882
imp 6883 89
= 6785 6855
imp 6885 89
all 6886
imp 6887 89
imp 4746 6888
spec 6889 1 832
spec 209 127 4297
spec 252 1 832
spec 251 127 6892
mp 6769 6893 832
mp 2351 6891 6894
mp 6848 6895 832
mp 6884 6890 6896
mp 4753 6880 6897
mp 6853 832 6898
intro 6899
* 3307 112
s 6901
* 6855 6902
= 6785 6903
imp 6904 89
all 6905
imp 6906 89
subst 3763 1 127 832 3886
* 905 690
s 6909
* 6910 1
= 6911 5
imp 6912 89
all 6913
imp 6914 89
* 6815 4413
= 1 6849
* 4719 1
* 1 4719
= 6918 6919
spec 66 4413 832
spec 6920 6815 6921
refl 6816
law 6923
subst 6917 6816 6916 6922 6924
* 2150 1
= 6926 6771
imp 6927 89
all 6928
imp 6929 89
= 6911 6902
imp 6931 89
all 6932
imp 6933 89
* 6902 5
= 6911 6935
imp 6936 89
all 6937
imp 6938 89
imp 6934 6939
* 833 723
s 6941
* 6942 1
= 6943 17
imp 6944 89
all 6945
imp 6946 89
= 6943 69
imp 6948 89
all 6949
imp 6950 89
imp 6947 6951
all 6952
spec 249 2121 832
spec 6953 6815 6954
spec 6940 4413 6955
* 2121 17
= 6957 6815
spec 6928 17 832
mp 6958 6959 832
intro 6960
mp 6930 6956 6961
subst 6915 6916 6816 6925 6962
subst 6907 127 1 6908 6963
mp 6853 832 6964
intro 6965
mp 6848 6900 6966
intro 6967
dne 6968
subst 6814 6816 6820 6846 6969
intro 6970
gen 6971
mp 6806 6809 6972
intro 6973
mp 6796 832 6974
intro 6975
gen 6976
mp 6697 832 6977
intro 6978
dne 6979
mp 6780 832 6980
intro 6981
gen 6982
mp 6700 6765 6983
intro 6984
dne 6985
mp 6693 832 6986
intro 6987
gen 6988
mp 6611 6678 6989
intro 6990
dne 6991
intro 6992
intro 6993
gen 6994
mp 6626 6674 6995
mp 6614 6618 6996
intro 6997
intro 6998
gen 6999
gen 7000
mp 443 6607 7001
intro 7002
s 148
* 17 7004
+ 7005 5
* 112 7006
s 7007
= 7008 1
* 17 17
* 5 7010
* 1 7011
* 1 17
+ 7013 5675
+ 7012 7014
+ 51 7015
s 348
* 7017 7004
= 1 7018
= 7018 1
+ 51 5675
+ 51 7013
* 7021 7022
+ 51 5653
+ 51 5651
* 7024 7025
= 7026 1
+ 7012 5675
+ 7022 7028
* 5 5656
+ 7030 5653
+ 7025 7031
= 7032 1
+ 7013 7028
+ 51 7034
+ 5651 7031
+ 51 7036
= 7037 216
+ 7030 1
+ 5651 7039
+ 5651 1
+ 7030 7041
= 7040 7042
+ 5676 8
+ 5676 1
+ 5 7045
= 7044 7046
all 7047
spec 34 7013 832
spec 7048 7012 7049
spec 7043 5675 7050
refl 7035
law 7052
subst 7038 7034 7015 7051 7053
+ 7025 1
+ 51 7041
= 7055 7056
+ 5177 1
= 7058 6512
all 7059
spec 23 51 832
spec 7060 7013 7061
spec 7057 7028 7062
subst 7033 7035 7016 7054 7063
* 51 7022
* 5675 7022
+ 7065 7066
* 51 7025
* 5653 7025
+ 7068 7069
= 7070 1
+ 7022 7066
+ 7025 7069
= 7073 7055
= 7069 1
+ 5675 7012
+ 5653 1
+ 1 5653
= 7077 7078
spec 15 5675 832
spec 7079 7012 7080
* 5675 7013
+ 5973 7082
* 5653 51
* 5653 5651
+ 7084 7085
= 7086 1
+ 5675 7082
+ 5653 7085
= 7089 7077
= 7085 1
* 1 7010
* 5 7092
* 5 5655
* 17 7094
= 7095 1
* 64 7010
spec 5982 7010 5983
* 59 7010
* 69 5655
* 1 5655
= 7100 7101
= 70 7013
spec 66 5 832
spec 7103 1 7104
refl 7099
law 7106
subst 7102 59 64 7105 7107
= 1 7100
* 148 1
* 112 59
= 7110 7111
all 7112
spec 86 5 832
spec 7113 1 7114
spec 84 7010 7115
subst 7109 7099 7093 7116 7107
subst 7096 7099 7097 7108 7117
subst 7096 7097 7012 7098 7118
* 17 7013
* 5 7120
* 112 5651
* 17 7122
= 7123 70
= 7122 1
* 7013 17
* 5651 1
* 5 238
= 7127 7128
spec 85 17 5519
spec 7129 17 7130
* 70 17
* 148 112
= 7133 6169
= 238 6169
spec 66 17 832
spec 7135 1 7136
refl 7132
law 7138
subst 7134 70 7013 7137 7139
= 1 7133
spec 5912 1 5913
spec 7112 17 7142
subst 7141 7132 7120 7143 7139
subst 7125 7132 7126 7140 7144
subst 7125 7126 7092 7131 7145
refl 7121
law 7147
subst 7124 7120 7092 7146 7148
* 17 238
= 6000 7150
spec 7113 17 7114
spec 7151 7013 7152
subst 7091 7121 7093 7149 7153
subst 7091 7093 7012 7119 7154
refl 7088
law 7156
subst 7090 7082 7012 7155 7157
+ 1 7085
= 7086 7159
spec 53 5675 832
refl 7083
law 7162
subst 7160 5973 5675 7161 7163
subst 7087 7088 7076 7158 7164
* 5653 216
+ 7084 6000
= 7166 7167
* 5678 8
* 5678 5
+ 7170 5906
= 7169 7171
all 7172
spec 74 5675 832
spec 7173 51 7174
spec 7168 7013 7175
subst 7075 7083 7076 7165 7176
subst 7075 7076 7028 7081 7177
refl 7072
law 7179
subst 7074 7066 7028 7178 7180
+ 1 7069
= 7070 7182
= 7068 1
* 51 51
* 51 7013
+ 7185 7186
* 51 5651
+ 7185 7188
= 7189 1
+ 51 7186
+ 51 7188
= 7192 216
spec 56 7013 832
refl 7191
law 7195
subst 7193 7186 7013 7194 7196
+ 1 7188
= 7189 7198
spec 56 51 832
refl 7187
law 7201
subst 7199 7185 51 7200 7202
subst 7190 7191 7022 7197 7203
* 51 216
+ 7185 55
= 7205 7206
spec 6481 51 6482
spec 7207 7013 7208
subst 7184 7187 7022 7204 7209
refl 7067
law 7211
subst 7183 7065 7022 7210 7212
subst 7071 7072 7029 7181 7213
* 7024 1
+ 55 6000
= 7215 7216
spec 5181 5675 5182
spec 7217 7022 7218
subst 7027 7067 7029 7214 7219
subst 7027 7029 7016 7064 7220
* 7021 402
* 7024 7004
= 7223 7215
= 7004 1
+ 7013 51
+ 1 5651
= 7041 7227
spec 15 7013 832
spec 7228 51 7229
s 7013
+ 5651 51
= 1 7232
= 7232 1
+ 7013 0
s 7235
+ 5651 0
s 7237
= 7238 193
add0 7013
law 7240
refl 7236
law 7242
subst 7239 7235 7013 7241 7243
addS 7013 0
law 7245
subst 7234 7236 7231 7244 7246
refl 7226
law 7248
subst 7233 7226 7231 7247 7249
= 7004 193
refl 402
law 7252
subst 7251 70 7013 7137 7253
subst 7225 7231 7226 7250 7254
subst 7225 7226 7022 7230 7255
refl 7222
law 7257
subst 7224 402 7022 7256 7258
* 1 7004
= 7018 7260
= 7017 1
+ 5675 51
spec 7079 51 7080
s 5675
+ 5653 51
= 1 7266
= 7266 1
+ 5675 0
s 7269
+ 5653 0
s 7271
= 7272 193
add0 5675
law 7274
refl 7270
law 7276
subst 7273 7269 5675 7275 7277
addS 5675 0
law 7279
subst 7268 7270 7265 7278 7280
refl 7263
law 7282
subst 7267 7263 7265 7281 7283
= 7017 193
spec 7135 5 7136
refl 407
law 7287
subst 7285 69 5675 7286 7288
subst 7262 7265 7263 7284 7289
subst 7262 7263 7021 7264 7290
refl 408
law 7292
subst 7261 407 7021 7291 7293
subst 7020 7222 7023 7259 7294
subst 7020 7023 7016 7221 7295
subst 7019 408 7016 7296 7293
+ 7015 51
+ 5651 5653
+ 7030 7299
+ 7300 51
= 7301 1
+ 51 7014
+ 7012 7303
+ 7030 216
+ 51 7039
= 7305 7306
* 17 5681
+ 7308 8
+ 7308 1
+ 5 7310
= 7309 7311
all 7312
spec 34 7012 832
spec 7313 51 7314
spec 7307 7014 7315
+ 7014 51
+ 7012 7317
+ 7299 51
+ 7030 7319
= 7320 7039
= 7319 1
+ 7013 7021
+ 5651 216
= 7324 7056
spec 7048 51 7049
spec 7325 5675 7326
+ 7013 7263
+ 5651 7266
= 7329 7041
refl 7328
law 7331
subst 7330 7263 7021 7264 7332
+ 7299 1
+ 5651 7077
= 7334 7335
+ 5676 5
+ 7337 1
= 7338 7044
all 7339
spec 23 7013 832
spec 7340 5675 7341
spec 7336 51 7342
subst 7322 7328 7323 7333 7343
subst 7322 7323 7303 7327 7344
refl 7318
law 7346
subst 7321 7317 7303 7345 7347
+ 7300 1
+ 7030 7334
= 7349 7350
+ 7308 5
+ 7352 1
= 7353 7309
all 7354
spec 23 7012 832
spec 7355 7014 7356
spec 7351 51 7357
subst 7302 7318 7304 7348 7358
subst 7302 7304 7016 7316 7359
s 7015
= 1 7301
+ 7015 0
s 7363
+ 7300 0
s 7365
= 7366 193
add0 7015
law 7368
refl 7364
law 7370
subst 7367 7363 7015 7369 7371
addS 7015 0
law 7373
subst 7302 7364 7361 7372 7374
refl 7298
law 7376
subst 7362 7298 7361 7375 7377
= 7008 193
= 7007 1
* 1 5675
+ 7381 5
+ 1 7382
* 17 7383
* 5 5653
+ 7385 17
+ 5 7386
* 112 7387
= 7388 1
* 17 7382
+ 70 7390
* 112 7386
+ 148 7392
= 7393 1
+ 7013 7390
+ 5651 7392
= 7396 7041
= 7392 1
* 17 7381
+ 7399 69
* 112 7385
+ 7401 348
= 7402 1
+ 7012 69
+ 7030 348
= 7405 7039
refl 7404
law 7407
subst 7406 69 5675 7286 7408
+ 1 348
= 7402 7410
= 7401 1
* 17 5675
* 1 7413
* 5 6369
= 7415 59
= 6369 1
* 5675 17
spec 7151 17 7152
* 69 17
= 6375 6169
refl 7420
law 7422
subst 7421 69 5675 7286 7423
= 1 6375
* 348 1
* 112 70
= 7426 7427
spec 5912 5 5913
spec 7428 17 7429
subst 7425 7420 7413 7430 7423
subst 7417 7420 7418 7424 7431
subst 7417 7418 7011 7419 7432
refl 7414
law 7434
subst 7416 7413 7011 7433 7435
* 7013 5675
spec 7129 5675 7130
* 70 5675
* 148 5653
= 7440 5654
refl 7439
law 7442
subst 7441 70 7013 7137 7443
= 1 7440
spec 7112 5675 7142
subst 7445 7439 7399 7446 7443
subst 7412 7439 7437 7444 7447
subst 7412 7437 7414 7438 7448
subst 7412 7414 7012 7436 7449
refl 7400
law 7451
subst 7411 7399 7012 7450 7452
subst 7403 7404 7028 7409 7453
+ 7385 1
* 112 7455
+ 7401 238
= 7456 7457
spec 5879 7381 5880
spec 7458 5 7459
subst 7398 7400 7028 7454 7460
refl 7395
law 7462
subst 7397 7390 7028 7461 7463
+ 1 7392
= 7393 7465
refl 7391
law 7467
subst 7466 70 7013 7137 7468
subst 7394 7395 7034 7464 7469
spec 5879 1 5880
spec 5025 7382 7471
subst 7389 7391 7034 7470 7472
subst 7389 7034 7015 7051 7473
= 7007 238
= 7006 1
+ 7382 1
+ 7386 5
= 7478 1
+ 7381 13
+ 7385 8
+ 5 7455
= 7481 7482
* 17 5678
+ 7484 8
+ 7484 1
+ 5 7486
= 7485 7487
all 7488
spec 34 7381 832
spec 7489 1 7490
spec 7483 5 7491
+ 7381 8
+ 7385 18
= 7494 7455
refl 7493
law 7496
subst 7495 8 13 5226 7497
+ 7386 1
+ 7385 25
= 7499 7500
+ 7484 5
+ 7502 1
= 7503 7485
all 7504
spec 23 7381 832
spec 7505 5 7506
spec 7501 1 7507
subst 7479 7493 7480 7498 7508
subst 7479 7480 7383 7492 7509
= 7006 13
= 7005 1
* 5 7022
* 17 7025
= 7514 1
+ 5 7381
spec 4323 7381 4324
* 5 7013
+ 5009 7518
* 17 5651
+ 5012 7520
= 7521 1
+ 5 7518
+ 17 7520
= 7524 25
= 7520 1
* 64 17
spec 5982 17 5983
* 59 17
* 69 112
= 7530 6169
refl 7529
law 7532
subst 7531 59 64 7105 7533
= 1 7530
spec 84 17 7115
subst 7535 7529 7518 7536 7533
subst 7526 7529 7527 7534 7537
subst 7526 7527 7381 7528 7538
refl 7523
law 7540
subst 7525 7518 7381 7539 7541
+ 1 7520
= 7521 7543
refl 7519
law 7545
subst 7544 5009 5 5035 7546
subst 7522 7523 7516 7542 7547
spec 5042 7013 5043
subst 7515 7519 7516 7548 7549
subst 7515 7516 7382 7517 7550
= 7005 70
refl 403
law 7553
subst 7552 402 7022 7256 7554
subst 7512 7513 7382 7551 7555
refl 404
law 7557
subst 7511 403 7382 7556 7558
subst 7476 7477 7383 7510 7559
refl 405
law 7561
subst 7475 404 7383 7560 7562
subst 7380 7384 7015 7474 7563
refl 406
law 7565
subst 7379 405 7015 7564 7566
subst 7009 7361 7298 7378 7567
subst 7009 7298 7016 7360 7568
subst 7009 7016 408 7297 7569
gen 7570
gen 7571
gen 7572
mp 412 7003 7573
intro 7574
* 1357 5
* 2121 1
s 7577
= 7576 7578
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
= 58 364
imp 7586 89
all 7587
spec 3004 193 832
spec 220 1 832
mp 220 7589 7590
= 113 127
imp 7592 89
all 7593
imp 7594 89
imp 635 186
imp 2831 7596
spec 6659 17 6660
spec 7597 112 7598
+ 193 5
= 7600 17
spec 421 5 832
+ 6 17
= 7603 1
+ 51 13
+ 168 5
= 1 7606
= 7606 1
+ 51 17
+ 7609 5
= 7610 1
+ 51 18
= 7612 216
refl 6512
law 7614
subst 7613 8 13 5226 7615
+ 7609 1
+ 51 25
= 7617 7618
spec 7060 5 7061
spec 7619 1 7620
subst 7611 6512 7605 7616 7621
= 7606 13
= 168 1
+ 5 51
spec 4323 51 4324
+ 17 51
= 1 7627
= 7627 1
+ 5 0
s 7630
+ 17 0
s 7632
= 7633 193
add0 5
law 7635
refl 7631
law 7637
subst 7634 7630 5 7636 7638
addS 5 0
law 7640
subst 7629 7631 6 7639 7641
refl 7625
law 7643
subst 7628 7625 6 7642 7644
subst 7624 7625 5177 7626 7645
refl 7
law 7647
subst 7623 6 5177 7646 7648
subst 7608 7058 7605 7622 7649
subst 7607 7 7605 7650 7648
+ 216 5
spec 7060 1 7061
spec 7059 5 7653
= 7603 42
= 6 1
+ 1 51
spec 15 1 832
spec 14 51 7658
= 1 7625
= 7625 1
+ 1 0
s 7662
= 7631 193
add0 1
law 7665
refl 7663
law 7667
subst 7664 7662 1 7666 7668
addS 1 0
law 7670
subst 7661 7663 193 7669 7671
refl 7657
law 7673
subst 7660 7657 193 7672 7674
subst 7656 7657 216 7659 7675
refl 7600
law 7677
subst 7655 193 216 7676 7678
subst 7604 7652 7605 7654 7679
subst 7604 7605 7 7651 7680
subst 7604 7 17 832 7681
mp 7601 7602 7682
intro 7683
mp 423 7599 7684
mp 7595 7685 832
mp 4345 7591 7686
* 3154 5
s 6926
= 7688 7689
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
* 1357 1
* 1356 1356
* 1356 7698
s 7699
= 7697 7700
imp 7701 89
all 7702
= 216 1356
imp 7704 89
all 7705
imp 7706 89
spec 346 380 832
= 216 568
imp 7709 89
all 7710
imp 7711 89
imp 229 7712
imp 4523 7713
spec 236 168 832
spec 7714 364 7715
mp 4519 7716 4554
mp 3051 7717 832
mp 7707 7708 7718
* 563 690
s 7720
* 7721 5
s 6911
= 7722 7723
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
* 561 17
* 561 3153
* 7731 7732
+ 7733 5
* 3154 7734
= 7735 7689
imp 7736 89
all 7737
imp 7738 89
* 283 5
* 283 1356
* 7740 7741
+ 7742 1
spec 7728 7743 832
* 1357 7743
* 2121 7742
s 7746
= 7745 7747
spec 7737 7742 832
= 7735 1
* 1357 7742
+ 7751 7697
* 3154 7733
+ 7753 7688
= 7754 1
+ 7751 7700
* 3153 3153
* 3153 7757
s 7758
+ 7753 7759
= 7760 1
* 513 7742
s 7762
+ 7751 7763
* 2034 7733
s 7765
+ 7753 7766
= 7767 1
+ 1357 513
* 7769 7742
s 7770
+ 3154 2034
* 7772 7733
s 7773
* 1 7733
s 7775
= 7774 7776
= 1 2150
= 2150 1
+ 283 168
* 7780 512
s 7781
+ 561 283
* 7783 519
s 7784
= 7785 1
+ 1356 513
s 7787
= 1 7772
+ 3154 1
+ 3153 1
s 7791
= 7790 7792
spec 11 1356 832
spec 7793 513 7794
refl 7769
law 7796
subst 7789 7769 7788 7795 7797
= 7785 193
* 7783 1
+ 571 288
= 7800 7801
+ 563 5
* 7803 1
+ 3759 59
= 7804 7805
all 7806
spec 80 283 832
spec 7807 168 7808
spec 7802 512 7809
refl 7782
law 7811
subst 7799 7781 7787 7810 7812
subst 7786 7788 7769 7798 7813
* 1 519
s 7815
= 2150 7816
+ 283 17
s 7818
= 1 7783
addS 283 17
law 7821
refl 7780
law 7823
subst 7820 7780 7819 7822 7824
= 563 193
+ 561 112
= 1 7827
refl 7818
law 7829
subst 7828 7818 127 832 7830
refl 561
law 7832
subst 7826 127 7818 7831 7833
subst 5189 7819 7780 7825 7834
refl 2121
law 7836
subst 7817 561 7780 7835 7837
subst 7779 7782 7769 7814 7838
subst 7778 2121 7769 7839 7837
refl 7771
law 7841
subst 7777 7769 2121 7840 7842
+ 7751 7762
s 7844
+ 7753 7765
s 7846
= 7847 193
= 1 7773
* 7772 1
* 3154 1
* 2034 1
+ 7851 7852
= 7850 7853
+ 7721 5
* 7855 1
* 7721 1
+ 7857 59
= 7856 7858
all 7859
spec 80 1357 832
spec 7860 513 7861
spec 7854 7742 7862
refl 7770
law 7864
subst 7849 7770 7844 7863 7865
refl 7845
law 7867
subst 7848 7844 7770 7866 7868
addS 7751 7762
law 7870
subst 7768 7845 7771 7869 7871
subst 7768 7771 7747 7843 7872
+ 7753 193
= 7760 7874
= 1 7765
= 7765 1
* 168 7740
* 512 7741
* 7878 7879
* 519 7732
* 1 7881
= 7882 7758
* 283 7731
= 1 7884
= 7884 1
* 168 5
* 283 7887
* 283 17
* 561 7889
= 7890 571
refl 7888
law 7892
subst 7891 7887 512 832 7893
+ 7385 5651
+ 5675 7895
+ 5 7896
= 1 7890
= 7890 1
+ 5 5675
* 5820 7900
* 5158 5658
= 7902 1
+ 7900 7895
+ 5658 1
+ 17 7077
= 7905 7906
spec 4915 5675 4916
spec 7907 7895 7908
* 51 7900
* 112 7900
+ 7910 7911
* 51 5658
* 127 5658
+ 7913 7914
= 7915 1
+ 7900 7911
+ 5658 7914
= 7918 7905
= 7914 1
+ 5651 7385
+ 1 5676
= 7045 7922
spec 15 5651 832
spec 7923 7385 7924
* 112 5675
+ 148 7926
* 127 5653
+ 146 7928
= 7929 1
+ 5651 7926
+ 5676 7928
= 7932 7045
= 7928 1
* 5 348
* 17 5646
= 7936 70
refl 7935
law 7938
subst 7937 348 5653 6074 7939
* 5651 17
* 5676 1
* 17 5522
= 7942 7943
spec 7113 112 7114
spec 7944 17 7945
* 148 17
* 146 112
= 7948 6169
refl 7947
law 7950
subst 7949 148 5651 6410 7951
= 1 7948
* 146 1
* 127 70
= 7954 7955
spec 6385 5 6386
spec 7956 17 7957
subst 7953 7947 7926 7958 7951
subst 7934 7947 7941 7952 7959
subst 7934 7941 7935 7946 7960
subst 7934 7935 7385 7940 7961
refl 7931
law 7963
subst 7933 7926 7385 7962 7964
+ 1 7928
= 7929 7966
refl 7927
law 7968
subst 7967 148 5651 6410 7969
subst 7930 7931 7921 7965 7970
* 127 25
+ 146 5522
= 7972 7973
* 364 8
+ 5524 5174
= 7975 7976
all 7977
spec 74 112 832
spec 7978 5 7979
spec 7974 5675 7980
subst 7920 7927 7921 7971 7981
subst 7920 7921 7895 7925 7982
refl 7917
law 7984
subst 7919 7911 7895 7983 7985
+ 1 7914
= 7915 7987
= 7913 1
* 51 5675
+ 758 7990
+ 1231 6456
= 7992 1
+ 5 7990
+ 17 6456
= 7995 25
spec 56 5675 832
refl 7994
law 7998
subst 7996 7990 5675 7997 7999
+ 1 6456
= 7992 8001
refl 7991
law 8003
subst 8002 758 5 6470 8004
subst 7993 7994 7900 8000 8005
spec 6477 5675 6483
subst 7989 7991 7900 8006 8007
refl 7912
law 8009
subst 7988 7910 7900 8008 8010
subst 7916 7917 7904 7986 8011
spec 6578 7900 6579
subst 7903 7912 7904 8012 8013
subst 7903 7904 7897 7909 8014
* 5820 7887
* 5158 7889
= 8017 6576
= 7889 1
* 7609 5
* 5820 17
= 8021 1
+ 758 69
+ 1231 348
= 8024 1
+ 5 69
+ 17 348
= 8027 25
refl 8026
law 8029
subst 8028 69 5675 7286 8030
= 8024 7410
refl 8023
law 8033
subst 8032 758 5 6470 8034
subst 8025 8026 7900 8031 8035
= 6557 6560
spec 5181 17 5182
spec 8037 5 8038
subst 8022 8023 7900 8036 8039
= 7889 7013
= 283 1
spec 2635 51 2636
= 1 6028
= 6028 1
= 6033 193
add0 17
law 8047
refl 7633
law 8049
subst 8046 7632 17 8048 8050
addS 17 0
law 8052
subst 8045 7633 168 8051 8053
refl 7627
law 8055
subst 8044 7627 168 8054 8056
subst 8042 7627 7609 8043 8057
refl 7887
law 8059
subst 8041 168 7609 8058 8060
subst 8019 8020 7900 8040 8061
refl 8016
law 8063
subst 8018 7887 7900 8062 8064
* 1 7889
= 7890 8066
subst 8067 283 5820 6046 7893
subst 7899 8016 7901 8065 8068
subst 7899 7901 7897 8015 8069
subst 7898 7888 7897 8070 7893
+ 5 5651
* 7609 8072
+ 17 5676
* 5820 8074
= 8075 1
+ 5675 7385
+ 8072 8077
+ 5653 7484
+ 8074 8079
= 8080 1
+ 5651 8077
+ 5 8082
+ 5676 8079
+ 17 8084
= 8085 25
= 8084 1
+ 5675 7921
+ 5676 7484
+ 5653 8089
= 8090 7077
refl 8088
law 8092
subst 8091 7921 7895 7925 8093
+ 5676 7077
+ 5653 7045
= 8095 8096
+ 5791 8
+ 5791 1
+ 5 8099
= 8098 8100
all 8101
spec 34 5651 832
spec 8102 5675 8103
spec 8097 7385 8104
subst 8087 8088 7896 8094 8105
refl 8083
law 8107
subst 8086 8082 7896 8106 8108
+ 8074 1
+ 17 7045
= 8110 8111
spec 4915 5651 4916
spec 8112 8077 8113
subst 8081 8083 7897 8109 8114
* 51 8072
* 17 8072
+ 8116 8117
* 51 8074
* 112 8074
+ 8119 8120
= 8121 1
+ 8072 8117
+ 8074 8120
= 8124 8110
= 8120 1
+ 69 7520
* 112 5676
+ 348 8128
= 8129 1
+ 5675 7520
+ 5653 8128
= 8132 7077
= 8128 1
* 5675 112
spec 7151 112 7152
* 348 127
= 8137 5514
refl 7530
law 8139
subst 8138 69 5675 7286 8140
= 1 8137
spec 7428 112 7429
subst 8142 7530 7520 8143 8140
subst 8134 7530 8135 8141 8144
subst 8134 8135 7385 8136 8145
refl 8131
law 8147
subst 8133 7520 7385 8146 8148
+ 1 8128
= 8129 8150
refl 8127
law 8152
subst 8151 69 5675 7286 8153
subst 8130 8131 8077 8149 8154
* 112 25
+ 348 238
= 8156 8157
spec 5879 5 5880
spec 8158 5651 8159
subst 8126 8127 8077 8155 8160
refl 8123
law 8162
subst 8125 8117 8077 8161 8163
+ 1 8120
= 8121 8165
= 8119 1
+ 758 7188
* 51 5676
+ 1231 8169
= 8170 1
+ 5 7188
+ 17 8169
= 8173 25
spec 56 5651 832
refl 8172
law 8176
subst 8174 7188 5651 8175 8177
+ 1 8169
= 8170 8179
refl 8168
law 8181
subst 8180 758 5 6470 8182
subst 8171 8172 8072 8178 8183
spec 6477 5651 6483
subst 8167 8168 8072 8184 8185
refl 8118
law 8187
subst 8166 8116 8072 8186 8188
subst 8122 8123 8078 8164 8189
spec 8037 8072 8038
subst 8076 8118 8078 8190 8191
subst 8076 8078 7897 8115 8192
* 7609 7740
* 5820 7731
= 8195 6557
= 7731 1
* 5820 5
* 5158 17
= 8199 1
+ 758 148
+ 1231 146
= 8202 1
+ 5 148
+ 17 146
= 8205 25
refl 8204
law 8207
subst 8206 148 5651 6410 8208
+ 1 146
= 8202 8210
refl 8201
law 8212
subst 8211 758 5 6470 8213
subst 8203 8204 8072 8209 8214
spec 6578 5 6579
subst 8200 8201 8072 8215 8216
= 7731 7013
refl 7740
law 8219
subst 8218 283 5820 6046 8220
subst 8197 8198 8072 8217 8221
refl 8194
law 8223
subst 8196 7740 8072 8222 8224
* 1 7731
= 7884 8226
refl 7878
law 8228
subst 8227 168 7609 8058 8229
subst 7886 8194 8073 8225 8230
subst 7886 8073 7897 8193 8231
subst 7886 7897 7888 8071 8232
subst 7886 7888 1356 7894 8233
subst 7885 7878 1356 8234 8229
* 3153 1
= 8236 7758
= 1 7881
= 7881 1
* 512 283
* 8240 1356
* 519 561
* 8242 3153
* 1 3153
= 8243 8244
* 519 1
= 8246 7815
spec 66 512 832
spec 8247 283 8248
refl 8241
law 8250
subst 8245 8240 1356 8249 8251
= 1 8243
* 8242 1
* 519 571
= 8254 8255
* 690 5
* 8257 1
* 690 59
= 8258 8259
all 8260
spec 86 512 832
spec 8261 283 8262
spec 8256 1356 8263
subst 8253 8241 7879 8264 8251
subst 8239 8241 7698 8252 8265
refl 7879
law 8267
subst 8238 7879 7698 8266 8268
refl 7699
law 8270
subst 8237 7698 7879 8269 8271
subst 7883 1356 7878 8235 8272
* 7731 1
* 2034 8274
* 7884 8246
= 8275 8276
* 2080 59
* 690 1
* 568 8279
= 8278 8280
all 8281
* 3755 59
* 2305 70
= 8283 8284
all 8285
all 8286
spec 354 168 832
spec 8287 512 8288
spec 8282 7740 8289
spec 8277 7741 8290
subst 7877 7880 7699 8273 8291
refl 7762
law 8293
subst 7876 7762 7699 8292 8294
refl 7756
law 8296
subst 7875 7699 7762 8295 8297
subst 7761 7764 7747 7873 8298
+ 7753 1
= 7754 8300
refl 7752
law 8302
subst 8301 7697 7700 832 8303
subst 7755 7756 7747 8299 8304
+ 7733 1
* 3154 8306
+ 7753 7851
= 8307 8308
* 7721 8
+ 7722 7857
= 8310 8311
all 8312
spec 74 1357 832
spec 8313 7742 8314
spec 8309 1 8315
subst 7750 7752 7747 8305 8316
mp 7748 7749 8317
intro 8318
mp 7739 7744 8319
intro 8320
mp 7730 832 8321
intro 8322
gen 8323
mp 7703 7719 8324
intro 8325
dne 8326
mp 7696 832 8327
intro 8328
gen 8329
mp 7588 7687 8330
intro 8331
dne 8332
mp 7585 832 8333
intro 8334
gen 8335
mp 378 832 8336
intro 8337
dne 8338
intro 8339
intro 8340
intro 8341
intro 8342
gen 8343
gen 8344
gen 8345
gen 8346
mp 401 7575 8347
intro 8348
* 5646 69
= 8350 1
* 112 83
* 112 69
* 127 8353
= 8354 1
* 112 5981
* 146 148
= 1 8357
spec 7956 70 7957
refl 350
law 8360
subst 8358 350 8356 8359 8361
= 8354 5522
= 8353 1
* 17 148
= 1 8365
= 8365 1
= 8365 70
refl 5981
law 8369
subst 8368 70 7013 7137 8370
subst 8367 7518 7381 7539 8371
subst 8366 5981 7381 8372 8370
* 17 64
= 7926 1
* 1 69
= 7935 59
refl 8376
law 8378
subst 8377 69 5675 7286 8379
* 7013 5
spec 7129 5 7130
* 70 5
= 7947 7013
refl 8383
law 8385
subst 8384 70 7013 7137 8386
= 1 7947
spec 7112 5 7142
subst 8388 8383 8374 8389 8386
subst 8375 8383 8381 8387 8390
subst 8375 8381 8376 8382 8391
subst 8375 8376 7381 8380 8392
= 8353 238
refl 83
law 8395
subst 8394 59 64 7105 8396
subst 8364 8374 7381 8393 8397
subst 8364 7381 5981 8373 8398
refl 8352
law 8400
subst 8363 83 5981 8399 8401
subst 8355 8356 350 8362 8402
spec 6384 59 6387
subst 8351 8352 350 8403 8404
gen 8405
gen 8406
gen 8407
gen 8408
mp 355 8349 8409
intro 8410
spec 337 1 832
mp 229 8412 832
* 168 1
* 17 7010
s 8415
= 8414 8416
imp 8417 89
all 8418
imp 8419 89
s 59
* 6 8421
= 8422 341
spec 8418 8421 832
s 64
* 193 8425
* 1 1
* 1 8427
s 8428
= 8426 8429
subst 1691 5 193 832 1693
* 6 5
s 8432
* 781 8433
= 8434 1
+ 8427 8428
+ 8427 8436
+ 8427 8437
+ 1 8438
+ 1 8439
+ 1 8440
+ 51 8441
+ 51 8442
* 193 193
* 193 8444
s 8445
* 6 6
* 6 8447
s 8448
= 1 8449
= 8449 1
+ 8442 51
+ 339 340
+ 339 8453
+ 339 8454
+ 5 8455
+ 5 8456
+ 5 8457
+ 51 8458
+ 8459 51
= 8460 1
+ 8441 51
+ 51 8462
+ 8458 51
+ 51 8464
= 8465 216
= 8464 1
+ 51 8440
+ 1 8468
spec 6513 8440 6515
+ 8440 51
+ 1 8471
+ 8457 51
+ 5 8473
= 8474 8
= 8473 1
+ 51 8439
+ 1 8477
spec 6513 8439 6515
+ 8439 51
+ 1 8480
+ 8456 51
+ 5 8482
= 8483 8
= 8482 1
+ 51 8438
+ 1 8486
spec 6513 8438 6515
+ 8438 51
+ 1 8489
+ 8455 51
+ 5 8491
= 8492 8
= 8491 1
+ 51 8437
+ 8427 8495
+ 339 216
+ 339 1
+ 51 8498
= 8497 8499
+ 7010 8
+ 7010 1
+ 5 8502
= 8501 8503
all 8504
spec 34 8427 832
spec 8505 51 8506
spec 8500 8437 8507
+ 8437 51
+ 8427 8509
+ 8454 51
+ 339 8511
= 8512 8498
= 8511 1
+ 51 8436
+ 8427 8515
spec 8500 8436 8507
+ 8436 51
+ 8427 8518
+ 8453 51
+ 339 8520
= 8521 8498
= 8520 1
+ 51 8428
+ 8427 8524
spec 8500 8428 8507
+ 8428 51
+ 8427 8527
+ 340 51
+ 339 8529
= 8530 8498
+ 340 1
+ 1 340
= 8532 8533
spec 15 8428 832
spec 8534 51 8535
refl 8528
law 8537
subst 8531 8527 8524 8536 8538
+ 8453 1
+ 339 8532
= 8540 8541
+ 7010 5
+ 8543 1
= 8544 8501
all 8545
spec 23 8427 832
spec 8546 8428 8547
spec 8542 51 8548
subst 8523 8528 8525 8539 8549
subst 8523 8525 8515 8526 8550
refl 8519
law 8552
subst 8522 8518 8515 8551 8553
+ 8454 1
+ 339 8540
= 8555 8556
spec 8546 8436 8547
spec 8557 51 8558
subst 8514 8519 8516 8554 8559
subst 8514 8516 8495 8517 8560
refl 8510
law 8562
subst 8513 8509 8495 8561 8563
+ 8455 1
+ 339 8555
= 8565 8566
spec 8546 8437 8547
spec 8567 51 8568
subst 8494 8510 8496 8564 8569
subst 8494 8496 8486 8508 8570
refl 8490
law 8572
subst 8493 8489 8486 8571 8573
+ 8456 1
+ 5 8565
= 8575 8576
spec 22 8438 4958
spec 8577 51 8578
subst 8485 8490 8487 8574 8579
subst 8485 8487 8477 8488 8580
refl 8481
law 8582
subst 8484 8480 8477 8581 8583
+ 8457 1
+ 5 8575
= 8585 8586
spec 22 8439 4958
spec 8587 51 8588
subst 8476 8481 8478 8584 8589
subst 8476 8478 8468 8479 8590
refl 8472
law 8592
subst 8475 8471 8468 8591 8593
+ 8458 1
+ 5 8585
= 8595 8596
spec 22 8440 4958
spec 8597 51 8598
subst 8467 8472 8469 8594 8599
subst 8467 8469 8442 8470 8600
refl 8463
law 8602
subst 8466 8462 8442 8601 8603
+ 8459 1
+ 51 8595
= 8605 8606
spec 7060 8441 7061
spec 8607 51 8608
subst 8461 8463 8443 8604 8609
s 8442
= 1 8460
+ 8442 0
s 8613
+ 8459 0
s 8615
= 8616 193
add0 8442
law 8618
refl 8614
law 8620
subst 8617 8613 8442 8619 8621
addS 8442 0
law 8623
subst 8461 8614 8611 8622 8624
refl 8452
law 8626
subst 8612 8452 8611 8625 8627
= 8449 193
= 8448 1
+ 1 8427
+ 1 8631
+ 51 8632
* 216 8633
+ 5 339
+ 5 8635
+ 51 8636
* 5177 8637
= 8638 1
+ 1 8437
+ 8633 8640
+ 5 8454
+ 8637 8642
= 8643 1
+ 8632 8640
+ 51 8645
+ 8636 8642
+ 51 8647
= 8648 216
= 8647 1
+ 8631 8640
+ 1 8651
+ 8635 8642
+ 5 8653
= 8654 8
= 8653 1
+ 8427 8640
+ 1 8657
+ 339 8642
+ 5 8659
= 8660 8
+ 339 8
+ 5 8498
= 8662 8663
spec 8505 1 8506
spec 8664 8437 8665
refl 8658
law 8667
subst 8661 8657 8439 8666 8668
+ 8635 1
= 8670 8663
spec 22 8427 4958
spec 8671 8640 8672
subst 8656 8658 8440 8669 8673
refl 8652
law 8675
subst 8655 8651 8440 8674 8676
+ 8636 1
+ 5 8670
= 8678 8679
spec 22 8631 4958
spec 8680 8640 8681
subst 8650 8652 8441 8677 8682
refl 8646
law 8684
subst 8649 8645 8441 8683 8685
+ 8637 1
+ 51 8678
= 8687 8688
spec 7060 8632 7061
spec 8689 8640 8690
subst 8644 8646 8442 8686 8691
* 51 8633
* 1 8633
+ 8693 8694
* 51 8637
* 5 8637
+ 8696 8697
= 8698 1
+ 8633 8694
+ 8637 8697
= 8701 8687
= 8697 1
* 1 8632
+ 52 8704
* 5 8636
+ 5009 8706
= 8707 1
+ 1 8704
+ 5 8706
= 8710 8
= 8706 1
* 1 8631
+ 8427 8713
* 5 8635
+ 339 8715
= 8716 8498
* 5 8
+ 339 59
= 8718 8719
spec 73 1 5063
spec 8720 8427 8721
refl 8714
law 8723
subst 8717 8713 8436 8722 8724
spec 8720 8631 8721
subst 8712 8714 8437 8725 8726
refl 8709
law 8728
subst 8711 8704 8437 8727 8729
+ 1 8706
= 8707 8731
refl 8705
law 8733
subst 8732 52 1 5071 8734
subst 8708 8709 8640 8730 8735
spec 5078 8632 5079
subst 8703 8705 8640 8736 8737
refl 8700
law 8739
subst 8702 8694 8640 8738 8740
+ 1 8697
= 8698 8742
= 8696 1
* 51 8632
+ 7185 8745
* 51 8636
+ 7185 8747
= 8748 1
+ 51 8745
+ 51 8747
= 8751 216
= 8747 1
* 51 8631
+ 55 8754
* 51 8635
+ 758 8756
= 8757 1
+ 1 8754
+ 5 8756
= 8760 8
= 8756 1
* 51 8427
+ 55 8763
* 51 339
+ 758 8765
= 8766 1
+ 1 8763
+ 5 8765
= 8769 8
spec 56 8427 832
refl 8768
law 8772
subst 8770 8763 8427 8771 8773
+ 1 8765
= 8766 8775
refl 8764
law 8777
subst 8776 55 1 5581 8778
subst 8767 8768 8631 8774 8779
spec 6481 1 6482
spec 6480 8427 8781
subst 8762 8764 8631 8780 8782
refl 8759
law 8784
subst 8761 8754 8631 8783 8785
+ 1 8756
= 8757 8787
refl 8755
law 8789
subst 8788 55 1 5581 8790
subst 8758 8759 8632 8786 8791
spec 6480 8631 8781
subst 8753 8755 8632 8792 8793
refl 8750
law 8795
subst 8752 8745 8632 8794 8796
+ 1 8747
= 8748 8798
refl 8746
law 8800
subst 8799 7185 51 7200 8801
subst 8749 8750 8633 8797 8802
spec 7207 8632 7208
subst 8744 8746 8633 8803 8804
refl 8695
law 8806
subst 8743 8693 8633 8805 8807
subst 8699 8700 8641 8741 8808
spec 5181 1 5182
spec 5180 8633 8810
subst 8639 8695 8641 8809 8811
subst 8639 8641 8442 8692 8812
* 216 8444
* 5177 8447
= 8815 5178
= 8447 1
* 216 216
* 5177 5177
= 8819 1
+ 216 8631
spec 7059 8631 7653
* 1 216
+ 7205 8823
* 51 5177
* 5 5177
+ 8825 8826
= 8827 1
+ 216 8823
+ 5177 8826
= 8830 7058
= 8826 1
+ 52 8427
+ 5009 339
+ 1 339
= 8834 8835
refl 8833
law 8837
subst 8836 52 1 5071 8838
spec 5078 1 5079
subst 8832 8833 8631 8839 8840
refl 8829
law 8842
subst 8831 8823 8631 8841 8843
+ 1 8826
= 8827 8845
= 8825 1
+ 7185 758
= 8848 1
+ 51 55
+ 51 758
= 8851 216
refl 8850
law 8853
subst 8852 55 1 5581 8854
+ 1 758
= 8848 8856
refl 7206
law 8858
subst 8857 7185 51 7200 8859
subst 8849 8850 216 8855 8860
spec 7207 1 7208
subst 8847 7206 216 8861 8862
refl 8824
law 8864
subst 8846 7205 216 8863 8865
subst 8828 8829 8821 8844 8866
spec 5180 216 8810
subst 8820 8824 8821 8867 8868
subst 8820 8821 8633 8822 8869
* 216 193
* 5177 6
= 8872 5178
refl 8871
law 8874
subst 8873 193 216 7676 8875
* 1 6
= 8447 8877
refl 8444
law 8879
subst 8878 193 216 7676 8880
subst 8817 8871 8818 8876 8881
subst 8817 8818 8633 8870 8882
refl 8814
law 8884
subst 8816 8444 8633 8883 8885
* 1 8447
= 8448 8887
refl 8445
law 8889
subst 8888 193 216 7676 8890
subst 8630 8814 8634 8886 8891
subst 8630 8634 8442 8813 8892
refl 8446
law 8894
subst 8629 8445 8442 8893 8895
subst 8451 8611 8452 8628 8896
subst 8451 8452 8443 8610 8897
subst 8450 8446 8443 8898 8895
+ 51 216
+ 51 8631
* 8900 8901
+ 51 5177
+ 51 8635
* 8903 8904
= 8905 1
+ 1 8640
+ 51 8907
+ 8901 8908
+ 5 8642
+ 51 8910
+ 8904 8911
= 8912 1
+ 8631 8908
+ 51 8914
+ 8635 8911
+ 51 8916
= 8917 216
= 8916 1
+ 8427 8908
+ 1 8920
+ 339 8911
+ 5 8922
= 8923 8
= 8922 1
+ 8427 8907
+ 51 8926
+ 339 8910
+ 51 8928
= 8929 216
= 8928 1
spec 8664 8640 8665
subst 8931 8658 8440 8669 8932
refl 8927
law 8934
subst 8930 8926 8440 8933 8935
spec 8500 8907 8507
subst 8925 8927 8468 8936 8937
refl 8921
law 8939
subst 8924 8920 8468 8938 8940
spec 8671 8908 8672
subst 8919 8921 8469 8941 8942
subst 8919 8469 8442 8470 8943
refl 8915
law 8945
subst 8918 8914 8442 8944 8946
+ 8904 1
+ 51 8670
= 8948 8949
spec 7060 8631 7061
spec 8950 8908 8951
subst 8913 8915 8443 8947 8952
* 51 8901
* 216 8901
+ 8954 8955
* 51 8904
* 5177 8904
+ 8957 8958
= 8959 1
+ 8901 8955
+ 8904 8958
= 8962 8948
= 8958 1
+ 1 8436
+ 8901 8965
+ 5 8453
+ 8904 8967
= 8968 1
+ 8631 8965
+ 51 8970
+ 8635 8967
+ 51 8972
= 8973 216
= 8972 1
+ 8427 8965
+ 1 8976
+ 339 8967
+ 5 8978
= 8979 8
spec 8664 8436 8665
refl 8977
law 8982
subst 8980 8976 8640 8981 8983
spec 8671 8965 8672
subst 8975 8977 8907 8984 8985
refl 8971
law 8987
subst 8974 8970 8907 8986 8988
spec 8950 8965 8951
subst 8969 8971 8908 8989 8990
* 1 8901
+ 8954 8992
* 5 8904
+ 8957 8994
= 8995 1
+ 8901 8992
+ 8904 8994
= 8998 8948
= 8994 1
+ 52 8713
+ 5009 8715
= 9002 1
+ 1 8713
+ 5 8715
= 9005 8
refl 9004
law 9007
subst 9006 8713 8436 8722 9008
+ 1 8715
= 9002 9010
refl 9001
law 9012
subst 9011 52 1 5071 9013
subst 9003 9004 8965 9009 9014
spec 5078 8631 5079
subst 9000 9001 8965 9015 9016
refl 8997
law 9018
subst 8999 8992 8965 9017 9019
+ 1 8994
= 8995 9021
= 8957 1
+ 7185 8754
+ 7185 8756
= 9025 1
+ 51 8754
+ 51 8756
= 9028 216
refl 9027
law 9030
subst 9029 8754 8631 8783 9031
= 9025 8787
refl 9024
law 9034
subst 9033 7185 51 7200 9035
subst 9026 9027 8901 9032 9036
spec 7207 8631 7208
subst 9023 9024 8901 9037 9038
refl 8993
law 9040
subst 9022 8954 8901 9039 9041
subst 8996 8997 8966 9020 9042
spec 5180 8901 8810
subst 8964 8993 8966 9043 9044
subst 8964 8966 8908 8991 9045
refl 8961
law 9047
subst 8963 8955 8908 9046 9048
+ 1 8958
= 8959 9050
refl 8956
law 9052
subst 9051 8954 8901 9039 9053
subst 8960 8961 8909 9049 9054
* 8903 1
+ 55 5178
= 9056 9057
spec 5181 216 5182
spec 9058 8901 9059
subst 8906 8956 8909 9055 9060
subst 8906 8909 8443 8953 9061
* 193 1
s 9063
* 8900 9064
* 8903 8433
= 9066 9056
= 8433 1
+ 8631 51
+ 8635 51
= 9070 1
+ 51 8427
+ 1 9072
spec 6513 8427 6515
+ 8427 51
+ 1 9075
+ 339 51
+ 5 9077
= 9078 8
= 8498 8835
spec 15 8427 832
spec 9080 51 9081
refl 9076
law 9083
subst 9079 9075 9072 9082 9084
spec 8671 51 8672
subst 9071 9076 9073 9085 9086
subst 9071 9073 8901 9074 9087
s 8631
= 1 9070
+ 8631 0
s 9091
+ 8635 0
s 9093
= 9094 193
add0 8631
law 9096
refl 9092
law 9098
subst 9095 9091 8631 9097 9099
addS 8631 0
law 9101
subst 9071 9092 9089 9100 9102
refl 9069
law 9104
subst 9090 9069 9089 9103 9105
= 8433 193
= 8432 1
* 216 1
* 5177 5
= 9110 1
+ 55 8427
+ 758 339
= 9113 8835
refl 9112
law 9115
subst 9114 55 1 5581 9116
spec 5180 1 8810
subst 9111 9112 8631 9117 9118
= 8432 64
refl 9063
law 9121
subst 9120 193 216 7676 9122
subst 9108 9109 8631 9119 9123
refl 9064
law 9125
subst 9107 9063 8631 9124 9126
subst 9068 9089 9069 9106 9127
subst 9068 9069 8901 9088 9128
refl 9065
law 9130
subst 9067 9064 8901 9129 9131
* 1 8433
= 8434 9133
s 193
= 781 1
+ 216 51
+ 5177 51
= 9138 1
+ 51 7657
+ 51 7625
= 9141 216
refl 9140
law 9143
subst 9142 7657 216 7659 9144
spec 7059 51 7653
subst 9139 9140 8900 9145 9146
s 216
= 1 9138
+ 216 0
s 9150
+ 5177 0
s 9152
= 9153 193
add0 216
law 9155
refl 9151
law 9157
subst 9154 9150 216 9156 9158
addS 216 0
law 9160
subst 9139 9151 9148 9159 9161
refl 9137
law 9163
subst 9149 9137 9148 9162 9164
= 781 193
refl 9135
law 9167
subst 9166 193 216 7676 9168
subst 9136 9148 9137 9165 9169
subst 9136 9137 8900 9147 9170
* 9135 9064
refl 9172
law 9173
subst 9134 9135 8900 9171 9174
subst 8435 9065 8902 9132 9175
subst 8435 8902 8443 9062 9176
subst 8435 8443 8446 8899 9177
subst 8430 193 5 8431 9178
mp 8423 8424 9179
intro 9180
mp 8420 832 9181
intro 9182
gen 9183
mp 196 8413 9184
intro 9185
dne 9186
intro 9187
gen 9188
mp 347 8411 9189
intro 9190
spec 198 1 832
= 0 1
imp 9193 89
imp 229 9194
spec 189 0 832
spec 9195 1 9196
mp 229 9197 832
subst 3763 1 0 832 3886
mp 9193 9198 9199
intro 9200
mp 192 9192 9201
intro 9202
gen 9203
mp 338 9191 9204
intro 9205
imp 316 89
all 9207
= 3548 17
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
imp 616 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
* 193 5
spec 300 9219 832
spec 9218 17 9220
imp 624 89
all 9222
imp 9223 89
spec 9222 1 832
imp 3555 624
* 381 1
+ 9227 5
= 9228 512
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
imp 937 9233
imp 9234 89
imp 9235 946
all 9236
= 309 519
imp 9238 89
all 9239
imp 9240 89
imp 9241 89
imp 307 9242
imp 9243 89
= 519 318
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
imp 307 9249
imp 9250 89
imp 9244 9251
all 9252
all 9253
spec 329 112 832
spec 9254 17 9255
spec 9237 5 9256
spec 9226 1 9257
mp 316 9258 832
mp 325 9225 9259
intro 9260
mp 9224 832 9261
intro 9262
gen 9263
mp 9208 9221 9264
intro 9265
dne 9266
gen 9267
gen 9268
gen 9269
mp 336 9206 9270
intro 9271
mp 315 832 3694
intro 9273
dne 9274
mp 307 832 9275
mp 313 832 832
intro 9277
intro 9278
mp 315 832 9279
intro 9280
dne 9281
spec 464 1 832
= 364 1
= 1 3707
subst 9285 309 127 832 3718
subst 9284 309 318 3719 9286
mp 319 9283 9287
intro 9288
mp 466 832 9289
intro 9290
gen 9291
mp 312 9282 9292
intro 9293
dne 9294
mp 322 9276 9295
intro 9296
intro 9297
gen 9298
gen 9299
gen 9300
gen 9301
mp 330 9272 9302
intro 9303
= 289 168
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
imp 287 9309
imp 9310 89
imp 9311 89
all 9312
imp 9313 89
imp 299 9314
all 9315
= 7 168
imp 9317 89
all 9318
imp 9319 89
+ 8414 5
= 9321 0
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
imp 9320 9326
imp 9327 89
imp 9328 89
all 9329
imp 9330 89
ind 299
+ 58 0
= 9333 0
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
imp 220 9338
imp 9339 89
spec 9329 0 832
mp 220 832 7590
* 193 0
+ 9343 0
= 9344 0
spec 9335 0 832
* 6 0
+ 9347 0
= 9348 1
mul0 193
law 9350
add0 9343
law 9352
subst 9349 9343 0 9351 9353
mp 9345 9346 9354
intro 9355
mp 9337 9342 9356
intro 9357
mp 9340 9341 9358
intro 9359
mp 9331 9332 9360
+ 571 5
= 9362 283
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
imp 6682 9367
imp 9368 89
imp 9369 89
all 9370
imp 9371 89
mp 293 832 832
intro 9373
intro 9374
mp 295 832 9375
intro 9376
dne 9377
+ 3759 5
= 9379 561
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
imp 6769 9384
imp 9385 89
imp 9386 89
all 9387
imp 9388 89
= 6 283
imp 9390 89
= 1275 561
imp 9392 89
all 9393
imp 9394 89
+ 571 168
= 9396 283
imp 9397 89
all 9398
imp 9399 89
imp 9400 89
imp 9395 9401
imp 9402 89
spec 9387 6 832
imp 7624 89
= 1281 5
imp 9406 89
all 9407
imp 9408 89
imp 9405 9409
imp 1326 9410
spec 210 6 832
spec 9411 283 9412
mp 2852 9413 832
mp 9391 9414 832
mp 9395 832 9415
+ 288 6
= 9417 168
spec 9398 1 832
+ 568 168
= 9420 1
s 289
s 3741
= 9423 193
refl 9422
law 9425
subst 9424 289 17 832 9426
addS 288 5
law 9428
subst 9421 9422 168 9427 9429
mp 9418 9419 9430
intro 9431
mp 9400 9416 9432
intro 9433
mp 9403 9404 9434
intro 9435
mp 9389 832 9436
intro 9437
+ 571 0
= 9439 283
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
imp 4523 9444
imp 9445 89
spec 9387 0 832
spec 220 112 832
mp 4523 832 9448
* 283 193
+ 9450 0
= 9451 168
spec 9441 193 832
+ 4191 0
= 9454 1
+ 288 283
= 4032 1
+ 64 1
+ 64 168
= 9458 9459
= 1 561
= 1 168
refl 6
law 9463
subst 9462 6 283 832 9464
refl 283
law 9466
subst 9461 283 6 9465 9467
+ 58 6
refl 9469
law 9470
subst 9460 6 283 9468 9471
subst 9457 9417 168 9430 9472
mulS 283 1
law 9474
add0 9450
law 9476
subst 9455 9450 9456 9475 9477
subst 9455 9456 168 9473 9478
mp 9452 9453 9479
intro 9480
mp 9443 9449 9481
intro 9482
mp 9446 9447 9483
intro 9484
mp 9389 832 9485
intro 9486
mp 9391 9438 9487
intro 9488
dne 9489
mp 9389 832 9490
intro 9491
gen 9492
mp 292 9378 9493
intro 9494
dne 9495
intro 9496
mp 295 832 3921
intro 9498
dne 9499
mp 287 9497 9500
mp 9372 832 9501
intro 9502
gen 9503
mp 298 832 9504
intro 9505
dne 9506
intro 9507
gen 9508
mp 9316 9361 9509
gen 9510
mp 301 9304 9511
intro 9512
= 8 283
imp 9514 89
all 9515
imp 9516 89
imp 9517 268
imp 229 9518
all 9519
imp 9520 272
imp 9521 89
imp 9522 89
imp 229 9523
imp 9524 89
imp 9525 89
all 9526
imp 9527 89
imp 280 9528
all 9529
= 8 0
imp 9531 89
all 9532
imp 9533 89
imp 9534 268
imp 229 9535
all 9536
imp 9537 200
imp 9538 89
imp 9539 89
imp 229 9540
imp 9541 89
imp 9542 89
all 9543
imp 9544 89
ind 280
= 59 168
imp 9547 89
all 9548
imp 9549 89
imp 9534 9550
imp 229 9551
all 9552
imp 102 89
imp 9553 9554
imp 9555 89
imp 9556 89
imp 220 9557
imp 9558 89
spec 9543 193 832
= 216 0
imp 9561 89
all 9562
imp 9563 89
spec 181 0 832
imp 108 229
imp 225 9566
all 9567
spec 125 51 832
spec 9568 1 9569
spec 9567 0 9570
mp 229 9571 832
mp 9534 9572 832
mp 9564 9565 9573
intro 9574
dne 9575
intro 9576
intro 9577
gen 9578
mp 9553 832 9579
mp 102 9580 3530
intro 9581
mp 9556 9342 9582
intro 9583
mp 9559 9560 9584
intro 9585
mp 9545 9546 9586
= 8 561
imp 9588 89
all 9589
imp 9590 89
imp 9591 268
imp 229 9592
all 9593
imp 635 89
imp 9594 9595
imp 9596 89
imp 9597 89
imp 229 9598
imp 9599 89
imp 9600 89
all 9601
imp 9602 89
* 5 168
= 216 9604
imp 9605 89
all 9606
imp 9607 89
* 17 283
= 59 9609
imp 9610 89
all 9611
imp 9612 89
imp 9517 9613
imp 229 9614
all 9615
= 113 9604
imp 9617 89
all 9618
imp 9619 89
imp 9620 89
imp 9616 9621
imp 9622 89
imp 9623 89
imp 9608 9624
imp 9625 89
spec 9601 8877 832
= 216 168
imp 9628 89
all 9629
imp 9630 89
spec 236 1 832
spec 235 6 9632
mp 229 9633 832
spec 220 5 832
mp 9631 9634 9635
mp 9608 832 9636
imp 9462 89
= 70 112
imp 9639 89
all 9640
imp 9641 89
= 70 148
imp 9643 89
all 9644
imp 9645 89
imp 9642 9646
spec 249 1 832
spec 248 5 9648
spec 9647 168 9649
imp 363 416
imp 229 9651
spec 9652 1 832
mp 229 9653 832
spec 251 17 6892
spec 209 168 4297
mp 9517 9656 832
mp 9638 9657 832
mp 287 9655 9658
mp 264 9654 9659
mp 268 9650 9660
mp 9613 832 9661
intro 9662
= 64 9604
spec 9611 5 832
= 7013 9609
subst 3763 1 168 832 3886
* 1 283
= 288 9668
spec 66 168 832
spec 9669 5 9670
subst 9666 168 1 9667 9671
mp 9664 9665 9672
intro 9673
mp 9613 832 9674
intro 9675
mp 9638 9663 9676
intro 9677
dne 9678
intro 9679
intro 9680
gen 9681
mp 9616 832 9682
= 8 9604
imp 9684 89
all 9685
imp 9686 89
spec 2627 1 2628
spec 4464 8877 9688
mp 121 9689 832
spec 259 1 832
spec 258 6 9691
mp 9631 9692 9635
mp 9687 9690 9693
mp 9620 9683 9694
intro 9695
mp 9623 9637 9696
intro 9697
mp 9626 9627 9698
intro 9699
intro 9700
mp 121 832 832
intro 9702
intro 9703
mp 273 832 9704
intro 9705
dne 9706
mp 121 9701 9707
intro 9708
mp 271 832 832
intro 9710
intro 9711
mp 273 832 9712
intro 9713
dne 9714
mp 271 9709 9715
intro 9716
mp 274 832 832
intro 9718
intro 9719
mp 276 832 9720
intro 9721
dne 9722
mp 274 9717 9723
intro 9724
mp 276 832 2809
intro 9726
dne 9727
mp 229 9725 9728
intro 9729
mp 277 9730 832
mp 9603 832 9731
intro 9732
gen 9733
mp 279 832 9734
intro 9735
dne 9736
intro 9737
gen 9738
mp 9530 9587 9739
gen 9740
mp 282 9513 9741
intro 9742
+ 5012 1
= 9744 69
imp 9745 89
all 9746
imp 9747 89
= 25 5012
imp 9749 89
all 9750
imp 9751 89
= 113 5865
imp 9753 89
all 9754
imp 9755 89
+ 5865 1
= 9757 5
imp 9758 89
all 9759
imp 9760 89
imp 9761 121
imp 9756 9762
spec 4465 5009 4466
spec 9763 59 9764
= 5 5009
spec 4304 5009 4305
= 1 5012
refl 5009
law 9769
subst 9768 5009 5 5035 9770
mp 9766 9767 9771
mp 9752 9765 9772
= 9757 148
imp 9774 89
all 9775
imp 9776 89
imp 229 9777
imp 6704 9778
= 147 5876
imp 9780 89
all 9781
imp 9782 89
imp 108 9783
imp 4515 9784
all 9785
= 2343 112
imp 9787 89
all 9788
imp 9789 89
* 364 17
+ 9791 1
= 9792 148
imp 9793 89
all 9794
imp 9795 89
imp 108 9796
imp 9790 9797
all 9798
all 9799
spec 157 5 832
spec 9800 5 9801
spec 9786 51 9802
spec 9779 1 9803
mp 2844 9804 2846
mp 229 9805 832
mp 9748 9773 9806
intro 9807
gen 9808
gen 9809
mp 260 9743 9810
intro 9811
+ 7627 1
= 9813 7625
imp 9814 89
all 9815
imp 9816 89
= 5743 18
imp 9818 89
all 9819
imp 9820 89
imp 9821 4462
all 9822
spec 166 5 832
spec 9823 1 9824
spec 164 51 9825
= 169 7625
imp 9827 89
all 9828
imp 9829 89
= 9813 168
imp 9831 89
all 9832
imp 9833 89
+ 6028 1
= 9835 283
imp 9836 89
all 9837
imp 9838 89
= 9835 5
imp 9840 89
all 9841
imp 9842 89
imp 1326 9843
imp 9839 9844
+ 5190 1
= 9846 17
imp 9847 89
all 9848
imp 9849 89
= 9846 5
imp 9851 89
all 9852
imp 9853 89
imp 108 9854
imp 9850 9855
all 9856
spec 125 7625 832
spec 9857 6 9858
spec 9845 7657 9859
= 7625 6
imp 7629 9843
spec 110 7625 832
spec 9862 6 9863
subst 9462 6 5177 7646 9464
subst 7629 5177 6 9865 7626
mp 9861 9864 9866
mp 9834 9860 9867
= 7 7625
imp 9869 89
all 9870
imp 9871 89
= 665 168
imp 9873 89
all 9874
imp 9875 89
imp 186 1326
imp 9876 9877
spec 2911 193 2912
spec 9878 7657 9879
mp 173 9880 832
= 193 7657
imp 7656 186
spec 110 193 832
spec 9883 7657 9884
subst 7660 7657 216 7659 7674
subst 7656 216 7657 9886 7676
mp 9882 9885 9887
mp 9872 9881 9888
mp 9830 9868 9889
mp 9817 9826 9890
intro 9891
gen 9892
gen 9893
mp 253 9812 9894
intro 9895
= 5522 348
imp 9897 89
all 9898
imp 9899 89
* 112 64
= 9901 69
spec 9898 64 832
* 127 5675
= 9904 1
* 238 5
* 5876 17
= 9907 7013
refl 9906
law 9909
subst 9908 238 17 832 9910
= 1 9907
spec 6385 1 6386
spec 5911 5 9913
subst 9912 9906 9901 9914 9910
subst 9905 9906 69 9911 9915
mp 9902 9903 9916
intro 9917
mp 9900 832 9918
intro 9919
gen 9920
mp 241 832 9921
intro 9922
dne 9923
intro 9924
gen 9925
gen 9926
gen 9927
mp 250 9896 9928
intro 9929
+ 7185 1
= 9931 69
imp 9932 89
all 9933
imp 9934 89
= 216 7185
imp 9936 89
all 9937
imp 9938 89
= 9931 5
imp 9940 89
all 9941
imp 9942 89
imp 9943 229
imp 9939 9944
spec 9568 7185 9569
spec 9945 59 9946
= 51 7185
= 51 1
imp 9949 229
spec 110 51 832
spec 9950 7185 9951
= 1 7185
refl 7185
law 9954
subst 9953 7185 51 7200 9955
mp 9948 9952 9956
mp 9939 9947 9957
= 9931 148
imp 9959 89
all 9960
imp 9961 89
imp 229 9962
imp 493 9963
= 4534 5876
imp 9965 89
all 9966
imp 9967 89
imp 108 9968
imp 359 9969
all 9970
spec 4549 5 4550
spec 9971 51 9972
spec 9964 1 9973
mp 225 9974 832
mp 229 9975 832
mp 9935 9958 9976
intro 9977
intro 9978
gen 9979
gen 9980
mp 237 9930 9981
intro 9982
imp 97 220
spec 175 0 832
spec 9984 1 9985
mp 97 9986 6664
gen 9987
mp 221 9983 9988
intro 9989
spec 2911 1 2912
spec 6658 5 9991
spec 1639 1 1640
mp 108 9993 832
mp 187 9994 832
mp 186 9992 9995
mp 204 9996 832
mp 2893 2894 9997
intro 9998
dne 9999
intro 10000
intro 10001
gen 10002
gen 10003
mp 215 9990 10004
intro 10005
mp 192 9192 832
= 562 112
imp 10008 89
all 10009
imp 10010 89
spec 10009 1 832
+ 561 5
= 10013 1
= 1 133
refl 135
law 10016
subst 10015 135 17 832 10017
subst 4826 17 135 10018 4833
= 10013 128
+ 51 2634
+ 112 193
+ 127 6
= 1 10023
= 10023 1
+ 112 216
+ 127 5177
= 10027 1
+ 51 113
+ 51 2433
= 10030 216
spec 5415 1 5416
refl 10029
law 10033
subst 10031 113 2634 10032 10034
+ 127 216
+ 51 128
= 10036 10037
spec 5427 51 5428
spec 10038 1 10039
subst 10028 10029 10021 10035 10040
= 10023 128
refl 10022
law 10043
subst 10042 193 216 7676 10044
subst 10025 10026 10021 10041 10045
subst 10024 10022 10021 10046 10044
+ 5820 1
+ 5158 5
= 10049 1
+ 5158 1
= 10051 10037
spec 7060 112 7061
spec 10052 1 10053
subst 10050 10029 10021 10035 10054
= 10013 13
refl 665
law 10057
subst 10056 283 5820 6046 10058
subst 10014 10048 10021 10055 10059
subst 10014 10021 10022 10047 10060
subst 10020 193 5 8431 10061
subst 10014 135 17 10019 10062
mp 6653 10012 10063
intro 10064
mp 10011 832 10065
intro 10066
gen 10067
mp 196 10007 10068
intro 10069
dne 10070
mp 6656 832 10071
intro 10072
= 112 1
= 112 113
= 1 6032
refl 7632
law 10077
subst 10076 7632 17 8048 10078
subst 10075 0 1 9199 10079
subst 10074 25 5 832 10080
mp 37 832 10081
intro 10082
dne 10083
mp 6656 832 10084
intro 10085
mp 192 10073 10086
intro 10087
dne 10088
mp 6656 832 10089
intro 10090
gen 10091
mp 107 832 10092
intro 10093
dne 10094
intro 10095
intro 10096
gen 10097
gen 10098
mp 211 10006 10099
intro 10100
imp 186 89
= 8 168
imp 10103 89
all 10104
imp 10105 89
imp 10102 10106
all 10107
imp 206 10108
all 10109
imp 97 89
imp 10111 9534
all 10112
ind 206
mp 97 832 6664
intro 10115
dne 10116
intro 10117
gen 10118
mp 10113 10114 10119
= 25 283
imp 10121 89
all 10122
imp 10123 89
spec 175 1 832
spec 174 17 10125
imp 9595 363
spec 10127 1 832
= 562 6
imp 10129 89
all 10130
imp 10131 89
imp 635 10132
spec 175 17 832
spec 10133 1 10134
mp 121 10135 832
subst 2908 193 5 8431 10136
mp 6656 832 10137
intro 10138
mp 272 10128 10139
mp 264 10126 10140
subst 9591 193 5 8431 10141
mp 10124 832 10142
intro 10143
gen 10144
mp 196 10007 10145
intro 10146
dne 10147
mp 10106 832 10148
intro 10149
spec 97 6 832
subst 9517 0 1 9199 10151
mp 10106 832 10152
intro 10153
mp 192 10150 10154
intro 10155
dne 10156
intro 10157
gen 10158
intro 10159
gen 10160
mp 10110 10120 10161
mp 207 10101 10162
intro 10163
= 193 0
imp 10165 89
= 6 193
imp 10167 89
all 10168
imp 10169 89
imp 10166 10170
imp 198 10171
all 10172
= 0 0
imp 10174 89
= 0 193
imp 10176 89
all 10177
imp 10178 89
imp 10175 10179
ind 198
refl 0
law 10182
mp 10174 832 10183
intro 10184
dne 10185
intro 10186
mp 10180 10181 10187
= 193 193
spec 10168 1 832
refl 193
law 10191
mp 10189 10190 10192
intro 10193
intro 10194
intro 10195
gen 10196
mp 10173 10188 10197
mp 199 10164 10198
intro 10199
mp 186 9992 832
spec 110 1 832
spec 109 5 10202
subst 1691 5 1 832 1693
mp 3763 10203 10204
mp 204 10201 10205
mp 2893 2894 10206
intro 10207
intro 10208
gen 10209
gen 10210
mp 190 10200 10211
intro 10212
nz 1
law 10214
+ 5 193
= 10216 7630
+ 1 6
= 10218 7662
= 6 0
imp 10219 10220
+ 1 168
= 10222 13
= 168 5
imp 10223 10224
all 10225
spec 46 193 832
spec 10226 0 10227
spec 10221 5 10228
+ 17 6
= 10230 1
= 1 7632
refl 7630
law 10233
subst 10232 7630 5 7636 10234
subst 7608 5 7630 10235 832
+ 17 5177
= 10237 1
+ 17 216
= 10239 7618
spec 5268 51 5269
spec 10240 1 10241
subst 10238 6512 7605 7616 10242
= 10230 25
refl 10216
law 10245
subst 10244 193 216 7676 10246
subst 10231 6511 7605 10243 10247
subst 10231 7605 7 7651 10248
subst 10231 7 7630 10236 10249
mp 10217 10229 10250
mp 10165 10215 10251
mp 89 832 10252
intro 10253
gen 10254
mp 179 832 10255
intro 10256
dne 10257
intro 10258
gen 10259
mp 182 10213 10260
intro 10261
spec 9874 1 832
+ 283 5
= 10264 193
= 1 135
refl 25
law 10267
subst 10266 25 5 832 10268
subst 1691 5 25 10269 1693
= 10264 1
+ 51 42
s 25
s 135
= 1 10274
= 10274 1
+ 42 51
+ 5 112
+ 10278 51
= 10279 1
+ 1 7609
spec 6513 17 6515
+ 1 7627
+ 5 6028
= 10284 8
refl 10283
law 10286
subst 10285 7627 7609 8043 10287
+ 10278 1
= 10289 5266
spec 22 17 4958
spec 10290 51 10291
subst 10280 10283 10281 10288 10292
subst 10280 10281 10272 10282 10293
s 42
= 1 10279
+ 42 0
s 10297
+ 10278 0
s 10299
= 10300 193
add0 42
law 10302
refl 10298
law 10304
subst 10301 10297 42 10303 10305
addS 42 0
law 10307
subst 10280 10298 10295 10306 10308
refl 10277
law 10310
subst 10296 10277 10295 10309 10311
= 10274 193
spec 2635 1 2636
refl 10273
law 10315
subst 10313 25 42 10314 10316
subst 10276 10295 10277 10312 10317
subst 10276 10277 10272 10294 10318
subst 10275 10273 10272 10319 10316
+ 5820 5
= 10321 1
+ 51 135
= 10323 216
refl 7618
law 10325
subst 10324 25 42 10314 10326
= 10048 10029
spec 7060 17 7061
spec 10328 1 10329
subst 10322 7618 10272 10327 10330
= 10264 13
refl 169
law 10333
subst 10332 168 7609 8058 10334
subst 10271 7617 10272 10331 10335
subst 10271 10272 10273 10320 10336
subst 10265 25 5 10270 10337
mp 170 10263 10338
intro 10339
mp 9876 832 10340
intro 10341
gen 10342
mp 107 832 10343
intro 10344
dne 10345
intro 10346
gen 10347
gen 10348
mp 176 10262 10349
intro 10350
spec 130 1 832
+ 113 5
= 10353 18
= 5743 113
= 2433 112
imp 10355 10356
= 2275 8
= 2274 5
imp 10358 10359
all 10360
spec 40 113 832
spec 10361 17 10362
spec 10357 5 10363
+ 2433 17
= 10365 1
+ 1 10278
+ 133 5
= 1 10368
= 10368 1
+ 17 127
+ 10371 5
= 10372 1
+ 5 2634
spec 32 112 5284
+ 17 2433
= 10376 25
refl 5266
law 10378
subst 10377 113 2634 10032 10379
+ 10371 1
+ 17 128
= 10381 10382
spec 4915 112 4916
spec 10383 1 10384
subst 10373 5266 10374 10380 10385
subst 10373 10374 10367 10375 10386
= 10368 13
spec 5415 5 5416
refl 159
law 10390
subst 10388 135 10278 10389 10391
subst 10370 10289 10367 10387 10392
subst 10369 159 10367 10393 10391
+ 2634 5
+ 5 127
+ 10396 17
= 10397 1
+ 1 135
+ 5 133
= 10400 8
refl 10399
law 10402
subst 10401 135 10278 10389 10403
+ 10396 1
= 10405 5436
spec 22 112 4958
spec 10406 5 10407
subst 10398 10399 10367 10404 10408
= 10365 42
refl 10353
law 10411
subst 10410 113 2634 10032 10412
subst 10366 10395 10367 10409 10413
subst 10366 10367 159 10394 10414
subst 10366 159 18 832 10415
mp 10354 10364 10416
mp 114 10352 10417
intro 10418
mp 132 832 10419
intro 10420
gen 10421
mp 162 832 10422
intro 10423
dne 10424
intro 10425
gen 10426
gen 10427
gen 10428
mp 167 10351 10429
intro 10430
* 364 112
+ 10432 1
= 10433 146
imp 10434 89
all 10435
imp 10436 89
* 512 127
+ 10438 1
= 10439 10432
imp 10440 89
all 10441
imp 10442 89
+ 5651 5522
+ 10432 10444
= 10445 146
spec 10441 10444 832
+ 5676 64
+ 10438 10448
= 10449 6169
= 1 4795
refl 475
law 10452
subst 10451 475 127 832 10453
subst 3709 127 475 10454 3711
* 4795 5
+ 5676 10456
+ 10438 10457
* 4795 1
= 10458 10459
= 1 2433
refl 113
law 10462
subst 10461 113 17 832 10463
subst 4826 17 113 10464 4833
= 10458 1
+ 5651 5791
+ 4839 10467
+ 64 10468
* 475 113
* 4795 2433
= 1 10471
= 10471 1
+ 5 364
* 10474 2634
+ 17 512
* 10476 10396
= 10477 1
+ 64 5651
+ 4839 5791
+ 10479 10480
+ 5675 5676
* 127 512
+ 4858 10483
+ 10482 10484
= 10485 1
+ 5651 10480
+ 64 10487
+ 5676 10484
+ 5675 10489
= 10490 5694
+ 5676 4885
+ 4858 7045
= 10492 10493
spec 8102 4839 8103
spec 10494 5791 10495
refl 10488
law 10497
subst 10491 10487 10468 10496 10498
+ 10482 1
+ 5675 7045
= 10500 10501
spec 5811 5651 5812
spec 10502 10480 10503
subst 10486 10488 10469 10499 10504
* 5 2634
* 364 2634
+ 10506 10507
* 17 10396
* 512 10396
+ 10509 10510
= 10511 1
+ 10479 10507
+ 10482 10510
= 10514 10500
= 10510 1
+ 5174 10432
+ 5495 10438
= 10518 1
+ 4839 10432
+ 4858 10438
= 10521 4885
spec 5502 112 5503
refl 10520
law 10524
subst 10522 10432 5791 10523 10525
+ 1 10438
= 10518 10527
refl 10517
law 10529
subst 10528 5174 4839 5504 10530
subst 10519 10520 10480 10526 10531
* 512 8
+ 5495 5501
= 10533 10534
* 519 8
* 519 5
+ 10537 8246
= 10536 10538
all 10539
spec 74 364 832
spec 10540 1 10541
spec 10535 112 10542
subst 10516 10517 10480 10532 10543
refl 10513
law 10545
subst 10515 10507 10480 10544 10546
+ 1 10510
= 10511 10548
= 10509 1
+ 59 5651
+ 69 5676
= 10552 7922
refl 10551
law 10554
subst 10553 59 64 7105 10555
spec 5026 1 5027
spec 72 112 10557
subst 10550 10551 10479 10556 10558
refl 10508
law 10560
subst 10549 10506 10479 10559 10561
subst 10512 10513 10481 10547 10562
* 10476 1
+ 70 5501
= 10564 10565
* 135 1
+ 238 59
= 10567 10568
all 10569
spec 80 5 832
spec 10570 364 10571
spec 10566 2634 10572
subst 10478 10508 10481 10563 10573
subst 10478 10481 10469 10505 10574
* 10474 113
* 10476 2433
= 10577 10564
refl 10576
law 10579
subst 10578 113 2634 10032 10580
* 1 2433
= 10471 10582
spec 5120 5 5121
refl 10470
law 10585
subst 10583 475 10474 10584 10586
subst 10473 10576 10475 10581 10587
subst 10473 10475 10469 10575 10588
subst 10472 10470 10469 10589 10586
+ 4839 5651
+ 64 10591
+ 5791 10592
+ 4858 5676
+ 5675 10594
+ 10483 10595
= 10596 1
+ 5791 10591
+ 64 10598
+ 10483 10594
+ 5675 10600
= 10601 5694
= 10600 1
+ 5791 5651
+ 4839 10604
+ 10483 5676
+ 4858 10606
= 10607 4885
+ 10483 1
+ 1 10483
= 10609 10610
spec 15 5791 832
spec 10611 5651 10612
refl 10605
law 10614
subst 10608 10604 10467 10613 10615
+ 10483 4885
+ 4858 10609
= 10617 10618
* 364 519
+ 10620 8
+ 10620 1
+ 5 10622
= 10621 10623
all 10624
spec 34 5791 832
spec 10625 4839 10626
spec 10619 5651 10627
subst 10603 10605 10468 10616 10628
refl 10599
law 10630
subst 10602 10598 10468 10629 10631
+ 10483 5694
+ 5675 10609
= 10633 10634
spec 10625 64 10626
spec 10635 10591 10636
subst 10597 10599 10469 10632 10637
* 475 1
+ 5651 10639
+ 5791 10640
+ 10483 10457
= 10642 10609
= 10457 1
+ 64 4839
+ 5651 10645
+ 5675 4858
+ 5676 10647
= 10648 1
+ 5651 4839
+ 64 10650
+ 5676 4858
+ 5675 10652
= 10653 5694
spec 7923 4839 7924
refl 10651
law 10656
subst 10654 10650 10591 10655 10657
+ 5676 5694
= 10659 10501
spec 8102 64 8103
spec 10660 4839 10661
subst 10649 10651 10592 10658 10662
= 10457 7045
= 10456 1
* 10474 1
* 10476 5
= 10667 1
+ 59 5174
+ 69 5495
= 10670 1
+ 64 5174
+ 5675 5495
= 10673 5694
refl 10672
law 10675
subst 10674 5174 4839 5504 10676
= 10670 5508
refl 10669
law 10679
subst 10678 59 64 7105 10680
subst 10671 10672 10645 10677 10681
spec 10566 1 10572
subst 10668 10669 10645 10682 10683
= 10456 64
refl 10639
law 10686
subst 10685 475 10474 10584 10687
subst 10665 10666 10645 10684 10688
refl 10640
law 10690
subst 10664 10639 10645 10689 10691
subst 10644 10646 10592 10663 10692
refl 10641
law 10694
subst 10643 10640 10592 10693 10695
+ 1 10457
= 10458 10697
+ 10432 10640
refl 10699
law 10700
subst 10698 10432 5791 10523 10701
subst 10466 10641 10593 10696 10702
subst 10466 10593 10469 10638 10703
subst 10466 10469 10470 10590 10704
subst 10460 113 17 10465 10705
subst 10450 475 127 10455 10706
mp 10446 10447 10707
intro 10708
mp 10443 832 10709
intro 10710
gen 10711
mp 116 832 10712
intro 10713
dne 10714
mp 10437 832 10715
intro 10716
gen 10717
mp 131 832 10718
intro 10719
dne 10720
intro 10721
intro 10722
gen 10723
gen 10724
gen 10725
gen 10726
mp 158 10431 10727
intro 10728
+ 364 112
+ 10730 1
= 10731 133
imp 10732 89
all 10733
imp 10734 89
+ 512 127
+ 10736 1
= 10737 10730
imp 10738 89
all 10739
imp 10740 89
+ 10730 8
= 10742 133
spec 10739 8 832
+ 10736 18
= 10745 2634
+ 4795 1
= 10745 10747
= 10745 1
+ 112 364
+ 5 10750
+ 1 10751
+ 475 113
+ 4795 2433
= 1 10754
= 10754 1
+ 10474 2634
+ 10476 10396
= 10758 1
+ 1 10750
+ 5 10760
spec 32 10750 5284
+ 364 2634
+ 5 10763
+ 512 10396
+ 17 10765
= 10766 25
= 10765 1
+ 1 10730
+ 5 10736
= 10770 8
spec 5120 112 5121
refl 10769
law 10773
subst 10771 10730 10750 10772 10774
+ 512 8
+ 5 2355
= 10776 10777
+ 519 8
+ 5 2370
= 10779 10780
all 10781
spec 34 364 832
spec 10782 1 10783
spec 10778 112 10784
subst 10768 10769 10760 10775 10785
refl 10764
law 10787
subst 10767 10763 10760 10786 10788
+ 10476 1
+ 17 2355
= 10790 10791
spec 4915 364 4916
spec 10792 2634 10793
subst 10759 10764 10761 10789 10794
subst 10759 10761 10752 10762 10795
+ 10474 113
+ 10476 2433
= 10798 10790
refl 10797
law 10800
subst 10799 113 2634 10032 10801
+ 1 2433
= 10754 10803
refl 10753
law 10805
subst 10804 475 10474 10584 10806
subst 10756 10797 10757 10802 10807
subst 10756 10757 10752 10796 10808
subst 10755 10753 10752 10809 10806
+ 10750 13
+ 127 512
+ 10812 4967
= 10813 1
+ 1 10474
+ 112 10815
+ 5 10476
+ 127 10817
= 10818 1
+ 112 10474
+ 1 10820
+ 127 10476
+ 5 10822
= 10823 8
+ 127 25
= 10825 10382
spec 5427 5 5428
spec 10826 364 10827
refl 10821
law 10829
subst 10824 10820 10751 10828 10830
spec 5437 10474 5438
subst 10819 10821 10752 10831 10832
+ 364 13
+ 112 10834
+ 512 4967
+ 127 10836
= 10837 128
= 10836 1
+ 1 475
+ 5 4795
= 10841 8
refl 10840
law 10843
subst 10842 475 10474 10584 10844
spec 10778 5 10784
subst 10839 10840 10815 10845 10846
refl 10835
law 10848
subst 10838 10834 10815 10847 10849
+ 10812 1
+ 127 2355
= 10851 10852
+ 475 1
= 10854 5424
all 10855
spec 23 112 832
spec 10856 364 10857
spec 10853 13 10858
subst 10814 10835 10816 10850 10859
subst 10814 10816 10752 10833 10860
+ 10750 8
+ 10812 18
= 10863 10851
refl 10862
law 10865
subst 10864 8 13 5226 10866
+ 1 18
= 10745 10868
refl 10742
law 10870
subst 10869 10730 10750 10772 10871
subst 10749 10862 10811 10867 10872
subst 10749 10811 10752 10861 10873
subst 10749 10752 10753 10810 10874
subst 10748 113 17 10465 10875
subst 10746 475 127 10455 10876
mp 10743 10744 10877
intro 10878
mp 10741 832 10879
intro 10880
gen 10881
mp 116 832 10882
intro 10883
dne 10884
mp 10735 832 10885
intro 10886
gen 10887
mp 131 832 10888
intro 10889
dne 10890
intro 10891
intro 10892
gen 10893
gen 10894
gen 10895
gen 10896
mp 145 10729 10897
intro 10898
= 5435 17
spec 9788 8 832
+ 364 18
= 10902 1
= 10902 13
= 1 2274
subst 10905 2433 112 832 2440
refl 112
law 10907
subst 6847 112 2433 10906 10908
+ 1 10396
+ 2274 5
= 1 10911
= 10911 1
+ 2631 5
= 10914 1
+ 5 3743
spec 32 127 5284
+ 17 475
= 10918 25
spec 5191 1 5192
refl 5436
law 10921
subst 10919 128 3743 10920 10922
+ 2631 1
+ 17 2343
= 10924 10925
spec 4915 127 4916
spec 10926 1 10927
subst 10915 5436 10916 10923 10928
subst 10915 10916 10910 10917 10929
= 10911 13
spec 5191 5 5192
refl 5743
law 10933
subst 10931 2433 10396 10932 10934
subst 10913 10405 10910 10930 10935
subst 10912 5743 10910 10936 10934
+ 127 13
+ 364 4967
= 10939 1
+ 5 2274
= 10941 8
refl 10803
law 10943
subst 10942 2433 10396 10932 10944
all 10778
spec 34 127 832
spec 10946 1 10947
spec 5426 5 10948
subst 10940 10803 10910 10945 10949
= 10902 2343
refl 5435
law 10952
subst 10951 8 13 5226 10953
subst 10903 10938 10910 10950 10954
subst 10903 10910 5743 10937 10955
subst 10904 2433 112 10909 10956
subst 10903 113 17 10465 10957
mp 10900 10901 10958
intro 10959
mp 9790 832 10960
intro 10961
gen 10962
mp 116 832 10963
intro 10964
dne 10965
mp 4462 832 10966
intro 10967
gen 10968
mp 116 832 10969
intro 10970
dne 10971
intro 10972
intro 10973
gen 10974
gen 10975
gen 10976
mp 126 10899 10977
intro 10978
= 7630 1
spec 106 0 832
= 7632 1
subst 10982 5 1 832 7636
mp 10980 10981 10983
intro 10984
intro 10985
gen 10986
gen 10987
mp 111 10979 10988
intro 10989
= 7657 193
spec 100 51 832
= 1 6
subst 10993 193 216 7676 10192
subst 7661 216 193 10994 7659
mp 10991 10992 10995
intro 10996
gen 10997
mp 103 10990 10998
intro 10999
spec 95 1 832
spec 3 1 832
mp 3 11001 11002
intro 11003
gen 11004
mp 98 11000 11005
intro 11006
= 7662 1
spec 90 0 832
mp 11008 11009 7666
intro 11010
gen 11011
mp 93 11007 11012
intro 11013
* 69 193
* 5 193
* 17 11016
= 11015 11017
imp 84 11018
all 11019
* 59 0
* 1 0
* 5 11022
= 11021 11023
ind 84
* 69 0
= 11026 1
* 5 0
* 17 0
= 11029 70
= 1 11028
mul0 1
law 11032
refl 11022
law 11034
subst 11031 11022 0 11033 11035
refl 11028
law 11037
subst 11030 0 11022 11036 11038
= 1 11029
mul0 5
law 11041
subst 11040 11028 0 11042 11038
subst 9193 11028 11023 11039 11043
mul0 59
law 11045
subst 11027 0 11023 11044 11046
mp 11024 11025 11047
* 348 6
= 11049 1
+ 82 69
* 348 5
+ 11052 348
= 11053 1
+ 83 69
+ 8353 348
= 11056 1
+ 59 5
* 17 11058
+ 69 17
* 112 11060
= 11061 238
* 17 6
= 1 11063
mulS 5 1
law 11065
refl 11016
law 11067
subst 11064 11016 11058 11066 11068
refl 11059
law 11070
subst 11062 11058 11016 11069 11071
= 1 11061
+ 69 1
* 112 11074
+ 8353 238
= 11075 11076
spec 5879 59 5880
spec 11077 5 11078
subst 11073 11059 11055 11079 11071
subst 11057 11059 11017 11072 11080
= 11053 7410
refl 11051
law 11083
subst 11082 82 83 832 11084
subst 11054 11055 11017 11081 11085
mulS 69 1
law 11087
subst 11050 11051 11017 11086 11088
intro 11089
gen 11090
mp 11020 11048 11091
gen 11092
gen 11093
mp 87 11014 11094
intro 11095
+ 112 17
* 11097 5
= 11098 1
* 1 18
* 5 11097
= 11101 1
+ 7013 64
+ 5651 5675
= 11104 1
+ 70 64
+ 148 5675
+ 148 1
= 11107 11108
spec 66 1 832
spec 65 5 11110
refl 11106
law 11112
subst 11109 64 59 11111 11113
+ 1 5675
= 11104 11115
spec 65 17 11110
refl 11103
law 11118
subst 11116 7013 70 11117 11119
subst 11105 11106 77 11114 11120
* 5 113
+ 5651 59
= 11122 11123
spec 73 17 5063
spec 11124 5 11125
subst 11102 11103 77 11121 11126
* 11097 1
* 1 11097
= 11128 11129
spec 66 18 832
spec 11130 1 11131
subst 11099 11100 77 11127 11132
gen 11133
gen 11134
gen 11135
mp 81 11096 11136
intro 11137
* 17 10216
* 17 193
+ 69 11140
= 11139 11141
imp 72 11142
all 11143
* 5 7662
+ 59 11028
= 11145 11146
ind 72
* 17 7630
= 11149 1
= 69 1
+ 59 0
+ 69 0
= 11153 11074
refl 11152
law 11155
subst 11154 0 11028 11043 11156
= 1 11153
add0 59
law 11159
subst 11158 11152 59 11160 11156
subst 11151 11152 11146 11157 11161
= 11149 70
refl 11145
law 11164
subst 11163 7662 1 7666 11165
subst 11150 59 11146 11162 11166
mp 11147 11148 11167
* 112 10230
= 11169 1
* 17 9
s 18
* 112 11172
= 11173 1
+ 68 17
* 112 18
+ 11176 112
= 11177 1
+ 71 17
+ 348 148
+ 11180 112
= 11181 1
+ 70 17
+ 69 11183
+ 148 112
+ 348 11185
+ 348 1
= 11186 11187
* 112 6
= 1 11189
mulS 17 1
law 11191
refl 11140
law 11193
subst 11190 11140 11183 11192 11194
refl 11184
law 11196
subst 11188 11183 11140 11195 11197
+ 11180 1
+ 348 11108
= 11199 11200
+ 5646 5
+ 11202 1
+ 5646 8
= 11203 11204
all 11205
spec 23 69 832
spec 11206 70 11207
spec 11201 17 11208
subst 11182 11184 11141 11198 11209
= 11177 2634
refl 11175
law 11212
subst 11211 68 71 832 11213
subst 11178 11179 11141 11210 11214
mulS 17 8
law 11216
subst 11174 11175 11141 11215 11217
= 11169 238
addS 5 1
law 11220
refl 11139
law 11222
subst 11219 10216 9 11221 11223
subst 11170 11171 11141 11218 11224
intro 11225
gen 11226
mp 11144 11168 11227
gen 11228
gen 11229
mp 75 11138 11230
intro 11231
= 11016 9219
imp 65 11233
all 11234
= 11022 48
ind 65
= 11028 1
* 0 5
= 1 11239
spec 49 1 832
refl 48
law 11242
subst 11240 48 0 11241 11243
subst 11238 0 48 11244 11033
mp 11236 11237 11245
= 11063 1
= 11060 1
+ 64 5
* 6 17
= 1 11250
spec 62 1 832
spec 61 5 11252
refl 9219
law 11254
subst 11251 9219 11249 11253 11255
= 11060 42
refl 11058
law 11258
subst 11257 59 64 832 11259
subst 11248 11249 9219 11256 11260
subst 11247 11058 9219 11261 11066
intro 11262
gen 11263
mp 11235 11246 11264
gen 11265
mp 67 11232 11266
intro 11267
* 6 193
+ 11016 193
= 11269 11270
imp 61 11271
all 11272
+ 11022 0
= 9343 11274
ind 61
= 9347 1
+ 11028 0
= 1 11278
add0 11022
law 11280
refl 11274
law 11282
subst 11279 11274 11022 11281 11283
subst 9193 11022 11274 11284 11036
subst 11277 0 11274 11285 9351
mp 11275 11276 11286
* 168 6
= 11288 1
+ 7887 168
= 11290 1
+ 60 6
+ 69 5
+ 11293 168
= 11294 1
+ 60 5
s 11296
+ 11293 17
s 11298
= 11299 1
+ 11058 1
s 11301
+ 11060 5
s 11303
= 11304 1
+ 11058 193
+ 11060 6
= 11307 10218
refl 11306
law 11309
subst 11308 11058 11016 11069 11310
= 1 11307
addS 11058 1
law 11313
subst 11312 11306 11302 11314 11310
subst 11305 11306 11270 11311 11315
= 11299 193
+ 11293 1
+ 11074 5
= 11318 11319
+ 445 1
+ 11187 5
= 11321 11322
all 11323
spec 29 59 832
spec 11324 1 11325
spec 11320 5 11326
refl 11297
law 11328
subst 11317 11296 11301 11327 11329
subst 11300 11302 11270 11316 11330
addS 60 5
law 11332
subst 11295 11297 11270 11331 11333
= 11290 10222
subst 11335 58 60 832 9471
subst 11291 11292 11270 11334 11336
mulS 6 1
law 11338
subst 11289 9469 11270 11337 11339
intro 11340
gen 11341
mp 11273 11287 11342
gen 11343
mp 63 11268 11344
intro 11345
* 51 193
= 11347 193
imp 56 11348
all 11349
* 51 0
= 11351 0
ind 56
mul0 51
law 11354
mp 11352 11353 11355
* 51 6
= 11357 1
+ 55 51
+ 758 51
= 11360 1
+ 55 0
s 11362
+ 758 0
s 11364
= 11365 1
s 55
= 759 193
refl 11367
law 11369
subst 11368 55 1 832 11370
= 11365 193
add0 55
law 11373
refl 11363
law 11375
subst 11372 11362 55 11374 11376
subst 11366 11367 193 11371 11377
addS 55 0
law 11379
subst 11361 11363 193 11378 11380
mulS 51 1
law 11382
subst 11358 11359 193 11381 11383
intro 11384
gen 11385
mp 11350 11356 11386
mp 57 11346 11387
intro 11388
= 5009 1
+ 11022 1
+ 11028 5
= 11392 1
= 11392 13
refl 11391
law 11395
subst 11394 11022 0 11033 11396
subst 11393 2 1 11002 11397
mulS 1 0
law 11399
subst 11390 11391 1 11398 11400
gen 11401
mp 54 11389 11402
intro 11403
* 0 193
= 11405 0
imp 49 11406
all 11407
* 0 0
= 11409 0
ind 49
mul0 0
law 11412
mp 11410 11411 11413
* 0 6
= 11415 1
+ 48 0
+ 11239 0
= 11418 1
add0 48
law 11420
subst 11419 48 0 832 11421
mulS 0 1
law 11423
subst 11416 11417 0 11422 11424
intro 11425
gen 11426
mp 11408 11414 11427
mp 50 11404 11428
intro 11429
= 113 25
imp 11431 3740
= 128 8
= 127 5
imp 11433 11434
all 11435
spec 40 17 832
spec 11436 5 11437
spec 11432 1 11438
= 135 1
= 10278 1
spec 14 5 7658
subst 11441 13 8 11442 832
subst 11440 42 8 11443 10314
mp 36 11439 11444
intro 11445
gen 11446
gen 11447
gen 11448
mp 47 11430 11449
intro 11450
+ 17 193
= 11452 10216
imp 11453 37
imp 38 11454
all 11455
= 7630 7662
imp 11457 104
ind 38
subst 10982 7662 1 7666 832
subst 1636 7630 1 11460 10235
intro 11461
mp 11458 11459 11462
= 10273 9
inj 25 8
law 11465
+ 112 6
= 11467 1
subst 11468 10216 9 11221 832
= 1 11467
addS 17 1
law 11471
refl 11452
law 11473
subst 11470 11452 10273 11472 11474
subst 10276 11452 9 11469 11475
mp 11464 11466 11476
mp 36 832 11477
intro 11478
intro 11479
gen 11480
mp 11456 11463 11481
gen 11482
gen 11483
mp 41 11451 11484
intro 11485
+ 112 18
= 11487 1
+ 11097 5
= 11489 1
+ 4967 1
+ 17 112
+ 11492 1
= 11493 5721
spec 4915 17 4916
spec 11494 1 11495
= 11489 13
spec 2635 5 2636
refl 19
law 11499
subst 11497 18 4967 11498 11500
subst 11490 11491 31 11496 11501
= 1 11489
+ 11097 1
= 11504 5720
spec 5745 5 5746
spec 11505 1 11506
subst 11503 19 20 11507 11500
subst 11488 19 31 11502 11508
gen 11509
gen 11510
gen 11511
mp 35 11486 11512
intro 11513
+ 17 13
+ 135 17
= 1 11516
spec 5745 1 5746
spec 4914 5 11518
refl 26
law 11520
subst 11517 26 11515 11519 11521
= 11487 113
refl 20
law 11524
subst 11523 8 13 5226 11525
subst 11488 11515 26 11522 11526
subst 11490 20 26 11527 11507
gen 11528
gen 11529
gen 11530
mp 30 11514 11531
intro 11532
+ 18 193
+ 17 10216
= 11534 11535
imp 21 11536
all 11537
+ 8 0
+ 5 7662
= 11539 11540
ind 21
+ 18 0
= 11543 1
= 18 25
= 1 7630
refl 7662
law 11547
subst 11546 7662 1 7666 11548
refl 8
law 11550
subst 11545 1 7662 11549 11551
add0 8
law 11553
subst 11544 8 11540 11552 11554
mp 11541 11542 11555
+ 11097 6
= 11557 1
s 19
s 11489
= 11560 1
s 20
s 11487
= 11563 1
+ 17 9
+ 112 11172
= 11566 113
= 1 10230
subst 11568 10216 9 11221 10246
refl 11565
law 11570
subst 11567 9 10216 11569 11571
= 1 11566
addS 17 8
law 11574
subst 11573 11565 11562 11575 11571
subst 11564 11565 11535 11572 11576
= 11560 193
refl 11559
law 11579
subst 11578 19 20 832 11580
subst 11561 11562 11535 11577 11581
addS 18 1
law 11583
subst 11558 11559 11535 11582 11584
intro 11585
gen 11586
mp 11538 11556 11587
gen 11588
gen 11589
mp 24 11533 11590
intro 11591
= 10216 7600
imp 14 11593
all 11594
= 7662 2
ind 14
+ 0 5
= 1 11598
refl 2
law 11600
subst 11599 2 1 11002 11601
subst 10980 1 2 11602 7666
mp 11596 11597 11603
= 11172 1
s 13
= 1 7603
spec 11 1 832
spec 10 5 11608
subst 11607 7600 11606 11609 7678
= 11172 193
refl 9
law 11612
subst 11611 8 13 832 11613
subst 11605 11606 7600 11610 11614
subst 10231 9 7600 11615 11221
intro 11616
gen 11617
mp 11595 11604 11618
gen 11619
mp 16 11592 11620
intro 11621
+ 6 193
s 10216
= 11623 11624
imp 10 11625
all 11626
+ 193 0
= 11628 7663
ind 10
+ 6 0
= 11631 1
subst 10167 1 7662 11549 10192
add0 193
law 11634
subst 11632 193 7663 11633 11635
mp 11629 11630 11636
+ 168 6
= 11638 1
s 7
s 7606
= 11641 1
s 9
s 11172
= 11644 193
refl 11643
law 11646
subst 11645 9 10216 11569 11647
= 11641 193
refl 11640
law 11650
subst 11649 7 9 832 11651
subst 11642 11643 11624 11648 11652
addS 6 1
law 11654
subst 11639 11640 11624 11653 11655
intro 11656
gen 11657
mp 11627 11637 11658
gen 11659
mp 12 11622 11660
intro 11661
+ 0 193
= 11663 193
imp 3 11664
all 11665
+ 0 0
= 11667 0
ind 3
add0 0
law 11670
mp 11668 11669 11671
+ 0 6
= 11673 1
s 2
s 11598
= 11676 193
refl 11675
law 11678
subst 11677 2 1 832 11679
addS 0 1
law 11681
subst 11674 11675 193 11680 11682
intro 11683
gen 11684
mp 11666 11672 11685
mp 4 11662 11686"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n1)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → False) → (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n1))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + n2))))))))))))) :=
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
